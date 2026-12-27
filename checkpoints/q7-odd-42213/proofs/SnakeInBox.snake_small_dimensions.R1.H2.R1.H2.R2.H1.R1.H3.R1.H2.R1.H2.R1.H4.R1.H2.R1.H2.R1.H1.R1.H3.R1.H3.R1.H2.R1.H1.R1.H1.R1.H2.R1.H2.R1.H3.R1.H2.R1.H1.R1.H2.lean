import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2610518 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066161770526) (lf 57349) (lf 57349)) (lf 12685025453) (lf 1925339) (lf 2007221)) (node (node (lf 24740957921293) (lf 15772057652) (lf 24740957921293) (lf 24740957921293)) (lf 1482805) (lf 1540278906820018198) (lf 141304358969537)) (node (node (lf 17044376608787) (lf 136354877866086) (lf 17044376608787) (lf 17044376608787)) (lf 35738221977645) (lf 61029808136231) (lf 3375413)) (node (lf 6641602578041397330052) (lf 35738221944865) (lf 1957999) (lf 3473779))) (node (node (node (lf 1597587) (lf 12080930868) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 8707854109071898083468) (lf 1153058410315284712)) (node (node (lf 96217938911367) (lf 139650191573046) (lf 96217938911367) (lf 96217938911367)) (lf 1396149973036711958) (lf 68725718556749) (lf 3187075)) (node (node (lf 51129237069845) (lf 139654889193596) (lf 51129237069845) (lf 51129237069845)) (lf 106115557138605) (lf 62129454243881) (lf 3375425)) (node (lf 127005875314855) (lf 1153027620231151792) (lf 8855513644349823500462) (lf 3506557))) (node (node (node (lf 1105927) (lf 1335403) (lf 1105927) (lf 1105927)) (lf 62126769446953) (lf 1513254010252525584) (lf 17114816699)) (node (node (lf 14161240211) (lf 15435874371) (lf 14161240211) (lf 14161240211)) (lf 12953526455) (lf 1761487) (lf 3293453)) (node (lf 990895282651824268) (lf 69823350956091) (lf 2040041) (lf 3539285)) (node (lf 128104447402149) (lf 1630279) (lf 9445818464107210014896) (lf 9664225296))) (node (node (node (lf 1188959098322862084) (lf 117659019165736) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 7084346957107568115856) (lf 1728595) (lf 9445872510601273245884)) (node (node (lf 810733704834072708) (lf 876628) (lf 810733704834072708) (lf 810733704834072708)) (lf 4228358203) (lf 1859683) (lf 3227941)) (node (lf 811043) (lf 140200686117051) (lf 1941613) (lf 3408231)) (node (lf 1433773) (lf 127557309087940) (lf 2056439) (lf 105563585773596)))) (node (node (node (node (lf 155655) (lf 10603888670) (lf 155655) (lf 155655)) (lf 11611185293) (lf 7315529805) (lf 16712130743)) (node (node (lf 86321394720901) (lf 139650057355316) (lf 86321394720901) (lf 86321394720901)) (lf 1387137825643986964) (lf 6241869851) (lf 141304224751857)) (node (node (lf 87421711769747) (lf 16108052592) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311917) (lf 13208364209916567142438) (lf 3506485)) (node (lf 30239321546759) (lf 11806208975238779502624) (lf 69826572574799) (lf 3375481))) (node (node (node (lf 2483200005) (lf 12886237248) (lf 2483200005) (lf 2483200005)) (lf 11745419407) (lf 7449731143) (lf 1153058410315186360)) (node (node (lf 44533509398537) (lf 117660629778496) (lf 44533509398537) (lf 44533509398537)) (lf 105015777091751) (lf 12839492372788972978204) (lf 3260675)) (node (lf 51131384602653) (lf 139101174472861) (lf 16712016103) (lf 3522881)) (node (lf 127005875298439) (lf 565315) (lf 62129856946225) (lf 3408255))) (node (node (node (lf 2617434119) (lf 16643981347) (lf 2617434119) (lf 2617434119)) (lf 132503030849705) (lf 16174948559) (lf 1711436586065690716)) (node (node (lf 46732801122323) (lf 1597547) (lf 46732801122323) (lf 46732801122323)) (lf 16711622839) (lf 1695903) (lf 3227925)) (node (lf 10551816850933027127310) (lf 35738356146207) (lf 136905372803241) (lf 3490135)) (node (lf 101716705222821) (lf 14430101703) (lf 9445818463007429755056) (lf 126453501706256))) (node (node (node (lf 1122439) (lf 131952670539816) (lf 1122439) (lf 1122439)) (lf 1466419) (lf 6107619411) (lf 1720444884832075838)) (node (node (lf 30238650327047) (lf 16912449620) (lf 30238650327047) (lf 30238650327047)) (lf 12685107355) (lf 15906414757) (lf 3309863)) (node (lf 1859747) (lf 106115691307167) (lf 13429788191944845393964) (lf 3178861)) (node (lf 1433763) (lf 127557309071496) (lf 2056419) (lf 117658213859356)))) (node (node (node (node (lf 1106053) (lf 15771877406) (lf 1106053) (lf 1106053)) (lf 15906218125) (lf 14832771277) (lf 16577781975)) (node (node (lf 918828891648401540) (lf 12214501430) (lf 918828891648401540) (lf 918828891648401540)) (lf 6936804533563976614036) (lf 1794259) (lf 141304224686273)) (node (node (lf 120407060603027) (lf 16913358972) (lf 120407060603027) (lf 120407060603027)) (lf 68723570810909) (lf 9076870068535266394310) (lf 3424567)) (node (lf 56628540137479) (lf 106115691389105) (lf 110621361578709332567638062) (lf 3473785))) (node (node (node (lf 11074084997) (lf 1597603) (lf 11074084997) (lf 11074084997)) (lf 1450033) (lf 1695943) (lf 8389615707)) (node (node (lf 936845489248256136) (lf 131954281152576) (lf 936845489248256136) (lf 936845489248256136)) (lf 1107986675685277862) (lf 16980353229) (lf 3350935)) (node (lf 103914386186389) (lf 139100905906333) (lf 16175145191) (lf 3244363)) (node (lf 1384489) (lf 1614019) (lf 111225344864161882050265136) (lf 3539327))) (node (node (node (lf 13355786375) (lf 17046683683) (lf 13355786375) (lf 13355786375)) (lf 106114751766697) (lf 14027432081) (lf 1711436585126035516)) (node (node (lf 10182836931262867980292) (lf 16643981379) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12416622761) (lf 17114521807) (lf 3293467)) (node (lf 35736342749213) (lf 69823216705591) (lf 893035) (lf 3178845)) (node (lf 6789194545579406164104) (lf 15503777927) (lf 811059) (lf 138548129792016))) (node (node (node (lf 11342520453) (lf 100067638165556) (lf 11342520453) (lf 11342520453)) (lf 3691405331) (lf 14698569875) (lf 17249067259)) (node (node (lf 10256777044238822162438) (lf 15772336214) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 16845856923) (lf 1099005867595432100) (lf 3522857)) (node (lf 10773096719422698307588) (lf 105015642808479) (lf 139104396091597) (lf 3285391)) (node (lf 1925307) (lf 1695949) (lf 1859763) (lf 131951865233436)))) (node (node (node (node (lf 1204359) (lf 139648580960286) (lf 1204359) (lf 1204359)) (lf 3154436111) (lf 13758931085) (lf 25233924200)) (node (node (lf 43432789811215) (lf 15772074038) (lf 43432789811215) (lf 43432789811215)) (lf 9002857884217955877012) (lf 16846119067) (lf 17249018049)) (node (node (lf 981886983952621714) (lf 138554572243056) (lf 981886983952621714) (lf 981886983952621714)) (lf 139101174472891) (lf 9076870068535266164902) (lf 3359035)) (node (lf 100617059377319) (lf 141300197695665) (lf 132507191861423) (lf 3375485))) (node (node (node (lf 13221601413) (lf 14362632278) (lf 13221601413) (lf 13221601413)) (lf 62126769446959) (lf 16040714383) (lf 17114833147)) (node (node (lf 82814444134824463330082835) (lf 688195) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 101717107974313) (lf 1135028616763637916) (lf 3547567)) (node (lf 846763051944411276) (lf 9298010295745849426076) (lf 15638257833) (lf 3293521)) (node (lf 10920940892388331929636) (lf 1613893) (lf 141303419363565) (lf 10939924496))) (node (node (node (lf 891803995215036551) (lf 105564391079976) (lf 891803995215036551) (lf 891803995215036551)) (lf 132503030833297) (lf 1974481) (lf 9445872513900345131196)) (node (node (lf 99516339626131) (lf 17046683715) (lf 99516339626131) (lf 99516339626131)) (lf 136902151184553) (lf 1810641) (lf 3490079)) (node (lf 1335331) (lf 69823216672799) (lf 1941739) (lf 3514795)) (node (lf 8560118009301034123400) (lf 14027382981) (lf 2056437) (lf 10940022812))) (node (node (node (lf 1187977) (lf 12080283700) (lf 1187977) (lf 1187977)) (lf 12550856883) (lf 6241820693) (lf 17249067261)) (node (node (lf 12349243528) (lf 139652339056726) (lf 12349243528) (lf 12349243528)) (lf 68723839311931) (lf 57731273482279) (lf 3260715)) (node (lf 12148088997) (lf 9371806279240076607646) (lf 16980484269) (lf 3482023)) (node (lf 7315267629) (lf 1695939) (lf 2040053) (lf 10603487262))))) (node (node (node (node (node (lf 155653) (lf 105563719991326) (lf 155653) (lf 155653)) (lf 11879686285) (lf 1053962173398220994) (lf 17114800375)) (node (node (lf 42333143965709) (lf 131953475846196) (lf 42333143965709) (lf 42333143965709)) (lf 33538661720085) (lf 135254360342726) (lf 17249067249)) (node (node (lf 32437673631771) (lf 138553901154406) (lf 32437673631771) (lf 32437673631771)) (lf 35738221977629) (lf 13208364209916567371846) (lf 3391797)) (node (lf 1368103) (lf 11806208975238779502624) (lf 69826572574823) (lf 3506547))) (node (node (node (lf 873787397950718084) (lf 12214255651) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702671) (lf 1695823) (lf 9445854497302812360888)) (node (node (lf 927837190414786694) (lf 12885450816) (lf 927837190414786694) (lf 927837190414786694)) (lf 1396146124410372118) (lf 68725718556701) (lf 3195139)) (node (lf 51131384569883) (lf 139101174472885) (lf 66527500754985) (lf 3408193)) (node (lf 127004935774343) (lf 1153027620231119024) (lf 9372026984762365821102) (lf 3539325))) (node (node (node (lf 1543577607) (lf 1925283) (lf 1543577607) (lf 1543577607)) (lf 62125695639569) (lf 1712335) (lf 16846119099)) (node (node (lf 945853788618653843) (lf 15436636262) (lf 945853788618653843) (lf 945853788618653843)) (lf 136902151184567) (lf 2089175) (lf 3457297)) (node (lf 1302559) (lf 35738356211759) (lf 16712016041) (lf 3359063)) (node (lf 101716705222823) (lf 56630687948871) (lf 8892402629997261095088) (lf 13087408144))) (node (node (node (lf 9731907719) (lf 126455112319016) (lf 9731907719) (lf 9731907719)) (lf 8855301943827497320616) (lf 5839167571) (lf 2089087)) (node (node (lf 30238650327059) (lf 1925204) (lf 30238650327059) (lf 30238650327059)) (lf 4228341787) (lf 13060772241828601151522) (lf 3309861)) (node (lf 1351843) (lf 106115691372719) (lf 68727060930637) (lf 3424615)) (node (lf 1417379) (lf 114362498449544) (lf 2023651) (lf 10469531676)))) (node (node (node (node (lf 286727) (lf 117658348077086) (lf 286727) (lf 286727)) (lf 15906218149) (lf 5167947789) (lf 17114783975)) (node (node (lf 112710479126669) (lf 105565330604086) (lf 112710479126669) (lf 112710479126669)) (lf 1387141674136010772) (lf 12765696388745191374874) (lf 17249050873)) (node (node (lf 102815008792731) (lf 16643981419) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311901) (lf 13208364209366475784230) (lf 3522869)) (node (lf 56628540153895) (lf 1441187619047604256) (lf 69826572574767) (lf 3408249))) (node (node (node (lf 4630814725) (lf 548899) (lf 4630814725) (lf 4630814725)) (lf 16040452263) (lf 1712335) (lf 1153058410180968632)) (node (node (lf 82208726765350394861289480) (lf 126456722931776) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 855785096552530086) (lf 16980353243) (lf 3293443)) (node (lf 51131384569877) (lf 103915996946589) (lf 1908967) (lf 3547567)) (node (lf 6715398561535624495238) (lf 581699) (lf 62129856913457) (lf 3441023))) (node (node (node (lf 4765048839) (lf 16644333688) (lf 4765048839) (lf 4765048839)) (lf 106114751783057) (lf 14027448465) (lf 1711436586065690684)) (node (node (lf 29139004465157) (lf 1925315) (lf 29139004465157) (lf 29139004465157)) (lf 106115288703145) (lf 2089119) (lf 3277079)) (node (lf 10551816850933027094542) (lf 69823350956079) (lf 16175145129) (lf 3539287)) (node (lf 101716168319113) (lf 15503843527) (lf 1007715) (lf 15771762704))) (node (node (node (lf 11342520455) (lf 136350717116456) (lf 11342520455) (lf 11342520455)) (lf 3691421747) (lf 5839151123) (lf 210015244730430)) (node (node (lf 47832447049751) (lf 17046683732) (lf 47832447049751) (lf 47832447049751)) (lf 12819325083) (lf 1099008067021586628) (lf 3375401)) (node (lf 1351717) (lf 140200686117039) (lf 16980517101) (lf 3309933)) (node (lf 1532079) (lf 647245) (lf 2056403) (lf 126454307012636)))) (node (node (node (node (lf 1204357) (lf 131951999451166) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 15906513101) (lf 16577781943)) (node (node (lf 918828892453707908) (lf 117659958689846) (lf 918828892453707908) (lf 918828892453707908)) (lf 9002857885867424759972) (lf 2056411) (lf 17249050817)) (node (node (lf 981871590655615122) (lf 17046683755) (lf 981871590655615122) (lf 981871590655615122)) (lf 95509714816837451367415836) (lf 9076870068535266394278) (lf 3473719)) (node (lf 88858040197222780681601030) (lf 141300197744817) (lf 140203907735783) (lf 3539321))) (node (node (node (lf 13221568645) (lf 688163) (lf 13221568645) (lf 13221568645)) (lf 35737416622121) (lf 16040714439) (lf 8389615675)) (node (node (lf 936845489248239752) (lf 136352327729216) (lf 936845489248239752) (lf 936845489248239752)) (lf 1107989974287311014) (lf 14832738461) (lf 3416479)) (node (lf 121506572230805) (lf 7084401006900703232156) (lf 132506789404841) (lf 3260747)) (node (lf 26940786663461) (lf 1630403) (lf 13577312605488510795824) (lf 85771570872336))) (node (node (node (lf 11208351879) (lf 17046986878) (lf 11208351879) (lf 11208351879)) (lf 132503030833321) (lf 16174948557) (lf 141304224653501)) (node (node (lf 10182981046450943836164) (lf 16644595832) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 136901614280873) (lf 14430101663) (lf 3440925)) (node (lf 35736342749201) (lf 69823216705567) (lf 909419) (lf 3277149)) (node (lf 8560118009301034123428) (lf 127008023109831) (lf 679987) (lf 139647641436176))) (node (node (node (lf 1122437) (lf 105565196386356) (lf 1122437) (lf 1122437)) (lf 12282405043) (lf 981902380672499858) (lf 9445881521099734106302)) (node (node (lf 12416360585) (lf 131955757547606) (lf 12416360585) (lf 12416360585)) (lf 9224227824150620029082) (lf 1099008066618687652) (lf 3162411)) (node (lf 99517413531813) (lf 140200551833775) (lf 139104396091565) (lf 3375473)) (node (lf 1053944579064430754) (lf 1679555) (lf 1728691) (lf 136349911810076)))) (node (node (node (node (lf 1335431) (lf 11274616867) (lf 1335431) (lf 1335431)) (lf 4228243471) (lf 15906611405) (lf 141303956299961)) (node (node (lf 87420906365063) (lf 131953610063926) (lf 87420906365063) (lf 87420906365063)) (lf 9002857885867424645268) (lf 1810525) (lf 17248952513)) (node (node (lf 1286173) (lf 139654083887216) (lf 1286173) (lf 1286173)) (lf 103916399665309) (lf 9076870067985174806694) (lf 3391803)) (node (lf 96218610196615) (lf 869299194305118384) (lf 140203773452495) (lf 3391869))) (node (node (node (lf 11074183301) (lf 15435874339) (lf 11074183301) (lf 11074183301)) (lf 35737416605737) (lf 1712209) (lf 16980599003)) (node (node (lf 10403094675) (lf 1597524) (lf 10403094675) (lf 10403094675)) (lf 12416639157) (lf 1794263) (lf 3383707)) (node (lf 990878240020267148) (lf 1564735) (lf 16712081641) (lf 3375445)) (node (lf 10920940888539839889416) (lf 1679557) (lf 141303419363537) (lf 92368640737296))) (node (node (node (lf 1122313) (lf 11274838056) (lf 1122313) (lf 1122313)) (lf 132504104607913) (lf 1712273) (lf 9445872513900345000124)) (node (node (lf 10537312389) (lf 17047249022) (lf 10537312389) (lf 10537312389)) (lf 16711688377) (lf 2105565) (lf 3522847)) (node (lf 303139) (lf 69823216607263) (lf 1958123) (lf 3228003)) (node (lf 8560118009301034107016) (lf 13356277897) (lf 2007267) (lf 92369446043676))) (node (node (node (lf 11342585993) (lf 117659824472116) (lf 11342585993) (lf 11342585993)) (lf 12282388627) (lf 12544200348022960848916) (lf 141304359002305)) (node (node (lf 1507464) (lf 15435915366) (lf 1507464) (lf 1507464)) (lf 33539064504349) (lf 61029942616103) (lf 3309867)) (node (lf 11342749829) (lf 1581121) (lf 15906480301) (lf 3539313)) (node (lf 7315234853) (lf 1794255) (lf 16712114357) (lf 10940039198))))) (node (node (node (node (node (lf 286725) (lf 10603749406) (lf 286725) (lf 286725)) (lf 15906250925) (lf 1679437) (lf 16712130791)) (node (node (lf 9887797121270329483268) (lf 136351522422836) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1387141674136125476) (lf 8120885333) (lf 141304358904001)) (node (node (lf 50029859676187) (lf 139653412798566) (lf 50029859676187) (lf 50029859676187)) (lf 68723839311925) (lf 13208364209916567371814) (lf 3424565)) (node (lf 30239724216359) (lf 1441187619047702576) (lf 62129856897103) (lf 3539315))) (node (node (node (lf 1409359877) (lf 12215148598) (lf 1409359877) (lf 1409359877)) (lf 16040468655) (lf 5436465223) (lf 1153058410315284664)) (node (node (lf 927837191354310790) (lf 13087801408) (lf 927837191354310790) (lf 927837191354310790)) (lf 1396149973036613654) (lf 68725718491165) (lf 3227907)) (node (lf 33537319477269) (lf 106115557073053) (lf 66528037642281) (lf 3440961)) (node (lf 127005875364007) (lf 1153027620096901296) (lf 9372022478413690945710) (lf 3359103))) (node (node (node (lf 4764803079) (lf 16107044899) (lf 4764803079) (lf 4764803079)) (lf 62126769446929) (lf 16174948559) (lf 9372081034554964132026)) (node (node (lf 1220629) (lf 876611) (lf 1220629) (lf 1220629)) (lf 12416639145) (lf 1761439) (lf 3358995)) (node (lf 34636831121431) (lf 35738356211743) (lf 1908905) (lf 3424599)) (node (lf 97318121824393) (lf 56630687883271) (lf 9445818464107209818288) (lf 9664364560))) (node (node (node (lf 9731907719) (lf 11275165736) (lf 9731907719) (lf 9731907719)) (lf 8855234388183685070992) (lf 6107603027) (lf 69827243663423)) (node (node (lf 47830836371475) (lf 16107044948) (lf 47830836371475) (lf 47830836371475)) (lf 94905178124558541550665754) (lf 1892579) (lf 3211559)) (node (lf 1368227) (lf 106115691372703) (lf 68727060930605) (lf 3457383)) (node (lf 1532077) (lf 127556637982856) (lf 2023635) (lf 13087506460)))) (node (node (node (node (lf 548883) (lf 126454441230366) (lf 548883) (lf 548883)) (lf 12684992653) (lf 7315628109) (lf 17114783959)) (node (node (lf 112710479093893) (lf 12214362166) (lf 112710479093893) (lf 112710479093893)) (lf 101716973740197) (lf 1810651) (lf 141304224751809)) (node (node (lf 120407194837147) (lf 16644923512) (lf 120407194837147) (lf 120407194837147)) (lf 33538661785629) (lf 128108608413863) (lf 3359031)) (node (lf 56627600613383) (lf 1441187618913386528) (lf 69826438291535) (lf 3424633))) (node (node (node (lf 9463472261) (lf 1597475) (lf 9463472261) (lf 9463472261)) (lf 16040583343) (lf 16040730831) (lf 2056315)) (node (node (lf 936828446616682632) (lf 12885778496) (lf 936828446616682632) (lf 936828446616682632)) (lf 9076653869361651925158) (lf 14832853149) (lf 3318163)) (node (lf 85837127663781805736280084) (lf 139100905971885) (lf 15638257833) (lf 3342663)) (node (lf 8486285992611741450374) (lf 680003) (lf 13577312605488510992464) (lf 3473791))) (node (node (node (lf 9597689991) (lf 16912449571) (lf 9597689991) (lf 9597689991)) (lf 132504104607919) (lf 1712333) (lf 1711436586065559612)) (node (node (lf 46732801187861) (lf 16107044931) (lf 46732801187861) (lf 46732801187861)) (lf 12953526453) (lf 17114554583) (lf 3293463)) (node (lf 104464276209806) (lf 69823350956063) (lf 16712016041) (lf 3211609)) (node (lf 128105521225897) (lf 15503909063) (lf 1007699) (lf 131951059927056))) (node (node (node (lf 9731907717) (lf 138549740404776) (lf 9731907717) (lf 9731907717)) (lf 3959857203) (lf 14698602707) (lf 210015244632126)) (node (node (lf 47832446984199) (lf 126458199326806) (lf 47832446984199) (lf 47832446984199)) (lf 16845889723) (lf 1099008067021586596) (lf 3424553)) (node (lf 29140078370853) (lf 105015911309471) (lf 16175177933) (lf 3342701)) (node (lf 1925295) (lf 745551) (lf 2056371) (lf 10469859356)))) (node (node (node (node (lf 1335429) (lf 136350046027806) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 14832738501) (lf 16577650871)) (node (node (lf 17043571204103) (lf 126456051843126) (lf 17043571204103) (lf 17043571204103)) (lf 9002857885867424759956) (lf 1794203) (lf 17249018097)) (node (node (lf 981886983952629915) (lf 17047576702) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557187765) (lf 8781695141208057757862) (lf 3506487)) (node (lf 88859811084653856798556166) (lf 106115557171377) (lf 132507192058063) (lf 3187075))) (node (node (node (lf 10000375941) (lf 1335380) (lf 10000375941) (lf 10000375941)) (lf 62125695688745) (lf 1958095) (lf 8523833435)) (node (node (lf 1204243) (lf 138551351017536) (lf 1204243) (lf 1204243)) (lf 1107989974220161190) (lf 16980353181) (lf 3449251)) (node (lf 103914386186381) (lf 9298023808194401697964) (lf 16712016103) (lf 3293515)) (node (lf 57727649128487) (lf 1728707) (lf 13577312605488242360368) (lf 86871082516496))) (node (node (node (lf 13355835527) (lf 98967321215016) (lf 13355835527) (lf 13355835527)) (lf 106114751766673) (lf 14027432081) (lf 139104127525053)) (node (node (lf 10537312403) (lf 16912449603) (lf 10537312403) (lf 10537312403)) (lf 16711622837) (lf 17114521759) (lf 3490077)) (node (lf 35736342732817) (lf 34638307647519) (lf 876643) (lf 3293533)) (node (lf 8560081976655523119240) (lf 127008023044231) (lf 1666398938913718322) (lf 86871887822876))) (node (node (node (lf 11342520453) (lf 12080144436) (lf 11342520453) (lf 11342520453)) (lf 12550840499) (lf 6241820755) (lf 141304359002361)) (node (node (lf 1212552) (lf 136353804124246) (lf 1212552) (lf 1212552)) (lf 1548349) (lf 1099008067021340836) (lf 3195179)) (node (lf 11611218085) (lf 7084410014100092207262) (lf 132507057627309) (lf 3441009)) (node (lf 1417261) (lf 1794253) (lf 9224480056518695862450) (lf 138548935098396)))) (node (node (node (node (lf 1597575) (lf 11275624488) (lf 1597575) (lf 1597575)) (lf 91277957943850287122137102) (lf 14832738445) (lf 141303956283577)) (node (node (lf 113809185431687) (lf 136351656640566) (lf 113809185431687) (lf 113809185431687)) (lf 1499191) (lf 68725718605909) (lf 9482770506747171700928)) (node (node (lf 18143888236565) (lf 138555109113976) (lf 18143888236565) (lf 18143888236565)) (lf 139100906021045) (lf 1908841) (lf 3522875)) (node (lf 127005338443943) (lf 9445602264933595545776) (lf 140203773452463) (lf 3416479))) (node (node (node (lf 13221666949) (lf 15436374118) (lf 13221666949) (lf 13221666949)) (lf 62126769446957) (lf 62127843434513) (lf 16980598971)) (node (node (lf 14161191059) (lf 14362001475) (lf 14161191059) (lf 14161191059)) (lf 136901614297269) (lf 2089179) (lf 3178761)) (node (lf 990895282651873428) (lf 35738356244535) (lf 1974505) (lf 3391829)) (node (lf 10920940892388331929608) (lf 13758931077) (lf 141303419347121) (lf 100065222246416))) (node (node (node (lf 22541129293831) (lf 13087604776) (lf 22541129293831) (lf 22541129293831)) (lf 132503030800529) (lf 16174948497) (lf 9445872513899808129212)) (node (node (lf 12147990677) (lf 14362001492) (lf 12147990677) (lf 12147990677)) (lf 16711622825) (lf 2105553) (lf 3293473)) (node (lf 319523) (lf 106115691405495) (lf 1925347) (lf 3342691)) (node (lf 385059) (lf 15637995657) (lf 2007251) (lf 98966515908636))) (node (node (node (lf 1384585) (lf 126455917625396) (lf 1384585) (lf 1384585)) (lf 12550824083) (lf 1761367) (lf 141304358969585)) (node (node (lf 12349243528) (lf 15772467302) (lf 12349243528) (lf 12349243528)) (lf 68723570860085) (lf 61029808365639) (lf 3326251)) (node (lf 12148121765) (lf 35738356260913) (lf 139104127393965) (lf 3359091)) (node (lf 7315365933) (lf 1925327) (lf 2072821) (lf 92369580261406))))) (node (node (node (node (node (lf 548869) (lf 13087522846) (lf 548869) (lf 548869)) (lf 12684992677) (lf 6241787981) (lf 16712130775)) (node (node (lf 9887797121271134789636) (lf 138550545711156) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1387141674136125460) (lf 23086153812) (lf 17249067201)) (node (node (lf 10404224882845128286226) (lf 16107044971) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738221912093) (lf 13208337187768711561254) (lf 3473717)) (node (lf 56628003282983) (lf 1441187619047702560) (lf 62129856897071) (lf 3252619))) (node (node (node (lf 4630618117) (lf 12885426211) (lf 4630618117) (lf 4630618117)) (lf 12819226791) (lf 7449747535) (lf 1121531563521933496)) (node (node (lf 44532435656713) (lf 12885590080) (lf 44532435656713) (lf 44532435656713)) (lf 11437260579116744491030) (lf 12839352759550854397980) (lf 3252619)) (node (lf 51129505521685) (lf 139101174472877) (lf 16175145191) (lf 3473729)) (node (lf 127005338427527) (lf 1597507) (lf 1974385) (lf 3383707))) (node (node (node (lf 1543626759) (lf 16107462768) (lf 1543626759) (lf 1543626759)) (lf 106114751783081) (lf 14027448465) (lf 2072701)) (node (node (lf 29139004465171) (lf 1925187) (lf 29139004465171) (lf 29139004465171)) (lf 136901614297257) (lf 2089167) (lf 3178773)) (node (lf 10551816850933027127318) (lf 69823350956087) (lf 16712081641) (lf 3473751)) (node (lf 101716168335497) (lf 12027736546106338197510) (lf 9445818464106941382832) (lf 117657408552976))) (node (node (node (lf 11342520455) (lf 15771959336) (lf 11342520455) (lf 11342520455)) (lf 8855301943827497320592) (lf 5704933395) (lf 210015244730478)) (node (node (lf 47832446984211) (lf 16643981396) (lf 47832446984211) (lf 47832446984211)) (lf 12819341499) (lf 15906709669) (lf 3227943)) (node (lf 1466531) (lf 140200686117047) (lf 13429734148749316948012) (lf 3539303)) (node (lf 1925293) (lf 127557309087880) (lf 2023603) (lf 10469670940)))) (node (node (node (node (lf 9518817198302440767492) (lf 10604077086) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906349229) (lf 14027432133) (lf 17114783927)) (node (node (lf 112711552966797) (lf 13087719478) (lf 112711552966797) (lf 112711552966797)) (lf 103916265447589) (lf 14832853147) (lf 17249050865)) (node (node (lf 102814874558611) (lf 16912449643) (lf 102814874558611) (lf 102814874558611)) (lf 68723570810925) (lf 127008828350631) (lf 3408183)) (node (lf 56628540203047) (lf 106115691421873) (lf 69826438291503) (lf 3449251))) (node (node (node (lf 10000343173) (lf 1335363) (lf 10000343173) (lf 10000343173)) (lf 16040452239) (lf 14027448463) (lf 8523849851)) (node (node (lf 936845489248256140) (lf 15772155968) (lf 936845489248256140) (lf 936845489248256140)) (lf 1107989974287311026) (lf 139103053766813) (lf 3326211)) (node (lf 85837127663781805736230924) (lf 139100905971869) (lf 136905372803303) (lf 3162443)) (node (lf 8486322024707295297670) (lf 811075) (lf 13577312605488510992432) (lf 3506559))) (node (node (node (lf 11208302727) (lf 16912769148) (lf 11208302727) (lf 11208302727)) (lf 132503030849681) (lf 16174948557) (lf 14020088513050138345532)) (node (node (lf 46732801122309) (lf 16107724912) (lf 46732801122309) (lf 46732801122309)) (lf 136902151184565) (lf 17114554527) (lf 3326231)) (node (lf 18144022470673) (lf 34638576148511) (lf 1925227) (lf 3391835)) (node (lf 128104984289417) (lf 14430036103) (lf 1007667) (lf 136349106503696))) (node (node (node (lf 9731907717) (lf 139649252048936) (lf 9731907717) (lf 9731907717)) (lf 3557187603) (lf 14430134419) (lf 1720444884832075838)) (node (node (lf 10256777031044682629126) (lf 14362173526) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12550824091) (lf 1062977070576468132) (lf 3457321)) (node (lf 29139809902597) (lf 140200551866551) (lf 16175177901) (lf 3162479)) (node (lf 1532067) (lf 12175328519692063703106) (lf 1859795) (lf 15771861020)))) (node (node (node (node (lf 1597573) (lf 138549069316126) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 15906480325) (lf 2039929)) (node (node (lf 25840603766799) (lf 12214689846) (lf 25840603766799) (lf 25840603766799)) (lf 9002839869819446395028) (lf 14698569883) (lf 141303956250817)) (node (node (lf 981886983818403986) (lf 136355548954736) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557187741) (lf 9076843046387410583718) (lf 3522871)) (node (lf 88859811120685952352403462) (lf 141300197728433) (lf 132507192058031) (lf 3219847))) (node (node (node (lf 11074117765) (lf 14362001443) (lf 11074117765) (lf 11074117765)) (lf 35737416622097) (lf 1695887) (lf 8523833403)) (node (node (lf 1543675923) (lf 139650862661696) (lf 1543675923) (lf 1543675923)) (lf 106115288719541) (lf 139103053652125) (lf 3514795)) (node (lf 121506572181645) (lf 9298023808194401632412) (lf 136904835915945) (lf 3342667)) (node (lf 10920688686960707141640) (lf 1859779) (lf 13577312604388730732592) (lf 9663963152))) (node (node (node (lf 13356032135) (lf 100066832859176) (lf 13356032135) (lf 13356032135)) (lf 132504104607917) (lf 132505178579089) (lf 9445872513900345131228)) (node (node (lf 12147925139) (lf 16913031292) (lf 12147925139) (lf 12147925139)) (lf 12953526441) (lf 1144034166482518174) (lf 3359007)) (node (lf 1297054836638056464) (lf 69823216672815) (lf 1007723) (lf 3318163)) (node (lf 8560118005452542083208) (lf 8486466157489704943750) (lf 2023669) (lf 10469269532))) (node (node (node (lf 11342585993) (lf 13087703092) (lf 11342585993) (lf 11342585993)) (lf 12148170899) (lf 51132995624981) (lf 141304359002353)) (node (node (lf 1507476) (lf 138552827412566) (lf 1507476) (lf 1507476)) (lf 35738222026805) (lf 1892455) (lf 3244331)) (node (lf 99517145063557) (lf 9371810785588751483038) (lf 16980484301) (lf 3457393)) (node (lf 3288703013) (lf 1925325) (lf 16980582645) (lf 139648446742556)))) (node (node (node (node (lf 1335443) (lf 12080021539) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 15906480269) (lf 141303956185273)) (node (node (lf 96217938927759) (lf 138550679928886) (lf 96217938927759) (lf 96217938927759)) (lf 1396149973036711974) (lf 68725718605853) (lf 3162371)) (node (node (lf 33537051025429) (lf 139654620758136) (lf 33537051025429) (lf 33537051025429)) (lf 139100906021021) (lf 66528037642343) (lf 3277117)) (node (lf 100616656707719) (lf 1153027620231151800) (lf 9372026984762366017742) (lf 3441021))) (node (node (node (lf 13221798021) (lf 1925155) (lf 13221798021) (lf 13221798021)) (lf 35737416572945) (lf 62127843418129) (lf 17114816731)) (node (node (lf 12013756563) (lf 14362894422) (lf 12013756563) (lf 12013756563)) (lf 106115288719529) (lf 1794207) (lf 3178765)) (node (lf 990895282651873420) (lf 35738356244511) (lf 16175145129) (lf 3490133)) (node (lf 10920940892388331913224) (lf 1613957) (lf 9445818464107210014928) (lf 105562780467216))) (node (node (node (lf 22541129293829) (lf 11274977320) (lf 22541129293829) (lf 22541129293829)) (lf 132504104607889) (lf 16174948497) (lf 9335178535360133824700)) (node (node (lf 12147925125) (lf 15435874388) (lf 12147925125) (lf 12147925125)) (lf 9150449853405433594024) (lf 17181671632) (lf 3178789)) (node (lf 417827) (lf 106115691405471) (lf 2056427) (lf 3359079)) (node (lf 10994736881380318609442) (lf 15637979273) (lf 2007219) (lf 100066027552796))) (node (node (node (lf 15944059559941) (lf 12080472116) (lf 15944059559941) (lf 15944059559941)) (lf 6863008549520194945170) (lf 5839052823) (lf 17249067257)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (lf 68723570860061) (lf 56631493189671) (lf 3457327)) (node (lf 12148056197) (lf 35738356260897) (lf 9298240007368015970476) (lf 3391859)) (node (lf 11879686309) (lf 1794243) (lf 16980549813) (lf 98966650126366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x248e0a88345070d 0x249644a851f1135 0xaae15585e70565 0xa4614885df0535) (w 0x19aa159c273055d 0x24a61ac89278c5e 0x24ae10382090271 0xd861b0836b03e5)) (q (w 0x242496c68709bd 0x176432e492f8832 0x1e9c3a1465d8cc2 0x1d0e3d3870c8cc3) (w 0x13d2498c79d0f35 0xa7a277c4ef0bb6 0x5c40ef8357030a 0x1a8435386df0dee))) (q (q (w 0x13d6007869f0d4a 0x24ce2f385f10a25 0x46249ac5830cd1 0x24de09d814105d2) (w 0x1c5433585cf0541 0x1d2435a86b70f56 0x12fc20146b58e8a 0x9ac15049398992)) (q (w 0x195a49ec0eb1277 0x1e9c3d2493f8c72 0x193433587991283 0x21624a2c62f1287) (w 0x24fa4a3c8b305ba 0x221a49fc5f70cea 0x22d24a4c8830ad6 0x195a4a5c68b0d32)))) (q (q (q (w 0xb5c07d494d8bc2 0xb441668858929f 0xd7c1b481f292a3 0xda60bc81d686bf) (w 0x254e3d287a70f11 0xb742a685f70c55 0x221442a88870d16 0x1c143c786d292ab)) (q (w 0x255e3ce87228da7 0x18a24acc2db128d 0x2564314c62b0bae 0x256e16c86288c57) (w 0x251c4ac82d710d5 0x1aec3be85d4928f 0x25662fb86208efb 0x257616882d510d5))) (q (q (w 0x1c124afc6750c41 0x1d0c38047058f1e 0x258e2a6862892c3 0x13aa39ec79d0e79) (w 0xf3428b49658ad6 0x25a64ab870292cf 0x18924b5c3cd0905 0xb74442496d8bee)) (q (w 0x19aa4aec95d10aa 0xb4c4b1496f868e 0x25ce3d3872092e3 0x1c824bac45907cd) (w 0x151c31449778e86 0x94612881f292f3 0x86610d8219053d 0xa2210dc45909bd))))) (q (q (q (q (w 0x181c47c497b84d6 0x1e9c3b9497d8c06 0x19724c0c75f12ff 0x1ab436649838ad6) (w 0x1ade35b86d48d5b 0x2152366c5f711cd 0x1b564a8887305ae 0xfbc37d87570e69)) (q (w 0x181c312495183be 0x15362a68626930b 0x1bf24c3c3cf0045 0x217a37ec1df0d62) (w 0x120a4a7c8a7129e 0x26261e786270bba 0x262e381879d0f15 0xaba4c6c60f055d))) (q (q (w 0x17fc32d498f84f6 0x18f40f94991865e 0x215416288709327 0xb4415d8856932b) (w 0x103c1f34995932a 0x1ac4367499787ca 0x26660ff81f28d9f 0x8a4cdc79d0e05)) (q (w 0x225a469c84b11a6 0x19724cec865058a 0x268625b899f8ae2 0x268e39f87590e11) (w 0xa524d2c27b0045 0x66415549a7865e 0xdbe1b781f29353 0xe2c4b9c9730f49)))) (q (q (q (w 0x1cfe3ac873e9357 0x120a4c3c3b3130d 0x5940eb49ad8be6 0x1e3c3c649af82c6) (w 0x18644d9c7251363 0x7ca4dbc38b136b 0x1e9c3af49b9840a 0x26f62b585be9377)) (q (w 0x26fe2f285f30561 0x77a4e0c0bb0299 0x180c31246fb8df6 0x271606a80f49387) (w 0x26423d2c97f0f49 0x10cc2d2497f896a 0xf444d282b09323 0x100a4d2c1a10c26))) (q (q (w 0x137c218848d082a 0x27262ef8656938f 0x160c35d875f0a05 0x1d7e06e80fc8d77) (w 0x201e3fd88070045 0x59c41286150561 0x17fc4d349cb82ca 0x96c0ec49a784e6)) (q (w 0xca41d249cd8a96 0x27464bb8386939f 0x1e7a4e9c03b09e1 0x1e3c3cf47058e0a) (w 0x2756382864c8f3f 0x3ea4ebc07901e9 0x19c432249d980f2 0x19c60f681eb0926)))))) (q (q (q (q (q (w 0x193414f87430f31 0x13aa4edc62f068e 0x21e24eec40f0826 0xb5443849df85aa) (w 0xd1c14f49e18592 0x27962fc862693c7 0x27461a389d1053d 0xe1c4abc9570f35)) (q (w 0x27a606d80fc93cf 0x1d2a4f5c4170afd 0x27b638b84810d72 0xa12321c6430be9) (w 0x174c14349ef93aa 0x27ce0b584ec93e3 0x1c423a2c78f0e89 0xa7c388c7ab0f1e))) (q (q (w 0x1e1c35249f58cd6 0x15fa4fbc00f0dee 0x27e627584f10416 0x1bb24fdc32d03e5) (w 0xc744fd46ed8f1e 0x1acc3cd864c93f7 0x27fe135828493fb 0x13b2500c57709d5)) (q (w 0x18f42fa4a038aee 0x9ac14f4a0584fa 0xc7c19881f2940f 0x28260bc84ec863f) (w 0x30a357c6b10d5d 0x16f44f546b184ee 0x13b40ed84f1040a 0x17d22dec2d302f2)))) (q (q (q (w 0x81c0f9463f8c7e 0xacc14b829506da 0x1d643a449eb84e6 0x282e03783e88e93) (w 0x1922506c27903e5 0xd1c50346498c5e 0x28461a389f4941f 0x1932509c63b0be9)) (q (w 0xd741cf4a158c5e 0x28663cc864c942f 0xe1a50dc5f90c41 0x287e1438a1d92d2) (w 0x28862e382050b7d 0x6aa511c5f90c45 0x7ca512c21f0386 0x255c32546418c82))) (q (q (w 0x28a62b2864a944f 0x3a515c5a90c95 0x13aa352c6a70d4a 0x87c1ce46a78bf2) (w 0xfc0c04a2d844e 0x69450682ae945f 0x9cc1494a3182ca 0x1bc635c86f09467)) (q (w 0xa7c38bc6b90e2d 0x28de0ce81f2946b 0x77a35cc6b90e15 0x1bdc0ef470b93ee) (w 0x27de2e8829e8def 0x7ca398c73107dd 0xc6c0f94a39862a 0x255c3284a3b8656))))) (q (q (q (q (w 0x1dde3bc8776947b 0xa52502c46f1409 0x25844f14a3f840e 0x9fe05f827e9483) (w 0x13b2521c2bd0565 0x173c3354a458af2 0x1a8434f800e948f 0x1a863bc86ee8d3f)) (q (w 0xa92320c55f0c81 0x18e433946ef868a 0x28960b28a249493 0x1932525c26b0545) (w 0x1e6c526c2870b9e 0x30a359c6b30e06 0x173c14347038212 0x1e843848a4c8f37))) (q (q (w 0x1b603680ac8f43 0x1c3638687a70dd5 0xa12527c345140d 0xbbc2fa4a1d943a) (w 0xc3c3254a5185e2 0x19c42fa4a538aca 0x295617483348ce3 0x3f2051c2290145)) (q (w 0x17ec3134a5780fa 0xc8451c4a5985aa 0x296e10383369473 0xa1a52ec17f052d) (w 0x25dc1524a5f92c2 0x143450d4a618716 0x181450d4a638c0a 0xc42bd818094cb)))) (q (q (q (w 0xeec1f486a709e2 0xb7414085f9089a 0x28bc2764a678c4e 0x784533857f13f2) (w 0x189c16482dd0356 0x1a2c48a805702ca 0x18142fc82810d2a 0x28be531850f0a1a)) (q (w 0x14345178a591111 0xb244f24a2f8c0a 0x298c33f8a2e94cf 0x298e1a6866a945f) (w 0x29a62e384130b81 0x18a2535c2290149 0x29be34c8a6d8a82 0x179c32c84e70525))) (q (q (w 0x17ec31486250bc2 0x17b40ff829294e3 0x199a539c2050cb2 0x4144a84a758b06) (w 0x1e942da41058206 0x29e63c787aa94ef 0x29ee0f081e506ed 0x181429484e50a2d)) (q (w 0x29fe2ce81f294fb 0x2a062fd86991309 0x2a0e30a846f0905 0x2a1619189111471) (w 0xc5e18b832503e5 0x168a543c0570561 0x163c4a84a898866 0x2604281458d8b1a))))))) (q (q (q (q (q (q (w 0x139428949818b5e 0x2a3629a86269517 0x1d8c2d7878f0ee9 0x2a3e11381ac8eeb) (w 0x2a462f989bf055e 0x1d8c3c787ab0ccd 0x160c317818b0a12 0x1dd63ba85049527)) (q (w 0x2a3a54ac04f01f5 0x120c15882af150e 0x297606f8a5c950f 0xa9c547c5d30901) (w 0x2792153c7130e8e 0x9341d147478c12 0xe941b18316952f 0xc5c50b4a998746))) (q (q (w 0x2a6412b824d03e6 0x2a6e2e58502942f 0xa9a54ec4a30c99 0x45a153c35901d6) (w 0x137a54fc14d097e 0x1d8a550c4b1089a 0x24e43ff4a7994f2 0xd7a49cc8771102)) (q (w 0x2a8e1cf83a504ae 0x2a1a3b2c7790ec9 0x12cc26f4a879396 0x27a603989e8954b) (w 0x40404a80970e15 0x53c0a3814b0206 0x52e19d8926812b 0xac24d1c9a308f5)))) (q (q (q (w 0x3da286c4830a1a 0x2792553c0fb005e 0x18a2554c6050a52 0x296a555c6950a5e) (w 0x296e14b829505ce 0x7ca556c21f0745 0xe941ae836304ae 0x1e7c3c64aaf873e)) (q (w 0x7ca3cfc64d0f1b 0x42c1794ab186ba 0x2ace1dc83e285e7 0x2ad630783670559) (w 0x237a55bc56b0cb1 0x266255cc8e50b06 0x14428b49998442 0xa6c13a89989577))) (q (q (w 0xa4a14dc3a5052a 0x146a55ec5db0be2 0x8941d14abf8c22 0xe8c11286729583) (w 0x1abc0074ac386c2 0x4bc04081048d5f 0x1712082c14f025a 0x8b612683a3045a)) (q (w 0x139429386110a2d 0x2b1e1268a38958b 0x2b261b18aad0559 0x28e2565c48511e1) (w 0x2b361d283a306c6 0x2b3e48d82430fa5 0x2c2568c17f0521 0xb9c1bb4ad38136))))) (q (q (q (q (w 0x2b5e29e85c895ab 0xdba56cc34d1289 0x8ac156436f86e6 0x183c31c83730ce6) (w 0xacc11382b086e7 0x25cc3364adb84e6 0x2b7e2c1838915bb 0x178431e8adb03e5)) (q (w 0xacc56d8ad495c3 0x2b8e1e883e695ab 0x120251fca3f052d 0x16ba3d7c7af0e92) (w 0x8fc3e64ae58b06 0x128c56c4ae78482 0x1cac3944ae98616 0xe261a683888e53))) (q (q (w 0x2b52575c21f0555 0x9cc14a8adb13d6 0xd9c30782b293d7 0x9cc1b989fa95ab) (w 0x2bb6320867286e7 0x2bbe47f82430f91 0x2bc63e2824311c9 0x2bce22c853107cd)) (q (w 0xe8a05ec0bd0be9 0x14ec311435f86be 0x1d8e3c7876295eb 0x7ca3c7c29d1395) (w 0x19624e5c3270632 0x7ac19c4af78bfa 0x894524433983c2 0x13942884af99396)))) (q (q (q (w 0xd8c57583a295f7 0x2bf612188b095d7 0x19a236dc72b0db5 0xf445794aff8c5e) (w 0x2c0e3178a629603 0x26ae581834d1355 0x2c1640b80eb113d 0x2b1e5668ac7155d)) (q (w 0xc8619082570749 0x195c566c5e909e5 0x17b42ac8658960f 0xc8c1cf82950536) (w 0x203407588948537 0xe601c892e9613 0x28a497c05314d5 0x157c322405380a6))) (q (q (w 0x16962ad85a48147 0xf5a2cfc55b0b3d 0x156c2d043d78766 0x11ce1da84728b43) (w 0x6ba0d5c1650355 0x5940d641af82ca 0x168e2ad85a2835b 0x6022bfc5590afd)) (q (w 0x156c4c8418182c6 0x26463048a428c8b 0x2b5213fc2ef04fd 0x58c4cc4a43856e) (w 0x29ae2ad8a889333 0x15a2544c69512f1 0x15442b345698aa2 0x64e0ae81928acf)))))) (q (q (q (q (q (w 0x6520cbc15d032d 0xeac1e3419582ba 0x16462a98590878f 0x5c2271c55509c5) (w 0xb343af417182b6 0x1d7e2fe8a028aab 0x2a32501c5fd1489 0x185c3154a458c0a)) (q (w 0x1bbe07586ee8c57 0x29ca546c5fd160d 0xec44e34a73865a 0x28c63098a30938f) (w 0x2692548c5e51521 0xe5c57c49a58766 0x16362a9858c872f 0x2a1a2dec5fb0b79))) (q (q (w 0x14845494a87853a 0x13d60ad84f49527 0x3a355c6ab001d 0x1aa400746a38d46) (w 0x2e636280b8801f 0x77a354c6f303bd 0x1be40ef46c58dea 0x87637f821c83bf)) (q (w 0xb92379c71905c9 0x1c7417246f58e36 0x1be639783ee85cb 0xfba37fc73307dd) (w 0x1cdc1f747198e6a 0x122e3a7848a87df 0x138a38dc75b09c5 0x1dfc2ea44e38eba)))) (q (q (q (w 0x1cbe3c285d48e3b 0x1752399c7830ba9 0x1e9c36b45d58f02 0x2e63d380b88daf) (w 0x1bd2379c7a70de5 0x1e7424546f58f3a 0x1c763ce871c8917 0x872361c7790d85)) (q (w 0x1d6436c421d8ef2 0xb9639582e48db3 0x1aa2395c7950edd 0x1e5437c46a98f2a) (w 0x1a8e3cb86a28df3 0x1b22362c7970d89 0x1e1c37046c98f0e 0x1b9e3c386e68dc3))) (q (q (w 0x3a38dc7870e35 0x1dc40ef400f8ee2 0x1bfe3b886fe83bf 0x1b42360c7570d81) (w 0x1d5c36e46d18eae 0x1cd63ab87388dbb 0x1aaa39bc7570ea9 0x1d5c38c46ab8eae)) (q (w 0x1ce646580228e33 0x8a1fcc3f90045 0xec401143b5876a 0x1d3e41680228763) (w 0x8a3aac8c90045 0xecc01143a7874e 0xede1db80228767 0x8a1f9c3f30045))))) (q (q (q (q (w 0x217401143ff87fe 0x1d6645d80228eaf 0x8a3adc8a50045 0x236c011475d91ae) (w 0x1dc646780228edf 0x8a3bcc8bf0045 0x230c011477f911e 0x1e0e43b80228f03)) (q (w 0x8a3c2c7c30045 0x8420140238fca 0x1e1e41884028043 0x100a00bc0170805) (w 0x210c3c3401d803a 0x1ce642187388807 0x1d3a13fc16704fd 0x21043aa474f82b2))) (q (q (w 0xe9e41783a68eab 0x138a1dbc169076d 0x58438d44e382c2 0x1d5e40e87568e37) (w 0x1d6a3acc8350eb1 0x213c3ae475b9052 0x1dbe429876e8ebb 0x1de23b8c8470ee1)) (q (w 0x20943bf47799072 0x1e0641e87808eff 0x1e123c1c8210f05 0x1f6401147858f72) (w 0x1e1e2ff8a728047 0xe5a3caca310555 0x150c2de4397871e 0x1e5e30a8a868b7b)))) (q (q (q (w 0xe0a3cec9b50719 0xd1449e87a792ee 0x1f0e1a689b68f73 0x1fd23f2c0691601) (w 0x1c2a412c303060a 0x5bc416c26f04da 0x234a418c28b050e 0x243400b801d0042)) (q (w 0x11641df83e89083 0x1acc391485d8a7a 0xc0c251838d10ef 0x3ac150488f819a) (w 0x184c28b48a5868a 0xa8245fc1a11177 0x24a4461c7b10e2e 0x2326075826b06b2))) (q (q (w 0x15b4465c4530b7d 0x12f4263801c919f 0x236e1ac893c91af 0x9ac30c898b050d) (w 0x26361b7898c9317 0x1e72518c9b3070d 0x28c430c4a738606 0xf9a543c34d1463)) (q (w 0x21f256ac4590a96 0x228257cc8830b06 0x26da580c34d068a 0x26d44914b07848a) (w 0x9cc0bb8296936b 0xc2c3ee41778bfe 0x40405c4b0b860a 0xc0c3dc40b984de)))))))) (q (q (q (q (q (q (q (w 0x9ac52f893c8203 0xe8a52fc3450f73 0xdae4e5839706d6 0xe7c12582551561) (w 0xd8c1d14255874a 0x9544e5824b072f 0xdae1b5839e8497 0xa4a558c5810cd1)) (q (w 0x8144c94b0d8076 0x1c2a102c65d0cb6 0xe32385c187031a 0x154c2d749938482) (w 0x56c0dc4b0f8aa2 0x11bc0614b1182ba 0x3640848b1384ee 0x1c643b5856881b3))) (q (q (w 0x2c5e13882a0962b 0x77e18981df0e3d 0x1d6a189c18b0a0d 0x1c7e00b801d0042) (w 0x1dba58cc1890545 0x2c6e48a8017003a 0x226044806f0165 0xaba569c06515a5)) (q (w 0xd4c3354b1d856e 0x155c325890e86a7 0x18cc3264b1f8aa2 0x234a17fc2ff1643) (w 0x19a2044c08915a6 0xa7a569c213042a 0x56c0dd4b238426 0xbe45904b2582ba)))) (q (q (q (w 0x2c9e2c985c69643 0xadc2ff83231465 0x155c2a986669653 0x2cb631b866a9657) (w 0xf342884b2f8682 0x2cce1a083869663 0xec258ec2731639 0xa40dd4b35807e)) (q (w 0x2ce62ff88e8966f 0x2a1258ec6151639 0x2cd2542c323109e 0x22bc38f4b3582c6) (w 0x2cee1a4838a8e3f 0x1e4259ec6370cd1 0x841d94b3f8eca 0x2cce17c8b329683))) (q (q (w 0x8400b801d0ef1 0xf3c2414b4391e2 0x2d1e3948386968b 0xe2a5a4cb2f12a1) (w 0x18f432f4add95ba 0x2d3653c866c9697 0x250415085cf12dd 0xd845764b4f8e86)) (q (w 0x2d463428257049a 0x21025a9c9410cd5 0x279c50a4b558c76 0x19625abc34713cf) (w 0x7459a4b598c7a 0x289e5138386966b 0x2c6e48a80211635 0x2d6e12b824d03e5))))) (q (q (q (q (w 0x2d760b381630525 0x2d061e483cf1681 0x2424010801d0ee1 0x1c843a182a096bf) (w 0x159451e838c96c3 0x1941f34a3d8612 0x59c509840296c7 0x2d3a509c3b70766)) (q (w 0x1bc1f34b4f868e 0x8ac0d5406f88ba 0xf9a5b2c5170a22 0xf825b3c06508ba) (w 0x2bf25b4c3e70066 0x62c5304afd847e 0x2c36586829496d7 0x199a5b6c18b0371))) (q (q (w 0x22c0a04b6f8c5e 0x93c04f80ae96e3 0x180c33e8620813f 0x2dd621685a296e7) (w 0xa7a11bc2371675 0x140a59dc343031e 0x14125bbc427084a 0x28bc2894b798b02)) (q (w 0x180c3318a2f8a22 0x2df6182864a96f7 0x19ca5bfc71d0f51 0x25b25c0c6030b42) (w 0x1e407e496d8d16 0x270e33f89c29707 0xd420e81370125 0x4de05680b10406)))) (q (q (q (w 0x1d5a5c2c43107ad 0x3dc07d80d700d2 0x2e261e68a82970f 0x2e2e03980df01f9) (w 0x17fc14d4b87970e 0x21525c6c6930537 0x18244b64b87970e 0xd9c307836a971f)) (q (w 0x272c5ad839686d7 0x2d42557caaf0632 0x45a5a8c60b0b26 0x13c55d4b9185d2) (w 0x2e4e2b685c89577 0x1ea25cac5f91385 0xdaa4fec62f13fa 0x19ec524436b8cf6))) (q (q (w 0x2abe3488aae8cf7 0x2e5e2fb868d0c49 0xc5a5ccc9bf0905 0x2792192c3251586) (w 0x160c3364ac38a82 0xc841b0839e9737 0x2e7e1e08510973b 0x13c25d0c3d707c5)) (q (w 0x13b25d1c5d70bc6 0x13b22b7c56f02fa 0x13943534ba589ca 0x6a453e4ba78a52) (w 0x25343448af49753 0x16b24a6c5f90ad6 0x3fc09647a58f4a 0x2eae22c85c895eb)))))) (q (q (q (q (q (w 0x250a091c123028d 0x250e31784a30622 0x2eb60ae815f053d 0x2ebe2fc84e50be9) (w 0x21d25d8c2db1145 0x1ad42404bb385aa 0x2ede2a08620976b 0x28ac3344bb98bee)) (q (w 0x1c8c3d48799070a 0x9ac182871d0efa 0xd1c31783af075a 0x3ac3d78b029457) (w 0x3da3d7c3ad0756 0x121445c4bbb8176 0xa625dfc8bd177b 0xf2c2884bc182fe))) (q (q (w 0x166e305859b1787 0xe9c08b82ef1781 0xc143be8a189783 0x28661d783ad04d6) (w 0x5c5e2c08d126d 0x36c46383a70226 0x13041d384c50226 0x2f263088b30978f)) (q (w 0x148c2c088c109ca 0x54c3e18add0a3a 0x1f04262823f100a 0x1f403c834710b6) (w 0x2ec26180f511b2 0xeac5da4bcb978e 0xb7a5dac0eb075a 0x2f3607a80f700fa)))) (q (q (q (w 0x2f3e2b585fd0cad 0x2f2c5df4bd18c72 0x2f2e44688a3092a 0x2f4e24284c31179) (w 0x2f560108017074d 0x2f5e46384110892 0x2f025eccbd31171 0x268c1434b919722)) (q (w 0x9ac06683031347 0x2e425e0c3a9075a 0x1f8c5e088750c02 0x22f41e48b689723) (w 0x2f6e30c84850a3a 0x1aa4579858f1181 0x22f436383c900e6 0x19a424280d10612))) (q (q (w 0x250423d8b210c9a 0x1e2c3c4873d1262 0x5c3178a1917b6 0x46c25a84b311aa) (w 0xeb446383a71722 0x3400388c51056 0x23641a3849b0752 0x2852003cbd717b2)) (q (w 0x12cc46a87e30616 0x22f426080210962 0x126c4638931090a 0x279c0aa87c0801b) (w 0x1f8c1f4830b00f2 0x12c4259841511aa 0x147445e84c10042 0x343c58619090a))))) (q (q (q (q (w 0x23641a388b9000e 0x126c4638bd717b2 0x125444688a31796 0x34603e80f4800f) (w 0x20ae30c852510b6 0x1e2c0068bd311b1 0x1cc07a400d9056 0x34462c3a71057)) (q (w 0x12544518bcb1172 0x21d2003c007119a 0x1f8c45c80df1782 0x1c05d8133074e) (w 0x22344518bcb0936 0x12c42648016800f 0xa1c18888d5001b 0x37c35c887504d6))) (q (q (w 0xe9c08987e30e82 0x31405d813308f6 0x126c1d483ad118e 0x22f2462c8c513cf) (w 0x130445e4a19890a 0x231c0108b91890a 0x3341434bc19172 0x23543f183111797)) (q (w 0x1ae45e084b10966 0x1d0613588b90e82 0x33401084b30fc5 0x231c3a0847b1722) (w 0x22e424d83a9075a 0x21d416680f68e83 0x22e44f388c50e82 0x1d064468495000e)))) (q (q (q (w 0x2d92462c6110905 0x279e30883cd09ca 0x216c28e85231182 0x2f5e194865c9783) (w 0x25aa5ecc2d714ad 0xeac189496b8c22 0x1cc1da4313875e 0x23542fe85f508de)) (q (w 0x184426188d90c5e 0x2f0418988c109ca 0x18b407a8485117a 0x9fc42d826b0e3a) (w 0x3dc16682d710ea 0x26ec1d783ad105e 0x1e2c44688b90f12 0x13140894bdb800e))) (q (q (w 0x121406d88bd17bb 0x22e45ed80bb074e 0x2f0430c4bdb892a 0x12545e380bb17b2) (w 0x2efc5ed8741000e 0x1d062958b64800f 0x15325e3c5770cbd 0x36c415454d85ba)) (q (w 0x50401680f49057 0xf3428c4bd981b6 0x2f7e29d88cc97b7 0x137c2648413002d) (w 0x2a325f0c68b0827 0x5c07a840f0062 0x4c45f084df0992 0xba408c8117096a))))))) (q (q (q (q (q (q (w 0x462098c68b118e 0x197432d863d0826 0x1a2c2fb88c7096a 0x3432d44138262) (w 0x104c08b811305e2 0x1254463868b0262 0xe9c00388d10bee 0x45e1e48482801b)) (q (w 0x1a3417582db073d 0xe9411089b88263 0xb6c463882f073e 0x17dc34686590262) (w 0x12c42fb8bc68263 0x26e616a82948827 0x20125e3c54716e5 0x4b25f0c1510992))) (q (q (w 0xc0c06682870da6 0x2f844dc887504d6 0x126c25a87e31172 0x17dc05d80bf01fe) (w 0x1b4c345865a8da7 0x228c20980210bee 0xa1a098c8c70262 0x334209c77d0e02)) (q (w 0xebc1d6826b0606 0x1b4c4dc88748da7 0x20125f0c5f71172 0x2f843f18109176a) (w 0x2fe1a380bb017e 0x12c45dac5770cb9 0x22f4260802117c3 0x2364463868b017e)))) (q (q (q (w 0x2e5e16d8b96817f 0x2e5a5f1c2cf0529 0x18e405f88a30bc2 0xb6c4c240bf8c5a) (w 0x24f25f2c5f7172f 0x2fc0984be78e2e 0x4c616d80f6817f 0x18825f4c54310b5)) (q (w 0x11ea5f5c5350c0a 0x195c39f8bed8936 0xa1c316868b0e12 0xeb445c80cd0da6) (w 0x9ac17a85f70752 0x268a369c2d510ea 0xea61d483ad019a 0xb54199820f0da5))) (q (q (w 0xba408487e31776 0x27b445246d39146 0x3ac197887504d6 0xeac3698805022a) (w 0x45645182e9075a 0xf74369c68b0c41 0x120c05d85f701ea 0x45445e80c10c0e)) (q (w 0x3405f80bb0262 0x1c4688495111a 0x2fe189885a801b 0x2fa08acb61070d) (w 0x2e5a05fc51d0a92 0x31407a49a38bf2 0x2fbe11f838a9777 0x25ba4dcc5fb1371))))) (q (q (q (q (w 0x1a643144bf18c5e 0x27b449e4bf385b6 0x201445e834501d6 0xeb41d584cb0986) (w 0x18bc5bf8bf097eb 0xebc1d68bf511b2 0x17e45db4bf584d6 0x2fde301867f176f)) (q (w 0xb545fccbf510e9 0x2ff653c850297f7 0xebc1d58583126a 0x2ffc55488c097ff) (w 0x3ea600c8d50c5e 0x148442d8c0380fa 0x2fec6008aa91182 0x23541a3800711a2))) (q (q (w 0x2302600c88d001a 0x1a545558629017e 0x1eac3b18c01119a 0x23545fd862f12de) (w 0x223400388d1001a 0x270c2fd8bf8817f 0x22345fd80bf11b2 0x1c468800d11aa)) (q (w 0x2fee16d8b94817f 0xeac2c18bfd14e9 0x23045ef862f075e 0x1a6416d86250c0a) (w 0x23642fc8bf30a3a 0x234405f88a317f6 0x1e00688d5000e 0x36302852f0c41)))) (q (q (q (w 0x1cca05fc5290c41 0x18bc1d783ad04d6 0x2f7e29488c08e67 0x300633f86030c41) (w 0x181c602c2dd0c4d 0x30262908bfe980f 0x302e3038a5917f1 0x228c30382db1311)) (q (w 0x2d3428149899816 0x228c46c8583068e 0x1a243468675119a 0x2334290885a8ceb) (w 0xebc1d586748d1b 0x19d416e868c8ceb 0x17dc31086270d12 0x1c446898911aa))) (q (q (w 0x7233ac5410c0e 0x265c241842b08da 0x1a36027860707ce 0x181c4c4c6950c41) (w 0x30362b584ec9817 0xf54272868d0a2d 0x231c2a086751182 0x51a33ac607000e)) (q (w 0x992607c34502a6 0x228c1cf83a105b2 0x137c22a87c1181e 0x19cc3a585930db6) (w 0xba417882eb0902 0x12cc07581e503d6 0x235c40281190226 0x231c1d584950996)))))) (q (q (q (q (q (w 0x181400c80ff075a 0x22f4003888d0cfe 0x17e405f42d98cea 0x15ec0c040bf8c0a) (w 0x125c2394c1189e2 0x125e16a8aa888e7 0x23344518a2b10ea 0x1a2c34a869911aa)) (q (w 0x223416c80bf11b2 0xa3e14784ec85b3 0x125421584530039 0xbac5c04c1389be) (w 0x46426b81eb05e2 0x137c60984950856 0x2f8a5c0c8c70032 0x1ccc45188750bf6))) (q (q (w 0x120446c87490f5e 0x4cc25988d511ae 0x44c17782e9096a 0xeac5c0848f0232) (w 0x3ac00c83ad118e 0x228a089c8bd100a 0x1a6446c88d50f5e 0x2014089867f0d16)) (q (w 0x178c2de4113917a 0x147403582d30c4e 0x30245ff85fb10b6 0x18bc515834710ea) (w 0x236446a88cd1146 0x19fc34586950d32 0xb54544406b918e 0x25c442d8c09119a)))) (q (q (q (w 0x4ce5fc83470c5e 0x216a177c54717e5 0x140c0c5851d12b6 0xbbc46685830a16) (w 0xeac13585d50eca 0xbbe31783af075a 0xbbc43a82cf14d9 0x278a099c1331146)) (q (w 0x173c177c7670e2e 0xeac2c18c090a16 0x123e1a3818b075e 0x132455084950039) (w 0x44c463813311aa 0x19d416c88c100d6 0x2362035c88d000e 0x1c089806b0996))) (q (q (w 0x1ae16c888d0cea 0xa1a089c18b13e9 0xc0c143413384d6 0x142e1e7899685b3) (w 0x23422eac3d107c9 0x1cce0358675977a 0x2d123d7c49517b9 0x15dc32f85d70bba)) (q (w 0x7425a82e905e2 0x131426087af0232 0x22f400c88c7092a 0x1c72178c0070e66) (w 0x37443a473384d6 0x6407a8bf50f5e 0x234446a8bbf00d2 0x2234003806b05e2))))) (q (q (q (q (w 0x235e25d801c8f5f 0x14741e784c1132e 0x1e2c2428619117a 0x2f4c46c862f0e3a) (w 0x231c2aa887504d6 0x22e403483af075a 0x3d416680e08aab 0x1a42aa895b81f6)) (q (w 0x1ebc45180110032 0x1ac46882f111aa 0xf8a003c88d000e 0xbc6226806b8776) (w 0xfa4028807d1781 0x35c589455587c2 0x235e26088d68f5f 0x2d624b8c01d17a9))) (q (q (w 0x231c4b84b138ad6 0x2d163c4861892e3 0x235a5acc07310b9 0xbc603483cf05e2) (w 0x235e45c88c71432 0x18625c0c2110afd 0x230442d8313167e 0x2cfe28e852b0a8a)) (q (w 0x110c1f183c91431 0x2ef425d8970977b 0x2ef645c8a191172 0x2ef42268b3f07d1) (w 0x1ebc50c4b3f911a 0x22e459f83bf074e 0x2efa50cc8d7000e 0x286403983a70f5e)))) (q (q (q (w 0x13c2003c00711ae 0xb345c648d789ca 0x2cfe02d80f49433 0x25c255bc5fd156d) (w 0x2f4e25d8bbd8982 0x25c25eac3470709 0xea25eec4c9097e 0x23543f183a98622)) (q (w 0x2f8e24d84b10966 0x1f8c2568b9112e1 0x2f8c24d88d50752 0x2ef21d4c26b1172) (w 0x22f45f183a90956 0xea613588b9090a 0x1f8e07589ed11b5 0xeb43178b7f1251))) (q (q (w 0x2f4c45e49ed875e 0x2f6a5bfc8b9090a 0x160c46085390c22 0x1a4c34782df119a) (w 0x60c2c084df01f6 0x1c5c4a08a070cda 0x185c30c87930f12 0x20144f688d506b2)) (q (w 0x130c46c826b098a 0x2dfc2268485117a 0x1c43a83a91172 0xeec2aa4007911a) (w 0x121445e80070a3a 0x1e45c8b7f089a 0x1e2446089bb0625 0x2f04237861912d6))))))))) (q (q (q (q (q (q (q (q (w 0x1a4039885b074e 0x22f4446800700fa 0xf5a003c8b9090a 0xfa41f0860700d2) (w 0xb54522854114b2 0x9ac5f143a98bf6 0x105445c83a910ea 0xeec1d4455587e2)) (q (w 0x28ac45143a987e2 0x1a6446c88d5119a 0x27b633f868b0d2a 0x15541d4887509be) (w 0x15561848a288753 0x1c46883a91119 0x9ac1a382a08753 0x1c53288d09453))) (q (q (w 0x216c2478bb094cb 0x223431482dd091f 0x2994460800711a2 0x299430188d894cb) (w 0x1c46885f90c42 0x293c265880494cb 0xb6c43a888d1146 0x62c18987670e2e)) (q (w 0x14742fc89c305aa 0x223400388d114ca 0x234453288d917d2 0x150c4684313800e) (w 0x23442478a65000e 0x123e4468313000e 0x62c1538bdd1009 0x258c42d42a78756)))) (q (q (q (w 0x123c4c288bd054e 0xc4c2c185030eca 0x22341d783ab0bf2 0x14741d4800711a2) (w 0x23445328bdf14ca 0x1f8c40242a7800e 0x12f425f831391b2 0xc4a247c3ad0756)) (q (w 0x123c4b884c9098e 0x2f4c45e83ad0756 0x1c46883a91766 0xa9c4668979111a) (w 0x15fa153c00711a2 0x13b41498313841e 0x5e431385e30bce 0x302428e885b05a6))) (q (q (w 0x235431788cd17fe 0x125c46042d38bf6 0x27b443a834705a6 0x19fc46c86991146) (w 0x1a2c44683a90d2a 0xa9e00388d1054e 0x2eba169c68b1771 0x62c13488c10c0a)) (q (w 0x1d2c38b82a50542 0x201407583590902 0x12f424984bf11b2 0x10ac45e89710922) (w 0x22341d683ab17a6 0xea6153800711a2 0x258a1d6c5370c4d 0x216c26e848f85ba))))) (q (q (q (q (w 0xa9c00388d10752 0x280a003c2a7089a 0x9042da42a783fe 0x124618282848753) (w 0x124e53e868d16c9 0x124a346c46f12d5 0x124e29a83cd0c0e 0x16c5dd474b89ca)) (q (w 0x21d604580b28fc7 0xcbc4c1445788ae 0x16662cc85c0911b 0x3d22e0c3cb07cd) (w 0xcec15a48d580d2 0x2f4c22683e892e3 0x27b60c181bc92f3 0x2364532c1530f85))) (q (q (w 0x8fc26284c3100a 0x1e5c29182c11146 0x9ec237896b1182 0x1a442d87c1074e) (w 0x23444bc807d00f2 0xe9e003861514ce 0xe9e1d3807312f1 0x22f400382c90ce9)) (q (w 0x11641f44675874e 0x201603480fa8f83 0x23421d3c3a7177d 0x1c33a83a70e8e) (w 0x236233ac541074f 0x186426187890d76 0x147446083af0756 0xe9c295853d119a)))) (q (q (q (w 0x23445df867511a2 0x15842db43a78cea 0x1a3c4c146758cbe 0x1d1e30a82b48d77) (w 0x18e42b586770cad 0x1f41f446778bfa 0x23060d082b09147 0x185402780511731)) (q (w 0xe9c1dd8bd2919b 0x17e446848d9977e 0xf7c07d497991b2 0xe9c4bc862707bf) (w 0x236446882c90c12 0x150453343a7800e 0x182453348d98c12 0x9cc300829692f3))) (q (q (w 0x5e406b829694cf 0x8240c04b7f8c02 0x11c408880c29723 0xae40bc8a66975f) (w 0x5c010875894cf 0x1d625d8c8e3003a 0x1d625d9c0d701be 0x168a5dcc0d501b6)) (q (w 0x9d41494bbd844a 0x91c1284bbf82f2 0x2f0630982ac84a3 0x25425e9c60b0a21) (w 0x6025edc35106ae 0x1a9c1038bdd807e 0x195c2f48bdf89da 0x2f8e344856b1306)))))) (q (q (q (q (q (w 0x2d2e0f9831f1695 0x2fa606480cf0d5d 0x2fd6221844d0039 0x2d7e484801716bd) (w 0x2fe602982c10555 0x2ffe01d802f03a1 0xa6a416c82d050d 0x2c640b84c0981ae)) (q (w 0x1bdc35586e101da 0x17b45644c138df6 0x1a1c1cf8317064a 0xc9630782c106ce) (w 0x30560f081eb0669 0x1242212c425078d 0x3da248c15b02be 0x2cfc0db4c178592))) (q (q (w 0x9044f187130d42 0xb74164881b1046 0x3dc0ad815f02ba 0x1a5433f884510a2) (w 0x4c60628131104e 0x1d0c60cc7210709 0x18242fd86249837 0x14ec42242bd857a)) (q (w 0x29d453c8506983b 0x120c2a583c1108a 0x14740b0815d0f2e 0x19aa53cc83b0c2a) (w 0x29e4230871d0f52 0xcec295816102be 0xaec13986150566 0x29e6242883288c3)))) (q (q (q (w 0x21242308c1f906e 0x1412230c62f11b2 0xdbc1564c218b06 0x56414b8a3f0382) (w 0xae43078273107e 0xc2c0a88a308383 0x164439586bc9847 0x141c11f842900c2)) (q (w 0x26ec58881bb0a0a 0x18643c987890de2 0x5742d385311076 0x5840ad800b000a) (w 0x1862002c51d03ba 0x2c44005c6a10f22 0x147400288450482 0x1646c884908c2))) (q (q (w 0x1600285451035 0x21440028a43104d 0x5e4594400588c2 0xac20eec005109a) (w 0x35c06f874f033e 0x17fc139860f0382 0x70615c8005109a 0x2112230c2431621)) (q (w 0x92c3db8461155e 0x2c41f81590d26 0x212415b81dd1036 0x14426851d11b2) (w 0x118628e861883bb 0x149c41d8b790b89 0x8fc3db845f0ad6 0x1bc44dd8b110462))))) (q (q (q (q (w 0x1a3c23087930f12 0x2364424816102ba 0x209c002884d0a3a 0x1184424459183ba) (w 0x2c44350879111b2 0x14742c888450482 0x11820eec1dd104e 0x160c28289bb0f12)) (q (w 0x14740b0815d1076 0x206c0e08851108a 0x70646c884903ba 0x5de15c80df02ed) (w 0x14fc15886130381 0x9cc06b874f033e 0x77440d81770572 0x206c5338005109a))) (q (q (w 0x19c1b4400583ba 0x35c06f874f033e 0x1653382b9000a 0x5de06b80df0e9d) (w 0x23644248615183d 0x7060a88386833f 0x170a0cfc19f15b5 0x69454541dd88b2)) (q (w 0x67e15d819e8573 0x6b21b4c68f1379 0x1a4158874f1712 0x1413982bb00e6) (w 0x5da002c615033e 0xaec07c819f85e2 0x212460f8005107e 0x233407d400591b2)))) (q (q (q (w 0xbb455b826488c3 0x256c0f9806700c6 0x37406f87870442 0xe94604839f02ee) (w 0xb3419186930536 0x26120acc83f02b2 0xbc2176c8490d16 0x279c41d4591907e)) (q (w 0x186428e872b8a46 0x21444f187430f12 0xb44424881b0986 0x208c0af815d05aa) (w 0x16440ac8827000a 0x1474395881a8f0f 0x1cac0bb8a568e57 0x5de00287870b22))) (q (q (w 0x5744f184c310a1 0x1d0c5a2459182be 0x209c0bb85910e57 0xbb4002882302b2) (w 0x30720acc5ff0f0e 0x5840ae85050b06 0x278c41341778a3a 0x1d9c38b8a710646)) (q (w 0x1814428883b02ee 0x1a2c4b689c30c52 0x208c2ff815f02ba 0x56460f42ed800a) (w 0x2122176c2ed1092 0xbb416a859194f2 0x280a0acc159106e 0x139459842ed82fa))))))) (q (q (q (q (q (q (w 0x1ede5a685048f0f 0x14124c2c7110cd1 0x278c42849bd9376 0x208c0af815d1386) (w 0x29bc41385fb000a 0x5dc4e1885093cf 0x188a0bbc5291076 0x189a311c6030cfe)) (q (w 0x21142c1883b0c0a 0xd1c33486290d2a 0x5dc31188510c5e 0x1c4c38b87650f62) (w 0x208c537882713ce 0x17ec0ac884d000a 0x57c231871c82ef 0xb540bb49e782c2))) (q (q (w 0x5840ae8c2082ef 0x16460bb85909487 0x2842533c4851091 0x130c4288a718c5e) (w 0x564426815f02ba 0x164441b80051046 0x56621a801c800b 0xb2c3008315177d)) (q (w 0x20fc0cf80f68b23 0xb340bb8849183e 0x2a5a002c005104e 0x2e741908a3906c2) (w 0x67e292861882ef 0x18144288a431075 0x283c4134a398c06 0x2a2e5f988269487)))) (q (q (q (w 0x283c3fc84cb10a1 0x207c0ae87f9949e 0x2dea54bca8b000a 0x150454b4b318b26) (w 0x209a54bc83314ce 0x1440f849117f6 0x18bc428870f1336 0x1c3c4f384851092)) (q (w 0x21224f3c833152e 0x279c4118a7911b2 0x1824163862693cf 0x29e63478bce858f) (w 0xcec11882f50739 0x1ae45d68b11050a 0x56c0af87170de2 0x283a54bc005103e))) (q (q (w 0x18e438e88510e1e 0x5840af815d0c5a 0xa225a6c005103e 0x207c0ad815f0262) (w 0xb245c74131800a 0x1c5c54b8a4296f3 0x214440d8a390ece 0x270c4b1851d108a)) (q (w 0x57431286291512 0x196a4b1c005103e 0xbd43eb89c3896a 0x57c1448285019a) (w 0x1f5e002881f02b6 0x1f5c38087430ff1 0x258c16d8827169a 0x5743458b791046))))) (q (q (q (q (w 0x17dc002881f08c6 0x20cc4f3884d14ce 0x1fe621584de8faf 0xae2419c34d070d) (w 0x9e417942b98c26 0x258e2978b3085e7 0x20dc303853b0c41 0x19324f3c5f90fae)) (q (w 0x279a51cc62f0f46 0x308441d49e78d2a 0x57438089bb0a52 0x14744f3884502c2) (w 0xf941df874e82c3 0xf343a58ba91506 0x1474290805b1076 0x6c41208b11036e))) (q (q (w 0x20dc0ad883f02ba 0x1a844f388450fae 0x301c41b41b78e0e 0x6dc40d85f90fae) (w 0x6de0db881b0a86 0x2e5c41b48459516 0x17e40db88270fae 0x1a040b0885093cf)) (q (w 0x6dc413884513ce 0x2132098c13102c3 0x268c41b41b78922 0x6da248c1310fae) (w 0x209c09886210bee 0x181c0b085410922 0x1f5c41b8005103e 0xefc03983e48263)))) (q (q (q (w 0x265c236815882c3 0x1a343a78abb12d6 0x13941e6851102c2 0x1f5c41b883f0c22) (w 0x58625a821a82b3 0x6de3eb84c3106d 0x300a248c51f0c31 0x56441d468185ae)) (q (w 0x43405185f482b3 0x342086ca5104fe 0xb14601427f818a 0x1d0c4f188230e9f) (w 0x56c13f82890e02 0x1a04413815d02be 0x21420aec005103e 0x5620aec15d036e))) (q (q (w 0x4c4424851d0a46 0xa220acc15d1036 0x1bc435c8b250fc6 0x57c0ac86190f26) (w 0x21240ae881b02b6 0x16002881f0262 0x138a098c3af0e35 0x107c5c04159875e)) (q (w 0x5762fe8b1282b7 0x2efa0afc6891299 0xb445bf41b78c02 0x2e606380b8875f) (w 0x2e62080c1510201 0x54c11b44e38c2a 0x1c6e15b8ac6846f 0x5da3ebc5511629)))))) (q (q (q (q (q (w 0x1a4c12541778d0a 0x1f8e2fc8be28497 0x28f2286c6130a19 0x178c28c481b847a) (w 0x9dc1d745158a2a 0x146629d87e2875f 0x1ee435807b0f9d 0x2cd23f1c4b51119)) (q (w 0x12d43f0481f8042 0x1dae39a876a9047 0x1412413c45b09bd 0x854109883793ee) (w 0x6400880e08427 0x39c13882a2842b 0x20fe06b80f69077 0x1e12422c55b14fd))) (q (q (w 0x1f2c00e80170042 0x213625a865e9093 0x9ac428cb610709 0x124077488d868e) (w 0x18624a6c2a1053e 0x268e494895392a6 0xa924f3ca770cd9 0x199a152c35901d6)) (q (w 0x1a244ac49f78c6a 0x1404a49598c0e 0x4160028104812b 0x20c22c6c0050b19) (w 0x143854831800a 0x1a7e002869e8e17 0x1a8a007c005001d 0x1435746a3800a)))) (q (q (q (w 0x1a9600286a48d5f 0x1bea355c0050d55 0x1437e46fb800a 0x1bde00286f68dfb) (w 0x1b12354c0050d51 0x145a446c5800a 0x25460028950947b 0x2f6a0efc00503bd)) (q (w 0x144164a43800a 0x299e0028be8905b 0xb1a002c0051825 0x36c4694a778a86) (w 0x1ba40ca4a7f81aa 0x11c0a446e98d56 0x14ac3c34047828e 0x2a2e35586fa8f0f))) (q (q (w 0x13940d0852d0a25 0x2b1e5a387b0952f 0x2c4610581ff0b85 0x1b8e0b886ab0dc5) (w 0x64e37b86e70325 0x2c4e30186051209 0xfba2b8c5711195 0x174428248cb8d5e)) (q (w 0xd5c4c28a06962b 0x2722592c18f0b1e 0x83c0a049c98bda 0x59451b4b318422) (w 0x2b6e15d8ada946f 0x129e37c8751094d 0xa1414380290dc5 0x1d461668b8a8dc7))))) (q (q (q (q (w 0xcce0f081eb0665 0x18440d183d50a2d 0x26340cc8a0c966b 0x33452641998556) (w 0x2836498899b0946 0xd1415089771245 0x2d1e1818bca949b 0x2aa2460c6131181)) (q (w 0x14ac5e44b498722 0xfdc2ad84851686 0x2d362ae840107fa 0x15642ad84590b7d) (w 0x15642af8af696c3 0x2d365a6890c95ef 0x184c54b4b499692 0x2d265a488e2952f))) (q (q (w 0x144a5bdc0c512f5 0x15c2884b7f8a4e 0x2e062ae855b0a26 0x1962568c0df15a1) (w 0x2e262ac855f0bfe 0x1ce25cbc48511c5 0xe44568883f100a 0x2e5c4784ad1871e)) (q (w 0x2e7602d80fa9733 0x1c4c3508ba9837a 0x2eb6135818b053e 0x300a5dfc3911009) (w 0x1e5c5cc4bdb8722 0x22624dfc27b137e 0x6b429189bf175a 0x2efc39c8bdb10ce)))) (q (q (q (w 0xe4419d81ed0462 0x2b444408b4911fa 0x281c38681bc937f 0x16c0e788670316) (w 0xcec07d851d0462 0x2b444408b4911fa 0xe444df890d0c52 0x73c0d6470d8726)) (q (w 0x177c07d82b1009e 0x1c3444c86090c4a 0x7b44df890d0c52 0x73e5a483930722) (w 0x73a1c9cb971219 0x281a0e7c391154e 0x18bc49a43918316 0x18bc3cf86188e1b))) (q (q (w 0x2e00581be8f3f 0x22624dfc53d16c1 0xab60c1818b055a 0x2ea24dfc69b137d) (w 0x2b4643389090a42 0x60c0c582ab1131 0x26fc0e7823115a2 0x2b0a1ccc39910ce)) (q (w 0x1a644864ad18c0e 0xe6435087910c32 0x219c4df89090a42 0x2b2e3068aca8733) (w 0x141233dc55b0cf6 0xa1c13485d1055a 0x226435c89bb0c2a 0x262c3c987891686)))))))) (q (q (q (q (q (q (q (w 0x24542c18619090a 0x1fbc44080cd0cf6 0xff41fb83290646 0xab617a85210802) (w 0x156c2af8acb0ce5 0x10062c18b6e87fb 0x1e244a083fd122a 0xab448883fd833e)) (q (w 0xab648688e3073e 0x238c43383fd1211 0xe5457b8911121a 0x26fc48481cf055a) (w 0x25420e7c39910ce 0xb6c53642ad8aca 0x6f20e7c1cf0732 0xb5c0e743958316))) (q (q (w 0xe6460181ce8733 0x18a41618a24839f 0x73c29488fc8733 0x2e0434c839887fb) (w 0x15742ad83fd0a26 0xe660e788fd0c0a 0x2e221fec60b0ce5 0x19ee48881ed150a)) (q (w 0x26fe2768bdd09d5 0x2b2e2ae855903ce 0x1ce238ec46b0e39 0x37c39c498f931e) (w 0xb6c5544af781ae 0x2a143178a9c9693 0xb0407b4a8585ea 0x238c1cc8b4c9703)))) (q (q (q (w 0x98a0e7c1cf11fa 0x23c45e485310a72 0x7b42ad81e7090a 0x1f0a1ccc1cf0aba) (w 0xe644714b4d82a2 0x70c5544399921a 0x15742ad85370a26 0x16fa29bc3990c0a)) (q (w 0x98c297869508be 0x79c1cc853704c2 0x73c2ac81ed0ab6 0x36c06a83b28733) (w 0x1564504453781ea 0x291c14f4a098aba 0x1e4c3c487171282 0x2ea642687ee972f))) (q (q (w 0x28225d6c4d51229 0x2eb44084a098c02 0x73c4578345068e 0x226416282aa975b) (w 0x8c41c2833b175a 0x21325d6c1cf115e 0x1fbc4888bbf8bfa 0x157c17a8303060a)) (q (w 0x2f6e0e788af0ab2 0x285425189c50fdd 0xf3c1d989151222 0x2b54341885d0d1e) (w 0x186428f890916c2 0x1c8c39289311362 0x238c03e8bdb175a 0x210c50488811732))))) (q (q (q (q (w 0x257a5b0c39911fa 0x27924afc6030bee 0x2d84486860305ba 0xbdc18086fc93cb) (w 0x25a64b48384975b 0x1c845edc94112dd 0xc143178347070a 0xa5c06e833697bb)) (q (w 0x1a2c48843378526 0x72444c862917ba 0x22042fc84ed058e 0x24344f289151412) (w 0x8c42ae855916c2 0x18a20e4c1cf115e 0x79c13182c78d2a 0x2b2c16a81cf03da))) (q (q (w 0x1e41f349e58bf2 0x9b4137870a96c3 0x27960e489e497c7 0x1e245f4c94117e1) (w 0x148c603c61917f7 0x2a0c5b383b09813 0xad2037c3e100de 0x7b413d84c506ee)) (q (w 0x2172609c61503e2 0x7b40f3826307b6 0x282c1e78739039e 0x1bc1e78c130e72) (w 0x302444c86631086 0x117c2df868f1222 0x98c2ad855904c2 0x279448681ed03ce)))) (q (q (q (w 0xe6447e81c910ce 0x24345cc81cf115e 0xf045b0406f93ca 0x117c34185be9087) (w 0x275a4f2c5590ab6 0x279448a4a0b81ba 0x724130826300de 0x1be0f681e7039e)) (q (w 0x79c0d8853d04c5 0x72603781cf03da 0x219a4f2c0dd0fdd 0x1be03781c90a8a) (w 0x7262eb85e70525 0x24322ebc70b0371 0xd1c5cb4b99890a 0x71407d4c1d8316))) (q (q (w 0x98c03781c38386 0x7160e781ed03ce 0x9840e2853d16cd 0x6b402b81cf03ce) (w 0x70c037839903da 0x15c241406f80de 0x7162c389508387 0x73e3a182411831)) (q (w 0x98616e82d51595 0x9821ccc62f0c95 0x1a64130c6290bf2 0x3066345826096cf) (w 0x1b8a60fc24110cd 0xe4414382a1016e 0x283c2aa819104d6 0x1ae438b862f060a)))))) (q (q (q (q (q (w 0x1c343d489310f62 0x282460f4c21868e 0x27944dc4a09870a 0x22042f382f50616) (w 0x23f430488991842 0x242433f89150c0a 0x22bc60c89110d2a 0x2824463826116ce)) (q (w 0x1ec43948c211102 0x23f444c83470e1a 0x22bc46386050c12 0x245434a890916ce) (w 0x306448882610cfe 0x17e46028aca84c3 0xa2a130c26114b2 0x150413049b982d6))) (q (q (w 0x279603b87ca84c3 0x1c34504c9730709 0x2d9e13682849597 0x2cf23b4c6a90ed1) (w 0xcbc4264c058682 0x30662ac855f0bfe 0x307e37b81890d49 0xe123c3c6110f0d)) (q (w 0x2efc3f74c258482 0x309e4a98926977f 0x30a6184823d0709 0x13ca5dfc303177d) (w 0x30ae2ae85590bfa 0x6560ca86c50dc9 0xd0437d46c58b16 0x2bdc07b46e58696)))) (q (q (q (w 0xe4a57bc2bb100a 0x2a5439c439384c2 0x17d4158846f14ba 0x157c1c988f10c2a) (w 0x9cc15d85ff0aba 0x2444349867a985b 0x1dc16880fa8cf7 0x2c1c12087cb10ce)) (q (w 0x2422617c261121a 0xbd45c48c2f0d1e 0x20440a889230716 0x18643c98729098a) (w 0x22641a3839311e2 0x1fbc130890d185a 0x19ec45789111832 0x2e2626283768cf7))) (q (q (w 0x23c426289291021 0x2bdc60cc8990726 0x19ec30c87891282 0x2f233dc261121a) (w 0x6f402d80f50bfa 0x15742af82b50306 0x2e6205ec27b0482 0x5b43854af784c2)) (q (w 0x153c0df81bd02de 0xf46154b99918e 0xcc6154c2d8076 0x1ce461680f50062) (w 0x2efe17a8bbe9857 0x31412289e501e9 0x1e4c394898b17aa 0x2efc130890d0c32))))) (q (q (q (q (w 0x2f24f2c5590abe 0x18544578c130552 0x204205ec2c510ce 0x1d1a154c34d098a) (w 0x177c26281c306ee 0x18540f881ed0bba 0xe1417a83031752 0x90405e8c2b0552)) (q (w 0x15642af82c510ce 0x1e4c37887290cc6 0x243433d88810c32 0x263a05ec8af04c2) (w 0x3ec55388cd1712 0x198c0f881ed017a 0x11642e240bd8c2a 0x2f40e1c9090d1e))) (q (q (w 0x2f603785590ab6 0x2202154c6c50cd9 0x146a362c67b13ca 0xe4447e8611079a) (w 0x15742ad86c510ce 0x1c5c1a38a0f0306 0x243445786190f26 0x220405e889904c2)) (q (w 0xe4c47881c30cf6 0x1bc2ac855b1222 0x70e0488140817b 0x1b163f78a0d11c5) (w 0x184c15a481181aa 0x6f45cc818311fa 0x1ca41c2833b0682 0x243430c87930de2)))) (q (q (q (w 0x275c3e5498f84c2 0x3d402d898f047e 0x1ce405a827b1022 0x220430c878b060a) (w 0x219c130890d0cf6 0xa2c0b68830931f 0x70a4f2c8c70a9e 0x49c07a87ef00c6)) (q (w 0xe141a589e5018a 0x126c1fb81e7071a 0x18c07a41c38082 0x8fc41887cb018a) (w 0x1040e1823b15a6 0x1ca4463854f131e 0x285431787930d72 0x25043c58931060a))) (q (q (w 0x19ec44086190f12 0xb144338261121a 0xfdc5ec86c487ef 0x24c41828a150936) (w 0x19ec44086190f16 0x27921fbc261121a 0x31402081c315a6 0x219c55380f7131e)) (q (w 0xfdc50a862f0d72 0x24c43c48941060a 0x18643c987290f16 0xcd4130890d1102) (w 0x19ec0f381f10c8e 0x1ce20e1c8af017a 0x3dc033854f9022 0xfdc0e180fb154e))))))) (q (q (q (q (q (q (w 0x98448686190f16 0xcd444088af060a 0x79c0f880bd0c8e 0x2fc444c41c38cf6) (w 0x1e244a080bd0386 0x98448688af0c32 0x9ec2fe85f4817b 0x2a9c07b80e108de)) (q (w 0x273c57b88f10c2a 0x1bc2ae855f0582 0x70e34988e30cf6 0x79e34984b517ad) (w 0x2204130898b1219 0x13141bc43f78cf6 0x23c41fb82f50742 0x79c3f780cd15ee))) (q (q (w 0x1a4c47181c31132 0x1bc2ac81f103da 0x70e33d88810cc6 0x2a9c07b8a950a9d) (w 0x52c1cd82f50556 0x1e244a0878b00de 0x22040e189110c32 0xb04130890d0cf6)) (q (w 0xf741ed84ee83db 0x25040f68c1883e3 0x70c48886190f12 0x2f6130890d017a) (w 0x23c20e1c45f0b89 0x2f448a83930986 0x147c0ee8908817b 0x243403785590ab6)))) (q (q (q (w 0x1be05e851d04c2 0x156c1c98bc911e1 0x147403788fd0aba 0x8fc539406f817a) (w 0x7762e58504817b 0x1a920f6c58314ea 0x6cc142426181da 0x1c5c35c8385140e)) (q (w 0x3c36543798e52 0x9ec3814393929a 0xe862fe84ec8737 0xe121fbc0cf0d49) (w 0x1d4c2544125824a 0xfb4254454f8dfe 0x12b4259871e87db 0x197c31686668953))) (q (q (w 0x156e34787e28ab3 0x1576298845907c1 0x2b5a2afc0690eb9 0xaec4d3467b8ad6) (w 0x1a4c1d246c581ba 0x90458746ff8646 0xb041b382ae8e07 0x1d4e0378ae08e73)) (q (w 0x7ca3e5c1a90a2d 0xac41ae836302ca 0x2cda3f1c06f055e 0xa40df47ef804a) (w 0xaec44f4025804a 0x219e16686fe9023 0x22060b683010515 0x6fa1a9c63706a5))))) (q (q (q (q (w 0x14f41f0489983f2 0xd4459648af88b2 0x9ac0b684f4918f 0x18dc170866a89eb) (w 0x164c2728bd285c3 0x183c39c48e38a4e 0x23c60a983828e73 0x222a47ec60f0569)) (q (w 0x15a2484c7df0652 0x1274398490d881a 0xbdc2eb49118942 0x12d43ef45d78602) (w 0x263e17e8b66922b 0x269e19f83490ded 0x2c6a1f6c3eb07d9 0x47c1c149e5897e))) (q (q (w 0xbd44dc8a8c823f 0x26e62b586bb0d1e 0xa2a01bc0371721 0xff2546c16d061a) (w 0x164c5bf43fd8b26 0x142256bc60b09ca 0xb0455a4ae18316 0x2bde2f484ea956b)) (q (w 0x2c5a587c52709d5 0x15e40c04b1781ce 0x4ac0938386965b 0x2c3e2728b0e8257) (w 0x7ca1b0c06f06c1 0x1bc4e341f380de 0x1e560378794938f 0xc7a2dec06f0b79)))) (q (q (q (w 0x1bc51d431f80de 0x27e603789f89477 0x2a6218bc06f062d 0x1bc5514a9980de) (w 0x1c6e037871a9547 0xdba4ccc06f1331 0x1bc1af436f80de 0x272e03789ca86bf)) (q (w 0x27aa4fdc06f13f5 0x1bc1b949eb80de 0x2636037898c86e7 0x95200bc06f002d) (w 0x1bc102425580de 0x76037801c840b 0x2d6a010c06f0041 0x1bc0bb4b3780de))) (q (q (w 0x2d460378b5082ef 0xdaa557c06f155d 0x1bc50b436b80de 0x2d060378b40942f) (w 0x92a178c06f05e1 0x1bc192424b80de 0x124e0378492864b 0x1d2a128c06f04a1)) (q (w 0x1bc5fa474b80de 0x2d2e0378b4a96b7 0x28da40fc06f103d 0x1bc0cc4a3780de) (w 0x66600b878280df 0x1dfa5b3c3430df5 0x10c0de4ab5956a 0x2dfe06b875a8087)))))) (q (q (q (q (q (w 0x2e2600b80210efd 0x5c5ccc0210eb9 0x2ea6226844316b6 0x5c010801d0f01) (w 0x1f42a587c0977f 0x8400e81989793 0x6c0b28ab48333 0x2ad600f8167002a)) (q (w 0x2f4e00b80210ead 0x164637f859104a1 0xe941cf835d04a1 0x272c12883968dff) (w 0xa1218cc6ff0632 0x14b446b43978b9e 0x5c00e8b9891af 0x1b8c0fb83849733))) (q (q (w 0xc0437d4bd7850a 0xc2c3ed4bf585ee 0xe5e1cb864c9827 0xa5a56ac07d15a9) (w 0x7ca60cc16702c6 0xdaa129c24904a6 0xdb40f9436b956a 0x15141f24ab586e2)) (q (w 0x1be1b7806e9857 0x27ea616c0d501ed 0x28402c4c2f844a 0x7401140a18336) (w 0x122a618c0170042 0x152c2e3448b8c62 0x1f46154c3388b2 0x1b8c17b86fa9857)))) (q (q (q (w 0x30d613d88c08dc7 0x2a845e9c01d17a5 0x2e2600e8b88986f 0x22fa61cc35d03e5) (w 0x22fe29c88c10be2 0x23060b18b29109d 0x164261cc3631871 0x19a22c8c5ff16ba)) (q (w 0x13240cc4b5d8b16 0x7ec1424c3b897e 0x19a42d48384987b 0xc143258a530dca) (w 0x1a6c50b4c3f8c5e 0x1a6c34788b4942f 0x2b4e56983849883 0x22fa621c58b0b5d))) (q (q (w 0x91c18b48bf934a 0x144a18bc6ff1532 0x150c31146ff94d6 0xef41f146238bf2) (w 0x1f8c4f549a5889a 0x296a54cc273147e 0x270a14ac29513f6 0x5d450149c38d16)) (q (w 0x296e256884082eb 0x311622584551081 0x131c25e84b31081 0x1a3c22f84de988f) (w 0x2a6e2c18a9a9893 0x7ca625c57903e5 0x27ec0db8abd1406 0x15140eb81db043e))))) (q (q (q (q (w 0xb1a0dbc17900fa 0x105c2bf4c4d8a92 0x314627884ed189f 0xa4606e8a3b0521) (w 0xc4a1d6c6050759 0xab2189c4ed0776 0x12cc01042ad8ac6 0x109c2d74c53895a)) (q (w 0x257460144278b6e 0x234a62ac1b1090a 0x12cc52d4c5781ae 0x15b41dd84ee94b7) (w 0x12f4263884098b3 0x12ac258819898b7 0x2b4e1a58ad298bb 0x210262fc10911a5))) (q (q (w 0x1ae45eb4c61889a 0xb745544c638e52 0x299c0ac872e98cb 0x299e52f88188e5f) (w 0x75c0d7c21f035d 0x1da42b34c6783b6 0x1da636e86fa8acf 0x116456a89c71791)) (q (w 0x31ae22984de98d3 0xc5a636c44f0b91 0x12f44204317857e 0x313616e8c4c98df) (w 0x232a638c26b1149 0x24ca465c3c50786 0x21165e08279108a 0xa1c144830102e1)))) (q (q (q (w 0x12ac25888409267 0xcf41a18a8a9783 0x31ce56489ca9517 0x132463ac4bf1081) (w 0x2d9e19e8b6698ef 0x2b7a63cc34d1735 0x2a8463b4adf848a 0x48e094812298f7)) (q (w 0x15dc1dd8af70cad 0x2de444a4af78bfa 0x31fe06687f698fb 0x81227ac16f09e9) (w 0x2fac44a42058442 0x18e421a86729903 0x3dc0348b7e9907 0x2f4a5bfcb8b01f6))) (q (q (w 0x12fc5c44c858956 0x32265468830990f 0x2ada645c5950a29 0x1484458856b17be) (w 0x186c4a382dd05aa 0x178428e85f70c2e 0x2f7e30288ab0bc6 0x234a646c5950b8d)) (q (w 0xa9c61c41a98352 0xae2153c39f074a 0xc9c4e58c391582 0x13c2153c4e5054e) (w 0x2b062fe84eb165a 0x13c2596c06911a5 0x17220bfc3bf02fe 0x2cdc1dd881f088a)))))))))) (q (q (q (q (q (w 0x323e27684eb0c76 0x3032648c15d166d 0x9440ec4c0d8bfa 0x17a46474c93935e) (w 0x15ac2fe8ab702ba 0x26be03e89ae991f 0x3256441852510a9 0x23fa64bc2d7135d)) (q (w 0x235a64cc8630a4a 0x324a64dc3bf02f6 0x324e16b807d146e 0x32764dd894103d9) (w 0x41264fcc7b1029 0x323a041c12f0106 0x16c1f141058a7a 0x19ee22c867a991f))) (q (q (w 0x2802645c3cb1915 0x11146464a018776 0x15ce2b981f2991b 0x2f0a596c0731659) (w 0xbcc0f94bc38b2a 0x32861e2850685e7 0x13b2651c973148d 0x178c55b89bf040e)) (q (w 0x1a242b585fd0bc2 0x131c5e04ca58a76 0x13b25e8cbd1194f 0x1692654c9bf03fe) (w 0x2f4465484e5086a 0x19ec22c85bf044a 0x2f4629e856b0bfa 0x197a655ca5f1029)))) (q (q (q (w 0x3212257c63b095e 0xd042c64c859542 0x2e422c6c66b0cce 0x2e925c8c14117b2) (w 0xb243124ba58a4e 0x32be44d8cad8c12 0x2922108c2110271 0x12fc5e94cb18b42)) (q (w 0x32ce25a8aa10ff2 0x3ea65ac1830ee9 0x1aac5fa4cb78592 0x312e31e8c4a9973) (w 0x197c2bc8ab505e5 0x15dc25b865685e7 0x182448a865a9977 0x200248ac5f70bc2))) (q (q (w 0x10ec25f89e71602 0x32ec3fc84df1712 0x1f7c2908583096a 0x90433185f71902) (w 0xe443888b9a997b 0x330627a8284997f 0x13c265accb50569 0x1972019c0330062)) (q (w 0x312e18f865b1896 0x2d1a641cc831961 0x1fac63e8cb184d6 0xc0c1a389689987) (w 0x330e3f58c7d1986 0x312a662c23917e9 0x12c461d4c4b896a 0x26fa61dc68b09be))))) (q (q (q (q (w 0x712663c6530662 0x22c21041c58b0a 0x15dc1dd84b708a2 0x1f3c25a8826896f) (w 0x33260a881530fe6 0x175a665c16d0509 0x13242d145d78506 0x184c2888517034a)) (q (w 0xf6c53f80f4834b 0x194c5c84ccd87a2 0x333453f84eb09e2 0x13942fe81a507a2) (w 0x3d2667c4b50a56 0x274e03983bf13a6 0x234c1dd84bf0041 0xf441e589d31582))) (q (q (w 0x14ac27285fd034a 0x196c3fc8b54834b 0x287a5aac4b51542 0x158465a4ca39946) (w 0x1384179884d06e2 0x17f42f185e90be2 0x280c01c42f3896a 0x50407a8b9100f2)) (q (w 0xdc616f80f68073 0x32743754b9186f6 0xc0417b85d70e16 0x4622ebc5210482) (w 0x3042394495892a 0x266c52382868183 0xe1439087231282 0xd1c4b4828688e7)))) (w 0x96984d6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3456759799952514301659015063176339587286056964),(3,1491011),(5,4464580466589988847624),(6,1153058410181042407),(7,1805979735667294212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(18,10920940892388331790341),(25,1099005867594948741),(27,98967322140813),(28,42041541445341407614055883641508307092),(33,89464347790445215167471623),(35,10551816850933027127303),(41,113260906021007),(53,114362968227976),(54,936828446616682629),(55,9408668240540165546146),(61,1116968032187777040),(65,3166850113202627106908418604445470220431294481),(68,614081130122138649675026276472),(74,47522050948155554692703369871835144196),(79,8892267488468435869836),(80,7305698876043176247431),(81,1144052860663316666),(92,124824616379946375282081811),(94,299612923976687449788758859793),(95,17181909223),(96,14363025563),(104,1384596),(108,968373436358566035),(128,26296534901074886576562205),(130,9445872508949119860898),(134,345768760463617649278324521429855204778139),(137,38387896242223311598534697),(138,19647332235249081641074710),(139,135254360342735),(143,792301272474824569175759085589),(145,86441627476100410050322454),(146,96716463925149483609071637),(149,11806335077677747380245),(152,26643054691),(153,1387141674270367764),(155,8154397711225463095432),(165,210019539738749),(172,27381252195),(173,138554573168781),(174,1153060609002537147),(175,1139547611097432248),(176,140754468872349),(184,1315075283132653572),(186,1139538264241578153),(187,9408924951217289207970),(191,1099005867595309189),(192,810742502202318980),(201,262460819745340580137078677510),(202,262474118076930293647676858374),(203,10847144912193109417990),(204,981897982156111924),(207,206716307120169),(210,42208120929891606395258646671868027000),(212,74961924036119613473325176),(213,819750800968704134),(214,1035923583082487942),(215,1035927981732978822),(219,1139511872942579874),(224,11806208975238779363357),(225,9445818464107209556113),(226,2292187139941694766759676633104428),(228,1112492474403037348),(231,11474383756343523115049),(238,13208422760010325221414),(239,307041168527758110209454997532),(243,139104060186781),(246,115465624213973144286584870),(248,129755728085129),(249,102266259734690),(258,633901773675207330947912835234),(264,8744603462786566275220),(265,886458763716739078921877053478),(266,98966516703367),(268,1396146124410445839),(269,17181843676),(270,128452426897000134244352014),(278,77380144848943669407318191),(283,1441187618040832017),(293,9334921797192467628177),(296,869296994543542434),(297,1085469776657326242),(298,77378373745326616365777041),(304,119989097627488584571437060),(319,1384469),(327,73753182904654541614424245),(328,6789217066326187851933),(330,40545348567032547517528142249213526164),(333,77380587377133459514605716),(338,11437553330685045162015),(339,633901773232535013874027913378),(340,519972560441801817042382064288296054611974),(341,104465954168998),(342,2535581007852476998544656895000622),(345,1107989974287311029),(348,1071984270166646959),(350,140754199961781),(355,136905372795064),(361,16980582646),(364,11363487112521276694548),(368,210015244230715),(370,130870721258093759498174490),(374,1139538264241643693),(375,13245334237813953413158),(376,1761415),(377,2821353275243858022572717697140110999438549040),(383,1711436584052023325),(393,623995533130310265680986349732),(395,9445602261084029599901),(396,77380587377133459648880802),(399,1139514621251829917),(400,9445818439364708311213),(402,1148524020133806237),(409,864795044384989340),(411,5111771392894694571468327621066916),(412,1135011022027219100),(425,210015244214303),(431,77378373727307819071586463),(432,1148524020670759074),(436,1139543212849692880),(437,9408978994412817670198),(439,1148522920622260386),(440,9150449851756031836308),(441,633902378470018916152197423266),(444,1072075721353374567144484126761),(452,96718751334932020552007711),(456,11437445230550093045801),(457,51509329287318229683920250671667920900),(458,89464348038150891925479432),(459,114859316620739711664037924),(460,1711437685778645052),(461,7748456757111532191891),(464,1139540463667921060),(467,67),(468,111225344864159681416273961),(470,1121530463137497257),(471,12148088979),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(483,1468229558850871302),(491,1035945575865442438),(495,15637979320),(502,1567320846287626268),(503,15053020595190753755202),(505,923326993851793540),(507,119989023840511190087385094),(508,932334193106534532),(510,9445881521099398504638),(511,986377388634980484),(512,1720444885033427047),(513,119860593524899),(521,36875853429412795251048468),(530,1468229559052197894),(531,13577312604388730724400),(555,8892253978219175354504),(560,118209849516167),(569,38385793128750224341598228),(581,15385147558010829815834),(583,17181909161),(584,206716307120231),(585,9187519004480523124904),(586,102265185853586),(587,16711999669),(595,262471399174598936929398964252),(596,995408780232728640),(599,9335151509363181977757),(603,139101979517073),(625,968382783885336742),(631,129757942939812),(634,421971238626495623837783361260723659489286),(645,1044953324808372359),(646,70428452356703584194584754),(650,1071984270166769830),(652,9335174030110164943016),(667,896305396825784454),(678,136905708437673),(679,307041169708493860410606764060),(682,14020088513050473668653),(684,945862663575195233759448260718),(685,139104395632797),(686,132506654916804),(687,1134987379641188476),(691,33853944816841031409844268),(692,1639378441399271468),(695,9003096603038974386349),(696,9445872508952140120269),(697,9335137999111840972962),(703,1135039063399170220),(710,7748194942240954521428800699899948),(712,9334921799391558148265),(716,77380144848956864486310063),(717,1148545463832297679),(719,1144046262788341966),(720,1080995317645164718),(721,1144046262788145326),(722,1144045712428351662),(734,77682782190773638266167432),(736,1044962121103302792),(746,1044962120297414791),(747,1416251145350903029440047474645264555445469188),(785,140204444156073),(788,140754200363192),(789,1153058409374285864),(799,77078097897519443577815218),(800,1148555905367113890),(801,74357940935341590908985522),(802,1144045712428294318),(804,1711437685778645084),(814,1153060608667254972),(816,3383639),(824,636377351596218269769242394799),(826,61149619874779626261293144548225712176),(827,140204713058524),(829,140754468872368),(832,1581225),(838,15503909011),(847,1751936540138848260),(848,3481897),(849,1769950938648330244),(850,1787965337157812228),(851,1121526065158439108),(852,1751958533056086060),(853,1823994134176776196),(854,3318039),(855,1842008532686258180),(856,945855437886095507),(857,15385147558008749203476),(858,1544804495337644054),(859,3514653),(860,3547445),(861,139104395952316),(864,3318029),(865,3481873),(866,139100503318685),(868,3252501),(870,139104663568468),(871,3350807),(872,3318043),(873,1139547611433173224),(874,101709120962600),(875,3383583),(876,3514655),(877,3547423),(878,3318049),(880,3252517),(881,4505169775592842214909403513905675749149523974),(882,14905541226988472623148),(883,3252519),(884,252559716987521837668862312452),(886,3449129),(887,11437373174605322436639),(888,3547433),(889,124826092160020613624643610),(890,126035017979635242799349786),(891,1783483730447679532),(892,14352044320389790793794),(893,1819512527466643500),(894,1842030525603495980),(895,5152341178370962201361576002699430),(897,13577312603838974795817),(898,3121461),(901,2150190453584585897409895756611588),(902,14093884498193834369086),(904,3137847),(907,3547447),(908,14942340130748496445506),(909,9445818439364641202338),(910,15385134050510213890067),(911,981897982156210240),(916,3547457),(917,20871848040),(919,71780786478922563354044984573366018054),(920,14610298737421724516418),(921,15385134050509878386741),(922,3318097),(923,3318109),(924,140200686051506),(926,3416405),(927,3514709),(928,74357461319984127709347974),(929,3383607),(930,3449175),(931,968378385771675814),(932,3514711),(933,1121523315238158504),(935,1499305),(936,12953493637),(937,76473819184913246393303202),(938,80273342496875),(939,756685010740740136),(940,80273342496852),(941,864771401797632064),(942,1134987379439861884),(943,1139538264241840292),(945,3449191),(946,3481959),(948,1301598570319036460),(949,2990417),(951,1143994578694602878),(952,1080944183911415920),(954,279807698323500495343442067494),(955,3481969),(956,963850593599782998),(958,1860053722890649650),(959,819735405523927094),(960,1035908187637710950),(961,810728206269186100),(962,657604719426961424),(963,15973802199),(966,3121529),(967,118209849516195),(970,1040435979876753580),(971,69521167673649961752740008),(973,1387176309222187028),(974,4464580475937112850464),(975,4686036011203080978492),(976,15790975927630359339028),(978,14130714927699797540944),(979,11474167581912007573536),(983,118209647952019),(987,38387453524891685070815270),(988,26296424243129542303277076),(992,132506722009224),(993,38387859353240412604334111),(997,74357498236005667501957255),(1003,37480722203628425615786028),(1009,9076667380160534036652),(1010,16175128711),(1015,10920940888539839766533),(1020,17181671631),(1026,1507463),(1027,711649014467035166),(1032,1135008823070654518),(1037,4612194975767178092576),(1039,981897982156251301),(1041,1139532214645030940),(1042,1134992872366907445),(1043,17181671569),(1045,1286277),(1046,51177427936563469212387987540404125700),(1048,51177427936563469212387987541813526534),(1049,11806488200064943783967),(1051,886458763938104537795170590758),(1053,1396163716931960851),(1055,12349513875),(1056,1117012568181407864),(1057,127557308653639),(1058,5172588922931881048809895034667170),(1060,981897982155816976),(1062,9335178535360133562525),(1064,19647332235249081641205782),(1070,16174350469),(1075,139101174407344),(1082,7674768869354344947848),(1083,11843372695856515293204),(1088,11363487112520941248532),(1094,38385793119740276307787798),(1095,37782068102212808392048669),(1100,89464532510089730620424200),(1105,127557309071529),(1106,11437373174605322534943),(1111,16174858436),(1117,8560329705973257527462),(1119,8523224525001905684612),(1120,869295345544487036),(1121,1724912745834758166),(1122,127008023134406),(1123,210015244214327),(1124,4686035992508094652447),(1125,2150190460839210870385628521054212),(1126,968375087236456583),(1127,1153054011731804365),(1129,1116972980930379896),(1130,1212551),(1131,1099005315826131108),(1132,2039991),(1133,11437553330685045284895),(1137,140203907670214),(1144,96716463925156081685487633),(1150,1148522370866495654),(1156,9334903781686459678748),(1158,1639378441399410732),(1160,119688268305299409180672066),(1162,77380587629369673732505628),(1169,11806208974138932191261),(1170,8855473083358559150134),(1171,210015244755006),(1172,1720444885032951839),(1173,779213455781740692),(1174,140202498195649),(1175,113260906135695),(1176,3416445),(1177,762659318182941565120581632004),(1178,14093884496544566927422),(1179,66498963570875804693971084),(1180,112162266054686),(1181,1396149973036736534),(1182,11437373172956055117855),(1183,1148557009912430812),(1184,3383679),(1185,4686035991409052786717),(1186,572025878327312444),(1187,101712879157288),(1188,1067452076055724084),(1189,141303955292224),(1190,767606847874518221259964399634),(1191,74772428357672),(1192,262470492037476332793191841836),(1193,25703686248),(1194,810716110701101096),(1195,3121473),(1196,1139547611097530583),(1197,869280499788480644),(1198,101712879058984),(1199,140204713124072),(1200,2548021),(1201,1148554810352263394),(1202,9335151512112833773764),(1203,9076843046387410722982),(1204,38385793119740276307787796),(1205,15503909074),(1206,139104933036216),(1207,1720444884831707191),(1208,1107986125593821247),(1209,3137857),(1210,132506722025608),(1211,2629943),(1212,16712007863),(1213,1387138925356941332),(1214,136905774579798),(1215,1153060609606459549),(1216,279807698323500495343442247728),(1217,1153060609002799292),(1218,1400689311288770622),(1219,968383332164452484),(1220,1121531563522007272),(1221,4464580473187998277652),(1222,9408668240540568223906),(1223,1387177408666705956),(1224,136901949841589),(1225,11806425149670160670752),(1226,101708449873960),(1227,127557107761288),(1228,105015844151461),(1229,3416373),(1230,101712006660136),(1231,9445872508950931939516),(1232,9445872508949925167261),(1233,4686036011203080675359),(1234,112713230516357),(1235,14610298723676822274079),(1236,855785096552505513),(1237,4686035980412996812831),(1238,135254360244403),(1239,127555698237603),(1240,3449209),(1241,3088705),(1242,36573843258876828940754973),(1243,4464580475937247068192),(1244,93096623248316213114609684),(1245,3383655),(1246,15237506058024618049574),(1247,73753182904654541010337960),(1248,855771350375227534),(1249,9335178538109449502877),(1250,10537296008),(1251,140751448629445),(1252,1153060608667254963),(1253,1139516821281816738),(1254,8892199939422498898056),(1255,9445872482560236716189),(1256,38385793119740276106379296),(1257,134155989696645),(1258,1391681012522254396),(1259,1212561),(1260,1507473),(1261,314474552304843223513463930918),(1262,1099005867595538637),(1263,136901613486132),(1264,136901613240372),(1265,11437553318590417354790),(1266,1144027568741277822),(1267,38387564232378273640202288),(1268,12349317253),(1269,5152341179578412069757485218807956),(1270,10921224649951651635208),(1271,37783433282875301464260644),(1272,1387154318989631508),(1273,1099008067021586469),(1274,4686022467965317169190),(1275,210015244632155),(1276,76171329727821077353693380),(1277,1139514621721690274),(1278,1724948484660625468),(1279,1387141674270367780),(1280,1139544861714432205),(1281,1139538264241578148),(1282,76473634987712128721838227),(1283,1396149973036736550),(1284,1724914395572043824),(1285,12147990673),(1286,15385147554160458506269),(1287,11437553318590417379366),(1288,4686022469614584610854),(1289,42041825443638678169279933591151755396),(1290,1711437685778513980),(1291,8892199939423438389405),(1292,1139516820744847508),(1293,140754200477928),(1294,19647332235247982129479712),(1295,19647332235247982129446932),(1296,9445818464106941382829),(1297,1153058410315186360),(1298,833265998501306502),(1299,37783433354935644885319712),(1300,11437553318590417379350),(1301,38388006967726499579748405),(1302,9445602263833815408807),(1303,75264709141079201391853694),(1304,4464580475937247166496),(1305,9002857885867559002276),(1306,1950092727203282982),(1307,1040433780048076967),(1308,1945624866401779772),(1309,851279847053607069),(1310,63473212927219888730776961222961381420),(1311,9002839869819446468756),(1312,11400659830442998251558),(1313,2576128490155799620174094440783916),(1314,136905574113464),(1315,210015244238899),(1316,9445881522749001547966),(1317,1396146124611698710),(1318,19647258425752038611853334),(1319,11437274089915827929119),(1320,9076897086833086128283),(1321,14020088513050473570349),(1322,9298023808193998979227),(1323,12349415572),(1324,136905708339381),(1325,1117014217448464504),(1326,1098979476296319109),(1327,26296534923593984560586772),(1328,19647332212727234408218646),(1329,1720444884831707167),(1330,38387859353240412604325905),(1331,5152123266464311811946079234465812),(1332,9445818464106941358256),(1333,1144046262788087982),(1334,17181909176),(1335,16711688376),(1336,4686035980413466722342),(1337,36573843258872980180303901),(1338,1720444884832100455),(1339,136905573720233),(1340,139105000104156),(1341,1144019871287582878),(1342,136904701427878),(1343,1116979029250982008),(1344,1121514517668757685),(1345,118210789040275),(1346,940892767501369921841813692445),(1347,38387859353240413409640479),(1348,16712081592),(1349,2150098845719631841347876782391300),(1350,11363433064927097757716),(1351,1540278906014556182),(1352,69521019982603231002116230),(1353,38388006967746291124592681),(1354,12349399175),(1355,130857387352233),(1356,628947897897719350262158868628),(1357,108203546882508916916019270),(1358,14020088513048594579485),(1359,7010600504961965113486),(1360,17181941965),(1361,77380144655277889709949087),(1362,140751448678557),(1363,1507461),(1364,16711999672),(1365,136905372786872),(1366,9445602264933327036583),(1367,9335137974922451017890),(1368,1720506457818873918),(1369,114362497957957),(1370,860288145685758111),(1371,1153060609606951100),(1372,1080990362929848404),(1373,9076843046387410083975),(1374,1022420481855627428),(1375,8781690634858913120422),(1376,76473118397796776538341508),(1377,16712122552),(1378,1085494518219325606),(1379,1724914395572043808),(1380,77380329122716427715231919),(1381,314474553079777614144354091056),(1382,1130537662727880868),(1383,9372026932528314458153),(1384,16711868600),(1385,115464222261428487545389103),(1386,16174858409),(1387,140203907670182),(1388,4686035995257544867871),(1389,135252212621487),(1390,4685968426419525910560),(1391,314470925933212750347396972561),(1392,108202919607636518030991401),(1393,1044962121102721159),(1394,111225861386506744800010288),(1395,1080943079768596521),(1396,4686035991409253933085),(1397,1153027619828457647),(1398,633902378211985178799935684770),(1399,8855473062466562695209),(1400,1080943081043664937),(1401,132506654916744),(1402,85839452097665674579779604),(1403,1153060608398819533),(1404,8855473082259450224692),(1405,1108016365787996358),(1406,1080969466973855761),(1407,1720444885033402430),(1408,1144014365272825887),(1409,1720444885033033759),(1410,9297978755151536250903),(1411,36574175475913290428973073),(1412,8486322015906839584791),(1413,810733703222796349),(1414,9002857885867424759941),(1415,1099010816069132484),(1416,8892402627796626940069),(1417,136905774579814),(1418,13208364209916566986790),(1419,1396163717401862163),(1420,11437229051169969717255),(1421,1144034165945630846),(1422,968380035508920501),(1423,208924121587772),(1424,1711436584052072507),(1425,11437229051170506792998),(1426,4686022490505305563183),(1427,77380661380308928101482672),(1428,1139516820879220900),(1429,25636626539),(1430,136349240860792),(1431,210015244263483),(1432,1067474069576982676),(1433,11806488233050628382752),(1434,8560329705974398263431),(1435,1085473625552068770),(1436,134702322122836),(1437,11437445232199360462895),(1438,1720444884026376251),(1439,1212425),(1440,8043748802220791185540),(1441,981902380337037398),(1442,27649843304),(1443,11363577191111095369757),(1444,16711999681),(1445,626471413061253001856599474333),(1446,38387859353240412604325917),(1447,1860056469454905366),(1448,9408924972108614082722),(1449,227057674960958),(1450,77380587624864424838537336),(1451,38388006873149807557795872),(1452,1974405),(1453,14631444615),(1454,14093884496544566591535),(1455,1080983771162443888),(1456,127557309087889),(1457,1044949476047986823),(1458,609136625549358428175966994566),(1459,14905446628856175190060),(1460,127557309087877),(1461,255035295425001063863829135382),(1462,89464348038150891925479460),(1463,210015244755054),(1464,8117490733720443977873),(1465,1148554810553671912),(1466,1144046262788169902),(1467,13208337187768711651407),(1468,16980582583),(1469,1387190602537803812),(1470,14020088513050138124341),(1471,105565465780288),(1472,12953510036),(1473,12349243537),(1474,126458200121478),(1475,101166344470568),(1476,981897982156128310),(1477,12349513861),(1478,9334921797192333410452),(1479,139104932528311),(1480,9150404814659441033281),(1481,9445818460806795862192),(1482,17114800312),(1483,1697926882668240934),(1484,1135026966690889852),(1485,1720444884228038718),(1486,1507337),(1487,9076870068535266394183),(1488,69521130771166710578872454),(1489,135805256892580),(1490,1099010816069132452),(1491,136905037242564),(1492,138553096544380),(1493,1153054011597586608),(1494,15089914069593136472110),(1495,986386185466314899),(1496,119860593524820),(1497,99515802632276),(1498,1153060607593390268),(1499,17181909238),(1500,86321663098964),(1501,1114133),(1502,1144046262788145329),(1503,1035947774888738918),(1504,1139547059999326328),(1505,9076883579334148505807),(1506,544759511306613043529272934533),(1507,140204444647665),(1508,16174842025),(1509,11363577188362316300317),(1510,1116998272919437460),(1511,1153060609606951132),(1512,77380587624862775034314872),(1513,981897982156013608),(1514,11806488200064943972400),(1515,435612606275438937280907693534607654928390),(1516,120958896808069),(1517,1860056473280192567),(1518,4686035980413466746928),(1519,76473745681668676149649472),(1520,140754468577468),(1521,2150190453584401461496005454520324),(1522,1153060609539629249),(1523,15975272215088604815391),(1524,1860056473481519159),(1525,140754200461543),(1526,12544781312374891642900),(1527,11806208975237504303121),(1528,1720444885033033783),(1529,16712007873),(1530,14905446628856040955950),(1531,2089209),(1532,7600927857562304512143),(1533,1697926886896181303),(1534,14130701413602044952646),(1535,6789194545579406041221),(1536,140204444647656),(1537,1507497),(1538,1720444884026400827),(1539,4686036011203080757303),(1540,38388007003775087808012329),(1541,1121530463808979159),(1542,1139543212446990500),(1543,86440594426890591913820177),(1544,4949494796995665243008928180404356),(1545,6198808639032118452264),(1546,1135012671898681519),(1547,16711606420),(1548,1098979476296196244),(1549,1400655222401368112),(1550,13909417045358889328681),(1551,17613609726801645310645872814238875652),(1552,314474553079777614694311190581),(1553,37783396443433098956496925),(1554,11806425149670295044137),(1555,572025880273813566),(1556,11806479219254303899693),(1557,13289160873),(1558,12349317267),(1559,9335128965523971645602),(1560,981897982155915292),(1561,1153054011731345577),(1562,1040432681274646675),(1563,9445872496305608392744),(1564,869299743725289634),(1565,9335174011965538558004),(1566,11363685274753373192237),(1567,67133762608537995128238390456628027445),(1568,141303418421312),(1569,111225861386506744799559727),(1570,1117012568382251128),(1571,1148554259253665912),(1572,139104395952273),(1573,9445872510597112021149),(1574,16712081577),(1575,1135039063399112876),(1576,76171329727821077353431204),(1577,121509860581523),(1578,92914571714612),(1579,9150400294015101599864),(1580,132506722082980),(1581,140204377211000),(1582,1139532215585505332),(1583,74959267587872811111186552),(1584,1117012568382750840),(1585,71945804071843358302318007261224648710),(1586,16711999657),(1587,574473698252265855907775185030),(1588,17181843625),(1589,140753663393997),(1590,9445818463007429730480),(1591,1148554258247417976),(1592,11437373174605322559519),(1593,5192923330550765231743238342590626),(1594,1117005970977054840),(1595,136353133355128),(1596,14093884491596093202463),(1597,1153060609472061560),(1598,1139547610358267958),(1599,9371648620261259255829),(1600,9445854496199138918454),(1601,633902378470275652120437309614),(1602,9445872497954875834408),(1603,927853685639471158),(1604,51177427936563469212387985891740778502),(1605,1085495069048955046),(1606,9445818460808339382448),(1607,114362498449417),(1608,77380587593311189900599458),(1609,8560329687830510272681),(1610,8855247895680609230900),(1611,127556302217379),(1612,8855473075661977755750),(1613,134155922120837),(1614,15237582624166152822822),(1615,1153060609471741982),(1616,108202698242201286250643463),(1617,794795891014342886709579218964),(1618,9335174033410109112488),(1619,1148557009845198968),(1620,73753182904654541010378920),(1621,5030428807029013059980451964690452),(1622,140754200461495),(1623,9445854496203031314486),(1624,11363577191111229612061),(1625,9445872468814663491624),(1627,16711606408),(1628,2150098845719558045365482201071620),(1629,9445872513900344877213),(1630,348491185633626634614268680674969920020508),(1631,38387564200829984826630185),(1632,28320028710927873761728683886380505964400936632326),(1633,42041886256188844610690766756171391024),(1634,122105677222655503727239217),(1635,5213205739551393005033555141918877),(1636,77380587624796246862209055),(1637,11363464594523139973161),(1638,9150625501488488882296),(1639,2865991526937842745726929756868850396395970680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610518,get4 s2610518 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610518 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31624b6c60712d9 0x14c46454c598a7a 0x58634781609917 0x270a381c5250e05) (w 0xb7460149c38bee 0x5fe300817e996b 0x2f0a33dc68f0cf5 0x17f465d4bc38a62)) (q (w 0x334628f8ae49977 0x16421cac5230729 0xa741b542cb8596 0x6de16881b686d7) (w 0x324a18cc2bf0631 0x17f462545918a72 0xab62a882ac9897 0x7121d5c3ab1195))) (q (q (w 0x30644f541c58aa6 0x84e0c782129197 0xb2a14acc190529 0xb041b542cb8646) (w 0x27ae1888a0c86d7 0x28362fb868b17d5 0x195c3fc857713c9 0x1ec42e88a3493cb)) (q (w 0x1ede2c18b9b0f6e 0x196c32e863d0ae5 0xbd45334573863e 0x17dc25a89c313ca) (w 0x28d65bc88a10d16 0x132455084ab1635 0x1fdc080881913ca 0x329448d8241146a)))) (q (q (q (w 0x178443788891142 0x1a2c2fb86211802 0x189a51ac54116f2 0x2fb2533c6090592) (w 0x17845d1865b0772 0x30da5f6c5f70c42 0x2a846434c378992 0x1c4463c4c878992)) (q (w 0xbd44e14c93927a 0x23fc1208cc312d2 0x17dc4318c81194a 0x32062f08b790d16) (w 0x25a24b0c9610721 0xc0c48a4cc38606 0x2c04239491585ea 0x90448a8c871002))) (q (q (w 0x1a2c33185f7195e 0xbd45f6491596f2 0x1cf4144828702d6 0xe443878bed9336) (w 0x329448a834704d6 0x28343108c8108c6 0x1f6a48ac5f70d16 0x320617a83031386)) (q (w 0x297c3fe84bf186d 0x2de448a88571902 0x28d434586210bc2 0x14843db49158bee) (w 0x3294640c883186f 0x21c443e83470316 0x2de4310891510aa 0x28d450685f70d16))))) (q (q (q (q (w 0x2fcc45b49158a82 0x24542a08a359802 0x11fc5704c878bee 0x62c38787610546) (w 0x2fb62c18bed195f 0x222c669c54117e5 0x9ac5f688b099ab 0x2f7c4558873194a)) (q (w 0x18843148bf30c56 0x1a2c5bc8cd508c6 0x321c50685410bee 0x2d3c3904915922a) (w 0x90426483851612 0x2fb61a388ff177e 0x245416a868b14d9 0x321e1a38c92922b))) (q (q (w 0xad248accb51229 0x168a2f6c5e10bda 0x2841f38515085e 0x2861e881a300b2) (w 0xf9a217c53d12c9 0x17a4176496580d2 0x27ec0ae8ab703e6 0x15ac29e85bf044a)) (q (w 0x5f43a94c938cf6 0x9cc2ff8ab70526 0x1d4e4028c568527 0x315e15d80f7154e) (w 0x2f6446a8c5f0279 0x317e06e84b5065e 0x98c0f58221153d 0x26c05880ad0406)))) (q (q (q (w 0x116c06b80df11a6 0x5a101c07913ae 0x327a54fc44d0886 0x14840dc4cb581d6) (w 0x2f463478bd099af 0xad409a82290299 0x13cc2f185f105e6 0x23c0c08ab51696)) (q (w 0x15dc1dd8421011a 0x17f442584dd18ee 0x160c4358521096a 0x245c48f8ccf1202) (w 0x60c3b185088453 0x197c2ac85ed0f56 0x266c0248c8885e7 0x14843908723193a))) (q (q (w 0x53404d8ba08bdb 0xccc10681f305d2 0x15dc1dd842105e6 0x136c26e8c770992) (w 0xba648085fd1096 0xe340aa87cf00f2 0x24042c185210bda 0x11cc19d834b034a)) (q (w 0x31ec11487f30606 0x22141bd88d11216 0x21ac48b8241123e 0x1f2c53f42f3913a) (w 0x184c5608039199a 0xcce5ec852b09ca 0x1744385816f0511 0x1ae43b185030a12)))))) (q (q (q (q (q (w 0x148463c87b10f56 0x12d419989010b06 0xbdc18083030fe6 0xd34072847305ea) (w 0x11f444e82f3102a 0x221423f88d11216 0x247c5e889170482 0x3da072c91510d6)) (q (w 0x1fcc03482f394fe 0x25a416f830301f6 0x245c12080e5053a 0x247c435888517a2) (w 0x16fa072c37b122a 0x15ac33d8293185e 0x32d444e82bb0a7a 0x2454425868f08b2))) (q (q (w 0xf2c63a447f81ca 0x14ac27285151402 0x2504523829f0306 0x160c39089010e86) (w 0x55456e838b0b02 0x22743f987cf068e 0xdec62b8c5f0406 0x90448f80e50bfe)) (q (w 0x2454435847f122e 0x35c06f81a88407 0x24043098a990562 0x1fcc0a88add0b06) (w 0x227413982bb0d8a 0x80c40a834d01d6 0x17fc23f89170482 0x247c435884b01ca)))) (q (q (q (w 0x24545e840e5922a 0x323410f81aa8353 0x2f02101c5311916 0x1e462480b1086e) (w 0x1164118823f0f9e 0x116464981a888ff 0x6a648a884b0d1e 0x11ec03c845b1565)) (q (w 0x55409485ed8f9e 0x266c0c68c888253 0x14843908723193a 0x31dc1e0806a8cbf) (w 0x1f3c03c845b05d2 0x148432f838d02aa 0xd2c0d289010b06 0x1fcc18184730676))) (q (q (w 0x23444858c7b0452 0x245c120891f06f6 0x1102035c88510d6 0xf0c20485690ed6) (w 0x1d143bb84810b5e 0x279c3d587ad02a6 0x160c2908c7915ba 0x24020d2c34d0482)) (q (w 0x1fcc25a81a50666 0x11cc17a83010606 0x11f40358815069a 0x247c07284630c8e) (w 0x21ac0d489170482 0xe2035c915110a 0x14545608a9514fe 0xf042c084e50a56))))) (q (q (q (q (w 0x32fc240866d1202 0x27a4442891f10d6 0x1fcc3a487b1096a 0xbd418187150e2e) (w 0xb7c1a389691452 0x118c442806b113a 0x90448f80e506f6 0x245443581a9122e)) (q (w 0xe2c1e081288073 0x1c8439d8481070a 0x1fcc1a38b4f0d6a 0x118c62b8c5f113a) (w 0x1202035c915123e 0x184c272852b173e 0x160c39089010cc2 0x54456e838b0b02))) (q (q (w 0x247c1a686c50fe6 0x1fcc50587ce8253 0x1c841c5815102a6 0xd34094889d169e) (w 0x247c231806b102a 0x245c1208039122a 0x245443580e50352 0x1ae1608aae8073)) (q (w 0x13ca072c7e50405 0x19642f48a0307be 0xd7461c89990af2 0x17f416083a5073e) (w 0x178c2f88ac88253 0x4a457589ca834b 0x1a4c42581a98582 0xba648a80391166)))) (q (q (q (w 0x1fcc09180950bd9 0x5bc1e085fd16aa 0x1d24144848102da 0x1c544cd873d0db2) (w 0x1ee449e82f50e1e 0x2274135835901d6 0x2344485846305d2 0x1a4c63d881510d6)) (q (w 0x245448f80391166 0xa6c3a88752812b 0x1a4c04a8885059a 0x245442580391166) (w 0xc0c5aa87f28073 0x1fe4637409585ea 0x48e33c8aa1194e 0xe1a01cc9150072))) (q (q (w 0x254655429b9946 0x28453f409598f6 0xf9a050c07d01a2 0x1ad424083c109ba) (w 0x1f4050881501d6 0x1d3c44e83470a8a 0x2542050c68f123e 0x13e420387330c6a)) (q (w 0x24341f685af0b66 0xac3b6823108f6 0x1bf40b581d50e6e 0xa240c186e30d56) (w 0x1ddc5078b171676 0x1eb438b86b90e7a 0x6c423187b10f52 0x2e6c2c1834704d6))))))) (q (q (q (q (q (q (w 0x24040688a7f0082 0xc0418187f30142 0x242c231864705ee 0xd1c2a2807d11a2) (w 0x2543478917123e 0x17f401c874f113a 0x752050c915110a 0xeec29b80930412)) (q (w 0x2cc04d8183077e 0x2c450783e907ce 0x1c043e7874308b6 0xa1c40a8231048a) (w 0x245c0508a5f12d2 0x1f442580950d1e 0x9ac2a285fd123e 0x221401c874f113a))) (q (q (w 0x251c6014095922a 0x6dc01c81b1012a 0x48c01c89151096 0x69c53e4039922a) (w 0x4941c5409587a2 0x21c406687de8143 0x69e63f8888824b 0x21f40dbc0cd0fd5)) (q (w 0x21cc06687e085d3 0x1f6c066895487bf 0x101e1e08c8e87db 0x22844848cbd1135) (w 0x12fc584888c8af3 0x21f44558bed15de 0x54c3d345b3920a 0x1f4c40c8b010dde)))) (q (q (q (w 0x1a2c51a89e5159e 0x283a2f6cb790bee 0x25222f8c3471836 0xd1c57385f1186e) (w 0xd645f345f18316 0x2bf42d888030ef6 0x1c7c3df8583097e 0x17c45ef88731162)) (q (w 0x15e42d9818b0bda 0x2fc5bc811b0c8e 0x116c2a0843b0ff2 0x2a8453682db09be) (w 0x195c2b089c305ea 0x12d42fb8bb70bc2 0x321c43445798d16 0x255465989470ffa))) (q (q (w 0x15e4437885710c6 0x1a2c05f864714da 0x15e65bc84b50a32 0x1fc42d8c347197d) (w 0x62c1a38c81019a 0x32941ef83ed05d2 0x29b45db812505b6 0x191c2bc81a716f2)) (q (w 0xba634580bf0072 0xba41efc603176d 0xb5453642e98d16 0x2b72174c68b05d2) (w 0x47c0a343ed8b16 0x1c543a186d90e42 0x2f0410d411f82a2 0xa940c5890101ca))))) (q (q (q (q (w 0xa74435847f023e 0x31ea072c35901d6 0x14ac15c411f85d2 0x2b7456f85811202) (w 0xd3412081531722 0x247c48b87cf1166 0x116422d82f50652 0x312c26f8b550246)) (q (w 0x221406687f3096a 0x21ac4258039018a 0xba408f88150bfa 0x15e6653867688ff) (w 0xaec11289fb0525 0x19ec22c889d0b7e 0x15ac42580e50a7a 0x15e448f855b0fe6))) (q (q (w 0x27ec08288b281cb 0x11642df822501ca 0xe42b5853d0cf6 0x11fc08f88151096) (w 0xa543ca40e585d2 0x25fc15d82730572 0xbb4452862d113a 0x13942958a4714c6)) (q (w 0x1c8448087431282 0x2b741c585810b06 0xdec664834d0482 0x286445942938bfa) (w 0x245c091891f0526 0x47c40a847f01ca 0x21ac4258039018a 0x19e411440e585d2)))) (q (q (q (w 0x21ac34988b30482 0x1a4c1b8868f122e 0x14ac6638332823f 0x2822114c5fd09ca) (w 0xd341208c790bae 0x24041148b908527 0x12d408f88150526 0x33406480cf0fe6)) (q (w 0x242c01c80c5110a 0x22cc33c891f11a2 0x1a3c48b886b0d26 0x31da08fc2e901ca) (w 0x17f4272852b1402 0xa4e0ee89348453 0x24042c185210316 0x1c844dd89410452))) (q (q (w 0x315c44e83470142 0x8a643588b30482 0x1fca14ac6131195 0x1f3a114cc5f0452) (w 0xe2c0a982b993ae 0x22740758b4f0e42 0xcce40a834d0d8a 0x229444e82bb0529)) (q (w 0x1d0c4a08901148e 0x28456e87210b06 0xd3419987f302a2 0x90408f8229102a) (w 0x1a4c48f89171166 0x17f407286790d1e 0xe406282e910d6 0x28413f80388143)))))) (q (q (q (q (q (w 0x147c29188688073 0x3961bf879a8143 0x12d40a089d70121 0xe208fc0dd065e) (w 0x147c43e4039890a 0xfb437d42299106 0x331417b83010dca 0xa5636086fa84ff)) (q (w 0xba64598693193d 0xcbe0b381650561 0xcce25584b11761 0x8161cf82050749) (w 0x1bea1b8c4b50fcd 0x19d2186c2fb061a 0xa1a1bfc2f50702 0x116c1f4438184da))) (q (q (w 0xc0411e896887db 0x3b459782a888ff 0xaa61a38a29141e 0x8122bcc16d0009) (w 0x15e2102c3290d26 0x15e614e800704d6 0x34a2d9c16d0ded 0x175e1d3869f0d8e)) (q (w 0x17b61ab8185140d 0x17c612082450f75 0x16232fc2c51869 0x26c05646758872) (w 0x19de0768b188137 0x19dc4a088c709e9 0x32c355469f84d6 0xb741d646c1818e)))) (q (q (q (w 0x1b160208830875b 0x2e92186c6c10619 0x1fe45d846c18bfa 0xbd41818be106e2) (w 0x1c2e16d88b68dc7 0x21ca082c3230209 0x207239bc2db05aa 0x1f44e6473d992e)) (q (w 0x17a455b474585ae 0x112421a85c48e9f 0x1dae22283e68ea7 0x5d4129859903e5) (w 0x14fc2b585e90c7a 0x14642f4828e8a7f 0x15ac5e7815f1306 0xb0c312415f8a76))) (q (q (w 0x28841b7428f8c12 0x14662988c8c8587 0x3272127c24f03e5 0x63435745998316) (w 0x2a340dc80c70196 0x10241f787d702da 0x160c66889f70b6a 0x25043c986b90de2)) (q (w 0x18643c887770f12 0x189638189068813 0x8ee183823b0719 0x1d12183c52b07d1) (w 0x39c13046af82ca 0x98622385c081cf 0x22aa223c3c10a11 0x18622e0c8b10a3e))))) (q (q (q (q (w 0x172c53a4703983a 0x26ec20485b516ee 0x1e443bb87891282 0x702204c5830c32) (w 0x30f466841c18606 0xe123a2c23d0602 0x2aec07a477b8696 0x1e6e05b85d68f2b)) (q (w 0x1e9e437834710ad 0x14e61e685390a2d 0x2fa3dfc2c91551 0x130c47749098cfe) (w 0x1e3430c49159226 0x21fc5be88ac9293 0x3ec466875492ab 0x25ac47d4755954e))) (q (q (w 0x1eac4d886190a46 0x58448749839656 0x7045be86250fda 0xd3439489310eee) (w 0x203c3d887a90f5a 0x155c2a884c51656 0xb044ce887f115a 0x225c46c890b0576)) (q (w 0x260c23787548383 0x2192312c8d91216 0x225c0e086251806 0x189629e8b688383) (w 0x24523aac59515f5 0x26020e0c8ef0382 0x2c423f6c2410a42 0x7841f8844f0b4a)))) (q (q (q (w 0x21fe5f48720901f 0x220c1a38241070a 0xc2c33f86951112 0x21cc443885513c2) (w 0xb5416e82db0fba 0x24560c28c1e921f 0x193409086f3053e 0x24c43908743074e)) (q (w 0x31c142816f02da 0x1c8c4cd826b050e 0x281a4c0c241070a 0x31c4c08633122a) (w 0xa1c3908743074e 0x9ac142816f02da 0x9041c287231336 0x18bc2b08b7c9303))) (q (q (w 0x19fc27287f709da 0x2c7c0b589810fd6 0x9ac30f861d050a 0xe4439189311336) (w 0x9041c287210e86 0x16043364981904a 0x248450781830a26 0x260448184e50cfe)) (q (w 0xe444a0861f0c36 0x9041c287210e86 0x175a30dc90f104a 0x1a943988911093e) (w 0x19fc3fb45d7874e 0x40e08186f49223 0x24624c0c6950fe1 0x5b448a49838d2a)))))))) (q (q (q (q (q (q (q (w 0x1c8450e89d10de6 0x9ac090812b024e 0x3302090c0cb018e 0x62438b86b905ca) (w 0x2d5c4ed87a3023a 0x9ac0638121142a 0x2fa4380411d8c5e 0x246c08e82870243)) (q (w 0x9ac33f8695120e 0xe9c30d89811306 0x2df208ec90f104a 0x25043d186690b52) (w 0xa1c4b487010d72 0x27ca095c62f04d6 0x49c2b08a1d09ca 0xb963178a1516fa))) (q (q (w 0x283c5ae80490dd1 0x1e6438b89411452 0x31c06582e50f46 0x18bc61088630256) (w 0x19fc34a886f10d2 0xe9c08e886d0fb6 0x209430f861d05ba 0x1e9a08ec90f04d6)) (q (w 0x15e414242e59802 0x16a613587170d72 0x159411d81270ca1 0x1aac4cd8b670e46) (w 0x9ac2bc8677050a 0x31c06585a90f46 0x30022d4c343067a 0x23aa30dc61d0c3e)))) (q (q (q (w 0xee43d0873f08f6 0x1bcc06688ea8de7 0x26f438046f38b9a 0xa140c58521038a) (w 0x13bc5d3816b120a 0x172c31886f304d6 0x15942b083a70c9a 0x23aa379c91b0ac6)) (q (w 0x131447c49078946 0x1c5c35c82870b52 0xe9c48386f30f46 0x2064489833d04d6) (w 0x16a61a3891b068a 0x9ac35c8b4711d5 0x241c32846f3868e 0x1a542d486f30f46))) (q (q (w 0x2444172861b1242 0x187416e811d068e 0x243c41282c90c3e 0x2f8c2908ca0823b) (w 0x139426288951126 0x5bc23d83b909e2 0x22042e885d302d6 0xd2c5a3828b1912)) (q (w 0x1e8c1c2873f0d72 0x285439187610f42 0xe9c25189eb024a 0x224412087df112e) (w 0x215c44f889b104a 0x5444478890824b 0x226c12081251002 0x227c33f86951142))))) (q (q (q (q (w 0xb7408e88570fbe 0xb54164861f0c3a 0x1384276411d921e 0x1d940dc850502d6) (w 0x17e453b41258d42 0x144402b81aa85cb 0x1c1432744e18a26 0xc4406684a3050e)) (q (w 0xd7c18a8b368b53 0x2ab218ac3211546 0xc0c5434321844e 0x186e15f89a886bf) (w 0x2f230eca7911e5 0xa5404240bd82aa 0x21e401c887a810b 0x187e01c8758852b))) (q (q (w 0xa9a30ec5250c39 0x16d42c188ed0a56 0x23e425584df0876 0x2abc4798243097a) (w 0x1f1c349831910c2 0x1ddc25d88390496 0x12ac30e86190f22 0x1a4c18c88610c76)) (q (w 0xa9e25d88390582 0xb041538b8f11e9 0xa3c47342a78976 0xa9c01c86cd0d26) (w 0x27243098c72851f 0x16d42b08ab90cba 0x1ddc26f843b0b6e 0x149457886190f22)))) (q (q (q (w 0x1ac16088e50496 0x20d4475831910be 0x12ac1538039051e 0xe7a147c693097a) (w 0xadc191817d1872 0x77433442a79652 0xec45a0855c8633 0x8400b8b5f177e)) (q (w 0x12c457b45b5803a 0x1a4c29285230b6a 0x1a4c0d4461d8a3a 0x6a43c788388353) (w 0x26fa0d4c2c10072 0x10240d288df0a56 0x2bc419386551396 0x1ac125812911ca))) (q (q (w 0x20d4470885f10f2 0x191c47388eb06e2 0xe9c1b582c116f2 0x4a60d485fd0d26) (w 0x191c09488c1054d 0x8407041298d26 0xb042608b81154e 0x1ac29288e4834b)) (q (w 0x2de4473883510be 0x149403588f28353 0x2de443088f51072 0x1e3c15381a480d7) (w 0x4a40d4803900d6 0x1a4c55082c1051e 0x1ae1608c03096a 0x2d0c094c6150905)))))) (q (q (q (q (q (w 0xecc1da8bb10072 0x1fe42018021002e 0x1a4c4028aa100d6 0x2ec2035c2c1051e) (w 0x146a0d2cb430072 0x91c0e841a98bde 0x18443a041d180fa 0x21241218395177e)) (q (w 0x1bc407d805b00f2 0x2f4c30e86190f26 0xedc5a0832103a2 0x84201806b1712) (w 0x2a844208017003a 0x1a4c5f284c10976 0xe5455f8bbe83a3 0x1e4c37880fb00b6))) (q (q (w 0x2f4c0d5861d0c32 0x1ac5c483b71682 0x210400b801d0042 0x272c1d2823117ca) (w 0x12ec2608aa10806 0x2d042d18c2b0d26 0x7401084030762 0x130425d8aa1002e)) (q (w 0x273c070424b8d26 0x1a4c52b82cb048e 0xc8c4cc839e848f 0x744123818110ce) (w 0x8412581e103d6 0x130425d8b5f002e 0x1e020e8c6931542 0x1e2424186110b32)))) (q (q (q (w 0xb5c5e9861d0c32 0x1ac5c48b5f03a2 0x130c58d8be51082 0x8420183b51682) (w 0x12ec5508017003a 0xec445786930982 0x5c010801d1682 0x12ec55084c10806)) (q (w 0x2d9c42841d18d26 0x9e41288376848f 0x88615582b10442 0x92e471805715ad) (w 0x332a128c2c1142d 0x9ec061428f861e 0x1a5405f42a788de 0x224c01c88908597))) (q (q (w 0xc8e24288a88643 0xc9e37e876d0ad1 0x1c8215ec6950579 0x14a4278436b96a6) (w 0x146e13c8b368813 0xab22b4c2af0746 0xe1230ec6330c62 0x17e46564633860a)) (q (w 0x2b2a32ac6990c9f 0x5a428b46cd8482 0x20e430883cd02ca 0x1d0634a800c8de7) (w 0x288a424c4ad0805 0x160c3c048518a76 0x78c3578591108e 0x7bc00d8015003e))))) (q (q (q (q (w 0xd1c13589f48b23 0x18bc54482c90efe 0x29644ac8783109e 0x7c2c187710a8e) (w 0x1abe303801b002a 0x176433984d506e9 0x7a42a3867d16e6 0x31421bac60703de)) (q (w 0x58c0f1895f0bf2 0xdd42a0854782d2 0x17ec19b43758592 0x7bc0b1816703c6) (w 0xdd61ba8ad0866f 0x1dfc3c0818b0d5d 0xb7416487570926 0x5a400d8015003e))) (q (q (w 0x16041ba885315a2 0x6c00a801f0eb6 0xd1c4c2839086eb 0x124c3c1877f0f02) (w 0xb7416a82c90eae 0x1d6c0b4862f15a2 0xdd400d8015003e 0x24d429081dc8d5f)) (q (w 0x1ec42a08959108e 0xe4438987170eca 0x124c1a387810316 0xb5416487830efe) (w 0x17dc2a6875702d2 0x7c00d80150c0e 0x214c357884f15a2 0x6c00a801f0eb6)))) (q (q (q (w 0x2dcc2a3437586ea 0xdd4249c5f90a82 0x319c03b826686eb 0x58c00d81e303a6) (w 0x99e2a181e902ca 0x191c2fc852918a1 0x78e0b4816303c6 0x12405b80290dd1)) (q (w 0x1824164832e816f 0x6c00a801f0efe 0xcdc01c8bb28a8f 0x59c2fd82d5052e) (w 0xdd441c81630036 0x144c2dc8bea866f 0x14ec27681650c0a 0x15360b485f902c6))) (q (q (w 0x16e62fc853b1311 0x2c5c1c8819117ad 0x1ca438b86b9141e 0x18bc135864b0f46) (w 0x180c4298547068e 0xc142a687810b72 0x13b42b0856b109e 0x5a40b185f90a76)) (q (w 0xdd441c875b105e 0x6c42583370f06 0x99a1bac01f002a 0x151c14e84f705ba) (w 0xa4a133c3751096 0x1c4c38b87650f62 0x1d5c0c583910a42 0x160c2a3834704ce))))))) (q (q (q (q (q (q (w 0x6c19b87830eb6 0xdd4423801f002a 0x124c3b742679096 0x5400f884b04ce) (w 0x257c37f42678036 0x78c427852914fa 0xdd4133883d0c0a 0x7a40b481651096)) (q (w 0x99e2b586c083c7 0x1e3a19bc2bb0f1d 0x12cc4244375858a 0x15364a986688927) (w 0x103425345b98c5e 0x129e2428758881b 0x5400f852b0de6 0x1abe41e85fb8036))) (q (q (w 0x20d226ac4d50ff5 0x284a360c1e3090a 0x6c00a801f0792 0x5426187788dd3) (w 0x1c0c3b7801b003e 0x543bf875b0d5e 0x300a37fc01f0036 0x1bfc40e882f85a2)) (q (w 0xb444d746ff9042 0x20f628e8523103a 0x1b0435788210dfe 0x1de4410833703c6) (w 0x6c00f80150d82 0x14f44218506866f 0xa1c14585d10366 0x1dc44eb845d018a)))) (q (q (q (w 0xe1411f82410f0a 0x1e2439486b91376 0xcec18286190f26 0x59c0b28615056a) (w 0x541ba87570a46 0x13ca0d9c01f0036 0x5a40b183bb0aee 0x11b420141698bfa)) (q (w 0x5a42fe83c90dd2 0x1344269837686eb 0xdd4241846d0806 0x213c0f781e902d2) (w 0xad4357875b0366 0x1de40b381650c2a 0x59e00d801f002a 0x283c52784d50edd))) (q (q (w 0x543bc87930e2e 0x18640c5801b003e 0x540b3877f0eb6 0x1abc291801f0036) (w 0x7c00d80150eae 0x324067839282d3 0x31643b841b384d6 0x6c00a801f0a3e)) (q (w 0x1a3c4d041ef82c6 0xdde1a38b9a86eb 0xddc22ec4c30edd 0x213c3ec8375108e) (w 0x262c17a83050606 0x7bc30c87891282 0x7c00d80150efe 0x314068816883df))))) (q (q (q (q (w 0x1de419b816703de 0x1d6c0f186af0d82 0x34600d8015003e 0x59e26084bb0805) (w 0x59a0b4c0c907ed 0x7c360877901a2 0x1d5a068c01b002a 0x148c39e41678722)) (q (w 0x187c0e8877883c7 0x34400d8015003e 0xcde26287fa83df 0x78e068851d03c5) (w 0x1e4c2c8871702cd 0x7c0f186190b72 0xd64068801b002a 0x11740f7884f066e))) (q (q (w 0x59e00d8015003e 0x59c0f1c4a71071 0x59e00d8015003e 0x212c0f7ccd301a1) (w 0x21420b3c167066f 0x1e3c0f143758d2e 0x234c3bf80d10582 0x6c00f80150a8e)) (q (w 0x1a6c3b8416782ce 0x2a141188243074a 0x1e2c3788931072a 0x186401187850f26) (w 0x37402d80790eae 0x7a407b80fb1806 0x1de43c7877f107a 0x3441668835090a)))) (q (q (q (w 0x208400d801f002a 0x20d4242877908ba 0x6c00f801502ce 0x8c537884a8047) (w 0x3440b38821059a 0x20d424288388047 0x78e160878e82cf 0x1e020f4c3511679)) (q (w 0x6c00a80238046 0x30045354377803e 0x17e42948a7d0a26 0x17ec46943a58c0a) (w 0x6c00f801503de 0x7c00a801b0046 0x13144d188068037 0x8e4a98c78803f))) (q (q (w 0x16e20f7c6110f01 0x120a1fbc51f0b06 0x6c236c3b50766 0x1dfc1a3876e89a7) (w 0x193226ac6150c1a 0x183426944f3893a 0x9ac18281148a8f 0x17ee4a98b9a8b23)) (q (w 0x184446987810a3e 0x151c3b784d30c0e 0x151c26a84828a8f 0x135600d83b50766) (w 0x1dfc1ac84c5100d 0xed41d984830c2a 0x8ac2d145478036 0x1662288c5170a22)))))) (q (q (q (q (q (w 0x1ec40f6460d8a42 0x7b638987170eca 0x11b600d860708d9 0x1e0230fc26b1185) (w 0x169c28e851f0a22 0x6c1fc83b3076e 0x234c331851f03de 0x25045cd41ef88da)) (q (w 0x18442fd87808d2f 0x7bc23688d30a8e 0x2d920f7c45d09a6 0x129c5a1446d8a6a) (w 0xffc1f983f903de 0x17e44fc44a78036 0x169c25388410a82 0xfe41d883ff076e))) (q (q (w 0x129e323801b07e6 0x7bc25381a50eb9 0x6c1ff83f307f2 0x129e12185b683df) (w 0x26aa236c60508d9 0x16245b744d382a6 0x35c06f87788a8f 0x19c03887788d5f)) (q (w 0x2d7c00b81ee8d83 0x11345ad80210dd3 0x1fe426f84bd0dff 0x19404d473d8cfe) (w 0x19444ab899280cb 0x266c49883968137 0x8fc0a9838c872f 0xf4e1e987548eb7)))) (q (q (q (w 0x335a3aac18b1495 0x90431947858482 0x1f8c13c81f28f1f 0x1f8e11785a28fb3) (w 0x2ca3fdc4e51175 0x29540a0483d80f2 0x5541c648478276 0xb0423048498616)) (q (w 0x17e4272840888c3 0x15761e6855c8813 0x212e2728b13145d 0x44039830707ad) (w 0xd1c43f8386860f 0x54c5f748518616 0x21fe03c87c090cf 0x31b245dc683164d))) (q (q (w 0xf2400b48c18aea 0x281451b48c39682 0x18440ba85390f06 0x17f42728c9b166a) (w 0x5d628e8c950452 0x123421584110331 0x10ae1a38aca8823 0x14e626f84531271)) (q (w 0x2c2c483c9fd17e1 0x12cc544873713c2 0x132c44389391112 0x14e424d84591876) (w 0x1c4415245398286 0x222443d8b030e23 0x14ec3ff8c011816 0x123c42a818b0a72))))) (q (q (q (q (w 0x21f42fc8cad10e2 0xa544434539817e 0x62c29c8c809223 0x2fc43e848f10aa) (w 0x21c46008889068e 0x2fcc43985f9195a 0x188430389110a82 0x278a247c5f90a82)) (q (w 0x160c0c58521162a 0x21ec62a88788a73 0x185c4ae86270c0e 0x1d8c29c88550a86) (w 0x1c343d887170f56 0x21cc3458887068e 0x220c33f88890d32 0x14e62fc848f0d2a))) (q (q (w 0x14e629c88d910e1 0x18861fa84b31789 0x1c3655d83db16c9 0x13841f3842d0a21) (w 0x3543c1809507a2 0x1a544fc870d01ea 0x13941d686050cfe 0x243c2fc852914ce)) (q (w 0x1a2c29c887d1552 0x30445d3442d891e 0x17e41d6842d0776 0x14e443e84e50a52) (w 0x36c01980f4875b 0x1394554890f075a 0x1a2c29c887d0a52 0x292019c5f9091e)))) (q (q (q (w 0x8fc26943ad845e 0xf044d682b4885b 0x123e28285030306 0xa54169c60705a5) (w 0x62c3db44d3910e 0x20da29cc521068e 0x662386c7170ec6 0x137c25d844908a6)) (q (w 0x342ed89628ec7 0x1e244a08400801b 0x16fc12685a48f6f 0x146c1ce45bf9756) (w 0x146e2fc8bc6873b 0x1eaa41bc0331109 0x1c3633487b10e1a 0x28a086c0c10219))) (q (q (w 0x28e52885f50932 0x2e4a24cc485106d 0x31622fac53d089e 0x8c40dc883782d6) (w 0x130c444490f8bea 0x324224cc49910f6 0xf4a126c24d1396 0x15b458743d38c22)) (q (w 0x19264a486489223 0x21ea1d6c4390759 0x24d643c8439890a 0x24e622184bb0331) (w 0x5d2334c3470cd1 0x134c44282950cf6 0x139443e49538c8e 0x147442a8ca90a46))))))))) (q (q (q (q (q (q (q (q (w 0x258e25d829492b3 0x12c441088c315a9 0x94c31e896314f2 0x20842fe856b12b2) (w 0x134c442829502ea 0x31720bac9530c8e 0x254e14a8a790982 0x94e41082530c7a)) (q (w 0x254a126c6910499 0x17f41298ca90bd2 0x94e33d853d0ad6 0x1a462c0878715f1) (w 0x254e43981d10529 0x145a4acc4c30529 0xf34272852b0456 0x167e2cf85a30c22))) (q (q (w 0x1ffa2d1c4c10529 0x254c0ba84c50046 0x1e1c43e88891106 0xa5412989590b3e) (w 0x168c32384d3110a 0xef404684208047 0x5d629383d2811b 0xac214ac3d51189)) (q (w 0x70a1e9c61504f6 0x6620e1c25f0d36 0x1dd20ccc4bb0982 0xd1c2c1870d0b96) (w 0x4c06d86208b47 0x1dd616e886c8c43 0x72c28b83db0811 0x18142728541038e)))) (q (q (q (w 0x1c044a08b6e838f 0x15542e7828e8397 0x1e2c49887930d72 0x19622880648aab) (w 0x42c15a80530299 0xcfc354405384f2 0xf443e5410b8692 0x11c432144518c26)) (q (w 0x229c18587e68c87 0x15be300856e918b 0x1f2a3b8c1ef0ee1 0xa623e5c61307aa) (w 0xcb6300817d065a 0x9cc51f898d1195 0x21e421c88849197 0x239c01c88f48873))) (q (q (w 0x107c20c8ba692a7 0x119424e848a92b3 0x18bc5a987008917 0x18bc5a9878892c7) (w 0x9e613c89989303 0xf924c2c23f1091 0xecc1d887710a62 0x263622783e89313)) (q (w 0x278a082c68f0209 0x212a395c5cf0e56 0x6c1b0484b8a52 0x2666237878286c3) (w 0xc241c281f90c95 0xe144ab8a1483f3 0x27d24abc3470616 0x32624cec26b06b2))))) (q (q (q (q (w 0x181c52c40a18142 0x212e27b884a9353 0x2a02006c67d0019 0xd8c30d42cf859e) (w 0x19f62fe8a008c37 0x30824d5c69b18d1 0x6c29f49ad9456 0x81625a82048a7f)) (q (w 0xc9a0afc5f902bd 0x113449c43278aa2 0x26be60c8a989273 0xe923a9c68f0ea5) (w 0x1a6c18a43a589ca 0x100e20185b4862b 0x8822dacc191195 0x53c0414221865e))) (q (q (w 0xcbe30a848e8107 0x2920d9c3a70365 0x123e05980ad0446 0x23e44498bd51151) (w 0x26f61dd83e89197 0x24624e1c4591175 0x240a4e5c86d0a4a 0x81c0a049cd8a3e)) (q (w 0x211a01bc037108e 0x2462103c15b1662 0x15444aa49cd939a 0x24461dd891092ab) (w 0x86a4e7c27b175d 0x279634d89d1891a 0xdba4f3c3f10971 0x22ea1b0c36101a2)))) (q (q (q (w 0x87c28948bb96a2 0x190630585e90c82 0x5d425d83bb0805 0x5d62d384f70aba) (w 0xecc1da81290efd 0x23c2ba84208253 0xc8e19188a6876b 0x2c8c0dc44039166)) (q (w 0x14ac1df84f08373 0x1394295896693e7 0x22c03249678c22 0x250455885c280cb) (w 0x289c390851d0ac2 0x27de31783871462 0x2fba4fcc53b1815 0xe446f49fd82aa))) (q (q (w 0xe425d88ec9403 0x130425b8bbe9407 0x237c01c88ed1406 0x280650088ec9407) (w 0x281634584b509bd 0x1134504c7f9177d 0x1a2c25d84b5140a 0x12d45da4a059402)) (q (w 0xd341b588329417 0xbd419488ab02a6 0x2414262880d1416 0x280c3e4862d0c72) (w 0x12ec5048cbb1402 0x2efa194ca01096a 0x20ce50084c10976 0x147405083bb1145)))))) (q (q (q (q (q (w 0x131440681530f86 0x28144808a0109ba 0x23fc1228679120a 0xca434988ab0d1e) (w 0xca64198a030f92 0x20ce16d8b471169 0x228e33f8607176d 0xa6a501c0bf1205)) (q (w 0x28161ac8151104a 0x2ca504cc0310d9 0x1dd45044a0b883a 0x144c2c086688eeb) (w 0x1d0c1c88a029413 0x12cc3fa88330e02 0x1dd45d48b9909be 0xd1c16a888704d6))) (q (q (w 0xb6c45a82c9113e 0x132425f83df1242 0x135a419ca6d11d2 0x3fc60749e793ce) (w 0x1a41fc87d10186 0xf9c26b80f300f2 0x11642f285e7091a 0x2edc2a0821b16b2)) (q (w 0x2fac4818c791232 0x118c24083c10bf2 0x2c1416d88b5109e 0x1ec438a87490db2) (w 0x221c47b893d0e2e 0xf7c490835905aa 0xb2444f8833102e 0x28122f3c8e914da)))) (q (q (q (w 0x2e6425987f5019a 0xb6c45a84bb0982 0x20cc40b83df1242 0x23a42f382c9113e) (w 0x137c53682d5110e 0x246429c8a028db3 0x1fe425d8b9908a6 0x227c16d88b50eea)) (q (w 0xf7c4908a6d0592 0x1b6426c86d90bce 0x157a26cc4dd07bf 0x3ec07b8aa701ae) (w 0x134e26984dd85aa 0x9042d185610249 0x49629085830316 0xf9c06a83d10eb9))) (q (q (w 0xda2afc82b01ea 0xf6c1e5840918a6 0x1a4079875d08da 0x139408e89d30abe) (w 0x6c430285f91586 0xa0426c86990eea 0xf7c4a58541053a 0x1c4c2fc812489b3)) (q (w 0x150426c89030722 0x260c4a58775068e 0x4961ef867f1242 0x134c09288d9113d) (w 0xf7e4a580be824b 0x2b92269c9c70f81 0x121448e44d98a42 0x35c3ae455f824a))))) (q (q (q (q (w 0xce451645a381be 0x1b6624d84208bcf 0x25ea1ebc53107ad 0x2c9a186c9ff061a) (w 0x157c47447758d0a 0xeec22783e09067 0x20cc0ba88f6909f 0x21b44e585231206)) (q (w 0x272e29384e09307 0x240c4b586110351 0x19b40c1818b0b02 0x1e244a083cf172e) (w 0xb3445a83470c32 0x157c47b88051022 0x20bc4c188e910da 0xf340d449d39242))) (q (q (w 0x1604481896b0c22 0x2e5c33681830316 0x157c47b87891282 0x20bc43689830c32) (w 0x6a6490834711d2 0xb344e985a301ed 0x26ba0d4c1a9116a 0x227c40886150c02)) (q (w 0x23dc4e985a30352 0x23dc26188e90abe 0x24720d4c8e90abe 0x219a0d4c1a909ba) (w 0x13761a286191366 0xfbc52186cf1299 0xfbe2e9846508ce 0x2d8a232c2451091)))) (q (q (q (w 0x61c28245a387a2 0x96412745058b0e 0x161e2fc89f8849f 0x2d5a367c4a312ad) (w 0x1d41f448118946 0x1ca45994075877e 0x20be51e89510f62 0x1314493834d0ffd)) (q (w 0x9ec0a582ae9093 0xb042308aa70f06 0x2124444861310e6 0x220c0cf87891282) (w 0xcc442888902ea 0x221449a8023110e 0x3543c1414b8066 0x1c45ff80f8929b))) (q (q (w 0x138c11083d50f06 0xa744ca8613098a 0x52c42a81a10cbe 0x10e207cc0330872) (w 0x130c07c414b8066 0x8c44340f98296 0x203c5e481808297 0x14f462c83bb16b2)) (q (w 0x3e426181990443 0x10e21eac0330872 0x21f2271c0330986 0x2d141a680f90d2e) (w 0x220c11484e31112 0xcc44280f907aa 0x1e0e26284388cbf 0x197e32f87ff0066))))))) (q (q (q (q (q (q (w 0x2bb224cc49910f1 0x131c19c82010b42 0x1a1c192839f0746 0x3e4410860f06ce) (w 0x21cc16083d500d6 0x250420088890cbe 0x221c43e86190f12 0x220c32f887300d6)) (q (w 0x221407c83d50452 0x2c2c40840f98066 0x222407c887110f2 0x21ea1eac7dd09c6) (w 0x1ffc43c8485098a 0xcc44283d502a2 0x20ac4a643d58fba 0x2b5403e83cf01ea))) (q (q (w 0x24d4129888707aa 0xf564398033110a 0x221c3c489411091 0x5d443e45a18046) (w 0x21ec2d086190a46 0x138c4448879090a 0xf5442a8033110a 0x15742df43d590e6)) (q (w 0xd642aecc270a3a 0x104420d84150ffe 0x1d8c2608199098a 0x21c443c848510f6) (w 0x94c443869b01f2 0x138c4448033110a 0x54c583419987aa 0x6643484253868a)))) (q (q (q (w 0xcc44289350932 0x1d44cc811687ab 0x184459a89390a22 0x139443c848510f6) (w 0xcc442851d192a 0x1d624c86630332 0x16e41ac87830ffd 0x52c24c8075022f)) (q (w 0x221407c887107aa 0x8a408b40758066 0x3e4438807515f2 0x52c01988850332) (w 0xf3421c40758932 0x300a08bc03300ea 0x26ec57088550daa 0x16e430c83470f12))) (q (q (w 0x3e44388023110e 0x2be443e80750782 0x66408b82290932 0x6e2011c033110a) (w 0xce0c287170de2 0x23dc03ac24d0cf5 0x12f426381a481f3 0x2d0a0a5caa1022f)) (q (w 0x12ac2588199898e 0x4ca0dcc63914f2 0x93606682298622 0x182c2c984e51395) (w 0x116429888ba87ab 0x12ac2588b428823 0x66625e81988873 0xd1c0c5872b0e19))))) (q (q (q (q (w 0x1394293856e8933 0x291408e8bea89c7 0xa5614a87708a23 0x23da2b7ca9b14e9) (w 0x1443e045a19066 0x16e622c89c7170a 0x87232fc03911c9 0x8642c7818f0426)) (q (w 0xfbc3be418f86ae 0x3d403487708427 0x128c4ea42199056 0xfbe126821d8622) (w 0x20ac348c0d50ee1 0xfbc47246d581ea 0x2844d1472b8c5e 0x1b54262807d1026))) (q (q (w 0x130c48d872b0fe2 0x7441e683cf1232 0x23cc24288e4879f 0x23ca1e7c3cf0dab) (w 0x1cae47284850976 0x268c28e83bb07c1 0x246c2608b5f089a 0x130c26288131232)) (q (w 0x1cac24288f303a2 0x334c48b88e5079e 0x20fc4028770879f 0x1cae01182cd1716) (w 0x11bc3cb43cf879e 0x2a9c3b8827b0d1a 0x1c723b1c8051806 0x1d8c36a471d84de)))) (q (q (q (w 0x245c1e7889b0582 0x179c3ec43cf99a6 0x30e430a8b1d0556 0xe761ce82ae8bcf) (w 0x2da21ccc9490731 0x171a36ac531079a 0x1e0e22c84c10b4a 0x83c2e284c10b49)) (q (w 0x1a6c61c8363071e 0x185434d856908b2 0x130c00a8615073a 0xe3e34d84590daa) (w 0xd8c59b853d0f05 0x1a6c261838f06ba 0x5622c86d5002a 0x521aec3110731))) (q (q (w 0x95c46040158582 0x1f041eb89a486c7 0xef41f8801100e6 0x137a00ac015071f) (w 0x10c4312439d891a 0xf5e22c89e5002e 0x23e4218c48511d5 0xf3c00a83d68ad3)) (q (w 0x274425c821a802b 0xf5e34d806b04a2 0x18963f484850fcd 0x2ec21ebc16707ad) (w 0xaaa3c1cb43090a 0xf5c1e747c1809e 0x841d883e087af 0x130425d88c3003a)))))) (q (q (q (q (q (w 0x14f422c81e30fb3 0x78e00a83cf07ae 0x1bca0b1c16318b1 0xd8c2f343d78a62) (w 0x1ac15f854b062e 0x130c2d243178d36 0x23042ba85310b8a 0x285c2f381e104ae)) (q (w 0xfc422c869b00d6 0xd8c0c08c5884af 0xadc2bac69b0a7a 0x58e0b1831704ae) (w 0x95e476848511bd 0x30cc1b1806f0b49 0x96c2a588bf0c36 0x1be1f8869b057e))) (q (q (w 0x59c037871b0ae9 0x540f181630d36 0x7ec1454015879e 0x13b4107821080df) (w 0x25940d541639256 0x13841d28a6b16ea 0x1a5429484e50c0a 0x4fa0b3c0bf0cfe)) (q (w 0xfd420d84d7021a 0x26fc0ad857f07e2 0x4740b381e1182a 0x1a5434c867f1116) (w 0x14a427285f90c0a 0x78e6328aa9017e 0x2aa40f1828113c1 0xc820f1cc650e96)))) (q (q (q (w 0x78e0f18c650e96 0x26fa108c6430041 0x1efc0f142b78afe 0xafe2e78b7c83c7) (w 0x197218bc45509bd 0xc2437e43a5896a 0xafe15f82868613 0x1fa21fac34d08e5)) (q (w 0x5a270c7e70072 0x28522bac4b3095a 0x1164269457f8e0a 0x285424d84de89a7) (w 0xc1422c86b90f46 0xf9c2dd8b748b4b 0xc143858aa88b77 0x179e0f1826b050e))) (q (q (w 0x30c3fb815515e9 0x3cc55283f30fa6 0x126c58d887f00e6 0x86c1ce89c709a6) (w 0x17742ef820316ca 0x2aac34a84590bb6 0xa7430287410fca 0x2fcc45b885303c6)) (q (w 0x4340a642038a6a 0x212c0b38511045e 0x309419d85f909ca 0x31c440c82031236) (w 0x1c8c5f988b7060a 0x1c244cd87430d6e 0x181429a85e70e02 0x8c47c80390abe))))) (q (q (q (q (w 0xa74632886f092e 0x784627414d83c6 0x59c165840909da 0xa140b585f909ca) (w 0x14d40f1826b053a 0xadc4ac81388407 0x4340b38163182a 0x78c14e86050e82)) (q (w 0x20642fc84e517e6 0x80c380874318e2 0x14d45f988b7060a 0x69c0f1802311f2) (w 0x319424b814d018a 0x43647c80390abe 0x16ea09cc4970045 0x1d2c4b381c7033a))) (q (q (w 0xf344258bb71586 0xa74302810d0a6a 0x4ca086c8eb03c6 0x2504504414d860a) (w 0x28544ed87990306 0xd1c09541638c5e 0xa7c02481b2833b 0x24a20d3c26b0542)) (q (w 0xfc418341b39282 0xeec204818108da 0x78404a82b7089a 0x29642fc84e502ce) (w 0x78c14e86050a6a 0x283426280bf0d2a 0x4341a383591006 0x2d24632890903c6)))) (q (q (q (w 0x71e0718914812b 0x8a101c26b06f1 0x13540d2422f94b2 0x12c400b801d0042) (w 0x80c3d88bf0860f 0x24240864379860a 0x4940f1837908db 0x31c224bc095141a)) (q (w 0x1ec443087fd0e2e 0x2f4c5f884bb097e 0x126c26f87f908a6 0x1d0408685db02c6) (w 0x21a42978695001a 0x18141358305092e 0x3194506812503c6 0xdc08e400d8272))) (q (q (w 0x139429480bf09da 0x19342b0849b0bf2 0x8c182862f16fa 0x2da05fc12505aa) (w 0x28a4507828516ba 0x1e6438b86b91282 0x3141bc80bf0f46 0x8c13583050256)) (q (w 0x13dc3178aa905aa 0x340f1829d000e 0x2d2404a8a0d024a 0xda006c46d18ca) (w 0x10243f081810076 0x158420b841b0b52 0x59c0f089bf056e 0x9ac1408647053a)))))))) (q (q (q (q (q (q (w 0x14a427285f903c6 0x319400688a70596 0x18bc23640379692 0x1cdc5544037806e) (w 0x341ef800d006e 0x22a401c88a6801b 0x2561a38378806f 0x2a2a05bcabb15c5)) (q (w 0x1c38b82030cee 0xeca05fc26b053a 0x2da2086c57518a6 0x304c436412b953e) (w 0xc2c3f4413990b2 0x7437441639152 0x12cc62984ad02cf 0x59e010816683c7))) (q (q (w 0xade18b84bb0982 0xab2165c63b0349 0x15dc0cc43798b12 0x9f410843df927e) (w 0x676182819c8423 0x59a13ec3450b21 0xc5e18b87f9097a 0x102639e84c703c5)) (q (w 0x191220bc4a3114d 0x9141c4446d844a 0x125e2fb86d28713 0x13561358347143d) (w 0x21ba288c18b0f09 0x180c1ba45299802 0xdec4a38a6c86eb 0x8a297c6990c2e)))) (q (q (q (w 0x130c4374535961a 0x2184242885e8aeb 0x14bc43585750b23 0x14bc2c8886a8b53) (w 0x106c20a855c8b23 0x137c6428bd310da 0x1ff41ac8663073a 0x164434d8459098a)) (q (w 0x169c00a88570b52 0x1644260852f10d6 0x16462ef80c28abb 0x167e3c384350b3d) (w 0x1574297886b0142 0x4aa2d4c5a90cc6 0x121443045bb8976 0x177e29889c28bb7))) (q (q (w 0x21643ed81391021 0x26441745e78c8e 0x24c411b814903f2 0x101424587290db6) (w 0x2f4c07f87b10f52 0x12ec3fe87af17e2 0x179c06a84c5179a 0xd1c14e886510b6)) (q (w 0x26631784c110b2 0x54c07fc4c50ff9 0xb7a04cc8590132 0x1e44eb80fb01ae) (w 0x19ec23683688293 0x1164331809910da 0xbc43ab81490f76 0x26614e855d16b2))))) (q (q (q (q (w 0x26442784bb17a5 0x28424288610982 0x21ac42f86190a3a 0x2f4c2588c6a8133) (w 0x37401141498982 0x8de4c8802281bb 0x2b3213bc2770045 0x20d403a446d8bb2)) (q (w 0xb3401145d98072 0x22c04f831e859b 0x132425f8bb11342 0x27e41a845f0d1e) (w 0x27c26484b702cd 0xcac011409f897e 0x5ce0b98022863f 0x8a16ac2d50045))) (q (q (w 0xacc0114297852e 0xa6614c80228567 0x382195c6010045 0x35c01140e18502) (w 0x37e06f802281af 0x8a2f3c5ff0045 0xaec01142d185a2 0x9ce13980228577)) (q (w 0x8a146c28d0045 0xc6c011427584ea 0xc7618e80228637 0x8a0bcc1790045) (w 0xa0416f417d82fa 0x606140818085bf 0x8a19ac2810669 0x16f401145ff9466)))) (q (q (q (w 0x180651d80228b7b 0x8a302c9fb0045 0x2974011437386e6 0x190e55e80228c37) (w 0x8a19cc2810671 0x2ce401140d981b2 0x1a664bf80228c8b 0x8a0bbc1770045)) (q (w 0x2ecc01146d38f5e 0x1ac635880228db7 0x8a1d7c3af0045 0x20fc011455b8ab6) (w 0x85614082148dd3 0x8a379c7510045 0x2b6c01141c98392 0x1c6e4d780228e17))) (q (q (w 0x8a39bcb8d0045 0x2dfc01142918522 0x1d061408ac08e7b 0x3292176c2ed0045) (w 0x5fc011474b8502 0x47e08f802282ff 0x8a18ac3150045 0xa045e642bd857a)) (q (w 0x1e164d480228ea3 0x8a3c3c281108d 0xa044aa42cf859e 0x16d62da80228f5f) (w 0x81a196c32d0045 0xa0411042078502 0x6a60d480228443 0x8a082c1050045)))))) (q (q (q (q (q (w 0x138c01142818d5e 0x239c00688de8047 0x9f6075827c89c7 0xa02357c26b1795) (w 0x1eee07b80fb00d2 0x2e29282430015 0x1de23dfc2cd0f75 0x3dc07d80d500d2)) (q (w 0x85407b47dd93d2 0x262c17d89148ffb 0x6f447b806b0642 0x1e4c3c586f113d6) (w 0x2d430c816f02da 0x1de4292800b0486 0x2a9c430805b0f8e 0x1ff460180fb13b2))) (q (q (w 0x23bc47987bf019a 0x1f7431288dd117a 0x1d641c80748fff 0x148c2b483d511d9) (w 0x106c4c5862f045a 0x168425c831107de 0x1f7431280cd00ea 0x1a6c4e8821b08b2)) (q (w 0x5444989ab0aba 0x1d646e87ff0b4e 0x5dc18a810513cd 0x1a6c10d89d100ea) (w 0x1d641c87dd0ffe 0x148c2b4841111d9 0xc441f7898b0c5e 0x224c16b88611072)))) (q (q (q (w 0x1d416680cd0582 0x3e641c80f911ba 0x60c0c58c8b11d9 0x1324317880b133a) (w 0x16840cc8b430ad2 0x3e431281610966 0xb3434d821b13a2 0xb0444982d710c2)) (q (w 0x268c2b440f980ea 0x78c264880b098e 0x3e447985250b42 0xb5c43082c11126) (w 0x268c405410580ea 0x56410941778992 0x162425f8b43080a 0x24a45b786fd1016))) (q (q (w 0x22f4477860d118e 0x17b40bb862f1282 0x1ae414787170f12 0x23cc29286190f26) (w 0x11345a1417784d6 0x15a449684c7097a 0xb342d0810502ee 0xb0444982d710c2)) (q (w 0x41607c88dd00ea 0x15843e3843b094d 0x12d40f3882709be 0x1e443bb81050d26) (w 0x3e447985250c32 0x41603a82d710c2 0x5de3fc82cb0cb5 0xd6414f81c71275))))) (q (q (q (q (w 0x5dc21c84c91016 0x2a842fe81170ad2 0xbd417d816f0d26 0x1abc1448a8d11ee) (w 0x41431280cd13d6 0x1e4c3c587170d72 0x3e447985250c32 0xb34430889304d6)) (q (w 0x23bc03a82d70582 0x27ca03ac8dd117a 0x14ac3a080f989ca 0x151a082c8d709ca) (w 0x1bea0bbc7891282 0x1b2c077834f06aa 0x2e6a007c00f0d56 0x160c26f843b0f4a))) (q (q (w 0x79e0628286838f 0x23d2109ca950ef1 0x202a116c0750caa 0x264a165c8090072) (w 0x110c37f431590ee 0x9d418d829887ab 0x33418887b884eb 0x12ec63084de8637)) (q (w 0x239a1f7c4c114b6 0xbe418444a78946 0x151e185864c8613 0xafa306c2bb0565) (w 0x4a215fc99b1262 0x12ec00e465581a2 0x1acc3c5465b8982 0x1a8c3a646cb8c32)))) (q (q (w 0x1bfe1e788b08d47 0xc462c84bb002d 0xb54544403190ba 0x1d2c29d84968e83) (w 0x1d044738c4d0e97 0x1a0442f474191ce 0x138c2ec88e50a4a 0x35c034895a8d03)) (q (w 0x1bcc39b82050db6 0x81641a85e7059a 0x202425f84c902cd 0x18643c9871711b6) (w 0x2a8408b88eb040a 0x138c46e86810bb2 0x1178d26 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,3456759799952514301659015063176339587286056964),(3,1491011),(5,4464620995138008784904),(6,2040039),(7,17614015394803177156301048845757890564),(10,106115153993840),(11,119860593524869),(13,163),(14,119860593524871),(15,4361079583780465941740346518863927),(16,119860593524883),(17,132506654711860),(18,10920940892388331790341),(24,132505581240453),(25,130870057143776410199203876),(27,139102583783488),(28,16979255381),(33,89464347790445215167471623),(35,10551816850933027127303),(41,609128766018722270408799920272),(50,923325345322639495),(53,16980123831),(54,936828446616682629),(55,11363685274753373151252),(58,117660697174102),(61,1116968032187777040),(65,386578382959305066761281567924922548912145),(66,262466260059102798556430442500),(68,614081130122138649675026276472),(70,8707854109071897763973),(74,4686035980413466746921),(76,113648177664755984155205672),(77,309519165960660268824102510624),(79,1139498127436423252),(80,1080990365681393769),(81,628949711360505988119847649435),(91,9076843046387410665607),(92,124824616379946375282081811),(94,36573843258872979710517265),(95,589386673542740154712599896617036934168580),(96,14363025563),(104,1573027),(107,10000425012),(108,968361341596360756),(110,10537312308),(111,10000310324),(112,702643465285042229),(114,93091826302137192954470420),(115,14647106643980540108804),(124,134155922079877),(127,118208774602782),(128,26296534901074886576562205),(129,1032478867289171909012273487901),(130,9335151506612859207733),(133,14352044306644888551455),(134,8154388731515140022406),(137,38387896242223311598534697),(138,19647332235249081641074710),(139,9335016377727008276535),(142,9482761497894420971585),(143,9334971330189553860660),(144,1391682112234987575),(145,140204713115768),(146,16913473660),(148,7932829615108083712054),(149,127557980176517),(152,26643054691),(153,1387141674270367764),(155,8154397711225463095432),(156,9298023796647515365416),(164,77380587593324935607812136),(165,140754603188438),(166,11363757335096324431892),(172,27381252195),(173,138554573168781),(174,1153060609002537147),(175,9445872513350387859624),(176,16980517021),(177,7896071240446439505981),(179,131956026753228),(180,14647097636781151133702),(184,1315075283132653572),(185,95119098552372),(186,16175128791),(187,1697926886896574543),(188,11342749748),(190,11611185204),(191,127558516514868),(192,774711505958502453),(199,8620910540316525224013882622099503),(201,262460819745340580137078677510),(202,262474118076930293647676858374),(203,10847144912193109417990),(204,140202095509590),(206,38388006967725399397015572),(207,206716307120169),(210,1139530566855147724),(211,767548819398283230912360726549),(212,16912449588),(213,819750800968704134),(214,1035923583082487942),(215,1035927981732978822),(217,1860056473481437215),(219,8486204891529061244949),(220,1148557009375379542),(224,7181353014),(225,1085498367919267985),(226,279808000370424893023302664236),(227,633891795720175466213687484478),(228,1112492474402897972),(229,169883070341230),(231,11474383756343523115049),(232,16980304065),(238,13208422760010325221414),(239,307041168527758110209454997532),(241,131956228079773),(243,1387190602873348146),(244,1720444884026351671),(246,11474446833129404293158),(247,80273342496881),(248,129755728085129),(249,102266259734690),(252,114859759342613973703311405),(257,130868618329269356340879401),(259,623994324093756124719643525173),(264,74357940935334443680751763),(265,7896035217698144157782),(266,85771907293237),(268,131951932637330),(269,17181843676),(270,11400650854581838192669),(272,1144046811939971125),(276,11363757329598631878676),(278,117660697682006),(279,136905708339252),(283,136901949841460),(285,11806208965891655467037),(291,8194355942810861777645007886712854),(293,140203907670151),(294,11363757346091440709661),(295,1085469776657268881),(296,1085473625350619293),(297,36574175475913289959202833),(298,77378373745326616365777041),(299,126458199482470),(304,1044962121035686024),(307,139104396042404),(313,12282388532),(314,9002853371271070253108),(315,12013690932),(316,860288146155643045),(318,37782141889190203077427231),(319,1000293939306801604551871209504),(320,963852242866847796),(326,101716839407668),(327,11363757328498919055401),(328,6789185535631103860788),(329,7748766872050630666602952947908646),(330,8855477605106101403780),(331,9002839868169239298100),(332,9002857882567748780084),(333,38385793128750224341467156),(338,11437553330685045162015),(339,968374535534575763),(340,4259864304158117591572888042621919925507555368),(341,104465954168998),(342,309519165997544756919495245870),(345,1107989974287310900),(347,1153053460767891601),(348,136349374939152),(349,12416639028),(350,136905372393524),(351,126035128867268016761905172),(353,5192928280801425499380663983726754),(355,136905372795064),(357,139102583504926),(358,12953526324),(359,136903627644980),(360,12416524340),(361,16980582615),(362,16711622708),(364,11363487112521276694548),(367,9150449853405433495605),(368,210015244230715),(370,16711606441),(372,1139547053220167710),(374,1139538264241578036),(375,13245334237813953413158),(376,1761415),(377,1116993873194827896),(383,1711436584052023325),(387,9335047916675274776641),(388,15089999660526313381934),(390,6247244621162348395399592877989894),(393,623995533130310265680986349732),(394,2535581002713029497046704324870164),(395,1153061708447318161),(396,945894393560854487196821340198),(397,309511307094147432856978448413),(398,139100906020916),(399,103915459944500),(400,139102583701558),(401,117660630065216),(402,1148524020133806237),(403,4575283464424686731308),(404,139103657238630),(405,2007092),(406,1139508573870653492),(407,886430054901723530367471509602),(409,139103053660244),(410,9298023808194401632309),(411,1335416),(412,1135011021691519029),(425,210015244214303),(430,38388007003777839204311069),(431,314473343821745462803484106781),(432,140200551833772),(433,9445818460806594437293),(436,1139543212849692880),(437,176480140083262),(439,1148522920622260386),(440,139103052660764),(441,633902378470018916152197267508),(442,1148554810351952056),(443,1884323),(444,2576175538829833561149505236582446),(447,500937686014194698329746387982416809009185),(448,1387141674538803220),(452,792320012706673068033370742801),(455,132505514123397),(456,11437445230550093045801),(457,51509329287318229683920250671667920900),(458,89464975227449398050234376),(459,15385147558008749203492),(460,4686036011203349512252),(461,7748456757111532191891),(462,17181663440),(464,1139540463667921060),(466,1153060608666992797),(467,67),(468,111225344864159681416273961),(469,262474421489161483201370275844),(470,131402243891334),(471,11342602292),(472,887298196832829572),(473,896305396087570564),(474,72845898136035275568423069),(475,124804368744580),(483,1468229558850871302),(487,16107708528),(489,968375087236694163),(490,16107913425),(491,132506654629974),(495,9408979025201559421014),(502,127556503347336),(503,1153057858478383224),(505,923326993851793540),(506,38385793119739176460476436),(507,4686036011203685048382),(508,932334193106534532),(510,9445881521099398504638),(511,986377388634980484),(512,1720444885033427047),(513,136353804714048),(515,114362363207689),(516,140204444614813),(518,269902968529932455462302138396),(520,1148550411634352290),(521,36875853429412795251048468),(523,864759854173519901),(530,1468229559052197894),(531,13577312604388730724400),(533,314474553079777614144219832368),(534,4686035980412527042577),(535,1139544862318411972),(536,139646433435735),(540,1139532216122589270),(547,13208765033582005379110),(552,1044962122311065735),(555,8892253978219175354504),(558,968354193227153534),(560,118210453495943),(562,11806479219254303629329),(566,138004548583588),(569,38385793128750224341598228),(575,38387564029689350561570836),(581,1878069770197835802),(583,62871743390167550533894278),(584,206716307120231),(585,121509860630685),(586,102265185853586),(587,139104933036264),(588,314473344043282059563471659049),(595,1116961435118444573),(596,995408780232728640),(599,9335151509363181977757),(603,139101979517073),(617,1153054011328880776),(618,38385793119740276307656724),(620,111225861386506744732450857),(622,36573843258874079222161425),(624,139102583488540),(625,8053899348),(631,129757942939812),(633,14020088513048997437500),(634,421971238626495623837783361260723659489286),(642,108203030288100962167283753),(645,1044953324808372359),(646,70428452356703584194584754),(648,89464680079549716725309476),(650,1071984270166769830),(652,1153054011261837488),(653,17114800369),(660,9187577554571059249192),(663,16711688232),(666,9002857885867223064628),(667,896305396825784454),(668,4685981958109330333737),(671,9445872514449899380905),(675,14020088513049064382493),(678,4686022500404601618494),(679,307041169708493860410606764060),(682,113945870693639722681868329),(684,945862663575195233759448260718),(685,139104395436084),(686,132504104534056),(687,138546787311701),(691,33853944816841031409844268),(692,139652339056761),(695,115465624213973144286584902),(696,9445872508952140120269),(697,633901773675301922482066571421),(698,118208775307304),(700,421967749017621098016838501415330152333316),(703,1391682112235208764),(707,16712081623),(710,7748194942240954521428800699899948),(712,1103497367762665619),(716,124826276857169123924697129),(717,1148545463832297679),(719,139654084747479),(720,16913186940),(721,1044962121102794887),(722,93398965383633180610273333),(724,968380034031886376),(728,38387564200831634094071849),(729,119687567112829833253822501),(730,74357940782199960312643636),(732,9445818460808272330951),(733,127557778849925),(734,77682782190773637460590644),(735,5192925804921273141655915116216513),(736,8855473088856117289024),(746,1044962120297414791),(747,2535563671855190644012429787316228),(748,139104395731031),(749,963862687354888232),(751,140203907670192),(758,11437553313092724973609),(760,756683909819277361),(762,140753663271088),(765,4686017992406525075518),(767,9002857885867558862900),(768,851275997957562420),(770,1139514621251829812),(774,135252682399796),(781,1098979476094623796),(782,37783470270965980770877486),(783,1724912745834782742),(784,112710546333829),(785,140204444156073),(786,117658214146076),(788,140754200363192),(789,1153058409374285864),(793,11806479192865823432752),(799,77078097897519443577815218),(800,631425288912419899384035377314),(801,1022420481855488052),(802,134698496589876),(804,4686036011203349512284),(807,17181909175),(810,7932964723096904826934),(813,14430077063),(814,1153060608667254972),(815,139104327958615),(816,3383639),(820,14093884496544365289527),(824,636377351596218269769242394799),(826,8818476021218823700615),(827,11437373169107428777991),(829,16980517040),(830,139103792021709),(838,15503909011),(840,1080950232232018052),(843,1860056472676524094),(844,1153060609606262836),(847,562197980314355496380232313023480002289682),(848,3481897),(849,1553778156534546436),(850,1787965337157812228),(851,1121526065158439108),(852,1751958533056086060),(853,1823994134176776196),(854,3318039),(855,11363577188362450542621),(856,945840594076459060),(857,15385147558008749203476),(858,1544804495337644054),(859,3514653),(860,3547445),(861,139104395952316),(864,963863238788849750),(865,3481873),(866,51178016225478991900676069276831260692),(868,3252501),(869,37783396443447942229434388),(870,314474553079777614144354091049),(871,38388006841624609830600733),(872,3318043),(873,118207835955252),(874,1085494518219407493),(875,3383583),(876,8707800064226497757277),(877,81922609545268),(878,3318049),(880,3252517),(881,77380587489668466832023605),(882,14905541226988472623148),(883,3252519),(884,12349235252),(886,3449129),(887,11437373174605322436639),(888,3547433),(889,12953100340),(890,126035017979635242799349786),(891,1783483730447679532),(892,14352044320389790793794),(893,1819512527466643500),(894,1842030525603495980),(895,16107044928),(897,38387859353261304466300969),(898,3121461),(901,135252212572212),(902,314473646274736963220564008998),(904,14130777965446639697951),(907,3547447),(908,14942340130748496445506),(909,76775866442592694123528244),(910,15385134050510213914643),(911,981897982156210240),(916,3547457),(917,16107708468),(919,71780786478922563354044984573366018054),(920,14610298737421724516418),(921,15385134050509878386741),(922,3318097),(924,140200686051506),(926,105565464821812),(927,3514709),(928,139104395133012),(929,3383607),(930,61150735102737399022023700040867266605),(931,968378385771675814),(932,3514711),(933,1139547611097006133),(935,1153060609002856636),(936,1116998272919175221),(937,1139543212715270320),(938,11437445226701668032534),(939,756685010740740136),(940,80273342496852),(941,11806208974137992667153),(942,1134987379439861884),(943,1139538264241840292),(945,131955825246391),(946,3481959),(948,1301598570319036460),(949,1085495067438268552),(951,1143994578694602878),(952,131951194325124),(954,77077913376038258994585776),(955,3481969),(956,963850593599782998),(957,11806488200064943915055),(958,1860053722890649650),(959,819735405523927094),(960,1035908187637710950),(961,981902380337037433),(962,136904768675892),(963,623988277804234892915739033653),(966,3121529),(967,96718677764131257546350633),(970,9076843046387410174087),(971,69521167673649961752740008),(973,3099179117818564100100),(974,4464580475937112850464),(975,4686036011203080978492),(976,15790975927630359339028),(979,9371765736939972976680),(983,14020390255875379257397),(987,1697926886896574567),(989,117660092907572),(991,117660696887348),(992,855785096552194183),(993,38387859353240412604334111),(997,8560329705974398378119),(1003,37480722203628425615786028),(1004,8560257638484017430660),(1009,1144046262788145295),(1010,16175128711),(1014,279807698323495988993156718633),(1015,10920940888539839766533),(1020,17181671631),(1021,1044962120432017574),(1022,101165539844149),(1026,1507463),(1027,711649014467035166),(1031,76775681921134051743604901),(1037,4612194975767178092576),(1039,981897982156251301),(1041,1139532214645030940),(1042,1134992872366907445),(1045,1286277),(1046,51177427936563469212387987540404125700),(1048,51177427936563469212387987541813526534),(1051,16174915621),(1053,1396163716931960851),(1054,114361021636748),(1056,1117012568181407864),(1057,127557308653639),(1058,5172588922931881048809895034667170),(1062,9335178535360133562525),(1064,4686035980413466574877),(1075,11806208975237504294929),(1082,7674768869354344947848),(1087,132506722009233),(1088,11363487112520941248532),(1094,38385793119740276307787798),(1095,37782068102212808392048669),(1100,89464532510089730620424200),(1105,17114800343),(1106,11437373174605322534943),(1111,16174858436),(1121,981902929958592674),(1122,864776898751397949),(1124,4686035992508094652447),(1125,792358399828260159625506553904),(1126,968375087236456583),(1127,1153054011731804365),(1129,1116972980930379896),(1130,1212551),(1132,2039991),(1133,11437553330685045284895),(1137,140203907670214),(1144,96716463925156081685487633),(1150,1148522370866495654),(1155,4686035995257544867895),(1158,1639378441399410732),(1159,89469956469928515336478758),(1160,134156593717453),(1162,2150098843603716459575852614696964),(1169,11806208974138932191261),(1170,8855473083358559150134),(1171,210015244755006),(1172,1720444885032951839),(1174,140202498195649),(1175,113260906135695),(1176,3416445),(1177,762659318182941565120581632004),(1179,66498963570875804693971084),(1181,1396149973036736534),(1182,11437373172956055117855),(1184,3383679),(1185,4686035991409052786717),(1186,572025878327312444),(1187,101712879157288),(1189,141303955292224),(1191,74772428357672),(1192,262470492037476332793191841836),(1193,139104865665144),(1198,101712879058984),(1199,140204713124072),(1200,11400551742402673942569),(1201,169883070341182),(1203,15503909030),(1204,38385793119740276307787796),(1206,139104932782264),(1207,1720444884831707191),(1208,1107986125593821247),(1209,3137857),(1210,132506722025608),(1211,2629943),(1212,16712007863),(1213,1387138925356941332),(1214,136905774579798),(1216,207266465685566),(1218,11806479192864413949969),(1219,968383332164452484),(1220,8523125425466923597956),(1221,4464580473187998277652),(1222,1085495067304034440),(1223,1387177408666705956),(1225,11806425149670160670752),(1227,127557107761288),(1229,3416373),(1231,9445872508950931939516),(1233,4686036011203080675359),(1234,112713230516357),(1235,14610298723676822274079),(1238,38388006967746290789048373),(1240,3449209),(1242,36573843258876828940754973),(1243,4464580475937247068192),(1244,93096623248316213114609684),(1245,3383655),(1246,127557309145224),(1248,855771350375227534),(1250,10537296008),(1251,140751448629445),(1252,1153060608667254963),(1254,9298240003512342618217),(1255,986388934245384339),(1259,1212561),(1260,1507473),(1261,314474552304843223513463930918),(1262,1099005867595538637),(1263,136901613486132),(1264,136901613240372),(1265,11437553318590417354790),(1266,16175030465),(1268,12349317253),(1269,1878069769794920477),(1270,10921224649951651635208),(1271,37783433282875301464260644),(1272,1387154318989631508),(1274,4686022467965317169190),(1275,40047212550011432054132979680590397472),(1278,11806208975237504278545),(1279,1387141674270367780),(1280,139103657705574),(1283,1396149973036736550),(1285,8154397742013869072520),(1287,11437553318590417379366),(1288,4686022469614584610854),(1290,1711437685778513980),(1293,140754200477928),(1294,19647332235247982129479712),(1296,9445818464106941382829),(1298,833265998501306502),(1299,37783433354935644885319712),(1300,11437553318590417379350),(1304,4464580475937247166496),(1308,1945624866401779772),(1312,11400659830442998251558),(1315,210015244238899),(1316,9445881522749001547966),(1317,1396146124611698710),(1318,19647258425752038611853334),(1319,11437274089915827929119),(1321,14020088513050473570349),(1325,1117014217448464504),(1328,19647332212727234408218646),(1329,1720444884831707167),(1330,38387859353240412604325905),(1331,136905574121655),(1332,9445818464106941358256),(1334,17181909176),(1336,4686035980413466722342),(1337,36573843258872980180303901),(1338,1720444884832100455),(1341,1144019871287582878),(1343,1116979029250982008),(1345,118210789040275),(1347,38387859353240413409640479),(1348,16712081592),(1351,1540278906014556182),(1352,69521019982603231002116230),(1353,38388006967746291124592681),(1354,12349399175),(1355,130857387352233),(1358,14020088513048594579485),(1360,17181941965),(1362,140751448678557),(1363,1507461),(1371,1153060609606951100),(1372,1080990362929848404),(1377,16712122552),(1378,1085494518219325606),(1379,1724914395572043808),(1381,314474553079777614144354091056),(1384,16711868600),(1385,115464222261428487545389103),(1387,140203907670182),(1388,4686035995257544867871),(1390,4685968426419525910560),(1395,1080943079768596521),(1396,4686035991409253933085),(1400,1080943081043664937),(1401,132506654916744),(1403,1153060608398819533),(1407,1720444885033402430),(1409,1720444885033033759),(1411,36574175475913290428973073),(1419,1396163717401862163),(1424,1711436584052072507),(1426,4686022490505305563183),(1430,136349240860792),(1431,210015244263483),(1433,11806488233050628382752),(1437,11437445232199360462895),(1439,1212425),(1441,981902380337037398),(1443,11363577191111095369757),(1446,38387859353240412604325917),(1449,227057674960958),(1451,38388006873149807557795872),(1452,1974405),(1456,127557309087889),(1461,255035295425001063863829135382),(1462,89464348038150891925479460),(1463,210015244755054),(1464,8117490733720443977873),(1468,16980582583),(1469,1387190602537803812),(1470,14020088513050138124341),(1472,12953510036),(1473,12349243537),(1475,101166344470568),(1476,981897982156128310),(1482,17114800312),(1485,1720444884228038718),(1486,1507337),(1489,135805256892580),(1493,1153054011597586608),(1494,15089914069593136472110),(1499,17181909238),(1500,86321663098964),(1501,1114133),(1502,1144046262788145329),(1504,1139547059999326328),(1505,1108018014988288207),(1511,1153060609606951132),(1513,981897982156013608),(1514,11806488200064943972400),(1515,435612606275438937280907693534607654928390),(1516,120958896808069),(1517,1860056473280192567),(1518,4686035980413466746928),(1520,140754468577468),(1524,1860056473481519159),(1528,1720444885033033783),(1529,16712007873),(1530,14905446628856040955950),(1531,2089209),(1532,7600927857562304512143),(1533,1697926886896181303),(1534,14130701413602044952646),(1536,140204444647656),(1538,1720444884026400827),(1539,4686036011203080757303),(1540,38388007003775087808012329),(1541,1121530463808979159),(1542,1139543212446990500),(1547,16711606420),(1553,37783396443433098956496925),(1554,11806425149670295044137),(1555,572025880273813566),(1556,11806479219254303899693),(1558,12349317267),(1560,981897982155915292),(1564,869299743725289634),(1567,67133762608537995128238390456628027445),(1568,141303418421312),(1569,111225861386506744799559727),(1570,1117012568382251128),(1571,1148554259253665912),(1574,16712081577),(1577,121509860581523),(1580,16174915748),(1581,140204377211000),(1585,71945804071843358302318007261224648710),(1588,17181843625),(1589,140753663393997),(1592,11437373174605322559519),(1595,136353133355128),(1596,14093884491596093202463),(1598,1139547610358267958),(1601,633902378470275652120437309614),(1604,51177427936563469212387985891740778502),(1605,132506654990502),(1614,15237582624166152822822),(1622,140754200461495),(1623,1029999361982862476944028876841),(1624,11363577191111229612061),(1627,16711606408),(1628,2150098845719558045365482201071620),(1629,1153060609606656157),(1631,38387564200829984826630185),(1633,38385793097221178323607572),(1641,2040001),(1642,136901411995702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610518 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3440286db01ed 0x224403588a6840b 0xe42af45e791d2 0x205c26285a08abf) (w 0x157c0e880748d03 0xda2f3c5e70d02 0x1a042f38803098a 0xd5e1a5835b06ae)) (q (w 0x1c7a2f3c3111539 0x1a0641488c30ed6 0x1c7e15d82730f2d 0x175a39bc6250fe5) (w 0x3a415145d78b12 0x5b444c40e98312 0xfec25c87f882db 0x2f0426f43f187e2))) (q (q (w 0x14f427543fb8982 0x4523a6c3bb0ada 0x2a9a08ac26b0606 0x189a3b5c8a905b6) (w 0xf42fc85431746 0xb7407e82dd0076 0x1fa41d288f68077 0xf617a8303060a)) (q (w 0x23e407ec4cb1015 0x1c043a18a0f149e 0x23b40c5826b168e 0x25f45db43a5801a) (w 0x25a465b88928f2f 0x2e5447988f90482 0x224a3d2c3031512 0x3143d282c9074a)))) (q (q (q (w 0x36c14088dd0fd2 0x1dac01d886101ea 0x23d2008c0730022 0xbbc0ee403b99a6) (w 0xbbe1a3870d0b9e 0x1c4c386876503b9 0xd1c50785830e27 0x23741d287e88ecb)) (q (w 0x1d9447c83df096a 0x62c3a588f30a42 0xe9600688ed10c2 0xf7e4918977149d) (w 0xe9447b8a710f2d 0x62c53682d504d6 0x344768cad1126 0xe9645488610bf2))) (q (q (w 0x1c360c583470e19 0xc140b180dd0e35 0x9ec109471b9152 0x2b2c19d82af0556) (w 0x224c16486090e36 0x148412085830e1a 0x23dc47c88f30c5e 0xe94345867f0d2a)) (q (w 0x23b4430803b1152 0x23d42fc8011001a 0xebc36085bc8023 0x1a2c2f188f7135a) (w 0x18a431388931152 0xb9447988f917e6 0x313416e86230a86 0x3447685f90022))))) (q (q (q (q (w 0xb6c1ba401191ea 0x84e0e281dc8077 0xe42159c33b0565 0x22a216dc18b0e26) (w 0x1d445442e599a6 0xdd401d88f486eb 0x192a01dc8f31152 0xd6416d43a58b9e)) (q (w 0x16f629585d4875f 0xfa41f080690765 0x188e1b786728bab 0x3222339c3c11525) (w 0x142435c818d030e 0x1acc32687610f46 0x63618885830c5e 0x4520bec17d0531))) (q (q (w 0x2b1a08ac34501d6 0x57a359cb03069a 0x2c5c631415f8d12 0x27d43d881910e2e) (w 0x1b06182826b17e2 0x257406e8b830be1 0x236442b89ad0856 0x285425187db0c2e)) (q (w 0x217c20087a91262 0x257406e80f68e27 0x21ac3898139060a 0x26c432388590922) (w 0x21aa389c4010f56 0x26c4389852f0922 0x2182200c4010f56 0x1d14139471383a2)))) (q (q (q (w 0xd1c02587470326 0x85c2e7833b0f4e 0x29d4336856f0306 0x250464e8777165e) (w 0x1e243c886b91376 0x219428f84910f26 0xcba0c9c5830cc6 0xcec53a85cb1376)) (q (w 0x198c2c1866d0f4e 0x7ec2d7421790c2 0x7ee180823d050a 0xdf423d890d0b5d) (w 0x24cc14382890056 0x31460b402b83f6 0x1bdc3b686e10056 0x1cec3b981fb0dfa))) (q (q (w 0x1e9c11b82170e02 0x173c2e6833b0696 0x219453a866d180a 0x64c43585830cc6) (w 0xae42f855f10c2 0x21840c988d910d5 0x1c4c42c885f0abe 0x100442f855f10da)) (q (w 0x16bc0fe838483f7 0x1a2c32e41fd847a 0x85e17a886d0ac2 0x16b421d868b09bd) (w 0xada10bc86d042e 0x85c1c285f10d16 0x157c430886d0b4e 0x7ec3d3872910be)))))) (q (q (q (q (q (w 0xac3d887ad0eee 0x64c43585830cc6 0x2184436871310b2 0xae42f84010abe) (w 0x181c015851d092d 0x1c4c42c819310d6 0x10042af886d10c2 0x1e9c360402b90be)) (q (w 0x299c43082d510ae 0x21b431785871512 0x216c2fc853b02be 0x57e01588690cc6) (w 0x215c38f82210fb1 0x26c43ab809908de 0x1eac22c82f116b2 0x207461389270a3a))) (q (q (w 0x217c24288610cc6 0xd3407f419390d6 0x217c24288610326 0x12ec0a440ff90d6) (w 0x157c43688610d1e 0x13dc42f815f01fe 0x216207fc02b10d2 0xac43480ff0aba)) (q (w 0x3fe25185468057 0x21aa0a4c02b0ae9 0x524430848517ee 0xae42f802b10de) (w 0x21aa0a4c1f713fd 0x57e42f800d0bb6 0x1a3425d812b0ead 0x64e1e6852b05e2)))) (q (q (q (w 0xae015886302be 0x24ea0afcae90abd 0x1e12024ca070092 0x25745c341f78a82) (w 0x157c46c8857135a 0x14bc42c800d10c6 0x21ac2fc85410a52 0x318a0fdc85f090a)) (q (w 0x276c3d180c90322 0x9ac2d28a150266 0x215c3d3895d060a 0x2a2434a8bb70c12) (w 0x300429481fb10d2 0x17e42a0886310b2 0x1214435800d0a5e 0x126c42f885b0abe))) (q (q (w 0x12b45e941fb8056 0x216210bc02b0966 0x2b441698bb7023a 0x7ec430852f0c0e) (w 0x28543c68098846f 0x21840c9802b0936 0x136c015409983f6 0xc40ff8180847b)) (q (w 0x147405084ef1756 0x1e2c20d84150c32 0xaec25d89eb0972 0x21ac42f87db0056) (w 0x13044368193046e 0x15d2018c1fb10c2 0x8dc0fd88610132 0x215a04cc13910da))))) (q (q (q (q (w 0xc611e80990062 0x12e438f82210ec5 0x207425d8a910986 0x218417881930056) (w 0x26442b40a183f6 0x2f4a018c0310142 0xac25884ab0982 0x1e2a015c1fb10c2)) (q (w 0x16a4395861913d6 0x8dc43580310aba 0x7ec430885f0fb6 0x85a015c02b10da) (w 0x7ec430802b0982 0x29c054838c8057 0x173410e8b468063 0x1e8439f847b0ba6))) (q (q (w 0x28625583068133 0x23aa053c4b1133d 0x1d2054c8f90072 0x1a4c0a541398072) (w 0x744054414b83a2 0x18ac473414b8296 0x71c65f851d0a3e 0x64e349837b022e)) (q (w 0x4e601c81390021 0xb2c2b083590325 0xf5431d84bf0cae 0x86c26f86ff0e56) (w 0x4e40a5869306f6 0x1cac30f8b9a8327 0xd6407585d90dfe 0x64c19984c90596)))) (q (q (q (w 0x52c1bd88dd022e 0x45e0e885fd0272 0x210209cc2d70055 0x9ac5eb414b8976) (w 0x452003c29d000e 0x2504149411582a2 0xaa0c9c5831376 0x18c427941c7952e)) (q (w 0x85e173833483f7 0x87644884851125 0x126c11bc3110c99 0x1f1401c87c6847b) (w 0x5e60bc802a8527 0xade08b806b1125 0x195a16bc6170021 0x262173c6390cf2))) (q (q (w 0x2f0c5004099819a 0x147421a8368860f 0x23d415b88a9150e 0xbd40dc88f905ae) (w 0x202a197c4390892 0x10e4197837d8992 0x100634787f8865f 0x18ec200874d1685)) (q (w 0x17f41978bcf0bd2 0x17f43a6432f8d1e 0x10063478bcf0bd2 0x93c40581530f8d) (w 0x10045a187530992 0x20e45e7863b0c7a 0x15ac15b88a90d1e 0x5441be424f865e))))))) (q (q (q (q (q (q (w 0x93c25a84390fd2 0x93e15b88a9065e 0xcbe3dd82bb1125 0x93c35d84c90871) (w 0x14742c0854c86fb 0xc1a200c5c90b8a 0x100411887c30a46 0xdf44058151069a)) (q (w 0x1fa4224853f0056 0x10e42f085e90c5a 0x93c35d8ab7096a 0x1a3c0dc856b11f2) (w 0xb5c47a82b71152 0x76e0ed802a8373 0x268c29181750f01 0x13143bf802b100e))) (q (q (w 0x130c3b7801518d2 0x1dc40f788d30d36 0xb3c0e886e90352 0x7be3df86f3059a) (w 0x7be0f782cd1009 0x1f543ef89a30fed 0x35c13b8296849f 0x26241eb8770852f)) (q (w 0x201437488d2859f 0x1082166c6f3059a 0xfc426b43078ac2 0x7be24281ee86fb) (w 0xb32033c0670055 0x7be669820503de 0x31aa102c62f0bcd 0x150c01542cd8966)))) (q (q (q (w 0x75e0eb802a87af 0xb3e23e868d059d 0x23b2200c0290f35 0x12143e24439801a) (w 0x201221dc7c70f9e 0x121442044918576 0x19541ff82bd0502 0x1b6c1f9877107f2)) (q (w 0x34414e80df01ae 0xdec15d849101ee 0x116429e8368857b 0x29e34780a686d3) (w 0x271a1f9c5fd085d 0xddc34d8ac507b2 0xec40b2877101a2 0x1d64242833681a3))) (q (q (w 0x3461d880d10ef2 0xaa19bc61512e1 0xfcc3b843b18a96 0xf663ae80d1076e) (w 0x6621eac45907a9 0x3463e41998986 0xfe62ab87ae87e7 0x1412086c4930219)) (q (w 0x183c311442f8a42 0x124e2a885668923 0x1cf2082c5fd0209 0xc6c2af44b983de) (w 0xd7e0a8835e8637 0xafa1bcc58b06f1 0x54c1c442bf860a 0x14e1b680528713))))) (q (q (q (q (w 0x2b4a1b6c5230931 0x5bc2bc44998c5e 0x3e1d3800e89e7 0x91a04cc3110131) (w 0x7c1ec424784d6 0xb7616e802a803f 0x152401543d98c52 0x5ce0b9802a8a0b)) (q (w 0xaa12dc25b0055 0x151401545298a5a 0x14be299802a8a5b 0xaa12ec25d0055) (w 0x73401542498492 0x1de03b802a839b 0xaa03ec07d0055 0xb14015407180e2))) (q (q (w 0x66e0cd802a858b 0xaa0d1c1a30055 0x5ec01541a18342 0xb46168802a82f7) (w 0xaa0e9c1d30055 0x75401541d983b2 0x6ae0d881aa8057 0x6020d6c1b10359)) (q (w 0x6c413241818362 0x98e0d8826283ab 0x6320d8c1b105bd 0x14f43b8418d8a42) (w 0xb7e1ea83e084cb 0x13c4105c20b0301 0x13aa1f0c5f90d4e 0x189a105c4f10416)))) (q (q (q (w 0x13c62fc860705ba 0xffc1d980d105bd 0x1f41f2426584ca 0x1f41d883e485bf) (w 0xffe11381aa87cb 0x9940b2896706ed 0x5963ac84850ef2 0xb1a00fc01f08b9)) (q (w 0xf92132c2dd0a0a 0x341bb80d10766 0xdde3b8816511a6 0xedc06883e105a9) (w 0xb1c1bb816511a6 0x14ec0b288d30ee2 0x3463b8816511a6 0x3420b2c53b07c1))) (q (q (w 0xb1e162807107a6 0x75a1bbc07d03b1 0x22aa1d9c2c500fa 0x5c21dbc00d19a6) (w 0x1aa407786df0006 0x2fd417b83010d5a 0xa840c882870512 0x1c5c135829f034e)) (q (w 0xec41f340038d72 0x13040a540ef80fa 0x5c626288088297 0x136059804d015d) (w 0x69e47b839911f1 0x3421ccc49f0559 0x3421f0c0fb0f82 0x117607d83e580ce)))))) (q (q (q (q (q (w 0x1184299c0d501a1 0x11861608b81154e 0x3ea29fc3590bf5 0x2334299454380ee) (w 0x2a9c299c0fb01ee 0x151e59f81bc8a8b 0xd1452789770f1d 0x13c61eb84f08a93)) (q (w 0x91a1f2c07107c9 0x91e398871901ce 0x193432886310ac6 0xcf4279454b860a) (w 0xd140e786ee89e7 0x13cc28841cf8316 0x1a8414f883b1676 0x9ac38087070e86))) (q (q (w 0x128c36544f38316 0x472288c303019a 0x15045618bb712be 0x68c28a411d8c06) (w 0x1f407d451587a2 0x3ea2a8c2d10a9b 0x87c0d5455d8272 0x4e609c854c8acf)) (q (w 0x3ea2bac80f0301 0x14f44c64579858a 0x6c406f45a58776 0x32e206fc0f501f6) (w 0x3140a645a981c6 0x1bac0de45ad81ea 0xf661eb83d88b8b 0xaa2e4c3d712f1)))) (q (q (q (w 0xb1a2e5c18302d6 0x89c0d642c78342 0x6b613d83d3055e 0x89e2908c9d0b89) (w 0x6be0ed81af03ad 0xaac158827903b1 0x72e2c181ca84f3 0xe02155c27b0e71)) (q (w 0x14a43fd438185fa 0x1da40ab45c58342 0x75a2e6c30b05f2 0x5cc0ed427984f2) (w 0x5ce0cd804f03e6 0x5c00e802101a1 0x7625884ab002f 0x229c08b806b1121))) (q (q (w 0x66e3a78c0c8043 0x34201fc03f0301 0x12c65ac84ab85e2 0x19022ecc527119d) (w 0x5cc0e945db9442 0x29a4224801682e7 0x12f4297825b0eea 0xd641c841d38b26)) (q (w 0x240c44f881704b7 0xb3400b45e19242 0x59a166c4c10976 0x5a2f3c4bd098e) (w 0x13041ce84df0836 0x17c603880d08837 0x16d2304c27b07c9 0x186c22e45b581ae))))) (q (q (q (q (w 0x76a22ec27305a2 0x117230dc25d00ee 0xb14307832b0b6a 0x5cc2f881da88bb) (w 0x37414882750492 0xb4419582970762 0x11bc1cd417382f2 0xd140c8800684eb)) (q (w 0xca43f54007949e 0x19e425a83168523 0x17c616887ba862f 0x2c4045809d02cd) (w 0x112c0b3461f809a 0x168230fc61f08aa 0x133c00b46238372 0x55451844cf898e))) (q (q (w 0x18a630b87508c4f 0xafa315c0c50ea1 0x15e215fc3810926 0x79c07a457980fa) (w 0x18c610e826b03cf 0x94c31283170875 0x202c2bc821d1962 0x1e4c35c86170996)) (q (w 0x94e24288f30c32 0x168418285790c61 0x1e4c35c807d04a6 0x134c07742538c32) (w 0x18c622c807d062f 0x94c341863b8762 0x18c6341863084a7 0x94c28e851f11e6)))) (q (q (q (w 0xc8c2618257090a 0x15e444842538986 0x2374265880918e2 0x18f630c87930e2e) (w 0x18f2320c62b0299 0x18f612988a70986 0x147428f863111c9 0x94e12988df0c7a)) (q (w 0x194231ec4850be1 0x185c39b81630946 0x195e31c86988ca3 0xe4500851f11e5) (w 0x92612481da8d27 0x5e40eb8a95035d 0x94c168807d0a5a 0x6ba129c25308ba))) (q (q (w 0x5a02bc1d700ae 0x121403a41d79976 0x94e09c825288bb 0x68416282c704f1) (w 0xb1e29484e50f96 0x1f416f83bf059d 0x259c0d183cd0a52 0x3e60bd80f885bf)) (q (w 0x1334268899702cd 0x59e1e6852900fa 0x7640ff83611089 0x14a403e82c50766) (w 0x19f43c1417b8342 0x1f42d643b3897a 0x16840bd821d077f 0x130c272859b0766)))))))) (q (q (q (q (q (q (q (w 0x133600d82530a52 0x6c49185370c49 0x87403e848501fa 0xecc2d0830502f6) (w 0x14a426184e50b36 0x1c8c12983d10036 0x182c28b84cd1336 0xece129852909ca)) (q (w 0x1c043a18a4f01f9 0x12141d98183099a 0x94c261817b043a 0xf5426f43b38036) (w 0x130c1d98402899b 0x114c00b43b38c2e 0x1a1c0e9816689a3 0x18f412983b308ba))) (q (q (w 0x6c0bd41678986 0x2bdc00b417b84a6 0x8426380a1097a 0x14a40b388e50cf2) (w 0x12f43c141d384a6 0x9842d1848f0116 0x54c3f387c508b6 0x22440a1827d022a)) (q (w 0x94c29488dd02f6 0x74c47484c300fa 0xefc474411582ce 0x74e265880882f7) (w 0x1f44a78167022a 0x14bc318411582ce 0x4562a88253022a 0x23f20b3c15114e5)))) (q (q (q (w 0x16042d785611392 0x9046418a490456 0x183c26380a10cf2 0x23cc08a82570a46) (w 0x15f401e422b9152 0x8ac19d836f184a 0x23cc00d86790332 0xc1a01ec1151152)) (q (w 0x71421d85af0116 0x10141dd833f0eb6 0x6640f1880b07aa 0x7ec26384cb097a) (w 0xc142aa878f0c4a 0x87401e85a113d6 0x22a412083a70c2e 0x1ca424288f308ba))) (q (q (w 0x1ddc3c589310f26 0x95c29186190f22 0x2e7201ec1150986 0xf414e83950362) (w 0x90430c87930de2 0x95c47988a90a46 0x185c24284c308ba 0x5a4416403d822a)) (q (w 0x24ec2d48202838b 0x3a45278345030a 0x292a115c26b0e2e 0x14ac33e40438086) (w 0x15dc173426189ca 0x28425e87830bfa 0x131c242845d1152 0x664045848e8143))))) (q (q (q (q (w 0x54c21d845b00f2 0x1144288879d0c4a 0x185c0a1852b0b36 0x168418282410a4a) (w 0x117405084e51152 0xf42618115090a 0xf6261848501fa 0x245437b80430389)) (q (w 0x1ae4101833d0686 0x1e4c2aa87170de2 0x262c0cf80c9019e 0x1684182803d043a) (w 0x23bc45e85250142 0x121422e88a90482 0x23ca01ec1150986 0x130c01e8043890a))) (q (q (w 0x2862138440807b 0x98a0e2c4c51001 0xc7c0be42238446 0x88c056417d8656) (w 0xb9e33c86568447 0x130c242803d065d 0x9c4233877c860f 0x30941a280fc84e3)) (q (w 0x149430c87930e52 0x454242845d1152 0xeec31f881e863f 0x30427684eb051a) (w 0x78c0a0813d02b6 0x1eec272852b0b36 0x182c06e82e70656 0x19e455081988183)))) (q (q (q (w 0x90459f839482b7 0x149430c87930de2 0xa3406088ec851b 0x22a406e831f05ea) (w 0xc1c08a848508ba 0x84a060c03d0986 0xa044eb42138316 0x84c476852b0b46)) (q (w 0x159417f843b08b6 0x3fc23281fb0ac6 0x1fa40b186510946 0x185c0ad85a10182) (w 0x117445488bd007a 0x1e4c39484c3090a 0x1e244dd878b1262 0x45429283070c32))) (q (q (w 0x30621483a8807b 0xf6261803d0085 0x1ae413580330619 0x25ea019c6190f26) (w 0x38c007816f0fde 0x1bc41c887550316 0x1c5c13580e90d72 0x10e55383e0801f)) (q (w 0x17520adc37109bd 0x14d432c84e709d2 0xaec2da83730bfe 0x18e433c860f04e6) (w 0x26da109c4bd07aa 0x19141098891068a 0x20240ad816702a2 0x90425e83d50996)))))) (q (q (q (q (q (w 0x23a433c802106f6 0xf447285250036 0x1144068415b822a 0x84e272882b0a56) (w 0x140438e861d0b5d 0x65c24084ff0786 0x2a3a0cbc00908d6 0x34c35282870096)) (q (w 0x401288308097 0x1b9c0cb804a8003 0x34c4f884808097 0x6f40308009008a) (w 0x1d6c0a280010096 0x149418281671326 0x1ae437887290f16 0x1ddc3c486610f26))) (q (q (w 0x269c1a4819f0f22 0x183408586c70d7a 0xcec44888b911c2 0x75420e848e8013) (w 0x80419c892d00e6 0xe7c40283d501a2 0x179c26382c10746 0x7bc25e82ab064a)) (q (w 0x50c00488a70d0e 0x191c47281150036 0x183c26188dd02b6 0x2619d803d1122) (w 0x294a022c5550579 0x1a1c0f784910c5a 0x16bc2c08045114e 0x24c400d81f50aca)))) (q (q (q (w 0x1163c887770f16 0x2244022800903a5 0x2394292815b033e 0xaf2004c115007a) (w 0x132c05240458f1e 0xce420e81d500da 0xe8c1cf892d0402 0xb041ea83e10ffa)) (q (w 0xaac19285e7098e 0x1a1c0f784bd06ce 0x12e323801b114e 0x12c12080090089) (w 0x67c3c987291122 0xf408a88e502b6 0x109406083c68013 0xf41a281d28097))) (q (q (w 0x31c00240618012 0xc4411480330002 0xf5449681e30fce 0xd541a784bd098e) (w 0x1bc429288b911c2 0x9ac14787170cee 0x67c3c986b90012 0x4540ad88e511ba)) (q (w 0x130c03088a703de 0x18601e81d3007a 0xc24396804b0901 0x174c0c2818b0312) (w 0x1c5c07588a50dde 0x1ddc3c486610f26 0x1774358404b8f22 0x5ac13b81090532))))) (q (q (q (q (w 0x173402f800b0432 0x22e44708185122a 0x37417c82f511ca 0x151c404837b118a) (w 0xe1446280dd0096 0xdec614878f0716 0x1bc4394852511c2 0x67c3c98717162e)) (q (w 0x24f40e9400b91ca 0x18400588a703de 0x56c0cf87930e2e 0x130c46e811511ca) (w 0x1e0a004c009007a 0x24b41ce8437083a 0x116c34380b10166 0x90457888a700f2))) (q (q (w 0x239426180090462 0x222a004c115007a 0x60c47e400b83de 0x12e0ff8180807b) (w 0x18340cc8c590bea 0x121419d811516b2 0x17e30780090d06 0xff42ef85310bb5)) (q (w 0x18622c86830b26 0x1214261805f1125 0xd1426180fc80bf 0xee261803a80db) (w 0x12142d3805f00da 0x18412b405f8012 0x45400d85230986 0x3143c3406d8012)))) (q (q (q (w 0x2b5c12583fe8183 0x42e135828e81fb 0x6620a2c1b90011 0x16840b1821b0966) (w 0x1ca41c284c3028a 0x17c1bd86190f26 0xec0048683090a 0x17e24280090b4e)) (q (w 0x45429184c304ad 0xf54161414580be 0x5142c984bd01fa 0x1a0c08a851d0036) (w 0x17e02f806d0012 0x662036c30513dd 0x8c403c821b1416 0x10ec22f8683090a))) (q (q (w 0x45411f86170986 0x169c01d800900be 0x180201dc4850012 0x12cc06e8b710e16) (w 0x1f9c1598c2280bf 0x202400d82bb00be 0x5162ec801680bf 0x1c5c37784c311b9)) (q (w 0x80a0adc18b0f26 0xccc10d4163860a 0x24341803b098e 0xe5c41b878282cf) (w 0x86c24d848d098e 0x2434183050986 0x59c30c878b11d2 0xacc43341858076))))))) (q (q (q (q (q (q (w 0x12f400b805f0f8a 0x50c0c282bb098e 0x1e4c39488e90c1e 0xec08a81670c32) (w 0x186202fc03b03a6 0x454265880902b6 0x56e01d805f1122 0x56c46f80fd00c1)) (q (w 0x2408a801b00be 0x12f40a2405f8076 0xf2c030c5930d06 0x148c46f80fd91c6) (w 0xec004811500be 0x236046818080bf 0x3ac48784cf1011 0x2434281ef0eaa))) (q (q (w 0x148c01d805f114e 0x62c3c986f10e2e 0x186426188dd022a 0x45608a803b0a46) (w 0x237c08a80151121 0x17c45380090b4e 0x17c45384110076 0x2600d80090076)) (q (w 0x204c3f883031369 0x3e085800e8077 0x17e06a80db0edd 0x155c2a986690381) (w 0x199c072866c81b7 0x9a419b8a4681cb 0x51616e854c822b 0x15b4046c3b50119)))) (q (q (q (w 0x56e22783bb18b2 0x2361dd808d18b1 0x15120b3c3310301 0xfc35341858592) (w 0x15ac5e785e9181a 0xfe2b981e10a76 0x16c40cbc8d91121 0x62c507419991ca)) (q (w 0x17dc344803e8383 0x1414605403f8036 0x23aa01fc5f7007e 0x22442d881d38986) (w 0x3419488d911ca 0x181c1eb849683eb 0xfe24d803f03ea 0x7d626f84bb09a1))) (q (q (w 0xfd20ffc4c10d2a 0x26b40e9424b860a 0x236427188e51122 0xfe01f81250b0e) (w 0x11b20e9c3470d2d 0x32ec2078be102ce 0x1fe400b86210aee 0x1a2c26284bb09be)) (q (w 0x181c24d849707ae 0x3400c81ac82cf 0xdac1c342738c0e 0x112c22a8016851b) (w 0x9ac1a281128557 0x2002089c89b1026 0x1b3421582b3869a 0xc1408982bd8482))))) (q (q (q (q (w 0x11dc39741138c5e 0x152410189690312 0x2254120834d04d6 0x131408988ff101a) (w 0xe9c182800d0c5e 0x44e24d81ff030a 0x2284161c18b0a91 0x130c48288191236)) (q (w 0x6140ff8113098a 0x49401f800d0936 0x1f7a01fc14502ce 0x5a089c7f10b62) (w 0x7fc0cc416798d6 0x130c475800d11be 0x99613288e48333 0x236444889ad11d5))) (q (q (w 0x25b4092826509c6 0x666261819905ba 0x2582132c49b03fd 0x11ca173ccb1068e) (w 0x226c12084c50566 0x44c066830305ce 0x9cc02142b396f2 0x44c36682c90676)) (q (w 0x49441284a30fe2 0x492139c2650566 0x128c181896907e6 0x23fc3f581b70482) (w 0x996006826504e6 0x293c139c4c51031 0x62c65887010e86 0x128c0928b791142)))) (q (q (q (w 0x3413287f7120a 0xfc0cc84f10986 0x21d43e7403f8936 0xf54118824500f6) (w 0x1ee25d814b15ba 0x1a3c1fd84530295 0x2940f087868333 0x115c02680af01e6)) (q (w 0x30412540a58116 0x3061bd823104b2 0x30402680a505e5 0x247440a837b0116) (w 0x1f3c0a9828c814b 0x114c317834d014a 0x1304261814b123e 0x247418284c5102a))) (q (q (w 0xfc24d80a58332 0xd3423c84728183 0x239c262891f102a 0x30448b82410986) (w 0x98c02641e1807e 0x125453f81e503d6 0xbd409f81410176 0x126c262837b03c2)) (q (w 0x22c25d8c450182 0x2d8205dc03f0296 0x2b424781cd00aa 0x2ec03b80fb0166) (w 0x12ec2608c450116 0x2ee01f84c50296 0xa1437a81690b65 0x213209fc99b08e6)))))) (q (q (q (q (q (w 0x2d42bb82950bd6 0x9fc35680f10bfa 0x51c023813f05ea 0x239c31a848912de) (w 0x242c23e86470a9e 0x1884202811b11a2 0x16242c587230296 0x2b742c189010dae)) (q (w 0x25045238153048a 0x2ec3e788670e42 0x245c2628815069a 0xfc261891f0182) (w 0x11c34e83ee808f 0xfc06084c306f6 0x2d61628532808f 0x25bc31a89290a9d))) (q (q (w 0x2b7439085891282 0x11c05a889d0716 0x2ec3e78153048a 0x247c2028621069a) (w 0x234448584c30296 0x245c26288150236 0x2d2023c03f0182 0x247205ac2c5154e)) (q (w 0xc0c14d40bb894e 0x131440a834d02a2 0x30406688e68183 0xfc02387f30183) (w 0x3c6261891e808f 0x227201fc03f008e 0x2ec023c11700d6 0x1532035c03f1166)))) (q (q (q (w 0x251c07b40bb928e 0x19c07d413f807e 0x239c25187f314fe 0x74448e8947027e) (w 0xb3209fc03f1166 0x131440a41478d36 0x247c2c182db06b2 0x240429083ef0d0e)) (q (w 0x245c230889d027e 0x22cc03587f3028e 0x130c2cf413f807e 0x1ac3f98147027e) (w 0xeba035c03f1166 0x96a09fc5830a42 0x131438088030e86 0x15dc32e82f50d5e))) (q (q (w 0x1fe444588a7002e 0x4944a584bb16f2 0x130c45b83b7082e 0x1f842788cd30936) (w 0x131440141e199a6 0x7ae16d835903cb 0x22c444585210b06 0x13c40f081ff030a)) (q (w 0x334c1db84c3116e 0xfe24d803f00d6 0x1ae17e830f0ded 0x20a0c2c30516ad) (w 0x12ec00b40838b12 0x6c0f941e18982 0x7fe00d860083e7 0x952125c01b0c09))))) (q (q (q (q (w 0x6c46142558036 0x96e00d8c3884b3 0x4a2128c01b04a1 0x6c4c341298036) (w 0x6e00d817284c7 0x13405783ad0385 0xd9412d820d041e 0x1a6c22f82550746)) (q (w 0x9c2058084809b 0xe1c096812f05c6 0x91411c87230d6e 0x223c04c89eb0f42) (w 0xc0c48589171036 0xf342dd4027923a 0x2be2178900810b 0x2272096c2c10ec5))) (q (q (w 0x1e8c09686b9049a 0x2474261891f040a 0x30447388b303a2 0x29d2060c7f301e2) (w 0x18bc3cc81739282 0x20403f89148387 0x31c065839280ff 0x1cc2ba408184d6)) (q (w 0x32e29e85a518b2 0x304107c22103c1 0x1b5446942458986 0x1164122868d0fca) (w 0x3541f240c18182 0x251c122c0fb01ee 0x3ba12dc0c104ab 0x532132c4450792)))) (q (q (q (w 0x66448e83050afe 0x1dc01f80f5018a 0xfc0c281530f9e 0x247412d80b5113a) (w 0x245a05ac0c10332 0x51c48f889d027e 0x22cc12d84c308c2 0x30426288151202)) (q (w 0x54c30f87ce827f 0x12ec4cb807b039a 0x35453f82630cb6 0x1f41bd882b0ea2) (w 0x15e444e83450a9a 0x4fc06084c5102a 0x247c48089170b06 0x2d448f407b8986))) (q (q (w 0x131440a807b0986 0x219c25b87ce80f7 0xd3434b81e10e42 0x20541f7891f0d3a) (w 0x4fc1bd80c1098a 0x130c03d8901122e 0x2942608a5a80f7 0x1ee060813f00f6)) (q (w 0x234a052c4c30b3e 0x14c425d87e50256 0x1ec34683cd014a 0x19fc1eb8a1a80f7) (w 0xc140b18a38814b 0x6dc66140b5868e 0x2d448183290fd6 0x904006890511be))))))))) (q (q (q (q (q (q (q (q (w 0x814382824c8183 0x1de03b83ec8257 0x148446c81eb1115 0x1bfc66988b70b06) (w 0x4fe45184f1076e 0x3447f80c11129 0x30646c84f1027e 0x9ca0b1c2d30249)) (q (w 0xaf20c2c5b10586 0x23640c288a1098a 0x226a0c2c163060a 0x58c0c2891b016a) (w 0x236409f84f10182 0xfe01f807b1146 0x5a060c0951205 0x161c01f413f8196))) (q (q (w 0x277463b403f80f6 0x254c48e407b89be 0x19463b4163807e 0x23c2bd842080cb) (w 0x2854206864a830b 0xdac02241998c5e 0x182413c40458c5e 0x184c29781a10562)) (q (w 0x1a6c31d41b7858a 0x239c095855e839b 0x227401f88f5123e 0x14b403b41eb8fe6) (w 0x9c1dc81550f9e 0x239c06684a30132 0x1fcc0f58123123a 0x132c48f40278176)))) (q (q (q (w 0xdec3a880c5033a 0x2ec473855f122e 0x1de01f88f5113a 0x247c059808b18b5) (w 0x18cc581845b0462 0x54c39087b10f9e 0xd1413e87430e2e 0x157c03b881518e2)) (q (w 0x23d4013807d11ce 0x9e44e80bb007e 0x53203bc4a30131 0x24743a880c50242) (w 0x132c269891f0d1e 0x3bc44e80bb06f6 0x9c1d8807d08b2 0x247c34184d28133))) (q (q (w 0x1ec4473855f1606 0x26440a8c710e2e 0x116403e83b101de 0x23d444e80bb004e) (w 0x239a013c579007e 0x354021409982be 0x2ee1608b8106ca 0x132090c18109dd)) (q (w 0x1aca026c2c104be 0x25cc57f415f82a2 0x4ac4734205870a 0x16c4174891d04b7) (w 0x22ca12fc917004e 0x2324080891d008e 0x254c34e4273902a 0x1adc0418b6e84f3))))) (q (q (q (q (w 0x27ac1ad87a10f52 0xc444a180cd0946 0x2344023891d11ce 0x22ca041c91f1216) (w 0x98448e40998132 0x31dc12f890104b6 0x9cc3f9891f0286 0x1fcc01f88f5123e)) (q (w 0x2fe44e0804284bf 0x10e16083651702 0x132422684df04f2 0x262139c03f18ee) (w 0x227413988150106 0xfc47a891f04be 0x9c3e789170486 0x132402140998fe6))) (q (q (w 0x26144598083102a 0x193444e87a30e52 0x2474188862f04b6 0x1fcc04c849b12a6) (w 0x1f3c48f8027007e 0x32434f4083922e 0x1c5c35c813313fe 0x18bc32687a30f32)) (q (w 0xf8c33989008133 0x29fc03483bb0b7a 0x1642099c44d004e 0x2cb410581090bba) (w 0x14ac27283e900e6 0x101c113420b804e 0x82c480818b1526 0x4cc22680270776)))) (q (q (q (w 0x58c464881518ee 0xfc47a891f113a 0x113463b4133922e 0x1a7426481e309be) (w 0x2ee47380bb0072 0xb044028a7f1701 0x254c48e842d1166 0x20c09980bb102a)) (q (w 0xfc47a89170486 0x20e3e7891f004e 0x602105c15510a1 0xe3c29e8c5906c6) (w 0x82c459869b18ee 0x24743f987cf004e 0x247c01f808312a6 0x1c8c4f588e68417))) (q (q (w 0x22cc11f8155071a 0x82c44e84c90086 0xfc4a9891d0622 0x82e3f987cf004e) (w 0xdf2113c03f12a5 0x10b445989e50d36 0x82c40a8227123a 0x1f3c01f891f004e)) (q (w 0x1f94065420b8106 0x82c63b802714fe 0x14c19a425b8106 0x4ec09e85e5011e) (w 0x3d459681090736 0x22cc04a889d04b6 0x13242598aa50d36 0x116448f802718ee)))))) (q (q (q (q (q (w 0x20c1058161123a 0x322c2b3851880a7 0x19bc27e89010fca 0x1ccc3a487b10902) (w 0x118c38787150e2e 0x239c0758359127a 0x1a6c12884d7113a 0x205421688b313ca)) (q (w 0x58448e862f00a6 0x9c3e780830416 0x14e01f88f5123e 0xf04295818d1201) (w 0x11ec1dc83e307d2 0x33425187a10e7e 0x247418888e708c6 0x242c46887f3044e))) (q (q (w 0xfc47a891f004e 0x245c029807908b6 0x8c44e280888107 0xfc47a80bb0266) (w 0x20c029807908b6 0x22cc1a680448107 0x232444e80fb0582 0x245c0b18083102a)) (q (w 0xfc47a891f004e 0x21fa022c05300f2 0x239c03b83b90a7a 0x254c48e804d1166) (w 0x7ac01f87f3008a 0x19453f404d80a6 0x134029807901ea 0x254c464891c80cb)))) (q (q (q (w 0x23d448f8065102a 0x1b1453f4083807e 0x7e411980f5018a 0x1ca435c8931070a) (w 0x2c0c1a687b10f52 0x227412888b3060a 0x13403288150106 0x1144a9891d0c5e)) (q (w 0x234448f805300f2 0x116013803f1216 0x112026c88f11cd 0x1fc09740538996) (w 0x1d0c05c86b70546 0xc6c3808709069e 0x118c06684a3049a 0x11c48e831111ce))) (q (q (w 0x9ac07581011166 0x23d448588d1113a 0x11e0a78027007e 0x254c48e814f0099) (w 0x245c1218053102a 0x752032c03f004e 0xe8c1cf83390402 0x22cc1b386870582)) (q (w 0x2054023895300ca 0xfc3e7824300a6 0x1fcc48b8045004e 0x2b402a83e2808f) (w 0xfc420e8415091e 0x116c343892d18b6 0x544026405580f2 0x205402a88b30482))))) (q (q (q (q (w 0x11c091891d00a6 0x245c02280270fe6 0x1134259892c808f 0x2bc418404d98b6) (w 0x220402082130ba2 0x23440628a7f050e 0x1c844dd89171216 0xc143ad87231336)) (q (w 0x1f3c0a9827d113a 0x9c459816311ea 0x11c0268053102a 0x2aa020c03f008a) (w 0x1a9404b808700ba 0x1be439889510d7e 0x108c06480cf0ac6 0xc5404d881b1642))) (q (q (w 0x90c08d849b03c6 0x7ec39386c302a6 0xc143ad87231262 0x11c06a804080ab) (w 0x147401e81bc8083 0x864277805b04f6 0x604020820701ea 0x18841dd818506c2)) (q (w 0x1bb402a8c5b089a 0x1d6c13e8725113a 0x90c029881502a6 0x23d448588d10f9e) (w 0x22cc4738305007e 0x245c0228123009a 0xf6013804702c6 0x3d453f809d026d)))) (q (q (q (w 0x10603c845b03c6 0xeec0c282230165 0x1e40208c5b0116 0x11c026803d08b6) (w 0x22ba013c045004e 0x131c29e80610b72 0x86c62d84150d06 0x1140138683007e)) (q (w 0xf6623821a804f 0x22b2020c03f0021 0x334c45b404599a6 0x1f5c11a8c42808f) (w 0x14e66988a6809b 0xe40104055804e 0x9c01f812505ae 0x196669802680c3))) (q (q (w 0x1fe13581cb050d 0x292041ccd31161 0x1a2c1ec40878c06 0x67409388508113) (w 0x224013408b816a 0x16c408e80a8812f 0xfc04b83211402 0x1840138125001a)) (q (w 0x9c092868b0c9e 0x49416b803911ca 0xb92030c027007e 0x11a04bc027007e) (w 0x14c66a812b17ee 0x18401388d9004e 0x26e0a2802680a7 0x22e44a808b1209))))))) (q (q (q (q (q (q (w 0x23ac48984f31961 0x1ea4072409d935a 0x27ac44785830396 0x27444888a1019a) (w 0x1045fb82410116 0x246a020c027001a 0x226c47282e7023a 0x9c006804111fe)) (q (w 0x236404d805300c2 0x21c3fb4041804e 0x1f7c00687eb135a 0x9c03287e10b92) (w 0x14e02087f100c2 0x30043fb88d90225 0x1f8402985f90a82 0x3402087eb00ca))) (q (q (w 0xb741224041804e 0x186013804100a7 0x2a425e863903ad 0x65c3fc80890b62) (w 0xca4345802111ca 0xb5c2af8125096a 0x104013800d007e 0x21e669880280cb)) (q (w 0x1d52044c2550081 0xa240b780e703da 0x1fc0358caf1336 0x18bc592818b04d6) (w 0x2a4a03fc5210b06 0x2640358169078a 0x18bc592807f08f2 0x334c4458409008e)))) (q (q (q (w 0x23641db8045074e 0x9c02a8089012e 0x23aa022c0650082 0x26b40cb406b97ee) (w 0x175a03fc00d11be 0x324067820501da 0x6741a3888d0942 0x23ec46c8895016a)) (q (w 0x2261208305001a 0x16340b783ab17f9 0x220414585d104de 0x148431781cb050e) (w 0x1d8424583050b06 0x1fb428181070ac6 0x20c437283c50da2 0xa1c44085d104de))) (q (q (w 0xd2c1a685830a42 0x72c1208acb0682 0x28541fc8479060a 0xdec03f80890386) (w 0x142203fc3a7060a 0x2261d582470b0a 0x2241f584a10a95 0x2fc3b387a303f6)) (q (w 0xa140a6816f0192 0x9ac0c584f3051e 0x236448985211142 0x1fc0358409120a) (w 0x18412083a70022 0x3401f8045060a 0x194020811b004e 0x62c520814c808b))))) (q (q (q (q (w 0x30b4068406184d6 0x1ae164880513d2 0x226c135818b1421 0x3447f862f00d6) (w 0x194022808300a6 0x246a029c0270082 0x10402280530812 0x134c1f34041804e)) (q (w 0x340608904808b 0x9ac5384053804e 0x13241ce813e80cb 0x11640138695001a) (w 0x13f4337406b8082 0x1ccc3a487b10902 0xa9438787150e2e 0x1ac04380eb06b2))) (q (q (w 0x2a24164888b0316 0x1542af84630c5e 0xedc02080470136 0x9c669803f0022) (w 0x11e02080270a36 0x9c02087410249 0x62c03288ea80ab 0x154323809b00a6)) (q (w 0x1560138197008e 0x157c05a847900c1 0x4402a803900a6 0xe604d8047007e) (w 0x171c3e9823111e1 0x5c1f3843500f2 0x1d0c390839d138e 0x178c0b28c71068a)))) (q (q (q (w 0x32c5db8b591032 0xe42a0845900d6 0x157c182809b001a 0x4402a8695008e) (w 0xe60208027007e 0x200456c849b0435 0x26c544806b0592 0x1a54023855f060a)) (q (w 0x9c01f801100aa 0x2a2201fc0390082 0xe401f88a10592 0x10428d8041004e) (w 0x1240ca4027804e 0xfe50089028073 0x1f9c404809f0f89 0x11e15b88a88083))) (q (q (w 0x23a2026c04d12a1 0x11c47b40218042 0x14e1d28286808f 0x241202ac0091141) (w 0x2449040618012 0x1ae004881880cb 0x66a03fc009116d 0xc8444f40838762)) (q (w 0xc3c0378052810f 0x18645ed878880a7 0x5245ea406f804e 0xbd404140898602) (w 0x124200408382d6 0x9ac1a8898f0542 0x25e317806e8117 0x16da04cc581119d)))))) (q (q (q (q (q (w 0x240a04dc3270142 0xe4507409d8522 0x13941d04039868e 0x2448d409f8a52) (w 0x2962e288908143 0x2a2055c00911f1 0x121401040a98012 0xd5c18c4047808e)) (q (w 0x2b6291858f030e 0x23aa057c3470cd9 0x243fb40b38012 0x1e4c35c8052816b) (w 0x1e22029c78b1262 0x9c28f861902e6 0x5d445540b98c5e 0x1e2c02982be8177))) (q (q (w 0x294a029c7930d72 0x78205fc28f0b9e 0xd3443340c18b4a 0xb1c0db88f2819f) (w 0x198c10740e58c26 0x39403088ed11fe 0x2ef40ec40e5804e 0x1714219807d0012)) (q (w 0xb1401381a1038e 0x7841ea89bc81db 0x3b4476807d0976 0x39628e80e50b4e) (w 0xc141a3896303cd 0x188c47c837504d6 0xb7c00488f31126 0x3ee072802700fa)))) (q (q (q (w 0x23fc060c07d0181 0x67207dc0fb11da 0x15a41ba807d1776 0xe2080c0270012) (w 0x250411c85ab03d2 0x1c0423f89690e86 0xe665880cd0606 0x41e1e5844307cd)) (q (w 0xf4428a87e300b1 0x20ac3a880d501a2 0x9c30b8a0f0306 0x24bc058405980fa) (w 0x8c4149802b08b6 0x27fc465838902d6 0xdd403a807d1126 0xb2c01380090ad2))) (q (q (w 0x354088813c8163 0x2ef4274802a8227 0xae0d185150b7a 0x44c01580f901a1) (w 0x1c8405882f5095e 0x16438787431336 0x12d40838017097e 0x17f413080390fd2)) (q (w 0xdd42b4810111ee 0x1f400488dd00ea 0x39428e88ef1126 0xb7c07d80270b4e) (w 0x274315819c80eb 0x23ec30b837b0072 0x237c072889500c2 0xe603a802701f6))))) (q (q (q (q (w 0x1f401c855d0b81 0x9c07d85a700ea 0x18645fd80aa8073 0x73445485791126) (w 0x20416c4075804e 0x9ac35c83a706be 0x1e4c38b83470092 0x222a040c0270c32)) (q (w 0x2032058c89f03a2 0x3e61a680e5898a 0x260404e83030c4d 0xb142a187c901f2) (w 0x27207cc0270c32 0x3e444a80970102 0x3e601380610072 0x9a02cc10700b1))) (q (q (w 0x1d431140fb86ea 0x22aa03ac03911e6 0x1d447f80f9039a 0x3b203ac07505be) (w 0x1f402c40ed8a52 0x2043f4837b0cc6 0x18643c987170a52 0x3b44498039004e)) (q (w 0x2ac03a85a711da 0xb7c01cc02701f6 0x3e409c88aa80b3 0xdda01cc03900b2) (w 0x71c21981b7177a 0x87405282c50342 0x16601380090a52 0x1a3c2d089630c81)))) (q (q (q (w 0x185c03e8af309a6 0xd1c1bd829d0a52 0x121402c800911d6 0x1d601c847d004e) (w 0xd1c2d0896302f5 0x121402c800911d6 0x29601c847d004e 0x3b63a189410551)) (q (w 0x14541e886750055 0x5ac5dc809f0346 0x1c0416c897b0c4a 0x1d44062847f01da) (w 0x238447585290c2e 0x1641bd826b053a 0x121403a88e508fa 0x9c00480a500fa))) (q (q (w 0x4e4201402b8072 0xe423e86170056 0x11f40138257004e 0x1004143402b8072) (w 0x13dc0154059850a 0x1d4129843080eb 0x13ec334409f804e 0x1c043a1894113c6)) (q (w 0x25c3a880c5029a 0xac10e840304d6 0x9c04f86170c5e 0x5842fd88e48057) (w 0x1d4406282d909c2 0x185c30c87930d72 0xdc013834704d6 0x1a3c22c8316806f)))))))) (q (q (q (q (q (q (w 0xdc28e851f11ca 0x168401f855f010e 0x1f401380750056 0xae2bc8139013e) (w 0x18bc03685cb13b5 0x27d201bc30504d6 0x11e423a841309f2 0x1f41d8806f006e)) (q (w 0x26b45ee88f30462 0x9ac4768305068e 0x1d412988f90c5e 0xdd401588dd004e) (w 0x224a036c0270056 0x1b6015806d0af2 0x18643c48941015d 0x6e447986930b06))) (q (q (w 0x23b446e825311f2 0x1b42d080750056 0x15e4043406f804e 0xac1ba806d00de) (w 0xd34613402b804e 0x354131406d804e 0x11643a8882b01de 0x9c30b87f51232)) (q (w 0x584472406f8056 0x35425540878fce 0x185c3a8809f9056 0x15c461840a5804e) (w 0xec34783b10976 0x2bc2c0806f014a 0x50c04089410982 0x9c30c878903a6)))) (q (q (q (w 0xee015847d0072 0x239434784bb0dc5 0x13040fa405980b2 0x9ac0e98058814b) (w 0x11f400188e880b3 0x9c01586190f26 0x2bc0018058815f 0x28a40c780490076)) (q (w 0x1e4413583470102 0x26ec3c986b90e2e 0x1e244a080db0072 0x9c015847d0c32) (w 0x58463c889a8007 0x1e244a0835f0fbe 0xe40e280270c32 0xc44f802b08fa))) (q (q (w 0x208c26081668007 0x20c186403b8976 0x22c4620803b0d5e 0xe9c1ac853f0092) (w 0x63c45a88ad0d72 0x26ec23e803904d6 0x1e443c987170f12 0x794013802b0c32)) (q (w 0xac00188a71116 0x1d44178805e8007 0xee01380090c2e 0x2d2024c68f0149) (w 0x1fc4758cb10076 0x2430c87930d72 0x9c015800300aa 0x25c03681c48007))))) (q (q (q (q (w 0x268c013403b8056 0xc01d888b03ca 0x1ca4003403b8056 0x5340648717060a) (w 0x9c30c87930d72 0x1c262806a800f 0xec475805500fe 0x2423e80390006)) (q (w 0x1ba001c0270056 0x9c00180390a3e 0x1d42003c02b08fa 0x9c30b882b0d22) (w 0xac0b082f10077 0x12ec12c80ee80b3 0x1fc402fc4590b4a 0x147c03e800700b2))) (q (q (w 0x11f401380030072 0x1a8c24340598056 0x38c26a80cd0052 0x29340a88a1d0322) (w 0xe9c02c830307be 0x11f401c834704d6 0x131440940298056 0x1f52037c16100b3)) (q (w 0x147c003806f098a 0x11f401380030072 0x12fc00b40078056 0x205c110826500df) (w 0x9c0048075139a 0x19ec02c40838056 0x5c406689690462 0x11f401c851f0106)))) (q (q (q (w 0x1c18180270056 0x2e22003c0030052 0x1f42d282650976 0x9c0038029924a) (w 0x1e001802b00ea 0x1d400380c10b81 0x1e00180270056 0xac0048075041d)) (q (w 0x12ec2664039804e 0x2430b80390d3a 0x126c32380270056 0x1f45ee8231006e) (w 0xa400380030a3a 0xc01380750056 0x169425d8680800f 0x9c00385c100fa))) (q (q (w 0xc28e802b00ea 0x1f402f80a0800f 0xc00389050a3e 0x9c015800900ea) (w 0xd7c01340038272 0xe2bc8002800f 0x20ac46a82750251 0x8cc3bd4029853a)) (q (w 0x18a4013402b8006 0x23c20f8120806f 0x12cc00182f50282 0x60c283880c8073) (w 0x17445238115069a 0xf6c1ee8039050e 0x1954541868d0782 0xa740f080691056)))))) (q (q (q (q (w 0x1e4c35c803701ea 0x18643c489411376 0x5843e84039804e 0xa0c0df823f15ce) (w 0x1a7202cc003060a 0xc01386170196 0x204c0a987cc80bf 0xa44573856f0f3a)) (q (w 0xf0402c805f02c2 0x195426f8a830d1a 0x1a441583d50966 0x46c00481e113ae) (w 0x3d402d84bb053a 0x25044dd87930de2 0x9c00186190f12 0x298a01cc039006e))) (q (q (w 0xa1c2e787891282 0x9c30c87930d72 0xdc014803880b3 0x2a0c0c081f08073) (w 0x78410c808f083e 0x2f640a080f50006 0xc1403284b50092 0x1e72024c02705ea)) (q (w 0x275c3e9823f02a6 0x9c03580090006 0xa401b80390092 0x1fd2014c09f006e) (w 0x202201bc00700da 0xdc3ea881713d6 0x9c30c878b0052 0x5bc5bd80f6806f)))) (q (w 0xe9c00387df0456 0xc30c87930d72 0x2044004039804e 0x185c0d880390faa) (w 0x18643c4894101b6 0x1cc0270006 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3434717672510530833112377367758066559683469317),(1,434216),(2,3456759799952514301659015063176339587286056964),(3,4685941404821157568541),(4,2089081),(5,100059853537332),(6,2040039),(7,589420237320466813160330646854679151321119),(8,14362280022),(10,106115153993840),(11,14631420108),(13,132501687664680),(14,16980353230),(15,64985149857110767285633079),(16,8322187328),(17,132506654711860),(18,10920940892388331790341),(19,983093),(20,7932964729142204964917),(21,11806488200064943956015),(24,11806281034482084618249),(25,20106723629176317131498320186482860038),(27,623986766646897307738859642933),(28,3894673301833746430761118361722933),(29,8855301946575135227957),(30,9445881519999886270584),(31,126458199507046),(32,1139456887226597392),(33,927847638392627344),(34,1153054011328954504),(35,117656066662464),(37,797227852612673577),(38,33615953924729705301673115204080793934027802640425),(41,933444572685452666255954001940),(42,100064014835766),(43,574473698805677192465142054952),(44,38387231988298772568596500),(47,77682855991262932620542005),(48,126452293902438),(50,138546921832569),(51,9195020328),(53,86869875302430),(55,13826097311),(56,9195003944),(59,4612068861783472250909),(61,633900262517986875100573720696),(63,105561572974656),(64,38387232082877113656844317),(66,127558852731013),(67,139095737794588),(68,96725429335512629555666989),(69,51513832133297966799181393326692859925),(70,596758433676414809487859687465),(74,4686035980413466746921),(75,4686036001854614593589),(76,1153054011328929903),(77,500951474198742981421310486862413091405840),(78,126452159528988),(79,14429692053),(80,131949852041328),(81,628949711360505988119847649435),(83,139104395829436),(84,139102583242873),(85,117656200880214),(86,945894393560917546937453240361),(88,968373983764807734),(89,8456708180),(90,85770363674652),(91,9076843046387410665607),(92,572025879736934453),(93,1085485720582012992),(94,36573843258872979710517265),(95,114859316620751256066301993),(96,16174997544),(101,9372031483412243456041),(103,11806488200063668707345),(104,9798992004),(107,10000425012),(108,968361341596360756),(110,10537312308),(111,9150449851753078759465),(112,702643465285042229),(114,126458266435614),(115,14647106643980540108804),(116,11437229051169969790983),(120,136353871282296),(126,17114734823),(127,14020088513048594620445),(129,1032478867289171909012273487901),(130,1139537712472424501),(133,11363757329598632009769),(134,995408780702490758),(137,990912327162503315),(139,16980123703),(143,9334971330189553860660),(150,131955825320119),(152,26643054691),(163,132505581133981),(165,136353871921272),(172,27381252195),(173,8892321548156503760937),(174,1153060609002537147),(175,4686035980413802111005),(176,16980517021),(180,14647097636781151133702),(182,89464532510094128935411720),(186,16175128791),(187,1697926886896574543),(188,11073388584),(190,801735851965055028),(191,127558516514868),(192,774709854475821097),(201,124826276857169123924754470),(204,63140905975320217401431811583942033436),(207,206716307120169),(210,1139530566855147724),(211,628949710179360359769969442876),(212,16912449588),(213,819750800901324841),(214,609136020495963651069638131753),(215,574473698252265853157117050920),(216,9150449853405432553513),(217,1860056473481437215),(224,93696436957034982704324649),(226,118209714241566),(228,1112492474402897972),(231,279805581928377254618731978783),(232,16980304065),(237,8560118009300698333224),(238,13208422760010325221414),(239,307041168527758110209454997532),(240,1761484),(241,131956228079773),(242,118210385412126),(247,1581108),(249,12483674284),(251,16711868468),(254,911220587149068666456068571181),(255,103915527053364),(257,130868618329269356340879401),(264,74357940935334443680751763),(265,127005875216530),(266,85771907293237),(267,9298023809294114586677),(269,17181843676),(270,117659958976566),(276,11363757329598631878676),(277,8782545821619176142285521360773124),(278,117660697682006),(279,136905708339252),(283,14020088513049064284189),(285,11806208965891655467037),(286,14020520860264572559389),(292,72846340749790158718566440),(293,139100905914420),(295,628928551911639402837890105372),(299,126458199482470),(302,132503030603816),(304,16980435149),(307,139104396042404),(312,15237560097920403300371),(315,12013690932),(320,963852242866847796),(326,4686022469615054454816),(329,139102583390224),(331,1098979475155214388),(332,9002857882567748780084),(339,968374535534575763),(341,14631444625),(342,309519165997544756919495245870),(348,136349374939152),(349,12416639028),(357,139102583504926),(359,1040449720550473860),(360,12415565864),(361,16980582615),(362,16711622708),(363,16711860310),(364,11363487112521276694548),(368,210015244230715),(374,1139538264241578036),(375,38387453524891682856165414),(376,1761415),(393,623995533130310265680986349732),(398,139100906020916),(401,117660630065216),(403,4575283464424686731308),(405,2007092),(406,1139508573870653492),(425,210015244214303),(430,38388007003777839204311069),(436,16980517102),(437,176480140083262),(438,38387859380282902230523945),(442,117655865049152),(444,314474553079813667132507963450),(447,500937686014194698329746387982416809009185),(448,1387177408666705940),(458,89464975227449398050234376),(460,2535581007851997329148947311476765),(461,7748456757111532191891),(462,17181663440),(467,67),(468,111225344864159681416273961),(472,16175145000),(487,16107708528),(489,968375087236694163),(490,1786065),(491,16712015912),(507,4686036011203685048382),(513,136353804714048),(525,140753394917584),(534,4686035980412527042577),(540,136903559790678),(541,136353804320784),(547,13208765033582005379110),(552,1044962122311065735),(583,62871743390167550533894278),(585,4132561606655657492524),(588,115464222261430136812830767),(596,995408780232728640),(600,16174997650),(603,139101979517073),(604,12348555316),(620,111225861386506744732450857),(622,36573843258874079222161425),(624,139102583488540),(625,8053899348),(632,16711868456),(634,421971238626495623837783361260723659489286),(645,1044953324808372359),(646,70428452356703584194584754),(648,37783396443444094274281501),(653,17114800369),(662,1908776),(668,4685981958109330333737),(684,945862663575195233759448260718),(685,139104395436084),(687,8322211925),(692,139652339056761),(695,115465624213973144286584902),(707,16712081623),(716,124826276857169123924697129),(717,1148545463832297679),(719,139654084747479),(720,16913186940),(721,1044962121102794887),(722,16174915720),(735,5192925804921273141655915116216513),(752,6288175926842787762340842975961129),(758,11437553313092724973609),(760,117653515960360),(762,140753663271088),(781,8892375579807630630952),(784,112710546333829),(785,132505513459798),(786,117658214146076),(801,1022420481855488052),(804,4686036011203349512284),(815,139104327958615),(824,636377351596218269769242394799),(827,11437373169107428777991),(829,16980517040),(838,15503909011),(843,1860056472676524094),(847,562197980314355496380232313023480002289682),(853,1823994134176776196),(856,945840594076459060),(857,4686035980413802119199),(858,1544804495337644054),(860,3547445),(868,3252501),(871,38388006841624609830600733),(873,118207835955252),(874,1085494518219407493),(876,8707800064226497757277),(877,81922609545268),(878,3318049),(882,14905541226988472623148),(887,11437373174605322436639),(888,3547433),(891,1783483730447679532),(893,1819512527466643500),(895,16107044928),(897,38387859353261304466300969),(902,314473646274736963220765335593),(904,14130777965446639697951),(907,3547447),(910,15385134050510213914643),(916,3547457),(922,3318097),(923,136353804419100),(929,3383607),(931,968378385771675814),(934,134156593676493),(938,11437445226701668032534),(943,1139538264241840292),(955,3481969),(958,1860053722890649650),(961,981902380337037433),(967,96718677764131257546350633),(970,9076843046387410174087),(975,4686036011203080978492),(987,1697926886896574567),(989,117660092907572),(1010,16175128711),(1026,1507463),(1054,114361021636748),(1057,127557308653639),(1075,11806208975237504294929),(1087,132506722009233),(1088,11363487112520941248532),(1122,864776898751397949),(1124,4686035992508094652447),(1130,1212551),(1133,11437553330685045284895),(1155,4686035995257544867895),(1160,134156593717453),(1169,11806208974138932191261),(1171,210015244755006),(1172,1720444885032951839),(1176,3416445),(1179,66498963570875804693971084),(1184,3383679),(1186,572025878327312444),(1193,139104865665144),(1210,132506722025608),(1213,1387138925356941332),(1218,11806479192864413949969),(1221,4464580473187998277652),(1225,11806425149670160670752),(1233,4686036011203080675359),(1234,112713230516357),(1244,93096623248316213114609684),(1245,3383655),(1255,986388934245384339),(1259,1212561),(1260,1507473),(1263,136901613486132),(1264,136901613240372),(1266,16175030465),(1269,1878069769794920477),(1270,10921224649951651635208),(1275,40047212550011432054132979680590397472),(1278,11806208975237504278545),(1280,139103657705574),(1287,11437553318590417379366),(1298,833265998501306502),(1299,37783433354935644885319712),(1318,19647258425752038611853334),(1325,1117014217448464504),(1328,19647332212727234408218646),(1330,38387859353240412604325905),(1337,36573843258872980180303901),(1338,1720444884832100455),(1341,1144019871287582878),(1345,118210789040275),(1348,16712081592),(1360,17181941965),(1362,140751448678557),(1363,1507461),(1372,1080990362929848404),(1400,1080943081043664937),(1401,132506654916744),(1409,1720444885033033759),(1411,36574175475913290428973073),(1433,11806488233050628382752),(1441,981902380337037398),(1443,11363577191111095369757),(1446,38387859353240412604325917),(1449,227057674960958),(1451,38388006873149807557795872),(1452,1974405),(1461,255035295425001063863829135382),(1462,89464348038150891925479460),(1463,210015244755054),(1470,14020088513050138124341),(1472,12953510036),(1489,135805256892580),(1494,15089914069593136472110),(1500,86321663098964),(1505,1108018014988288207),(1514,11806488200064943972400),(1524,1860056473481519159),(1529,16712007873),(1530,14905446628856040955950),(1531,2089209),(1538,1720444884026400827),(1539,4686036011203080757303),(1540,38388007003775087808012329),(1542,1139543212446990500),(1554,11806425149670295044137),(1555,572025880273813566),(1567,67133762608537995128238390456628027445),(1577,121509860581523),(1580,16174915748),(1581,140204377211000),(1595,136353133355128),(1596,14093884491596093202463),(1605,132506654990502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610518 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1fc416786970fd5 0x85424780a7006a 0x18643c484c103c2 0x275c25d82ab004e) (w 0x1ca41a688670f66 0xc30c80070f26 0x6043af4035804e 0x1434287801714f6)) (q (w 0x11bc1e984c1055e 0x34454181ad04f6 0xc079802f00c6 0x185425d80270012) (w 0xd417a8058805f 0x1ecc4eb80c5005e 0x1ca4003834d10ce 0x9c00186190f26))) (q (q (w 0x11f40148039006e 0xc05e8026805f 0x203453a8812806b 0x7841dd810518b2) (w 0xb6414585cf02d6 0xd43da89d7018a 0xdc01787d50606 0x1e4c3c486b91282)) (q (w 0xbe01480270c32 0x2405a851111d5 0x9045394037804e 0x784550868f1236) (w 0x2403581510006 0x2d401b8065004e 0x13140148027005e 0x25ec17084f48053)))) (q (q (q (w 0x38c07b80c51316 0x9ac1ac80e90542 0xe9c30b81b11116 0x1e4c35c8717115a) (w 0x22dc30c87891282 0x9c00180090052 0x46417582b4805f 0x12a4241813d0be6)) (q (w 0x642608051009e 0xde07a86150976 0x1a34086805f09bd 0x2a0c26081e107aa) (w 0x12ec013800901a2 0xbd401b80730073 0xa4401802f01ea 0x17cc10b87468093))) (q (q (w 0xdc49b8483041a 0x12ec00c8051009e 0x200c01780f50c2a 0x18bc024864d0936) (w 0x18643c58931116a 0x9c0048029116e 0x4c01689368033 0x126c00c80390027)) (q (w 0x22d431780490c9a 0x22dc30c878b1262 0x3d425d80270012 0x660148803005e) (w 0x22c4016c56f1155 0x58401cc68d0782 0x26ec01b80d11506 0x22dc30c87891282))))) (q (q (q (q (w 0x12d400980270012 0xbc25d80f50032 0x108201bc0291006 0xf5455083db0ca6) (w 0xa9c2608135002e 0xdc46a80d11506 0x3d400c84b50026 0xa4401802f0976)) (q (w 0x40a009c4c5013e 0x38c27a863705f6 0xd6407482a10066 0x1c5c3c583a704d6) (w 0x9c00186190f26 0x1e2c4f588a68033 0x4c3f080270c32 0xf04016402f8052))) (q (q (w 0x1a3c01c8a82805b 0x1cc0f08aa101a2 0x18643c489411376 0x22d40138009116e) (w 0x235401bc029005e 0x200c00c888b01ea 0x22b40138009116e 0xe601480130fc2)) (q (w 0x22ac2b789b91161 0xef44d283c1079a 0x1ae43c489411376 0x130400e86190f26) (w 0x22dc0f0802f116a 0x7601480270012 0x12601c80130429 0xb3c458802d1505)))) (q (q (q (w 0x2a8400e868f01c2 0x1e244a089bb03c2 0x222c01788b50c32 0x4c3f088030032) (w 0x22b40138009116e 0xe402480c50052 0x644458049006e 0x2445b88ad1006)) (q (w 0xa400987e1004e 0x1a340684013898a 0x214167401980e6 0x1a428540198032) (w 0x32c47f401d8a3a 0x240f0801d0032 0x9c29185250a3a 0x1e22009c0130006))) (q (q (w 0x9c00186190b32 0x86c11e824e803b 0x1e2c49881470d36 0x4c01380090c32) (w 0x74494880c8053 0xa41e787891282 0x1e4c38b85e10c5e 0xc01380090c32)) (q (w 0x225200ec01303a2 0xa41e7801d0172 0x1e4c38b85e10c5e 0xc01380090c32) (w 0x15200ec01303a2 0x244c0358905001e 0x1c5c23e85e1003a 0x2430c87930d72)))))) (q (q (q (q (q (w 0x4c0e880270006 0x1f9436a801e801f 0x12ec1ea868d004e 0x9c004801d8b3e) (w 0xa42cf401f801e 0xdec00f80b10c5e 0x3c01380090026 0x7c00e8054803f)) (q (w 0x3e0138009001e 0x9c00a85a70259 0x62007c00f0026 0x130420d85bf0fca) (w 0x14941e7869b08b2 0x24001800f0a3a 0x3e2628013004e 0xe02009c9d90085))) (q (q (w 0x31c34f40198116 0x1e241d382290066 0x9ac01386770d72 0x763c987170006) (w 0x7e007862311e5 0xc0c00f8485010d 0x168402383470406 0x87400186190f26)) (q (w 0x3c01380090ad2 0x87404b83748053 0x3c01380090ad2 0x2645b7402d8052) (w 0x2794264853d0f06 0x3c01380090ad2 0x1e244a0802f8d36 0x1c5c46d880911ca)))) (q (q (q (w 0x25c20186190f26 0x15a410e802d090a 0x185c00780290012 0x2a943c14029804e) (w 0x9c4f284590992 0x132016c69b001e 0x18d41bf843f087a 0x17f413881570c5a)) (q (w 0x5bc27a81590456 0x1bdc36e816912f6 0xbdc5d68bf5096a 0x624101838b09c2) (w 0xd1c12080810b42 0x25c04481c1141e 0xe9c477837511ba 0x1ddc35c87290f12))) (q (q (w 0x15a42f680290f22 0x1e4c38b821d0012 0x9c001800f0c32 0xc0c01d84e08067) (w 0xd1c0d88203100a 0xc2d08021022e 0x3c00485690c2e 0x1d540984037804e)) (q (w 0x1401cc0e70e3a 0x9ac00183a702de 0x275c57840058dee 0x12142d386f1004a) (w 0x18643c980330052 0x9606280270006 0x25ec012803901a5 0x18bc3c583a7000a))))) (q (q (q (q (w 0x42c00c86f70d92 0x238435c85a7006e 0x17b40148033090a 0x1c5c10e80090ad2) (w 0xc00786190f26 0x742b44005804e 0x121401b88e10012 0x87401485a70066)) (q (w 0x9c00786190f26 0x3c46e4005800a 0x31e41098a008033 0x2a403c80f501aa) (w 0xa4c00ec027001e 0x2504054800514ca 0xdd412086190f12 0x138400f8003004e))) (q (q (w 0x1562012c00f11ee 0x25042c184d90ac2 0x18643c887770f12 0x12d40018241004e) (w 0xce25f81a48053 0xde264800f04c2 0x10fc018816d064d 0xa460283a905ea)) (q (w 0x95c056858309b2 0x1bc439480a9006e 0x1e244a089bb0f26 0x3c30c87910eee) (w 0x17f40018241004e 0x12dc26480328053 0xb2c0148293001e 0x7c0138375004a)))) (q (q (q (w 0x9600788f709c2 0x26c25f84050349 0x9c30c87910eee 0x1324018c735001e) (w 0x309401582cb0dca 0x1c01a826d1102 0x945a380cd0606 0x1ae41ba801f0482)) (q (w 0x2a430c87930e52 0x9c00188f70032 0x14a00cc00f11de 0x1e4c394849908f2) (w 0x2374182879f0942 0x6430c87891282 0x15a4002822d1152 0x9600780270012))) (q (q (w 0xd0401281770559 0x1ca44a08499124e 0x186424e87930f12 0x23742b481a70f3e) (w 0x8b445483050012 0x3c0028027074e 0x124a00cc0190c8e 0x14c093823b1666)) (q (w 0xd743cf8499094a 0x1e244a087930e52 0xc4401380030c32 0x5dc1a08398804b) (w 0xe9c1ae879f0932 0x1e3c18887891282 0x9c30c87930e52 0x1e402240338006))))))) (q (q (q (q (q (q (w 0x14f422c80350526 0x2394347800f010e 0x23a40138019090a 0xde0138019090a) (w 0x23ac0148a651011 0x6424288e90012 0xc01b8241004e 0xa4c00e80408053)) (q (w 0x250400286250052 0x3c01b86190f12 0x9c00c848511d2 0x220401886fa803b) (w 0xd044eb84c9018a 0xa4c0158c250596 0x7401a8303000e 0x1e4c35c8729001e))) (q (q (w 0x238400488eb0c32 0x9c00c848511d2 0x1e00180370482 0x23400ec4bf0f05) (w 0x2df42b084590992 0xc14317864d0936 0x2c0c404878b1262 0x250400488eb000e)) (q (w 0x121400186190f12 0x3c01386250032 0x244758007004a 0x9c00c848511ca) (w 0xad402e89ec804b 0x1df438e82690d56 0x184c37b84690262 0xcec1a0819902ae)))) (q (q (q (w 0x5dc00086dd04ae 0x1edc05f878f1326 0x941208033187e 0x18bc1828b030932) (w 0x1400783a7000e 0x1e4c35c86f10e52 0x1e244a0878b1262 0x2447580030c32)) (q (w 0x9c00c848511c2 0x6424280210003 0x541914007804e 0x9c002800f0002) (w 0xa65dc8b80804b 0xe9c1a9837916dd 0xd7401287891282 0x18bc188864d093e))) (q (q (w 0x24c4242800911d6 0x9c00c86190f16 0x13240094007800e 0xa431280071012) (w 0x1419182c1100a 0x642428001001e 0x12c33d4001804e 0x7c32f8b5904ce)) (q (w 0x149400785a1007e 0xc01380010a46 0x126c4988236800b 0xb410d87a90c4a) (w 0x232434d8809005e 0xdd437f8403090a 0x8742b4862f012a 0x14940078617000a))))) (q (q (q (q (w 0x9c00480030002 0x10ec06a89d6800f 0x1acc0a881530fd2 0x100c18280090ad2) (w 0x3440028617002a 0x114429288f316b2 0x3c12b800709ca 0x147400180270a46)) (q (w 0x24445a140138002 0x3541cd89cf0bba 0x2d6406886131786 0x1394228852511e6) (w 0x9c2918257000e 0x202c000851d0006 0x10ea009c00f0026 0x1c8c1dc898510fe))) (q (q (w 0x4c31289eb00ee 0x1428e88f311ba 0x149400380150806 0x185c00780030002) (w 0x56c3c14013804e 0x2f0c5dc8c53139e 0x23945ac80d10c26 0x11442928013090a)) (q (w 0x3c12b800709ca 0x147400180270a46 0x82436c40198002 0x316449881810c9a) (w 0x1e0c391856d0776 0x18bc21d84bf130a 0x2d643098bc308b2 0x148c12b84e511ca)))) (q (q (q (w 0x64312815f1012 0x100c18280090ad2 0x42928007002a 0x121400286170006) (w 0x7e00780270026 0x7c03c85a500dd 0x64312815f1012 0x4c24288e51786)) (q (w 0x100c2728613060a 0x142b48257002a 0x429185250c2e 0x3c01380090006) (w 0xc740ae4001800e 0x42f840038002 0x1e2c1870c800b 0x6ba007c00105a1))) (q (q (w 0x2db2009c0d100e2 0x148400340158a46 0x167c29c8900800f 0xa7a00cc9170cc6) (w 0x7e2e781dd0cca 0x190c03382490495 0xec41338c0d0026 0x40bc832b052e)) (q (w 0x9e00081f6804b 0xa61a3818b0325 0x6a2015c55f05ad 0x2cc2ad801b1812) (w 0xb600081ef114e 0x9743e281550519 0x19c31788c503b6 0x9414b80130352)))))) (q (q (q (q (q (w 0xcac0bc83b105a2 0x229c059834709ee 0x401687e703de 0x30241b481a8805b) (w 0x2cc016836d0b02 0xb600081ef114e 0xbe00089df1511 0x289c0aa861b0f89)) (q (w 0x1f9c46285610c5e 0x9400d84ed0352 0x229c195817905a2 0xbc47380b303de) (w 0x165c1b4401b8002 0x6a4347800303e6 0x44a012c0010046 0x322c5ea878305ea))) (q (q (w 0x72018c183036a 0xc437788090992 0x309c3d887290e2e 0x244446e80d10cd6) (w 0xcac0ba8b590fca 0x18bc0f788a7068e 0x239446f80010166 0x87c26d85c6803b)) (q (w 0x11243f28c8b0356 0x12b400b80318b2a 0x237c293801d0966 0x132400b401d91ca) (w 0x24440af8809097e 0x9400e87e7118a 0x237c27285270036 0x239c059802d068e)))) (q (q (q (w 0x23940f788a7005e 0xa6200dc0010656 0x406b401d8002 0xb60008276804b) (w 0x2782017c0010655 0x40ff40338002 0xde000822e806b 0x77a01cc00101b1)) (q (w 0x4369403b8002 0x10600086b0807f 0x12e2021c0010391 0x417640458002) (w 0x126000817e808f 0xcb2025c001023d 0x40d4404d8002 0x1460008280809f))) (q (q (w 0x1b6a011c0010045 0x415d40538002 0x17600082d480b3 0x1eea02fc00101b9) (w 0x40bc40638002 0x1a600081ee80cb 0x2a036c001052d 0x40be400b8002)) (q (w 0x14b417880128003 0x194017800f00da 0x1c627b800500df 0x7ca039c01b0abe) (w 0x8940168025009a 0x19ec1b484b10006 0x148c38140038d1e 0x157c0018622809b))))) (q (q (q (q (w 0x1d6027801b0007 0x22c402682d3122d 0x1cc03a88f3022e 0x1ce00d855f009e) (w 0x245a001c003009d 0x1d4050891b17ee 0x15c4ba407380e6 0x3c036801300ce)) (q (w 0xec403284f7005e 0x1ac26e87d28027 0x15e012803913ae 0x1fdc4c289d70fa5) (w 0x1ca4012804d00ae 0x15e29186190f26 0x1fc01c89a31005 0x1604223406780d2))) (q (q (w 0x8c402d85c307ce 0x740b580150376 0x1924326856105ea 0x18bc03387e10946) (w 0x24c44dd805700fe 0x1e4c3c587890de2 0x1a40c585230c32 0x56012802d08b2)) (q (w 0x1f3c43381b30e41 0x9401c89d7102a 0x7603488b3068e 0x1fcc367823f0571) (w 0x54459891f003a 0x130c29e84b1004a 0x562c38069005e 0x148c2b48c070805)))) (q (q (q (w 0x249a00ec6170012 0x17454440578e22 0x17bc3a68c7680cf 0x34401681090186) (w 0x19c017805f11aa 0xc2c483406b96b2 0x205403587370946 0x62c1a3805700ce)) (q (w 0x1a0c01e40578022 0x8c42fa8c5a807b 0x1cdc18581510706 0x1bbc3a18721007a) (w 0x1a0c2658815068a 0x62c02b8067123e 0x54034801d0022 0x7600d80730026))) (q (q (w 0x5400e80670805 0x4c039801b00d2 0x10c1898ba28027 0xbc1eb80370bc6) (w 0x1c200ac00f00ca 0x6c00a8917090a 0x5600980730c8e 0x22c4004804d1235)) (q (w 0x9407b401d80d2 0xde4028aa701a2 0x7448b803d80ba 0x219a009c013002a) (w 0x275c40687c906d6 0x1f2200ac0250072 0x1fac367823f13ae 0x5d42588025002a)))))))) (q (q (q (q (q (q (w 0x2d5a00ac3470c5e 0x54060401d82a2 0x5600d80130006 0x4c00a817500c1) (w 0x5603480130176 0x50451282f513ed 0x1e0c0a980311916 0x10408481111016)) (q (w 0x3d403c843b0122 0x242b483470bca 0x116430b80690806 0xc63f280d100a2) (w 0x7cc23886710739 0xc45e18211002e 0x8c27280630c8e 0x116401789110a4e))) (q (q (w 0x1f945ac80d1005a 0x8fc41e87c6802f 0x189404986cf0462 0x24445ac8459002e) (w 0x242b48003005e 0x1430b80690806 0x121400a88ed0046 0x72002c0130036)) (q (w 0x34200ac4a30616 0x52a00bc6110f2a 0x762c384c50c42 0xb401f846f0145) (w 0x1fcc02f801d002e 0x3f440a891f002a 0x13942938611098a 0xbc2c389011166)))) (q (q (q (w 0xda00ac0690c8e 0xf04579400f801e 0x1ad43e7848100f2 0x1ac40a80eb085a) (w 0x19c07e891f068e 0x19c480800f08c6 0x128c1858944802f 0x441a380170e6e)) (q (w 0x247c00d8003002a 0x19c009890101fa 0x1403388b3000a 0x167c479400380d2) (w 0x3448b8009090a 0x6c009800311fe 0x62c00f8b528007 0x1e244dd87930e2e))) (q (q (w 0x205c08b8802800b 0xc060889a801b 0x200406787bc8023 0x12c401284c513ae) (w 0x148c30c87930e52 0x22740088175112a 0x2c001889b0b0e 0x19c44e40118006)) (q (w 0xc44d8011043a 0x2428d889c8023 0xc44d80111142 0x462cf806e8007) (w 0x4e33180030b4e 0x5646f8ab906d9 0x9040268b4d0139 0x1430c40178a4a))))) (q (q (q (q (w 0x14941ac80171156 0x13c08b80130006 0x4c02680e4800b 0x13140064017800a) (w 0x62002c005002e 0x4c00185a705a6 0xb4c459400d809e 0x140278117001a)) (q (w 0xc2d386630b3e 0xd1c2928c26800b 0x3600180050026 0x1c00680271201) (w 0x4c00180050c5e 0x198c00185a70b3e 0xfdc03488aa801b 0x14001800d06b2))) (q (q (w 0x4e03488a6800b 0x34002806903c9 0xc2d386630b3e 0x1a401388b2800b) (w 0x254a002c00d000a 0x14a006c5a10056 0x5e22d89d70b46 0x5c21d8155160d)) (q (w 0x11c024804b0c4a 0x5427282610a56 0x169c2d08021068e 0x3c00185250c2e) (w 0x2fa40094015800a 0xc00a819f0f12 0x1444eb4013801e 0x27f4149845b0b46)))) (q (q (q (w 0x1ca41ba804b0c4a 0xdd41a386190f26 0x168402382610092 0xa447684e50a56) (w 0x3c29286190f12 0x4c242800306ea 0xdd41a38c27000a 0xc2928013090a)) (q (w 0x82009c00f000a 0x2fcc453401585de 0x148400a862f000e 0x138c2a0818b0b06) (w 0x10e447a401591ce 0x120422d8842802f 0x3ac216843b0d6a 0x296c03d4019868e))) (q (q (w 0xbc00c88150992 0x240439b84e50a56 0x191c33185a70d3a 0x118c12086cf06f6) (w 0x343178007002e 0x140078013002a 0x100a003c03d0006 0x16003800500d2)) (q (w 0x1c002805d0089 0x1e05988e6800b 0xc2d380090021 0x173c49880fe801b) (w 0x2ac47a40118e46 0x3d401280d08027 0x1bc41ca805b01be 0x167c178879300c2)))))) (q (q (q (q (w 0x169c00485250c32 0xc120837b000a 0x5600280f1001e 0x4a00bc07f1165) (w 0x140348017002a 0x54c4eb843a8027 0x2054075834516d6 0x1a423e84030482)) (q (w 0x205200ac4cb00be 0xc2c0e780178996 0x100c2af80150e6e 0x316a00ac06908fa) (w 0x2dc24783e90832 0x166c305845b00f2 0x7cc087813c8033 0x167400080d1006a))) (q (q (w 0x145c289826907a2 0x29843a181830542 0x10ec43381530e42 0x205407583450032) (w 0x182c034847d0806 0x17c272852b0092 0x14ac2cd81e30996 0x44526400189ca)) (q (w 0x157c18580eb1246 0x24040008737002e 0x121448f85a7002a 0x11f42018241000e) (w 0xc00280690026 0x2272000c03d001e 0x1600084f1001a 0x30940fe80ad0075)))) (q (q (w 0x9041a68b4d07ee 0x30140e285830a4a 0x1ca44dd89410eee 0x1e4c3c487910b06) (w 0x14942cf8619112a 0x9c44e800900aa 0x2c44b80030b4e 0xda001c001000a)) (w 0xc10e889d0066 0x16401b40018002 0x2 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h44 h58 h59 h64 h75 h76 h80 h100 h106 h111 h112 h114
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u47 := (R u111 Z2382 111)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2610518 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3965,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1104 85),(R u101 Z1901 101),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z261,Z4045,Z261,Z261⟩,Z1288,(R (R Z2196 u47 47) u59 59),Z3297⟩,⟨⟨Z619,Z4151,Z619,Z619⟩,Z1511,Z2613,Z3563⟩,⟨Z930,Z1620,Z2806,Z3839⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3984,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1157 85),Z1957,(R Z3099 u108 108)⟩,⟨⟨Z343,Z4064,Z343,Z343⟩,(R (R Z1364 u28 28) u59 59),Z2346,Z3318⟩,⟨⟨Z678,Z4167,Z678,Z678⟩,Z1537,Z2654,Z3614⟩,⟨Z971,(R Z1656 u80 80),Z2855,Z3878⟩⟩,⟨⟨⟨Z88,Z4007,Z88,Z88⟩,Z1200,(R (R Z2033 u36 36) u48 48),(R u121 Z3144 121)⟩,⟨⟨(R u65 Z450 65),Z4089,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u76 Z1426 76),(R u112 (R u111 Z2413 111) 112),Z3378⟩,⟨(R Z723 u80 80),Z1557,(R u114 (R u100 Z2687 100) 114),Z3715⟩,⟨Z1019,Z1765,Z2907,Z3904⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4024,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1229,Z2064,Z3210⟩,⟨⟨(R Z510 u106 106),(R Z4118 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,(R u21 Z1449 21),Z2488,Z3491⟩,⟨(R u21 (R u1 Z849 1) 21),Z1583,Z2753,Z3786⟩,⟨(R u85 Z1060 85),(R (R u100 Z1865 100) u108 108),(R u121 Z2935 121),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3970 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1108 85),(R u37 Z1908 37),(R u121 Z3029 121)⟩,⟨⟨Z284,Z4049,Z284,Z284⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2285 37),Z3301⟩,⟨⟨Z645,Z4155,Z645,Z645⟩,Z1515,(R Z2619 u59 59),Z3569⟩,⟨Z944,(R Z1630 u64 64),Z2814,Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3988,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1167 85),(R u37 Z1970 37),(R Z3103 u108 108)⟩,⟨⟨Z372,Z4069,Z372,Z372⟩,Z1372,(R Z2353 u48 48),Z3323⟩,⟨Z687,Z1542,(R u114 Z2675 114),Z3619⟩,⟨Z982,(R u37 (R u1 Z1666 1) 37),Z2863,Z3882⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4011,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1215,(R u112 Z2045 112),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z469,Z4093,Z469,Z469⟩,(R u76 Z1430 76),(R u112 (R u111 Z2417 111) 112),Z3415⟩,⟨(R Z748 u47 47),Z1561,Z2691,Z3722⟩,⟨Z1026,(R u100 Z1796 100),Z2911,Z3911⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4030,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1235,(R u57 Z2076 57),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z529,(R Z4122 u106 106),Z529,Z529⟩,(R u85 Z1481 85),(R u114 Z2586 114),Z3505⟩,⟨(R u85 (R u65 Z875 65) 85),Z1587,(R Z2778 u50 50),Z3810⟩,⟨(R u85 Z1065 85),(R (R u100 Z1870 100) u108 108),(R u121 Z2939 121),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3976,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1112 85),(R u101 Z1933 101),(R u121 Z3039 121)⟩,⟨⟨(R Z296 u69 69),(R Z4054 u106 106),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1335,(R u111 (R u101 Z2313 101) 111),Z3305⟩,⟨⟨Z651,Z4159,Z651,Z651⟩,Z1519,Z2641,Z3575⟩,⟨Z956,Z1637,Z2830,Z3862⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3992,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1182,(R u111 (R u101 Z1995 101) 111),(R u57 Z3111 57)⟩,⟨⟨(R Z404 u80 80),Z4075,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1391 u75 75),(R u112 Z2369 112),Z3328⟩,⟨Z703,Z1546,(R u100 Z2679 100),Z3665⟩,⟨Z989,(R u101 (R u65 Z1692 65) 101),Z2882,Z3886⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4015,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1219,(R u100 Z2050 100),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z480 u12 12),Z4097,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u76 Z1434 76),(R u111 Z2425 111),Z3447⟩,⟨Z780,Z1566,(R u37 (R u21 Z2710 21) 37),Z3742⟩,⟨Z1036,(R u100 Z1801 100),(R u57 Z2927 57),Z3916⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4034,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u57 Z1251 57),(R u121 Z2109 121),(R u111 Z3240 111)⟩,⟨⟨(R Z536 u12 12),Z4128,(R Z536 u12 12),(R Z536 u12 12)⟩,(R u85 Z1493 85),(R u114 Z2591 114),Z3515⟩,⟨(R Z906 u50 50),Z1596,Z2793,Z3823⟩,⟨(R u85 Z1073 85),(R u101 Z1889 101),(R u121 Z2943 121),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3980,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1141 21),(R u101 Z1938 101),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z309,Z4060,Z309,Z309⟩,Z1339,(R u101 Z2322 101),(R u112 Z3309 112)⟩,⟨⟨(R Z670 u69 69),Z4163,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1530,Z2645,Z3589⟩,⟨Z967,Z1650,Z2842,Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3998,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1191,(R u101 Z2000 101),(R u121 Z3132 121)⟩,⟨⟨Z429,(R Z4081 u106 106),Z429,Z429⟩,Z1422,(R Z2380 u106 106),Z3339⟩,⟨(R Z718 u80 80),Z1551,(R u100 Z2683 100),Z3694⟩,⟨(R Z1011 u28 28),Z1712,Z2887,Z3899⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4019,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1224,(R u112 (R u100 Z2054 100) 112),Z3206⟩,⟨⟨Z491,Z4101,Z491,Z491⟩,Z1438,(R u112 (R u111 Z2463 111) 112),Z3465⟩,⟨Z830,Z1572,(R u101 (R u85 Z2736 85) 101),Z3763⟩,⟨Z1040,(R u100 Z1845 100),(R u121 Z2931 121),Z3942⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4039 u106 106),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u121 Z1274 121),(R u44 Z2130 44),(R u112 Z3293 112)⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u108 108),Z4132,(R (R u76 (R Z615 u75 75) 76) u108 108),(R (R u76 (R Z615 u75 75) 76) u108 108)⟩,Z1504,Z2598,Z3522⟩,⟨(R u114 Z924 114),Z1605,(R u114 Z2797 114),Z3830⟩,⟨(R u21 Z1080 21),(R u101 Z1894 101),(R u121 (R u114 Z2974 114) 121),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3966,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1105 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z3026 121)⟩,⟨⟨Z262,Z4046,Z262,Z262⟩,Z1305,(R (R Z2220 u75 75) u108 108),(R u112 Z3298 112)⟩,⟨⟨Z621,Z4152,Z621,Z621⟩,Z1512,(R Z2615 u59 59),Z3564⟩,⟨Z936,(R Z1627 u28 28),Z2811,Z3840⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3985,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1158 85),Z1958,Z3100⟩,⟨⟨(R Z349 u69 69),Z4065,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1365 u28 28) u59 59),Z2348,Z3319⟩,⟨Z681,Z1539,Z2656,Z3615⟩,⟨Z972,(R Z1657 u80 80),Z2856,Z3879⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4008,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1201,(R u112 (R u100 Z2042 100) 112),(R u121 Z3150 121)⟩,⟨⟨(R Z455 u75 75),Z4090,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1427,(R u112 (R u111 Z2414 111) 112),Z3395⟩,⟨Z724,Z1558,(R u114 Z2688 114),Z3716⟩,⟨Z1020,Z1782,Z2908,Z3905⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4027,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1230,(R u57 Z2067 57),Z3211⟩,⟨⟨Z524,(R Z4119 u106 106),Z524,Z524⟩,(R u21 Z1461 21),(R Z2511 u50 50),Z3495⟩,⟨(R u85 (R u65 Z862 65) 85),Z1584,Z2767,Z3787⟩,⟨(R u85 Z1061 85),(R (R u100 Z1866 100) u108 108),(R u121 Z2936 121),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3971,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1109 85),(R u37 Z1912 37),(R u121 Z3036 121)⟩,⟨⟨Z288,Z4050,Z288,Z288⟩,(R (R Z1314 u28 28) u58 58),(R Z2299 u47 47),(R u112 Z3302 112)⟩,⟨⟨Z647,Z4156,Z647,Z647⟩,Z1516,(R Z2620 u59 59),Z3570⟩,⟨Z945,(R (R Z1631 u28 28) u64 64),Z2815,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3989,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1168 85),(R u111 (R u101 Z1986 101) 111),(R Z3104 u108 108)⟩,⟨⟨Z374,Z4072,Z374,Z374⟩,(R Z1388 u75 75),(R u112 Z2358 112),Z3325⟩,⟨Z690,Z1543,(R u114 (R u100 Z2676 100) 114),Z3620⟩,⟨Z983,(R u37 (R u1 Z1672 1) 37),Z2866,Z3883⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4012,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1216,(R u112 Z2046 112),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z476,Z4094,Z476,Z476⟩,Z1431,(R u112 (R u111 Z2418 111) 112),Z3427⟩,⟨(R Z749 u47 47),Z1562,(R u100 Z2692 100),Z3724⟩,⟨Z1029,(R u100 Z1797 100),(R u57 Z2923 57),Z3913⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4031,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u57 Z1239 57),(R u57 Z2080 57),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨Z531,(R Z4123 u106 106),Z531,Z531⟩,(R u85 Z1487 85),(R u114 Z2588 114),Z3508⟩,⟨Z883,Z1588,(R u114 Z2790 114),Z3816⟩,⟨(R u85 Z1066 85),(R u37 Z1873 37),(R u121 Z2940 121),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3977,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1131 21),(R u101 Z1934 101),(R u121 Z3040 121)⟩,⟨⟨(R Z298 u69 69),Z4055,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1336,(R u111 (R u101 Z2316 101) 111),(R u112 Z3306 112)⟩,⟨⟨(R Z666 u69 69),Z4160,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1525,Z2642,Z3577⟩,⟨Z957,Z1641,Z2837,Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3995 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1187,(R u101 Z1996 101),(R u57 Z3112 57)⟩,⟨⟨(R Z405 u80 80),Z4076,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1392 u75 75),(R u112 Z2370 112),Z3331⟩,⟨Z704,Z1547,Z2680,Z3666⟩,⟨Z990,(R u101 (R u65 Z1698 65) 101),(R Z2883 u64 64),Z3896⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4016,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1221,(R u112 Z2051 112),Z3199⟩,⟨⟨(R Z481 u12 12),Z4098,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1435,(R u111 Z2426 111),Z3454⟩,⟨Z785,Z1569,(R u37 (R u21 Z2716 21) 37),Z3746⟩,⟨Z1037,Z1808,(R u57 Z2928 57),Z3917⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4035,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u121 Z1265 121),(R Z2112 u106 106),Z3259⟩,⟨⟨(R u76 Z605 76),Z4129,(R u76 Z605 76),(R u76 Z605 76)⟩,Z1496,(R u114 Z2592 114),Z3517⟩,⟨Z920,Z1597,Z2794,Z3826⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1890 101),(R u121 Z2944 121),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3981,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1143 21),(R u101 Z1939 101),Z3085⟩,⟨⟨Z331,Z4061,Z331,Z331⟩,Z1340,Z2329,(R u112 Z3310 112)⟩,⟨⟨Z671,Z4164,Z671,Z671⟩,Z1532,Z2646,Z3591⟩,⟨Z968,(R Z1653 u80 80),Z2849,Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4003,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1193,Z2011,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z437 65),(R Z4082 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u76 Z1423 76),(R u112 (R u111 Z2409 111) 112),Z3341⟩,⟨(R Z719 u80 80),Z1553,(R u114 Z2684 114),Z3707⟩,⟨(R Z1013 u28 28),(R u114 (R u100 Z1750 100) 114),Z2893,Z3900⟩⟩,⟨⟨⟨Z141,Z4020,Z141,Z141⟩,Z1226,(R u112 (R u100 Z2055 100) 112),Z3207⟩,⟨⟨(R u76 Z496 76),Z4102,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u76 Z1439 76),(R u112 (R u111 Z2464 111) 112),Z3467⟩,⟨(R u21 (R u1 Z836 1) 21),Z1573,(R u101 (R u85 Z2742 85) 101),Z3769⟩,⟨Z1041,(R u100 Z1848 100),(R u121 Z2932 121),Z3943⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4040,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u121 Z1277 121),(R Z2142 u58 58),Z3294⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108),Z4148,(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108)⟩,Z1506,Z2601,Z3524⟩,⟨(R u114 Z925 114),Z1606,(R u114 Z2798 114),Z3832⟩,⟨(R u21 Z1083 21),(R u101 Z1895 101),(R u121 Z2976 121),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3967,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1106 85),Z1905,(R u121 Z3027 121)⟩,⟨⟨(R Z270 u5 5),Z4047,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1310 u28 28) u58 58),(R u44 Z2226 44),Z3299⟩,⟨⟨Z622,Z4153,Z622,Z622⟩,Z1513,(R Z2616 u59 59),Z3566⟩,⟨Z941,(R (R Z1628 u28 28) u64 64),Z2812,Z3841⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3986,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1159 85),(R u37 Z1959 37),(R Z3101 u108 108)⟩,⟨⟨(R Z352 u69 69),Z4066,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1366 u28 28) u59 59),Z2349,Z3321⟩,⟨Z683,Z1540,Z2665,Z3616⟩,⟨Z980,(R Z1658 u80 80),Z2858,Z3880⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4009,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1202,(R u100 Z2043 100),Z3155⟩,⟨⟨Z459,Z4091,Z459,Z459⟩,(R u76 Z1428 76),(R u112 (R u111 Z2415 111) 112),Z3401⟩,⟨Z730,Z1559,(R u114 (R u100 Z2689 100) 114),Z3719⟩,⟨Z1021,Z1785,Z2909,(R Z3907 u106 106)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4028,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1231,(R u57 Z2070 57),Z3226⟩,⟨⟨Z525,(R Z4120 u106 106),Z525,Z525⟩,Z1470,(R u121 (R u114 Z2516 114) 121),Z3500⟩,⟨(R u85 (R u65 Z868 65) 85),Z1585,Z2768,Z3789⟩,⟨(R u85 Z1062 85),(R (R u100 Z1868 100) u108 108),(R u121 Z2937 121),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3974,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1110 85),(R u37 Z1913 37),(R u121 Z3037 121)⟩,⟨⟨Z291,Z4051,Z291,Z291⟩,Z1316,(R u111 (R u101 Z2304 101) 111),Z3303⟩,⟨⟨Z648,Z4157,Z648,Z648⟩,Z1517,Z2630,Z3572⟩,⟨Z946,(R (R Z1632 u28 28) u64 64),Z2823,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3990,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1170 85),(R u101 Z1987 101),Z3105⟩,⟨⟨(R Z401 u80 80),Z4073,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1389,(R u112 Z2359 112),Z3326⟩,⟨Z694,Z1544,(R u114 Z2677 114),Z3651⟩,⟨Z985,(R u37 (R u1 Z1677 1) 37),(R Z2880 u64 64),Z3884⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4013,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1217,(R u112 (R u100 Z2048 100) 112),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z478,Z4095,Z478,Z478⟩,(R u76 Z1432 76),(R u111 Z2420 111),Z3428⟩,⟨(R (R Z771 u75 75) u80 80),Z1563,(R u100 Z2693 100),Z3726⟩,⟨Z1033,(R u100 Z1799 100),(R u57 Z2924 57),Z3914⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4032,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u57 Z1242 57),(R u121 Z2102 121),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨Z532,Z4126,Z532,Z532⟩,(R u85 Z1488 85),(R u114 Z2589 114),Z3510⟩,⟨Z894,Z1591,(R u114 Z2791 114),Z3817⟩,⟨(R u85 Z1068 85),(R u37 Z1879 37),(R u121 Z2941 121),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3978,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1133 21),(R u101 Z1936 101),(R u121 Z3041 121)⟩,⟨⟨Z305,Z4058,Z305,Z305⟩,Z1337,(R u111 (R u101 Z2317 101) 111),(R u112 Z3307 112)⟩,⟨⟨(R Z668 u69 69),Z4161,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1527,Z2643,Z3578⟩,⟨Z959,Z1643,Z2838,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3996 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1189,(R u111 (R u101 Z1998 101) 111),(R u57 Z3117 57)⟩,⟨⟨Z406,Z4077,Z406,Z406⟩,(R Z1393 u75 75),(R u112 Z2371 112),Z3333⟩,⟨Z705,Z1548,(R u100 Z2681 100),Z3668⟩,⟨Z996,(R u101 (R u65 Z1703 65) 101),(R Z2884 u64 64),Z3897⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4017,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1222,(R u112 Z2052 112),Z3204⟩,⟨⟨(R u76 Z486 76),Z4099,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u76 Z1436 76),(R u111 Z2427 111),Z3456⟩,⟨Z791,Z1570,(R u37 (R u21 Z2719 21) 37),Z3747⟩,⟨Z1038,Z1811,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3940⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4036,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u121 Z1268 121),(R u44 Z2118 44),Z3291⟩,⟨⟨(R (R (R u76 (R Z613 u75 75) 76) u80 80) u108 108),Z4130,(R (R (R u76 (R Z613 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u75 75) 76) u80 80) u108 108)⟩,Z1500,(R u114 Z2593 114),Z3519⟩,⟨(R u114 Z922 114),Z1600,Z2795,Z3828⟩,⟨Z1076,(R u101 Z1891 101),(R u121 Z2945 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3982,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1154,(R u101 Z1940 101),Z3091⟩,⟨⟨Z333,Z4062,Z333,Z333⟩,Z1341,Z2335,Z3312⟩,⟨⟨Z672,Z4165,Z672,Z672⟩,Z1533,Z2647,Z3596⟩,⟨Z969,Z1654,Z2850,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4004,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1197,Z2021,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z441 65),Z4083,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1424,(R u112 (R u111 Z2411 111) 112),Z3351⟩,⟨(R Z720 u80 80),Z1554,(R u114 (R u100 Z2685 100) 114),Z3708⟩,⟨(R Z1014 u28 28),(R u100 Z1751 100),Z2900,Z3902⟩⟩,⟨⟨⟨Z147,Z4021,Z147,Z147⟩,Z1227,(R u100 Z2056 100),Z3208⟩,⟨⟨(R u76 Z497 76),(R Z4114 u106 106),(R u76 Z497 76),(R u76 Z497 76)⟩,(R u76 Z1440 76),(R u112 (R u111 Z2469 111) 112),Z3473⟩,⟨(R u21 (R u1 Z842 1) 21),Z1580,(R u101 (R u85 Z2745 85) 101),Z3774⟩,⟨(R u21 Z1049 21),(R u100 Z1854 100),(R u121 Z2933 121),Z3944⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4043,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u121 Z1280 121),Z2170,Z3295⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z4149,(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,Z1507,Z2606,Z3525⟩,⟨(R u114 Z927 114),Z1608,Z2799,Z3833⟩,⟨(R u21 Z1085 21),(R u101 Z1896 101),(R u121 (R u114 Z2977 114) 121),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3968,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1107 85),(R u37 Z1907 37),(R u121 Z3028 121)⟩,⟨⟨(R Z272 u5 5),Z4048,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R Z1311 u28 28) u58 58),(R (R u44 (R (R Z2245 u12 12) u36 36) 44) u48 48),(R u112 Z3300 112)⟩,⟨⟨(R Z639 u5 5),Z4154,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1514,(R Z2618 u59 59),Z3568⟩,⟨Z943,(R (R Z1629 u28 28) u64 64),Z2813,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3987,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1166 85),(R u37 Z1961 37),(R Z3102 u108 108)⟩,⟨⟨Z371,(R Z4068 u106 106),Z371,Z371⟩,(R Z1367 u59 59),(R Z2351 u48 48),Z3322⟩,⟨Z684,Z1541,(R u114 Z2674 114),Z3617⟩,⟨Z981,Z1659,Z2859,Z3881⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4010,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1213,(R u100 Z2044 100),Z3158⟩,⟨⟨Z465,Z4092,Z465,Z465⟩,Z1429,(R u112 (R u111 Z2416 111) 112),Z3412⟩,⟨(R Z747 u47 47),Z1560,(R u100 Z2690 100),Z3721⟩,⟨Z1023,(R Z1788 u36 36),Z2910,Z3908⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4029,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1232,(R u57 Z2074 57),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z528,(R Z4121 u106 106),Z528,Z528⟩,(R u85 Z1475 85),(R u114 Z2580 114),Z3501⟩,⟨(R u85 (R u65 Z873 65) 85),Z1586,(R Z2776 u50 50),Z3792⟩,⟨(R u85 Z1064 85),(R (R u100 Z1869 100) u108 108),(R u121 Z2938 121),(R Z3950 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3975,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1111 85),(R u101 Z1932 101),(R u121 Z3038 121)⟩,⟨⟨Z293,Z4052,Z293,Z293⟩,Z1325,(R u101 Z2311 101),(R u112 Z3304 112)⟩,⟨⟨Z650,Z4158,Z650,Z650⟩,Z1518,Z2636,Z3574⟩,⟨Z954,Z1634,Z2824,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3991,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1171 85),(R u101 Z1988 101),(R u57 Z3106 57)⟩,⟨⟨(R Z403 u80 80),Z4074,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1390 u75 75),Z2365,Z3327⟩,⟨Z697,Z1545,Z2678,Z3661⟩,⟨Z988,(R u37 (R u1 Z1678 1) 37),(R Z2881 u64 64),Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4014,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1218,(R u100 Z2049 100),(R Z3183 u58 58)⟩,⟨⟨Z479,Z4096,Z479,Z479⟩,Z1433,(R u111 Z2424 111),Z3430⟩,⟨Z779,Z1565,Z2700,Z3735⟩,⟨Z1034,(R u100 Z1800 100),(R u57 Z2925 57),Z3915⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4033,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u57 Z1245 57),(R u121 Z2106 121),(R (R Z3237 u47 47) u59 59)⟩,⟨⟨(R Z534 u12 12),Z4127,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u85 Z1490 85),(R u114 Z2590 114),Z3512⟩,⟨Z897,Z1592,(R u114 Z2792 114),Z3818⟩,⟨(R u85 Z1069 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3979,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1140 21),(R u101 Z1937 101),Z3052⟩,⟨⟨Z308,Z4059,Z308,Z308⟩,Z1338,(R u101 Z2320 101),Z3308⟩,⟨⟨(R Z669 u69 69),Z4162,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1529,Z2644,Z3579⟩,⟨Z962,Z1647,Z2839,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3997,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1190,(R u111 (R u101 Z1999 101) 111),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z408 1),Z4078,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1421,Z2375,Z3337⟩,⟨Z715,Z1550,Z2682,Z3670⟩,⟨(R Z1010 u28 28),(R u101 (R u65 Z1704 65) 101),(R Z2885 u64 64),Z3898⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4018,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1223,Z2053,Z3205⟩,⟨⟨(R u76 Z488 76),Z4100,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u76 Z1437 76),(R u111 Z2434 111),Z3460⟩,⟨(R (R Z799 u12 12) u48 48),Z1571,(R u37 (R u21 Z2720 21) 37),Z3756⟩,⟨Z1039,Z1817,(R u121 Z2930 121),Z3941⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4037,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u121 Z1271 121),Z2124,Z3292⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u108 108),Z4131,(R (R (R u76 (R Z614 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z614 u75 75) 76) u80 80) u108 108)⟩,Z1501,Z2594,Z3521⟩,⟨Z923,Z1603,(R u114 Z2796 114),Z3829⟩,⟨(R u21 Z1077 21),(R u101 Z1892 101),(R u121 Z2973 121),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3983,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1156 85),(R u101 Z1941 101),Z3096⟩,⟨⟨Z334,Z4063,Z334,Z334⟩,(R (R Z1363 u28 28) u59 59),Z2339,Z3317⟩,⟨⟨Z677,Z4166,Z677,Z677⟩,Z1536,Z2652,Z3602⟩,⟨Z970,(R Z1655 u80 80),Z2853,Z3876⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4006,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1199,Z2027,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z449 65),Z4084,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1425,(R u112 (R u111 Z2412 111) 112),Z3372⟩,⟨(R Z721 u80 80),Z1556,(R u114 Z2686 114),Z3713⟩,⟨(R Z1015 u28 28),(R u114 (R u100 Z1754 100) 114),Z2906,Z3903⟩⟩,⟨⟨⟨Z153,(R Z4023 u106 106),Z153,Z153⟩,Z1228,(R u112 Z2057 112),Z3209⟩,⟨⟨(R u76 Z499 76),(R Z4117 u106 106),(R u76 Z499 76),(R u76 Z499 76)⟩,Z1442,(R u112 (R (R Z2487 u80 80) u108 108) 112),Z3488⟩,⟨(R u21 (R u1 Z847 1) 21),Z1582,(R u101 (R u85 Z2746 85) 101),Z3784⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z1860 100),(R u121 Z2934 121),Z3945⟩⟩,⟨⟨⟨Z258,Z4044,Z258,Z258⟩,Z1282,(R u44 Z2179 44),(R u112 Z3296 112)⟩,⟨⟨Z618,Z4150,Z618,Z618⟩,Z1510,Z2610,Z3540⟩,⟨(R u114 Z929 114),Z1609,Z2803,Z3835⟩,⟨(R u85 Z1103 85),(R u101 Z1898 101),(R u121 Z2979 121),Z3964⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
