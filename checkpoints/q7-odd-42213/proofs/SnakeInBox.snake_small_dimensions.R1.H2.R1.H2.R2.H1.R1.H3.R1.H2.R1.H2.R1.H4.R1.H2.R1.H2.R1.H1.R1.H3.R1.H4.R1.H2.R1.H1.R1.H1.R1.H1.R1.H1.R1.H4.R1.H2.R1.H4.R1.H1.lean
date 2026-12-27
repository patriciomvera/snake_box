import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s2680505 : Store4 := (node (node (node (node (node (lf 57349) (lf 12148056213) (lf 1099008066820260036) (lf 3457393)) (node (lf 7674638256168252850312) (lf 15503777927) (lf 141303419363565) (lf 117659824472116)) (node (lf 8117414157133615890572) (lf 132505178595473) (lf 139104127525053) (lf 8117414157133615890572)) (node (lf 385069) (lf 68725718491165) (lf 3391797) (lf 385069))) (node (node (lf 10000343173) (lf 16845856923) (lf 6913040425) (lf 3375485)) (node (lf 46732801122323) (lf 181425459019852) (lf 2056437) (lf 125359358771296)) (node (lf 53328528777233) (lf 14698602707) (lf 141304157634784) (lf 53328528777233)) (node (lf 15906349229) (lf 139103053717661) (lf 3506497) (lf 15906349229))) (node (node (lf 10134560903) (lf 103915996946589) (lf 68726792429645) (lf 126453501706256)) (node (lf 5838659603) (lf 13758931085) (lf 16712114389) (lf 5838659603)) (node (lf 125905692598437) (lf 1098999269653250196) (lf 3547567) (lf 125905692598437)) (node (lf 3288719401) (lf 123710025162959) (lf 3375445) (lf 3288719401))) (node (node (lf 9887797121271134789636) (lf 14295867589) (lf 7449927759) (lf 86871887822876)) (node (lf 120407194820755) (lf 16040714439) (lf 8389615707) (lf 120407194820755)) (node (lf 96218610196615) (lf 14832853147) (lf 3522847) (lf 96218610196615)) (node (lf 132503030800529) (lf 1013431976714698912) (lf 3514795) (lf 132503030800529)))) (node (node (node (lf 1106053) (lf 20804157462) (lf 9003074083391570215076) (lf 3391859)) (node (lf 82814444134824463330082835) (lf 1035945575865442438) (lf 1153054011731837136) (lf 123159530176596)) (node (lf 88521357615255) (lf 132506252353741) (lf 9445872513899808129212) (lf 88521357615255)) (node (lf 1532079) (lf 123709890977949) (lf 3359031) (lf 1532079))) (node (node (lf 13221601413) (lf 8389107771) (lf 8121098341) (lf 3539325)) (node (lf 10182836931262867980292) (lf 14631420108) (lf 2023651) (lf 138553498501216)) (node (lf 88521357631633) (lf 51132995624981) (lf 3187075) (lf 88521357631633)) (node (lf 7449485359) (lf 53332690034775) (lf 3227973) (lf 7449485359))) (node (node (lf 13355835527) (lf 851282596235411612) (lf 132507057823949) (lf 1277980)) (node (lf 10256777031044682629126) (lf 1695823) (lf 16980549813) (lf 10256777031044682629126)) (node (lf 125906229502117) (lf 1540282755446358038) (lf 3522833) (lf 125906229502117)) (node (lf 7583703085) (lf 122609976598687) (lf 3539285) (lf 7583703085))) (node (node (lf 918828891648401540) (lf 15369543813) (lf 132507192058031) (lf 117658213859356)) (node (lf 51129237069845) (lf 8781650092566125265038) (lf 8255135803) (lf 51129237069845)) (node (lf 95668787273862) (lf 9224371956933029675162) (lf 3211559) (lf 95668787273862)) (node (lf 417811) (lf 1859683) (lf 3342691) (lf 417811)))) (node (node (node (lf 1089541) (lf 1474728) (lf 61029808136231) (lf 3408249)) (node (lf 14161191059) (lf 13960265924) (lf 1153054011731607728) (lf 136353669906516)) (node (lf 8191210140077751713934) (lf 16174948497) (lf 25636585582) (lf 8191210140077751713934)) (node (lf 7315267629) (lf 123709890928845) (lf 3522871) (lf 7315267629))) (node (node (lf 7231862348606289805445) (lf 4094009373) (lf 13282196226605658701864) (lf 3441023)) (node (lf 117110136283283) (lf 6241755205) (lf 2056403) (lf 138553766936676)) (node (lf 88521290514576) (lf 12544200348022960848916) (lf 3260675) (lf 88521290514576)) (node (lf 11142328842871013425166) (lf 53332690001951) (lf 3342663) (lf 11142328842871013425166))) (node (node (lf 7305658333200028598407) (lf 21475328032) (lf 139104127590605) (lf 1736788)) (node (lf 117657878806662) (lf 6375989319) (lf 16712130791) (lf 117657878806662)) (node (lf 1026919682631049348) (lf 999917328870719638) (lf 3293461) (lf 1026919682631049348)) (node (lf 7583703057) (lf 53332690051105) (lf 3490135) (lf 7583703057))) (node (node (lf 96217938927759) (lf 1630279) (lf 131957436039342) (lf 138548935098396)) (node (lf 88521223397525) (lf 53331750395921) (lf 2072701) (lf 88521223397525)) (node (lf 10920688686960707141640) (lf 68725718605909) (lf 3195179) (lf 10920688686960707141640)) (node (lf 102266662445202) (lf 15436906723) (lf 3228009) (lf 102266662445202)))) (node (node (node (lf 2483200005) (lf 11585104750433446281242) (lf 1108012517094375590) (lf 3506553)) (node (lf 14161240211) (lf 13960265864) (lf 1007667) (lf 126458199326806)) (node (lf 2214846481) (lf 5839151123) (lf 141304224751841) (lf 2214846481)) (node (lf 12684992677) (lf 123709890863261) (lf 3375425) (lf 12684992677))) (node (node (lf 2617434119) (lf 95509714816837451367415836) (lf 1941613) (lf 85771570872336)) (node (lf 117110136283269) (lf 14832771277) (lf 1728691) (lf 136355548954736)) (node (lf 55528894308389) (lf 990909030104334484) (lf 3350935) (lf 55528894308389)) (node (lf 16040452263) (lf 6376054863) (lf 3293515) (lf 16040452263))) (node (node (lf 9731907717) (lf 1613893) (lf 1135037413527748780) (lf 1884262)) (node (lf 10404369013426366930962) (lf 14966989007) (lf 3080313) (lf 10404369013426366930962)) (node (lf 6912548903) (lf 9076798001593970114710) (lf 3162395) (lf 6912548903)) (node (lf 132503030849681) (lf 1585320401457250336) (lf 3375457) (lf 132503030849681))) (node (node (lf 1187857) (lf 15503843527) (lf 7584210993) (lf 125355600674856)) (node (lf 8117288054694580748428) (lf 15101206735) (lf 14020088513050138345532) (lf 8117288054694580748428)) (node (lf 11879653541) (lf 53332555767837) (lf 3326251) (lf 11879653541)) (node (lf 1387141674136125460) (lf 7315693637) (lf 3211631) (lf 1387141674136125460))))) (node (node (node (node (lf 155653) (lf 103915996881045) (lf 1099008066820260004) (lf 3482023)) (node (lf 7674638256168252833928) (lf 127008023109831) (lf 141303419363537) (lf 123157382692916)) (node (lf 1302559) (lf 15101206733) (lf 9445872513900345131228) (lf 1302559)) (node (lf 163831125229612) (lf 105181121517887267174711324) (lf 3424565) (lf 163831125229612))) (node (node (lf 11074084997) (lf 1548349) (lf 8121098343) (lf 3391869)) (node (lf 29139004465157) (lf 1695949) (lf 2007267) (lf 126458870415456)) (node (lf 6509830173) (lf 14430134419) (lf 141304157569248) (lf 6509830173)) (node (lf 15906218125) (lf 139103053652125) (lf 3522881) (lf 15906218125))) (node (node (lf 11208302727) (lf 139100905971885) (lf 68726792429613) (lf 131951059927056)) (node (lf 2080563207) (lf 15906611405) (lf 16712114357) (lf 2080563207)) (node (lf 99517145063557) (lf 1761367) (lf 3383707) (lf 99517145063557)) (node (lf 7583703087) (lf 123710025162911) (lf 3391829) (lf 7583703087))) (node (node (lf 86321394720901) (lf 15369609413) (lf 7449927727) (lf 92369446043676)) (node (lf 120409073901723) (lf 13893165199) (lf 8389615675) (lf 120409073901723)) (node (lf 127005338443943) (lf 16846151899) (lf 3326241) (lf 127005338443943)) (node (lf 1466419) (lf 1153045214564941984) (lf 3539297) (lf 1466419)))) (node (node (node (lf 1204357) (lf 170427658059798) (lf 1099008066820014244) (lf 3539315)) (node (lf 10134659219) (lf 14027382981) (lf 1153054011731837104) (lf 125358553464916)) (node (lf 7010483411371519295630) (lf 132505178579089) (lf 9335178535360133824700) (lf 7010483411371519295630)) (node (lf 12483674284) (lf 139103053766869) (lf 3408183) (lf 12483674284))) (node (node (lf 11074183301) (lf 4094074925) (lf 7584129065) (lf 3359103)) (node (lf 10182981046450943836164) (lf 5436448837) (lf 2023635) (lf 126459138850916)) (node (lf 123705863954589) (lf 1531274456545771588) (lf 3195139) (lf 123705863954589)) (node (lf 3154436111) (lf 6510338139) (lf 3293509) (lf 3154436111))) (node (node (lf 11208417415) (lf 1135011022429913260) (lf 132507057823917) (lf 1294366)) (node (lf 118208171532435) (lf 5436465223) (lf 16443547861) (lf 118208171532435)) (node (lf 125906229436549) (lf 1540278906820018198) (lf 3391763) (lf 125906229436549)) (node (lf 3288670225) (lf 1008928926708973774) (lf 3359063) (lf 3288670225))) (node (node (lf 918828892453707908) (lf 125908377247941) (lf 132507191861423) (lf 123155772080156)) (node (lf 33537319477269) (lf 1712209) (lf 16980599003) (lf 33537319477269)) (node (lf 126455515504774) (lf 1810525) (lf 3309863) (lf 126455515504774)) (node (lf 12550840499) (lf 6913040483) (lf 3391845) (lf 12550840499)))) (node (node (node (lf 1409359877) (lf 2031796) (lf 1108016365720846534) (lf 3424633)) (node (lf 10403111059) (lf 114362498449544) (lf 1153054011597390000) (lf 138552693194836)) (node (lf 1318945) (lf 1728595) (lf 25636585566) (lf 1318945)) (node (lf 7315365933) (lf 139103322218709) (lf 3391803) (lf 7315365933))) (node (node (lf 1543577607) (lf 8389107757) (lf 1621357445350457384) (lf 3506559)) (node (lf 99516339626117) (lf 7315497029) (lf 2056371) (lf 131956831289446)) (node (lf 1351717) (lf 1531274456545656852) (lf 3293443) (lf 1351717)) (node (lf 11879702695) (lf 6510338127) (lf 3162443) (lf 11879702695))) (node (node (lf 1188972292462395396) (lf 175925887369248) (lf 139104127590573) (lf 1753174)) (node (lf 1269787) (lf 7449731143) (lf 16712130775) (lf 1269787)) (node (lf 1368103) (lf 1108007568553951382) (lf 3211543) (lf 1368103)) (node (lf 91882494582086001678942224) (lf 1585320401457348688) (lf 3539287) (lf 91882494582086001678942224))) (node (node (lf 113810124972175) (lf 56630687883271) (lf 131407076245678) (lf 98966650126366)) (node (lf 103914654638235) (lf 62128917192721) (lf 1711436586065690716) (lf 103914654638235)) (node (lf 11342766245) (lf 68725718605853) (lf 3244331) (lf 11342766245)) (node (lf 1482805) (lf 1876069) (lf 3342697) (lf 1482805)))) (node (node (node (lf 4630683653) (lf 12685107355) (lf 1108016365720617126) (lf 3539321)) (node (lf 7748434236364146507923) (lf 13960249480) (lf 679987) (lf 131955757547606)) (node (lf 53328528793617) (lf 14430150867) (lf 141304224686305) (lf 53328528793617)) (node (lf 11611185293) (lf 139103322218653) (lf 3408193) (lf 11611185293))) (node (node (lf 4764917767) (lf 103916399665309) (lf 68727060930661) (lf 86871082516496)) (node (lf 810733704834072708) (lf 15906513101) (lf 9224480056518695862450) (lf 138554572243056)) (node (lf 55528894341157) (lf 1098999269653364884) (lf 3416479) (lf 55528894341157)) (node (lf 16040583343) (lf 6376054815) (lf 3342667) (lf 16040583343))) (node (node (lf 11342520453) (lf 55531042086981) (lf 1957999) (lf 1966192)) (node (lf 87421711769747) (lf 16040730831) (lf 140754200477940) (lf 87421711769747)) (node (lf 6912598055) (lf 1794139) (lf 3244315) (lf 6912598055)) (node (lf 97318390276241) (lf 1585320401323032608) (lf 3408225) (lf 97318390276241))) (node (node (lf 82209907429028706310520840) (lf 13893165191) (lf 62129856716849) (lf 126455112319016)) (node (lf 8117414157133615939732) (lf 16174948559) (lf 1711436585126035516) (lf 8117414157133615939732)) (node (lf 11342749833) (lf 68725987057693) (lf 3457327) (lf 11342749833)) (node (lf 1387137825643986964) (lf 6778560549) (lf 3244399) (lf 1387137825643986964))))) (node (node (node (node (lf 155655) (lf 9002857884217955877012) (lf 1062975421309026468) (lf 3539313)) (node (lf 1204243) (lf 127007486173319) (lf 141303419347153) (lf 126455917625396)) (node (lf 10551960966121102983190) (lf 16174948557) (lf 9445872513900345131196) (lf 10551960966121102983190)) (node (lf 1433773) (lf 123709890978005) (lf 3506485) (lf 1433773))) (node (node (lf 13221568645) (lf 4094124085) (lf 7584145449) (lf 3416479)) (node (lf 46732801187861) (lf 1794253) (lf 2007251) (lf 131956428636256)) (node (lf 6509830161) (lf 981902380739747986) (lf 141303889133792) (lf 6509830161)) (node (lf 1433647) (lf 9298167940976811278492) (lf 3547567) (lf 1433647))) (node (node (lf 13355786375) (lf 139100905971869) (lf 13429734148748914294828) (lf 136349106503696)) (node (lf 5838725143) (lf 15906480269) (lf 16980549861) (lf 5838725143)) (node (lf 125906229469349) (lf 52232641470487) (lf 3227913) (lf 125906229469349)) (node (lf 3288703017) (lf 123710025097375) (lf 3424597) (lf 3288703017))) (node (node (lf 95118293082253) (lf 15369674949) (lf 13503521126143398363182) (lf 98966515908636)) (node (lf 837756402579759250) (lf 16040845519) (lf 1007707) (lf 837756402579759250)) (node (lf 127004935774343) (lf 14967070875) (lf 3178789) (lf 127004935774343)) (node (lf 434227) (lf 1153045214564843680) (lf 3195235) (lf 434227)))) (node (node (node (lf 1204359) (lf 20804059158) (lf 1892455) (lf 3252619)) (node (lf 10403094675) (lf 13356277897) (lf 1085498367919390896) (lf 126458065109076)) (node (lf 8191075032088930599054) (lf 16175079633) (lf 9445872510601273245884) (lf 8191075032088930599054)) (node (lf 3288703013) (lf 121510733455517) (lf 3424567) (lf 3288703013))) (node (node (lf 13221666949) (lf 4094074909) (lf 8120999977) (lf 3383707)) (node (lf 99516339626131) (lf 6241787981) (lf 2023603) (lf 131956697071716)) (node (lf 123705863954577) (lf 1531274456545771540) (lf 3227907) (lf 123705863954577)) (node (lf 7449468967) (lf 53332690001999) (lf 3211591) (lf 7449468967))) (node (node (lf 13355901063) (lf 12819316910) (lf 139104396091597) (lf 1376296)) (node (lf 118208171532423) (lf 6376005711) (lf 16443547829) (lf 118208171532423)) (node (lf 810742502202318980) (lf 135804653068439) (lf 3178773) (lf 810742502202318980)) (node (lf 7583703081) (lf 1008928926708908190) (lf 3408215) (lf 7583703081))) (node (node (lf 87420906365063) (lf 125908377182341) (lf 131407143362735) (lf 131951865233436)) (node (lf 51129505521685) (lf 62128917192783) (lf 16980598971) (lf 51129505521685)) (node (lf 1384489) (lf 53332555817045) (lf 3522857) (lf 1384489)) (node (lf 12148170899) (lf 194620404039779) (lf 3178857) (lf 12148170899)))) (node (node (node (lf 4630585349) (lf 2031784) (lf 1108016365720846502) (lf 3449251)) (node (lf 12013723795) (lf 114362498449544) (lf 1007715) (lf 123159664394326)) (node (lf 2214846493) (lf 5839167571) (lf 25636487262) (lf 2214846493)) (node (lf 11879686309) (lf 123709890928797) (lf 3277117) (lf 11879686309))) (node (node (lf 4764803079) (lf 8389107741) (lf 1621361843396968488) (lf 3539327)) (node (lf 117108525670533) (lf 7315628109) (lf 1859795) (lf 136354877866086)) (node (lf 29140078370853) (lf 121510330671253) (lf 3318163) (lf 29140078370853)) (node (lf 16040468655) (lf 6510338079) (lf 3195211) (lf 16040468655))) (node (node (lf 9731907719) (lf 21475229728) (lf 1080994217999302828) (lf 1835104)) (node (lf 10404368998033204142098) (lf 7449862223) (lf 16577781975) (lf 10404368998033204142098)) (node (lf 3154452519) (lf 1108003719927611542) (lf 3277079) (lf 3154452519)) (node (lf 97318524493969) (lf 1585320401457348640) (lf 3178845) (lf 97318524493969))) (node (node (lf 96217938911367) (lf 1468229558850871302) (lf 1974385) (lf 136350046027806)) (node (lf 103914654638229) (lf 12396716473473078771788) (lf 1711436586065690684) (lf 103914654638229)) (node (lf 11879653543) (lf 53332555767885) (lf 3260715) (lf 11879653543)) (node (lf 33538661720085) (lf 7315693667) (lf 3178861) (lf 33538661720085)))) (node (node (node (lf 4630814725) (lf 12819325083) (lf 7584145509) (lf 3187075)) (node (lf 1220629) (lf 647245) (lf 1666398938913718322) (lf 136353804124246)) (node (lf 6509830175) (lf 14698586323) (lf 141303956250849) (lf 6509830175)) (node (lf 15906218149) (lf 139103053717709) (lf 3440961) (lf 15906218149))) (node (node (lf 4765048839) (lf 139100906021045) (lf 68727060930637) (lf 116557896908816)) (node (lf 954862087049461892) (lf 14832738501) (lf 16980582645) (lf 138555109113976)) (node (lf 55528894275589) (lf 1098995421161226388) (lf 3449251) (lf 55528894275589)) (node (lf 16040452239) (lf 123710025195735) (lf 3178833) (lf 16040452239))) (node (node (lf 11342585993) (lf 55531042021381) (lf 7584211047) (lf 2031736)) (node (lf 102815008792731) (lf 14027448463) (lf 2056315) (lf 102815008792731)) (node (lf 6912532487) (lf 6376104027) (lf 3326235) (lf 6912532487)) (node (lf 132503030833321) (lf 123710025212065) (lf 3440993) (lf 132503030833321))) (node (node (lf 7674566190327676371080) (lf 15503909063) (lf 7583965233) (lf 131952670539816)) (node (lf 8117414157133615939724) (lf 14027448465) (lf 141304224653533) (lf 8117414157133615939724)) (node (lf 11879653513) (lf 68725718556749) (lf 3211569) (lf 11879653513)) (node (lf 1387141674136010772) (lf 13134568224772871192612) (lf 3285391) (lf 1387141674136010772))))) (node (node (node (node (lf 141838207991812) (lf 20804157478) (lf 1099004218327990436) (lf 3359091)) (node (lf 1543675923) (lf 127008023044231) (lf 132507057660081) (lf 131953475846196)) (node (lf 10551960966121102983182) (lf 14027432081) (lf 9445872513900345000124) (lf 10551960966121102983182)) (node (lf 1532077) (lf 139103322218715) (lf 3522869) (lf 1532077))) (node (node (lf 11074117765) (lf 4094124061) (lf 8121016361) (lf 3441021)) (node (lf 46732801122309) (lf 1794255) (lf 2056439) (lf 136354475212896)) (node (lf 10625756950164884652048) (lf 1744981) (lf 3162371) (lf 10625756950164884652048)) (node (lf 3288719399) (lf 1826911) (lf 3178821) (lf 3288719399))) (node (node (lf 11208351879) (lf 139100905906333) (lf 139104396091621) (lf 138548129792016)) (node (lf 5838659591) (lf 8707854109071898083468) (lf 16980549845) (lf 5838659591)) (node (lf 125905424130181) (lf 1540282755446358086) (lf 3326221) (lf 125905424130181)) (node (lf 3288702993) (lf 122610245099679) (lf 3490133) (lf 3288702993))) (node (node (lf 112710479126669) (lf 14295801989) (lf 132507192058063) (lf 116558702215196)) (node (lf 1286173) (lf 16040714383) (lf 1007675) (lf 1286173)) (node (lf 127005338427527) (lf 14698569883) (lf 3309861) (lf 127005338427527)) (node (lf 3959857203) (lf 1153045214430625952) (lf 3228003) (lf 3959857203)))) (node (node (node (lf 9798992004) (lf 16711590057) (lf 6912794663) (lf 3375481)) (node (lf 12013707411) (lf 14027382921) (lf 9445818464107209818288) (lf 131955623329876)) (node (lf 8191210140627843072142) (lf 15101206673) (lf 210014909087838) (lf 8191210140627843072142)) (node (lf 4094042157) (lf 139103053766813) (lf 3506487) (lf 4094042157))) (node (node (lf 13221798021) (lf 8389107765) (lf 8121098281) (lf 3408255)) (node (lf 117108525670547) (lf 7315529805) (lf 2056419) (lf 136354743648356)) (node (lf 123705863938193) (lf 1531270608053633044) (lf 3252619) (lf 123705863938193)) (node (lf 7449468943) (lf 6510338135) (lf 3227975) (lf 7449468943))) (node (node (lf 13356032135) (lf 21475328048) (lf 139104396091565) (lf 1474612)) (node (lf 86871553228934) (lf 7449747535) (lf 16443416757) (lf 86871553228934)) (node (lf 1026915284316102788) (lf 1108007568553951430) (lf 3227925) (lf 1026915284316102788)) (node (lf 62125695639569) (lf 1843297) (lf 3424599) (lf 62125695639569))) (node (node (lf 113809185431687) (lf 1026937276964839556) (lf 131957436235982) (lf 136349911810076)) (node (lf 51131384569877) (lf 62128917192781) (lf 138555311210682) (lf 51131384569877)) (node (lf 26940786663461) (lf 53332555816989) (lf 3162411) (lf 26940786663461)) (node (lf 12550824083) (lf 15504023779) (lf 3211625) (lf 12550824083)))) (node (node (node (lf 1409392645) (lf 4094124083) (lf 1071983720075411622) (lf 3473785)) (node (lf 12013756563) (lf 13289160840) (lf 1007699) (lf 125358687682646)) (node (lf 53328528793629) (lf 6107603027) (lf 141304224751857) (lf 53328528793629)) (node (lf 15906250925) (lf 139103322218701) (lf 3350935) (lf 15906250925))) (node (node (lf 1543626759) (lf 68723570810909) (lf 1621361844068073512) (lf 1179664)) (node (lf 117110136348821) (lf 14027432133) (lf 1859763) (lf 138553901154406)) (node (lf 29139809902597) (lf 1098999269653364932) (lf 3326211) (lf 29139809902597)) (node (lf 11745419407) (lf 6376087639) (lf 3244363) (lf 11745419407))) (node (node (lf 11342520455) (lf 175925887369248) (lf 1135039063399170220) (lf 1867876)) (node (lf 10404369013426501156891) (lf 14027448519) (lf 2039929) (lf 10404369013426501156891)) (node (lf 2751782919) (lf 1108007568553853078) (lf 3293463) (lf 2751782919)) (node (lf 132503030849705) (lf 12986944728738600452128) (lf 3318163) (lf 132503030849705))) (node (node (lf 113811198828687) (lf 14430101703) (lf 62129856946225) (lf 123156577386536)) (node (lf 6936696433977169445004) (lf 12396716465226540220432) (lf 1711436586065559612) (lf 6936696433977169445004)) (node (lf 11342766217) (lf 68725987057749) (lf 3309867) (lf 11342766217)) (node (lf 1387141674136125476) (lf 6778806309) (lf 3309933) (lf 1387141674136125476)))) (node (node (node (lf 9463472261) (lf 12550824091) (lf 8121016421) (lf 3219847)) (node (lf 29139004465171) (lf 745549) (lf 2023669) (lf 138552827412566)) (node (lf 2214830097) (lf 14295916691) (lf 141304157634800) (lf 2214830097)) (node (lf 12684992653) (lf 121510330736797) (lf 3473729) (lf 12684992653))) (node (node (lf 9597689991) (lf 139100906021021) (lf 68727060930605) (lf 117657408552976)) (node (lf 1237015) (lf 15906480325) (lf 16712114405) (lf 1237015)) (node (lf 10773348923201055662084) (lf 9003002017000365523092) (lf 3514795) (lf 10773348923201055662084)) (node (lf 1450033) (lf 123710025195679) (lf 3211601) (lf 1450033))) (node (node (lf 756683911430455428) (lf 1459221259950268420) (lf 7584210991) (lf 2064508)) (node (lf 120407194837147) (lf 14966972615) (lf 1024123) (lf 120407194837147)) (node (lf 10847144907794660253702) (lf 14967087323) (lf 3359007) (lf 10847144907794660253702)) (node (lf 132503030833297) (lf 1153045214564942032) (lf 3490145) (lf 132503030833297))) (node (node (lf 7674638256168252850316) (lf 14430036103) (lf 13577312605488510795824) (lf 116560312827956)) (node (lf 8117414155484147122316) (lf 132506252353743) (lf 141304224522429) (lf 8117414155484147122316)) (node (lf 792726454291169416) (lf 68725718556701) (lf 3375413) (lf 792726454291169416)) (node (lf 12685058213) (lf 130307497435301) (lf 3342703) (lf 12685058213))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2235fc4df0a25 0x66c07b46c1862a 0x125c19546c38332 0x125c28946c589e6) (w 0x17ae31285ea8d8f 0x1422364c2c100d1 0x172a284c50d0942 0x18b42c4450d8c5a)) (q (w 0x172e1da86be8b13 0x176c365c6250c45 0x3fa367c4f30d9b 0x102a160c2c1057a) (w 0x81a202c4050946 0x15cc09f818302aa 0x14b4294852f0aca 0x1052205c0070a4e))) (q (q (w 0x1442368c4ad096e 0x23407246d388ba 0x126410440f181e2 0x18c42c786d58a26) (w 0x173c2e8853d0a7e 0x1b661df82a88daf 0x3a36dc49b0691 0x129419c46dd815e)) (q (w 0x12c419d43398682 0x1b7e26385030683 0x314370c1e50411 0x1b9618a832c8dc7) (w 0x1884373c62d0c55 0x1bae27b85130dd3 0x1bb606d80ad01ed 0x3141dd86d70691)))) (q (q (q (w 0x12ac1ab46ef862a 0xf0413b835186a2 0x1bc6133833c86af 0x18ac28a46f38172) (w 0x18b430746f58a86 0x166237bc4d90c56 0x18942cd46f58dea 0x1bee30f85b48df3)) (q (w 0x176237ec30d07bd 0xf6437fc62b0c5a 0x150c303849c8e03 0x1c0e25e84da8c0f) (w 0x144a382c4c109b5 0x1c1e2cc85430c56 0x170a384c6150b05 0x1c362ed870b8c4a))) (q (q (w 0x1c3e29e861309b1 0x1684388c5e10bbd 0x160238ac3d90e27 0x9f41aa47178df2) (w 0x1c6e26f850e8e33 0x7ea38ec6150b89 0x1c7e2e3853f0b0a 0xcda2eec70f0bb9)) (q (w 0x137c288472184c2 0x1c9613f83508e47 0x1362393c62d0b31 0x170c394c53b0c22) (w 0x1c3e387859c8e57 0xc3414c472d84aa 0x150c2cc82548e5f 0x1cc628885438c56))))) (q (q (q (q (w 0x322399c5890b31 0x1ca42c045538aa6 0x81a394c1e503f6 0x98419c41ab8356) (w 0x1cde18683e68e6b 0x155a39cc4470a11 0x131c34845358a6a 0x131c33f4557897a)) (q (w 0x175c2dc467f8992 0x1cee0c182a10aee 0x3a39ec0b1001d 0x14e42bc473f84fe) (w 0xc6c19d45798306 0x1d0e36383468e83 0x1d1612284c90a0d 0xf5e1eb86ff0d7d))) (q (q (w 0xcea3a3c45d0a29 0xaa23a4c3a1098e 0x1d361c6874b873e 0xade14b82b70531) (w 0x16123a7c6250b01 0xcba3a8c5c70bc2 0xd5238fc1e50e3e 0x10a432b475384fe)) (q (w 0x18aa3abc65b0eab 0x150c28a462b8e4e 0x1d661bb865e8e4f 0x16762ce86150c25) (w 0x1364197870b0c21 0x1394289475b862a 0x1d7e24c85128ebb 0xcba3b0c4eb06d1)))) (q (q (q (w 0x15dc0c147638936 0x1d9617084728aef 0x12223b3c4230cb5 0xaf41544769857e) (w 0xf941f382df06be 0x1db622d85148ed7 0x1dbe22781dd0925 0x9423b8c6c70691)) (q (w 0x1c2431347738e66 0x1dd630a86268e13 0x94239ec0b90e79 0x160429d87778b36) (w 0x7943bdc1f90ef3 0x1cd23bfc22d0efb 0x137c27b4781873e 0x6fc08982568f07))) (q (q (w 0x1e1e26f84f48f0b 0x18823c4c6e909e9 0x137c27b82070b12 0x1bae26f86ea8f17) (w 0x195a3b9c773040d 0x1be4311478d8806 0xf2a3c7c2510df3 0x43c08582df06ca)) (q (w 0xf2e13284068217 0x192a3c8c3af068d 0x47432541118222 0xa8437d85f88f27) (w 0x17443a146fb88ca 0x163c29e853f0c62 0x1d0e1d782070b1a 0x18c43cac6150b9d)))))) (q (q (q (q (q (w 0x126c28983470f2f 0x1d0e1d787430932 0x16323ccc11d04a9 0x81c2c6c6310c2a) (w 0x67422b46158a26 0x62a3cdc401080e 0xf4a11ec23d0486 0x1b3427b46cf8d9e)) (q (w 0x1e760f281f68d9b 0xda23cfc60d0b6d 0x10023d0c0df071e 0x114420147a388a2) (w 0x1e9e0f282068f4b 0x1ea611f82470315 0x43c086821d0499 0x87629c8536821f))) (q (q (w 0x93619582590801 0x163c29bc5e10ba1 0x174613887428a73 0x17422f0c42b0cad) (w 0x174613e865302a6 0x173c29e86310d7d 0x13ca2e7c315068e 0x13ac25d474389be)) (q (w 0xde4052832c8f57 0x1ebe26884da8f5b 0x1ec61ea871304a1 0xd1a3d9c4bf09b5) (w 0x1e3c27b47b5862a 0x1b3636683d48f1f 0x116424881970911 0x5d40b441978912)))) (q (q (q (w 0x1be427a41758366 0x1ede11782570367 0x13d229cc5390415 0x125c19647b9887e) (w 0x14fc31385c709ee 0x160e2c185850a7a 0x14b6297852d000d 0x126c29e85c50659)) (q (w 0x160c27b81f90c4e 0x14f625f84008a5f 0xcca2c2c2b309e5 0x15042b64333813a) (w 0x16462a085908adb 0x161a2e2c1630315 0x96420345418a82 0x160c0fc45878266))) (q (q (w 0x60a2e3c4990b07 0x16dc15045738ae6 0x90411d818a8b6f 0xcac24b84f68483) (w 0x170e29d85c30c46 0x7c2300c6030c01 0x1d7c1034097812e 0x1ef622984028f77)) (q (w 0x1a3dfc3750655 0x15fa293c5290a4e 0xc543c845298a1a 0x1f0e1bc83d48f83) (w 0x173a29cc5390695 0x8d412845cf875e 0x14ec31187828f8b 0x1f2612887c78b36))))) (q (q (q (q (w 0x1f2e04e836b0675 0xf523e6c26d080d 0x14fe29f85df075e 0x177e29d862309e5) (w 0x188c0fc849909ed 0x156229dc53b0b02 0x9b419c45598c3a 0x188e11a87c88b03)) (q (w 0xf6a27cc4df09f1 0x37c07d47cf8e26 0x8dc05285828fa3 0x1de63bc81f68b07) (w 0x12ea3e9c31b06a5 0x92a110c221043e 0xf0c1f0424b8436 0x160e1bf85828fab))) (q (q (w 0x1f5e11b837f0a5d 0x10623ecc0710101 0xd3a3edc4d107de 0xef41a747dd8782) (w 0xc8c1aa47df8642 0x1f8e17084708fc3 0x1f9623084630e75 0xf9a3f3c3bb0d7d)) (q (w 0x13d23f4c3970606 0x1dd430947eb8876 0x1434307461389ee 0x1e5e3cb86c08eeb) (w 0x3ea3f6c45b0825 0x111c28247ef81ba 0xeec3cb87e68fe3 0x11420c4797818a)))) (q (q (q (w 0x1fd631785108fe7 0x1a3fbc30d0921 0xef41a8421d843a 0x1fee26a84188ff3) (w 0x10b435647fd87de 0xc3c04047ff885e 0x200e14082989003 0x4022d1c5a50b45)) (q (w 0x73c32d4805804e 0xe4c19d41cf8c6e 0x11241318400900f 0x1fb613887ec9013) (w 0x1582405c3ef0825 0x1e2435f45618b4a 0x2036140872e8f13 0x97c150879f0b51))) (q (q (w 0x150e2a187e68b53 0x1e7e28184af0811 0x9e013819b029d 0x1c12014c0290d91) (w 0x87c04b414f89a6 0x66e26287a4812f 0x1ef210fc4cb0795 0x132c3e643cb898a)) (q (w 0x1e96062820c8d93 0x1f5a3cfc4c50f3d 0x14cc00347bd814a 0x14ae29580068a67) (w 0x222003c531000d 0x15bc0c140898a96 0x152e2b881828a63 0x6c20c1c5750305))))))) (q (q (q (q (q (q (w 0x164c10c41b18af6 0x15be2d982a08433 0xa822b8c5b50541 0x16ec15045758b72) (w 0x15ee2f383ec8543 0xfb22c9c5e907d9 0x182424e43ed8bca 0x1276305849c8b67)) (q (w 0x2222afc62d0abd 0x189410c40898c4a 0x16ce31285b28433 0x15220d8c6030361) (w 0x187429845498b4a 0x15be30e856e8a63 0x152a295c61f0a55 0x187c2b8454b8c3e))) (q (q (w 0xfb630f83ec8ae3 0x153a2a2c60d0a89 0x18342d7454f8c1a 0x16be30685f08b4b) (w 0x1a2bdc60d0af5 0x17f40c140078bfa 0x15462eb85508307 0x14ca2d5c5d70b55)) (q (w 0x175c2ba45338bae 0x15762cb855c8aeb 0x158a2a3c5970a8d 0x99c00745638b2e) (w 0xcec19c831f0b2f 0xa6a2dac4c70726 0x8222dcc30d04ca 0x164410445bb818a)))) (q (q (q (w 0x9222f2c6350baf 0x140c24984ed03ba 0x179e26284470a12 0x17a622a81a10a0d) (w 0xcec19c82bf0962 0x17c61c986df098e 0x167626c859d04a1 0x17f634584290d1d)) (q (w 0x180e20f84290d65 0x182611782350cc9 0x1b022f4c5e90a05 0x116c288460b8dae) (w 0xd661d383588c1b 0x1d3c385876303f1 0x14be2e3852e8c3b 0x14522e3c3ab0eb9))) (q (q (w 0x73412b447b88f6 0xf1c19087a08c3f 0x32c04d462589d6 0x2b406d81ed0646) (w 0x36e37f83d48137 0x18b61b683ab0b8e 0xf520f4c1e90411 0x13b4283468b8756)) (q (w 0x8e40c185948dbf 0x8e61b7868a8307 0x14521b7c0b70675 0x9ec1494595876a) (w 0x1bfe1ce87208d17 0xf243aec3c70551 0x1f3624c82068f43 0x20a0abc1570415))))) (q (q (q (q (w 0xf6a02cc06300b2 0x334392406385de 0x18d42b0810485df 0x1b5637386d48ac3) (w 0x1d4a392c4df0fd5 0x138c27b4753819a 0x1bce26786f28faf 0x203e06580cd001d)) (q (w 0x1452408c1a90a21 0x1f3440848138352 0x15bc2de41a7834e 0x9f41a742f785ee) (w 0x8a43eb45bd89aa 0x1f5e13e87fa8f9b 0x104a3fdc4e70a25 0xc4414a481584fa))) (q (q (w 0x2066017800e902f 0x1c6240dc22904a1 0x77c247481d8636 0x207e1d9851283bf) (w 0x191a0efc45b03bd 0x1192323c6390742 0x5b410a45ff8bfe 0x36e06d85129043)) (q (w 0x942411c5a304a1 0xc5c19547078e0e 0x2096276850a862f 0x209e40787a106a1) (w 0x166436ac5890da9 0x9f414c482984aa 0xbec18282a89057 0x20be2768504905b)))) (q (q (q (w 0x1e3a418c4df0d99 0x9423c7c37b046a 0xeac2ba41b38366 0x1b9c3dd43ab8766) (w 0x20ce31a85148f77 0xf52389c71307a9 0x137c367483586ee 0x20de13b82a88d9f)) (q (w 0x20e6102802701ed 0x20ee2cc85890411 0xa6241ec31b0de5 0xbf414c483f80aa) (w 0xadc13782969083 0x104c0dc81689087 0xc4414c48458832 0x94148484780aa))) (q (q (w 0x9bc14848498532 0x2136058833c9097 0x1c361ea870d0659 0x3a3dfc70b0f7d) (w 0xcd4102484f8646 0x214e16d847090a3 0x111412f85ab0bed 0x64e19681930036)) (q (w 0x1c2c220825b0d89 0x56c10344418d96 0x1b1611784f48b57 0x1fc040801f00d5) (w 0x1ae09187c2803f 0x1f0e1e282f907c9 0xcf242ac2df0511 0x146c28148578982)))))) (q (q (q (q (q (w 0x216e1c9833890b3 0x101242ec4470a05 0x10c3f9485f8872 0x176428683488fe7) (w 0x10a433e486187aa 0x8dc37548638cf2 0xed43a3486586f6 0xf6c2ec86e710cf)) (q (w 0x149c2d3825e90d3 0x112c0a4840284bf 0x104c2e884148b4f 0x21ae1f784028ba3) (w 0xd52436c3ef0a79 0xfbc2e8486f8636 0xc6c19b45d189a2 0x21ce132833690e3))) (q (q (w 0x144243ac30d0925 0xf9243bc4df0dee 0x1dd426c4879861a 0x1cae395832a8eeb) (w 0x21ee25f83ef0975 0x16ca43ec1e503f1 0xb419d487f89be 0x220e2608881866e)) (q (w 0x22161bf81150c45 0x15862e583b50ac1 0x1aa443c3af0dad 0x21fc3084889875e) (w 0x99c19c487f89b2 0x48c128488b816a 0x1672447c22d111b 0xc3c1f0459d8446)))) (q (q (q (w 0x21fe0f2887e9123 0xf8c1f0830d0a3d 0x225613c84129127 0xfbc40ac4d51029) (w 0x3bc0768250912f 0x3be132833c81db 0xd2a44cc0a503f1 0x13541aa47758eea)) (q (w 0x22760ce814c9137 0x142a38cc4d50e31 0x212a44fc4c70742 0x217c27d484b9092) (w 0x175e2eb85d289f7 0x101242fc3ef043d 0x131c40348a184ca 0x95423d83d89147))) (q (q (w 0x14dc2d185d90c66 0x1f041d785d30a1a 0xd4c16f835488f7 0x229e2698352914b) (w 0x22a625e851909b5 0xcf2403c4bd100d 0x74a455c33b057a 0x8bc3e441d38afa)) (q (w 0x20ee41d82508afb 0x952456c11d07a9 0x7942d948af8396 0x22ce26887b29163) (w 0x22d61a7804d06a5 0x22d245bc2bf08a9 0xaa245cc4d30636 0xd541a882d90642))))) (q (q (q (q (w 0x12c2698299056e 0x147426d42b78086 0x111c20148bb89a6 0x22fe0258354917b) (w 0x100a460c12b07c5 0x12a428288c383fe 0x231622384db094e 0x3ba463c3af0d7d)) (q (w 0x131c37f40ef8996 0xa6a464c31b0dff 0xf2417748cb85f6 0x2176262885c919b) (w 0x1ff2467c3c305dd 0xf82468c28702ca 0x117443b48d38606 0x235e132833891ab))) (q (q (w 0x236626f86f70a25 0x95a46dc31f0675 0x111c417470f8e1e 0x23760d18456905f) (w 0x101a46fc31f01dd 0xf141f048e187de 0x1d861de876091c7 0x106a3f8c4c50fe1)) (q (w 0x3f2472c4d504fa 0x8cc3dc48e780ce 0x1ef626f87bc8f73 0x1062419c5911065) (w 0x9f42698845056e 0x1c063808514856f 0x20a474c3ef056d 0x122a185c30b00ce)))) (q (q (q (w 0x1222475c49305b6 0xfbc20048ed8872 0x23c6132829091df 0x122a479c27705f6) (w 0x99443848f588d6 0x23de190835290e3 0x100247cc4b50801 0x129425a8407113a)) (q (w 0x23ee186829a913b 0x23f61f78147080d 0x142a1e6c2a50799 0xafc13748ff86d6) (w 0x213a480c2911092 0x13541a88353050e 0x1e2c1e88614909f 0x11c2481c4df0ee6))) (q (q (w 0x75c2454905836a 0x122e28487a908d2 0xa823bac3150ee9 0x2072483c2b506ba) (w 0xbc0a6481d89aa 0x62c3d48824805f 0x284053821c904b 0xe1c19087609213)) (q (w 0xbe418182a88ec3 0x21c626588709217 0xd2a390c3910e41 0x1644286820b007a) (w 0xf6063861b0c1e 0x1dc2105c2cb04e9 0x14dc36042cb875e 0x1b8c062834b8b1e)))))))) (q (q (q (q (q (q (q (w 0x1ff613e87fc921b 0x3ba2fdc5a50bf5 0x111427a490f8636 0x1b961bb86e49223) (w 0x244e2658265067d 0x24560b282810831 0x115248bc2bb0801 0x18a48cc2c50346)) (q (w 0xe6c283406386ea 0x24761d085069237 0xf9a3ecc1d50fb1 0xab41c1491f85b2) (w 0x24863a8832c8707 0x1e1643a878507cd 0x124a481c22f1205 0x12ea491c44d0612))) (q (q (w 0x88404b80df09de 0xb1616288dc8443 0x229a277c4c10e81 0x132c43948a78636) (w 0x20be262882e90e7 0x110243dc4d110f5 0x48c3c7444186fa 0x105c254841a8f1f)) (q (w 0xa5c0168842882f 0x109c21686aa8837 0x1f8604587e091bb 0x24961b683750541) (w 0xe8405b83410e89 0x4f40fd4341898e 0x1c0e28b87028e8b 0x90e22782430a11)))) (q (q (q (w 0xcaa493c73d0675 0x1b2c385837d0b0a 0x149c2a680a88b0b 0x18ec09086609253) (w 0x45c08d86388c77 0x79448141178c76 0x18e648f83e28237 0x18ee06080c71251)) (q (w 0x13da309c61309b1 0xe406449038466 0xd4248fc209040e 0x1f7a494c041008a) (w 0x143a495c4d504fa 0x9d2496c4e5076e 0xee439d45b18b62 0x168c127492f876e))) (q (q (w 0x114c28149318c52 0xab41ea49338bd2 0x134c38142ad87b2 0x1d7c08e877a8e07) (w 0x15ac0af4935876a 0xdc10e49378a66 0x3a404f8105020e 0xdc08340e98146)) (q (w 0x28448480d9020a 0x15742ea80e90706 0xab416782a10ade 0x16642af83d507b2) (w 0x1a6201bc5a10e22 0x1cea06cc69710be 0x942074c2f7038e 0x144c2738935006e))))) (q (q (q (q (w 0x145408e86bf0b8e 0x208c31a4037876a 0x123201bc11d006e 0x159a082c19d032a) (w 0x1452083c13f0a66 0xebc28a41958772 0xe8c1c782a885ef 0xe3e09c81fa8707)) (q (w 0x15760d181a10201 0x41a2afc5c5082d 0x41e0fb81f90032 0x16860c281890491) (w 0x22622eac1a908c9 0x841494823845a 0x9d244cc2670672 0x1e9a2d2c5b70b4a))) (q (q (w 0x137c369493582b2 0x16c610e85b08da7 0xbe201802f0801 0x5a249cc0c10691) (w 0x6c31d404b8096 0x474414493b8656 0x3a414c3af018a 0x1c3a046c02d011a)) (q (w 0x16443dd493d8446 0x22023ddc61b0c1e 0x24fe1c984c70636 0x15e20bcc1790805) (w 0x93a4a0c2250456 0x242448347178e2e 0x13d43c1815d08c2 0x1e9c288851303f2)))) (q (q (q (w 0x1624373874f0d96 0x79412785990b36 0x211a230c22f09be 0x14ac2a9484784fe) (w 0x13841b884f28aa7 0x22fe02788be9287 0x7e41048087020d 0x1fac0ae81e5126a)) (q (w 0x137c11787a70f72 0x1b2c31a85410b22 0x1de2369c6d30c5e 0x1c4c12b47b983ca) (w 0x179636d85e484af 0x7da36dc6bf0dae 0x24c43f547138272 0x24d6015814c9263))) (q (q (w 0x16da4a2c5310be9 0x1d024a3c3b70772 0x7341274741898e 0x252e12c875a9293) (w 0x16022c2c3150b09 0x6340fb4581816a 0x1cea4a6c24f020e 0x5bc0fb42cf859e)) (q (w 0x16442a0824f0f4e 0x1c2aa416f8b46 0x4944574007923e 0x208c24d87ac8aab) (w 0x126024810c8937 0x4362a0870b0935 0x93a24dc0a70a59 0x1dd2075c72d01d6)))))) (q (q (q (q (q (w 0xb4c38d40338066 0xa22457c3b9068e 0xa5404082e300da 0x82e105834685c7) (w 0x13861b884e10c25 0x2442221c44309e9 0x7f2271c5f509c6 0x110a2fac22b0276)) (q (w 0xc3414844438466 0xb4c27282a08c27 0x102a488c5150a26 0x4d609c81e5026a) (w 0x4e61be83710b6d 0x181a1bec4470809 0x97a205c57309d2 0x97e196832f0562))) (q (q (w 0x1002158c22b049d 0x3040f444e9895e 0x247e229814c83d3 0x242401ec1e50079) (w 0x8ac2bb494f862a 0xc3c1f24951844a 0x1924052864e92a7 0x13340a288e092ab)) (q (w 0x75c0ee818a92af 0x19406e818a92b3 0x1963d4810101f6 0x1d60b0807500a1) (w 0x20c08081d50f51 0x3a4adc30700ce 0x19244aec0ad0166 0x8ac09d81f692bf)))) (q (q (q (w 0x258e03d812692c3 0x62a4b2c2c908e1 0x6943f7c7a90fde 0x25a60d6815e92cf) (w 0x17403881d51001 0x14442ea824e9003 0x25b6408824e92d7 0x217422384c509d1)) (q (w 0x1e9c4b4851492df 0x25c63f1841492d3 0xf2a48dc5191235 0x11a420a41418282) (w 0x75c235848e8797 0x1b02247c23d0a02 0x21724b9c3af110e 0xa0420d49758a36))) (q (q (w 0x18162d1860492ef 0x25e6288845b0829 0xe244bdc3990551 0x126026804892fb) (w 0x2302026c1c304a9 0xbfc24748c18736 0x11241318404891f 0xe1c1cb82a892ff)) (q (w 0x260e09e871e9303 0xa5c14d82d70511 0x261622d841685af 0x25324c3c4770d89) (w 0x101a4c4c5a30a82 0x22b24c5c49f0952 0x1d4441148ad8762 0x18d23a8c1e50f5a))))) (q (q (q (q (w 0x251422247ad9312 0x1e0c37488c6928b 0x82e10583d2931b 0x19224c7c90110e9) (w 0x9c44c2499186fe 0x97c00e832e930b 0x97e3a7870b03f6 0xd2e1d8834b0b75)) (q (w 0x264e09281d104a9 0x15921a5c0c50695 0x4fc1b680d70ab2 0x304044822b044a) (w 0x7e40fd832d0006 0x7943a7870b04be 0x260a044c3150ea2 0x7242b940d784ba))) (q (q (w 0x175e2eb86c08ab3 0x1c5609287151325 0x82c1f5815b0815 0x14342ed820712c2) (w 0x170438585910a82 0x1c52105c1e50b92 0x10444b443eb85e6 0x143437387c10a2a)) (q (w 0x102a38ac7a70817 0x164429587a70ad2 0x1c7c2e485c1027a 0x3040638315065e) (w 0x82c196440b92e6 0x57413985388417 0x14e61d1895a84e7 0x13144ba84af1179)))) (q (q (q (w 0x1c7e49088228b83 0x137411187ad0a25 0x1d460f2885d0e72 0x8fc3d4895911e9) (w 0x20bc4ac88ea8f5b 0xaa23d6c4470f5a 0x179c27582ff0612 0x18bc3b645e792ea)) (q (w 0x1db632b825f0ba2 0x1f06099825911c1 0x1d463d683830ea1 0x4ac1b5871f0c91) (w 0xeec43c83df0c96 0x1c7e1868315074e 0x5f445e892304dd 0x1cbc424829102f6))) (q (q (w 0x82c15047ad861a 0x14b412d85ad124a 0x35c205852b043a 0x30406383af062a) (w 0x1ebc32c420b92e6 0x23ae3d485068b5b 0x9ca09ac1370269 0xb9c0874137818e)) (q (w 0x1f6a139c46d05ca 0x6e40dd81bd0216 0x175a085c27308e2 0x119c20b42738776) (w 0xfec19742e784f2 0x248e23384909243 0x9ca4adc4670911 0x25a60f28273818a))))))) (q (q (q (q (q (q (w 0x1314200891f080d 0x9a40a58406923f 0x26564b4864a9307 0x265e33b842d0d41) (w 0x218a45ec4c51179 0x10bc33647ff8ffe 0x10b432b48638cc6 0x266e217865a9333)) (q (w 0x10bc359499d8c9a 0x9a447e499f8cf6 0x268623487f691fb 0x1fc41b584af0499) (w 0x93626284470e72 0x1d6a4d1c9710831 0x1aaa4d2c72907f6 0x1ca2355c6ad0846))) (q (q (w 0x1e8a3e0c75b0f82 0xbec49147a384c6 0x269e17d84889247 0x25da4d4c36b0e55) (w 0x24443c8497780ae 0x26b617d895a9357 0x26aa227c44f0315 0x8742bf850d0dce)) (q (w 0x79418a80d703f6 0x35e1d7860b0182 0x195a44ac4671129 0x19624d5c6590842) (w 0x11ac24449af8842 0x944315875e9363 0x54c4c2462b8ee6 0x3de0d180f69367)))) (q (q (q (w 0x35a4dac53312a1 0x196206bc29d07f6 0xa7622d845d0ba2 0x17421fdc4250cb1) (w 0xaec2f449b78216 0x70c4a849b98a06 0xc1c03382c69377 0xb1e22882630746)) (q (w 0xebc23d87ed0e4d 0x2641b383248747 0x79438b81f88133 0xd9e25e891a864b) (w 0x260a23dc51d10f1 0x133c4934879899a 0x14e602e85389237 0x1eb2247c51b091d))) (q (q (w 0x14643d747ad8a36 0x109432d4927897a 0x111c46187f09307 0x26f613182a89187) (w 0x230c44a886d09d6 0x134425e8517088e 0xe9c23d48c387de 0x145c3d749bf8226)) (q (w 0x196a4e1c4bd1383 0x27164e1842b8856 0x196c08981cd0745 0xfbc2e888c30216) (w 0x31432589c50cae 0x249c32a8973017e 0x26ac085c34309a2 0x12f428b88c50422))))) (q (q (q (q (w 0x260c32c43a38422 0x1934108810b0746 0x87448887b48217 0x31c060850d0dce) (w 0x876127860b0b32 0x141c28484ed089d 0x35c20543a38f52 0x25cc06383af0416)) (q (w 0x5b428b875081af 0x103c32c420b8cae 0x17343b687a70f22 0xc5406b80890b16) (w 0xebc0f2827302da 0x35e4b980c1018e 0x1c2c12f892103f5 0x102e2e985cd0a82))) (q (q (w 0x196c2c5841d04bd 0x9c420787ad0f4e 0x175c060840b0f6a 0xc540f28137064e) (w 0x44c4a9863684bf 0x8b4192877b03a2 0x1c7c460865b0c92 0x136c254825f074e)) (q (w 0x192c28c89270cb2 0x79413984bd0caa 0x83c327810b01ae 0xeec3a340d78216) (w 0x18e43f486d884bf 0x9ce1cd812b1182 0x97e371858d04bd 0x11c2205c4af0a15)))) (q (q (q (w 0x1d414c841705ba 0x146140816500a2 0xdac12c84e90a15 0x35e06b865c80eb) (w 0x192216ec5fb08c9 0x10c14a444f8246 0xa040b387da89d3 0xbcc3e7899282cf)) (q (w 0x42c10a45cd824a 0x166c12d87be8217 0xebc18a824f043a 0x118c41985aa843b) (w 0x166c27382188ba7 0x18b4128857301aa 0x3562ad8125038e 0x14e402c826f05c5))) (q (q (w 0x18dc188812900ba 0x254410e81bf01aa 0x196c21b840d0ba6 0x5b404e83270686) (w 0x195c081895501ce 0x17cc0f2810b075e 0x29c299852d1212 0x25cc04380c70c9e)) (q (w 0x10742d640d581ae 0x35625e865701aa 0x105a0e3c41d0cb1 0x54c13885b112ca) (w 0x16443ca87a70f22 0x117c28a86350c62 0x156210cc3af034a 0x254430a821d09ce)))))) (q (q (q (q (q (w 0x14cc2b5821902be 0x25cc32c80c70a5a 0x28405381e5083a 0x35428b865b0c9e) (w 0x19540b68315075e 0x35608580d70cae 0x174c31a89511311 0x17cc32d84350e8e)) (q (w 0x31c48485330416 0x42c0b681e512e6 0x35c05380a112aa 0x3541f983af0c9e) (w 0x243432740d58caa 0x195406a864b0762 0x2554139899481ab 0x35c06a864f0a32))) (q (q (w 0x35632e810b041e 0x16243a785991299 0x24dc4a887a70b16 0x19ea06bc53303ca) (w 0x82e46e8679083e 0xc543ad80750659 0x35426c86110e16 0x19dc21386a280eb)) (q (w 0x193421386588433 0x9ce4cc864c843b 0xb8e21184270cf9 0xec633b842f0d49) (w 0x145210ac4d70429 0xebc3c887bb1366 0x10d630786e70a1a 0x111c26289a90a15)))) (q (q (q (w 0x1d6c2c381fc886f 0x186c2a080a5045a 0xbe4471453989b2 0x21ac0cc802e8ab3) (w 0xc5421a402f87de 0x107c32c419989b2 0xff22b5c0d50ab7 0x125412d832b120e)) (q (w 0x65428881f50542 0x6b4127892d0a2a 0x29c4848937034e 0x1e9c4d2803d03d2) (w 0x16442d1840d062a 0x18442f5870b0c36 0x7d626c860f0dce 0x1a8212dc4350d05))) (q (q (w 0x136412d81f5086a 0x354085816d062a 0xff6095896683eb 0x29c4aa89370736) (w 0x269401e81e9013a 0x42c0b683150f4e 0x35426c861b0b22 0x146c085830d0ede)) (q (w 0x195c32781f5081a 0x2654377867283eb 0x7d632b856b03ea 0x209401e81a501ad) (w 0xcac1b584350cd6 0x28405386110e16 0xc543ad853909b2 0x50420683f302da))))) (q (q (q (q (w 0x1314223840104b2 0x100606a810b07de 0xc54200825b09b1 0x122a200c0d503ea) (w 0x125628d84470736 0xe5c154830d12b5 0x146c24a85e7070e 0x7d4223810b0802)) (q (w 0x125605389b48803 0x9640fe813306f9 0xc5403a832f0446 0x186c2a08447098a) (w 0x35426c86110e16 0x103c0d6893680eb 0x1b5401d87a70a2a 0x5b418a83af0f22))) (q (q (w 0x143430d85910216 0x35426c860f0dce 0x56c4da8988865f 0x1a8c3d381e5007a) (w 0x1d405080a7065e 0xc5426c861b0b22 0x7d41f9810b02da 0x1e42197c0d50802)) (q (w 0x183c3dd850d081e 0x1a1434183af09b2 0x100406a8315065e 0x79401e894c865f) (w 0x136430d85410b46 0x1c2c12682230803 0x136403a86110142 0x42c0b680d5062a)))) (q (q (q (w 0xcbc28d81f507e6 0x156c32b40758c9e 0x3540cc865483eb 0x6660cc80d4849b) (w 0xcbe06a824d03e9 0x186438888890c91 0x10dc12284d90caa 0x22f41be84af04b2)) (q (w 0x35418a832f028a 0x62a197c0750216 0xdf6264823d0dbe 0x103e1be81d71341) (w 0xcb41b584378486 0xc5426c86110e16 0xcbc28d80750216 0x6fc075453981aa))) (q (q (w 0xe6c15486491246 0x168c28d8387072e 0x1dbc20784d90c36 0x1d40858539061a) (w 0x7d406a832f0a36 0x123c15440eb81aa 0xe1c1cb84af0fe2 0x3ac0a285c1117a)) (q (w 0x42c03a832f0a36 0x3ae30186aa80eb 0xcbe25784a30a0d 0xe5e06a80750ead) (w 0x2694308803d0111 0x79418a84d90696 0x1a1c21186848113 0x1a8c21186a48697))))))))) (q (q (q (q (q (q (q (q (w 0x136418a825a881f 0xaac23f425b81aa 0xdac21c82a10656 0x70c2838505032a) (w 0x35c272822308be 0x5b426b85250802 0x1b9c38584c50216 0x1a9430b86010c1e)) (q (w 0x164c45884dd007a 0x1364308839707e6 0x29c18a80d500ea 0x6643e0894f0142) (w 0xe5c262840d04b6 0x1c520cac0d509b2 0x29c2958569075e 0x186c2c880890142))) (q (q (w 0xc5426c860f007a 0x3540ca834b081e 0x22603a810b02da 0x3541cb84c50f81) (w 0x35c1fe8994832b 0xc544aa803d0736 0x136404483f302da 0x42c1f78141081a)) (q (w 0x28404e80d5072e 0xf63278195014e 0xf4044c7670cb1 0x255a01ec0d500ea) (w 0xe5c01e80d51296 0x1d432d40d78216 0x6662118658832b 0x9340444195832a)))) (q (q (q (w 0x1a203ac07501aa 0x1fbc12281011002 0x3b432586490256 0x66c0a080750dde) (w 0x186c2d1814507de 0x1844385832b06d6 0x96418a809d09b2 0x35401e80d712ae)) (q (w 0x42c1cb84c511fa 0x136a01ec0d5032a 0x146438240758a2e 0x42e215865681af) (w 0x656057831f0e91 0x87c48f802b1009 0x9361f783a104ca 0x9b4364802b0671))) (q (q (w 0x136429f861884b7 0xaae48e864884db 0xd2e12889bb04a9 0xe5e1c5839d0551) (w 0xff611382310aed 0x209406e88e708a9 0x3760ed81d50316 0x3741f789710fb5)) (q (w 0x376268817f03aa 0xc920edc3af0a25 0x10d2207c22b0392 0xebc30786e70d8e) (w 0x35c328443589b2 0x1e4206bc4d1007a 0x24dc13887450a52 0x31c0a981ad082e))))) (q (q (q (q (w 0x103437087a703d2 0xaaa247c45b03ca 0x1eba155c223045a 0x141601e8651098e) (w 0xdac1d0844f07a9 0x141628282128a53 0xb2c06380c10a65 0x163c3a785370e8a)) (q (w 0x15dc32b848f0b16 0x139c22f829d081e 0x79428986c70a2a 0x372207c16d075e) (w 0x4cc1a586490226 0x7ec2998223045a 0x37632d874503f2 0x994007831f066d))) (q (q (w 0x131c06e865711fa 0x174028852900ba 0x192c05f80c702a6 0x16ec37087a703d2) (w 0x168c2c885410e22 0x18dc20786350c66 0x79401e865107d6 0x37632d8655075e)) (q (w 0xa7628a829d0bc1 0x44c05f89b70cad 0x150412a86e1071e 0xa7431a85a30b22) (w 0x19340e688290c96 0x141428b865b01ba 0xebc32781e50686 0x35e10980d70caa)))) (q (q (q (w 0x23aa06ec4c70555 0x1c3a14ec4c70742 0x12c443942ab83a2 0x9ae13582a8871f) (w 0x103e28c88b30be1 0x1b84443858d0ee1 0x2704207445f875e 0x235c3ab440f897a)) (q (w 0xe4c32e80d7013a 0x123e01e86510caa 0x203425584b50fe5 0x27424785b50676) (w 0x19541c984c701ae 0x2aa247c03d0ca2 0x15d2282c5270a9a 0xab41ec823905da))) (q (q (w 0x24e211cc1230696 0x4a403242ed8632 0x197421a848e80cb 0x54c4c287908633) (w 0x1b9c10386c70a2a 0x10d61d785890a1a 0x1440ca8011001d 0x8e402e86490a0a)) (q (w 0x16642ec86370c96 0x2fc06380c5010e 0x79422f843507d6 0xebc327865b0422) (w 0x194418c840f0caa 0x270406b809d007a 0xf43288319098e 0x1b6036807c80a3)))))) (q (q (q (q (q (w 0x17fa03ec0c702ad 0x1c5c38940d78af2 0x99447c80ee82af 0xcda11cc4c7088e) (w 0xc66263838b063a 0x1022017c447005d 0x12bc3f843eb90a2 0x25bc275826a8813)) (q (w 0x12c419b440f90ba 0xbe0178218886b 0x5044ac88f50315 0x103c22384af09da) (w 0x123e17c83de881f 0xf7a293c08b0175 0x90c1be45298606 0x6140ec801e8487))) (q (q (w 0x14ae0e0825486fb 0x1dc229bc0b70c91 0x14e606286d70bca 0x6b416982dd04e9) (w 0x1d7c10387910822 0xb2c06386c70a2a 0x11d42c88275875e 0x186c307850d0dce)) (q (w 0x1b9c13a42cb89b2 0x265a13ac5890a1a 0x1fec09a42d38596 0x79417681f700fa) (w 0x7a09ac22300fb 0x143a00fc07f033e 0x20bc26e818b03be 0x1cc1be81350fe2)))) (q (q (q (w 0x183c37381da826b 0x67e42e84dd09b2 0x131c3cf8203067d 0x4d432341db84ca) (w 0x49433183970cc2 0xf5417581130246 0x1c4445683af07a6 0x16442a0850d0dce)) (q (w 0x136430d860f0c32 0xe841b5844709e2 0x7a09ac19f073a 0x8f403b830103b2) (w 0x19941cb86610c8e 0x44c08e8123024a 0xe841b584f104da 0xdf40c5401f873a))) (q (q (w 0xfac18080730292 0x19941cb86610c8e 0x44c08e8123024a 0x20bc25784b304da) (w 0xe7409a801f0fe2 0x13c40cf836b0742 0x7e1698447098e 0x7c26381f3005d)) (q (w 0x76c341407785a6 0x111c42e84b100ee 0x269a03bc01f05a6 0xe5c017823d08d6) (w 0xb4c22384c700ee 0x26b410c402f803e 0x7c0178739072e 0x18da00fc2d3088e))))) (q (q (q (q (w 0x1ffa017c6490242 0xbb42824077803e 0xdac21a8506826b 0x136430c871107aa) (w 0x67e1d78265098e 0x150428686e700f9 0x136430d860f0b22 0x48c33683410d0e)) (q (w 0x7c33e83af0b3a 0x10bc326407d8446 0xd04126407d80fa 0x67c089812310c6) (w 0x1dc03e82e3133e 0x7e00f83b1003e 0xdf203bc3bb0a71 0xb2c292407180e2))) (q (q (w 0x7e1e7801f09ae 0xd1c1a4803b0b49 0x1f600c85048077 0x15d4128804d07f9) (w 0x152c17881d2809b 0x99414a40e981d2 0x74e0288658833f 0x9d20c6c18d020d)) (q (w 0x74c26c860f0846 0x51442f808883b7 0x76c165801f0eae 0xc7c058833a803f) (w 0x77e211864083b7 0x2162101c01f0431 0x111c1018393071e 0xa42101c4c70416)))) (q (q (q (w 0xb8a105c29b008a 0x80e101899f0406 0x9361dd80c50da9 0x25d2136c12f1121) (w 0x195428d8393081e 0x7d4101801f0112 0x9d60bd829a8407 0x195214ac0510405)) (q (w 0x12ac48a401f803e 0x146c21b42cb896a 0xc7c165859685a7 0x5fa165c8a310b6) (w 0xbe448282dd8402 0x59402b8299082e 0x2e400782d30502 0x8541c982cb0162))) (q (q (w 0x7e101801f052a 0x5fa05cc0870a09 0x1fcc3688165836a 0x7ac00785c50316) (w 0x1de2101c4ad03da 0x7da10ac22d0246 0x15a409e854b044a 0x31c4b0815f126e)) (q (w 0x15043d381e90412 0xd3a0afc1e50b22 0x119c40542958636 0xb4e252834e8597) (w 0x1b32171c6e90d89 0x412176c37b046e 0x614151830508e6 0xcfe225814c85e3))))))) (q (q (q (q (q (q (w 0x8d4091837b0f91 0xd2621c86c48683 0x16dc09c83730a09 0x261c28843738a5a) (w 0x15fc2a086e70c52 0x137c0f281f9064a 0xdf601c8936864b 0x1054209804f02d1)) (q (w 0x86c07980e4871f 0xc21cec1090126 0x61c0d1819d01e2 0x1154145828f001e) (w 0x127c262834f116a 0x4241ce85070a12 0x21e400740318126 0x3c618688cf1372))) (q (q (w 0x13ac18688731371 0x3c412441a3870e 0x127c25485071266 0xc407080e311ee) (w 0x13ac15283210ec2 0xf7c18683e30256 0xc740d140f1870e 0xec63488557073b)) (q (w 0xec401e80f10d39 0x11fa078c38707be 0x74412a83d38c0a 0x1a6c31f869908ba) (w 0xc344dc87b309a6 0x140c21c82eb0f5e 0x13ac1c383d5897a 0x11741e9825287d7)))) (q (q (q (w 0x18f4346868f03a2 0x26e43d984ab0346 0xfac06a87af061a 0x141c28182230872) (w 0x44c27580f1097a 0xf8c09683df05d6 0x24f428340d5870e 0x19fc116870e81e3)) (q (w 0xc3434781d101e2 0xf400f86670c7a 0xe72078c38709d6 0xaac34d41a3898e) (w 0x262c0a5800e84a7 0x233c1a8828b11ee 0xe74129863e873b 0x354078830d1372))) (q (q (w 0x88c1ef812d0226 0x38c124810901c2 0x140c0d083e30256 0x38627583870a0e) (w 0x18fc071c30d04a5 0x141c11180e10ec2 0x4ac06a80f109d6 0xf7c1f1812d0226)) (q (w 0x8b407140e1870e 0xd4c334863f0d02 0x129426483690212 0x35407880e1093e) (w 0xf7c275812b025a 0x3561c383e30226 0x38634b84290d35 0xda4070803111ed))))) (q (q (q (q (w 0xa942f4849f094a 0x94a070c4eb007a 0x141c11180f30ec2 0x44c27580e1098a) (w 0xc3c098830d007a 0x3541c383e307be 0xc3c0ef864281c3 0x18fc49583df061a)) (q (w 0xe1c1ef830f01c2 0x44c1ea40e1807a 0x3cc09840e3861e 0xc41a9849f0a0e) (w 0x38c34e83210ec2 0x13ac152830d061e 0x3541c383df07c6 0x4c2018c0e1007a))) (q (q (w 0xda407980e1861e 0x141c1ef80d507c6 0xaaa06ac4eb070e 0xec4111863d0226) (w 0x26e406a84ab0f66 0x1a3c1f184eb0a0e 0xf7c186830f0346 0x155a06ac031070e)) (q (w 0x68c06a84c50bfa 0xe1c1ef8031061a 0x356217869a8063 0xd3a071c3bd0061) (w 0x2ec45140f184ee 0x3c2079c31b127e 0x212400740f18782 0x77e25a834e8347)))) (q (q (q (w 0xa62124c49f05a5 0x10ec08342539252 0x8a44974107887e 0x9e416542a58466) (w 0x1bdc0d342ab89aa 0xe1e26f893085a7 0x10121cec22d006d 0x7e409984990692)) (q (w 0x1a221a4c22f03fa 0x1eba1d8c03d003e 0x116c43b43d38a3a 0xe661cc88d287ab) (w 0x79405080a7000d 0xff6050849a87d7 0x20ea1acc0bf06b1 0x11c2207c1e5045e))) (q (q (w 0x104620c84130372 0x211221ac4cf066d 0xf0445a443789a2 0x112e1de88b4887f) (w 0x1e6a235c1190a85 0x1d8a24cc291122e 0x1c2c3a78823014a 0x1b602a806c8937)) (q (w 0x12ce27c86f90c3d 0x2272264c2791095 0x1de226ec0ef04ca 0xa0c3ee44f9845e) (w 0x116443a450389aa 0xc7c267884c8a0b 0x3e412581008a13 0x92e1de88f681f3)))))) (q (q (q (q (q (w 0x149617f851d07bd 0xd22296c4bf11c1 0x186c30885410d96 0x14e613e86128693) (w 0x101a29fc38d0675 0x150e13280ef096a 0x176a0edc4cf03b5 0x1442086c5e3021a)) (q (w 0x1b9c1b986bf05aa 0x166400c809f0072 0x13e43bd883b0702 0x7943b987c904a2) (w 0xf6a1b9c23509be 0xa9c1d243818bba 0xebc41844f98546 0xa8c16d84c88a97))) (q (q (w 0x1c9a209c4130822 0xaa223ec70108fa 0x182437544c9870a 0x1f9c2c687a48a9b) (w 0x15a6407884e8ab7 0xada2b5c0090175 0x8822bfc7af0946 0x1fb41a340998132)) (q (w 0xd8c25d42218e36 0x23e045808f06a6 0x9ac1a3c44911dd 0xd8e1da83d684d7) (w 0x1d0a14ac4d30529 0x141a1ebc32b07f2 0x2054258850b0902 0x1442224c4a5096a)))) (q (q (q (w 0x6c2d444a5892e 0x99441b82908963 0x6e420c44bb9192 0x11c426a827d07de) (w 0xa8c1e6446f88de 0x161e143889a879b 0x67e02b827b033d 0x22e4453808b001d)) (q (w 0x6b60d685768b1f 0xda22b5c00d0ad5 0xda2046c337011a 0x130419b45778942) (w 0x220c2c784ee8b27 0x137c176459d8636 0x5061f7814085db 0x5ec20c828d0a59))) (q (q (w 0xa3626883ef02ee 0x1afa036c30700d9 0x6841024419876e 0x52626681490806) (w 0x1eaa2d3c4cd0b4d 0xf432945ad8642 0xe342b545b18ca2 0x16d618e833d066e)) (q (w 0x1bea23cc4790a21 0x6a423b82d506ba 0x168c12785130a22 0xad430786e70c36) (w 0x8bc3c184df0d8a 0xa6a23bc6110d96 0x64427a45d7860a 0xaa20c8c233049e))))) (q (q (q (q (w 0x93a2ecc3850722 0x5a22eec2350f8e 0x105c1748047036e 0x5a626287a2808f) (w 0x112a0dbc3910a51 0x13042a142e98642 0x104e26884128643 0x1ada225c42f0d75)) (q (w 0xf432f45298846 0x13644a583488a87 0xb142ae80f88693 0xa601480f88bc7) (w 0x100207cc5290d75 0xc541a480a1045e 0xfcc4ce854302da 0x4ac32544018eae))) (q (q (w 0x78c2ae85bb0a53 0xdac1bf81490c92 0x1d6c1958457013a 0x255c201825904c6) (w 0x193c1f784cd028a 0x186c2c883150112 0xf426c86110e16 0x1d5c200899d0a86)) (q (w 0x81411187868113 0x1d6c308809d0d96 0x80c21c865f09b2 0x169c43c886b04b2) (w 0xf4266814512ae 0x193a0a4c3ef0112 0xc5401e865f10fe 0x5b421985ef07da)))) (q (q (q (w 0x10341f9808908ea 0x12c419641498292 0x14a44aa42038656 0xcb41a4864e865b) (w 0x100637e80888693 0xe9c1dd834907c1 0x1034044830d0076 0x183c28684df0b0a)) (q (w 0x1c2c195837106d6 0xd2618a84d90c22 0x127c4a1843911dd 0xfbc20682210076) (w 0x23ba110c315115e 0xcfe24f898b067e 0x54c2bc818f02e1 0xe3c20a8217034a))) (q (q (w 0x5c621c84810f0e 0x10140a683d50209 0x10cc2d9833f02e2 0x4400e80150802) (w 0x16a41b585ed0af6 0x80c2b782a10b6e 0x96411083a7076e 0x22418684750692)) (q (w 0x5241f7840d07e6 0x186c2b684df0b0a 0x22bc30886cb0e16 0x1364307850d0dce) (w 0x4601e865f062a 0xd1a00ac279008d 0x1e4034404784c6 0x1cb4111812701fa)))))))) (q (q (q (q (q (q (q (w 0x158c2fc85d512d6 0x15c409580df0a22 0x1e5c32586490542 0x10340448475079e) (w 0x168c30884df0b0a 0x143437388af0c36 0xd6c18a84d90c1e 0xd6c101837f06d6)) (q (w 0x183c28686e7115e 0x184426f85850e16 0x52034c31509b2 0xec1d382a908ce) (w 0x16142068089061a 0x1b9c457861109be 0xc5426c860f0a1a 0x183c37380690832))) (q (q (w 0x21e4023854309b2 0x22400884cd0b4e 0x460a483ef07e6 0x13844a18193062d) (w 0x1c2c18a829f06e2 0x5626c86110d96 0x138a034c5c30c21 0x118c2b787e5054a)) (q (w 0x136430886cb10ee 0x22bc32c86bf0322 0x168c365850d0dce 0x186c308860f0b0a) (w 0xc5426c84df002a 0x441f9808908ea 0x61423940118a86 0xfe418b407988b2)))) (q (q (q (w 0x1c2c1b88943002a 0x5626c86110d96 0x2a207ec01103e9 0x153c002800108ee) (w 0x1b0416881390b4a 0x143407e840d0eea 0x22423a80150c1e 0x197c00886570882)) (q (w 0x626c8611007a 0x119439681af12c5 0x4c00b85110baa 0x17e417a84770152) (w 0x153c2b183bb0b7e 0x4e4150803b0ae2 0xc541e784df115e 0x186c2a480fd081a))) (q (q (w 0x5430786e70a1a 0x195c220808908ea 0x184401e865f0022 0x6000808709b2) (w 0x1ec02980350065 0x21dc39681af024e 0x8cc15280611022 0x151412e83f90f0e)) (q (w 0x152400081390eb6 0x137c0b686cb0c36 0xeec15085630a8e 0x16fc17a840d0076) (w 0x195c22080150ae2 0x22bc23a86110022 0x197c286808901fa 0x136430786e7007a))))) (q (q (q (q (w 0xf5a000c3cf062a 0x2002c6cb0e16 0x197c32b800506fe 0x18440088315007a) (w 0x6008827309b2 0x26f2002c769032d 0x4629c82ab1256 0x6c31d822f0f61)) (q (w 0x21842ed870b0656 0xddc18a88350e1a 0x5610b82088027 0xaa43cd82850595) (w 0x1424161831d001e 0x5e1f78339067a 0x123200dc06700d9 0x166421c86e70c1a))) (q (q (w 0xce26f82510366 0x1a3201ac0af11b5 0xaa201dc03d003e 0x227a029c3c1077a) (w 0xb9403c40618f52 0x23c40be819710ea 0x1c8418687af0e5e 0x1b638284ab0982)) (q (w 0x8414b827d01a1 0x22c4bb80bd005a 0x1e60bd821e805b 0x1ee14882bd1095) (w 0xda2043c399106d 0x21ca044c0df0712 0x1552054c31d070a 0x246c49a40bd8b46)))) (q (q (q (w 0x9ec14c40d19226 0x3f6140883e81bf 0x21d2082c16d0421 0xaf416188fb02fa) (w 0x52625f88ba824f 0x18d20b8c37f0bb9 0x8c10f40bd817a 0xcaa0c8c4b5113a)) (q (w 0x36a0c9c377062a 0x231a06dc4df075e 0xebc46c40bd817a 0x85e09187c4835f) (w 0x135413e81df1029 0x116c476874283bf 0x976260833a8443 0xab41ec818f059d))) (q (q (w 0x165440985c70ff6 0x168c373871104a2 0x1cb430d860f0c32 0x10fc1544273823a) (w 0x7a4055428585d2 0x6409f85670aa2 0x7a61c687d08157 0x1ab200dc1290035)) (q (w 0x2d4378429f8842 0xa9626f87888543 0x1dac42a804511f5 0xddc06d42ab861a) (w 0x2261df808881b7 0x118c0ad81a70361 0x6409a415b8356 0x69e1c88734826b)))))) (q (q (q (q (q (w 0xf6a0d5c27b0521 0x432941b1859a 0x9e4309427b8ca2 0xf941af83e6855b) (w 0xb2e0c28458857b 0x3a166c3bd0df9 0xec34c42cf8042 0xb461d886948077)) (q (w 0x1b0c20181a101ed 0x8040ff810081ef 0x115c16182bf0a5a 0x1c2c1014101858a) (w 0x166c1d483ad087a 0x73430f82570966 0x21b20d0c377062a 0x99443c8201002e))) (q (q (w 0xfbc25f84d110be 0x80e26f87b6802f 0x192a071c51901c5 0x193431b81cf08d6) (w 0x95e38486c4839f 0x3a161c3ab0695 0x161a162c88b006a 0xe8427742e9819a)) (q (w 0xc5e13e841285eb 0x1c62090c12105d9 0x10e43c242ed896a 0x18a43c186c506d6) (w 0xc343a785410b36 0xf9a19fc22f09be 0x12321a3c2bd12f6 0xdc32542cb8596)))) (q (q (q (w 0xd6e3a688808693 0xdc62338283082d 0x222c25a88950e99 0x8bc2a542a18542) (w 0xa64241885286ff 0x1f6c21b81b90086 0x58c1e5404387de 0x7b405882048373)) (q (w 0x1f641e284708733 0x2aa096c12d07c2 0x16440e481c302be 0x150408382a48157) (w 0x79411780c70182 0x231c32786db0c6a 0x41e1d7816d041e 0x7dc0fc80c70269))) (q (q (w 0x16442a087950dc2 0x231c43286350c62 0x193c11781e5075e 0x1d2c01a4135841e) (w 0xd6c2b4800f078e 0x54c32482e906e2 0xdc08d878f0c96 0x4d4329831b09be)) (q (w 0x193c32884c1045e 0x270c32f4135841e 0x2d40074135826a 0x154a05ac2f5032a) (w 0x8543bd8019013e 0x113c3b9883b0072 0x192c17480b50c92 0x194c18d81e5006e))))) (q (q (q (q (w 0x116c2c6859485eb 0x2fc20b864b0412 0x161c45f828705d2 0xbd41168649016a) (w 0x134402886530636 0x14632781e50ca2 0x19443298523029d 0x83c09a8051079e)) (q (w 0x196c028865f020e 0x25e2028c20f026a 0x1e2c31081530dce 0x7da083c4df0f06) (w 0x150412780ed0156 0x251a055c1e50b46 0x13d435f857b087a 0x18a431a849d0e4a))) (q (q (w 0xc4c25a81070156 0xc9426f81e5081a 0xd1437040ab845e 0x18841f485910c0e) (w 0x1e0c083854d0c52 0x2ac19d836b072a 0xc9404e84df03ca 0x1322055c64f045e)) (q (w 0xc6c28184ef1156 0xc9404e80ab0ca6 0x146432d865f045e 0x14432a83d30e0a) (w 0x83c328864f0982 0x57a028c16d09a2 0x12742cd862f12da 0x8bc18a81e51162)))) (q (q (q (w 0x95c3ce40ab89be 0x137c05583f707ea 0x18bc35f40ab845e 0xfb409c88b10772) (w 0xfbc2f785af020e 0x137c05586570862 0x134420684d7045e 0x83c32781e502da)) (q (w 0x3b63298051062a 0x1440b6840d0155 0x1052055c6530c9e 0xa40b9828b025a) (w 0x21b4201841101ee 0x178c2ac8099051a 0xdac4b4832d0c96 0x195c25f83ef020e))) (q (q (w 0x794278832709a2 0x294324809d045e 0x11d419280510c9e 0x2ac329864f045e) (w 0xa610780ed0caa 0xa404cc5b10cbd 0xfaa014c051064e 0x1e9c0fd80a58072)) (q (w 0x7942c885410dc2 0x25cc49d86e48157 0x2634317822f0e16 0x3b61bb8315118e) (w 0x197c32980f781ce 0xa402883270b62 0x4d611a898c825b 0x197c1bb812d0c92))))))) (q (q (q (q (q (q (w 0xc9c01485b10ca6 0x1634370402980a2 0xd541d380bf0a2a 0xf4428a412d869e) (w 0x4b622d812c8273 0x58c3eb855f096a 0x9f43d4823f048e 0x3fc1b282a882bf)) (q (w 0x246401682d90576 0x142c38c834f1202 0x57c18b84af096a 0xc9c268847504fa) (w 0x192425e820f0c9e 0x1441bb865f06f2 0xb61f9802906d6 0xaa411186250691))) (q (q (w 0x58c0dc8371065e 0x145c24583a3089a 0x3fe01484bd09a2 0x166431a81390695) (w 0x54c3d385890b22 0xb2414185750fb6 0x195c2e8845b08de 0x192407f865b005a)) (q (w 0xde41ba836d0cbe 0x193c014805106ee 0x1e32016c36b041e 0x22c42f1872507d2) (w 0x1dcc2c581130d96 0x7940a981730f4e 0x196c192809d09be 0x1e9a07fc64f045e)))) (q (q (q (w 0x70c2c886e106fa 0x195c3f583870c52 0x29c19480ff0ffa 0x22ec32d83250142) (w 0xdac028816d081a 0x193c1178029124e 0x147432d40a789be 0xe9c36583e30e4a)) (q (w 0x1dcc30a858b0226 0x195c3eb81530f4e 0x137c05384a3097e 0x160c324822f06d6) (w 0x195401489270cbe 0x193c0f28051005a 0x11e4127402d841e 0xf4c2d186e70cb6))) (q (q (w 0x1e0c25186290c42 0x79426884df020e 0xb4107864f045e 0x164405286e0814f) (w 0x46c01b87830c52 0x29410340ff845e 0x21aa052c1e50412 0x10e421d8657097e)) (q (w 0x29c07f8654820f 0xa41a1822f0a5e 0xb4107864f00a2 0x13b40f7887a814f) (w 0x7ec06184948237 0x150405586e103ee 0xcaa055c1e50b22 0x2ac2e48635094a))))) (q (q (q (q (w 0x62c20a81a508b6 0x214191811b0b8a 0x21b409982591032 0xd0c26884510336) (w 0xb4028820f0c9e 0x50401488d107de 0x442061c0a70cbe 0x25c04a83a7076a)) (q (w 0x38c2d685150caa 0x116c05582a90c6a 0x6940dd81bd08da 0x46c2e2818b082a) (w 0x51c00780850646 0xd0c02884d10266 0x23441f784bd0c9e 0x1ff2042c1410052))) (q (q (w 0x504191811b0b8a 0x62c0b28414812b 0x174432a40978b8a 0x1ea4288836708b6) (w 0x18d41958649092e 0x162c2c8870b0936 0x13b44d181530f4e 0x3c01280970312)) (q (w 0x2142968259012a 0xfbc46881410186 0x193c028802909a2 0x29c32f802d041e) (w 0x9f40968416804b 0x4341ed408589a2 0x19204ac649089e 0x58c06780950706)))) (q (q (q (w 0x2c00482eb05fa 0x210c14c808506aa 0xc5c02e84b50836 0x942e6863704fa) (w 0x14419384d108ea 0x1954016820f0c9e 0xa4053865f124e 0x96381865a8017)) (q (w 0xa4053865f0016 0x13041e9810a8017 0x842014c00b0c9a 0x2c4938029002e) (w 0xe3c3f180428053 0xb645983ef09a2 0x3ec154836507c1 0x9e44be82630516))) (q (q (w 0x4044ae884510da 0x1344016818502ce 0xb623a83ef0016 0x4ac0e782b70ca5) (w 0x2c23a83ef025e 0x195401682350c92 0x1924117864f0446 0xb2021c65f046a)) (q (w 0x13d4095810703fe 0x166c12686cb0c96 0x5c44a486490b32 0x23a4108865309be) (w 0x2c32681cd0086 0x195401486510cbe 0xa41e9865a8053 0x842014c655097e)))))) (q (q (q (q (q (w 0x195400583d30986 0x10e215864c805b 0xa432b802d0016 0x5ba014c655124e) (w 0x55c222402d83ca 0x1bec2fb81810382 0xd7415a82d50aea 0x1e0c27a86bf0a22)) (q (w 0x137c01686290c6a 0x1b3a016c22f03ca 0x14dc12e4051875e 0x194c18d836b06f6) (w 0x2c0f9821080cb 0x113c11a81a0810b 0x5c32880f70c92 0xa41f980850c9e))) (q (q (w 0x194c005864d09e2 0x21618e853e802f 0x2c32680170bc1 0x88c1d782a4802f) (w 0x9c37640958052 0x3f404a800f0732 0x134426082110542 0x9e18883f30016)) (q (w 0x9c04ac0ed0ca1 0x113c3c981250c6e 0x25e32d80290246 0xddc31180ed0051) (w 0x9c32440a78052 0x1dc3c786370c96 0x193401484df017a 0x25c05386510016)))) (q (q (q (w 0x4a432540278cb6 0x25e05e80770c6e 0x137c04b878f0c91 0x19340148027012f) (w 0x9e00b86530016 0x2c32680970051 0x34c05b8838814f 0x15840f186510446)) (q (w 0x3142dd801304a2 0x19241d7864b0f26 0x16442d184df0f1e 0x1232009c8c70c6a) (w 0xaa423382e702ea 0x7a4188878101fa 0xc4424640ab816e 0x2ac120846903b2))) (q (q (w 0x192405e86370cb6 0x130c00984df0f1e 0x1034326802d0c9e 0x2c0148439014e) (w 0xa426f878f012a 0x5c32983f3004e 0x7a413582a88027 0x2dc04b80770c96)) (q (w 0x90423384bf0c9a 0x2c26f878f0c92 0x25401485d108d2 0x193c26f80290f1e) (w 0x196c0098657005a 0x10343268653002e 0x1fcc40140138016 0x2c291857e802f))))) (q (q (w 0x4c2788029079e 0xddc0328650804f 0x1de17682b680cb 0x3c1a780cb0799) (w 0x3f4424884b096a 0xc4415b827d00ee 0xf3c26885550c6e 0x9c32683f30052)) (q (w 0x256193800b0026 0x55410680bf00ed 0x144440f844301ae 0x193423a840d09be) (w 0x166437385890016 0x1942cd86cb0f9a 0xa40098343004e 0x3bc09500cb))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123703179010133),(2,77380550699847784177729733),(3,93694924085310914333556740),(5,16711999657),(8,1085494519159070935),(9,136904701558909),(10,170428396429334),(11,1108012517094457479),(13,923325345322639495),(15,139102516093015),(18,139104932782192),(19,136905305677949),(20,16711999584),(22,563011532918005801),(23,85771571437601),(24,1153060607929073883),(25,8892267489015909285920),(26,1098999269652930707),(27,53330340913183),(29,1139537163924217958),(30,16979255381),(33,16107503717),(35,1099010815733571789),(36,8191250673024489439367),(37,95668787273879),(38,96718234938697844852523037),(40,4612172460519632592976),(41,123710025162956),(44,7674638256169058181253),(48,9335178530960543432861),(49,12987016787981436035104),(50,11843931218634488127589),(52,13909408032113662918716),(53,1585320401457291293),(54,5192920855579152075275765617836201),(56,596749970605233053198351302801),(58,1139547611433173233),(59,9187518979735471038549),(60,1031448573777354889),(61,1026942225304125638),(62,3099219652963989602310),(66,1098998719897116820),(67,68010268689594547740868765),(68,9224385467181551575197),(70,5071206582755589413970745469608070),(71,609140252142318315476731732115),(76,14363033724),(77,968373436358566035),(82,11437368682000677060629),(84,125909182669013),(90,9335174015816043831430),(92,3099179117818564100100),(104,567043036772041796399700156550),(106,1080981566433968169),(107,33854018585804027250196524),(108,7896165820435117408342),(109,563003285574426656),(110,9445872513898263322677),(111,114363101937799),(112,1013424825929285788),(116,18611159557574067129853378668129517608),(117,131956832239737),(118,563003285574426652),(119,125908377288852),(120,1108009217821393103),(121,76472860093849494552281234),(124,1135039062928752761),(127,37782510945685911785349141),(130,1474601),(135,8191138083033805144206),(139,711654512695975969),(144,4612122919271846354961),(147,9445818456959377580201),(154,563003285909987357),(155,463918595878305799),(164,1121528813736173783),(167,140754200223957),(173,15681453008141989330991),(179,1121523316177625223),(180,139103590695117),(184,68725181382685),(186,11879637126),(188,9003074083391570059433),(193,37478951172067865758367772),(198,51177306227248451100089599115793678342),(200,69218862436280206116585609),(201,12544348973408069525572),(202,139102516387987),(203,77380550699847784177729740),(204,15436030065),(207,8449568166842706763911),(209,114362498039942),(211,123709353992340),(213,114363102429319),(214,1819515276245696551),(215,68727597703255),(216,12986944729288356257824),(217,563017030878855200),(219,1153045214564884685),(227,15435964517),(233,139100301344855),(237,120960574726291),(239,130857387671767),(250,15436906617),(257,563009330606374944),(261,13960249479),(266,436878304268812317),(267,175930249846813),(268,1035951070872805472),(270,15436415097),(271,125909249728676),(272,114857398681837378682609756),(284,1139543212245557396),(286,139100905971886),(289,9445872508950931742894),(292,134705074331846),(293,1108009218089869462),(297,999917328736501895),(301,1031448574247477381),(303,508963388580601887),(310,1013431976714281105),(313,1697923586482487327),(314,114362364010661),(317,123709421158521),(322,9076811512392852275335),(330,1121518367436087494),(334,9445872513898264248477),(335,1080989262411522089),(341,633898146381262188588589179040),(342,1085494518890488004),(344,175925417607213),(350,1153045214363517088),(352,7564052382712138514580),(353,96718234970232388093124640),(354,1098999269652930694),(355,1139536613564719249),(357,623994626362140554120622637231),(358,9445818456959310586071),(359,81923415285894),(360,1139533865389334624),(361,170432422879279),(363,1035945575193837702),(366,6678514081137148731528),(369,1724947384947802165),(371,132506654990502),(375,122060220391559),(376,1085493967792218277),(379,210014103674967),(389,72845344589573134576918664),(396,139102919499972),(400,1121522215592165524),(406,8301845569618615451669),(409,1531305793096949828),(412,120960574849172),(415,11401240891563361411125),(416,8389402653),(419,9445746390018483814557),(424,122060220711062),(427,123709488226454),(428,9076766473646993301527),(433,4612122918174146691103),(439,9003002017000365400221),(440,1085494518219399334),(441,68723033767965),(447,4612122918174616625184),(448,544988887400448032),(449,139103053660317),(459,139103053717710),(462,53329870970909),(509,15435964457),(510,1787975784867209222),(514,129757741613220),(516,9445872508951536099516),(517,9335151509363719110844),(519,68723033767958),(538,990909030104334517),(548,76473450461721297935818940),(549,1135039055815188521),(551,10469777441),(559,53332152852502),(560,563006583974830128),(567,1080995317578129614),(573,1121528813467713696),(574,508967237542723616),(583,1153045214564942031),(588,76171329727819428086202564),(605,9335083945472898539728),(622,8449568151446926557316),(628,936857587298918535),(631,1121517267924459668),(636,1135030266232430748),(637,114856402354971225879183420),(641,1040455223410835663),(642,633901471333108010338152218796),(644,117111143178387),(658,9187564039927511089359),(659,810733704968315012),(661,175925014896672),(662,1121523316177797284),(663,4612100396326377136148),(664,213858904293420),(665,222652312633348),(666,3318039),(668,1085494518890553540),(669,15385147558008749203476),(670,1121526064957112516),(672,3547445),(673,8322211925),(682,175928370339857),(683,139104663568468),(685,68725315518495),(692,1040453574142976132),(693,98966516703367),(697,217707194990636),(699,9039904516195934159002),(702,68725651185696),(704,1031445275242373253),(708,3383607),(711,9187478466036428349572),(712,3547447),(713,1121517267790217412),(715,117111210000518),(718,1121518367771648213),(720,103915929854108),(721,3547457),(724,3689754181594427990020),(725,170431214927919),(726,76473634987712128990503090),(728,16980295892),(730,9002997513399798497415),(732,1085493419378909320),(734,127008492937426),(736,9335137994716412084388),(739,25636380763),(741,210015110307871),(743,563003285574426694),(744,1121527164602982497),(745,56631157473327),(747,132504910069896),(748,123709890928846),(751,1878069772278399068),(756,633901773896676373164203933900),(762,1387164214124453908),(768,3481969),(782,15384967400829514850324),(786,1139531116677685405),(789,51681073348640),(837,936862535100989575),(863,25636610142),(869,3416445),(873,68727060881461),(878,959353042293014660),(880,20804182038),(883,3383679),(888,1098995421160833157),(889,117112082702469),(890,21542846558),(895,139102516822221),(897,139104932995287),(898,140754200477909),(899,67076518019104),(901,3416405),(904,3514721),(908,127008023134358),(910,3449173),(912,1099002018432434381),(913,25636610158),(915,60479448154144),(916,66524010545172),(917,544986138151632964),(918,8120565792),(919,132506252263560),(920,67077591662624),(921,2629943),(923,1153054010859290784),(925,3320765255823988736044),(926,117110136283270),(927,118210855846020),(928,1139531666433941652),(929,208915598770268),(931,210014305050718),(934,121510330744989),(935,3416373),(937,1108003719927292039),(938,15301812337),(940,138544975421525),(942,1004420928229703839),(946,131407076188334),(955,27917778976),(957,270245118056071188),(958,32988905865236),(959,29139205857300),(960,117111746961556),(961,208915598639164),(965,563000534983131174),(967,68727664812061),(969,10603995169),(972,175928370397215),(974,169328817643556),(976,122609976574111),(979,20804182054),(982,626471413245747492231690371241),(988,32988905898016),(990,68725181423645),(993,1153045213557817503),(996,68725651243040),(997,1098995421160382485),(998,208915598639163),(1001,1108007568553975958),(1002,8302025743298779676831),(1007,1108009218089869510),(1008,1108003719121903763),(1010,4095641104608263618604),(1017,1108012517093875847),(1018,27918286958),(1019,1153054011731746992),(1020,1013430327111630998),(1021,25636356155),(1027,9335174021313602404500),(1028,1099010815599329485),(1030,1085494518889906311),(1035,1085476375001964680),(1037,175930249535520),(1038,127008023158934),(1039,210014908981327),(1040,2031657),(1043,968386083359547524),(1045,127008023117960),(1046,16175022289),(1051,119861197504711),(1053,32988704538646),(1054,118211795656837),(1056,113812742217864),(1058,9076838540037124849798),(1059,132505580740743),(1060,13960265861),(1061,1026937277233332422),(1066,1035950524204638342),(1067,1121513419298078868),(1068,76473782561672966145056988),(1070,9445872513900143747292),(1071,127008962683044),(1075,1720437186975506463),(1076,34155954870292205111869471),(1078,1121526065091354820),(1079,1108003720128938134),(1080,125908847091925),(1081,125908847075538),(1082,1153054011597529264),(1083,8389599342),(1084,125909249466501),(1086,169328817643540),(1088,1098999269653364869),(1089,1121517267790217349),(1090,68725181243421),(1093,120960574529669),(1094,175928370495517),(1095,175928370438173),(1097,9298276029567159992480),(1098,1108018014988288207),(1099,130857387729111),(1100,990909029970133125),(1102,8449559153044570308740),(1104,129757741752484),(1106,1108003719927685270),(1108,139104933036257),(1109,1098995421161300116),(1113,140754200355045),(1114,1108007568553951367),(1115,1080994217999245484),(1117,1121530463808921815),(1118,1139543212245663908),(1119,1108003719927357575),(1124,139102651064525),(1125,132505044287624),(1126,118211392823431),(1127,123709487833223),(1130,68727597834343),(1135,125908376780947),(1138,130857387614374),(1140,1121523316177952936),(1145,1085493418707820751),(1147,1108007568822427798),(1149,132506252247176),(1151,9335178535360133562461),(1153,1711436586065559597),(1157,15101280465),(1159,125908511531156),(1165,990909030104211590),(1170,1837521980522930254),(1172,122060220211335),(1173,127008694296791),(1184,224854221955118),(1186,33853944789819433645621292),(1192,222105442885678),(1194,98966516178965),(1198,99516339626118),(1199,99515802632220),(1204,47834460495903),(1215,132506520756388),(1216,139103322218702),(1221,135805055565988),(1223,633898146307475206246034358448),(1224,85770296336469),(1225,175929444540433),(1228,15301812265),(1229,16107118633),(1233,9076879075184429351078),(1237,15436906537),(1239,15435866153),(1240,9445818463005819134127),(1247,1121528813466673185),(1249,139104932995303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2680505,get4 s2680505 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2680505 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x22fc0ba82cb0095 0x119c1b88301114a 0x2dc45580850552 0x1e3c2aa86490c6e) (w 0x194418d84df00ca 0x1344261864d00ee 0x4c01484f10016 0x1932025c3f3004e)) (q (w 0x193c23a840d005a 0x9e00580270096 0x4c00588e90cad 0xfbc0b44013804e) (w 0x16c2013c0130cbe 0x4c32f800b11d2 0xc74068402d84ca 0x11c447481670b62))) (q (q (w 0x17440058517054e 0x22cc27e852d0052 0x197c016886d08a6 0x13a4422404b8026) (w 0x11b417082db1346 0x9c016804b0552 0xfbc2e888b30a2e 0xa426886570cbe)) (q (w 0x197a013c0130016 0x270c02140138026 0x2e00580270026 0xa5a009c90b1091) (w 0x1dea013c2810fe6 0x7cc0824029844a 0x10e107864e805b 0x2c025c6d30cb1)))) (q (q (q (w 0x1de32f864f00cb 0x1da04ac41d0cad 0x12c0214077841e 0x1dc32d40978016) (w 0x21cc37f85e8814f 0x194405ec3930157 0x12ac2698653007a 0x12f428c84db094e)) (q (w 0xf1423940a7814e 0x1740be81310fee 0x15ac2d088550e5e 0xcec283873701ea) (w 0x113413740c38726 0x15c42c885d11f6 0xaac14483dd0012 0x12ac06187ad05be))) (q (q (w 0x1c0c26d84a70952 0x1474107800b097a 0x5fc0df82028187 0x30c32f843907fe) (w 0x13c47d820f0c9e 0x31605380570e5e 0x9bc06281790925 0x147426d84a9061a)) (q (w 0x29c02b88fb0012 0x124c0da8764818b 0x31413182bf000a 0x2c02b88fb0e5e) (w 0x29c061830d0a3a 0x137c171850e818b 0x197c107864f074e 0x116c21c80a70186))))) (q (q (q (q (w 0x1cbc0be87f710ea 0x22ec00580c510aa 0x1fda062c0a70a3a 0xb7c172872f02fa) (w 0xaf409382a881a3 0xc34062811307ce 0x316053851d01a2 0x49c03d88370555)) (q (w 0x34e18683e7057a 0x38e0da81850a09 0xc3442581970eca 0x8bc26f81b281eb) (w 0x83c32780c30cbe 0x31425f80d30226 0x10e400580a70a3a 0x14743b281b510ea))) (q (q (w 0x23ea069c0a70016 0xc34248800502fa 0x6d4069898e800b 0x31425f800508e6) (w 0xc3428e800b01a2 0x11ca062c0a70186 0x15c2dc800501c6 0x12ac42a82df0e42)) (q (w 0x1304382814f00da 0x147400580c3018a 0x123c1544005814e 0x14641c98031036e) (w 0xc600280970cbe 0x146426d84d30b61 0xc403b806d897a 0x1b42be865e8063)))) (q (q (q (w 0x197c1b9864880db 0xdac0368393072a 0x83c08983df0c9e 0x196c28e847b061a) (w 0x37a002c0050062 0x25fa018c2a91216 0x1b6182826304ea 0xcea03bc3a11115)) (q (w 0x13ac1c584c7011a 0x1260248288812f 0x29e269831b01e1 0x9ca061c0cb06a1) (w 0x2dc32740c5876a 0x32e1e08524816f 0x14ba068c37b06fd 0x166c10b40d3845e))) (q (q (w 0x193a06fc37b0a76 0x7cc0f840e383da 0x3ee102864e81ef 0x193a05dc1f30175) (w 0x2b432740b38166 0x2c6058864e815b 0x193a07ec2010c9d 0x133c32741018986)) (q (w 0x41e266864e820b 0x193a085c1430c9d 0x8ec327410d83d6 0x46e0a2864e8223) (w 0x84a093c14b0c9d 0x7cc0a6412d83e6 0x5060f981508273 0x193a0a1c2450c9d)))))) (q (q (q (q (q (w 0x26c3274145847a 0x51e379864e8137 0x193a0a5c1f31139 0x246c327414d907a) (w 0x55639e864e82a3 0x193a0abc1f312a9 0x21e4327415f92be 0x59e0f981d282cb)) (q (w 0x149a0b6c2430c9d 0x7cc079416f83e6 0x5ce0ed864e81e7 0x193a0bac4350c9d) (w 0x7cc19641798a12 0x6060f985b482fb 0x15aa0cdc95d0c9d 0x7cc0c841a183e6))) (q (q (w 0x6960f984dc8323 0x193a0d9c36f0c9d 0x44c3be41b585ba 0x43408880fa836f) (w 0x4464388656821b 0x6e644c87df1215 0xc341f08113081d 0x2fc35b80eb077a)) (q (w 0xa1447b8151012e 0x167435a88710636 0x3aa0a8c92b077a 0x234494827f0e5e) (w 0x54424f84a70676 0x24ac1de859d0d6a 0x3a0a8c8710636 0x127c19d808b04a6)))) (q (q (q (w 0xf0407882771132 0x6ee18d835705f2 0x7d20dec22f10f9 0x54415441c190e2) (w 0x70435a41518376 0xc6c0a882610b26 0xa4c020800e8377 0x207413e81b90116)) (q (w 0x69c390849f0376 0xc6c0a8830304c2 0x54420f811082a3 0x98418d85930cba) (w 0x22042bb82a88223 0x3c43e9816f0212 0xaa2084c1110636 0x22040b78357011a))) (q (q (w 0x44418d849f094e 0x92c41b8354811b 0xaa20d3c285019e 0x6e613f83570ff2) (w 0xc341f088470261 0xf7c07083e28263 0x86c45b850b0a3e 0xc2070c0e5030e)) (q (w 0x10409880e106d2 0xcdc00781b9069a 0x127c25384d31102 0x444438831b034e) (w 0xef404688f68063 0x5cc04583570552 0x3a006c111001a 0x233c18d849f1102))))) (q (q (q (q (w 0x3a046c00d0062 0x224a070c8cf029a 0x2ec07981091106 0xc41e1808d01c2) (w 0x1972006c31b001a 0x544269840d03ea 0xa14007403190e2 0x3444580af0062)) (q (w 0xce2006c1110636 0xcec24f82850b2e 0xc6088831b001a 0xef447b809306d1) (w 0x128407880310552 0x444006833b093e 0x29c32e400d8636 0x341c883850552))) (q (q (w 0x243c18d850303ea 0xe1415483570116 0x1ad2018c00d0722 0x99424c408b81d6) (w 0x92435c841d0d5e 0xa4c49482ce811b 0xc6c13280ef015f 0x2be19a80ae81c3)) (q (w 0x22c07080eb0119 0x140c07884a901c2 0x242c41b80a70782 0xe141c9831b0552) (w 0x22e018800d0722 0xc406780410531 0x9dc1ab808b061a 0x2bc378800e811b)))) (q (q (q (w 0x233c13b82490636 0xc34018800d011a 0xe4415483c10116 0x22ea006c00d070a) (w 0x38c0d340318202 0x225a045c4ad0972 0x540c1408d88de 0x168c2c882510dc2)) (q (w 0x794116883a802b 0xac0ce8138814f 0x12ac4c5853d10ae 0x46c20240af8952) (w 0x386416829a819f 0x34e1bb80ff01a5 0x1362072c11d10d1 0xae41d240c5818a))) (q (q (w 0x3ce17e868a81d7 0xe040898049022d 0xebc09040498432 0x1c1435e866f0c8a) (w 0x228207fc311090a 0x194c32a80ff02f6 0xbc1c040ff861a 0x1e425480ff0caa)) (q (w 0x8402f816f06a2 0xc741af838b01de 0xc3418882fb0552 0xa5c14882eb0572) (w 0x1ca2017c36b04ca 0xe9418e80ef013a 0xa2442f80470266 0x132c1a1801f09f2))))))) (q (q (q (q (q (q (w 0x1ca2023c3cf005e 0x1d0c21c84050266 0x136430886cb06d6 0xe5c338890f013a) (w 0x37a02fc26511e6 0xaa203cc237013a 0x23cc13288c90632 0x17c03c865f01bf)) (q (w 0x11e0238653121e 0x195202fc39305a1 0x6440774079808e 0x3fe132805b0042) (w 0x17431b811f04a1 0x8dc29d859b043a 0x197c324809d055a 0x3fc00788df0552))) (q (q (w 0x1e42dc80a90722 0x11c1b5826500be 0x17c006865480bf 0x53c32e4047808e) (w 0xac14d8405090a 0x8648782650042 0x243c010858f0cb9 0xbc403681388043)) (q (w 0x25fc14d802312fe 0x841af83a501d6 0x994006827d01be 0x1972010c047005e) (w 0x2bc3824023808e 0x1613280050a3a 0x13e422385170911 0xa2414782e1000a)))) (q (q (q (w 0x84011800b05ae 0xe92002c265005e 0x12d402b88090b72 0x6040778239034a) (w 0x132c00280090342 0x96c05d400584ca 0xcdc19c84b5063e 0x1613284cb000a)) (q (w 0x202402b88cb0551 0x12d418e814b001e 0x132c19b8581006a 0x67a004c00504ca) (w 0xaa40a5800f05f6 0x6aa010c265063e 0x3ba011c2a905f6 0xe3401180210dba))) (q (q (w 0x9940028009073e 0x8407f80e08043 0x9940028009071a 0x8c0b2800e800b) (w 0x1e040778085096a 0x140bc84cb016e 0x5e4007400984ca 0x82a010c265000a)) (q (w 0x51a011c023060a 0x82015c165096a 0x1401582650046 0x8e07e84048043) (w 0xc74132800501de 0xbac024402f8042 0x1af402886a6808f 0xbc21c80470ca6))))) (q (q (q (q (w 0xc6405482a70012 0xc44175836106d6 0x12a445a83ef0416 0xd7c0bc802b001e) (w 0xc74132800502ea 0x121401140098042 0x121c0da402389b6 0x1140278009019e)) (q (w 0x3c10584a90046 0xc7407781790056 0x132c13280050042 0xfbc10e865c8013) (w 0x3bc10584a90046 0xa5c02b84cb063a 0xac010800f0012 0x26132800502f2))) (q (q (w 0x3bc00480fd043d 0x160028021063a 0x512004c6cb09f5 0x3ca010c4ff1362) (w 0x2c4007402380aa 0x3ea015c90f029a 0x3b42a1402f824e 0x11e19980fa808b)) (q (w 0x1942024c4d31151 0x1f2c27b404f82ae 0x125c2ef861080a3 0x193202fc72b09b2) (w 0x1a426c40438086 0x1b608d864c80d3 0x21f203cc1930a85 0x1463a786cb00a2)))) (q (q (q (w 0x20da042c46911c9 0x9fc18d88c9012e 0x14ac4a08250812f 0x6600c80b88153) (w 0x2be32481150c95 0x195205bc7930ca9 0x49432a40b9889e 0x173c2a140cf8c6e)) (q (w 0x3ae08281b281bf 0x23a070c26901c1 0x36c2a1408f8122 0x2f626380bc8123) (w 0x1932010c5010041 0x78432640db83ba 0x3be0eb864c81db 0x1932079c1d50c99))) (q (q (w 0x15c326405d80ba 0x3f6085864c80af 0x193207fc1610c99 0x16c326410182c6) (w 0x4160bb864c80b7 0x205a084c17f0c99 0x4d4022410b80ba 0x446186882a808b)) (q (w 0x36e06d80ef0315 0x3242b28003027d 0x89411585350a62 0x5740fc81fb12a2) (w 0x79410380a50412 0x7ea001c5410b22 0x4242b9813307fa 0x724112815302ba)))))) (q (q (q (q (q (w 0x9442d587a7037e 0x168c2c885410f32 0x1fa064c1e5023a 0x194201fc083007e) (w 0x68a03fc65f003e 0xfbc23782db002e 0x5e13e84d5112e 0x10613f804110dd)) (q (w 0x10a041c2630bad 0x102445e4117884a 0x77a010c06d0042 0x3ea08dc3c108ce) (w 0x66c00781e301fa 0x26c05f80cd0412 0x19c03782a8819b 0xaa201fc03f0102))) (q (q (w 0xe24043406780e6 0x174136812f0532 0x12dc023406f861e 0x41c202840304b2) (w 0x1a6a043c439008f 0x96400440fd8846 0x2626c80690c22 0x17a034c223010d)) (q (w 0x100c203843904b2 0x17e1f7806d020e 0xde403581b10099 0x1b4084404d80c6) (w 0xc2c033808080c7 0xc0415440678252 0x19e076830b00ce 0xecc1e880a91249)))) (q (q (q (w 0xa60f380288103 0x19a00ec01d0b51 0x1ccc05240678252 0x7201bc03704a2) (w 0x1d3c30e81fd0bea 0x249439d89410eee 0x76014837506da 0x249400e8941006d)) (q (w 0xa601b877c803b 0xde228840b02d1 0x742cc85890b55 0xdd423e83b30586) (w 0x18da00ec45d03ca 0xd0c00e408780ba 0x1c0c32d800b0cb2 0xc31a401d8cba))) (q (q (w 0x196420e85d30e8e 0x4741e8865b03ca 0x19740058703003a 0x6a406b40038686) (w 0xc2ab8074803b 0xaa203ac65d09a6 0x182054c8371082 0x3dc0c3818908aa)) (q (w 0xb6415484eb0b5a 0x21c413f83f10532 0x2d401a80411192 0x134c03a86510b3a) (w 0xc2ab865d0016 0x25c413400386d6 0x19d446488810f42 0x1a4418d866f073a))))) (q (q (q (q (w 0xdac33783790aae 0xde432440358006 0x23a020c0030ca2 0x232443882a907e2) (w 0xc6c0b780bb114a 0x10418d84ef1106 0xd400584d3097a 0x18ba001c36b0006)) (q (w 0x13041d3851300a2 0x137c117831b0b3a 0x19741b583770ca2 0xe001865f006b) (w 0x1974020c00b0cb1 0x1d6212868e80c3 0xdac2128871053d 0x1d6030800300ea))) (q (q (w 0x14543f281c50561 0x166431a80810ff6 0x5643d385890b22 0x1d4040c37506da) (w 0x18203ac0610006 0x1ac2047c0030842 0x1d43818693000a 0x20404780350cba)) (q (w 0x1952001c00300c2 0xd600184d31152 0x1952030c51d0599 0x1b4c32f40038006) (w 0x8bc26f870680eb 0xf7c1f383a70226 0x147403082a90612 0x1b4c32d40618196)))) (q (q (q (w 0xc005865900c2 0xe1b580350cbe 0x197201ac30d0fa9 0x1d6432840038006) (w 0x2064c8865080c3 0x79404f80a3000d 0x5742c88541037a 0x1e0c3c581150c52)) (q (w 0x1e0f2822d06e6 0xa52047c8cd001d 0xe5c25d883705b2 0x1bfc13288710632) (w 0x10409640978636 0x107404b86568147 0x2d60968651012f 0x13c324844f0efd))) (q (q (w 0x17416380a8809f 0x11fc159873a8153 0x18040ad80a50662 0xecc2c486e70e16) (w 0x166c2cf849709ca 0x89439887270b32 0x74417989930456 0x2a406786370052)) (q (w 0x40c05a804f0c4a 0x11740f280030686 0x322014c12d012e 0x39431a82f3010e) (w 0x13e328864b10ce 0x25c02780290129 0x1954051812d0006 0x13e03a86588053)))))))) (q (q (q (q (q (q (q (w 0xa609680290016 0x2c01488a9009d 0xb432d812d09a6 0x13e00583fa8053) (w 0x1b843ce815d0031 0x79400381bd0f16 0x2c32c8343064e 0x13dc31485410b22)) (q (w 0x1c0c32f84df045e 0x1c0698650800f 0x1e381865f0686 0x19543e489bf0d7d) (w 0x13dc31086e7000e 0xc32f84df045e 0xe09680290e06 0x1b9c29981ad0a29))) (q (q (w 0x4ec04f803909ce 0x29c3838599027a 0x223c10a877f0c56 0x1e0f28123045a) (w 0x2aa00cc0030ca5 0x12f438284a70956 0x117437a888e8053 0x641d7865f02ce)) (q (w 0x27419086ac8073 0x1ee43bf80070266 0xebc01c868f045a 0x48c32e80190a86) (w 0x1924091801901a2 0x2f42d840198caa 0xc45484a70956 0x6432f865d0a32)))) (q (q (q (w 0x64032865c8033 0x8c15440198cb6 0xbf415440238632 0x8c13280948073) (w 0x168c4c986370036 0x97c32582f70c6a 0x13041d082c508ba 0x197400c86530082)) (q (w 0x6e32f80030caa 0x196c00d80030131 0x14641cd80288037 0x6c32f85b10cbe) (w 0x6600c865d0006 0x6e02d8057001d 0x1974005804b0031 0x50408440198cb6))) (q (q (w 0x3c0c280ef01fe 0x1dc0ca829d0036 0x1f43ce4023800a 0x194a014c1e503f2) (w 0x195a025c003075e 0x8c324405b800a 0x145c26d8007094e 0x197c32e84c10032)) (q (w 0xa2011c01900b6 0x30406386350a82 0x16c003845f0d7e 0x8bc00186530032) (w 0xb4328804b0046 0x1cdc04e81b6800f 0x14741c980dd100e 0x1fd2011c0190cba))))) (q (q (q (q (w 0x8bc26f845b00a2 0x1c84011865f032e 0x1418684a70956 0x1954260851d0e0a) (w 0x1944003865d0032 0x1c7412c8078800f 0x9c406786270216 0xddc06f80910f06)) (q (w 0x150c00c822f0caa 0x8e0018653000e 0x118405081370319 0xcfc0de879d03ca) (w 0x196418a80230a3a 0x197400c822f0016 0xc32980070a86 0x5f41a34029805a))) (q (q (w 0x1ef40de864912d2 0xc3407a833f0546 0xc9c00580230a3a 0x194c0038543007a) (w 0xfcc32e80190006 0x196401484210052 0x1ada001c65d0016 0x135c09640078076)) (q (w 0xc1c01c40038006 0x3c02a803e8033 0x4c2b4402380b2 0xa600280d48027) (w 0x14a00cc0190045 0x8e02e806f0106 0xf2446680c3001d 0xe2c1cb8267106e)))) (q (q (q (w 0x131c18d8741067a 0x24ac13e8012805b 0xdc15440138786 0x165a01bc4c50706) (w 0xe600d88fb101a 0x3c201dc54300fd 0x135404680170646 0x112444a8382807b)) (q (w 0x2324016403f896a 0x2c400b80f8805b 0xc34f8005121e 0x108c42f8006802f) (w 0x5c1a180050d76 0x112a003c00300da 0xa5a003c007000a 0x994015827f00ae))) (q (q (w 0x7c07e40178006 0x1b41f9800501b2 0xc003801f002e 0x13541f78026802f) (w 0x109c35982650056 0x5c0028003085e 0x9c0148016804f 0x10a003c007003e)) (q (w 0x1c32e40178006 0xc03685c0800f 0x14027865a803f 0x1e0038027802e) (w 0x196c46a885f0cb1 0x1b4003865d000a 0x144cd40078006 0x2512002c0070cba)))))) (q (q (q (q (q (w 0x23c3a64007855e 0xc18d80eb0136 0x1601380048053 0xc08388ff008d) (w 0x50c2278250804f 0x22f425780270446 0x1d0a013c003088e 0x197c030800900d2)) (q (w 0x168c38586cb004e 0x194426c861b0c22 0xc03680050cba 0x1cc079810e8013) (w 0x33401b80190792 0x50c312809b0252 0x192200cc003020e 0x62013c44f009a))) (q (q (w 0x196200cc61b0b22 0x197c030805f11aa 0x171c31b80270032 0x168c37387111326) (w 0x192c30d860f0c32 0x194432d80c509b2 0x2400180050cba 0x88443b40098ca6)) (q (w 0xf3c32f852106ee 0x2641080088033 0x24013c1af0075 0x150c1bb80448057) (w 0x140158691006f 0xbc00740098012 0x150c01286528057 0x2432f80050ca2)))) (q (q (q (w 0xbe0028650804b 0xee00180430011 0x1b2c295800709e5 0xd8c31a862f0b46) (w 0xddc32587930b96 0x1e119822909be 0xbbc021c8cd0eb9 0x41c4048165001e)) (q (w 0x57c01540458006 0x11425b84b50ea6 0xfcc11180070136 0x1e0018649020e) (w 0x2fc1d384b506a5 0x26c10686bf008a 0x188405b85910dce 0x1c27b87c90c52))) (q (q (w 0x134c26f83410c92 0x5640178377079e 0x1e001800b0cb2 0xec00380370ca5) (w 0x196c0128009005e 0x2c08b8658800f 0x1e00480070006 0x7c4c082ff0041)) (q (w 0xc00386550a36 0x7e00180fa8013 0x38a010c0030161 0xc08340258006) (w 0xde00181428057 0x60a01dc0030135 0xc0a640478006 0x136001815e8097))))) (q (q (q (q (w 0x5ca027c00302d9 0xc0aa40518006 0x15600180ac80a7 0x22a02cc0030165) (w 0xc086405b8006 0xc6001803080bf 0x18a032c00300d9 0x2432d40038006)) (q (w 0x109c32e40098cbe 0x19542d880638292 0x2432f8007000a 0x109c02486b880d3) (w 0x2403486a50d36 0xbc2a1865f000e 0x1cfc02b82988013 0x39c02c804d00aa))) (q (q (w 0x94022805a8093 0xe240704025896e 0x233c01a801b001e 0x44c08c864b0076) (w 0x9400f82230066 0x18dc024805f01b6 0x194011830d12fe 0x7e00386550056)) (q (w 0x174038816b0005 0x47c0578637119e 0x5c43e481bf0226 0x7c3248081046a) (w 0x194206830d12fe 0x2400280070caa 0x5c32e4003805e 0xc3298001003f)))) (q (q (q (w 0xe01780070caa 0xc00380630ca9 0x4ac3e182a88047 0x1c423940258112) (w 0x44c3fb86370f86 0x5c43e481bf0396 0x943248081046a 0x14015830d1012)) (q (w 0x12a4255855b0c96 0x103401584db094e 0x432e851d02b2 0xc32a80230ca6) (w 0x196c004802f000e 0x1e00386548007 0x197400080110ca5 0xc01786590016))) (q (q (w 0xf434d4009800e 0x1acc00586b90002 0xbc00180070012 0xf400f81990007) (w 0x26003800308ea 0xf400483fb0005 0x26003800308ea 0x24003800504f5)) (q (w 0x1972003c01f000b 0x1c2128041000a 0x31432540038006 0x3a002c6550cba) (w 0xe9c003c04b05de 0x136430786e70d7e 0x137c3c786490076 0x10c00340098cbe))))))) (q (q (q (q (q (w 0xb4464802100a6 0xa2004c009000f 0x24328400f8096 0x72004c6530cba) (w 0x4626f8723103e 0x1aa2004c0090009 0x35a003c689000e 0x1afc43b82d5083e)) (q (w 0xb4c0c780071036 0x1b9c2d1872d04a2 0x136430d85910c1e 0x2e2003c0030d42) (w 0x1a9c34a8007001e 0x1600280090d12 0x197400280030ea9 0xc440678254800b))) (q (q (w 0x137c48187cd0022 0xc9c32f80610032 0x1844365861b0b46 0x196c26c860f0dce) (w 0x541ac87fa800f 0x944169818f008e 0xfc03380cf0e5a 0xec00d80370c4a)) (q (w 0x186c2c885a30c92 0x135426c860f0dce 0x3a2004c4f104fa 0x8c411383b305a6) (w 0x223403583db0e5a 0x1c00483790246 0x196c32b81f5083e 0x171c30c87110b22)))) (q (q (q (w 0x183c37380c50c96 0x1426c861b0b46 0x195400189990006 0x194c32e80030eaa) (w 0x1e0808084800b 0x26aa004c0170009 0xc00280090016 0x14013865c800b)) (q (w 0x195a004c017000b 0x2c4d7800f8006 0x195400280090023 0x140068652800b) (w 0x1c03d804e8013 0x7d428d830d04fa 0x197c00480050cb6 0x194c007842d0006))) (q (q (w 0x192411182c0800f 0x24c1d388850e0e 0x1f8408c87190b7a 0xaa432586370646) (w 0x9f4009805d0036 0x46c29c892b09aa 0x137c00281f50222 0x194432d8653000e)) (q (w 0x3c21680030012 0x196c018865c800f 0x1e00280070ca6 0xb9c13c81050e5d) (w 0x7d401c80510bb2 0x1c00280010ca2 0x6410865d0006 0x440004005802e))))) (q (w 0x1972000c65b000a 0x16000800f0852 0x2c00081c70cad 0x3000a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h27 h28 h32 h44 h52 h58 h59 h63 h64 h76 h92 h100 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2680505 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u92 Z1328 92),(R Z2588 u116 116),Z3829⟩,⟨Z404,(R u100 Z1801 100),Z2887,Z4040⟩,⟨Z723,Z2047,Z3204,Z723⟩,⟨(R u21 Z1044 21),Z2349,Z3564,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1493 85),(R u52 Z2651 52),Z3873⟩,⟨Z469,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2931 121),Z4133⟩,⟨Z792,(R u121 Z2102 121),(R (R Z3313 u96 96) u127 127),Z792⟩,⟨(R u85 Z1111 85),Z2374,Z3618,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1543,Z2770,Z3911⟩,⟨(R u27 Z528 27),(R u101 Z1938 101),(R u121 Z2975 121),(R u27 Z528 27)⟩,⟨Z922,(R Z2169 u108 108),Z3339,Z922⟩,⟨(R u32 Z1187 32),Z2413,Z3707,(R u32 Z1187 32)⟩⟩,⟨⟨(R Z272 u5 5),(R u100 Z1749 100),(R u63 Z2823 63),Z3940⟩,⟨Z657,(R u101 Z1996 101),(R u57 Z3111 57),Z657⟩,⟨Z968,(R u101 Z2311 101),Z3467,Z968⟩,⟨Z1227,(R Z2483 u108 108),Z3763,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2592,Z3835⟩,⟨Z429,(R Z1817 u97 97),(R Z2906 u116 116),Z4115⟩,⟨Z751,Z2051,Z3208,Z751⟩,⟨(R u85 Z1066 85),Z2359,Z3572,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1504 32),(R u52 Z2658 52),Z3879⟩,⟨(R Z480 u12 12),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2936 121),Z4139⟩,⟨Z805,Z2124,Z3318,Z805⟩,⟨(R u21 Z1133 21),Z2383,Z3635,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1547 u96 96),Z2791,(R (R Z3918 u12 12) u76 76)⟩,⟨(R Z534 u12 12),Z1958,(R u121 Z2979 121),(R Z534 u12 12)⟩,⟨Z927,(R (R Z2193 u44 44) u59 59),Z3399,Z927⟩,⟨(R u32 Z1197 32),Z2426,Z3715,(R u32 Z1197 32)⟩⟩,⟨⟨(R Z296 u69 69),(R u100 Z1754 100),Z2839,Z3951⟩,⟨Z678,Z2009,(R u57 Z3124 57),Z678⟩,⟨(R (R Z983 u81 81) u91 91),Z2325,Z3500,(R (R Z983 u81 81) u91 91)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2488,Z3774,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨Z35,(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),Z2613,Z3859⟩,⟨(R u65 Z441 65),(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z2910 u116 116),Z4121⟩,⟨Z776,(R u100 Z2056 100),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z776⟩,⟨(R u21 Z1080 21),Z2366,Z3579,(R u21 Z1080 21)⟩⟩,⟨⟨Z87,(R u32 Z1514 32),(R u52 Z2669 52),Z3883⟩,⟨Z495,(R u37 Z1910 37),(R u121 Z2940 121),Z4146⟩,⟨(R (R Z824 u76 76) u96 96),(R Z2142 u58 58),Z3323,(R (R Z824 u76 76) u96 96)⟩,⟨(R Z1154 u31 31),Z2389,Z3651,(R Z1154 u31 31)⟩⟩,⟨⟨Z139,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2796,(R (R Z3929 u12 12) u76 76)⟩,⟨(R (R Z562 u76 76) u91 91),(R u37 Z1969 37),(R u121 Z3027 121),(R (R Z562 u76 76) u91 91)⟩,⟨(R Z934 u81 81),(R Z2218 u108 108),Z3418,(R Z934 u81 81)⟩,⟨(R u32 Z1202 32),Z2439,Z3722,(R u32 Z1202 32)⟩⟩,⟨⟨Z334,Z1765,(R (R Z2856 u117 117) u127 127),Z3959⟩,⟨Z698,Z2026,Z3158,Z698⟩,⟨(R Z1010 u28 28),Z2335,Z3519,(R Z1010 u28 28)⟩,⟨(R (R Z1282 u81 81) u91 91),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3795,(R (R Z1282 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1470 u31 31),(R Z2644 u116 116),Z3863⟩,⟨(R u65 Z450 65),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u57 Z2925 57),Z4126⟩,⟨(R u32 Z785 32),(R u57 Z2080 57),Z3302,(R u32 Z785 32)⟩,⟨(R u85 Z1107 85),Z2370,Z3614,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1525,Z2753,Z3896⟩,⟨Z505,(R u101 Z1933 101),(R u121 Z2944 121),Z4162⟩,⟨Z898,(R Z2165 u108 108),Z3328,Z898⟩,⟨(R u85 Z1168 85),(R u63 Z2399 63),Z3668,(R u85 Z1168 85)⟩⟩,⟨⟨(R u100 Z180 100),Z1712,(R Z2804 u117 117),(R (R Z3933 u12 12) u76 76)⟩,⟨(R Z643 u5 5),(R u101 Z1986 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z643 u5 5)⟩,⟨(R u27 Z945 27),Z2222,Z3441,(R u27 Z945 27)⟩,⟨Z1218,(R (R Z2460 u44 44) u64 64),Z3758,Z1218⟩⟩,⟨⟨Z353,(R u100 Z1797 100),(R u52 Z2866 52),Z4026⟩,⟨Z719,(R u100 Z2042 100),(R Z3182 u64 64),Z719⟩,⟨(R u92 Z1026 92),Z2342,Z3525,(R u92 Z1026 92)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u52 Z2553 52),Z3820,(R (R Z1311 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1331,(R Z2589 u116 116),Z3830⟩,⟨Z405,Z1808,Z2893,Z4041⟩,⟨Z724,(R u100 Z2048 100),Z3205,Z724⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2354,Z3566,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z64 65),Z1500,(R u52 Z2652 52),Z3874⟩,⟨Z476,(R u101 Z1889 101),(R u121 Z2932 121),Z4134⟩,⟨(R u32 Z793 32),(R u121 Z2106 121),(R (R Z3314 u96 96) u127 127),(R u32 Z793 32)⟩,⟨(R u85 Z1112 85),Z2375,Z3619,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1544,Z2771,Z3914⟩,⟨(R u27 Z529 27),(R u101 Z1939 101),(R u121 Z2976 121),(R u27 Z529 27)⟩,⟨Z923,Z2170,Z3341,Z923⟩,⟨(R u32 Z1191 32),Z2415,Z3708,(R u32 Z1191 32)⟩⟩,⟨⟨Z284,(R u100 Z1750 100),(R u63 Z2824 63),Z3943⟩,⟨Z660,(R u101 Z1997 101),(R u57 Z3112 57),Z660⟩,⟨Z969,(R u101 Z2316 101),Z3475,Z969⟩,⟨Z1235,(R Z2484 u108 108),Z3764,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z2593 u116 116),Z3841⟩,⟨(R u65 Z434 65),(R u100 Z1845 100),(R Z2907 u116 116),Z4116⟩,⟨Z771,Z2053,Z3209,Z771⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2361,Z3574,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1511 32),(R u52 Z2660 52),Z3880⟩,⟨(R Z481 u12 12),(R u37 Z1906 37),(R u121 Z2937 121),Z4141⟩,⟨Z807,(R (R Z2138 u44 44) u58 58),Z3319,Z807⟩,⟨(R u21 Z1141 21),(R u63 Z2385 63),Z3639,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1548 u96 96),Z2792,(R (R Z3919 u12 12) u76 76)⟩,⟨Z551,(R u37 Z1959 37),(R u121 Z2980 121),Z551⟩,⟨Z929,(R (R Z2194 u44 44) u59 59),Z3403,Z929⟩,⟨(R u32 Z1199 32),(R Z2429 u127 127),Z3716,(R u32 Z1199 32)⟩⟩,⟨⟨(R Z298 u69 69),Z1755,Z2842,Z3952⟩,⟨Z683,Z2011,(R u121 Z3137 121),Z683⟩,⟨(R (R Z988 u81 81) u91 91),Z2329,Z3505,(R (R Z988 u81 81) u91 91)⟩,⟨(R u121 Z1268 121),(R u57 Z2490 57),Z3776,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),(R Z2641 u116 116),Z3860⟩,⟨(R u65 Z443 65),(R (R u100 Z1866 100) u108 108),(R Z2911 u116 116),Z4122⟩,⟨Z777,Z2064,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z777⟩,⟨(R u21 Z1085 21),Z2367,Z3591,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1515 32),(R u52 (R Z2670 u36 36) 52),Z3885⟩,⟨Z502,(R u37 Z1911 37),(R u121 Z2941 121),Z4150⟩,⟨Z883,(R (R Z2143 u44 44) u58 58),Z3325,Z883⟩,⟨(R u85 Z1156 85),(R u63 Z2390 63),Z3661,(R u85 Z1156 85)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2797,(R (R Z3930 u12 12) u76 76)⟩,⟨Z618,(R u37 Z1970 37),(R u121 Z3028 121),Z618⟩,⟨Z936,(R Z2219 u108 108),Z3424,Z936⟩,⟨Z1205,(R (R Z2456 u44 44) u64 64),Z3724,Z1205⟩⟩,⟨⟨Z335,Z1785,(R (R Z2858 u117 117) u127 127),Z3964⟩,⟨Z700,Z2031,(R (R Z3179 u58 58) u64 64),Z700⟩,⟨(R u92 Z1017 92),Z2339,Z3521,(R u92 Z1017 92)⟩,⟨Z1288,Z2541,Z3800,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1481 85),(R Z2645 u116 116),Z3864⟩,⟨Z455,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u57 Z2928 57),Z4129⟩,⟨Z786,(R u121 Z2093 121),Z3304,Z786⟩,⟨(R u85 Z1108 85),Z2371,Z3615,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1532,Z2764,Z3897⟩,⟨(R Z506 u76 76),(R u101 Z1934 101),(R u121 Z2945 121),Z4163⟩,⟨Z901,(R Z2166 u108 108),Z3331,Z901⟩,⟨(R u85 Z1170 85),(R u63 Z2401 63),Z3670,(R u85 Z1170 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1729,Z2806,(R (R Z3936 u12 12) u76 76)⟩,⟨Z645,(R u101 Z1987 101),(R (R Z3099 u108 108) u116 116),Z645⟩,⟨(R u27 Z954 27),Z2276,Z3445,(R u27 Z954 27)⟩,⟨Z1220,(R (R Z2461 u44 44) u64 64),Z3759,Z1220⟩⟩,⟨⟨Z376,(R u100 Z1798 100),Z2869,Z4027⟩,⟨Z720,(R u100 Z2043 100),(R (R Z3184 u58 58) u64 64),Z720⟩,⟨(R u92 Z1029 92),Z2345,Z3540,(R u92 Z1029 92)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u52 Z2557 52),Z3821,(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1339,(R Z2590 u116 116),Z3832⟩,⟨Z406,Z1810,Z2899,Z4043⟩,⟨(R Z747 u31 31),(R u100 Z2049 100),Z3206,(R Z747 u31 31)⟩,⟨(R u85 Z1060 85),Z2356,Z3569,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1501 32),(R u52 Z2654 52),Z3875⟩,⟨Z478,(R u101 Z1891 101),(R u121 Z2933 121),Z4137⟩,⟨(R u32 Z797 32),(R Z2112 u97 97),(R (R Z3315 u96 96) u127 127),(R u32 Z797 32)⟩,⟨Z1129,Z2379,Z3620,Z1129⟩⟩,⟨⟨(R u65 Z118 65),Z1545,(R Z2776 u53 53),Z3915⟩,⟨(R u27 Z531 27),(R u101 Z1941 101),(R u121 Z2977 121),(R u27 Z531 27)⟩,⟨Z924,Z2183,Z3353,Z924⟩,⟨(R u32 Z1193 32),Z2417,Z3710,(R u32 Z1193 32)⟩⟩,⟨⟨Z287,(R u100 Z1752 100),(R Z2829 u53 53),Z3944⟩,⟨(R Z665 u69 69),(R u101 Z1998 101),(R u63 (R u57 Z3117 57) 63),(R Z665 u69 69)⟩,⟨Z972,(R u101 Z2317 101),Z3488,Z972⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2486 u108 108),Z3767,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2594,Z3854⟩,⟨(R u65 Z437 65),(R u100 Z1848 100),(R Z2908 u116 116),Z4117⟩,⟨Z772,(R u100 Z2054 100),Z3210,Z772⟩,⟨(R u21 Z1077 21),Z2362,Z3575,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1512 32),(R u52 Z2662 52),Z3881⟩,⟨Z491,(R u37 Z1907 37),(R u121 Z2938 121),Z4144⟩,⟨Z812,(R (R Z2140 u44 44) u58 58),Z3321,Z812⟩,⟨(R u21 Z1142 21),Z2387,Z3644,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1601 u91 91) u96 96) u127 127),Z2793,(R (R Z3922 u12 12) u76 76)⟩,⟨Z556,(R u37 Z1960 37),(R u121 Z2981 121),Z556⟩,⟨(R Z930 u81 81),Z2215,Z3412,(R Z930 u81 81)⟩,⟨(R u32 Z1200 32),(R Z2432 u127 127),Z3718,(R u32 Z1200 32)⟩⟩,⟨⟨Z331,Z1758,Z2851,Z3957⟩,⟨Z684,Z2019,(R u121 Z3138 121),Z684⟩,⟨Z989,Z2330,Z3515,Z989⟩,⟨(R u121 Z1271 121),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3793,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96),(R Z2642 u116 116),Z3861⟩,⟨(R u65 Z446 65),(R (R u100 Z1867 100) u116 116),(R u57 Z2923 57),Z4124⟩,⟨(R u32 Z780 32),(R u57 Z2067 57),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),(R u32 Z780 32)⟩,⟨(R u85 Z1103 85),Z2368,Z3602,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1516 32),(R u52 (R Z2671 u36 36) 52),Z3886⟩,⟨Z503,(R u37 Z1913 37),(R u121 Z2942 121),Z4151⟩,⟨Z894,Z2161,Z3326,Z894⟩,⟨(R u85 Z1159 85),(R u63 Z2392 63),Z3663,(R u85 Z1159 85)⟩⟩,⟨⟨(R u100 Z174 100),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R Z2802 u117 117),(R (R Z3931 u12 12) u76 76)⟩,⟨(R Z640 u5 5),(R u37 Z1972 37),(R u121 Z3039 121),(R Z640 u5 5)⟩,⟨(R u27 Z941 27),(R Z2220 u108 108),Z3427,(R u27 Z941 27)⟩,⟨Z1214,(R (R Z2458 u44 44) u64 64),Z3742,Z1214⟩⟩,⟨⟨Z343,(R (R Z1788 u33 33) u36 36),Z2859,Z3978⟩,⟨Z709,(R Z2032 u36 36),(R (R Z3180 u58 58) u64 64),Z709⟩,⟨(R u92 Z1020 92),Z2340,Z3522,(R u92 Z1020 92)⟩,⟨Z1305,(R u52 Z2542 52),Z3810,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1487 85),(R u52 Z2648 52),Z3866⟩,⟨Z459,(R u37 Z1873 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4130⟩,⟨(R u32 Z787 32),(R u121 Z2096 121),Z3307,(R u32 Z787 32)⟩,⟨(R u85 Z1109 85),Z2372,Z3616,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1533,Z2767,Z3907⟩,⟨(R Z509 u76 76),(R u101 Z1936 101),(R u121 Z2973 121),Z4165⟩,⟨Z903,(R Z2167 u108 108),Z3333,Z903⟩,⟨(R u85 Z1171 85),Z2409,Z3689,(R u85 Z1171 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1732,(R u63 Z2811 63),(R (R Z3937 u12 12) u76 76)⟩,⟨Z647,(R u101 Z1988 101),Z3105,Z647⟩,⟨(R u27 Z956 27),(R u37 Z2278 37),Z3449,(R u27 Z956 27)⟩,⟨Z1221,Z2465,Z3760,Z1221⟩⟩,⟨⟨Z401,(R u100 Z1799 100),(R u52 Z2878 52),Z4030⟩,⟨Z721,(R u100 Z2044 100),Z3198,Z721⟩,⟨(R u92 Z1032 92),Z2346,Z3546,(R u92 Z1032 92)⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2566 u58 58),Z3823,(R (R Z1314 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R Z2591 u116 116),Z3833⟩,⟨(R u1 Z408 1),Z1811,Z2901,Z4046⟩,⟨(R Z748 u31 31),(R u100 Z2050 100),Z3207,(R Z748 u31 31)⟩,⟨(R u85 Z1062 85),Z2358,Z3570,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1503 32),(R u52 Z2656 52),Z3876⟩,⟨Z479,(R u101 Z1895 101),(R u121 Z2935 121),Z4138⟩,⟨(R Z799 u12 12),Z2117,Z3317,(R Z799 u12 12)⟩,⟨(R u21 Z1130 21),Z2382,Z3632,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1546,Z2790,Z3916⟩,⟨(R u27 Z532 27),Z1957,(R u121 Z2978 121),(R u27 Z532 27)⟩,⟨Z925,(R (R Z2191 u44 44) u59 59),Z3380,Z925⟩,⟨(R u32 Z1196 32),Z2421,Z3713,(R u32 Z1196 32)⟩⟩,⟨⟨Z288,(R u100 Z1753 100),Z2838,Z3950⟩,⟨Z671,(R u101 Z2000 101),(R u63 (R u57 Z3118 57) 63),Z671⟩,⟨Z981,(R u101 Z2320 101),Z3495,Z981⟩,⟨(R u57 Z1242 57),(R Z2487 u108 108),Z3769,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u92 Z1435 92),(R u52 Z2604 52),Z3858⟩,⟨(R u65 Z440 65),(R u100 Z1851 100),Z2909,Z4120⟩,⟨Z775,(R u100 Z2055 100),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z775⟩,⟨(R u21 Z1078 21),Z2365,Z3578,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1513 32),(R u52 Z2665 52),Z3882⟩,⟨Z492,(R u37 Z1908 37),(R u121 Z2939 121),Z4145⟩,⟨Z818,(R (R Z2141 u44 44) u58 58),Z3322,Z818⟩,⟨(R u21 Z1145 21),(R u63 Z2388 63),Z3645,(R u21 Z1145 21)⟩⟩,⟨⟨(R u65 Z130 65),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2794,(R (R Z3923 u12 12) u76 76)⟩,⟨(R (R Z559 u76 76) u91 91),(R u37 Z1961 37),(R u121 Z2982 121),(R (R Z559 u76 76) u91 91)⟩,⟨(R Z932 u81 81),(R Z2217 u108 108),Z3415,(R Z932 u81 81)⟩,⟨Z1201,Z2435,Z3719,Z1201⟩⟩,⟨⟨Z333,(R Z1763 u97 97),(R (R Z2853 u117 117) u127 127),Z3958⟩,⟨Z690,Z2025,(R (R Z3155 u117 117) u127 127),Z690⟩,⟨Z990,Z2333,Z3517,Z990⟩,⟨(R u121 Z1280 121),(R u121 Z2516 121),Z3794,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u21 Z1452 21),(R Z2643 u116 116),Z3862⟩,⟨(R u65 Z449 65),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u57 Z2924 57),Z4125⟩,⟨Z781,(R u57 Z2070 57),Z3301,Z781⟩,⟨(R u85 Z1106 85),Z2369,Z3613,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z99 1),Z1519,(R u52 (R Z2672 u36 36) 52),(R (R Z3895 u12 12) u76 76)⟩,⟨Z504,(R u101 Z1932 101),(R u121 Z2943 121),Z4152⟩,⟨Z897,(R Z2164 u108 108),Z3327,Z897⟩,⟨(R u85 Z1167 85),(R u63 Z2394 63),Z3665,(R u85 Z1167 85)⟩⟩,⟨⟨(R u100 Z177 100),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2803 u117 117),(R (R Z3932 u12 12) u76 76)⟩,⟨(R Z642 u5 5),(R u101 Z1985 101),Z3052,(R Z642 u5 5)⟩,⟨(R u27 Z944 27),(R Z2221 u108 108),Z3428,(R u27 Z944 27)⟩,⟨Z1215,(R Z2459 u64 64),Z3756,Z1215⟩⟩,⟨⟨Z346,(R u100 Z1796 100),Z2863,Z4025⟩,⟨Z718,(R Z2034 u36 36),(R (R Z3181 u58 58) u64 64),Z718⟩,⟨(R u92 Z1023 92),Z2341,Z3524,(R u92 Z1023 92)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u52 Z2545 52),Z3816,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1490 85),(R u52 Z2649 52),Z3868⟩,⟨Z465,(R u37 Z1875 37),(R u121 Z2930 121),Z4131⟩,⟨(R u32 Z791 32),(R u121 Z2100 121),(R (R Z3312 u96 96) u127 127),(R u32 Z791 32)⟩,⟨(R u85 Z1110 85),Z2373,Z3617,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1536,Z2768,Z3908⟩,⟨Z512,(R u101 Z1937 101),(R u121 Z2974 121),Z512⟩,⟨(R Z906 u17 17),Z2168,Z3337,(R Z906 u17 17)⟩,⟨Z1182,Z2412,Z3690,Z1182⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z1735 u33 33) u36 36),(R u63 Z2815 63),(R (R Z3938 u12 12) u76 76)⟩,⟨Z648,(R u101 Z1995 101),(R u63 (R u57 Z3106 57) 63),Z648⟩,⟨(R Z959 u17 17),(R u101 Z2304 101),Z3460,(R Z959 u17 17)⟩,⟨Z1224,(R Z2482 u108 108),Z3762,Z1224⟩⟩,⟨⟨Z403,(R u100 Z1800 100),(R Z2883 u64 64),Z4039⟩,⟨Z722,Z2045,Z3200,Z722⟩,⟨(R Z1038 u116 116),Z2348,Z3563,(R Z1038 u116 116)⟩,⟨(R u92 Z1325 92),Z2586,Z3825,(R u92 Z1325 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
