import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2690081 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033172003) (lf 57349) (lf 57349)) (lf 123705863954577) (lf 35738356146207) (lf 7449927759)) (node (node (lf 92919001325703) (lf 1597540) (lf 92919001325703) (lf 92919001325703)) (lf 101716705222823) (lf 1712265) (lf 68726725247036)) (node (lf 1946361877) (lf 62126769446929) (lf 132506252353681) (lf 3326251)) (node (lf 120407194837147) (lf 106115288719529) (lf 647199) (lf 86871619387416))) (node (node (node (lf 1089541) (lf 11274838056) (lf 1089541) (lf 1089541)) (lf 1351843) (lf 1581121) (lf 132507191877809)) (node (node (lf 95118293049477) (lf 138552827412566) (lf 95118293049477) (lf 95118293049477)) (lf 1925293) (lf 1925339) (lf 141304157569216)) (node (lf 810733705035423876) (lf 132504104607913) (lf 47834259308566) (lf 3162443)) (node (lf 8117288054694580748428) (lf 8254873627) (lf 55531981545509) (lf 138548666662936))) (node (node (node (lf 11074183301) (lf 12080414772) (lf 11074183301) (lf 11074183301)) (lf 774711505958748292) (lf 9445602264933595480224) (lf 2023669)) (node (node (lf 18143082831881) (lf 16107044971) (lf 18143082831881) (lf 18143082831881)) (lf 11879686285) (lf 15906480269) (lf 3227913)) (node (lf 100615582834835) (lf 12282388627) (lf 6510321741) (lf 3309923)) (node (lf 855771900802187414) (lf 68723839311917) (lf 843877) (lf 131951865233436))) (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (lf 100617059360903) (lf 11953940561512599404548) (lf 16980549813)) (node (lf 3422724115) (lf 12819243183) (lf 12396716473473078771788) (lf 3178785)) (node (lf 1253401) (lf 34088551858198) (lf 139103322218653) (lf 10939924496)) (node (lf 53328528777233) (lf 106115557138589) (lf 68727060930661) (lf 131951999451166)))) (node (node (node (node (lf 155655) (lf 15435874339) (lf 155655) (lf 155655)) (lf 123705863938201) (lf 4228309039) (lf 132507192058031)) (node (node (lf 9731907717) (lf 1925187) (lf 9731907717) (lf 9731907717)) (lf 792726454291169416) (lf 745551) (lf 9445872513899808129212)) (node (lf 3557007381) (lf 97318524493969) (lf 679955) (lf 3309875)) (node (lf 1286173) (lf 106115288703129) (lf 6510321697) (lf 98966247473176))) (node (node (node (lf 4630585349) (lf 11275108392) (lf 4630585349) (lf 4630585349)) (lf 1351717) (lf 35738289143840) (lf 1153054011731837104)) (node (node (lf 918828892453707908) (lf 15772418144) (lf 918828892453707908) (lf 918828892453707908)) (lf 1925307) (lf 7315529805) (lf 3187075)) (node (lf 47830433718291) (lf 8855301943827497320616) (lf 1843353) (lf 3293515)) (node (lf 8117414157133615890572) (lf 9224227824150620029082) (lf 486444291670442020) (lf 92369446043676))) (node (node (node (lf 1543577607) (lf 131953475846196) (lf 1543577607) (lf 1543577607)) (lf 30239724216359) (lf 565315) (lf 2007219)) (node (node (lf 2951623176328392572936) (lf 138554572243056) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 15906349229) (lf 909391) (lf 3211535)) (node (lf 118208171548823) (lf 32988906012708) (lf 53332555702301) (lf 3342701)) (node (lf 1318945) (lf 68723570810909) (lf 827433) (lf 92369580261406))) (node (node (node (lf 7305658333200028598407) (lf 123158187999296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6715398561535624495238) (lf 12027736546106338197510) (lf 2056315)) (node (lf 10134659219) (lf 16040452263) (lf 14027448465) (lf 3227941)) (node (lf 13745371906056) (lf 101717107859607) (lf 1135030266232520860) (lf 105562780467216)) (node (lf 53330676293657) (lf 139101174472861) (lf 68726792429613) (lf 12080021539)))) (node (node (node (node (lf 1335429) (lf 1925283) (lf 1335429) (lf 1335429)) (lf 123708011454617) (lf 106115691405471) (lf 1076488969238724782)) (node (node (lf 92919001391241) (lf 16912449603) (lf 92919001391241) (lf 92919001391241)) (lf 385069) (lf 1695949) (lf 1007679)) (node (lf 99516071190675) (lf 132503030849681) (lf 6241689621) (lf 3309885)) (node (lf 3394345040695296950284) (lf 833265998702641304) (lf 1153045214430625952) (lf 13087473688))) (node (node (node (lf 4630683653) (lf 131952670539816) (lf 4630683653) (lf 4630683653)) (lf 29140078338053) (lf 141300197744829) (lf 1153054011597390000)) (node (node (lf 113809185431687) (lf 876644) (lf 113809185431687) (lf 113809185431687)) (lf 4094042157) (lf 7315496973) (lf 3252619)) (node (lf 30238247673863) (lf 3557187603) (lf 745555) (lf 3244381)) (node (lf 17044242358287) (lf 68723839311931) (lf 61029808136231) (lf 10469531676))) (node (node (node (lf 4764852231) (lf 13087719478) (lf 4764852231) (lf 4764852231)) (lf 56628540137479) (lf 1614019) (lf 2023603)) (node (lf 114908697059469) (lf 3288719399) (lf 13893165199) (lf 3162391)) (node (lf 100615985488019) (lf 6936804533563976614036) (lf 8389369885) (lf 3309935)) (node (lf 35736342749209) (lf 95509714816837451367415836) (lf 909419) (lf 10603749406))) (node (node (node (lf 13745036271621) (lf 15772155968) (lf 13745036271621) (lf 13745036271621)) (lf 22542605918217) (lf 14430036103) (lf 1007675)) (node (lf 7748434236364146507923) (lf 1450033) (lf 16174948557) (lf 3211559)) (node (lf 10805780631) (lf 9076653869361651925158) (lf 794711) (lf 123154966773776)) (node (lf 88521357631641) (lf 139100905906333) (lf 132507057627309) (lf 12885426211)))) (node (node (node (node (lf 1597575) (lf 16912769148) (lf 1597575) (lf 1597575)) (lf 303139) (lf 105015911309471) (lf 508967238280806448)) (node (node (lf 9887797121271134789636) (lf 126458199326806) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 876603) (lf 1695939) (lf 141304224686273)) (node (lf 99516071190661) (lf 106114751766673) (lf 50583038361620) (lf 3293509)) (node (lf 121506572230797) (lf 4094124083) (lf 7315693667) (lf 126454038577176))) (node (node (node (lf 11074084997) (lf 12080144436) (lf 11074084997) (lf 11074084997)) (lf 99517413531813) (lf 141300197695665) (lf 811091)) (node (node (lf 113810124955783) (lf 15435915366) (lf 113810124955783) (lf 113810124955783)) (lf 4094009357) (lf 14832738501) (lf 3318163)) (node (lf 47832446984199) (lf 12282405043) (lf 1126020867820241050) (lf 3244383)) (node (lf 87421577519247) (lf 35738221977645) (lf 1071983720075411622) (lf 10469802012))) (node (node (node (lf 10134560903) (lf 126456051843126) (lf 10134560903) (lf 10134560903)) (lf 127005338443943) (lf 1613893) (lf 1859795)) (node (lf 7674638256168252850316) (lf 7449468967) (lf 53331750412305) (lf 3293463)) (node (lf 118208171532423) (lf 9002857884217955877012) (lf 123709890977949) (lf 3219847)) (node (lf 18143888220177) (lf 103916399665309) (lf 1958123) (lf 10604019742))) (node (node (node (lf 9740061023700435124228) (lf 14362894422) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 2751766537) (lf 8486466157489704943750) (lf 68726792364093)) (node (lf 1677893651) (lf 35737416605737) (lf 132505178579089) (lf 3195179)) (node (lf 10404369013426501156891) (lf 9076653868811560468630) (lf 745559) (lf 15771762704)) (node (lf 88521357598865) (lf 4362592315) (lf 1957999) (lf 1335363))))) (node (node (node (node (node (lf 155653) (lf 15033720928) (lf 155653) (lf 155653)) (lf 123708011454623) (lf 4362592303) (lf 7449927727)) (node (node (lf 10268778631) (lf 15435874371) (lf 10268778631) (lf 10268778631)) (lf 101716168319113) (lf 114362498449544) (lf 9445872513900345131228)) (node (lf 29138736029701) (lf 91882494649641645491191848) (lf 1728595) (lf 3178801)) (node (lf 102815008776339) (lf 106115288719513) (lf 12913153246644708950046) (lf 10200834072))) (node (node (node (lf 872488965) (lf 13087604776) (lf 872488965) (lf 872488965)) (lf 1368227) (lf 35738356260913) (lf 141303419347121)) (node (node (lf 112710479093893) (lf 15033204832) (lf 112710479093893) (lf 112710479093893)) (lf 1532079) (lf 1053962173398220994) (lf 141304157438144)) (node (lf 1237015) (lf 132503030800529) (lf 1108003719927611542) (lf 3195211)) (node (lf 8117414157133615939732) (lf 12819341499) (lf 7315693637) (lf 86871887822876))) (node (node (node (lf 13221666949) (lf 126455917625396) (lf 13221666949) (lf 13221666949)) (lf 810740302977712260) (lf 9445602264933327044768) (lf 2056437)) (node (node (lf 26939175854089) (lf 16108052592) (lf 26939175854089) (lf 26939175854089)) (lf 15906250925) (lf 1695823) (lf 3293449)) (node (lf 118207768879251) (lf 12550824083) (lf 8389402717) (lf 3342691)) (node (lf 855771900802187406) (lf 68723839311901) (lf 925799) (lf 138548935098396))) (node (node (node (lf 11208417415) (lf 12885450816) (lf 11208417415) (lf 11208417415)) (lf 127005875364007) (lf 112163408068740) (lf 16577781975)) (node (lf 3422740499) (lf 16040468655) (lf 12396716465226540220432) (lf 3293473)) (node (lf 18143619768341) (lf 30239925518358) (lf 139103053652125) (lf 92368640737296)) (node (lf 53330676293661) (lf 139101174472885) (lf 68727060930637) (lf 138549069316126)))) (node (node (node (node (lf 9518817198302440767492) (lf 15436374118) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677893777) (lf 4228309023) (lf 132507191861423)) (node (node (lf 92919001325701) (lf 1597547) (lf 92919001325701) (lf 92919001325701)) (lf 828755251310133384) (lf 876623) (lf 9335178535360133824700)) (node (lf 3556941829) (lf 132503030849705) (lf 5839151123) (lf 3178813)) (node (lf 51131384569883) (lf 101716973658265) (lf 53332488618016) (lf 100065759117336))) (node (node (node (lf 1409392645) (lf 126455112319016) (lf 1409392645) (lf 1409392645)) (lf 29140078370853) (lf 35738289045536) (lf 1085498367919390896)) (node (node (lf 1171471) (lf 131956428636256) (lf 1171471) (lf 1171471)) (lf 1053944579064430754) (lf 6241755205) (lf 3195139)) (node (lf 17044108140551) (lf 1466419) (lf 15034138776) (lf 3342667)) (node (lf 1302559) (lf 1548349) (lf 1892455) (lf 98966515908636))) (node (node (node (lf 2617319431) (lf 138550545711156) (lf 2617319431) (lf 2617319431)) (lf 30239321546759) (lf 581699) (lf 2056439)) (node (lf 2951695233922430500872) (lf 15906218125) (lf 647183) (lf 3244303)) (node (lf 100615582834823) (lf 32988906012692) (lf 68725987057693) (lf 3211631)) (node (lf 18144022470681) (lf 68723570745373) (lf 925737) (lf 98966650126366))) (node (node (node (lf 1122313) (lf 12885721152) (lf 1122313) (lf 1122313)) (lf 8486285992611741450374) (lf 14430101703) (lf 1024123)) (node (lf 10403094675) (lf 12819226767) (lf 132506252353743) (lf 3309861)) (node (lf 17593863946248) (lf 105015642742935) (lf 1135030266232406172) (lf 9664225296)) (node (lf 53330676293649) (lf 103915996946589) (lf 110016382146554406048989228) (lf 12080930868)))) (node (node (node (node (lf 1597573) (lf 16107044899) (lf 1597573) (lf 1597573)) (lf 123708011454609) (lf 106115691372719) (lf 1974385)) (node (node (lf 10268844169) (lf 16913031292) (lf 10268844169) (lf 10268844169)) (lf 876589) (lf 1679555) (lf 909375)) (node (lf 99516339626131) (lf 106114751766697) (lf 6174687300) (lf 3350935)) (node (lf 121506840682651) (lf 864792845495894168) (lf 1859683) (lf 117657945423896))) (node (node (node (lf 4630814725) (lf 138549740404776) (lf 4630814725) (lf 4630814725)) (lf 55528894341157) (lf 106115691389105) (lf 1007715)) (node (node (lf 96217938927759) (lf 1925220) (lf 96217938927759) (lf 96217938927759)) (lf 7315267629) (lf 14027432133) (lf 3260675)) (node (lf 47830433718279) (lf 3959873587) (lf 745499) (lf 3277149)) (node (lf 2080563215) (lf 33539064504349) (lf 495452590436827174) (lf 13087506460))) (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (lf 88859811084653856798556166) (lf 1630403) (lf 2056419)) (node (lf 114908697059465) (lf 4228259887) (lf 1071971074416623758) (lf 3211543)) (node (lf 118208171532435) (lf 9002857885867424759972) (lf 68725718491165) (lf 3342703)) (node (lf 53328528793625) (lf 106115557187765) (lf 876643) (lf 13087522846))) (node (node (node (lf 22541129293829) (lf 131954281152576) (lf 22541129293829) (lf 22541129293829)) (lf 2751782949) (lf 15503777927) (lf 16980599003)) (node (lf 1220629) (lf 35737416622121) (lf 14027432081) (lf 3227943)) (node (lf 6789122479188201341064) (lf 9076653869361651925142) (lf 794703) (lf 9664495632)) (node (lf 88521357631633) (lf 9298023808194401632412) (lf 139104127393965) (lf 12886237248)))) (node (node (node (node (lf 1335443) (lf 98967321215016) (lf 1335443) (lf 1335443)) (lf 319523) (lf 105015642808479) (lf 141303419363565)) (node (node (lf 86321394720901) (lf 14362173526) (lf 86321394720901) (lf 86321394720901)) (lf 10994736881380318609442) (lf 1794255) (lf 141304224555201)) (node (lf 99516339626117) (lf 132504104607917) (lf 6174572564) (lf 3342661)) (node (lf 121506840682637) (lf 8254890043) (lf 6778806341) (lf 10201423896))) (node (node (node (lf 10000375941) (lf 13087703092) (lf 10000375941) (lf 10000375941)) (lf 95119098552453) (lf 7121298999747529801888) (lf 811059)) (node (node (lf 927828394321764486) (lf 15772467302) (lf 927828394321764486) (lf 927828394321764486)) (lf 7315365933) (lf 15906480325) (lf 3326211)) (node (lf 84023517438318590189256710) (lf 12550840499) (lf 1810525) (lf 3293535)) (node (lf 105014032031887) (lf 35738221977629) (lf 1108012517094375590) (lf 126454307012636))) (node (node (node (lf 11208302727) (lf 12214689846) (lf 11208302727) (lf 11208302727)) (lf 100616656707719) (lf 6778626117) (lf 1859763)) (node (lf 7674638256168252850312) (lf 4228243471) (lf 62128917192781) (lf 3195163)) (node (lf 118209782210711) (lf 9002857885867424645268) (lf 139103053766813) (lf 83572547584016)) (node (lf 35736342732825) (lf 139100906021045) (lf 1925347) (lf 126454441230366))) (node (node (node (lf 9740061028098481635332) (lf 15033172035) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 3288670217) (lf 14027382921) (lf 68727664902236)) (node (lf 3556941843) (lf 35737416605713) (lf 16175079633) (lf 3244331)) (node (lf 10404369013426501148690) (lf 106115288719541) (lf 745503) (lf 131951059927056)) (node (lf 106113677910169) (lf 35738356211759) (lf 7584211047) (lf 1597603))))) (node (node (node (node (node (lf 286725) (lf 819235) (lf 286725) (lf 286725)) (lf 88521223381137) (lf 4362592287) (lf 110620845065368920025317422)) (node (node (lf 11342520455) (lf 15436636262) (lf 11342520455) (lf 11342520455)) (lf 6789194545579406164104) (lf 745549) (lf 9445872513900345131196)) (node (lf 1677893637) (lf 91882494582086001678942224) (lf 712787) (lf 3211569)) (node (lf 981886983818403986) (lf 101717107875993) (lf 1843297) (lf 10939990040))) (node (node (node (lf 1409359877) (lf 117659019165736) (lf 1409359877) (lf 1409359877)) (lf 1466531) (lf 35738356260897) (lf 141303419117745)) (node (node (lf 112711552966797) (lf 126458870415456) (lf 112711552966797) (lf 112711552966797)) (lf 1925295) (lf 1679437) (lf 141303352131776)) (node (lf 17044108140563) (lf 132504104607889) (lf 1843415) (lf 3244363)) (node (lf 8117414157133615939724) (lf 12685107355) (lf 6778560549) (lf 10469269532))) (node (node (node (lf 13221798021) (lf 12080472116) (lf 13221798021) (lf 13221798021)) (lf 810742502000967812) (lf 9445602263833815416992) (lf 2007267)) (node (node (lf 44533509398537) (lf 16912449643) (lf 44533509398537) (lf 44533509398537)) (lf 12684992677) (lf 663631) (lf 3326217)) (node (lf 87421443301511) (lf 1482805) (lf 6510321693) (lf 3178861)) (node (lf 855771900802154638) (lf 33538661785629) (lf 843817) (lf 10603487262))) (node (node (node (lf 13355901063) (lf 13087801408) (lf 13355901063) (lf 13355901063)) (lf 127005338427527) (lf 1630279) (lf 16577781943)) (node (lf 5570224147) (lf 12819226791) (lf 15101206735) (lf 3326241)) (node (lf 18143619768329) (lf 34088551759894) (lf 1135030266232520908) (lf 98965710602256)) (node (lf 35736342700049) (lf 106115557073053) (lf 68727060930605) (lf 11274616867)))) (node (node (node (node (lf 1106053) (lf 1925155) (lf 1106053) (lf 1106053)) (lf 123705863938193) (lf 4228243487) (lf 131407143362735)) (node (node (lf 10268778629) (lf 16107044931) (lf 10268778629) (lf 10268778629)) (lf 828759099802173576) (lf 876635) (lf 9445872510601273245884)) (node (lf 83417800140907063963435012) (lf 106114751783057) (lf 14698602707) (lf 3244349)) (node (lf 33537319477269) (lf 106115288604825) (lf 15101305041) (lf 105563317338136))) (node (node (node (lf 2483134469) (lf 11275165736) (lf 2483134469) (lf 2483134469)) (lf 29139809902597) (lf 35738154827808) (lf 9445818464107209818288)) (node (node (lf 9961593105864873598982) (lf 138553498501216) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1417261) (lf 7315497029) (lf 3219847)) (node (lf 30238650343447) (lf 3691421747) (lf 761947) (lf 3178833)) (node (lf 2214846487) (lf 35738222026805) (lf 7449927719) (lf 100066027552796))) (node (node (node (lf 4764803079) (lf 105565330604086) (lf 4764803079) (lf 4764803079)) (lf 30239724199943) (lf 680003) (lf 2023651)) (node (lf 2951695242168969052172) (lf 8707709976289488437388) (lf 16040730831) (lf 3326223)) (node (lf 118207768879239) (lf 29140413874196) (lf 8389369933) (lf 3244399)) (node (lf 35736342749213) (lf 95507501207548606221221916) (lf 1925227) (lf 100066161770526))) (node (node (node (lf 13745036271623) (lf 126456722931776) (lf 13745036271623) (lf 13745036271623)) (lf 8486322024707295297670) (lf 15503843527) (lf 8389615707)) (node (lf 10403111059) (lf 16040583343) (lf 123709085573265) (lf 3326245)) (node (lf 17593863929864) (lf 135802505322663) (lf 794715) (lf 13087408144)) (node (lf 87046200935750735069642768) (lf 139100905971885) (lf 139104396091597) (lf 12214255651)))) (node (node (node (node (lf 1204359) (lf 16107462768) (lf 1204359) (lf 1204359)) (lf 8264866511433774596240) (lf 106115691372703) (lf 7584211053)) (node (node (lf 11342585993) (lf 123159664394326) (lf 11342585993) (lf 11342585993)) (lf 483375) (lf 1794253) (lf 8188182590)) (node (lf 86321931657349) (lf 97318390276241) (lf 6174687252) (lf 3178821)) (node (lf 86322065875085) (lf 864792845361676440) (lf 106993846205060452603936802) (lf 123155503644696))) (node (node (node (lf 9463472261) (lf 100067638165556) (lf 9463472261) (lf 9463472261)) (lf 55528894275589) (lf 141300197744825) (lf 1007699)) (node (node (lf 113810124972175) (lf 16107044964) (lf 113810124972175) (lf 113810124972175)) (lf 4094009381) (lf 14832771277) (lf 3285391)) (node (lf 47832447000599) (lf 3691405331) (lf 8255135771) (lf 3342685)) (node (lf 88521357615255) (lf 68723570860085) (lf 1108016365720846534) (lf 117658213859356))) (node (node (node (lf 4765048839) (lf 123157516910646) (lf 4765048839) (lf 4765048839)) (lf 100617059377319) (lf 1728707) (lf 2056403)) (node (lf 6493974569610265067656) (lf 7449485359) (lf 1712209) (lf 3227927)) (node (lf 118209782145171) (lf 9002857885867424759956) (lf 105181121531399715726917660) (lf 3252619)) (node (lf 35736342749201) (lf 106115557187741) (lf 1007723) (lf 117658348077086))) (node (node (node (lf 22541666164741) (lf 138551351017536) (lf 22541666164741) (lf 22541666164741)) (lf 26940786663433) (lf 127008023109831) (lf 16980598971)) (node (lf 15944596496403) (lf 35737416622097) (lf 132506252353741) (lf 3309863)) (node (lf 1269787) (lf 9076626847213796245654) (lf 6510207007) (lf 126453501706256)) (node (lf 106113677910173) (lf 1564735) (lf 1080994218401956012) (lf 548899)))) (node (node (node (node (lf 1597587) (lf 100066832859176) (lf 1597587) (lf 1597587)) (lf 417827) (lf 864796144299327662) (lf 132507192107185)) (node (node (lf 95118293082253) (lf 15772336214) (lf 95118293082253) (lf 95118293082253)) (lf 1433773) (lf 1925327) (lf 141303419248833)) (node (lf 810733705035423890) (lf 132503030833297) (lf 1761367) (lf 3227975)) (node (lf 121506572181645) (lf 4228341811) (lf 6778806309) (lf 15771828248))) (node (node (node (lf 11074117765) (lf 117659824472116) (lf 11074117765) (lf 11074117765)) (lf 99517145063557) (lf 9445602264933595545776) (lf 679987)) (node (node (lf 927837190414786694) (lf 131956831289446) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686309) (lf 15906611405) (lf 3350935)) (node (lf 84023517546408279781031942) (lf 12148170899) (lf 6510321755) (lf 3318163)) (node (lf 7010483411371519295630) (lf 68723839311925) (lf 1108016365720617126) (lf 10469859356))) (node (node (node (lf 10134610055) (lf 15772074038) (lf 10134610055) (lf 10134610055)) (lf 127005875314855) (lf 5167947781) (lf 1728691)) (node (lf 7674638256168252833928) (lf 7449468943) (lf 53331750395921) (lf 3277083)) (node (lf 118209782145159) (lf 1499191) (lf 139103322218701) (lf 85771570872336)) (node (lf 53328528777241) (lf 139100906021021) (lf 2056427) (lf 10604077086))) (node (node (node (lf 92918464454791) (lf 15033983072) (lf 92918464454791) (lf 92918464454791)) (lf 216195324652584968) (lf 1630345) (lf 68727664902204)) (node (lf 15944596496389) (lf 62126769446957) (lf 15101206673) (lf 3260715)) (node (lf 87421711769747) (lf 101717107974313) (lf 712783) (lf 138548129792016)) (node (lf 123705863954585) (lf 35738356211743) (lf 7584211023) (lf 14362001443))))) (node (node (node (node (node (lf 548869) (lf 1335396) (lf 548869) (lf 548869)) (lf 106113677893785) (lf 4228341815) (lf 132507192058063)) (node (node (lf 84122371432581) (lf 876611) (lf 84122371432581) (lf 84122371432581)) (lf 828759099802173604) (lf 876621) (lf 9445872513900345000124)) (node (lf 3556974613) (lf 106114751783081) (lf 745555) (lf 3309873)) (node (lf 981886983952621714) (lf 106115288703145) (lf 6510321745) (lf 92369177608216))) (node (node (node (lf 2483101701) (lf 123156577386536) (lf 2483101701) (lf 2483101701)) (lf 1859747) (lf 35738289143856) (lf 1153054011731837136)) (node (node (lf 918828891648401540) (lf 15033262176) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532067) (lf 5436448837) (lf 3162371)) (node (lf 30238247673875) (lf 7084346957107568115856) (lf 1761433) (lf 3260747)) (node (lf 8117414155484147122316) (lf 12819325083) (lf 59930162274341) (lf 10940022812))) (node (node (node (lf 1105927) (lf 15772057652) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 1597507) (lf 2007251)) (node (node (lf 1771031555610981269512) (lf 16913358972) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 11611185293) (lf 647239) (lf 3326221)) (node (lf 100615985504407) (lf 33538661720085) (lf 68725987057741) (lf 3309933)) (node (lf 855771350710796430) (lf 68723570810925) (lf 925797) (lf 10940039198))) (node (node (node (lf 13356032135) (lf 117660629778496) (lf 13356032135) (lf 13356032135)) (lf 127005875298439) (lf 56630687883271) (lf 16577650871)) (node (lf 3025491222364862709779) (lf 11745419407) (lf 16174948559) (lf 3178789)) (node (lf 17593863946260) (lf 105015777091735) (lf 1008927827197264028) (lf 100065222246416)) (node (lf 53328528744465) (lf 139101174472877) (lf 68726792429645) (lf 11275624488)))) (node (node (node (node (lf 1204357) (lf 1335403) (lf 1204357) (lf 1204357)) (lf 123708011454621) (lf 106115691405495) (lf 1080995317913600174)) (node (node (lf 11342520453) (lf 16107724912) (lf 11342520453) (lf 11342520453)) (lf 828759099802157192) (lf 12175328519692063703106) (lf 1007727)) (node (lf 86321931657363) (lf 132504104607919) (lf 14430134419) (lf 3277117)) (node (lf 51131384602653) (lf 864792845495992472) (lf 15101304993) (lf 10201096216))) (node (node (node (lf 2483200005) (lf 15771959336) (lf 2483200005) (lf 2483200005)) (lf 55528894308389) (lf 106115691421857) (lf 1153054011731607728)) (node (node (lf 87420906365063) (lf 15435874404) (lf 87420906365063) (lf 87420906365063)) (lf 3288703013) (lf 7315628109) (lf 3227907)) (node (lf 47830836387863) (lf 3959857203) (lf 6241869851) (lf 3211601)) (node (lf 4228128799) (lf 35738222026781) (lf 56631493189671) (lf 105563585773596))) (node (node (node (lf 1543626759) (lf 12214362166) (lf 1543626759) (lf 1543626759)) (lf 56628540203047) (lf 811075) (lf 2023635)) (node (lf 2951695242168969035784) (lf 1433647) (lf 16040714439) (lf 3227925)) (node (lf 118209782161559) (lf 32988905898004) (lf 6241755165) (lf 3285391)) (node (lf 18144022437905) (lf 95509714830349899919622172) (lf 893035) (lf 105563719991326))) (node (node (node (lf 22541666164743) (lf 12885778496) (lf 22541666164743) (lf 22541666164743)) (lf 1384489) (lf 15503909063) (lf 8389615675)) (node (lf 12013723795) (lf 8781505959783715618958) (lf 132505178595473) (lf 3162407)) (node (lf 10268893333) (lf 7010591510958326464662) (lf 6510305311) (lf 117657408552976)) (node (lf 87046201075363972919820304) (lf 139100905971869) (lf 139104396091565) (lf 12215148598)))) (node (node (node (node (lf 1335431) (lf 16912449571) (lf 1335431) (lf 1335431)) (lf 1335331) (lf 106115691307167) (lf 62129856946225)) (node (node (lf 11342651529) (lf 14362116182) (lf 11342651529) (lf 11342651529)) (lf 876591) (lf 1925325) (lf 141304224686305)) (node (lf 99516339658901) (lf 132503030833321) (lf 5503483924) (lf 3227973)) (node (lf 103914386186381) (lf 4228358203) (lf 1053968771877191842) (lf 10201366552))) (node (node (node (lf 10000343173) (lf 105565196386356) (lf 10000343173) (lf 10000343173)) (lf 88255274378863047984037892) (lf 141300197744817) (lf 1007667)) (node (node (lf 96217938911367) (lf 16912449636) (lf 96217938911367) (lf 96217938911367)) (lf 7315234853) (lf 15906513101) (lf 3293443)) (node (lf 47832446984211) (lf 92484965266054652776169490) (lf 14832853147) (lf 3211615)) (node (lf 88521357582479) (lf 68723570860061) (lf 1108016365720846502) (lf 123155772080156))) (node (node (node (lf 9597689991) (lf 12214632502) (lf 9597689991) (lf 9597689991)) (lf 96218610196615) (lf 1859779) (lf 2056371)) (node (lf 7674566190327676371080) (lf 4228243495) (lf 62128917192783) (lf 3277079)) (node (lf 100615985488007) (lf 9002839869819446395028) (lf 139103322218715) (lf 3187075)) (node (lf 53330676293663) (lf 139101174472891) (lf 1941739) (lf 123155906297886))) (node (node (node (lf 22541666230281) (lf 14362001475) (lf 22541666230281) (lf 22541666230281)) (lf 26940786647049) (lf 127008023044231) (lf 2072701)) (node (lf 29138736029715) (lf 62126769446959) (lf 123709085556881) (lf 3162411)) (node (lf 10404368998033204142098) (lf 9076653869361651826838) (lf 794655) (lf 9664552976)) (node (lf 123705863954589) (lf 35738356244535) (lf 1135037413930401964) (lf 1597475)))) (node (node (node (node (lf 873787397950718084) (lf 105564391079976) (lf 873787397950718084) (lf 873787397950718084)) (lf 811043) (lf 864796144299262110) (lf 141303419363505)) (node (node (lf 112710479126669) (lf 131955757547606) (lf 112710479126669) (lf 112710479126669)) (lf 1532077) (lf 1794243) (lf 141304157569248)) (node (lf 810731505810817156) (lf 106114751733905) (lf 5839052823) (lf 3342663)) (node (lf 6936696433977169445004) (lf 4228341787) (lf 59930162520133) (lf 131951596797976))) (node (node (node (lf 13221601413) (lf 123157382692916) (lf 13221601413) (lf 13221601413)) (lf 99517413499013) (lf 9445602264933595545760) (lf 67076786634802)) (node (node (lf 1187857) (lf 138553901154406) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 14832738445) (lf 3178761)) (node (lf 87421443301523) (lf 12550856883) (lf 8389369947) (lf 3228003)) (node (lf 720663361889681550) (lf 35738221912093) (lf 9076870067985174806694) (lf 15771861020))) (node (node (node (lf 11208351879) (lf 131953610063926) (lf 11208351879) (lf 11208351879)) (lf 127004935774343) (lf 6778560517) (lf 9224480056518695862450)) (node (lf 1543675923) (lf 11879702695) (lf 62128917192721) (lf 3326235)) (node (lf 7895918115861830975622) (lf 34088551858214) (lf 123709890863261) (lf 86871082516496)) (node (lf 35736342732817) (lf 106115557138605) (lf 1941613) (lf 15771877406))) (node (node (node (lf 9731907719) (lf 819267) (lf 9731907719) (lf 9731907719)) (lf 97318121824421) (lf 1613961) (lf 68727664771132)) (node (lf 29139004497941) (lf 35737416572945) (lf 16174948497) (lf 3309867)) (node (lf 102815008792731) (lf 101717107974297) (lf 712735) (lf 85772107743256)) (node (lf 106113677910161) (lf 4362592311) (lf 7584210991) (lf 14362632278))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdbe1b7865106ed 0xd461a8864906b5 0xd6e08d823f07d6 0xd421bbc33906e5) (w 0x144a465c11b047a 0x1a22466c67b0c6a 0xd2a344c68d0c86 0x233e196868d820e)) (q (w 0xd7a468c10702cd 0x8dc14d84090492 0x1aa435886e70df6 0x234e00586a70d5e) (w 0x2356328865b0b6d 0xd8246bc13502cd 0xcb41b048d98c6e 0x2376282851491b7))) (q (q (w 0x237e09f8145003d 0x1f8a470c0ff0695 0x238e45688750406 0x23961c58389103d) (w 0x239e20884170555 0x1bf4056848b0535 0x1b7435686b50d92 0xc000817b0db6)) (q (w 0x1d64391448b800a 0x8440fd87d68d6b 0x1b243ac86f88dbb 0x122424680ad0536) (w 0x1600280010916 0x122e29485271129 0x123640f83851099 0x12341c1838d1039)))) (q (q (q (w 0x1e1c1c0878c891b 0x1b4a246c48d0f16 0x16ea364c6db0eb2 0x2134237866304ba) (w 0x23a6433881f10da 0xe8629a83a102f5 0x14cc056829502f5 0x1b6c00180010996)) (q (w 0x1ac436586d30d5a 0x199c1b9417b8daa 0x15c40bd813a8a67 0x6c4000800300e2) (w 0x14d6196834c82f7 0x1e3228cc5050a31 0x1b2e4728787070e 0x141401480250a2d))) (q (q (w 0x23ae29487d68dab 0x6fa476c66b0d29 0x1e543c687810406 0x2ac0bd86d50916) (w 0x6c40ba812300e2 0x30c060842c8157 0x9428c41758156 0x5ee0ba818b0052)) (q (w 0x1a520c5c5c11145 0x1b4c35686db0742 0xb7416d817b0276 0x5d41d783bf000a) (w 0x1c400180010156 0x81c3d140058362 0x5dc364813a8157 0x146c28b852f0a0a))))) (q (q (q (q (w 0xa401280030002 0x5de328835482eb 0x5ee08b81f102e5 0x10aa1d0c3130555) (w 0xc84222451987fe 0x6c400281748a5f 0x1ae436c400580e2 0x192432b868482eb)) (q (w 0x1ae6123835e8363 0x239441b838d1035 0x1bfc39e87288d93 0xdd236cc29b091e) (w 0xcf41aa46db84b6 0x23be190843c91cb 0x642478c23906a1 0x30401180250a8a))) (q (q (w 0xf8c3434005800a 0x1c020c8c6610047 0x1b22380c29b0d7a 0xdba246c48d0a6a) (w 0x1ed2364c41504b6 0x15c441e48f38ae2 0x81c0b9811711eb 0x1f3c0bd883691ef)) (q (w 0x1b2400f417b91ee 0x1ffc43c882510a6 0x141428b46c98faa 0x81c087817291ef) (w 0x14d447b88670d92 0x840d988f302f6 0x9c014802500d6 0x149c002812300e6)))) (q (q (q (w 0x1c40138025091a 0x1984343417b80e6 0x19d4155448d87de 0x9c01285348d93) (w 0x23e41c2885291f3 0x146247cc073104a 0x20d2060c0c30182 0x2072061c81b070a)) (q (w 0x30e061838b06fe 0x1ed2060c0c102f5 0xa4012852711ee 0xaf41554005800a) (w 0x1064146828b02f7 0x7c12d836f0836 0x20940f88173021e 0x22743ff88790faa))) (q (q (w 0x6cc47b852710a6 0xa4012806b0042 0x14060812300e6 0x23dc29388f8800b) (w 0x9406080050186 0x1a22002c0730052 0x3062b180738bda 0x1e7c061c5c70f2d)) (q (w 0x23ee1a0801e91f3 0x23f612e86650b79 0xdba47fc3ef06a9 0x8e4147490184aa) (w 0x132c24749038626 0x14f436986ad0e46 0x147428d813b0a82 0x1c00180010a56)))))) (q (q (q (q (q (w 0x1e6c2c28029004a 0x160d98071000a 0x219a003c5430f41 0x1f5a356c8950422) (w 0xa2a104c20903e2 0x122a482c2210446 0x14014802511ee 0x242618b828c920f)) (q (w 0xa6a485c63d0a2d 0x97c14646ff8dfe 0x243e2b0848c921b 0x199423988fb06e9) (w 0x1b543c948fb84ba 0x1c400287950a4a 0xc5c3184005920e 0x1f4c00f46d58bde))) (q (q (w 0x5340a187d38f8e 0x237c3ea41438292 0x50e0a187ff10f2 0x1fbc0a4c66706e9) (w 0x23fa0a6c223044a 0xa3246fc3390cc2 0xf2433f48ff8642 0xffc21449078a96)) (q (w 0x244e196834a9223 0x19f248ac66b0cfd 0xffc1af49178cd6 0x246e31e834a9233) (w 0x1d2a48ec1d70f01 0x247e302848f0d6a 0x1bec490c7550d5d 0xfb415549238016)))) (q (q (q (w 0x2484392492587b6 0xd22490c48f0016 0x1d543924927865a 0x6042ad85389253) (w 0xd0c33a865e9257 0x24be196835e925b 0xf761ee83f10555 0x7140df83a70839)) (q (w 0x1aee35e86ba9263 0xaaa35ec33d01e1 0xd5c1aa8419058a 0x2392499c33906ee) (w 0xcfc15548e58226 0x24de08d88de926b 0x24ba49cc66b0cf5 0x42428a493b87fe))) (q (q (w 0xeac220493d8a8a 0xb7c1408268927f 0x250e30b867c9283 0x111422183e511cd) (w 0x48c0b5494583ea 0x25263148848928f 0x14524a5c1010f55 0x1abc005494d8c6a)) (q (w 0xb7c21e46af8d62 0x18f428a46b185ca 0x17da4a8c34d129f 0x254e314862f096e) (w 0x19ea4aac17f0381 0x15c443349578b46 0x256e2bb87d492b3 0xef433f495d8ae2))))) (q (q (q (q (w 0x25862ef862a92bf 0x19ea4b1c12302cd 0x24d41b94965895a 0xd4a49ac22304c6) (w 0x96415549678672 0x25ae0bf81a492d3 0xa6a4b6c1070a69 0x18dc1a549239246)) (q (w 0x257e4af83bd020e 0x19ea37dc6fb0535 0x123a4b7c5150c6a 0xf4c15547258e4a) (w 0xfac1ec82aa92e3 0x25ce43887af07b3 0xd324bac5450a35 0x4043e049779216))) (q (q (w 0x25ee162835492f3 0x252a4bec1070699 0x4b41b2494b820e 0x1aa4353800a92ff) (w 0x1aa60be81c08d4f 0x14524bfc40b12fd 0x8744be49818a8a 0x7fc21d49838432)) (q (w 0x261e19f83a8930b 0x227a4a0c2231281 0x15c444e49898ae2 0x263619683629317) (w 0x5b24c7c63d0a41 0x27406c49918206 0xd2c31b867e9327 0x265e18e80d8932b)))) (q (q (q (w 0x3c24ccc5711049 0x97440f499b82fa 0x4241a5499d909a 0x3ac0df499f8792) (w 0x268e1fe892e9343 0x26962f283c70cf9 0x1ad624786b50e6d 0x2f24d3c2e701a9)) (q (w 0xf7c4b849a985ce 0x197e287865e92e3 0x26ae1e485510cfd 0x12de31784b70c51) (w 0x23724d6c1010f59 0x26c608089af8aa2 0x1a1432b82bd06a5 0x154428a49b38586))) (q (q (w 0x26de05980da936b 0xf961ea83e50555 0xa7c19d824106a5 0x133e267860e9373) (w 0xf924ddc5511229 0x26f622184450826 0x10fc222831b11cd 0x27062f0867c937f)) (q (w 0x239a4e1c57f0fc5 0x271621f84450632 0x1a1c4e3c65706a9 0x144c28b853b01e6) (w 0x104c18d82aa9393 0x272e21f8445081e 0xea24e6c26306e1 0xe41a849cf82fe))))))) (q (q (q (q (q (q (w 0x5fc0d149d1806e 0x5ee170817a93a7 0x18ba4eac6630b7d 0x1aec00549d789f6) (w 0x276633185ba8d77 0x22d24edc30f12e1 0xdd24eec5cb0b92 0x104c4b849df84ce)) (q (w 0x7124f0c4450886 0x2bc06d49e38166 0x279e1d1841e93cb 0xce41bb82e506e9) (w 0x192c33a82ab05cb 0x273633289cc93d3 0x279e1bb82e513cd 0xdba4bdc97b06ad))) (q (q (w 0x24cc4f349eb85be 0x24ce19c835505ca 0x3524f3c0b509a5 0x110a4f6c05b00be) (w 0xaaa4f7c20311ce 0x110a4f8c3e707ae 0x10aa4f5c41313d6 0x24a438b49f3880a)) (q (w 0x272a494c461091e 0x11124edc9e113b6 0x9024f0c3df0636 0x26a24fac03d058e) (w 0x8844fa49a980be 0x18462ec861093eb 0x165a23cc45308f1 0x1144231459788ae)))) (q (q (q (w 0x9a6111826888c7 0x9aa136c22304d9 0x1764307426b8446 0x17d62eb85f48c1f) (w 0x9022fbc5d70bed 0x88412142418442 0x91611082448487 0x133a0bdc22102f5)) (q (w 0x173c2f544cf8bb2 0x94e10d82528bd7 0x118219bc21d066d 0x112c23444618892) (w 0x18162e8860488d3 0x8da2cac5d30b29 0x21448642378432 0x240e1c38902921b))) (q (q (w 0x26ca4b9c7f312e5 0x199449a49b387da 0xa9e15389b8926b 0x23ea4dcc1ff1389) (w 0x19844e448fb88a6 0x86610c88d2938b 0x2a35bc6b70015 0x1acc00546ab8d56)) (q (w 0x1ace37b829a8017 0xa6a37bc6f90535 0x1c2419b429b8dfa 0x1be6390848e866f) (w 0x123a37ec723091d 0x1ca424747098e4e 0x123e395848e8e43 0x1652391c73f0b29))))) (q (q (q (q (w 0x1d042ca47278e86 0x1b463ab86d08b2b 0x1aca377c7570ddd 0x1d5c37c46b38eae) (w 0x1aae3ac86aa8df3 0x1bf237bc7590ded 0x1d5436046fd8eb2 0x1b3e3aa86ce8d83)) (q (w 0x1bca374c7550dd1 0x1d5438b46f38eaa 0x1c763aa871c8e2f 0x2a391c7550e45) (w 0x1d3c14d400b8e9e 0x1c263a787088537 0x1b8a361c73d0d85 0x1cf438c46e38e7a))) (q (q (w 0x1ca639e873a8e33 0x1c8235bc73d0d6d 0x1c4c36647218e7a 0x1bb638986ec8d9b) (w 0x1b1236fc7130dbd 0x1c4c36346c58e26 0x1b9638986e48d8f 0x7a24cc499003d)) (q (w 0x114400f445588aa 0x1c4e3fb801e88a3 0x7a395c88b003d 0x114c00f4447888e) (w 0x115e22b801e88a7 0x7a249c493003d 0x208c00f449f893e 0x1cf6440801e8e77)))) (q (q (q (w 0x7a39fc865003d 0x223c00f47419126 0x1d3e43c801e8e87 0x7a3aac851003d) (w 0x1e4400f4757910a 0x1e4643e801e8eb3 0x7a3fbc83b003d 0x1ecc00f476d8eda)) (q (w 0x7600e84a2803f 0x128a3d9c7fb0945 0x6425140138026 0x128e40887b28033) (w 0x1c4a2cbc2270b2d 0x203c3954713842e 0x111e3fc84468e57 0x1c9a22bc22708ad))) (q (q (w 0x87c2ca4727843e 0x1c8e10f87228b2b 0x1cf239dc7e70e75 0x1fcc39f473d900e) (w 0x1d0640c87408e7f 0x1d3a3a1c8150e85 0x1fbc3aa474f8ffe 0x1d5e40587568eab)) (q (w 0x1e423acc7850eb1 0x1fac3fb47919006 0x1d863b0876c8f67 0x26ca00fc7a7003d) (w 0x24d41b7476d8cc2 0xcc419789228fef 0xd3c1a5822d0ff7 0x20ee33285ba9047)))))) (q (q (q (q (q (w 0xaf4122485184ba 0x219612f890d0516 0x198419c823d06ad 0x21f62e3884090f3) (w 0x171c42f48819092 0x2322445c857110b 0x22f2447c8b70b8e 0x16da449c5c10b8e)) (q (w 0x104c22148d384ba 0x5744f683749247 0x17e434a49358cce 0x16fe32986690b7e) (w 0xcec334c04106a5 0x27d40d442a7854e 0x142428389209367 0x1514080851a9243))) (q (q (w 0x27b6485834a9393 0x1a2434382c30d91 0xcec15383548d93 0xc6418682aa854f) (w 0x27e609386ae93ef 0x135e26b84db091d 0xd642fa86570d15 0x6a44fa809d013e)) (q (w 0x143449549fb8cc2 0x54c078492b8ce6 0x5f419e89fd8a1e 0x40428a49ff8226) (w 0x1f640ff87729403 0x4f400586d69407 0x1d9c10587ac940b 0x28260b18360940f)))) (q (q (q (w 0x1aea505c4ad0a35 0x5ac08280f90262 0x3e40b34a0d82da 0x1bc35d4a0f824e) (w 0x28365078a0d00ea 0x49c507c33506c1 0x56c20a83729423 0x284e333833906f6)) (q (w 0x285607c812502cd 0xd8250bc4bd0be9 0x4b40b34a198c7a 0x287633a86869437) (w 0x287e1e8829b0e1d 0x1eba15ec2bd0481 0x1ada510c76903e6 0x7439f40f581ea))) (q (q (w 0xd7a511c0130032 0x22406e4a258c6e 0x1fc4f24a278136 0x28a629d851493cb) (w 0x352515c37b0875 0x215a516c0af013a 0x28aa517c86b1426 0x136c2c54a2b882a)) (q (w 0x1bc095816a9463 0x27e609889f89467 0x1d7a51ac15b0f9d 0xd8251bc20b03ea) (w 0x150c2c54a39825a 0x175433e88c49477 0x19ac4e04a3d8b9e 0x290638583cc947f))))) (q (q (q (q (w 0x175433d4a438df2 0x291e199863e948b 0xedc524c66f0cfd 0x292e2f08938876f) (w 0x293616982d50d29 0x293e22684490a25 0xd441ac83390725 0xb445128a4c94a3)) (q (w 0x1be43964a2585a6 0xb441b244e389c6 0x173c522472d85a6 0x294e1588680948b) (w 0x5b2524c3b11491 0x248252ac075020a 0x293c28a851b08b6 0xf8c1f087c294af))) (q (q (w 0x276623789d894b3 0xdec33083e312cd 0x1c9407c86ae94b7 0x297e2f788e694bb) (w 0x29861ac86570d0d 0x2982531c66107c6 0x11bc2da4a618cc2 0x299e27f848294cb)) (q (w 0x1452022c04508a1 0x1cf2534c0f901ca 0x29ae009801d0032 0x10aa529c2b314a5) (w 0x7d40c34a6d8806 0x9040d381a9001e 0x17bc33a867313ea 0x1a64344848d14c6)))) (q (q (q (w 0x1dec10589fa830f 0x26cc5284241830e 0x116110804493f7 0x288a537c15b06f1) (w 0x10042154a2390e2 0x19c633886948803 0x2332538c01d08a5 0x17aa539c4a70952)) (q (w 0x181253ac7210e8e 0x279439e47538ea6 0x18c253bc4ff144e 0x150c351867b0bbe) (w 0x29e62c286770cd6 0x27ec0f985770fb1 0x29e445b866107de 0x5b407981010f72))) (q (q (w 0x9ec17f877309fe 0x2774137816105e2 0x1b624fdc5c910d6 0x15cc33d858b0952) (w 0x15b433585430782 0xaac33a89ce94f3 0x201c3dc8a1f055a 0xeac40288b11166)) (q (w 0x29a45024a7b916e 0x4040b6816700de 0x98c53c8a7b0a8a 0x295419c815b06f2) (w 0xfe42018857085a 0x10ac3ec83f507fe 0x22c41a289fb13e6 0x22bc331887f100a)))))))) (q (q (q (q (q (q (q (w 0x27ee2e4886b0b8a 0x1f644ff81f314ed 0x5b408085770f72 0xbc413d82ff0ee6) (w 0x29ea13dc5c913ba 0x148c13185031402 0xce40ad8a7906f2 0xfe42018857085a)) (q (w 0x10ac3ec83f507fe 0x27ec29d827b13e6 0x2014458834510d6 0x22bc237866310fe) (w 0xaaa13dc5c90b8a 0x17bc39e85bb04ca 0x46c08986530cea 0x1a640c3848d0d12))) (q (q (w 0x151445b8a590f72 0x61e45988070a86 0x3cc08082410f71 0x129c45b851b07c6) (w 0x28342478a7309ba 0x13142bb87d9145e 0x9bc0c3856d0b16 0x198c43f88051162)) (q (w 0x18c20c3c42108de 0xc94120c44114be 0x1dcc50183e30d32 0x123c53984dd116e) (w 0x13543ec8a2f141a 0x15b42c584c50aee 0x9ec21081870a76 0x22cc40389dd0b96)))) (q (q (q (w 0x22bc43f88051162 0x29da0c3c5c90b8a 0x1f643b989ff064a 0x74c0f387b910d6) (w 0x61c0e481dd03d2 0x1bfa0c3c9dd0b92 0x16da132c2f305f2 0x1d3a13dc60904c6)) (q (w 0x227400e80130032 0x27ee2e4889693e7 0x141c2894187830e 0x13e02780c69403) (w 0x31e19281ff0881 0xc9427f81ff0481 0xba415542418d32 0x194c33a85bb0b6a))) (q (q (w 0x280e34486870bde 0x16f2506c5770fc5 0x29543574a2f8c12 0x1c82519ca33142a) (w 0x1c9252ac5730ada 0x16f252cc5730ada 0x298252fc60708da 0x13742c54a6987de)) (q (w 0xaaa53cc54114ef 0xd4a53dc31b061e 0x10f253ec2250442 0x19642dd4a7f94f6) (w 0x11c45384a818a46 0xba41344a7188d6 0x165a174c5bb0b6a 0x19a41aa45978bb6))))) (q (q (q (q (w 0xc4405980d88cd3 0x2a1609687d49507 0x183a53fc2a714fd 0xbd42004a87899a) (w 0x2a2608089b48803 0x17ac23087190e8d 0x145415d80311517 0x179c22d88cc951b)) (q (w 0x2a3e262858a919b 0xfec548c24f06bd 0x27e412883629527 0x94637f86fb0d6e) (w 0x2a5606d803501b1 0xdc254bc2fb0859 0x16143514a9984aa 0x117c082851a9537))) (q (q (w 0x2a7e1de867c953b 0x12562b584950ad1 0x36406d80350151 0x12fc0ce80a8806b) (w 0x35c06d82c10076 0x2a634b86828077 0xf5c4f88a7b1245 0x19944ef419d9396)) (q (w 0x15a62bb87c88583 0x15ae41485c71061 0x11820cec6990339 0x209a38ac6a70e2a) (w 0x199413549cb8ae2 0x140c291426b85ce 0x277e089873a85cf 0x26e41ea89f71289)))) (q (q (q (w 0x7fc4fb843a87ab 0x15dc50987c89373 0x13ec3184aa19332 0x277e08d89de9547) (w 0x294e1e08a530859 0x14c629685310a29 0x2a9610d821d06bd 0x112c553c1350a41)) (q (w 0x171c43f4aa9889a 0x1a7410789da9557 0x150c2a8887b0f62 0x144c1bd88890ff2) (w 0x2ab64488449089a 0x112422681070a2d 0x2abc5568838955f 0x1a641f189c4955b))) (q (q (w 0x1124226837b155a 0x21fa4e2caaf1072 0x1a2411485df0b52 0x113c224869914c2) (w 0x14be1c3852e94c3 0x22442a1852510f5 0x4043d883e114c2 0x293c28b853b01e6)) (q (w 0x27144278aa910ee 0x20e4224844d111a 0xffc1b049c5955e 0x2ab6335863e94c3) (w 0x59a558c543149d 0x2ab2559c1dd01fe 0x7a40b34ab5865a 0x2ae62b8887a956f)))))) (q (q (q (q (q (w 0x21da4a1c9430d29 0x149443b4abb8a4e 0x2afe0f18910957b 0x2b0634b85010b21) (w 0x213c3c78aa91579 0x2b1623685b49587 0x113c226839b148d 0x21ec2b88aba8737)) (q (w 0x29963318a649577 0x21fa55dc5291575 0x2abc3c74ac78b82 0x2aec5614ac99576) (w 0xe6c1588a1e9587 0xe6e2158429144a 0xc12565c32d1471 0xcb431f4acd8e0a))) (q (q (w 0x2b2e2058aca959f 0x10aa568c20f0b21 0x293a569c3fd03ae 0xc8c3174a4f8a76) (w 0x2b5e123836495ab 0xd2a56cc8e70875 0x2b1c4414adb8792 0x2b7e558889095bb)) (q (w 0xffc44387f50735 0x1fd61968ada8737 0x10a256dc5fb11d9 0xc843184ae183a2) (w 0x2b9603b816c95c7 0x1ec43b58ae78202 0x2ba60e481f70402 0x16f2575c3ff084d)))) (q (q (q (w 0x2982576c66308de 0x2bbe09a8a61865a 0x2ae24d5c66b1355 0x27c06e4af19586) (w 0x184c4e24af389f2 0x7a44e4839a95eb 0x21ec4278ab10892 0x218a1cdcaaf1586)) (q (w 0x18ba1cdc39b15ea 0x189a427c60b09ce 0x26c0cf4ab18bbe 0xe6c555888c9587) (w 0x2aae0f184288737 0x21dc1cd85270f1d 0xd041ba439b95e2 0x2bd612e828a95e3))) (q (q (w 0xdd257bc66706f1 0xcac1a54af984ba 0x2bf617682aa95f7 0xbfc0d4809d0ed5) (w 0x1ec42158a4f07d6 0x2ba4079810102c6 0x15c4155887b11ee 0xfd420d84191042)) (q (w 0x1fe41ba837906fa 0x2aec3c784491112 0x2b2441c833910ee 0xe6c56388830cca) (w 0x28415542ff8246 0x6a40be817f088e 0x1ec452783d90346 0x23dc57480f30202))))) (q (q (q (q (w 0x112444487f90a56 0x208443b8abb0f1e 0xbfc12e826304ce 0x220c56488390736) (w 0x60c1d442ff958e 0x112c17f85208753 0x148217fc877089a 0x21dc17f87d1025e)) (q (w 0x2aec3c7844d0896 0x21ec46f8ade85ff 0x1724410852506fa 0x2abc41c82ff0736) (w 0x145c08087b101e6 0x2aec3c7844d0892 0x171c4e242ff90fe 0x218c43f8abb0f1e))) (q (q (w 0xe8c1b842ff85fe 0xf644b883f30c82 0xce41a88357057e 0x183e171860e87e7) (w 0xa321d0c3070741 0xdc23b5c2590616 0x141429047f98cca 0x10e021846290c7)) (q (w 0x2716257852d091d 0x293e20384090db1 0x1d7a4f3c4e913cd 0x2472557c1eb03ae) (w 0x1a64344491d83d2 0x42c35d4ac787d2 0x743ac4adf81f6 0x2ba63ce80130032)))) (q (q (q (w 0x6124d0c0e91341 0xe8c1554aff874e 0x2c0634386830592 0x19f401786bb1389) (w 0xbe1a4867f0696 0x241a3fdc7fb0695 0x24c0b949078cd6 0x194c1f486849607)) (q (w 0xadc3404b058c8a 0x14821a4c3c70692 0x2c1e09c836300aa 0x1b6a584c5c11009) (w 0x46443c46db82ba 0x5043894b0b86fa 0x2c244044b0d8296 0x2022587c6651613))) (q (q (w 0x22c57a8b118b82 0xdf44028b0d047a 0xdd412e8b10961b 0x2c3c4028339161a) (w 0x191c0784b0d86fa 0x2c4612e8b0881e3 0x2c4e1be833906ea 0x2c5611e80370515)) (q (w 0x1ff458bc57f0f89 0x2c54389815d02ae 0xdae074837d06d6 0x204a58ac1db02cd) (w 0x2c543f883210b86 0x46c01b87a5051e 0x9743898809047a 0x3a41b5837100c6))))))) (q (q (q (q (q (q (w 0xdf419c8b130246 0x2c3c0798b0d0f06 0x20262828aac86d7 0x87c10e8661102e) (w 0x205c4dd87a4955b 0x203410b892507b2 0x55c3894b0d8756 0x95420d836f02a2)) (q (w 0xd541ab823d161a 0xdac1be8339155a 0x8f41434aad962e 0xdc40aa82e10e26) (w 0xdf436d825505ca 0xa1a586c3390cce 0x1c4c11e887907e6 0x203410b837502aa))) (q (q (w 0x199c1be86db06d6 0x1ff45888b0d0672 0x13ec315436b955a 0x87c10e880887e7) (w 0x1f942e488048e27 0x86c48c436b86d6 0xdac3f68809843a 0x15742fa8684955b)) (q (w 0x2c3e48c87f0961b 0x1fb410e821b0d36 0x2bf43174b1186d6 0xe8427d85ef087a) (w 0x171c3f28813070e 0x1a2440682170b92 0x1984011867507c6 0x201455687f11622)))) (q (q (q (w 0x80c50d87c48047 0x1f94409852f0392 0x40440285c90b8e 0xf8c01185610f4a) (w 0xdac3f68aad0fe2 0x8e58885290f06 0x10fa3d2c5711001 0x61c3f247c583f6)) (q (w 0x1fb41ff87f1070e 0x8c400878306d6 0x8e1b587ed154a 0x1e0c011813506c5) (w 0xdac3f6821d0436 0x8c1c48b0e8047 0xdac3f6821d0436 0x10f41908a7e8047))) (q (q (w 0x1984406821707c6 0xfd455240238046 0x1fb440487f10046 0x171c402402386d6) (w 0x8e01182179026 0x23523f2c239050d 0x1a6410b42e385c6 0x2ab43f840238046)) (q (w 0x150c46e40238046 0x1fc612c8a2e842f 0x140c400c1230a45 0x19ac31f8363100b) (w 0x205c10f821d0436 0xdac3f686630046 0x1c4c40b421b88de 0x8e10d87fd0046))))) (q (q (q (q (w 0x5b210dc1fb15b1 0x8c584421d83b2 0x97c23985ba8047 0xdae19f8370843f) (w 0x1c4e01189830fd1 0x1c4e38985290f05 0xb2e26082cb0be9 0x1e92260c09702e5)) (q (w 0x150451847138e26 0x1fb62b086868f4b 0x26da3e2c38d0f89 0x133430848098612) (w 0x18c2266c6290c62 0x30227ac5ed09ea 0x260c3c1480d87d2 0x1fa438987fd0a4e))) (q (q (w 0x2aec3c740238046 0x165622785948e27 0x1c9a391c44f0e45 0x12e4021444f889e) (w 0x1c9e55487128087 0x21e23c1c6991019 0x199c36d478f86fa 0x1fa62e789c48db7)) (q (w 0x10023fec54d1199 0xdec4ed440183aa 0x204e0068864901b 0x4822dfc64b0b7d) (w 0x16f2007c11d001e 0x204a08ec5b90c9a 0x15345394121810a 0x17142e488ae8b73)))) (q (q (q (w 0x1dcc2e087748b7b 0x204e11785348c9b 0x123a40bc23914b5 0x3d2432c53d0a82) (w 0x213207ac02301fa 0xb2c0d440fd946a 0x8d41a642cb8d12 0x1c560118714846b)) (q (w 0x21e62f7831d0c61 0x1232466c57110d1 0x1642246c6730ab6 0xe641af498389f6) (w 0x4d40b449b7872e 0x276e4598a6a938b 0x28be2f783ed0d11 0x7140e381f10309))) (q (q (w 0x15344b285129463 0x296e2b0868a946b 0x2a5a535c3c10cfd 0x14c09d4a7383ca) (w 0x6fa09dc36106be 0x236434a4a7f8402 0x2a5e38f846891b3 0x8c2bc857d0db1)) (q (w 0x1a36197868c954b 0x2aa627b84ed0025 0x1a9a411c0231045 0x8c00546a78046) (w 0x1aae01186aa8017 0x1aea490c0231241 0x8c35746bb8046 0x1ade01186b68d5f)))))) (q (q (q (q (q (w 0x1c0237fc0230dfd 0x8c37d47018046 0x1ace01186b28df7 0xa6a37bc0230ded) (w 0x8c52b429b8046 0x28160118a0494af 0x99236cc0230db1 0x8c50f42658046)) (q (w 0x28ce0118a32943f 0x27e252ec02314b9 0x8c12849f98046 0x293e0118a4e84a3) (w 0xba3fdc0230ff5 0x8c56f402f8046 0x2ab62028ae08047 0x1bd635b86f504a5))) (q (q (w 0x2aee42b85c110b1 0x1b6256cc6b70dfd 0x209256fc4e305f6 0x18aa570c897045e) (w 0x9541554afd8c22 0x192c32b867506ea 0x1e435386be8caf 0x4c00c87908d7f)) (q (w 0x189a584c8a9003a 0x123a587c5ed09e2 0x156c5744b118d76 0xcf43ac4b138ac6) (w 0x24ba58bc35313a2 0x159a127c24f0812 0x2c6634286890ce6 0xa1a58dc22f0699)))) (q (q (q (w 0x25a258ec28d0072 0x2c7e08e89698446 0x1102590c37f05c9 0x24ba591c2c90586) (w 0x293c36c88ed05b2 0xf1c1da854d0a7e 0x2c9e16a8604964b 0xd8257cc66515f1)) (q (w 0x20ba594c32d026a 0x171c2e488c30642 0x19944694b2b9166 0x2cb6232811c91a7) (w 0x1c76392871d08d1 0x127424b85c113b5 0x41c0b444978942 0x17962f286d8893b))) (q (q (w 0x2a5a597c13510c5 0x18f45534a978d76 0x142c31f4b3186c6 0x45608a81729667) (w 0x54031805f1461 0x2cd6237889c9463 0x10ac3ef81c91261 0xffc2bf806300be)) (q (w 0x198c42e8269113a 0x176c2da811d0cca 0x2cac2ec887105e2 0x1844984063854a) (w 0x2cbc3ce406180ca 0x198c42e889d0a52 0x9f2032c4650cca 0x41403a85170066))))) (q (q (q (q (w 0x15f42bc848f0d76 0x218c51a81290266 0x1734294879d0a0a 0x2cd4232866b1112) (w 0x18c03285b7048e 0x14043138697118e 0xbc42ed85d70bb2 0xa841938329105e)) (q (w 0x262a032cb2b054a 0x18c03288a908de 0x1962628b1080c7 0x227213ec2f115d5) (w 0x176c2ec857114ca 0x176446942a19152 0x46c0c243278bb6 0x7042da80eb08a6))) (q (q (w 0xd441a987df0c82 0xcac0e48123035a 0x246421583650756 0x9fc20e83ff15d6) (w 0x1764123825f0502 0x128415482a51022 0xd7403182f10bb6 0x2a9a075cb2b10e2)) (q (w 0x1e720c2c1351432 0x22741ff81850a52 0x16dc08e866308ca 0xa842ed85d901d6) (w 0x296a075cb2b10e2 0x231c3df85b70c82 0xeac1de83bb048e 0x17642ee8427125e)))) (q (q (q (w 0x21c417885db0bae 0xa8407588471656 0x3ae595887107fe 0xa8620281d10855) (w 0x18c075832710b9 0x3ae0a3836e80c7 0xce41b842a5870a 0xeb41dc87008553)) (q (w 0xfd40918378864f 0x12860f4842a8653 0x19ea2e6c6e90df5 0x14c22eec66d0a7e) (w 0x125c45d462781e6 0x3aa031c063092f 0x3dc12847bf87ea 0x27e437d47df8206))) (q (q (w 0x175c2ec86289023 0x28ea417c8c300c6 0x135427f877903ce 0x175c2ec80630c56) (w 0x1a64463869d1152 0x18fa3bcc8c310e2 0x49c10c484781ca 0x1de441742198262)) (q (w 0x108454d47798f3a 0x1acc3a2479d8cee 0x2176083834e905f 0x22a2438c57d091d) (w 0x175c2ec879d07e6 0x18a43bc88c300c6 0x230c03185d70bb2 0x176c532849687e7))))))))) (q (q (q (q (q (q (q (q (w 0x125e2b8889d0bb2 0x231c46186971152 0x176446183f30c52 0x19c2031c0630bae) (w 0x92c35743f387f2 0x4cc35d424b8df6 0x116447b45d78252 0x176e1c084428bb3)) (q (w 0x2cc23bcc9f906c1 0x1e7609a804d0096 0x5e2444c4fd0b21 0x1bdc3784179873e) (w 0xfe437f439f84a6 0x10542ed489d8806 0x18c2e388b28bb7 0x22ce2828a3480c7))) (q (q (w 0x22a2316c5010c59 0x29da031c0630a52 0x2c36b45478a8e 0xd044cd400b8276) (w 0x18e24b80628daf 0x125e037813302d1 0x22a6215818d084d 0x109a45dc04910c5)) (q (w 0xe7619b839d0732 0x1fb634b83ef0fd9 0x230e34b856114d1 0x1cce38487330aa9) (w 0x36c26880af08f1 0x13ec29544798906 0x122423444d18906 0x76c38f87350aaa)))) (q (q (q (w 0x5a40b681330bae 0x147423284d100d6 0x19b433f446982c2 0x17a433e466d8a7e) (w 0x1be03781688e3f 0x7640e7817901cd 0x1aec03c8a11066a 0x1e7424786df0d8a)) (q (w 0x271429884ab08be 0x131c28a851711ae 0x39e09a8505154e 0x1a6c2b089830595) (w 0x19bc33e4179841e 0x7d410787d68597 0x1b7e1ff86948d8b 0x24a2463c0290e29))) (q (q (w 0x14840b484c70052 0x262e014816c91a7 0x145c255853111a5 0xd92469c5050a2a) (w 0x266e46c85b18b62 0x28662638a9707fe 0x21ba52dc679069d 0x173c2ea8a69953e)) (q (w 0xf3c14d870e94ef 0x2a6e35b83368537 0x21c20bcc3e902f1 0xd3a438c5d70af2) (w 0x1c7a588c3b90466 0xec4165471f8782 0xf8c34d84448597 0x27a603189e89657))))) (q (q (q (q (w 0xaaa597c2670b75 0xdd420784130446 0x18fa598c06306e6 0x2caa59ac5d50ba6) (w 0x231259bc3890422 0xd3a59cc5cf1272 0x1a259dc22b0772 0x1c842ca4b3d815e)) (q (w 0x153429f87248b2b 0x228c2b087b8967f 0x145c25587149683 0xb6c0564b438a2a) (w 0x2d161c4835085b7 0x21a20fec1fd0f45 0xdc25a3c6970d32 0x1e425a4c2250446))) (q (q (w 0x1c643754b4b8296 0x17c1354b4d88c2 0x9ae348863e80bf 0xaaa09bc137141d) (w 0x18c47342ab80c6 0x1fde03187f68d23 0x254a473c0631289 0x18c1ee494580c6)) (q (w 0xf6603183d887bb 0xf924a9c06312e1 0x18c4de43e580c6 0x26f603189be92e3) (w 0x5ea406c0631019 0x18c4f7417b80c6 0x27be03189f0937f 0x24ca492c0631249)))) (q (q (q (w 0x18c009493380c6 0x1b2603186c88027 0x624f8c06313ed 0x18c00e401980c6) (w 0x9060318240803b 0x29ea4fbc0631405 0x18c0ce4a0380c6 0x283e0318a70833b)) (q (w 0xf524dcc0631371 0x18c58043d580c6 0xe8603183a094e3 0x86a53dc0631551) (w 0x18c58f421b80c6 0x25a603189689553 0x162a031c0630cad 0x5045a54657894e))) (q (q (w 0x19be3378a469603 0x1b743ca82030f01 0x291e34e880c8dbb 0x71258fc0130f65) (w 0x10541b7837300be 0x1bfa02fc339028e 0x1acc5204b4b87f6 0x4c00e87549483)) (q (w 0x7400c8756969f 0x7d43e04b518026 0x7d43ae4b5390e6 0x176a510ca2103fe) (w 0x83c2974b558642 0x25cc1a84b5787c2 0x2c1a4b9c0f30202 0x2d660118b07865a)))))) (q (q (q (q (q (w 0x1b143db82030f45 0x7400c8b1e8d8b 0x20fc0bc894a963f 0xe8421d4b5b81e6) (w 0xf5c1d04b5d8d22 0x4c00e873a96bf 0x2d8e1d0844296c3 0x2c32055c1fb0155)) (q (w 0x1db41d086c90cea 0xf8c595852f060e 0x103c1d04b0d8cc2 0x248a5b2c445087e) (w 0x2d941eb89ef0742 0x5de32081769247 0x2d9e41a81070f15 0x2da63c081070f95))) (q (q (w 0x1bfa5acc50516b1 0x1d725b5c3ad0772 0x8841ab4b6d83ca 0x41c4244b6f844a) (w 0x4243c44b718f3e 0x1e5a5b9c94b0efe 0x1d525bac841020e 0x1d525bbc01b0022)) (q (w 0x5fc0be82ab0142 0x2dde5bb81a90346 0x7f610481fd0f6d 0xa32104c6b90511) (w 0x1b40b546b98646 0xc2c18b82aa96f3 0x39c09a88d296f7 0x2df60bf82aa81cf)))) (q (q (q (w 0xf740d481a3013a 0x2e0610187cc96ff 0x106620d84190555 0x288a2edcb5f0bb5) (w 0x2dc0344b5f8ab6 0x26b43c5406984ae 0x44c08d8758816f 0xcc5a142578efe)) (q (w 0x2e0e06581ec935b 0x2d3a5b0c01916c1 0x103c1554b4f8032 0x2e1e19c8af8970b) (w 0xfee1fd82f70855 0xb3c1ee89d30555 0x2be432d885093a7 0x2e2e16b82529713))) (q (q (w 0x1fe25c6c8510ead 0x1740e04b8f84ba 0x5fc5ae4b918386 0x2d743488b9096bb) (w 0x2e4e5ae81a29723 0x1ecc30680a30025 0x6040be82ab1552 0x1fac0d481a302fe)) (q (w 0x12fc18f80a68147 0x1a445c9819f0876 0x2e0442a460d96ba 0x2c3634d8b0c96bb) (w 0x2d925adcb5b0f11 0x271c0c845db8bb6 0x176a0c8c66107c6 0x2d5a2edc69b0406))))) (q (q (q (q (w 0x5140b949c78d3a 0xc4c3484b578102 0x1f163e284451703 0x2c325c2c4131709) (w 0x2a62586c66114fa 0xd5c1ec84190c82 0xce411e88cb06b6 0x5440ab87909533)) (q (w 0x3e408286ba9727 0x2e3622b8b8c972b 0x443c78a990f85 0x22dc46f87b89533) (w 0x2e662ff8694972f 0x109a152c4190549 0x16425cdc695164e 0xaaa5cec69709d6))) (q (q (w 0x21d24aac41912aa 0x109a5cfc69d0d2e 0x2e7c5aa4ba1949a 0x161446487e311c6) (w 0x2c74122828691c7 0x23ee47d8b88973f 0x8da5d1c4e70c21 0x2e9e1a58ba5856a)) (q (w 0x2ea615c82b10195 0xf925d5ca030881 0x25c65b28971060e 0x1e525d6c4590905) (w 0x133a5d7c7b70202 0x2be446a836f05da 0x2902267c25d1712 0x12ac39948d58576)))) (q (q (q (w 0x1ae604a86b88e67 0xf8446588f10c19 0x23c630485b68c1b 0x44c0be80f106a9) (w 0x1f451640f1867a 0x45c1ec8350945b 0x2ece5ca848e9763 0x120a5dac055152d)) (q (w 0x8e41554bb788c6 0x2ee61aa83510676 0xc545164bbb87b2 0x2ef62328aa6945b) (w 0x722f2c5e30bc9 0x1a525dfc5590abe 0x12c35f4bc185b2 0x25c610789709787))) (q (q (w 0x2c7a5e2c5510f6d 0x2e825e3c5570aba 0x17e408e4ba18806 0x2f2e01989ec9793) (w 0x14841b184c71769 0x91c1b14bb58a0a 0x153429f86d8979b 0x16862d08516979f)) (q (w 0xdaa417c82f0bd5 0xde21b5c3a1086e 0x13c431844378836 0x25c61c0897097a3) (w 0x2f4e1108223050d 0x8da5e4c4651791 0x2f561a5834d0772 0x14522e6c5cd046d))))))) (q (q (q (q (q (q (w 0x1cca5ebc5170e66 0xfdc5a547338afa 0xf5c3488b629697 0x2d8e0fd87c507ce) (w 0x196c19f88f10555 0x2f66332841906f2 0x26b64f689ad069d 0x14e25edc027069d)) (q (w 0x24fa5eec6870c8e 0xad414d493f87ea 0x10f25f0c39717bf 0xe0419085ef170a) (w 0x11e604a847897c7 0x27de2b083dd13ed 0x10fa5afc56316bd 0x2e0421f4be58d22))) (q (q (w 0x1a425c0c203088a 0x2cae595843f0eda 0x5a25f3c1e715c9 0xcb41b1896d04e2) (w 0x80c5f24271826a 0x11b4303811c97cb 0x2ede02d8bb697d3 0x145a5f5c9cf0555)) (q (w 0x2544044bed8b4a 0x2fbe2b888aa9013 0x18ba5f8c571107d 0x273c5014bf38c0e) (w 0x23408a4bf58882 0x20e0418172811b 0x1e1c08ac5c90f2d 0x1a444f7844097ef)))) (q (q (q (w 0x13ec4eb86d50c12 0x1e042b887950dba 0x1b7619087850afe 0x23e25fcc57f0f01) (w 0x1b763cc8bf70dba 0x17243d48561104d 0x14a44134bfb9682 0x2ffe29488a297fb)) (q (w 0x15c45ff85c917f9 0x1ee25ffc6dd17fb 0x228a600c7a90b92 0x30164138c038b92) (w 0x201a603c62f09f6 0x302e3f38c098b92 0x22aa2b5c9dd0ad5 0xcfc3fc4c0d8a52))) (q (q (w 0x24145b188ea981f 0x15c42bf838d012e 0xa3236ec6dd17fe 0x25c475c9050742) (w 0x16f4415496992d2 0x30462e388a297ff 0x25c4824c139156 0x30562e48840920b)) (q (w 0x305e42085c91035 0x306642485cb1035 0x304a60dc57f0f95 0xe344824c1d8ae2) (w 0x15c445249058f0a 0x1a6c34c8bee983f 0x20ac2e588bc9843 0x30962b888a29847))))) (q (q (q (q (w 0x307634d86991839 0x1d0c613c5c70e79 0x1b7660e86dc9853 0x275a615c571114d) (w 0xe344b44c2d8c12 0x30be2bf87d892d3 0x20a4482838d16c6 0x170c2e08c210f2e)) (q (w 0x261a36ec6dd0b8a 0x176a5b1c17f0cea 0x205c5c245db8702 0x2b241988b42902f) (w 0x298c10789b29687 0x17241378bfb0f72 0x30542b885c91146 0x298e0798101020e))) (q (q (w 0x28a61018a291305 0x15fc53185050fb2 0x22d42e485711146 0x301a531c5cb0b92) (w 0x22d4603ca030c12 0x15c44f783d717fe 0x172c2e28c0914c6 0x1a42531c26f0b92)) (q (w 0x2ffe22084fb0daa 0xc845ae88550f9a 0x2a8c20a87d696bb 0x2d741c08be3087a) (w 0x83c4d988c29813 0x3cc08087a917f6 0x275c45249b3904e 0xaac35882ed11e2)))) (q (q (q (w 0xd5411c865b0676 0x1984079817706a2 0x1ac61c38321087a 0x262e47b898b0e29) (w 0x14144c5854f0a29 0x25b45d288ce8a9f 0x1f2410189bc974b 0x2d6a60ac391104e)) (q (w 0x23da5adc161020e 0x2f1a610c5350b4a 0x80c4eb89830c0e 0x308442187cb107e) (w 0x5841ae8c150642 0x15c45ad857f14c6 0x28a43e44c158b82 0x15c42bf8505104e))) (q (q (w 0x30c41908c089863 0x2d6c2bf8a63182a 0x80c5ff4c098ae2 0x20a445187d90642) (w 0x1f244d98a2897ff 0x72446b4a29904e 0x141451486b10a5e 0x1ac62e085710afe)) (q (w 0x235e2b889b31861 0xe1c5ae88170879 0x302435888d70642 0x15c42bf8a6317fe) (w 0x11743738ba48d63 0x101c52786b311ee 0x25b459482b50812 0x2dc44248c21119e)))))) (q (q (q (q (q (w 0x176c5c0885f070e 0x20c444688ab0fc2 0x298c0b086b11182 0x15e42be85710afe) (w 0x1ac6567884488bb 0x1c9c07385d50ba6 0x176c3ec48178a0a 0x4a42a745db9146)) (q (w 0x23dc22481670266 0xe0449181c90d8a 0x2d6c40b88291116 0x184c2b8857f14c6) (w 0x1ea22a7c45d0b8e 0x234c079810102f2 0x6420bcc82d104e 0xe1c07981011682))) (q (q (w 0x64445880e68323 0x5e609a872702f2 0x5e441485db1115 0x117430985c70a9e) (w 0x5e62b8857f14c6 0x19941c084151691 0x1704610880b0fde 0x2d6c403857f0f8e)) (q (w 0x29f20c8c5710fd6 0x1f9c0c88661070e 0x5e636e8a6302f2 0x15ac415893d180d) (w 0x11762e0881b0f52 0x153e4218c2d107d 0x176e42a8c2d10b1 0x235e1c08255173d)))) (q (q (q (w 0x17042ed8c210a9d 0x3084445454f8ae2 0xe8446b854f1092 0x252c28285c708ba) (w 0x205c46b885688bb 0x27bc22e88290742 0xfa44a583d707ce 0x6443f3445d87c6)) (q (w 0x5e41f18a6308ba 0x170c45741798dba 0x30740bc4191916a 0x11762e4886a82f3) (w 0x5e43c685291199 0x1b760838c208a9f 0x26ce2ab855d1445 0x6d4511867317b9))) (q (q (w 0x26cc34489830bda 0x15fc3e78bd917d2 0x15c443484fb0daa 0x21b436e884d133a) (w 0x207c41b87f30b82 0x21ac2a7817908ba 0x171c43546dd82f2 0x5e436e8a2990e6)) (q (w 0x4bc5ec87ce8dbb 0x288a531c7f30246 0x1a0c1d285ed0a72 0x194c32286590556) (w 0x148423288510fe2 0x13ec4d986d514c6 0x19945f4857110d2 0x153c467884d133a))))) (q (q (q (q (w 0x171c2e0887310da 0x207c41b87f30a0a 0x5e436e83ab08ba 0x120a290c17910d6) (w 0x47431086c90086 0x1cfc239825f121a 0x1dac5dc81190222 0x1fcc3c686cb012e)) (q (w 0x25ca021c81f0cc2 0x18bc140825904fe 0x288c273860717d2 0x4043d7848d0182) (w 0xa062738bf28183 0x288c27885ed0c61 0x19cc33a8b7b0502 0x14ec46e454f8fe6))) (q (q (w 0x198402180c10d0e 0x207c2e0886d0a9e 0x10e0bc85210b92 0x182418589d71199) (w 0x14843f98043124a 0x170443685c9103e 0x28a40bc886b02f2 0x15c45a3404382f2)) (q (w 0x5e402185c710e6 0x30609188628087 0x10c435452186f2 0x584295404382f2) (w 0x153e2f782aa82f3 0x194c33a827b0d12 0x181c56246218d0e 0x1b2e29487968d07)))) (q (q (q (w 0xde236ec1db0f6d 0x91c08e47f3828e 0x19d413d82aa919b 0x10643fb48dd8ca6) (w 0x26ce19786d892e7 0x10da511c53b14e1 0xbdc5b5443784c6 0x10de332843694c7)) (q (w 0x13d2538c37d170d 0x19843f644f58d2e 0x9ee332827a8fdb 0x1c52226c44d1241) (w 0x198c54047158892 0x2a062258a969243 0x2d92463c44b118d 0xe1c5864a978702))) (q (q (w 0x2b3e5b78bba958b 0x2ee2491c3811245 0x11244944a7d94fa 0x1c76225871c9253) (w 0x238a02fc38300bd 0xdf454c48e38842 0x1f160fd87c49533 0xdaa306c3870c19)) (q (w 0x173c2f2436b8872 0x179634c8be28873 0x2e42499cb6f1265 0x1a5c4fb4b0d802e) (w 0x2d063938bb493ef 0x239250cc44b1431 0x231a472c66107de 0xf8c56248c7809a)))))))) (q (q (q (q (q (q (q (w 0x28b60f98a2c958b 0x1f1202fc1fb00bd 0x7d430647c5871a 0x2c360fa8b0c8c1b) (w 0x153a5a4c18f0a35 0x153e34386890cea 0x15dc3c04b5b87ba 0x2d962bf87d696bb)) (q (w 0x278e20c89e312a9 0x9a25bdc22d0699 0x2e065f4828105be 0x118a5c3c3830339) (w 0x7a43bf403f807e 0x2e04009446383c6 0x15c44014b91801a 0x2ed60358482973f))) (q (q (w 0x4043d34bb982d6 0xf6c1534bbb8f0a 0x4043d443db8cc2 0x7dc2c84bdd8f0e) (w 0x13b6276859097c7 0x2a9c1b280551501 0x4dc2828105026a 0x202627f880897e7)) (q (w 0x217c3cf88df12f1 0x4043dd497981e6 0x249453e4bff8f32 0x30260918a70980f) (w 0x1cec60ac5c90e79 0x1f242e487d8983b 0x30ce2e0882a9863 0x22922dec5bd1052)))) (q (q (q (w 0x301261ac8270b8a 0x14742954c378ae2 0x170c2e288308a57 0x119417085209873) (w 0x98c304811d0c5e 0x17245ee45218cca 0x145408087970ac2 0x2fee2c2853b17f6)) (q (w 0x188449284fb0a41 0x14142de866517f6 0x1a5c60583390cc2 0x10c2108393072a) (w 0xe4e5fe856b0a56 0x14ae40e85c910ad 0x25cc0f288790ee5 0x48c25587d91316))) (q (q (w 0x23dc28a857f0252 0x22c43cb849711a6 0x302c28285c916ea 0x13ec34b85bd0726) (w 0x10c60b8ac9186e 0x17bc0fb895490f3 0x1a243d485210246 0xeac1dd832b10c6)) (q (w 0x116c1a7834d08d2 0x30c422c845f0b4a 0x41c2bf88f70a2a 0x2fec43c87871052) (w 0x16ac60585050cee 0x13ec34b85850b7a 0x10c60b8ac9186e 0x18c243ccc370a52))))) (q (q (q (q (w 0x148415585ef0eda 0x302c43c83db0672 0x13ec34b85bd0726 0x14a45fb4879986e) (w 0xffc61b8b2917fb 0x30ee02188790a56 0xd9423286091199 0x28bc09a81850556)) (q (w 0x302c2828bfb17ee 0xffc61b86970b7a 0xf6c02188790a56 0x14a41c98c3b182e) (w 0x15f45f94393986e 0x14ae09a88d307b7 0x218a1c9c3930ad5 0x2144091887988ca))) (q (q (w 0x210a466c25d17b2 0x22925fdc8410b82 0x14a43cc4c378316 0x11a443888629877) (w 0x145422c84ab08be 0x2b24282810711ee 0xa941c2890890e3 0x229c4388795012e)) (q (w 0x9742d585711006 0x16a2152cbf1184a 0x18cc22d85130fd2 0x15f434a8347091e) (w 0x289416c8aeb0af2 0x4dc08580230dea 0xffc49d8c21160e 0x14142b888a710aa)))) (q (q (q (w 0x2fc4612839b0b56 0xa942b88b648047 0xe4c13786770046 0x11a406040238086) (w 0x121c22c845f17b2 0x21c447b8515101e 0x2b242d58505020e 0x13445b985d88183)) (q (w 0x1484232808f13ee 0x191432d886308ae 0x2334091815102ae 0x1b54060878517b2) (w 0x19dc28e84fb0a52 0x97433286970b0a 0x14e2060c0430726 0x17b41558013074a))) (q (q (w 0x1ecc31080a90a42 0x55c322865b0cb2 0x2f6446688dd02a2 0x13ec5f486d5178e) (w 0x199412e80c10fd6 0x2a601186970726 0x306577885b10e1 0x1bd42b081f713a5)) (q (w 0x4dc079810b16e6 0xffc49d8c21160e 0xe4c13785050f16 0x14a43c280430736) (w 0x19dc27d86d50182 0x1a5c2c283930086 0x30605480230b56 0xffc3c483db102d)))))) (q (q (q (q (q (w 0x2a406088350a52 0x16ac021839304de 0x48c46940a98046 0x1b545ba879717b2) (w 0x8c34b84fb0a52 0x2a440388b110fe 0x1b2a060c39304ba 0x30442b83ff1652)) (q (w 0x8c02180a91082 0x15fc3ee88708153 0x3042948bf88183 0x16142d580430cee) (w 0x30bc05480231836 0x170460f40238152 0x30ea054cc250046 0x19dc2e088b910e2))) (q (q (w 0x16140118bfb0086 0x7244c140c18152 0x14ec09981291316 0x23dc28a88d30956) (w 0x22c42948b750f2e 0x2fec56485050182 0x8e05486970046 0x1e62054c661180d)) (q (w 0x237a060c7970b82 0x59a12bc77f04ae 0x2c2c58042a583ca 0x1ae43b882a50f2a) (w 0x9741be80430ae2 0x8c1c98a710246 0x2a443c87f0854b 0x48c15280f316de)))) (q (q (q (w 0xe4c1be8a710cca 0x120a152c0230cc2 0x243423986c90c4a 0x2a408c81110f22) (w 0xe2c04b876b124a 0x1454073853b0f2a 0x229c42a88f708b2 0x9bc28285711006)) (q (w 0xe6c01186610726 0x25c3b543a5854a 0xf6c3ca838b0152 0x15c4401885507fe) (w 0x16ac15283a501e6 0xa9602180230726 0x2ffc08085c1172d 0x30da1d2c0f30182))) (q (q (w 0x288a152c2a50ae2 0x21442df8515044e 0x141443184650fe2 0x199415286970cc2) (w 0x1fe41fa8a710246 0x8c1be825d0672 0x2dbc05444698726 0x11a423280f30fe2)) (q (w 0x29c4332812310c6 0xe4c011837d0cc2 0x249450e82aa8153 0x243c01a44698cc2) (w 0xdbc031850105d6 0x7240f281230c9a 0xa34035816d02d2 0x11a412a830b09ea))))) (q (q (q (q (w 0xd634b8a2f06fa 0x18e40385c11015 0x18c28a853b0069 0x3cc46f83a4806b) (w 0x19dc05480c1006a 0x8c1be82a50a0a 0xa9429480430726 0x11a41858c2c806b)) (q (w 0x2aa45de85da8153 0x16ac151830b0c12 0x203c07387ee8617 0xe4c137830b08d2) (w 0x28bc01a839b0b0a 0x8c28285150a76 0x2a21d2c2a50d2e 0x14ec51783a50f0a))) (q (q (w 0x8c1c985050a2a 0xf6a1d2c2a50d2e 0x10c2b080b707fe 0x8844618bba816f) (w 0xc2c234448781e6 0x161428280b7145e 0xd41c985ab0d2e 0x8c15283a5090e)) (q (w 0xa0417888a8816f 0x15742b08ae90efe 0x1b5405486970aae 0x2dc3c583ff09f6) (w 0x8c1c983a5090e 0xd402182a50d2e 0x39c2e888d88047 0xe4c13780a987fe)))) (q (q (q (w 0x2aec09a80430736 0x2de01180c1006a 0x218c1ed84671431 0x2dc07c810507fe) (w 0x8c0608abb026a 0xa9429480350086 0x25e42e38b968047 0x224c0c8403586fa)) (q (w 0x194c3228686816f 0xeec2bc87328323 0x234c0998129135a 0x145c28a84491162) (w 0x15e42aa42a58a0a 0x2a02185c5d70e6a 0x5a4431804d0afa 0xd3c19883bb0616))) (q (q (w 0xa942d2845f12fa 0x2dc2b885ab0cee 0x145c28a84ab0892 0x1414021802311f2) (w 0xbb45438bb4854b 0x218c232811d02d2 0xce453887f90246 0x1164152888106fa)) (q (w 0xe4c282825d0a2e 0xa9601180b711f2 0xe6c44581350151 0x23e41c9826f054a) (w 0xd2054c0230086 0x404079867706ba 0xd647c81071102 0x2a9c26383ff17e5))))))) (q (q (q (q (q (q (w 0x23e405480351116 0x16ac1c980430a0a 0x304a01ac023016e 0xd401185710a52) (w 0x1ee42e387c08047 0x1f642e387e0806b 0x20542e388068087 0x21242e188428153)) (q (w 0x55c03f8b3c854b 0x1102185c26708e6 0xe4e1f48b5b061e 0xe96112822306e9) (w 0x22742148a630855 0x19941d289728893 0x6e453d80d688cf 0x6860d081b98302))) (q (q (w 0xaaa234c0b50389 0x1794318448785c2 0xca421444d18642 0x2272194c1db162a) (w 0x2bec194452185fa 0x114c42843298776 0x8ec57a45bf88ae 0x5442df83670832)) (q (w 0x7dc0dc45d982ae 0xefc37f41b98136 0x148421645db875e 0xa445b545218852) (w 0xd2a224c4490a42 0x2cb40c24521865e 0x2b5c09a88d90bf2 0x1ae61ff8621826a)))) (q (q (q (w 0x1bc42858b350ded 0xad41cb82530dea 0x244c16b80270f3a 0x14d45948363138a) (w 0x4d41ae839b065a 0xd3c157842c8a17 0x83456046cb8772 0x1cce0a885be8deb)) (q (w 0x9923b5c57f0d89 0x996216842907f2 0x24ba3ccc1f316fd 0x35a3cec4090492) (w 0xe345ab47e9815e 0x29e14f80a68fdf 0x22c214fc7010ea5 0x24143f347538b82))) (q (q (w 0x203e0fd8b86900f 0x244a2a7c9ef0a9d 0x15242c5481581fe 0xbce179842a8a93) (w 0xea40bc0710d75 0x100c179403b816a 0xc4618882aa85e7 0x210e3bf81e10eb5)) (q (w 0x2d2a438c2670ff1 0xbf6216842905fa 0x1cea26dc4db0a91 0x15260f98a2713ca) (w 0x2ee243cc0751321 0x24ca28fc4650a3e 0xfec2ed48a986fe 0x2b8a17ec72105fa))))) (q (q (q (q (w 0x137456643fb8d32 0x1d0a461cadf0dee 0x21aa3a1c085011e 0xca2466c86d0b82) (w 0x2f6c0b6432981fe 0x23ac2078c0e91a7 0x3d607a85da920b 0x3022edc15706f1)) (q (w 0x266c0c249098a52 0x243e2078986830b 0x87a499c31f1309 0x176a10fc6590c9e) (w 0x199415445db84ce 0x1d72154c25d06fa 0x20723aec1e303d6 0x192c46e497387fe))) (q (q (w 0xc244d3828491bb 0x4404d823d1762 0x8161c58091040a 0x226a4bcca691089) (w 0x1a7456849858a4a 0x1f740ad8372930f 0x175434a857707ea 0x20b24c5c6670ba2)) (q (w 0x226c4c5837d030e 0x266e453879b0672 0x269e41685c91161 0x271612e87531171) (w 0x18fc01385091409 0x271457b832b069a 0x7a40b3816d0092 0x221c2e9838110de)))) (q (q (q (w 0x17442ea869507ea 0x15dc3ee815b020e 0x266c4d3879b108a 0x226c2938985114e) (w 0x11942d9488790b6 0x91c12e85231172 0x221c4c5836f0cba 0xfd433385d3134e)) (q (w 0x56c2e885d50d2a 0x261445385770fba 0x14522d9c89b10b6 0x924125465d9236) (w 0x92e34e8b548493 0x16dc2da806704d1 0x26fc1e98a0284d3 0x227a443c9e1137a))) (q (q (w 0x4ac35d491b8b8e 0x24024c5c48f024a 0xcc44d6499b8702 0x7443af49a78c7a) (w 0xf9c344475f83ca 0x20f24dfc5ef135b 0x170444c49c58046 0x1ffa4f0c89713a7)) (q (w 0x27ec41249e58046 0x10bc48089ee93ef 0x163c344442f8702 0x171c44f89230bca) (w 0x225c01187ff0d36 0x10ba2c7c5250046 0x724080858f12c6 0x1e4c4b889230f6a)))))) (q (q (q (q (q (w 0x8c34d85250ffe 0x163e01189f6885f 0x10be2948525085e 0x20522f2c02313e5) (w 0x940b348158792 0xec455249fb82d6 0x12452b4a198782 0x287654e816702da)) (q (w 0xea2299c4150a65 0x11321d4c67507ae 0x146c28a80490052 0x138a226c16702da) (w 0x10aa17bc2f505ee 0x12c56c472d8e5a 0xd944fd816b0666 0x1cb6508872d06c2))) (q (q (w 0x92a4fdc02310a5 0x12cc57e424b8406 0x89c2dd44b38922 0x1ffc331846f0446) (w 0x128e2ac84a29447 0x2752517c32117a5 0x128a113c2270446 0x1ad42c144a38abe)) (q (w 0x23661ff88d88d6b 0x1d543e386650fe5 0x6c1fa83ff080a 0x88c00b8011044a) (w 0x4400d873f11da 0x288a112c80b002e 0x17e411288190046 0x11bc11342259016)))) (q (q (q (w 0x1ffc2948b9e844f 0x896112880b044e 0xcb407d810b0015 0x8942d580628017) (w 0x142428a42278f0a 0x201a405c0fb0fe7 0x2272403c2270b8a 0x101c33849d594aa)) (q (w 0x162c262844c94c7 0x25ba26dc54509b6 0x177c49c4a698a86 0x2aa60f28ae494f7) (w 0x19ac1ff894315d5 0x2b060ad89e29287 0x2b3607c81050d6d 0x120a568c0b307c9))) (q (q (w 0x4643a74ad78072 0x1fc3f441118222 0xd541718a7c95c7 0x2cc419f82aa85c7) (w 0xaec159842c94fb 0x23ac19f8b8e95cb 0x67a574c38104ba 0x922577c0e901da)) (q (w 0x18cc2d44afb876a 0xabc1a746338cfa 0x19ac51a4afd8562 0x150c2dc858a9603) (w 0x17c62f88bd0960f 0x283e507846b0025 0x18bc25b84ef163d 0x27c27c8a82896f))))) (q (q (q (q (w 0x12dc0f9860b163e 0x13e62c4842a896f 0x1ad2585c2b10851 0xccc1244b15835a) (w 0x101c2048a408493 0x2cc0c081c2965b 0x7fc06383e5096e 0x1d92063c7eb064a)) (q (w 0x1eac06384b783ce 0x19c4a040c783ba 0x67a033c5b50b6e 0x29543a3494182fe) (w 0x199c29147478bd6 0x139c4404b5582b6 0x7860f0858a96af 0x135444084ff0eca))) (q (q (w 0x2c7c2ad87ab0a76 0x2d5c5e3883f096a 0x56c0fa81c096af 0x14ec26a858a96b7) (w 0x2b440e14b7f907e 0xc7c20a83810876 0xf5427f869e95a3 0x18544a443d58fd6)) (q (w 0x24e447685df0bf2 0x2f3230ac3f5086a 0x10428a82890c7a 0x2bbc0cf811f01e6) (w 0x34c059812307ca 0x18540e181c101a2 0xc7c568883507aa 0x20dc0e987cb0fd6)))) (q (q (q (w 0x1e240f3876503d2 0x159429b8b7f0392 0x212c29d8495096a 0x3062020c83f16ae) (w 0x79c3b2804109fe 0x1063c4883f16fe 0x20fc2b885271079 0x2cb2020c58d0082)) (q (w 0xac0b640d187fe 0x24e2069c0710192 0x1eaa1eac5130b46 0x151429c87cb0302) (w 0x287224ac58b0aee 0x15962a284b58ae6 0x21044228525107e 0xf743d581db1296))) (q (q (w 0x11bc60b86630fe2 0x1fac4e2888117f6 0x252629387888c2b 0x271230ac9c50c2a) (w 0x19cc24a494b8a4e 0x13c42738b1f0a1a 0x271444084d50082 0xffc59384a08083)) (q (w 0x2d54091883511b2 0x1a1a24ac9c50a46 0x1954278c68b0c36 0x186e323865914ca) (w 0x29543e58751092a 0x14ec2a085770ae6 0x21f442288390b16 0x198c42085c11102)))))))))) (q (q (q (q (q (w 0x1e240f489c508de 0x120a345cbfb1296 0x2c7c278808f0972 0x87c3418a650f66) (w 0x191c32c850f0a1a 0x198c60b88810caa 0x87e4e28bfb08de 0x1abc1ff804b06c9)) (q (w 0x3e40b588350e9a 0x2874091815b092a 0x15dc2b985230f96 0x27144228839153a) (w 0x1a2c10f858703d2 0x170443e81e90082 0x185423786631082 0x2fec4e2894b0f12))) (q (q (w 0x1254292883e892b 0x31c4b14495938a 0x24ac348852316e6 0x17b458f85770f96) (w 0x27bc1fd821f0daa 0xa0433187f10fd6 0x20fc4a587890d32 0x125441b83210a4a)) (q (w 0x27142378881182e 0x12dc02040c797f6 0x252c3c480c709fe 0x27144408525107e) (w 0x31e0f5842a8083 0x2b5210fc0311251 0x1a445f543fb89fe 0x153c2f786430c92)))) (q (q (q (w 0x12561ee8699158e 0xdd225bc1f31581 0x12e6333834102aa 0x1436192869d0c59) (w 0x6fa0c1c18313f9 0x2bc516806916fa 0x362034c1f302b2 0xf944b54615815e)) (q (w 0x1302186c30d13e2 0x121a316c38d03f6 0xa1614283a3057e 0x264408180270a69) (w 0x121e2798ae28747 0x496092812b0d5d 0x145c28a84ab0e29 0x19942398b2e8d17))) (q (q (w 0x1c562b887908dab 0x2cba3a6c5711159 0x176a3f5c66508ee 0x7443d145db8cca) (w 0x252e0ae82c090fb 0x258e089811b1851 0x1f5a4b5c0230f25 0x1ed20eac77103aa)) (q (w 0x1eaa4c8c8a1133e 0x1eae42587891362 0x185c264852d123d 0x28f4213869505aa) (w 0x19ac54f84af0cee 0x5ea30bc3bd122a 0x12a436c417b867e 0x10b4214868105a6))))) (q (q (q (w 0x2352340ca531492 0x11b45db48d5872e 0x11b65c08b9117d2 0x80c1f1869b1655) (w 0x87607f821c933f 0x6122f9c5f31359 0x2e2c1b14185826a 0xacc33e49ad86c2)) (q (w 0x372213c3c1084e 0x30e461149c5861a 0x27f651780a893e3 0x266a0c1c3430305) (w 0x804234499b8826 0x1fbe0fd87ee8403 0x14ca37ac5610de9 0x10441d4453382b6))) (q (w 0x28763338a6e8753 0x153a471c42f11c5 0x10545ad454f8d32 0x23562e788d4945f) (w 0x278a14fc5d1053d 0xa7446b49e383e6 0x11af 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,103592138285064197),(3,1134990675491397656),(5,1744450652739608911237885089456134),(7,98966516727957),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,2072663),(23,20771662150577820835137273276775153670),(26,16107405340),(29,547232369144430752099806093448),(31,13691822221),(32,16980017204),(33,16107421726),(34,108312969494662),(39,14508290530588405591506951),(47,7121267470700773630105),(48,60151143895302906341220487),(49,1884323),(50,262470492148156797232764469252),(51,74357719596934551144153265),(52,4361208340123759491694145752334471),(55,184661330094096391),(57,9445872508950931939516),(65,6789122479188201341063),(70,6789122481387425939589),(81,21102883240471624360655108401191656073327761473588),(83,918837137985609860),(84,1966243),(85,869283249036443676),(91,1966310),(96,15436283928),(97,10201473048),(99,436884902143983633),(104,32038858784290777862602780),(105,2951623180726640427013),(115,32039744250524313252470804),(117,7010591510957521100953),(120,56826302738945650591973523),(122,2150098845719558013830939430526982),(126,7932964725840985636894),(136,7896021699202881994838),(138,10200883224),(142,130857387475110),(144,1040432681073320071),(146,14647012049144898576388),(155,47832917008403),(157,688320656035437137980463185938),(161,689133764974657566),(164,7932928714643804045462),(166,968375085894385718),(186,3318039),(187,1112492474403037332),(188,15034138649),(189,860288146155643045),(193,968376734893375635),(194,463918594536169497),(195,815204864639705113),(197,15033229408),(200,1153060608063275196),(206,76473450290564718738555040),(208,306290687244307951276212023338651459059845),(216,1153060608666992819),(220,557121078272726585324201902213),(234,8264852992934283845665),(240,436899746758762513),(254,725163659088871452),(256,8301967182756440096913),(258,6678482549341814923397),(260,53198971801205707356168242),(267,68725987008532),(268,144296340263207871467024375518978463948804),(269,477901681466873220910678270105),(270,238706724847099912),(271,32040223973969267557703701),(274,105564056264806),(275,12886237208),(282,454892702778163205),(283,10773348923201055662084),(288,76473450290566916352499857),(289,98967322140804),(290,98967590576260),(292,2150098842696874520912291057254404),(293,8892344059559316627615),(295,56628540252207),(296,144296838723706290810476723457673614475268),(297,10847144907794660253702),(299,626453277218428258123119820824),(306,14905446628855973748768),(308,74357719596934550942761128),(309,53881573204018),(310,1035927981531652230),(312,3209981195944777162772),(317,1085494518957400239),(318,97311141625911),(320,1153054011261837488),(322,472950223541155074972583215240),(333,307041168638452088749129302044),(335,33854018585804027250196524),(336,35737349382169),(338,131956831846452),(339,9002857887516893552808),(340,1040435979809628329),(341,102266259734690),(350,97318054699140),(352,8523224525002509566087),(357,68726725025851),(365,9961593115210722435078),(369,4949479928415460168085679711240340),(370,9076626847213997645974),(371,1108003719121911891),(372,74357461319984127709347974),(377,35737282355232),(379,2150158271677774314969489882882095),(382,18777495598732707710884520402922766365),(383,67),(389,1040432129908023431),(390,4462608011159476633745091311313036),(392,8892168410377017901201),(403,15089914069593136472110),(404,74355690162263947768733721),(411,14905230450026009223186),(420,563000534513369133),(424,846777897163456660),(429,828761848849604741),(437,636375536251859229494211821730),(439,855785096552431766),(443,9076653869361651949718),(457,42540427918934616874873131766857859229),(461,1491011),(462,122103906101030099490308114),(463,262474118076930293647676858374),(464,869296994543542434),(465,247727118711201797),(466,1107986675685154966),(468,9334921798841399500947),(475,68725651234845),(490,68726255485010),(492,851279847053607069),(493,3763527638292881416213),(494,1139514621251829917),(498,869298643609600157),(505,7382507579),(509,1153054011731288209),(512,35737282273297),(524,860288145685758111),(531,563017027993190445),(535,139103321989303),(539,8523220018653901873302),(540,309519165997544756919495245870),(547,80273342496835),(548,14905478176593689354272),(550,32039928772019790211653652),(551,224307217989731),(552,887298196832829572),(553,896305396087570564),(554,950348591616016516),(555,124804368744580),(558,12885426217),(560,1459221259950268420),(561,702645111263600673),(563,8523224525002106986646),(564,7637807818416556523665),(566,5192893615457272981846505549119656),(572,4665484110048072876629589738381457),(579,7563885733582201782407),(581,10268442710),(582,1153060607526084765),(583,15053020595190753755202),(585,923326993851793540),(586,626470505776470883335402676381),(587,391835709247488007),(588,932334193106534532),(590,29138736037896),(591,986377388634980484),(592,436884902143983641),(593,1013431426018992285),(601,72846488530924826143359150),(602,32040260898990305996644372),(603,64986515087325502857519249),(604,968375087236694163),(608,6789163015433339715732),(614,9445818463007295275182),(615,8855477588061859422358),(616,5192923329040161377563760693420194),(619,123314603042287727034376258),(621,34156065550723658597736468),(625,277330608654923736974124138512),(630,9445746396615620690065),(632,76473782561672966346342588),(634,1139543211977056432),(636,436900295508213808),(645,30830818381368988665061396),(646,8892402629996791210129),(652,35737819283488),(655,7674728288023658889241),(656,32989308690452),(661,262474119626641455520105816089),(663,77380144655277889508679840),(664,745492),(665,7932969247590541836447),(666,30240126828564),(675,563003284902903825),(676,515036255277603405470345863208),(679,76473561187221734990135458),(690,32040260898957320446484500),(692,92369580728360),(693,1966248),(711,16980295848),(714,262474119626695511910847709250),(715,1884387),(720,454917993693224980),(728,4095641094161963606038),(729,7181353014),(732,8389271629),(734,1884328),(735,69822218352273219801628804),(742,262473513614020486333089488900),(747,15089828501747556081668),(748,571986031110001813932322513032),(749,8523251546600273862791),(750,8389492827),(754,1139530566855147724),(757,13429734148748914294828),(760,1153054009516753069),(761,9445872497405053116589),(762,131957301805228),(763,138554371571884),(770,13503521126143398363182),(774,58337349278957948676317332),(775,131957436039345),(776,131407076245678),(778,62870636594538024132509831),(779,4612145421877625995317),(781,76473450461721297935818940),(784,1040379346839592985),(787,1220699),(790,7121204408210355830932),(793,4612172462717045014564),(806,15436218384),(811,436899746557763616),(814,50581561843732),(815,75566940623001156840734867),(820,9002857885867424759941),(822,8389353532),(823,563003834994483255),(824,7382483003),(832,20771337597365468639362080463514992672),(833,1108018014988288207),(836,1153060608667254972),(837,3689718120907678990340),(838,32989308690457),(840,869299742987010207),(851,1751936540138848260),(852,7010483411371720622227),(853,1769950938648330244),(854,7895931627206777421888),(855,1787965337157812228),(856,6641377364520427208759),(857,1751958533056086060),(858,262472305868972655100534734878),(859,1823994134176776196),(860,1040379347040919577),(861,1842008532686258180),(862,7748447747163028619411),(863,19948751844240868136501252),(864,3252489),(865,3318025),(866,869283245211238428),(867,3350797),(868,633901773675207329297907171490),(869,292763115857379348),(870,3350799),(871,3252501),(872,3186967),(874,127008761110663),(875,63475357754257671850197139),(876,262470492037476332793191841836),(877,7932928714643804070023),(878,8264843959344669401113),(879,67077591801911),(881,3318049),(882,3350817),(884,3252517),(886,3350821),(887,3186983),(889,3252519),(890,1139543211976663185),(891,1769972931565568044),(892,14352044320389790793794),(893,1783483730447679532),(894,14499618272979467206722),(895,1819512527466643500),(896,1842030525603495980),(900,14794766178158820032578),(905,548888),(906,1008886589873487959),(907,3252549),(908,3318085),(910,32040297760945562395926534),(911,563017030409134125),(912,14942340130748496445506),(913,218259904036963),(914,14610298737421724516418),(915,5839020087),(916,3318111),(917,80273342496875),(918,2150098845719594947859730302967830),(921,571983612741822223762909610116),(925,756685010740740136),(926,80273342496868),(927,864771401797632064),(928,1134987379439861884),(929,1080956829100482672),(931,277331515939669837142991323180),(934,138553498501207),(935,963850593599782998),(937,876647),(938,819735405523927094),(939,1035908187637710950),(940,684627416702812184),(942,702640713217089569),(943,711647910324084761),(944,657604719426961424),(949,869283245211705372),(950,9445872477612233072813),(956,119988322846223092072783876),(961,1139543210634780829),(967,9334876759545986842757),(968,1008886589873487968),(972,626464157218677831915835392145),(974,30240126918697),(978,62128917159968),(981,9297969746854648930356),(985,810728206269186100),(991,6789226069127060463679),(994,77378373745318368619258009),(1001,711649014467035166),(1007,144296838723706290810587421937615168020501),(1010,6789217067426303516838),(1012,62870046294216368882516103),(1013,1040455773166428295),(1014,9335178533710127866013),(1015,7121204408210355814535),(1016,9076883578782177681577),(1017,6174179347),(1018,562980193548083220),(1019,8523251547150365327510),(1020,8523251547150365376678),(1021,2150098844208105591415719610859524),(1022,8389435469),(1024,1108003719927611415),(1026,1108003719121362967),(1027,10939588632),(1028,8892118866382264983697),(1029,6174449683),(1030,77380144655275140729553056),(1031,76473450290564167573430425),(1032,2150098843603716468584700197396484),(1033,454893802491289620),(1034,562980193548083225),(1035,123615100138413450204356614),(1041,2150098844208105591415721020260358),(1047,277331515939669825596911108140),(1053,1040455772025577638),(1057,5756068777312087449624),(1059,549493033964593171),(1063,1153054009650970799),(1064,1040455772025577641),(1070,32988905898009),(1073,5839044630),(1074,15053020599040051101762),(1080,8523251547150365376647),(1084,238713322386694149),(1086,5829873724570430832665),(1088,16107601972),(1090,131953609973814),(1091,5192893613642961807120188782674079),(1092,1153045214430232721),(1093,16107618358),(1095,16913399932),(1097,16108011621),(1102,1819512527936544812),(1108,609140250887777570182374015124),(1113,68727664730189),(1117,47833453502471),(1121,10231693532856356373797315841030132283000316330024),(1123,3689691127350883926025),(1125,6936804533563372576901),(1126,15436611648),(1127,32989040255001),(1128,29139205824534),(1129,2213847997219260760069),(1130,32945590051500394952376348),(1131,7121267470151554818217),(1132,60477502054422),(1133,34088551882774),(1134,76473819441644813566705826),(1135,9334881264245931221140),(1136,270245118056046617),(1137,68009198620786991827910686),(1138,1139511872942481555),(1139,77378373727307818400473245),(1140,68311392817365298125914152),(1141,7121280983148990349448),(1142,8389509182),(1143,77380144655278989490192553),(1144,9076883578784056729766),(1145,117658213949468),(1146,117659824562228),(1147,5839028244),(1148,16107372568),(1149,69822255308815611368489092),(1150,1071983718196240553),(1151,8892199939422498898056),(1152,7010591510958125162646),(1153,869294245496037512),(1154,69822587354720234819076232),(1155,68725986730013),(1156,15436881944),(1157,4563820564),(1158,1040432680804884615),(1159,9224241334949502181530),(1160,35738154885152),(1161,32989040254996),(1162,8389361724),(1163,8389492796),(1164,35737819299878),(1165,131955757457494),(1166,711652310518341665),(1167,2271904730338006202848682145497134),(1168,1040449724711485590),(1169,77380587377132908953485472),(1170,1139514621721690274),(1171,32989040255012),(1172,32040223973969267557703684),(1173,1139531116677685405),(1174,76473634987712128386293907),(1175,34088551882790),(1176,58035154740059337426911374),(1177,58337681405931763667296401),(1178,4361173682034490242070852326752391),(1179,9334881264245931221125),(1180,8389492828),(1181,35737819324454),(1182,53331817308189),(1183,9445602257235134111805),(1184,56826413324834500674486412),(1185,563012080190849079),(1186,9445868005352512290988),(1187,83015275585544),(1188,118209580007448),(1189,8523364137141049639047),(1190,8255143956),(1191,6174433300),(1192,50581091942420),(1193,869298644079460514),(1194,453138648998012049449500778646),(1195,563017030409355333),(1196,117660629868608),(1197,117658348167254),(1198,14362591329),(1199,563000535318700057),(1200,1085498366040080493),(1201,1080963426908545158),(1202,563017029805252677),(1203,9002857885867559002276),(1204,8523265059048020844697),(1205,139102583455768),(1206,30240126828569),(1207,68726725246996),(1208,77379554359464781218594973),(1209,819747495520755752),(1210,53330877587476),(1211,37386952409108),(1212,7084360440965059412075),(1213,9002839869819446468756),(1214,29140413874201),(1215,30239120154649),(1216,53331817111572),(1217,1153054010859290784),(1218,15100371030),(1219,8892344074404401520797),(1220,131955757547617),(1221,2150158270771006118226982751887364),(1222,30240126844950),(1223,47833453846550),(1224,9298122869237550063666),(1225,62870636653085369849487502),(1226,563000534983155732),(1227,72845455256526777146785932),(1228,117659019255848),(1229,869295345141883030),(1230,8523260544995784310824),(1231,76472859994754359898685599),(1232,720663361554112654),(1233,292764215905927199),(1234,563017031214342189),(1235,30225580730828577151549446),(1236,113260906021007),(1237,8389042205),(1238,88859811125191751070040070),(1239,68725315444756),(1240,68725315444761),(1241,2150158270771006118239079124811820),(1242,68724979900436),(1243,33539064520742),(1244,477902286077402023408285507729),(1245,8389099549),(1246,633898145016036472503902929055),(1247,9445872508950931841197),(1248,563017031214735420),(1249,138549069316183),(1250,36557989103176568615828316027817656456),(1251,8892344059559182409885),(1252,53330877587481),(1253,123156577312808),(1254,8523251547150365376687),(1255,75564874335441879278280861),(1256,846777897163235461),(1257,126458199318614),(1258,32040113230447832709193772),(1259,1153054011731746992),(1260,127008761372838),(1261,119860593524836),(1262,1966121),(1263,6678478045741919027240),(1264,15436791894),(1265,55314702657001202174312593),(1266,16980295843),(1267,1071970524056510609),(1268,626473526762809314453939830934),(1269,77378373727311667563593878),(1270,37387422310420),(1271,1139516821281816738),(1272,16108011688),(1273,981902380337037398),(1274,11275640973),(1275,14362673238),(1276,14647012062339038109700),(1277,139102583701558),(1278,106115221495971),(1279,968373436358566035),(1280,6174761028),(1281,1085473625552068770),(1282,212945636025492529259076435972),(1283,7121262956098378498064),(1284,2287643990609495269397),(1285,59929558360084),(1286,138549069316193),(1287,981902929958592674),(1288,34088551653395),(1289,968380035039142047),(1290,17594266624019),(1291,131957301944492),(1292,309517049565640635083299201070),(1293,247715573772001300),(1294,7932955736241568268447),(1295,307041168527758110209454997532),(1296,725166955476254736),(1297,15503482966),(1298,3691388975),(1299,7674638256169058181253),(1300,16107700288),(1301,58337607596435821894566047),(1302,6383334645262242160775),(1303,7932969247039175237786),(1304,65893467769506650234495111),(1305,14647012054642926542873),(1306,68727664689229),(1307,869283249304879120),(1308,279253416822431769),(1309,68725986951200),(1310,16912310332),(1311,68727060865084),(1312,262462633392378466706752110620),(1313,144294678971646624732480153884450944811036),(1314,8389484636),(1315,72846082535909922618753184),(1316,68725651284027),(1317,68727060865116),(1318,8187682863),(1319,262470492037476332793527459884),(1320,604172774547398091968487817364),(1321,563000535318634528),(1322,1824016129711505474),(1323,32040260876464610472935428),(1324,1783483733065171010),(1325,4612176961917619044372),(1326,2150158270771006118223683948429316),(1327,1108018014988132518),(1328,35737819324438),(1329,7382458423),(1330,130857387704535),(1331,1085476375001964680),(1332,68726725287956),(1333,563017029805154349),(1334,35737349513248),(1336,1040432131384615062),(1337,292766964148019217),(1338,2271899778577775274351287710793772),(1339,105561505751093),(1340,53331481591825),(1341,15905824860),(1342,609124836788429574634028155030),(1343,8301750990182512992398),(1344,3763487110841554223108),(1345,72845455265533977341075596),(1346,7895918079571503816727),(1347,131957436063918),(1348,68724979900441),(1349,33853944789819434383802372),(1350,277331515718272871215120556093),(1351,53332488609824),(1352,463904850171019311),(1353,463906499438460975),(1354,7674638256168252850309),(1355,77378373745326065670439072),(1356,453140764507502393210602225692),(1357,163425616602537183589726994436),(1358,55531511422981),(1359,563017030878896181),(1360,7121267470700773122088),(1361,1153054011597529264),(1362,32039744295566358048260140),(1363,391858252256043033),(1364,292756517445337105),(1365,436884902144081949),(1366,35738154688537),(1367,711647912471830561),(1368,1153054011731607661),(1369,436878302859436054),(1370,563003834994450485),(1371,436884899660742676),(1372,15033098307),(1373,15436529718),(1374,15100198979),(1375,436884902009823261),(1377,56825417187140972093513861),(1378,9335065917328211648672),(1380,548917),(1381,30240126787609),(1382,1823994134646661126),(1383,73751264213558706180432020),(1385,436884901674221599),(1387,936857587298902149),(1388,262463237744553761983627837444),(1389,68727060881470),(1390,1884227),(1391,152464114477142015958780054190553332850734),(1392,963862685005815845),(1393,7674566198024459092103),(1394,59927746158624),(1395,184665178854596625),(1396,8523265061247782297736),(1397,35738154885168),(1398,130857387614374),(1400,9076626847212990808211),(1401,72845344589573134576918664),(1402,8523224525001905701000),(1403,7932955736241568268438),(1404,8523224525002509721750),(1405,170158797070203461017491916287379673071620),(1406,29140346839060),(1407,981889732597473426),(1408,8389279821),(1409,6789122479188201341073),(1410,9445872506202622533789),(1411,68725986926624),(1412,1008926177124515936),(1413,292768063928246304),(1414,477901681466855204862700003463),(1415,1153060609002946765),(1416,454899300049461268),(1417,9335047910074916995096),(1418,2150173129678623990583580548145175),(1419,4949373464363045048728027246149656),(1420,633901773675279406684966453404),(1421,454892702778335252),(1422,828759099802173573),(1424,9076622342514455814294),(1425,9445800424966601416864),(1426,309517049787010571166800076853),(1427,13503521126143398363185),(1428,391847256133115929),(1432,74356059178275094828253334),(1433,549493036447842323),(1434,7181320242),(1435,9335065917328211706009),(1436,16912310364),(1437,292763115857453076),(1438,59847953106111429574983815),(1439,14610384314611744227394),(1440,30830818381367338189602820),(1441,30226170995112636873490436),(1442,7121289988698641997972),(1443,1157564208629153856),(1444,306278311980670996),(1445,14905446628856175190060),(1446,1319609671501783044),(1447,981897982156128310),(1448,1035947774888738918),(1449,8855162322339282550812),(1450,968389381894627487),(1452,15089828501749569593365),(1454,86871619936280),(1455,9335047910077265846336),(1456,981897982156013608),(1457,76471568700152851494854813),(1458,123155906297943),(1459,819754098428919829),(1460,810734804546076693),(1461,14905446628856040955950),(1462,5756032705080064180249),(1463,1098979476296196244),(1464,1080962876816883733),(1465,98966516727829),(1466,98966247866389),(1467,36557583427753441495600314922736599094),(1468,144128933447737351),(1469,238718270792957957),(1473,392021239051582149410932366447388672491528),(1474,869299743725289634),(1475,76473450290564167573438617),(1476,8523287575947384266902),(1478,59848580340443732211957862),(1481,8264965591174996852832),(1482,1842008533156143110),(1484,67077793103919),(1485,906208985126926689974234890300),(1486,9335137992517053178016),(1488,67074571862063),(1489,1085498917272559790),(1490,88255274428409790911946756),(1491,722987208043732520057752944644),(1492,2951753796110950449160),(1493,633898145016045481903791554720),(1494,114362497957957),(1495,1008892088639291413),(1496,55617266207344130883035289),(1497,262470492037476332790977044486),(1498,114362498449417),(1503,1013431426018943123),(1504,67074370428967),(1505,19948751938817560292696068),(1506,1008892086827352157),(1508,127004733988935),(1509,270245117183557637),(1511,309517049787010571166598676524),(1514,722987208486467894123423760388),(1515,2515281263158676087210160513318932),(1518,756690509506084885),(1519,307041168638452088749129244700),(1520,307041168638461097597651427356),(1521,9445746396615687790749),(1522,633893309312758013987875209375),(1523,436871705521192977),(1524,132506654990502),(1526,55530840432660),(1527,131956428636247),(1528,123157382619188),(1530,348490686990447881973653780134568473649309),(1531,11275534360),(1532,86871619854360),(1533,15436513332),(1534,15100870680),(1536,11275567132),(1537,15033172009),(1538,15033761888),(1540,1040432131384614935),(1541,1376419),(1542,131951663906912),(1544,15033311328),(1545,16107962464),(1546,80273342496809),(1547,12080971828),(1548,131953476304948),(1550,92368775725188),(1555,80273342496881),(1556,131951194325124),(1557,15033262167),(1558,9445818460258180661423),(1560,11275583518),(1561,126455112310824),(1562,126458870956128),(1563,15436873824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690081,get4 s2690081 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690081 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ca443c69d110d 0x82c18644b38976 0x12ee34c84d0861b 0xbda1c9c6990725) (w 0x2a14bcadf052e 0x2914340400b8e26 0x1f6c2e087d885ef 0x22fc2e088b689a3)) (q (w 0x2e141d087e48d03 0x27f412e82a9081e 0x2a1c5d688f68743 0x1f96614808501e6) (w 0xb8c0bb86450b75 0x47418383d30fca 0x11cc12f890d11d6 0xe1c6148085016e))) (q (q (w 0xd4107843a85c7 0x223c1b289b107ea 0xd4413f81350046 0x2a4123825912a6) (w 0xe1c05b83a11116 0xd4306804284ff 0x23e4447857f1362 0x10e29480a90046)) (q (w 0x23e444789b10069 0x10c08987e58046 0x9fa021c52905c6 0xa2c47c87e512c6) (w 0x10c006823d011e 0x30a2006c529070e 0x25c4074836b163a 0x222c12e8665099e)))) (q (q (q (w 0x22042d581210a16 0x3cc13788f9016e 0x231c43140438152 0x141428a84ab02d2) (w 0x10c00740e991ee 0x216a007c00d0a52 0x10e2ea85d30d62 0x10c13fc0e71115)) (q (w 0xe041cd88f90a0a 0x9bc00680f3001e 0x39c430400f8a52 0x39e1cd80230f42) (w 0x3a400184c71251 0xe6c13f40e990c6 0x1414137800d0086 0x2ad213fc52911f2))) (q (q (w 0x14143c48b59089e 0xb8e5b885c30b8e 0x245c29d83ab0145 0x293c21c8513055a) (w 0x2da42bc84091252 0x1341b2816b035e 0x2a04459804700aa 0x131c23286370666)) (q (w 0x4d455382a51682 0xb8c083810501f2 0x170c5b9820f0a0a 0x212a02acb710b8e) (w 0x154051c7a1020e 0xe6c021827f16ce 0x3429485050046 0x171c5ba4043801e))))) (q (q (q (q (w 0x10c40d1405596e2 0x3bc3fc820f12e2 0x97401a8c2901da 0x2dc4d7812111f6) (w 0x14ec1c080a9111e 0x3c02180550a2a 0x14140118529001a 0x2ba411d8b84801b)) (q (w 0x3404780b715ea 0x15ac05480430702 0x3e011888e801b 0x16944d3813301d1) (w 0xd3c1a588f70956 0x41c4af866d147a 0x2b2451488f9077a 0x34294800f0046))) (q (q (w 0x4d4538888a806b 0x1dda021c0b70246 0x794241871d09fa 0x5a40b3806b009a) (w 0x145422c84ab0a7e 0x28a4007850511ee 0x131c23280b70b56 0xd4440804310c6)) (q (w 0x342b5852911f2 0x14ec3508888801f 0x13f424184590a26 0x171c3bd8055812a) (w 0x3a402a877281d3 0x1340b581c903ca 0x3c08280f91502 0x10c4318465098e)))) (q (q (q (w 0x23e405b88810b56 0x14a401185051452 0x3601a800d0ad6 0x144c28a8a45043d) (w 0x1a743628590801f 0x173c4bc40358b0a 0x14ec2a880348087 0x14142bc857f001e)) (q (w 0x38449488f680ab 0x2a3450040038006 0x121429f866d0bba 0xb7c13440e98a0a) (w 0x2f8a077c62b0b6e 0x17143ed41218ab2 0x174429541af8f92 0x6161ff86df030a))) (q (q (w 0x184c43a857f11c5 0x404073421f8046 0x39e01188c50f42 0xfd459189b10ed5) (w 0x161424885f711da 0x14a406080230d02 0x275c2fc84fb0c62 0x3434e85bd0642)) (q (w 0x26c44c387ba84d3 0x304011868109f6 0x18c425e800d0a52 0x13ec34e85bd0642) (w 0xa74308427f801a 0x8c134827f0bee 0xc844eb84fb0c62 0x9a6006869d0b7a)))))) (q (q (q (q (q (w 0x30401189b10d01 0x24fc1b0427f8a52 0x210409a832d119e 0x83c4b889c71576) (w 0x9a42e0827f0f72 0x1a7429483210182 0x9a62de8063001a 0x23dc0b484591769)) (q (w 0x193213fc86308ca 0x147c24181e5012a 0xfa14ec4650b7a 0xc8c40480dd0966) (w 0x7940e8864d09a2 0xfe2de84fb0392 0x2e545408753091d 0x11fc01f816b009a))) (q (q (w 0x1164289853f0a9a 0x9fc08280f9053a 0x1414431844b098e 0x9a4466800d09f6) (w 0x123a01fc0230d02 0x4d42eb8a9b166a 0xa6454f81330252 0x175c24785cf0baa)) (q (w 0x193419184788253 0x1ee40b681f703ca 0x23dc22c845f0052 0x3427d851d020a) (w 0x134413488cd0b7a 0x2802097c03f025e 0x14fc2ee80e90b46 0x2c042be812881d3)))) (q (q (q (w 0x2b74282803f025e 0x1a0413488cd01d2 0x242400686130046 0xfc4d88908807f) (w 0x227201fc0230d02 0x4be30b8a9f0bd2 0x24000866b021a 0x1c8438e878d0d9e)) (q (w 0x218c2638987167e 0x1c4c01f85ab09f6 0x3430980e90f36 0x8c3d087970ffa) (w 0x2629d85290efe 0x2e0a097c66b025d 0x2c9c302842b05ba 0xac3c583ff0dbe))) (q (q (w 0x1e240868a71004a 0x261c270878d025e 0x1b942bf872f0e96 0x123c37e87210d9e) (w 0x1614335857d167e 0x1c4c01f85ab09f6 0x3430980e90f36 0x8c3d087970ffa)) (q (w 0x48c29d85290efe 0x22ea004c00901be 0x7b4065807b009a 0x2934476842b05ba) (w 0xf0450c8099113a 0x168c4c389170f1a 0x2cfc47b86c108be 0x9bc27d853b0012))))) (q (q (q (q (w 0x1b9436387210cd6 0x1cbc270857f091e 0x3a4389879b0dfa 0x15f430987970ffa) (w 0x161401187a1001a 0xf542a885290efe 0x8c29487a10f2e 0xf5400740098a0a)) (q (w 0x22dc2e48832801f 0x260048bfc804b 0x344d8821f01cd 0xae137800902c2) (w 0xfd431088ed10c1 0x1ee1648a971646 0x1ec2fb84bd0069 0xfc27d86310046))) (q (q (w 0x15fc210802b0d8a 0x1a7419089d70bf2 0x1ee2c28009001a 0x1ec3d384a3130d) (w 0x13ec19082810056 0x3434e8421007e 0xd429d83d48057 0x15f4459857f00aa)) (q (w 0xac01289b10cd6 0x3427d85050046 0xec419b402b8012 0xd63358917153e) (w 0xacc15b885d0739 0xc01a86790bd6 0x1c8439187450c7e 0x22c40c28b3f0df2)))) (q (q (q (w 0x19ac459800f10d6 0xe28280e90afa 0xe7407080e304fd 0x26c0be8452806b) (w 0x164c0d481a30b6a 0xd4185863f13be 0xeac21581e50ec6 0x23b45cd85f9164e)) (q (w 0x206c332871f113a 0x1ae43a5812f103a 0x207c37e872103ee 0x17243f3882d0f52) (w 0x3c29d82ff0006 0x15f4459857f1862 0x9407489b10cd6 0x13ec30985050046))) (q (q (w 0x2401f85ab001a 0x2ddc3e640258056 0x72423288510f5a 0x11c167842b10c6) (w 0xeac50c8b270252 0x23b40798105172a 0x1d2c44e88f70c66 0x164c2cd859d0b32)) (q (w 0x18fc24786fd0e42 0x15f44d885ab166a 0x14141ea853b0ffa 0x19ac38f86b90afe) (w 0xd459388ec80ab 0x1c843a5812f113a 0x1ff42be80e90dfa 0xaa201ac66b0e3e))))))) (q (q (q (q (q (q (w 0x216c02188ed07ea 0x1ae402a80350ba2 0xd607485ab0cd6 0x175c5ca845f11ed) (w 0xdf456740438266 0x199442887f10c8a 0x17a45d4891680ab 0x15442683db149e)) (q (w 0x1440b5883703de 0x1c7402680f3020e 0x10c431827f08ca 0x1bf4372872f09c2) (w 0xd443787af091e 0x15f43fe857f05fe 0x184c2c280e91362 0xfc2d5800d09f6))) (q (q (w 0xd6012802b0012 0x13607980550145 0xca43d58c0904fd 0x58401181890202) (w 0x1552028c25d0cca 0x116c02187350a5a 0x141447b827f0a2a 0x1ae443080511122)) (q (w 0x11cc39940438046 0x28c0268a9914e2 0x1443e1804301e6 0x1ae42bf88610fc6) (w 0x161401a881910ea 0xfc00684fb0046 0x94015800902c2 0x22dc43f8002804b)))) (q (q (q (w 0x184c011802b004a 0x2401f85ab001a 0x3627584d28007 0x18fa012c0131851) (w 0x249a01acb350b2a 0xfe1e38917056e 0x2452021c5430cfd 0x4c45ca404d8756)) (q (w 0x16a2028c16d02d6 0xfbc0d4407b8bc2 0xf2447040998ac2 0xe641cb83608147) (w 0x38608c8b4481bf 0x692071c09f090d 0x105c34883e5013a 0x1d4082816881cf))) (q (q (w 0x436011889880eb 0xe1c49941298a4a 0xaec2f18a42825f 0x4ce33f867b01be) (w 0x6160c085590a71 0x5e210fc1e70ef9 0x1d320bcc0030a3a 0xeac4dc42698006)) (q (w 0xa6613488a084ff 0xce40a4429d8a4e 0xa96407895c8293 0x28ea159c25d1209) (w 0x73c51942c983d2 0xb7e4c7836085bb 0x19ea171c31d0621 0x17ac2ee4311979e))))) (q (q (q (q (w 0x245a194c749091e 0x235433f433795ca 0x20fa1b5c66b1272 0x2744cb43998006) (w 0xe662b88398873b 0x2e221eac46f11f9 0x2c743d9815d08ee 0x9741c083210972)) (q (w 0x23b4020884a87b7 0x11bc4904431880a 0x17e421887cb02b6 0xf6c41b825d07aa) (w 0xe661cc883d1102 0x305a1eaca330e49 0x100c35943998732 0xbde17b858a87b7))) (q (q (w 0x2fea218c6991755 0x63428d43998732 0x146c0688a08831b 0x28d425681dd0c7a) (w 0xe6441a8845160e 0x112e15d866b0a86 0x211422585c90e8d 0x19fc33d82bb1072)) (q (w 0x25242a1881b0cd6 0x20fc30980411096 0x4ea225c83f11ea 0x306222cc63d0a12) (w 0x12b40c6444b8896 0x10241b58a4f160e 0xaec41c884507fe 0x19ac02185431272)))) (q (q (q (w 0x15cc2b68399106a 0x1d940f38948831b 0x18ac26a84ff0b16 0x112c41f88370642) (w 0x212c525884086d7 0x31c3b243998082 0x1a8c31483fb05e2 0xe64424836b0842)) (q (w 0x23b42fc89390bbe 0x150c5f8883d031a 0x20fc22580411096 0xc292883c8083) (w 0x16c13640418082 0x17e45588938818f 0x9b61538a02831b 0x19841f18b37158a))) (q (q (w 0x9b21b5c2110712 0x9b619083e30cc2 0x225422281fb12b9 0xf8c34c836b04da) (w 0x1ab2136c3890ffe 0x1f14210836b92ba 0xdaa1ccc7ff0a5e 0x25121b5c42103f6)) (q (w 0x110c17683df0642 0x1ffc1cc895306d6 0x9b6190826d0712 0xdae1e9896913a5) (w 0x240c1b5821b12b9 0xc841c487ff012e 0x225c136869d112a 0xdae4a9804084db)))))) (q (q (q (q (q (w 0x225c2e08c2d1131 0x1ffc1eb8a0313de 0x1a4456587d48733 0x214c3ff86890bde) (w 0xe343c98441085e 0x27dc1cc8321088a 0x18bc30388988733 0x179427588970b82)) (q (w 0xc841cc85570aba 0x2b144fb439993ee 0x155c2ae89f287a7 0xfee1f1804087af) (w 0x19fa222c4ab12c9 0x112e2a88101129a 0x2a0a239c12704a1 0x2cc0f981c3032e))) (q (q (w 0x191c32788a88167 0x11e60f4842c832f 0x11fe2b880031145 0x30a2124c3350491) (w 0x26244554487827e 0x150c54e8a568947 0x12f62a185148967 0x2fd2263c9570a35)) (q (w 0x2e8a267c6490c86 0x10cc314863105da 0x134e4fc8a5885db 0x32e26284cb0195) (w 0x146c2a18b2503de 0xcc1d18027005a 0x1b8c3828ba50606 0x1bec37f86f70dd2)))) (q (q (q (w 0x41c4b688cf076a 0x28c565824f007e 0x22344608893065a 0x132e13788c9117a) (w 0x7741d1821902cd 0xd1c15a832d0766 0x13862048a908433 0x2f7c4db85ad14c5)) (q (w 0x25b4467821909c2 0x19dc196888d1182 0x8c292889e8433 0x132c44982191156) (w 0x8664f888bd0842 0x25bc28d85a71169 0x132e46485430a6a 0x13ae292802b113d))) (q (q (w 0xd8406f82d717bd 0xcc26982d786c6 0x24f428b85150956 0xb5a269c347065a) (w 0x134a28fc16703ba 0x11bc28f812305ce 0x233c44f83470cc6 0x230433b802312da)) (q (w 0x132a1a3c32d111a 0x22ac2108347020e 0x227a10cc21909d6 0xd1e3cf85710a4e) (w 0xd1a256c4ad1515 0x169c54543478432 0x14d44b7851b0066 0x1e7c1a38c0c8997))))) (q (q (q (q (w 0xc44f42198432 0x1fbc24343478a4a 0x121e5a2823d0c5a 0x1f02251c3470945) (w 0xf8c1f088c90896 0x4c403243e38756 0x14242838029094e 0x27240b3858b02da)) (q (w 0x7742a281011302 0x64071877a80cb 0x2192071c4c309b2 0x230407184e3102e) (w 0x150429e8047111a 0x1dec00280d281c7 0x38c52c806913f2 0x150c2a088c91256))) (q (q (w 0x59c0b68127096a 0x11c444688c10152 0x4bc5168690800b 0x22d400281e70ef6) (w 0x183407989630e86 0x10845a983e30152 0x1e7c03287c113fe 0x22341a388ab0a4e)) (q (w 0x128c10c80411182 0x140c38830800b 0x86402085270f3e 0x128c28e83471156) (w 0x142bb87e0800b 0x2da002c3471156 0x15dc45540698742 0x38e1a08c2881a7)))) (q (q (q (w 0x2a5c097c9dd1061 0x8c34f89eb12a6 0xdec0548527113e 0xdec034856a8433) (w 0x1304079821680d3 0x227c01188c91156 0xf8e0a381fb0a4e 0x99c04680e306e5)) (q (w 0x26ac4f887c10cca 0x8c02088c907c6 0x51c44f821906de 0x38e20a81fb0a4e) (w 0x10541b9866513e1 0xd2c13f877a8433 0x1054054810717ce 0xcfc19588311156))) (q (q (w 0x86419c80410432 0x10210cc0e30f3e 0x39449e406980d2 0x241c4648023140a) (w 0x874038806d02ce 0x7fc3bd81c9111a 0x1f842108b5301fe 0x1a7a10ec85f00d2)) (q (w 0xc4c21d844307ce 0x2fbc44f866714fa 0x86410e899b0152 0x38c3cf84151156) (w 0x1e7a10cc85f0fc2 0x8640ad889f02f2 0x38e3f0885f01c6 0x4ba0bcc5731251)))))))) (q (q (q (q (q (q (q (w 0x217c06980e30702 0xcc45994005800a 0x161a3800481a7 0x1ed2071c31b0be1) (w 0x243c9412f9356 0x1ed4573876e8013 0x240018219904a 0x724108820f0426)) (q (w 0x87608389508427 0x41c0b6426795c2 0x209440680770082 0x1f540e7869d0426) (w 0x261c29d826680ef 0x92c40680410006 0x73e27d869d0406 0x4ba125c0030ffd))) (q (q (w 0x10bc14c81cf0006 0x1a74101880d0082 0x14a4004412f8496 0xc3da412f825e) (w 0x99e4d58040839f 0xc84551855114f5 0x73c1338a470426 0x10bc14c824b0d3a)) (q (w 0x24e42ef8aa28427 0x99c29d859084cf 0x13ec03b876f064a 0x83c4b8842f0532) (w 0x1a7429480090426 0x1de09780030496 0xdba097c00313e5 0x1202cc05b00b2)))) (q (q (q (w 0x27f203bc52500ee 0xc44c42138702 0x11142838a7484cf 0xaec11785150a36) (w 0x19ac4b7867f12a2 0xd1e1c088ee84ff 0xf1c48b82b7069d 0xf8e2b889e0856f)) (q (w 0xe841f18a1309a1 0x2a821f1c57706f6 0x1042b883e3030e 0xf9e14e87a087c7) (w 0xdec5fb83a10181 0x8fc07044438082 0x110c293895c81c3 0x15c4136805e88e3))) (q (q (w 0x104221852708e2 0x30da02fc3e3000a 0xdee1bd8c050742 0xdea1d0c665186d) (w 0x17e020807700be 0xdee2f785f11631 0xa921f1ca0f0a45 0x8bc3ec42a58a4e)) (q (w 0x41c4a885770f92 0x3014152844397ee 0x14ec002841500ee 0x2e142f7868900be) (w 0x852152c0050d32 0x25c23d883b160a 0x133427f82b304ba 0xa941c089230976))))) (q (q (q (q (w 0x1dc5c28a030bde 0x105420780050d32 0x84c60542a58826 0x84c4f782a48427) (w 0x8c44a42a58826 0x7d45b184308567 0xa941a385bc881f 0x1fda209c0050d32)) (q (w 0x2e1c21e831b02e2 0x16d20b8c6990706 0x11bc34481910c3a 0x6d410a815f0326) (w 0xcfc48780ed10e2 0xc9418d8a030fee 0x199434c819d087a 0x16ec1b4852281db))) (q (q (w 0x191c4fb846f02bf 0x1a641a3854f0322 0x5c407680230cca 0x103c2218c048327) (w 0x5c434c83470ace 0x6762f685370a76 0x1a14322864702bd 0x199434c846f033a)) (q (w 0x64c4fb817101da 0x8c34c8347121e 0x56c10c879281db 0x159c10a8537038e) (w 0x4c121415f8392 0x57c0cd855b059a 0x191427f86d5017a 0x38c34486850c62)))) (q (q (q (w 0x10c415582810bde 0x5c401180ed1406 0x2f634c8347068a 0x38c5b085c913b5) (w 0x194c33988dd0d06 0x1dc2098665017a 0x1a64152834700be 0x13fc05d40bd800a)) (q (w 0x18bc1bc81b700ba 0x98c140865b05de 0x16f4332827b0c12 0x2f4151830f0862) (w 0xa940028699068e 0x474237858e80bb 0x225a05dc60904c6 0x2ec2de40bd8046))) (q (q (w 0x235c002805d13de 0xd1402e89ef061e 0x176109800500be 0x99205dc3ad0d19) (w 0x85a071c2f316d6 0x18dc54f40ed820e 0xafc162828682bf 0x64e1e0870082e3)) (q (w 0x1ed20afc15f0695 0x14439419b8046 0x61e0c38040833b 0x6de30384750239) (w 0x71e011821704d1 0xd34005c0530015 0xcb41ff8a611276 0xd84005835e8427)))))) (q (q (q (q (q (w 0x91c490400b865a 0x856530893b0246 0xe6c1b0824906c9 0xf1c57d421786ba) (w 0x3ec085835d0736 0x90e09a8a8481f7 0x1564012c0190049 0x92124c55f177e)) (q (w 0x8c4334025803a 0x9960ee856484c7 0x9ee2ad85630049 0x227a152c3ad073d) (w 0x2db203dc89700f6 0xb8c54a42bf83b6 0xb362fa8688858b 0x273a177c3e10081))) (q (q (w 0xc3e1f0833b0822 0xeac1f088cf0081 0xcee33480408637 0xae292802b1049) (w 0x27242a286570899 0x7d41a3c7a917ba 0x20b40e485770f92 0xac41387870986)) (q (w 0x1e1c416834686d3 0x1d8c1f48240868f 0x1f9c58384dd1066 0x20721bcc02b104e) (w 0x2e5402f806d00a2 0x113424784e3020e 0x20b4410858b06f2 0xac413856d0c26)))) (q (q (q (w 0x17423685bc86f3 0xd1c1bc85431066 0x130c24d84910c26 0xac413878709ce) (w 0x26840c182aa8707 0x152442789930783 0x1ea43b18325016a 0x209c3f381dd03ce)) (q (w 0x15a21f0c4e70056 0xe0e01588270706 0xe0c0e983e10f91 0xda43c3802b104e) (w 0x264c30583c08707 0xc9405a89e70a92 0x7740f387a90ec6 0x139c01588270fce))) (q (q (w 0xde41a343c188d6 0x150c2bb87c90782 0xda41c186991066 0xac41387870986) (w 0xda601588271332 0x19ac45980e9001d 0x8c28288330a86 0xac4138613104a)) (q (w 0x3e1b485270986 0x3a60158577104d 0x1e1a1b4c92b16c1 0x1e0c1b443798a4e) (w 0x2084032837886d3 0xe0e0158827105a 0x17c02e89071065 0x209c3098383103a))))) (q (q (q (q (w 0x12945b043838056 0x28bc1da81810db2 0xf06416882100be 0x207449789b71481) (w 0x24e402182bb0782 0x1ea41b488330a86 0x1a4c34785ad0706 0x20b430086030ada)) (q (w 0x1f2400786130842 0xf06015882701d2 0xf861e68a550e21 0xf84265810706f1) (w 0x10844168821136e 0x62457682470c26 0x17a43fe866b0086 0xac41385431272))) (q (q (w 0x3a43e483691066 0xf044158829001e 0x169c28d43c18bf2 0x1e1c083821d07c3) (w 0xf0440e805f0a4e 0xda441985431272 0x3a43e4800f0c26 0xf06414802b104e)) (q (w 0xf041c1c3830f51 0x1c3c10e83cc8783 0x111453a87090b4e 0x34440e440f8576) (w 0x146a208c82d00be 0x10441bc840f020e 0x15cc2b682bb072e 0x19ac49c804311da)))) (q (q (q (w 0x6241b488330a86 0x20b441083c10706 0x1f2400786130842 0x2664015882701d2) (w 0x25f2007c02b104e 0x41c31d86390b42 0x3a62b983468057 0x10219bc3371139)) (q (w 0xef44ca4117822e 0xcf619e8040868f 0xb4c36589b30695 0x26fa1b4c429085a) (w 0xe2402043798d32 0x76c07f86ca8707 0x264c0dd80e68713 0x102073c6910632))) (q (q (w 0x8fc020431987d6 0x8e611c8040847f 0x1021a9c3530081 0xd6c020435786ae) (w 0xdde1bb804086b7 0x1021aac3550081 0xd6402043c187be 0xd461a8804086b3)) (q (w 0x47a1efc8cb0081 0x46c020411f868a 0x44e08980408237 0x10208cc1190081) (w 0xe1c02043eb8cc2 0xe2e1c58040870f 0x10211ec23d0081 0xdfc020437d86fa))))))) (q (q (q (q (q (q (w 0xce619c804086ff 0xe421cac3450729 0xd141c74391868a 0x9161a28244871f) (w 0x1021f7c3ef0081 0x237c02043ed87da 0x10464b38040881f 0x102209c9370081)) (q (w 0x274402043d987b2 0x110e3b680408863 0x102235c97b0081 0xb94020446d924a) (w 0x11c64ff804085cb 0x10223ac78f0081 0x294402042a7854e 0x1246509804088f7))) (q (q (w 0x10224dca2b0081 0x123402044a38d7a 0x129658b8040891b 0x10225dcb210081) (w 0x1fb402044c193d2 0xd161a28b72899b 0x102269ca710081 0x2b1402040f181e2)) (q (w 0x13ae4e3804089cf 0x1020bbc1770081 0x2dbc020451f8c1a 0x14b65d880408a57) (w 0x102297c8e50081 0xaa4020425784ae 0x81610280408553 0x10229bc8870081)))) (q (q (q (w 0x267c0204539968a 0x15602a80408a93 0x1022b2c9630081 0x52402040998132) (w 0x121e24380408293 0x102088c1110081 0x65c020426d84da 0x3860708040832f)) (q (w 0x1021e9c3d30081 0x242c11a4041861e 0x18f44be430f88be 0xa601480270a2e) (w 0x404429824302cd 0x1ba22fc7d50396 0xec3b7406f8262 0x59c0b481d900d6))) (q (q (w 0x59401d82188acf 0x268457f403b80d6 0x1dbc10080b514fe 0x48c01d816d03b2) (w 0xee0e781010ace 0x364163833d06b1 0x29fc219869115fe 0x8620b2c201016a)) (q (w 0x225a10cc76f03b2 0x594091807514ae 0x1524037803b0432 0x122c4b5810108be) (w 0x139c1f583fb104a 0x27ec3ff889b0b0a 0x73c2ab853b085e 0x16341eb84c30ac2))))) (q (q (q (q (w 0x2f422d86b48077 0x130c43b889b0b0a 0x1454283851b07ae 0x6ac29d803b0212) (w 0x73c294800908be 0x164201dc42f0ac2 0x1904033407589ca 0x183c2e186c91132)) (q (w 0x2f945708441060e 0x10bc3ff85f30d22 0x19e34d8191113e 0x120457083f50411) (w 0xb342c88b230586 0x8a43ea868900ce 0x233c4b68acb0756 0x27ec01d8075065a))) (q (q (w 0xee34d842f0732 0xec033c5290f25 0x117c0e7403b87a6 0x844107820312d6) (w 0x1da01dc42f0076 0x4044b788970bc2 0x1e4c101845f0aa2 0xa6410781cf0422)) (q (w 0x171c03b40758076 0x225c3fe86d882cb 0x1a5416c84c90a62 0xc8422083f5125e) (w 0x19ac43b889b0d3a 0x2b6c098839e8407 0x19ac46d892f1732 0x1b42e189ac8413)))) (q (q (q (w 0x83e0b3816903de 0x5f414480850e9d 0x7140e082f11352 0x130c26285fd0c32) (w 0x146c05f8b250cf2 0x841d1803303de 0x1bcc107812313f2 0x102435986fb0dc2)) (q (w 0x80c44f820907ea 0x10842c28acb0faa 0x9bc03a88771136 0xcb44c881071356) (w 0x233c1e383b50756 0x25b4114803b0532 0x80e42985290f26 0x1f5435a86270a3d))) (q (q (w 0x82643b87ff1136 0x12c0b4851100f5 0x1bc433e82b504a6 0x1bf421c81330db2) (w 0x227c56d82090af6 0x2a2451a81cf09d6 0x132431d863d0666 0x1a541b0836505b2)) (q (w 0x21dc44d84210b0a 0x14a43c9826f10a6 0xec14c82030cd6 0x40428f81ce80f7) (w 0xc4c586413381e6 0xc6c28f843b0aca 0xe1c29b83f5039e 0x214c03d840b0faa)))))) (q (q (q (q (q (w 0x1e4c3ff820300ea 0x24cc3b742098a52 0x82422581d90756 0x102c3ea813302ce) (w 0xec14c807b07ea 0xe1c294879310a6 0x225a03dc7ff0406 0x132435a41338b8e)) (q (w 0x227a0ecc66b0d2a 0x1ffc03a85370266 0x1e4c429807b0486 0x1ee10183870a52) (w 0x172c44f869d1305 0x14ec03d882500ea 0x82629483908407 0x226c39282dd00cd))) (q (q (w 0x132403d882510ee 0x1a542fc850d0ede 0x24e42ef889f0cd6 0xec14c857b0406) (w 0x33413a80c880cf 0xd841af81b3035a 0x16e451a84b10c7a 0x1ec412885300ce)) (q (w 0x1a542fc850d0ede 0x24e42ef889f0cd6 0x19e01d82990406 0x18f439c81050ef1) (w 0x111451a85830a36 0x167c33740c9890a 0x2e543868329079a 0x41410b813113f2)))) (q (q (q (w 0x141c2988a011512 0xe0c3c980c903b2 0x161403387d5137a 0x21dc3ff889b0842) (w 0x1ec412885300ea 0x19fc49c82bb0756 0x132444f869d0406 0xec14c866b0d2a)) (q (w 0x24bc07d827e80cf 0x226c34a84c900ce 0x1ec412885310ee 0xa6433582030cfe) (w 0x82421f40678076 0x8643c940c98d3a 0x32406883830312 0xfd421f8441064a))) (q (q (w 0x226c44f869d00ce 0xeac03d885300ea 0x80c33f89390576 0x19e01d82990cd6) (w 0x19a03ac9f902d1 0x19e03d88250b96 0x1ee0858bcb069d 0x225a064c5311629)) (q (w 0x1d3a033c06702ca 0x59a07dc15702a2 0x20420b2c1010396 0x6ce19683630f3a) (w 0x6ca101c10316f5 0x8b4115892f080e 0x82601187d48367 0x1cf20c9c3b10325))))) (q (q (q (q (w 0x5f4614420f8b82 0x16fc0b884308423 0x5440ab84190bb2 0x9741be84d30552) (w 0x85e292885282e3 0x17210cc02304d1 0x1494434422b8b96 0x19043288356845b)) (q (w 0x25bc50584ca8487 0x9b6136889e84d3 0x10a453080df143d 0x137c0f0427587fe) (w 0x87e10f87a083c3 0x10a213fc43505d9 0x149441342a9866e 0xb1e1d685208587))) (q (q (w 0xda2166cb0b0941 0xb761d583ef020e 0xbb604d811b0351 0x249a18dc6970b21) (w 0x296c10e4329855e 0x41c0054337820e 0xbec25b87628017 0x272a17dc7e7055a)) (q (w 0x554291433d8006 0x29021abc6670a1e 0x4c406f8365049a 0x24bc02988da81bf) (w 0x194527845880a7 0x93628386fd0da6 0xd6628d84a70899 0x12821afc5251049)))) (q (q (q (w 0x292452a889d052e 0x15b42c587fd14a6 0x2b5a1b1c1e90ae6 0x1abc023873b008a) (w 0x1354410882d14b2 0x144c31c85a8808b 0x8a4022845b0952 0xfbc1f58a0f08f6)) (q (w 0xd8c419855b0ac6 0x3cc08380f908e2 0x14ec54e84b50b16 0x20a441087e7105a) (w 0x3c40f81e90c26 0x30ca1ccc5270f0e 0x1d8c26e804508de 0x11ec4fa81a903e6))) (q (q (w 0x3e41f783eb08e2 0x162c41980f3020e 0x20b41b18a9d096a 0x7a430988291042) (w 0x1e1c1cc800f103e 0x10dc41540458a4e 0xc9c17a84a086c7 0xda40248079113a)) (q (w 0x23440b68b11061e 0xda60f4856d020e 0xf441f985c1164d 0x20b444e84a10852) (w 0x1c440f481891052 0x7a416641898ea2 0x11e415c80cc859b 0x25cc4f182fb0ec6))))))))) (q (q (q (q (q (q (q (q (w 0xab414880ad059a 0x5b409180490312 0x1b3430987e702ce 0x219452c86c106d2) (w 0x150c2c3857314aa 0x207c022854103d2 0x20a42938787001e 0x2b63e4882d1042)) (q (w 0x20742e0833906c5 0x1d8c155806d00a2 0x8fc0f981b502fe 0x27d439d81a9034e) (w 0x41452e847b008e 0x11c41f580ad01e6 0x219416e86c106d2 0x20cc2b98a5514b2))) (q (q (w 0x15b402285430a82 0x20a441087e7105a 0x1e1c007881f03d2 0x15dc3e483990a4e) (w 0x102022c56b0586 0x42c18740418cea 0x1a5c1f78688808f 0x1140018824815b)) (q (w 0x11602288251396 0xd7a007c00f103d 0x149c074410b867a 0x1ea40f1833d104a) (w 0x3c0858827008a 0x1574039400f8ad6 0x14940118066808b 0x3a61c6800e80e7)))) (q (q (q (w 0x42e3428a170d0d 0x24ba0c4c1d31435 0x38a0d3c4091782 0x197a0dac8790d6e) (w 0x165c11c87590982 0xfac23684110676 0xce436d8af90f0a 0xdc211fc66705ca)) (q (w 0x5c45fc4285850a 0x5c6060878517ee 0x574130841b15ed 0xa4620a8b5c84c3) (w 0xb0e3ca85250011 0x14943c942918522 0xbee2bb82c285bb 0xef40ad84d317ed))) (q (q (w 0xb0c2b880430f26 0x1e3417d87810cd6 0xc42148c0c10522 0xffc30b42c38596) (w 0x49c09886a685f7 0x127402589ac861f 0x1b9c377830f131a 0x15143e1433d974a)) (q (w 0xcb419e435f8a86 0xd8e011876e867b 0xaa40c98a4d14d9 0x151c2b68721091e) (w 0x27da0c9c66b03d6 0x9b644b85c704da 0xd52147c28f001d 0xd52154c3eb07f6))))) (q (q (q (q (w 0x9b21b4c6450cb6 0xf04070426d8a4e 0x30540a2808281c3 0x20e1c181fb001e) (w 0x8e424383210435 0x51629c82210706 0xba42de40838106 0x5cc15e847d0936)) (q (w 0x7ec0418015027e 0xe0c1b481770a72 0x3bc2de4015828a 0x1a7c312861f0c46) (w 0x7ec1c1843f07d6 0x280c011869e8107 0x10fc1368083054e 0x5cc0a381fb0706))) (q (q (w 0x38421886910436 0xda40bb81fb002a 0x14e411081450706 0x25745b2826c802b) (w 0x14a4136851d002a 0x20e2bb87cc802b 0xfec14e85430099 0x26ec3db404d802a)) (q (w 0xbbc1d58529009a 0x5600a83fb053a 0x3cc0e389b50f6d 0x141410c8015022e) (w 0x3a00ac26d0006 0xa2c007404d8102 0x38647f800e8103 0x2bb2077c3970ce1)))) (q (q (q (w 0x1724007413f8c12 0xfe417c8700828b 0xbcc1938429085a 0x1b7c264829e838f) (w 0xb4c3fd421b8c6e 0x10b402484290712 0x3fc1dd816d02ce 0x11b412a828484db)) (q (w 0xfac23a833b006e 0xde11e837d0672 0x245429f854d03b1 0x1f5c3e887e30006) (w 0x8143e942858fba 0x73c3db428b8f46 0x7343c04205840a 0x21f43bf42a783b6))) (q (q (w 0x7443ca42a7854e 0x1e5215ec91d0fae 0x1dba169c4630dba 0x190423542e98006) (w 0x16402d841906ea 0x75c3e940598672 0x2abc0ea42f98f22 0x75c1028c0483ab)) (q (w 0xbe40ea814f039a 0x14a40a3814b0282 0x78c1458c30840b 0x5040ea82050fae) (w 0x52e29481470296 0x1d743b881df0f6d 0xe412184bb0a5a 0x72408c8173010e)))))) (q (q (q (q (q (w 0x10840b0822706fe 0x1e42043c14b0a52 0x5cc0cb80590dae 0x584113837f022e) (w 0xa2e1bf8b02840b 0x8143db81df0ee2 0x10840e4814b010e 0x26bc14e41df8a52)) (q (w 0x122a14ec2b3112a 0x77c079829d0a3a 0x7243eb82050f6e 0x21c0a585290842) (w 0x45c29388f283bf 0x24c3ae420583c6 0x77c10281c902e6 0x1d82049c37f0296))) (q (q (w 0xa2c0ea80590dae 0x8140b981970126 0xdfc0e481df03d6 0x14a42108161044e) (w 0x2c0a02cc0870296 0x75c0ea87b7022e 0x52c02c81ab039a 0x1660e4837f0a52)) (q (w 0xaf4043c17105b9 0x24e0e880590356 0x6ba0a5c5c5001d 0x8240cbc94b0db6) (w 0x1f8c29784130fa6 0xce40cb41af8672 0x44c28784a2832f 0x1f5461883df0fa6)))) (q (q (q (w 0x46c56141cd8006 0xe9c0e681550fa6 0x1d7c0e48421083e 0xa141d580030faa) (w 0x6bc1fa86770b0a 0x73604980590f02 0x1f4c04d843101a9 0xb9417582e102aa)) (q (w 0xfd414283ab039a 0x19dc3af85850392 0x6bc00187d5032e 0x35604980590f02) (w 0x30c20d7c9cd09a1 0x1f4c0d783d907be 0x65c06a837702aa 0x1f1c19c80030faa))) (q (q (w 0xc3ea40d58126 0x24e04980d50cce 0xe401e81a105d1 0xc3c9874f03ca) (w 0x1640e4815702a2 0x52e480814a81ab 0x52c06a853b1229 0xa641d583d90832)) (q (w 0x5dc121846b0a56 0x99c3208339081e 0x35633380930cca 0x1d3a0a5c00301f5) (w 0x5c43c941518006 0x65427b87e882e3 0x16c10081bd0032 0x193c325818506da))))) (q (q (q (q (w 0x13f45714177815e 0x5dc1b78419013a 0x5c400b81e505d2 0x46c089814b02a2) (w 0x1640e4866701aa 0x6e40cf40d58126 0x227a0bbc09b0862 0xeac1ec89c11506)) (q (w 0x1064335837702ee 0xd6c04d88970532 0x5de3ff811b0826 0x3c43a7805b0fd1) (w 0xb9420c83d9013a 0x5dc07d837706ea 0x13f419c80030ffe 0x35404981c905d2))) (q (q (w 0x149402c817103ca 0x1d6c0f4877080b7 0x7940f587948127 0xc74352844281ab) (w 0x1d64148893507ce 0x1b6c2de41778672 0x5dc0f487911296 0xddc20c835b013a)) (q (w 0x199c0ad8471074a 0xaf40e484210672 0x16402d80d50126 0x28b41608c3482ef) (w 0xf641ad80f10f22 0xce41bb82e50832 0x119402a40f19006 0x218c6098c37180a)))) (q (q (q (w 0x3c40918b930236 0x5c40f488950742 0xaf406a809302ee 0x73a02ac05900b6) (w 0x199c0e7405b82b6 0xb4c153805b06ee 0x16e02a81db00b2 0x11b420882391801)) (q (w 0xb0a078c7a707d6 0x2b6c30187c112c2 0x134c18a87bb09fa 0x23b42fc84c91802) (w 0x1ec407887c30cd6 0xab420d83f50f7a 0x73c0ad87a70832 0xa9c0ed82bf00b6))) (q (q (w 0x16e02c805505a6 0xa441f3823f17ed 0x5c4333815b06ee 0x16402a82a700b6) (w 0x76c1be8c0080ab 0x21c169405b80aa 0x2fda02dc05900b6 0x21e02a805906fa)) (q (w 0x3c62b085ef0159 0x3c402a837d0ad5 0x278c17440f180b6 0xf4108417182ae) (w 0x159404c847b0346 0x2662b083ef07d6 0x55c0b8826112a9 0x2d5204cc3390132))))))) (q (q (q (q (q (q (w 0x179400e801908a6 0x195433985ed0026 0x26426680ad173a 0x1640e4842101e2) (w 0x21c0f2805506fa 0x1d8204cc05b0ac2 0x4400b80a90dea 0x79402d80990036)) (q (w 0x44c0d14099810e 0x2bc0de40ad82fa 0x2b417681510296 0x5440ca8614815f) (w 0x55c100801881e3 0x6a404f81510297 0x6040bf82e301e2 0x2b41768501015e))) (q (q (w 0x6a407881a4815f 0x2bc20c809d063a 0x27628082ed015a 0xc641ec84190165) (w 0xd9c0df40af8a02 0xb1422940b38386 0x10640be817f0296 0x2d4006839d0166)) (q (w 0x109447685f9025e 0x157c14c866b0cfe 0x2bc04e853b0ab2 0x15402d80990a02) (w 0x79417485250392 0x14941258525010e 0x2b8c0448498801b 0x2cc0be819901ae)))) (q (q (q (w 0x27627e80b509da 0x13f404e82490b21 0x1a84054805b0392 0x108404c8055001a) (w 0x16c2e5877a80b7 0x1541be800f001a 0x7a4602808703ca 0x3602a837d010e)) (q (w 0xdf461881d117ed 0x3602c8055001a 0xaaa02ac5310b05 0x104411c8597125a) (w 0x143c17284d308da 0x1b6c01b87d302aa 0x1f543338c3106fa 0x1f8c3e383eb0046))) (q (q (w 0x1a5c02240378672 0x158c2ad8b4e808b 0x16e511806280b3 0x1142031c52502a1) (w 0x18c3c8857100b6 0x279428e805a80c7 0x169428d40878e82 0x2e343aa85350133)) (q (w 0x41c2e485c1001e 0x21c39e84530eb2 0x149c2f2409d8a76 0x21c24c8493093e) (w 0x24ec39f40a98e82 0x1fc42dd854f048e 0x307422984570cc6 0x1d0424f85e51852))))) (q (q (q (q (w 0x2be04384990926 0x2bc059c5c10ead 0x48c1f140af8e7a 0x17439f81e902ce) (w 0x1d640838455184e 0x27405787550cce 0x1d0424f85e50152 0x27604384990926)) (q (w 0x274057c5250f21 0x124c24c87410bca 0x51204ec087093e 0x1cf4229820f171a) (w 0x246439f40d7810e 0x1943e9801f092a 0x27643c882470312 0x1cac5a885250fe2))) (q (q (w 0x41c229844708ae 0x2743208c290eb2 0x35c3aa8c1d065a 0x126405487410bca) (w 0x1704043849f0926 0x26410e409d8e7a 0x41c39e809d0a76 0x21a04cc0a90eb2)) (q (w 0xd0c1d440878036 0x3c60ad80fa813b 0x24a07dc9b10431 0x3b410c409381aa) (w 0x3b6459821881ab 0x247a0a2c5cf105d 0x173c53a414b8ba2 0x55e1de815e82a3)))) (q (q (q (w 0x2e820afc1ff1389 0x7d426741718cd6 0xa6082802882ef 0x3a082c313001d) (w 0xc5c0074185862a 0x65611d800e8313 0x3a0cbc239001d 0xc7c0074199860e)) (q (w 0x696190800e8343 0x3a0d7c381001d 0xc8c00741b9870e 0x6fe184800e837b) (w 0x3a048c091001d 0x25c0074095812a 0x22e045800e812f 0x3a03ec07d001d))) (q (q (w 0x8f40074085810a 0x7361c2800e8387 0x3a0eac37d001d 0x96400741df84aa) (w 0x7fe12f800e83d7 0x3a100c25d001d 0xa0c007408f811e 0x83e12d800e840b)) (q (w 0x3a108c38b001d 0xa340074239850e 0x3e144800e8477 0xe4211ec26f0729) (w 0x404132423f84de 0x148c33180b28203 0xffc166872d0246 0x179422a845303d2)))))) (q (q (q (q (q (w 0x21c2498499093e 0x1cac22387410e7a 0x239a059c0a90eb2 0x1cfc34c81b9034a) (w 0x1943e9801f0166 0x30a4223872b0aee 0x1d040118187010e 0x7e04c80a90eb2)) (q (w 0x2ba04cc2b10e59 0x126424f85e5003e 0x7e3a080870926 0x21e21580990851) (w 0x7e00f80d70ea9 0x23b204cc69102ed 0x8042dd40a98816 0x11544a38522815f))) (q (q (w 0x2ce22985270eb2 0x4c42b68bb30965 0x2cc333816b0eaa 0x2543b084d909ba) (w 0x162c26a848300d6 0x7c39e84470e56 0x126424f85251612 0x114c29387590926)) (q (w 0x25453340b380c6 0x79c2a180b281af 0x149c3ac80d70ec2 0x30a403185251612) (w 0x127c2498453003e 0x3a411c401f8932 0x8841118807044a 0x58411381a502c2)))) (q (q (q (w 0x7c2b8874e80c7 0x1e4400f812e8167 0x30a403180b281af 0x199405740b3982a) (w 0x126405980d6815f 0x30540318493093e 0x16c00f40639852 0x16e60a801f8a3a)) (q (w 0x2ce10081af06dd 0xdbc21d81df07c9 0x6bc0ad8415029a 0x3543c840d786ba) (w 0x1d3c03187590006 0xb6410d406380b6 0x3561b083650666 0x162c262866d05ed))) (q (q (w 0x1d3c0018714825f 0x1c7c06a414d80b6 0x35633583ff0dbe 0x40c0b480270699) (w 0x81425c805a8207 0x149445640398072 0x8160d780e082ef 0x118210dc63d1685)) (q (w 0x1f8a110c5170956 0x1494456857716aa 0x199423785bb0cb2 0x2e12111c6810532) (w 0x6bc04087f9032a 0xeec469826c832b 0x804111422581fe 0x8960ed82248447))))) (q (q (q (q (w 0x89e56687f30d6d 0x10f2121c247001d 0x6bc1b842498372 0x37402b80d88497) (w 0x2a9c2d7898c80af 0x53206cc639026a 0x101430b40dd809a 0x83c0ae836e84ab)) (q (w 0x3dc198834c84b3 0x30dc100820481ef 0x96e45185c91826 0x914155833f0329) (w 0x8ec04081050332 0x70c1a841958402 0x5ec11d41198232 0xa3a0bdc36f06ea))) (q (q (w 0x1efc3eb41898312 0x73443d82550c2e 0x2d92122c8a50402 0x199419c8375028e) (w 0x62c4528201039a 0x976082823a84ab 0x954122825b10d1 0x147415988ad0316)) (q (w 0x5340a08af0848b 0x804122804d0116 0x62c4528665039a 0x179c55241419806) (w 0xfc45188a70622 0x22b443d866b034e 0x50442a851d0566 0x14c01742458afa)))) (q (q (q (w 0x101c1da857d026e 0x229c43d832d048a 0x22b40a088550cd6 0x52a017c51d0566) (w 0xec416589430bce 0x91633586df052a 0x1b7c4a18171053d 0x9561ff866b084e)) (q (w 0x19ac21385c7053d 0x2e4584425b8afa 0xaac05080a5029a 0x6a40d1818102fe) (w 0x472050c803015a 0x6ec0a68a3100c2 0x24c40be818102fe 0x107425f80a680c3))) (q (q (w 0x2fc03081c1033e 0x1b9435d81ed0042 0x14ec49c85e7091e 0x48c09c89310142) (w 0x17fc51280d50856 0x7f408b825b059e 0x9541d583c30f6e 0x15e42be85f9048a)) (q (w 0x21a41ff86df026e 0x1f5c451802f002a 0x22940a088550afe 0x229c43d866b0316) (w 0x147415988ad02c2 0x186100823a805f 0xc601980310a69 0x202050c3b50a41)))))))) (q (q (q (q (q (q (w 0x180c47640a582f6 0x7ac47840a78806 0x64009814c815b 0x22c0314013803a) (w 0x104200cc341009a 0x5740a4401d832e 0x72026c1d5041e 0x761f581d507da)) (q (w 0x21a017c02f1129 0xd741cd83fd025a 0x22e365847280c7 0x92031c1d100c5) (w 0x15c06d809f0162 0x15e05a8012804b 0x2c6196834904d1 0x49435f84010df5))) (q (q (w 0xa405aca150256 0xcc5a68bd48173 0x49628a85170a82 0x1b2c05d8ac90171) (w 0x5140ab40b9820e 0x65c0c4412b8142 0x1e0403287a2826f 0x53209cc35d0736)) (q (w 0x4600d8011002e 0x231443080650f85 0x1e8200bc39b115a 0x262a00dc7e303a6) (w 0x74c46885750ade 0x4e63ee81388283 0xa3a0aec0290281 0xa920bdc1a1012a)))) (q (q (q (w 0xb4421480530562 0x268c0eb83fd15a6 0x606017879482ff 0x29a2092cbed0249) (w 0x2a3c17e4189820e 0x1e941ae839b0a8a 0x2d2c062842a8317 0x1364247872100a2)) (q (w 0x13740f4835d0736 0x1f40ac8b3c818b 0xd5a03ec47703fe 0x22403f805b08fa) (w 0x15d42b783d480b7 0x18fa0acc1d30f4a 0x11820cfc3350a12 0x68e28b8b1b0a82))) (q (q (w 0x6a62a183e114d1 0x6ee33f82bb0cf5 0x1bea0ebc0150f2d 0x75c43541ed9466) (w 0x1d603a86fa83af 0xcb4549808b156d 0x152c097408b83d2 0xeb4045412f8786)) (q (w 0x22e0f483a31226 0x1f5a097c1e3025d 0x7f6453885500c6 0x36a122c9f91319) (w 0x15e0f98af300ae 0x2bcc02b84ef0025 0x1b7c2d940db837a 0x1e0212ac5d50ba2))))) (q (q (q (q (w 0xc4355425b82b6 0x4ec00586d30a36 0x202c196871300a6 0x4ee0d080d68017) (w 0x68610380e90875 0xd32103c0ef0535 0x96a12fc34b17c2 0x7cc06d414f829e)) (q (w 0x7ce2fc8aec81b7 0x287212dc2d5053d 0x98610080af0cb6 0x1064155833f06e5) (w 0x4a445242658022 0x99e29288a28253 0x9a6434854310e9 0xde40fa86910725))) (q (q (w 0x4ec00d426d8022 0x47a00dc1c9043e 0x27418687990136 0xfa44dc843b0546) (w 0x9b204dc01103ea 0x441bc83e90132 0x2760fa80d68133 0x35e28781530a45)) (q (w 0x56c082819904c9 0x2760d78667013a 0x1bea08fc6a90299 0x5b209dc3b5078e) (w 0x253c58d40b98172 0x18f410184ac843f 0x41c28a851b0cf6 0xaaa132c107129a)))) (q (q (q (w 0x44348426d8022 0xa0e00888e684df 0xdaa142c01107b9 0x441f242878022) (w 0xa2e008846c8513 0x2e12120c0110481 0x4420c428d8022 0x57e008815e8537)) (q (w 0x652073c01101cd 0x9bc21f40118022 0xa764a0826c832b 0xa0c0fa81050329) (w 0xa8e29288aa832b 0x31e11c80c7051d 0x10ea069c0d304a1 0x2de2128c1f50512))) (q (q (w 0x29cc44e42a583ce 0x66414442a78852 0x2920cac283032a 0x199410083750032) (w 0x83c1b74019839a 0x28e19580a2814b 0x532141c4e90025 0x208a144c08f010a)) (q (w 0x48400942ab82e2 0xa5412989b68243 0x1c2c35583cf0de2 0xe6c16b830f024e) (w 0x91214ac2b506ba 0xd741cd86fb073e 0x14e029839e848b 0x24ec12a8519144a)))))) (q (q (q (q (q (w 0xaee0f4857107fe 0x21ba086c10d117d 0x16cc46286df00e6 0x219a15ec5d50ba2) (w 0x2743ed403b8076 0x28403a42bf90b2 0x1a342e6834e80eb 0xee01d88a08583)) (q (w 0xe43f5865b1295 0x6940d782050472 0x88c43040398402 0x1eec15f886c840b) (w 0xcb43ef42239132 0x14cc05187b68473 0x23b2051c1af013a 0x4a15fc603081a))) (q (q (w 0x2a4c23942c3973a 0x27ec43042c5865a 0xee41948aea8597 0x5541a08b30859b) (w 0x72c09e41558cce 0x4013816d02d2 0xd3c1a582370662 0x10bc45b400181fe)) (q (w 0x4a445f41cb9146 0xcbc1d9834a8253 0xee01d889485a3 0x24ea16ac5f9040d) (w 0x225a029c3ff00a6 0x2a7414a42dd84ce 0x264098853b115e 0x233c4b687bb05ae)))) (q (q (q (w 0x17442942e180ca 0x25406d42e390ce 0xba629288a485cb 0x22fc436805d10b1) (w 0x21a401c885485d7 0x8040ad892085db 0x227c42f87e108de 0x29545b542f7917a)) (q (w 0x2c3c304828485f3 0x146a17ec697008a 0xc1e01883a30b12 0x136a184c107067a) (w 0x5b2186c10703ba 0x88c0e987a502ba 0xbfc0838309061a 0x21b403988a50b8e))) (q (q (w 0x2b2c17087da82bb 0x6741758699065a 0x21b403988a502ba 0x4920aec8bf05fe) (w 0x281419880f701ca 0xaec092c0490052 0x41c05d88d102da 0x4a415dc1e90aee)) (q (w 0xc220aec2ff02ba 0x12e414442e18b8e 0xc3610081af0022 0xbfc1708a291116) (w 0xa0400942e18c26 0x1a6429d8098861f 0x21ac3dc87d90a36 0x4c414a80470062))))) (q (q (q (q (w 0x41c467896d05ae 0xc461968acb00ca 0xa42bb880b1409 0x2acc0b680490a8a) (w 0x20a189c0ff03ba 0x1eb414080590132 0x67402e81a50d32 0x2d7c14284f080b3)) (q (w 0x6dc09f86530c8a 0x1ebc4ce88e9023a 0xbfc188831300b2 0xa5208ec46f033a) (w 0x25b416b8131060e 0xcb40328107119e 0x21d401c8861036f 0xbfc170819d023a))) (q (q (w 0x4940b6403982ba 0x4760f4810711a2 0xe617f82bb0071 0xc408188050a2d) (w 0x198c1968107067a 0x72c445412588de 0x149442a42859452 0x171c0928284852b)) (q (w 0x21aa092c2ff0c26 0x912142c8a300e6 0xb440c781670262 0x69c0c88a6505aa) (w 0x145c28d86350a76 0xeac14280470b4a 0x2d1c08388cf12da 0x64629282ec831f)))) (q (w 0x5dc092819d031e 0x1b9c1ed842a824b 0x1e410d8bd50602 0x5b436180490052) (w 0x2ec083844902ce 0x56c0e887d880f3 0x1e414a82011242 0x1e623782150b8e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,397495997264963555339608857872028234129433),(1,1843287),(2,16107708528),(3,1134990675491397656),(4,123709420666904),(5,27808466970370566084870168),(6,100609676443681),(7,792724804889280552),(8,69822587354720232603557928),(9,14631420108),(10,12953264180),(11,9298167919532173131801),(12,8523220004908327936040),(13,41875043063189804418977480918052438049),(14,1139511322648936488),(15,968354193227153448),(17,2072663),(18,4868318109604165922084120947654791),(20,29138735931397),(21,55531981414425),(23,123159664861280),(24,37936842579973),(26,2474706541639984282934696663859250),(27,824245601549320222),(28,35725517667984586407378864534381199385),(29,963838496421363776),(31,68723168157741),(32,9334921798840124416052),(33,68727664812092),(34,1139543211977056444),(35,6778429445),(38,968374534258720808),(39,14508290530588405591506951),(40,15089733920108537126920),(41,2150187977402275921291882105503784),(42,12913153244445148430356),(43,596752993067360545410701729928),(44,5132021616356825766908378441121820),(45,118209782096009),(46,139101174423664),(47,106115153920052),(48,8523224525002375233576),(49,477417298320416793),(50,3911146629077854822425),(51,123709421002838),(52,131954348843060),(55,247720521171632135),(57,16980385985),(58,170158797070188605132299327490936994332676),(59,123708011634800),(60,38385819376160719894021932592977477657),(61,4026966021),(62,8523364123394603802664),(64,828753601908244520),(65,100066162122806),(66,9195020328),(67,262463238002880242657853120534),(69,2150190462954056241911740909166612),(70,6789122481387425939589),(71,9195003944),(72,84122371432488),(73,1008889889078911009),(74,9731907624),(75,10268778536),(76,77380587593326033642971293),(77,42041297974713053777782625461240733749),(78,7932969247039175237672),(80,68723436593172),(81,37222745077942598937479519915854856217),(82,7010591510956447162408),(83,68726389481519),(84,68726859161631),(85,869283249036443676),(86,9076883578784056729640),(87,1040455772025577512),(88,4612190472166879698964),(89,8523265061247782141992),(90,1182029340868144108716014559615602986145882116),(91,1966310),(92,2150096366211927157926111035449364),(93,35738087759897),(94,16980295780),(96,15436283928),(97,10201473048),(98,2150175605558518035345051746508817),(99,69520023849412203543560232),(100,2150173128469403014051072993058836),(101,355810759982284808),(104,32038858784290777862602780),(105,91300921871206619983361405282044152583069686500106244),(106,37783064393052364340650006),(107,1108003719121985683),(108,3800475183379724541977),(109,72845824128356207287140392),(110,689131016531509288),(111,17613569171887772042394912835011551239),(112,8892199939422297325608),(113,14905446628855503986720),(115,544756488549490769625015885969),(116,106115288473640),(117,7010591510957521100953),(118,8187994189),(119,7382474811),(120,824246153117728854),(122,2150098845719558013830939430526982),(123,29139474259987),(125,5838708761),(126,7932964725840985636894),(128,477437092348272665),(129,238718269719232517),(130,106114751766568),(133,77380587633871627583193260),(134,126458199507046),(136,7895895596213285339188),(137,86321663205428),(138,10200883224),(139,86321931657268),(140,6936804518167793008680),(141,86321663090740),(142,1967606677190643460124649269215257),(143,57429880105957135337177220),(144,77379554427031422361657501),(146,314456632552615124826528523564148987330585),(148,126452159529056),(149,2535578529251208416403032958664724),(151,563003284164976669),(153,14362222678),(155,8892159400976323084328),(156,5829873772403481829406),(157,14610384314609596538926),(159,1085494518219137190),(160,262472607583828638954497974276),(161,689133764974657566),(162,33853944789819433645621292),(164,7932928714642998607924),(165,277332120254960645426268094510),(166,9798992004),(167,968374535332282392),(168,277331515718263861816842534956),(170,7932969247590541787283),(171,563009331411722260),(172,34156065550742351100764185),(174,4665261250009924714733460621951001),(175,544756488549346652786732925064),(178,17044376592406),(184,68723839303727),(186,3318039),(187,138552894521440),(188,32040224005501062019063812),(189,869295894159302696),(191,262474119515861905838128300063),(192,123159664394264),(193,968376734893375635),(194,97318390079528),(195,436896446344929305),(196,563009333559205913),(197,279806488991789439804267298845),(198,9445818447607085523036),(200,72846303995870162327093288),(201,37782843009592837372649489),(202,9445602261633114284072),(203,95118829191208),(204,106114751782952),(205,139102583488540),(206,16107044928),(207,67076786413587),(208,58337681405927364815429672),(209,6571740900061313391918727318110212),(210,132504104607784),(211,67073900716079),(212,563005485268377620),(215,106115288719400),(216,1153060608666992819),(217,262463237633904821090837110809),(218,2150098845719262843409411208265734),(219,20605184122653270007675657025829011481),(220,106115287646248),(221,68727664771117),(222,132503030603816),(223,97318524297256),(225,90718635196456),(227,15089914069592599502880),(229,869295341718765664),(230,101717107744808),(231,123709420699676),(234,101717106917416),(235,54979876782104),(236,2535563672762327775647406762737694),(239,100617059360808),(240,508960090381066257),(245,127005338427432),(246,2150098843603384418182525373112345),(249,127008022773871),(254,8264961087021922131993),(255,127004801294376),(256,127005875298344),(257,238718270792998917),(258,1135034108012314664),(259,307042379113811718018055897116),(260,139102583504926),(263,100616522227752),(264,101715093651496),(265,25994303446171228477571096),(266,8523364144829711179829),(267,123707272642614),(268,1015895),(269,3689587533561049694212),(270,50581091942425),(271,454914143456403476),(272,11953940570859320279044),(273,569483248852803340241245290524),(274,3911007016939516305433),(275,14942277067156016381956),(277,139101174423593),(278,118210385674304),(282,454892702778163205),(283,10773348923201055662084),(284,17614360195764928077464282705336410133),(285,828759099600601128),(286,864792843481686057),(287,833265996822650921),(288,9335137974922719256721),(289,792723703497818151),(290,144296672407940112621933042039261132537860),(292,77378373754336014173110312),(293,74356059205296692592427048),(294,144295842208419548150852506649060173922333),(295,56628540252207),(296,58337681387912967446847645),(297,10847144907794660253702),(298,7181353025),(299,626453277218297643832818499608),(300,7932955736791659372584),(301,33854018585804027250221100),(302,7121271969902220083240),(303,2515281253486273275493363101171732),(304,69823399074513722052698152),(305,139102583783488),(306,309518863434057453389312499737),(307,14429225056),(308,1135030264285339712),(309,53881573204018),(310,12483674284),(311,106115691282591),(312,3209981195944777162772),(314,2515281253788209550963344176021526),(317,1139542661952815261),(318,97311141625911),(319,8892393619496854085817),(320,1153054011261837488),(321,119860794851473),(322,139094932586560),(323,106115557081140),(324,9799016488),(325,139100905914420),(326,106115691372716),(327,828759099466383400),(328,860288144343277592),(330,118209714585654),(331,18611342099260499994968268333807779889),(332,16913186940),(333,105015642783903),(334,465518049390856844449347174540),(335,33854018585804027250196524),(336,35737349382169),(337,131955824656480),(338,436862909226819591),(339,122105418783588136345870353),(340,9334921797192131969076),(341,20771337532985030035273861553694343174),(345,139103255052384),(347,68723033874452),(349,2069045965934432131711322768605209),(350,123703380500566),(351,68726389334047),(352,17614299333679325161672000255096422404),(353,76473450434699700372865184),(354,144296838723723622877905582458428570394628),(355,35738087759892),(356,563003285104500761),(357,117659959001142),(358,35737819324461),(360,32439150026772),(361,1008892088639037473),(363,2515281253486199497524266913726486),(365,9961593115210722435078),(366,6711672918),(367,391851654649405462),(369,9335016333195713445942),(370,8892312515668482334760),(371,1108003719121911891),(372,126458266435680),(373,8486060781839684468790),(375,106115556941876),(377,35737282355232),(379,72539681706964706037923870),(380,262472607583828645553581236270),(381,4612145421877625937973),(382,9335137995815923589277),(383,67),(388,252569994738673559923975323673),(389,1040432129908023431),(390,8523364142088850939944),(391,9445818460257711128752),(393,29319624262902701306912793),(397,9335137992517053186208),(411,563009880362090521),(412,12282388532),(418,85772107948053),(419,563000535318700052),(424,846777896022474804),(425,9002857885867223318580),(426,9002857885867223187508),(427,118210789040275),(428,32039928785531688605392916),(429,828757449729155124),(431,138548934877277),(433,139102583390224),(436,1022420481855356980),(439,855785096552431766),(445,5192923329948073366995185383612572),(447,101717107744820),(455,864792845495762997),(461,1491011),(465,247727118711201797),(475,68725651234845),(499,16912449560),(501,16980549684),(503,139100905775156),(509,139101174472756),(521,9334881264244320411700),(531,563017027993190445),(535,139103321989303),(546,68727664648261),(551,224307217989731),(558,12885426217),(560,1459221259950268420),(563,8523224525002106986646),(564,7637807818416556523665),(568,968361341596360756),(572,436884902009765913),(575,819287),(582,1153060607525888052),(583,15053020595190753755202),(584,968380035038961716),(587,391835709247488007),(590,29138736037896),(592,436884902143983641),(594,4949373464362417805378079053742104),(602,32040260898990305996644372),(606,68725986967572),(611,563017030409355284),(616,15436333086),(619,123314603042287727034376258),(624,56628540227631),(625,277330608654923736974124138512),(632,76473782561672966346342588),(634,1139543211977056432),(636,436900295508213808),(645,30830818381368988665061396),(652,35737819283488),(663,1139511871331786804),(664,745492),(666,30240126828564),(690,1080950232232017972),(728,4095641094161963606038),(729,7181353014),(749,8523251546600273862791),(757,13429734148748914294828),(779,4612145421877625995317),(781,76473450461721297935818940),(814,50581561843732),(822,8389353532),(833,1108018014988288207),(837,3689718120907678990340),(851,1751936540138848260),(853,1769950938648330244),(855,1787965337157812228),(857,1751958533056086060),(866,869283245211238428),(869,292763115857379348),(870,3350799),(872,3186967),(876,262470492037476332793191841836),(879,67077591801911),(881,3318049),(884,3252517),(886,3350821),(889,3252519),(893,1783483730447679532),(895,1819512527466643500),(896,1842030525603495980),(905,548888),(907,3252549),(908,3318085),(911,563017030409134125),(914,14610298737421724516418),(915,5839020087),(916,3318111),(918,2150098845719594947859730302967830),(937,876647),(961,1139543210634780829),(978,62128917159968),(1018,562980193548083220),(1020,8523251547150365376678),(1022,8389435469),(1024,1108003719927611415),(1033,454893802491289620),(1034,562980193548083225),(1057,5756068777312087449624),(1059,549493033964593171),(1073,5839044630),(1074,15053020599040051101762),(1084,238713322386694149),(1090,131953609973814),(1093,16107618358),(1121,10231693532856356373797315841030132283000316330024),(1126,15436611648),(1127,32989040255001),(1128,29139205824534),(1132,60477502054422),(1133,34088551882774),(1142,8389509182),(1147,5839028244),(1148,16107372568),(1155,68725986730013),(1160,35738154885152),(1161,32989040254996),(1162,8389361724),(1163,8389492796),(1164,35737819299878),(1165,131955757457494),(1171,32989040255012),(1172,32040223973969267557703684),(1173,1139531116677685405),(1175,34088551882790),(1181,35737819324454),(1182,53331817308189),(1196,117660629868608),(1197,117658348167254),(1206,30240126828569),(1210,53330877587476),(1211,37386952409108),(1214,29140413874201),(1215,30239120154649),(1218,15100371030),(1222,30240126844950),(1224,9298122869237550063666),(1230,8523260544995784310824),(1234,563017031214342189),(1236,113260906021007),(1243,33539064520742),(1249,138549069316183),(1258,32040113230447832709193772),(1264,15436791894),(1270,37387422310420),(1276,14647012062339038109700),(1282,212945636025492529259076435972),(1283,7121262956098378498064),(1286,138549069316193),(1288,34088551653395),(1294,7932955736241568268447),(1295,307041168527758110209454997532),(1296,725166955476254736),(1298,3691388975),(1299,7674638256169058181253),(1306,68727664689229),(1307,869283249304879120),(1308,279253416822431769),(1309,68725986951200),(1311,68727060865084),(1316,68725651284027),(1317,68727060865116),(1318,8187682863),(1322,1824016129711505474),(1324,1783483733065171010),(1326,2150158270771006118223683948429316),(1327,1108018014988132518),(1328,35737819324438),(1329,7382458423),(1333,563017029805154349),(1339,105561505751093),(1340,53331481591825),(1348,68724979900441),(1353,463906499438460975),(1358,55531511422981),(1362,32039744295566358048260140),(1364,292756517445337105),(1365,436884902144081949),(1366,35738154688537),(1369,436878302859436054),(1372,15033098307),(1373,15436529718),(1374,15100198979),(1375,436884902009823261),(1380,548917),(1381,30240126787609),(1382,1823994134646661126),(1388,262463237744553761983627837444),(1398,130857387614374),(1406,29140346839060),(1411,68725986926624),(1416,454899300049461268),(1417,9335047910074916995096),(1421,454892702778335252),(1426,309517049787010571166800076853),(1428,391847256133115929),(1434,7181320242),(1436,16912310364),(1437,292763115857453076),(1444,306278311980670996),(1450,968389381894627487),(1454,86871619936280),(1481,8264965591174996852832),(1482,1842008533156143110),(1491,722987208043732520057752944644),(1495,1008892088639291413),(1505,19948751938817560292696068),(1506,1008892086827352157),(1508,127004733988935),(1511,309517049787010571166598676524),(1515,2515281263158676087210160513318932),(1523,436871705521192977),(1524,132506654990502),(1526,55530840432660),(1537,15033172009),(1544,15033311328),(1545,16107962464),(1555,80273342496881),(1557,15033262167),(1563,15436873824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690081 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x41c0e880b902cd 0x3945f640b985ee 0x12405a8a0501ee 0x2ec083816702da) (w 0x24ac17240b5808e 0x63e3eb87b70126 0x99c05a81d10a4a 0x1e410282ff0172)) (q (w 0x11bc0928225042a 0xe617f815d0072 0x263408181e71785 0x67c09188d1093a) (w 0x229c59a85030a46 0xaf4331832d08de 0x17542e988b90b66 0xb8a01cc2ff0072))) (q (q (w 0x226c17f81b70266 0xbfc15d80391142 0x2540f2876e80f3 0x8a451280810856) (w 0x25b4029838f048e 0x226c1ae83ff1276 0x1f52029c0bb0842 0x13ec52f82fd0242)) (q (w 0x2d444f81d10d2e 0x80433288970b8e 0x8943da805310a6 0x225444c889b05fe) (w 0xe445080790076 0xad448940398432 0x1e940a040538a6a 0x84189822303a6)))) (q (q (q (w 0x229412c8155003e 0xbac039828d035e 0x216445f82ff10da 0x11e4094401f8a3a) (w 0x14c57e801f0772 0x7e14982ad020e 0xe403cc10700a5 0x215c0e5886a812b)) (q (w 0xf141a782330626 0x164309888a816b 0xa6c50e4059909a 0x2ee146824a8173) (w 0x2bc32d80b90f9e 0x198c15680590402 0x7c05a857708de 0x8b202cc51d05fe))) (q (q (w 0x804057865b0176 0x198c1568059052a 0x166083801f08de 0x14c42aa87170e61) (w 0x19744f684ab08c2 0x2c441a781e90462 0xa4c17f82250d96 0xe402c81070772)) (q (w 0x1e41024059812a 0x7e01c801f00b2 0x2ec1a082890021 0x19941008867035e) (w 0x2c4444b405990a6 0x8c1568059020e 0x7c0868039012a 0x6ca00fc01f0532))))) (q (q (q (q (w 0x22e4083853504e6 0x5b201cc35d0736 0x16629a81dd04f2 0x48c09382e70d15) (w 0xd2c02c88b105ae 0x198c409853500de 0x41c196820308de 0x41c409828480b3)) (q (w 0x16600f803900b2 0xe402c846f0429 0x16c0af4039803e 0x9ec00984f3013e) (w 0x56c20a892b08d2 0x5643dd87db146e 0x22945f387750626 0x21b417580730c26))) (q (q (w 0x220c28e85b3003e 0x166083803910b2 0x89c19880e50345 0x5d438c8049027a) (w 0x38c43c816702da 0x16409481e90aee 0x16cc00f8883020e 0xc4a02cc51d0072)) (q (w 0xa0a02dcac90a3a 0x39c04d406f89e6 0x41c10f885680e7 0x24ac037807280f3) (w 0x281c03c853b0106 0x1eb40838be70ece 0x1f3a039c23f109a 0x8ac22e40798aee)))) (q (q (q (w 0x300a02dc05b00e6 0x16c14a822d085e 0x113c13584a080b7 0x3dc0728b1b04ee) (w 0x5b402481b50662 0x1ce0f481c702ce 0x14742d98095820e 0xe400f805b1592)) (q (w 0x27e29287b68137 0x87c29d861b16a9 0x119c1f882a304ce 0x7b205ac46f02b6) (w 0x1f5a05cc1d105e6 0x172c05a80b90a4a 0x89414a82c7013e 0x41c564851d0b66))) (q (q (w 0x16c210823d0136 0x16601c801f00b2 0x16e42b805d10d5 0x2cea04dc5cb0b92) (w 0xe400f809b020e 0x204c45b403980b2 0xd5c0a64059820e 0x13fc513846f0616)) (q (w 0x164430820b064a 0x1df42e588c9141a 0x22441898be70f86 0x21d428e810700b2) (w 0x22b42e580768137 0x22fc02c88610136 0x16601c8875003e 0x41c02c807302ed)))))) (q (q (q (q (q (w 0x7c01c8891118a 0x41c40988968073 0x16601c8023003e 0xe401185cb05c5) (w 0x25202cc01f00b2 0x227a039c8771136 0x172c27e820d0636 0x15840838aa90ede)) (q (w 0x8943da8073112a 0x226c43b801f00b2 0xa6200fc0390046 0x2b6200fc01f0072) (w 0x14c09881270746 0x3fc55981dd05a2 0x7a011c35d0736 0x16b449740398b86))) (q (q (w 0x233c029825f040e 0xcb42708023020e 0x8e00f8753003e 0x1662d5805d1575) (w 0x233202bc92b00ad 0x7c2d5803900b2 0xeb416240398046 0xffc53082cd0852)) (q (w 0xe8c1ae839b04aa 0x47202cc1e90ae2 0x1642bb85711592 0x8e201cc01f0072) (w 0xd741cd83b9075a 0x8e202cc32d1526 0x10a449382af07ee 0x7a40458059085a)))) (q (q (q (w 0xcb4549835d0736 0x1ce10c889a80b3 0xe601c85c5003d 0x8dc0188b490745) (w 0xb4437d86e90b82 0xc64b688cf020e 0x1cdc35580471145 0x180429885830a4a)) (q (w 0xb5c1038131024e 0x25b402984e10062 0x14741968acb119e 0x2e9c4be4031820e) (w 0x16a023c1070436 0x882029c5c10b86 0x1a9c38c822701ca 0x41c02386e70dd6))) (q (q (w 0xc60188052808f 0x147401882bd114d 0xacc001803a8063 0xec56480308077) (w 0x12402340318b8a 0x41c0b3816d0052 0x14940c788aa8077 0x954112803b03a2)) (q (w 0x170401c80310a3a 0x170405e801f0b86 0x2af443d4031803e 0x171401840478432) (w 0xc600f8039008e 0xc4a01cca270299 0x170401d404780ca 0x21d401188610036))))) (q (q (q (q (w 0x15c402387c30532 0xc444888c5003e 0x15dc02c811c8037 0xc446288910036) (w 0x7c2e2801f0ae2 0x22b429282988037 0x9200dc0310036 0x7e513814d00fe)) (q (w 0x1d44fc804b1319 0x244c09d80a1048a 0x962e781888047 0x9401182350611) (w 0xbfc335832d034e 0x5e2012c01b056e 0x146c0d484450066 0x150c0c483370a0e))) (q (q (w 0x19ac01285b3097a 0x962b881070036 0x59a018c289001d 0xe6c1d1803393f2) (w 0x11140a8404786ba 0xcdc0d4851b0a0e 0x2b242a184bd0312 0x15cc08382b70b86)) (q (w 0x96012801b0cd6 0x19ac011c1a70045 0xe8c011404b856e 0x211a011c2b70cd6) (w 0xa40158a050662 0x5b402480230076 0x6c33582ff02ce 0x5f44d480308047)))) (q (q (q (w 0xb72015c1c1038a 0x2018c0250b8e 0x1d143a486d10dda 0xba444c40018bd6) (w 0x12603388668077 0x20540c84053912a 0x166029819d0076 0xc0c05880cb1649)) (q (w 0xb4371870303de 0x12c37f86b3004e 0xbfc4898535034e 0x16405082b70cd6) (w 0x67401d80530322 0x9400d80230062 0x17040004023820e 0x1fd448a89170aa6))) (q (q (w 0x90a000c2b70792 0x48c0a9898d0512 0x1f5c3db81a50056 0xfd405f852510d2) (w 0x11c0ec81c903de 0x14fc2a684c30dc6 0x2f3c37f86fb0452 0xcb427085350162)) (q (w 0x2b2400080a1056e 0x62e1819d00a6 0x21a43eb80a310a9 0x41c02980010a4a) (w 0x6012801b0046 0x2cc008808f1725 0x1f5c42a8415035e 0x142c00188a510d2))))))) (q (q (q (q (q (q (w 0x8e0008025020e 0xfc203810301a5 0x2ca409a80d9049e 0x9e335832d0e4e) (w 0x1edc55282cf04a1 0x10540d780fb01da 0x21a43eb8855034a 0x170c0ce866b10f6)) (q (w 0xc01382b70142 0x6c0008023020e 0xc4c24001804a 0x60128001114e) (w 0x21a444a830d10a9 0x149444b4023914a 0x149443340278b8e 0x2b2c01380228057))) (q (q (w 0x85a013c001004a 0x8c015c02b00ee 0x401280271596 0x17042a684608047) (w 0xa3c114821d12ee 0x9e083806b0052 0x9c0b481ad02d9 0xadc05087010e36)) (q (w 0x2b2c42a81af020e 0x67443482bf034a 0x2b2c01540278b86 0x6c01185c3004e) (w 0x16ca011c001004a 0x6c01185d10152 0x6000857f0002 0x2694083807b0581)))) (q (q (q (w 0xef43358171147e 0x2a92011c42114ee 0x185c1fc8107056e 0x5c42108a7710f6) (w 0xef448a8917095e 0x6c01280010006 0xadc2e08144804b 0x245c25780a7058e)) (q (w 0x8c08383bd122a 0x8e00d8001004a 0xd3c2d381710581 0xadc2d9815713da) (w 0x41de88cf00f6 0x608380230036 0x5c411785cb0255 0xd1c2a682b7069e))) (q (q (w 0x122011c3bd020e 0x6c00080230a4a 0x150c15b82648047 0x300c2e585c9020e) (w 0x8e011801b0002 0x125c15b83bd0555 0x9e0018022804b 0x842ed8b93023d)) (q (w 0xd449488a50656 0x1edc36285c50afa 0x3ec28288f701da 0x1f5c42a8869082a) (w 0x30ac01285790cd6 0x41c2e4857104e2 0x8c0138ab90afe 0x7a000c0010036))))) (q (q (q (q (w 0x19ac021401b80de 0x7e00085250f2a 0x8637f871314a9 0x69c01087fd0f2d) (w 0x1e6c3c0809d0f16 0x1e341da83c70cd6 0x7c1e4877f077a 0x43c985250f2a)) (q (w 0x1e4c29287950aee 0x151432e401f8002 0x863ca877f068a 0x11bc13040238002) (w 0x1e2c21483f50182 0x24ac17280931222 0x1e842bb87810046 0x1e7c00f85250f2a))) (q (q (w 0x82011c0010f26 0x8600087930a4a 0xa0413785ef04fd 0x7d40ca80130882) (w 0x843c183e91256 0x1e3434c81a50f26 0x1e7c00f87a10046 0x14943ca8b5d0002)) (q (w 0x24f2009c0010f26 0x162c26c84dd049a 0x9043ad88430a8a 0x1e543cd87130356) (w 0xeac3cf83c50a4a 0xeec3c6805d0f16 0x7c3d080130efe 0x1e545ae80010f26)))) (q (q (q (w 0x8600087930a4a 0x194c3228b1309e1 0x8040578be915da 0x4060402388de) (w 0x8e000878b0046 0x10ac2a082f505f1 0x24c01183ff0016 0x4c1d5879b0e26)) (q (w 0x24ac172875b0356 0x14943ca87a10042 0x43c9879f003e 0x14ec1fa800a8047) (w 0x7d404c878b0882 0x1e340d2805d0d32 0x6ac00983ab0046 0x1e7c00f87a10042))) (q (q (w 0x14943ca8b5d0002 0x406180010f26 0x4c28e80088027 0x4c2b880010f2a) (w 0x2c4a000c001022a 0x2632c861b0d06 0x149c009c529005d 0xeac13e401f8002)) (q (w 0x1f52010c04509ea 0x10140e6820101d6 0xbec30b885307ea 0x226400081610e26) (w 0x660a380188047 0x52a012c17f003d 0x171c002402785b2 0x1c4c17d89588053)))))) (q (q (q (q (q (w 0x13e2015c00102c2 0x2c114800f05e2 0x24642b882470426 0x1cc131802507fe) (w 0x58404b802b0532 0xcb42d5801f0002 0x3e29380008017 0x6543ea400b8016)) (q (w 0x270c3ea40259322 0x2ac0fd8699120e 0xfd4205843b087a 0x91c493892f0756) (w 0x694147823b0452 0x7a015c00101d2 0x1a7c012802d8ae2 0x3a419686770aee))) (q (q (w 0x161400080970056 0x202012c01f0016 0xd34613822903fe 0x5cc04680f3021e) (w 0xac00280e9065a 0x2c00f8001012e 0x41401e829c8063 0x91c0d080810332)) (q (w 0x50c46d898d07ea 0xfa4018812302de 0x7ec016809701d2 0x401282990412) (w 0x5ec1b140318016 0x15141a681e10452 0x14074832d0212 0x7c00080970056)))) (q (q (q (w 0x1601282990016 0x140cd85770061 0x149c00f80250532 0x8c43340058002) (w 0x822005c5ab005a 0xa6416585770032 0x7c00280010016 0x25c07480108017)) (q (w 0x2c01688530002 0x160008527000a 0x3c002802d13c1 0xc2b8802e800b) (w 0x1400785c9112e 0x66413640018002 0x150c0c688ec800b 0x2e2c283e70d46))) (q (q (w 0x43c9801510cd 0x1c42fd8304801f 0x1abc383805104a6 0x296452a88650de6) (w 0x287c53189b70ae6 0x415885430a82 0x135c38383048023 0xd640628b95159a)) (q (w 0x4c4008858b0ae6 0x28440328a250562 0x14642b680870852 0x460f483ff04aa) (w 0x53200cc0010081 0x2240a6401f8306 0x41a9402380fe 0xae000835a804b))))) (q (q (q (q (w 0xd42016c00106a9 0x41f5402f8002 0xd600083388063 0xfba01dc00107f5) (w 0x4209403d8002 0x1060008286807f 0x11c2022c0010515 0x450f40478002)) (q (w 0x12e00081868093 0x1292029c0010919 0x429740598002 0x176000825680b7) (w 0x522037c00101a1 0x408840738002 0x1a6000806880eb 0x44a02fc00100bd))) (q (q (w 0x4248407b8002 0x206000837e80ff 0xbba044c001022d 0x42b2408b8002) (w 0x23e000811a811b 0x5204ac00101bd 0x410840158002 0x26e00081b88133)) (q (w 0xaa201bc001006d 0x41b4409d8002 0x28600081c2813f 0x752006c0010019) (w 0x40cb40a38002 0x2a60008118814f 0x72055c0010491 0x409b401d8002)))) (q (q (q (w 0x136000804c815f 0x532000c00103ad 0x17440ec408f811e 0x9c4bf40b191da) (w 0x9e47680b10992 0x2f12059c5270f15 0x2d633589150086 0x13fc023802300ad)) (q (w 0x15e06e81728047 0x3d4182807102d9 0x1acc09889f90e06 0xac41d7872d0df6) (w 0x14642148a2504aa 0x15cc12d40b987fe 0x149c3c040bb91da 0x13fc049842a817b))) (q (q (w 0x19ac5358a490176 0x1e7c1f380070016 0xac440082748017 0x24c2158429144a) (w 0xf4495800901b6 0xffc3bf80470512 0x2633b846f0cc6 0xebc2b98a251185)) (q (w 0x2afc2c5842b077e 0x2c004854503c6 0x1e7c3cb80c10b82 0xffc05e856d0a4e) (w 0x261cd82550aee 0x2e2e485270f2d 0x1e52004c0b30012 0x2600480b38a4e)))))))) (q (q (q (q (q (q (w 0x6fc085867504d9 0x23e205ec031030a 0x2600486130a4e 0x7a42118a55054d) (w 0x15cc53c814a817f 0x1d9c17a804901de 0x15b41cd88610046 0xac417887ad10be)) (q (w 0x8c1d880ba8047 0x7a425084290562 0x215c08085770f9a 0x33403682da8047) (w 0x123c3668587019e 0x1b402782a48177 0x123c05d84b5172a 0x11e402482b90ae6))) (q (q (w 0xb943b38a79017e 0x7a42b688611256 0x215c08087ad10be 0x100c1cd85770f9a) (w 0x2752027c02307f2 0x13c335871f0ffa 0x215c12a85c10046 0x8e1cd804b0022)) (q (w 0x26dc531824703e5 0x23b42648054809f 0x1bfc0248729159a 0x28941588131009e) (w 0x2e428c8429010e 0x12612a806307fe 0x6f427f807d0071 0x7241698093008e)))) (q (q (q (w 0xe6c61b85c90092 0x22ac42a88a302c2 0x8e004802303fa 0xe6c02580111115) (w 0x8c3098c130c26 0x3cc4ba40098012 0x8e04881f902e6 0x2401cc5270f19)) (q (w 0x6c35280bc8093 0xf43b48a2105ca 0x2974019401b8f5e 0x1c94028806d00e2) (w 0x6c0f3857310ca 0x9a42a0853d1256 0x21a403287af008e 0x254357404f90de))) (q (q (w 0x1ff40dd806f14b2 0x2a74032866b122a 0x27e415286ae80a3 0x24ac00d8a7914b2) (w 0x12d407c805110ea 0x11c027886b153a 0x21bc43480650f5e 0x1440378a1080ab)) (q (w 0x19433589150376 0x21d4495801a80a3 0x13c02a81e700a2 0x1943d7804710d6) (w 0x1e4025886f10d2 0x2442688690092 0xa441b940098736 0x1742bb83e7029e))))) (q (q (q (q (w 0x1340518667006a 0xdcc00e829a8037 0x4bc0a7878107ce 0x199c01a801b0aee) (w 0x2c29380a30e26 0x534015829a8017 0xd40ad804706e6 0x6e02680a30cce)) (q (w 0x2c1c0c98a4b09c5 0xdc3ec85430592 0x15b42bb85730fa2 0x15cc1ac402b801a) (w 0xbc1af80f30b16 0x10a4053801d0756 0x6c1b983f50536 0x12c051802b02b6))) (q (q (w 0x16cc33380350016 0x2e004800d06ba 0xae02d803f0299 0xec43fe8a4d0db1) (w 0x15ec01588ad0cd6 0xa8455682b10b02 0x21ec451801b0fae 0x30da00dc04d0146)) (q (w 0x59c09180730402 0x16cc051801b175e 0x300c0b0800d06ba 0x2e004800b0166) (w 0x3f4039899d1199 0xe402580a30aee 0x241ae800b10d2 0x2a40a180568013)))) (q (q (q (w 0x22404c803d00b6 0x2a40a181728017 0x19ac02183ab012e 0x2240f8800b0532) (w 0x1dba005c0990faa 0x116c53c81430046 0xeac1d782970152 0x2aac2b9842b0b16)) (q (w 0x1ed42a281e30316 0x1f5444b80990016 0x15b444d88770aee 0x1e4c2e4889507fe) (w 0x6e0048867112e 0x21dc00d804b0021 0x460048867112a 0x83c02280750059))) (q (q (w 0x7414d836f03be 0x1ed409783e70062 0x51c04080350016 0x21dc2bb87d50f26) (w 0x2e44a88970b92 0xac14d80f10149 0x6e051801d007e 0x28ec2b9819309c5)) (q (w 0xa642a187fd1496 0x12c08087b50036 0x214c006856d0016 0x22542bb87d50022) (w 0x219c43b88971136 0x9bc21d40098012 0x382005c08b03ea 0x26c12e40118136)))))) (q (q (q (q (q (w 0x69434c80aa8037 0x284017401d8076 0x29c0634023829a 0x8a015c41704de) (w 0x171c02f4023811a 0xde079809c805b 0x108402585c90001 0x694057800a8073)) (q (w 0x11c0ca82890d3e 0x7fc008403d8136 0x7c1364011810a 0x27c05380a1015a) (w 0x4fa00fc663005e 0x3cc263403f83d6 0x7c21080010cd6 0x304008803f0082))) (q (q (w 0x541f3800711f2 0xac00e40018136 0x2ba003c09b034a 0x4413780a700b2) (w 0xc404d8015003a 0x447c80c10076 0x2400a85770f02 0xe6c2a180508003)) (q (w 0x14c187401f86ba 0xae0d286990f06 0x28342e384d10fc2 0x4e43ec87dd003e) (w 0xfe2bb80150842 0x2ce4032801f0f71 0x108401e835f002e 0x1ee200bc35d0736)))) (q (q (q (w 0xd741cd88b100ca 0xd7400380b68083 0x6c002823a800f 0xac144802303fe) (w 0xec04d80470032 0x741bd826e800b 0xec01881a50d32 0x1c00280410052)) (q (w 0x4004803f002e 0x17bc0d880248003 0x1a6400e826f014e 0x1601d80310136) (w 0x215a003c05f0105 0x1c30985c700d2 0x5e03d808e800f 0xa240a680a1051d))) (q (q (w 0x198c237801101ae 0x1fc04d81a51576 0x1c03f8857110a 0x9a000c0090002) (w 0x15ec3fe85c70b82 0xdc5eb40078816 0x16042bd8007115a 0x28e40b2832b0c7a)) (q (w 0x21ec451812d0816 0x1e00a8795114e 0x26c003803d0fad 0xca00cc0010012) (w 0x102421d86fb0392 0x141c0d280b107ea 0xeac1e58a9d1156 0x15442e38a89076e))))) (q (q (q (q (w 0x643db8baf016a 0x21ec45188ad0ffa 0x1c00a8795114e 0x56004809b0002) (w 0x1f5c00a80051825 0x24000809b000e 0x140168854800b 0x600480011146)) (q (w 0x2400080391805 0xa6434c891a8003 0x1943da801f032a 0x226c44b887712b6) (w 0x3c44a804b0136 0x1600484210002 0x14429802d112d 0xba000c0010012))) (q (q (w 0x22c00b800b014e 0x15c400040058136 0xb7c2d880d4800f 0x228c09a83ff11b2) (w 0x1c434851d0302 0x143db40098002 0x1f5c0d2801101f6 0x242bf8c370b92)) (q (w 0x86428e81811146 0x1600388ab0002 0x48c4318bc911d9 0x19943fc837507ea) (w 0x300c61b80a30402 0x215401a80010432 0x3042000c007000a 0x1494000c001000e)))) (q (q (q (w 0x2e2003c897000b 0x28d4064400983b6 0x24641b281630c7a 0x161451282d90856) (w 0x1b7c26483ff0002 0x11fc003400b8cd6 0x140098792800f 0xa7a007c0010b0a)) (q (w 0x9c244866d0762 0x17443fe800b084e 0x3c000858511da 0xd741cd83ff000e) (w 0x7dc161400b8cd6 0x840e7856100a6 0x82434b88770012 0x444d800f00c6))) (q (q (w 0x1c2e480051142 0x1c2e0800a8013 0x19c00288670012 0x182004c0050002) (w 0x5ac215806b05e2 0xfd41ba8123001a 0x28c332820106e2 0x17042e48899006a)) (q (w 0x244298007001e 0x214c03b800510ce 0x2600080050012 0x160048005113d) (w 0x600280030001 0x85c7000d 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h42 h44 h47 h52 h58 h59 h60 h63 h64 h100 h106 h108 h114
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690081 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3999,(R u1 Z3 1),(R u1 Z3 1)⟩,Z812,Z1561,(R u63 Z2823 63)⟩,⟨⟨Z175,(R Z4088 u114 114),Z175,Z175⟩,Z1020,(R u108 (R u100 Z1862 100) 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u42 Z472 42),Z1202,Z2057,Z3525⟩,⟨Z648,Z1425,(R u63 (R u47 Z2402 47) 63),Z3919⟩⟩,⟨⟨⟨Z35,Z4020,Z35,Z35⟩,(R u85 (R u65 Z862 65) 85),Z1606,Z2895⟩,⟨⟨Z290,Z4131,Z290,Z290⟩,(R u85 Z1064 85),(R u101 Z1901 101),(R (R Z3312 u124 124) u127 127)⟩,⟨(R Z511 u106 106),Z1226,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3661⟩,⟨Z719,(R u21 Z1467 21),Z2551,Z3938⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4042 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z932 u114 114),Z1656,(R u121 Z2930 121)⟩,⟨⟨Z358,Z4154,Z358,Z358⟩,(R u85 Z1105 85),(R u101 Z1941 101),Z3353⟩,⟨Z541,(R u121 Z1277 121),(R u42 Z2340 42),Z3773⟩,⟨(R Z773 u111 111),Z1515,(R u60 (R u52 Z2649 52) 60),Z3957⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4063,(R u65 Z127 65),(R u65 Z127 65)⟩,Z979,(R Z1735 u36 36),(R u121 Z2979 121)⟩,⟨(R u1 Z414 1),(R u85 Z1157 85),(R Z2032 u36 36),Z3469⟩,⟨Z565,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2371,Z3899⟩,⟨Z792,Z1538,Z2764,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4003,(R u1 Z9 1),(R u1 Z9 1)⟩,Z816,(R u63 Z1571 63),Z2839⟩,⟨⟨(R u100 Z180 100),Z4092,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1038 u116 116),(R u37 Z1879 37),Z3208⟩,⟨(R u42 Z478 42),Z1214,(R u57 (R u42 Z2074 42) 57),Z3560⟩,⟨Z671,Z1432,(R u47 Z2439 47),Z3923⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4026 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,Z883,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2907 u116 116)⟩,⟨⟨(R Z298 u69 69),Z4136,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1073 85),(R u37 Z1908 37),Z3318⟩,⟨Z516,Z1230,(R u108 (R u100 Z2267 100) 108),Z3668⟩,⟨Z723,Z1496,(R (R Z2566 u58 58) u178 178),Z3943⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4046,(R u1 Z90 1),(R u1 Z90 1)⟩,Z941,(R u37 (R u1 Z1666 1) 37),(R u121 Z2934 121)⟩,⟨⟨(R Z375 u136 136),Z4163,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1111 85),(R u47 (R u37 Z1972 37) 47),Z3384⟩,⟨Z545,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2344,Z3817⟩,⟨Z777,Z1519,(R u60 (R u52 Z2662 52) 60),Z3963⟩⟩,⟨⟨⟨Z139,Z4070,Z139,Z139⟩,Z983,(R Z1788 u36 36),Z3105⟩,⟨(R u65 Z434 65),(R u85 Z1168 85),(R u100 Z2044 100),Z3491⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1375,(R Z2378 u106 106),Z3903⟩,⟨Z796,Z1542,Z2771,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R u65 Z22 65),(R u65 Z22 65)⟩,Z822,Z1582,(R Z2858 u127 127)⟩,⟨⟨Z184,Z4099,Z184,Z184⟩,(R u21 Z1044 21),(R u101 Z1889 101),(R u63 (R u47 Z3227 47) 63)⟩,⟨Z488,Z1218,(R u42 Z2135 42),Z3603⟩,⟨(R Z693 u142 142),(R Z1444 u124 124),(R Z2485 u111 111),Z3927⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4030,(R u1 Z44 1),(R u1 Z44 1)⟩,Z900,Z1636,(R Z2911 u116 116)⟩,⟨⟨Z333,(R Z4142 u114 114),Z333,Z333⟩,(R u21 Z1078 21),(R u37 Z1915 37),Z3322⟩,⟨Z520,(R u57 Z1245 57),(R u47 (R u37 Z2287 37) 47),Z3745⟩,⟨Z735,Z1504,Z2613,Z3947⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4052,(R u1 Z101 1),(R u1 Z101 1)⟩,Z956,(R u101 (R u65 Z1692 65) 101),(R u121 Z2938 121)⟩,⟨Z383,(R u21 Z1130 21),(R u101 Z1997 101),Z3422⟩,⟨Z550,Z1335,(R u42 Z2348 42),Z3824⟩,⟨Z783,Z1525,(R u37 (R u21 Z2716 21) 37),Z3967⟩⟩,⟨⟨⟨Z152,Z4074,Z152,Z152⟩,Z992,(R u100 Z1800 100),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z455,Z1182,(R u100 Z2049 100),Z3500⟩,⟨(R u108 Z598 108),Z1389,(R u63 (R u47 Z2388 47) 63),Z3909⟩,⟨Z804,Z1546,Z2795,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4014,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R u1 Z836 1) 21),Z1591,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R Z272 u5 5),Z4126,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1057 21),(R u101 Z1894 101),Z3305⟩,⟨Z499,Z1222,(R (R (R u42 Z2142 42) u58 58) u170 170),Z3639⟩,⟨Z706,(R u21 Z1452 21),(R u52 Z2542 52),Z3933⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4036,(R u65 Z64 65),(R u65 Z64 65)⟩,Z920,Z1650,(R u57 Z2926 57)⟩,⟨⟨Z344,Z4148,Z344,Z344⟩,(R u21 Z1084 21),(R u101 Z1936 101),Z3326⟩,⟨Z532,(R u121 Z1265 121),(R Z2325 u111 111),Z3753⟩,⟨Z761,Z1511,(R Z2643 u116 116),(R Z3953 u114 114)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4058,(R u65 Z116 65),(R u65 Z116 65)⟩,Z969,Z1712,(R u121 Z2942 121)⟩,⟨Z403,(R u21 Z1142 21),Z2020,Z3428⟩,⟨Z556,Z1339,Z2359,Z3868⟩,⟨Z788,Z1532,(R u101 (R u85 Z2742 85) 101),(R Z3973 u114 114)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4084,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u52 Z1005 52),Z1817,Z3178⟩,⟨(R u42 Z463 42),Z1193,Z2053,Z3519⟩,⟨(R Z642 u5 5),Z1393,(R u63 (R u47 Z2394 47) 63),Z3913⟩,⟨Z808,(R u63 Z1557 63),Z2806,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4000,(R u1 Z5 1),(R u1 Z5 1)⟩,Z813,(R u63 Z1562 63),(R u63 Z2824 63)⟩,⟨⟨(R u100 Z176 100),Z4089,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1029,(R (R u100 Z1867 100) u116 116),Z3205⟩,⟨Z473,Z1204,Z2064,Z3545⟩,⟨Z656,Z1426,(R u47 Z2404 47),Z3920⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4021,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 (R u65 Z868 65) 85),Z1608,Z2900⟩,⟨⟨Z291,(R Z4133 u114 114),Z291,Z291⟩,(R u85 Z1066 85),(R u101 (R Z1904 u69 69) 101),(R (R Z3313 u124 124) u127 127)⟩,⟨Z512,Z1227,(R Z2222 u111 111),Z3663⟩,⟨Z720,(R u85 Z1475 85),(R u52 Z2553 52),Z3940⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4043,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z933 u114 114),Z1657,(R u121 Z2931 121)⟩,⟨⟨Z359,Z4155,Z359,Z359⟩,(R u85 Z1106 85),Z1958,Z3357⟩,⟨Z542,(R u121 Z1280 121),(R u42 Z2341 42),Z3774⟩,⟨(R Z774 u111 111),Z1516,(R u60 (R u52 Z2652 52) 60),Z3959⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4065,(R u65 Z128 65),(R u65 Z128 65)⟩,Z980,(R (R Z1763 u106 106) u114 114),(R u121 Z3039 121)⟩,⟨(R u1 Z420 1),(R u85 Z1159 85),(R Z2034 u36 36),Z3473⟩,⟨Z566,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2375,Z3900⟩,⟨Z793,Z1539,Z2767,Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4004,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z817,(R u63 Z1572 63),Z2842⟩,⟨⟨Z181,Z4093,Z181,Z181⟩,(R Z1039 u116 116),(R u37 Z1880 37),Z3209⟩,⟨(R u42 Z479 42),Z1215,(R u57 Z2080 57),Z3598⟩,⟨Z681,Z1434,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3924⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4027,(R u1 Z40 1),(R u1 Z40 1)⟩,Z894,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2908 u116 116)⟩,⟨⟨Z300,Z4137,Z300,Z300⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1910 37),Z3319⟩,⟨Z517,Z1235,(R (R u108 (R Z2272 u106 106) 108) u124 124),Z3670⟩,⟨Z724,Z1500,Z2594,Z3944⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4048,(R u1 Z91 1),(R u1 Z91 1)⟩,Z944,(R u37 (R u1 Z1672 1) 37),(R u121 Z2935 121)⟩,⟨(R Z376 u136 136),(R u85 Z1112 85),(R u47 (R u37 Z1973 37) 47),Z3385⟩,⟨Z546,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2345,Z3820⟩,⟨Z778,Z1520,(R u60 (R u52 Z2665 52) 60),Z3964⟩⟩,⟨⟨⟨Z141,(R Z4071 u114 114),Z141,Z141⟩,Z985,(R u100 Z1796 100),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u65 Z437 65),(R u85 Z1169 85),Z2045,Z3495⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1384,(R Z2381 u106 106),Z3904⟩,⟨Z797,Z1543,Z2776,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4009,(R u65 Z23 65),(R u65 Z23 65)⟩,Z823,Z1584,Z2859⟩,⟨⟨(R u100 Z185 100),Z4100,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1048 21),(R u101 Z1890 101),(R u63 (R u47 Z3231 47) 63)⟩,⟨Z491,Z1219,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3613⟩,⟨Z701,(R Z1445 u124 124),Z2488,Z3930⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4032,(R u1 Z45 1),(R u1 Z45 1)⟩,Z901,Z1637,(R u57 Z2923 57)⟩,⟨⟨Z334,(R Z4143 u114 114),Z334,Z334⟩,(R u21 Z1080 21),(R u101 Z1932 101),Z3323⟩,⟨Z521,(R u57 Z1248 57),(R u47 (R u37 Z2291 37) 47),Z3746⟩,⟨(R u47 Z742 47),Z1506,(R (R Z2620 u59 59) u179 179),Z3948⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4055,(R u1 Z102 1),(R u1 Z102 1)⟩,Z959,(R u101 (R u65 Z1698 65) 101),(R u121 Z2939 121)⟩,⟨Z386,(R u21 Z1131 21),(R Z2009 u111 111),Z3424⟩,⟨Z551,Z1336,Z2349,Z3825⟩,⟨Z784,Z1527,(R u37 (R u21 Z2719 21) 37),Z3968⟩⟩,⟨⟨⟨Z153,Z4075,Z153,Z153⟩,(R u52 Z993 52),(R u100 Z1801 100),(R u121 Z3137 121)⟩,⟨Z459,Z1187,(R u100 Z2050 100),Z3501⟩,⟨Z612,Z1390,(R u63 (R u47 Z2390 47) 63),(R Z3910 u114 114)⟩,⟨Z805,Z1550,Z2799,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4017,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R u1 Z842 1) 21),Z1596,Z2887⟩,⟨⟨Z284,Z4127,Z284,Z284⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1895 101),Z3306⟩,⟨Z502,Z1223,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3641⟩,⟨Z712,(R u21 Z1456 21),(R u52 Z2544 52),Z3934⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4037,(R u65 Z66 65),(R u65 Z66 65)⟩,Z921,Z1653,(R u57 Z2927 57)⟩,⟨⟨(R Z348 u69 69),Z4149,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1085 21),(R u101 Z1937 101),Z3327⟩,⟨Z534,(R u121 Z1268 121),Z2329,Z3755⟩,⟨Z764,Z1512,(R Z2644 u116 116),Z3954⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4059,(R u65 Z117 65),(R u65 Z117 65)⟩,Z970,(R u42 Z1729 42),(R u121 Z2943 121)⟩,⟨Z404,(R u21 Z1143 21),Z2025,Z3443⟩,⟨Z557,Z1340,Z2365,Z3895⟩,⟨Z789,Z1533,(R u101 (R u85 Z2745 85) 101),Z3974⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4085,(R Z165 u36 36),(R Z165 u36 36)⟩,(R u52 Z1008 52),(R u100 Z1851 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u42 Z469 42),Z1196,(R u100 Z2054 100),Z3521⟩,⟨(R Z644 u5 5),Z1421,(R u63 (R u47 Z2398 47) 63),Z3914⟩,⟨Z809,Z1558,(R u63 Z2811 63),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4001 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,Z814,(R u63 Z1563 63),Z2829⟩,⟨⟨(R u100 Z177 100),Z4090,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1036,(R u37 Z1875 37),Z3206⟩,⟨(R u42 Z474 42),Z1205,(R u57 (R u42 Z2067 42) 57),Z3546⟩,⟨(R Z669 u69 69),Z1428,Z2435,Z3921⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4024,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R u65 Z873 65) 85),Z1609,Z2905⟩,⟨⟨Z293,Z4134,Z293,Z293⟩,(R u85 Z1068 85),Z1905,(R (R Z3315 u124 124) u127 127)⟩,⟨Z513,Z1228,(R u108 (R u100 Z2254 100) 108),Z3665⟩,⟨Z721,(R u85 Z1481 85),(R u52 Z2557 52),Z3941⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4044,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z934 u114 114),Z1658,(R u121 Z2932 121)⟩,⟨⟨Z372,Z4158,Z372,Z372⟩,(R u85 Z1107 85),(R u47 (R u37 Z1960 37) 47),Z3359⟩,⟨Z543,Z1288,(R u42 Z2342 42),Z3810⟩,⟨(R Z775 u111 111),Z1517,(R u60 (R u52 Z2656 52) 60),Z3961⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4066,(R u65 Z129 65),(R u65 Z129 65)⟩,Z981,Z1765,(R u121 Z3040 121)⟩,⟨(R u1 Z421 1),(R u85 Z1166 85),(R u100 Z2042 100),Z3475⟩,⟨Z570,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2376 u106 106),Z3901⟩,⟨Z794,Z1540,Z2768,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4006,(R u65 Z19 65),(R u65 Z19 65)⟩,Z818,(R u63 Z1573 63),Z2851⟩,⟨⟨(R u100 Z182 100),Z4095,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z1040 u116 116),(R u37 Z1885 37),Z3210⟩,⟨Z480,Z1216,(R u121 Z2102 121),Z3601⟩,⟨Z683,Z1437,(R u108 Z2472 108),Z3925⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4028,(R u1 Z41 1),(R u1 Z41 1)⟩,Z897,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2909⟩,⟨⟨(R Z326 u5 5),Z4139,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1076,(R u37 Z1911 37),Z3320⟩,⟨Z518,(R u57 Z1239 57),(R u47 (R u37 Z2278 37) 47),Z3689⟩,⟨(R u47 Z731 47),Z1501,(R u52 Z2601 52),Z3945⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4050,(R u1 Z92 1),(R u1 Z92 1)⟩,Z953,(R u37 (R u1 Z1677 1) 37),(R u121 Z2936 121)⟩,⟨(R Z377 u136 136),Z1128,(R u101 Z1987 101),Z3390⟩,⟨Z547,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u42 Z2346 42),Z3821⟩,⟨Z780,Z1521,Z2700,Z3965⟩⟩,⟨⟨⟨Z146,Z4072,Z146,Z146⟩,Z988,(R u100 Z1797 100),(R u57 Z3111 57)⟩,⟨(R u65 Z443 65),(R u85 Z1170 85),Z2046,Z3496⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1385,(R u63 (R u47 Z2385 47) 63),Z3905⟩,⟨Z799,Z1544,Z2793,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,Z825,Z1585,(R u52 Z2860 52)⟩,⟨⟨(R u100 Z186 100),Z4124,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1050 21),(R u101 Z1891 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z496,Z1220,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3632⟩,⟨Z702,(R Z1446 u124 124),Z2511,Z3931⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4034,(R u65 Z62 65),(R u65 Z62 65)⟩,Z903,Z1639,(R u57 Z2924 57)⟩,⟨⟨Z335,(R Z4144 u114 114),Z335,Z335⟩,(R u21 Z1081 21),(R u101 Z1933 101),Z3324⟩,⟨Z522,(R u57 Z1251 57),(R u37 Z2296 37),Z3749⟩,⟨Z751,Z1507,(R Z2641 u116 116),Z3951⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4056,(R u1 Z104 1),(R u1 Z104 1)⟩,Z967,(R u101 (R u65 Z1703 65) 101),(R u121 Z2940 121)⟩,⟨Z400,(R u21 Z1133 21),Z2011,Z3425⟩,⟨Z554,Z1337,Z2353,Z3854⟩,⟨Z785,Z1529,(R u37 (R u21 Z2720 21) 37),Z3971⟩⟩,⟨⟨⟨Z155,Z4077,Z155,Z155⟩,Z995,Z1808,(R u121 Z3138 121)⟩,⟨Z460,Z1190,Z2051,Z3505⟩,⟨Z618,Z1391,(R u47 Z2391 47),Z3911⟩,⟨Z806,Z1553,(R Z2802 u114 114),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4018,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R u1 Z847 1) 21),(R Z1601 u127 127),Z2889⟩,⟨⟨Z287,Z4128,Z287,Z287⟩,(R u85 Z1060 85),(R u101 Z1896 101),Z3310⟩,⟨(R Z508 u106 106),Z1224,Z2170,Z3645⟩,⟨Z715,(R u21 Z1458 21),(R u52 Z2545 52),Z3935⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4040,(R u65 Z67 65),(R u65 Z67 65)⟩,Z923,Z1654,(R u57 Z2928 57)⟩,⟨⟨(R Z349 u69 69),Z4150,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1103 85),(R u101 Z1939 101),Z3328⟩,⟨Z538,(R u121 Z1271 121),(R u42 Z2330 42),Z3756⟩,⟨Z771,Z1513,(R Z2645 u116 116),Z3955⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4060,(R u65 Z125 65),(R u65 Z125 65)⟩,Z971,(R u42 Z1730 42),(R u121 Z2944 121)⟩,⟨Z405,(R u21 Z1145 21),Z2026,Z3446⟩,⟨Z558,Z1341,Z2369,Z3896⟩,⟨Z790,Z1536,(R u101 (R u85 Z2746 85) 101),Z3975⟩⟩,⟨⟨⟨Z173,Z4086,Z173,Z173⟩,(R (R Z1010 u28 28) u148 148),(R u108 (R u100 Z1853 100) 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z470,Z1197,(R u100 Z2055 100),Z3522⟩,⟨Z645,Z1422,(R u63 (R u47 Z2399 47) 63),Z3916⟩,⟨Z810,Z1559,(R u63 Z2814 63),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4002 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,Z815,(R u63 Z1566 63),Z2838⟩,⟨⟨Z178,Z4091,Z178,Z178⟩,(R Z1037 u116 116),(R u37 Z1876 37),Z3207⟩,⟨(R u42 Z475 42),Z1213,(R u57 (R u42 Z2070 42) 57),Z3550⟩,⟨(R Z670 u69 69),Z1431,(R u47 Z2437 47),Z3922⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4025,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R u65 Z875 65) 85),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2906 u116 116)⟩,⟨⟨(R Z296 u69 69),Z4135,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1069 85),(R u37 Z1906 37),Z3317⟩,⟨Z515,Z1229,(R u108 (R u100 Z2258 100) 108),Z3666⟩,⟨Z722,(R u85 Z1487 85),Z2560,Z3942⟩⟩,⟨⟨⟨Z88,Z4045,Z88,Z88⟩,Z936,Z1659,(R u121 Z2933 121)⟩,⟨⟨(R Z374 u136 136),Z4159,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u85 Z1108 85),(R u47 (R u37 Z1969 37) 47),Z3380⟩,⟨Z544,Z1305,Z2343,Z3816⟩,⟨(R Z776 u111 111),Z1518,(R u60 (R u52 Z2658 52) 60),Z3962⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4069,(R u65 Z130 65),(R u65 Z130 65)⟩,Z982,Z1785,(R u121 Z3041 121)⟩,⟨(R Z429 u137 137),(R u85 Z1167 85),(R u100 Z2043 100),Z3488⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1373,(R Z2377 u106 106),Z3902⟩,⟨Z795,Z1541,Z2770,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4007,(R u65 Z21 65),(R u65 Z21 65)⟩,Z819,Z1580,(R Z2856 u127 127)⟩,⟨⟨(R u100 Z183 100),Z4096,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1041 u116 116),(R u37 (R Z1888 u5 5) 37),(R u63 (R u47 Z3225 47) 63)⟩,⟨Z486,Z1217,(R u121 Z2106 121),Z3602⟩,⟨Z687,(R Z1443 u124 124),(R u108 Z2474 108),Z3926⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4029,(R u1 Z43 1),(R u1 Z43 1)⟩,Z898,Z1635,(R Z2910 u116 116)⟩,⟨⟨Z331,(R Z4141 u114 114),Z331,Z331⟩,(R u21 Z1077 21),(R u37 Z1913 37),Z3321⟩,⟨Z519,(R u57 Z1242 57),(R u37 Z2285 37),Z3690⟩,⟨(R u47 Z734 47),Z1503,Z2610,Z3946⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4051,(R u1 Z99 1),(R u1 Z99 1)⟩,Z954,(R u37 (R u1 Z1678 1) 37),(R u121 Z2937 121)⟩,⟨(R Z379 u136 136),Z1129,(R u101 Z1996 101),Z3415⟩,⟨Z548,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u42 Z2347 42),Z3823⟩,⟨Z782,Z1524,(R u37 (R u21 Z2710 21) 37),Z3966⟩⟩,⟨⟨⟨Z149,Z4073,Z149,Z149⟩,Z989,(R u100 Z1799 100),(R u57 Z3112 57)⟩,⟨(R u65 Z446 65),Z1180,Z2047,Z3498⟩,⟨(R u108 Z595 108),Z1388,(R u47 Z2386 47),Z3908⟩,⟨Z801,Z1545,Z2794,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4013,(R u65 Z26 65),(R u65 Z26 65)⟩,Z830,Z1587,Z2863⟩,⟨⟨(R u100 Z187 100),(R Z4125 u114 114),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1052 21),(R u101 Z1892 101),Z3304⟩,⟨Z497,Z1221,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3635⟩,⟨Z705,(R u21 Z1449 21),(R Z2537 u114 114),(R Z3932 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4035,(R u65 Z63 65),(R u65 Z63 65)⟩,Z906,Z1641,(R u57 Z2925 57)⟩,⟨⟨Z343,(R Z4146 u114 114),Z343,Z343⟩,(R u21 Z1083 21),(R u101 Z1934 101),Z3325⟩,⟨Z528,Z1256,(R u101 Z2311 101),Z3752⟩,⟨Z755,Z1510,(R Z2642 u116 116),Z3952⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4057 u114 114),(R u65 Z115 65),(R u65 Z115 65)⟩,Z968,(R u101 (R u65 Z1704 65) 101),(R u121 Z2941 121)⟩,⟨Z401,(R u21 Z1140 21),Z2019,Z3427⟩,⟨Z555,Z1338,Z2358,Z3866⟩,⟨Z787,Z1530,(R u101 (R u85 Z2736 85) 101),Z3972⟩⟩,⟨⟨⟨Z158,Z4083,Z158,Z158⟩,Z1001,Z1811,Z3158⟩,⟨Z462,Z1191,Z2052,Z3517⟩,⟨(R Z640 u5 5),Z1392,(R u63 (R u47 Z2392 47) 63),Z3912⟩,⟨Z807,Z1554,(R Z2804 u114 114),Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4019,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R u1 Z849 1) 21),(R Z1603 u127 127),Z2894⟩,⟨⟨Z288,Z4129,Z288,Z288⟩,(R u85 Z1062 85),(R u101 Z1898 101),(R (R Z3311 u124 124) u127 127)⟩,⟨(R Z509 u106 106),Z1225,(R u47 Z2188 47),Z3651⟩,⟨Z718,(R u21 Z1461 21),Z2547,Z3936⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4041,(R u65 Z68 65),(R u65 Z68 65)⟩,Z926,Z1655,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z353,Z4152,Z353,Z353⟩,(R u85 Z1104 85),(R u101 Z1940 101),Z3351⟩,⟨Z539,(R u121 Z1274 121),(R u42 Z2335 42),Z3769⟩,⟨(R Z772 u111 111),Z1514,Z2646,Z3956⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4061,(R u65 Z126 65),(R u65 Z126 65)⟩,Z972,(R u42 Z1732 42),(R u121 Z2945 121)⟩,⟨(R u1 Z408 1),(R u85 Z1156 85),Z2031,Z3449⟩,⟨Z560,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2370,Z3897⟩,⟨Z791,Z1537,Z2753,Z3976⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4087 u114 114),(R u100 Z174 100),(R u100 Z174 100)⟩,Z1016,(R u108 (R u100 Z1859 100) 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z471,Z1199,(R u100 Z2056 100),Z3524⟩,⟨Z647,Z1423,(R u63 (R u47 Z2401 47) 63),Z3918⟩,⟨Z811,(R u63 Z1560 63),(R u63 Z2815 63),Z3998⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
