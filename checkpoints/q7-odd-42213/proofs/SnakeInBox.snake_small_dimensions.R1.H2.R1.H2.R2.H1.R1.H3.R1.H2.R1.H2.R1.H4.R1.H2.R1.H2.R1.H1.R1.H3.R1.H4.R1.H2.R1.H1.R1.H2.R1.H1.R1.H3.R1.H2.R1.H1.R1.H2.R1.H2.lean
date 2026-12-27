import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2693879 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 123154966773776) (lf 286727) (lf 286727)) (lf 783718705347707014) (lf 5167947789) (lf 1135037413930401964)) (node (node (lf 95118293082253) (lf 14362001443) (lf 95118293082253) (lf 95118293082253)) (lf 12819226791) (lf 102762974726248130400632852) (lf 14020088513050675347516)) (node (node (lf 2080579607) (lf 125358553464916) (lf 2080579607) (lf 2080579607)) (lf 4362510361) (lf 68725718491165) (lf 3162411)) (node (lf 990895282651873428) (lf 1597507) (lf 59930162520101) (lf 3514795))) (node (node (node (lf 4630585349) (lf 123155503644696) (lf 4630585349) (lf 4630585349)) (lf 128104447385737) (lf 6375989319) (lf 1657385142991847472)) (node (node (lf 936828446616682632) (lf 11274838056) (lf 936828446616682632) (lf 936828446616682632)) (lf 97318524493969) (lf 12617996333166656897046) (lf 210014908956734)) (node (node (lf 711652314142883974) (lf 126459138850916) (lf 711652314142883974) (lf 711652314142883974)) (lf 68723570860061) (lf 9298167940976811344028) (lf 3522871)) (node (lf 53328528793625) (lf 97926681115943859833552900) (lf 61029808365607) (lf 3506535))) (node (node (node (lf 4764917767) (lf 123155772080156) (lf 4764917767) (lf 4764917767)) (lf 1925295) (lf 6510223439) (lf 2056403)) (node (node (lf 15944596496403) (lf 125356405981236) (lf 15944596496403) (lf 15944596496403)) (lf 1482805) (lf 6510288981) (lf 3416479)) (node (lf 10268885128) (lf 106115557073053) (lf 123710025195735) (lf 3457353)) (node (lf 811043) (lf 118211393151111) (lf 7047274537) (lf 3473779))) (node (node (node (lf 2751602697) (lf 125354929586206) (lf 2751602697) (lf 2751602697)) (lf 15906218149) (lf 5839167571) (lf 17181884648)) (node (node (lf 117110136283283) (lf 14228676692) (lf 117110136283283) (lf 117110136283283)) (lf 846776247694688404) (lf 1810525) (lf 3293467)) (node (lf 981886983818403986) (lf 106115691405471) (lf 12986944728738600452128) (lf 3359063)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 1941739) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 138548129792016) (lf 1204357) (lf 1204357)) (lf 2751782949) (lf 15906513101) (lf 7449927727)) (node (node (lf 1171471) (lf 15301640227) (lf 1171471) (lf 1171471)) (lf 16040583343) (lf 121510330785989) (lf 14020088509751603462204)) (node (node (lf 5838675991) (lf 138552693194836) (lf 5838675991) (lf 5838675991)) (lf 4228358203) (lf 139103053766869) (lf 3178801)) (node (lf 86441664369572614550765582) (lf 811075) (lf 107598678076773038304034852) (lf 3309923))) (node (node (node (lf 78582687194285503361908741) (lf 15771828248) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1044928033423917192) (lf 7449731087) (lf 958547)) (node (node (lf 1543675923) (lf 123156577386536) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 1108007568553951430) (lf 17249050817)) (node (node (lf 18143619768329) (lf 15435915366) (lf 18143619768329) (lf 18143619768329)) (lf 68723570810925) (lf 53332690034775) (lf 3391803)) (node (lf 53328528777241) (lf 954875284410613892) (lf 13208364209916567142438) (lf 3342701))) (node (node (node (lf 11208302727) (lf 15771861020) (lf 11208302727) (lf 11208302727)) (lf 1417261) (lf 663629) (lf 1728691)) (node (node (lf 46731190542357) (lf 138550545711156) (lf 46731190542357) (lf 46731190542357)) (lf 4094074917) (lf 6376104027) (lf 3383707)) (node (lf 32437673631771) (lf 139100905971885) (lf 123710025097375) (lf 3244363)) (node (lf 1859747) (lf 5436399685) (lf 7047258153) (lf 3187075))) (node (node (node (lf 92918464454791) (lf 11274616867) (lf 92918464454791) (lf 92918464454791)) (lf 8707709976289488437388) (lf 5839151123) (lf 2097384)) (node (node (lf 99516071190661) (lf 15033983072) (lf 99516071190661) (lf 99516071190661)) (lf 319511) (lf 68725718605909) (lf 3522845)) (node (lf 51129237069845) (lf 1581121) (lf 141302345490653) (lf 3490135)) (node (lf 125906229436549) (lf 1925325) (lf 1941613) (lf 83572547584016)))) (node (node (node (node (lf 1335431) (lf 10939990040) (lf 1335431) (lf 1335431)) (lf 2751766537) (lf 13758931085) (lf 7449927727)) (node (node (lf 96217938927759) (lf 876579) (lf 96217938927759) (lf 96217938927759)) (lf 4362477615) (lf 117112082825364) (lf 139104127525053)) (node (node (lf 84023517438318590189256710) (lf 14362173526) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819325083) (lf 123709890928797) (lf 3391797)) (node (lf 999886538786652302) (lf 1859779) (lf 130307497435301) (lf 3424613))) (node (node (node (lf 10000375941) (lf 10940022812) (lf 10000375941) (lf 10000375941)) (lf 483373) (lf 14027448463) (lf 811091)) (node (node (lf 10403094675) (lf 15771959336) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 1108007568553853078) (lf 3162371)) (node (node (lf 1677893641) (lf 16913358972) (lf 1677893641) (lf 1677893641)) (lf 106115557187765) (lf 53332690001951) (lf 3408193)) (node (lf 53328528744465) (lf 6912860231) (lf 9076870068535266394278) (lf 3441009))) (node (node (node (lf 1122313) (lf 92369580261406) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 6510223377) (lf 8389566517)) (node (node (lf 46732801187861) (lf 117660629778496) (lf 46732801187861) (lf 46732801187861)) (lf 93091568025196665124454420) (lf 14967087323) (lf 3178765)) (node (lf 10404369013426501148690) (lf 4362592315) (lf 1008928926708908190) (lf 3359055)) (node (lf 55528894341157) (lf 5436399625) (lf 15638257833) (lf 3416479))) (node (node (node (lf 92919001325701) (lf 12885426211) (lf 92919001325701) (lf 92919001325701)) (lf 7449485359) (lf 14698602707) (lf 8389615675)) (node (node (lf 117108525670533) (lf 15436636262) (lf 117108525670533) (lf 117108525670533)) (lf 1396149972701069334) (lf 68725987057749) (lf 3326241)) (node (lf 51131384602653) (lf 141300197744829) (lf 140752589652176) (lf 3490139)) (node (lf 1368103) (lf 1794243) (lf 8389501005) (lf 10939924496)))) (node (node (node (node (lf 873787397950718084) (lf 10201096216) (lf 873787397950718084) (lf 873787397950718084)) (lf 92919941079177) (lf 1695823) (lf 7449944145)) (node (node (lf 113811198828687) (lf 16912449571) (lf 113811198828687) (lf 113811198828687)) (lf 3288670225) (lf 52232775721043) (lf 1139548160517701820)) (node (node (lf 118208171548823) (lf 126458870415456) (lf 118208171548823) (lf 118208171548823)) (lf 1548349) (lf 139103053717709) (lf 3522869)) (node (lf 18144022470681) (lf 6778691653) (lf 1062975421309026468) (lf 3359079))) (node (node (node (lf 13221666949) (lf 10469531676) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 16040845519) (lf 2056439)) (node (node (lf 12013756563) (lf 13087703092) (lf 12013756563) (lf 12013756563)) (lf 417811) (lf 48934106603545) (lf 3293443)) (node (lf 84122707067016) (lf 139100906021045) (lf 6376087583) (lf 3342663)) (node (lf 1335331) (lf 56630687948871) (lf 7047274597) (lf 3539313))) (node (node (node (lf 1140924421) (lf 13087522846) (lf 1140924421) (lf 1140924421)) (lf 11879686285) (lf 123709085556881) (lf 2023655)) (node (node (lf 99516071190675) (lf 12885778496) (lf 99516071190675) (lf 99516071190675)) (lf 103915996881045) (lf 14967070875) (lf 3211543)) (node (lf 120407060603027) (lf 516155) (lf 53332690051105) (lf 3424597)) (node (lf 99517413531813) (lf 12101532530699875680264) (lf 893035) (lf 3539325))) (node (node (node (lf 24740957921293) (lf 1335363) (lf 24740957921293) (lf 24740957921293)) (lf 11879702695) (lf 1744981) (lf 1135045110511911098)) (node (node (lf 7822122132367603810436) (lf 16912449603) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 532521) (lf 68725987057693) (lf 3227943)) (node (lf 121508719730843) (lf 1153027620231151792) (lf 15504023779) (lf 3408225)) (node (lf 88859811084653856798556166) (lf 6241787981) (lf 110016824868412175078228012) (lf 9664225296))))) (node (node (node (node (node (lf 286739) (lf 125353990062096) (lf 286739) (lf 286739)) (lf 1035923583015338118) (lf 7315628109) (lf 1957999)) (node (node (lf 112710479126669) (lf 14362632278) (lf 112710479126669) (lf 112710479126669)) (lf 11745419407) (lf 102762974708232082422267924) (lf 14020088513050675216444)) (node (node (lf 47830836387863) (lf 126458065109076) (lf 47830836387863) (lf 47830836387863)) (lf 3557105689) (lf 105181121517887267174711324) (lf 3244331)) (node (lf 990895282651824268) (lf 565315) (lf 107598678076773038304280644) (lf 3539297))) (node (node (node (lf 2483200005) (lf 125354526933016) (lf 2483200005) (lf 2483200005)) (lf 128104984289417) (lf 7449731143) (lf 1657384043480219696)) (node (node (lf 936845489248256136) (lf 13087604776) (lf 936845489248256136) (lf 936845489248256136)) (lf 106114751783057) (lf 12617969311018801217558) (lf 210014103650366)) (node (node (lf 963857191810515078) (lf 15301697636) (lf 963857191810515078) (lf 963857191810515078)) (lf 68723839311925) (lf 9298167940976811278492) (lf 3227961)) (node (lf 35736342749201) (lf 125908377247941) (lf 13208364209916567371846) (lf 3539303))) (node (node (node (lf 79187223900077411688054791) (lf 125354795368476) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1532067) (lf 663631) (lf 2056371)) (node (node (lf 46730922074131) (lf 126455917625396) (lf 46730922074131) (lf 46730922074131)) (lf 33538661834789) (lf 53332287332377) (lf 3449251)) (node (lf 10268868744) (lf 139101174472877) (lf 123710025195679) (lf 3490121)) (node (lf 1351843) (lf 127008023044231) (lf 7047274537) (lf 3506547))) (node (node (node (lf 2751668233) (lf 126454441230366) (lf 2751668233) (lf 2751668233)) (lf 12684992653) (lf 6107603027) (lf 17181884648)) (node (node (lf 86321931657349) (lf 14362001475) (lf 86321931657349) (lf 86321931657349)) (lf 103366241058964) (lf 53332555817045) (lf 3326235)) (node (lf 981886983952621714) (lf 106115691307167) (lf 12986944728738332016672) (lf 3408215)) (node (lf 125905424130181) (lf 1695949) (lf 1958123) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 85772107743256) (lf 1335429) (lf 1335429)) (lf 22542605918217) (lf 14027432077) (lf 909391)) (node (node (lf 87420906365063) (lf 15302156388) (lf 87420906365063) (lf 87420906365063)) (lf 16040452239) (lf 121510330671253) (lf 141304224768189)) (node (node (lf 5838659603) (lf 123159664394326) (lf 5838659603) (lf 5838659603)) (lf 94905178124558541550665754) (lf 139103053766813) (lf 3211569)) (node (lf 122606218076311) (lf 1614019) (lf 130307766132933) (lf 3342691))) (node (node (node (lf 10000343173) (lf 138548666662936) (lf 10000343173) (lf 10000343173)) (lf 1044931881915957384) (lf 100949364644900102929432590) (lf 1007715)) (node (node (lf 1812111379) (lf 125355600674856) (lf 1812111379) (lf 1812111379)) (lf 106114751733905) (lf 999917328870719638) (lf 141304224555201)) (node (node (lf 2214797335) (lf 15772467302) (lf 2214797335) (lf 2214797335)) (lf 68723570810909) (lf 6510338139) (lf 3178813)) (node (lf 35736342732817) (lf 1026932878448541828) (lf 13208364209366475784230) (lf 3285391))) (node (node (node (lf 13355786375) (lf 138548935098396) (lf 13355786375) (lf 13355786375)) (lf 3288703013) (lf 6510223437) (lf 1126035161941164210)) (node (node (lf 46730922074117) (lf 12885450816) (lf 46730922074117) (lf 46730922074117)) (lf 4094074901) (lf 6241869907) (lf 3490055)) (node (lf 50029859676187) (lf 139100905971869) (lf 122610245099679) (lf 3260747)) (node (lf 1351717) (lf 5973270597) (lf 860201) (lf 3219847))) (node (node (node (lf 92919001325703) (lf 11275624488) (lf 92919001325703) (lf 92919001325703)) (lf 1433647) (lf 14430150867) (lf 2056315)) (node (node (lf 117108257235077) (lf 15301640259) (lf 117108257235077) (lf 117108257235077)) (lf 4228276263) (lf 51133398294557) (lf 3440927)) (node (lf 51131384569883) (lf 35738356260913) (lf 123709958095056) (lf 3539287)) (node (lf 6641602578041397330052) (lf 1695939) (lf 8389501029) (lf 85771570872336)))) (node (node (node (node (lf 1597575) (lf 92369177608216) (lf 1597575) (lf 1597575)) (lf 3288670217) (lf 15906611405) (lf 131407143362735)) (node (node (lf 113810124972175) (lf 1925155) (lf 113810124972175) (lf 113810124972175)) (lf 3288703017) (lf 990909030104334484) (lf 1153060609606910172)) (node (node (lf 87421443301523) (lf 15772336214) (lf 87421443301523) (lf 87421443301523)) (lf 12550824091) (lf 139103322218701) (lf 3424565)) (node (lf 999903581552459926) (lf 1613893) (lf 1062977070778040516) (lf 3457381))) (node (node (node (lf 11074117765) (lf 92369446043676) (lf 11074117765) (lf 11074117765)) (lf 10994736881380318609442) (lf 14966972615) (lf 811059)) (node (node (lf 14161191059) (lf 138549740404776) (lf 14161191059) (lf 14161191059)) (lf 434227) (lf 9076798001593970114710) (lf 3187075)) (node (lf 2214797321) (lf 106115557187741) (lf 6510338127) (lf 3522881)) (node (lf 53330676293657) (lf 6912925767) (lf 9076843046387410583718) (lf 3457393))) (node (node (node (lf 1140924423) (lf 98966650126366) (lf 1140924423) (lf 1140924423)) (lf 7315365933) (lf 663569) (lf 7852564565)) (node (node (lf 46732801122309) (lf 123158187999296) (lf 46732801122309) (lf 46732801122309)) (lf 103915996995749) (lf 16846135515) (lf 3522835)) (node (lf 87421711769747) (lf 4362592287) (lf 1004422578034032798) (lf 3490127)) (node (lf 55528357404677) (lf 5973352517) (lf 15638241449) (lf 3441021))) (node (node (node (lf 92919001391241) (lf 12886237248) (lf 92919001391241) (lf 92919001391241)) (lf 4228243495) (lf 14430134419) (lf 1007707)) (node (node (lf 117110136348821) (lf 1925187) (lf 117110136348821) (lf 117110136348821)) (lf 532533) (lf 53332555767837) (lf 3227941)) (node (lf 85837127663781805736280084) (lf 141300197744817) (lf 1859683) (lf 3277149)) (node (lf 6912548903) (lf 1925339) (lf 8389500973) (lf 92368640737296)))) (node (node (node (node (lf 1089541) (lf 13087473688) (lf 1089541) (lf 1089541)) (lf 128104984289447) (lf 5436465223) (lf 1657385143260479568)) (node (node (lf 26939175854089) (lf 16912769148) (lf 26939175854089) (lf 26939175854089)) (lf 4362477585) (lf 52232641470535) (lf 1153060608667254972)) (node (node (lf 118207768879239) (lf 15033262176) (lf 118207768879239) (lf 118207768879239)) (lf 35738222026781) (lf 139103053717661) (lf 3408183)) (node (lf 18144022470673) (lf 5704818693) (lf 1062977070777794724) (lf 3408231))) (node (node (node (lf 13221798021) (lf 13087506460) (lf 13221798021) (lf 13221798021)) (lf 1925293) (lf 14966972559) (lf 2023651)) (node (node (lf 14161240211) (lf 116560312827956) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 6510288983) (lf 3326211)) (node (lf 84122707067016) (lf 106115557138605) (lf 6376054863) (lf 3375433)) (node (lf 303139) (lf 56630687883271) (lf 7047274597) (lf 3359091))) (node (node (node (lf 1677795333) (lf 116558836432926) (lf 1677795333) (lf 1677795333)) (lf 15906250925) (lf 123159329751244) (lf 2023639)) (node (node (lf 117108257235091) (lf 15772155968) (lf 117108257235091) (lf 117108257235091)) (lf 103366241173668) (lf 14698569883) (lf 3326231)) (node (lf 120407194820755) (lf 4228341791) (lf 53332689952801) (lf 3473749)) (node (lf 95119098552453) (lf 12101532535097922191368) (lf 909419) (lf 3359103))) (node (node (node (lf 42333143965709) (lf 1597603) (lf 42333143965709) (lf 42333143965709)) (lf 12819243183) (lf 51132995510293) (lf 2072701)) (node (node (lf 7822230220957683957892) (lf 16913031292) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 532505) (lf 68725718556749) (lf 3326247)) (node (lf 121506572181645) (lf 140750441922748) (lf 8634112179769926238370) (lf 3440993)) (node (lf 96218610196615) (lf 7315529805) (lf 139104127590605) (lf 13087408144))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126453501706256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 14027432133) (lf 909415)) (node (node (lf 918828891648401540) (lf 15033172003) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 102762974726246480931749908) (lf 14020088513050138345532)) (node (node (lf 1677910023) (lf 14227955796) (lf 1677910023) (lf 1677910023)) (lf 1405158271601672216) (lf 123709890978005) (lf 3309867)) (node (lf 1302559) (lf 581699) (lf 107598678076773038304280612) (lf 3195235))) (node (node (node (lf 4630683653) (lf 126454038577176) (lf 4630683653) (lf 4630683653)) (lf 792726454291169416) (lf 5302181903) (lf 1007733)) (node (node (lf 936845489248239752) (lf 116559507521576) (lf 936845489248239752) (lf 936845489248239752)) (lf 106114751766697) (lf 12617996333166656798742) (lf 1720442135247568958)) (node (node (lf 1253401) (lf 15772450916) (lf 1253401) (lf 1253401)) (lf 68723839311917) (lf 9298167940976408625308) (lf 3309881)) (node (lf 53328528793617) (lf 117111747289221) (lf 13208364209916567371814) (lf 3178861))) (node (node (node (lf 9597689991) (lf 126454307012636) (lf 9597689991) (lf 9597689991)) (lf 1925307) (lf 6510223439) (lf 1859795)) (node (node (lf 46731190509587) (lf 12080472116) (lf 46731190509587) (lf 46731190509587)) (lf 33538661834773) (lf 5973385241) (lf 3482023)) (node (lf 1269787) (lf 139101174472861) (lf 123710025162959) (lf 3162443)) (node (lf 1368227) (lf 963883583311200390) (lf 860261) (lf 3252619))) (node (node (node (lf 79790579942186610048679940) (lf 15771877406) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906349229) (lf 5704933395) (lf 2097398)) (node (node (lf 99516339658901) (lf 14362894422) (lf 99516339658901) (lf 99516339658901)) (lf 516135) (lf 68725987057755) (lf 3375389)) (node (lf 1286173) (lf 105565935583406) (lf 12986944727638820388896) (lf 3424599)) (node (lf 99517413499013) (lf 1679555) (lf 1925347) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 86871619387416) (lf 1597573) (lf 1597573)) (lf 3288670247) (lf 14832738501) (lf 909359)) (node (node (lf 96216999387271) (lf 15435874339) (lf 96216999387271) (lf 96216999387271)) (lf 8781505959783715618958) (lf 120960574963908) (lf 141304224653501)) (node (node (lf 5838725143) (lf 125358687682646) (lf 5838725143) (lf 5838725143)) (lf 12819341499) (lf 123709890928845) (lf 3326257)) (node (lf 105014032031887) (lf 1630403) (lf 130307766132901) (lf 3375461))) (node (node (node (lf 11074084997) (lf 86871887822876) (lf 11074084997) (lf 11074084997)) (lf 1044931881915941000) (lf 14027448519) (lf 1007699)) (node (node (lf 82814444134824463330082835) (lf 126455112319016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 864788446912544936) (lf 1108007568553951382) (lf 17248821441)) (node (node (lf 1677910025) (lf 138553901154406) (lf 1677910025) (lf 1677910025)) (lf 68723570745373) (lf 53332690001999) (lf 3350935)) (node (lf 53328528777233) (lf 1630279) (lf 128108608413863) (lf 3375473))) (node (node (node (lf 11208417415) (lf 10603487262) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 5436448785) (lf 8389566565)) (node (node (lf 46732801155093) (lf 13087801408) (lf 46732801155093) (lf 46732801155093)) (lf 3557072917) (lf 8255168603) (lf 3293449)) (node (lf 10404224882845128286226) (lf 9298023808194401632412) (lf 122609976598687) (lf 3293515)) (node (lf 55528894308389) (lf 7047012421) (lf 15638257893) (lf 3375485))) (node (node (node (lf 84122371432581) (lf 12080021539) (lf 84122371432581) (lf 84122371432581)) (lf 3288719399) (lf 14698586323) (lf 1024123)) (node (node (lf 117110136316053) (lf 15302418532) (lf 117110136316053) (lf 117110136316053)) (lf 4228276247) (lf 68725718605853) (lf 3490079)) (node (lf 33537319477269) (lf 4362575921) (lf 140752589668572) (lf 3391835)) (node (lf 8412490009117514285188) (lf 1794255) (lf 7315693645) (lf 86871082516496)))) (node (node (node (node (lf 1335443) (lf 98966247473176) (lf 1335443) (lf 1335443)) (lf 7046832169) (lf 14832738445) (lf 131407344681134)) (node (node (lf 96217938911367) (lf 1335403) (lf 96217938911367) (lf 96217938911367)) (lf 4362477613) (lf 120960574849172) (lf 1153060609606910140)) (node (node (lf 118207768879251) (lf 138552827412566) (lf 118207768879251) (lf 118207768879251)) (lf 16845856923) (lf 123709890863261) (lf 3473717)) (node (lf 999903581552459918) (lf 5704884293) (lf 1062977070778040484) (lf 3506533))) (node (node (node (lf 13221601413) (lf 98966515908636) (lf 13221601413) (lf 13221601413)) (lf 1433773) (lf 16040714439) (lf 679987)) (node (node (lf 10403111059) (lf 105565196386356) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 53332287348821) (lf 3227907)) (node (lf 84628054144109948558278664) (lf 139101174472891) (lf 6510338079) (lf 3547567)) (node (lf 53330676293649) (lf 5839052807) (lf 9076870067985174806694) (lf 3482023))) (node (node (node (lf 1677795335) (lf 105563719991326) (lf 1677795335) (lf 1677795335)) (lf 11879686309) (lf 6510223377) (lf 7852564533)) (node (node (lf 83417800140907063963435012) (lf 125357211287616) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103915996995733) (lf 14832853147) (lf 3178773)) (node (lf 102815008792731) (lf 532543) (lf 1843297) (lf 3375445)) (node (lf 55528894275589) (lf 12101532535098593296452) (lf 128108541542568) (lf 3473789))) (node (node (node (lf 756683911430455428) (lf 548899) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449468967) (lf 14698569875) (lf 1007675)) (node (node (lf 117110136283269) (lf 1597547) (lf 117110136283269) (lf 117110136283269)) (lf 434217) (lf 68725987057741) (lf 3326245)) (node (lf 85837127663781805736230924) (lf 141300197728433) (lf 6913040483) (lf 3318163)) (node (lf 6912598055) (lf 1053962173398220994) (lf 68726792429645) (lf 98965710602256)))) (node (node (node (node (lf 1409359877) (lf 116558433779736) (lf 1409359877) (lf 1409359877)) (lf 97318121808009) (lf 6376005711) (lf 1657385143260479536)) (node (node (lf 44531361882121) (lf 98967321215016) (lf 44531361882121) (lf 44531361882121)) (lf 91880723694654925561987088) (lf 52232641470487) (lf 210014909087838)) (node (node (lf 118208171532435) (lf 15772418144) (lf 118208171532435) (lf 118208171532435)) (lf 68723839311931) (lf 139103053652125) (lf 3473719)) (node (lf 35736342749213) (lf 6778560517) (lf 1892455) (lf 3424615))) (node (node (node (lf 1105927) (lf 116558702215196) (lf 1105927) (lf 1105927)) (lf 1433763) (lf 16040714383) (lf 2023635)) (node (node (lf 7748434236364146507923) (lf 117659824472116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 53332287348761) (lf 3350935)) (node (lf 10268885140) (lf 106115557138589) (lf 6376054815) (lf 3408201)) (node (lf 319523) (lf 98531217821735768159698950) (lf 57731273498665) (lf 3391859))) (node (node (node (lf 2751537157) (lf 117658348077086) (lf 2751537157) (lf 2751537157)) (lf 12684992677) (lf 114912791199888) (lf 16577781975)) (node (node (lf 99516339626131) (lf 138551351017536) (lf 99516339626131) (lf 99516339626131)) (lf 103366241173652) (lf 16846119067) (lf 3522841)) (node (lf 981871590655615122) (lf 516143) (lf 12986944728738600517712) (lf 3490133)) (node (lf 125905692598437) (lf 12101532535098593296392) (lf 876643) (lf 3383707))) (node (node (node (lf 9887797121270329483268) (lf 14227767331) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702671) (lf 102762974726248130400632900) (lf 68727732019293)) (node (node (lf 1237015) (lf 117661971955796) (lf 1237015) (lf 1237015)) (lf 335897) (lf 51132995575837) (lf 3375401)) (node (lf 846763051944411276) (lf 140750441922736) (lf 1876069) (lf 3473761)) (node (lf 127005338443943) (lf 6241755205) (lf 139104127590573) (lf 116557896908816))))) (node (node (node (node (node (lf 1106053) (lf 15771762704) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 14832771277) (lf 7449927759)) (node (node (lf 918828892453707908) (lf 15033720928) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226767) (lf 102762974726248130400518164) (lf 114852565098911132447113276)) (node (node (lf 47830433718279) (lf 15772319828) (lf 47830433718279) (lf 47830433718279)) (lf 1531963) (lf 139103322218715) (lf 3326251)) (node (lf 86441664369572614550798358) (lf 680003) (lf 107598678058756990325784612) (lf 3228003))) (node (node (node (lf 4630814725) (lf 10201423896) (lf 4630814725) (lf 4630814725)) (lf 1044931881915957412) (lf 7449862223) (lf 958563)) (node (node (lf 1204243) (lf 117659019165736) (lf 1204243) (lf 1204243)) (lf 97318390276241) (lf 12617996332616565440534) (lf 17249050849)) (node (node (lf 18143619768341) (lf 138553766936676) (lf 18143619768341) (lf 18143619768341)) (lf 68723839311901) (lf 1826911) (lf 3326265)) (node (lf 53330676293663) (lf 125908377182341) (lf 13208337187768711561254) (lf 3309933))) (node (node (node (lf 10134560903) (lf 10469859356) (lf 10134560903) (lf 10134560903)) (lf 1053944579064430754) (lf 6510223437) (lf 1859763)) (node (node (lf 46732801122323) (lf 15772057652) (lf 46732801122323) (lf 46732801122323)) (lf 29140480991253) (lf 6510288921) (lf 3547567)) (node (lf 17044376608787) (lf 103915996946589) (lf 123710025162911) (lf 3195211)) (node (lf 1466531) (lf 1035941177349128326) (lf 7047258153) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 138549069316126) (lf 84122371432583) (lf 84122371432583)) (lf 15906218125) (lf 6107619411) (lf 2015464)) (node (node (lf 117108525703317) (lf 15033172035) (lf 117108525703317) (lf 117108525703317)) (lf 516119) (lf 53332555816989) (lf 3440925)) (node (lf 33537051025429) (lf 105015844126878) (lf 123710025212113) (lf 3473751)) (node (lf 125906229502117) (lf 1794253) (lf 2056427) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 10200834072) (lf 1204359) (lf 1204359)) (lf 3288670245) (lf 15906480325) (lf 7449927759)) (node (node (lf 113809185431687) (lf 15436374118) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 120960574963860) (lf 141304224522429)) (node (node (lf 5838659591) (lf 126458199326806) (lf 5838659591) (lf 5838659591)) (lf 12685107355) (lf 139103322218709) (lf 3375413)) (node (lf 855771350710796430) (lf 1728707) (lf 128108474179749) (lf 3391845))) (node (node (node (lf 13221568645) (lf 10469269532) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 14966989007) (lf 1007667)) (node (node (lf 10134659219) (lf 11275165736) (lf 10134659219) (lf 10134659219)) (lf 797232803100295312) (lf 1108003719927611542) (lf 141304157438144)) (node (node (lf 2214797333) (lf 16912449643) (lf 2214797333) (lf 2214797333)) (lf 95507501207548606221221916) (lf 6510338135) (lf 3375425)) (node (lf 53330676293661) (lf 5839118407) (lf 9076870068535266394310) (lf 3408241))) (node (node (node (lf 13355901063) (lf 10940039198) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 794705) (lf 8389566549)) (node (node (lf 46731190509573) (lf 116561118134336) (lf 46731190509573) (lf 46731190509573)) (lf 33538661720085) (lf 104576584825608357357961242) (lf 3326217)) (node (lf 10404369013426501156891) (lf 1564735) (lf 1008928926708973774) (lf 3342667)) (node (lf 55528088969221) (lf 5973352519) (lf 128108608659625) (lf 3391869))) (node (node (node (lf 92918464454789) (lf 12080930868) (lf 92918464454789) (lf 92918464454789)) (lf 4228259887) (lf 14295916691) (lf 8389615707)) (node (node (lf 99516339626117) (lf 15435874371) (lf 99516339626117) (lf 99516339626117)) (lf 4228177943) (lf 53332555767885) (lf 3522847)) (node (lf 51129505521685) (lf 11806208975238779502624) (lf 140752589668560) (lf 3440987)) (node (lf 8412526040113556504708) (lf 1925327) (lf 7315693613) (lf 9663963152)))) (node (node (node (node (lf 1597587) (lf 105563317338136) (lf 1597587) (lf 1597587)) (lf 89464347790445215167578120) (lf 15906480269) (lf 7449976913)) (node (node (lf 113810124955783) (lf 1925283) (lf 113810124955783) (lf 113810124955783)) (lf 4362477609) (lf 1761367) (lf 1153060609606779068)) (node (node (lf 87421443301511) (lf 125359358771296) (lf 87421443301511) (lf 87421443301511)) (lf 9224227824150620029082) (lf 139103322218653) (lf 3506485)) (node (lf 999903581552427150) (lf 6778626117) (lf 1044961022799544484) (lf 3539301))) (node (node (node (lf 11074183301) (lf 105563585773596) (lf 11074183301) (lf 11074183301)) (lf 1417379) (lf 13893165199) (lf 13651140117477859147826)) (node (node (lf 12013723795) (lf 12080144436) (lf 12013723795) (lf 12013723795)) (lf 483379) (lf 5973401685) (lf 3252619)) (node (lf 84122774184073) (lf 103916399665309) (lf 6376087639) (lf 3227973)) (node (lf 87045020344130017658339344) (lf 6912794631) (lf 1908841) (lf 3506545))) (node (node (node (lf 2751537159) (lf 10603749406) (lf 2751537159) (lf 2751537159)) (lf 12685025453) (lf 123709085573265) (lf 7852433461)) (node (node (lf 86321931657363) (lf 126456722931776) (lf 86321931657363) (lf 86321931657363)) (lf 99517816152213) (lf 16846151899) (lf 3227925)) (node (lf 120407194837147) (lf 4362592287) (lf 53332690051161) (lf 3391829)) (node (lf 88253503491431971867082756) (lf 12101460473105837752328) (lf 1925227) (lf 3506557))) (node (node (node (lf 1155085) (lf 1597475) (lf 1155085) (lf 1155085)) (lf 7449600047) (lf 8043744303020015894674) (lf 16980598971)) (node (node (lf 6641530511650192507012) (lf 1925315) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 434201) (lf 53332555702301) (lf 3211559)) (node (lf 103914386186389) (lf 106115624304816) (lf 106993846205060452603936802) (lf 3375457)) (node (lf 6912532487) (lf 1679437) (lf 68726792429613) (lf 105562780467216)))) (node (node (node (node (lf 2483101701) (lf 117657945423896) (lf 2483101701) (lf 2483101701)) (lf 128104984289445) (lf 7449747535) (lf 13577299093589848621104)) (node (node (lf 792713258540826760) (lf 105564391079976) (lf 792713258540826760) (lf 792713258540826760)) (lf 106114751783081) (lf 12617996333166656897094) (lf 210014909087806)) (node (node (lf 118208171532423) (lf 138553498501216) (lf 118208171532423) (lf 118208171532423)) (lf 68723570860085) (lf 8265136760400524181660) (lf 3506487)) (node (lf 53328528793629) (lf 55531042021381) (lf 57731273482279) (lf 3457383))) (node (node (node (lf 4764803079) (lf 117658213859356) (lf 4764803079) (lf 4764803079)) (lf 1532079) (lf 1712209) (lf 2023603)) (node (node (lf 1220629) (lf 123157382692916) (lf 1220629) (lf 1220629)) (lf 837768498751226002) (lf 5973401625) (lf 3391749)) (node (lf 84122707067016) (lf 139101174472885) (lf 6375989279) (lf 3424585)) (node (lf 417827) (lf 127008023109831) (lf 860263) (lf 3424627))) (node (node (node (lf 1677860873) (lf 123155906297886) (lf 1677860873) (lf 1677860873)) (lf 11611185293) (lf 1728595) (lf 17249001705)) (node (node (lf 117108525670547) (lf 14227767363) (lf 117108525670547) (lf 117108525670547)) (lf 99517749035156) (lf 9224371956933029675162) (lf 3277083)) (node (lf 981886983952629915) (lf 516127) (lf 12986944728738600517664) (lf 3539285)) (node (lf 99517145063557) (lf 12101532535098593280008) (lf 1007723) (lf 3408255))) (node (node (node (lf 86321394720901) (lf 14228414548) (lf 86321394720901) (lf 86321394720901)) (lf 16040468655) (lf 102762089264516544363790356) (lf 14020088513050675347548)) (node (node (lf 47830433718291) (lf 123159530176596) (lf 47830433718291) (lf 47830433718291)) (lf 4362510377) (lf 68725718556701) (lf 3424553)) (node (lf 990878240020267148) (lf 140750441906352) (lf 59930162520133) (lf 3490145)) (node (lf 127004935774343) (lf 7315497029) (lf 1067481769849749676) (lf 117657408552976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ce1d984bb093d 0x24d61dc852d093d 0x24de033806d0031 0x24e607781df05c5) (w 0xd7c49dc66d0d41 0x24fe23084a0927b 0x1d6c33f862d08f9 0x1e4c36186c50fa6)) (q (w 0xe642e285890f22 0x18b435046c38bd6 0x25063e8878e8d8b 0x104404249438f5e) (w 0x251e19e82dc928b 0x1cec4a4c7dd0ec1 0x170c1ed84a51297 0x14d449e494d8766))) (q (q (w 0x25463e887ce929f 0x255633f89538ef2 0x191c2d849578abe 0x181434f49598c7e) (w 0x15242a183f492b7 0x1a4c320848e92bb 0x118425b848092bf 0x364074801892c3)) (q (w 0x25963ee87da92c7 0x1a0c35089678f9a 0x624b4c66d0a7a 0x128a4b5c113022e) (w 0x25b623084b7021a 0x12ae255863d0961 0x19fc4b7c9510f5d 0x18ac35249718c36)))) (q (q (q (w 0x22d4354869292e7 0x1aa434a49759192 0x25de4678909067e 0x25e635486a711a5) (w 0x25e448f86ad11b9 0x25f631c869292f7 0x91a4bfc9790cca 0x168a4c0c36106c6)) (q (w 0x3b424749838aea 0x1d843ee8754930b 0x25ce4b985a2930f 0x1dda4c4c7d10e61) (w 0x26363ed898b8fba 0x261c241498f8ac6 0x1b243dd86369323 0x264e32c86668f77))) (q (q (w 0x1d9a389c7c70e25 0x161a4cac79f0f6a 0x1f443ab49978c62 0x23524cdc7791333) (w 0x1d824cec89f0ba6 0x267e24f898b9316 0x15843bfc7810efd 0x19b434e49a18fca)) (q (w 0x26963e387589347 0x127c4d3c62d0d39 0x1b043bc85649353 0xb9c35049ab8eae) (w 0x26be336869e935b 0x7640f08925048d 0xd5435049b18386 0x26d63ee87cc9367))))) (q (q (q (q (w 0x26de41a80ed1079 0x1a624dcc2a5048d 0x3b444e49bb882e 0x1f743d649bd914a) (w 0x27063218694937f 0x23224e1c0ed027d 0x1a824e2c90901da 0x1dd43a649c78c4a)) (q (w 0x272611983e10e0a 0x12ba4e5c65b0cc9 0xaf416e49cd88be 0x26a24e8c0e1139f) (w 0xb8a212c4250852 0xcfc34b442983b2 0x11fc31484869353 0x8cc35e870688ff))) (q (q (w 0x274e235848e8e0f 0x91a4eac34b0d2d 0x263449e49d78cee 0x39c45d49d98ac2) (w 0x1b6a4dbc9b701ca 0x95412346db8d7a 0x1c463e8871093b7 0x1e4c4eec7b50eb5)) (q (w 0x161c4f0c48313bf 0x27961a582dc93c7 0x279e16886350909 0x1d72243c9ab090d) (w 0x13c441549e98f02 0x70c0e2822893d7 0x27be12d824693db 0x12aa1b0c36306c2)))) (q (q (q (w 0x1f743cc49f18a8e 0x1a824fac78d13e7 0x18bc35049f78ce6 0x1c16382823293f3) (w 0x1f6a4fdc4e10ae1 0x27f634f89bf937e 0x27524ffc1ff0455 0x56426f49d58a2e)) (q (w 0x1e642d1415988ea 0x11d62ba86050d92 0x1f6c500c6c50941 0x62501c6c90ec2) (w 0x8aa502c11b022a 0x3940a14a07853e 0x213c42c80189413 0x46408d811510b3))) (q (q (w 0x23944b5885c9417 0x216a505ca0b1106 0x2836470887f12d6 0x1f4a507c34506fd) (w 0x16b44c94a118f8e 0x284e27c86828b5b 0x158250ac66d0d05 0xbd44534a17835a)) (q (w 0x286e27086829433 0x22ea50ec4c11211 0x130440e4a1f8982 0x288e26088a49443) (w 0x50a4c4c9890f9d 0x103c3004a2581c6 0x10cc26c854e944f 0x127a2a7c197031e)))))) (q (q (q (q (q (w 0x1f1c3b24a298a5e 0x127c516c7e11457 0x28c63e3873e945f 0x28d61ee8a338ef6) (w 0x1c0c51bc7c50d69 0x9843004a39800a 0x8b251dc5930b2e 0x28f6300825b04c2)) (q (w 0x28fe19c8349048d 0xf840028a370e91 0x29064aa855c946f 0x290e36087cf0d05) (w 0x1594522c9530d05 0x29263e28748948f 0x1b2636487611451 0x1f4439e4a4b8eaa))) (q (q (w 0x17ec2ca4a4d8eae 0x294618c82dc949f 0x1a82529c1cd0b0d 0x14d42b18a55931a) (w 0xc441b24a5786ae 0x1aea1b2c1970322 0x96c51346bb8d7a 0x7842ca822d0b2e)) (q (w 0x289e17988168d7b 0x11f452cc6310b05 0x296e36087570f1e 0x205a100c1c50401) (w 0xda43574a5d85f2 0x29863bf855c94bf 0x253c29a8a638fca 0x11f41c9859294cb)))) (q (q (q (w 0x29a63c0876894cf 0x3744e7471f8e3e 0x29b629389b294d7 0x1202537c66d0cfd) (w 0x29c632b84f301a2 0x1592539c6590cc5 0x161a53ac67f12a6 0x19fa53bc1cd0b92)) (q (w 0x267c2af4a798bd6 0x29ee1cc88d4933f 0x159253ec461093d 0x29142af4a7f889e) (w 0x2a0e2f986809503 0x1b72542c7810e85 0xd044c046dd8d8e 0x158a543c37f06fa))) (q (q (w 0xe6423e4a8988aa 0x2a3606488349517 0x12547c9a50fa5 0x120235ac6b70d6a) (w 0x217235bc4611496 0x2302548c52f0a6a 0xffc33f4a938732 0x2a5e3638720952b)) (q (w 0xf5e2b28a3307ad 0x230254cc1fd048d 0x17ac4554a9b8bd6 0x113c2e583dc953b) (w 0x1b1e3638718953f 0x159238cca390465 0x11441eb4a399466 0x2a8622783d487af))))) (q (q (q (q (w 0x1202381c7030465 0x160a551c67f151e 0x1d241f04aa58c56 0x2a9e19882468e93) (w 0x161c554c1cb05c5 0xd1c19b82469557 0xd1e4c48688866f 0x1df44c4c7b50f65)) (q (w 0x2abe2b28623155b 0x1594558ca3307a9 0x113c1cc85c51567 0xe642e283d4956b) (w 0x1cf255cc44f156f 0x97416e4abb9282 0xbf417d889e84bb 0xbec17b88b4957b))) (q (q (w 0x2b063548662957f 0x2b0e158831905b5 0x2a32562c7b50e81 0x2e415f4a8d819a) (w 0x2b265268482958f 0x60a565c35f10a9 0x1d5c23f407f80fe 0x292360c3930d82)) (q (w 0x17f42ca4acd88b6 0x6cc0d48836959f 0x1acc358800495a3 0x212c27984808d63) (w 0x2b4e2308a288d67 0x1dda56ac2fd1165 0xbf445346c98d92 0x2b66297899e95af)))) (q (q (q (w 0x123a56dc53510b5 0x236a56ec0bf09c2 0xe9c2cb4adf85f6 0x2b8e1af896895c3) (w 0x12b2572c52f0abd 0x28a573c0fd0a4e 0x262c2b14ae980a2 0xe9c24a4aeb894a)) (q (w 0x2bbe29788a695db 0x2b62578c66d0d09 0x1ada579c4f3035e 0x162235bc65709e6) (w 0x28257ac7810f2a 0x34435b4af780da 0x2be628d848e8d6f 0x2a0257dc2f311b9))) (q (q (w 0x2bf6328832b033e 0x244c57fc46b0959 0xc4c3254b01920e 0xca43404b03862a) (w 0x14409c4b058be6 0x2c2607e84a2960f 0x128a585c29b06dd 0x58238fc2f10e3e)) (q (w 0x2c360cb81950226 0x229a553c33b154d 0x26fc30e4b0f85f2 0x103c2ca4b118d3a) (w 0x11ac2484b138b2e 0x2c5e3ee878c962b 0x2c6629e83570d41 0x258458dca8f0d05))))))) (q (q (q (q (q (q (w 0x194419580d109fe 0xd7c086871e963b 0x7b412a837e963f 0x1872590c2dd006e) (w 0x14f425249fd93fa 0x168a591c4bf0766 0x1882592c4a30c62 0xa8c5534b278c0a)) (q (w 0x2582594c37d06f6 0x2cb60648b2b89fe 0x143c332863d0919 0x1a542c682da965f) (w 0x19a433286390c7e 0x190c12a82da9663 0x2602599c25b0d2a 0xb6c1bd8b2103ce))) (q (q (w 0x2cde22983dc966b 0x19b427f8b1b0901 0x1a7259cc64f1637 0x13fc2404b3b8c0a) (w 0x5240a589c8967b 0x2d0658b87da967f 0x1a745a1c9bf0c41 0x2d1e3e387e0968b)) (q (w 0x16ca5a4c6ad0cc9 0x2d2e32c85cd0af2 0x272a5a6ca4d07bd 0x28443c84b4f8d5a) (w 0x16245a8c6811423 0x22d45a788bc96a7 0x2d5e2a084a896ab 0x194c1cc89970905)))) (q (q (q (w 0x2d6e315867e96b3 0x1d943e387e11275 0x193c0648b1a96bb 0x24fc4c384809637) (w 0x2cb63278b2c96bf 0x2d8619f8931154d 0x91a5b1c7810f41 0x120a5b2c3330682)) (q (w 0x235453d8b678ca6 0x2dae30285a896d3 0x169434089b50f31 0x128a4dac5750bd6) (w 0x1d0a5b6c5a9132a 0x19344da4b6396c6 0xaec0f682da936b 0x2c8416d4b6f8472))) (q (q (w 0x2dc63e8879a9643 0xf6a5b9c4350c29 0x18444e44b759576 0x13fc50a4b778c1e) (w 0x2dee31885a696f3 0x1ec25bec94b07b5 0x1e7430e8b7f8f8e 0x4f402589629703)) (q (w 0xd7c42a81190282 0x1e743e387e10d3e 0x7cc17a85a9116a 0x235c2db8873119a) (w 0x14dc4e44b83875a 0xfec2f9835906ba 0x187434f869d083a 0x1f1c3d687e10c42))))) (q (q (q (q (w 0x16a43cc879d0fba 0x2e16302866d03e6 0x21c41d68b8311a2 0xbf440b88d91196) (w 0x25e446e866d0b6e 0x2e0e46b86050aaa 0x129a5c3c1f10b49 0x5825c4c5a30c62)) (q (w 0x2e042d24b8b89aa 0xecc5c24b818bd6 0x2e3646c88cb10e2 0x15544bc88dd0b6e) (w 0x215408c84b0971f 0x1a7c34e835f0a4e 0x46456582f08963 0x11cc49b4acb81fa))) (q (q (w 0x1fdc56584af0282 0x18842d2863308a6 0x1f1c3d687210f3a 0x1f9c3f087dd0e6a) (w 0x23340f984b10fb6 0x181433685b710e6 0x2b2e02481408963 0x2e0c5c784b111a1)) (q (w 0x235c2aa897911ba 0x26d2258c2fd102e 0x128a4dac66d0c0a 0xecc25b8961130e) (w 0xbd445a4b8388c2 0x12c62588664971f 0x14f43f086050d49 0x215433687c706be)))) (q (q (q (w 0x85c4b588dd0dfe 0x1440e5802d0696 0x50c09e82df05ba 0x16dc43988cd01ca) (w 0x18145c046ff83e6 0xb416f4b818aea 0x24f25c8c0e90286 0x2e444b54b938a7a)) (q (w 0xbc431a84a6972b 0xbc25cbc71d0ece 0x1f8438e86a50c5e 0x1e743cf87c70f6a) (w 0x2e6e1d985a89733 0x14f45cec6051732 0x2e5442a835f173f 0x16dc43988cd01fa))) (q (q (w 0xd7c0868b9e9743 0x1cec59b4b9f8b6e 0xc445c54ba38b6e 0x149c2b681970322) (w 0x2e8c3ee8761093e 0x1fdc23084b70766 0x3b40338045119e 0x4f4028896301b2)) (q (w 0x2e845cf88550282 0x7cc17a88b50dfe 0x18fc32d865f11a2 0x235c43988cd0962) (w 0x2372258c2fd102e 0x17042aa8979171a 0x1bfe46b84b10cd2 0x18724fac9f50b09)))))) (q (q (q (q (q (w 0x1144b14b8b9286 0x1bfc32d88d0971b 0x20aa258c4b10cce 0x1e842d346ff970a) (w 0x1da63b486330f02 0x168a5cfc6ad0cd1 0x13fc4f34ba38c0a 0x18724f3c0d10656)) (q (w 0x3f45c14ba58c0a 0x2ea631585a2974f 0x1c7e25187690e3d 0x1da64c0833b1669) (w 0x2e5a5d5c5b716d5 0x2e5e1af810d0a7a 0x203459a833f0dfd 0x2eac3cf87b5172e))) (q (q (w 0x20442db86ad040a 0x203c41488271032 0xbd440a83b303e6 0x2d2431f865b103e) (w 0x1c8417846ff973e 0x1f9c2d287350c66 0x43429e8b931732 0x150c0b04b9986be)) (q (w 0x9f40cb818f1757 0x2c325d6c37d01b2 0x26041be827d12ba 0x2a3c343427d848e) (w 0x1e425d7c485161b 0x70c59047918f8e 0x2ec619f8b3105b6 0x18c41e783c908f9)))) (q (q (q (w 0x1ebc3ac85a50c42 0x1f4c3e887c70f36 0xf4431047598f9e 0x1f7437e87ad042e) (w 0xd3c0e5869f0fb6 0x85e31f837b05b6 0x193c27f87590d05 0x1bf62c782de87a3)) (q (w 0x23f43acc0ed0922 0xc6419e883f07a2 0x2e04336890d042e 0x196c31f863d0b6e) (w 0x2cc459042178c0a 0x85c48a83d1867e 0x8141d98883117a 0x7cc32d863f0d5a))) (q (q (w 0x1f6e4ef8582842f 0x1bfc5cf82f5042d 0x17a434a421785fa 0x2d1e5a3879c9643) (w 0x2ece21f85270add 0x2c225dac33f1661 0x2fc3e8813d0ec6 0x19b43418b390f9e)) (q (w 0x1a72584c64f08c2 0x2d125d9c6211766 0x1d9c24f4b458cda 0x2ee625b8a7c976f) (w 0x25fc4c2891512ee 0x18f431c855512ea 0x1e7c3da87670cb6 0x25d62db86050b52))))) (q (q (q (q (w 0x50409e8b8d032d 0x2e5c4338b950ed2 0x232444d893111f6 0x2ee445d4977922a) (w 0x143c34a833f16aa 0x1ab44ba856712ee 0x1d9c32d863f0c72 0x187c2f4879f0f6a)) (q (w 0x1e643ee87ad087e 0x159e2db86050b52 0x2d5413e8b9710a5 0xcd443788b9118e) (w 0x141c34a833f0686 0x15b44bb84070a2e 0x187c2f485670a4e 0x18fc31c86ad087e))) (q (q (w 0x1eb43cf87b50cb6 0x18142d487990fba 0x2574429427d8b6e 0x17545da88b9118e) (w 0x1e7c3da86ad172e 0x159e2db86050b52 0x159c44183d11179 0x196c31f86ad0a26)) (q (w 0x159e16c859887a3 0x257409e8413081a 0x219c2ea8b95166a 0x226c49888fb172e) (w 0x15c41e889151192 0x1e7c3da827d0ade 0x16dc35686050b52 0x9f632d863f0c76)))) (q (q (q (w 0xf4631f86ad1761 0x2a9a4aec7b50f3d 0x4f419e8331175a 0x25d65ca8b350ed2) (w 0x2eca3abcb710ead 0x1f743e387ad0fc2 0x18142d487990f3a 0x7cc2db86ad0cda)) (q (w 0x2a4c25b84828f33 0x1e6413e497788c2 0x81410b81f305ea 0x12c417e86ff173e) (w 0x9f60f985a6842f 0x2d2237fc2f51181 0xeaa10bc4b1042e 0xb7c248850d0b1e))) (q (q (w 0x230c5c880ed130a 0x199431e863f05ea 0x1a023ccc66911e2 0x12dc2504b358bd6) (w 0x2e4c3f087c70eca 0x25d4431853d021a 0x243c23082f51186 0x223c102863f0cb6)) (q (w 0x1e6448188f11256 0xbd446147998d5a 0x1ab43cc866492eb 0x19941e889748f33) (w 0x85c4128799125a 0xbf410284b10d5a 0xf461d685b4842f 0x2d4a258c6591691)))))))) (q (q (q (q (q (q (q (w 0x219a4bac3990bd6 0x1d725a9c9150a7a 0x279a57ac5eb15ea 0x1e4a4f3c75b0e2a) (w 0xac09e4b718f6a 0xe644674b8d8282 0x2ec62708494975b 0x19645d9c5cd0ccd)) (q (w 0x23445c88a04976b 0x2e5442a87df1726 0x1622502c8cd10e6 0xb740e580ed175a) (w 0x2eb6340831905b6 0x28143e8878f0f9e 0x281633685eb0c9a 0x72c5dcc0e505c5))) (q (q (w 0x29ec27f8589106e 0x138418c8985119e 0x1e3c3e7867f0d02 0x16d23e7c8d50c9a) (w 0x50c4b1804d009e 0x114c30187f7126e 0x1f443d786230c3a 0x191c32482bd0f9e)) (q (w 0x17ac43988cd140a 0x502502c66d11aa 0x188c22987f7126e 0xaf43e787d10f5e) (w 0x17ac43988cd0c92 0x36449b47cf91aa 0x2eb25ddc141027a 0x1ed43e887d50f1e)))) (q (q (q (w 0x114c31187b30f5e 0x28143e78bbb0fee 0x237432685eb0cda 0xbd445a866512f2) (w 0x21cc5da88d50b8e 0x19642aa84b1119a 0x2dfc39f478f842e 0x114c1ef86230e7f)) (q (w 0x9e41be47b380c2 0xcec55389810f9f 0xdfc1548980940b 0x2441464b7f86f6) (w 0x2a9c50289810546 0xb72146cb7f0676 0x2fc34b8a058c86 0x2eb623e848309c2))) (q (q (w 0x72c3218b210b11 0x1992590c2e305ba 0x1c5c1684bbd8cb2 0x1d7453b87810c66) (w 0x3443da847d0f26 0x7341cc89e709fe 0x1e3c25888168e2f 0x3e210bc2fd042e)) (q (w 0x1aac34b850f0a2e 0x24fa07cc007001e 0xb4171475d945a 0x2fc55447938056) (w 0x29de0268aca93cf 0x1692565c6051205 0x2c5c3b04bbf8c0a 0xe642518587162f))))) (q (q (q (q (w 0xb8a5e0c5750766 0x9ec4ed4bc3817e 0x14f43ae8b9293b7 0xaec4ed475d821a) (w 0x276e1bf82dd05c6 0x1d0e3c0874307b9 0x85a5e2c0ed0921 0x25bc3114bc786d2)) (q (w 0xb6a5e5c67f1793 0x7944c04bcd8c8e 0x2f4622983de979f 0x2f125e9c64705bd) (w 0x10242b84bd588d6 0x1aee35d800497af 0x5cc0ba8079167d 0x13fc57140798336))) (q (q (w 0x2f6625b875c967f 0x114c5edc66d1795 0x2f7e12d859897bb 0x1d063a089dd08f9) (w 0xc644eec34f06f5 0x258c49b814297c3 0x24dc14c87fe92c7 0x18cc1784be391ca)) (q (w 0x1f1c390879d0b4a 0x1a7c3f387e10e6a 0x2e625f2c66d0c0a 0x2f943cc4b998c0a) (w 0x3f41a786650cb2 0xa3c10a820d06fa 0x1e745cd4be5978e 0x181434f87e10f8e)))) (q (q (q (w 0x2f8c32c87990cda 0x50406c89cb0cca 0x83410a8be5027a 0x2f1c147837d069e) (w 0x24b40868b9c8f33 0x245432c886716a6 0x24c44e586651302 0xcfc19d834f0f32)) (q (w 0x854147837f06fa 0x258a3cccbc7041a 0x1e624b1c11b022a 0xd5c4b447998d5a) (w 0x2f1e27f8682973b 0x61a5f1c1e905bd 0x1bac241847d02d2 0x1d943ee87c70eaa))) (q (q (w 0x12dc1cc84a10ec2 0xf72375c65308c2 0x114c30286210e7e 0x2f962ba85a48ec3) (w 0x2e8212ec25d05bd 0x1e3c46888d7041a 0x2400381229743 0x1f9453484a697cf)) (q (w 0x98428985fe97d3 0x18e434a86971662 0x2fae332863f05b6 0x19a43cc82f91741) (w 0x199432c863f1396 0x2eec14c87f69743 0x2eee3cc88cd0f1e 0x2b241ed4ba19742)))))) (q (q (q (q (q (w 0x2e8617c8ba09593 0xc9c27f864f1739 0x2ed41d988d6973b 0x2e4416f825d03da) (w 0x3b45ec88ce97db 0xbc431a84a717da 0x1cd43e387210eca 0x14f45c987e70fc2)) (q (w 0x3f45ca885506be 0x1c86466896311a2 0x25ac4678bd910a9 0x24dc0a180e901da) (w 0x258c4688721057a 0x237410682990fee 0x814466878f1776 0x1c865d087990d4e))) (q (q (w 0xdbc399c7350e65 0x12dc59c47658fce 0x258e1ab836e8f33 0x188a390c2f90e41) (w 0x15d42d34b9588a6 0x28b42504ba18766 0x2fb614c87e89777 0x2fbe30283b316d9)) (q (w 0x205a5f8c2991011 0x26041be4bf3957a 0x19645cc882497eb 0x20ac5fa880d1692) (w 0x20a4147833f0676 0xdfc35689cb103e 0x2fcc17e86ad051e 0x81410b8215041a)))) (q (q (q (w 0x193c4ba42178e42 0x25d65a386a28e43 0x2e661d986050b52 0x24fa57acaf50905) (w 0x1f1c3ce4bf3896e 0x1fa622987e88f3b 0x1e6210bc2f9042d 0x20c443f879988c2)) (q (w 0x2fc07688831136 0x272c18c833f067a 0x71c35682db05be 0x2fde10b88730386) (w 0x85c5fb82fd1021 0x143c247421785f2 0x2fe6293856c97ef 0x2fee1a18335048d))) (q (q (w 0x2ff632b80d11679 0x12425afc46116bd 0x30060a18bff805e 0x2d12601c63d01d6) (w 0x127a602c29908a6 0xd1c1b74c078766 0x1d9458c43478bd6 0x2ce23b2c3570cda)) (q (w 0x19b43904c0981a2 0x1bbe39a86ee9817 0x4f40a080db126d 0x230c0868bee926f) (w 0x19945fa865910a6 0x303635688c70686 0x230c27f83b31611 0x23045438bb5106a))))) (q (q (q (q (w 0x2f64336872110a6 0x12dc1bf8319118e 0x118425b8c0d1192 0x1ab4147837f041e) (w 0x1e3c10a820d116a 0x24da584c21705f2 0x1ed45cb885312d6 0x18141d985a90f3e)) (q (w 0x199432c8c031186 0xa643fa8b091176 0x1e3c10682151172 0x85c17c88b50d5a) (w 0x85610b82f916aa 0x1a4a3c7c4e117f1 0x1e7e2878b2f0b16 0x205210ac2f50429))) (q (q (w 0xbd410b821505fa 0x85417a886e842b 0x19b458c4215842e 0x24b41938844842f) (w 0xf8452487368f6b 0x9742c885fe8e6f 0x257c324840f05be 0x3b42878985092a)) (q (w 0x16442f0895e8b23 0x219a2c8c0ed0a1e 0x178434a4937821a 0xdec16e89db0c86) (w 0x434431496b867e 0x29261cc892693b7 0x7b2091c2bd0245 0x251212fc03304be)))) (q (q (q (w 0x70c12f4945806a 0xafe0e382be84bf 0xf1a33cc5e70cf1 0xe442bd43c7871a) (w 0xf161c683c48af7 0xea223bc38f08ed 0xe2c1d543a98716 0x80e0e282028757)) (q (w 0x17fa30ac5e30c29 0x178430045ff8bc2 0x7b60e181ec8c03 0x7ba0f5c1c303d5) (w 0xc4c56341ef8386 0x2c2632d8666958f 0x251a58cc5e316e5 0x17642fc494781ca))) (q (q (w 0x2d5631f82dc8bf3 0xe820fcc1bd03f1 0xe141de43a18706 0x75e0dd81d6877b) (w 0x2b4a2bbc5dd0aed 0x16ec5d04ad3896a 0x40e0818b2296e7 0x2cf2591c6a7165d)) (q (w 0xd245994b2f8c9e 0x28f62f08a3c9667 0x2e0259ec24316dd 0x16e44da4b6f8b72) (w 0x2e062e28c0a936b 0x1b0a3cfc6a70f3d 0x14ec21246c38c9a 0x2ad62608ab4884b))))))) (q (q (q (q (q (q (w 0x2a8a57ec4f915f9 0xa643d94aa38c9e 0x1c862e287208f67 0x2e621a3c64d068d) (w 0x16fc5f74b978b7e 0x2dde2ed8b769733 0x1d8238bc6510e2d 0x17045c247618b7e)) (q (w 0x1635c8004970b 0x10a014c6bf0051 0x1b4c05640438d96 0x8ce3808232815b) (w 0xf82185c7290615 0x1d1c1f046b98e8a 0x1b2e3a583e08d7f 0xf82369c74d07c1))) (q (q (w 0x1d4421543e18e9e 0x10ae3a9842a8e03 0x133a394c76d099d 0x1dbc26747458ee2) (w 0x1d1e3c38576899f 0x15da3a5c78b0aed 0x1e242bb474d8f0a 0x1d3e3de86368aef)) (q (w 0x18da3a8c7bf0c6d 0x1f0431b47538f86 0x1c063ee87008c6f 0xc2a014c7d10051) (w 0x1f44394430b8fa2 0x1d3e3e8874e8e53 0x1bb23a8c7c70ea1 0x1e0402146ed8f02)))) (q (q (q (w 0x10ae3c0842a8087 0x1ba23a2c7810e89 0x1cd405646e98e6a 0x8ce3e48232815b) (w 0x1afa35cc7c90d71 0x1f2c3a646bf8f96 0x1b5e3e286d68e6b 0x1be2379c7c50de5)) (q (w 0x1f1439146f98f8a 0x1d1e3e287468e47 0x1b32365c7ab0d95 0x1dd437046cd8eea) (w 0x163ba80048dc3 0x1bd2369c7750da5 0x1cb437146f58e5a 0x1bee39686fa8dc7))) (q (q (w 0x1bc2367c72d0d9d 0x1cb438646f18e5a 0x1c9e39687268e1b 0x62396c8f70031) (w 0xe3c00c43eb87d6 0xe2e1c58018871f 0x623a6c8770031 0xe0400c476d91ea)) (q (w 0xe361c680188703 0x621c8c3910031 0xfc400c43e587ca 0x1dbe451801887e3) (w 0x623b8c8ed0031 0x233400c477591c2 0x1e1647d80188f03 0x623c3c8e50031))))) (q (q (q (q (w 0x206c00c478991e2 0x1eae47480188f17 0x623dec8b90031 0x20ec00c47bf8ff6) (w 0x5e00b83f48033 0xfd23e0c87b07e9 0x4c1fa400d801a 0xfd644b87c08027)) (q (w 0x15ea396c8970e59 0x71c563457b8392 0x1d360dc874c8f83 0xe023b6c8950ed9) (w 0x7241c8438190f2 0x1d2e0e0874a8723 0x1cd22bbc1c10aed 0x7043a347358382))) (q (q (w 0x1dbe435876e8e8f 0x1dd23b8c88b0ee1 0x21cc3c0477590fe 0x1e1644d87848f03) (w 0x1e223c3c8830f0d 0x20443c54789911e 0x1eae44387aa8f17 0x1efa3dec86f0f79)) (q (w 0x20c400c47bf8fe2 0x1ade25a86b68033 0x1eca3e1c1a714ad 0x174c35e47b38b96) (w 0x1c5e19587168d7b 0x16623e2c5bb1781 0x7342c447c78bd2 0x97401681ec8f93)))) (q (q (q (w 0x193459a47cb85be 0x17fc13286968fa3 0x125420786410fbb 0x1fc6287895f091e) (w 0x61c3e8816b0cfd 0x1f9c3ef86ef12a2 0x19b429e835f1726 0xaf416f416b8bd6)) (q (w 0x3ac3b747fb83c2 0x17ac5ca481b81b6 0xecc461483b8536 0x11a41da86b490ef) (w 0x230a43dc4a1094a 0xc9c41a48a38c0a 0x1f7434948b98646 0x2336237838a8fbb))) (q (q (w 0x1f72470c495130a 0x5aa472c48d081e 0x13842b0416b8c9a 0x23b62638a7e91d3) (w 0x23c613d8287013d 0xaec47ac03705b5 0x9ec12388f7967a 0x25ac1bf837b1666)) (q (w 0xb8c12f818291f7 0x25445ad858494af 0x28da53fc64d1282 0x11fa51bc46508c6) (w 0x113c1ef4ac78192 0x13cc0648486966b 0x28e651c83de96b7 0x11f405f86311555)))))) (q (q (q (q (q (w 0x17fa555c65308fe 0x2504555426184c2 0x104c1304ba19332 0x1a5434b82db04c3) (w 0x275a209c6390c7e 0x275e34d869704b6 0xb7247dc33f11f5 0x91a47bc2bb11ee)) (q (w 0x27da5e0c2a90546 0x112c1f049f78a56 0x190c34c4445888a 0x2fe60f98be497df) (w 0xaf4239811d0179 0x2f02605c0dd02a6 0x1e9c2fc48f791ee 0x14cc1f047a78da6))) (q (q (w 0x11142b2856309de 0x27dc4c6855e981b 0x120a607c4e30a56 0x138c23e4c11817e) (w 0x138c295855e9827 0x25943628480982b 0x157c3bc87771332 0x303660a8c0c982f)) (q (w 0x1a8a60ac03b0755 0xe0260cc35f0a6a 0x123a60dc0e101ea 0x307e28d8c1d81e6) (w 0x123a39fc73f07bd 0x15d45d14c2181ea 0x4c00b87809747 0x17a430d4c23801a)))) (q (q (q (w 0x7042c28888984b 0x17ac2c14c278376 0xe2447588f91853 0x19b43e84c2b8706) (w 0xcbe395832e985b 0x1cae2f584f114fd 0x124c20880350755 0x19fa53fc0f30306)) (q (w 0xc2434f4c2f8bbe 0x1a0a618c6d30e0a 0x30d61908c338ce2 0x29be32685eb14dd) (w 0x30de13782710d3d 0x30e61c3838308f9 0x9be13782710d45 0x28fa61dc5dd0b09))) (q (q (w 0x30f60e285e3050a 0x30ba61fc70d07c1 0xc746194c2f8bb2 0xcfc19e884a9867) (w 0x310e2ba85829883 0x1dcc06180c10a05 0x3063a486cb0d6a 0x140e2ef85db0d39)) (q (w 0x1a4a3b9c6750d41 0x176461d4c458bd2 0x17dc12686809877 0x31262358c1c988f) (w 0xe2a625caa50d01 0x4c3b84c4d8076 0x1e12627c00d002e 0x226c5b04c5181ea))))) (q (q (q (q (w 0x3cc2494b61867e 0x70c6264c5388d6 0x315629384aa989b 0x12b2611c8db1845) (w 0xeb462a4c578c92 0x17642ee858298ab 0x316e33a869e98b3 0x3176248840d0a45)) (q (w 0x5c00680130f0d 0x28cc1ef4c5f9226 0x2852630c5631467 0x28d42b24c638632) (w 0x31961ce83da946b 0x1de2633ca110b05 0xd743824c699742 0x31b6301869c98d7))) (q (q (w 0x123c248840d0755 0x31c600480e118df 0x2a02639c53510cd 0x341d54c758cda) (w 0x123c248840d18ef 0x31ee54b87a298f3 0x31f6299852b0da5 0x1d52609c4631825)) (q (w 0x250462c4c7f8f76 0x2ca41448aa69903 0xb6a146cb7f051a 0x12ba641c1c70386) (w 0x98434a4c858786 0x28cc2ae42618c86 0x13c42f58a5a9467 0xcf41714a5b8ca6)))) (q (q (q (w 0x32263368a40990f 0x320a645c9410b05 0x19fa646c831067a 0xa141004c8f8cde) (w 0x11fa648c5b30b5e 0x3842484c939336 0x325e4cd8480992b 0x23d416e4c998abe)) (q (w 0x326e239838e91eb 0x157c64ec98d0d39 0x97c32482e0993f 0xb8627886c284bf) (w 0x20ca1dec7390779 0x160a39cc8a51892 0x312632683970bea 0x11f2650cc3911bd))) (q (q (w 0x168a651c79513d2 0xf5220fc41f0836 0xe0c1ea4ca5875a 0x2e443b74ca7870a) (w 0x32ae08981171953 0x148629283e70a41 0x6a4292c4f912ad 0x12843168b3a995b)) (q (w 0x32c607282dc995f 0xc8c193889d1066 0x25c2659c63f0632 0x17ac65ac6050cda) (w 0x32e63a787de996f 0x2c46302866d1621 0x1f4265dc6a70cc9 0x5aa65ec7df12a2))))))))) (q (q (q (q (q (q (q (q (w 0x5ec043416b821a 0x28c12c8031082a 0x19b44fe40a18142 0x2ccc157417b8bd6) (w 0x96619f837f04f6 0x12524b5c6ab12d5 0x3c03a49fd8a1e 0x115c0504cbf81f6)) (q (w 0x9640098067011e 0x364074837b0ede 0x21ac458896b067e 0x23e28985070d56) (w 0x1d5417489f316d5 0x22b44b083b31706 0x272c32c85b7114e 0x195c0688cbb0cd2))) (q (q (w 0x145c419808f113a 0x25ca047c6ab09c2 0x25743f2837d069e 0x18143b38a691782) (w 0xecc53e845d066a 0x149c2178697096e 0x16dc4538409115a 0x19642b8856d0c72)) (q (w 0x32ec33489cb12fe 0xda42aa886b1162 0x1f72047c08f0d56 0x18e420480a18b16) (w 0x32ec334897f1646 0x23c452850f0ae2 0x23e2aa83690d56 0x18143b389890c35)))) (q (q (q (w 0x10fc29385e914fa 0x16dc2b8856d0d26 0x25fe3f286a292d7 0x128c4288a690a7a) (w 0xb6409e80fd1956 0x2fac30286910b32 0x18ec33488b10baa 0xecc45284b708c2)) (q (w 0x272c4538659115a 0x18fc5c885130752 0x25ac35385911976 0x22941aa84b70766) (w 0x164431c88a7115a 0x32ec33489cb0cb2 0x227c179889d0d4e 0x1f2c0a1408f811e))) (q (q (w 0x12aa2c8c89d137a 0x46c0a0804b14da 0x25944d28961114e 0x13fc50a87cd0fa6) (w 0x193c419876f064e 0x26f407280d901d2 0x25ae336889d017e 0x18a447084e112d1)) (q (w 0x28ac4b684a7114a 0x2e4c45687e10766 0x1f2c453853d176a 0x44c05b811510a2) (w 0x11c07e886b0ede 0x17ac2cc88aa94db 0x2f243404b6b8bd2 0x193c229829b16d6))))) (q (q (q (q (w 0x2f1433388a50b6e 0x191c32487f30632 0x1e4c016802f0c7e 0x50c3368b9100da) (w 0x29425e4c89d12d6 0x2f243b78a6d016e 0x4f40a1804706aa 0x121205bc89d12d6)) (q (w 0x1f4c4d2879114b2 0x1cfc41d496b8d12 0xbcc05b473f88a6 0x1a1a05bc08f1166) (w 0x18ac164893f0f1e 0x2dc43eb85830b12 0x1d543ad89e91292 0x193423084b70906))) (q (q (w 0x18c45d7478f8732 0x18b43434a518c56 0x2dc44f487d5090a 0x17525d7c5830f2a) (w 0x2e7c05b889f0962 0x2e225e4c0b7113e 0x14f43f08a2b0f3a 0x22b41d986051726)) (q (w 0x46c42888a7176a 0x50440d80fd022e 0x23c45988a50286 0x29a43f2869e9713) (w 0x12dc5b684a305ca 0xecc302866d08c2 0x272c45680fd114e 0x22cc3568bb50282)))) (q (q (q (w 0x2e2405b889f011e 0x16dc5cf4b899792 0x2dc44f8b891793 0x80602682009713) (w 0x160421f89fb0d0d 0x2b143eb82d107be 0x1d6c4f486c70f76 0xe64241875f0eaa)) (q (w 0xa8c5b245818c9e 0xecc3b088330fe6 0x22ac5da88ad1672 0xc6414782b30b02) (w 0x21ac458837b06fa 0x1ab423084b70cda 0xd0459c88328547 0x160623084b70632))) (q (q (w 0x22b2343c3b30ec1 0xa3c3f98687177a 0x26042c0837f16fe 0x14443588b10546) (w 0x582151c6ad096e 0x63c1bd8543061e 0x18fc0228769032e 0xa3406c866500ea)) (q (w 0x1ab4151889d01ca 0x22c409e8b8d017e 0x227c04788b310d6 0x1992151cb89016e) (w 0x2cda2c0ccab0c7e 0xecc2518767158a 0xb2c1668b8093f7 0x2ed445585eb0f1e)))))) (q (q (q (q (q (w 0x160444e89fb115a 0x12dc04788b300a2 0x1b43f980fd08c2 0xa8c02381130ede) (w 0x2dc44f86ad1712 0xa8c5ec88508547 0xf1a151c08f1166 0x2d5c00645818096)) (q (w 0x2d3c44f478f878e 0xa8e15188a7016e 0xa8a4fdc06d08b9 0xa8e05b889f1792) (w 0x26f42c886fd1789 0x21422c8c8a5113a 0x20cc089832b15c6 0x11c27085110ede))) (q (q (w 0x1bf6328813d091e 0x15b4217840508b9 0x206c24580670ae2 0x229c601863d0dfa) (w 0xb42245c6651396 0x2dac3ec81cb0d8e 0x19b42298cb50d06 0x19c19587f30ca2)) (q (w 0x144405f881b1066 0x122c246849109c2 0x196445685910566 0x16dc31d863d0c7e) (w 0x22943568b9f0cca 0x2dc44f8b890546 0x642047c08f1166 0x5cc2b081450a4e)))) (q (q (q (w 0x19c3f981ad08a2 0x214408b8141008a 0x1ba44b2877f129e 0x1a0c3ec87cd0fae) (w 0x194419584f90cda 0x18c417485a6816f 0x25244f9849f094a 0xf7422887f28547)) (q (w 0x25ca245c05100ce 0xd7c4ae87e50c0a 0x1294428876714d2 0x122c0a080fd022e) (w 0x12ec1d982a30e76 0x229c5778659115a 0x22cc35489cb0cca 0x22a4179889f016e))) (q (q (w 0x20cc40d80bf011e 0x22ca245c5b701ce 0x227c33486a9016e 0x2fc04788a905e6) (w 0x122c07388331036 0x7dc01487188917 0x5f4178807703ea 0x1f9c3ef8833152e)) (q (w 0xca419582c90596 0x25a449d8319063e 0x1aa41af88b30ca2 0x44c05a889f10a2) (w 0x138417982b3014e 0x123c456876f0726 0x300c2488aef114e 0x199c584863d0cb2))))) (q (q (q (q (w 0x22bc45088690cd2 0x3f4028808f1152 0x122c0a1813d008e 0x2dac25d8a408053) (w 0x229c57786510cda 0x191423584e11166 0x124424a86a908a2 0xb401786650fe6)) (q (w 0x1de0a18c0300da 0x164625d844f1465 0x1244247839309c2 0x45423788a715de) (w 0xbcc44f80770ede 0x14402380290b6e 0x22a42458143027a 0x262c2504029811e))) (q (q (w 0x25745d140778abe 0x1bf61d9899e8917 0x17fa40dc9a11831 0x17a42c14969881e) (w 0x14d43368afc9317 0x19b452187de937b 0x13e41958a439276 0x2cde036814295fb)) (q (w 0x1dba5abc6a90cc9 0x113c2b14b8981ae 0x258a660c4c11957 0x26b425049638536) (w 0x12024d6c94912ca 0x1f343aa86830596 0x195c278866d135a 0x1a52165c4b508c2)))) (q (q (q (w 0x2a1c1a2837b06c2 0xba41738b9686c3 0x20cc06884f316be 0x18e432c88ad06c2) (w 0xb2c45986a916ae 0x195c43588b115de 0x22a425a82f3113e 0x229c01488a5011e)) (q (w 0x22b42f48ba49987 0x196434a85b7051e 0xd143348a0f0c72 0x22ca5d2c6a916ae) (w 0x29c44198ba5129e 0x29a44cc89890fca 0x14c425087630ece 0x12d46618851021a))) (q (q (w 0x23c45488a708c2 0xbcc44f8029114a 0x12bc0258b88974b 0x4640a08b8d027a) (w 0x22ac5118ab89713 0x1a7430288ad176a 0x12bc25683ad0a4e 0x2dc5c6876f08e6)) (q (w 0x28c44a788510232 0x1a0c3e687d312ca 0x13c432b80d10656 0x2d5c459866d114a) (w 0x149c2ae40b78cb6 0x266402587790956 0x11cc05f8481071e 0x5045c6813d08be))))))) (q (q (q (q (q (q (w 0x299442881191712 0x13c44358a23089e 0x22cc05b8833114a 0x227c5d2865b16ae) (w 0xa4452865705e6 0x251a014c08f1152 0x11c3c9876f057a 0x394504833d027a)) (q (w 0x2ae6072813c816f 0x1dba5c4c029113a 0xaf40a180470f26 0x394459834b05ba) (w 0x11545574ba5913a 0x16dc27885eb0536 0x1b415e876e9987 0x3940a180470f96))) (q (q (w 0x14d46598c74998b 0x194c0d38cc30cce 0x18fc6544c7589e2 0x21443338113022e) (w 0x227c0da8c751986 0x2aa43954c75816e 0x188c1a387af0632 0xd4c2f5829b08aa)) (q (w 0x46433388510b6e 0x31d425a88a70cb6 0x3944528ba509e2 0x227405b889f036a) (w 0x1cae27888b2868f 0x2e2466283470fe5 0x227404788a91156 0x12d403b43478052)))) (q (q (q (w 0x196c4538aef08c2 0x19bc30386d29553 0x30cc34186210e0a 0x17cc2f889511312) (w 0x159455787790efa 0x16dc511844f0536 0x13c43278aa90cce 0xd2c19b88b304d6)) (q (w 0x228443488b10632 0x6d4452886b115e 0x14c41d98aea955f 0x288c42888a7089e) (w 0xaf43b781170236 0x2abc17182dd03d2 0x3f405b889f036a 0x22a40728bb5115a))) (q (q (w 0xd1c014889d011e 0xd1e014889d1572 0x14c41a5872b00ed 0x229c16e81a708c2) (w 0x44c08a82bd10a2 0x11c036876f1446 0x1fcc09e814301fa 0x39405b889f068e)) (q (w 0xa444e808f1152 0xa5438c40b7914a 0xbc41b781f503ee 0x2f8c17182b10632) (w 0x46c3b7801b03d2 0x229c0a48147022a 0x22844348bf3030e 0x14d41a980fd115e))))) (q (q (q (q (w 0x1ccc54b86ef1292 0x113c2b287830eee 0x6bc45284f31446 0xf1a1a3cbb5115a) (w 0x12bc38cc4ad0866 0x1bf2395c65b08e6 0x14d439588a708c2 0x19c0368a230ede)) (q (w 0x22942798347027e 0xd1e5da88ad035e 0x44c08b806d0edd 0x214437ec13d0286) (w 0x5021a3c3470f07 0x2ae60338aaf822e 0x12d4298810d00ed 0x18943e14b8988c2))) (q (q (w 0x168a5d2c4f30902 0x28dc619c6070762 0x22844348ba50c62 0xe6c1ca844f115e) (w 0x26644f984f308fe 0x113c2b287790eee 0x196c33385b71446 0x2ae44288b89114e)) (q (w 0x3a406c876f007a 0x2ed44568347017e 0xd1e0d788a509e6 0x1f0a5c4c5351981) (w 0x266423e862d089e 0x288c1cc8b890ef2 0x1a8a3e1c8a50ca6 0xd5c29a8b898c0a)))) (q (q (q (w 0x31d63bb8965174b 0x22ac0d784f30f85 0x2dc41987f3068e 0x23c4548029113a) (w 0x3643b74347914a 0x1bf655c86fd01d2 0x22743f9834710a2 0x181464f43478052)) (q (w 0x189445384b515de 0x194c4558bb5115a 0x188455685649953 0xa6c22a86051967) (w 0x199c2db8cc19446 0x2ed44568ca90cb6 0x229427986531156 0x20cc04788a9035e))) (q (q (w 0x121a654c347016e 0x2ed44558a230732 0x33044564cc3914a 0x199c2db84551986) (w 0x6bc45284f30cb6 0x1de45724cc1817e 0x118425a84811332 0x13cc05f8cc1114e)) (q (w 0x4fa572c1af114a 0x19243e54cc181fa 0x12bc1d68ab49987 0x331645587cb0c92) (w 0x2ed4663c6051159 0x46409f8cc51993 0x128c0288cc0998b 0x2ed445683b3146a)))))) (q (q (q (q (q (w 0x16dc2b287771292 0x33041cc88aa9983 0x3314453846108fa 0x16dc31087791332) (w 0xa6c2b2877d1312 0x19646634cc188aa 0xa6c2db86211982 0x11542b2877d1312)) (q (w 0x2bbc1738b889983 0x196c32c8aa9115a 0x1ddc4b28cc10cce 0x2b9422a8a230aca) (w 0x22a40d788a509e6 0x227405b8833011e 0xb9e65483470052 0x1f0e5da87c31155))) (q (q (w 0x288c0d78c750ac9 0x214422a87c3115a 0x2294279834705ce 0x20cc04788a9035e) (w 0x1bf43f942e7816e 0xd1e0cf81ad10a2 0x19c37ec11b0281 0x2aa606c813c8f87)) (q (w 0xc6419f8a151165 0x273e06c89ce95cb 0x31d6255804b0281 0x1c0c63e860d193d) (w 0x1a0c33f832d0be2 0x30343bc8951186a 0x2284434866d09e6 0x288c1a3864f115e)))) (q (q (q (w 0x2cc42094347914a 0x1aa4511cb57067e 0x1c9c39183471166 0xb9c44f83050e4a) (w 0x22a409280b71066 0x2de014889d011e 0xec0f6858f0cd1 0xb7416f825d0d1e)) (q (w 0x18f431f8bc5130a 0xa444e80b701da 0x199a182c66505cf 0x146460a83478b1e) (w 0xb8c3248bc5130a 0x227405b80ed05ba 0x7b2391c2e70052 0x192416f803b068e))) (q (q (w 0x1a3c1a48985092a 0x3b417383050e46 0xb9e014889d016e 0xc1601d858f03d9) (w 0x14c409e811710a1 0xecc1ea873b0546 0x3b404788a90976 0x227405b8bc50726)) (q (w 0x12c09f42a38052 0x229c1a3c11b095e 0xaf4227876f0546 0x163c5da82df115a) (w 0x3b404788a9074e 0x22745e286670b6e 0x50a047c0b70052 0x1c8e1d582a3805e))))) (q (q (q (q (w 0x1a22392c11b027d 0x23c39146899422 0x23e5e28985081a 0x2e440a180470edd) (w 0x3b4324846f027a 0x4f402381428e4f 0x3b4393808e981b 0x23e014889d016e)) (q (w 0x11c1af878300e9 0xc6409e814314da 0x2f1416f803b05ba 0x23c31e863f01da) (w 0x22cc014889d016e 0xeb42d7402985ce 0x2de08c813c811f 0xb7c173c25d03d9))) (q (q (w 0x183433a89c88e4f 0x127c35186a10846 0x24ca3c1c94912ca 0x4345f94a6d96f6) (w 0x96612c837a96f7 0x161a583c0bf160d 0x16c2166c483059a 0x25fa654c5af0b5a)) (q (w 0x25fe499860514d2 0x194c4cc89410599 0x33063298a8a859b 0x3316071806d0271) (w 0x331e2e685790b25 0x13e439c4ccb8bd2 0x11ac257473989c2 0x3d4070876e999b)))) (q (q (q (w 0x204c1b48abc999f 0xe645634cd18052 0xccc5e08a86958f 0x295652a855e99a7) (w 0x19642e685791951 0x22ac30288ad19ab 0x327c2f58cd78c06 0x2a724abc66d12ae)) (q (w 0x335c64f4cd983ce 0x255e33689570c9a 0x335e32c85cd0cc5 0x229c4568109195d) (w 0xa4409865b0cb2 0x22cc5ab89651292 0x227c2af877712ae 0x100c3a4495799a2))) (q (q (w 0x18a431884cb0b06 0x336e250887b075e 0x22cc66ec6a91395 0xb2444e4cdf89ea) (w 0x17ac3e887390b12 0x1aa4459866d0c9a 0x334444f84791396 0x1ce6305869c8593)) (q (w 0x194c241862d146e 0x229c66f82c9114a 0x259451883d519b6 0x26644a089511292) (w 0x4b4098805500b6 0x31843bc87770ef6 0x2284434844f0ac6 0x227c0148813115e)))))))) (q (q (q (q (q (q (q (w 0x2272164c95719a2 0x16dc1644cdb85ee 0x3fc08386ba99bf 0x33863a483e110f6) (w 0x182c1d784250e01 0x26b2212c9651292 0x109467086730996 0x113c2b187771292)) (q (w 0x228443489cb114e 0xff40148813115e 0x132e66f839d12ae 0x1ddc4a4842519c1) (w 0x113c2358563114e 0x1aa4459848d09ca 0xe641ce88a50996 0x21a466f839307fa))) (q (q (w 0xa440988af1142 0x255c2708cd1113e 0x109427a8ce08997 0x171416484e5073a) (w 0x19a435488b3089e 0x22bc45088691292 0x334444f80291026 0x168a164c4cb12ae)) (q (w 0x255e2528701932a 0xb2616487771955 0x132c1648b09114d 0x259459d88ac8593) (w 0x158c58487770b9a 0x1aa4459866d089e 0x332434e44cb9396 0x113c2b1877712ca)))) (q (q (q (w 0x26b635488b30cda 0x1814655c5cd1159 0x1ddc4b2869d0cd2 0x22ac4d6844f0ac6) (w 0x337e668889f0592 0x25244998cab0cd1 0x337c2b1862d0eee 0x132c45389ad089e)) (q (w 0x334444f82c91156 0x15d43268c288593 0xa426388128997 0x26fe4df861a935b) (w 0xa72655c6051676 0x934305860d187e 0x26243e8861b0c46 0x19b43ef87e312a2))) (q (q (w 0xcf4168889c987f 0x16141bb86c70c66 0x93412589810fb2 0xa3c14e8249188e) (w 0x22c45b889890c46 0x337e326889f10d6 0x260444e88f706ed 0x21ac45882490652)) (q (w 0xc2449d48f78632 0x1f543e888f71392 0x183435f870b19be 0x1fcc44f88690c16) (w 0x22bc4558c3f0cda 0x13d461f869d1142 0x113c2e28a4109ca 0x22844558a9d0c9a))))) (q (q (q (q (w 0x214409781b1115e 0xb240d488330342 0x19b40148813135a 0x334444f86a91166) (w 0x23de2db86668e17 0x229c61fc46b0919 0xf741ef83b30726 0x1dfc2ae84e111ee)) (q (w 0x2cec3f087e51462 0x337c5d988ac99bf 0x204c4d682c90266 0x1aa4459866d0052) (w 0x113c668889f0e16 0x337e227855c9767 0x332433684f1193a 0x32745d988a4993b))) (q (q (w 0x227c35488b30e16 0x2dfa385c9ad19a2 0x24fc4524bb399a6 0xcf416e8a2b01e6) (w 0xbdc59d889d0fc2 0x196c32c88a7115a 0x19b4095870b0c7e 0x20cc5d986a91166)) (q (w 0x21440d887f30352 0x204c4d682c90342 0x227c458886b0052 0x974182412b99a2) (w 0xb261cc89e284bb 0x1c2e0148abd1025 0x196c05780b30959 0x274118807c8167)))) (q (q (q (w 0x1b4436f813502a2 0x28dc35c86cb020a 0x12042b2840108ca 0x1dfc0ba817308fe) (w 0x1f5c36e86e9134a 0x193c34187d90fa6 0x22cc0d484f30cda 0x3bc18c833f1066)) (q (w 0x2cc3b7801b11ea 0x149c45788a110d2 0x2bbc29a85330a56 0x130c05f870b0256) (w 0xa44098ccf114a 0x2765e0837680fb 0x193c22a8b6b14e9 0x199435488b30cda))) (q (q (w 0x260404e87f30167 0x196c385886b1162 0x130c095853510a2 0x1c2a082c0291026) (w 0x204c261865b0166 0x137c00640b38052 0x63404984090a42 0x27c05286a904d2)) (q (w 0x1fcc14682a9013a 0x6a427981050166 0x3bc01c80311066 0xb5416b876f0f26) (w 0x191c32482bb057a 0x333c452807d0c86 0xa4409886b1162 0x14d442885270aaa)))))) (q (q (q (q (q (w 0x1f6385812b15de 0x654374814502e5 0x20cc04887d90192 0xcf4553837115ca) (w 0x24e43588b10632 0x2761718bcf0139 0x274c452864f0125 0x13e40ca816109aa)) (q (w 0xdc441980910352 0x1dbc04e833d154e 0xa440982bb057a 0x22cc03e8aef0a4e) (w 0x22c4435828d0d52 0x1c2c095853510a2 0xb4019809e8127 0x2440cb811d0ede))) (q (q (w 0xb7c553837106ea 0x22c4146809305ba 0x2bbc385852710d6 0x1f4095853510a2) (w 0xa447688128127 0x27241ac869e813b 0x22ac2f985f11992 0x25444b287d10d0a)) (q (w 0x13e404e87790eee 0xcf4553883304d6 0x228443488b10632 0x14cc295886b115e) (w 0x2ce336870b0256 0x229204ec9550139 0x27427084f113a6 0x7a44558a9d0c9a)))) (q (q (q (w 0xb7417182bd0ede 0x1aa4459866d0166 0x1f40958aef0e16 0x204c04987f30362) (w 0x310412c407d8052 0x24e27884f31166 0x2bbc32d807d0cc9 0x2dfc049407d8256)) (q (w 0x13cc4598c410d52 0x24e43588b109e2 0x1c2c0958cdd15dd 0x4ac4e58aee8167) (w 0x1a7c1ae8c30820b 0x25444b28cc90d06 0x1ddc54e85f30be2 0x11542b2809d0ef2))) (q (q (w 0x22bc45088690362 0x204c26185330a56 0x14d442880930052 0x22cc327866d0256) (w 0x1a7a09ac70b0166 0x1ddc54e89651992 0x204c2618565013a 0x193c33680930052)) (q (w 0x65c1a780b31166 0x22c577811f0e16 0x14d442881350fe6 0x276095852700fa) (w 0x117c16d8cd91545 0x27c02584b30c92 0x6a409788330102 0xa440984c30cb6))))) (q (q (q (q (w 0x2cc459866d0126 0x2604082837306e2 0x22c577811f032e 0x149c03e81350fe6) (w 0x14d442888b10e16 0x272045c86b0256 0x2292045c08b089e 0x214408f808b15fe)) (q (w 0x1f457785350cb6 0x204c66d812b0a4e 0x17c343407d8052 0x24e02f8bd08117) (w 0x2764a489f31649 0x18a42b684e115c9 0x1f3425284a30a4e 0x12fc1d98605013a))) (q (q (w 0x22b401488130212 0x199433485b70cb2 0x22a435689cb114e 0xb9434f40b380fa) (w 0x25743f285a9020b 0x1814059876714d2 0x19a41d9866d0b6e 0x1964456833f1166)) (q (w 0x1ab44e588a70cca 0x22a2059c07d1152 0xdec095c07d0d5a 0x1d74459412f8166) (w 0xdfc12a81ed1662 0xb6c097876910a2 0x229c31f84b911ea 0x229409589cb0cca)))) (q (q (q (w 0xa4409886b1162 0x2d74081412b8166 0x214407c853d1166 0xb743b488ad199e) (w 0x199431c863f0cb2 0xa4409886b1162 0xd3c095807d1152 0x272c45380b306f6)) (q (w 0x3e639d83dc8167 0x1f445486ad0165 0x2ce5a3869e80fb 0x128a081c7db0905) (w 0x252456283db025a 0x118424187550eb6 0x204c03e8cda8257 0x1314563407d8052))) (q (q (w 0x4be2308b98825b 0x2af209aca590905 0xa6014881300fa 0x1f6260839908fd) (w 0x5462ba85b90b09 0x128a0c6c46700ed 0x19b43a741958212 0x966356856c83db)) (q (w 0xaa62468039091d 0x1f9c377835f030d 0x2e4216ac94f0a6a 0x253c3ef874f0562) (w 0x19b41c088570c9e 0x237c05a811911f2 0x239c4c284ad16ae 0x85445b88cb1032))))))) (q (q (q (q (q (w 0xe1c17a82f905fa 0x135426c84db0712 0x1c451242d78cb6 0x67c090883906e3) (w 0x2062090c381030a 0x55c08c88390352 0x48605a812110ae 0x1ba43dd8ac302e5)) (q (w 0x22dc3af875503be 0x32417b84c30902 0x55c08c88391032 0x13c409082d510ae) (w 0x22840a28389070e 0x193c33680fd05ae 0x2d41c082a911be 0x135432d84d9095a))) (q (q (w 0x964473440189b6 0x13645ab88f90802 0x1592200c65b09aa 0x174447744df8352) (w 0x1bb43f28667174a 0x46442b8535030e 0x51425680fd0242 0x228432d84d909b6)) (q (w 0x1004465835505ae 0x148617d88188243 0x48620088cb0242 0x1e3a200c2fb1195) (w 0x2d41c086670ba2 0x23cc09088e7095a 0x136426d83e707da 0x48616b88a10cb6)))) (q (q (q (w 0x30e216bc5d1078d 0x22da342c4f10c9e 0x2d5c200468785ee 0x1d8c4cc868511f2) (w 0xe141c384bf032a 0xaf4626440191c6 0xeaa35cc2e305ba 0x215a365c0090ff6)) (q (w 0x1a1a368c83902ae 0x1aa434b86dd867e 0x135426e82fb1196 0xacc32881ec8dbf) (w 0xe1c0ca87630712 0x6a4368470b870a 0x1ae424947698342 0x1fce079833d0f1f))) (q (q (w 0x8b409885b707b5 0x313427c802f02e6 0x1b2c41c829f0702 0x232c45087f3154e) (w 0x1e3c18c82fb05fa 0x22dc3b48c1b0926 0x237c36f88f90e16 0xe0c47988790802)) (q (w 0x135426d83e7028a 0x1d9c562876b0dd2 0xe141c384bf032a 0x306c247413191c6) (w 0x2e4c59686d082e7 0x1d8c4cc8cbb11f2 0x12fc0ca8a690fca 0x5cc46f8385070e))))) (q (q (q (q (w 0x1a1c47384d509b6 0x11fa098c8e30262 0xe020b9c0c909e6 0xaa424784018162) (w 0x2a82343c4d509b6 0x2b141c183850b6e 0xe1452586848d97 0xe1435b46d1870e)) (q (w 0x232a36fc68711be 0x239c12c86e985e6 0x20e426a84d90dbe 0x238c07480e3116e) (w 0x1b7e09081311032 0x1c2e2b589fb0285 0x215c0d3810d030d 0x11f4279883902ae))) (q (q (w 0x26643f289b30c4a 0x1dac3b18a690dde 0x232c514852f06aa 0x12d436888f90d52) (w 0x1b7c332870b11ce 0x5141c18387070a 0x135426c83e707da 0x206434388df11c6)) (q (w 0x3352098c1210262 0x2bcc41c46df8c06 0x4c4465838102b2 0x12d436888f90d52) (w 0x13741c383850cca 0x237c47184d509b2 0x215a368c1210d0e 0x56c47c8839173a)))) (q (w 0x19941c086a702b2 0x237c47184dd0262 0x239c12c88cb0d0e 0x136426a81210da2) (w 0x263 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,1376296),(33,129659876868988179732037639),(59,240188780772721991280060792854),(60,25942836127355921462632720756362311845709443399697),(62,12544240887017348177940),(63,8117414155483744444549),(69,3800425643783353475089),(71,9076870068535266394183),(73,12101532535097787621393),(78,1022571721747150195846537592854),(80,633901773896644844117984641221),(86,130869245464505973024653331),(89,197370525368382),(91,118208171548820),(96,1382790497486574173689316830798016512346079236),(124,15200585539481797967880),(129,19275996696640531701773557191911440404),(130,210014909087783),(144,986406526297096259),(145,7896021713497137275014),(149,2353017032151343276110183269605396),(150,12544240884268098887705),(151,3800425643785836609558),(152,1108005915259355203),(154,59157542118928731860879054290394054676),(168,13134604257418516668452),(181,4612140929820655869981),(185,102762273731957280519462937),(189,4612181471567781806128),(198,240188780772735502629034262550),(202,12617969311018801217561),(235,10773132750418941878276),(245,810742502202318980),(246,15385147571205439111218),(247,1026919682631049348),(252,10847144907794660253702),(256,95668787273879),(257,126455515504774),(266,1843241),(267,1720443782971269151),(281,14352044302795457003554),(300,123709958095041),(302,70427197824966591354544276),(303,68916557090809215412502669),(304,77380587534779787907588261),(311,210013029539887),(318,13208337187768711561257),(326,77379886400857008009109649),(337,108312164204677),(340,120960574963845),(351,102266662445202),(356,2353017036080758031746395856470036),(357,4612122919274128515125),(358,8458022326779910829354518493823029),(362,4612122885185509474326),(363,1049451976231035014),(368,4612140935321972547620),(371,68915450241121649538793604),(386,1049447026616762533),(389,126035017979635242799349786),(407,117268165960611931365933084),(411,8633927506343123763357),(419,9076766473643973836935),(432,633901773896631311324977291421),(434,8191219155523679207566),(440,92919269892229),(448,80273342496835),(453,887298196832829572),(454,896305396087570564),(455,950348591616016516),(456,124804368744580),(464,11953940565911115702276),(468,116561924366468),(469,125358017388676),(478,15053002578593220976646),(482,117661570228358),(483,126457663250566),(488,9076870067985174544455),(491,240188176162157156133788327944),(496,15053020595190753755202),(498,923326993851793540),(501,932334193106534532),(504,986377388634980484),(506,119860593524899),(512,698139864852365379),(521,9445872512250003554485),(527,13208337187768711651407),(530,15237433991633413210191),(532,846776247359185044),(533,129661352860747545828704270),(546,15053020599039849799746),(570,1860043827621699654),(571,981902380739747986),(575,12544200349672429617172),(579,2352999702199755993894608833871892),(581,1914087023150145606),(597,122060220711062),(600,15503990977),(613,13134644787616139747396),(615,126941712488478997090025498),(623,106389051208817216625811481),(641,25636462686),(656,10201096257),(658,2535603292888878138225495933976605),(679,67707742001203571594543246),(691,71335072983970160892616853),(699,1819510331262394434),(701,128658297356515),(704,126457663250569),(712,31435650401719606542106632),(726,15503777959),(764,13429788191944442740780),(767,130307430383788),(768,138554371571884),(778,16040706222),(795,15643388477438490722354),(828,138555311210682),(834,12544348973408136634435),(835,986405426785468483),(836,13171538282360964087868),(856,14351864145614343290884),(857,56497301374353818056886856690868830228),(858,14647012050793696116740),(859,3579060210201176481821),(860,887312492832915590),(861,15089733908562725355524),(862,76170960743396705706516616),(863,14499618272979467206722),(864,15385471817183799189524),(865,4612140932573193478180),(866,210013029818430),(867,3547445),(868,13023838213587149144134),(869,1914157941247377475),(870,3318025),(871,3350793),(873,14942340130748496445506),(875,3252501),(877,3350807),(878,1139516821280940057),(879,15504023663),(880,3318043),(881,3350811),(884,12885450805),(885,2048756128993477166661839752503318),(886,3514655),(887,3547423),(888,3350817),(889,3252517),(890,3350821),(892,3252519),(893,3350823),(894,118207768756359),(895,125356405981225),(896,12654961887705280823366),(897,14610298719827390726178),(898,14905446625006743552034),(899,15089914065743839068194),(902,3350833),(904,3416373),(905,3449141),(907,309515538445300146136183808029),(908,74357424376962982599639174),(911,2109625641027444646751467171266582),(912,4612235513112969052196),(913,1026932878448205972),(914,968358042457407623),(915,8412530547011919970436),(916,126035018123768025208995866),(917,1035946121862733958),(918,129202415255684),(921,3547457),(922,1769970735361318978),(923,11990861078954968186946),(924,210014908956751),(927,309516445619293706127619006472),(928,99438428722307900170190916),(929,15827774837987922722824),(930,129661795582611912733114394),(931,1787985133870800962),(932,14610298737421724516418),(933,1837524729771876418),(934,80273342496803),(935,15385134060406556999730),(936,15532708012996233412658),(937,15790962430028167135282),(939,2941269),(940,70428378560720089900269721),(942,562998337772101663),(944,3800425634437504573448),(946,37782141889192951520952351),(950,80273342496875),(951,756685010740740136),(952,1026900988382969956),(953,210013029646395),(954,954843394345042004),(959,3514721),(960,864771401797632064),(961,4605248178840402741876468527505210446503575586),(962,1134987379439861884),(963,963850593599782998),(964,1035908187637710950),(965,684627416702812184),(968,3449189),(969,103366240837765),(972,4612077878328240087060),(974,3449191),(975,9335178529312350150869),(979,2515288693821595319438654726225964),(981,1008886589873487968),(985,486437142831374353),(986,9298194926832661831741),(989,15237560107816880586802),(990,810728206269186100),(991,657604719426961424),(992,12081062043),(993,118207768830087),(994,2353014560200310521600772239818774),(995,1031448572636463213),(996,881448370804924729786653646889),(997,8412530547011919970441),(999,1153027620231045287),(1000,1711436586065633340),(1005,103065206253218178899132484),(1006,9445872513899271258316),(1012,83572548050968),(1016,9445872501804441968788),(1021,1031423831812767891),(1037,33249039131141549834108959),(1053,13577366645385034473489),(1068,711649014467035166),(1083,1035926876180766772),(1085,8052963392049588138165301995028484),(1105,126455917699124),(1116,810733703222796349),(1126,7859263343234412232836),(1136,544757999263912821904232202372),(1138,633901773896644841369205645522),(1140,12987503176741796053024),(1142,1585320401322639385),(1144,860283745827127432),(1146,103366241173637),(1147,2015337),(1149,633901773306308479369782558882),(1177,12618036870511575359570),(1178,103366958043227526810714191),(1179,1134993975838171159),(1180,846776247090651269),(1181,210015110283326),(1182,210015110283295),(1183,12617996333166656921622),(1184,3416421),(1185,3023205),(1186,108313439240333),(1187,869294245831483545),(1188,3383639),(1189,2810185),(1190,255044061096568087941434490888),(1191,210015110307871),(1192,3416445),(1193,3121505),(1195,2231322579063310946033274303594518),(1196,1071984270166614182),(1197,210014909030462),(1198,3481959),(1199,9445872506202152935572),(1200,12544308438262644121620),(1201,11806208974137388687377),(1202,3383679),(1203,3137917),(1204,130307430326444),(1205,20771540461079818391499963723638341652),(1206,1540278907021344799),(1207,3121521),(1208,309521886338983395354844299344),(1209,945894392933638166542572634174),(1210,197369719930942),(1211,841868142127126952721036771348),(1212,141304223498304),(1213,141295566454848),(1214,1153060609405583580),(1215,3800466180030908219454),(1216,8633945526239057166495),(1217,13208364209916567396422),(1218,990909030104211609),(1219,2810197),(1220,3481969),(1221,107603142224867673034735684),(1222,3137889),(1223,14130642861308324216864),(1224,103669669072943054303297556),(1225,1900775),(1226,2941271),(1227,107598678058756989319151652),(1228,3416405),(1229,2892117),(1230,1049444273005002792),(1231,240188780772721991280061104160),(1232,14130642861308592652320),(1233,210015110414430),(1234,3449173),(1235,210014103650387),(1236,9445872513898734166197),(1237,12581116358017210253344),(1239,210015110414398),(1240,6863004042621361627236),(1241,210014908956737),(1242,563006585048629286),(1243,689132662241525788),(1244,70729281728435107755532450),(1245,9335178522163913654413),(1246,4612122915973311488029),(1247,1724939137671037008),(1248,1153060608666992819),(1249,959366236701114504),(1250,9297848145814540156980),(1251,210014573412414),(1252,2150158270771006118241827568320546),(1253,2097367),(1254,1108003719121911891),(1255,103366240968851),(1256,117110606307475),(1257,120960709206164),(1258,9445872513899069612189),(1259,633901773306272447823716139170),(1260,37782510954696409239257119),(1261,1035914782559625239),(1262,140750441906239),(1263,2924885),(1264,107900909441594256414769172),(1265,19275915559573569796066474858350149652),(1266,1139510223473713300),(1267,103366240018453),(1268,3514709),(1269,9297843613625530097688),(1270,127554691555464),(1271,8744810635517593239714),(1272,1013428126947205270),(1273,3383655),(1274,108505372441484010185310244),(1275,210013231210558),(1276,210013029646387),(1278,1139534415078654100),(1279,8560329678483520290951),(1280,115465033769530252841173014),(1281,15237433991633413062678),(1282,138001327235220),(1283,8560158541147924643976),(1284,99516339658888),(1285,689133764974657566),(1286,7822108621017824526366),(1287,1153060605781213341),(1288,3121509),(1289,114852565098911131708653597),(1290,1711436585662906428),(1291,106389051217826614903808017),(1292,117659019165749),(1293,14020520860264573075516),(1294,1135023662652203097),(1295,954862083559333940),(1296,954846690396545048),(1297,140754468479157),(1298,86321931550853),(1299,105563317248024),(1300,12618009843965539008582),(1301,3449175),(1302,3137879),(1303,14130629347210840129606),(1304,3449161),(1305,257520848090887017343499141128),(1306,257520848017082022251433558024),(1307,2150145892881844370974053398265860),(1308,257520848017082022251299340296),(1309,76170960756909156876255428),(1310,9298226493818341236872),(1311,9335106447525834768546),(1312,2535603292888878138225496202870864),(1313,4612208487667383910460),(1314,13023964333070359429180),(1315,2535603292888472287334577115463712),(1316,1135032458745126981),(1318,2793801),(1319,9335097462319832735908),(1320,2535588435190223010516664742019092),(1321,881448370657337264748827680809),(1322,36875816589985437895344160),(1323,68916889132202542184505492),(1325,1032479775533247790653750550596),(1326,105563317149720),(1327,141304157438017),(1328,15827743316089871466576),(1329,14130642861308592717904),(1330,4612122918174683955231),(1331,56496977043998783962672026143597174866),(1332,3514711),(1333,103366241001619),(1334,7261949420530040988041536411844646),(1335,208915598712924),(1336,102762273731957281459183645),(1337,17181769959),(1339,11208433799),(1340,14020088513050675290204),(1341,1026926273861558336),(1342,12617996333166656921670),(1343,68916889244808477129744541),(1344,2535603292888472296343975930331168),(1345,14020088513050674954285),(1346,3514697),(1347,77379886400854259230040221),(1348,12986944728738331623441),(1349,102762974766782726271574098),(1350,810733700538114069),(1351,3121493),(1352,117658348167263),(1353,1026919676791791668),(1354,114852565098911131373248581),(1355,3547447),(1356,70730683680981960566825122),(1357,1026919679476473908),(1359,12101501009900530376712),(1360,12101532540046932492356),(1361,309521886043754414385807376404),(1362,107598936367221066481573956),(1363,8633945525140149616802),(1364,99516071198867),(1365,59157542297214160414181783057531052100),(1366,3023201),(1367,87421443178631),(1368,13023869738784070877252),(1369,257520848017082022251433852960),(1370,3726679202636424069152),(1371,12101519024300046811206),(1372,87421443252359),(1373,2924873),(1375,12886376473),(1376,139104731594945),(1378,3481929),(1380,2353017032151269475623089549246472),(1381,126458065182804),(1382,67707446875808692857569416),(1383,9335097462319832473764),(1384,864776896871931929),(1385,1540284404713824326),(1386,138549740404761),(1387,117659019165721),(1388,29319845722928921512034336),(1389,954849988931477588),(1390,117112081981461),(1391,15772155929),(1392,8560320698775009263749),(1393,4612208486567536721951),(1395,1108003719926767639),(1396,936845489248256009),(1397,240188780625143531241661005846),(1398,1031445275242299525),(1400,1711436585126035516),(1401,240186967199511615050737000477),(1402,20771540451175390903205337789456744468),(1403,7674534665130284777605),(1404,1139527817807241364),(1405,138551351017525),(1406,37783211944483107388170269),(1408,9076856552233389178964),(1409,1108009767241474203),(1410,14020088513050674896941),(1411,84122706026505),(1412,1900759),(1413,11806208975238779371537),(1414,103065538357668497993728060),(1415,117659019165761),(1416,4612172464368661545008),(1417,1044961022799618212),(1418,118211795779732),(1419,2924887),(1420,16040648878),(1421,37782178872765186920652825),(1422,4612235505416387600413),(1423,26599578134324323012624415),(1424,59155838735741777242160202555335680068),(1425,139103322153156),(1427,1657381844389855280),(1428,77379886400861957086527633),(1429,102763306875727298473205780),(1430,12544348967910376710169),(1431,102763306749625409193877524),(1432,1153060608197230773),(1433,1153060604975915181),(1434,12101532540046932475912),(1435,84122572824709),(1436,37782178872765186920652820),(1437,210014909030494),(1438,8412562077157986467972),(1439,37783211899442163177742365),(1440,3137893),(1441,1724939137402404912),(1442,4612181471567312191536),(1443,3137895),(1444,16510623937),(1445,127008962560166),(1446,12581147881015041622024),(1447,15101255873),(1448,13171538285660035973180),(1449,1135024764445753439),(1450,135802303979668),(1451,16980558017),(1452,881516070503235678486193799188),(1453,2352999700990719471290939779293209),(1455,287230502265566441726428758036),(1456,869298644079460476),(1457,2941257),(1458,8633945525139679756445),(1459,102762421305909871135719444),(1460,841868142569722708600786780180),(1462,2231322579062941979623303044972566),(1463,563006585048530982),(1464,3481957),(1465,1612345298226176038),(1466,13171443691373076185096),(1467,274853821881965740856030101538),(1468,14020088509750059696157),(1469,1540282755446382623),(1470,12654934857309208739848),(1472,563005484463259684),(1473,35062649212482430412439572),(1474,2535563674877837207445472756965410),(1475,13208620918393929523298),(1476,210013633888318),(1477,1607845547359404080),(1478,10268885125),(1479,105565196386345),(1480,99517748945029),(1481,210015110225951),(1482,1657384043479957521),(1483,463922444504645670),(1484,3800425643785635282966),(1485,13208364209916567281702),(1486,4612077878328575647773),(1487,15571099841),(1488,8458230324885248585012813404741700),(1489,1612345848116322374),(1490,1720431689014452255),(1491,45641229798998696954339348),(1492,13208422760010325221446),(1493,68010305438936717872816274),(1494,56497382744171945496208457852261122116),(1495,170160459457165872263389095287473587060756),(1496,117111142907997),(1497,77379886400846562447302801),(1498,1892581),(1499,15643262361255023362118),(1500,846776246755106969),(1501,14130629347210840129558),(1502,2097383),(1503,1612345848116297766),(1504,8633945523490613641361),(1505,103366241058837),(1506,959382182505652377),(1507,114852565098911130903347229),(1508,15101075561),(1509,309521886338974385955760898096),(1510,124807187701924),(1512,12101532535097787555848),(1513,124806717800596),(1514,968391031027835033),(1515,1153051811836035277),(1516,68725315903519),(1517,37783211994028202860871728),(1518,37783211994028202860609553),(1519,8449626707038779580580),(1520,140750440882237),(1521,1031423832416747653),(1522,13208364209916567396390),(1523,117658348609669),(1524,14130629346660748673046),(1525,9445872505102976647349),(1526,684626311486185496),(1527,1139540462862303411),(1528,1134986279256465449),(1529,1540282755446382614),(1530,77379886400854259901153439),(1531,1139534415078768788),(1532,13208364209916567396393),(1533,9335106449725394895010),(1534,102763306749625409194074141),(1535,959382179284066437),(1536,959382179619700869),(1537,135803981471877),(1538,4612181471567311872017),(1539,12618036868861905264722),(1540,37782178872765186920849437),(1541,968373436358566035),(1542,10268868743),(1543,3579078226249960112160),(1544,102764192319443386287931460),(1545,102762974748767778006278212),(1546,125358017388709),(1547,2352999702804366491168060356165652),(1548,210014103674911),(1549,959366236432547907),(1550,990909030104211613),(1551,1139527817807437981),(1552,990909030104211589),(1553,981897982156210240),(1554,1657454962383061072),(1555,13135108664975164244003),(1556,107599010154195162095173700),(1557,13135216812939409162307),(1558,208915598712892),(1559,1711436585663029340),(1561,1612345848116297807),(1562,14020088509750529450013),(1563,210014908588079),(1564,12544308438262711230531),(1565,13134604256868827963428),(1566,1139542110049312935),(1567,120960709206212),(1568,869298644079050780),(1569,107598678076773038438522948),(1570,1153060609606778989),(1571,114852565098911131976998957),(1572,13134644787616005505101),(1573,7708197100478817945883887129886780),(1574,108312969494662),(1575,8634103167071704154212),(1576,76170185763930494244798588),(1577,8117535783463230546077),(1578,118207567093831),(1579,1108007568553697430),(1580,13134604256868827963460),(1581,210014103388219),(1582,623989487800172860193413234836),(1583,981902380337037398),(1584,257520848090868998546137546760),(1585,1711471770639171676),(1586,99135754586078869486370821),(1587,115154464449364470646194244),(1588,7160156110251541677880189322436676),(1589,14905446627756327927842),(1590,210022760923230),(1591,1026937827122905220),(1592,1026937827123175571),(1593,1134993975838253151),(1594,999917325045121159),(1595,8634103167071704154309),(1596,70730573144655249125523604),(1597,2941239),(1598,14942340134597927993410),(1599,12581228961202705154098),(1600,15385107033861393260612),(1601,12617949347),(1602,9076838533990616055943),(1603,869294244891959444),(1604,309520072655047513739186864208),(1605,126034796825896133218549828),(1606,106115020120092),(1607,14020088509751603462235),(1608,74357498236005667501834374),(1609,13023815695588877959188),(1610,959382182505652371),(1611,106691983639995675218427924),(1612,2352999702804366491168061698342932),(1613,968389929234120836),(1615,36876296218843253006073888),(1616,12544740797021346791491),(1617,107900909459610304393134148),(1618,12101960385859823468612),(1619,1477237858288402499),(1620,1108016365787996386),(1621,4501491999926404235344),(1622,2535603292888878138225495933952025),(1623,115465033810065948089704470),(1624,846776247694631065),(1625,272378244293176370685601513504),(1626,37783211994028203599167568),(1627,37783211976013255199653968),(1628,14130755463394307489842),(1629,16980558049),(1630,1724947384947744828),(1631,524940984517692547101650657412),(1632,12544240884268300673106),(1633,8412665656650008526985),(1634,707149264204210309),(1635,129757876101316),(1637,127008962543725),(1638,1108003720128938134),(1642,15973802213),(1643,17181761765),(1646,16980304065),(1647,1585320401457348696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693879,get4 s2693879 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693879 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fa20acc2f3116d 0xe1408682170a7a 0x25944ad415b870e 0x13fc1938a150f9a) (w 0x56c42b81571072 0x56e1aa864f0cda 0xe1c1c284b90329 0x1c2e353856c8da3)) (q (w 0xe14569876991ce 0x13cc0d7855e8f1f 0x1da42afc4b50a5e 0x20e43c789490eee) (w 0x1e3e26a84d902ae 0x1bbc0c381a70ed1 0x43429e84a70ed6 0x56c47c878f10ae))) (q (q (w 0x13640a28387070a 0x237a0adc35509aa 0x30e23b4c15b0d0e 0x26a23c7c64f09fe) (w 0x1adc41c47f38d52 0x1a5c3f98345116e 0x266434288f90d52 0x239c25a8a290ec6)) (q (w 0x232c34388df04b2 0x4c432c88ef0ed2 0xe1c1c2812111c6 0x48626a84d909ba) (w 0x2a22098c0eb0801 0x78417144dd834a 0x5c00683808d0f 0xc3c19e81608d6f)))) (q (q (q (w 0x20ce2288a388ed3 0x9f2428c65d095d 0xe0213ec389070a 0xb7417182bd03be) (w 0x22b628d8698914b 0x22be05880f10701 0xc3c17988f5116d 0x23d24aac8cb02c2)) (q (w 0x255446581590696 0xe241c18a5292ab 0xe1c33587ba935b 0x1bb40c349fb8712) (w 0x4844aa8380830f 0x255635389d48ddb 0xd2c29087930285 0xc4c0b088cb01de))) (q (q (w 0xe0409086ed0f82 0x148631c8b568627 0xdec188816306c2 0xd1435488f310f2) (w 0xdea1b0c3130242 0xd840b0830f0622 0xc4e09083130d52 0xd862568433095d)) (q (w 0xc44219c6a906f5 0xdfc13d89ee8ddb 0x2756479887906f6 0x27be1c383850945) (w 0x2752525c65b0959 0x1bb635486950dda 0x2e405882dd02b1 0x56637688cb0173))))) (q (q (q (q (w 0x232a376c51913a5 0x2e60ac80b90a42 0x4f20acc0730271 0x5ca058c0b50162) (w 0x14864cc81738986 0x206417d86dd1195 0x2c618980b90162 0x274a05cc40d0921)) (q (w 0x123a189c46b18ba 0x317424740b98172 0x22943b480bb0dbb 0x232c45088b71836) (w 0x229617d82fd05ee 0x1fe425d81ad1065 0x16dc0a1805100da 0xf5a419c3830cce))) (q (q (w 0x14403687f90976 0xe3a1ebc383070a 0x238c31e80bb1066 0x206409883130dba) (w 0x21e441c84f9114a 0x1fe2098c8e711f2 0x50c03683d7036a 0x11ac4718381115e)) (q (w 0xf5e36586368627 0x19b425d82b30ca2 0xe1c3338947116e 0x238c324863d0712) (w 0xa8c24a47f988d6 0x232c18984e11067 0x22bc05888f90ff2 0xe044578c010702)))) (q (q (q (w 0x19440f687628627 0x12f445b81950566 0x11ac0bc88e311ea 0xe1424884950c92) (w 0x199a0f6c389070e 0x238c0ca87670d96 0xe1c1c2863d08d6 0xb8c45b47f9898e)) (q (w 0x1fe4247817905ee 0x22bc47c81ed189a 0x4c418988190702 0x5e647381210162) (w 0x40608081a105a9 0x514080813d1031 0x5e40a98857016a 0x23e40908131115e))) (q (q (w 0x9f2080c8e70162 0x23d420041218b86 0x1a0c45b831905ba 0x1eec3eb82b10566) (w 0x1304342875513d2 0x193c2788389070e 0x40446f88e70cda 0xb52080c0b111f2)) (q (w 0xbd445b4131834a 0x7b633689b282f3 0x199c32c85bf11dd 0x2d1c2d142d58b6e) (w 0xe14302895b0627 0x85445044018712 0x1a1633385d10b87 0x10043fcc8ef0cb2)))))) (q (q (q (q (q (w 0x40416a866d06aa 0x30aa16ac0b111f2 0x2ed4452c8eb0c9a 0x23e4336840111de) (w 0x23d61a7837c915f 0x1f8c310869f051e 0x168c4f9895d0f5a 0x199432c88ef0c0a)) (q (w 0xe241c2856f087e 0x19b45cf85b70d5a 0xc4c59d49d591f2 0x19b41c483850c0a) (w 0x196452cc8ef14a7 0x2e7c2db86ad0cca 0xb5446589d50a4e 0x2c608080b111f2))) (q (q (w 0x12fc302870113dd 0x196447188ef0212 0xe241c286651396 0xb562db86688203) (w 0x2756254804f0959 0x1e3253ac6cb0eb5 0x23bc3268c2b08ea 0x22842e985d111d6)) (q (w 0x23e42db838505fa 0x130453a8c3888eb 0x31d253ac64f09e2 0x149c5294a898236) (w 0x151c49e8856953b 0x29d43c688e712ca 0x237c32785b71856 0x29d647c8a890a4e)))) (q (q (q (w 0x29d42e68a9d11dd 0x29d647c85b71512 0x12bc29383c314b1 0x46c53a846b13aa) (w 0x2c447c84751032 0x2c0a23ac5b70cb6 0x12340b083a30af6 0x4c376851901ce)) (q (w 0x46c25783c30782 0x11ac4ea84d9001e 0x19ac1eb46ed8cb6 0xacc32a864b098e) (w 0x151c45b87c111ce 0x2c0c0b08163183e 0xe241c388eb0af6 0x196c4ea84d9001e))) (q (q (w 0x11d4376881908d6 0x22821ebc8f30162 0x20641eb85d305fa 0x23cc05884750dda) (w 0x22b44b4848c87af 0x8e418783150a36 0x12bc0c5816302ba 0x13641eb83c30b9a)) (q (w 0x2c4007846b13aa 0x20620c5c4750cb6 0x5e218ac11b05fa 0x3c0b1830f167a) (w 0x174445080b1000e 0xd2c52b41638b9a 0x13cc4d68839116e 0x33044a080bf09c2))))) (q (q (q (q (w 0x2adc3ad873d0906 0x239c260844f0d96 0xe1c1c281630a8e 0x228423a85b70706) (w 0x173447586530ba2 0x12aa0b1c18b11be 0xf0c0b188a1062a 0x27520b1c5d10162)) (q (w 0x2c40b184db09b2 0x130455041638cb6 0x12aa0bcc383070a 0x4c18ac11f0782) (w 0x3c28b851302ba 0x275423888f30ada 0x5e60bc88e70d4e 0x2e221e0c5b70cb6))) (q (q (w 0xf5e5ab88cb06aa 0x1f8c1e085270cb6 0x9f43d0895d150a 0xf5a13ec5b71142) (w 0x149c245865b0fc6 0x174c47585b7070a 0x1e8454281788783 0x174c47583c11746)) (q (w 0x237c0b188ef04fa 0xe142db84750316 0x1ba20b1c65b0162 0x11ac4ea41798d52) (w 0x1ab4374418b8cb6 0xf062e0840084fb 0x2c221ebc3550801 0xea42cb416382c6)))) (q (q (q (w 0x250c30d4475949e 0x1b2c5db448b8b06 0x15ee1c383850976 0x1b2e32c852f0cce) (w 0x1964365868511cd 0x120a342c16311c6 0xe0c1c38657019a 0x19b42df83d68d97)) (q (w 0x1a9c35688f91196 0x199431c879e87af 0x56c46546e98cd2 0xc3c1a5833f02c2) (w 0x56e1eb88f317d6 0x1ba61eb86e911be 0x1fc407681011031 0x23ac2dd815b11be))) (q (q (w 0x239c1eb800f0dd2 0xeac20786928203 0x143c3328b230c72 0x1ba647783d702b7) (w 0x1c37485d30b85 0x136438546e991ce 0x1a5c187817702c2 0x3c37486610c72)) (q (w 0x239c28788ef07ae 0x18f42c58660861f 0x1fc426cc95f13fa 0x23bc1eb830f17ee) (w 0x1a5a187c8e70a1e 0x120c0bb875513f6 0xe0c1c380bf01f6 0x22dc46f86570566))))))) (q (q (q (q (q (q (w 0x29f4293870a82ef 0x50a2c5c4b7070a 0x48440c88a100d6 0x1d9c4cc895d0d96) (w 0x3c0bb858b0ec6 0x12dc47383d7000e 0x5de08088b711be 0x15245c180fd032d)) (q (w 0x4c04b831101a2 0x144c0ae81611072 0x5dc27084d50a2e 0x22dc18788df0cae) (w 0x23bc00788f30202 0x1ac0a0410191ce 0x206407e88a102ef 0x27cc36889ef0242))) (q (q (w 0x193c65087551292 0x65a187c479096e 0x16fc1ea458b822e 0x1d9c562856f087e) (w 0xe0c1c38385032a 0x162c40c84bf0a92 0x5842a480970622 0x1434288801302ba)) (q (w 0x138426a830f11be 0x239c1eb800f11e6 0x149c2df8a5282bb 0x40447c815d0ada) (w 0x238c47788e707ae 0x2c605881630d0a 0x12ec1c383851451 0xe0c1c28aa08203)))) (q (q (q (w 0x4043b38ac50b7e 0x23bc0b188e30976 0x232a058c0b10d0a 0x19b41aa88f90d52) (w 0x14bc3028b3b0d46 0x129c17485aa8203 0x4043f08a2b0f3a 0xe241c383850c0a)) (q (w 0x1ac11541018a5e 0x58e0738af882bb 0x26041bb42e988d6 0x162e159874e861f) (w 0x36415e84730179 0x4c35b40bd822a 0x2fc09d45ab91e6 0x1ade2bc85968d0b))) (q (q (w 0x1a4a365c0510285 0x1014204848d0c82 0x16dc3c88c2a8da3 0x2ed450a86670fa6) (w 0x232c47783270cb2 0x15bc47c86ad07ae 0x23e4327856b09c2 0x144c28a88df1072)) (q (w 0x1e3a374c56b0a1a 0x238c25b849f130e 0x237c47c88391396 0x143428985150ad2) (w 0x1ba42938387070a 0x264c1eb88ee8a2b 0x1f7c4a088af0b6e 0xd5429388f903da))))) (q (q (q (q (w 0x14542b886ad1196 0x14542b886a70dd2 0x1ba61928a828a2b 0x2e8a090c12111dd) (w 0x114c31046ed8b72 0x152442b470b8536 0x134425385ab021a 0x238c2b785710a4e)) (q (w 0x168c3d08a691396 0xe241c383850c0a 0x16ae33485b70a2a 0x16ae2d58bbd11dd) (w 0xb6c3c7c2650c01 0x199c31d863f0b2a 0x16e445088eb03c2 0x19b420083c10b6e))) (q (q (w 0x22dc1aa87f911f2 0x1a9c356827d1196 0x199a13ec5150b56 0x195461543c18ba2) (w 0x3b40ad88eb116e 0x19a40a18c030ba6 0x12fc02888df1032 0x2a1465383d9096e)) (q (w 0x168c3cd87a11282 0xe241c183850b7e 0x23bc302865b11c6 0x9f421f86650cb2) (w 0x9f645288f882b7 0x1fe20adc15b0b85 0x238a0adc15b07ae 0x113c65384bb1396)))) (q (q (q (w 0x2b142db815b11ce 0x238c25d8a2887af 0xe141eb87671396 0x19a40ad88e7070e) (w 0x239c297857a87af 0x404477440182b6 0x239c20086670cb2 0x2282080c3d702b6)) (q (w 0x9f42e985cd0242 0x1cf439d894113e6 0x196c33385b7194e 0x113c33d810111c6) (w 0x168a090c15b11ce 0x18142df8ca716c6 0xf02200c389070a 0x23bc08088e30cb6))) (q (q (w 0x56c473844f0802 0x145417c88a08a2b 0x48447c86a91196 0x263c351412187ae) (w 0x5e60bc83d68a2b 0x18dc4ae88f70b45 0xe1c1c2866d0c0a 0x404471865b0712)) (q (w 0x5e447c86510566 0x2ed42db8c2a8af7 0x19b43dd878d0cce 0x238c32d8389070e) (w 0x15ec47788f90202 0xacc0bc88f90ca2 0x17ac326868882f3 0xc6434788f904fa)))))) (q (q (q (q (q (w 0x10341d580070d72 0x26145e280ed09c2 0x171446f881908d6 0x239c47584c1098e) (w 0x40447183d702b6 0x9f60bc88b70242 0x2f41d383470701 0x20642358bc501da)) (q (w 0x2c426084c711be 0x238c32d815b11ce 0x5e445b81210202 0x322c3b140b184fa) (w 0x4861e384a88203 0x8a20adc0ed0285 0x3b44e9417983fe 0xd1e06c87fa84fb))) (q (q (w 0xf5e2c184e11889 0x12322bdc2c70e9d 0x3b416f45ab8a1e 0xbc01c813e8b87) (w 0x1a261f385508c6f 0x1e7e48a84b71211 0x4c00680170ee9 0x3a43ba47f1920e)) (q (w 0xf0c64d47f981b2 0x206632e84ab095a 0x20e606b80e30ee9 0x215e0f082bb05b5) (w 0xf6a450c29f1371 0x82e5b983b30416 0x22961ac835d1391 0x158a456c34b106d)))) (q (q (q (w 0x327a094c3dd0252 0x30ca457c4f10cda 0x69c3f648df8b7e 0x34c35d48eb836a) (w 0x5c3c548f7818e 0x257e414800d0026 0x1a62188c31102c1 0x159e32286410ace)) (q (w 0x4ea4b4c30d048d 0xc440c8413b822e 0x19b41958a128623 0x26e61798870935b) (w 0x12923e2c4610f89 0x27561d98b73132a 0x22324f7c4e116bd 0x27ee0de85d113aa))) (q (q (w 0x169a4fec44f1469 0x284e0e081bd0766 0x1744514c21510d1 0xe645e2887c946b) (w 0x284433f4a4f8726 0x284644485eb184e 0x7040dd8a4f0b0d 0x294e1cc8586949f)) (q (w 0x1d3252cc1c10376 0x2efa53ac0d901d2 0x269c2504a8393e6 0x7040de8bbe934f) (w 0x222254ec5b71513 0x189443485d3149e 0x21c41aa895b05f2 0x25043f18beb067e))))) (q (q (q (q (w 0x223454e879b12ba 0x19a431e86590b6e 0x293e44986a71976 0x502550c64905bd) (w 0x29d409e4abd81fa 0x2af607e8abd00d6 0x2b0e28985ff0d29 0x16dc563c6a70cd1)) (q (w 0x293c17e880e95cb 0x21f41c98b2295df 0x65431484610b0e 0x1e6c3d0894114d2) (w 0x22045b983b3097e 0x17444e58889111a 0x2b1c57788690ba6 0x293c40786a715ca))) (q (q (w 0x293e0e081bb037a 0x1964446852f13a9 0x14bc4fd49d5837a 0x19a24eac9d50cc6) (w 0x275444489fb8ba6 0x293c44284c70212 0x2a0e541878c95cb 0x2b94577c9cb1101)) (q (w 0x21f402889c295cb 0x1e845428ab707ba 0x2dcc1d9844f01fa 0x222444684bb13aa) (w 0x6f42db85d30ba2 0x272c4408a4f110a 0x270e3348ae5101e 0x21a24eaca9d1119)))) (q (q (q (w 0x2ccc4c04a9d85fa 0x224c0dc837f06f6 0xd7c42641b9867e 0x21a417c88710372) (w 0x2ef444648939386 0xbc438e895d1426 0x6e4426810d1126 0x6fc0de82f910e2)) (q (w 0x19a42db89c310d2 0xffc1ea41b995de 0x1afc22283ad0c36 0x44436c86db0956) (w 0x149c29785331102 0x1a8c4fb8ba501fa 0x2a143d687e305e2 0x1e844f9895d152e))) (q (q (w 0xbec30285a50f46 0x6f4354887106aa 0x7040018001037e 0x21a2000c89110ea) (w 0x21c432c82f90782 0x1fba001c1b90d52 0xc446411188aa 0x6e452788850002)) (q (w 0xe32c83c08003 0x264a35fc0e905c5 0x16fc44646d98b6e 0x436cc6d90db7) (w 0x1aa417c88708003 0x25d42d247ef8372 0x1ae400383aa90eb 0x3b42e9868f081a)))))))) (q (q (q (q (q (q (q (w 0x21f45ea8b0904fa 0x21a425d84c11102 0x293c44280010fde 0x131c40741b98372) (w 0x293c44280010372 0x6e620783a88003 0x19342f58a830b09 0x174c2e88889111a)) (q (w 0xbe443486670b6e 0x22640e081bb037a 0x22223f7c65b0002 0x13c40dd85d30d86) (w 0x224e4f985a49123 0x444c88911539 0x12c4e6874e9123 0x5042d28a750f36))) (q (q (w 0x223408c8605027a 0x299440785cd109a 0x13c426088911422 0x7040df81bd0c9e) (w 0x16dc00088990cda 0x224632d844f0cce 0x25d6444864d1421 0x20ba4e1c5d31539)) (q (w 0x138427c89d301e6 0x2cea4e6c0011132 0x1f8c0c58a4f8a4e 0xa8c15e895d0e9a) (w 0x3b45e287590b4a 0x270c446880f0c0a 0x11ac4e689750b9a 0x7040de889110fa)))) (q (q (q (w 0x16dc00088990cda 0x22123acc65b0cce 0x1fbc4388759169e 0x19644ea86688eb3) (w 0x22323f7c9f30cca 0x16140a885b714e6 0x19342f587ef0f1a 0x28a23f7c1c10376)) (q (w 0x2222448cb9f0ba6 0x444c88910fde 0x2af443447ef8d5a 0x6f41aa82f105f2) (w 0x22463f78871037e 0x21c444882fb101d 0x28d44ea48918fde 0x27364c9888c9387))) (q (q (w 0x19b41aa869f0c0a 0x2a5c4ae87e71386 0x1fbc43888910e3a 0x1d3a38ec0011132) (w 0x7040df864f08c2 0x1e845428a9e8fdf 0x224625d8a130766 0x21f40768cc31789)) (q (w 0x2a141ef83930732 0x19342f585850f2a 0x224444685cd1112 0x22640e081bb00a2) (w 0x220425d85b70002 0x203c22782050eb2 0x270e38e888505fa 0xf7c1cc815b10f9))))) (q (q (q (q (w 0x2a143d786230426 0x17ac2c287951282 0x16dc0e081bb0c9a 0x22643ac88810976) (w 0xbf4407844f0002 0x270e4e1871d110a 0x27cc10987ad164d 0x17344468a131122)) (q (w 0x220422789c31112 0x16dc38e88850eb2 0x19344fa8a129123 0x1744444888d0bd6) (w 0x16dc44888690ba6 0x444c81c10376 0x2cea448c7591102 0x22344e1c66d0a5e))) (q (q (w 0x18fc2e149d58cb2 0x1b7c44649f58cce 0x2732514c69d1676 0x22443f0879d1512) (w 0x19b4297869c939b 0x27344ea8666946b 0x226444887591102 0x638e88850002)) (q (w 0x1b6a38ec8910ccd 0x6000871d0cb2 0x20ba36dc0710285 0x19b43f7471d8352) (w 0x22242f58c268eb3 0x224619888568fdf 0x20ba4e6c9f31511 0x2fc07382d10656)))) (q (q (q (w 0x21b432881bb037e 0xbd44344a758002 0x254450d848e9507 0x4436865114ea) (w 0x1d3c22f887d0e22 0x704000886d0ca2 0x10d41e24a1b837e 0x1cc0884a9d8b62)) (q (w 0xbd4426886914ca 0x22143a684bb0226 0x11c2708511005e 0x124409e848f0286) (w 0x29d450d832b105e 0x1d3c22f887d0e22 0x704000886d0ca2 0x180c30d4111837e))) (q (q (w 0x16dc2e987ee8e23 0x1d36000886d0ca2 0x443686510fdd 0x21364ea88848fdf) (w 0x21b408882f7101d 0x2232088c66d0002 0x123a4eac6591512 0x25d43dd84e108be)) (q (w 0x1e343638a750cda 0x22342e687ef0f2e 0x6fc4ea86671426 0x443686510382) (w 0x1e5e43e81110f36 0x203c00082f710d9 0x2e7c42647978f2e 0x16dc33382f310e2)))))) (q (q (q (q (q (w 0x21b408887df0f2e 0x18644ba41118002 0x14bc51a8a290aba 0x13c43ef87790cda) (w 0x2e7c4428111096a 0x4179886c8c33 0x21c43ac86188f2f 0x44230cc1110f2e)) (q (w 0x174454141118eb2 0x4443cd8a13111a 0x18642db800110da 0x186618c82d08223) (w 0x99e20b82670bfd 0x22223acc52f0ab9 0x22342e6884d94b2 0x1eec3cd878d1512))) (q (q (w 0x7040df866b0e9e 0x16dc000886d0cae 0x1a5c1a2882e9427 0x330424184e101a2) (w 0x29641cc879513d2 0x20be000886d0cae 0x222450dc5d31505 0x21b450985b7105e)) (q (w 0x44444c84610002 0x1e5c438482f8cd2 0x1aa44dc4797905e 0x2264000886d0f2e) (w 0x145c34b47978222 0x1e5e25b8796905f 0x44444c86a90cd1 0x26e6000886d1372)))) (q (q (q (w 0x124434a80bf0c31 0x161c2c283930bd2 0x1e8c3cd86c71282 0x18e431e89d50caa) (w 0x1aa42e986651112 0xbcc17a887110d2 0x21b40e081bb037e 0x26e40dfc5b70002)) (q (w 0x1e5c43e81111132 0x10be21785708223 0x17fa30cc6730e9d 0x1384154425b84b6) (w 0x44458488808d8f 0x221438e88ec8f2f 0x12342d584e10a36 0x1d342c388990726))) (q (q (w 0x1e6c3d089410efe 0x223432a86050b4a 0x1e5c2e985d11112 0x6f417e88690db2) (w 0x443681c10376 0x6ee088888108d6 0x1fbc2e68bbf1119 0x1c3c38a89f316e2)) (q (w 0x6f62db81c1037a 0x123c2708a1b1421 0x194433681bd14ea 0x21b42db81bf1132) (w 0x444440846b0002 0x196c33381bb101e 0x21320ddc1111102 0x21f432b85b70ba6))))) (q (q (q (q (w 0x6f6000886d0376 0x25d20dfc52718ad 0x221433684f11436 0x21b435486ad1132) (w 0x6ec43e85b70002 0x1e344e6888c8377 0xbfc43481bd0ba2 0x443681bb10e2)) (q (w 0x44444089cb0b6e 0xec1d440018f2e 0x6ee20883aa8223 0x1f040ab86790c95) (w 0x2d1c59d41579606 0x7061c48576837b 0x1d2a208c3890e8d 0xe2439a45778712))) (q (q (w 0x1b662358a4a8713 0x32a238ac0ed0ff1 0x101c368471d8cb2 0x1b4632a87c8880f) (w 0x311a39ac5c51075 0x3c39547478c9a 0x1d2e32889ac8e57 0x1f12170c4c105c1)) (q (w 0x3b4470474d896e 0x1e9e2ec87a68f2f 0xa8a3e0c62714a1 0x14bc16542a38072) (w 0x4be25b812e8597 0x312a3e2c1a916b5 0x171439f47c98c9a 0x109629d84248e7f)))) (q (q (q (w 0x31c2095c4bf0255 0x194c3a647ef88de 0x1f1626187c48e9b 0x2bf23fcc52f12fd) (w 0x110c212480f8ca2 0x138c27783e0884b 0x21362bd84829077 0x99e34d82670305)) (q (w 0xc243818b770821 0x24ec34e825304ee 0x1ca43f28c2f0cfe 0x1d8c53489510e9e) (w 0xae408580ab127e 0x4230864f0162 0x9dc18487028157 0x19fc49d869d04a6))) (q (q (w 0x29a44a887e5185e 0xed408784a30ec6 0x2c436a86d70d62 0xc2463542b98002) (w 0x30bc33f893b04a6 0x1d8c53489510fca 0x94c38146d78002 0x1f7c3e685030cfe)) (q (w 0xc241ae874f0f76 0x1d12381c00105da 0xb141f080d502ce 0x1f944a8874f185e) (w 0x15dc38186a10fbe 0x1b5c24f83af0766 0x42435a80050d76 0x415c80b1021e))))))) (q (q (q (q (q (q (w 0x133c0b3814c800b 0x1a74184860b0da6 0x1f943708c2f1276 0x29a451586d712a2) (w 0x2ac002893f0ec6 0x1d74230864f0162 0xe541cd8399096e 0x1aec2bb87ba800b)) (q (w 0xed41d9810b05da 0x259424f84a11276 0x2ae00080b11292 0x1d5434180050901) (w 0xe641cd80ab0f9a 0x1623084b70c9e 0x1d4c38385eb0aed 0xbb4184835d04a6))) (q (q (w 0x140c33f86830766 0x1f5c24f84a11276 0x1d544f4894912ca 0x12dc327800508fa) (w 0x11f2002c00108c2 0x190c4f240ab969a 0x59e28b8836829b 0x2b145b8820b0b0d)) (q (w 0x33043aa875b13e6 0x194c2ba84b708c2 0xbb6207869a8573 0x18fc5e2825d0b85) (w 0x97607686650c7a 0x330424188f71075 0x128a267c0010cae 0xecc25f846901fe)))) (q (q (q (w 0x1a6e2e9822688d3 0x2cba36bc1091705 0x18bc31a8683151e 0x163c1d5462f8c9e) (w 0x1ac1c746e18076 0x70c324802d0f96 0x1d161d985a28e07 0x14bc25047538aea)) (q (w 0x21a64928c4e8f97 0x21b6007800701f5 0x160a438c3b30945 0x18c431483970bda) (w 0x13ec54a847c90fb 0x352440c9511332 0x35600086b10daa 0x2aa2358c0e9166d))) (q (q (w 0xb9c2e146d5822a 0x3b436d42e781da 0xe2c2918492910b 0x1c0c444c3e507e2) (w 0x2802381c1c301da 0x2236086853d06be 0x89244cc94912ca 0x192463748e183f6)) (q (w 0x25d6076868705ba 0x3b44bfc2210285 0x8ac0ae8702935b 0x78419e833f110a) (w 0x26e610e81428e07 0x26e40f087ef0e05 0x8640a1470381da 0x25d407689ad0e06))))) (q (q (q (q (w 0x23841234219910a 0x22241f9806b1142 0x71c32482bd0dba 0xcc419e821905be) (w 0x3b44ba833b067e 0x6b44164219910a 0x6943f547038fda 0x1efa381c703033e)) (q (w 0x201c009800d002e 0x10be217856c8fd7 0x424085810f01a9 0x1ce63168738910b) (w 0x186c310824f0f4d 0x22264c78b3a8f4f 0x25a2470c6af0cc9 0x5fc0c0828704c6))) (q (q (w 0x1fba0bfc1930322 0x12aa3fdc0e10ff6 0x1a8a4b4c0470096 0x17bc4e449759686) (w 0x42c3858507fe 0x19cc29b869c87ff 0x14dc29d89c8931f 0x115c00649ad8002)) (q (w 0x403c49cd88b2 0x27560008b8480f3 0x28da4f2c00116ed 0x435d4a018002) (w 0x1ad600086b48d77 0x1c1a382c0010e09 0x411947078002 0x21ee000887a8467)))) (q (q (q (w 0x3024e4c0011391 0x43c140c18002 0x229600088a48f07 0x2482000c00111ed) (w 0x201247bc5d10ba6 0x2022508c82500e6 0x16e443a4a1388a2 0x50243ac5750c0a)) (q (w 0x14ec3514a1b80e6 0x28de22789749453 0x1e6a525c44f0c41 0x15d43a98399059a) (w 0xb262ba82c8859b 0x5c00680130f55 0xb1406a4a51923a 0x15fc05480410e9e))) (q (q (w 0x127c49f802502da 0x120423e86830cfe 0x1f844cc89511456 0x19b44578a350fbe) (w 0x14bc32984610162 0x10635d83e0804b 0x2a628e850b12bd 0xb1622083af07a9)) (q (w 0x1a4a176c40d05d9 0x71454c440d8c86 0x22be5ba85828aff 0x58605d84db02c1) (w 0x15da52cc4b9127d 0x29d61d983b50002 0x2a0e29685290e91 0xb82544c3950081)))))) (q (q (q (q (q (w 0xbdc4af4a95839a 0x2aa610a891c9533 0x2af62f085e70d29 0xfa42c981110b29) (w 0xf12088c5e50bc2 0x19245e24ae58096 0x3b460682dd0d72 0x19b4297800495df)) (q (w 0x504057814295f3 0x2bfe2708b8295fb 0xcac27f85eb175d 0x19b44ad4b038cae) (w 0x5ea592c9651647 0xbf4458417b8c0a 0x50408d872c964f 0x11ac0904b3795fa))) (q (q (w 0x2292090c65b0316 0x19fc1298b3d8be2 0x241c32784f10d06 0x259462f8b230242) (w 0x14bc295853312a2 0x2d143d787ad0a4e 0xfa4147844f1496 0x23cc2eb83f307de)) (q (w 0x24c433685c10b3a 0x85452886050d52 0x22c41f983ef07d2 0x2d0e10a88b084a7) (w 0x244c297844f1689 0x27225a6c28f1396 0x17045a64b5b8be6 0x2aa430282531162)))) (q (q (q (w 0x29843db4b4d9162 0x14bc525844f0976 0xfcc1f783e914a2 0x170410a8b5d89c2) (w 0x179c2f086930c0a 0x2dac4e58c5e96d7 0xfa41478b4d1262 0x94c45883f307de)) (q (w 0x50c0758b3684a7 0x2dae1d686ec969b 0x2af25bac6a91579 0x2dde120893116c2) (w 0x2d725bfc2f5118d 0x195c4838b5d8a1e 0x17845ae8692970b 0x2d764e589130bce))) (q (q (w 0x2e7c1118ba70281 0xfa4483851f01a2 0x178434984e107e6 0x21245bb88c70bce) (w 0x272c4898b75068a 0x2d7412989310d52 0x1a4c302828f170a 0x2ddc46385e70bc2)) (q (w 0x24c435489cb1226 0x2a6449886a905aa 0x24c43548b77118e 0x147e1f483f307de) (w 0xf8412883090e0d 0x31242c287d111be 0x25044a889f30992 0x1ebc3d68cb504e6))))) (q (q (q (q (w 0x19345b7817b0bd6 0x21a45a286210aea 0x19a42db85d308a6 0x175c1f983ef07d2) (w 0x2a66336860511e6 0x94418484c91391 0x237c139867f0b0a 0x2dbc2f58c490fa2)) (q (w 0x19b447985d70aea 0xecc1ea43098b7e 0x2c241c989130993 0x17942f085d30b26) (w 0x21a432683088baf 0x2594518869f0bae 0x1ec44a0895113e6 0x2d1431087af0f5a))) (q (q (w 0xfbc1f485bf08a6 0xc26336860507e6 0xaac3f5828f1531 0x147c1f483f307de) (w 0x174c58448f384a6 0x32d42f589251533 0x2d14297855718be 0xa3c3568a5108aa)) (q (w 0xfcc1f782ab0fd6 0x147c129860507d2 0x1ab410c455791e6 0x194432788c7120e) (w 0x2d742df855696bb 0x155e129851f11e6 0xfcc1f783090fd5 0xaac147855707d2)))) (q (q (q (w 0x29422abc51f04a6 0x257c18486ad098e 0x1fac28f88f30aae 0xfa414782530556) (w 0x2c9a129c3f307de 0x1c74129892b0ba2 0x94c49585e50bc6 0xfcc1f783e912be)) (q (w 0x17842f386928613 0x39c39184948a3f 0x13c427c89071092 0x17ac3368a4109c2) (w 0xfa41f988690c9a 0x2d5c498455787de 0x2944227852f0aae 0x17342e888b1042a))) (q (q (w 0xfa42f186590e3a 0x24ac2f283f307de 0x2c02391c30904a6 0x14d427888650232) (w 0x113c2ab8bcb0a4e 0x19342f5866d14a2 0x22c45ab8931042a 0x17342e885b710d2)) (q (w 0x17942f1828f0e3a 0xfcc62f865d0612 0x94c49583e907de 0x4e2391c72311e7) (w 0x3a43964b0181c6 0x44c09e4b2781b2 0x2dbe10a802896bb 0x23ca5bac3ef0789))))))))) (q (q (q (q (q (q (q (q (w 0xaba479cb75092e 0x8ec0a1807100da 0xe325c2c3090482 0x225c09e8b85022a) (w 0xe325c2cb750612 0x2e145a6802b01b6 0xc265ba8309112e 0x24745cf82d71685)) (q (w 0x23cc18489070982 0x12c448e430987de 0x244c39188978976 0x94c49583090786) (w 0x94c44b892a8613 0x12bc10d8200912f 0x197423585b50b5e 0x9042f188971226))) (q (q (w 0xc24129892b0bca 0x2de45b042018e46 0x1304554465d8632 0x16bc2da821b1162) (w 0x80448387230cb2 0x94c49583090bc6 0x36c09f42018bca 0xbcc463421b822a)) (q (w 0x8ec00182ac84a7 0x1d22156c2010482 0x1ad406a84eb09fa 0x24944d8859481ab) (w 0x17942f082450482 0xc2608c81388483 0x86c07687250e59 0x1c8e17d88288437)))) (q (q (q (w 0x5ea180c301118d 0x1a9c498817b8b72 0x225e1008ade8e4b 0x26e2392c7251239) (w 0x236c12989f501da 0xbcc46d42538402 0x3941a648f38402 0x8ec4d8c2db05be)) (q (w 0x18bc63f423b848a 0x21241938b2f09fe 0x8740a180bf01ca 0x236c498866d0476) (w 0x247210ec4610402 0x194c10e86a70ff2 0x23cc46382410aea 0x18fc32d891308c2))) (q (q (w 0x94c48383550cce 0x236c44b88290cd2 0x876156892b0402 0x244c12984b7120d) (w 0x8ee10e86670cb6 0x8ec41484bd0e49 0x199c32d83551226 0x236c14782410cd2)) (q (w 0x874156892b0402 0x87447988c6843b 0x8ee17c88da843b 0x874129c2011162) (w 0x18be1d98a6c843b 0x1cb2392c0e51091 0x225e57e8ab906e2 0x23ce06b811302b1))))) (q (q (q (q (w 0x2a2a4dcc0670e59 0x241c32984b708c2 0x147c2708a6d8a1e 0x24742f589310d4e) (w 0x26643d68a4b0c3a 0xa3c3a2879b13e6 0x174c49285750b6e 0x24ac10e82530c0a)) (q (w 0x464255451f855a 0x1bb41d682fb1052 0x149c29a89f310ca 0x24745258a370f5a) (w 0xd540bd89311976 0x181428f89130cb6 0xa3c12985d3124a 0x8742db820111b6))) (q (q (w 0xb6a100c2ad1256 0x27cc317421d8c7e 0x251c36e42539292 0x199c076863d0c7e) (w 0x24944cc8a66855b 0x118451a80250fbe 0x24ac30285e1096a 0x193c2f285e30e3a)) (q (w 0x24c4356891d09e2 0x175a012c6690d52 0xeac22785bf0976 0x12921f4c3e906e2) (w 0x113c1d985bf0252 0xfa42484129897a 0x1d2c458884901ce 0xab431e88c705ea)))) (q (q (q (w 0x241c4a88a310cce 0x28d401287df0fc2 0x24c41f98b091226 0x1c7449586050d52) (w 0x17942f186ad123a 0x4a2012c8290cd2 0x28ac51887e50efe 0x14bc3028a350fc2)) (q (w 0x4a458489128253 0x24c438e892b004a 0x178c35686a9123a 0x2ada012c6690bca) (w 0xecc49989251296 0x118425a8111089e 0x178c38e892b120e 0x2c24489852f0bca))) (q (q (w 0x44633486a7123a 0x3b44c2868f05b9 0x18f431f82f3118e 0x236c33481110cce) (w 0x27cc3a24111804a 0x158c44487770c56 0x14bc302844f0b7e 0x138463488ec8253)) (q (w 0x17842f3834b0d32 0x44439142ad8732 0x1abc088c02511b6 0xfa601286690aaa) (w 0xc64193872505b9 0x24c417988c70c7e 0x147e01288db0222 0x147c3e8824116dd)))))) (q (q (q (q (q (w 0x1f7c4a882f3118e 0x196449583551646 0x2474336802511b6 0x199c088893107d2) (w 0x20a40128ade8223 0x29843d040258222 0x12ec1d986ed089e 0x14bc2ab41118a5e)) (q (w 0x906227857d0976 0x1ac43968067166d 0x9f448343e98daa 0xa645ed84e109e2) (w 0x12321f4c3e9100e 0x113c65a451f8756 0x16922abc64d0bd6 0x25043ce8151040e))) (q (q (w 0x149c0908906840f 0x113c2ab8cab09e2 0x24ac01285b707de 0x32aa2abc5eb0cda) (w 0x942db852f089e 0x1bb22ebc5eb0cda 0xd3c59145e38766 0x1c8e3c689650c5f)) (q (w 0x8044da831906fd 0x24cc31887448403 0x28d43f08a2b0f3a 0xbf441447258a5e) (w 0x244c1f48b7e8e5b 0x113c45885b70482 0x19342e88b6f123a 0x2ef435489310bd6)))) (q (q (q (w 0x1cb401285cd124a 0xfa601285d11162 0x244a530cb7716fd 0x1a4c4e584e10222) (w 0xfa449585e10bce 0x44601285d3124a 0x904533c9cb1225 0x174c49281111262)) (q (w 0x4a44894111804a 0xd1442481a91396 0xfa44958931157a 0x1c945334241898e) (w 0x20a41208a8b8c0a 0xfa449585b70222 0x12dc1664111804a 0x244c483860508c2))) (q (q (w 0x1a4c46389cb0a1e 0x17842f3893116ee 0x24941f4892b0b6e 0x44448e80250ba6) (w 0x19b465e869e8223 0xb9459142418c0a 0x257410087e3059b 0x16dc4e589130ea6)) (q (w 0x181401285d3124a 0x44608883e91256 0x8060888a611161 0x24ac01285b71515) (w 0x4445b7891d07d2 0x175c48941118402 0x24ac2e989250aae 0x24c4356891d004a))))) (q (q (q (q (w 0x26e440342018d52 0xa645c681410e56 0x149c2a88b450232 0x80445883f307de) (w 0x24743928913089e 0xfa449586050d5a 0x16dc08886a91262 0x25a459342e5804a)) (q (w 0x219408c813d0282 0x130417a8a65118e 0xb94090890709e2 0xfbc22787251226) (w 0x1ab448e80250b6e 0x24ac30286a91262 0xfa408882011162 0x44410088b10e5a))) (q (q (w 0x12ec3ac411187d2 0x29b448e4201889e 0x1e844cc877f0402 0x181427087530f36) (w 0x17842f3869314ce 0x24942e8892b0b6e 0x256a172c0250ba6 0x1f8c3e8861d06d6)) (q (w 0x27cc4ae89510f5a 0x19b430285eb0f36 0xdac3a98a6686d7 0x16dc17289310c0a) (w 0x174c492811111b6 0xb9601285d11256 0xfa62c18abb07a9 0x21944248073112d)))) (q (q (q (w 0x69c0d78829100e 0x4a22abc1b3036a 0xd5435141298976 0x175e2b1877712ca) (w 0x1f1442482ad0601 0xab63298399089e 0xeb43768b63156d 0xab441481190956)) (q (w 0x14d40908865120e 0x16dc1f785d70a4e 0x113c30285d3124a 0x236c2ab81291226) (w 0xb94353891d0222 0x9445885d11256 0x1c10d82be855b 0x12bc39582d70096))) (q (q (w 0x48432585510232 0x131c483882908d6 0x4a448982ad0982 0x179c353891d0aae) (w 0x17941f983ef048a 0x1744495811111b6 0x9445882e50cbe 0x160c1e4861a8437)) (q (w 0x1f7c3f189411312 0xdac37683551646 0x86c498864d0bd6 0x24ac49285750c0a) (w 0x16dc45885d10ba6 0x9608888db004a 0x9601281110475 0x2722088c0e70279))))))) (q (q (q (q (q (q (w 0x330210dc5ef0bda 0x91633f823b951e 0x1d12156ca2f1675 0xab43f086310f3a) (w 0xafe1d986051676 0x2ec216bc0670281 0x183c34e42e58726 0x8cc3d243018a66)) (q (w 0x73c1cf858687df 0xd461a88c5a839f 0x3fe07f81070d75 0x41e338831f0d01) (w 0x2cea18fc04f0789 0x2ea44ad439f8cda 0x155e230888087e7 0x12522ebc6f703f1))) (q (q (w 0x18ac2d245e1805e 0x179e3028b3b0bcb 0x2c0237bc0fd0279 0x43c35a472d80e2) (w 0x9cc13b85a48eb3 0x201e075813e8f4b 0x265a414c3991741 0x108c4d148498732)) (q (w 0x22b2432c53b093e 0x19cc3dd4881867e 0x1a64335869c912f 0x19c63388680915b) (w 0xf82458c3550d3d 0x14dc29d866d0aae 0x39419e8a56918f 0x241e18e867091b7)))) (q (q (q (w 0x244e1cd83af0081 0x247619f86ab06fd 0x102492c8db1095 0x13f606784eb09fa) (w 0x24ae2ef85dd0f75 0x106e20d84230c35 0x225a211c39507c1 0xe641ca891314ea)) (q (w 0x1dca44bc0c708c2 0x1b4c0e0477386b2 0x1d220e0c3af0766 0x234a498c4fb09d2) (w 0x108c23e416782ce 0x246c28b88468847 0x26e60f985a8932f 0x91a517c0c509f9))) (q (q (w 0x944c04247804a 0x29860128a869303 0xcda35ec0250d79 0x9451d4337804a) (w 0x299e0128aa69477 0x2fd2536c02516c9 0x945fd4a75804a 0x28fe0128a3e950f)) (q (w 0x32545c0251651 0x9447d400d804a 0x275e01289d691f7 0x4a553c0251781) (w 0x9400b4013804a 0x2aa60128c78802f 0xa3255dc02518ed 0x945d9428d804a))))) (q (q (q (q (w 0x228601288a0957b 0x5fa4e6c0251399 0x94187417f804a 0x96012857e861f) (w 0x1e122bfc2eb0f75 0x2c0609e8adf8226 0x2082593c00d0f79 0x236c4204b2996de)) (q (w 0x2cbe41088bf11a6 0xdea197c233065d 0x320c47d4b37867a 0x5c009878891f7) (w 0x51c0564b43801a 0x108420e83d4828f 0x10864c38870883b 0x261e00b8013164d))) (q (q (w 0x2c9e4c088a106ed 0x275c44886771585 0x247414f8b331142 0xc440cb4891867e) (w 0x188a04bc117012e 0x1ada188c2950bde 0xed425145cf8b9e 0x71c0e182de8d6f)) (q (w 0x2b0e2ba8586923b 0x2a3440580d11029 0x20404185fe951b 0x1ada041c1830d32) (w 0x1cc0a146b7821e 0x2d862f58588969b 0x1eaa2e7c1e10b9d 0x20a5b1c0d701c6)))) (q (q (q (w 0xb74171864303c2 0x105c0424b658696 0x190c0ec80830d32 0x32c4343818305c6) (w 0x20e1a580e51272 0x6220bc50b1845 0x142e00680170026 0x51a0bfc15302fd)) (q (w 0x190c4dd4147856a 0xb745b281d9010a 0xad649c82e30306 0x6044ddc155164d) (w 0x105415580848303 0x26040c0817d06ee 0x1aac44840859376 0x10561a781968303))) (q (q (w 0x224619f8a051351 0x108e51786bb0845 0x4ea4ddc06b155d 0x44c0bf413b80d6) (w 0x33c062842282ff 0x281608588708847 0xdec1bf82a51301 0x2d964508a74964f)) (q (w 0x2c9c5bac343066a 0x6025bcc6ab16ef 0x1ac1124b7f9906 0x2e8e4508b8583f6) (w 0x7e25d2c10d10a5 0xe6c544427584ea 0x2e9e37d81f89513 0x30e06180cb0d75)))))) (q (q (q (q (q (w 0x183434f4baf8906 0x5fe00a817e9763 0x18722bbc5770c31 0x1ad449846198c1a) (w 0x120c23e80c701a6 0xecc5be849e9767 0x2a2435d8576976f 0x29b22bbc39b0732)) (q (w 0xcac5864bbf853e 0x2dca586cbfd09fe 0x16ca5e0c871132a 0x21c254ec5d1153a) (w 0x230c43b8983132a 0x15d40808870979f 0x2ab431041018bd6 0x2104064882097d3))) (q (q (w 0x2fd64ca86ec97d7 0x29e25fdc5d11185 0x325a60dccc1151e 0x307e230855f09e6) (w 0x18145918b470b51 0x30ae5448482984f 0x20ba617cc8d10e5 0x2b94115482f8d4e)) (q (w 0x30ae4cc8c2a9863 0x230a619c5d114e5 0x30e659d869d0dbe 0x28524b7c96f0fa1) (w 0x311619384ff0476 0x21260dc4ff1835 0x21619e89390852 0x2b14214c05107b5)))) (q (q (q (w 0xbc413a869e988f 0x1adc211848284eb 0x1cc44a484251332 0xd541b784610e5e) (w 0x20e28b80829897 0x26ae660844f1355 0x108623084211981 0x18341788ba71075)) (q (w 0x1a8c4fc8b890c16 0x1d3c38d82f093f3 0x128c43881c103f2 0x2c8c20841c18d6e) (w 0x1d8c534874f0fca 0x70633686f90382 0x14ec49f8a2d03d9 0x11841aa81c11262))) (q (q (w 0x175a0e0c4e909f6 0xbc435b88710712 0x1f3454b89490f76 0x19b41aa8a150fb2) (w 0x10941d780f88713 0x10463028ba881f3 0x91a2ebc34b1771 0x28fc42b8bcd159e)) (q (w 0x1be6114822d04f2 0x2a2242bc0e90db5 0x8ec3414a158216 0x1fac1cc873e8477) (w 0xf943c2878107e2 0xaf4028807307d6 0xb7c0a18c0d067a 0x3941b8891d05c6))))) (q (q (q (q (w 0xaf403880188e7f 0x1fae16f8143181a 0x36407489bb0031 0x1d7460d882d0fd6) (w 0x219a3f5c4610cda 0x25244b2888d155e 0x120c3c2875500d6 0x118405f80d901d2)) (q (w 0x1adc5148a2e959f 0x29a43f18cc10906 0x1e6c3d0895d1332 0xd541d986050dda) (w 0x17444bd892d145f 0xb7c31f86670cca 0x1fac524884b159e 0x15542be84610e7e))) (q (q (w 0x2e043a6892c8e7f 0x199c32c8b550632 0x4f40a180fd0442 0x623f5c1cb01ca) (w 0x20b409e8c0d0226 0x2ea627f86c2974f 0x2e9c5b080bf13c1 0x11843ae83991752)) (q (w 0x2c0609d8b0093c3 0x6742e8897b14e5 0xd7c3a686eb125a 0x2c04433893716a6) (w 0x2784524884b159e 0x1cfc0e581df0fd6 0x15f405884970aaa 0x1cfe5528a788dd7)))) (q (q (q (w 0x17444a488711231 0x1abc3e886630f9a 0x1eac038813901fa 0x8ec278885f0276) (w 0xb8c19e831908c2 0x39416f82bd0c7e 0x2be23f5c75d0cda 0xc64390493789e2)) (q (w 0x217c09d87ab14d6 0x1d7433680e5126e 0x1bac3f581df0396 0x24dc60d88408e43) (w 0x1c843f5c66d08c2 0x1ac3c247218dd6 0x174449649e180e2 0xd5435786630ff2))) (q (q (w 0xb7c19e863f11ba 0x2a96072891f05c6 0xb245db801d1109 0x8aa567c4610e9a) (w 0xaf401288a113c2 0x29cc35789470576 0x764567892d0ba2 0x11842978aa50396)) (q (w 0x15f4524889b0162 0x22124a3c165123e 0x120c2c388710046 0x1cec4cc89411292) (w 0x15d41d983d50e7a 0xaec6584aa588c2 0x802567c337048e 0x26643bc8af989e6)))))))) (q (q (q (q (q (q (w 0x251c42584f31982 0x11843758721123e 0x9ac0e083888dd7 0xcdc15882bd0f02) (w 0xb8c16f8319067a 0x21820e0c91d08c2 0x70219bc7710226 0x8143ae833703c2)) (q (w 0x30341b880fd01ca 0x18020e0c0e5027a 0x4ec4304389881e 0x1bac05881c08e43) (w 0x165413283888383 0x174c3438bd30b2e 0x2c943e6426583c2 0x1a0c343c3550713))) (q (q (w 0x23dc356866d11aa 0x245a4a3c6670cca 0x13fc4a38b01926e 0x99418c863f1086) (w 0x2182132c2e305be 0x1dc4035875d155e 0x2abe0dc8594928f 0x174c333863b0b2e)) (q (w 0x3640748479128e 0x70637581c104ca 0x218409d83370279 0x99406c894684cb) (w 0x7040f081df0eba 0x18ec35e41c18dd6 0xd1c4f085d30cce 0x1bac0e08265924e)))) (q (q (q (w 0x193c32982648383 0x1d7443141c18382 0x234c1cc8a2e84cb 0x194c23088411232) (w 0x13cc0d789aa8dd7 0x26ae42288d7128f 0x26ac1d98bf51265 0x2c4375852f08c2)) (q (w 0xcfc2eb85d10dd7 0xb7c31f8cbb05c6 0x8a40358a9c945f 0x28bc3758b2583fa) (w 0x28fc19f863f1976 0x24741718bd305be 0x1a4a517c5d7092e 0x218a5d3c7dd17ae))) (q (q (w 0x22342f187891376 0x1d544a489f312ca 0x19645d384e10902 0x11843538cbb0c72) (w 0xf04375488d8ca6 0x1baa1e0c5d716ae 0xf0432c821d067e 0x26ac48c43c18bae)) (q (w 0x3a444683c08dd7 0xf0651780bf01b2 0x21c41ea85291429 0x1adc1d98933126a) (w 0x2c94490493588c2 0x2524518893511ee 0x113c2b287770ef6 0x32ec48b84f3035e))))) (q (q (q (q (w 0xcfc51f863f11aa 0x125c1718bd305be 0x26ae2eb88431116 0xdbc3dcc7330f71) (w 0xa8440181ab0e16 0xd543028b85051e 0x235418c8a3f11ee 0x32ec0c084130cd2)) (q (w 0x175c421888b0d4e 0x23dc0bc8920942b 0x25245188934945f 0x6bc2b287770ef6) (w 0x13cc5ab88d5089e 0x175c4218a15122e 0x3a43b8806b145e 0x6bc46a493581b2))) (q (q (w 0x24d410e833f15b2 0x245c2798a2f0766 0x3a43b8806b142a 0xf0442189ab01b2) (w 0xf0605884610bae 0x2a740aec27f02b9 0x32c40fe86470b62 0x2eb249ac34b159e)) (q (w 0x26ae3298b2113be 0x32c415e8c0d0f11 0x77c23086eb0696 0x107400e80d48dd7) (w 0x27a453e83db1982 0x1e343ca8949150a 0x1d342c3810b021e 0x11842ba83b30592)))) (q (q (q (w 0x26aa06ac3990ca6 0x354375833f0d52 0x49405884610732 0x161a20ec1cb0382) (w 0x1072375c6531946 0x10760e083c11976 0x17440ec81c31269 0x109435b84fc926b)) (q (w 0x278c2c3878d1292 0x2a743d58573014e 0xe643298461092e 0x312c0d58800814f) (w 0x1ac115828f0542 0x174432984eb014e 0x180c2d840a78732 0x15cc4b285b18d3e))) (q (q (w 0x330437587550c56 0xce451f8025014e 0x72c0e184610632 0x21041cc81df03b2) (w 0x234c1aa8497126a 0x32ec2e886630d52 0x1eac0ae8958814f 0xaec15e8247004a)) (q (w 0x7640e180a705ba 0x29e2e88cbb03be 0x157c0aec99b1981 0x1ebc188455f89e6) (w 0xc463c689410f06 0x1e0c2d9873b1949 0x16242c385ef0ae6 0x138c44083550622)))))) (q (q (q (q (q (w 0x194c23084f309de 0x1bae227852f0732 0x33044acc99b0401 0x9423086eb13bf) (w 0x1bae0ec81cb0672 0x9fc3098c310b65 0xaec38e8247004a 0x29c37582dd0c8e)) (q (w 0x125c2e881d90386 0x7041e080b1083a 0x1a9c4bf8668804b 0x29c2af8918814f) (w 0x118406a88d7108a 0x19640e581250162 0x7045aa834b067e 0x960e083c1004a))) (q (q (w 0x10764228af91231 0x1eac1aa81ff0b61 0x14bc63641ff91a6 0x198c35481ff0e3a) (w 0x25943bc841d0ba2 0x18ac2b987551332 0xe6416489e30906 0x7fe446865308c2)) (q (w 0x235c35086a913b9 0x1d5460f852f12ca 0x120c42289190c56 0x11841cc82c913c6) (w 0x22340ff86590ca6 0x2fc07280d905b2 0xf040ef81cb004a 0xd7c39040258382)))) (q (q (q (w 0xaf449087710ff2 0x125c1a58cb1126a 0x7fe65d891703be 0x108a164c6c90401) (w 0x2594544847f138e 0x1ddc607810b1332 0xd540d780770ef2 0x1aa446a852f0402)) (q (w 0xecc1da88f70cc6 0x118427982c9075e 0x210c07281fe80ef 0x118465d891700ee) (w 0x29c579891680ef 0xcfc1a588d51086 0x24841d9846116aa 0x1a9c20940a78cb2))) (q (q (w 0x245c27982c883ff 0x39416c884303fe 0x196449083b3014e 0x11841e0802500ee) (w 0x1be2012c1c10162 0x11d203bc1e113da 0x1dc038806b0722 0x942e981e1068e)) (q (w 0x2c8a012c1c108f2 0x1bb203bcbe505d6 0x12dc01240a793e6 0x70617d8824804b) (w 0x65441541ff91ae 0x1e843a78a690cda 0xf062ba86ed0f36 0xac40ff841d8766))))) (q (q (q (w 0x29c3aa442385be 0x11841cc83b30906 0x7fe0ff80a78ca6 0x11843568423017e) (w 0x99449644758ca6 0x228453a841d04cb 0xac415d84230676 0x118448e82e305be)) (q (w 0x2b145e8441d8ca6 0x120c402875b00be 0x20941328399051a 0x29c3298461111e) (w 0x11d420e80bf03fe 0xd5459141ff804a 0x2352146c6ad11aa 0x2c8c1a78355166e))) (w 0x1f945968843051a 0x6543b18a691332 0x249c49088230766 0x7fe012846103fe))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089819494550180372486),(1,1892521),(2,4612235509265148338261),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(18,448185376982367502892182183988),(20,1376296),(32,262470492037476332790507159556),(33,129659876868988179732037639),(59,945894393487067510901983453235),(60,3166850113202627131669033295454382120826470417),(62,12544240887017348177940),(63,8117414155483744444549),(65,9335065910730336477337),(66,58337349278957948676317332),(69,3800425643783353475089),(71,9076870068535266394183),(73,12101532535097787621393),(75,549711271537546043973914738823),(78,1022571721747150195846537592854),(80,633901773896644844117984641221),(83,3800484191130882842644),(84,9335047910074916995096),(85,2353017033360305989219557738840072),(86,130869245464505973024653331),(88,67),(89,197370525368382),(91,118208171548820),(92,117112082899092),(94,968373436022988947),(96,168797668150216573936684183442075429158916),(97,15089819494548301324294),(106,144297005627761392078454431357872877371416),(124,3837319131932920504328),(127,15089828501747556081668),(128,20771540451175995845744004569093406742),(129,19275996696640531701773557191911440404),(130,210014909087783),(131,14020088509751603191861),(136,117108525703318),(144,1035949974516048078),(145,7896021713497137275014),(148,56631359103008),(149,287233524395634517416398233620),(150,12544240884268098887705),(151,463918596079534102),(152,4612122884635418083345),(154,59157542118928731860879054290394054676),(157,761195758468890759),(163,1072080858955935917306779172883),(166,1139548706582012052),(168,13134604257418516668452),(171,623996137076612134448586268827),(172,761192459732680849),(173,117110136316040),(174,13023856230184749015122),(176,116010960257179),(177,1139527817807241369),(179,9335047902374241239068),(181,4612140929820655869981),(185,12544222866020157857817),(187,92919001432199),(188,8560329674634894049415),(189,563006585048645680),(191,67103500272163014082461843),(192,9335065917328211648674),(195,129660762420795607546544150),(197,122060220833927),(198,240188780772735502629034262550),(202,12617969311018801217561),(220,130306356584580),(221,125357547167876),(222,197370525311070),(223,1108003717846843487),(224,126454038577217),(231,881448370657337264749968433157),(235,10773132750418941878276),(245,810742502202318980),(246,210015110283329),(247,1026919682631049348),(252,10847144907794660253702),(255,23021215684034458824181253724506461306033690812468),(256,193520556802135),(257,126455515504774),(259,573104794257172554689269018985086574796841),(261,59489605699247644798197262016091332645),(266,1843241),(267,1720443782971269151),(268,8265100717857529208985),(269,269902968825080357342314709038),(270,135802303979684),(281,1751958533056086060),(285,2535603292888619861287167127601212),(288,563006585048645692),(290,2535603292888878156238794932265042),(291,102266259734690),(297,124825428261901888117202982),(300,123709958095041),(301,130307430383793),(302,9445782421562604191897),(303,68916557090809215412502669),(304,77380587534779787907588261),(306,76170812849620366524080213),(307,77380587534779238151594132),(311,210013029539887),(314,63476925073652484049705100310919430150),(318,990910129817165977),(337,13221699717),(340,120960574963845),(342,36876037950912123319763014),(346,76472675504793974593527956),(348,257522661737870855769774653481),(351,4501473984977534910551),(354,99135754568064472118321220),(356,3579082729849721864262),(357,563003285574426677),(358,210015110357031),(362,2097257),(363,84122707042439),(368,563005485268770852),(370,117107921231941),(371,68916630846258663591714948),(372,1139528917520195737),(374,1153060606586691772),(384,1720442134777831503),(386,1049447026616762533),(388,968361341327933576),(389,126035017979635242799349786),(391,7121289985950399873183),(392,267148798886015316252858475615160607746705049290022974),(393,14130701413602044952646),(394,999917328669073543),(399,117661570228375),(407,262462633392378466706752110620),(411,68914417101837637952241694),(419,1031423831812808851),(424,210014103412795),(432,1108003719927685270),(434,8191219155523679207566),(437,13245325252058397057089),(440,92919269892229),(448,80273342496835),(452,209465354543166),(453,887298196832829572),(454,896305396087570564),(455,950348591616016516),(456,124804368744580),(463,210015110357086),(464,11953940565911115702276),(468,116561924366468),(469,125358017388676),(478,15053002578593220976646),(480,41873765080717827731076330349669171250),(482,117661570228358),(483,126457663250566),(488,9076870067985174544455),(491,59155838735760513194089333094957686852),(496,15053020595190753755202),(498,923326993851793540),(500,2353026940507877405001654595010628),(501,932334193106534532),(503,1643872141999194156),(504,986377388634980484),(505,115465624137407002751582270),(506,119860593524899),(511,3969690553971082799482829887041415022196932644),(512,56630755065923),(515,1153060607123661005),(518,1153060608667254963),(520,1612356293543911494),(521,9445872512250003554485),(522,999886538518151231),(523,76472712479359561232523328),(525,1657384043480211527),(527,13208337187768711651407),(528,31133566511759140646985750),(530,227055057428559),(532,12101681162682926415940),(533,129661352860747545828704270),(535,140752589652175),(537,139101174481084),(546,15053020599039849799746),(564,1540287703248216083),(571,981902380739747986),(575,12544200349672429617172),(579,2352999702199755993894608833871892),(581,287235338559212775893325447236),(597,122060220711062),(600,15503990977),(612,99135754595086069882552388),(613,13134644787616139747396),(615,3791270980257251470388837298136545044487118854),(620,633901773121827542679359742100),(622,12986944728738331615249),(623,106389051208817216625811481),(638,2150165700526935801809428260470790),(641,25636462686),(645,981897982155915292),(650,33249039131139350811099168),(655,8412706206641659936900),(656,15385021453371428806681),(658,2535603292888878138225495933976605),(679,67707742001203571594543246),(683,1032479776197398126353835532365),(691,626468994951359375908892221589),(699,4649863282526226200861544587843324673943289862),(701,1032478869281591418403330236437),(703,124826092403235885767188519),(704,126457663250569),(709,15385134060406556999733),(712,31435650401719606542106632),(725,1139534415078768836),(726,15503777959),(737,959366238378950809),(743,1040457421158785193),(747,1139510222534189209),(752,990909025943101573),(753,196819494412375),(754,13208422760010325221414),(755,14094924818162213699622),(764,13429788191944442740780),(767,130307430383788),(768,138554371571884),(778,16040706222),(780,1657384043479957551),(791,210019539722343),(795,108312164221061),(814,940892767501369921841075494941),(824,14020088509751603200059),(828,138555311210682),(834,84122706968597),(835,209465354543169),(836,1008928925903593630),(845,1031421083033845924),(856,99516071157893),(857,56497301374353818056886856690868830228),(858,1787965337157812228),(859,1540279456911474695),(860,887312492832915590),(861,1842008532686258180),(862,9298190461721243885704),(863,846776246755074181),(864,15385471817183799189524),(865,4612140932573193478180),(866,210013029818430),(867,117112082309213),(869,10268868617),(870,3318025),(871,3350793),(872,107598382910851808959569961),(873,14942340130748496445506),(874,118209647943827),(875,35062649212482430412464148),(876,122060220833942),(877,92919001415813),(878,76170591758968490734878868),(879,15504023663),(880,128106796458149),(881,3350811),(884,14020088513050674995245),(886,196819494412358),(887,3547423),(888,3350817),(889,3252517),(890,3350821),(891,10268868631),(893,3350823),(894,118207768756359),(895,125356405981225),(896,12654961887705280823366),(897,711654512695975969),(898,1819512527466643500),(899,1842030525603495980),(901,1657385142991724561),(902,3350833),(904,1657456061760471120),(905,3449141),(906,815235655193903188),(907,309515538445300146136183808029),(908,74357424376962982599639174),(910,130857454854370),(911,2109625641027444646751467171266582),(913,196275644375143),(914,4612181471567916310615),(915,8412530547011919970436),(916,126035018123768025208995866),(917,126458266828947),(918,761194658957279365),(921,3547457),(922,1657393389127606289),(923,11990861078954968186946),(924,210013029818447),(927,7708197100478817945883887130083396),(928,99438428722307900170190916),(929,15827774837987922722824),(930,13208364209916567371863),(931,14020088513049668231213),(932,14610298737421724516418),(933,1711436584387518493),(934,3800484190580992409622),(935,15385134060406556999730),(936,15532708012996233412658),(937,13208364209916567396439),(939,2941269),(940,14647106643978392584196),(942,562998337772101663),(944,3800425634437504573448),(946,37782141889192951520952351),(948,8043649714781443809426),(950,80273342496875),(951,756685010740740136),(952,1026900988382969956),(953,25636356155),(954,954843394345042004),(959,3514721),(960,864771401797632064),(961,562164084331103850326717349548975884582956),(962,1134987379439861884),(963,963850593599782998),(964,1035908187637710950),(965,684627416702812184),(967,138554371571901),(968,3449189),(969,103366240837765),(971,66498779207020608142491780),(972,4612077878328240087060),(974,3449191),(975,1135024768069632089),(978,13208337187768711503919),(979,61147003097275227364555517762478899266),(981,1008886589873487968),(985,486437142831374353),(986,9298194926832661831741),(988,3023169),(989,15237560107816880586802),(990,810728206269186100),(991,657604719426961424),(992,309517654471344368206515503124),(993,118207768830087),(994,35062427820024499074736153),(995,1031448572636463213),(996,940942028867007175288410374204),(997,12618009843965539008534),(999,1153027620231045287),(1000,1711436586065633340),(1005,103065206253218178899132484),(1006,9445872513899271258316),(1012,83572548050968),(1013,554644290319023825208027570261),(1015,125358621237395),(1016,981901280825409620),(1017,1139548159443738805),(1020,463924093772251198),(1021,117110136447123),(1027,959350843336884357),(1031,4612122919272450531357),(1036,8523395679379461947524),(1037,33249039131141549834108959),(1044,1032498818955718821412696948821),(1047,1139548159779242141),(1049,990909026278736005),(1052,7822126636516986896468),(1053,123314344747336099095494722),(1060,107598678058756989453492260),(1062,567647482688687419338054847308033073520677),(1064,1040449725517054102),(1067,99517144965253),(1068,711649014467035166),(1074,115465033909141841289822287),(1076,1026940575633997924),(1078,954862087519248519),(1080,12618036865563303231510),(1082,463926293265104934),(1083,1035926876180766772),(1085,983027757818553239522131492868),(1086,1603338648727216205),(1088,1139514621720789020),(1090,26296571781038489540403204),(1092,36876037964426220803850272),(1096,9445872497404247711892),(1097,15237506058024618049574),(1099,4605261792128860718431093498182817239452000262),(1100,227055057428511),(1104,869296994543542434),(1105,126455917699124),(1106,32039854985043497655459884),(1110,115461750888668854173417566),(1111,2353026940507877405001653923905544),(1112,210014909087809),(1116,810733703222796349),(1123,69294284812927102337895440441861120066),(1126,7859263343234412232836),(1133,68916889154720540321357977),(1135,196819494387791),(1136,138554975715520),(1138,633901773896644841369205645522),(1140,12987503176741796053024),(1141,711647912471830561),(1142,1585320401322639385),(1144,860283745827127432),(1145,6235715655576511996049),(1146,140750441807935),(1147,128104446869604),(1149,77380587534764394744815784),(1155,14020088509751603241019),(1161,17614096576441723279861470218716069894),(1166,12148039828),(1170,5111731787276176417501019619950620),(1173,1860050424959746098),(1176,119688268305299409180672066),(1177,12618036870511575359570),(1178,5132058766046563128806739832709273),(1179,68725987008597),(1180,846776247090651269),(1181,210015110283326),(1182,210015110283295),(1183,12617996333166656921622),(1184,3416421),(1185,3023205),(1186,108313439240333),(1187,30528956009983188270587933),(1188,3383639),(1189,2810185),(1190,255044061096568087941434490888),(1191,210015110307871),(1192,3416445),(1193,3121505),(1194,1139548159779184797),(1195,2231322579063310946033274303594518),(1196,187473242849367),(1197,210014909030462),(1198,3481959),(1199,981897982155882520),(1200,12544308438262644121620),(1201,11806208974137388687377),(1202,3383679),(1203,3137917),(1204,122060220211335),(1205,20771540461079818391499963723638341652),(1206,1540278907021344799),(1207,1661896990164557884),(1208,309521886338983395354844299344),(1209,945894392933638166542572634174),(1210,4058752122259763609648),(1211,841868142127126952721036771348),(1212,141304223498304),(1213,141295566454848),(1214,1153060609405583580),(1215,1049431632984088724),(1216,869299742987010207),(1217,13208364209916567396422),(1218,990909030104211609),(1219,981897982156111924),(1220,3481969),(1221,107603142224867673034735684),(1222,3137889),(1223,210014103625815),(1224,103669669072943054303297556),(1225,1900775),(1226,2941271),(1227,1139532208941039644),(1228,3416405),(1229,2892117),(1230,1049444273005002792),(1231,240188780772721991280061104160),(1232,14130642861308592652320),(1233,210015110414430),(1234,3449173),(1235,115465033841591145481297942),(1236,9445872513898734166197),(1237,348491184375948869065804231690566371000388),(1238,262472003526792244406432153644),(1239,210015110414398),(1240,623979815102177205570130706585),(1241,210014908956737),(1242,563006585048629286),(1243,689132662241525788),(1244,13208364209916567142441),(1245,92919404109959),(1246,4612122915973311488029),(1247,1724939137671037008),(1248,1153060608666992819),(1249,1720443784045273175),(1250,9297848145814540156980),(1252,262470492037476332793191841836),(1253,2097367),(1254,1013429776952729733),(1255,103366240968851),(1256,117110606307475),(1257,120960709206164),(1258,309517050155985987236996186153),(1259,77380587498732848208527522),(1260,37782510954696409239257119),(1261,1035914782559625239),(1263,30528956027999236383219794),(1264,9297920205609078169724),(1265,19275915559573569796066474858350149652),(1266,33551491928950896100589612),(1267,103366240018453),(1268,3514709),(1269,9297843613625530097688),(1270,127554691555464),(1271,547204559681291156210543935508),(1272,1013428126947205270),(1273,3383655),(1274,1044952223686361241),(1275,210013231210558),(1276,4259864300668569554370544349796914875236270086),(1277,17181745321),(1278,31435650392710207122964488),(1279,8560329678483520290951),(1280,262468981064678267941168398340),(1281,15237433991633413062678),(1282,12618036865563303231507),(1283,8560158541147924643976),(1284,99516339658888),(1285,689133764974657566),(1286,7822108621017824526366),(1287,1153060605781213341),(1288,8486263457566811160592),(1289,1134986279256858705),(1291,106389051217826614903808017),(1292,117659019165749),(1293,92919001432209),(1294,1135023662652203097),(1295,954862083559333940),(1296,954846690396545048),(1297,140754468479157),(1298,86321931550853),(1299,105563317248024),(1300,1720435536634175550),(1301,3449175),(1302,3137879),(1304,3449161),(1305,257520848090887017343499141128),(1306,1720443784515035223),(1307,4058752123909970575408),(1308,257520848017082022251299340296),(1309,9298203974172413624516),(1310,9298226493818341236872),(1311,1139514621721690274),(1312,2535603292888878138225496202870864),(1313,4612208487667383910460),(1314,13023964333070359429180),(1315,2535603292888472287334577115463712),(1316,1135032458745126981),(1317,1657385142991986736),(1318,2793801),(1319,210021687181415),(1320,1008926177124515936),(1321,107598678058756990325923876),(1322,36875816589985437895344160),(1323,68916889132202542184505492),(1324,12617996332616766398486),(1325,1032479775533247790653750550596),(1326,105563317149720),(1327,141304157438017),(1328,9445602257235269116061),(1329,14130642861308592717904),(1330,4612122918174683955231),(1331,869298644079460514),(1332,3514711),(1333,103366241001619),(1334,869298643609600157),(1335,208915598712924),(1336,102762273731957281459183645),(1337,17181769959),(1338,9445602257235940229279),(1339,11208433799),(1340,14020088513050675290204),(1341,1026926273861558336),(1342,12617996333166656921670),(1343,68916889244808477129744541),(1344,2535603292888472296343975930331168),(1345,119687567288493311217205314),(1346,3514697),(1347,1139516821281816738),(1348,262470492295739758674184388614),(1349,9445602264933125603473),(1350,810733705034899477),(1351,3121493),(1352,117658348167263),(1353,1026919676791791668),(1354,4612140935321770958889),(1355,3547447),(1356,15369691305),(1357,1026919679476473908),(1358,74357461319992922929938566),(1359,12101501009900530376712),(1360,116010624778388),(1361,309521886043754414385807376404),(1362,1293584796095274439614377293109995611846246428),(1363,869296994543485073),(1364,8412697199442405212308),(1365,59157542297214160414181783057531052100),(1366,3023201),(1367,70126147164364328347664516),(1368,13023869738784070877252),(1369,257520848017082022251433852960),(1370,3726679202636424069152),(1371,12101519024300046811206),(1372,87421443252359),(1373,1026940575633998021),(1374,9445602249538486378641),(1375,12886376473),(1376,139104731594945),(1377,107598678058758090038738980),(1378,3481929),(1379,16980443361),(1380,2353017032151269475623089549246472),(1381,126458065182804),(1382,67707446875808692857569416),(1384,864776896871931929),(1385,1540284404713824326),(1386,138549740404761),(1387,117659019165721),(1389,954849988931477588),(1390,117112081981461),(1391,76168193389470842753155196),(1392,8560320698775009263749),(1393,4612208486567536721951),(1394,117661570228361),(1395,1108003719926767639),(1396,936845489248256009),(1397,240188780625143531241661005846),(1398,1031445275242299525),(1399,117110606307481),(1400,1711436585126035516),(1402,20771540451175390903205337789456744468),(1403,7674534665130284777605),(1405,138551351017525),(1406,10268860552),(1407,66797431642251958597894164),(1408,8412724172654274863189),(1409,2535558722513623052041774440882196),(1410,14020088513050674896941),(1411,84122706026505),(1412,1900759),(1413,11806208975238779371537),(1414,2535603292888878097688151082835997),(1415,117659019165761),(1416,4612172464368661545008),(1417,1044961022799618212),(1418,118211795779732),(1419,2924887),(1420,16040648878),(1421,37782178872765186920652825),(1422,4612235505416387600413),(1423,26599578134324323012624415),(1425,210015110357054),(1427,9445602263832808669343),(1428,92369178066968),(1429,102763306875727298473205780),(1430,12544348967910376710169),(1431,4624944053267299324217251208593432),(1432,1153060608197230773),(1433,1153060604975915181),(1434,12101532540046932475912),(1436,37782178872765186920652820),(1437,210014909030494),(1438,309517956961044677848063270956),(1439,37783211899442163177742365),(1440,3137893),(1441,1035947774888738918),(1442,4612181471567312191536),(1443,3137895),(1444,16510623937),(1445,127008962560166),(1446,92919001415825),(1447,15101255873),(1448,13171538285660035973180),(1449,1135024764445753439),(1450,135802303979668),(1451,16980558017),(1452,881516070503235678486193799188),(1453,2535571103424878000936832075251758),(1454,87421443276947),(1455,287230502265566441726428758036),(1456,107599010154195162094927908),(1457,8264848494286016135264),(1458,77378373736312819101745311),(1459,102762421305909871135719444),(1460,841868142569722708600786780180),(1461,196825936879717),(1462,2231322579062941979623303044972566),(1463,1843368),(1464,3481957),(1465,1612345298226176038),(1466,77380587377136207488368799),(1467,9445872482559229968543),(1468,9335065917327406284959),(1469,1540282755446382623),(1470,12654934857309208739848),(1471,9335065917328681509033),(1472,563005484463259684),(1473,35062649212482430412439572),(1474,6494042136800291659911),(1475,13208620918393929523298),(1476,210013633888318),(1477,1607845547359404080),(1478,10268885125),(1479,105565196386345),(1480,99517748945029),(1481,210015110225951),(1482,1657384043479957521),(1483,463922444504645670),(1484,3800425643785635282966),(1485,13208364209916567281702),(1486,4612077878328575647773),(1487,15571099841),(1488,8458230324885248585012813404741700),(1489,477901076671890490673880834183),(1490,810734800184180759),(1491,9445872513899271299292),(1493,68010305438936717872816274),(1495,67963677590997754188706848728603107334),(1496,210014908694575),(1497,3791296844209622495495210641335163622158409734),(1498,1892581),(1499,257522661479598424339130122248),(1501,14130629347210840129558),(1502,2097383),(1503,7121294490099581730973),(1504,31133566493744192045760534),(1505,103366241058837),(1506,959382182505652377),(1507,114852565098911130903347229),(1508,15101075561),(1509,309521886338974385955760898096),(1510,124807187701924),(1511,38218955984923233087393071815438270486),(1512,12101532535097787555848),(1513,124806717800596),(1514,968391031027835033),(1516,68725315903519),(1517,37783211994028202860871728),(1518,37783211994028202860609553),(1519,8449626707038779580580),(1520,140750440882237),(1521,1031423832416747653),(1522,13208364209916567396390),(1523,117658348609669),(1524,1589831148581290032),(1525,8264843990133075779605),(1526,684626311486185496),(1527,1139540462862303411),(1528,1134986279256465449),(1529,1540282755446382614),(1530,188573157204038),(1531,1139534415078768788),(1532,13208364209916567396393),(1533,1049437680566059060),(1534,102763306749625409194074141),(1535,959382179284066437),(1536,959382179619700869),(1537,135803981471877),(1538,4612181471567311872017),(1539,12618036868861905264722),(1540,37782178872765186920849437),(1541,968373436358566035),(1542,10268868743),(1543,3579078226249960112160),(1544,102764192319443386287931460),(1545,102762974748767778006278212),(1546,125358017388709),(1547,2352999702804366491168060356165652),(1548,210014103674911),(1550,990909030104211613),(1552,990909030104211589),(1553,981897982156210240),(1554,1657454962383061072),(1555,4612154449418181394470),(1556,107599010154195162095173700),(1557,4649863282525982819374847845489714912513114118),(1558,208915598712892),(1559,99516741582876),(1561,17181761705),(1562,14020088509750529450013),(1563,210014908588079),(1564,14094343895592999829556),(1565,13134604256868827963428),(1566,1139542110049312935),(1567,120960709206212),(1568,869298644079050780),(1569,107598678076773038438522948),(1570,309520072396752559362133205021),(1571,15680349512982579429444),(1572,13134644787616005505101),(1576,76170185763930494244798588),(1577,8117535783463230546077),(1578,118207567093831),(1580,13134604256868827963460),(1581,210014103388219),(1583,981902380337037398),(1584,257520848090868998546137546760),(1585,1711471770639171676),(1586,99135754586078869486370821),(1587,115154464449364470646194244),(1591,1026937827122905220),(1593,1134993975838253151),(1597,2941239),(1598,14942340134597927993410),(1600,15385107033861393260612),(1601,12617949347),(1602,9076838533990616055943),(1603,869294244891959444),(1604,309520072655047513739186864208),(1605,126034796825896133218549828),(1606,106115020120092),(1607,14020088509751603462235),(1608,74357498236005667501834374),(1609,13023815695588877959188),(1610,959382182505652371),(1612,2352999702804366491168061698342932),(1615,36876296218843253006073888),(1621,4501491999926404235344),(1622,2535603292888878138225495933952025),(1623,115465033810065948089704470),(1625,272378244293176370685601513504),(1626,37783211994028203599167568),(1627,37783211976013255199653968),(1628,14130755463394307489842),(1629,16980558049),(1630,1724947384947744828),(1631,524940984517692547101650657412),(1632,12544240884268300673106),(1634,707149264204210309),(1635,129757876101316),(1637,127008962543725),(1638,1108003720128938134),(1642,15973802213),(1643,17181761765),(1646,16980304065),(1647,1585320401457348696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693879 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8bc1aa81f905e1 0x30c0eb8885102e 0x120c37a86fb0046 0x10944d286b707c2) (w 0x13ec2748a971292 0x1f643e687d309fe 0x19b45c087d10476 0x8e1cc865308c2)) (q (w 0x20ac0fcc2fb12f5 0xc6415880230477 0x8a2011c2e305be 0x23c1ed428d83e2) (w 0x75c34f801f0c06 0x1bcc1288573114a 0x1f442c184fb09d2 0x17ac5b08a791262))) (q (q (w 0x8ec1cc86530cda 0x2b145b887d7084a 0x1d543ad89e912ca 0x81423083990906) (w 0x174453980250162 0x81401180bf0ca6 0x16742aa80250162 0x7fc2e88a730d5a)) (q (w 0x23e17d88d48047 0x1ab401181d79046 0x940ff85d114e6 0x40e32981028047) (w 0x181443889950ea5 0x7fe41089190212 0x15d41d9860512ad 0x14bc415892d0212)))) (q (q (q (w 0x7fe23081ff126e 0x7fc11dcb01124d 0x8c0ffc6670ba2 0x17ac3e44023804a) (w 0x27a43eb875b16e2 0x194c23083990906 0x1074053892c883b 0x2fc10e83190cb2)) (q (w 0x1076011863f05be 0x120c19e82fb14f5 0x1d8c27f89991086 0x193c08488710dae) (w 0x118449388231242 0x87416f841d017e 0x94011863f0cb2 0x107606a88248047))) (q (q (w 0x27a435b8baf07c1 0x13ec2748949084a 0x2d84361878d0f2a 0xe643298461083a) (w 0x1ebc61b86188847 0x13a43c189ad12ca 0xc943c6894109f6 0x2d843618355063a)) (q (w 0x118440b85eb1702 0xc9633683990ca6 0x109435b80c307c1 0x1e3427d84e91292) (w 0x194c2308b610d86 0x2bd4192c3250732 0x108c2e88a730d5a 0x194c01280b108c2))))) (q (q (q (q (w 0x7e453944238732 0x4243a6892d0ba2 0x72c01284231056 0x2bd2211c5550046) (w 0x28b44ad44758ca6 0x214047455f90e2 0x218405f80c91086 0x1ab404740858eba)) (q (w 0x16c647b892114e6 0x18cc1ac814f0159 0x1b8c3a28b231512 0x231c4ae87e50906) (w 0x13a429d81f71332 0x1d8c3b38a6909fe 0x181415f812f0ed6 0x2142d888710dae))) (q (q (w 0x193c230866d0eba 0x108c49388230212 0x8c0e180250162 0xcf417d88d6810b) (w 0x2fc0648b55108a 0x229437d8274815b 0x14dc2fb85f507c2 0x65452c8589075e)) (q (w 0x25244b28b710d6e 0x1d543ad8633152e 0x2b424189e30ebe 0x1074084874d0cda) (w 0x19640e580b108c2 0x1d32056c3990ca6 0x2b4415892d0212 0x8140ff86590396)))) (q (q (q (w 0x8ec01280850046 0xd2c4d54023810a 0x235c19f8b7e810b 0x1a9c619882505f6) (w 0x1adc51484fc815b 0x266453487e31982 0x1bb43cd87a112ba 0xecc23083550c0a)) (q (w 0xd2c40b880b018a 0x118405f89ab067e 0x2c405686a70732 0x1d4c30b83d4818b) (w 0x1d6c4f98ac5029f 0x31424181030eaa 0x15d41cc865308c2 0x31601280ad0766))) (q (q (w 0x2fc2f4840d05bd 0x26644a084830b06 0x10843b181cb09c2 0x31408481950e9a) (w 0x1a9c05685750766 0xe64329802508c2 0x32c1da80c0815b 0x120c1ea82c509de)) (q (w 0x26645628cc11826 0x113c49f87630ece 0x246441281090a5e 0x3061cc865308c2) (w 0xb24227816f1549 0x118441080a70252 0x3161d983990ca6 0x2b144ae814f0b05)))))) (q (q (q (q (q (w 0x6543b187671282 0x3042ba83b3018a 0x11841cc80ad0006 0x8c33d80250162) (w 0x5344aa40ad8ca6 0x316125861c8183 0x2fc06480c11085 0x23e3f9808e8183)) (q (w 0x19ac5cc86050209 0x21c453487e5011e 0x4243538c331242 0x30cc49086d709c2) (w 0x23e06084610d4e 0x1a9c61986051241 0x257404786270e8a 0x30cc49088710ece))) (q (q (w 0x23e08484610d4e 0xecc15f862b12ad 0xc490852f0c0a 0x208c084808f122e) (w 0x8e0128023015a 0x165c2ca80390371 0x18ec31f82df004b 0x23e0f086670073)) (q (w 0x8e23c80230ba6 0x1c7a056c78d02a1 0x316a060c3bb03ee 0x32e33a82b71972) (w 0x28fc61e827f044d 0x4165e982e30e3a 0x4a630481f50b49 0x8a0a6c5f116b5)))) (q (q (q (w 0x2fc0a1414f896e 0x22bc0818051032b 0x118446188770aea 0x1ef20dcca931182) (w 0x4f409d81ff8226 0x1ac0bc423b86e2 0x35c23a87bd0396 0x20d41b8823b017e)) (q (w 0x22d45ec8c4510a6 0x17ac0dc85d1173e 0x23043278461117e 0x53c40a89371526) (w 0x174408088c282f3 0xccc58d88348203 0x22844c0837b0632 0xbec45a86ad054a))) (q (q (w 0x214c4378461045a 0x2df443841b98eba 0xa3211dc8c310ee 0x11843a68bc10396) (w 0x1ab419284748497 0x92c0e588c31866 0x40409280b10372 0x1184464864f0212)) (q (w 0x1ab455f4101829e 0x404028823b1866 0x2a4c0bc8109117e 0x11840a788c91182) (w 0x4060a788c9126e 0x2a244cc8c110279 0x1f7c07e810b021e 0x2c8c2af853b0a6e))))) (q (q (q (q (w 0x21dc3368355055a 0x2e7c5da88b51186 0x5e62e9864f08c2 0x5e40dcc937117d) (w 0x40446480b1102a 0x5e617d8101829e 0x29843fa828f0115 0x26645968835157a)) (q (w 0x30cc46188710ec6 0x214c0bc88b50d5a 0x232443784610eba 0x6e40a781010212) (w 0x11f2045c14f1192 0x1d5c23e41018fb6 0x2a4c37684e10ca6 0x18e42e98ba71182))) (q (q (w 0x230c2308cbb0cd2 0x5e63538c3310ee 0x2f3c1ea86170b05 0x230454986530aea) (w 0x6e643b88c308c2 0x22a11dc8a30e89 0x27e2125c14f02f2 0x113c1aa8ab7076a)) (q (w 0x6e461986a9116a 0x250456287e51982 0x1d9c5348a971332 0x118449f876b0ec6) (w 0x230404580b1040a 0x53c12588bf0a5e 0x3304162883a8373 0x1d9c35d8999158a)))) (q (q (q (w 0x24cc5db801f0ec6 0x1fd200fc46101aa 0x740ac8c61036a 0x18ac1ff40d5817e) (w 0x26cc118822f03a6 0x25dc3aa89650f06 0x194c41d86bb01aa 0x43c08580fd1526)) (q (w 0x113c27183110372 0x22fc27783550a5e 0x2c40a788c10496 0x1cec16240d588c2) (w 0x3544ef41d3884a 0x30cc35488b503a6 0x42c087801f1186 0x2c4230852f0372))) (q (q (w 0x205412588bf0116 0x7e0a78a931182 0x138c66a86030f4d 0xf54100887709de) (w 0x252456289890eee 0x74c227857d0ece 0x10e421e836481ab 0x7f43548615045f)) (q (w 0x2d2c66a8c3310a6 0xeb443b80fd021a 0x7f62978ad3127e 0x3092118c23b1185) (w 0x8ee66a8cc70c06 0xe4c61c862b0462 0x3544ae89890fca 0x14bc0fe876714d2))))))) (q (q (q (q (q (q (w 0x7c227867b0162 0x53c12588bf0116 0x7c08481b8803f 0x194c1eb847c81ab) (w 0x20d41a288b48373 0x1384279869705f6 0x2d7c061844483fb 0x18940fb81fd0aba)) (q (w 0x228c61c85e7131e 0x1ddc3f288c30c72 0x29a4619866312ba 0x296435487671292) (w 0x3542e9852f157e 0x92c45f801f0212 0x12dc0a780b10116 0x22e1d48a3a803f))) (q (q (w 0x29a44ae87e512e5 0x14ec307849f0ece 0xe433140d58772 0x18da0a7c5d303c2) (w 0x39404241fd97ce 0x4061cc8100810b 0x1a541bd85fd1301 0x2132125cb750463)) (q (w 0x21c43a687631332 0xe6425b865708c2 0xb1c2c342758aea 0x26644a0874f0906) (w 0xbcc00f427f8cae 0xb1e1488618851b 0x255a188c11715bd 0x102192c53b0772)))) (q (q (q (w 0x18ec2cb4333876a 0xed639e8ab686cb 0x542059c0b317c9 0x252c49f43bb8396) (w 0x1ad441d8a83058a 0x13bc06380d30002 0x8a413c8202818f 0xdc442040d3845a)) (q (w 0x1e0406b88368407 0x2c744204279963a 0x2c14452869e858b 0x14dc3e685570fca) (w 0x2743b18a690a76 0x181443882bf0766 0xf5e336865708c2 0x1a7a206c32b1671))) (q (q (w 0x27cc4b285a905de 0x42c54484830eaa 0xecc1eb853b0a6e 0x195c2308605057e) (w 0x2fc206441d8cda 0x1c41b88143106e 0x215408b81130f02 0x103623086ad0eba)) (q (w 0x1eac3368b1d0405 0x1d7442f81170226 0x80e00f828d081a 0x1c403582790279) (w 0x9e6356866d0282 0x2ecc3428c470eb5 0x42c0878a89083a 0xecc1eb853b0a6e))))) (q (q (q (q (w 0x2c432b8461057e 0x1ac5b1440d8cda 0x2c744208141027a 0xa3410182790cda) (w 0xb0455f4203803e 0x2722211c81704f3 0x205a23ac4fb09d2 0x7c16086ad157e)) (q (w 0x199a27ec203051a 0xbdc41045578ba6 0x80c00f84fd0abf 0xf6a101c28d12f6) (w 0x7a27ec0511512 0x185c55145878596 0x13c4230866d146a 0x26644b287790aba))) (q (q (w 0x80a2d8c4810eaa 0x16c2165c01f0596 0x332a2d8c4f108c2 0x133a2fac61b0726) (w 0x74c59a83d5007e 0x26642308a49124e 0x113c3b38ac50ec6 0x133e315870083a7)) (q (w 0x14bc15f83b31266 0x19d41f745fd8c0a 0x1a74127826f0bf2 0x180c2778a4b0c36) (w 0x1f942be8cd50402 0x29a40e989890eee 0x113c29787671292 0x74e23085fd125a)))) (q (q (q (w 0x2cd42b18059036d 0x1d6c4cc8ac50ef2 0x1bc400086bb0906 0x13bc271883b1226) (w 0x2c432b846109e6 0x11f20dbc3af089e 0x15743bc89990aee 0x42c08683af036e)) (q (w 0x74c49f849f0d6e 0x195c230844f0bfa 0x74e159852f0162 0x80c146801f0596) (w 0x9be29785b08407 0x12dc00f82f70405 0x108433e85828407 0x195c2ba839904ea))) (q (q (w 0x118443887631282 0x12044cd855c8597 0x40c58388ae87df 0xecc165857501fa) (w 0x267446b8a7b0bd6 0x205c33485d10ba6 0x195c1028461051a 0x7c57d8203003e)) (q (w 0x1d4a277c01f04f2 0x174c33145778c0a 0x2c9c5df8a608b63 0x99430cc8450c13) (w 0x195c230866d161a 0x2e7a132c5eb111e 0x182442f46378ba2 0x221c32b8bd90fd6)))))) (q (q (q (q (q (w 0xcac3e08b028d0b 0x18dc34246b789fe 0x144564426584ca 0x18de09e8141017e) (w 0xacc1d984610781 0xe6432b84610c6e 0x99416580fd0766 0x9962778203003e)) (q (w 0x992165ca6d06fd 0x7141134265926e 0x196454e43c18386 0xf5c07e840c8d0b) (w 0x174c47b8823081b 0x2462364c0b1003e 0x1882206cb9f081a 0xa3c3f488c70f5e))) (q (q (w 0x298455e841d0002 0x2c741eb880b021e 0x2f64302880d057e 0x30cc2068811104a) (w 0x99405886570d92 0x19b400f820309de 0x80e00f82f70b0e 0x1e8407e8a6910e1)) (q (w 0x29241d985770c6e 0x17442e9892d124e 0x247a132c461173e 0x195c415826503a6) (w 0x80c2778369003e 0x74e25b801f05ee 0x91a101cb471711 0x16d2132c2a70542)))) (q (q (q (w 0xfc1ea42a7878a 0x20ea01fc0c707be 0xd5c5c440c78002 0x7c179897a87af) (w 0x14bc206c1d30cf6 0x80423d803e883b 0xc412403f889e 0x31c23e447b8bfa)) (q (w 0x2b14058803e818f 0x10344a487770ece 0xfe00f841d127e 0x13be08981170f01) (w 0x113c2fe823b11ad 0xfc241839316d2 0x1d9c4cc898905e6 0x195c230893f0ec6))) (q (q (w 0x107420681d30d52 0x2c6466a403f803e 0x2ac44b87768477 0x3e441d82010592) (w 0x1fdc22a813900a2 0x118405f800102b2 0xacc058840d0cae 0x205c08780fd003e)) (q (w 0x74c354803f051a 0x29f40db82008003 0x1d544cc89490ef2 0x10943d6861a81f3) (w 0x331c54486030bd2 0x2da41c984e319aa 0x235c07c84830902 0x195c230844f0bfa))))) (q (q (q (q (w 0x42c14680010162 0x7c01f810d021e 0x107420681d30d52 0x127a000c01f05ee) (w 0x18141d982ad099e 0x26644a081b8807f 0x21c413a87630cd6 0x3e62ba839908c2)) (q (w 0x250413f866b0371 0x185c4c141599332 0x56439e879b156e 0x6de1cc85750206) (w 0x3f439e84290271 0x15d41cc80f902b2 0x158a0acc3b308c2 0x245a0dcc61b155a))) (q (q (w 0x105a0e9c5b11976 0x11842fe42758a3a 0xaac26e880484ff 0x1ddc5388845141e) (w 0x12843b189491332 0x2ddc4ed88630a62 0x118413f88d7111e 0x9fe0008c33003e)) (q (w 0x14bc0868bbb1831 0x10364c0837a8593 0x1d8c27581471855 0x2e0c06080d50ed6) (w 0x306086835f12da 0x16c431c824b101a 0x202c54680a71046 0x7c32b82c108c2)))) (q (q (q (w 0x20941d988110162 0x2282053c0011866 0xd14417837f0cee 0x205c41080a701ab) (w 0x29e000827f1022 0x3e41cc80fd0c6d 0x3e61d9865708c2 0x3440868aff174d)) (q (w 0x74c42188610c72 0x3e632b80f9122e 0x2c44580fb02b1 0x11e407c8b77002a) (w 0x30442f40f98582 0x221c4208b7701a2 0x118407c85d3173e 0x2c400f86570002))) (q (q (w 0x6dc4ce40c18766 0x30441b80d10cd2 0xecc053820508c2 0x29e00f800104fe) (w 0x1d9c2f489890c3d 0x25b422986050d2a 0x228442f88010cee 0xd141d98b7701aa)) (q (w 0x30650782ab051e 0x221c65d8639105d 0x2e9a060c3450182 0x32ec31c86690ba6) (w 0x59406088d302ce 0x29e000827f014e 0x2e9c29e80d113dd 0x18e44ed8863108a)))))))) (q (q (q (q (q (q (q (w 0x32ec5bc80d50ba6 0x235c48c888f0cd2 0x30cc00f8657014e 0x7c17b827f0002) (w 0x30617a8028814f 0x2a9c65f40d5814e 0xd0c19a834514ea 0x51e13d89d681f3)) (q (w 0x8ba0acc345105d 0x153c5a541658c26 0x185414282890516 0x6de10a882082cf) (w 0x12020aec15d0ab9 0x20520e9c46112b2 0x2d545ab422f9446 0x9fe40a824b867e))) (q (q (w 0x20d220bc46113bd 0x105c27084f304ce 0xb72133c8bf1182 0x99c44882e304c2) (w 0x16344e042619976 0x22fa133c2e305ba 0x173413388c30bfa 0x32ec331846104c2)) (q (w 0x22fc20b88c084c3 0x17342fe88c284cf 0x20d445f84f304ce 0x32ec1308345067e) (w 0x2e62130c4610cc6 0x227446181f30dee 0x19642308b5504cf 0xcfc133441d84c2)))) (q (q (q (w 0x9fc1308659083a 0xae4461426188c2 0x104c4608a93113a 0x2e641188ba484cf) (w 0x227443788c303e6 0x1a5c27082671662 0x2d5c32c863908c2 0x50407c88528463)) (q (w 0x2e6407e810d171a 0x227443788c303e6 0x2d5c32c8231067e 0x118423c8261045e) (w 0x20da07cc0d5014e 0x29ec20b808509e6 0x17f446b85cd11aa 0x32ec469866308c2))) (q (q (w 0x14ec29b84fc810b 0x2a14534849f0282 0x1e8407e810f0216 0x18140f989b916da) (w 0x21432c88d70766 0x3e440b889f116a 0x2c4053846101aa 0x3560b28166810b)) (q (w 0x74a07cc2f5113d 0x59632b80d109e6 0x21435480f91169 0x39452b40f9814e) (w 0x13842798881106e 0x1aa45da88d5082e 0x17f446b416792f2 0x205c23080f902ce))))) (q (q (q (q (w 0x2144bc80a70d52 0x3e617e8028810b 0x2a22042c085014e 0x17f449440a78706) (w 0x248c1cc810282cf 0x2145ab88d88207 0x169417786a483a7 0x1d8c3cd87df0942)) (q (w 0x98632b858a845f 0x194c49181e10461 0xb7410e80bf0902 0x138419f89990c7e) (w 0x177413088c51352 0x1aa431c84610bbe 0x177c230852f045e 0x196449485dd0bb6))) (q (q (w 0x1204270856c8463 0x24ac11787550a4e 0x195c159826101a2 0x17742ed85df08c2) (w 0x60459888fa845f 0x23140c0c33f0d52 0x246c0ac8847045e 0x18e432c89290462)) (q (w 0x225446c86a903a6 0x16dc5604085810a 0x172c44f4159810a 0x235a0e9c003010a) (w 0x2140e9822f8b7e 0x1aa416a415982b2 0x16fc04241d3810a 0x5640e9865911ae)))) (q (q (q (w 0x56604a8246810b 0x8aa0e9c04d0b65 0x1572118c9ed1142 0x25942f342678ef2) (w 0x1ec03c427f93e6 0xbe4042407982ea 0x2e2c0a8407b8052 0x35606a8cd482eb)) (q (w 0xae634984090fb9 0x11da03fc0e300fd 0xa9a05dc0bb09b6 0x25604c80950516) (w 0x32ea04cc0e71071 0x171443e428b8cb6 0xb561c38a00854f 0x73a1b5c5b906d5))) (q (q (w 0x194458241cf8ca6 0x105e3268b608707 0x108220ec64d14f1 0x14d426e4421896e) (w 0x25e00780968853 0x53223bc6511619 0x176410d414d8bb2 0x25614180948437)) (q (w 0x2c0a002c66d0009 0x16fc15f428381a2 0xad61a582b4857f 0x32a01fc5bf007d) (w 0x16e40ba40cb86b2 0x82e2dd820a82eb 0x29aa1ffcc3b07fd 0x192424744cf8696)))))) (q (q (q (q (q (w 0xd2c079851b05ba 0x103c050866889b7 0x143c349863d091a 0x28635386650c72) (w 0x25a27ec5bb0ea5 0x35c0bf409787da 0x147625d85fc82ff 0x2d9a082c5d10209)) (q (w 0x17402045778732 0xbcc04240418892 0x17642ee810280bb 0x31641464103851a) (w 0x16dc2e981028b0f 0x17142c3410388c2 0x194c2bb875b16e2 0x161e04284610732))) (q (q (w 0x23022c5c5bf1049 0x3f406a458d85e6 0x214c3f08a2b17e6 0x335430182c90d46) (w 0x163417988c301ab 0xda423084970a5e 0xbcc45f458d86aa 0x161c04285bf0b1a)) (q (w 0x1f7c281458d80f6 0x231448d82610a5e 0x163414685df0bba 0x2b1c03d808508c2) (w 0x140e042807b0206 0x16fc2c6c0031241 0x23c2c38923051a 0x40e042810308f2)))) (q (q (q (w 0x140a2c3c2fb1045 0xdfa081c07b0206 0x26e212dc69504b6 0x12dc081450393e6) (w 0xc7e21a831e8207 0x172c1ea804107b5 0xf6e33989c88083 0x17f60d781b31015)) (q (w 0x1ea309c2f90051 0x344422407b896e 0x187e17d88148c2f 0x171446180d51181) (w 0x7c29783550b7e 0x125c02e88bf118a 0x2141b4807b08c2 0xa344cb8ba680bb))) (q (q (w 0x16dc2e9863901a2 0x1a9c3348cbb02f2 0x40c042805d0aaa 0x11ea02ec4b700f6) (w 0xd2c2e28beb05f6 0x23c333858716aa 0x21408180bf08c2 0x35603d805d08f2)) (q (w 0x16dc01181671235 0xb04230800301aa 0x41206ac07b00ba 0x24a44238659126a) (w 0x16342e289470046 0x2fc48e82c108c2 0x11e424b808f0206 0x1ec02e808501aa))))) (q (q (q (q (w 0x2141aa84610ff2 0x245c2e2801e8047 0x11e404780231236 0x8e03d805d0582) (w 0xecc329839907d1 0x246c4948923089e 0x174c14685d90bba 0x1ec01185b70ba2)) (q (w 0x23e5638023810a 0x194c1cc8c810f35 0x176c494892309fa 0x30cc04785b7051a) (w 0x21401186a7029e 0x12dc03d805d08f2 0xa5414887068047 0x1ee08b81fe80bb))) (q (q (w 0x1252042cbe90ac5 0x144c3f8408f806e 0x51c1bf40d58a0e 0x9ec123410386f6) (w 0x51e224861a820b 0x51a0b3c6a91865 0x51e4c783e10bda 0x21ec23382a70e91)) (q (w 0x14bc21281798942 0x10141d541ff9292 0x11ee0b38abe880b 0x11ec17b82fd1139) (w 0x11ec513881488f7 0x59c17a88128b1b 0x11ee23d88150b1a 0xfd400980170715)))) (q (q (q (w 0x124a2c6c3a70746 0x3455d8017071e 0xcca249c3f50026 0xcce1ef83dd072e) (w 0xd141cbc6ab0205 0x2bdc21d856a8bb7 0xd41d389cd0926 0x123c2368495074a)) (q (w 0x36c07587aa874b 0x236046809e8877 0x234a249c3ab0b55 0x974334456b85e6) (w 0x8d411c836684bb 0x177617a886a86cf 0xb6a31bc1f316e5 0x19de0e181c7067e))) (q (q (w 0x124e28782a90925 0x2361f880670119 0x129a34bc0af01ed 0x124a352c6a50c5a) (w 0x143c15c84070c82 0x143c26c8bf68573 0xfd61fa838e8927 0x136642281a91049)) (q (w 0x127a320c0f31015 0xfa1c3c385070e 0x9fa01fc2bf0c5a 0x320c437427f83e6) (w 0x29fc12f8182857f 0x127e073884484bf 0x5e2364c2ab0449 0x42c3ac4179875e))))))) (q (q (q (q (q (q (w 0xf5401083a08daf 0x126c2d1402187ba 0x11ec41243a18c62 0x1136226861a8dc7) (w 0x1e2a375c67710dd 0x16c63246f181ea 0x27417785a88de7 0xaac1bb42ef93e6)) (q (w 0x5e60bc84a48deb 0x166237bc06b0f55 0xfc46b46f9874e 0x1bee4bc86a90a5e) (w 0x19a437d84bb12f1 0xfa37dc5d50c26 0x30440a47018a5e 0x1c2238fc02905fa))) (q (q (w 0x12ec38047218466 0x2d54347848e8e9b 0x1d4e07686670c7a 0x1ddc4a0810903fd) (w 0x31842b1839d0ef2 0x2f1405c8c1483ff 0x3b417182dd0c92 0x192418285c28eb3)) (q (w 0xd243478985092a 0x2e3c3a980ed0eb2 0xc1630986a9113e 0x136c568806303fd) (w 0x113c182847b102e 0x236429785cb0976 0x1aa444f88cb11aa 0x196433286130df6)))) (q (q (q (w 0x2d5c46941ff8df6 0x1bec32c861303fe 0xe6452d41ff8142 0x3d45f143058b8a) (w 0x11ee23584a88693 0x2a0237dc39918b1 0x15341e347538656 0x1d7e2568759895e)) (q (w 0x54427e81d113c9 0x1d8c3b3894112ba 0x19c4316866f0946 0xecc2f5864d0d02) (w 0x19be3e6878d1892 0x2ce1ae81f50165 0x1f3a338c53d16f5 0x171c2c442818502))) (q (q (w 0x1e0e17d88d08ed7 0x192e0e381c90c95 0x1f3e45d80231179 0x310a3ecc9411885) (w 0x1cf44a087db8732 0x1fa6011887e8fbb 0x8c3f847eb9106 0x1d40a147f198be)) (q (w 0x20be32285b48fe7 0x20e63b782f50f79 0x1a8a41dc6ab1395 0x1322426c5330c16) (w 0x130424344c98b7e 0x1f6c58b8c0690fb 0x1f82440c461096e 0x181458887df040e))))) (q (q (q (q (w 0x17ac3268575073e 0x8e411f82ae840f 0x1634286848c8473 0x7a45e98ae0847f) (w 0xcec1988b64855f 0x12a2286cb6f164e 0x12a22c6c63f0c92 0x62442c38d071e)) (q (w 0x13c427c877518a6 0x1ea42fc488d89c2 0x17445b745f98e0e 0x21ec23387488f53) (w 0x17c44a484250942 0x19b41008a410eee 0x15d43374891889e 0x29b41bd466f8b76))) (q (q (w 0x22860178a3c912f 0x16ca37bc0710ded 0x1faa457c1c50392 0x26c23f5c0a10516) (w 0x90c0e181c7046e 0x23ee17987bc918f 0x543c0867b118e 0x222a489c0110016)) (q (w 0x1b042b3491d8ba6 0x251c2b2888b0ef2 0x13cc0d7844f08be 0x64443864b0982) (w 0x1a3434780bf0e2a 0xb7c2eb828b0d16 0x71c00a89cb05b6 0x196c0e180110016)))) (q (q (q (w 0x71411d8b4a8acf 0x159c47d423b847a 0x543c089131136 0x1c522b3c0110016) (w 0x71c16f88c70046 0x159c44181c30022 0x1a2e17987808acf 0x2c00885670f7a)) (q (w 0x12ec5754567802a 0x2042360c3b3089e 0x4434245678ace 0x170a463c1c9038a) (w 0xf5247dc1c3038e 0xeaa20fc41f0762 0xedc2d449138172 0x1f741ef492b83ee))) (q (q (w 0x1dc422983990bd6 0x541e0869b0b6e 0x7140e180110016 0xf041118b088783) (w 0x226c02880730f7e 0x30432d8b570282 0x2044008800b002a 0x543c386570ace)) (q (w 0x20440058a0b0022 0x196c3ac86d88783 0x282c1e0877508d6 0x4400580150f0e) (w 0xf06427859d1022 0x1e823acc32b0031 0x1dc42f184530e86 0x2c1d985b70ba6)))))) (q (q (q (q (q (w 0x221a3a1c0150022 0x1d0c3eecb9f0e02 0x50402880730f7e 0x4400580150182) (w 0x159a3a1c5671022 0x138420e47dd8fba 0x21c444d82590c5a 0x254453487eb0a4e)) (q (w 0x1e6c3d0888712ae 0x178c38086050766 0x16dc2e987710aea 0x2c00a80c10fba) (w 0x1d0c07e85670022 0x15bc44343c18782 0xfa4293843f089e 0x15d42f583991102))) (q (q (w 0x16dc2e980010ee2 0x2c00a83b30fba 0x8c44d88950022 0x29923a1c6570182) (w 0x226c27887dd889e 0x213e2b3865b16ae 0x1440398bd10f7d 0x2206008800b002a)) (q (w 0x13ec02c805305a9 0x1efc2bb847f17a2 0x8940a182ab017e 0x1e5454289e91102) (w 0x1dc42f583990fb6 0x1ab45cf85b10b6e 0x7140e1884f110e 0x2d5c44d8657112a)))) (q (q (q (w 0x1d0c3c385670cb6 0x4400a800b0782 0x274a029c0c11022 0x20c427087870132) (w 0x226c4de87dd0e02 0x159c35686a9110e 0x4400587751022 0x2fd42524059802a)) (q (w 0x43429e83b30ee2 0x272c33488830ba6 0x5402980c100b2 0x14e1e080110016) (w 0x1d3c3f18499073d 0x19b42f1879b12ba 0x272c3c340598aea 0x174c3b880590133))) (q (q (w 0x226c32882b30bba 0x159c3568b9f0fd6 0xf0600a80110016 0x19e41f684d70241) (w 0x11ac32d864b16ae 0x130425d87750f0e 0x90c008800b002a 0x16741e088870933)) (q (w 0x81a029c0530ace 0x1e6444143c18b7a 0x21fc64686ad1396 0xb7c05f889b0b86) (w 0xafc18c81c3038e 0x159c029886f0dd6 0xf9c33c44d79022 0x196c2cc864b0c02))))) (q (q (q (q (w 0x1e1c1c9845f1116 0x258423f848100fa 0x8dc32e87d3134a 0x70c008800b002a) (w 0x193c121823d0392 0x130405f889b09fe 0x170c64682bf10fe 0x20442b386eb05be)) (q (w 0x70c029886f038e 0x32aa029c4d7110e 0x18ac2e985950bd2 0x260c2d1886b1116) (w 0x1f60e481c31372 0x1aa44e587011105 0x1f8c4d144d78ace 0x135c03e889b12ba))) (q (q (w 0x183c29984990b7e 0x16742b384410762 0x1f8c1cf407d80a6 0x221c3f5889b12ba) (w 0x2474435449980fa 0x135e2db89b91306 0x14fc3c38a0b0955 0x2c00a85270a76)) (q (w 0x126426b45bd8022 0x183c1d88567173e 0x4420c83c70b7a 0x14c03e88870b3a) (w 0xc8c15f40539022 0x70c589407d8632 0xbec2b343238392 0xc8c300449986d2)))) (q (q (q (w 0x2c6445743238b2a 0x196411e81c90e3a 0x135e38885b4847b 0x113c0e481c50cb2) (w 0x223c2f685b58b8a 0xecc1d787af0e92 0x21ec4a08467075a 0x21e40bc84a1094a)) (q (w 0x7fc3f445bd912a 0x2a7c21b8ae88bbb 0x1efc1d683c5085a 0x188c14782990b6a) (w 0x1dbc2ee889b0bd6 0x4400580150d0a 0x125c22781c9038a 0x1d9c4c48ac50afa))) (q (q (w 0x144364442d8b8a 0x6c41ee886b0f7e 0x1e2402983b30c6e 0x2c00a8563085a) (w 0x113c0e281c30022 0x2574562849910e6 0x17144a487770ece 0x4434281fe87bb)) (q (w 0x10b624b81c9038a 0x160c4a087af0b69 0x223c216889b0bd6 0x1dd41d683b3073a) (w 0x12942de86290c62 0x17141ee84a1127e 0x4400580150afa 0x21ac155869a873b))))))))) (q (q (q (q (q (q (q (q (w 0x1b040d882fd0f7e 0x5411d878900a6 0x7140e180110016 0xe74445849910e6) (w 0x70c11b8322873b 0x8ec2ee43238392 0x170c41c416782ce 0x4400581c3038e)) (q (w 0xc1413343dd802a 0xf7443f842d89e2 0x5411d88c70ee2 0x125c22780110016) (w 0x223c0b3889b1022 0x21cc1ce810900a6 0x1c8414e41678932 0x2cd40318052873b))) (q (q (w 0x174c1c987890ede 0xc8c2cc85b70b9a 0x2bc42f485eb1116 0x1de43bd89511462) (w 0x226c18c84f90aba 0x21bc3758c2f057e 0x70c008800b002a 0x1264439844f0392)) (q (w 0x10de2d8886a87bb 0x223a1eec2f707b9 0x223a252c053176a 0x16d62db85bf047a) (w 0x10b21eec3dd0949 0x324c2ae442d889e 0x1aa41a282ec8b7b 0xf9c269851e85db)))) (q (q (q (w 0x11ac1f3c64b0cf2 0x2d5c44d842d0eea 0x1e1c32d83dd0ee2 0x44005801502ce) (w 0x59e24c88730486 0x1e1c235865b07cd 0x4400580150a5e 0xa721eec1670486)) (q (w 0xfb433c44d38e1a 0x90c32d81210c96 0x14bc3c3823b08d6 0x44005801507ba) (w 0x316a1eec1670a4e 0x33743c3451f86b2 0x2c00a83dd0a5e 0x59c24c88730022))) (q (q (w 0x1e1c66e887287bb 0x170e00880150016 0x2adc30183d1111d 0x19b439e8971196a) (w 0x226c27883050bd6 0x14bc3c3865b0b86 0x126422781c9038a 0x1dc432985c502ce)) (q (w 0x21fc008800b002a 0x26243d3416787ba 0x196c0318436838b 0x5321e8c4a50d52) (w 0x174c435443786ba 0xf44252832300c6 0x174c031876e87a3 0x8c3c4832300a6))))) (q (q (q (q (w 0x541e888830476 0x126443980110016 0x18e0b383dd10fe 0x174c11dc2fd0edd) (w 0x7240e1859707a3 0x540058167094a 0x148400c41c98022 0xea459a82ed0e7a)) (q (w 0x18c1ee887f0726 0x16d424c8873094a 0x4400a800b02ce 0xf4419140198392) (w 0x540b384a50032 0xf9a00cc0110016 0x196c23584a516ae 0x12ec2b387750f0e))) (q (q (w 0x5400c84c70982 0x6612180110016 0x221a031c4e5191d 0x2620b3c019042a) (w 0x17443c48053097e 0x4400580150cd2 0x2c8c12888a48133 0x1f8c62481510d02)) (q (w 0xc9429b894112a2 0x4244ab879b12ba 0x181433680530aea 0x220c3c483b30bc6) (w 0x5433289cb0cb2 0x225443c80110016 0x226c32685eb0b8a 0x26400c88870fd6)))) (q (q (q (w 0x21ac00c88870d5a 0x2c00a877102ce 0x144424a40998022 0x7264fd8b6e82cf) (w 0xbb600c87eb110d 0xc8c1d4c5d316dd 0x6444382ed0647 0x1ea411e40998132)) (q (w 0xd3211ec019110e 0x8dc15f82df01e6 0x21bc12181c3038e 0x18720e1c2c10132) (w 0x16e4302866d12de 0x1e443ed41c78bd6 0x19b43e882378fa6 0x1e040e1887f00fa))) (q (q (w 0x8f43c485b90132 0x17ac008800b002a 0x1a2a03ec89b0c9a 0x4400580150132) (w 0x2c00a807d0f7a 0xc8c445400b8022 0x1fac00c88870016 0x15b2005c019110e)) (q (w 0x1cc4a240118a0a 0x6632d84a8802b 0x10b203ec11913e1 0xf242c140998982) (w 0x1bb42ba8cab0387 0x174c3b885eb0c9a 0x16ba11ec66d0b6e 0x2e2430187890ba2)))))) (q (q (q (q (q (w 0x2c1c683910d46 0xc11e87888487 0x1f8433389410f3a 0x32ec12187850fbe) (w 0x12bc08c855116de 0xbec4af838f071a 0x2c1f883eb07ca 0x62121c65b0a4e)) (q (w 0x90c005838f071a 0x237c4e4424386aa 0x125c1af8a0a857f 0xe3432d84ae85db) (w 0xbb6176800b071e 0x185214ec05f0539 0xa162d985af050a 0xe3414285d10475))) (q (q (w 0xbb43c5865b0722 0x8ea191c00b07d6 0x1f844a0879d047a 0x199c2938b3b0fbe) (w 0x2c1c7838d0952 0x1e2432d82ed0f16 0x32da11ec66d0646 0xc8e22785bf0ca6)) (q (w 0x308c354823d0f09 0xfc41f283eb0486 0x9fa11ec9cb0016 0x2d3c611427f8b82) (w 0xf941f883eb0486 0x2d5c3c2434d8016 0xf4443443c99276 0x1ef44468667083a)))) (q (q (q (w 0x2d5c3c2866d05ee 0x1e2c1e487df12a2 0xe341c584af1416 0x90c6118497071e) (w 0xd34528865b047a 0x2c1f883e507d6 0xfac1a68551030a 0x196c442800b07e2)) (q (w 0x149c442423d8016 0x2c32d823d0793 0xf46278855c847b 0x1de459a81330ac9) (w 0x113c27883050e7a 0x4ce1cc85c5098e 0x1dba1eec5110919 0x172c3c488690b9e))) (q (q (w 0xe2c1f885bf0b8a 0xf9e00583e507d6 0x1964216c5d10509 0xfac1c683910933) (w 0x174c51d44a58016 0x138420e88690b5f 0x181404e87cd091a 0xecc1c887850cda)) (q (w 0x42425f84a50f12 0x7c3ba8bc50f16 0xe3c1f382c10eda 0xfac11e8c5f0716) (w 0x16ce00583f107ca 0x16cc050870114a1 0x1e2c25f84a50f12 0x1db400f8775178a))))) (q (q (q (q (w 0xe2c1c783e70582 0xf941f5823d18be 0x1dba252c00b07e2 0x129411d45b3842a) (w 0xe2c1c78bc50f16 0x331c434423b8016 0x9122dac5e90bd6 0x85452842458c9e)) (q (w 0x1dc4230824509e2 0xe4432c8c910b9a 0x16d4252876f071a 0x12dc1c587f10f0a) (w 0x8f462f823b0eea 0x2c1f883e507d6 0x13c42d98a508b87 0x160c3ca89e908fa))) (q (q (w 0x1dc41cc85c30c56 0x19642da8c910b9a 0xf9c1c6838b0722 0x317c25b8461094a) (w 0x8f43f887850c9e 0x2c1f583e507e2 0x4ba1f3c23b0eea 0x142c072813d01fa)) (q (w 0x7cc3f8878509fe 0x12943b782fd12be 0x8ec3ba83e70f12 0xfac1f2823d18be) (w 0x1022d9c00b07e2 0x43c08580a70e82 0x14dc020c4b708c2 0x16cc01f812f0a76)))) (q (q (q (w 0xf9c3c483b303e6 0x1fc425b87850c9e 0x12943b7823b0eea 0x8f462f83810eda) (w 0x2c1f883e507d6 0x8f429b8c5e8217 0x2c1f283eb07e2 0x8f429d8c5e8477)) (q (w 0x2c1f283eb07e2 0x1db411d804087cf 0x42c3de86570702 0x8f462f83e70766) (w 0x2c1f883eb07ca 0x138412c868a8083 0x42c3de85270082 0xfc41f583e514a2))) (q (q (w 0x317c25b803f0016 0xfc41f283eb047a 0x88c53040418016 0x308c09e814101f6) (w 0x1dbc000828d0cd2 0x4344af88590082 0x11e4085876d0212 0x3f411e8c5f096e)) (q (w 0xfc41f283eb0b7e 0x18042cc40418016 0x16fc28e40fb83d6 0xfac11e8c5f08c2) (w 0x10400583f107ca 0x113c18283b48083 0x162416787c883d7 0x26644a089510aee))))))) (q (q (q (q (q (q (w 0x257a11dc3990cae 0xb3e05f80cd027a 0x1db417f828d0edd 0xf941f5823d18be) (w 0xbfe2e2800b07e2 0x1e5416789e90aed 0xb3e1cc85c50da2 0xb3c182c42d0edd)) (q (w 0x42c3de838d0722 0x196407e84b708c2 0x1e1402087890b6a 0xf9411e8c5f0046) (w 0x2c1f8838b07d6 0x21a42e68a3a859f 0xe440208789059e 0x8f462f80230716))) (q (q (w 0x2c1f883e507d6 0x95612a8bde8083 0x1ab41a787f914a1 0x8f462f82cb06ee) (w 0x2c1f883e507d6 0x95434582350682 0x1d8c4cc8bfd0a16 0x174c3c480fb10e2)) (q (w 0xe2c1c88a3b0b9a 0x12dc08587bd08c2 0x8f462f80230f0a 0x2c1f883e507d6) (w 0x2af42a940fb8082 0x1efc35684e104b2 0x1ecc52886c30a16 0xe6454a81cd0e2e)))) (q (q (q (w 0x1dc42f582ff1846 0x12dc011878501f6 0xfac11e8c5f08c2 0x1ef400583f107ca) (w 0x1e2432c83050216 0x17ac11d876310e2 0x10407d87710b8a 0x8c23084b70f0a)) (q (w 0x8f462f838d0722 0x2c1f883e507d6 0x1e22020c10b0f7a 0xb0c34040fb8932) (w 0x25044a8874f02a2 0x194433685e30f36 0x1e240e6c5750bd6 0xfc41f5823d18be))) (q (q (w 0x16bc3b8810b0f7a 0x2c1c583e50cf6 0xfac1c684990722 0x294211ac3910016) (w 0x1e24380823b8b56 0xe2c11a87850006 0xfac11e8c5f071e 0x1dd400583f107ca)) (q (w 0x7343b842358082 0xc3c285af0f12 0x8d425d8a510b56 0x317c1c7838b0722) (w 0xfc41f283eb047a 0x1dd408587bd0016 0xf743ac41cd8082 0x27cc528849d0cde))))) (q (q (q (q (w 0x1642f18725007e 0xe3c1c583810c0a 0xf941f5823d18be 0x42c3de800b07e2) (w 0x18a431a80410eea 0x1dc43c281cd0b8a 0x2c1c583e50b5e 0xe341c880fb0722)) (q (w 0x1e2202cc00b07d6 0x8f462f80030e9a 0x2c1f883e507d6 0xe2c1f880590476) (w 0x2c1c783e507d6 0x2dbc02cc0410eea 0x2904270848c81f7 0x19543c2866d0b6a))) (q (q (w 0xa142e6877103fe 0x1c0429787890cb2 0xe3c1c6838b0722 0x1043ba810b0f7a) (w 0x8f462f84bb00b2 0xfac07d8a51089e 0x10600583f107ca 0x128a02cc6050e89)) (q (w 0x293426440fb8c5a 0x73623084b708fa 0x18b431586250201 0x1e1a11ac67f0203) (w 0x1e1a11dc0d901d2 0x1e1a12ac06d00ce 0xb52161c06b00e2 0x1b8424842cf876e)))) (q (q (q (w 0xc1617182ff8172 0x26644a0884908f9 0x244c5e243418ca6 0xe0603489fe86ef) (w 0x27a047c03b011d 0x2baa1c8c0a50862 0x1bd21dac52d0882 0x27c4c0809114da)) (q (w 0xaac016803303b6 0xec01b84908067 0x31542ae403b88d6 0x74c648409187aa) (w 0x2bc05a817c813f 0x5f62378c94816b 0x59a0e9c0370db5 0xc5b7416781ce))) (q (q (w 0x5040358b6e83b7 0x36c4f08b6e87cb 0xf9e0508141027a 0x257453487e30d49) (w 0xecc2f186050f42 0xd7c5b789fb124e 0x3f408b886716a6 0x245432c83e7125a)) (q (w 0x15544bd89cb0cca 0x28407580db0f0a 0x11e405089c505e6 0x123c01788cc87cf) (w 0x14440b38c0d0286 0x1fec4f0814287e3 0xbcc4e288c9085b 0x10c65b784790142)))))) (q (q (q (q (q (w 0x18f41f383a918dd 0x25ec5cf86651806 0x1554050843111ba 0xf9e63e87048753) (w 0x148a218c115095d 0x230a1f6c3e307da 0x2b945034499976a 0xa1435786150b5a)) (q (w 0x230221cc4390cb2 0x12762e285bf0932 0x138427c89b7091d 0x2d2445a44a388f2) (w 0x60c1d281ba894b 0x22e43fa89b702ce 0x1a0439a8319064e 0x1f7c3f189511312))) (q (q (w 0x23042f5864d08f2 0x71c5f0817a82cf 0xd3c1c486808307 0xa3c1bf837d0632) (w 0x19b432685eb0306 0x19640ddc8c30307 0x71e45a84a50d5a 0x1446443899182)) (q (w 0x15bc29383a58046 0x4ba252c9cb117a 0xe6c3a486d703e6 0x22dc46181cd072a) (w 0x23142db801f113a 0x4be01188c90c9e 0x173446085eb0489 0x14dc29d84b7025e)))) (q (q (q (w 0x19a4230866d074a 0x272c45e80231192 0x1072097c4a5087e 0x19b446083890d0e) (w 0x1f8c317837c8713 0xa3c14b895d116a 0x21dc44e89d51372 0x230c45183890ba6)) (q (w 0x22ec33283a90cb2 0x272c2db88bd025e 0x4be46288b70cd2 0x23244e583a90f9d) (w 0x129c1fd89ac8713 0x3f4310861d060e 0x8ac0a0828f04ca 0x7c40fa80730dd2))) (q (q (w 0x16a43fa86270c62 0x21bc43b870b00b2 0x167433688c5116e 0x28ac3ef89510c0a) (w 0x196c45e87e31312 0x85444e85d30cce 0xd5459187e10f3a 0x1ab445a86a71192)) (q (w 0xc1e24c85bf0392 0xa3c11680370285 0xdac5fc403780e2 0x23042dc8b9f116a) (w 0x72c0ba439b860e 0x227403880370452 0xdac5f281f10736 0x193445185eb0b72))))) (q (q (q (q (w 0x2e7c45a83071182 0xaa201bc9931186 0x18f432d87cf0a1e 0xdc46486a70cc2) (w 0x22f40ff87ce806f 0x232435383888453 0x50c01880a48713 0x2bc411b88ba8063)) (q (w 0xdc40a188b901d6 0x22742e880711186 0xdc2db85eb052e 0xc1c46083890c9a) (w 0x22e4549896a846f 0x2fc07580e31176 0x1fd21cdc8c10c9a 0x19340a1806d17ba))) (q (q (w 0x23042f5839b046e 0xdc2db838909c2 0x4041224237860e 0x8dc25888b48737) (w 0x22d435688c10376 0x6ee1c48307046e 0x19b449e89670839 0xe965a08b22846f)) (q (w 0x11ec45d83550fb6 0x178c1d688bd0cb6 0x96445a836b0dda 0x17ac0dd864d0b6e) (w 0x230c1c483071182 0x85444e80370ba2 0xa3c01887f48377 0x32ac588843f08a6)))) (q (q (q (w 0x230c33681bb0a4e 0x85444e85d100e2 0x16dc18388c10bd6 0x22d2018c389006e) (w 0x149c09789b30d5a 0x19b420e87cd12ca 0x32f201bc3071182 0x71c33681ed1172)) (q (w 0x6ee29383071182 0x21bc0e3c0e707e1 0x182c23a41bb8376 0x1ab40c18bfa83db) (w 0x96618388c1173e 0x11d430584430c35 0x1f4437482c7063a 0x1f7c3f189511312))) (q (q (w 0x22f42a38853127a 0x149c46288b7003e 0x17142f5866d0c9a 0x85444e8259116a) (w 0xc1c46081bb1176 0x15b401bc389006e 0x6ec270812e8377 0x6ee202848c825f)) (q (w 0x96608d81150f79 0x230c163c36b0dd9 0x9642558819075a 0x21dc4c1431d90de) (w 0x230c45185b906d6 0x1a9c464831d117a 0xc401b86ad116a 0xe2609783071182)))))))) (q (q (q (q (q (w 0x138433881671175 0x14f43f082371456 0x19b403d88531726 0x1a9c464831d117a) (w 0xdc09786ad116a 0x59e18388c10062 0xa5c3fa89891729 0x1f4444e80670faa)) (q (w 0x36c19380030f7a 0x22d401888bb136e 0x232433685eb0d5a 0x23042e283890d4e) (w 0x2dba14bc12f060e 0x50409e8297003e 0xc7445e88c50b8a 0x1ab445a86a71192))) (q (q (w 0x23040188037025e 0x135a018c167060e 0x1d9c027804d1312 0x11bc25085eb0f7a) (w 0x12ec464845f0c8a 0x16dc0ff8c6f089e 0x196407e88c11326 0x96445e85310006)) (q (w 0xc445f807b10a6 0x15e418f809e806f 0x96401b8cd50b9a 0x224201bc0030cb2) (w 0x1934026c4bb0a5e 0x22f40ff88c900f7 0x3f446288b7162a 0x230401b801b0006)))) (q (q (q (w 0xc445f89930b9a 0x18ac645409f89c2 0x193430d89710f5e 0x6c03d412f8bd6) (w 0x22dc46280fd006e 0xc45e81ff1192 0x230401888bf09c2 0x8da03dc9930b9a)) (q (w 0x2aa428488c90a6a 0x59e27088c1077e 0x2d5c14bc2f91169 0x12a429382371192) (w 0x1ec08c885302ce 0x1964270809f0912 0x17344608003113a 0x1ee01888bf1326))) (q (q (w 0x254403f83190f91 0x13e43b188351282 0x22dc297804d0942 0x193425d801b118a) (w 0x17ac3d987f50bd6 0x22f41c988c90976 0x274c24a822908be 0x1734460807b091e)) (q (w 0x227401b89930b6e 0x3f401888bf0006 0xde1aa88748037 0x502026c11910a5) (w 0x1c04461407b8232 0x126203fc4bb0006 0x1fc0ff84bb0e02 0x27e46484970f9e))))) (q (q (q (q (w 0x149c29a804d0db1 0x12bc1548258809b 0x1bb42b083ad09c2 0x1f843f2879d0efe) (w 0x23040d7804d1712 0x199c17485d3106a 0x113c23582fb102a 0x22f432d8b57116a)) (q (w 0x22d41aa88c9013e 0x22f432d88c916ae 0x5dc4424167813e 0x205408c872d02fe) (w 0x196c43784e105f6 0x214c293809f117a 0x18141aa85150a6a 0x5fe0b38a1f089e))) (q (q (w 0x18b44e4839508f9 0x25944ad8c5b0c4a 0xa443bc87771332 0x16fc6598565052a) (w 0x181428a8533181e 0x5fc41a4229889e 0x231445b822909e6 0xd540b38a1f1176)) (q (w 0x1fd408c8a1a82cf 0x69c0da881510a6 0x27c45e81670366 0x59c66e88b482cf) (w 0x59e04f88bd1192 0x59e0b380031185 0x22f207bc00701ed 0x2324354809f1396)))) (q (q (w 0x27e0b3889d052e 0x27c45f828b1191 0x59c05087ce82cf 0x27e04f88bf1192) (w 0x196c35685b116dd 0x174c0c188c082cf 0x1ab404f88c316de 0x70c4c1417f973e)) (q (w 0x1f343e989f30f22 0x30cc0bf41b38aea 0x12ca0bfcb6f0d5a 0xeb440a845f0232) (w 0x17ac0f58133048a 0x13389e2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,77679719387175579315527765),(1,1892521),(2,563001636642545749),(5,163),(6,119860593524869),(8,1153045214564933845),(9,119860593524871),(10,7268791877096472420489),(11,119860593524883),(12,122060220809414),(13,69823325206452290809135156),(15,6235476935654773530676),(16,6653432566578965880630885573296198),(17,16979255381),(18,8560320698774942154901),(20,1376296),(24,123707138973748),(25,477895938368190719079191027845),(27,463926293265129510),(28,9113736533434378395812),(29,118211795525765),(31,56631157784663),(32,9798992004),(33,129659876868988179732037639),(38,64987621927993770485997620),(41,10939588632),(44,1612345848116297815),(46,1842030526073356337),(49,14020088509751603503195),(59,945894393487067510901983453235),(60,3166850113202627106908418604445470220431294481),(61,118208171548808),(62,1013428126947205273),(63,810740848169508916),(65,9335065910730336477337),(66,272378244293185377884856254496),(69,76170886956420412948971652),(70,4442283510990026319052137879928964),(71,120960574595205),(72,58492684977245851603975299230314659908),(73,12101532535097787621393),(74,74357461319992923332534415),(75,8191286701271551254663),(76,563005485268844629),(78,1022571721747150195846537592854),(79,12080611380),(80,16980386005),(83,32039855016569794759639046),(84,9335047910074916995096),(85,2353017033360305989219557738840072),(86,15200639593673986449444),(88,67),(89,4501501007125659033647),(90,846763051743076492),(91,118208171548820),(92,117112082899092),(93,117661972979867),(94,968373436022988947),(96,1376309),(97,15089819494548301324294),(98,13577299093589848334373),(99,31058203380799044036959832094193432394881371906054),(101,522478036491845691),(105,8560325171035266678918),(106,9335065932723455115348),(123,6641530511650192507015),(124,1376281),(125,12618126937555850543126),(127,15089828501747556081668),(128,37178453918299661143834709),(129,9445872497404247769250),(130,860289795288826018),(131,14020088509751603191861),(133,99515601305732),(136,117108525703318),(144,1035949974516048078),(145,7896021713497137275014),(148,1612345848116297775),(149,287233524395634517416398233620),(150,12544240884268098887705),(151,37782990615083270569328708),(152,4612122884635418083345),(153,2743293865887746053915436135227628585019416628),(154,59157542118928731860879054290394054676),(157,761195758468890759),(163,67798376576656422741453566071196467266),(166,37782953658532082238308398),(167,1153047412916789417),(168,13134604257418516668452),(171,623996137076612134448586268827),(172,6862963503626974257287),(173,117110136316040),(174,250093207855174735694440054864),(176,116010960257179),(177,1139527817807241369),(178,3579064714901322113053),(179,125909182636225),(181,4612140929820655869981),(185,12544222866020157857817),(186,35062907538965853551067172),(187,92919001432199),(188,59157582658987022389334542265480298500),(189,563006585048645680),(190,117111143178387),(191,123708011610164),(192,1139534413736353954),(193,1153027615868379237),(195,129660762420795607546544150),(197,122060220833927),(198,240188780772735502629034262550),(202,10268770325),(217,943345372842998735876574191697),(219,83569326497816),(220,272379453477272923643918811168),(221,8412706206641659977860),(222,197370525311070),(223,1108003717846843487),(224,126454038577217),(226,70617752567242752958995143066976354370),(227,1013427025019642009),(228,17181745377),(230,35062649212482430412914756),(231,107598235323386772274356229),(233,92919806763141),(235,125357211713636),(237,1892577),(245,4612140935321972547654),(246,2535576055185145854442073225543724),(247,1026919682631049348),(252,141295566454809),(254,963878632757076101),(255,1139536064345866327),(256,193520556802135),(257,197369250168894),(259,4612154449420262031401),(261,7261914757906635714977640892145701),(266,1843241),(267,1720443782971269151),(268,8265100717857529208985),(269,32946955232168386186657838),(270,135802303979684),(276,17614360272527487600253819146499244064),(279,126456722956352),(280,8560158547195238596744),(281,1751958533056086060),(282,7707625169460289840142740357840981),(283,563005485067501599),(284,102816216842384),(285,7896021699202881994838),(286,118207298977924),(287,69219305189672520399831245),(288,563006585048645692),(289,968354193227153473),(291,102266259734690),(293,139101174407316),(297,124825428261901888117202982),(298,7895895594564756512854),(300,7932910683750807928884),(301,77380587633862829074292924),(302,1153038614743285913),(303,564567156693371961605902016660),(304,15385134050510079934517),(306,837766848812695697),(307,15348127970173423124560),(311,37783211944479810531270676),(314,9335047910077265846336),(316,12885336089),(318,990910129817165977),(319,227056064118825),(320,140750441799847),(321,309516445619338751469943169053),(322,9076843046387410649286),(325,16980386007),(326,6235476935654773530689),(331,105565196288041),(334,752686888506613150203798298633),(337,13221699717),(339,195719848419405),(340,120960574963845),(342,36876037950912123319763014),(343,8560320691626036068485),(346,9335043392732199624852),(348,9445872501804441968849),(351,59485103001838242485635442527357485100),(353,7895967656007152246870),(354,554644290319050844056945598517),(355,563006585048711233),(356,4058720593764307058719),(357,9445602257236074447005),(358,210015110357031),(359,262474421304676029165612883972),(362,32039670540121858879045636),(363,84122707042439),(368,563005485268770852),(370,117107921231941),(371,68916630846258663591714948),(374,7932789082711437377599),(375,1022571721747150195846537592895),(383,1049455825259896980),(384,1720442134777831503),(386,8597142120530619834516),(388,968361341327933576),(389,126035017979635242799349786),(391,7121289985950399873183),(392,9297875169613139968124),(393,14130701413602044952646),(394,999917328669073543),(401,4612149944720854581333),(402,272378244514564321168350371862),(407,262462633392378466706752110620),(409,29961965646353279914393993900064471592527015772164),(411,68914417101837637952241694),(416,1032473428561973812063675908132),(419,1031423831812808851),(420,1031441424804364421),(422,1013428123457339524),(424,210014103412795),(432,1108003719927685270),(434,1112516666678870180),(435,12819210398),(437,1616860992615784513),(440,92919269892229),(443,68916630976864701046227076),(448,8560329678483520364679),(449,1711436586065240109),(451,1540282755513507907),(453,887298196832829572),(454,896305396087570564),(455,950348591616016516),(456,932341889620869256),(459,9335065932172424085666),(461,309517654655852345189890433106),(462,262462633281657466569179332624),(463,210015110357086),(464,108202919607636519708975187),(466,196271215009854),(468,123709353566332),(469,125358017388676),(474,29319698144468333356122134),(477,13134824938198639894629),(478,15053002578593220976646),(480,563006585048907817),(482,117661570228358),(483,126457663250566),(484,74356870735914802328141919),(488,106390084249006641569767504),(491,1720431688813125663),(493,304565289076457720656460890156),(494,1013427028241186973),(496,15053020595190753755202),(498,123705327009927),(499,262472608284849956900372332588),(500,2353026940507877405001654595010628),(501,932334193106534532),(502,1135030266232430748),(503,2352999702804366491168061698736148),(504,8301994188960907337876),(505,115465624137407002751582270),(506,65894242622850078675615876),(511,484581366410975945541715262899996965847076),(512,56630755065923),(514,125358352932996),(515,1153060607123661005),(518,9445602263833009995935),(520,1612356293543911494),(521,9445872512250003554485),(522,999886538518151231),(523,13134644787616005259300),(525,1657384043480211527),(526,1711436586065633372),(527,886464203882927368395280736324),(528,3800484193329906098198),(529,105563317338165),(530,227055057428559),(532,1585320401054195729),(533,129661352860747545828704270),(534,76170185763941489830953084),(535,140752589652175),(536,9076766473646993776787),(537,139101174481084),(539,37782953658532082238349370),(540,42706561123616007637344755142612402345),(541,8265100695865148883040),(546,15053020599039849799746),(550,13577299093589848596497),(564,1540287703248216083),(570,2535563671855448907461402672087084),(571,309521886043736398337828888605),(573,1108007568553976006),(575,12544200349672429617172),(579,2352999702199755993894608833871892),(581,287235338559212775893325447236),(585,9445872502354197782676),(590,12080455732),(591,8486461624749663240220),(593,64383048216109430539526196),(597,122060220711062),(613,13134644787616139747396),(615,139100368904339),(617,123615026459538941398024208),(620,8486204919017993150497),(621,139102516584605),(622,12986944728738331615249),(623,106389051208817216625811481),(631,7084265880767993774144),(638,1612349146651205719),(641,15237506058024617820201),(646,9445746381770468901023),(650,33249039131139350811099168),(655,25636487227),(656,15385021453371428806681),(658,2535603292888878138225495933976605),(679,67707742001203571594543246),(683,16510656681),(687,123155503644725),(691,12886237208),(693,123158187999285),(699,12544240882069076066324),(701,1032478869281591418403330236437),(703,124826092403235885767188519),(704,126457663250569),(707,125354526933057),(709,126454038601752),(710,122060220711091),(712,31435650401719606542106632),(728,140753999012009),(734,240188780772721990180415242260),(743,1040457421158785193),(747,1139510222534189209),(749,9335065932172423872669),(752,990909025943101573),(753,196819494412375),(754,13208422760010325221414),(755,14094924818162213699622),(762,111229698831692732673163333),(764,307042076882518952194490089516),(766,702645111263600673),(767,130307430383788),(768,138554371571884),(772,9445602253386978418845),(777,1376321),(779,8486204891529061244949),(780,633894820469946951785922740252),(783,98966247579700),(800,7859128210505706209304),(824,188022327517215),(827,139101174407331),(836,1008928925903593630),(843,6641530511650326749316),(856,99516071157893),(857,56497301374353818056886856690868830228),(858,1787965337157812228),(859,2535568626940742380259387772215316),(860,887312492832915590),(861,1842008532686258180),(862,9298190461721243885704),(863,846776246755074181),(866,210013029818430),(867,117112082309213),(869,10268868617),(870,3318025),(871,3350793),(872,107598382910851808959569961),(873,14942340130748496445506),(874,118209647943827),(876,122060220833942),(877,92919001415813),(878,76170591758968490734878868),(879,15504023663),(881,1139509671972618264),(884,14020088513050674995245),(886,196819494412358),(887,3547423),(888,64381978300462753186365464),(889,99135754586078869486510085),(891,8264902537481343279200),(892,8707894651364685676677),(893,13134604256868827963477),(894,118207768756359),(895,125356405981225),(896,56631359111255),(897,711654512695975969),(898,1819512527466643500),(899,1842030525603495980),(901,1657385142991724561),(905,3449141),(906,815235655193903188),(908,74357424376962982599639174),(910,130857454854370),(911,12080971928),(913,196275644375143),(914,4612181471567916310615),(915,8412530547011919970436),(916,126035018123768025208995866),(917,126458266828947),(921,3547457),(923,11990861078954968186946),(924,210013029818447),(927,7708197100478817945883887130083396),(931,14020088513049668231213),(932,14610298737421724516418),(933,1711436584387518493),(934,6913007703),(936,15532708012996233412658),(937,20771662175342365051649850820803166237),(939,2941269),(942,562998337772101663),(943,74357424376962979915284614),(944,3800425634437504573448),(946,37782141889192951520952351),(948,8043649714781443809426),(949,107598678076771386821779492),(952,1026900988382969956),(953,25636356155),(959,3514721),(960,864771401797632064),(961,117660629778457),(962,1134987379439861884),(963,963850593599782998),(964,1035908187637710950),(967,138554371571901),(968,3449189),(969,103366240837765),(971,66498779207020608142491780),(974,3449191),(975,1135024768069632089),(978,13208337187768711503919),(981,1008886589873487968),(986,9298194926832661831741),(988,3023169),(989,15237560107816880586802),(992,309517654471344368206515503124),(993,118207768830087),(994,35062427820024499074736153),(995,1031448572636463213),(996,940942028867007175288410374204),(997,12618009843965539008534),(1004,126034796825896133352792132),(1005,107598678076773038438522965),(1015,125358621237395),(1017,6198795140882922258564),(1021,117110136447123),(1027,959350843336884357),(1031,4612122919272450531357),(1036,8523395679379461947524),(1037,33249039131141549834108959),(1044,1032498818955718821412696948821),(1047,9076870067984168173734),(1049,990909026278736005),(1053,139103322169537),(1062,210013231112254),(1064,1040449725517054102),(1067,99517144965253),(1074,115465033909141841289822287),(1076,1026940575633997924),(1078,954862087519248519),(1080,12618036865563303231510),(1086,287231408959917638049996210196),(1092,36876037964426220803850272),(1097,15237506058024618049574),(1099,9445602264932655841437),(1100,227055057428511),(1104,76171071437359853291774085),(1105,126455917699124),(1106,32039854985043497655459884),(1110,115461750888668854173417566),(1112,210014909087809),(1133,68916889154720540321357977),(1135,196819494387791),(1136,138554975715520),(1138,633901773896644841369205645522),(1140,12987503176741796053024),(1141,711647912471830561),(1142,1585320401322639385),(1144,860283745827127432),(1145,6235715655576511996049),(1146,140750441807935),(1147,128104446869604),(1149,117110136397977),(1155,14020088509751603241019),(1170,5111731787276176417501019619950620),(1173,1612349146718330887),(1177,12618036870511575359570),(1179,68725987008597),(1180,846776247090651269),(1181,210015110283326),(1182,210015110283295),(1183,12617996333166656921622),(1184,3416421),(1185,3023205),(1187,30528956009983188270587933),(1188,3383639),(1190,255044061096568087941434490888),(1191,210015110307871),(1192,3416445),(1193,3121505),(1195,2231322579063310946033274303594518),(1197,210014909030462),(1198,3481959),(1201,11806208974137388687377),(1202,3383679),(1203,3137917),(1204,122060220211335),(1209,945894392933638166542572634174),(1210,4058752122259763609648),(1213,141295566454848),(1214,1153060609405583580),(1215,1049431632984088724),(1216,869299742987010207),(1217,13208364209916567396422),(1218,990909030104211609),(1219,981897982156111924),(1220,3481969),(1221,107603142224867673034735684),(1222,3137889),(1223,210014103625815),(1224,103669669072943054303297556),(1225,1900775),(1228,3416405),(1230,1049444273005002792),(1231,240188780772721991280061104160),(1232,14130642861308592652320),(1233,210015110414430),(1234,3449173),(1235,115465033841591145481297942),(1238,262472003526792244406432153644),(1239,210015110414398),(1242,563006585048629286),(1243,689132662241525788),(1244,13208364209916567142441),(1245,92919404109959),(1247,1724939137671037008),(1249,1720443784045273175),(1252,262470492037476332793191841836),(1253,2097367),(1255,103366240968851),(1256,117110606307475),(1257,120960709206164),(1260,37782510954696409239257119),(1267,103366240018453),(1268,3514709),(1269,9297843613625530097688),(1273,3383655),(1274,1044952223686361241),(1275,210013231210558),(1277,17181745321),(1278,31435650392710207122964488),(1281,15237433991633413062678),(1282,12618036865563303231507),(1284,99516339658888),(1285,689133764974657566),(1286,7822108621017824526366),(1287,1153060605781213341),(1288,8486263457566811160592),(1289,1134986279256858705),(1291,106389051217826614903808017),(1292,117659019165749),(1294,1135023662652203097),(1295,954862083559333940),(1296,954846690396545048),(1297,140754468479157),(1298,86321931550853),(1299,105563317248024),(1301,3449175),(1304,3449161),(1305,257520848090887017343499141128),(1306,1720443784515035223),(1307,4058752123909970575408),(1308,257520848017082022251299340296),(1311,1139514621721690274),(1312,2535603292888878138225496202870864),(1313,4612208487667383910460),(1314,13023964333070359429180),(1315,2535603292888472287334577115463712),(1316,1135032458745126981),(1317,1657385142991986736),(1318,2793801),(1319,210021687181415),(1321,107598678058756990325923876),(1322,36875816589985437895344160),(1326,105563317149720),(1327,141304157438017),(1328,9445602257235269116061),(1329,14130642861308592717904),(1330,4612122918174683955231),(1331,869298644079460514),(1332,3514711),(1333,103366241001619),(1334,869298643609600157),(1335,208915598712924),(1336,102762273731957281459183645),(1339,11208433799),(1341,1026926273861558336),(1342,12617996333166656921670),(1346,3514697),(1347,1139516821281816738),(1349,9445602264933125603473),(1351,3121493),(1352,117658348167263),(1353,1026919676791791668),(1355,3547447),(1356,15369691305),(1357,1026919679476473908),(1359,12101501009900530376712),(1360,116010624778388),(1361,309521886043754414385807376404),(1363,869296994543485073),(1365,59157542297214160414181783057531052100),(1367,70126147164364328347664516),(1368,13023869738784070877252),(1369,257520848017082022251433852960),(1370,3726679202636424069152),(1371,12101519024300046811206),(1372,87421443252359),(1374,9445602249538486378641),(1376,139104731594945),(1377,107598678058758090038738980),(1378,3481929),(1381,126458065182804),(1382,67707446875808692857569416),(1384,864776896871931929),(1386,138549740404761),(1387,117659019165721),(1389,954849988931477588),(1390,117112081981461),(1393,4612208486567536721951),(1395,1108003719926767639),(1398,1031445275242299525),(1399,117110606307481),(1406,10268860552),(1412,1900759),(1413,11806208975238779371537),(1415,117659019165761),(1416,4612172464368661545008),(1418,118211795779732),(1420,16040648878),(1421,37782178872765186920652825),(1422,4612235505416387600413),(1423,26599578134324323012624415),(1425,210015110357054),(1428,92369178066968),(1429,102763306875727298473205780),(1431,4624944053267299324217251208593432),(1432,1153060608197230773),(1433,1153060604975915181),(1434,12101532540046932475912),(1436,37782178872765186920652820),(1437,210014909030494),(1438,309517956961044677848063270956),(1439,37783211899442163177742365),(1440,3137893),(1441,1035947774888738918),(1442,4612181471567312191536),(1443,3137895),(1446,92919001415825),(1447,15101255873),(1448,13171538285660035973180),(1449,1135024764445753439),(1451,16980558017),(1452,881516070503235678486193799188),(1454,87421443276947),(1461,196825936879717),(1463,1843368),(1464,3481957),(1467,9445872482559229968543),(1468,9335065917327406284959),(1474,6494042136800291659911),(1475,13208620918393929523298),(1476,210013633888318),(1478,10268885125),(1480,99517748945029),(1481,210015110225951),(1483,463922444504645670),(1485,13208364209916567281702),(1486,4612077878328575647773),(1487,15571099841),(1488,8458230324885248585012813404741700),(1489,477901076671890490673880834183),(1491,9445872513899271299292),(1493,68010305438936717872816274),(1496,210014908694575),(1498,1892581),(1502,2097383),(1505,103366241058837),(1506,959382182505652377),(1507,114852565098911130903347229),(1508,15101075561),(1509,309521886338974385955760898096),(1510,124807187701924),(1514,968391031027835033),(1516,68725315903519),(1517,37783211994028202860871728),(1522,13208364209916567396390),(1523,117658348609669),(1526,684626311486185496),(1527,1139540462862303411),(1528,1134986279256465449),(1531,1139534415078768788),(1535,959382179284066437),(1536,959382179619700869),(1537,135803981471877),(1538,4612181471567311872017),(1540,37782178872765186920849437),(1541,968373436358566035),(1542,10268868743),(1543,3579078226249960112160),(1545,102762974748767778006278212),(1547,2352999702804366491168060356165652),(1548,210014103674911),(1550,990909030104211613),(1552,990909030104211589),(1553,981897982156210240),(1555,4612154449418181394470),(1556,107599010154195162095173700),(1558,208915598712892),(1561,17181761705),(1562,14020088509750529450013),(1563,210014908588079),(1564,14094343895592999829556),(1567,120960709206212),(1568,869298644079050780),(1572,13134644787616005505101),(1576,76170185763930494244798588),(1578,118207567093831),(1581,210014103388219),(1583,981902380337037398),(1584,257520848090868998546137546760),(1585,1711471770639171676),(1587,115154464449364470646194244),(1591,1026937827122905220),(1593,1134993975838253151),(1597,2941239),(1598,14942340134597927993410),(1602,9076838533990616055943),(1603,869294244891959444),(1604,309520072655047513739186864208),(1608,74357498236005667501834374),(1612,2352999702804366491168061698342932),(1615,36876296218843253006073888),(1621,4501491999926404235344),(1622,2535603292888878138225495933952025),(1623,115465033810065948089704470),(1625,272378244293176370685601513504),(1626,37783211994028203599167568),(1629,16980558049),(1632,12544240884268300673106),(1634,707149264204210309),(1638,1108003720128938134),(1642,15973802213),(1643,17181761765),(1646,16980304065),(1647,1585320401457348696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693879 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16542cb840f1141 0x155c46041b583c6 0x19b445d81330387 0x14d44298527013e) (w 0x22fc29788bd0cb6 0x1b1c65a413382fe 0x230454d823d0c9a 0x16dc2e9811d1186)) (q (w 0x1b64235818b0006 0x22f442981331612 0x27c293852f0a6a 0x4ce0bf88bf089e) (w 0x78e3808b091179 0x259420e8c391181 0x8043bc877712a2 0x230a11ec09f0cda))) (q (q (w 0x32aa0f1c1e31326 0x230c46082458bd6 0x78c2db85d10ba6 0x113c04f866d0266) (w 0x2a6a099c17f117e 0x1342df8cab0ba6 0x22f440a88c31612 0x12ec50f84c70006)) (q (w 0x27c336844f0266 0x2f2a099c17f117e 0x13c41708101041e 0x17ac326844f0b96) (w 0x26dc00d813c83c7 0x13c427c88bb0e3e 0x12ec380823d1186 0x6e0bf88bf013e)))) (q (q (q (w 0x3ac12c8c8505d9 0xe4c24886a101b6 0x83c4b287910b12 0x10745ed87cd0fa6) (w 0x26445d846b0946 0x2ed44608a9b0c9a 0x113c2e5809f0cda 0xec37c420f8cb6)) (q (w 0x196c23584af04b2 0x22ec50f83d08077 0x16941d685730076 0x8343ce877f0b52) (w 0x23043f087e50bd2 0x81c59d8cab168a 0x19b410788c31146 0x1c7c22785cb013e))) (q (q (w 0x22fc44e801b117a 0x13438f401b82fe 0xe3a01dc52f117a 0x2ed43958b8d12d2) (w 0x1c7c08c8141095a 0x22ec50f81e31182 0x22f4429865b0076 0x6c293852f0a6a)) (q (w 0x5fc45f8133113a 0x157200dc09f10de 0xee32784f1148a 0x188a026c3ad1371) (w 0x319a099c5cb0526 0x330420e817f8c62 0x230454985eb0b8a 0x2ec0ab41e38c9e))))) (q (q (q (q (w 0x55e11f89868177 0x15602d80550d69 0x11ea103c53513b1 0x25941f9420d8cb6) (w 0x285a107c60513e6 0x183410d423d88aa 0x158a12cc583109a 0x168a170c5350342)) (q (w 0x117c31884a9075a 0xbb61f1868885d3 0xc1e29984410ab9 0x8da131c263010d) (w 0xf0c42842378a7a 0xc7e0758bfe863b 0x17821c4c07116dd 0x1f643d743d181d6))) (q (q (w 0xfee35789ca87e7 0x272c00d81db0d5d 0x260a207c09f0cf6 0xeb40e1836b0b72) (w 0x196c235801916de 0x272c00d86af116a 0x230c451809f0cf6 0x25042654019881e)) (q (w 0x1f7c24e88c10726 0x15a41cf8157091a 0x6429385410a8a 0x11ac357840f1186) (w 0x272c04f867b0036 0x1b64057838c8033 0xeaa057c20d0316 0x3c07b415785da)))) (q (q (q (w 0xaa405789d2801f 0x19443a940f788d6 0x1f220e1c66d09f2 0x1872106c94112a2) (w 0xdae30285b907e6 0x4d21c6c5c50e15 0x25044cc83990bd6 0xf5c5a386ec826b)) (q (w 0xc3412b810487e7 0xd842c084ae820b 0xc3619089c884af 0x20f2031c64d00c5) (w 0x102207c8cf064e 0x207a06ec0dd01de 0x217a077c81d0046 0xfaa20ec8010346))) (q (q (w 0x1bc21f5c0db01d6 0xaf4020447d81c2 0x122617181e905ba 0x11f206ac50f01a9) (w 0xb0400f447d81da 0x60633b8180891b 0xaba249c6a70925 0x194c37d42af81ea)) (q (w 0x41e32881068933 0x176a218c4730861 0x194c3ed449d8a2e 0x12962ec85f88947) (w 0x7aa253c65314a5 0x16fc02c41eb8982 0xc96307832480b3 0xed21bbc0ed06ed)))))) (q (q (q (q (q (w 0xe641a043af875e 0x6ce2dd81b28683 0x8d212fc0f304bd 0x66c03c42358ca6) (w 0x5e61c3817880f3 0x1c120a3c5c5028d 0x23220cdc6d31762 0x102066c82b019a)) (q (w 0x7845574387801a 0x14521dac5790b9e 0x2402258c53506be 0x1282259c90d0046) (w 0x327c3f081271456 0x12f429786051676 0x45408d87aa824f 0x135e4b288b08993))) (q (q (w 0x9ce13982770b51 0x21c2008c5430021 0x15da13bc4611322 0x20aa285c461096e) (w 0x16fc14645178212 0xc46e8909125a 0x22cc4978b9f0752 0x145e48a8517122a)) (q (w 0xecc41580cd0255 0x22cc497848d0ca6 0x178c3ab850a819b 0x2924066813d017e) (w 0x14ec0a340cd924e 0x1f8c379803f01fe 0x27cc4ae8a850f5a 0x20ac2f186050f42)))) (q (q (q (w 0x24bc06689090752 0x3361d9892711f2 0x1e7c25f83a91055 0x174c49680cd01ff) (w 0x22cc28b85b70ba2 0x13f449340cd922a 0x43b389fb12ba 0x118449785bf10e2)) (q (w 0x1236496812b8c0a 0x33448a88b30006 0x22420a450b9212 0x1540fb804305e2) (w 0xa9c1f087490d76 0x29a443884690c6a 0x149c5a98537152e 0xc944ab87a30f42))) (q (q (w 0x249c2ba84fd0de6 0x23e449786690ba6 0xecc04e878d0e76 0x24b430289150b7e) (w 0xea441581f90006 0x33445985550a16 0x3362aa81f88087 0x10e48a80ff0085)) (q (w 0xea4484879f0255 0x24b402180fd122a 0xcca07fc8b31866 0xa9c21f874900aa) (w 0x29a443884690ade 0x1e8437985270a6e 0x1cec3c6832512ae 0x249c04e857509fa))))) (q (q (q (q (w 0x19a42db85d30c0a 0xecc07f882b097e 0x23e44978c33125a 0x10c07e89151166) (w 0x1e7c2464055819a 0x20ac1d480031212 0x3f448a88b300aa 0xbcc46440438086)) (q (w 0x15540fc89ca80ab 0x133410d409d8086 0x219c09488b107ae 0x237c1a883ad00fa) (w 0xdac4f989650dda 0x23e4385829b0f5a 0x15203ec5750c0a 0x2bf408d834d0d62))) (q (q (w 0x1f440480730282 0xea44848a490ca6 0x24b4493809d1056 0xc4bd85b70ba6) (w 0x10c32d89cb0cce 0x24b2021c8b30aaa 0x8540214055976a 0x26644a08b588087)) (q (w 0x2760d8880880fb 0x33607480d90f09 0x20aa07fc0c11191 0x154493412b85fa) (w 0x7de45985c70b82 0xa241e2804f0a9d 0x13e58c8435012a 0x32441f180070115)))) (q (q (q (w 0x2492045c579050a 0x24b204ac4e109e6 0x113c0ae41f9977a 0x249c25a846102bb) (w 0xa26021891f0a5e 0x237414480950255 0x3fc4598043123e 0x2560fc804314be)) (q (w 0xb24045804f10cd 0x12d42308479092e 0x180c2bc85cd0cb2 0x247c496809519aa) (w 0x394359408b8086 0x14454f4095817e 0x169c31380950272 0x1cec3aa876712ba))) (q (q (w 0x3f41d982531266 0x10c48f84b508c2 0x22cc04581f303ee 0x25607f8ad51056) (w 0x22cc0f981f70bcd 0x29a43f2876712ba 0x12d40458095127e 0x247c2978043123e)) (q (w 0x1d34496408b8086 0x10c3a6891e812b 0x3fc619892c81ff 0x247c25a892f0002) (w 0x249a095c08b0086 0x16fc2e2892d19ae 0xf3406384828273 0x29f449f810f084a))))))) (q (q (q (q (q (q (w 0x1de43bb89991292 0x23e4497852f0ac6 0x10c48f84b508c2 0x247c227812b0cae) (w 0x12d40b240c78086 0x24b2087c043123e 0x43c285bf0702 0x24bc55e88f30066)) (q (w 0x10c48f84b51136 0xb22019c08b0556 0x171449689270dbe 0x118449780010b7e) (w 0x22c021891f096a 0x4ac14082ca8257 0x8ac116803310ce 0xce045889b0556))) (q (q (w 0x2ec188843d0321 0x6d421c804f050a 0x249c32c8cd50af2 0x42df85c5125a) (w 0x125c44d892f0c12 0x10c48f84b508f2 0x1cc019404f8116 0x13c43381a51012)) (q (w 0xce021891f0116 0x237414686af0271 0x22c415892f0066 0x212c06382c10086) (w 0x3fc4964033821e 0xbdc04580330ba2 0x15e40da83b48067 0x16fc2e2892d124e)))) (q (q (q (w 0x7c04f84790b6e 0xce497808b0066 0x13e18f86491721 0x22e08d81150f09) (w 0x2ed41bb864905cd 0x11b428289848177 0x3fe021891e818f 0x24b2087c0ed0859)) (q (w 0x12ec1c9894d0176 0x24540be88670a62 0x13c04587850622 0x30340a180fd00a2) (w 0x22cc07f80ed027a 0x1194053410f821e 0x4ae23f848108c6 0x2ed44b28b3b1259))) (q (q (w 0x326452487770c4a 0x6b42de845f0ac6 0x287427984af0a4e 0x12c4b488091426) (w 0x39406680671096 0x196c09e8141017e 0xcc48a8043123e 0x292209cc10f1212)) (q (w 0x12c4630860500aa 0x694021891f0a6a 0x28744048a1300a2 0x219c06686b10286) (w 0x4e408c811b0116 0x10c584891f0b6e 0x43c4848033122a 0x33631487ca80ab))))) (q (q (q (q (w 0x18c462481cf05a9 0x30c1de410f8b92 0x59600d82968273 0x18e2f580630889) (w 0x29ba0c8c45f0959 0x230433681e3151e 0x22d4018861e836b 0x1abc2d840318036)) (q (w 0x13c433d801b036a 0x6e01888bf013e 0x27e0d3853514a9 0x287c45d865b0035) (w 0x6601888bf0032 0x227200dc357013d 0x227200cc01902ca 0x22fc00c88bd00fe))) (q (q (w 0x238200cc1650062 0xec455940318cb2 0x119c4cf407f8882 0x18340a6409f8a52) (w 0x113c27c84de82cb 0x4ce2f98132836b 0x186c310824f0739 0x4f406c8786839f)) (q (w 0x21743588ab91416 0x2ae442e41e3830a 0x23f426084f114ca 0x2a2c22786a900aa) (w 0x19c0ad890b1106 0x7de0cf820682b7 0xcf42708a0b107e 0x2bbc3588797027a)))) (q (q (q (w 0xea0fcc88301da 0x4f418c8a0b0a6a 0x1ac43c380d9139e 0x93e0fc88fd0cda) (w 0x93a129c4f114c9 0x56c0fc88fd0982 0x2a2c3548055089e 0x21a0adc90b1106)) (q (w 0xa1c47880a30816 0x21e533833b020a 0x2a4452a8625182d 0x23f4279834f017e) (w 0x78c42e819f01da 0x1304072883f1216 0x41607688fd1216 0x1ab41bf82ab16dd))) (q (q (w 0x3944418087020a 0x21e06c825501d2 0x21c54586ad02b5 0xcfc21940879106) (w 0x56e5338018820b 0x78e283851318bd 0x31420fcc33f0031 0xd64185424f81c2)) (q (w 0x242212ac675056e 0x152c434428189e6 0x109c0cd42858a9a 0x29b20cdc93b0d3e) (w 0x1ce4452428786c6 0x104459d42898d8a 0xa5e06d8040851b 0x291a15bc11b0639)))))) (q (q (q (q (q (w 0x193c1958a710c5a 0x13c42b287791332 0xb2e08980408593 0x37e07880df0081) (w 0x2c52078cc0d0081 0x15441542e78d72 0x7960f286be8617 0xc4627884f91079)) (q (w 0x113c2e585f51669 0x17342bc871d0c06 0x1f843f18a311312 0xcce011890a864b) (w 0xe6a19fca8f0469 0x12a21a6c5eb0b8a 0xd341d6852708be 0x7ae27881eb0132))) (q (q (w 0xc721a7c4f10699 0x131419f4357823e 0x4b62f584ff025a 0xcfe41e8023107d) (w 0x30b21b1c3ad0861 0xd0413343818faa 0x193c13742678982 0x193c326890084df)) (q (w 0xf7c02b810e8683 0xe642e48ac516e2 0x25044a8873e821f 0x2b321cdc5eb0c9a) (w 0x1ab43548c8707da 0x640798c86873b 0xef6165813c876b 0x11da1e2cb9f1215)))) (q (q (q (w 0x17142f584ff0202 0xf362e288288203 0x186c31584d70f59 0x2b9c49e440b8916) (w 0xd7c38d87df05e2 0x46442f82090823 0x121405f8aa1027a 0x72c00c86330c62)) (q (w 0x1e443b586d10b06 0xe6c53787d3134a 0x245c2f5864f0cb2 0x30400c4209976a) (w 0x22a41cc82088737 0x102104cbb5122e 0x2dbc10444158236 0x8260018b090b6e))) (q (q (w 0x13fc5b780c1165d 0xc5da820909c2 0x8260018b2906d2 0xd3427084ff165d) (w 0xda400189170182 0x2ed4104890b08c2 0x2dbc104890b096e 0x13c0a142098006)) (q (w 0x64212c0bb01da 0x208447f842d8182 0x76e001820903b6 0x3fa104c33311fd) (w 0x76e32c81db16ae 0x8362f583990419 0x76c199c2f911a5 0x15c20edc0031152))))) (q (q (q (q (w 0x10215cc50f0572 0x105440c44338f86 0xc5b781da882b 0x36c15b838a83b7) (w 0x11ac4e98c3f0552 0xadc0ff88d0856f 0x30215bc0030ace 0x1ac408544358006)) (q (w 0x2ad40d686d50fee 0x10e627983ad0786 0x149c13382111465 0x130421c82118952) (w 0x10d400c8a7b089e 0x227c46a85c70cb2 0x13cc01188d10006 0x464048426783b6))) (q (q (w 0x266442a8ac50ef2 0x57466085350eb6 0x117c53d844f0982 0x171c0ed84f304ce) (w 0x2344001889f11aa 0x46466240918046 0x18420a88550fee 0x57405585270a6a)) (q (w 0x113c41b86530b8e 0x38c05b40ab8982 0x149c29a841510aa 0x29342bb415d91a2) (w 0x4f402880bf166a 0x99e260845f0282 0x3064350862b04b1 0x1cec4a089650ee6)))) (q (q (q (w 0x9661af80b10e7a 0x2cd2133c5c704cd 0x215407182590d96 0x99c08d81190082) (w 0x130405584e302ba 0x76c22f847314f6 0xc44f85c70ace 0x8c46888d50ca6)) (q (w 0xadc4678091106e 0x2894020415d91ba 0x1441d684af0236 0x23542e38b35156e) (w 0x13042278a7b113e 0x304c12c4267919e 0x1304329873d1332 0xd8c13342598a6a))) (q (q (w 0x171c42a8259156e 0x8c468889f11aa 0x13042278a7b11ba 0x302c1cd4259919e) (w 0x99c5c6804084cf 0x234412c811906ae 0x20dc46e88cf0046 0xadc467809102ba)) (q (w 0x23740ed80030cb2 0x966173801882bb 0xd8408d83eb0182 0x7fc61188d108d6) (w 0x24446785090a32 0x2462b380030cb2 0x10c4055845f0421 0x29ec26088d1077e)))))))) (q (q (q (q (q (q (q (w 0x146c13a88cf0046 0x1a3c2278091106e 0x171c5de815d09c2 0x159c0ed865911aa) (w 0x2ed446e8003113e 0x19ec2aa80308123 0x7aa018c1db0122 0x45440c40918982)) (q (w 0x130412940ab882a 0x63a0aec901089e 0x1b543b48041008a 0x7ae08c8b8d00f6) (w 0x2f52108c049105d 0x62129c0bb0546 0x259414442679556 0xfdc23185f30eee))) (q (q (w 0xa141f78a410aba 0x4f405580bf0a4e 0x5744308119171a 0x11e432784f10982) (w 0x248c336800b0162 0x236c188415d889e 0x1e4c078427589c2 0x2824072833d0daa)) (q (w 0xf0c108831c850b 0x282c36a81410082 0x1c0c2b04211892e 0x2e343588119089e) (w 0xa144d186030422 0xa26048885a8423 0xa2415bc1191719 0x253c10885270156)))) (q (q (q (w 0x1f343eb89650efe 0x2402055c00b14de 0x94c13a80ab02ba 0x76c32c80c10032) (w 0x22a055cbb50006 0x4440738143063e 0x1541cd408b88d6 0xc66e80ab02bb)) (q (w 0x19645ab815c8157 0x1f520aec0310006 0x4bc11a8427021e 0x17ac1cc8099069e) (w 0x26622785cb09e2 0x62087c52f1911 0x264486412f886a 0x24dc26088a71222))) (q (q (w 0x2ed405581db0006 0xc13a812e8423 0x113c2978a41176a 0x76c25d85eb0cda) (w 0x4be0ae864d0062 0x644db88330175 0x138427c812f0182 0xc25d852f1482)) (q (w 0x76c227866d0422 0xc40ae85eb0c9a 0x2ec21688fc8177 0x57410880ab0006) (w 0x109437f40ab8062 0xc05588ab1202 0x5740188211176a 0x2d1410983248063))))) (q (q (q (q (w 0x180c25d852f146a 0x204c2e5844f19aa 0x2ae0ed80030062 0x20aa05dc6591581) (w 0x205c2e680bb0156 0xc38f40ab8062 0xcf412f40bb8062 0x43c27084f91016)) (q (w 0x193405d844f0bd6 0x2ac41181ff1056 0xc440b8003103a 0x20aa055c1db0976) (w 0x76c0558023126e 0x130404c40ab8062 0x13e4320848e8133 0x2ee40f846b09c2))) (q (q (w 0x2e401780350739 0x10458a89d305fe 0x253c406835708fa 0x1f341478bed12ca) (w 0x2c243328a6f17b6 0x205c32c87ef0176 0x19342be85cb089e 0x26440e846b0bd6)) (q (w 0x76c41380031026 0x1c7c01880ab103e 0x55a01ac0030062 0x26661f80f70552) (w 0x20ac0558cdd103d 0xd601a8031102e 0xc401a8bb51045 0xd616e80188063)))) (q (q (q (w 0x2ae55c86b10779 0x3943588c0d0485 0xc205cc0190daa 0x2a8a018c0030c26) (w 0xfd205dc4ff0192 0x23c550400d801a 0x20fa047cc2101ea 0xe1a087c8d1064e)) (q (w 0xd3200bc0170026 0x17ac3298a6f02fe 0x110c20d83d4825f 0xc20abc7af0e7a) (w 0x2342001c00301f2 0x279a018c8cf0046 0x83409a84170632 0x17141cc86531282))) (q (q (w 0x4d60cc816a81f3 0x4b20aec5011359 0x1714097412d8b8a 0x5fe278812f8732) (w 0x4c006419990ce 0x14a4273818c801b 0x63632987c48027 0x1f9433f84370d3d)) (q (w 0x147c33680b10fae 0x76e3aa896513d2 0x7fe2848519002d 0x66642d819910c1) (w 0x30b2106c6ad13f5 0x207a108c39f12ce 0x1ab40c1421385ee 0x1184093826e846b)))))) (q (q (q (q (q (w 0x49e33684f10986 0x90e0118b2b0065 0x2bf2129c33d0031 0x298c1cf425f80ea) (w 0x17ac2f8802084eb 0x79c19d82da8043 0x97612e80188513 0x132a16ecaef0031)) (q (w 0x181425842e78b72 0xc963168c9e863b 0x161219ecbc30031 0x62062c5ef018a) (w 0x139404f40f381e6 0x3960728018813f 0x621a6c44f1561 0x163c39342bd857a))) (q (q (w 0x12540478aa10cce 0xd3e24786490c7a 0x620ecc1d90031 0xb7c00c42db85b6) (w 0xcc6198801885bf 0x6219dc33b0031 0xb8c00c40ed81da 0xd5e49c801885c7)) (q (w 0x6206cc0d90031 0x3a400c40e181c2 0x3d607a801881d3 0x620efc1df0031) (w 0xaec00c42d385a6 0xce619c80188577 0x620f0c1e10031 0x7a400c41e783ce)))) (q (q (q (w 0x7be16081ee83d3 0x6216cc2d90031 0x261400c434b8696 0xd8e35e801886c3) (w 0x621c3cb310031 0x2f1400c439b8f26 0xef65ea8018873b 0x621dfcb330031)) (q (w 0x2e4400c43c3947e 0xfd65e6801887df 0x621fbcc0b0031 0x2e8400c44138826) (w 0x48e0918018882b 0x6220dc7ef0031 0x1ae400c44259882 0x2f605e8018884f))) (q (q (w 0x62125c24b0031 0x9f400c442d8e2a 0xd1e1a3801884fb 0x62218c9f50031) (w 0x1b5400c42198432 0x10de3588018886b 0x21b221cc7fb0031 0x87400c443d8582)) (q (w 0x11165358018843b 0x62041c0830031 0xe400c42b5856a 0x11962eb80188073) (w 0x620a7c14f0031 0x60400c446789b6 0x11a626780188303 0x1b8a239ca230031))))) (q (q (q (q (w 0xabc00c44778582 0x12062868018855f 0x1a5a241c8fb0031 0xddc00c448d8582) (w 0x42e085801886ef 0x62182c3050031 0x274400c417d82fa 0x11f623e80188963)) (q (w 0x3a06ec0dd0031 0x122400c400f8582 0xd261a480188583 0x62063c0c70031) (w 0x15400c448990ae 0x12d6550801880ab 0x62265c6bf0031 0xc2c00c404f809e))) (q (q (w 0x8ee11d80188617 0x62043c0870031 0x79400c4105820a 0x93e127801883cb) (w 0x62266c9cf0031 0x7ac00c43cd879a 0xa16142801883d7 0x62055c0ab0031)) (q (w 0x3e400c408f811e 0x133e60e801881f3 0x62144c2890031 0xc4814019869e) (w 0x10f621e8c0c869f 0x135e4f986270b49 0x18141cf851f07cd 0x10fc4df8b8887cf)))) (q (q (q (w 0x18142b685710a4e 0x2dbc2e983c4887f 0x127448a8183121a 0x243c2aa8883107e) (w 0x243226dc6ad0006 0x8c42e44df93f6 0x13540af44e390b6 0x135613f877682bf)) (q (w 0x1416193864f0d05 0xb9a283c0eb15d9 0x2e1421643a5874a 0xce01180328a13) (w 0x142e46a8a7b1851 0xfa286c63f05bd 0xcac5e34513896e 0x118460445178c9e))) (q (q (w 0x147616181428a37 0xd82291c0ed068e 0x7dc505436189c2 0x1fca294c13d086e) (w 0x113c29483a7181a 0xe7412e86ad1216 0x20fc29180ed06c2 0x9760fc891504a6)) (q (w 0x1e1c1b0c0ed1819 0x974324846f0692 0x199212ec8d105ba 0xa0c48a43498a1a) (w 0x137c5bc83990aea 0x8ec41f88fd0182 0x16dc5f380e301d6 0x1ab41e28b8d0286))))))) (q (q (q (q (q (q (w 0xc487888311a2 0x50a141c0070aaa 0xa0c179839d81d2 0x316c1ed42838712) (w 0x110c224896512b6 0x122c3c68291052a 0xe6432984a306d6 0xe2630285bb0aea)) (q (w 0xea407683f1021d 0x104c65d410f9106 0x17ac48a83db8d4e 0xc6408788fd0712) (w 0xc48788e31222 0x129a087c369121a 0x1ffc0e5838d1286 0x16ec2ba8b4d0692))) (q (q (w 0xfc6001890f0c0a 0x6741c687b912c5 0x26ec132885d0ffe 0xce416c823b170a) (w 0x23f41f8883f0786 0x1a9c65d80830826 0x43c12089150752 0x2dbc179860506aa)) (q (w 0x2434001890f1106 0x6040c189148107 0x1ab4001890f121a 0xa9c0ea82d4821f) (w 0x1e44495848505a2 0x1b9c4f989a50e26 0x78c20c80790dca 0x2a1c1358ba709c2)))) (q (q (q (w 0x88c3ff837f0632 0x1e1c0688afd00e6 0x136c31c885d0732 0x12745bc88fd087a) (w 0x181448a83a916ae 0x19541598b6f046a 0x238c4418911021e 0x24341418003121e)) (q (w 0x23441e285b70d5a 0xd8a03cc5550106 0x18ec17983470586 0x19a433388d10d4e) (w 0x1e45b785d3078a 0x19ec35780798aaa 0x39c1b88c6e8107 0xd2431e82fe81a3))) (q (q (w 0x43e07686650cd2 0x13c4260812f1219 0xbcc08788fd029e 0x1e448588d10106) (w 0x7562378c6e8107 0x6bc0f1c3550451 0xc48788e31222 0xd5c505813c8447)) (q (w 0x20fc0d3834b01ca 0x2444260822303c6 0x242c001890f11c6 0x39415a41e380f2) (w 0x78c27084f3107e 0x234417980791216 0x1472041c083122a 0x234417980ed0872))))) (q (q (q (q (w 0xc8a041c08311fa 0x13e465a41e389e2 0x242c073883f089e 0x16e42f5864d00f2) (w 0x23f2111c003121e 0xc487822303c6 0x155c48680791216 0x32d4172848a8447)) (q (w 0x18140f188fd089e 0x15d432685eb0b72 0x243c1118557121a 0x88e03c890b0006) (w 0x8a62ae898d1831 0x20c1118b571229 0x67c47486928447 0x283c30d883f0bd2))) (q (q (w 0x1f9414789890efe 0x113c5c489750fc6 0xc48785bf0c0a 0x1e44858a910c72) (w 0x1aa45bb885d06be 0x99611188830106 0x2454041818309bd 0xa0e001890f04ca)) (q (w 0x23f40d684c10591 0x36c3ff844f107e 0xb0c039823b01ae 0x24540a0813d00d6) (w 0xa9e03c890b04ca 0x45c16181d301a5 0x61415381131416 0x88c141865f0006)))) (q (q (q (w 0x6165f38b8c81a7 0x8ec06b880f107d 0x50409e806b0586 0x138424788fc83a7) (w 0x69426e82070982 0x1cc09b87ff089e 0x253c3f2877f0c7a 0x2a4442e835f03a6)) (q (w 0x88c132891501a6 0x4c209bc0791216 0xaac18b87ff028a 0x8ac118837306ea) (w 0x4dc57e878714ee 0xd7c0c281d301fa 0x197c069885d1522 0x242c13289150506))) (q (q (w 0x18fc31c808300f2 0x4c658780d38446 0x13c44db801911f9 0x1e448584e109f2) (w 0x8e4123413781a6 0x21c1bf83bf04f6 0x92c354810503f2 0x4c446880d31106)) (q (w 0x11542608cb2828b 0x6b430285c10532 0x21c07687ff11fa 0x1e44858003121e) (w 0x4c446880d3114e 0x21e0a28915026e 0x78c4868c0d0581 0x1e44858003121e)))))) (q (q (q (q (q (w 0x51448a808703a7 0x81e16e88fc810f 0xa4c1f34087810e 0x53465a861d0896) (w 0xe7c180852b0a3e 0x1f343ea89651312 0x242c47189110d06 0x2454336813700f2)) (q (w 0x229c2e08605028a 0x4de001890f01a6 0x193447e825d1219 0x56c13581370c9e) (w 0x51448a80870632 0x21e09888d11106 0x21c069c0d31431 0x3940e98206810f))) (q (q (w 0x2344043883f04a6 0x34c0a289150262 0x34e0728142810f 0x3204ec09d1055) (w 0xb7a006c46f08da 0x25944d3413181c2 0x14bc65741379292 0xf5a0a2c94912ca)) (q (w 0x12fc01f41d39342 0x88e27f8504840f 0x8ae1ca844707a9 0x8c629c853f07c1) (w 0x8ee61b826d0bc9 0xafa125cb9d0065 0x293c174425d8f4a 0x1a62132c6050c5a)))) (q (q (q (w 0x9b6335862b1316 0x13cc0d7844f10f9 0x1e6011807884f7 0x10ba141c36706f1) (w 0x3ba149c6ab0a1e 0x51a153c2930516 0x9ac062851f0e0e 0x2a1c4a087ad0fc6)) (q (w 0x96c3cd89f312ba 0x15f432a84fd0aea 0x181420c83e30162 0x51c0e48900828f) (w 0x2d5c5cf86390b6e 0x21c43f834f120a 0x1aac153883b00f2 0x2d0a0a3c2f70526))) (q (q (w 0xbdc07741c98006 0xa4e56b881e84b7 0x96a153c4991245 0xe5a12dc0a10516) (w 0x20ec03c80d50016 0x23d215ac14704b6 0x17ec22e843f154e 0x15c431c800b174e)) (q (w 0x3545ab897d0bd2 0xd3c355883b00f2 0x20ec03c8bc9028e 0xafe15a833504b6) (w 0x2a9c5fb80db0119 0x11741318017001a 0xae42b88507080e 0xcd41a28a87057e))))) (q (q (q (q (w 0x20ec03c80d5056a 0x1aac0a3800b04b6 0x284077400d8302 0x236050833e80f3) (w 0x233a06ac2fb00f1 0x8c06a80ef8142 0xbec40f40d5801a 0x3406a88d1028f)) (q (w 0x96e006808301ab 0x1ff44dd842d1699 0x6740d580a109c6 0x2843fe42638046) (w 0xfbc506813c856b 0x32ec4dd863f085a 0x1cba15cc0a109c6 0xa3c15fc36f1132))) (q (q (w 0xb0e01182b906a6 0x142215fc353057d 0xa6c15f42c985b2 0xb2415c8b4d056a) (w 0x8c18c82630586 0x4942b383c304b6 0x3bc1ed80d5001a 0xd2c12d8023011a)) (q (w 0xc2046c00d07b6 0x23400682f30142 0x1314041881e811b 0x28447e40838046) (w 0x356006808d0106 0xae4077c53d07e5 0x12cc1a783b305e6 0x35404180a10062)))) (q (q (q (w 0x12fc03c800d011a 0x1e65b7808d01aa 0xca041c1bd0dd9 0x259c10b408d926e) (w 0xac58a40d5985a 0x6f62dd84a28057 0x85e18882811095 0x96e484893d10b5)) (q (w 0xa4a0a3c087028d 0xc9464c4263810e 0x51e0a388d08503 0x872149c1f90f05) (w 0x1994149841303c2 0x98e1318087103e 0x51a149c9bf0d3d 0x1652131c2630d52))) (q (q (w 0x21c10942b58ba6 0x31ba131c2630427 0x21c23580ed1802 0xcc40af80bc8573) (w 0x120c213838b04a6 0x3b405b83bd04fa 0x2f41d382b8817b 0x57e04383bd06c2)) (q (w 0x1042116c22d0051 0x7cc34182b112a2 0x19b4001891905be 0x13fc327850d096a) (w 0x7e412980551082 0xb41cd80290632 0x2dc42f839d0dee 0x21c47f80e90012))))))))) (q (q (q (q (q (q (q (q (w 0x1b6c5b7400982be 0x102004c0e90012 0x260438009086a 0x200401485271809) (w 0x504033806b12d2 0x16dc302815f8236 0x337458480ff1232 0x78401442b98006)) (q (w 0x2415c808683c3 0x21c004811b07ca 0xae632480348013 0xb7a15fc053111d) (w 0x792161c0d9057a 0x7a426541e58676 0x24465a890283d3 0xf22164c44f0bd6))) (q (q (w 0x1ec21a8b8d00d6 0x9d429a81990232 0xb2448089210982 0x8641a0867b0016) (w 0x196c001844f0aaa 0x21c0048b090b6e 0x2e3403580408333 0x21c54c81988593)) (q (w 0x66466e80548333 0xa1410b4199810e 0x864043819919ba 0x2f20ccc0090aaa) (w 0x31ec17840bd86c2 0x26943c8826685ab 0x10d421b843284cf 0x193c2608c9885bb)))) (q (q (q (w 0x15843bb896504b6 0x96e22782170e06 0x63c187823902c1 0xa2412d898103d6) (w 0x192422f84710a4e 0x2fc022825712d2 0x10408d8c0d0282 0x49415f84350baa)) (q (w 0x196c05e828500aa 0xb740018b0919ba 0x2c240f485d4817b 0xf1c2c641618006) (w 0x166430083e305da 0xfbc2ea864705a6 0x79415180b702c2 0x2c2405e800701d2))) (q (q (w 0x21c0cc800319ba 0x237a004c0090aaa 0xae425740bd93e6 0x58608d813f0096) (w 0x50a078cb5d01e1 0xd2078c0f10736 0x155c01441998c86 0x4f4091803483cb)) (q (w 0x3c40048497181a 0x50c016804081e3 0x1d341a7402d981a 0x2e7c4bf83488247) (w 0xd3a0f4cb6f0d5a 0x8f43bb89651676 0x1ff4188866d0a5e 0x2a4452141eb907a))))) (q (q (q (q (w 0x8e6327849709e2 0x8e44208b3f10bd 0x7cc5cb42398c9e 0x8e447f82190052) (w 0x94c18c80031232 0x14f41af81f900aa 0x7a4078800910be 0x172c1c985908473)) (q (w 0x42c02884e102fa 0x30340a181850032 0x8e454882190052 0x660f48009092e) (w 0x15400c89370245 0x2411c80f103f2 0x50c02780748033 0x13e00c80ab181a))) (q (q (w 0x2ac227803b03d5 0x2b2c392834e8077 0x19b418c803a80a3 0x7e402a80090a5e) (w 0x3c400c804f04a6 0xb2a01dc0090976 0x6409d813d0912 0x140c3e640198076)) (q (w 0x13fc00f86830052 0x864027403b8c9e 0x16fc1d9803b11fe 0xc48c86050cda) (w 0x7e402a83190012 0x94c00c88411236 0x2eaa00cc1e901e2 0x10340cb818f0662)))) (q (q (q (w 0x175402282891302 0x39408b89bb0282 0x10409280530b3a 0x2e7c00c80e901b2) (w 0xee35686650c7e 0x53c4308bd91201 0x64076800916de 0x60402182350d5a)) (q (w 0x1d3447f403b8076 0xec00c80ed008b 0x9cc0cd404f8012 0x17c44d689f312ca) (w 0xcb419087550a6e 0xecc28985bf1546 0x210427f8b390486 0x1184336826f1236))) (q (q (w 0x2c425b80330c9e 0xec00c80e5017e 0xa201dc009009e 0x5940ed404f80d6) (w 0x219455180050a6e 0x12dc27f8461186a 0x1f5c3aa89651292 0x19b4327824313d2)) (q (w 0x240c05f80b10066 0x394001884501da 0x16004803b0032 0x210a004c0610ec1) (w 0x218200cc8450306 0x6201dc2350eba 0xafc01d8609163a 0x19b400281250006)))))) (q (q (q (q (q (w 0xee5cf85d30d5a 0x1d74080861910c5 0x2e7c356803b11ee 0x49400182bf000a) (w 0x167c4b9403b88c2 0x9844ae87e50b42 0x2c7c3b1876714d2 0x1184338853d06be)) (q (w 0x2029c3b30566 0xc48c86090b7e 0x14c42f82c51236 0xc15f803b1232) (w 0x19b449b8005024a 0x625b80050182 0x17041cf8b471371 0x19b428b403b8c0a))) (q (q (w 0x2e3416b804080a7 0x12030c0030e56 0xbd400240ab8182 0x406260817e81e3) (w 0x46403d872b0591 0x454395410b8006 0x46c0bb413b8006 0x218c11a885e829f)) (q (w 0x185c35b41658006 0x53c02083710032 0xc00286ad046a 0x15f400080870276) (w 0x17ac07880290732 0xe9448c41778b8a 0x4040b2835f02ee 0xa408583990006)))) (q (q (q (w 0x3c6000808701e2 0x1ec5c6896900e9 0x1fb414c800880eb 0x12ac1d6807510c6) (w 0x2182004c0290006 0x2ac03aca990216 0x29940788001010e 0x40626084f1089e)) (q (w 0xc48c81671241 0x5de1b8804082cf 0xa454c814f1086 0x1f7c4a882f500a6) (w 0x4ec002835f1646 0x21c078810102ce 0xadc02040538002 0x1994356815f10be))) (q (q (w 0x59c2df860500a6 0x196c09d80f10202 0x1eb2000c001010e 0x2fc4293862104fe) (w 0x42c03080290012 0x181407f84c1089e 0x219c08c8003125a 0x4019808719ba)) (q (w 0x21c66e892d0b7e 0x2600080030066 0xa4425814f02ed 0x4ec18e82f5033e) (w 0x24b400284c1089e 0x337407f80090006 0x60008033010e 0xc08c825700f5))))) (q (q (q (q (w 0x138404c40098cb6 0xa43bf8a990ac2 0x113c60c82f50fca 0x10c09282bf000a) (w 0x67c639892d0c0a 0x212c235800910ce 0x448480ff0116 0x21a029c00319ba)) (q (w 0xc49680618e9a 0x1a4a045c05301fe 0x7f41d5409991ca 0x17fc152828281e3) (w 0x7bc5d141018d22 0x1a541a18335150e 0x124407583eb0202 0x2640ff851901e2))) (q (q (w 0xafc0028b7713f6 0x1aa402981250006 0x22c5ab863d0c72 0x14c03040998156) (w 0x22c00688ff069e 0x112029c0010132 0x2a642e98087173e 0x140608001069e)) (q (w 0x24040c18052808b 0x186000834f008a 0x21c655810b15b5 0x16e40018051089e) (w 0x142f582f50052 0x23fc1a780451202 0x4030866d0d5a 0x344421400180a6)))) (q (q (q (w 0xe7c3ef89510e96 0x2a6403a846b0a6a 0x4002874d010e 0x245a022c0530bd6) (w 0x15c2028ca99169e 0x218457184e10376 0x1dc400c89bb0656 0x18f463780db01ce)) (q (w 0x245c35686651806 0x400286510006 0x14c2f58051010e 0x263c29d88a48033) (w 0x18144b28b23073e 0x1a0c56e82d080c3 0x5405a408b8ca2 0x444073802d0286))) (q (q (w 0x22c18c832b1082 0x77403087cd0e1e 0xad42c982b30396 0x174c356863b0c7a) (w 0x21c00c89fb0aae 0x17c42f9804500a2 0x2c42ec85e90bd6 0x14c3368001000a)) (q (w 0x186c2278916802b 0x19942ab85b70d5a 0xe4c31e82e70cce 0x40298495091e) (w 0x2104356837e8033 0x186c30e844f051e 0x138400c80e70b7e 0x1a0433f83190656))))))) (q (q (q (q (q (q (w 0x19443e6878d0f5a 0x66000800500a6 0x5945cf85d310c1 0x28d40a0811710be) (w 0x2bc020808700d6 0xc15f80db01d6 0x1160008053024a 0x11bc42f820d18dd)) (q (w 0x303409e80410226 0x12a2028c0010db6 0x196c03a846b16d6 0x114028852f010e) (w 0xe7c29389f30002 0x181400a801912ca 0x2c8c1af80530cda 0x19b400a801912ca))) (q (q (w 0x56055860500a6 0x218c043846b0011 0x25943bf894f0402 0x1d2c27c87cd0fae) (w 0xc0008053000a 0x1f1c5204009802a 0x199c2ea84e10c8a 0x1b6c1e8802f063e)) (q (w 0xb429784bb1806 0x46408980870f12 0x14c33680050ca2 0x30340a18111089e) (w 0x54004884501ce 0x21a00cc0010006 0x10a402084bb022a 0x1dfc0608a1106e2)))) (q (q (q (w 0x64431894f0fca 0x4440738143181a 0x14c0928009108a 0x5400180050002) (w 0x31bc195849e8013 0x2dbc47b85d3185a 0xc5c987df12a2 0x1444dd82968033)) (q (w 0x435686651806 0x14611f81c8808b 0x25c22b825f0081 0x10bc2a485110ade) (w 0x4402285d500a2 0x18f4601801910c6 0x2e7c3568665010e 0x540048919169e))) (q (q (w 0x40298003000a 0x13e40d48a468003 0xe0c12e8b228013 0x25444f98965020e) (w 0x13d427287af0f5a 0x17ac2ba8cb50c36 0x1814227866d0ca2 0x13d465a40118b7e)) (q (w 0xc48740158be2 0x6bc0d3882c8033 0x146475841c808b 0xc52029c4c71441) (w 0xc39540618a9a 0x1d6001812080d7 0xeba045cbd90065 0x130411540978976))))) (q (q (q (q (w 0x2ae26089468133 0x9da057c6110165 0xe1409c40b3896e 0x306138823a816b) (w 0x9b2068c1a312c5 0x19f42bd40e78c4a 0x7c2ba8421037a 0x2574562820b0052)) (q (w 0x2cc2be82a70ece 0x21c43b189411586 0x193c2dd8461096e 0xa200fc3990066) (w 0x76401440b3854a 0x40614f802881e3 0xa2083c2ab0051 0xa84014410b8ba6))) (q (q (w 0x48610f80288223 0xa2039c0730051 0x1bc014407180e2 0x1a6034802880df) (w 0xa209cc1df0051 0x884014414f83f6 0x596113802882bf 0x1752014c2250051)) (q (w 0xc4944167840a 0x209400088d682ef 0x1e84146417d8006 0x259414641818fca) (w 0x26c52587ad13e6 0x604542842b07b2 0x26e30383b108a2 0x2c2208bc1170595)))) (q (q (q (w 0x1c440341858216 0x66e38c8ccc831f 0x42a0d1c9f3170d 0x12fc4858b0905fa) (w 0x12bc1d6803a8377 0x196c0c5811f0a4e 0xe9c58a403b88d6 0x7660d98cb48393)) (q (w 0x181404784e114de 0x23e2f585b90c9a 0x149c04183cf1955 0x12fc020890b0316) (w 0x17ac2dc866d0836 0x6ec48b808f122e 0x247c4bd8472811f 0x234c26288ff011e))) (q (q (w 0x23c0018918811f 0x9943dd408f85ee 0x186a0ddc9f312ca 0x1e343d682e707a6) (w 0x20820eec5eb0b76 0x23e469808f0002 0x83a0efc43b0285 0x7a64b28b8918aa)) (q (w 0x23fc076846b05fd 0x72c56184a70caa 0x7c4310828f0052 0x260c5f283cb079e) (w 0x15d432d86670c0a 0xc48c8185122e 0x77e55c81de83d7 0x17ac1e583cf0915)))))) (q (q (q (q (q (w 0x245c2ba864d058e 0x181435786690216 0xda433d80031232 0x78421841ef811e) (w 0x77e0ef885e83f7 0x23a077c3b301dd 0x6fc35141fd85e6 0x25740e587e305b6)) (q (w 0x1e3447f81eb094e 0x181409f81e901da 0xc48c85750b7e 0x23c0fe82f906aa) (w 0x4e417141bf8cb6 0x13240df41eb81d2 0x2ae442f80ef1216 0xbe426681eb0082))) (q (q (w 0x1814385880103fa 0xc48c85bf011e 0x7c416a8be4837f 0x4e416f80290562) (w 0x80607e84c901d2 0xb64020814f0051 0x4ec100813f01d2 0x77a014c0031232)) (q (w 0xa4485820901de 0x20040df83c30222 0xd5430288870e16 0x7f417c81ef123e) (w 0xc48c85bf011e 0x19cc10d840a8053 0xd441e583cf0c4a 0x83c09488df1162)))) (q (q (q (w 0xa43d689f312ca 0x23c473857506aa 0xc48c85bf0c0a 0x247c0fd82088053) (w 0xbe40f7810b030a 0x7f42df8029122e 0xa60018919011e 0x3be41082fb011d)) (q (w 0xeb429382030dd9 0x44632d8ccd0db2 0x23a014c02901dd 0x11ac0cd41bf85f2) (w 0x12e0258ccc8337 0x12a015c02f0055 0x1324077402f808e 0xac01787ab00d6))) (q (q (w 0x2082015c0290cb6 0xac47f802f898a 0x11c0df804e808f 0xbe403840478052) (w 0xa4047813b0082 0xac47f802f008e 0x23fc21d81d48057 0x13c03887ab096e)) (q (w 0x6fc015890b0052 0x7ea014c57d01de 0x12dc08588ff05e6 0x242c014891701de) (w 0xa604781bf0056 0x29a43f180fb1161 0x16430287a112ba 0x446983b30052))))) (q (q (q (q (w 0x3f400189190aea 0x13c23780408057 0xbe0c7813f18de 0xba023c0010ad5) (w 0x7ea015c9170056 0x3b4015802f8216 0xe4333402b808e 0x245a023c10b03c2)) (q (w 0x44698047058e 0xcc00189190766 0x234c179802b11fe 0x16fc613402b8002) (w 0x5540ac80408097 0x1660c9819702a6 0xae01580010665 0x1c40af82c30081))) (q (q (w 0x2dc41c0406b809e 0x3be17d8820811f 0x7442c240fb8056 0x17dc5a886510bee) (w 0x8b20a9c6510652 0x53c024824701e2 0x53e00688ce8093 0x5560f584cd0f01)) (q (w 0x102024c04902c9 0x242a0acc04f00e2 0x1741f0415f8056 0x116422b801680bb) (w 0xdf40808896802f 0x9a4204845a831f 0x20604080a50722 0x208a052c15f1041)))) (q (q (q (w 0x44c0ac40918122 0xfd401241138286 0x94c06e82c0804b 0x1a3c0b0825882bf) (w 0x1020c9c27d01da 0x102034c06900de 0x3ac020406f823a 0x20dc0cf885481d7)) (q (w 0x10044774045808a 0x11043078514823b 0xd342b141978a66 0x198a0cfc44f098e) (w 0x2bf402041bf8216 0x46c071804083a3 0x3c246819a8237 0xc23589d30552))) (q (q (w 0x56437e400f8cb6 0x274c15480db0082 0x13c446e419b88d6 0x108a0eac8cf11a6) (w 0x77e32d82f316ae 0x208a0f7c6050525 0x2094413882b0022 0x2c400182f70023)) (q (w 0x245c336808283f7 0xeb40fd891901fe 0xeac176811f199a 0x149c06f82f503ca) (w 0x30fc4e982a9001e 0xc270846b01ee 0x3e00581df0cb6 0x37e49684f11205)))))))) (q (q (q (q (q (q (w 0xbdc0fdc9eb1039 0x3e0ef800f0abe 0x3a0f6c60d03d9 0x3e1798423169e) (w 0x45609e811502b1 0x22920fec00f0286 0x4443fb85ef0136 0x181408c8ab90916)) (q (w 0x8bc1768041089e 0x149c1c983ab01b6 0x3dc61f89d30552 0x13dc27388cf08d6) (w 0xc05884e109e6 0x15d432a88d311b2 0x5f4000818511aa 0x2c179800f024a))) (q (q (w 0x7f408d81408137 0x26c41b813b02b2 0xbd4007800105e6 0xacc0dd878c8137) (w 0x19542ba866d0a16 0x235446785b90086 0x196c0c2819b0516 0x4270812502fa)) (q (w 0xbcc007809b042a 0x26e0058246801f 0x298208dc00b1301 0x2c0ad419b8016) (w 0x7f600583c282b7 0xc3a100c00b071d 0x2c08142038016 0x81600584808207)))) (q (q (q (w 0xa1a07bc00b01ed 0x2c0e342098016 0x1660058058838f 0x1220c7c00b031d) (w 0x13542ae400b8016 0x82e29a82288093 0x74a106c11b06f5 0x5620d3c1a70a6a)) (q (w 0x35e0a0813d01ae 0x74e180898d060d 0x1df4299852b0389 0x7161408399072a) (w 0x66e0cd80b30419 0x121a0e7c51f039d 0x7162278565038a 0x79417b80b10021))) (q (q (w 0x4632d800316ae 0x177c46c835503dd 0x4413c420d8bb2 0x83c0088a26841f) (w 0x16fc2e289208023 0x4617a8010841f 0x17ac537860503b1 0x83c46a88d703b3)) (q (w 0x240c262812e8433 0x794411421f9242 0xbdc412858b03b2 0x194432d8003001e) (w 0x77e00881df01fe 0x77c00881b70606 0x494179817c8023 0x25743f18c18836f))))) (q (q (q (q (w 0xeb408c86ed10aa 0x432d847b0db2 0x11440d41df8c0a 0x149c0a0811910aa) (w 0x181400088d503be 0x58c0db844f05e6 0x5640c2800f08d6 0x21520b1c0110276)) (q (w 0x233c260820b00f6 0x40db860505e6 0x3c227813b02b2 0x41fd81630022) (w 0x44000856b0022 0x1944179821882b3 0x3fc0c280010006 0x56432d8cbb0aaa))) (q (q (w 0x3e17a8011001e 0xeb42938313073d 0x4630284af095a 0x5660cd8209031d) (w 0x58e1fe83f90915 0x19b41dc853b0105 0x58e2018162831f 0x13e43a5895319bd)) (q (w 0x26e059809a8337 0x802053c0a70399 0x162033c06700da 0x36c07540598236) (w 0x146a036cab90286 0x13e452340b3896e 0x211206dc6510656 0xbdc05240eb8e9a)))) (q (q (q (w 0x66e0cd883e836f 0x3ae0cd81c301d5 0x3aa0cdc74d11ad 0x36a075c003001e) (w 0x2454336883f089e 0x14bc075809481b7 0x25600780db0006 0x3ae25d84c7103d)) (q (w 0x165204ac00f012a 0x11da0e1c1e50c76 0x3c131874d05ee 0x73400781b6839b) (w 0x207c0d480da839b 0x25206dc0eb107e 0x1d3426c4095839a 0xc00780db012a))) (q (q (w 0x25600781b7039a 0x400182f30335 0x21c015800f010e 0x1b204ac00f012a) (w 0x3c109406d80e6 0x209c00088d881b7 0x208c00088d481d7 0x207400088ce836f)) (q (w 0x41798836839b 0x53a0efc2f71016 0x3fc13180230142 0x207a011c555001e) (w 0x54c4524201810e 0x63c12085370a02 0x6dc04181d90aea 0x2c4334810b0cda)))))) (q (q (q (q (q (w 0xecc195865101d6 0xbd40be800f0402 0x4001858b0d5a 0x20e04a82f70046) (w 0x18144b282ef1645 0x84280873682a7 0x1f3439d86830d02 0x1b43fb845302a6)) (q (w 0x14f429b853b10aa 0x19b423c83b3007e 0x25941668b9a8043 0x70a01fc60513e6) (w 0x6dc4ce85e90396 0x1c3c0ee868105a2 0x3c100803f0f9a 0x5f430282b30ca2))) (q (q (w 0x1c4277403f8cda 0x61a036c143027a 0x4340c0816f02d2 0x215429e835f15c6) (w 0x8401f80bf00da 0xcac32880eb0162 0x5f400782010766 0xc1178215102e)) (q (w 0x233a010c09505ee 0x80404180210166 0xbdc011832b001e 0x42c3344021812a) (w 0x8617980208047 0x50201fc0d510c5 0x840ef406d89de 0x20e13189148043)))) (q (q (q (w 0x73204ac19b11a5 0x44c06b40b385ee 0x19a4085807882d3 0x1d340be416f8d4e) (w 0x29410082f3030f 0x1012007c00f05ee 0x199431e83dd0552 0x8c28886ad0ae2)) (q (w 0x71c40b40238d5a 0x84007802305ee 0x854007402385e6 0x2032011c0230337) (w 0xab20e1c8550002 0x13ec23a89ad0772 0x2ca0eec66d08c2 0x1ab40ac40238046))) (q (q (w 0x5a407184ee8167 0x70c059881701ae 0x3c01180db0116 0xbcc0cd82f70042) (w 0x8625e8028801f 0x1a72011c03d0081 0x2cd2059c60b0a66 0x2342013c05b004e)) (q (w 0xeb4666400d801a 0x35e0a7890880b7 0x26a006c00d1229 0x86c226409b8202) (w 0x3448540db9392 0x35e06b88fe801b 0x64a071c63107fd 0x53e00789cb0cb6))))) (q (q (q (q (w 0xba0b4c00f00aa 0xaa017c2f9001e 0xbc249817d0e9a 0x3b402a8169010e) (w 0x722015c00f024a 0x1d34052402f81ea 0x15600188250142 0x3fc0c2874d0105)) (q (w 0x20ac17e8003125a 0x15404141258056 0x156092802b030a 0x4940fc86a9070d) (w 0x1540158a5d001e 0x7e410e8ac08057 0xbec04a4055801e 0x20c02a800302d3))) (q (q (w 0x2840f081850216 0x496007802b024a 0xae09282fd0055 0xed2092c2bd0261) (w 0x3c0174131801e 0x186c2958b3c805f 0x181444483011646 0x4920c9c0b10cda)) (q (w 0x1bc3af4125801e 0x218a01dc1c30076 0xe8c3c7401b8036 0x87431d83650b2a) (w 0x19ec0f0810b03ca 0x2a037c00f0056 0x19a410e83750662 0xabc020800f0cce)))) (q (q (q (w 0x614085812511a2 0x133a005c00f03c2 0x1ba092c00f0a22 0x94c182419b85f2) (w 0x7da0e4c00f01e6 0x724405803b09f2 0x2c24357844f000a 0xbc235865b1396)) (q (w 0xac33d820102fa 0x66c00585550006 0x66c00582fd001e 0x2c0cd81868017) (w 0x2c17e806e8017 0xbf400288208017 0x66c037821511a6 0x81a005c00f0016))) (q (q (w 0x8c095402b8a7a 0x3c05f80e901b2 0xbe061812a8047 0x10201dc1a10639) (w 0x3c0728c0d086e 0x9601282e280df 0x23f406cc2f90309 0x734005834f0e9a)) (w 0x2c01240e98016 0x6141004025801e 0x19b8066 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581209),(1,231),(2,12953264180),(4,2535603292888472269315779217039385),(5,1876181),(6,963838496421363776),(7,53),(8,609131486839519501197083730018),(9,29319808829440770737152022),(10,37783211976013254931120205),(11,123709689569425),(12,14362132566),(13,569500175142614678785609105473),(15,463926292795531286),(16,123151275712537),(17,6896398119930356173208365885464654),(18,127558718292132),(19,99135754568064468762435589),(20,15033172057),(21,56630687555609),(22,90719978160274),(23,556758446825498170271142400296892080791558),(24,1139528367697559616),(25,8322211925),(26,103366039601204),(27,463926293265129510),(28,9113736533434378256436),(29,3800466176731903156249),(31,569500175253295145426553937980),(32,9798992004),(33,16913277052),(34,864778000343506977),(35,125908308885544),(36,31133418946815949315637289),(37,563006582968270886),(38,13208765033582005379113),(39,84121834545192),(40,1008893187613794337),(41,116558433886297),(42,139103791751332),(44,67102504206530928702570628),(45,1108003720128544839),(46,262470492037476332793661702193),(48,118211392823431),(49,1010273924621897149609019056194),(51,950343643813781641),(52,80274080735272),(53,1049422835011190824),(54,7084265880766987141184),(55,86321931632785),(56,84121834528808),(57,84122371432488),(58,122060220833998),(59,945894393487067510901983453235),(60,139103523578070),(61,118208171548808),(62,126034354072504369630445588),(63,257522661590296903729451401248),(64,554653963607405377577806864520),(65,14362312790),(66,272378244293185377884856254496),(67,14362550358),(69,5839167519),(70,6510272597),(71,196271214993468),(72,609135416032909696677781872664),(73,12101532535097787621393),(74,1035951072483139648),(75,436896997912608790),(76,12101532540046731223110),(77,106115355779112),(78,9297843639466133823521),(79,37782510941183411803963424),(80,16980386005),(82,123159664394264),(83,157908632611575594529713414576973405110278),(84,9335047910074916995096),(85,3726679198787932004381),(86,15200639593673986449444),(87,549496336056885295),(88,67),(89,210014908981327),(90,252565763055637102942576877574),(91,118208171548820),(92,7932807100958975205428),(93,309521886043736398337828691993),(94,227056064151631),(96,14094924818162213330991),(97,15089819494548301324294),(98,911231467592125662563314450477),(99,1013430326977044532),(101,522478036491845691),(102,12618099920905955893270),(104,1441187618913247249),(105,86321931550772),(106,4612140929822870700063),(107,954831297166606400),(108,15369691201),(109,4103486858385460435806502781271592207036809233),(110,86321663098932),(111,9298194957618987671645),(112,117107988783156),(113,484581366410975943123605369253706682712100),(114,86321931657268),(115,881489780646695517812570234948),(116,125900591628312),(117,7181172760),(118,117108257234996),(119,123155503644737),(120,95118829191208),(121,117108525670452),(122,117107988668468),(123,122060556394709),(124,15385147562958430838836),(125,123151745474625),(127,16912449632),(128,106114751782952),(129,1153060607593291964),(130,139101174480948),(131,106114751537192),(133,15638241320),(135,140751783796788),(136,7933059300886022234174),(137,716156463526084648),(138,968358042457415720),(139,87421443301508),(141,106115691282591),(142,126449743429699),(144,128104984256552),(145,116554742816852),(146,123709354033309),(147,4612149942521160179737),(148,1612345848116297775),(149,6896306499370610969426579408715782),(150,563005484463005721),(151,563005484933251157),(152,117110941712541),(153,1657393387718156329),(154,4612140929820588744729),(155,15237506052526053187606),(156,90718635196456),(157,14429659283),(162,15237474528977929035798),(163,14362869846),(166,37782953658532082238308398),(167,139102651064473),(168,13134604257418516668452),(169,124826203029659881677971526),(170,58035376006398329739444264),(171,15348177515266613829700),(172,1153027618150522920),(173,106115557081140),(174,20771337604794015790745954374455230493),(175,1031430428077113396),(176,74356870853012241870020660),(177,35062907520950355328999501),(178,1044931881714614312),(179,128108541542441),(180,1035951072483139609),(181,4612140929820655869981),(183,139103322161192),(185,12544222866020157857817),(186,35062907538965853551067172),(187,876646),(188,7221384601927126756510564241031172),(189,563006585048645680),(190,6845628440),(191,563005485268795477),(192,1927597822032199750),(193,1153027615868379237),(194,15369691176),(195,53332152942616),(197,122060220833927),(198,30528955996469639669587993),(199,563006585048850511),(200,1108007568553459795),(201,520012603678563753482849055049290193666080),(202,10268770325),(203,3800466176731836301344),(204,138001326964788),(205,1031392490093346840),(207,31435650401707510638837785),(209,15237762766501980201058),(211,3800466178930926690335),(217,115154464458373869058433105),(218,12987070831177165414425),(219,125351036977176),(220,272379453477272923643918811168),(221,8377244297791732624500506713931826),(222,1603340847884836949),(223,140753999011880),(224,126454038577217),(225,86865713807384),(226,168799330030046936407691739147728683532308),(227,123709353599129),(230,116553870213144),(231,63478100997842725760159338357032550416),(232,84121767428228),(233,4501469478079238438991),(234,9298167936027263213632),(235,125357211713636),(236,4612208493165680566364),(237,103065538330643600620863566),(238,170158797820731854490010561390054348275756),(240,125905154768936),(241,563006585048932437),(243,125905692565556),(244,15237978961274326540350),(245,846760851511083048),(246,309518561423967999809823391788),(247,4501491999926404120638),(252,139101174472756),(253,9298113859840010592280),(254,139100905914420),(255,139103053717710),(256,14362001432),(257,869298093988085919),(258,1153045212618285108),(259,56631157776409),(261,4058720595963397406751),(262,864749959307386960),(263,15436906601),(264,563006585048907836),(266,1843241),(267,1135023664799686749),(268,69521647207898644818395200),(269,32946955232168386186657838),(270,135802303840308),(271,69521647297970636426280985),(273,14020088513048594620445),(279,126456722956352),(280,15053020597939398524959),(281,1751958533056086060),(282,1013416027419893861),(283,563005484933242911),(288,563006585048645692),(290,37783433336942139714289744),(293,391859901187743773),(295,9298118361792853803060),(297,106115556941876),(298,229252201406490),(299,9076834030390988685449),(305,16980295766),(307,8539359940027922518127952668426292),(314,37782732329137192953380944),(317,35062427820017901803642900),(325,16980386007),(334,752686888506613150203798298633),(340,120960574963845),(349,12550823988),(359,262474421304676029165612883972),(365,103366039732276),(368,12986944725439259861017),(369,103365100077108),(371,1603350193733673028),(374,123160269267102),(384,1720442134777831503),(388,968361341327933576),(389,138546787024920),(390,20771337592410081520240228793716146205),(398,3800466176731903164447),(407,262462633392378466706752110620),(411,68914417101837637952241694),(414,103365099290645),(416,125358553669749),(421,139100905775156),(423,14227914836),(424,210014103412795),(437,4280131070491999371312),(443,8412674679791175106612),(452,267427088820346116531546497086),(463,210015110357086),(464,108202919607636519708975187),(469,125358017388676),(477,13134824938198639894629),(479,1153060604707446836),(480,563006585048907817),(486,126037453125510952060100660),(496,15053020595190753755202),(500,2353026940507877405001654595010628),(502,1135030266232430748),(505,3800484194428276711455),(507,968361341596360756),(519,7822284264151601283133),(521,9445872512250003554356),(522,8458230301613315836432163663282228),(523,13134644787616005259300),(527,886464203882927368395280736324),(530,869298640253255708),(536,1044952222545420340),(539,84122371399732),(546,103364630306868),(562,1139500876215558196),(563,139102516387892),(564,139098758209588),(574,959348643239198744),(575,12544200349672429617172),(581,287235338559212775893325447236),(594,37480722248663321169739820),(597,122060220711062),(600,117110606028852),(602,116009483796532),(612,8265109703064537825376),(614,103364361871412),(617,123615026459538941398024208),(619,15237537586520611676198),(620,8486204919017993150497),(650,33249039131139350811099168),(655,25636487227),(656,15385021453371428806681),(658,2535603292888878138225495933976605),(699,12544240882069076066324),(703,124826092403235885767188519),(707,125354526933057),(709,126454038601752),(766,702645111263600673),(870,3318025),(871,3350793),(878,76170591758968490734878868),(884,14020088513050674995245),(887,3547423),(898,1819512527466643500),(899,1842030525603495980),(913,196275644375143),(916,126035018123768025208995866),(921,3547457),(931,14020088513049668231213),(934,6913007703),(936,15532708012996233412658),(946,37782141889192951520952351),(953,25636356155),(959,3514721),(968,3449189),(974,3449191),(986,9298194926832661831741),(992,309517654471344368206515503124),(994,35062427820024499074736153),(1092,36876037964426220803850272),(1097,15237506058024618049574),(1106,32039854985043497655459884),(1110,115461750888668854173417566),(1135,196819494387791),(1142,1585320401322639385),(1155,14020088509751603241019),(1184,3416421),(1188,3383639),(1191,210015110307871),(1192,3416445),(1197,210014909030462),(1202,3383679),(1203,3137917),(1213,141295566454848),(1220,3481969),(1222,3137889),(1228,3416405),(1231,240188780772721991280061104160),(1239,210015110414398),(1242,563006585048629286),(1249,1720443784045273175),(1252,262470492037476332793191841836),(1253,2097367),(1257,120960709206164),(1268,3514709),(1273,3383655),(1275,210013231210558),(1278,31435650392710207122964488),(1281,15237433991633413062678),(1282,12618036865563303231507),(1304,3449161),(1307,4058752123909970575408),(1308,257520848017082022251299340296),(1316,1135032458745126981),(1317,1657385142991986736),(1330,4612122918174683955231),(1335,208915598712924),(1341,1026926273861558336),(1346,3514697),(1370,3726679202636424069152),(1372,87421443252359),(1376,139104731594945),(1381,126458065182804),(1384,864776896871931929),(1412,1900759),(1413,11806208975238779371537),(1416,4612172464368661545008),(1421,37782178872765186920652825),(1425,210015110357054),(1440,3137893),(1447,15101255873),(1451,16980558017),(1476,210013633888318),(1487,15571099841),(1522,13208364209916567396390),(1527,1139540462862303411),(1542,10268868743),(1543,3579078226249960112160),(1558,208915598712892),(1567,120960709206212),(1581,210014103388219),(1584,257520848090868998546137546760),(1585,1711471770639171676),(1591,1026937827122905220),(1598,14942340134597927993410),(1621,4501491999926404235344),(1622,2535603292888878138225495933952025),(1625,272378244293176370685601513504),(1626,37783211994028203599167568),(1638,1108003720128938134),(1647,1585320401457348696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2693879 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x66a016c0e50059 0x11920cdc0e905f2 0x6fa016c00f005a 0x234100865b05f2) (w 0x19ec1b485550d5e 0x1420cdc0e90336 0xda42aa80450172 0x42c0124051801e)) (q (w 0x802012c00f03c2 0x2c02340b9811a 0xc43574047801e 0x42c0c280390cc6) (w 0x1554002800b03c2 0x12aa0c2c00f0336 0x1ddc29389f3009a 0x20dc27985650092))) (q (q (w 0xc740e18119005a 0x5f42aa86af0c0a 0x95a016c00f000a 0x4ec016404980ce) (w 0xc002822f1396 0xb6007844f0982 0x1ddc05389491409 0x27f42b2852d00ae)) (q (w 0x754327899f013e 0xc401984610766 0x2c0c2802d0402 0x14117817d01d6) (w 0x113c07484c10006 0xb6007819b0aaa 0x4643fb80490281 0x1441b8045035a)))) (q (q (q (w 0x6940e14031801e 0x39403780b70fee 0xc32d813b0062 0x2e4002c00f000a) (w 0xb60cd80e9005a 0x196c40b8b570615 0x318c0124031801e 0x26240998192808b)) (q (w 0x15943bb89650efa 0x5f4001858b09e2 0x2544022844f01d6 0x193c27885650ef2) (w 0x113c00580530062 0x82c08d81c28063 0x40c1bf84e1077e 0x1aa40fc81050c0a))) (q (q (w 0x3c40b817d0616 0x17cc45289ae8093 0x32d44b283010a56 0x19b43028275002a) (w 0xc2c580450f9a 0x4aa022c00b00a6 0x1640ed81e7067a 0x9d40e985270a56)) (q (w 0x193c227866d0c0a 0xf4003825309e2 0x70c08f800f02be 0x13c4075815f14ca) (w 0x205c029844f0092 0x136007800b02fa 0x2544095816d0d05 0x26bc02587df076e))))) (q (q (q (q (w 0x14ac2f988a503b6 0x9d400a8cb503a6 0x134405866d0c0a 0x193c278804503e6) (w 0x162c07580310092 0x113c00580530006 0x66c01680b902fa 0xbec016c0b101d2)) (q (w 0xe4c29087788063 0x68a022c59b11da 0x240b287770c4e 0x56c41e8101036a) (w 0x113c2df831904a6 0x2b2c33684c7004a 0x78408580551212 0x3c005834f0006))) (q (q (w 0x12600588cf05fa 0x3c129834b0d5d 0x13cc34680448097 0x12c56888370d5e) (w 0x135c3bb40458aaa 0x6a42df88ed038a 0x181426184250192 0x1dfc476404d801e)) (q (w 0x19b432786830fae 0x156c2df8cb480af 0x2cc295814d00ae 0x1f344b2839f0a3e) (w 0x134327866d0d06 0x85c135816503e2 0x11402a815b06ea 0x1242aa86050096)))) (q (q (q (w 0xe40df80250632 0x3c005810b03c2 0x193c3368008808b 0x94c227892d108a) (w 0xc6402288d700aa 0xc0f0810b004a 0x2c401880490986 0xb417e800f005a)) (q (w 0xc600782da805b 0xb8a01ac00f0069 0x3c0794045801e 0x13600780e08093) (w 0xaea02ac00f01e9 0x3c0fc4057801e 0x1be007834a80cf 0xfda04fc00f03f9))) (q (q (w 0x3c20940a7801e 0x2de00784148167 0x87205cc00f0861 0x3c22240c9801e) (w 0x3a6007832e81c3 0x11a201cc00f0071 0x3c10240eb801e 0x3d6007846681e7)) (q (w 0x12c2080c00f06ed 0x3c23e4103801e 0x46e00784b4820b 0x93a095c00f0615) (w 0x3c0634133801e 0x50600783cc818f 0x3b2072c00f01c9 0x3c12940ed801e)))))) (q (q (q (q (q (w 0x37600780dc829b 0x10da07cc00f01f1 0x3c0f0415b801e 0x5b6007826682bf) (w 0x6620c2c00f0999 0x3c0b04193801e 0x4e6007813882c3 0x43a078c00f01e1)) (q (w 0x3c035410f801e 0x66600781ea80d7 0x552069c00f01a5 0xc46b400f801e) (w 0x66e0a6803482ab 0x208400080d911a5 0x68617d80d9805a 0x68446980670049))) (q (q (w 0xb448f82fd005a 0x224c3e641a181b2 0x594341863103e2 0x21041ba84ff1636) (w 0x12c35786050b7e 0x42c33189190632 0x57c001865b004a 0x193c33d80d90052)) (q (w 0x19b4005802d11fe 0x9606c82fd0342 0x9405282fd008d 0x52412a4025805a) (w 0x1ca2023c31b005b 0x14e427584630296 0x2d3c467404b8ce6 0x5265a788d681b3)))) (q (q (q (w 0x57c08580390ccd 0x2e0058025042a 0x316a012c1ab1615 0x154020403986b6) (w 0x26343b9404d809a 0x534101410b8ac6 0x11609c80448297 0x154022415f8082)) (q (w 0x3740af40458082 0x376024819a80ab 0x15da022c1030089 0xc8438340b5816a) (w 0x181405a4103865a 0x122c1f489e902ae 0x39c2f487951282 0x18ac33586530d32))) (q (q (w 0x51a05ac3990c5a 0xbb2073c6af1396 0x4140a3c3ab023e 0x274c1548c3f01ee) (w 0x2032082c00b08d6 0x7fc0d3804500c2 0x113c08284e10d1e 0x272c00188250222)) (q (w 0x1861aa82fb029e 0x62c07b868f0089 0x2c0eb40459396 0x1860308262820b) (w 0x1ddc1ae80bd0435 0x14540dc810b0ce6 0x181422788890ac6 0x205c2ba8ad1098e))))) (q (q (q (q (w 0x149c082806111ae 0x53c05885b7008a 0x98c00180f51612 0x3940b0404581ce) (w 0x1542c380618cb6 0x2f600580eb00de 0xedc00ec01d00c9 0x1b340b983df08fe)) (q (w 0x129438283950132 0x28c44c483510c36 0x1dec3be899912ca 0xa4414a87790eee) (w 0x13cc65985650536 0x113c05e8843035e 0x248430284c10b7e 0xc49188d51202))) (q (q (w 0x1f7a032c00b0cf6 0x2fc03ec1cb00fa 0x64c018895b0133 0x171434c8bef0cd6) (w 0xd444fb805c817b 0x10643d887e11496 0x2f427080a902da 0xd5424585e90bda)) (q (w 0x17141cc844f0c0a 0x1bc40e88270ca6 0xbec2ba80530162 0x1bc075805500c2) (w 0x39c131804500ca 0x15403080030382 0x39c131806f01d6 0x1a7c03e803080bb)))) (q (q (q (w 0x71427080b517de 0x65c60783e10186 0x181422786530cf6 0x21414e8c6080fb) (w 0x8cc382870918fa 0x17a403e835906ba 0x181424585ef0bda 0x1f62ba8653089e)) (q (w 0x22b40c980990061 0x13842ac869917de 0x1f7c09481ce8063 0xc40a0879b0f5e) (w 0x122c2f4807d0362 0x15d4329844f0c0a 0x233c40b822f14f6 0x14c02e88d911ae))) (q (q (w 0x2c402a803d00c2 0x19400180eb00de 0x2c0738263008a 0x2724023885a8063) (w 0xa543ce88df00f6 0x28dc0fa87df0fc2 0x16e42ba80371712 0x13dc27383550c0a)) (q (w 0x1ec42d8535034e 0x32a01bc44f107a 0x272429381190322 0xc740cb8515105a) (w 0x11e22786050aea 0x27a028c07b00a1 0x13cc05e804704d6 0x17b42f4865309c2))))))) (q (q (q (q (q (q (w 0xd5460783890bde 0xa6c00e40478982 0x32cc51c81c5076e 0xf843678047156a) (w 0xe242f68197181e 0xdc32983990982 0x16e4058867b06aa 0x1ac028844f0c0a)) (q (w 0xb3a00ec65b1612 0x2ad403f80cf0bda 0x2ac279827b0916 0x207440586530732) (w 0x83400e80530bfa 0x15d42dc8605089e 0x39c131804500ca 0x1ec00d401d8062))) (q (q (w 0x13cc260806b0c5a 0x21144818b090156 0x194001801d104a 0xc40738263008a) (w 0xc2442a401b85f6 0x1ac0e2831d017e 0x1f1440b8b09000a 0x194c260844f09e6)) (q (w 0x8bc53d88370c0a 0x6c46588d7119e 0xc02280650062 0x2c07382630cf6) (w 0x1bc0308054800b 0xb44e4401b8276 0x2e241f987df0762 0x1f7c01c401d86aa)))) (q (q (q (w 0x741188707005a 0x27c135801d8c0a 0x138427580bd0632 0xe242f785ed0bd2) (w 0x1d54011402d86aa 0x1e6c0b081e9083e 0x2dc02084c90e7a 0x171448d80290332)) (q (w 0x245c1cc86530aea 0x1f7c4ad40238016 0x9ac00e86730096 0xb40118319013e) (w 0x17b42f7807b10be 0xa448b83550712 0x2104005891b11ce 0x4ec47f806b0036))) (q (q (w 0xc48c814f1612 0x1446980ef0cb6 0x1d2002c0e704c6 0x20200dc0f707da) (w 0x29c0a5806901e2 0x31ba00ec107029a 0x8e005846b0092 0x47c4e4824900b1)) (q (w 0xd6427285270a66 0x32d4655801510b6 0x1c01d80af03de 0x19b4000881d120a) (w 0x2c1a089010bd6 0xb60588909069e 0x2c32d80910255 0xf840ed802e8063))))) (q (q (q (q (w 0x5413a81d30a56 0x249c336834109e2 0x2c302844f1246 0x4a462d80da805f) (w 0x27cc4b287b7114a 0x1cec542852b0a66 0x202402f809318c2 0x742f685ef013a)) (q (w 0xe6449788670916 0xbc2ba865302fe 0x4029844f0076 0x24b200ec0b10c0a) (w 0x7406f8921025e 0x8c029802d0062 0x1c01e820f089e 0xc0a680e100aa))) (q (q (w 0x1e00580050002 0x6dc095866d0489 0x13e413a401d8016 0x8e00589271086) (w 0xeb442581a9033d 0xbb408f8ccd0022 0x30fc02683930756 0x11ac32d89d30552)) (q (w 0x113c26380230aea 0x8e005801b0a4e 0x1dfc08f805b0301 0x337c2a886dd0266) (w 0x13841f684d104ea 0x196c00e84c70046 0x113c00d852708d6 0x17ac3268524803b)))) (q (q (q (w 0x211426c84c70cda 0x740be8921125a 0x2c2400d85b70a4e 0x1400083690006) (w 0x73200dc00b000e 0x41b4812b0122 0x212a00ec00b0cb6 0x24245248927031a)) (q (w 0x259406040238016 0x1ddc659810313e6 0x210c0da81a90012 0x5429585d907c2) (w 0x9d465a81d303b2 0x2c336844f0c0a 0x740118341043e 0x85c107844f023a))) (q (q (w 0xc003801b00a6 0x1e00580050002 0x3dc00881470099 0x11ac4e982a9187e) (w 0x2292004c00b0cb6 0xdac59181b30e8e 0x13a43ef81570916 0x2447f80f90732)) (q (w 0x19340ec816309c2 0x15d42f586050cda 0x246c48c80ff0b76 0x1c48b802911ce) (w 0x196c5ab800b0006 0xeec0984007800a 0x13e43d7883f1282 0x23f422781d90c36)))))) (q (q (q (q (q (w 0x16e430285eb03c6 0x64486890b0c9a 0x2c00280070106 0xc0b38b08800b) (w 0x207a003c0050016 0x14003808705fa 0x18f409c8100800b 0x1e00586670172)) (q (w 0x252004c4bb0009 0x1d34490401185f2 0x1200ac00b0006 0x3f4501401b8e9a) (w 0x1ac2b1813f0eee 0x3b40d78007089e 0xd5400d8825108a 0x3d400180050a5e))) (q (q (w 0xc002812b012a 0xc00281690012 0xc0088004800f 0x43c4124007800e) (w 0x140b480030e9a 0x1c33d86af0006 0x140468122800f 0xda40c34007800e)) (q (w 0xd7401380e28013 0x28c40bc84a1019a 0x1dec4a089491406 0x158c08587790eee) (w 0x4c2db844f012e 0x2cc42284d91582 0x24a403386a901ea 0x4243a6892d1242)))) (q (q (q (w 0xc000852f0162 0x24010800b0012 0x134a004c007000a 0x1f3422a8063049a) (w 0x2bc0a28cab1622 0x2114008c2110b72 0x2c4336852f108e 0x51405640138bd6)) (q (w 0x253c4c682e08037 0x52c00d8863089e 0x72c07880570136 0x32b4009813101ba) (w 0x14bc00a864d0bd6 0x61c08480030cda 0xda40c382fd06d2 0x1400481870042))) (q (q (w 0x48a004c00706d2 0x4e00480050066 0x1f344b289c302f9 0xda40db81fb14de) (w 0x56005867b0002 0x2c48081271241 0x240c1e080108037 0x424058808d120a)) (q (w 0x6c2f5866d0a5e 0x4c00a80210006 0x1400383690012 0x1c07d8004800f) (w 0x19c05986648013 0x247c00488d312f6 0x15fa008c00b000e 0x4dc5f28b230936))))) (q (q (q (q (w 0xa44f9896502a6 0x15d4008864d0cda 0xc48c85b90c0a 0x1c0528109122e) (w 0x4e0058005092e 0x4c442084ed0619 0x54406281630396 0x1e343d68a6f185a)) (q (w 0x2446980130f9a 0x19b448d88e7015e 0x140c785eb0c9a 0x16e430285750022) (w 0x1c48b80031232 0x3140ee40098016 0x1f343c687ad14de 0xa406580af0026))) (q (q (w 0x194c230891b11ce 0x18142ba80330cda 0x23fc00189190b72 0x1c48b80050012) (w 0x45406940058016 0x44c09e400781ca 0x46072813c8013 0x50a003c215000d)) (q (w 0x3b4004401381da 0x202c00088368013 0x216c00f88628003 0x1ed44238388802b) (w 0x17ac1b48327081e 0x2c8c4b382228037 0x210c490890106aa 0x1f0200ec00b0cda)))) (q (q (q (w 0x13fc1cc8583032a 0x1f4c48188450f22 0xd0400d8c2d0482 0x741aa800b0bd6) (w 0x854003806b0026 0x16dc14580430006 0x1e002865b0cce 0xd540bd836d0481)) (q (w 0x208c00dc8250027 0xa2c0018043000e 0x2c00280b10402 0x29bc48381ec800f) (w 0x25944a889af0dd2 0x1934336872f0e62 0x2d04173401f8bd6 0x1e17d80068043))) (q (q (w 0x8e0058b4f11a9 0x149c1c98021073d 0x6ea010c0f7187e 0x1e344f9896500ee) (w 0x138401080d9037a 0x8bc302857503b2 0x19b4001865b0292 0x1c01185eb0c9a)) (q (w 0xa2c07f4021800a 0x82011c0050aaa 0x860028023169e 0x3446882350031) (w 0x15540038021121a 0x352003c00b000a 0x5c411b400d8632 0x28a00cc00702d6)))))))) (q (q (q (q (q (w 0x200c044801700e6 0x1d940688189051e 0xc9c29e819d021a 0x31c004884310c2) (w 0x1bbc3998007038e 0x2840218b230fce 0xd540018921000a 0x2c17c85870016)) (q (w 0x1c24b8078802f 0x5a010c00b000a 0x155401080ff0026 0x1ed401f4023800a) (w 0xc41281c70012 0x142aa80ff000e 0xbec01080170046 0xc640478416802f))) (q (q (w 0x199c01a81cb0b6e 0x18f4324811b0726 0x14440248125092a 0x85400b4021800a) (w 0x5bc07f4017800a 0x1c24b80050aaa 0x1c404583368047 0x3940698011181a)) (q (w 0x2c00389011046 0x6140068014804f 0x1c407e8041022e 0x3940698011181a) (w 0x6c0018023000e 0x5c0018023004e 0x56c55c81d0801b 0x218c402882500e6)))) (q (q (q (w 0x1ed400f824b004a 0x4c0bb8903108a 0x8c33d800706aa 0xc006801d0006) (w 0xbec00b80b10046 0x35a006c005042a 0x155401980ff0142 0x1d42008c007000a)) (q (w 0x1f4c17589f30742 0x90410889b50f9a 0x641084013985a 0x205a00ac0070a7a) (w 0x540e18009046a 0x6dc0be80210002 0x260058011000a 0x18143368013000d))) (q (q (w 0x4e2ba85b90c9a 0xcb410c815d040d 0x20dc05780130642 0x236432680210b72) (w 0x19b4058800711aa 0x3400480030022 0x3cc43040178016 0x2c00380050056)) (q (w 0x54439183788033 0xc6406481cb0242 0x6432685eb0026 0x5c3568b9f0cca) (w 0x3400480050022 0x6e09a8006802f 0x211400d80f310c5 0x248446b80210d5a))))) (q (q (q (w 0x340088009002e 0x2600580050006 0x400a806d0385 0x3c0cc804f01a6) (w 0x6dc0098319102e 0x8d4005801102fa 0x4400281b702fa 0x9440ba40018016)) (q (w 0x32c05d80e9049a 0x118425c8605015e 0x17ac2dc85750026 0x235446c88cf02aa) (w 0x2c1a0866d000e 0x4e0c18018801f 0x22c422815910c5 0x4c4908903025a))) (w 0x14000800f0d5a 0x2c0018011000e 0x1410a800d0012 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h27 h28 h36 h56 h63 h64 h80 h91 h100 h108 h120 h122 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693879 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3909,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z983 u91 91),(R u37 Z1912 37),(R Z2803 u120 120)⟩,⟨⟨Z287,Z3997,Z287,Z287⟩,(R u85 Z1166 85),Z2140,(R Z3180 u64 64)⟩,⟨⟨(R u27 Z518 27),Z4116,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u28 Z1406 28),Z2349,Z3517⟩,⟨(R Z720 u80 80),Z1659,Z2548,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3931,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1031,(R u37 Z1969 37),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z401 u80 80),Z4020,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1214,(R Z2193 u59 59),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R Z559 u91 91),Z4141,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1510,Z2378,Z3579⟩,⟨Z784,Z1737,Z2607,Z3791⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3952,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1068 85),(R u36 Z2016 36),(R u121 Z2940 121)⟩,⟨⟨Z460,Z4042,Z460,Z460⟩,Z1288,(R u36 Z2234 36),Z3331⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z1540,Z2409,Z3656⟩,⟨(R u21 (R u1 Z849 1) 21),Z1809,(R u56 Z2654 56),Z3839⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3973,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1109 85),(R u57 Z2067 57),(R u124 (R (R Z3099 u108 108) u122 122) 124)⟩,⟨⟨Z495,Z4082,Z495,Z495⟩,(R Z1339 u122 122),Z2329,Z3447⟩,⟨(R Z669 u69 69),Z1582,(R Z2459 u64 64),Z3716⟩,⟨Z924,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2736 85) 101),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3916,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u28 Z991 28),(R u101 Z1934 101),(R u56 Z2813 56)⟩,⟨⟨Z300,Z4001,Z300,Z300⟩,(R u85 Z1170 85),Z2148,(R Z3184 u64 64)⟩,⟨⟨(R u27 Z522 27),Z4122,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u21 Z1449 21),Z2361,Z3545⟩,⟨Z749,(R u37 (R u1 Z1678 1) 37),Z2567,Z3773⟩⟩,⟨⟨⟨Z61,Z3935,Z61,Z61⟩,(R Z1039 u92 92),(R u37 Z1974 37),(R u57 Z2917 57)⟩,⟨⟨(R u1 Z408 1),Z4025,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1222,(R Z2217 u108 108),(R u124 Z3303 124)⟩,⟨⟨Z570,Z4148,Z570,Z570⟩,Z1518,Z2383,Z3591⟩,⟨Z790,(R Z1760 u100 100),(R Z2619 u59 59),Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3956,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1076,(R u56 (R u36 Z2023 36) 56),(R u121 Z2944 121)⟩,⟨⟨Z472,Z4048,Z472,Z472⟩,(R u28 Z1299 28),(R u37 Z2278 37),Z3341⟩,⟨Z621,Z1544,Z2417,Z3665⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1819 36),(R u36 Z2663 36),Z3866⟩⟩,⟨⟨⟨Z173,Z3981,Z173,Z173⟩,Z1128,(R u57 Z2080 57),(R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124)⟩,⟨⟨Z499,Z4086,Z499,Z499⟩,(R u28 (R u27 Z1349 27) 28),Z2335,Z3458⟩,⟨Z678,Z1606,Z2464,Z3722⟩,⟨Z929,(R u101 Z1892 101),Z2753,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3921,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u28 Z1003 28),(R u101 Z1938 101),(R u63 Z2824 63)⟩,⟨⟨Z334,Z4005,Z334,Z334⟩,(R u56 Z1191 56),(R (R Z2167 u108 108) u122 122),Z3204⟩,⟨⟨Z534,Z4127,Z534,Z534⟩,(R u85 Z1487 85),Z2368,Z3564⟩,⟨(R Z772 u80 80),(R u101 (R u65 Z1704 65) 101),Z2586,Z3778⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3942,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1046 21),(R u101 Z1988 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z437 65),Z4029,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,(R Z2221 u108 108),Z3317⟩,⟨⟨(R u28 Z579 28),Z4159,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1527,Z2389,Z3615⟩,⟨Z795,(R u36 Z1771 36),Z2642,Z3828⟩⟩,⟨⟨⟨Z141,Z3963,Z141,Z141⟩,(R u21 Z1081 21),(R u36 Z2029 36),(R u57 Z2953 57)⟩,⟨⟨Z478,Z4069,Z478,Z478⟩,Z1313,(R u101 Z2304 101),Z3372⟩,⟨(R Z644 u5 5),(R u63 Z1557 63),(R Z2432 u127 127),Z3680⟩,⟨Z901,(R u36 Z1825 36),(R u124 Z2682 124),Z3875⟩⟩,⟨⟨⟨Z181,Z3987,Z181,Z181⟩,(R u21 Z1133 21),(R u121 Z2102 121),(R u57 Z3112 57)⟩,⟨⟨Z503,Z4090,Z503,Z503⟩,(R (R u27 Z1367 27) u59 59),Z2341,Z3475⟩,⟨Z687,Z1636,(R (R Z2487 u80 80) u108 108),Z3739⟩,⟨Z936,(R u101 Z1898 101),(R u56 Z2767 56),Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3926,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1018,Z1958,(R u56 Z2865 56)⟩,⟨⟨Z346,Z4013,Z346,Z346⟩,(R u56 Z1201 56),Z2171,(R Z3209 u122 122)⟩,⟨⟨Z545,Z4134,Z545,Z545⟩,Z1500,Z2372,Z3570⟩,⟨Z778,(R u36 Z1726 36),(R Z2592 u122 122),Z3784⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3947,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),(R u101 Z1998 101),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z449 65),Z4037,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2227,Z3325⟩,⟨(R (R Z612 u80 80) u92 92),Z1533,(R u63 Z2398 63),Z3651⟩,⟨Z830,Z1782,(R u56 Z2648 56),Z3832⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3968,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1105 85),Z2052,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z488,Z4073,Z488,Z488⟩,Z1331,(R u101 Z2317 101),Z3424⟩,⟨Z651,(R u63 (R u27 Z1566 27) 63),Z2439,Z3710⟩,⟨Z920,(R u36 Z1841 36),(R u37 (R u21 Z2710 21) 37),Z3879⟩⟩,⟨⟨⟨Z261,Z3991,Z261,Z261⟩,(R u85 Z1156 85),Z2117,(R Z3155 u127 127)⟩,⟨⟨Z507,Z4099,Z507,Z507⟩,(R u28 (R u27 Z1399 27) 28),Z2345,Z3501⟩,⟨Z707,(R Z1654 u92 92),(R u121 Z2516 121),Z3759⟩,⟨Z959,(R u37 Z1907 37),Z2778,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3910,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z988 u91 91),(R u37 Z1913 37),Z2806⟩,⟨⟨Z288,Z3998,Z288,Z288⟩,(R u85 Z1167 85),Z2141,(R Z3181 u64 64)⟩,⟨⟨Z519,Z4117,Z519,Z519⟩,(R u28 Z1408 28),Z2354,Z3521⟩,⟨(R Z723 u80 80),(R u37 (R u1 Z1666 1) 37),Z2562,Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3932,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1034,(R u37 Z1970 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R Z404 u80 80),Z4021,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1216,(R Z2194 u59 59),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R Z564 u91 91),Z4142,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1513,Z2379,Z3583⟩,⟨Z785,Z1755,(R Z2615 u59 59),Z3792⟩⟩,⟨⟨⟨Z113,Z3953,Z113,Z113⟩,(R u85 Z1069 85),(R u56 (R u36 Z2017 36) 56),(R u121 Z2941 121)⟩,⟨⟨Z463,Z4043,Z463,Z463⟩,Z1293,Z2236,Z3333⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z1541,Z2412,Z3658⟩,⟨(R u85 (R u65 Z862 65) 85),Z1811,(R u36 Z2657 36),Z3840⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3974,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1110 85),(R u57 Z2070 57),(R u124 (R (R Z3100 u92 92) u122 122) 124)⟩,⟨⟨Z496,Z4083,Z496,Z496⟩,(R (R Z1340 u92 92) u122 122),Z2330,Z3449⟩,⟨(R Z670 u69 69),Z1587,(R Z2460 u64 64),Z3718⟩,⟨Z925,(R u101 Z1889 101),(R u101 (R u85 Z2742 85) 101),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3918,(R u65 Z22 65),(R u65 Z22 65)⟩,Z992,(R u101 Z1935 101),(R u63 (R u56 Z2814 56) 63)⟩,⟨⟨Z331,Z4002,Z331,Z331⟩,(R u85 Z1171 85),Z2161,Z3188⟩,⟨⟨(R u27 Z528 27),Z4124,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1470,Z2365,Z3546⟩,⟨Z763,(R u101 (R u65 Z1692 65) 101),Z2579,Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3938,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1040 u92 92),Z1983,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z411 1),Z4026,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1225,(R Z2218 u108 108),Z3306⟩,⟨⟨(R u28 Z571 28),Z4149,(R u28 Z571 28),(R u28 Z571 28)⟩,Z1519,(R u63 Z2385 63),Z3598⟩,⟨Z791,(R Z1761 u100 100),(R Z2620 u59 59),Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3959,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1077 21),(R u56 Z2025 56),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z474,Z4065,Z474,Z474⟩,(R u28 Z1300 28),(R u37 Z2281 37),Z3347⟩,⟨Z622,Z1545,Z2421,Z3666⟩,⟨Z883,(R u36 Z1820 36),(R u56 (R u36 Z2666 36) 56),Z3868⟩⟩,⟨⟨⟨Z175,Z3982,Z175,Z175⟩,Z1129,(R u121 Z2093 121),Z3105⟩,⟨⟨Z500,Z4087,Z500,Z500⟩,(R u27 Z1352 27),Z2336,Z3463⟩,⟨Z681,Z1608,(R (R Z2483 u80 80) u108 108),Z3724⟩,⟨Z930,(R u101 Z1894 101),(R u56 Z2764 56),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3922,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u28 Z1006 28),(R u101 Z1939 101),Z2851⟩,⟨⟨Z335,Z4006,Z335,Z335⟩,(R u56 Z1195 56),(R Z2168 u122 122),(R Z3205 u122 122)⟩,⟨⟨Z539,Z4128,Z539,Z539⟩,(R u85 Z1490 85),Z2369,Z3566⟩,⟨(R Z773 u80 80),Z1712,(R Z2588 u122 122),Z3780⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3943,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z441 65),Z4032,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 (R u27 Z1239 27) 57),Z2222,Z3318⟩,⟨(R u28 Z582 28),Z1529,(R u63 Z2390 63),Z3619⟩,⟨Z796,(R u36 Z1773 36),Z2644,Z3829⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3964,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1085 21),(R u56 (R u36 Z2030 36) 56),(R u57 Z2954 57)⟩,⟨⟨Z479,Z4070,Z479,Z479⟩,Z1319,(R u101 Z2310 101),Z3410⟩,⟨Z645,(R u27 Z1559 27),(R Z2434 u127 127),Z3686⟩,⟨Z902,(R u36 Z1829 36),(R u124 Z2688 124),Z3876⟩⟩,⟨⟨⟨Z184,Z3988,Z184,Z184⟩,(R u21 Z1140 21),(R u121 Z2106 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z504,Z4092,Z504,Z504⟩,(R u28 (R u27 Z1395 27) 28),Z2342,Z3491⟩,⟨Z694,Z1641,Z2488,Z3746⟩,⟨(R u27 Z945 27),(R u101 Z1901 101),(R u56 Z2768 56),Z3900⟩⟩⟩,⟨⟨⟨⟨Z35,Z3927,Z35,Z35⟩,Z1022,(R u37 Z1959 37),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z359,Z4014,Z359,Z359⟩,(R u56 Z1202 56),Z2181,(R Z3210 u122 122)⟩,⟨⟨Z547,Z4135,Z547,Z547⟩,Z1503,Z2374,Z3574⟩,⟨Z779,(R u36 Z1727 36),(R Z2593 u122 122),Z3786⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3948,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1064 85),(R u101 Z1999 101),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z450 65),Z4039,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1268 121),(R u36 Z2228 36),Z3327⟩,⟨(R (R Z613 u80 80) u108 108),Z1537,(R u63 Z2399 63),Z3652⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,(R u36 Z2650 36),Z3833⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3970,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1106 85),(R (R Z2058 u100 100) u120 120),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z489,Z4074,Z489,Z489⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2320 101),Z3430⟩,⟨Z657,(R u63 Z1569 63),Z2444,Z3712⟩,⟨Z921,(R u36 Z1842 36),(R u37 (R u21 Z2716 21) 37),Z3880⟩⟩,⟨⟨⟨Z262,Z3992,Z262,Z262⟩,(R u85 Z1157 85),Z2135,Z3158⟩,⟨⟨Z510,Z4100,Z510,Z510⟩,(R u28 (R u27 Z1400 27) 28),Z2346,Z3506⟩,⟨Z715,(R (R Z1655 u80 80) u92 92),Z2537,Z3760⟩,⟨Z968,(R u37 Z1908 37),Z2796,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3911,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,(R u101 Z1932 101),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨(R Z296 u69 69),Z3999,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1168 85),Z2142,(R Z3182 u64 64)⟩,⟨⟨(R u27 Z520 27),Z4118,(R u27 Z520 27),(R u27 Z520 27)⟩,(R (R u28 Z1420 28) u60 60),Z2356,Z3524⟩,⟨Z724,(R u37 (R u1 Z1672 1) 37),Z2563,Z3767⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3933,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1036 u92 92),(R u37 Z1971 37),(R u57 Z2915 57)⟩,⟨⟨(R Z405 u80 80),Z4023,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1219,(R Z2195 u59 59),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z565,Z4143,Z565,Z565⟩,Z1515,Z2381,Z3586⟩,⟨Z786,Z1756,(R Z2616 u59 59),Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3954,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1073 85),(R u56 Z2019 56),(R u121 Z2942 121)⟩,⟨⟨Z466,Z4044,Z466,Z466⟩,Z1294,(R u36 Z2238 36),Z3335⟩,⟨Z618,Z1542,Z2413,Z3661⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1813 u100 100),(R u56 (R u36 Z2659 36) 56),Z3854⟩⟩,⟨⟨⟨Z162,Z3976,Z162,Z162⟩,(R u85 Z1111 85),(R u57 Z2074 57),(R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124)⟩,⟨⟨Z497,Z4084,Z497,Z497⟩,(R u28 (R u27 Z1346 27) 28),Z2332,Z3451⟩,⟨Z671,(R (R Z1601 u91 91) u127 127),(R Z2461 u64 64),Z3719⟩,⟨Z926,(R u101 Z1890 101),(R u101 (R u85 Z2745 85) 101),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3919,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u28 Z994 28),(R u101 Z1936 101),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z332,Z4003,Z332,Z332⟩,Z1180,(R (R Z2164 u108 108) u122 122),Z3199⟩,⟨⟨(R u27 Z531 27),Z4125,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u85 Z1475 85),Z2366,Z3551⟩,⟨Z764,(R u101 (R u65 Z1698 65) 101),Z2580,Z3775⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3940,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1041 u92 92),(R u101 Z1985 101),(R u57 Z2924 57)⟩,⟨⟨Z429,Z4027,Z429,Z429⟩,(R Z1230 u120 120),(R Z2219 u108 108),(R u124 Z3309 124)⟩,⟨⟨(R u28 Z573 28),Z4152,(R u28 Z573 28),(R u28 Z573 28)⟩,Z1520,Z2387,Z3613⟩,⟨Z792,Z1765,Z2630,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3961,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1078 21),(R u56 Z2027 56),(R u57 Z2951 57)⟩,⟨⟨Z475,Z4066,Z475,Z475⟩,(R u28 Z1302 28),(R u37 Z2290 37),Z3357⟩,⟨(R Z639 u5 5),Z1550,Z2426,Z3668⟩,⟨Z898,(R u36 Z1821 36),(R u124 Z2675 124),Z3873⟩⟩,⟨⟨⟨Z178,Z3983,Z178,Z178⟩,(R u21 Z1130 21),(R u121 Z2096 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z501,Z4088,Z501,Z501⟩,(R u27 Z1353 27),Z2339,Z3465⟩,⟨Z683,(R u28 Z1617 28),(R (R Z2484 u80 80) u108 108),Z3735⟩,⟨Z932,(R u101 Z1895 101),(R u56 Z2765 56),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3923,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u28 Z1007 28),(R u101 Z1940 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z343,Z4007,Z343,Z343⟩,(R u56 Z1197 56),(R (R Z2169 u108 108) u122 122),(R Z3206 u122 122)⟩,⟨⟨Z542,Z4131,Z542,Z542⟩,(R u85 Z1493 85),Z2370,Z3568⟩,⟨(R Z774 u80 80),(R u36 Z1723 36),(R Z2589 u122 122),Z3782⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3944,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1060 85),(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z443 65),Z4035,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1245 57),Z2224,Z3321⟩,⟨Z587,Z1530,(R u63 Z2392 63),Z3620⟩,⟨Z797,(R u36 Z1774 36),Z2646,Z3830⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3966,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1103 85),(R u56 Z2031 56),(R u57 Z2955 57)⟩,⟨⟨Z480,Z4071,Z480,Z480⟩,Z1320,(R u101 Z2311 101),Z3412⟩,⟨Z647,(R u63 (R u27 Z1560 27) 63),Z2435,Z3707⟩,⟨Z903,(R u36 Z1839 36),(R (R Z2696 u100 100) u120 120),Z3877⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3989,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1142 21),(R u121 Z2109 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z505,Z4093,Z505,Z505⟩,(R u28 (R u27 Z1396 27) 28),Z2343,Z3496⟩,⟨Z697,Z1647,(R u57 Z2490 57),Z3756⟩,⟨(R u27 Z954 27),(R u101 (R Z1904 u69 69) 101),Z2770,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3929,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1027,(R u37 Z1960 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z366,Z4017,Z366,Z366⟩,Z1203,Z2183,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z551,Z4136,Z551,Z551⟩,Z1504,Z2375,Z3577⟩,⟨Z780,(R u36 Z1728 36),Z2594,Z3787⟩⟩,⟨⟨⟨Z88,Z3950,Z88,Z88⟩,(R u85 Z1065 85),(R u101 Z2000 101),(R u121 Z2937 121)⟩,⟨⟨Z455,Z4040,Z455,Z455⟩,(R u121 Z1271 121),Z2230,Z3328⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z1538,(R u63 Z2401 63),Z3653⟩,⟨(R u21 (R u1 Z842 1) 21),Z1791,Z2651,Z3835⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3971,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1107 85),(R (R Z2060 u100 100) u120 120),(R u121 Z3039 121)⟩,⟨⟨Z491,Z4077,Z491,Z491⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2322 101),Z3439⟩,⟨(R Z666 u69 69),(R u63 (R u27 Z1571 27) 63),(R Z2456 u64 64),Z3713⟩,⟨Z922,(R u36 Z1843 36),(R u37 (R u21 Z2719 21) 37),Z3881⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3995,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1158 85),Z2138,Z3166⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,(R u28 (R u27 Z1402 27) 28),Z2347,Z3508⟩,⟨(R Z718 u80 80),(R (R Z1657 u80 80) u92 92),Z2541,Z3761⟩,⟨Z969,(R u37 Z1910 37),Z2797,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3913,(R u65 Z19 65),(R u65 Z19 65)⟩,Z990,(R u101 Z1933 101),(R u56 Z2812 56)⟩,⟨⟨(R Z298 u69 69),Z4000,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1169 85),Z2143,Z3183⟩,⟨⟨Z521,Z4119,Z521,Z521⟩,Z1447,Z2358,Z3525⟩,⟨Z747,(R u37 (R u1 Z1677 1) 37),Z2565,Z3769⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3934,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1037 u92 92),(R u37 Z1972 37),(R u57 Z2916 57)⟩,⟨⟨Z406,Z4024,Z406,Z406⟩,Z1220,(R Z2196 u59 59),(R u124 Z3302 124)⟩,⟨⟨Z566,Z4146,Z566,Z566⟩,Z1516,Z2382,Z3587⟩,⟨Z787,Z1758,(R Z2618 u59 59),Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3955,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u36 Z2022 36),(R u121 Z2943 121)⟩,⟨⟨Z469,Z4045,Z469,Z469⟩,Z1296,(R u36 Z2241 36),Z3339⟩,⟨Z619,Z1543,Z2415,Z3663⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1814 u100 100),(R u56 Z2660 56),Z3861⟩⟩,⟨⟨⟨Z172,Z3979,Z172,Z172⟩,(R u85 Z1112 85),(R u57 Z2076 57),(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124)⟩,⟨⟨Z498,Z4085,Z498,Z498⟩,(R u28 (R u27 Z1347 27) 28),Z2333,Z3454⟩,⟨Z677,(R (R Z1605 u91 91) u127 127),Z2463,Z3721⟩,⟨Z927,(R u101 Z1891 101),(R u101 (R u85 Z2746 85) 101),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3920,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u28 Z1000 28),(R u101 Z1937 101),(R u63 Z2823 63)⟩,⟨⟨Z333,Z4004,Z333,Z333⟩,Z1182,(R (R Z2166 u108 108) u122 122),Z3200⟩,⟨⟨(R u27 Z532 27),Z4126,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u85 Z1481 85),Z2367,Z3563⟩,⟨(R Z771 u80 80),(R u101 (R u65 Z1703 65) 101),Z2583,Z3776⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3941,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),(R u101 Z1986 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z434 65),Z4028,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1231 u120 120),(R Z2220 u108 108),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R u28 Z577 28),Z4158,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1521,(R u63 Z2388 63),Z3614⟩,⟨Z793,(R u36 Z1770 36),Z2641,Z3827⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3962,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1080 21),(R u56 (R u36 Z2028 36) 56),(R u57 Z2952 57)⟩,⟨⟨Z477,Z4068,Z477,Z477⟩,Z1305,Z2299,Z3359⟩,⟨(R Z642 u5 5),Z1553,(R Z2429 u127 127),Z3670⟩,⟨Z899,(R u36 Z1823 36),Z2677,Z3874⟩⟩,⟨⟨⟨Z179,Z3984,Z179,Z179⟩,(R u21 Z1131 21),(R u121 Z2100 121),(R u57 Z3111 57)⟩,⟨⟨Z502,Z4089,Z502,Z502⟩,(R u27 Z1358 27),Z2340,Z3467⟩,⟨Z684,(R Z1630 u64 64),(R (R Z2486 u80 80) u108 108),Z3737⟩,⟨Z934,(R u101 Z1896 101),(R u56 Z2766 56),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3925,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1012,(R u101 Z1941 101),(R u56 Z2862 56)⟩,⟨⟨Z344,Z4008,Z344,Z344⟩,(R u56 Z1200 56),Z2170,(R Z3207 u122 122)⟩,⟨⟨Z543,Z4133,Z543,Z543⟩,Z1496,Z2371,Z3569⟩,⟨(R Z775 u80 80),(R u36 Z1724 36),(R Z2591 u122 122),Z3783⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3946,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1061 85),(R u101 Z1997 101),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R u65 Z446 65),Z4036,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 (R u27 Z1248 27) 57),(R u36 Z2225 36),Z3322⟩,⟨Z593,Z1532,(R u63 Z2394 63),Z3635⟩,⟨Z798,(R u36 Z1775 36),Z2647,Z3831⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3967,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1104 85),Z2046,(R u57 Z2956 57)⟩,⟨⟨Z486,Z4072,Z486,Z486⟩,Z1322,(R u101 Z2316 101),Z3415⟩,⟨Z648,(R u63 Z1563 63),Z2436,Z3708⟩,⟨Z904,(R u36 Z1840 36),Z2700,Z3878⟩⟩,⟨⟨⟨Z247,Z3990,Z247,Z247⟩,(R u21 Z1144 21),Z2112,(R u121 Z3138 121)⟩,⟨⟨Z506,Z4094,Z506,Z506⟩,(R u28 (R u27 Z1397 27) 28),Z2344,Z3500⟩,⟨Z703,(R (R Z1653 u80 80) u92 92),Z2511,Z3758⟩,⟨(R u27 Z956 27),Z1905,Z2771,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3930,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1028,(R u37 Z1961 37),(R u56 Z2882 56)⟩,⟨⟨(R Z400 u80 80),Z4019,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1213,(R Z2191 u59 59),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z556,Z4139,Z556,Z556⟩,Z1507,Z2377,Z3578⟩,⟨Z781,Z1732,Z2598,Z3789⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3951,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1066 85),Z2011,(R u121 Z2938 121)⟩,⟨⟨Z459,Z4041,Z459,Z459⟩,(R Z1282 u91 91),(R u36 Z2232 36),Z3330⟩,⟨(R (R Z615 u92 92) u108 108),Z1539,(R u63 Z2402 63),Z3654⟩,⟨(R u21 (R u1 Z847 1) 21),Z1808,(R u56 (R u36 Z2653 36) 56),Z3837⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3972,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1108 85),Z2064,(R u124 Z3083 124)⟩,⟨⟨Z492,Z4081,Z492,Z492⟩,(R (R Z1338 u92 92) u122 122),Z2325,Z3446⟩,⟨(R Z668 u69 69),(R u63 (R u27 Z1572 27) 63),(R Z2458 u64 64),Z3715⟩,⟨Z923,(R u36 Z1844 36),(R u37 (R u21 Z2720 21) 37),Z3882⟩⟩,⟨⟨⟨Z284,Z3996,Z284,Z284⟩,(R u85 Z1159 85),Z2139,(R Z3179 u64 64)⟩,⟨⟨Z516,Z4115,Z516,Z516⟩,(R u28 Z1405 28),Z2348,Z3510⟩,⟨(R Z719 u80 80),(R (R Z1658 u80 80) u92 92),Z2547,Z3762⟩,⟨Z972,(R u37 Z1911 37),(R Z2802 u120 120),Z3908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
