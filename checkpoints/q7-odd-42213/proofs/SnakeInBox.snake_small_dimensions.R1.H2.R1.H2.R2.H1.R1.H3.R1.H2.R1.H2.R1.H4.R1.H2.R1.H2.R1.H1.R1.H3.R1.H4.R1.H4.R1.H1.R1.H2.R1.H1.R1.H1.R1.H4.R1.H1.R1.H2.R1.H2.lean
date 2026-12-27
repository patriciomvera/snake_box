import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162491) (lf 57349) (lf 57349)) (lf 15637749897) (lf 16040845519) (lf 1957999)) (node (node (lf 927837190414786694) (lf 123158187999296) (lf 927837190414786694) (lf 927837190414786694)) (lf 132504104607919) (lf 135804250415255) (lf 2023603)) (node (lf 118207768879251) (lf 1007675) (lf 12913153249393756520526) (lf 572022031244836926)) (node (lf 12953329809) (lf 55531042086981) (lf 9003074085041039229092) (lf 3195179))) (node (node (node (lf 9463472261) (lf 139647641436176) (lf 9463472261) (lf 9463472261)) (lf 11879686285) (lf 132506252353741) (lf 140203907735727)) (node (node (lf 5570207763) (lf 125358553464916) (lf 5570207763) (lf 5570207763)) (lf 3959873587) (lf 6376104027) (lf 974935)) (node (lf 17593863946260) (lf 8389140533) (lf 14967038159) (lf 141304224686305)) (node (lf 99517413531813) (lf 1468229559387742214) (lf 128108608413863) (lf 3350935))) (node (node (node (lf 11208351879) (lf 105564391079976) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 14698586323) (lf 508967238012370992)) (node (node (lf 5704425491) (lf 126459138850916) (lf 5704425491) (lf 5704425491)) (lf 1499191) (lf 68725987057755) (lf 8389615707)) (node (lf 270357) (lf 69823216672815) (lf 123709890961617) (lf 3178761)) (node (lf 56628540203047) (lf 5436448837) (lf 7584161893) (lf 3293515))) (node (node (node (lf 92918464454789) (lf 131953475846196) (lf 92918464454789) (lf 92918464454789)) (lf 35737416605737) (lf 9003002018649834406084) (lf 974899)) (node (lf 117108257235077) (lf 12282405017) (lf 123709890978005) (lf 9445872513900345131228)) (node (lf 999903581619536014) (lf 12819325111) (lf 59930162520133) (lf 3326231)) (node (lf 26940786663461) (lf 15906480269) (lf 68726792429645) (lf 3195235)))) (node (node (node (node (lf 1106053) (lf 3309947) (lf 1106053) (lf 1106053)) (lf 483375) (lf 62128917192783) (lf 69826572574799)) (node (node (lf 44532435656713) (lf 138551351017536) (lf 44532435656713) (lf 44532435656713)) (lf 132503030833321) (lf 9076798002144061571222) (lf 1859795)) (node (lf 118207768879239) (lf 16845889723) (lf 140202833862875) (lf 9445881521099734106334)) (node (lf 123708011454617) (lf 1459221259950268420) (lf 9003074085041038983332) (lf 3326251))) (node (node (node (lf 13221601413) (lf 105563317338136) (lf 13221601413) (lf 13221601413)) (lf 1062946280693858444) (lf 1080987069898670284) (lf 131407143362735)) (node (node (lf 3025491222364862709779) (lf 139652204838996) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12550840499) (lf 8255168603) (lf 8523800631)) (node (lf 10805780629) (lf 434221) (lf 1843297) (lf 1157564758318907584)) (node (lf 125906229502117) (lf 127008023044231) (lf 9076870068535266394278) (lf 3293509))) (node (node (node (lf 13356032135) (lf 125355600674856) (lf 13356032135) (lf 13356032135)) (lf 11745419407) (lf 981902380739747986) (lf 132507192107185)) (node (node (lf 5704458261) (lf 131956831289446) (lf 5704458261) (lf 5704458261)) (lf 279253416822489110) (lf 8389369947) (lf 13946306041455445753914)) (node (lf 761877) (lf 11732696719620923932718) (lf 9445746397716005191888) (lf 3195149)) (node (lf 10847144912193109417990) (lf 6241755205) (lf 132506789404901) (lf 3244369))) (node (node (node (lf 5167521805) (lf 1490998) (lf 5167521805) (lf 5167521805)) (lf 62126769446957) (lf 9003002017000365523092) (lf 811091)) (node (lf 1237015) (lf 12953493673) (lf 139103322218709) (lf 1139548161054703836)) (node (lf 4362346521) (lf 140200551833775) (lf 57731139018789) (lf 3178789)) (node (lf 26940786647049) (lf 7449747535) (lf 139104396091621) (lf 3178861)))) (node (node (node (node (lf 1089541) (lf 98965710602256) (lf 1089541) (lf 1089541)) (lf 12483674284) (lf 53331750395921) (lf 13503584177088541540430)) (node (node (lf 6493974569610265067656) (lf 1835104) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751733905) (lf 123709622509781) (lf 16980549861)) (node (lf 118209782145171) (lf 4362559541) (lf 15101321431) (lf 9445881518900173848766)) (node (lf 29140078370853) (lf 125908377182341) (lf 61029808365639) (lf 3227955))) (node (node (node (lf 2617319431) (lf 123155503644696) (lf 2617319431) (lf 2617319431)) (lf 7449485359) (lf 1728595) (lf 1144045712428351662)) (node (node (lf 12013723795) (lf 131955757547606) (lf 12013723795) (lf 12013723795)) (lf 12550824083) (lf 14832853203) (lf 17114783975)) (node (lf 6107127827) (lf 11658900736126495391788) (lf 53332622934096) (lf 3195139)) (node (lf 1026915284316102788) (lf 745549) (lf 9076870067985174806694) (lf 3227975))) (node (node (node (lf 22541666164743) (lf 139649252048936) (lf 22541666164743) (lf 22541666164743)) (lf 16040452239) (lf 50583239802948) (lf 9445818464107210014896)) (node (node (lf 3556941829) (lf 139654083887216) (lf 3556941829) (lf 3556941829)) (lf 531458844581478422) (lf 68725987057741) (lf 17114816731)) (node (lf 10805797007) (lf 12953575611) (lf 9445746397715736690848) (lf 3211535)) (node (lf 127004935774343) (lf 14027432133) (lf 128108541542568) (lf 3277139))) (node (node (node (lf 1215997189231337478) (lf 125356540198966) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 62126769446929) (lf 52232641470487) (lf 2023669)) (node (lf 47830433718279) (lf 105565331554472) (lf 1826911) (lf 69827243663423)) (node (lf 6510092321) (lf 4362592305) (lf 468429893160960036) (lf 3326245)) (node (lf 468396903785332744) (lf 6375989263) (lf 139104396091565) (lf 3342701)))) (node (node (node (node (lf 4630585349) (lf 117657408552976) (lf 4630585349) (lf 4630585349)) (lf 7315267629) (lf 12396716473473078755344) (lf 140203907735783)) (node (node (lf 7674638256168252850312) (lf 2064508) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1466419) (lf 119311374647448) (lf 16443547829)) (node (lf 118209782145159) (lf 8389091381) (lf 140202699612375) (lf 141304359002305)) (node (lf 55528088969221) (lf 56630687948871) (lf 4353927054535982596134) (lf 3244351))) (node (node (node (lf 4764917767) (lf 138548666662936) (lf 4764917767) (lf 4764917767)) (lf 4228243471) (lf 6107619411) (lf 62129856716849)) (node (node (lf 1677893651) (lf 126458870415456) (lf 1677893651) (lf 1677893651)) (lf 3557072917) (lf 16846119067) (lf 16577781943)) (node (lf 14698373275) (lf 35738356211759) (lf 53332622835744) (lf 3293443)) (node (lf 30239321546759) (lf 1794253) (lf 57731273498665) (lf 3162443))) (node (node (node (lf 9739988966106397196292) (lf 117659824472116) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 62125695688745) (lf 117112149942421) (lf 9445818463007429755056)) (node (lf 83418980840614172431630340) (lf 105015642742935) (lf 6241820749) (lf 2072701)) (node (lf 12819030159) (lf 140200686117047) (lf 194620404039779) (lf 3211543)) (node (lf 819750800968704134) (lf 15906480325) (lf 62129722662989) (lf 3277151))) (node (node (node (lf 11745239183) (lf 139650191573046) (lf 11745239183) (lf 11745239183)) (lf 106114751783081) (lf 423386199232135190) (lf 2007219)) (node (lf 10256632912558071889926) (lf 105565197238424) (lf 69825498701911) (lf 572024230805094494)) (node (lf 53330676293649) (lf 35738289045536) (lf 130307766132933) (lf 3260711)) (node (lf 11879653541) (lf 16040730831) (lf 130307497500845) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (lf 8560081976655523119240) (lf 16040714383) (lf 69826572574823)) (node (node (lf 1187857) (lf 125357211287616) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 135804653068487) (lf 2056419)) (node (lf 10268893319) (lf 4228341811) (lf 12913288357932669026382) (lf 140204578824415)) (node (lf 15100813457) (lf 46734412128261) (lf 8707908163813707907236) (lf 3244331))) (node (node (node (lf 10000343173) (lf 92369177608216) (lf 10000343173) (lf 10000343173)) (lf 15906250925) (lf 123709085556881) (lf 132507191861423)) (node (node (lf 1812127763) (lf 126458065109076) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 6241869907) (lf 974903)) (node (lf 13745371906056) (lf 532525) (lf 17114587351) (lf 141304224686273)) (node (lf 125905692598437) (lf 127008023109831) (lf 131407143526599) (lf 3178821))) (node (node (node (lf 13355835527) (lf 1376296) (lf 13355835527) (lf 13355835527)) (lf 11879702671) (lf 14295916691) (lf 508966138500743216)) (node (node (lf 46732801122323) (lf 131956697071716) (lf 46732801122323) (lf 46732801122323)) (lf 34638307680295) (lf 6510321755) (lf 8389615675)) (node (lf 761889) (lf 11732417495893935570990) (lf 141302345474265) (lf 3211529)) (node (lf 56628540137479) (lf 6241787981) (lf 62129454227497) (lf 3342667))) (node (node (node (lf 92919001391241) (lf 138550545711156) (lf 92919001391241) (lf 92919001391241)) (lf 26941055115281) (lf 8117540287063797563540) (lf 1007715)) (node (lf 117110136316053) (lf 12953510057) (lf 139103322218715) (lf 1153060609606975724)) (node (lf 999903581216882830) (lf 140200551866551) (lf 59930162520101) (lf 3244315)) (node (lf 22542605918217) (lf 1695823) (lf 13429734148748914294828) (lf 3228003)))) (node (node (node (node (lf 1204357) (lf 3342715) (lf 1204357) (lf 1204357)) (lf 163831125229612) (lf 53331750412305) (lf 69826572574767)) (node (node (lf 1771031555610981269512) (lf 139650862661696) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 106114751766673) (lf 9076770979996205891734) (lf 1859763)) (node (lf 118209782161559) (lf 12550824091) (lf 15101321435) (lf 9445881521099734106302)) (node (lf 123708011454609) (lf 125908377247941) (lf 1892455) (lf 3178801))) (node (node (node (lf 13221666949) (lf 1245208) (lf 13221666949) (lf 13221666949)) (lf 1433647) (lf 1080978823360118928) (lf 140203773255855)) (node (node (lf 10134659219) (lf 123159664394326) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 6376087579) (lf 7986798679)) (node (lf 14563877013) (lf 8389042221) (lf 53332690051153) (lf 1157563658807279808)) (node (lf 125905692565637) (lf 117661570228358) (lf 8781695141208057757862) (lf 3342661))) (node (node (node (lf 1122313) (lf 126455112319016) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 1744981) (lf 132507191877809)) (node (node (lf 29138736029701) (lf 138553901154406) (lf 29138736029701) (lf 29138736029701)) (lf 531458844581576742) (lf 53332555767885) (lf 17114833147)) (node (lf 761869) (lf 11732696719620923899950) (lf 8302034753247350751392) (lf 3293453)) (node (lf 100617059377319) (lf 7315497029) (lf 128108608659625) (lf 3293521))) (node (node (node (lf 9887797121270329483268) (lf 116560447045686) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416572945) (lf 9003002018649834291348) (lf 811059)) (node (lf 30238247673875) (lf 12953493657) (lf 139103322218701) (lf 1153060609204256988)) (node (lf 6509830169) (lf 17114325175) (lf 59930162274341) (lf 3195173)) (node (lf 57727112224777) (lf 6375989319) (lf 132507057823949) (lf 3195245)))) (node (node (node (node (lf 872488965) (lf 100065222246416) (lf 872488965) (lf 872488965)) (lf 1417261) (lf 62128917192721) (lf 13503521126143398363182)) (node (node (lf 7674566190327676371080) (lf 1867876) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607913) (lf 119311441764505) (lf 16980549845)) (node (lf 12282159239) (lf 532539) (lf 140202833862863) (lf 9408965512754617893054)) (node (lf 55528357437477) (lf 116561924366468) (lf 56631493189671) (lf 3326269))) (node (node (node (lf 4764803079) (lf 125354526933016) (lf 4764803079) (lf 4764803079)) (lf 4228243495) (lf 5839167571) (lf 1974385)) (node (node (lf 14161240211) (lf 138552827412566) (lf 14161240211) (lf 14161240211)) (lf 837769598330101906) (lf 16846135515) (lf 17114783959)) (node (lf 1270064576834265106) (lf 1564735) (lf 436900847076114464) (lf 3227907)) (node (lf 1368103) (lf 745551) (lf 1908841) (lf 3260743))) (node (node (node (lf 13745036271621) (lf 100067638165556) (lf 13745036271621) (lf 13745036271621)) (lf 1450033) (lf 50583239802900) (lf 8892402629997261095088)) (node (node (lf 5704425477) (lf 139654889193596) (lf 5704425477) (lf 5704425477)) (lf 12819292327) (lf 6510321741) (lf 17114816699)) (node (lf 12819112087) (lf 140200686117051) (lf 9445746396616225063072) (lf 3293455)) (node (lf 127005875364007) (lf 14832771277) (lf 131957033566376) (lf 3342675))) (node (node (node (lf 1216014781417381894) (lf 126456051843126) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 91880723694654925561987088) (lf 47834326425623) (lf 2056437)) (node (lf 47832447000599) (lf 105565331554456) (lf 53332690034775) (lf 69827243532351)) (node (lf 35736342700049) (lf 4362592289) (lf 486444291670442020) (lf 3162407)) (node (lf 468400752277372936) (lf 4058707078566841466894) (lf 132507057627309) (lf 3162479)))) (node (node (node (node (lf 2483200005) (lf 125353990062096) (lf 2483200005) (lf 2483200005)) (lf 368677) (lf 132506252353743) (lf 132507192058063)) (node (node (lf 7674638256168252833928) (lf 2080894) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691421747) (lf 123159866687640) (lf 16443416757)) (node (lf 1253401) (lf 1024059) (lf 14967070935) (lf 141304358904033)) (node (lf 55528894275589) (lf 56630687883271) (lf 4353900032388126785574) (lf 3277119))) (node (node (node (lf 4765048839) (lf 139648178307096) (lf 4765048839) (lf 4765048839)) (lf 7449600047) (lf 5839151123) (lf 62129722499121)) (node (node (lf 29138736029715) (lf 131956428636256) (lf 29138736029715) (lf 29138736029715)) (lf 29140413874196) (lf 9224371956933029675162) (lf 16577650871)) (node (lf 119859250946194) (lf 69823350956087) (lf 53332488618016) (lf 3318163)) (node (lf 56628540153895) (lf 1794255) (lf 7584161895) (lf 3195211))) (node (node (node (lf 9740061023700435124228) (lf 123157382692916) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35737416622097) (lf 121510599237829) (lf 1007735)) (node (lf 117108257235091) (lf 9076653868811560468630) (lf 8389369941) (lf 8389501021)) (node (lf 999887088542466190) (lf 12953575599) (lf 15504023779) (lf 3227927)) (node (lf 1035923583082487942) (lf 13758931085) (lf 62129722662957) (lf 3293535))) (node (node (node (lf 13892722831) (lf 1572928) (lf 13892722831) (lf 13892722831)) (lf 97318524493969) (lf 531476438915366934) (lf 2056439)) (node (lf 10256777027746147745798) (lf 516155) (lf 69825498701903) (lf 572024230805094462)) (node (lf 10805780625) (lf 12953575601) (lf 128108474179749) (lf 3309863)) (node (lf 11342749833) (lf 14966972615) (lf 139104127393965) (lf 3309935))))) (node (node (node (node (node (lf 155655) (lf 3195259) (lf 155655) (lf 155655)) (lf 385069) (lf 8781650092566125265038) (lf 62129856897103)) (node (node (lf 26939175837705) (lf 126456722931776) (lf 26939175837705) (lf 26939175837705)) (lf 106114751766697) (lf 9076798002144061571270) (lf 2056403)) (node (lf 12282175639) (lf 8254906427) (lf 12913288357382577635406) (lf 140204578824383)) (node (lf 15101075617) (lf 55531042021381) (lf 9003056068993060733092) (lf 3260715))) (node (node (node (lf 13221568645) (lf 98966247473176) (lf 13221568645) (lf 13221568645)) (lf 15906218149) (lf 132505178579089) (lf 140203773452495)) (node (node (lf 3422740499) (lf 131955623329876) (lf 3422740499) (lf 3422740499)) (lf 11289668611578937106450) (lf 8255152219) (lf 8523800679)) (node (lf 17593863946248) (lf 8389140525) (lf 17114587343) (lf 141304224555201)) (node (lf 125906229469349) (lf 118211393151111) (lf 131407143297191) (lf 3195205))) (node (node (node (lf 11208417415) (lf 117659019165736) (lf 11208417415) (lf 11208417415)) (lf 16040468655) (lf 14698602707) (lf 141303419363565)) (node (node (lf 1677893637) (lf 138553766936676) (lf 1677893637) (lf 1677893637)) (lf 30239992635415) (lf 68725718605909) (lf 8523833435)) (node (lf 172045) (lf 96114251527134608856891438) (lf 123709890961569) (lf 3227913)) (node (lf 10846928735012546469894) (lf 7315529805) (lf 7047258153) (lf 3178833))) (node (node (node (lf 756688309476966532) (lf 139650057355316) (lf 756688309476966532) (lf 756688309476966532)) (lf 62125695672361) (lf 9003002018649834406036) (lf 1007699)) (node (lf 117110136283269) (lf 12953510041) (lf 139103053766869) (lf 1153060609606975708)) (node (lf 1318945) (lf 17114325179) (lf 55531981545509) (lf 3293467)) (node (lf 26940786663433) (lf 5436465223) (lf 13429788193594314162220) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 83572547584016) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 62127843434513) (lf 69826438291535)) (node (node (lf 2951623176328392572936) (lf 1736788) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 132504104607917) (lf 9076798002144061472918) (lf 1728691)) (node (lf 12282159251) (lf 16845856923) (lf 123710025162959) (lf 9445881521099733975230)) (node (lf 1008911880453030032) (lf 117111747289221) (lf 61029942616135) (lf 3211569))) (node (node (node (lf 13221798021) (lf 116558433779736) (lf 13221798021) (lf 13221798021)) (lf 3288719399) (lf 1080987069898670224) (lf 1080995317645164718)) (node (node (lf 10403094675) (lf 125358687682646) (lf 10403094675) (lf 10403094675)) (lf 12550856883) (lf 4501428942933745877018) (lf 7986798647)) (node (lf 14563942553) (lf 1024053) (lf 53332690051105) (lf 3162371)) (node (lf 125906229436549) (lf 126457663250566) (lf 9076843046387410583718) (lf 3162439))) (node (node (node (lf 13745036271623) (lf 131952670539816) (lf 13745036271623) (lf 13745036271623)) (lf 12819226767) (lf 51132995624981) (lf 132507057660081)) (node (node (lf 46730922074117) (lf 139653412798566) (lf 46730922074117) (lf 46730922074117)) (lf 531458844581576726) (lf 68725987057749) (lf 16980599003)) (node (lf 414348759649124364) (lf 11732696719070832541742) (lf 9445746397716005191840) (lf 3326221)) (node (lf 127005338443943) (lf 5167947789) (lf 132506789404841) (lf 3342673))) (node (node (node (lf 95117487743109) (lf 117659958689846) (lf 95117487743109) (lf 95117487743109)) (lf 62126769446953) (lf 1761367) (lf 679987)) (node (lf 47830433718291) (lf 12148088985) (lf 139103053717709) (lf 2089087)) (node (lf 4362346513) (lf 17114325167) (lf 486445941139456068) (lf 3227941)) (node (lf 216195324652584968) (lf 7449731143) (lf 132507057823917) (lf 3244397)))) (node (node (node (node (lf 1409359877) (lf 105562780467216) (lf 1409359877) (lf 1409359877)) (lf 3288703013) (lf 12396644407632502292496) (lf 13503584177088541343790)) (node (node (lf 7674638247921714299016) (lf 1884262) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607889) (lf 123709622509721) (lf 16980549813)) (node (lf 14429642887) (lf 8389140539) (lf 15101321423) (lf 141304359002353)) (node (lf 29139809902597) (lf 125358017388676) (lf 61029808136231) (lf 3162431))) (node (node (node (lf 1543626759) (lf 126454038577176) (lf 1543626759) (lf 1543626759)) (lf 3154436111) (lf 6107603027) (lf 62129856946257)) (node (node (lf 7748434236364146507923) (lf 139652339056726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 14967070931) (lf 17114783927)) (node (lf 12550627475) (lf 35738356244535) (lf 53332622934048) (lf 3252619)) (node (lf 30239724216359) (lf 181425459019852) (lf 62129454243941) (lf 3293511))) (node (node (node (lf 22541666164741) (lf 105565196386356) (lf 22541666164741) (lf 22541666164741)) (lf 35737416622121) (lf 46734747664404) (lf 9445818464107209818288)) (node (lf 5704687637) (lf 12282290327) (lf 8389402717) (lf 16846119099)) (node (lf 12819062935) (lf 106115691372719) (lf 1859683) (lf 3326229)) (node (lf 127005338427527) (lf 15906513101) (lf 1941613) (lf 3342685))) (node (node (node (lf 1216014783430647814) (lf 131953610063926) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 91882494582086001678942224) (lf 52232641372183) (lf 2007267)) (node (lf 47832446984211) (lf 100067639099544) (lf 69825498701915) (lf 69826975227999)) (node (lf 53328528744465) (lf 35738356162593) (lf 486445941139210276) (lf 3211559)) (node (lf 468400752277356552) (lf 14027448519) (lf 139104127590605) (lf 3211631)))) (node (node (node (node (lf 4630683653) (lf 126453501706256) (lf 4630683653) (lf 4630683653)) (lf 7315234853) (lf 123709085573265) (lf 132507192058031)) (node (node (lf 1543675923) (lf 117661971955796) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 123159866671256) (lf 1040503)) (node (lf 18143619768341) (lf 4362510381) (lf 17114587355) (lf 141304358904001)) (node (lf 10773348923201055662084) (lf 1468220762757849094) (lf 4353927054535982366758) (lf 3309887))) (node (node (node (lf 11208302727) (lf 98967321215016) (lf 11208302727) (lf 11208302727)) (lf 4058562945784431820814) (lf 12470404365078758055954) (lf 508967238281003088)) (node (node (lf 46730922074131) (lf 138553498501216) (lf 46730922074131) (lf 46730922074131)) (lf 12148056213) (lf 1810525) (lf 2056315)) (node (lf 270363) (lf 69823350956079) (lf 123710025212121) (lf 3326211)) (node (lf 56627600613383) (lf 14631420108) (lf 62129454243881) (lf 3244363))) (node (node (node (lf 92919001325703) (lf 125356405981236) (lf 92919001325703) (lf 92919001325703)) (lf 62126769446959) (lf 121510599237781) (lf 974947)) (node (lf 117110136283283) (lf 12953510069) (lf 8389369933) (lf 68727664902236)) (node (lf 999903581619568790) (lf 140200686117039) (lf 15436906723) (lf 3277079)) (node (lf 1035927981531652230) (lf 15906611405) (lf 68727060930637) (lf 3318163))) (node (node (node (lf 113811198713999) (lf 116561118134336) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849705) (lf 531472590289027094) (lf 2023651)) (node (lf 10256777044238822162438) (lf 483379) (lf 69825364451415) (lf 572024230804963390)) (node (lf 12953329817) (lf 1153027620231053472) (lf 130307497435301) (lf 3326247)) (node (lf 15637749925) (lf 16040714439) (lf 1080994217999302828) (lf 3342703))))) (node (node (node (node (node (lf 141838207991812) (lf 3219847) (lf 141838207991812) (lf 141838207991812)) (lf 483373) (lf 1712209) (lf 62129856897071)) (node (node (lf 44531361882121) (lf 131954281152576) (lf 44531361882121) (lf 44531361882121)) (lf 97318390276241) (lf 8191327264458147414166) (lf 2056371)) (node (lf 14429659287) (lf 12819325083) (lf 123710025195735) (lf 140203773386943)) (node (lf 106113677861009) (lf 1459212463857246212) (lf 9003074083391570215076) (lf 3309867))) (node (node (node (lf 10000375941) (lf 100065759117336) (lf 10000375941) (lf 10000375941)) (lf 15906218125) (lf 132506252353681) (lf 140203773452463)) (node (node (lf 5570224147) (lf 138552693194836) (lf 5570224147) (lf 5570224147)) (lf 12282405043) (lf 6376087635) (lf 8523800663)) (node (lf 17593863929864) (lf 1024065) (lf 9371954918371161194702) (lf 141303419248833)) (node (lf 125905424130181) (lf 127007486173319) (lf 9076870068535266394310) (lf 3227973))) (node (node (node (lf 13355901063) (lf 123156577386536) (lf 13355901063) (lf 13355901063)) (lf 12819226791) (lf 14430134419) (lf 132507192107217)) (node (node (lf 3556974613) (lf 139653278580836) (lf 3556974613) (lf 3556974613)) (lf 34638307581975) (lf 6241869909) (lf 8523833403)) (node (lf 6241296397) (lf 11732696719620923932726) (lf 123709622460577) (lf 3326217)) (node (lf 10847144907794660253702) (lf 5436448781) (lf 7584161833) (lf 3211601))) (node (node (node (lf 1155085) (lf 105565330604086) (lf 1155085) (lf 1155085)) (lf 35737416605713) (lf 9002984002601856041108) (lf 1007667)) (node (lf 954846693886673028) (lf 12282306713) (lf 123709890928845) (lf 1153060609606910172)) (node (lf 2214797329) (lf 12819292335) (lf 59930430971973) (lf 3326235)) (node (lf 57727649128487) (lf 6376005711) (lf 13429788191944442740780) (lf 3342691)))) (node (node (node (node (lf 9798992004) (lf 92368640737296) (lf 9798992004) (lf 9798992004)) (lf 1532079) (lf 62128917192781) (lf 69826438291503)) (node (node (lf 2951695242168969052172) (lf 1753174) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 132503030833297) (lf 9076798001593970114710) (lf 9224480056518695862450)) (node (lf 14429642899) (lf 1126004372998078618) (lf 140202833862871) (lf 9445881521099197104318)) (node (lf 1351717) (lf 125907840311429) (lf 57731273252903) (lf 3326257))) (node (node (node (lf 1543577607) (lf 117657945423896) (lf 1543577607) (lf 1543577607)) (lf 4228259887) (lf 1080987069898653840) (lf 1144046262788145326)) (node (node (lf 14161191059) (lf 126458199326806) (lf 14161191059) (lf 14161191059)) (lf 12282388627) (lf 14967087323) (lf 7986667575)) (node (lf 7969714099905612644488) (lf 1024045) (lf 53332689952801) (lf 3187075)) (node (lf 810742502202318980) (lf 647245) (lf 9076870068535266164902) (lf 3211591))) (node (node (node (lf 22541129293831) (lf 138549740404776) (lf 22541129293831) (lf 22541129293831)) (lf 16040583343) (lf 51132995510293) (lf 9445818464107210014928)) (node (node (lf 46732801155093) (lf 138554572243056) (lf 46732801155093) (lf 46732801155093)) (lf 531454995955236886) (lf 6510321749) (lf 16980598971)) (node (lf 10805797015) (lf 106115691405495) (lf 9445746397716005126304) (lf 3162383)) (node (lf 127005875314855) (lf 7315628109) (lf 132506789388457) (lf 3162451))) (node (node (node (lf 112161729912964) (lf 123157516910646) (lf 112161729912964) (lf 112161729912964)) (lf 62125695639569) (lf 52232641470535) (lf 549504032302579762)) (node (lf 30238247673863) (lf 12953395353) (lf 1008927827197329612) (lf 69827243663455)) (node (lf 6509830161) (lf 1581121) (lf 486445941139456036) (lf 3309861)) (node (lf 468400752277372964) (lf 7449862223) (lf 139104396091597) (lf 3309933)))) (node (node (node (node (lf 2483101701) (lf 1179664) (lf 2483101701) (lf 2483101701)) (lf 401453) (lf 12396716465226540220432) (lf 13503584176538181550126)) (node (node (lf 7674638256168252850316) (lf 1966192) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8855301943827497320616) (lf 123709622493337) (lf 16443547861)) (node (lf 14429905047) (lf 483381) (lf 17114603743) (lf 141304359002337)) (node (lf 55528894308389) (lf 1630279) (lf 4353927054535982596166) (lf 3211583))) (node (node (node (lf 2617434119) (lf 131951596797976) (lf 2617434119) (lf 2617434119)) (lf 7449468967) (lf 5704933395) (lf 62129856946225)) (node (node (lf 1220629) (lf 125359358771296) (lf 1220629) (lf 1220629)) (lf 3557187621) (lf 14698569883) (lf 16577781975)) (node (lf 14698111123) (lf 69823350956091) (lf 436900847076114464) (lf 3260675)) (node (lf 56628003282983) (lf 1695949) (lf 7047274597) (lf 3342663))) (node (node (node (lf 22541666230281) (lf 1474612) (lf 22541666230281) (lf 22541666230281)) (lf 26941189333009) (lf 50583239688212) (lf 9445818464106941382832)) (node (lf 46732801122309) (lf 16577388711) (lf 68725718556749) (lf 1144052860663316666)) (node (lf 12819062927) (lf 12953575607) (lf 6913040483) (lf 3162391)) (node (lf 127005875298439) (lf 14832738501) (lf 68727060930661) (lf 3211615))) (node (node (node (lf 9731956871) (lf 138550679928886) (lf 9731956871) (lf 9731956871)) (lf 91882494649641645491191824) (lf 531476438915366982) (lf 2007251)) (node (lf 47832446984199) (lf 105565331456152) (lf 53332690001999) (lf 69826438225983)) (node (lf 53330676293657) (lf 4362477601) (lf 130307497681061) (lf 3227943)) (node (lf 15637749927) (lf 14966989007) (lf 139104127590573) (lf 3244399)))) (node (node (node (node (lf 4630814725) (lf 131951059927056) (lf 4630814725) (lf 4630814725)) (lf 892973) (lf 132505178595473) (lf 140203907735759)) (node (node (lf 3422724115) (lf 123159530176596) (lf 3422724115) (lf 3422724115)) (lf 3557187603) (lf 1794139) (lf 974951)) (node (lf 13745439023113) (lf 532533) (lf 140202699579599) (lf 141304358772929)) (node (lf 10773348927599370608644) (lf 1468229558850871302) (lf 131407277777063) (lf 3326271))) (node (node (node (lf 13355786375) (lf 100066832859176) (lf 13355786375) (lf 13355786375)) (lf 11879702695) (lf 14430150867) (lf 508967238281003056)) (node (node (lf 3556941843) (lf 139653010145376) (lf 3556941843) (lf 3556941843)) (lf 1098977826827436180) (lf 53332555817045) (lf 8523849851)) (node (lf 761883) (lf 69823216705591) (lf 141302345490649) (lf 3350935)) (node (lf 30239724199943) (lf 1679437) (lf 7047274537) (lf 3260747))) (node (node (node (lf 84122371432581) (lf 126455917625396) (lf 84122371432581) (lf 84122371432581)) (lf 62125695688721) (lf 119311307415701) (lf 974931)) (node (lf 99516071190661) (lf 12282405033) (lf 105181121531399715726983244) (lf 141304224768221)) (node (lf 999903581619568782) (lf 17114341567) (lf 1876069) (lf 3293463)) (node (lf 1384489) (lf 14832738445) (lf 68727060930605) (lf 3342687))) (node (node (node (lf 13892968591) (lf 117660629778496) (lf 13892968591) (lf 13892968591)) (lf 106114751783057) (lf 531476438915268630) (lf 2023635)) (node (lf 10268893331) (lf 483355) (lf 69825364418639) (lf 572024230268092478)) (node (lf 15100813465) (lf 1613893) (lf 9003074085041039229124) (lf 3162411)) (node (lf 15637815465) (lf 13893165199) (lf 1135039063399170220) (lf 3252619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bf246ac0cf0241 0x10cc23d48d78d7e 0x236e332845091b3 0xd7410848dd8dba) (w 0x199437e435d86a6 0x197c23c48df8cbe 0x19cc373447988fe 0x147c242447f8dd6)) (q (w 0x19ac16746e78d66 0x15400346eb8b36 0x19d42c448e180a2 0x6d416545838b06) (w 0x1e0c0ce820b0682 0x1ccc39787350ed2 0x162635480070e5a 0x238e340868b0b51))) (q (q (w 0x1bea472c0f30241 0x6842fe48e78c06 0x11641ec82bf034a 0x1a1438448e98d1a) (w 0xac1ca48eb8cfe 0x1b8423084650bd2 0x23b622086930d9a 0x11ea477c6670599)) (q (w 0x118a478c6610cda 0x1192231c46b0cee 0x11ae34986e10d0a 0x1b82479c29b0599) (w 0x114a47ac6930d96 0x1acc24448f78866 0x3a47dc10711f3 0x3fe07f81038206)))) (q (q (q (w 0x121e243867f0919 0x123612382d303b9 0x21723bcc7f90ef1 0x23f643088630bd2) (w 0x23fe45e81851111 0x240617682eb1081 0xd461a8835b0421 0x1b92481c5570b2d)) (q (w 0x1192482c6cb0e32 0x201c3dd490781c6 0x242e36586e49213 0x242a486c6951209) (w 0xdb4108490f8e2e 0x224424b888c9223 0x24562dd86409227 0x224448bc495111d))) (q (q (w 0x246e1af870c9233 0x247642082e710cd 0x247417282ef107d 0x247e35f86f8923b) (w 0x1222490c29b0575 0x199437c49238a22 0x249e2678456924b 0x240441182e91051)) (q (w 0x24ae36586e29253 0x1bf2483c69b120d 0x16dc45b492d8676 0x24c634e86fa925f) (w 0x842499c75901f5 0x8d41654285850a 0xccc1bc42358472 0x12f42ea86e8926b))))) (q (q (q (q (w 0x24e60718856926f 0x11fa29bc4f10a6d 0x1cec3af493b8bd2 0x2154177883c8e77) (w 0x38c454475f9202 0x1a7437e490190ca 0x1e1c3ee87c0927b 0x1b9249fc20b076a)) (q (w 0x12f437249418d2a 0x1cfc3c44943829a 0x10fc23247898416 0x251e2198454928b) (w 0x8424a4c35f02c1 0x148c47d494b8d9e 0x1d6e3ff875a91f7 0x11fa3b0c73f0ec1))) (q (q (w 0xcec1bc494d8bde 0x25461b18210929f 0x21524a9c4cd1071 0x11fa4aac85b0312) (w 0x144424349578baa 0x256e36286fc92b3 0x15224aec6cd0975 0x19b422a495f89d6)) (q (w 0x1e1e3c3820a92c3 0x258e0bf85170aa1 0x165a4b2c6030e01 0x25224b3c5570c06) (w 0x11ea4a4c1850a2e 0xcec165496991be 0x1b54347496b8d52 0xed448487f48dab)))) (q (q (q (w 0x1b2c384496d8c26 0x25c63ff873292df 0x17fa4b9c0070f06 0x25d62bf8585044a) (w 0xed400389710f79 0x25de3ff87bc92e3 0x25e635384f908ed 0x1aa44bdc29b0595)) (q (w 0x1cf639f873c92fb 0x15b239fc2ab0169 0x1a3a4bfc4510cd2 0xdfc2bf4981855a) (w 0x65c0f7498388a2 0x261e35f86dc930b 0x11524bec33b12f9 0x1b3434749898cd2))) (q (q (w 0x263606a84529317 0x1abc23b498f899e 0x17cc1de49918866 0x264e32b865107ea) (w 0x265632b82230c9d 0x11e24cbc6d30421 0x104c29c499981e6 0x1cd439980069337)) (q (w 0xaec3368452933b 0x91c11f837c933f 0x224c2eb88969343 0x269602b81249347) (w 0x1ff236ac4450da9 0xf2c36e49a78f12 0x26ae05b84569353 0x224a0e6c1cd0421)))))) (q (q (q (q (q (w 0x25cc10549ad870a 0x1e0e3c1820a92e7 0x1b724d7c66b0595 0x15b24d8c4530cca) (w 0x1ef41da49b38cc6 0x26d606782ba8f7b 0x23824dbc413102d 0x1602399c7350e66)) (q (w 0x199c37e47358bee 0x1cbc396800691c3 0x1cbe26784528e5b 0x14d24dcc4cf0a69) (w 0x3a423c49bb82d6 0x26fe1bf8450937b 0x1c2a4e0c0ef0249 0x198416449c38d96))) (q (q (w 0x60440c42c985a2 0x184c19b89a685a3 0x206637c86fd0476 0x1b724e2c3910b09) (w 0xdac38949c78bae 0x272e06581269393 0x4824e6c4f10911 0x13e442849cf8176)) (q (w 0xabc34749d1908a 0xd9438942af8886 0x275626788f693a7 0x1aa449649d781aa) (w 0x276621f8488925b 0xc36186830b0d1d 0x24261da89090fad 0x1b4c4e949db8a0a)))) (q (q (q (w 0x2776124808093a7 0x18fa4efc60b0df1 0x10fc23349e18baa 0xaec335856e93c7) (w 0x279e26d88f693cb 0xf5432849e981aa 0x19a42cb49eb8cae 0x180c37c49ed88fa)) (q (w 0x27c626d845293df 0x122a4f9c50d0909 0x27d635d8111088e 0x1aec1ac850f0e19) (w 0x27e602b881693ef 0x16624fdc5170e19 0x201c3d249fd8aae 0x18ba4ffc7c70f4b))) (q (q (w 0x183c49f4a0187fa 0x19a42cd4a038c1a 0x281e2ad85a8940b 0x1542504c6630b2d) (w 0x14342a84a0b8a22 0x281423e4a0d8836 0x283e34e88d6940b 0x27da508c49113b1)) (q (w 0x16fc44a49f78e3e 0xb6402281d89427 0x17a437142d9848e 0x259634e8964942b) (w 0x236250bc03f0b59 0x38c2334a198d42 0x2876301891e9437 0x286e34d843f1435))))) (q (q (q (q (w 0x1ba50fc3d50aa5 0x1cf40034a2187c2 0x171c2e288c28e7b 0xda61b489509447) (w 0x18fa4a8c50f11f1 0x9ac40f4a258c06 0x155c2cd4a2784da 0x28ae35e86e89453)) (q (w 0x265c3854a2d8baa 0x2324137881c945f 0x225c13788169463 0x28d627484649467) (w 0x169a51bc0d513e1 0x9bc4434a398ab6 0xc9c43b4a3b902a 0x1c343108996947b))) (q (q (w 0xc9c4654a3f8e22 0x290e19388989483 0x25de1da89770f4d 0x171c44b4a458712) (w 0x274c4888a3e948f 0x161a4e9c6b10c32 0xd943864a498d06 0x1c42525c9970422)) (q (w 0x2772387c70f0cf6 0x124c50d47118082 0x286e34a890e93bb 0x271239ac6910e69) (w 0x1a9447349c58d2e 0x1ce639c800691cf 0x1a398c731000d 0x1dfc10540078e6e)))) (q (q (q (w 0x1dfe3c0820a8e6f 0xa92105c7850415 0x1ee41da42a58f22 0x1e163dd83b48f03) (w 0xed23c8c7bf0769 0x1f0c1da47b98f82 0x1eee3e8843c876b 0x10f23dfc7d30879)) (q (w 0x1f8c2ac443d8f9e 0x1f0e3f385588f83 0x15623e7c7e10ab1 0x202c36445598fca) (w 0x1f4e40286c88fa3 0x1b223f0c8090d91 0x200c3ca46c99002 0x1d3e401874e8f2b))) (q (q (w 0x1dca3abc8030ead 0x200c3d647739006 0x1f8e40187f28f5b 0x1e0239bc8030e6d) (w 0x200c21e47819006 0x1b2640186c8887b 0x1daa3a4c8070e91 0x201c3f5476b900e)) (q (w 0x1cc640387308fcb 0x1e123bfc8070efd 0x201c3e74785900e 0x1f4e40387d28f9f) (w 0x1db23a2c7ff0e89 0x1ffc3bb476d8ffe 0x1e9e3ff87a68eef 0xa923d8c7ff0f61))))))) (q (q (q (q (q (q (w 0x1ffc3e042a58ffe 0x1ece3fc87b28f83 0x82a003c7f9000d 0x1fe43c8420b8ff2) (w 0x1d2e3ee874a8f23 0x1d923a9c7dd0ea5 0x1f743d447658fba 0x1ed63ee87b48f53)) (q (w 0x1f6a3e5c7dd0f95 0x1f7439c47db8fba 0x1ee63ee87b88e73 0x1dc23cfc7a10f3d) (w 0x1e843b347718f42 0x1df63d0877c8ecf 0x1d523a3c7a10e8d 0x1e843c947558f42))) (q (q (w 0x1d363d0874c8f27 0x23b23c7c7a10f1d 0x19dc47447a18772 0x1f9e33582ba8fbb) (w 0x15d23f5c19713c9 0x171444947f3832e 0x1ffe35c85ac8ff3 0x10843274801839e)) (q (w 0x1a14372464f8bd6 0x201606a84549007 0x201e06d80e1001d 0x15c410c83cb127d) (w 0x186432848098ade 0x180c42f480b8b9a 0x9c41bc48e990c2 0x27962e0889291db)))) (q (q (q (w 0x29362db85c11191 0x242a527c41b0a91 0x294e2748a518d26 0x2956137805703e9) (w 0x1bea52bc37f08d1 0x1af42d88a598c02 0x10d44b84a5b8d06 0x103c29d4a5d886e)) (q (w 0x29860288a5c94bf 0x11fc37282231295 0x6dc0de89729297 0x2996365870c94c7) (w 0x299e145827f0421 0x1662534c0eb1339 0x29ae2ab86030376 0x7bc536c1930f0d))) (q (q (w 0x29be1a082c7067e 0xed24adc4f512b5 0xed2538c409081e 0x14e432184fb0bb2) (w 0x1ce4537895b14e2 0x15402880eb0e7a 0x12b2539c1270242 0x1b1437c4a758d8a)) (q (w 0x29e62ec863c94ef 0x29da53dc6850915 0x29de31c8a7109ea 0x13d437b8a790769) (w 0x1e2453b853909f6 0x1b1c3c44a7d867e 0x256c31c8a710df6 0x2a06062812694ff))))) (q (q (q (q (w 0x3ac0f28a83933a 0xa8416682cb01de 0x134c3dc87bd0f0e 0x2a1e0dd89fc950b) (w 0x2a26003875d01f9 0x24de29d89370c85 0x2a2e3bf87970699 0x2a3609282c703e5)) (q (w 0x1c22547c0eb12e1 0x18fc29a860109e2 0x24ac37285d5097a 0x1b92548c6b30d96) (w 0x1bdc29c4a938d7a 0x43c05a4a958c82 0x299c40940b5888e 0x2a660648452952f))) (q (q (w 0x144075873914dd 0x29be546812100aa 0x298254dc0371511 0x324093845300aa) (w 0x103c2048a61899e 0x2a74267853a953b 0x2a7e4468a9d82d6 0x2a863dc87ef0bcd)) (q (w 0x1cf2551c3cb08ad 0x14439e4aa581de 0xb32554c055154f 0x1e2439e82a101d6) (w 0x6640c981b9036a 0xb32555c1f503e6 0x2abe0758aad8546 0x2aa65578aa91555)))) (q (q (q (w 0x1142555c1b50f05 0x13d429a4ab1897e 0x7ba55ac4bf1567 0x148c5324ab78392) (w 0x299255dc6b31573 0x12f44ab4abd8d66 0xd2a55fc53b0c86 0x19ba1a3c3470412)) (q (w 0xd7c43c434b8aca 0xf742fe4ac186ae 0x19b41664ac38dc6 0x2b1e36786e4958b) (w 0x297a564c07b012d 0xd7c55e4acb8996 0x2b3e38c8523159b 0x29c4559c4c31565))) (q (q (w 0x15453980b90e7a 0xf6c0374a7380a2 0x226c539889295a3 0x2a5444d4ad3951a) (w 0x2aa44494a9595a6 0x2b4e44d895b14e2 0x7d40dc80550e79 0x2aa4550821d03de)) (q (w 0x130c26983ef076a 0x190c320853b0a72 0x1b6454a8aaf15a6 0x6641c34a958d46) (w 0x21a2569c56d0ade 0x198c5694ad585ba 0x5ac54a8ad495af 0x1c645484a958b8e)))))) (q (q (q (q (q (w 0x171c0b58695152a 0x2a3453988829523 0x2aa44414a738676 0x2acc5388a7306f2) (w 0x2a5605c814c94e7 0x1ce4261806b0262 0x1540288a710e96 0x2a3419187890f0e)) (q (w 0x222c1bc83350672 0x1a8c207841314e6 0xcc419e87888263 0xd0a198c79305f6) (w 0xcc410382050646 0xcc65598a710f3e 0x21ea3a5c4f10df9 0x1b6415a833106f2))) (q (q (w 0x1ca455f81311136 0x171c0b586330a52 0x2e409041319522 0x1ccc3c1433181d6) (w 0xde419a8339151a 0x1572399c3310646 0x45c347848f0b46 0x166a2d1c869054e)) (q (w 0x29ce2ab87938376 0x1c4a554c73310f5 0x21ec1bc83330b46 0x1b2c35985231552) (w 0x5ac34a8a910262 0x223c54f843f0b8e 0x168e3548a6a8263 0x1192535c3dd0dc9)))) (q (q (q (w 0x2e439c4a9181ca 0x18f451686f8953f 0x2aa633382ca945b 0x299255fc1b9059d) (w 0x175431e4ad98e32 0x2b761af837c95b7 0x204a56fc8b50e32 0x18f2570c18105ba)) (q (w 0x29a2571c5d507de 0xc143c44a6981de 0x18e453b8a7f0df2 0x9b443d4ae58a72) (w 0x7940dc8a8295cf 0x1ef43c482a10596 0x2a12541c4d3076a 0x1a8c132825914fa))) (q (q (w 0x14e427d853b0942 0xcfc3c44a859126 0x2a1453bca7714fe 0x29fe351826504b2) (w 0x2a1625e89051135 0x2992574c6950a76 0x2bae44d871906be 0x2bac2788a850a69)) (q (w 0x2a1c4664a858d2a 0x2a1435986b7118e 0x29fc542cae90c72 0x21ec2e38ad50d46) (w 0x2a0c29d4ae984da 0x21b41988a7714fa 0x2b9455984fb05ba 0x21fc13282590d3a))))) (q (q (q (q (w 0x22b443f8adf04da 0x4c4136825315d2 0x2b9a53bc16b0b8e 0x29fc53ec26f15c2) (w 0x2a1443d4a7f8b8e 0x9b453f8a7d0d46 0xb4443f4a7d8b8e 0x9bc0b58a7714fa)) (q (w 0x2a92098c13104da 0x49c1988125018a 0x29de2eb856c85a3 0x1b04180878914e1) (w 0x135453ec6dd0a76 0x229c45085d702d6 0x4c41328259153a 0x82e105879a94ff))) (q (q (w 0x2a1617d8a838692 0x198c360897715a5 0x25dc26a86dc92ef 0x175c3218409081e) (w 0x2a7445388a112ef 0x29fe2e38a7f0262 0x14ea54ec33306f9 0x5ac26a8a7d0c76)) (q (w 0x4c412c82651132 0x15d402a838694fb 0xa843374aa583ea 0x2b96290848695bf) (w 0x224a573c6b30e25 0x112c53e889912ee 0x4c62e3813114fe 0x25de30381b70b31)))) (q (q (q (w 0x29f611782310df5 0x29fe11782310e01 0x2962574c7191255 0xdc3964a598d7a) (w 0x2f42b5812503e2 0x114c2288057019a 0x1e043e58435082e 0xf9c2f287e90fde)) (q (w 0x2bae29d8535078a 0x2ba42f8835d1579 0x1e143e34aed8e46 0xafc15382f695df) (w 0x49401b81f095e3 0x2bbc20b4af380a2 0x17943f2878c95df 0x2bd610c83c504ee))) (q (q (w 0x2bde3c087e90bc9 0x2baa57cc219078a 0xe045304aeb8432 0x25fc29d853507ce) (w 0x2bae098816b15d6 0xdf257dc05503e1 0x2bfe2f88afd86a2 0x29f2580c21915ed)) (q (w 0x2aa6117822d1552 0x1be2581c71d15b9 0x2c1633185570c26 0x9dc10382151012) (w 0x2c1e3c2878d0fea 0x9dc584c7370f15 0x2c3600e85749617 0x17c43718a590ca9)))))))) (q (q (q (q (q (q (q (w 0x1c8c1be833306a2 0xcfc1654a5990ea 0x8540f08b0b161f 0xf042b685750cd6) (w 0x7841654b1195de 0x2c4e2b685750cd6 0x2c465548af51621 0xdbc203825314b2)) (q (w 0x2c445704b158d3a 0xdbc34a82dd162a 0x8642f24b118d3a 0x2c3e1508b0e962b) (w 0x2c5e1c3873d0f55 0x6644b84b19803a 0x3bc57b8b190aea 0x25ba58dc4f5013a))) (q (q (w 0x1adc30c8b1d8e2a 0x2c7e43a887310f2 0xb3a590c36b14c9 0x49a591c12503ca) (w 0x1542ba8b25803a 0x3ac07787310332 0x2c54569866b1646 0x105c3e387a50fca)) (q (w 0x1f5c2824b278d46 0x2b8452c4b298e62 0xf9c5884a598d2a 0x2c6c4344b1189ea) (w 0x98c2088127024a 0xf9c16e8b1100ae 0x21e457688749623 0x1a5427882dd1637)))) (q (q (q (w 0x2cb61f38b269657 0x226c19987231579 0xf041e28b13112e 0x13c459586a3165a) (w 0x28cc576889a9657 0x14ec5888b2b0106 0x20e34a853509e2 0x225436683a30779)) (q (w 0x123c2aa85570d1e 0xf0435d82a70ada 0x2be421f8117077e 0x1a544468aef10d2) (w 0x3f43b083b495db 0x4c45764b1195e6 0x2bb627a83e709e2 0x2be419d83c11625))) (q (q (w 0x2bb434e887b15de 0x2bb627a83e70262 0x157257cc26b10f5 0x25bc153868f0c32) (w 0x10fc36586b30e2a 0x225c446889b10d2 0x1c5455e4b2b8d2a 0xc0c1528782965b)) (q (w 0x13c40988b2a8607 0x2c4a597caf915da 0xf041e2870d0666 0x2c9c38a86cb0d66) (w 0x2c4e35188971136 0x180430c8a871109 0x222c38a86b312de 0x2c4c5974b27910e))))) (q (q (q (q (w 0x4c40418af915da 0x14d41f384f115d6 0x1bea041c16b0a76 0x2bb63638aeb8c26) (w 0x3a589c66b0b35 0x2262597c1190222 0x8b416440838106 0x8bc1654b31845e)) (q (w 0xf9c18d893e9667 0x1a7453e84f50a76 0x1afc36e85e1042e 0x184c2ab866e966b) (w 0x14ec1f38a60966f 0x17841c0897e94c3 0x105a530ca611673 0x2c2a59dc7870f96))) (q (q (w 0x21f259ec2170636 0xa9c16e82bf0d36 0x2dc59fc18f10d2 0x2a525a0c12703e2) (w 0x1f1c3a4873100d6 0x1d2602a8051082e 0x2a564ce87c9082d 0x2d04075819901de)) (q (w 0x12ac3a4812503e2 0x2c0a3a4c3e713b6 0x1d2429d4b038302 0xf044d986dc8e93) (w 0x8b43a449b38bc2 0x14ec4d98217167a 0xf9c59d474982d6 0x2cee18a853b1366)))) (q (q (q (w 0x2cea59ec9ff082d 0x5ac10b874904aa 0x3bc59f8af28e93 0xc6c3c180c5133a) (w 0x49c092809d016e 0x1d2402b826b04ae 0x4c40b58b3514c2 0x222a041c083042e)) (q (w 0x20c4dd47498a46 0x298658f88768107 0x27f258fc0390b35 0x2c8a59ac231045a) (w 0x1e34150873101de 0x232a59dc2771616 0x2c9c4444b3f8c32 0x1540668126964f))) (q (q (w 0x2d0e2ab856e9683 0x114c22b838114b9 0x2d1e1f78596968b 0x1545924b4987d6) (w 0x49404e873c964b 0x2d2e0f48199024e 0x1c3258fc037163d 0x1b2c1b586b30a46)) (q (w 0x2d36444888b10ce 0x7a43358af50add 0x2d3e0928b231662 0x2c525a8c3c1070d) (w 0x2d442ba8b53878a 0x267439e87ed0f56 0x2d5e29188d296ab 0xd225acc3330595)))))) (q (q (q (q (q (w 0x186432b4b5b860a 0x2d7e2ab856c96bb 0x2bea586c1991619 0x1fa43f8872d1696) (w 0x222434a82be95f7 0x49c05b82a705ba 0xf7428f83bc96c3 0x24144958b1b095e)) (q (w 0x21dc43388790d2a 0x219c391887496c7 0x7a45b04b6590ee 0xf3c2ba4b61831e) (w 0x2e44ce4b678792 0xd0c37d4b698f7a 0x9dc309820716d7 0x1e6c3c787fb14fa))) (q (q (w 0x1e441da87b90cc6 0x2d9c5808b430ade 0x1284296869d16c2 0x51c046478f89f6) (w 0x6645448035011b 0x2d9c5884035813a 0x494093809d006a 0x128427d878f00ae)) (q (w 0x10f201ac52d0a56 0x28622684a30142 0x51e35d811705b5 0xfa459b443d854e) (w 0x28437e86f90606 0x1e2c363809d0fc6 0x9dc5858125024e 0x29fc15a821503d2)))) (q (q (q (w 0x12fc3d28b508143 0xfa43098b070fea 0x15d43318b250df2 0x2bd40508b430ade) (w 0x14e41e1869d14fe 0xc0e16e8af88143 0x2d9401a816b0142 0x1cc2226c1310106)) (q (w 0x4943c680ef01d6 0x8540f4819904ee 0x2c945478b2284ef 0x2c042b785750cd6) (w 0x2323c7caf316ce 0x3ac398875100ea 0x9dc092812701de 0x13ec3c781e90332))) (q (q (w 0x236296852b0942 0x184a3c8c2c703e1 0x267437c87f707d2 0x2bcc0758663164a) (w 0x2d3c5a1856f0aea 0x1a745548af504ee 0x2b4c227856c84ef 0x1eac3fe8b53160a)) (q (w 0x1a740f08b4b15f6 0xb1c4ad4a8f8786 0x1e3e54781f10f1e 0x49409380ef01d6) (w 0x14e413b80570816 0x1134554808d02d6 0x113634e80830262 0x2b84547caff08fd))))) (q (q (q (q (w 0xd443b886710ea 0x232569c4bd04a6 0x63c579408d9552 0x1a1c58682bf1512) (w 0x1b9405b809d0baa 0x1a54092812708fe 0xd4569887700ae 0xd634e84bd011a)) (q (w 0x23629c82770141 0xafc050c6870dc9 0xc0c43b82778d2a 0xc0e02b8127016e) (w 0x2c342ba844f16a9 0x1fa43ab80fc95a7 0x63c5798ad316a6 0x49c04e84bd0606))) (q (q (w 0x1e3a181c057024a 0x49c04e830301de 0x23402b840b024a 0x4c401a8a7f0a72) (w 0x5ac226869d0106 0x2361e78b00806b 0x49c181c0b715e1 0x77c08d818f03d2)) (q (w 0x1a54205c17706de 0xcdc3fa8aea889b 0x2d0c331893f0f0a 0x113434e8b670ade) (w 0x4c425084fb011a 0xd413082550106 0x1d5e3c487f0889b 0xcdc4ad478f962a)))) (q (q (q (w 0x2062046c78f011a 0x2342b78b430cc6 0x1e3c2b7408d8d3a 0x1c0437c83370cc6) (w 0xf0c34e808d07d2 0x1a5422685390816 0x9540bb80830262 0x24f201ac03504c2)) (q (w 0x2262046c3370d8e 0x1c644434035806a 0x1c8c468440b8e2a 0x276a226c40b1116) (w 0x113c58c48198942 0x222438e88d295a7 0xfca226c44d119e 0xb745a643a18742))) (q (q (w 0x242a1f9c44d16c6 0x22244458ae18d2a 0x2bae2268b6305ba 0x2baa57ac3cf0ad9) (w 0x18643874aeb897a 0x234c4658b5715f3 0x1d245934aff919e 0x1c3c3008a869603)) (q (w 0x234c5ab835f15fe 0x49c05b8b0104ee 0x63c0f48aeb0d46 0x229a575c44d097a) (w 0x2e45694b018d36 0xa8c5698570960b 0x2bcc59181210cd6 0x2b4c2ba4b0796ce))))))) (q (q (q (q (q (q (w 0x2bcc4ce87ed162a 0x49c58380eb16ce 0x1fb63518127018a 0x8bc1a482071675) (w 0x2c542b7866b0596 0x7940038afb0f36 0x3ac3f6805500ae 0x1a8c5798b67160e)) (q (w 0xd40b58aeb07e6 0x22621f9c1310106 0x2c7a3f6c4cf1656 0x2bfa569c69f0aae) (w 0x2bc2575c8d306d6 0x11a2583c36f0d2a 0x148c5304b11887e 0x2d5c3f64b1990f2))) (q (q (w 0x77c08d80b7160e 0x63c01a80830262 0xfcc0bb81e9024e 0x20665b388188fdb) (w 0x15d458a80b915f5 0x49409081e5160a 0x1e1257dcb6715e6 0x2c542ba8b51097e)) (q (w 0x105c3e387a50fca 0x2d0c0e447e596ce 0x1fc43ba8b15160b 0x49c04e873d0e62) (w 0x1f9429c4b0783e2 0x1c5444b47e59032 0x28a240cc8991136 0x242c44d4a298d3e)))) (q (q (q (w 0x206640c8aeb0d2a 0x13c41f58a2914c2 0x148c44d4a61897a 0x28a440c8b1895d7) (w 0x1f94530853907ca 0x2bcc25e8b0703ca 0x9ac12a8afb16ce 0x1dcc0e447e582ee)) (q (w 0x15c458a85570fd2 0x15459281f10aea 0x1fb45798b670fca 0x5dc01a80830262) (w 0x2ae201ac3f304aa 0x2a023f2c6b30e2a 0xb0417b47ed80aa 0x77c08d80351033))) (q (q (w 0x1b8201ac3f306de 0xfa437c43f38baa 0x2a0627d853914c3 0x21e22b1c5630cdd) (w 0xb40074ab98a46 0x20c26a803495f7 0x20e06e800e806b 0x224a4e0c0511381)) (q (w 0x6c0f84035806a 0x2c5602a8738960f 0x29e05e80a708a5 0x1c3438986190e55) (w 0x7bc5798b049633 0x1dfc3bc8193043e 0x2a02582c7970f36 0x134c3dc85e515ae))))) (q (q (q (q (w 0x1e1c3d187e90986 0x2c141a6869d0e6e 0x1eaa1a6c37905f6 0x2d0c55281c90efa) (w 0x87c0f78b6715e6 0x7d21a6c34d0326 0x250a3bec19900aa 0x1a5444d86cb0e2a)) (q (w 0x1a7c4fe4aa59132 0x52409f8aa495af 0xde419e814b112e 0xb3a0a5c4d5069a) (w 0x1ccc0a5434d83c6 0x52e01a8131099e 0x21ea552c6951601 0xb7443d4af395aa))) (q (q (w 0x2c160a58af29603 0x1c8c3de8a931501 0x226448288971136 0xcc443d899d154a) (w 0x1df426a84c309a6 0x4c458286a31382 0x52e0a584bd006a 0x52a549c1d705b5)) (q (w 0xa54547414b899e 0x226444b88170e46 0x52e0b5814a951f 0x21a2582c0e9090d) (w 0x7bc39981b3087a 0x77c08d8af1031e 0x123a21ec3790666 0x1aec15382db0092)))) (q (q (q (w 0xccc007873310d2 0x37409080e906f2 0x13c421e80b701ca 0x10f643d843f0a6a) (w 0x2232399c4f1090d 0x10f60a58035087a 0x2a94591c32710f9 0x21a221ec43d0d36)) (q (w 0x15d2592c73101d6 0x6ec5144b27831e 0x2cde39188969657 0x15c0f9832f1555) (w 0xcc44ce87c9082e 0x14ec29a83e71382 0x1a3424443318636 0xf041e2897e8f93))) (q (q (w 0x14402b8a9492ff 0x3242298127086e 0x14ec29a83e712fe 0x1cca54ac1311682) (w 0x2cee0748733872e 0x22a54ac14b1529 0x2d5c48d4b4b80ea 0xa3c32a491b91a6)) (q (w 0x208414a88d0969f 0x2d441e08b3c96a7 0x7bc0da8ad4967b 0xd1c559878496ab) (w 0x14d429d83e70662 0x184455987808663 0x78c5148331047a 0xc6c197877f16aa)))))) (q (q (q (q (q (w 0x1eb43f18073073a 0x1f1c3e287950e9e 0x1df40288057082e 0x26cc1b7853507ce) (w 0x6d45a540738a76 0x1d643e380fd082e 0x2740a287310ea2 0x49409381f3006e)) (q (w 0x14d41f3877d00e6 0x2bfa039c53b1366 0xccc2ab889b157a 0x2d8c35182cd0cde) (w 0x12a4090844d013e 0x1e1459284f5094e 0x105c3e384f10e62 0x29bc594433187ce))) (q (q (w 0xb3c165811f01d6 0x15d4335865d03c6 0xcc41d883c50ada 0xf9c02b8b3d00a2) (w 0x197452c46118efa 0x204c2b68b1b052a 0x18441e2887710ea 0xdbc27884070662)) (q (w 0x15c59e8051154a 0xcc616e877d07ce 0x246a308c6c70df5 0xdbc226889b159a) (w 0x1ff457687828cbb 0x49c04e82d1133a 0x6ec0da865d024a 0x1a1c43486a3151a)))) (q (q (q (w 0x2a9416e82bf0d02 0x7cc09280370efa 0x64c0c78127016e 0xf9c278833103ea) (w 0x10f429d853500e6 0xd60a580350262 0x24aa039c61f12dd 0xd2098c6950be2)) (q (w 0x18045a74035952a 0x186c1d184048297 0xb46290807b083e 0x242a01ac16b0069) (w 0x10f634a83318e2a 0x237232ec1b305b5 0x178a3a7c3c1078a 0x184a3bec7b90fde))) (q (q (w 0xd444947958ffa 0x1f8e2668534806b 0xd644787f90069 0x296612a82610f0d) (w 0x16a2537c33d06f1 0x2a1a546c61d03a6 0x1c540984a958d46 0x1bfc3528612954b)) (q (w 0x12742444acd8dfa 0x2bfe1b4870c95db 0x2c6e36587150262 0x2b32592c43f091d) (w 0x24fc3fa83370d8e 0x10d42284acd8f0a 0xd861b082109653 0x1bfe380865b0dfd))))) (q (q (q (q (w 0x28fa380c6cf0dd1 0x28ba59ec71d06ba 0x1c74146828106ba 0xa540c0837c945f) (w 0x2a1c1f6859a9697 0x6ec35685570b72 0x2d3e36786e2950f 0x2d5622885670db9)) (q (w 0x292a5b0c3e70a69 0x4c455e896f049e 0x8442f886e28263 0x2d9e26a853496c7) (w 0x1ee25b6c36d147d 0x1ef25b7c4fb09ea 0x2ac25b8c4fb09ea 0x1aa437d4ab1886a))) (q (q (w 0x2dd629083bc96e7 0x1ab43c94b778a36 0x2cae2dc8b2a8f27 0x8425bcc4bd0a69) (w 0x123a5bdc28d0502 0x21da5bec0e9072e 0x1b0436e4b7f899a 0x25bc127862c9703)) (q (w 0x3a41644abd957a 0x111c0074b83890e 0x17bc27688f4970b 0x18841b6870a970f) (w 0x212416f88709713 0x2e3606489f09717 0xde25c7cb3106f1 0x9f41084b91966a)))) (q (q (q (w 0xf641ca427d8512 0x2d265a485389727 0x1fba5cac03b0739 0x178c5cbc3890f52) (w 0x114c10f801d1733 0x17841c088dc9737 0x2d865b0853a973b 0xb2a5cfc1dd0405)) (q (w 0x2e8635683390382 0x29a45d1c1c3059d 0x2e963c387830e72 0x2d241f483e50b2d) (w 0x2e9e030800e9693 0x25a5d4c2990cdd 0x12125d5c0990042 0x33422b4bad8a32))) (q (q (w 0x1ab45d24baf870a 0x2ec61fe83ac974b 0x139c5d9c4e10779 0x1c3ae80f8976b) (w 0x264010806e976f 0x5c44dc4021812e 0x56c12680809773 0x1a9450e415d82ba)) (q (w 0x9c1ef806e849b 0x1be04980990442 0x24f2110c6b51385 0x89449543df89e2) (w 0x118e2748462943b 0x28ba5ddc5e90dc1 0x248a5dec6b10c32 0x285a491c495020e))))))))) (q (q (q (q (q (q (q (q (w 0x17ac2c1403d807a 0x21242e0884c942f 0x2f06209853a977f 0x6c6016857b0361) (w 0x11ea2bdc6bf16a9 0x1e8c1c44b558d42 0xfb41cf4bc38e5a 0x2f1e2fb86e8978b)) (q (w 0x24fa5e4c5bb1449 0x1bf41f6860b0d8e 0x5825e5c4770dfe 0x1b1c37e40818102) (w 0x17b40d48580979b 0x2f462ad8580979f 0x3a5e9c6a711ad 0x23625eac10d0226))) (q (q (w 0x3940414bd78d56 0x2f66129863e8107 0x27ba5edc6090df1 0x10fc23049ef8d4a) (w 0x2f7e09d816297bb 0x24c25f0c4e908fd 0x129c2294be38d7e 0x3cc23e4be58942)) (q (w 0x2fa626d845097cf 0x2fae14d86a30599 0x11925f6c55b0d1d 0x4825f7c4610056) (w 0x2fce0b58bf1818e 0x249a5fac1770241 0x5c429a49278192 0x2fe627c8bb897ef)))) (q (q (q (w 0x5825fdc6210e1d 0x241a5fec70f04a2 0x109c2a74907892e 0xafa600c72117ff) (w 0x3640a64c03835a 0x1ac430c870881b3 0x301e1808ade980b 0x23ee21f849311f5)) (q (w 0x187c604c5130e1d 0x303635b848a9817 0x1c3a607c57d08d1 0x14943874c118a2e) (w 0x24aa60ac61f1827 0x28d260bc5f70d22 0x1b2c5c44c198d26 0x306e20e85509713))) (q (q (w 0xfee24483fb0915 0x119e23283d708cd 0x122260ec6bf1259 0x17f260fc485008e) (w 0xe942434c2187b2 0x4542474c23822a 0x309e2f48580984b 0x30a62f485ef0729)) (q (w 0x3072615c0f30249 0x5d44cd4c2d89f2 0x23be35188ee985f 0x123a618c1b30591) (w 0x12e409d43a5874a 0x5b41bc4c338d9e 0x2eee3488bba986b 0x30de33d8685183d))))) (q (q (q (q (w 0x153250fca1f08fd 0x2f8a61cc7250312 0xa4c32c4c3b8c06 0x30fe02b8126987b) (w 0x16125a7c5e9169d 0x141c4ae4c418ab6 0x310e39286e492bb 0x1c3a50ac6911429)) (q (w 0x3a622c3f707f2 0x1a143704c47983e 0xf441ea84611893 0xcec1664c4b8d26) (w 0x111460f4c4d8536 0x31461368640989f 0x2e22629c3f90ca1 0x1c540984b898e2a))) (q (q (w 0x315631186508263 0x12122e8c1df0ba1 0x13342284c57875a 0x316e07482ce98b3) (w 0x251607184931289 0x122262ec4450911 0x190a62fc4450a36 0xb6a630c6e90baa)) (q (w 0x1c8449d4c6386d6 0x319e35d82da98cb 0x1b2c2f487150dc1 0x1ad44e44c698d22) (w 0x13a434984609393 0x276635d89d898d7 0x1ba2549c3331525 0x144c0394c6d897a)))) (q (q (q (w 0x318e35a8c6280e7 0xb3a637c1850a9d 0xea45c24c7191e2 0x2e1635b84870912) (w 0xa12639c2450c5d 0x10cc23e427984f2 0x31d635885a6850b 0x31de1e784a10769)) (q (w 0x24fa4c0c6b91301 0x71263cc33f0682 0x31ee2cb859b046e 0x1cf263ec55b1001) (w 0x1cfa63fc0c301ae 0x2572640c44301ba 0x4ea4aec4e3088a 0xda41104c83860e))) (q (q (w 0x1acc2228bac8443 0x32162fc8586975b 0x18b263ec5cb18f9 0x11f2128c2510806) (w 0x321e07b82cf0076 0x25a2644c3e5073d 0x1f82645c33b09f2 0x5c45b34c8d8f72)) (q (w 0x323e0b4812096cf 0x281a648c0c913cd 0x1ec43fb4a0783a6 0x324e63684508fef) (w 0x1cd2492c92508f5 0x1ac44e14c958352 0x1d845384c978c32 0x104c0bc89369933)))))) (q (q (q (q (q (w 0x13c4387417984e2 0xf641c94c9b8c02 0x327e342848e993b 0x1a142444ca18e26) (w 0x1afc27c86f89947 0x329e26a853a994b 0x49a654c6b10e19 0xff41d54cab82ce)) (q (w 0xf8411385fc995b 0x16c3a38a7087c3 0x13a44018a34995f 0x154a401c693092e) (w 0x19944bc4cb187ee 0x281a659ca8107ca 0x101c29c4a078d72 0x28a62db8a28996b))) (q (q (w 0x25ea65bc6a3059d 0xb41c94cb98d46 0x17bc21086589977 0x287e2758a1e997b) (w 0x10fc34984911469 0x32fe06a8920946b 0x325a60bc719182d 0x1a6c4a24c978e2a)) (q (w 0x2b5e2db8ad6928b 0x2c0a569c5b715a5 0xf4c6254b03852a 0x2d3e3488b4e9897) (w 0x2a42621c6951885 0x13943d04a918d36 0x168e2de85a28f43 0x2d0a2dac5b512cd)))) (q (q (q (w 0x135c5ce49678b6e 0x2f9e3578be6973b 0x2c6a529c71714a5 0x1aa45544b1b8d6a) (w 0x2af63598abc9553 0x29da355c6ab13d9 0x1a8414249ed8b82 0x29de3578c86850b)) (q (w 0x2d8a52dc67b14b5 0x1abc6384b638d2a 0x2496353892498e3 0x322a58cc6b11631) (w 0xedc2164c878d52 0x19f42d7442d885e 0x16e454a442f8b56 0x16be35285b48b57))) (q (q (w 0x2ce22dac6a71949 0xf0c4bf4a9589ae 0x26ce1e189b292ff 0x4c23a7c4d70e9d) (w 0x171446041318d66 0x65c4904b398b7e 0x12fc26583b49917 0x155c0cb8570994b)) (q (w 0x2a7e0628a9e9983 0x11fc13b8685181d 0x284c4214c0f8dca 0x33164fc882a9987) (w 0x3302663c11710cd 0x2c7c4b94cc18b6e 0xaec11782fb013a 0xa6c4bd82cf03de))))) (q (q (q (q (w 0x7ba664c1bb0d5a 0x33260dd8cc9042e 0xa6c66480150575 0x6ec2dc8cc983e2) (w 0x19ba665c1970aae 0x66c15d4ccd8f86 0x334638b896e999f 0x19625ffc71b17fd)) (q (w 0xb3a147c5f1051e 0x1f2c3f74cd38376 0x335e1ec847e99ab 0x11f265dc3d71975) (w 0x153266cc43b01da 0x1ad45904cdb8932 0xbec17e82ca9643 0x26be4d7859885fb))) (q (q (w 0x48a66ec231045e 0x1c646544cdf81e6 0x1ad43474ca98d96 0x17c423f4ce18d96) (w 0x339627583bc99c7 0xb8443b4ce789c6 0x33ae4318ce99072 0x11dc076839912e1)) (q (w 0x1f5c2814bd797ae 0x13142284ced8f0a 0x33be39e8bc3076a 0x33c607a82a3059d) (w 0x26a626b89a908a1 0x67a679c215033d 0x3cc6384cf58ed2 0x33e60b7853a99ef)))) (q (q (q (w 0x33ee292851d0779 0x33f634e86a310f1 0x21b24f2c9e5112d 0x1c4a67fc6a10d46) (w 0x104c44b4d018c4e 0x15b410e85e49a07 0x153210ec6690ae2 0x143c2474cb19962)) (q (w 0x8dc3204d058d66 0x197c5ed4d07845a 0x12446354bdb8cca 0x27ee1af89fa9a13) (w 0x2a82685c0cf0fd5 0x343631e86410432 0x3ea3ddc4a70f75 0x343e16682cb006e))) (q (q (w 0x15bc1e585db127d 0x13f437c4d118ae2 0x23bc37d4d138d8a 0x34563db839e91df) (w 0x24fa68bc38308a9 0xef268cc4fd09fe 0x2c82211c423083a 0xf0c29a4d1b8e2e)) (q (w 0x19844704d1d8a72 0x1ce43bd81c68cc3 0x21c42db887291c3 0x2bbc133893e9a3f) (w 0x1d06396874084cf 0x1ce43b74d2180b6 0x1ddc0e24d23833a 0x13fc37f41c58f06))))))) (q (q (q (q (q (q (w 0x2d142528c8c9a4b 0x19ac2cc4c8d8cde 0x34a60dd8d27859e 0x111c35d81110911) (w 0x335e1eb8cd69a57 0x2332696c1970575 0x10ba697c69d0d3e 0x42c4ec4d31839a)) (q (w 0x2766111837c8217 0x182437c83e70c79 0x34d61d485ac9a67 0x34de27b84f30f79) (w 0x184a69cc6a712b5 0x3942344d3b8462 0x3cc1664d3d8d36 0x114a69fc29b0d5e))) (q (q (w 0x13e45e94d41899a 0x35162e485a89a87 0x351e2d480490b4d 0x35263de87b1073d) (w 0xb2a612c3a91849 0x6ec0f94d4b8376 0x1a7c14d8d4a9a9b 0x353e07b89709a97)) (q (w 0xb225e0c1751781 0x1ac43854d518dee 0x35561cb842e9aa7 0x4926abc18502c1) (w 0x1cf468a4d5982ce 0xb6c1cb89bc9a2b 0x356e35c85b1137b 0x3576167866d17cd)))) (q (q (q (w 0x11ea6afc6f30cdd 0x10c5ef4d6181ea 0x358e5db847c97bf 0x1ef26b2c3e712e1) (w 0x26746b3c4c709b2 0x35ae0b883789ad3 0x35aa6b6c6610595 0x2b145f34d6f8666)) (q (w 0x10fc6844ac581e6 0x1a4c21f8bee9a13 0xc740e24d7189d2 0x35d623a82c89ae7) (w 0x87c2b74d779452 0x8ec49f4d798436 0x6ec589896a9af7 0x1cf43db4b138d4a))) (q (q (w 0x24ce39889329afb 0x28123a0c74100b1 0xde2502c39b01ee 0x131436e4d7f82ee) (w 0x41c2434d818d82 0x36160b483789b07 0xb226c3c4f11ad9 0x30c5db4d898376)) (q (w 0x2c4c6ba8d6c9b17 0x35d60dd833b0d4a 0x24fa6c6c0490759 0x1ce43bd4d8f8c0e) (w 0x176c2ec893e9b23 0x10e02183ac9b27 0x2e92653c16b194d 0x29a43c14d958176))))) (q (q (q (q (w 0x266627c89989b2f 0x2ca26ccc0eb0241 0xe142b84d9b898a 0xe6c5144d9d8332) (w 0x13fc1da4d9f837a 0x368e19b86109b43 0x11da6d2c56b03dd 0x49a6d3c3e517b6)) (q (w 0x6e44ce4b15962a 0x128436e4da98f06 0x47447b46c18d82 0x13045384dab9432) (w 0x1cf26d6c5350a72 0x1c3a6d7c0ed01e2 0xf142f34db18666 0x36d610b893e9b67))) (q (q (w 0x18f26dbc0470755 0x251a6dcc6410432 0x3cc50c4dbb86fe 0x36fe26a89ba9b7b) (w 0x1ef43a2816700b5 0x370e12e87869b83 0x3cc01980311ab9 0x3716269853a9abb)) (q (w 0x3cc5f84dc7881e 0x372e3bf87749b93 0x177436e83c30c79 0x373608b8a108787) (w 0x37326e5cdcb038d 0xcdc3c34dcd8d76 0x28244734dcf867a 0x10cc4d44a098c06)))) (q (q (q (w 0x374e0b88d1c9ba3 0x27bc6eac6630b31 0x3dc4ce4dd78c06 0x70e0e18a049bb3) (w 0x376e119823b0b31 0x1e68780070eb9 0x1d760cb85571991 0x48a664c3ed0c81)) (q (w 0x7ca6eec05101e2 0x377e1cf80330076 0x377c3d784c70f09 0x30d26f0c43308ee) (w 0xa146d7883b0dee 0x1f143d784151bbe 0x2f943c08785076a 0x18fc32183e91bc2))) (q (q (w 0x11541e486a104da 0x7ba6f1c43308a6 0x377c23e465d8cba 0x1e141da87af1b5e) (w 0x37841f28cc89bcb 0x19026f0c43308ee 0x37946f3c3ef07ce 0xf241368de117ca)) (q (w 0x3796219845308aa 0x23b26f4c1691681 0xc8c6e748ed82e6 0x346e28b8d1a9bd7) (w 0x33226f6c01f03e9 0x1cf43db8ddf1912 0x1a8450c84770072 0x5041bc4cc98866)))))) (q (q (q (q (q (w 0x35f66be8c889bdf 0x1cf26f8c26d1bdd 0x1c5c5324df381ee 0xe242508b289beb) (w 0x11426fbc7ab076a 0x19ba57ac38115ea 0xe645a34df9894a 0x4846d783b517ae)) (q (w 0x155c6cf8169098e 0xe1422983c90d42 0x247a5a3c43308aa 0x37ee27f847707da) (w 0x49a6fec17300b5 0x60c2a94dff82d2 0x37fc39089f9084e 0x10cc22984bd1132))) (q (q (w 0x11b424c89e71122 0x225a700c44b0236 0x1a845a38e011bca 0x2d1e2198455070a) (w 0x2d1a6f2cc8908ed 0x145c5ff4b4793aa 0x2d1e5a3884297ff 0x1842700c36b192d)) (q (w 0x1a846e784ff1a76 0x2d1a701c7831a77 0x33c44b84b478192 0x35746a48e058376) (w 0x337c5f283c9070a 0x2f9c1f5845308aa 0x1a8407988d90866 0x38261f58d149c0f)))) (q (q (q (w 0x222a705c2dd10f1 0x383644088671a36 0x7c40fa822d0391 0x2d1e5a38af29c1f) (w 0x484708cdaf1949 0x10cc229852d09ee 0x385602881229c27 0x383270bcdaf0e7a)) (q (w 0xec0f84e1989fe 0x2d1c0648e069c37 0x387616e883e9c0f 0xf241c28d5d1b81) (w 0x11544728cdf17ca 0x10cc5f383eb08a6 0x370635080f311b2 0x3702654c35f1951))) (q (q (w 0x2d1e7038b470192 0x2f0a703c6a11a25 0xf240788e1f81da 0x1ba435e86f89c43) (w 0x37a66f48e209c47 0x21ea631c2a718c5 0x10cc22984551bd2 0x8140e44de99432)) (q (w 0x383c679819f03e6 0x389e10d819e9c4b 0x37a65a380c91bd1 0x37a450c80f315a9) (w 0x38a670c87809bd3 0x221c20a86031a19 0x38347148c010f8a 0x220444488151c32))))) (q (q (q (q (w 0x13c40b489f102ce 0x14b40b280f3097a 0x37741e48e1f1682 0x114c5a3845517ca) (w 0x222a3e2cde90866 0x5a4631c86718c6 0x383c3ba878509fe 0x2d0407980e90f8a)) (q (w 0x6400f81f10366 0x377422983c91c3e 0x11545a38de917ca 0x1f160798ad50866) (w 0x48c1f580551489 0x2f941e487c508fa 0x10cc350845308aa 0x222a3e2cde9168e))) (q (q (w 0x14ea6f4c8671642 0x6e468a4e198782 0xfac19d8d750592 0x38a621986a108fa) (w 0x6ec6a68cf303e1 0x38ae39c8d150ede 0x38b60f88cf303e5 0x1f12717c23b0691)) (q (w 0x645e147c58192 0x3b40788dff1c63 0x11541e48b471432 0x29126ffc43308a6) (w 0x11f409183eb0032 0x38d600c81269c67 0x11542298e130a5a 0x36844284e138866)))) (q (q (q (w 0x213c00c8d1b1b5e 0x211c0b489f1024e 0x38cc079883f1c26 0x2d1c3508dff17ca) (w 0x10cc22984550792 0x2f947194da18f8a 0x114c22a83c911b2 0x3cc70e4dff8866)) (q (w 0x1a846d088411bfe 0xb223e2c7c5168e 0x3243e24b478b2a 0x36866f583788f8b) (w 0x384e0468deb94b2 0x218c42d8d1b10c9 0x2f5c6f04e1d90a6 0x17943c384c704b2))) (q (q (w 0x65c4da821f053a 0x36bc3f888571a16 0x3c435080ed0e72 0x114c22a83c91432) (w 0x115450c8e210866 0x2f5e4f3843308a6 0x2f5a6f0c23b0685 0xfb449f4bd78192)) (q (w 0xe6449f4e21923e 0x2d040a184529c6f 0x1f142198bd7019a 0x377470f8e3297af) (w 0x114c22a83c917ca 0x9646f34e1f8866 0x1e1c3f883b50bca 0xa746bc8e170e72)))))))) (q (q (q (q (q (q (q (w 0x65c2b089b5053e 0x2f946ee88571a16 0x10cc22984550792 0x1f144f386a11c3e) (w 0x37441da456197ae 0x342e27e84ff0d7e 0x215a2b0c0c90ac1 0x165c70747c58f8a)) (q (w 0x24fc3bf83ef0eea 0x85c0f881f5045a 0x1f144da866b053a 0xf2400f847503ea) (w 0x11545f28cdf0246 0x4066805508a6 0x10cc3508bd70ac2 0x1f161e08bc28ac3))) (q (q (w 0xb6a5ebc5611085 0xdf433d894b1342 0x385e34887250dca 0x247c507823b1c41) (w 0x4840198dfc9c3f 0x1d1c6d7847d0246 0x50c7094dfd8d42 0x378c41b4e218f72)) (q (w 0x388c37285d50e42 0x11541c28453097a 0x1af441886ed0866 0xfb41cc86a10df2) (w 0xf2441c86951c42 0x1154350847708a6 0xc9470f4de38866 0x2094414808d1bc6)))) (q (q (q (w 0x11541e486a108ee 0x7ba6f1c43308a6 0xb844344e338326 0xfb4692833b1c73) (w 0x11dc1e4887b1c42 0x378c42b84330d42 0x11542298bd7098e 0xdb44e14de38866)) (q (w 0x336a4e1c6b10c4e 0x346c44d4e218e36 0xc4c6464e3b90d2 0xe7c67585571c1a) (w 0x1cf43d880f5014a 0xf2435083b50f7a 0x11541c2803908a6 0x145c4b74c8d8866))) (q (q (w 0x225c675c6b10c32 0x18f471ec717112a 0x1c5c36586e10baa 0x226471fc6951136) (w 0xe641f683e5097a 0x378c22984c7191a 0x1a8423b8bd71432 0x10f445d4e418866)) (q (w 0x22fc45e8c511c87 0xf941f68e411102 0x11dc50c8bd7191a 0x378c26384bd0d42) (w 0x2182646c43308a6 0x323442b4de398a2 0xbac42b4c8d93ce 0x2f5c722c82b1c83))))) (q (q (q (q (w 0x16443374c8d991a 0xecc2528d13073e 0x38940b680589c8f 0x391c52283991c26) (w 0x1dcc3d687710e8e 0x2943d187ab0f52 0xe41e48bc30712 0x2f0a0b6c6a108ee)) (q (w 0xe41e4816d01ea 0x286443d86a108ee 0x391c71b416d8866 0x1dd43c182a50392) (w 0x2f1437f4e138efe 0x1ed4709833b1aea 0x21ec046826114b2 0x7c0fa81f1045a))) (q (q (w 0xf240b680030032 0x10cc35084770072 0x131c522416d9432 0x2ada5e2c3c90732) (w 0x9ac3648e270412 0x15641d980590cde 0x10cc5e2839f1c4a 0x2f0c07a87a9014a)) (q (w 0x1e8c3d687730072 0xe243d587470ee2 0x3e23b9c87b0792 0x3e255bc7bd0eb6) (w 0x383c3bd8bc58e76 0xe42638ab70732 0x22641368e3c956f 0x2adc0dd88911136)))) (q (q (q (w 0x7c0fa81f110f6 0x28643b980030032 0x10cc35084770792 0x67c0f7416d82da) (w 0x11544f3816c8ee7 0x2f5c646843308a6 0xbac172885282db 0x1dbc3d48388956f)) (q (w 0x20ac720816c991b 0x6dc49f416d97ae 0x38cc3c14e138732 0x389e17088749c4b) (w 0x37b2719c3010fc1 0xfb46a44ded8032 0x114c267816c9c6f 0x75c2d6416d8866))) (q (q (w 0xd3c1aa82109c7b 0x9dc2ea8b26869f 0x34c6b4435588fe 0x2c1e00a8b06964f) (w 0xe404e80d3176d 0x1a8423b8bd71ad3 0x7d2723ca190866 0x2c9a724c0150036)) (q (w 0x27419d86ff07da 0x286421984770072 0x2f1452c4e4b8d42 0x2edc01c809d1c92) (w 0x1a846b48476978b 0x5b26b4ca190866 0xfb431e4e4d8292 0xad47264e4f87ca)))))) (q (q (q (q (q (w 0x11dc01c8bb69ca3 0x29646f74e538d42 0x345272ac08d0676 0x395443d4e578376) (w 0x7404e87391ca6 0x11dc01c8e5108a2 0xad40b68a190866 0x394a728c6a117ae)) (q (w 0x209a729ca190866 0x20aa72ac2dd05d6 0x95c3c14e5997ae 0x39441758e5884af) (w 0x362e06b8d8a9ca3 0x23404e80391789 0x396e00e8d14978b 0x392c37f845107da))) (q (q (w 0x2745e2833b1aea 0x39445eb816d10aa 0x10cc35084770072 0x1b141da4bc59432) (w 0x1bfc37e83ed1c97 0x180c6898a449cbb 0xd9c1b04d138732 0x397e18f887a86c3)) (q (w 0x2484730c1971785 0x1a8423b803901ea 0x114c22a83c91432 0x27bc7074e638866) (w 0x2f1672f8bc49ccb 0x1792728ce5110ad 0x282733c7eb043e 0x20cc050ce170d22)))) (q (q (q (w 0xaec0cb8357030a 0x385e39280e9053e 0x1dfc41b87751cc9 0xa7410b822d18ca) (w 0x7d40f888330cce 0x6541c280190576 0xe44138e171ca6 0x115450c86a108ee)) (q (w 0x385e2198453097a 0x398e49081951cc5 0x385e5eb80d51c2e 0x21d2732c2e510e1) (w 0x39a67328c6505ca 0x1bf43e082fb0f05 0x1b9435e866f13be 0x39a46898e650d22))) (q (q (w 0xa7c15d81970322 0x12f439284771ca6 0x10cc22984550792 0x27bc0e449df8d42) (w 0x8b43bf8e690eea 0x7c4333829d042e 0xe1400c82bb03ea 0x11dc01c89df032a)) (q (w 0x12f422a8a190d42 0x277e731843308a6 0x7d4047c08f0e81 0x2f3619f8bcc9a27) (w 0x399614d81910b11 0x2f5c70b80d513bd 0x161a4efce51178a 0xb944374e178bee))))) (q (q (q (q (w 0x39ae7318e699062 0x39aa732c1971cc9 0x2f1472889df01aa 0xc6470f49df97ae) (w 0x1a8423b8899098a 0x10cc22984550792 0x383c2638e12978b 0x8b410b87830eee)) (q (w 0x7c40fa829d1c1f 0xe40ca80190576 0xf2450c86a108ee 0x387e219845308aa) (w 0xa7c15d81911789 0xe46c58e1f1ca6 0x1a8450c843308ee 0x2f1406a8e62978b))) (q (q (w 0x277e5eb89df1ca2 0x2f1636382fb0df9 0x277c219898f1ca1 0x18642ad8c7493bf) (w 0x346c4634e1f8b92 0x3982728c871116e 0x3322729c3c9032a 0x96426381ef1c26)) (q (w 0x35e436d85e50f06 0x26743f88bc30fd6 0x114c22a83c90e7a 0x10cc35084770072) (w 0xaec14e866b1432 0x7c470781f48bcb 0xaec14e85e50032 0x114c22a83c91ca6)))) (q (q (q (w 0x10cc35084770072 0x156433745e59432 0x1ea41cc86c90db7 0xc5c1c48a450f46) (w 0xaec0cb8a37098e 0xf242f28003053e 0x1a8423b845308aa 0x17964ef816d0866)) (q (w 0x1e0a364c6b505b5 0x95a664c26504b2 0x1d040f8425784c6 0x26743c18257045a) (w 0x21ec56a885684c7 0x23e04781f295ab 0x17926bcc09d176d 0x2aac0f745e59c8e))) (q (q (w 0x11541e48bc29557 0xc043e84e0f88a6 0x2482252c4a50603 0x383a723c0d7032a) (w 0x35472384331916 0x21ea729c0f701ea 0x1ac44fd4e619c8a 0x398e42d885f13f7)) (q (w 0x28647298bd71cc1 0x18542d54e6b8bca 0x39b639e87fd1a2a 0x39be16583050cdd) (w 0x39c615081e10aca 0x20c444082eb10b5 0x345459a8e6c9ce7 0x7bc10d87829cdb))))))) (q (q (q (q (q (q (w 0x37bc1638339066a 0x398407b80f5133a 0xebc5e14e759432 0x1d047268e2b08a2) (w 0x39d407b80f504d6 0x1a8423b8e5302da 0x2f5c2f28a190866 0x1d0417e82569c9b)) (q (w 0xebc68a8e2b0376 0x27ea73bc99d1786 0x217c43186cb0e3e 0x20ac175839910ca) (w 0x39dc228887b164e 0x3d473a8e4d1ce6 0x394c0b68bd701ee 0x286421986a108ee))) (q (q (w 0x1dca4fdc5e513be 0xebc6ef81bb065e 0x136c2288bc31cee 0x1a8423b8e5313f6) (w 0x1dbc39e87b70866 0x3dc5eb80f50e72 0x38923b9c5e51432 0x37bc1638339066a)) (q (w 0x5b43b9899d1cc2 0x286407a80f71ca6 0x259a3b9cbd70bca 0x99431b87831ce2) (w 0x345473685ab166a 0xc4c52c4637933a 0x3d407b8e6b0e72 0x1dce3b985e51432)))) (q (q (q (w 0x1b724fdc14908a1 0x39361658e258cce 0x394c0b680d30ee5 0x275c2f2c5e51432) (w 0x394e26785e48ee7 0x39ae01c801d1af1 0x38ac299816f0e81 0x39ac5e183af0782)) (q (w 0x114423b801d0072 0x10cc3508a19013a 0x1dcc0b685e517ae 0x18dc6a645339ca6) (w 0x5bc1f28c890e82 0x1edc6b485350a62 0x394c22883850e7a 0x14cc2f289df17ae))) (q (q (w 0xe43b9816d013a 0x286421986a108ee 0x1c5c38a88ba82db 0x1b2402081da8a67) (w 0x1c3c34386210c32 0xdac0b086b50e1a 0x1b341de45e5820a 0x1dce590886e8c6f)) (q (w 0x7c24efc0331c35 0x277c23e8037005e 0x1c84391888093bf 0x20e417288769ad3) (w 0x1dcc45f4e1b9112 0x1ad41ac8ad88ee7 0x394e43888831c57 0x394c735c6910dc9))))) (q (q (q (q (w 0x298c2cc4e538d96 0x20ec17288789cdb 0x386c2788e0d1ca6 0x1c9445f4e53897a) (w 0x39ce70687191ce3 0x234c444871f1179 0x10cc2298e531ce6 0x1c6438b88809ca7)) (q (w 0x39cc738888a9ce7 0x394e06a8e529ce3 0x394a739cb2110cd 0x5b45eb8433131e) (w 0x61466d4e53863e 0x11b422582e51062 0x21ec43484f909e2 0x21ec3928e689ceb))) (q (q (w 0x10cc22984bd1cea 0x5b427c831f17ae 0xc7c70d80d51ca6 0xa7c39e4e1b97ae) (w 0x1fac15d838518ee 0x394e0cb845308aa 0xe1414f83eb1ac5 0x10cc22a82bb1ca6)) (q (w 0x65c4ef80d5032e 0x2f5c21986a11c36 0x3d40544d6382da 0x391c09f8e0f0153) (w 0x10cc229829b14ee 0x394e72b82ce9c37 0xb340dd86f31999 0x11d47294ccd859e)))) (q (q (q (w 0x358c06a8e1a9ca7 0x386c0cb8cbe9c37 0x18646a24d639ac6 0x1c326a2c6b10ab6) (w 0x358a70dc6b506b2 0x16726b1c433146e 0x39c43b94e578376 0x13c427b84ff117a)) (q (w 0x1bbc30186da8ee7 0xdc6468e2c8db7 0x41f5847d005e 0x32360008a450ddf) (w 0x24da55bcab71055 0x1b2c70d4e6984da 0x39d6432885310aa 0x39de43382e11051))) (q (q (w 0x745224e799caa 0x39f6341857e9cf7 0x21a473fc2e11055 0x3a0e0608b269d03) (w 0x215a740ce8110ad 0x2f5c7404e799cf2 0x133c2284e819ac6 0x215438c8e749d0b)) (q (w 0x14cc5704e7590ca 0x3a1e2e4857e95c3 0x2334468855b0bd2 0x3a2634a8ae1118e) (w 0x395c744826d1bcd 0x3a2667683eb07de 0x2962556c0f51559 0x7d4130826d1a76)))))) (q (q (q (q (q (w 0x1fec39e801f0032 0x1a8464687b9076a 0xcec6ba8aad09fe 0x34ee1bf86a11d12) (w 0x3a2641d82eb1115 0x24344404e8b9436 0x2ab2745ce8b117e 0x11f26afc2a31abe)) (q (w 0x640f8839f058a 0x357c337873d003e 0x3a3627f84330ab2 0x1cf400f801903e1) (w 0xbac4434e8f99e2 0x3a464a08d69106e 0x7c00c81f504ca 0x1af4363873d1a32))) (q (q (w 0x6ec2ac8e8d1abe 0xed43d78e8f036a 0x10cc64687b90f0a 0x215c69d8e8b09fe) (w 0xf2425e8be50d42 0x2264219845308aa 0x3a2e0198e2c9a77 0x3a2c23e4e8d8372)) (q (w 0x1dac39880f70372 0x6be2fb81ae9d17 0x190a749cd6310ad 0x6ec1cf4e9584da) (w 0x3a3474787ad1d2f 0x37dc1c487710f46 0x7435087ad8762 0x19ac5ac870e9bef)))) (q (q (q (w 0x6ec72b859b0c02 0x27407b8bc29d33 0x1a841d88df708fa 0x746b1816d0866) (w 0x33c474b847c9bef 0x3a2c3d9800501ea 0x37dc28187d70fb2 0x358c0b684330d42)) (q (w 0x2745e14df7803a 0xebc1f586ef08fa 0x1a8400e8df71d37 0x358c7408d3b0866) (w 0x33b26fbcbd702da 0x3a7625083eb09b2 0x140c3eb80d31d15 0x3a7423e809d0942))) (q (q (w 0x34ec21986a108a2 0x3144570889a9d3b 0x12f474e83e707de 0x3a042198df708a2) (w 0x3a4c5eb816d1ac6 0xcec5568e2895c3 0x9847014df78d42 0x267439c8def04aa)) (q (w 0x1fd46fb80f71be2 0x2ab4219801d1d16 0x27ec6ba86a10676 0x140a6f8cd3b0866) (w 0x3a2c3eb8e038f5a 0x140c1d883889c53 0x3a2c39e87d70f56 0x3a4e23e809d01ee))))) (q (q (q (q (w 0x3a046f88ae11131 0x2b865eb816d1ac6 0x38a25ebc6250779 0x3a244324df18866) (w 0x740608df09c53 0x1ac45eb8cd09be3 0x10cc6f88e9297af 0x742198e9b003a)) (q (w 0x3a1e2ad8e869be3 0x217c47e88610d22 0x85458548fd90ba 0xa843b68b3104ae) (w 0x29dc4ef8e8d1bbe 0x10cc74587af1cb6 0x1ed41cf4b0b803a 0x146af85591d13))) (q (q (w 0x11d427f84331616 0xa843b68cc89abf 0x1ebc53b8e8d1bbe 0x10cc7458e5b1d27) (w 0x13fc0608e9b803a 0x1a8469d8df11abe 0x21ec4868e629abf 0x12f471486cb1ce2)) (q (w 0x34ec5708df108a2 0x1a842b0816d1ac6 0x10cc0ef86d91d02 0x28141f58b269cc7) (w 0x398c0dd8e9919e2 0x39c47148df108a2 0x2b8427886a10866 0x358c36c8e811a76)))) (q (q (q (w 0x37c60ef856102da 0x11f407b809d164d 0x15846b18d3b0d42 0x11440b68df109fe) (w 0x10cc0ef86d91d02 0x1f3c3638ade964f 0x9943d787b50f0e 0x4724839f1662)) (q (w 0x3a2c7498d149c53 0xb0c4774e299c52 0x1fec35e86130cde 0x1ebc3da8e910f9e) (w 0x39241cf81f11662 0x1fee00080150036 0x1db459882150f05 0x277c7468ddf0542))) (q (q (w 0x3a2c68a87af14ee 0x13fc3508e290ff6 0x10cc22884bd1be2 0x34ec5708b2708ea) (w 0x5b46b186d91d02 0x34ec06081df0ac2 0x1b6474085611ac6 0x358c42b81df02da)) (q (w 0xa84664421583be 0x1fee31e86430db6 0x1d040f28b0f04ad 0x85c13141e5933a) (w 0x38b4162866f0d8e 0x1cb43b48cf303ca 0x1d40a08d12961f 0x1bcc16581b503c6)))))))))) (q (q (q (q (w 0x63c15f40758cde 0x1a5414c82c503de 0x7d410d8588964f 0x2c9c33780750d8e) (w 0xed41e083cd161e 0x7404e873d016e 0xf041e587fa80eb 0x1f0c03a88fd076a)) (q (w 0x1cf44ce87390ea2 0x11f404e80f71d16 0x8541bf801d1abe 0x3a0469d86a10866) (w 0x1b6457085611ac6 0x5b46f884ff09fa 0x1bdc72b407583be 0xafc14c8e530596))) (q (q (w 0x1a540f281ef031e 0x38b46f884ff016e 0x33c4502872d0ed2 0x7403a81bb0d42) (w 0x15840b68d631a76 0x215c0ef86d91d02 0x11420f2c1df1ac6 0x6ec50281e51d06)) (q (w 0x34ec6f884ff00ea 0x358c0b686a10866 0x77c36c8e810ac2 0x7961508e6e80eb) (w 0x1f4412b8b270cdd 0x1b64716874103ca 0x1cb43b4899d0e7a 0xb14180866e842b)))) (q (w 0x11f439e86d9042a 0x13dc39e8e5b0f86 0x5b403a84f309f2 0x358c740801d016e) (w 0x1a8421981df0ac2 0x42b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,2393537277658033766501095275806724),(16,62871669684270893737582734),(26,8412530502476195242009),(30,9076843046387410083975),(33,126457663250575),(55,66800826099900788803485832),(57,77380661434359820882550991),(58,76468395463805372021252137),(64,549707644132965457773498335366),(65,117110136283270),(70,69825297129531),(71,1159747648657206751264525863732923117592428548),(80,42540427881791579993033265004594593942),(83,414377896640176147),(84,26297162090371741957390355),(90,968371786755506323),(108,45860232044252777385167950592184778756),(127,10268893316),(129,84122774159492),(133,8191327264458348617881),(152,9408979020803647135925),(163,968378385771675814),(165,77380144848943668064821359),(174,67102983767830900373586054),(182,6198574434810541547561),(188,626473226744648405331644784657),(215,76473302878739515617616004),(216,1049447026616762533),(225,4353900032387388465159),(226,17531416839961858464342022),(230,1040433780048076967),(242,4353872999242873102374),(261,175375997321260),(266,2821290649329807585449599792748469344652115974),(270,901257829432703996034072281156),(272,9445881522748464226476),(282,531454995955310607),(294,572025879736934494),(296,131957436235919),(305,17281140446292341691412265411371122692),(307,2271852729299684337512623165022254),(315,9445872497403442266260),(316,106115355779241),(318,132503634845865),(322,47834460635158),(327,77380587593332631719485585),(338,14646976032994075500562),(343,75566940623001156706558099),(356,34088551759894),(360,1085494518219399313),(364,105014636109975),(382,64875145912358),(385,73751559361460586662789141),(390,9076897086833086128283),(408,1148557009576927452),(419,1432213955031851062),(421,36876591384756232254799909),(422,35665341045682192544612361),(423,106115691372716),(424,12953575596),(426,633901772789587951379249143876),(430,140200686117036),(432,12819292332),(436,140200551833772),(464,6612337908430164117279736797970438),(466,74357129229057803783684231),(474,224306412503116),(481,4612235519711716900941),(495,122604070322238),(496,131957302001805),(505,9445872513900345000045),(509,9076770979996205965462),(517,1157565308946219072),(529,123709689569425),(534,131956429430928),(535,1071984270166769830),(542,1148557009375428789),(550,1157494381789184064),(561,9335065929974743072916),(563,9002984002601856114836),(565,77380587570808037050065044),(572,51682885550102),(575,140754468831452),(579,999917878962077846),(582,126456656355462),(594,1837537925522219101),(665,1157565308946219104),(667,1004356049392238624),(684,222108194734179),(688,6198574430962116272153),(689,36876591420795475506642981),(701,38388006931716396070641746),(705,1062977070777794724),(708,21103522817663573781386730943262277636),(721,4685981958111746252841),(725,495452590638030889),(727,572019281996062790),(730,572025879535558743),(744,128108541542441),(754,633902378027445676620108791961),(776,572022031244574779),(795,139105066926284),(807,77380144857964065217847501),(814,4989943235028163332652132758528036),(816,69825297104947),(853,4058752127208035762198),(864,68726725271643),(868,9408695262138332397718),(874,74357940935341591244529842),(877,8194407952312734480611273505128498),(883,9408812373322977894598),(885,35667149065308140458000406),(887,1315885540795222867401556191796951071764848647),(895,69826371108926),(896,1139544861982818491),(903,1153061708313116862),(904,113260906021007),(918,213856219611140),(919,53332018872340),(920,216055242866692),(921,972895727079120967),(922,9335097462319832473764),(923,213858904293420),(924,222652312633348),(925,3318039),(926,224851335888900),(927,7748447747163028619411),(928,885524789128048197636),(930,3252489),(931,3350793),(932,1004420927289540672),(933,1004372544080232510),(934,3350797),(935,68725181653069),(937,3318031),(938,3350805),(939,200664764760108),(941,3252503),(942,31435871794153345201283110),(943,84116934918184),(944,3350807),(946,3318043),(947,3350811),(949,3219749),(950,3252517),(952,3350821),(953,67704421118839312410476598),(955,3252519),(956,3285287),(958,33853944789827131569438764),(959,216057927548972),(960,213861052039244),(961,217707194990636),(962,216060075294796),(963,222105241501740),(964,224854020571180),(967,307042983687456031321362907180),(968,31434395847454167855718408),(969,3837386691973973729321),(970,15053047628335000698926),(975,3350847),(976,9445872508950864920789),(978,3219781),(979,3252549),(980,3318085),(982,88307583796793063922856492660020708091660535710687236),(984,3252551),(985,3285319),(986,3318087),(988,222657145061452),(989,14757823148216879308818),(990,217709342736460),(991,15052948535398095282194),(992,218259904036963),(993,224307217989731),(994,3689713644246086500356),(996,9076798002144061317270),(997,3318097),(999,216060880781411),(1000,15053110685878018850874),(1001,14499708363666732302394),(1005,3318111),(1006,72544293892951421138411689),(1008,14905536733288342437946),(1009,563003286044188704),(1010,1148557009375387838),(1011,54429382639636),(1013,3984965149811403989012),(1014,22542136057861),(1017,3984965149812410720297),(1019,3006791),(1020,15301681193),(1023,8560329705973257527462),(1024,8560329705973257527465),(1025,9445872500154368729236),(1026,46734747664437),(1027,117108257235078),(1028,2109620692289712716710386317246500),(1029,77380661380311127124476073),(1036,105564391800887),(1130,382835107532316694),(1131,572025880072405054),(1132,531476438915391510),(1133,67626139820100),(1134,563009333223923780),(1135,69825297276990),(1136,30829305680793252013326340),(1137,1071984270166614182),(1138,391843406298685460),(1139,572024230469492798),(1140,8855473082259450224692),(1141,1153061708313116883),(1142,508942496181723153),(1143,4686004479955556556822),(1144,51682885394454),(1145,531458844581601302),(1146,9445881522748330311893),(1147,50583374045204),(1148,9408839395470833500310),(1149,140202162692249),(1151,1134995625105686592),(1152,9371635122109512581172),(1153,4353927054535982620742),(1154,1148557009576755393),(1155,8302025742199402438809),(1156,192970331111500),(1157,1153061709319930076),(1158,1148557007965921461),(1159,1148557009576796380),(1160,140200551858348),(1161,119307280056404),(1162,508967237945262128),(1163,123709622001750),(1164,119307280056406),(1165,633901471665230462959920070780),(1166,84116934934568),(1167,572025880072536158),(1168,30240126828564),(1169,1108009217821393049),(1170,572017632124526614),(1171,53332018757657),(1172,99510097608728),(1173,1153061709319930092),(1174,572024229194113079),(1175,1026943867390058592),(1176,69827176546366),(1177,3172948079714691497988),(1178,105007722922016),(1179,5132068673492159736476835082797088),(1180,117108257234996),(1181,1153060609002873052),(1182,69827176415294),(1183,3320765255823988736044),(1184,1153060609606779061),(1185,633901773896676258801437016076),(1186,990910129817165977),(1187,47834460618772),(1188,1148541612990840974),(1189,9445872510600199151790),(1190,1153060609002799309),(1191,571992890495336480),(1192,9408852906269715611798),(1193,9297843613625530097688),(1194,6641553030194527731764),(1195,140754468700269),(1196,1013428677844189334),(1197,572022030372397118),(1198,1139534415481462938),(1199,77380587521269540660576461),(1200,46733808001044),(1201,9445881507353825247385),(1202,572019281996005438),(1203,59380540940324),(1204,4686004471161141313558),(1205,571992890495352870),(1206,33854018585810625662386222),(1207,9445881522749001547998),(1208,3320765255821304053764),(1209,2140029502323630850052),(1210,623995533130310267332200071364),(1211,35667481111223211684913193),(1212,572010484829143110),(1213,531458844581601318),(1214,571992890495377446),(1215,468429892288651341),(1216,75566866777478066511241399),(1217,604186074354943536038968729682),(1218,3837377660034230853670),(1219,69827377856604),(1220,54431530385428),(1221,76473634987712128990462130),(1222,50583239802933),(1223,53332018872373),(1224,423386199433461815),(1225,633898146676441616215547707565),(1226,9445818464106941382829),(1227,140204578291884),(1228,4685909891719534927897),(1229,508960090515308561),(1230,218254266122244),(1231,414377898519330836),(1232,1153027619224346784),(1233,131956697178221),(1234,184665178586136593),(1235,201764276387884),(1236,563017029335531597),(1237,81919790981188),(1238,125350030385157),(1239,35667370430758767011749926),(1240,563009333223923732),(1241,563007134804615245),(1242,382835108740366361),(1243,79172421296209),(1244,53332622876704),(1245,53332622934041),(1246,609126650398519927660924878935),(1247,108308070047826),(1248,247720521641435143),(1249,1153061709319823535),(1250,8560320698775009263749),(1251,563017031214735452),(1252,1148555359906676919),(1253,238708374114467845),(1254,9076770979996205498463),(1255,238708374114582547),(1256,9371909852130196578344),(1257,9445881516150925017260),(1258,53332153114644),(1259,53332153114677),(1260,9445800424966601416864),(1261,4649007398023202455628),(1262,968391031027835033),(1263,35667148993257142550298631),(1264,1067415241476603952),(1265,9002984003701568995476),(1266,16107995241),(1267,68725315903508),(1268,68725315903541),(1269,9445818464106941358256),(1270,563012082607079492),(1271,572024230469492830),(1272,68725181661204),(1273,74357239914028594649227462),(1274,972895730301067411),(1275,9408965501208202059959),(1276,79167588868105),(1277,46734747664405),(1278,4353927054535982620710),(1279,2761029),(1280,1144046262788087982),(1281,38387490413869084560539692),(1282,35667149065317486306836487),(1283,8781695141208258961583),(1284,38387748713329811161399358),(1285,9445746394417134698656),(1286,77380144799408473029337248),(1287,69827377741886),(1288,9076811516241478590614),(1289,15435898921),(1290,1153060609606951141),(1291,8892375604549394137252),(1292,51682885672982),(1293,1148557008301686965),(1294,9445881522748866797733),(1295,9445872500154570481824),(1296,130303671771268),(1297,131956697014313),(1298,4685981960860727042096),(1299,1080943079768596521),(1300,56631627399206),(1301,1139544861982818427),(1302,42041784819373260522446995476057931856),(1303,9408947495607329104049),(1304,8855473062466562695209),(1305,131951059410985),(1306,1139534415213011092),(1307,68725181661237),(1308,9076870068535266418886),(1309,8855301925678172479529),(1310,138550679445558),(1311,77380661402831873436532908),(1312,138553900974145),(1313,2064449),(1314,3689754181594427990020),(1315,16106987561),(1316,9261364533069014925476),(1317,9445881518899099713708),(1318,131956831232101),(1319,77380144799411771899838671),(1320,1153061709319733461),(1321,140204712927445),(1322,4169432557562009690129),(1323,9003002017000365129797),(1324,1819489987478298665),(1325,75868618468384028733915198),(1326,3136320334185749331972),(1327,508960090381459488),(1328,4686022498754260246607),(1329,31131979875570177766735876),(1330,9445881522749001416894),(1331,106115355779217),(1332,1787959290313760772),(1333,9445872513900345139405),(1334,14905424107008606674981),(1335,571992890025566240),(1336,1837530776884428881),(1337,35667149065325183895003177),(1338,4685896383670841393178),(1339,391858251249369095),(1340,4169459613798752714829),(1341,9261373529272213880982),(1342,572024230804594735),(1343,572022030170726447),(1344,4686022498754461556768),(1345,4648867771589467684908),(1346,567488741649006636),(1347,463926292258414633),(1348,3173083187703512612868),(1349,4648863265240792809516),(1350,74357830281905344559374511),(1351,8117436675129537855504),(1352,8117540287063797440645),(1353,74357461126318346468384831),(1354,563007134804648013),(1355,7121280982050014674960),(1356,50583239802905),(1357,3173083196499941277700),(1358,1153027619291398207),(1359,222652782518278),(1360,37480722248671019093557292),(1361,490942942623146004),(1362,1148557009375109293),(1363,15089621313624238792708),(1364,69822679752751),(1365,980479945325401194999694303268),(1366,531472588946726931),(1367,531458844581371923),(1368,53332421550148),(1369,69825498669088),(1370,572010485097603104),(1371,106106496385048),(1372,1004420926618452022),(1373,1153061709319692478),(1374,633902378470248625024578281678),(1375,4353679326865501896711),(1376,106115690905654),(1377,633901773896676373164203942060),(1378,4353823453050103586841),(1379,1153060609204125883),(1380,7674777876553801015436),(1381,508960089911697440),(1382,2576143346645639595222488381243436),(1383,140204712845505),(1384,108313439215748),(1385,56631627014151),(1386,4295409716),(1387,60480052568102),(1388,9408979023552426025150),(1389,1067415241476603984),(1390,1153061705292841120),(1391,4501537032622733484087),(1392,3407751853978984496719812339703849),(1393,8744265654877200973903),(1394,972895730905170070),(1395,9408965508355497582782),(1396,1148557009576886465),(1397,14967038078),(1398,609134207365628273693404889238),(1399,4132476041012858945552),(1400,73751559361460586662789268),(1401,12147228726),(1402,3837377684775725842509),(1403,37480832969667857997201452),(1404,9445881516150925017278),(1405,108312969494662),(1406,1153027619291496608),(1407,77380661420849020725026988),(1408,12282404928),(1409,140203907358865),(1410,999917878962077719),(1411,468396903785209861),(1412,167679415926828),(1413,48548009361724964306609153347083153676936376358763024295078830098),(1414,3984965149810598518789),(1416,9003002018100078477460),(1417,38387232159441056772317225),(1418,122405252013124181435760646),(1419,3099395315889243996164),(1420,631425591586592153365460287678),(1421,9408979020803646873781),(1422,9408979023553701462238),(1423,4353900032388126400519),(1424,1153061709319749815),(1425,116561118470228),(1426,9076798001594171441302),(1428,50583642480708),(1429,463926291654434857),(1430,9408979020803647135934),(1431,118209782145156),(1433,4353679326866038972454),(1434,4353900032388327940143),(1435,141304224292976),(1436,126459138875433),(1437,972895723387936791),(1438,9408947495606255362220),(1439,9408974517205159870566),(1440,382828510462550021),(1441,486445941273698340),(1442,30528771529027799841030148),(1443,4095641094161963606038),(1444,35667149065323536439697440),(1445,1153054008711561361),(1446,77379185420048368298098742),(1447,1153060609002873019),(1448,1459212464192790532),(1449,9371815281487770419216),(1450,51682885648406),(1451,1135029716073300092),(1452,860252403705200678),(1453,11732696752056584101934),(1454,77380661380308928101482672),(1455,486445941273698372),(1456,53332488609824),(1457,77380587633869974691815598),(1458,9482446177196128600118),(1459,68725987065921),(1460,27203708975691972105781252),(1461,6450120727607801106683782844825646),(1462,77380661402831873436410028),(1463,1824027674583752780),(1464,1783495277937418316),(1465,572024230267830327),(1466,122610177990860),(1467,14967038156),(1468,121502545199136),(1469,132504104681649),(1470,9076798001593969074199),(1471,9297978721614351212598),(1472,68726725247067),(1473,67103352950434537419497510),(1474,8523395679932774531204),(1475,9445881522748665798861),(1476,1148557009711145135),(1477,1026920227554115624),(1478,68725181661209),(1479,2398355982998862823446),(1480,292185285143143903719556767776),(1481,130307430326404),(1482,1468220762757849127),(1483,1643868844672458756),(1484,33853944789819434383802372),(1485,277331515718272872864790708293),(1486,68726255427661),(1487,4706088535477877643381044008779910),(1488,463906499438460975),(1489,4353895502396998729735),(1490,2089231806845254059076751080964100),(1491,761188611106349190),(1492,806211411428261970),(1493,7674638256168252850309),(1494,1148538315999994054),(1495,454914145603756037),(1496,131407076188294),(1497,1013431426489106636),(1498,123709890928846),(1499,1992356458997280194564),(1500,53332622876737),(1501,9445872513900143747292),(1502,1148550411634352305),(1503,1080989266169634856),(1504,508960090381033489),(1505,3689691126247949647876),(1506,69826907979835),(1507,9335178535359664062637),(1508,572019282331623472),(1509,21103888037221632335520640290787934252),(1510,572022030170808375),(1511,73753367372096930460377261),(1512,9003074085041173471396),(1513,572025878461734974),(1514,12282159236),(1515,77078356093389130801299660),(1516,797199263834407016),(1517,572019281391935567),(1518,9003002018649968648388),(1519,549711271242537766875483488391),(1520,1153060608667295957),(1521,69827377872958),(1522,52232909922324),(1523,391858252256043033),(1524,68725181661252),(1525,34088551882774),(1526,75566940623003906559590578),(1527,9003002018649834406021),(1528,29139205824534),(1529,53329870921750),(1530,436884899660742676),(1531,53332622934081),(1532,572010484829167681),(1533,9445881516150320775343),(1534,77380661294717441678770326),(1535,9408924968811890999441),(1536,76473450434700800018350225),(1537,9003042531802677936261),(1538,9445881521099398504670),(1539,531478637602889783),(1540,9445881514501254799550),(1541,9445881516150522241214),(1542,8523368657784919343254),(1543,633901773675247879289155526804),(1544,1153061708313141438),(1545,1153061708312993982),(1546,1153061708514320574),(1547,1148557008569901229),(1548,9335065929974743187604),(1549,77379554490087314904318097),(1550,572025878461554743),(1551,9076798002144061571207),(1552,1080994217999245484),(1553,999917878962151559),(1554,9076838537839242788999),(1555,76473561187228334476247204),(1556,1139543212782297220),(1557,391843406298685448),(1558,4686035998007800373303),(1559,508960090515251217),(1560,91813382119446),(1561,139105066508434),(1562,35738289045521),(1563,1130525566757953671),(1564,76472860125378542650794137),(1565,572025879736934462),(1566,77380144848956864553558185),(1567,184665178586120209),(1568,9003056070092773687460),(1569,9335178524913699397813),(1570,1153061706366836926),(1571,74357129233564152391417988),(1572,9445872510601273245907),(1573,9445872495206566863053),(1574,4686004455216075153430),(1575,9076798003793396162695),(1576,4169459613797343305769),(1577,77380144848956864620781744),(1578,77380144848956864486310063),(1579,609136020754362200886062203014),(1580,563003285440184388),(1581,680108418610380838),(1582,9076798003793396162710),(1583,1108005919353659542),(1584,626473226745130295440045637680),(1585,58035117810536893215408182),(1586,1139543212245655772),(1587,7932955736241568268438),(1588,1148557009375502556),(1589,9335065929974743187652),(1590,1139548161054703709),(1591,9445746397716005126337),(1592,423386197419933718),(1593,1144046262788145329),(1594,9408911461862038323398),(1595,1837528577726980174),(1596,38386715538020300621275180),(1597,5963320608758734235036160794886150),(1598,1040457421293019305),(1599,1842018980395655174),(1600,959366236768223379),(1601,119859586490514),(1602,73752924623204367514050724),(1603,4685909891719199383574),(1604,1468229559052197894),(1605,454893802491289620),(1606,1315885540795222874830707695464215449885286407),(1607,35735805804564),(1608,68725315903513),(1609,76473782561670207231377476),(1610,9335097462319832539309),(1611,1148557009375518910),(1612,1256566424953634897),(1613,1153061705090981983),(1614,130306356584580),(1615,9261373532570748764310),(1616,631423777755100336306609701014),(1617,9261373532570816012438),(1618,1837521980522930254),(1619,68725986951193),(1620,1148557008704356545),(1621,13745237663752),(1622,131406002446470),(1623,2292152472784079615701248995540996),(1624,9445746396616225054880),(1625,38387748641262869798314016),(1626,114905475432480),(1627,30239925518358),(1628,34088551882790),(1629,121510263562405),(1630,77380587593332632860598448),(1631,46732935602212),(1632,463926291520200745),(1633,15436415081),(1634,83572547723273),(1635,968379483134885942),(1637,463926290647785513),(1638,67793203943234449202328811394956599318),(1639,454892702778163205),(1640,9408979023553500029150),(1641,4353895502396998885398),(1642,2990417),(1643,140754468577477),(1644,531472589483352083),(1645,633893310382813301946463813784),(1646,35667149065299893718212646),(1647,391843405828882440),(1648,77078356151936474907336882),(1649,1153060609002799277),(1650,1139534415615705294),(1651,139103322218702),(1652,1135006620221620248),(1653,9445881522748665946337),(1654,4649011904371877331020),(1655,2535548814157015163209898149330948),(1656,531472588476825619),(1657,10773348927599706152964),(1658,14315123789751604518916),(1659,423386197419933721),(1660,53332488618001),(1661,17114587340),(1662,17047142519),(1663,14362787959),(1664,77078245480481981489201327),(1665,131947905556497),(1666,9408852905719624155286),(1667,508963937866604583),(1668,1139534415213011140),(1669,15053115190025522962517),(1670,2515298598550983041090666382344268),(1671,688330328327469298499432153106),(1672,2292169807269803029477903456124964),(1674,3763487110841554223108),(1675,382851053470777349),(1676,38386900045993434027507756),(1677,140204712927415),(1678,53332622811168),(1679,1035953270835454006),(1680,1475820599486753849348),(1681,30224768984008543076139012),(1682,572017631654699070),(1683,35667370430758766541848598),(1684,35667370430758766541873174),(1685,999917878961954963),(1686,454892702778335252),(1687,17047535735),(1688,71939646596761015184359593),(1689,38387896309805347112812623),(1690,74357498236005668642668679),(1691,1783478785128718412),(1692,572010485097619518),(1693,1382787776390835039044319005392266734141112340),(1694,8117526774614708363397),(1695,391847256133115929),(1696,563003285440184340),(1697,572025878663061566),(1698,1148550411634647206),(1699,9076870068535266394247),(1700,3763541157889266212870),(1701,463904850171043881),(1702,3837386668332997222408),(1703,222855504085979446974875844612),(1704,4685972946511357853718),(1705,9445881521099197178046),(1706,1071984270166507591),(1707,8302034738402198470798),(1708,13745371881480),(1709,4827785482278566801817606686490711),(1710,4353823444801282973703),(1712,4353854987594686193683),(1713,6198574430962116370473),(1714,28715308994614063085436932),(1715,217709544120398),(1716,1157564208629153856),(1717,53330676531248),(1718,4686004471159463534630),(1719,105009870544944),(1720,9335065929974877429893),(1721,160949736523970923892253712390),(1722,38387232159450402621153321),(1723,31133566525269388095316006),(1724,1992356458997481521156),(1725,33551012259561783922475052),(1726,3763500621640436334596),(1727,436884902143983641),(1728,68726725238869),(1729,999917878962077849),(1730,35738289045529),(1731,8227819878902483312678),(1732,463904850170945558),(1733,25691666153874806527926278),(1734,126457663250599),(1735,279808000370424894123485380652),(1736,162179173105668),(1737,34156176249234388490338350),(1738,17114986961677228093904426061900455940),(1739,17531453733450004876681220),(1740,247715573369307155),(1741,68725584339012),(1742,3837377684775725506565),(1743,463926292795170823),(1744,1819524072808513568),(1745,572022031244599355),(1746,32947065962167475334619174),(1747,38387748713324312529608783),(1748,143617668984422448746939432964),(1749,3468402264857574121497),(1750,15053106176229332729888),(1751,1842020078028251140),(1752,1153061708313116735),(1753,13429788191944442781740),(1754,3320765255823988760622),(1755,117661570228375),(1756,508967238012370989),(1757,108307734503444),(1758,423386199433338905),(1759,68725987065881),(1760,30528587061574419704127508),(1761,14905478154053231190060),(1762,53331683287072),(1763,62128917159968),(1764,391843407708028953),(1765,30829748429675369062522886),(1766,1013431976379195575),(1767,1819524072808636460),(1768,563017029469773901),(1769,53332622811201),(1770,4538430527368699109414),(1771,38387748713329811161595942),(1772,14647106637931078631428),(1773,4353900032388126728239),(1774,391835709247488007),(1775,98531291680769657035685929),(1776,11732629165626513375286),(1777,594265624577617304826616905769),(1778,807172572689305748030863581190),(1779,508963938873499696),(1780,77380587507742243063070774),(1781,14905541204448014311456),(1782,468412297619251205),(1783,35738289045525),(1785,15089828495700107870212),(1786,9408979023552627589310),(1787,21103604038919223993110154757191942148),(1788,4353873005292334759986),(1789,4686036009552672604239),(1790,1012661249297576467108089462788),(1791,35667001419306201067470868),(1792,1148557009375518903),(1793,17576657325142886343519248708821324027247637131010670095310852),(1794,19608202248872189333364267682101248004),(1795,69826371084375),(1796,3763563672035219521540),(1797,1144020420371922998),(1798,9334917261701163778102),(1799,30226281806164425760096260),(1800,240188478356786131135161884676),(1801,2089311044680134223620899460161575),(1802,184661330094096391),(1803,76473561133181838197891236),(1804,436899746557763616),(1805,9445881521098123124919),(1806,6641395388264651079732),(1807,1148550411634647238),(1808,5172611204040380210000248568021144),(1809,626471413061252976014451916894),(1810,68726725247027),(1811,1080963426639806518),(1813,1148557008100139191),(1814,722988418703555085364703068164),(1815,11732696745459514335290),(1816,3689691126247949672454),(1817,1819523527012737114),(1818,310765968152494085),(1819,4095636601008636354566),(1820,12147957814),(1821,139103321440310),(1822,74357498236005667501957255),(1823,5132006769239149406055679816155216),(1824,12953264180),(1825,77078356061861181878304864),(1826,12952436760),(1827,382836208453361669),(1828,468400752277233669),(1829,1837538475210555468),(1830,37783285780997898615840806),(1831,508966138500735047),(1832,9335079391288017813558),(1834,106115019227160),(1835,35667370430758767548620841),(1836,756688307261988949),(1838,123315119605163336223219774),(1839,1572917),(1840,4295393304),(1842,2576009637333004807194080471728132),(1843,7383104138712711135507270292807700),(1844,42041906573247772561218232999414669344),(1845,1153060609606852828),(1846,19608344260406572436115033634510094340),(1849,77380661434346623453364278),(1850,76472749255711228795732020),(1851,864790638552858648),(1852,35187996393496),(1853,3689754181594427990037),(1854,9261364533069216522436),(1855,12282404888),(1856,6198574430962116378665),(1858,53332018872388),(1859,9003096605238333579460),(1860,1824013929413140486),(1861,534943489022271305158343104555215197716484),(1863,8295797713178085907367099583741958),(1866,4169450606598088564777),(1867,98530332310453589293457414),(1869,723422461428327074647773266336300065193548574802017689618)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dc23e8e9b1615 0x358c3508433042a 0x5b403a84f71d02 0x32a442f421583be) (w 0x19ba12bc85510ca 0x1f3c3cf82c596b6 0x6d41cf87af0f6e 0x27c6788aad08fa)) (q (w 0x95c10a800501ea 0x13c46b186a10866 0x1d427c84f71d02 0xb2a10ac1df02da) (w 0x166c30a866b0476 0x1d02180c1bb1cae 0x13dc1da83c119f2 0x113c0b6807509e6))) (q (q (w 0x1cb43b48e2d1d1e 0x15843508cf1140a 0x3a0400e81bb1ac6 0x10cc742821503be) (w 0x1d4219872f00ea 0x5c470c83b4842b 0x377a3a8c01d0e7a 0xb241e0853b06ea)) (q (w 0x3dc0dc8c8d08fa 0x10cc74587af0ea2 0x13dc7408d630d42 0x8540ef816d09e6) (w 0xdd600e844f00ea 0x1f4e3e787d30cdd 0xcd43e987af073d 0x3d404f8aad08fa)))) (q (q (q (w 0x1a842198375000a 0x13e427b86d91d02 0x77c0b6807509e6 0xb0c3374375842a) (w 0x29643f083790587 0xdd474247d3980e 0x3a3a1bac0750866 0x1ee464685590fa6)) (q (w 0x115429684cb194a 0x1a84219837508a6 0x13dc36c8e811ac6 0x77c0b684f309f2) (w 0x14ea1bac075042a 0x133c0b884510f8a 0x3a3c1da452d960e 0x14b422984550996))) (q (q (w 0xdd40dd8cf1140a 0x1d427b84f3042a 0x5b435084331d02 0xb14556407583be) (w 0x3a3c39e81b5013e 0x323410ac79f003a 0x13dc1da8d370f82 0x14ea162c4f309f2)) (q (w 0x113c1bac3c10282 0x5b43508433058a 0x77c74081df1ac6 0x3a02162c4331d0a) (w 0xbc716452d83be 0x33cc6ef847d006e 0xe7c23e455993be 0x32343d6847c8f83))))) (q (q (q (q (w 0x5b4350843301ee 0x1eb65e181df1ac6 0x3043d686ef1785 0x5b46b186a10866) (w 0x1bbe00e852d03be 0x1f3c3d985590429 0x1f5c3ec87df0ed6 0x226210ac01d0a06)) (q (w 0xec41e58215130e 0x1a8421986ef075e 0x1d40ef8d6302da 0x2fa4227852d058a) (w 0x85603a88990866 0x2912162c6c315bd 0x5b427984f706ea 0x316400e84cd03be))) (q (q (w 0xbac44443758866 0x358c1ba88631072 0xdd603a81df0ac2 0x140e0be81851061) (w 0x39dc0ef85611ca9 0x9422acc1df0ac2 0x1c7c38781610bca 0x2554432810506d6)) (q (w 0x216c412885310aa 0x13c46b185610ab2 0x8542c581df02da 0x374473d410586ea) (w 0x41427e84ff0d7e 0x5b421984db08a2 0x181c1a4410583be 0x19ac180831b0596)))) (q (q (q (w 0x6ec72b859b07de 0xc041f58e028603 0x1fd43eb879706ea 0x5b439e8d0b1d16) (w 0x358c58384db08a2 0x6ec6788a0503be 0x10cc3508105042a 0x279c03ac0751132)) (q (w 0x3a043978d3a820b 0x358c0b68433020a 0x1d603a81df0ac2 0xfac6764105864e) (w 0xc0619c8786842b 0xf040608c8d0ea1 0x133c29d845308a2 0x358c350843302e2))) (q (q (w 0x2b840b684f309ee 0x1d603a81df020a 0x4160ef8d6315a9 0x98c5554375864e) (w 0xc6c1978263933a 0x1ef22acc6a113be 0x5b454a856b0d82 0x3040698559133a)) (q (w 0x158426d845113e2 0xdd403a843303be 0x23c1178e4c8bcb 0xf9c1f88141028a) (w 0x26743c181b50bca 0x1594162819302da 0x34c2ac856b0d42 0x77c2b089f10182)))))) (q (q (q (q (q (w 0xdd426d843308a2 0x389453b408f80ea 0x34c2ac856b011e 0x136c4f884510182) (w 0xdd40ef85610866 0x39dc42a408f80ea 0x3d470287c0858b 0x8bc3c34375800a)) (q (w 0xa8416481931bbe 0x6e44ef8d9f08fa 0xdd44ce80f714ee 0x13cc69b87b90f62) (w 0x218a1bac6a109ee 0x38bc6bb425784ae 0x155c2d581bb03ca 0xbac41543f18d42))) (q (q (w 0xfc443d82570ab3 0x1e6412bc4f10866 0x1dfc3cb825687e3 0x64c1f58ddf045e) (w 0x367c23e82a10592 0x3dc53b81b913be 0x1a841f887b1133a 0x114c22883850182)) (q (w 0x23c08280750866 0x77c2b0816d1ac6 0x64c1a08d1884af 0x6e44ef82a10592) (w 0x1ef44ce80f714ee 0x30412b84fd09fe 0x114c22883850702 0x5b43508433020a)))) (q (q (q (w 0x218a082c07503be 0xbac41c42579cea 0x1796267810487e3 0x367c57a8d9d1c09) (w 0x1a842198557150e 0x23c1f846ef80ea 0x20c21f8c1df0ac2 0x77c2f2856105d6)) (q (w 0x1c941758cda8f5b 0x11b422583f10f5a 0x140c08284bd09e2 0x77c2b085e502da) (w 0x21ec0ef8d6310ae 0x155c719866e820b 0x1d4423e809f1a92 0x27e3dc86a11af2))) (q (q (w 0xa921f8c3130fc1 0x15941f8866f0626 0x1ee404f800513be 0x11441c283811a6e) (w 0x358c350843308a6 0x13dc04780750ac2 0x77c0b684f309f2 0xdd204fc4cf020a)) (q (w 0x10cc22883850702 0x27c0ef807502da 0x1ad457f409f899e 0x23e0478898854b) (w 0x1ac430085ab1069 0x2bc21baca650e1e 0xdb41b28211143a 0x20ec34a871706ea))))) (q (q (q (q (w 0x358c2b088251062 0xdbc03a816d09e2 0x2dc047852d013e 0x77c082843308a6) (w 0x14cc55289d286eb 0xf9c1f78c511176 0x1bbc45c83f199da 0x23c296816d09e2)) (q (w 0x10cc08284510702 0x77c6b1885b00ea 0x185a2f2c09f117e 0x1ce43fe863f1b3e) (w 0x1ba43c387890baa 0xce419a826d0646 0x1b2c34a826d1bde 0x1d4645f8e43117e))) (q (q (w 0x367c0f7873914d9 0x277c13147ad8376 0x180431f856b0bb6 0x1eb445c86b10e26) (w 0x37bc1998339066a 0x24aa131c6a104da 0x13bc1ee82630a66 0xecc24f80c10ea2)) (q (w 0x22fc34a86cb0bca 0x15846b1844b10b6 0x14b404f816d09e2 0x11441c28453011e) (w 0x1d421981df020a 0x14b43778e3e84c7 0xe0467683e707de 0x27c03a843308a2)))) (q (q (q (w 0x98c04781df02da 0xf8c131808f19ce 0x10cc228838119da 0x77c0b6809f00ea) (w 0x14ce0ef8d6310ae 0x6ec3008db11aed 0x22522f2c4f10b56 0x153c1ea875197ae)) (q (w 0x1eb636587170dc2 0x5fc3d684eb0ea1 0x1a5427887170bca 0x14cc24f889b10ae) (w 0x23c296816d1ac6 0x77c131837500ea 0x13c426c83f084c7 0x216c45c88bf0942))) (q (q (w 0x209450d883a86eb 0xdd450d889a87e3 0x12f425086ef013e 0x414296808f04c6) (w 0x14ce0ef8d6302da 0x101c30086191bc5 0x5fc358854f19a2 0x14cc432885f0e2e)) (q (w 0x1284377837507e2 0x15840478263097a 0x4140b684f11ac6 0x23e296809f03be) (w 0xe141c08d4f1bed 0x5b427f84fd00ea 0x414047833b155a 0x1d6350852d03be))))))) (q (q (q (q (q (q (w 0x1d4228814908a9 0xa6c53b40758866 0x27e1778842811f 0x2092082cacb1489) (w 0x215a0b6c0c901aa 0x17b42c1426381aa 0x21921bac5cf0346 0x3543af43f181aa)) (q (w 0x1ad41b48a3e8a5b 0x1586064882a8a67 0x2fea2f2c43308a6 0x2c7c63d46ef86da) (w 0xb8416f8e588ea3 0x1f0606488268f5b 0x1d442147d391ee 0x31023f0c2ed0fb3))) (q (q (w 0x164c0e347fb8b96 0xc4418e878690c7 0x274e086800e91fb 0x279e41880cf10b5) (w 0x1b92502c0cf10ad 0x1ac4668862519ca 0x160a50ec7170d96 0xef2536c5cf0bd2)) (q (w 0x1f842f24aab8bea 0x1c3c12881608bcb 0x292c10886b106ca 0x2b7e1b68bfc95ab) (w 0x2182570c36d0e1d 0x340257ac837019e 0x114a57fc6b106da 0x179621985e504c6)))) (q (q (q (w 0x2b52585c6010e1d 0x133c2f24ad595be 0x2c3e2198be695bf 0x2c3a593cdc11bfd) (w 0x136443b8839042a 0x8562f284a109b6 0x1b8443a83e715c5 0x136438b843d19da)) (q (w 0x1a5436584a110de 0x2b8e2f284bd042a 0x1c5c41b8adb0dc1 0xfbc5878831087a) (w 0x136467683eb07ce 0x179425084bd15c6 0x2b7c10a86950d96 0x1d41768846842b))) (q (q (w 0x2b8c50d889895c7 0x2b7c2f284bd09b6 0x6943fd4215842a 0x1eb410a47fb8d32) (w 0x2b8e26d85e4842b 0x209407980c9164d 0x242587c0750d42 0x85442b4b2780f2)) (q (w 0x37040798dfe842b 0xc7c3b94b318d42 0x11541e48b3119da 0x10cc56f883113ce) (w 0xad42f284a100ea 0x22023b9cae3042a 0x2b7c423831f05de 0x1dce10a80750ee6))))) (q (q (q (q (w 0x14a447f81851c19 0x1c3c358825091ff 0xd7c38b894915b2 0x22224a4c87710ce) (w 0x38ac7064adf85c6 0x23fc710894915be 0x3a418f88ff8a52 0x112c67683eb08fa)) (q (w 0x13c4350843308da 0x1dcc29484a1097a 0x136426d82151cb2 0x346c41f49498bca) (w 0x1d448e484f909e 0x213e03a884e923b 0x213c56fc2e710d1 0x1dcc2f2894909b6))) (q (q (w 0x213e431866e8ee7 0x1da433785650339 0x2a439e872d0fa2 0x7c18b813f0652) (w 0x35426d892108aa 0x8543b9808f0536 0x128403a86a10866 0x219a10ac89b0bca)) (q (w 0x2eda2f2c7ad05d2 0x14d400e80391b56 0x23dc04e845108ee 0x1dce35084331432) (w 0x1f4642982e310a9 0x133c3b945e58bca 0x36f44154773842a 0x1dce10a877310c7)))) (q (q (q (w 0x1cf42b284a50cdd 0x1d429688f6894b 0x1b2c2f786e28a5b 0x14b43b945658d2a) (w 0x333c252452d899e 0x14b2252c4550576 0x21da296c2151772 0x1f4a3b9c4bd1436)) (q (w 0x1dcc54c47d389b6 0x1f4c413886f0866 0x324470e47738f5a 0x218c2968773104a) (w 0x1dce42b87e1042a 0x22da3e9c01f1c1d 0x22423f0c8b918fa 0x12943e9452d8a5a))) (q (q (w 0x1f4e22a84530576 0x23fa431c9e90ee5 0x218c074846d0a2e 0x10cc2258453097a) (w 0x396406a82151432 0x1f4a296c7730a5a 0x286407a816d146e 0x10cc296829b011e)) (q (w 0x1dcc15a82150d42 0x1f4e0678d8a8a5b 0x14b63b9831f0a59 0x348a47fc0d50ee5) (w 0x115400f821b094a 0x286407a892108a6 0x218c48e829b011e 0x1d4350843311fe)))))) (q (q (q (q (q (w 0x8562968773042a 0x173430c82890ca1 0x1dcc18f8214894b 0x9741bc42159136) (w 0xf941da452d8672 0x14e455a8d1d1b5e 0x47627c811d019a 0x2cc23b9c0ab001d)) (q (w 0xd04427486380ea 0x213e16682cf0de6 0x1d449480c910c5 0x17963ec85e5161e) (w 0x1792431c30f0421 0x1dea2f2c0750ebe 0xec3afc1c71d12 0x23bc1648595046e))) (q (q (w 0xcec27f843308fa 0x23fe3508075042a 0xfb42ca82370ebd 0x1d419d86ff1ada) (w 0x1a8421984770072 0x1cf23afc2151432 0x38d248ec0bd019a 0xf241da8dfd02d2)) (q (w 0x209c3e088f708aa 0x13f42f280750866 0x1eb63d6821509fe 0x179447f80f31055) (w 0x182c37d47ad8f5a 0x1f6417687ac91ef 0x23fe16f88688f5b 0x17943d6875f0fb2)))) (q (q (q (w 0x198c49e45e590ae 0x1c8420d854e8ebf 0x1c9c39088888f5b 0x24a6305863e8fb3) (w 0x21ea49ec31f0bc9 0x1a4473e49498e4a 0x27a65dd85cf0bd2 0xd0a50dc2e310f5)) (q (w 0x286a54cc77f0f2e 0x1ddc3de493d927a 0x210c49e88689437 0x164c1cf493d80ea) (w 0x1dec37987b50cde 0x11d442782cf059a 0x7c4b8484f89fe 0x35422a82bb0792))) (q (q (w 0x13fc427847d01ea 0xa6c03a86a109fa 0x179410a8433011e 0xd0472e4075927a) (w 0x86c39e899d0f06 0xf2415d8bc5003e 0x286407a8805089e 0xa6c35080751322)) (q (w 0x179410a8433011e 0x1794219898d127a 0x8565bd837c80eb 0x11da227ca010b51) (w 0x1a9c21988d9023a 0x17960d18734823b 0x1eb239ac61d0b51 0xf542a748058a2a))))) (q (q (q (q (w 0x23663908bba909f 0x24f62f485cf0b01 0x16024b8c3d70725 0x34da4c6c585193a) (w 0x29f44944991933a 0x16040158c9c95c7 0xe5c5f34b0f8b0a 0x181c0e0859896b7)) (q (w 0x190c1f4863e976f 0x8040ff809897af 0x8065b68a4a83ff 0x2db631286b119a1) (w 0x12be1ee84af09dd 0x10ba5fec25d1251 0x9443894c078c02 0x19f42c2425182c2))) (q (q (w 0x8cc5424c418ce2 0x178a63ec2cf18f7 0x379429847578eae 0x32461b382da991b) (w 0x301a64ec4210aa5 0x198c37e4c07872e 0x383c00f8454994b 0x1ce46e74ca98576)) (q (w 0x114c1c28e109993 0xc02672c43308aa 0x17dc4954301866a 0xab439a821099db) (w 0x1ae41b082db0d16 0x340621083bc99e7 0x9a40e24d0b8836 0x348e27186e49a27)))) (q (q (q (w 0x9e250ec6cb143a 0x6547324d3b8d9e 0xd7660b835c9a9f 0x10045324d5f8e1a) (w 0x2692385c6cb0e16 0x2b0c4a549a582ea 0x299c13f828b0d9e 0x5d461f4ac386fa)) (q (w 0x255e4ab87ea82eb 0x29941b68ced1495 0xb466b83929497 0x17a42e4857f0b02) (w 0x1612676c55b0d22 0x6be348857f035e 0x114c6468c7f0f6d 0x1fe2646c6a10866))) (q (q (w 0x309a6b1c84319da 0x112c6b14c278d22 0x288c5df4d7780ea 0x35e65238842977f) (w 0x20ac17780751aee 0x171c4684d77912a 0x189c2d44d8b90a2 0x21842e3883c9b57)) (q (w 0x12be257892a9b63 0x27406980391af9 0x114c4bc8a190a62 0x35f626784f90866) (w 0x1c646c587251176 0x35f44234dc18e46 0x35f42e38dc09afb 0x1c8c38c8d8b0e4a)))))))) (q (q (q (q (q (q (q (w 0x212c2e388c89afb 0x35dc6be80749b17 0x20c44eb88249afb 0x35f41748d770e4a) (w 0x32a409f80a89aef 0xa6c21980d508a6 0x35da054c29b14ee 0x20aa09fcd7d05de)) (q (w 0x4fc03a85bf013e 0x12f43418982827f 0x1a442f4893b142a 0x12fc71b86f89307) (w 0x114c33389790706 0x10cc4a38ca91c1e 0x358c52343838d42 0x112c2df81df112a))) (q (q (w 0xd4410a4a7780ea 0x358e1718868842b 0x2f0a6bbc2e91085 0xf2407880ed0022) (w 0xdfc2298a19035e 0x362c067855b128e 0x16cc219883d1092 0x136422941af80ea)) (q (w 0x2a760b28a9c9afb 0x1d44908569128d 0x3245988d628ad3 0x29de09f8a771086) (w 0x28646ee80ed0705 0x36c445d8af509f2 0x77c2e285c70b7e 0x6ba6c5c0750236)))) (q (q (q (w 0x211c2af85bb09f2 0x362c03a8bbf109a 0x2cc41718b64835f 0x1d408d85c115ea) (w 0x36f427c89e695eb 0x21ba4f3c11b1662 0x1be42c683830fc2 0x3b41cb8ca90cce)) (q (w 0x10cc50c847701e2 0x22421c1c6a100ea 0x281442b838309f2 0x2bd46c589e7035e) (w 0x4fc36c8d8b035e 0x6be53b87250e46 0x13e46de82dd16c9 0xe0e03a85c71176))) (q (q (w 0x163646185bb1181 0x1b640d783831aed 0x29dc3928723027e 0x6be38c889a827f) (w 0x2dea09fc13f14ee 0x186c1de4383969e 0x12962f884a48fc3 0x1ac410881cd1b55)) (q (w 0x4fe09f887a93cf 0x842502c5ef0cb1 0x2a3423f8a198be2 0x29de37286830d9e) (w 0x88257ac3650421 0x16e45a14b318c42 0x2dee0d98c069687 0x842488c3651221))))) (q (q (q (q (w 0x301e34186cf151a 0x22da5e8c5c917a1 0x5cc0934ca9931e 0x1ce447e4d7780ae) (w 0x36ae2788b209b17 0x4926d8ccfb1641 0x3b439c4dc180a2 0x32460e98c909bc7)) (q (w 0x27226f2c25d11f9 0x18146c74df18c4a 0x324635c8c909b1f 0x2ce05984b70891) (w 0x12de1568981061e 0x2b424c0c3a70b59 0x124c0854ad18052 0x35c62488d708217))) (q (q (w 0x32f2039c71700e5 0x1abc6784cbd8e42 0x37de34e891e99e3 0x2ab25ffc18317fd) (w 0x1a4449e4aad8d5e 0x31363548c4c927b 0x4c2546c6b91519 0x8643c741318a46)) (q (w 0x35362df8d4c8f1f 0x15926fec6ad1cad 0x1ab45db45658e2a 0x2b163578ac4976f) (w 0x70a6ffc6a91ad9 0x1a946eb41c38d5e 0x33760e08cdc9baf 0x23ba6aec6af1ab9)))) (q (q (q (w 0x1bd436d48ef8d3a 0x1bd61f38da68db7 0x33ba5e5c6a71795 0xcc7184cef94ba) (w 0x33763568cdc9b4f 0x2d8a37ac6a70de9 0x1b2c1b68e0386ca 0x383628b8a4a9c0b)) (q (w 0x1b9423f86cf1431 0x383e1998d4a9433 0xb6a691c6cd1a45 0x1ba2708c67b0d0e) (w 0x386625e837f1cfa 0x387630486031a29 0x184a710c21f0c7d 0x380c64b47f78fee))) (q (q (w 0x270e38a86cb1386 0xc3a535ca6b1255 0x16f40f7430f8272 0x185e4d386169c53) (w 0x14d24d3c1950575 0x3512717c99d1a6e 0x17c0974e31848e 0x38ce150878280bf)) (q (w 0x1c3a71ac0d510bd 0x357409242418482 0x38fe06488349c6f 0x212a721c7f91085) (w 0x212659c88490b6e 0x10cc4a38e1908a5 0x22e259cc0750b66 0x213270cc8470b7e)))))) (q (q (q (q (q (w 0x1d2729c5bb0b7e 0xdcc37f4e559c86 0x25e41f283ed0a72 0x352272bc43309f2) (w 0xe464684cb097e 0x395c350843308f6 0x323621984f912f2 0x25e46ff8b7b0dfd)) (q (w 0x1a446494b7b89f2 0xf441c94c938bd2 0x207c5138c349caf 0x2dee19d8b7a9cb3) (w 0x15fc1bf8e851121 0x1d42d984330ab6 0x330c72a85e90d22 0x1c844c14e5b80ea))) (q (q (w 0x16cc2198e551cb6 0x260e03a8d7900ea 0x22fc70089d710c9 0x12941b449d79c02) (w 0x15a2252c715192e 0x231c432887907e2 0x9f44c989e687e3 0xd9463a851d1c03)) (q (w 0x1c5464b8619180a 0x1d42d983f10d96 0x202a72ac9d71306 0xd9413e82110be2) (w 0xfc438a8c971712 0x395433e89d71306 0x3a41cb828487e3 0x16cc0e78cf31002)))) (q (q (q (w 0x33ac44d428580ea 0x23321f8c3f10e42 0xef2400c8c70b6e 0x1f4c22984bd129a) (w 0x1ad41b5870b0582 0x11ec23b80390a3a 0x10cc38a8b2109e2 0x16dc42f47d38d42)) (q (w 0x38d42b4480b90ba 0x202c4ebc5b710e6 0x10cc3e98ca900ea 0x1d41f8880b1002) (w 0x24be49788b88fa7 0x39424ebc9d700e9 0x10cc68d89d70152 0x202c3e985291002))) (q (q (w 0x2242054c07507e2 0x1bfa1f8c58b191a 0x1a2c30082db0666 0xe5c07485ad085e) (w 0x13e435c897908f6 0x1a84219885b0fa7 0xfc40e780750b66 0x114463b857287e3)) (q (w 0xae41da86630702 0x381c37f8d250df6 0x35c63f88e1046e 0x25f42b4808f155a) (w 0x10cc646886f0676 0x216a047c6a10b16 0x21c22b9c85316f6 0x15cc04788b716f6))))) (q (q (q (q (w 0xfc403a85b30866 0x4fc054898303be 0x17c433a8284811f 0x114c25e847f14ee) (w 0x260c03a85b30866 0x215c39080d50d72 0x3542b4408f811e 0x224c42b808f10d2)) (q (w 0x2a62db8894811f 0x23e4498075011e 0x3542f486911671 0x226a047c857011e) (w 0x12d41de4285894a 0x2c6c2b282210802 0x20046708aa50e2a 0x1a5415382850aba))) (q (q (w 0x13dc6ae8d14850b 0x36f40798be7024a 0x10cc05e80cd02ee 0x226c4e1808e87e3) (w 0xf042db8bc28acb 0x49429d803307e2 0x2f40bb80f317ce 0x114c228801d00ea)) (q (w 0x16dc41a43f18866 0xfc417685699066 0x15944978d1f099e 0x260c09f8075050a) (w 0x2fe44484285811e 0x3392142c13f050a 0x25e429c8da707ca 0x14d407684cb024e)))) (q (q (q (w 0x10cc0bb89470242 0xdfc64943f189f2 0x69449e868314da 0x260c142808f0866) (w 0x260c16f808e850b 0x1a5456382108acb 0x200605488928ae7 0x18746988b5b10d1)) (q (w 0x1d42b985b3041e 0x12f467185651306 0x1c84047843308a6 0x20ac064882b050a) (w 0x23860b488e49017 0x15a42b28d1f027e 0x15a406480751016 0x260c17680751016))) (q (q (w 0x1a0c50a4565811e 0x15940d2893d1017 0x260c04782850e42 0xa16526858c811f) (w 0x159634186750dc9 0x163604789e500e9 0x4fc33ac31f10ad 0x23e0478896827f)) (q (w 0x23c497c5bb1129 0x4fc6dd87fa811f 0x27ea49ec9830b1a 0x24f43fd837f0866) (w 0x23c4c1858d027e 0x24bc44b408f80ea 0x163614f82ba827f 0x482497c0ed0241))))))) (q (q (q (q (q (q (w 0x128c23b493d81e2 0x251e3da87b91912 0x1dd40e4c0310391 0x1b924bec1f50efe) (w 0x1b3437049838d9a 0x139427683bc8dc3 0x27ee1ac870a93af 0x29362788e2b13a1)) (q (w 0x29b627884f91bd1 0x252a563c16f1019 0x234213fc37d04fe 0xdbc17c4b399b56) (w 0x29b6536853496b7 0x13c427c8e2b1135 0x9fa536ca6d0a6a 0x1a4c1ab8b7b8302))) (q (q (w 0x23c0ba888d102e 0x10e439e8a709713 0x102468a847717cf 0x2f9c4bc4bf98a72) (w 0x13e429c84091a2a 0x12f45c4887a97cf 0xbd44218b5b14da 0x1ec1de4a6d82d6)) (q (w 0x21843f588c296b7 0x11342078e2e9713 0x31de29a853b09f2 0x1a844ce8d3717f1) (w 0xed4659853897f3 0x130c269873d09f2 0x2fe263fc6a1089a 0x3b463b8c7f09a6)))) (q (q (q (w 0x3774093812100aa 0x2fe61b7858b0db2 0x199c3308de10df1 0x5c3ce82bb178a) (w 0xbc2048be7128e 0x48429a8d1d0a72 0x2134428892f024e 0x1c645fc883d149a)) (q (w 0x11b417c836f0e46 0x20f653686a10b16 0x21e2526c31f10a5 0x219c5b2871917ce) (w 0x48402a80ed149a 0x20f441f8ddd024e 0x20f6536858b0db2 0x20f2526c3ed1a29))) (q (q (w 0xfb46bd483d82d6 0x11e4492843911be 0x13e40468d1d08f6 0x74c1084a6d8d42) (w 0x175431a8e2296cb 0x20f641e882a97cf 0x22fa537c25514dd 0xde25fcc7210e2a)) (q (w 0x215a63bcdcf1bca 0x17143f54c7f9cbe 0x23c4704847c8fd7 0x582644c66d053e) (w 0x324e28a8c8d80f6 0x161a654c08f1119 0x339634985f50716 0x1b944a581d31c21))))) (q (q (q (q (w 0x20f4448494b86fa 0x3a41ab894a907b 0x252e39284e90d26 0x1c94274869304fd) (w 0x224c2fb834e99d7 0x65c5f08cc519d6 0x48c02a8c890576 0x1c94350858b1296)) (q (w 0x61442188571bba 0xbd463f8ca9107a 0x69c4e2434f9056 0x238c4de483d8ab6) (w 0x1be41998601085e 0x13e43e9866511be 0x1a0c37247d38d72 0x238c2278a5a91c7))) (q (q (w 0xef2227c3330dca 0x370c1bc48e3874e 0xccc4a5c3130646 0x323c074816905b6) (w 0xc4c1918786937b 0x13f421c8a7494b7 0xc5c194878694eb 0xd3c1718c7e9913)) (q (w 0x31fe2768cfa869f 0x23f2679c0190ae1 0x21a247ecc77040a 0xddc630434f869e) (w 0x18046aa8ac498c3 0x3cc61880f311de 0x86c17d8dca9863 0xb3c66f82331aba)))) (q (q (q (w 0x1abc14d89211a7e 0xa6c490834d01e6 0x337c42b80f30d5e 0xd36415834f0b16) (w 0x3dc167803b08f1 0xfe42d8403b8d5e 0x31de1c583bc869f 0x1f4e35381cf0fa5)) (q (w 0x18fa68ac0c70699 0x345442b4d1f878a 0x24940288a4c9a2b 0x3702526c12508f2) (w 0x10e45774d2581e2 0x269423d892507da 0x34c627c86a708f2 0x36824b4c6a712d1))) (q (q (w 0x8ec4f04d5584da 0x20fc6ae8d209af7 0x301463f86e49b43 0x169a63fc6cb0e2a) (w 0x11ea0fbc5b103ee 0x20aa6ddc4fd0872 0x10ec6b04d159a2a 0x24d60b289349ac3)) (q (w 0x37061a081b512f5 0x370e68a82e510f5 0x24a6f0c857063e 0xbbc43d409380ee) (w 0xef26f4cd151bcb 0x154c6588c4b1306 0x4a46f482f10e4a 0x345424b84e90d26)))))) (q (q (q (q (q (w 0x3a094c31f1bc2 0x110c231812f004a 0xbc26f4c4971832 0x174c2bc846b0e4a) (w 0x4bc6f4805d007a 0x1a2433f846309d2 0x4a40bf84971832 0xf642b8de11a2a)) (q (w 0x17606d80e10205 0xef41fc81f705e1 0x13c41cb854b07a2 0xdbc350847b08fa) (w 0x118c07484e902fe 0x110434484310cfe 0x345424b805d1832 0x3861fc83bc81b7))) (q (q (w 0x36e01e8de101b5 0xb3c1de81b3069d 0x152c43383d10536 0x11f427883971872) (w 0x13a40bf80e908f6 0x1a24218867f08c6 0x17424b8c190882 0x34546f086a101b6)) (q (w 0x1e2201ec857007a 0x2ab46b08ccd0466 0x353c21d80f519e2 0x248410d829b1916) (w 0x36e07b8abe80bb 0x1b6a02ec29b00ba 0x2ab40dc84710e72 0xbf43088bc5059a)))) (q (q (q (w 0x322c0ca805d067e 0x224202ec29b1242 0x1e84680403d807a 0x125c27485531962) (w 0x4a60bf81038e42 0x295a01ecd15007a 0x1e243ca412f816e 0x1b3c2f882148373)) (q (w 0x1ce20fbc6e508fe 0x31aa10ac0bf01a2 0x85464442f1872a 0x2f4217ec0db042b) (w 0x1ad44fd434f8d22 0x3460688cce87a3 0x23d42ea85f51711 0x36c44268e5309da))) (q (q (w 0x23246e4887505c6 0x221c0b580c7056a 0xa6c669446b906e 0xef427289048af3) (w 0x1c3a36dc6930c3e 0x2e1c1af86db19f6 0x1e5627283bc8db7 0x21e247ac6db10f5)) (q (w 0x5ac6e489fb85c6 0x208255fc2ef1076 0x37240ba8ac11696 0x33360b58c39818e) (w 0xdf45148383118d 0x352c167833308ea 0xb9443c829b0376 0x233461c883b02fa))))) (q (q (q (q (w 0x5ac4724c3990a2 0x37a607985789bc3 0x14da097c12f0fe5 0x18043d5870f16a2) (w 0x15b40e185ab1d1e 0x1a840dd89670332 0x213429bc5570b6e 0x17f44ec82e902ca)) (q (w 0x243425e808f0abe 0x382635888c90baa 0x3cc56a817d1055 0x394c0dd8d2701d2) (w 0x230c60b82e9109a 0x1ac430088c91c12 0x149438588750e1e 0x139427683bd1b62))) (q (q (w 0x1b6c430890d15d2 0x2ba6350869306be 0x226a4d2c0f31349 0xd9460a4c1795d2) (w 0x1192704cb63077a 0x11043474e2f8936 0x394618f88669c6b 0x118272ac4131035)) (q (w 0x1b3463b4e5b9726 0x1b924f4cbbb13d2 0x6240814bbb8d26 0x11a41bf87f29cbb) (w 0x2482731c6850baa 0x1a9c14d8dc105fa 0x2f8473186e485fb 0x13a43498957016e)))) (q (q (q (w 0x1fe4732c8931cc7 0x39c620086549cdf 0x30126d8cb871b61 0x31a444d4e758a12) (w 0x39f629286ee9cef 0x1b341de81851009 0x6c423448059282 0x2504342869304ee)) (q (w 0x59402b8a8e9d03 0x2a3e07981210246 0x1a143498a5706a9 0x17bc40243559282) (w 0x15ca402c4e917c2 0x13a421e4a579662 0x338c52b4b319136 0xd7c60a4a5789d2))) (q (q (w 0x34fc54e81209d07 0x23944374a9d81e6 0x5a442d8db1018e 0xfdc6024db19102) (w 0x7e44b386571172 0x175415f818f03fa 0x39f45b1892b0552 0x5a43658121016e)) (q (w 0x2a94110886f01e6 0x275c4f441f98c3e 0x9f462a821083fb 0x17a434186cf0bca) (w 0x294c44d42218b9e 0x1a4c5f782f084fb 0x1a4c4c142f189d2 0x8844f443f789d2))))))))) (q (q (q (q (q (q (q (q (w 0x27a63008c128443 0x154c6918c4b0779 0x13a434984970312 0x315606389569827) (w 0x2a3c43a4e859186 0x21841aa82dd016e 0x213446188371d0a 0x2a3e5df84e90db2)) (q (w 0x3a1624b81891961 0x16c2744c4e9121d 0x75631481d5074e 0x304a54ec0c71539) (w 0x16a2609c4e91d0a 0x1182745c37d18e6 0x1b9434282f119ae 0x31aa746c4e90d26))) (q (q (w 0x1a4c63b8aab1892 0x144c5b64aab89d2 0x3126671857296db 0x2bd23aec1bb0eb9) (w 0x326a57acc151cfa 0xc7c47a4c6b8666 0x1c3c3778e029cfb 0x215c67d86011c07)) (q (w 0x2e1c36588430b56 0x1bbc2728e089d1f 0x1b2c42f8cfb087a 0x1a4c7478c7f170e) (w 0xef4272843c8ddf 0x217460ace05182a 0x380a377cb870dde 0xc3a63fc6cb19f6)))) (q (q (q (w 0xef443482ad06c6 0x31fc310861f16c6 0x1bbc5c388570d96 0xbf444d42ad9cfa) (w 0x20ea187c843032e 0x222c43c82e5199a 0x2d240ba8aee86c7 0x5ac0638ab30a72)) (q (w 0x21a443d82e51056 0x155c319836309f2 0x259c1e586a10b6e 0x1bbe4218cc1032e) (w 0xad444a8dc310d1 0xab418788910dde 0x305a187c31f1126 0x482377c88b0c66))) (q (q (w 0xa0c0104b49818a 0x39472d4283841a 0x25041aa847f0d0a 0x5ac41a4b638d26) (w 0x5ac5bc8b62982f 0x21ec175882b0936 0x11b442185c510ae 0xab418786ef09f2)) (q (w 0x9541bc430f9122 0x37aa5b1ca5b0672 0x36ba5bccab30f72 0x32cc5bc4c7f818a) (w 0x2340b88d1d0a72 0xab4421889b09f2 0x224c44886a1061e 0x2bbc029873c855b))))) (q (q (q (q (w 0x49c497893d076a 0x14e468e8ab3018e 0x2e1c60a430f89f2 0x305663f8174927b) (w 0x1fd42d58a870c29 0x2d0c0f08ad698ff 0xfb43fb839e83c3 0xb2c4bc8595046e)) (q (w 0x3dc46f86ff0cc2 0x13e43508c870676 0x1fde191893e81ef 0x2de4643c6a11965) (w 0x1fda659c5391a3a 0x14e468e8ab3190e 0x2c523fbc4f9011a 0x2932497ca9f125e))) (q (q (w 0x140008d9f01e2 0x28a2497ca5b125e 0x49c4b3847503c6 0x11fc54f85d50242) (w 0x24be4978d9f14b6 0x30e24b3c6db1ce5 0x222c1c186590b92 0x29362f486a111ea)) (q (w 0x293442a8ae910c9 0x18cc29a853b080e 0x2332526ce77097a 0xd8c3f0837d1c1e) (w 0x20845a9841f0caa 0x23d444583bd02de 0x13b427285e90c66 0xd8e52681651cee)))) (q (q (q (w 0xd8c42a86db10c9 0xad449e86ee86c7 0xe0c32a436386c6 0x285435e86f90c02) (w 0x1be236dc4f90bd2 0x2d3c35e82110296 0x205403d8283142a 0x1a8436d83bd02de)) (q (w 0x13b427284f90bd2 0x14d4298840702ca 0xd8c27c893b097a 0x226a0a5c2ad1086) (w 0x13e45fb42839256 0x17a4349828286c7 0x52c49d84bd06c6 0x7ba0a5c891055a))) (q (q (w 0x2da20e4c1f50392 0x3cc4e08121018a 0x2f2430181e08507 0x18ac67d8ae083c3) (w 0xd8e0b28adc855b 0x2620c3c18704fd 0x4bc4ab462b86f6 0x37842ac412f8d26)) (q (w 0xd5405b82dd10f2 0x1754342812f10ca 0x241423f86e5118e 0xd7c4ec43558d26) (w 0x1a4c49585fd0ab3 0x1b6e29a889b02ca 0xed44ef80bf0e79 0x15bc58683c10cd2)))))) (q (q (q (q (q (w 0x1a840cb87eb0fe6 0xdf205fc4f309ee 0xbd4377c35f02fa 0x38ac2fe82230fc3) (w 0x23d627887f39256 0x7d4561804b0c55 0x208431d807b0302 0x21940cb8413017e)) (q (w 0x23d446388d1077a 0x322a315cbbf080e 0x20845618ac10282 0x1fcc463886502de) (w 0x13c4315853b02ca 0x139425e86930db6 0x2efc421835509da 0x1b6e0b5882a8c57))) (q (q (w 0x12f429a87f385d6 0x484079886891eb 0x2b6434082bf016e 0x24ac2fe82251c56) (w 0x13c41af84ed0d26 0x24f40b28558927b 0x24ac2fe82eb1056 0x18ac47a84ed0d26)) (q (w 0x15665df884306aa 0x27046f080c51339 0xccc5608d37155a 0x14ec0c08ac3081e) (w 0x20ac5e0816b1042 0x1a4c2ac88d105d6 0xd5431588f5097a 0x14ea1aacbbf1086)))) (q (q (q (w 0x1fac0a08535017e 0x101c56488148ab3 0x14d4298816502de 0x12c61588288c57) (w 0x1ec04b809502f6 0x14ec2038413102a 0xafc340896e9043 0x20ac31e80e30c02)) (q (w 0x39cc410816b0a5e 0x156442a862b09e2 0x12f42728223077a 0xf742fe8225044e) (w 0x1b2c49586e50baa 0xd5444188871116 0xd564218bbf0d26 0x230440d81871a29))) (q (q (w 0x13e446189ef1336 0x2042297c6e50d7a 0x23a44cd8d15030e 0x1754297812f10c2) (w 0xccc37c868508fe 0x13e43508bbf0dfa 0x14be34986e50d7a 0x4bc5c489ef1181)) (q (w 0x2dc095834d11d2 0x17f466b846908c2 0xccc297816513b2 0x2efc35086fd0df2) (w 0x1a1423f85d509f2 0x4ae34986e50d7a 0x4be41b899b1019 0x4840ba80f31025))))) (q (q (q (q (w 0xb745bd84f9025e 0xd363498e2e825f 0x90c1db852702bd 0x27641be82110bfa) (w 0x374097813b02ca 0x1bf4199834d016e 0x1b3c366812b05d6 0x11fc37286850d7a)) (q (w 0x210c350869308da 0x52c1aa84f90dda 0x90e4ec85fc8257 0x7d404482fd152d) (w 0x2042044c253032e 0x149e43084131586 0x2244618ac31ca9 0x90c37186cf0a4e))) (q (q (w 0x2260b2837d05ca 0x65c1e08bcb10c1 0x149e46f856f0ada 0x149c461840f1795) (w 0x1b8c2ea85fd0426 0x256c46f86bd0cc6 0x20da293c4f90dfa 0x305c301852f82d6)) (q (w 0x1af437c80891a2a 0x149c19982430dc6 0x1a8429a853102ca 0x5ac563408989f2) (w 0x89c5ad80968a4f 0xd4437e86bd0dc6 0x149c561833306f6 0x14c40b2840705d6)))) (q (q (q (w 0x139427680890a6a 0x1a84349812b097a 0xd5427c8843177e 0x6645a840898296) (w 0x25e4334856f0ada 0x1ef43d387b11bbe 0x14e468e8ab30c72 0x21ea095c1e109f2)) (q (w 0x97452d40898112 0x1ee4180894a86ab 0x2c84279840f107e 0x5c429285350a76) (w 0x275c2fe83e30426 0x24ac37283dd097a 0xdee42686930d96 0x251c21c803912f1))) (q (q (w 0x84c5368dcf127e 0x20fc6ad81d30422 0x24b419986011096 0x1b3c37e86f913de) (w 0x15945fe86870d7a 0x12f45f38c870dca 0x1a8429a85391a3a 0x27440b88527811a)) (q (w 0x11b4426837b10a2 0x23221bdcbbf0d26 0x14de38685370d62 0x5ec09983031285) (w 0x24fc04b8765078e 0x954189807b14b6 0xccc1bc8e59155a 0x2fc43a88610a6e))))))) (q (q (q (q (q (q (w 0x13c42798b39080e 0x88c112822707c6 0xef429a853b0426 0xf7425e84e50bfa) (w 0x1b2c49586e50baa 0x1a4c04788c311a2 0x2fe1bd8bbf06de 0x130c181c7b914b5)) (q (w 0x11fc2ea863f0476 0x14e468e84bd0812 0xf1e13683790a6a 0x18fc207823b0605) (w 0x9b423f85d51d2a 0x1ee418088528607 0x323a29bc8651642 0xafc41d80b71b5e))) (q (q (w 0x1b8c43c868705c2 0x63c0cc85d51256 0x8cc11d81ef0c7e 0x29c43dc893f0602) (w 0xc7c29b826d0d26 0x13c427b84f3081e 0x14de11d863e8603 0xc04315caa1127e)) (q (w 0xbec13686d90646 0x14ec20784f309ee 0x13dc2798303097a 0x2fc1368379078e) (w 0x2fe0b8837b177e 0x34746aa8ab30f71 0x234659837a8603 0x2240b880bf09f2)))) (q (q (q (w 0x52c44b40898296 0xc0e1728868817f 0x6043008bd906f9 0x104c278880f0e1e) (w 0x18fa1bdc53b0a6a 0xdec1b1825313d2 0x1c2c358884b1ca6 0x24142ea84bd13ae)) (q (w 0x2104428835d1256 0x349a1b1c693109a 0x58472981bb01d2 0x180420188c902fa) (w 0x372438786b1106e 0xef443a835d0e16 0x1f821bdc6a1110e 0x1c3c300863f04a6))) (q (q (w 0x13c415a83c786be 0x823b2c5c70a6a 0x1ec414829702f6 0x20544338dc9055a) (w 0xdec2098765077a 0x14ec2788407054a 0x334a1bdc6cb0a6a 0x2b5414d88c901d2)) (q (w 0x1c2c43a86b10a4a 0x221c1de835d07a2 0xa941e343d182ca 0x17d42fb85d519f6) (w 0x1d9634986cb1256 0x1ec01083651889 0xab440a82970422 0x171c3b283bd02de))))) (q (q (q (q (w 0xad41bd816507a2 0x17540a583630d42 0x22449585f50bee 0x1b2c37284e5097a) (w 0x2ba4443416f8d26 0x349a156c16f0296 0x28c440981bb01e6 0x20ac129837d0302)) (q (w 0x1ac430082eb0c7e 0xd7c1e38a650e1e 0x14ec2788413054a 0x17dc2ea86a10a6a) (w 0x1b2c37284bd1256 0xd8c15685c70d26 0xa9643d814b0112 0xab42e387f30ec9))) (q (q (w 0xa940a5808906c6 0x1a0460180fe855b 0x38c67d8a4b15aa 0xab442a816b1056) (w 0x17d40b782a502ca 0x52c349892b0bee 0xd0a07fc89b0112 0x5be4b289ef060a)) (q (w 0x207a152c6bd07e5 0xae417e42ad9a06 0x205a02ec6a100ba 0x20720c3c693030e) (w 0x4ba182c69316f6 0xc1468a834d016e 0x27bc37e8333030e 0x12f437286850d7a)))) (q (q (q (w 0x210c05f85351336 0x52c350869308da 0xbf2097c0ff09f2 0xec6b08bc51a9e) (w 0x213435084f90536 0xbf61758860830f 0x14bc1728875030e 0xc0e02e8302830f)) (q (w 0x375a182ce411086 0xc1436d434d8376 0x4bc07f814b030e 0x4be0b5882881ff) (w 0x2de207fc0ff10f5 0x14e46438d1d011a 0xa5c1228240830f 0x31405c8da08483))) (q (q (w 0x208c0798de1024a 0x20fc120802102f6 0x1ec29d8b21080e 0x275c40781710a4a) (w 0x5e42fb85f5097a 0x2144365892b0dca 0x14d2120c36f0d26 0x175425e863f1936)) (q (w 0x916365892b0dca 0x18aa182c693181d 0x14ec27b84f3081e 0xc141b1c4bd0a6a) (w 0xc7c19188651202 0xbec2af808f0db2 0x1a4c1368333048a 0x378411d8a8a86cb)))))) (q (q (q (q (q (w 0xc142ea80b70c7e 0xc8c432836308fe 0xbec2af86d9063e 0xccc12283651076) (w 0x5c4349826d06f2 0x3fc044814b0482 0x2260a58d79017e 0x5c427c86930a4d)) (q (w 0x102418042419af2 0x9040b884f90a72 0x52c07f80bf0112 0xa945e440899122) (w 0x354467b40bf93de 0x9063018d2881ff 0x9161b08bd50cb9 0x1fdc19e8a7f1afd))) (q (q (w 0x11b438a885113a2 0x1ba2152c1710d42 0x35fc180ca5b1af6 0x224391887a86c7) (w 0x298457b43658a52 0x34b43f58667078a 0x3054577437b8652 0x14e464383b51a62)) (q (w 0x13e40b58ab31a3a 0xbf40a48e66878f 0x113464387b90fde 0xf4626186d91186) (w 0x39040a48be70fd5 0x12f435086931136 0x2241e888930e32 0x14d468e88430a52)))) (q (q (q (w 0x21ec1b28bbf0a72 0x14c453a837a8293 0x1a840a18141027a 0x230c443844d05fa) (w 0x210c29480890db2 0x326217ec14906ca 0xa7c47880f9095a 0x34b464586670cda)) (q (w 0x7d40188141027a 0x14c42ac863b130a 0x390407cc1970286 0x210c08d814905fa) (w 0x52643d8365177e 0x21721bdce4110f5 0xb94438805d05d6 0x5244418719118e))) (q (q (w 0x210c294808905fa 0x21ec27c81ae80bb 0x176294808900ba 0x52622683c7106d) (w 0x642618daf14e1 0x14d429c8121024e 0x23340b580c71982 0xbec70941af9076)) (q (w 0x16bc6eb89650bb6 0x20d468e8ab303c2 0x1546d740f981f2 0x4840938a7105fb) (w 0x5ac06385391566 0x34540a481af01f2 0x382a07cc6d9056a 0x14e426184090506))))) (q (q (q (q (w 0x21940b58d1d0a6a 0x99449f41af9056 0x1be431f86c704b2 0x12f46438be70256) (w 0x347429a85391566 0x37ca095c6a1011e 0x23c401d43c79ac2 0x1a846b0873d078e)) (q (w 0x237c19f8d108077 0x6646a489790cd2 0xed42d1803b0002 0xf4630586090077) (w 0x102429884bd1459 0xf4437f83410076 0x134c298403b8d42 0x6640f743d1881e))) (q (q (w 0x14c401c8e1d0c72 0x130c4bc847b058e 0xec21c8d391c0e 0x209416e88271ac2) (w 0x4aa01dc3d10d42 0x3e40d7803b02d6 0x2efc36c81490e32 0x4940288b688077)) (q (w 0x1fb407ccdaf0242 0x14e4261840914e2 0xec414816b0a6a 0xee36c814907a2) (w 0x3e4095c0551395 0xa0c43882dd10ba 0x14e45598c8714e2 0x20cc38c816b118e)))) (q (q (q (w 0x5241e8803b1106 0x2e4553403b8db2 0x1fb46d78121024a 0x5ac6e381af876a) (w 0x20a21e8c83b0507 0x11341e887190506 0x13e427b84f30db2 0x240a01dc03b0507)) (q (w 0x14e21ccc6050732 0x17401d43d1990e 0x14a4044884306ca 0x5c40c3403b8d26) (w 0x61e38a889a80bb 0x1741f9c5290112 0x17644b88430076 0x1b2c3748d7b127d))) (q (q (w 0x1ca4191831306f2 0x174319826d0812 0x14d429c84bd0986 0x22434981711a3a) (w 0x171401d836f0a52 0x13e41f9405d9086 0x389c43043f380ba 0x134c3dc8b631cd2)) (q (w 0x1b2c0b885c50a76 0x1409980d8895b 0x7cc0cc805900d6 0xc4c52d823303de) (w 0x1d1c3aa874d0646 0x29c41bc87b90ece 0x225c1368413081e 0xfcc39484ad0a56)))))))) (q (q (q (q (q (q (w 0x1a4c0478171063e 0xec1b785290112 0x13dc08d88430b8a 0xed2002c05d09e6) (w 0x2d4410e405981f2 0x11e46d787ab0fe2 0x1fb402c83e508ee 0x1a8468e85c5106e)) (q (w 0xde43dc830080b3 0x130c02c826d0812 0x347429a8539097a 0x5c42e2808f0db2) (w 0x1760d7883680b3 0x209c41a8df10779 0x1cf421d847c80d7 0x13b403580511b5e))) (q (q (w 0x377c2ea86e909ca 0x7cc56b863f0332 0x2d8c119823b03de 0x1ee41da893f0f62) (w 0x13cc27b84f11a6e 0x1a84189832306f2 0x5c4349826d0b8a 0x13dc0b8805d0d96)) (q (w 0x1a4c365805909e6 0x1646e3889680b3 0x2240b883f30e52 0x210c01d836f0a52) (w 0x2acc5664005800a 0x13e41e8832314de 0x13e46e9403b82e2 0x16002889280b3)))) (q (q (q (w 0x375c4b2823302dd 0x1be411d861280bb 0xbac181885680d7 0x21ec06cc7191136) (w 0x6bc41540f9912e 0x14e40a484c30812 0xa0c07c86d90a6a 0x14a4044836501f2)) (q (w 0x371c22640f99086 0x1b6407c8d1d09f2 0x21ea07cc5290112 0x3642948089166e) (w 0x21ec29480891086 0x36436d80f881b3 0x13cc261853481b3 0x526550853681f3))) (q (q (w 0xde419183130f12 0x14e41368a710812 0xec0c3416f9a3a 0x1b6468e816f112e) (w 0x2d8c71c419981f2 0x371c18f87b910ae 0x13dc44d8715112e 0x224421819909f2)) (q (w 0x3e4002855f0a52 0x52452d41af81b2 0xa9441141498646 0x22444b8199043b) (w 0x6bc002855f0a52 0x13e40c3419981b2 0x14a40448199112e 0x1ee41aa8362830f))))) (q (q (q (q (w 0x12f46e380f91046 0x5bc29c84090a6a 0xd520b7c0f90db2 0x35fa0cccdc70f72) (w 0x208c3dc81990292 0x18aa0a4cdc70db2 0x9b41bc83230626 0x1b2c0b784f70292)) (q (w 0x61c3198dc70e52 0x22434986d901f2 0xdbc002855f0a52 0x3640b881af01b2) (w 0x3e671c8856800b 0x36444d831f01ee 0x14a404487150c66 0x36207bc0051af2))) (q (q (w 0x14a404480f7043a 0x226c02c803a81ef 0x1c5431980d901ee 0x146bc85290112) (w 0x29c201dc2ef000b 0x16629c85350986 0x397a06cc43d10ad 0xec43d40f78076)) (q (w 0x5262968a5a8077 0x1c8c61e416f8f72 0x6be3498330830f 0x285207ac0f51bb1) (w 0x259a10ec6cb0e2a 0x215a141c4f10e2a 0x371c0b742a585da 0x3dc152800485d7)))) (q (q (q (w 0xf942618b6881ef 0x14e429a8d1d08f2 0x34dc2088dc485df 0x1cc43a1805b05de) (w 0x357400a80b9133a 0x3cc0ef8121024a 0x3dc002882b02d6 0xc0607b882a85df)) (q (w 0xc0e0028abf1115 0x6cc2c98ba90d91 0x19a423785968663 0x102c0d7846a86ab) (w 0x32c69043639a2a 0x2d5409081250876 0x16621b2c4790736 0xa7419483311b1e))) (q (q (w 0x5c15d86670cd6 0x31c26181271a42 0x3c407481df08e6 0x1d42198c36b01da) (w 0x11dc33484391436 0x104c43483650662 0x347425e83630812 0x77c35085390a6a)) (q (w 0x3dc18082ef000a 0xcc617780050fa2 0xcc418183d1061d 0x381c3c2430f8602) (w 0xd8e02e86030f2e 0x10241b189fb1115 0x1429c8d1d061e 0xc3e42b833105de)))))) (q (q (q (q (q (w 0xbbc43982e30009 0x345444a4331910a 0x21a2187c30f01ee 0xc7c187436385de) (w 0x66c679430f90ae 0x36ac43a43659396 0x1f9c3a843d18816 0x49c23a8daf002e)) (q (w 0xed43bb80c70242 0x1a8427984f71a6e 0x77c14183d11b8e 0xc0c18082ef000a) (w 0x13c417786d904ae 0xc7c12bc30f09f2 0x13dc0cc89148507 0x155c6ed430389e6))) (q (q (w 0x18fc52d83230bce 0x1fa43dc81991afe 0x2184181840f0f02 0x1b2c38987150c02) (w 0x219435a836b1642 0x1b6412b828310a6 0x13c418082ef0d42 0xc3c27984f709f2)) (q (w 0x217c18f83308333 0x3de07b8d150332 0x1407b82df06c5 0x200207bc30102d6) (w 0x4fc07b4199843a 0xa0e176882a84af 0x11e2176c2e910f5 0x1a3a177cc710b1e)))) (q (q (q (w 0x1ac44f382a90fba 0x200407b43018d96 0x1e8462580e08607 0xa4c39181870ca2) (w 0x16cc24d887b0bd2 0x14a4236803b0606 0x222a01dc0f7000a 0xb9c68a82e90fa6)) (q (w 0xec25280f70b66 0x20aa01dc00506c6 0x19d401d40e182ee 0x95c1b1800505be) (w 0xb7c1738d148077 0x1600283630076 0x25544208e631105 0xee6b481031cba))) (q (q (w 0x208c4198e631049 0x20a201dcd690076 0xec09480f7900a 0xee0028d690296) (w 0x212401d811b05e9 0x195c31186368077 0x32f434282f10a8e 0x201443d41038502)) (q (w 0x146b4814b0076 0x22dc3ae885a8077 0x52e45c884710de 0x215c3908e651085) (w 0x2124002814b04af 0xbc600288908297 0xbdc39080e31005 0xec0a582f106de))))) (q (q (q (w 0x52e6ba8bf88077 0x219a07bc72101ed 0x35a2181c721100a 0x211c70c886f0296) (w 0x22600288b90112 0x17a40a5c72117c1 0xee044803b061f 0x210c3908e6f10ad)) (q (w 0x2c04178830f05e2 0x330c12b40898076 0xbc42748c6505e2 0xee01d8e7f04af) (w 0x31240b4822b125d 0xec59888951126 0x1c8404484e91086 0x13a463282f104ae))) (w 0x3b85e2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,139102515896407),(3,2393537277658033766501095275806724),(16,62871669684270893737582734),(26,8412530502476195242009),(29,9335137995265362165847),(30,76473081499814375340114007),(33,126457663250575),(44,1837530776884461600),(46,787368252549707210962902712374),(47,65287897906426778783719557),(53,7423676388583081296061343298338879),(55,66800826099900788803485832),(57,9408979023553701355727),(58,6980034645),(64,549707644132965457773498335366),(65,117110136283270),(70,69825297129531),(71,16979255381),(73,7674566190327542120583),(79,12953264168),(80,42540427881791579993033265004594593942),(83,414377896640176147),(84,15435898981),(89,117661972979867),(90,968371786755506323),(95,5192923329947298166853689141870640),(104,55528894382085),(108,1148557009375428660),(109,4353823444802960957447),(112,83569393803297),(122,1787976884513071108),(123,626470505961028399912664432664),(124,10268098612),(127,38387490341792246518718486),(129,348491185653889252292591276984804253753505),(130,2292159902540267756397898336829444),(133,999917329071923353),(142,38386973864500975383027733),(148,1139543211977121945),(149,238713322386694149),(151,864774697848930337),(152,1148557009375387829),(159,16108011625),(163,968378385771675814),(164,1819516376227176480),(165,1139543212715417813),(174,67102983767830900373586054),(182,98966247743509),(183,34155475169369098644021280),(186,436871705521192977),(188,626473226744648405331644784657),(195,76473450484245892672528553),(204,1148557009375510633),(215,1148557009375428821),(216,1049447026616762533),(220,33854018585804027250196524),(225,468430991934283783),(226,17531416839961858464342022),(228,727940178934492593807220351012),(230,1040433780048076967),(234,9076838540037728886919),(240,4685981960860659916841),(242,4353872999242873102374),(251,77380587606848379209392288),(252,191585238111957491811828058299113717161400205195091993),(254,77380587593330982787858601),(255,8597119579990615269518),(256,9445881518900375175340),(261,175375997321260),(266,29140145315846),(270,140204713058533),(272,633901773933556344464890044585),(282,531454995955310607),(288,314472437459597813033176735766),(289,633897844408075202315341512864),(290,4989925902356234620816319895117860),(294,572025879736934494),(296,5172633493308612027649046307143830),(305,12080291861),(307,2271852729299684337512623165022254),(315,9445872497403442266260),(316,106115355779241),(318,139103322153086),(319,633901773675207332047558541457),(321,12148088856),(322,131956832239721),(327,77380587593332631719485585),(338,11342651444),(342,1080943082923106385),(343,75566940623001156706558099),(353,36876591371245432970076199),(354,864726316451528728),(356,34088551759894),(360,1085494518219399313),(364,105014636109975),(373,34155733477830425617817632),(374,12148088896),(375,3874280177923510427670),(376,139103255044183),(382,15089828488003660734473),(384,23295503721384351144913669173697259072949094547625),(385,626470505961028400464366403638),(386,77380587539282839456882836),(390,9076897086833086128283),(419,1432213955031851062),(421,36876591384756232254799909),(422,38387564205356127059632169),(423,9335137998565105508516),(424,12953575596),(426,35667370430758769226604627),(430,1148557008569901247),(432,12819292332),(434,31435797993665150559920133),(436,140200551833772),(442,1085493417432424617),(445,10268180532),(449,9445872508951535820977),(460,35667481111223211886567503),(464,6612337908430164117279736797970438),(466,74357129229057803783684231),(474,224306412503116),(481,4612235519711716900941),(483,123617018910583425987698692),(495,122604070322238),(496,131957302001805),(504,38386973832974677137629204),(507,1153060607929049301),(509,9076770979996205965462),(529,123709689569425),(534,131956429430928),(535,1071984270166769830),(550,1157494381789184064),(551,191585146768107881388116116961636677443740715203944566),(561,9335065929974743072916),(563,9002984002601856114836),(572,51682885550102),(575,140754468831452),(579,999917878962077846),(582,126456656355462),(599,633902378470266636124620038356),(603,5071206585475893846513996392784055),(641,106113677393944),(662,508942495712141344),(665,9445881516150320717996),(688,10201243669),(689,36876591420795475506642981),(690,140754468757724),(692,1035953268822188056),(697,9445872497403442348204),(700,4353895502397200211990),(701,38388006931716396070641746),(705,1062977070777794724),(708,21103522817663573781386730943262277636),(710,29139474219027),(725,495452590638030889),(727,572019281996062790),(730,572025879535558743),(744,128108541542441),(754,9335097462319832473769),(776,572022031244574779),(779,38085258954455229361668140),(807,77380144857964065217847501),(816,69825297104947),(826,1474625),(853,4058752127208035762198),(864,68726725271643),(874,74357940935341591244529842),(880,9445872510601273245915),(883,9408812373322977894598),(885,35667149065308140458000406),(887,1153061705292841113),(890,572019280922157135),(895,69826371108926),(896,1139544861982818491),(901,9445881522749001294014),(903,1153061708313116862),(904,113260906021007),(918,213856219611140),(919,53332018872340),(920,216055242866692),(921,972895727079120967),(922,74357830281905344559308966),(923,213858904293420),(924,222652312633348),(925,3318039),(926,224851335888900),(927,7748447747163028619411),(928,885524789128048197636),(930,3252489),(931,3350793),(932,1004420927289540672),(933,1004372544080232510),(935,68725181653069),(937,3318031),(939,33853944789819433645621292),(941,3252503),(943,69825632911422),(944,3350807),(947,3350811),(949,3219749),(950,3252517),(952,3350821),(953,83023128215684),(956,3285287),(958,33853944789827131569438764),(959,216057927548972),(961,217707194990636),(962,216060075294796),(963,222105241501740),(964,224854020571180),(967,37480832969660160073408558),(968,31434395847454167855718408),(969,3837386691973973729321),(970,1139532216055480524),(975,3350847),(976,9445872508950864920789),(978,3219781),(979,3252549),(980,3318085),(982,76473450434700800018735264),(984,3252551),(985,3285319),(986,3318087),(988,222657145061452),(989,14757823148216879308818),(990,217709342736460),(991,15052948535398095282194),(992,819738700769837077),(993,224307217989731),(994,3689713644246086500356),(996,9076798002144061317270),(997,3318097),(999,216060880781411),(1004,1157557610485874752),(1005,3318111),(1009,563003286044188704),(1010,1148557009375387838),(1014,22542136057861),(1020,15301681193),(1021,1040457421158785193),(1023,8560329705973257527462),(1024,15436906601),(1026,77380587593328783764496565),(1027,117108257235078),(1028,2109620692289712716710386317246500),(1029,1153060609002873059),(1036,105564391800887),(1054,8560329707623531487365),(1063,77379997225459182223335584),(1073,9224227818652189425818),(1130,382835107532316694),(1131,572025880072405054),(1132,9335178533710396661980),(1133,67626139820100),(1134,563009333223923780),(1135,69825297276990),(1136,391848905400328212),(1137,1040451374381850759),(1138,391843406298685460),(1139,572024230469492798),(1141,1153061708313116883),(1142,508942496181723153),(1143,572017629976780822),(1145,531458844581601302),(1147,4686022498755535159343),(1148,9408839395470833500310),(1149,140202162692249),(1150,14905541230836763238432),(1151,12148088886),(1153,4353927054535982620742),(1154,1148557009576755393),(1155,8302025742199402438809),(1156,192970331111500),(1157,1153061709319930076),(1158,1148557007965921461),(1159,1148557009576796380),(1160,17114325164),(1161,119307280056404),(1162,508967237945262128),(1163,123709622001750),(1164,119307280056406),(1165,633901471665230462959920070780),(1166,1842018978516606982),(1167,572025880072536158),(1168,30240126828564),(1169,1108009217821393049),(1170,572017632124526614),(1171,53332018757657),(1172,4685981960860726591535),(1176,69827176546366),(1177,3172948079714691497988),(1178,105014165512240),(1179,5132068673492159736476835082797088),(1180,117108257234996),(1181,1153060609002873052),(1183,3320765255823988736044),(1184,1153060609606779061),(1186,990910129817165977),(1188,141304224555072),(1190,1153060609002799309),(1191,571992890495336480),(1192,9408852906269715611798),(1193,9297843613625530097688),(1195,633901772789241148365995319316),(1196,1013428677844189334),(1197,572022030372397118),(1198,1139534415481462938),(1199,77380587521269540660576461),(1200,46733808001044),(1201,9445881507353825247385),(1202,572019281996005438),(1204,572008835561537558),(1205,571992890495352870),(1206,33854018585810625662386222),(1207,9445881522749001547998),(1208,121510263562372),(1209,2140029502323630850052),(1210,623995533130310267332200071364),(1211,35667481111223211684913193),(1213,531458844581601318),(1214,17282032894600845644896264636416188452),(1215,468429892288651341),(1216,74357498236005668105797767),(1217,1153060609204125915),(1218,3837377660034230853670),(1219,69827377856604),(1220,54431530385428),(1221,76473634987712128990462130),(1222,73753035317191154599231620),(1223,53332018872373),(1224,29319956398883712532529156),(1225,633898146676441616215547707565),(1226,9445818464106941382829),(1227,140204578291884),(1228,4685909891719534927897),(1229,508960090515308561),(1230,218254266122244),(1231,414377898519330836),(1232,1153027619224346784),(1233,131956697178221),(1234,3579060193706555678737),(1235,238718270792957957),(1236,563017029335531597),(1237,81919790981188),(1238,125350030385157),(1239,35667370430758767011749926),(1240,563009333223923732),(1241,563007134804615245),(1242,382835108740366361),(1243,79172421296209),(1244,53332622876704),(1245,53332622934041),(1246,8194702601689527294289130144604180),(1247,108308070047826),(1248,247720521641435143),(1249,1148557009375518901),(1250,8560320698775009263749),(1251,563017031214735452),(1252,1148555359906676919),(1253,238708374114467845),(1254,9076770979996205498463),(1255,238708374114582547),(1257,100615448477828),(1258,53332153114644),(1259,139103053717710),(1260,9445800424966601416864),(1261,4649007398023202455628),(1262,968391031027835033),(1264,1067415241476603952),(1265,9002984003701568995476),(1266,16107995241),(1269,9445818464106941358256),(1270,563012082607079492),(1271,572024230469492830),(1272,68725181661204),(1273,74357239914028594649227462),(1274,972895730301067411),(1275,9408965501208202059959),(1276,79167588868105),(1278,4353927054535982620710),(1279,2761029),(1280,1144046262788087982),(1281,38387490413869084560539692),(1282,77380587593332631719747760),(1283,8781695141208258961583),(1284,38387748713329811161399358),(1285,9445746394417134698656),(1286,77380144799408473029337248),(1287,69827377741886),(1288,9076811516241478590614),(1289,15435898921),(1290,1153060609606951141),(1291,8892375604549394137252),(1292,9445872510601608790190),(1294,77380661434358720699834590),(1295,9445872500154570481824),(1296,130303671771268),(1297,131956697014313),(1298,4685981960860727042096),(1299,1080943079768596521),(1300,56631627399206),(1301,1139544861982818427),(1303,9408947495607329104049),(1305,131951059410985),(1306,1139534415213011092),(1307,68725181661237),(1308,9076870068535266418886),(1309,8855301925678172479529),(1310,138550679445558),(1311,77380661402831873436532908),(1312,138553900974145),(1313,2064449),(1314,3689754181594427990020),(1315,16106987561),(1316,9261364533069014925476),(1319,77380144799411771899838671),(1320,1153061709319733461),(1321,140204712927445),(1322,4169432557562009690129),(1323,633902378470253125874822340789),(1324,1819489987478298665),(1325,27112513582),(1326,3136320334185749331972),(1327,508960090381459488),(1329,31131979875570177766735876),(1331,106115355779217),(1332,1787959290313760772),(1333,9445881522749270032589),(1335,571992889958408224),(1336,1837530776884428881),(1337,35667149065325183895003177),(1338,572007736318550042),(1339,5192923330552647033852328840757431),(1340,4169459613798752714829),(1341,9261373529272213880982),(1342,572024230804594735),(1344,4686022498754461556768),(1345,4648867771589467684908),(1346,567488741649006636),(1347,463926292258414633),(1348,3173083187703512612868),(1349,4648863265240792809516),(1350,8892375605650314944687),(1351,348491185430750558095227751646494930632791),(1352,8117540287063797440645),(1353,74357461126318346468384831),(1354,563007134804648013),(1356,2361467000100808409132),(1357,3173083196499941277700),(1358,77378373691230085932556313),(1359,222652782518278),(1360,37480722248671019093557292),(1361,490942942623146004),(1362,1148557009375109293),(1364,69822679752751),(1365,633901773121827541580049457358),(1367,531458844581371923),(1368,53332421550148),(1369,69825498669088),(1370,572010485097603104),(1371,106106496385048),(1372,1004420926618452022),(1373,1153061709319692478),(1374,633902378470248625024578281678),(1376,106115690905654),(1378,391851654649405465),(1381,508960089911697440),(1383,140204712845505),(1384,13221855373),(1385,56631627014151),(1387,60480052568102),(1388,9408979023552426025150),(1389,1067415241476603984),(1391,11342651446),(1393,38387896309805347112812591),(1394,972895730905170070),(1395,9408965508355497582782),(1397,14967038078),(1398,609134207365628273693404889238),(1399,4132476041012858945552),(1400,73751559361460586662789268),(1401,12147228726),(1402,1153061708514320556),(1404,9445881516150925017278),(1405,108312969494662),(1406,1153027619291496608),(1407,1148555359436914863),(1408,12282404928),(1409,140203907358865),(1410,999917878962077719),(1411,468396903785209861),(1412,167679415926828),(1413,1153061707239112815),(1415,73753035317191154599231637),(1416,9003002018100078477460),(1417,38387232159441056772317225),(1419,3099395315889243996164),(1420,631425591586592153365460287678),(1421,9408979020803646873781),(1422,9408979023553701462238),(1423,4353900032388126400519),(1425,116561118470228),(1426,9076798001594171441302),(1427,6494042131851214160008),(1428,50583642480708),(1429,463926291654434857),(1430,9408979020803647135934),(1431,118209782145156),(1432,9335137992516583202942),(1433,4353679326866038972454),(1434,4353900032388327940143),(1437,972895723387936791),(1438,9408947495606255362220),(1439,9408974517205159870566),(1440,382828510462550021),(1441,486445391383175204),(1442,30528771529027799841030148),(1443,4095641094161963606038),(1444,17593863946245),(1445,1153054008711561361),(1446,77379185420048368298098742),(1447,1153060609002873019),(1448,1459212464192790532),(1451,1135029716073300092),(1452,860252403705200678),(1454,77380661380308928101482672),(1455,486445941273698372),(1456,53332488609824),(1457,1819489987276906528),(1458,1040433780786299047),(1459,68725987065921),(1461,6450120727607801106683782844825646),(1462,1148557008704381135),(1463,1824027674583752780),(1464,1783495277937418316),(1465,572024230267830327),(1466,122610177990860),(1467,14967038156),(1470,9076798001593969074199),(1471,9297978721614351212598),(1472,68726725247067),(1473,67103352950434537419497510),(1474,8523395679932774531204),(1475,9445881522748665798861),(1477,1026920227554115624),(1478,68725181661209),(1479,2398355982998862823446),(1480,292185285143143903719556767776),(1481,130307430326404),(1482,1468220762757849127),(1483,1643868844672458756),(1484,33853944789819434383802372),(1485,277331515718272872864790708293),(1486,68726255427661),(1487,4706088535477877643381044008779910),(1488,463906499438460975),(1489,4353895502396998729735),(1490,2089231806845254059076751080964100),(1491,761188611106349190),(1493,7674638256168252850309),(1494,1148538315999994054),(1495,454914145603756037),(1496,131407076188294),(1497,1013431426489106636),(1498,123709890928846),(1499,4169432591651031146543),(1500,53332622876737),(1501,1153060609606779093),(1502,1148550411634352305),(1505,3689691126247949647876),(1506,69826907979835),(1507,9335178535359664062637),(1508,572019282331623472),(1510,572022030170808375),(1511,73753367372096930460377261),(1512,9003096605238333579428),(1513,572025878461734974),(1515,508966138500735024),(1517,572019281391935567),(1518,9003002018649968648388),(1519,549711271242537766875483488391),(1520,1153060608667295957),(1521,69827377872958),(1522,52232909922324),(1524,68725181661252),(1525,34088551882774),(1526,75566940623003906559590578),(1527,9003002018649834406021),(1528,29139205824534),(1529,53329870921750),(1530,436884899660742676),(1532,1157564208629399648),(1533,9445881516150320775343),(1535,1148550411231920273),(1536,76473450434700800018350225),(1537,9003042531802677936261),(1538,9445881521099398504670),(1539,626473529050466816413817823404),(1540,9445881514501254799550),(1541,9445881516150522241214),(1542,8523368657784919343254),(1544,1153061708313141438),(1545,9445872500154369056921),(1548,9335065929974743187604),(1549,77379554490087314904318097),(1550,572025878461554743),(1551,9076798002144061571207),(1552,1080994217999245484),(1553,999917878962151559),(1554,9076838537839242788999),(1555,9335137996365948010660),(1556,1139543212782297220),(1558,4686035998007800373303),(1559,508960090515251217),(1560,70126220505415531538866201),(1561,139105066508434),(1562,35738289045521),(1563,1130525566757953671),(1565,572025879736934462),(1567,184665178586120209),(1568,1112516666678870180),(1569,9335178524913699397813),(1571,74357129233564152391417988),(1572,9445872508950931742894),(1573,9445872495206566863053),(1574,571992890495377430),(1575,9076798003793396162695),(1576,4169459613797343305769),(1577,77380144848956864620781744),(1578,633901772789241148365995319321),(1579,609136020754362200886062203014),(1580,563003285440184388),(1581,680108418610380838),(1582,9076798003793396162710),(1583,1108005919353659542),(1584,5132068673496107380244853864013857),(1585,58035117810536893215408182),(1586,1139543212245655772),(1587,7932955736241568268438),(1588,1148557009375502556),(1589,1153061699789250623),(1590,1139548161054703709),(1591,9445746397716005126337),(1592,423386197419933718),(1593,1144046262788145329),(1594,9408911461862038323398),(1595,1031444175731146949),(1596,38386715538020300621275180),(1597,567488741648990247),(1598,311996555573061459286505652246),(1599,970583076095590595141503926313),(1600,959366236768223379),(1601,119859586490514),(1602,73752924623204367514050724),(1604,27112415278),(1605,454893802491289620),(1606,8191286718314249896081),(1607,35735805804564),(1608,1040432131183337622),(1609,8301967182756507205777),(1610,9335097462319832539309),(1611,1148557009375518910),(1614,77380144799410672119685280),(1615,9261373532570748764310),(1616,631423777755100336306609701014),(1617,9261373532570816012438),(1618,572022030506639422),(1619,68725986951193),(1620,16980279383),(1621,13745237663752),(1622,131406002446470),(1623,2292152472784079615701248995540996),(1624,9445746396616225054880),(1626,114905475432480),(1627,30239925518358),(1628,34088551882790),(1629,121510263562405),(1631,46732935602212),(1633,15436415081),(1634,83572547723273),(1635,968379483134885942),(1636,38385793133245025526792196),(1637,463926290647785513),(1639,454892702778163205),(1640,9408979023553500029150),(1641,4353895502396998885398),(1642,2990417),(1643,140754468577477),(1644,531472589483352083),(1645,633893310382813301946463813784),(1646,468430989786751023),(1647,391843405828882440),(1648,77078356151936474907336882),(1649,1153060609002799277),(1650,9335083949870810767524),(1651,139103322218702),(1652,1135006620221620248),(1653,76472860084831300852383889),(1654,9445872508951670333652),(1655,309515236103133249538357248004),(1656,47832447107091),(1658,14315123789751604518916),(1659,423386197419933721),(1660,53332488618001),(1662,17047142519),(1663,14362787959),(1664,1085491219885859022),(1666,9408852905719624155286),(1667,508963937866604583),(1668,1139534415213011140),(1669,132506252427473),(1670,2515298598550983041090666382344268),(1671,688330328327469298499432153106),(1673,2292073234949162710815533139550214),(1674,1139537711398584407),(1675,382851053470777349),(1676,38386900045993434027507756),(1677,140204712927415),(1679,4169459613797410512944),(1680,1475820599486753849348),(1681,1153060609204166875),(1682,391835709717291015),(1683,35667370430758766541848598),(1685,999917878961954963),(1686,454892702778335252),(1687,17047535735),(1689,38387896309805347112812623),(1690,74357498236005668642668679),(1691,1783478785128718412),(1693,1139548707387482281),(1694,8117526774614708363397),(1695,391847256133115929),(1696,563003285440184340),(1697,572025878663061566),(1698,1148550411634647206),(1699,9076870068535266394247),(1701,463904850171043881),(1702,463901001410486280),(1703,314454301432251563378183651334),(1705,9445881521099197178046),(1707,8302034738402198470798),(1708,13745371881480),(1710,391843405828792327),(1711,633902378470293669817414828225),(1713,12953395254),(1714,28715308994614063085436932),(1715,217709544120398),(1717,53330676531248),(1718,4686004471159463534630),(1719,105009870544944),(1720,1139534415213011077),(1721,160949736523970923892253712390),(1723,292756517445337105),(1724,16107503721),(1726,46734747738132),(1727,436884902143983641),(1728,68726725238869),(1729,999917878962077849),(1730,35738289045529),(1731,8227819878902483312678),(1732,463904850170945558),(1733,2398315445652467793924),(1734,126457663250599),(1735,34156250045217882449068076),(1736,162179173105668),(1737,34156176249234388490338350),(1738,17114986961677228093904426061900455940),(1739,17531453733450004876681220),(1740,247715573369307155),(1741,68725584339012),(1742,3837377684775725506565),(1745,572022031244599355),(1746,32947065962167475334619174),(1747,3689691127350883926025),(1748,143617668984422448746939432964),(1750,15053106176229332729888),(1751,1842020078028251140),(1752,348491518001453015310457653596058035085337),(1753,13429788191944442781740),(1754,3320765255823988760622),(1755,117661570228375),(1756,508967238012370989),(1757,572022029969711126),(1758,423386199433338905),(1759,68725987065881),(1760,4686004449718382747689),(1763,62128917159968),(1765,30829748429675369062522886),(1766,1013431976379195575),(1767,1819524072808636460),(1768,563017029469773901),(1770,4538430527368699109414),(1771,4685981958661636603942),(1773,4353900032388126728239),(1774,391835709247488007),(1776,436896996301938708),(1777,14942254526617756942340),(1778,11342651456),(1779,508963938873499696),(1780,35667112099754152529567769),(1782,468412297619251205),(1783,35738289045525),(1786,9408979023552627589310),(1787,69827377872990),(1788,4353873005292334759986),(1789,4686036009552672604239),(1790,4058752127206894788649),(1791,572008833883758630),(1792,348491517758056674844917771386238482727081),(1795,69826371084375),(1798,77380661434359821083910369),(1800,1130507972356915350),(1801,2089311044680134223620899460161575),(1802,184661330094096391),(1803,76473561133181838197891236),(1805,9445881521098123124919),(1807,1148550411634647238),(1808,508967238012108845),(1809,626471413061252976014451916894),(1810,68726725247027),(1812,4169428057811008667684),(1813,1148557008100139191),(1814,722988418703555085364703068164),(1816,9408924972111030116527),(1817,1783455692431409196),(1818,75566940623001157109457074),(1819,3209981184398831304711),(1821,139103321440310),(1822,74357498236005667501957255),(1823,1035911484024725525),(1824,12953264180),(1825,15302197353),(1826,12952436760),(1827,382836208453361669),(1828,468400752277233669),(1829,1837538475210555468),(1830,37783285780997898615840806),(1831,508966138500735047),(1832,105565330522165),(1835,116562259910788),(1839,1572917),(1840,4295393304),(1845,1153060609606852828),(1846,19608344260406572436115033634510094340),(1848,77380144848951916751347888),(1850,77380661420846272550281435),(1852,35187996393496),(1853,3689754181594427990037),(1856,5192923326622752550260414891753620),(1857,1153061708514320577),(1858,77379554481078466382405785),(1859,9003096605238333579460),(1860,1148557009576796373),(1861,2854841153175340658760492253549316736810270880),(1862,9445872501804441993429),(1867,98530332310453589293457414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18f41de85d50dc1 0x125c2a984071896 0x20ac30181891d0a 0x35e4349889b112e) (w 0x82a044ca5309d2 0x1740db86c704ca 0x1766eb89ef017e 0x101c31e85d517c1)) (q (w 0x61402e84f10a9e 0x225c30188571bd2 0x1a4c52980891136 0x21ec2748d790d42) (w 0x210c178803b112a 0x33aa02ec2f11292 0x1bec51983330316 0x210c44d86031792))) (q (q (w 0x1af448686a1112e 0x13a46218be10baa 0x225401d82f100ba 0x2260c1854e80bb) (w 0xbc44a4805d10f5 0x17545e4889a80bb 0x225c1368be1121e 0x13a401d86931086)) (q (w 0x384a05fc05d05e2 0x16bc2cc8e071b46 0x180c0f085db0bb2 0x225c449889b0aae) (w 0xec6bc86a11086 0xbc405f871700ba 0x1bd410f8aa083c3 0x381c5e48c51078a)))) (q (q (q (w 0x225c44d860304da 0x1c5c0f0855f1086 0xec6bc86d9017e 0x296a01dc05d05e2) (w 0xec44a405d953e 0x1f1c47684148077 0x17643dc87851b9e 0x2fe31f86410bb6)) (q (w 0x221a0f0c7251825 0x44c16d4257951e 0xbc40f0887a861f 0xba442b41e19056) (w 0x2a7469d8bba8663 0xd8e6b1872509d2 0xcc21e8c2dd10ad 0xb0a1b1c2f106c6))) (q (q (w 0xea161c8ef0de6 0x78643d81e106c6 0x226a1b1c47511dd 0xd8c4b243e58676) (w 0x226c44b86030b5e 0x7840948a5307ca 0x11d42cb436385e2 0x1bec37f83e58cc6)) (q (w 0x231c301833b11de 0xd8c0948a531186 0x20ac0f082f10d42 0xfce39083f686c7) (w 0x7146c982691791 0xe644fe8e070736 0xcdc30186a10b5e 0x2b7c41541c5867a))))) (q (q (q (q (w 0x15a21b1c03b06c6 0xbc41b182850252 0x275c0fc8db08253 0x1a4c5fc88bf14a2) (w 0x7e600288b706de 0xcec5628b4711dd 0xe6c6b9436381e6 0xcdc1fbc9fd1206)) (q (w 0x2b4c6b9440b867a 0xfda208c59508f2 0xfde19e83370dee 0x21bc16f831f10b5) (w 0x25ca235c363087b 0x183c18e8ad301da 0x11be37f808d12d2 0x198423780cb199d))) (q (q (w 0x1423581f888df 0x78401d827d03f3 0xc74664446b8252 0x362a239c47b0876) (w 0x166c1cd847301da 0xd8c350840b0822 0x102e19e83370aae 0xfdc205837306c9)) (q (w 0xd962ab83630d42 0xae433784710241 0x1b9440486bd056e 0x1a841bc8b350622) (w 0xfcc1de43738aae 0x5943d6854f0842 0x13c427f84fd06e6 0x1c84274869308de)))) (q (q (q (w 0x23fc42b436586ca 0xd8c0ef836506e7 0x4a40f081f908d6 0x7e640088930076) (w 0x70c1b2c05d191d 0x155c5db81c381e6 0x9f400288bb087a 0xec0f081f9050a)) (q (w 0xb7c43043f38252 0x3a2446343f790ea 0x1434983f3116e 0x77c0e2889687e7) (w 0x2cd468941c586c6 0x27f4308839b017e 0x180c1cc85af1c0e 0x1a8418f81c507ee))) (q (q (w 0x2fe1b181df000a 0x21720e2c31f03c1 0xd8c05f81c51716 0x4a40fc828507e6) (w 0x2fe01d81df03c2 0x4a6274822111b1 0x16720e2c27d05e1 0xea0f0c6ab058e)) (q (w 0x4a20fcc82b1bca 0xf944b241298e42 0x313444b860311ce 0x71456f86a10676) (w 0x2fc178812903f2 0x22420e2c82b0076 0xa920fcc13f0252 0x2fc00281f9038a)))))) (q (q (q (q (q (w 0x7f20e2c82b0076 0x4a444b41f998a6 0x164c1aa82c283fb 0x7f430181e1124a) (w 0x3cc14d8d3f059e 0x786178827d0d42 0x7860f08d6310f5 0x2b1435586f708f1)) (q (w 0xcc443d41fd81e6 0xec05f81c503c2 0x2fc1788129027e 0x88618f81e18076) (w 0x1a8469381c10385 0x181c0e1427d81e6 0xbc4094889704fa 0xdca0e1c2f11c76))) (q (q (w 0x2fc11081c306c6 0x4fc0e281e10076 0xec05f82f10252 0x38dc1b2403b912a) (w 0x2d8c4e08a9e817f 0x70e0798169191e 0xf20e2c33b1861 0xbc401ec03b000a)) (q (w 0x38c01682be83c3 0x1ba2110c9070d1a 0x118c34982211726 0x241c342849701c6) (w 0x88617881e109d2 0x9f61788b3103c1 0x310c140810306f9 0xccc43d872109d2)))) (q (q (q (w 0x312401d827d1862 0x88407b84e90e42 0x338c74081e105e2 0x78417884e90e42) (w 0x3dc580830281ef 0x206207bc1e105e2 0x3dc081c36f0442 0xa06110882a84fb)) (q (w 0x1c84274869314ed 0x1c8437242858d72 0x11a40d88af08587 0x1a4c14282c30d0a) (w 0xdbc434803b19c6 0x88439080f704fa 0x3de0f082f109d2 0x21ec17887211009))) (q (q (w 0x3a0d8c10303c2 0x1b342f785b111c6 0x74c372847f0aca 0x21a435c8c490c3a) (w 0x3dc06e80e50362 0x13a401d86930e42 0x11a207bc2f103c2 0x89434285fd19ae)) (q (w 0x1c9413b8c4308fe 0x78443d84e90d26 0x3a2a0d8c0f705e2 0x8964d081d506b6) (w 0xb64020851502b5 0x27642fd844f077a 0x3c28182250ae6 0x1c942b2847f121a))))) (q (q (q (q (w 0x89662186cd0cf6 0x1bdc2d481b318e1 0x94c1db863f18e6 0xccc0b2837d0486) (w 0x8940798c3111ca 0x19ec61985d51136 0x310c12b847f0aca 0x1a843498725121a)) (q (w 0x884274803b000a 0x37405b85d305e2 0x6c443d81e101ca 0x160f08af301ee) (w 0xbc471d81038206 0x29bc4be81ee8363 0x5a413683230626 0x210c578818f112e))) (q (q (w 0x1a4c08182810362 0x8840f0803b0b16 0x40e002836f01ee 0x323c4de87ed1bc5) (w 0x1ae415381d702d2 0x23844348897001e 0x39441588431bba 0x1408180b701ba)) (q (w 0x8840f0803b01ee 0x3de0eb830e800b 0x782081c20f1891 0x2eea0d8c00505da) (w 0x15ca110c72109d2 0x88433d86830e6a 0x338c08181cd0b9a 0xbc401d872109d2)))) (q (q (q (w 0x736002810383c2 0x886002828303c1 0x2fa0e6c1cd112d 0xce405fc0f302d2) (w 0x323c12e8dee844b 0x6c40e680bf044a 0x78447f822101e6 0x40c4f24005800a)) (q (w 0xafa002c0051c86 0xc0205fc6e90afa 0xe442c341038d26 0xef40ea85728363) (w 0x3942fa85f7001e 0x11fc33d86cd01ba 0x21ec3928c43060a 0xec002855b007a))) (q (q (w 0x2fa0e6c2f109d2 0x241c23186850d1a 0x13a4349849701c6 0x6c60d681b0817f) (w 0x225c44d826d129d 0x1a4c0b48c65121e 0x2fc415884309d2 0x6a40d6824483ab)) (q (w 0x2a4a110c2a7031e 0x323c007837901d2 0x2dc06e80e502d2 0x225c136822115e2) (w 0x1ae41538c651af2 0x210c41581d510d2 0x7341b7803d017e 0x13a4002803b0d26))))))) (q (q (q (q (q (q (w 0x7444c0403d85e2 0x110c220800f18ee 0x156c60c84630cfe 0x125c07185cb107a) (w 0x20ac0e28372817f 0xba415a887b017e 0x6942c081031136 0x179417881290d26)) (q (w 0xf40f087fb0b96 0x1601d80050ab6 0x92c2d283fd0c59 0x1c3c3428e11091e) (w 0x84201dc6b50e1a 0x1b4c54685a71326 0x2ef46a986830da2 0xf61ac871d0c32))) (q (q (w 0x2fe21f84910909 0x123a071c61b1471 0x6d46d44103875a 0x7361e585e28253) (w 0x7562eb85c30c7d 0x16a42d3804903b1 0x88638b8abc83c3 0x23c112c0051119)) (q (w 0x53c244888e848b 0x348c33886770976 0x138c2a686cd048a 0x92e34885fc848b) (w 0x95e43e800510fd 0x223c12280050931 0x9f66488d8c84ef 0x91413b84911119)))) (q (q (q (w 0x9de12285291226 0x9dc04789170489 0xa0e01781268503 0xa0422584990489) (w 0xd5c121428584ee 0x11fc2f8887b030a 0x39ac27183b90cea 0x138c36689410422)) (q (w 0xa16142895d0272 0x45c247827d05b5 0x19e433b867106ce 0x9246ab82f884fb) (w 0x72e1b382db0396 0x9f40e5814f19b5 0x19dc33c86950976 0x138c36683bb0ce2))) (q (q (w 0xa1414082770896 0x53e27186cd0dca 0x210a0e5c04905b5 0x53a13ec817187e) (w 0x386a0a7c7250a0e 0x142c66d42818a12 0xa1627187250896 0xa1413bc50b04ed)) (q (w 0x6140a7872505ca 0x22b42e28c54829f 0xa1642c882f108a 0xa1439284911d19) (w 0xb74446872509d2 0x34ac6234285844a 0x12446b88aab0a1a 0x53c44786bb087e))))) (q (q (q (q (w 0x894142888d0e4a 0x375437d428585c6 0xb1e1fe86548587 0xa1416cc08f111d) (w 0xbb60cb899e85d3 0x210c44980c910ae 0x208c176883285e3 0xb74178882502da)) (q (w 0xbb625e82e3050a 0xb740b6895710ad 0xb8c1428e4305da 0xb8c42188930e4a) (w 0x156c5b285b085db 0x49c662884285e3 0xd5c08b80a08603 0xbb41748725030a))) (q (q (w 0x48c54d81f28143 0xef2181c2530582 0xdf41818cc51926 0x267c0ca8453086e) (w 0x1c94421811706ae 0x13ac25e82e9029e 0xb8c16e80a102da 0x2861e88285011e)) (q (w 0x1c946bc8ced1985 0x5940c58300829f 0x5b40a7882b0142 0xb8c22582ed05ba) (w 0xb6444e40a1850a 0xb94050414f9952 0x5b63598cd08143 0x334a142c3f50779)))) (q (q (q (w 0x360a174c29b0d5a 0x6243928551050a 0xbb624a84eb09c6 0x13ac176850d0779) (w 0xa6c65b42ed89c6 0xbb4288854c8603 0xbb639284950312 0xef2181c50d1835)) (q (w 0x141c122430589c6 0xc3e33d8a7a848b 0xd56193832f1509 0xd6e27d86090dfd) (w 0xd8e31283a318e9 0xd9619283150f05 0xd9e359850f1be9 0x484093802f1689))) (q (q (w 0x1b2c3944373975e 0x2621ccc47f0dd2 0x1246a240998316 0x139c23040499c3e) (w 0xe6e34b83bd18ee 0x1a1435e83df0911 0x6452e43df8cf6 0x49c22b8453005e)) (q (w 0xcc2cd43e58242 0xce56981250062 0x97612d825d15dd 0x494150803112e5) (w 0x2e3c16682c91692 0x21aa1f9c6a3155e 0x21fa1fbc86d011e 0x95e12b840b80ea)))))) (q (q (q (q (q (w 0x10463c487f10bcd 0x227a21ec40f14f1 0xef2227c08f000a 0x7943bf44638a32) (w 0xe7452e87af03cb 0x2d0c10c81ee88d7 0xa843bf41938326 0x185458f87f5059e)) (q (w 0x11ae03a86a308d6 0x14021a7c5e9069d 0x143c0b6446f9212 0x11c619d88ee82db) (w 0x1a239c5f50b0d 0x1e14d80c301ae 0x1acc1ff84031941 0x10dc229440382c2))) (q (q (w 0x5741ff815a88eb 0x187c081415b890e 0x1acc386870f0d0a 0x11de1fa83ac82bb) (w 0x184224dcb0904e5 0xf9c1f244a5867e 0x165a256c9b90a76 0x267a281c599172a)) (q (w 0x13045c04527899e 0x14be26689b08a57 0x282a29bc50f1421 0xf4c2a64547830a) (w 0xc6018812287a7 0x156624a810712b1 0x1596153869519c1 0x15a605e80cd0e71)))) (q (q (q (w 0x271a2b9c0c90245 0xd322c7c4cd0d7e 0x2b8c49f434d8b7a 0x1374264831b065e) (w 0x164e2838c1e8993 0x1b443698e0118e9 0x301430c85cd0d06 0x12e41de45a38e36)) (q (w 0x16be2ad83a30d1e 0xb7c0d682dd15e1 0x3204221830c8b87 0x176e3688e348ba7) (w 0x1afc4c38d330991 0x376c5c844c98bae 0x133446945e58aae 0x134429d45fd811e))) (q (q (w 0x38e1d180e28c27 0x38a2311c5eb0afd 0x454007462b84da 0x10042434637821e) (w 0x1414298465187fa 0x1adc1d189f28a0b 0x139e2738c9c8caf 0x14ec29a83e7082d)) (q (w 0x198663e82cc8cbb 0x119233ac50718b9 0x19e634d844301ba 0x14ea33fc71b16b9) (w 0x122a355c4cd0e9e 0x1094502448b8202 0x1b26087800e884b 0x342a31bc6371709))))) (q (q (q (q (w 0x15362a685530a0e 0x2eca021c3ff0085 0x12442a68a0d09ce 0x139e393818507ff) (w 0x38a2a6c2a10251 0x17ac74340e38d6e 0x2fbc3b9455398ee 0x138433a859308ca)) (q (w 0x1a5c21f86570736 0x313c1d644e18d6e 0x1aec24746db975a 0x1241d546e1822e) (w 0x4a416746f59c3e 0x301239ac66d086e 0x23ac37347438e3a 0x2dca1fcc3f907ea))) (q (q (w 0x2c7c5d146e78676 0x1ba432286e48e9b 0xe0e39183828ea3 0xd76359835d0e15) (w 0x1c2e38c86b31abd 0x1d562288e7b08a5 0x8821aec71906b9 0x1acc58e42218a1e)) (q (w 0x1d9630f851f0ebb 0x1bf2071c5c901c5 0x2974228406b80d6 0x1c743184773819a) (w 0x2cf2318c6530cb2 0xea460647778d66 0x1e161c58b768f03 0x1adc24447ad88c2)))) (q (q (q (w 0x2d609a80b48f8f 0xd0a09ac21b0ae9 0x8ec5e2893f064a 0x1e7435f86fd123e) (w 0x85c1bc45758f72 0x5dc19d83f30fa3 0x1a5c1c88b108fa7 0x1f8638e8af88fbb)) (q (w 0xe923f3c715170d 0x37545b943a5822a 0x1fae356833b0c06 0xe4a3f7c24f0c5d) (w 0x24821edc02907b6 0x1fce4e580cb002e 0x263216ac2d50e7d 0x1cfe34c855b0352))) (q (q (w 0x281c127c24f05b5 0x1ffa3fbc6b903a6 0x111c006855b195a 0x1a642ad84b69007) (w 0x110e22384430d0a 0x110c16988030b51 0xeaa169c55b0d72 0x16a416d83fd0222)) (q (w 0x1a3c184800d0ffe 0x1ae42ad82a705a6 0xaf458744438d32 0xc3422182d501ba) (w 0x1a642ad86b905a6 0xafc06e873e85a7 0xa9c0e982110352 0x2e169800b0d32)))))))) (q (q (q (q (q (q (q (w 0x1c142c085ed0fdd 0xb6c3478211057a 0xa9c05580af0fee 0x1ffc1fe82d30d32) (w 0x1ae42ad800b0b52 0x2be0d482be8017 0x4343fb42d58d32 0xb4c00582d50422)) (q (w 0x2c3c15f400b854e 0x25c42bf42d3835a 0x18bc2f48c070ea2 0x16a402383a70fee) (w 0xa9c35c81d70ffe 0x3c2ad8c950d32 0x16d444843a78016 0xc94355893e8887))) (q (q (w 0xcdc19e84f509f6 0x22ac0bb8be30fc6 0x110c417889d10fe 0x110e44d82e105ba) (w 0xa9c2ad82d3074d 0x4741f843a78d32 0x222445e84f919d2 0xe9c46988a71166)) (q (w 0x47616082dd0886 0x16a40eb82d3001d 0x1a64153855b0d72 0x2cc43143f18016) (w 0x3384365862706d2 0xa9c2ad8c95074e 0xe4a059c3f10d32 0x17fc4ba8581035a)))) (q (q (q (w 0x265c34784490772 0x1a64153855b0d72 0xfc430c80b30016 0x6a458782d48167) (w 0xe9e34c82a70ab6 0x15fc32286470a91 0x12d425883b90726 0x474184868f0892)) (q (w 0x280417082db0932 0x1ae40eb87ff008e 0x2c34c82a70ab6 0x2c00783f10c02) (w 0xb4c1d380b30422 0x2ce34c82a70ab6 0x18a43fb8db70ffd 0xa9c2ad80b303a6))) (q (q (w 0x1a645e740b387e2 0x31dc31183bc823b 0xb6c184868f0882 0xa9c2d283ab008e) (w 0x2a3408e82110d32 0x186c35c80b30ab6 0xe9e0d6800e85a7 0x271400743ab83ae)) (q (w 0xeae0eb83ab07e3 0x156c00582d30b5a 0xfc2169c6b90166 0x16a21f8c00f035a) (w 0x2cc005855b0756 0x11642c243ab8d72 0xda434781a905aa 0x1fdc16d8a010e0a))))) (q (q (q (q (w 0xfc40eb87ff008e 0x2c34c82a70ab6 0xb4c1d586b90166 0xea471e40b38756) (w 0x2bec15f42d38d72 0xae34c800f0056 0xa9c01583a70b09 0x2cc169800b0d32)) (q (w 0xda436b400b8ab6 0xee418485f90bea 0x2c2e488968057 0xb4e222898a8167) (w 0x6b41de838f08e5 0x9b46c243098d32 0xccc415884310f6 0x44416e82e118ce))) (q (q (w 0x1ae41698309001e 0x172c34c82a70ab6 0xe8c1d4800b0b42 0x290c43d40b38166) (w 0x2cc1dcc2dd0757 0xfc603a888e8167 0x2234059800b0b66 0xb6c02389d28167)) (q (w 0xa9c0d681a906c2 0x110e0028a428883 0x161a224c88f0166 0x112443d44418882) (w 0xf741de444985ba 0x1a643ee81b10966 0xe2c015844087bb 0x4446408c670b5e)))) (q (q (q (w 0x20c34783dd001e 0x11241d483a3087e 0x156c35c85a10166 0xae0058699054e) (w 0x11a427685230dad 0x2dd425c843f0716 0x32042e9848f0972 0x10fc347802b0222)) (q (w 0x1a6435c855b054e 0xea634c8c028167 0x319c20087030fdd 0x4640eb848f0b62) (w 0x3941d443dd8d72 0x3c06e80b28753 0x10fc34783dd0752 0x1a64153855b0d72))) (q (q (w 0x2ce015800b0b92 0x84417881d3049d 0x93e01582a70d72 0x37415385d3015e) (w 0x4342ad86b90d32 0x4361d382be815f 0x43407bc6b901ed 0x43634c80af054e)) (q (w 0xbc634c81a91909 0xe9e317836901ed 0xe2c17883610219 0x83c1d3410d8ab6) (w 0x44c12743a7854e 0x3c0eb85b1074e 0x172435c810d01ca 0xedc057802b0016)))))) (q (q (q (q (q (w 0x4362ad838b05e2 0x18943828e350779 0x95c4448be31116 0x1fba089c3330c02) (w 0x234a1d3c3bd0bb6 0xea645a8005064e 0xea61d48be31131 0xea41eec005111d)) (q (w 0xb7408983a70c4a 0x16cc34c82a70666 0x16c4300810d0b92 0xac2ad86b903ae) (w 0xa9c07b800b0166 0x39417085c28167 0x2bc34c80b3001e 0x32a408b888e815f))) (q (q (w 0x20b4047882e8167 0xee405780b281ef 0x4361f8888c8167 0x93c1de8cd705e1) (w 0x1274367853f0a1a 0x111c4fa868f091e 0x2cc170810d05a6 0x2c2d9802b015e)) (q (w 0x156c15386990772 0x1fbc16d41138d72 0xc2400781d70b62 0x2bc059810d05a6) (w 0x2c2d985c90056 0x156c15386990772 0x385a127c1130d72 0x1ba21d3c6990352)))) (q (q (q (w 0xd821d4c6e30a86 0x167c16d83a90bee 0x1ae42478685054e 0x434127850d090e) (w 0x1a6405783b90166 0x100600585b30056 0x33140f98a271475 0x1ec20e80948883)) (q (w 0x112422088428893 0xafc14b80270046 0x3c1d481ad0bee 0x16c40d981d303ae) (w 0x123c24386850802 0x2cc170810d0a1a 0x172c01580af05ba 0xee400585b30b92))) (q (q (w 0x1ae42ad82a70d32 0x2502013c24f0226 0x1ca424e830f09de 0xb4c12783b7004e) (w 0xb7405982e1021a 0x16cc2e4802b015e 0xa9c34c83b90016 0xb6a013c6b90ab6)) (q (w 0x3c0eb85b10e0e 0x434169851f0612 0x16cc01580af0166 0xa9c34c83b90016) (w 0x9c08986b90ab6 0xc2407382d483a7 0x12741b38b6d06d2 0x44c01381d3090e))))) (q (q (q (q (w 0x2cc170810d05a6 0x16cc01580af0772 0x1ae415386990016 0x31dc2bf400b8ab6) (w 0xae1968898804f 0xc0a013c697004d 0x31c65540af8316 0x44e2fd847e8167)) (q (w 0x17a47438cbb069d 0x75e333896a83a7 0x14da127c69717d9 0x1dcc22b42978d66) (w 0x2f4c11d891e85a7 0xc0e38e8e8285b7 0x2d2187c5111b99 0x60c64940b58562))) (q (q (w 0x6c634c81b08563 0x2f32140c6d10501 0x11142c943698d52 0xee6223848a8753) (w 0xfe2200c6a90949 0x1c5452b43f98a3e 0x11263918a188883 0xf206dc6af01b5)) (q (w 0x1494201403d8d6a 0x11662df8dfc8807 0x64a1e3c6af078d 0x1a9450441938b72) (w 0x11ce34a8e0c88d3 0x349a05dc0bb0b19 0xce45c7448b8d5a 0x12c6356874c894b)))) (q (q (q (w 0x1322120c5bd0481 0x97413344b38b82 0xce2db803284bb 0x2fa2133c17105d5) (w 0x9ac61a42eb8866 0x36045cd8b28896b 0x12de21983b1098a 0x194c2d4823f03c1)) (q (w 0x1c6c3688e7483c3 0x13266e887548973 0x360425b85671651 0x1d5225bc075098a) (w 0x8fc2d445258af6 0x14de3588683132e 0x186425c8d0b1329 0x1c3229fc71b0b66))) (q (q (w 0x80c0ee848d05ae 0xef401286d10a12 0x106c21083930012 0x17b41ba81a30cb2) (w 0x14fc66188010512 0x77638d85b3041a 0x77438d85170a65 0x265a101c44b00ea)) (q (w 0x30143878e431c62 0xa2638d86190b46 0x145c38d89110e1d 0xb5e03a844b03ba) (w 0x1d422581dd1221 0x69465f885686eb 0x2004661848d831e 0x774144820310d2))))))) (q (q (q (q (q (q (w 0x14fe03a85170896 0x943248009173d 0x14fc62085810726 0xdd451f86710cfa) (w 0x330c101871b0b66 0x77428b82891002 0xb5c31080750896 0x15240bf849885af)) (q (w 0x1c6c210846d0a9e 0xdd6225851705ae 0xdd41eb848d0b05 0x200443482d70bd6) (w 0x80c28b82891986 0x1d42d9844b03ba 0x215c51b889883bb 0x4fc04784330ff6))) (q (q (w 0x1d40ee8d7913ca 0x23c175889883bb 0x1fea0eec1dd06fe 0x35e41968857137e) (w 0x226426d813f13ca 0x80e2198075011e 0x215a144c08f1131 0xbae43482d78016)) (q (w 0x1ff403584fd0769 0x12dc26d852480d7 0x1afc6e882030c66 0x22640ee889b1bf6) (w 0x1a84219808f00ea 0x1ae725806a83bb 0x80e456808f1141 0x1aec00681110205)))) (q (q (q (w 0x44659981ee8207 0x8ec31a83e90371 0x283c6fb85311406 0x1236084800e86eb) (w 0x1c8c2f48a491429 0x143c60f44998d22 0x395c0f044fd8d66 0x156c35b81ad034a)) (q (w 0x1a642e48e8717a2 0x154066812283c3 0x14441e98a0a8a4b 0x23c00288a287a7) (w 0x150e5f2846e8a7f 0x37da29fc53f115d 0x7e22b3c3eb07da 0x16cc2f481870e46))) (q (q (w 0x4fc66182931002 0x7e61fc8550830f 0x9c60b98271129d 0x1faa2a8c627132d) (w 0x28922bdc5bd0376 0x6ec375457f8b7a 0x24922c6c69f0b7e 0x3cc0fe84f90b2a)) (q (w 0x1b4428e870c83fb 0x85610a89208a3b 0x1cf42c9cd3700b1 0xe5c5c1459f933a) (w 0x111c4a845a19626 0x36622d1c4950202 0x1fb45b18739153e 0xd6c13345a582d2))))) (q (q (q (q (w 0x1e2c093805304ea 0x296c39b8739153e 0x3ac4a7895b1552 0x1f4c189832301de) (w 0x169419d86a302ee 0x2d7a133c7d301de 0x1d8468745a58b6e 0x10d421b83b518f2)) (q (w 0xbf409345ad8cda 0x29c430942fd8242 0x36b427b84f3076a 0x29d409e853489e7) (w 0xb6a09ec4f90982 0xd7c3f042db89f2 0x16be29187088983 0x37ea259c69d0965))) (q (q (w 0x50409245b98d4e 0xed42f18d808b87 0x1a445e345d38fe2 0xa0638f82808bb7) (w 0x1caa01dc1170075 0xf6c11445ed8d96 0x17fe27c8b668bf7 0x134429883c50db9)) (q (w 0xb3c5be859a8c27 0x188e33684310cd2 0xe22322c3390e6d 0x2ca45f28647803a) (w 0xd943c487a714e2 0x2b2c29a853b064a 0xc0c37a467d8a5a 0xbbc0fe8c708607)))) (q (q (q (w 0xbbe2f5865283fb 0x1682113c2271441 0x168619d81bb0b7e 0x18f432082190935) (w 0x3fe07980fe8433 0x1be419483e918f1 0x199421a83c111be 0x1a7406a898f08ae)) (q (w 0x4421f4c4cf0a62 0x5a41b94111836a 0x194e64b88ae8937 0x2dca36bc3eb0b2d) (w 0x75e19d81bb03ae 0x7c237ac0051131 0x3ac5d241f1823e 0x156c2e4811c8df3))) (q (q (w 0x1c160dd848a8e07 0x1c32145c28b06f9 0x257a383c6b10da2 0x23dc3be47298e42) (w 0x235c37d83ef127e 0x215c00588828e7b 0x42608487808017 0x115a2a6c2a30a99)) (q (w 0x29a45b841cd839a 0x353c0f889208e7f 0xba419f80eb01de 0x7c60dd86a312f6) (w 0x183c0e08cdd0479 0x29a2174c341046a 0x2aa411e474d8fe6 0x1404788a4847b)))))) (q (q (q (q (q (w 0x11e62b384788ea3 0x2e623aac3cb1731 0x26c422b801f0ad6 0x2e44c847739242) (w 0xf040778d648f03 0x49c21b84350032 0x249c4dc81210a76 0x5ac26780c90e5e)) (q (w 0x1e9e1f3853a8e5f 0x19721b9cb6106e5 0x148437047d38d56 0x14ce28785328fbb) (w 0x22ba3f1c32d1071 0x228a3f5c6a10d3e 0x2623f7c8af03ba 0x2840154295852a))) (q (q (w 0x1fee16e88570fef 0x31c1718b4b04f9 0xb7442b882b0e46 0x2244415835702d6) (w 0xd5e34b8b1085bb 0x225c17282dd0055 0x178a16ec3d10ff6 0x105e1e2841719aa)) (q (w 0x4f44c3861306e9 0x135435f832f0636 0xdd622788aa827b 0xdca3fec0fd0245) (w 0x32d432a4373899e 0x200e1c783bc8fff 0x23f2284c5090e0d 0xbf4279470796de)))) (q (q (q (w 0xd601a885685fb 0x13ce44c8d15111d 0x10be30d83a3085d 0x186e15580dd057d) (w 0xb341658037000d 0x153416440078536 0x1894604454d859a 0x12362468b84900b)) (q (w 0x40624681011709 0x1ba2246c10715c9 0x21fa404c6cd09ca 0x147c4b7480d864e) (w 0x2abc4ce480f8c4a 0x2056336896a9023 0xb342a685df1c49 0xb4e5e182d2859b))) (q (q (w 0x24121b9c16b06e5 0x197c39a481993ae 0x206e31d81f28e6b 0x316240ec5111159) (w 0x6ec31548218866 0x191619a86448c57 0x92e23f824b0dc9 0x115a230cc7708c1)) (q (w 0x108439448238ad6 0x80629182008e53 0x1b6a02fc17b00bd 0x215a36dc3bb0a32) (w 0x19cc52442ab8556 0x154e34b8552904b 0x215a41ec72319c5 0xad415941a18342))))) (q (q (q (q (w 0xafe15f88568567 0x215a06ec0dd10ad 0x39442b40df81be 0xaf615e885681cb) (w 0x215a34ac69510ad 0x1a6442b469b8d36 0xb7e16f88568d33 0x215a170c2e110ad)) (q (w 0xaa442b42a7854e 0x6960d288568553 0x215a0d4c1a910ad 0xad417c41ad835a) (w 0xbd615a82f485f3 0x215a179c2b505e5 0x2c6c42b483f93ba 0x211655288569083))) (q (q (w 0x215a098c13110ad 0x250442b4847921a 0x212e54888569093 0x215a426c94510ad) (w 0x34f442b40838106 0x214e631885690a3 0x98a239c47310ad 0x270c42b4263856a)) (q (w 0x1106220885690ab 0x215a0d8c1b110ad 0x159442b46798cf2 0xbc617888568acb) (w 0x215a184c30910ad 0xb5442b411d823a 0xe9e1d3885685ab 0x215a0f0c1e110ad)))) (q (q (q (w 0xad4279461b8c36 0x13ce3818856856b 0x1c0e1c28961199d 0x5c22a866d1369) (w 0x4b42a748578032 0x3bc70a412d8a92 0x235c1f7846e8a93 0x1e4242cc6bf0df6)) (q (w 0x14962928055003e 0xa6c1678dc11b2d 0x216e06589a68f23 0x6444bd833f0f21) (w 0x29f46da4791832a 0x34cc31f86c105f6 0x1a741e1891f17c6 0x32c41de46c18d7e))) (q (q (w 0x1c3a42ec725143e 0x17b635887130bda 0x217e36982a90d1d 0x124421f869708c1) (w 0x196e32d8dd490c3 0x311a431c6b31649 0x10fc6b88c190156 0x124414b850f0d66)) (q (w 0x21961b78b228157 0x122a46bc26b129d 0x261a07fc1bb01fe 0x19ac3c9448b89ba) (w 0x146438444dd8596 0x3422384c6b30da2 0x52e0a58d711852 0x224446cc0a110d1))))))))) (q (q (q (q (q (q (q (q (w 0xcf41a0887b1132 0xfec33a8c7691c3 0x238e21f84911a12 0x2222472c2d70069) (w 0x143c0fc48e9865a 0x23b634e88f683f3 0x1dce4d88aa30ee5 0x10dc16784b11265)) (q (w 0x1ab426e44b18cda 0x2c2c6fe44dd8376 0x123a478c4dd0666 0xf2c2d648f5820e) (w 0x7d22d6c45308ae 0x8ec4bd48fd80a2 0x161a11bc6a3046e 0xca46cb48ff8352))) (q (q (w 0x104c67c4901862e 0x11e02381ca920f 0x3fe07985bf01fd 0xafa0e5c6130ae9) (w 0x2e42cf45758aee 0x4f627c813c8aef 0x8e03d802300dd 0xd0a037c71b1815)) (q (w 0x10e43cf847b01e6 0x1bea035c96d00d6 0x9a47104439846e 0x226213808884d3) (w 0x12e438d864f0779 0x1a327c5c90c32 0x1ebc2814007819e 0x184437d877f0cc6)))) (q (q (q (w 0x10c0b0479f8d4a 0xd040df897a9213 0x25ec01b88f2837f 0xf040668a44806f) (w 0xafa479c45108a6 0x10cc264490d9356 0x2dc15f44c98512 0x35e06b87029227)) (q (w 0x1b8a09ac21f0269 0x1a542fb81a9104a 0x59c40b470386a2 0x13ac4a6427d84fa) (w 0x13a40c28cb0922f 0x12441ee491f8e4a 0x53a48fc91f124b 0x53e415891f05da))) (q (q (w 0xf6c0fd82270b05 0x25c04c81ff1756 0xbd420e807b0522 0x31e401b4097830a) (w 0x25c4498b450702 0x114c40b801f086a 0xb040a1816708ae 0x248410d811b07c6)) (q (w 0x33c3518acf1136 0x247c44682d9029e 0x16246b38b44812f 0xbc42b80eb14d2) (w 0xc5c04b812717e2 0x248410d8acf1136 0x33c16c83e30536 0x25e0a7891f111a))))) (q (q (q (q (w 0xef204cc725122d 0x193457e414f84ee 0xc1441e847f0a9e 0x25c39281850a22) (w 0x1c9404c814f05b2 0x44c57e4099812e 0x1b3c17a83bd04f2 0xb040c286e504ee)) (q (w 0x13a422580970e4a 0xfc5d341138d26 0x5540ab848f0122 0x299c22283e10486) (w 0x162201fc1370272 0xfc17a41378fe6 0x19c40c2854f0856 0x11fc12586e50bee))) (q (q (w 0x138c283895d0d9a 0x25c39282c1077a 0x207463741398132 0x13ac23f85f507aa) (w 0x4e623687250272 0x556275884f08fd 0x153c338803f0855 0x138c4ae898308fe)) (q (w 0x6142888155077a 0x157c69688430e4a 0x25c14d80cf0272 0x55201fc82b0132) (w 0xfc0a781850a22 0x223416c80970e4a 0x1b3442e403f8226 0x1c9434984970dca)))) (q (q (q (w 0xb64673888d0312 0xfe04b803f05da 0x249442e40979c82 0x1c9427488490d9a) (w 0x44e446803f030a 0x1c94122818510b9 0x33142b9882a8273 0xfd4421848701d2)) (q (w 0x44c01f85470662 0xef4057850d012e 0x1c9409c84eb048a 0x4e601f8330815f) (w 0xedc010807d0421 0x6a42fd83a68043 0x1a0c3678a670042 0x39a010c6950dc6))) (q (q (w 0x9f2011c0ad0046 0x2d1203ec82b0ac2 0x20ac2b08baf0a92 0x4e442180971126) (w 0x2b61f184bd0226 0xc2c01185750619 0xdf40af848114ce 0x1c0c03d80210562)) (q (w 0x114c1bf843100fa 0x14f42a284bd08ae 0x1a5422585610a82 0x25c01f80ad0e4a) (w 0xef409c80af0226 0x1f2010c4eb09c6 0xccc3a540238316 0x1f4211827f0a9e)))))) (q (q (q (q (q (w 0x1b3435e86950046 0x211c44d87251092 0xfc09c86a30042 0x44c16c8113012e) (w 0x642ec8b168043 0x10e2011c5710ade 0x346201fc3410d52 0x9341e18da3067a)) (q (w 0x1afc19286031876 0x180c32d88e680fb 0x2b616f8842812f 0x2be07580ef0e59) (w 0x22d2073cb7f10d5 0x285a089c8a9011e 0x13ba09cc3bd1006 0x21b20a7c3b70776))) (q (q (w 0x16a0aac0210142 0x29a0abc0fd0006 0x69442140a7897a 0x62616e886882bf) (w 0x22320d2c9b70559 0x6c0f641fb899e 0x7fe41082888037 0x1d2121c1dd1119)) (q (w 0x16fc03a424b8b8e 0x9de2dd8074849b 0x147c1b186830e85 0x9f629184c084f3) (w 0x16ba13fc2fb0c21 0x3482156c6cb0d66 0x48409380eb01de 0x8a614682288563)))) (q (q (q (w 0x23da16fc3ef0371 0xf14208430591c2 0x131426b88588617 0x5a4170882a861b) (w 0x5c40b48830867b 0x11b447280ac8777 0x3c6b888908787 0x245a1eac43f183e)) (q (w 0x1b2c53543e18e42 0x21b400283f6883b 0x108e41286e887ef 0x308a215c69b0c35) (w 0x1aa46e044398a42 0xa5621382948903 0x203a1dbc3b70aa5 0x1acc36d44278d62))) (q (q (w 0x13166e88288892f 0x1c2a0e9c69103a5 0x111c08144d78d96 0xb6e35382da8207) (w 0x14ca223c5bd12ed 0x163c14444e38e36 0x806359820089d7 0x6fa01bc6a3006d)) (q (w 0x1c5c23941bf8d52 0x12de25b828888e7 0x90228fc6ad0dd5 0x1c8c37142418d4a) (w 0x14f634a88088a67 0x215a174c6a505d1 0x155c0194541819a 0x151e32f86228067))))) (q (q (q (q (w 0x210a143c2871085 0xa4442141a18342 0xa4e14988428523 0x210a2a9c5cf1085) (w 0x173442145738b96 0xb8e17188428aeb 0x210a198c3311085 0x18c421427b84f6)) (q (w 0x186030884280c7 0x210a173c2e71085 0x73c42141d183a2 0x68e0d18842839f) (w 0x210a0d3c1a71085 0x77c0ec42a5854a 0x76e0ef81da83b3 0x19217bc1df05ed))) (q (q (w 0x77c17c406583be 0x77e0ef82f485f3 0x273a17ac0c906e5 0x1a9403e437381d6) (w 0x163e0c7891280fb 0x16122d7c5d51c49 0x7622ddc69902be 0x1a5c2c34247848e)) (q (w 0xd7c3f0815c8b97 0x14ac4c389da82bb 0x17944ce83648b9b 0xfb403540338066) (w 0x16d44cc861306d2 0x13e46168d4305b6 0x1784245406b8d7e 0x48c00b82ba85b7)))) (q (q (q (w 0x18404d40cb8196 0xafa091c06d050e 0x7642ba43658d36 0x186434185a70b62) (w 0x189c2f645a7980a 0x11d439c436d86da 0x10c47a45b58ad2 0x148c12881610d0a)) (q (w 0x1de03b81da8b9f 0x154638785510e19 0x2b9a28fc1bb0a3d 0x1e4c300866b16b2) (w 0x17860dd86ad1bfa 0x15cc2ad81a71389 0x17961c889e2834f 0x11a22fac909090d))) (q (q (w 0x20fa234c9650e66 0x13c46ff45fb8722 0x22f2308c1bb0b42 0x17144c2444f889e) (w 0x7c00e89208c27 0x11f41f5847a8c37 0x220413e88b888f7 0xdd213ec8bb117e)) (q (w 0xfd41634623959e 0xfd6738848e858f 0x5945a489c10e61 0x28bc30a837d0fea) (w 0xfb411d82a30666 0x1c1416782c90c02 0x6ec34f86330b1a 0x22f409883748477))))))) (q (q (q (q (q (q (w 0xfb634a841c86eb 0xdd6440831f06e9 0x65e0cb80d50a4d 0xeb4431849d090d) (w 0x149e1608b4c875b 0xe72156c6190559 0x2f0c3d7859b075e 0x11d4398866914c6)) (q (w 0x267c0ca898f08ae 0x1a7c06a8329062e 0x2f7c43140d58b7e 0xd7c28e81150da6) (w 0x1acc006891b16ae 0x3a45ab815c801b 0x5765ab84c0822b 0x1b8a1fac2c707e9))) (q (q (w 0x109c40c44c18d2a 0x6ec4d744278d26 0x3a45f58e3a8a3b 0x1a7c48183971a0a) (w 0xd9c1998893112a 0x1636400816d0c02 0x21ca313c50d149d 0x8446c464d8142)) (q (w 0x84050886a8cb7 0x202c613465f90fa 0x1a962a9815f0ce3 0x1ab62f482d703c1) (w 0x1acc28784fd18ad 0x19fc4ca85368d9b 0xf5c2a745378c32 0x62e0c5828a87af)))) (q (q (q (w 0x17e40d5838f1049 0x1c3c1fe86cc8357 0x143c21f8491017e 0xe3e2338bb28517) (w 0xef22a7c08308ca 0x3412284c8050a12 0xe5c30080e911d6 0x6ec478851d0592)) (q (w 0x11468245f98a1e 0x23ac35885a70b62 0x143c60286830c32 0x10842f98654808b) (w 0x11602283a3077a 0x3c08c80471a09 0x17cc31885d10356 0x40c342868709c6))) (q (q (w 0x1ad428789f717f6 0xd6403783bd0842 0x1e403b41038502 0x1f0461f881280ef) (w 0x160208cc82710d6 0x68e34885f70346 0x6ae15282e71ca1 0x1ad4291836b04a1)) (q (w 0xff402383ac8503 0x12244e484870d1a 0xb9e35a852306d6 0x1cac08b849d0d96) (w 0x95a0d5c1ab10d2 0x1cac09f81ab063e 0x4320d5c869015a 0x102c43e410d827e))))) (q (q (q (q (w 0x21ac03a886c84af 0x148c1b5803a8817 0x6ae43481ab0077 0x432271c3f11139) (w 0xccc003410d8356 0x169e18f88e88357 0x20aa2d8ce5f0549 0x4342d885f78e5e)) (q (w 0x24fc1f58902821b 0x18f46dc83cf0822 0xcd419c87130c02 0xf3e25084f10666) (w 0x1212086c10d1119 0x1c3c3428c371762 0x2242242c6b30e1a 0xc7c152410d821a))) (q (q (w 0x125c1f683bc8b63 0x223c24bc7150eca 0x1d424e810d063e 0x328c17346318b62) (w 0xb9e35981170a46 0x2e8432ac31d0df1 0x232c18888d50fe6 0x19fe14d83211072)) (q (w 0x19fc0bb83211071 0x21a417384e28cff 0x16c403a849d0cfe 0x2b443442e78c62) (w 0x19fe397883889c7 0x2f406680330ea9 0x276c1f28d9b1b02 0x14d41f388951056)))) (q (q (q (w 0x18cc35583250a76 0xeec26686a300ea 0xb9c37684e30cfe 0xce2d8810d0c62) (w 0x33619081991131 0x1a343448b0f057d 0x1e2425280e90912 0x14ec27883e70ba6)) (q (w 0x1a6429a86ab064a 0x21a41dd84cd062a 0x1acc24b8899015a 0x57c05485b30c66) (w 0x666400849d019a 0x8b416584171c49 0x1e2419c837904b6 0xc9429d83e70ba6))) (q (q (w 0x133418a85350d56 0x2264056886901c2 0x3340cc87eb05b2 0x18cc2d880330152) (w 0x128c6fc4033821a 0x21ec019888c8153 0x33639788668067 0x258a019c0331121)) (q (w 0x38638b822107f2 0x382086cd1b1131 0x82c1a240e1892a 0x38607088988333) (w 0x58434280431a09 0x82e359850f04a2 0x38643d832701c1 0x12f444985610935)))))) (q (q (q (q (q (w 0x1a54487847307c6 0x290c41586b30442 0x397c43d888f01c2 0x386446803303ba) (w 0x8b6485807319cd 0x31a448586770b19 0x1acc44c807319ce 0xcc070871b0dda)) (q (w 0x1ce01981dd111e 0x1d942f88ce708fd 0xc1c4ae425b8e36 0x96c31083bd0422) (w 0xd9c0b6876507c2 0x1ce196807284b7 0x226216cc13110ed 0x1cc07081318262))) (q (q (w 0x1b645214073864e 0x774039888e81c3 0x339c48540338066 0x1acc38d822c80e7) (w 0x21ec019888c845b 0xd7c08385ce8067 0xb9e01986b302fa 0x21a2183cacf1071)) (q (w 0xf86019834585c6 0x22421fccacf1131 0xb9c1f084178bee 0xf8604f803285cf) (w 0x12741af85230909 0xcc173871d07c2 0x21a4010802a85cf 0xb9c01983310fee)))) (q (q (q (w 0x275444842e7911a 0x223c04f882b019e 0xf8644682e70066 0xf84121c243111d) (w 0xce019833105ce 0x149a173c32b0ee5 0xf8631986ed089a 0x339a239c74d0241)) (q (w 0x1cac01d447f8eca 0x226468d840a8077 0x126e3978834892f 0x128e26683150cf9) (w 0x276c1f78adb0731 0x243225fc4bd097e 0x160c2c0837f0d16 0x160e2ea85278d32))) (q (q (w 0x163645e872f10ed 0x49c15880130299 0xafc14c8ba48027 0x4c05b80b9018a) (w 0x5c429683230626 0x1a7c35188728027 0xac62688a5e8533 0x14ea268c16b1b8d)) (q (w 0x12fe5658539097e 0xab22d8c1d318d1 0x18cc3768889089a 0x173e144888e855b) (w 0x1a0c29b83631a01 0x12e438d850f180a 0x107428c84ee8ba7 0x1c6434884d7120a))))) (q (q (q (q (w 0xcb41fc8e5e883b 0xef2277c32d0b9e 0x186438e870904f2 0x138e27784e284f3) (w 0x23722e7c3271101 0x16042c285d506fe 0x156c0af86218d32 0xfb438483bc8c63)) (q (w 0xa9233bc7650e2a 0x105e271841709de 0x133c5dc87a702dd 0x15cc31844e39596) (w 0x19de33b88988c63 0x27ac13c467d8c32 0xa4c38e86190aea 0x1ce38b80728cff))) (q (q (w 0x143c38b86951439 0x13bc20b88990d13 0xc9c43d468b8066 0x1ca345c68b0d6b) (w 0x13bc019869516da 0x203444c4033882e 0x105c0ee868b0066 0x1ce0ee880c8067)) (q (w 0x223427783310065 0xe5c64f870c8067 0x15e4478833301d2 0x221220bc6b31a96) (w 0xec433468b959e 0x384403b87108077 0x45c140840302c2 0x1a141cb85e080ef)))) (q (q (q (w 0xa063598489090e 0x2202244c0c308e9 0x19441d646238c46 0x1a1434680470e26) (w 0xeb635988f9090e 0x76a03bc36b00ed 0x7e411042498492 0x9640f741f98e2e)) (q (w 0x18fa110cc7b150a 0x18043f48c511b66 0x5ec6b782508ca3 0x5e44098ab9020e) (w 0x1b2c35986ed10de 0x9b427788990d2a 0x205a367c0330b8e 0x1b2c199825102f6))) (q (q (w 0x1acc29181071ad6 0xcc2e3817904da 0x13bc44c86cb0d2a 0x41c48c828084a3) (w 0x1b3c12888b90a46 0xcc2e382e108da 0x13bc07c425189de 0x2f943d4864681f3)) (q (w 0x138c5b18dc71562 0xcc2af81711772 0x4a46d2863e8c8f 0xc4c4d680c10c2e) (w 0x12fc1f38ab117ca 0x2ee427183230a5a 0x1bb4323889302e2 0x9b434a8e4108da)))))))) (q (q (q (q (q (q (q (w 0x3e42c580330b8e 0x3e6277889904a2 0xccc322865115cd 0x94613683790646) (w 0x390443d80f91121 0x217c10840f989de 0x15ac3158e3e897f 0x10445588be51516)) (q (w 0x53c316822b127e 0x180431f85d50dd2 0xf9c189833315ce 0x371c29d832306f2) (w 0x1bb426781711772 0xcc2e3826d01f2 0x53e27786950d96 0x114c53185471511))) (q (q (w 0x175437484bd08ea 0x14457386010c7e 0xde409383130666 0x32464787ed0646) (w 0x53c45c883102d2 0x9b407c86b308da 0x1a5436580330b8e 0x2f5c20a414f89de)) (q (w 0x53e291814e8c57 0x2a842f38b971561 0x245431f8409043e 0x18b65ab870e8bcf) (w 0x2b2c19985e70c02 0x5dc6bf8b410abe 0x20e4465872b006a 0xdbc136814f117a)))) (q (q (q (w 0x171c23684ef0dda 0x12b20a7c0f90066 0x133c0b58dc70192 0x53c31180f91056) (w 0x22241e8858c895b 0x3e40a7882b095a 0x15845f2414f89de 0x1ba425e853513b6)) (q (w 0x1024300863f0baa 0xde419989370bda 0x3e423686ed1596 0x171c136836f029e) (w 0x1b2c27786950066 0x3321ddc0f90776 0x20ac4728035083a 0x11b427780330776))) (q (q (w 0x2244291814f01f2 0x20e4472858c819b 0x3e40a780cd117a 0x336019846d09de) (w 0x8cc0f7858f17c9 0x271c25189db1516 0x1c3433986870d7a 0x14ec19984f107ce)) (q (w 0xc9435583790a6a 0x9b4359846d0dda 0x3e626685c7062a 0x1b641b7872b02e2) (w 0x53e01984ef019a 0xeee0a784ef06f5 0x2f467789c10075 0x102420783e51682))))) (q (q (q (q (w 0x20a401a853b0abe 0xee26686d908da 0x36040de80511035 0x157c05e89db19de) (w 0x2adc01a83e51682 0x103c204846d0dda 0x13342e385350a76 0x10741e88872883b)) (q (w 0x64c3618d8e883b 0x128e52289c715ae 0x27401c811f0e81 0x18ec3828dfd1a9a) (w 0x2c1c2518d810c6a 0x6ec2a38d4108a2 0x104c20784cd0b8e 0x2f42af82d28073))) (q (q (w 0xd41f28b411382 0xf9c2078039106a 0xec20e85350a76 0xe626686b308da) (w 0x5ac55b403b825e 0x53c1dd803b0072 0xee01984ef019a 0x6ec2a381411a81)) (q (w 0x5ac2e386b3106a 0xcc1dd80390076 0x148c0a780cd09de 0x1cac07c887a8073) (w 0x1b6401984ef1c82 0x21a201dc82b019a 0xf9405e8cef1382 0x157c204840f1682)))) (q (q (q (w 0xec47280350a76 0x1334019846d09de 0x20aa01cc039019a 0x5ac01c403b8776) (w 0x7e201cc8910076 0x22643448367126a 0x12541708e4110ce 0xec36c8a3c8077)) (q (w 0x3904019886704da 0xee277803905c2 0xa0205ec68903f1 0xa0452040cd820e) (w 0x171c24a81070a1e 0x3e4066888481f3 0x3362e384950a1e 0x11146418aff0101))) (q (q (w 0x17c0ad83a30d0a 0x37c2ac8923020e 0xcc06681010012 0x168c720850f0d66) (w 0xe424a80bd0076 0x2601c817f09de 0xca01dc35f0aa1 0x21a401c850f00ee)) (q (w 0x2061e8887a80ef 0x1dc34488691486 0x225203bc4ef0072 0x1c5c1b383330bf2) (w 0x2f61d585c70d46 0x180410580e90e09 0x143c2fc83330e1e 0x2f438f88950d46)))))) (q (q (q (q (q (w 0xcc01c85c700ee 0x33615486d480ef 0x1dc07cc6890755 0x23fa097c4ef0072) (w 0x268c1bf855b0d32 0x136c4d884570baa 0x1c7c01d88990ac2 0x2428786b3025e)) (q (w 0x13bc01c80770d12 0x2f471d83aa8013 0x3e401980390dda 0xe40c2803909de) (w 0x17a004c8970012 0x92c4474039820e 0x1eaa02fc0330012 0xe2427b847b078e))) (q (q (w 0x25d400e83bf148a 0x12dc228837f13aa 0x1a642ad82d710ea 0x171451184cd1192) (w 0x23c45d85b30b7e 0x77403a82890866 0x2402f88b10d42 0xeb2004c03309de)) (q (w 0x24446405f893a 0x47c3b48e2c8013 0x2a0a03bcb07015e 0x23e16482cf0542) (w 0x337a020c0410491 0x1052057c0551c92 0x132c1c440bd9366 0x122414f84551a5a)))) (q (q (q (w 0x30e00180c3086e 0x226207cc38908a9 0x2cb41fb412f8ca6 0x3620a7c0091082) (w 0x1c5434a814f095e 0x22620a7c0091132 0xc7c0a7415b843a 0xf84433414f8666)) (q (w 0x2d320fcc289111e 0x53c447844d07f2 0x2431986ed0512 0x22da105c32d029f) (w 0x16fc2e288b905ae 0xa06193814e8493 0x209a169c03d10f5 0x22121d6c8671c82))) (q (q (w 0xb4e43482dd05a6 0x4621ddc5b30b7e 0xeb4720816b1606 0xf1e004803310ce) (w 0x7cc10d8055033d 0x214c2af81b303de 0xf441628cc7006a 0x11b401986ed078e)) (q (w 0x1e5c3b5820b0776 0x18cc01986ed068e 0x2212105c2810012 0xcb443482dd0016) (w 0x223c03a85bf0b8a 0x2431980330416 0x53e4488281029e 0x191449987a30185))))) (q (q (q (q (w 0x6ec01781ef0322 0x391c3518d4d0af2 0x82e3f288ca8187 0x2cb43b283ed08c5) (w 0xc7c44c82818e2a 0xd1e19982c58012 0x33d21ddc3cb0ead 0x367423543cb8c8a)) (q (w 0x2a1c2ab8a290326 0xd1a1f0c1bb0b56 0x64437c4347864e 0xcd414d85790186) (w 0x6ec0f780170672 0x30e3518d4d0b7e 0xcd43bf8c7f0795 0x5c061821b0672))) (q (q (w 0x16fc6a681bb03de 0x18cc3768289025e 0x53c01983330012 0xc1a061c327068e) (w 0x222414686ef0b1a 0x11341608abb0402 0x18cc144888f0dda 0x30c100c3330012)) (q (w 0x33c1734335829e 0x1224723802f1266 0x7b415c82e6868f 0xcac0948301068e) (w 0x133472383190912 0x13340e6852e8573 0x1aac027865c839b 0x73406081410e5a)))) (q (q (q (w 0x1dbc3b887cb0fe2 0x7bc0f9819f0ed2 0x115a027c4cd18f6 0x14ba173cded1c92) (w 0xb3a1a3c4cd1046 0x2ac204ec2a3013a 0xf9c2e689db0ad6 0xd1c0a089b90a76)) (q (w 0x13c54a8c7b03de 0x13e26682e70572 0xe241d7874f0a09 0x13e197804e868f) (w 0x5140a0808b0fa5 0x1dc43e587f1039a 0x13340f5819f0ede 0x1d5422b408b8b8a))) (q (q (w 0x24ca0a2c4cd0a5e 0x389208fc02f023e 0x1cd416784510eaa 0x7b40a2809d023e) (w 0x31ec54182390116 0x171417d82b9099a 0x732045c6a3009e 0x27639b87e901a6)) (q (w 0x6600f801903d9 0x6422b80150035 0xbec045809d036a 0x5602785c5099a) (w 0x1e743d287db068d 0x360446e83490f2e 0x11b426686ed043e 0x81410380330b8a))))))) (q (q (q (q (q (w 0x14bc00e88dc8033 0x13c00a8019043e 0x2431986ed08da 0x1334061814f0066) (w 0x5043554015866a 0x33c471280db1786 0x18cc3768c7b0eaa 0x1d42e284cd0012)) (q (w 0xcc4ea81ff003a 0xe7c33380da8033 0xe2423d847d098a 0x1e643d287b301ea) (w 0x8141a487970f36 0x171400e8019040e 0x10cc4ea81ff0b7e 0xcd400a888f00ea))) (q (q (w 0x1a8c01986ed0186 0x226200ac891029e 0x6e00a833306ce 0x77400d810d10d9) (w 0x2ffc662401b802a 0x178c36e84bd025a 0x5c0cf87710fe2 0x2a2c11981ef03e6)) (q (w 0x18cc3768321062a 0xefc35e801b0066 0x1c3436883bd0842 0x1bc38d850f0d66) (w 0x5e00480150666 0x2a2c1198ad71481 0x186400b86d9062a 0x1bb4287870f0c02)))) (q (q (q (w 0xccc00480150e36 0x1cc00a40178036 0x5e00d801706de 0x21dc444828d0205) (w 0x6e004871b0066 0x2094027c3db0451 0x1ce2f9887110ce 0x22e41487e3156d)) (q (w 0x1cc04ec7fb10f5 0x66411981ef031e 0x1b441de86ed05f6 0x143c51f806f0e1a) (w 0x223c199871b0d66 0x5400b81dd0012 0xf4444240738066 0x8cc3098ad710e6))) (q (q (w 0x1bb403982fb0332 0x1c3c30c86010066 0x223c199871b0a1e 0x5400b81dd0012) (w 0x186424a8484802f 0x1ce38d850f0e1e 0x13a061c2c105ed 0x17cc2e882f10352)) (q (w 0xa3432c81df009f 0xcc16080730186 0x108438786190d06 0x1c3436883bd0be6) (w 0x143c3598a3f00de 0x2438d81dd111e 0xccc00a801700df 0x1ce2e98a12802f))))) (q (q (w 0x223c2d980090066 0x1acc2878a3e8187 0x84c44780d38e36 0x540ee80c3002e) (w 0x224200ac0090666 0x226200bc0151ad6 0x18cc376844d1576 0x5c43d40db8012)) (q (w 0xcb41e883c681eb 0x5c06d80f51122 0xa046a5820a81eb 0x540048899192e) (w 0x3a465041038066 0x13741648601072e 0x43635981bb0a3a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16980287575),(3,35666484901452295575085077),(4,17114726612),(5,8523260553794293334068),(6,5192928284125122867516860558983292),(9,22289728784227294640035248073645118178926356799504),(10,1148534458916790320),(11,9408848400462339645488),(12,42373442545994497085525760328365170732),(13,42374254102384741751438744030621990966),(16,139103321989175),(17,2292169807269803002433213263060998),(19,71335183677961896652873934),(21,2064437),(24,175654130839355399),(25,17114497064),(26,8412152194057900466201),(27,34088551882759),(28,7969961797884983779461),(29,77380661402826375878418604),(30,9408924972660920164535),(31,572024226576769071),(32,126455045546025),(33,15436669071),(34,2854842513474000277851872620734457832185118893),(35,9076694405056833142919),(36,1148550411634647175),(39,40047719743978971712861951693406240809),(44,1837530776884461600),(46,292759266224414726),(47,42373807874517274248900152270232158358),(48,79723788017704),(49,84122371432488),(50,684622468900487209),(53,2576175540341027697634591432433689),(55,9408852904069013610551),(57,77077913376034960928743465),(58,6980034645),(59,2109618203412279465898788025196565),(62,38388006967746843095261249),(64,12281446452),(65,117107988676660),(68,9445818456959444811921),(69,1134990673276485656),(70,69825297129531),(71,311996555573025425541281660950),(73,7674566190327542120583),(75,4685981958661636341798),(76,9335137992515239993397),(78,15100993600),(79,12953264168),(80,139103321989303),(83,995342248570970131),(84,531478638341349426),(85,1148557008301646037),(86,12281348136),(87,31435281291173554540453893),(89,29138735996936),(90,118210050556051),(93,29139474259987),(94,831933489169016185569866792976),(95,9076811516241478590662),(97,1148541614265540694),(101,238718269719232517),(102,74357940935341591244529716),(104,55528894382085),(105,9408924968811555700908),(106,2089335806503824843642167506575366),(107,55531041890309),(108,1148557009375428660),(109,9408807868072740225088),(110,117107988783156),(111,84122639835188),(112,1024065),(113,1085494519158989007),(114,117107988668468),(115,9298113876332685008950),(122,631417127814497178707755974704),(123,1139528367697231896),(124,97926681120450758465191940),(127,4685936913316292403225),(128,8523395679932774555780),(129,631414407620623465874169716784),(130,2292159902540267756397898336829444),(132,8523368657784918974599),(133,999917329071923353),(134,42373645592947849342688211814354182185),(136,35667148849124362691092516),(137,1144053407936053374),(138,42540468503560864622312592533909110807),(140,64079783739044488357945376),(142,8892375604550803234868),(145,7674624745369370665000),(148,17531453724441157293981700),(149,238713322386694149),(151,77077913294950920075657302),(152,1148550410560045108),(154,57181383196717),(155,1416233442691481578078501741057683219275726854),(156,72846340952475784269037701),(158,69827377766487),(159,16108011625),(163,968378385771675814),(164,1819516376227176480),(165,1139543211977138389),(170,1139534415145738326),(171,5639163528149804608873601035214854),(173,140203907653756),(174,631425591254550755088939335804),(175,125905154768936),(182,1148557009174143191),(183,34155475169369098644021280),(186,436871705521192977),(188,626473226744648405331644784657),(195,1139537163857698921),(196,12952928310),(197,9445746381771072970897),(201,463926289976598566),(203,454916894383054889),(208,95118829191208),(209,9335097462319832473640),(210,131951059804241),(211,1040457422299242536),(212,125905692565556),(213,57730561705556239435866133),(214,125905155432500),(215,1148557009375428821),(216,8707894651364685422644),(220,33854018585804027250196524),(223,571987392802971655),(225,391848905400459289),(226,70126220505415531740192793),(228,727940178934492593807220351012),(229,2576175541550174855658457918980150),(231,127005875298344),(232,127004801294376),(233,9335137995816192155860),(234,4612194985665198686249),(235,4685968447310448222249),(236,819750800901324841),(237,1035923583015108649),(238,15100207189),(240,4888650045273899197649841059971124),(242,973056537805918691487539101734),(248,38387232159432809629687833),(251,77380587606848379209392288),(252,77077913195835441772232758),(253,14227873885),(254,314467903397433403022699077654),(255,53332153114692),(256,631417127703420339772520390711),(257,1139536064413335652),(261,77077913367022262438297702),(266,247727119650816006),(268,2292184663456304618860934349520912),(270,140204713058533),(272,311995045891530974894072602660),(274,16979255380),(275,15905955972),(278,9408979022454189727959),(282,531454995955310607),(283,61026586763311),(285,2854842514304828528332887890224124330114228246),(286,38387453335714109019439118),(288,4685981958108659130390),(289,15101247700),(290,9445872500154771898583),(291,860287595594170409),(292,8264965561484491259945),(293,62128246136873),(294,56630687997993),(295,75566940564456010818404530),(296,2843685332070013297148753771143476923341283360),(299,963886881375584320),(301,1148557009375469783),(302,277325772619590373231521382449),(305,5704687637),(307,572010483352526873),(308,508967238012248109),(312,4685981937217938071569),(315,62129319895125),(316,77077913376038259464437953),(317,97318524297256),(318,67707778565886061436469312),(319,69826908110907),(321,144128933514870791),(322,119860794851527),(323,97318390079528),(324,8322211925),(325,633902378211949169247122006206),(327,77380587593332631719485585),(328,106114751537192),(329,132504104607784),(330,8892344059556766269576),(331,1148541614467752086),(332,15436529783),(338,10268082216),(339,12282388532),(340,12550823988),(341,12013690932),(342,77077913371525862199885888),(343,75566940623001156706558099),(344,563012082338471968),(345,837769598262722613),(346,1040449171868319797),(350,11074183220),(351,1098976176620339252),(353,38387748699819012279222310),(354,9408807868072740225089),(355,9445818463005751959728),(356,34088551759894),(358,2535593388461279037014535565393924),(360,1085494518219399313),(361,77077913375972830938136630),(362,1031422182813761588),(363,127008962437172),(364,77077913299450121656123444),(365,69827377799245),(366,12953510000),(367,33854018585813373099032620),(368,12282175540),(369,12953509928),(371,3837337145229770563589),(372,4685941425712012869679),(373,127008961380404),(374,1139534415212847257),(375,72846562326921515114274992),(376,8449626711987856973876),(377,105565331324981),(378,55531847458841),(380,105563317248041),(382,309519165554809368008336810004),(384,30240126844950),(385,9408924972111030304961),(386,38387970114798789575049263),(387,9408807857624829624344),(388,76473007717344430653481012),(389,37480722248666069948809260),(390,314474553264213545078831620158),(391,123709488275639),(408,12952436776),(414,100609676443681),(418,12952453160),(421,36876591384756232254799909),(422,4685981958111276490793),(423,1139543212379906212),(424,12953575596),(426,69277621674030),(427,8449599695888791928980),(429,572019281593229374),(430,9408979014206107541697),(432,12819292332),(433,9408884439714182652111),(434,959364588171853876),(436,69825297080375),(438,77077876478042664596930735),(441,247727118711201811),(442,9408924968260255842400),(445,10268180532),(449,1139543212245393585),(455,604182749403052672253066592404),(460,76473561182726933536538816),(461,69219305189674169868632270),(464,6612337908430164117279736797970438),(466,9076798001593970188423),(467,9335083949869669654580),(468,9076811514592278274183),(469,2064576),(470,819690320177823768),(474,224306412503116),(475,8892371100950639321293),(476,9076770979995400216723),(477,33853944789815585354924076),(481,8523364136585521430553),(483,77076843239628325528191028),(487,190836492476166439440434563857103564912982112810295351),(488,12953509940),(489,9445746394417134674080),(490,626472017007635983251549601888),(491,77379554490082916723892384),(493,14228693133),(494,16980295893),(495,9261238420729274294334),(496,20937612821010695723161767814615121961),(500,4685909895568832258101),(504,14362148949),(505,19647332212725034982252566),(506,42540285934638239735802494555430191254),(507,139102583701558),(509,9076770979996205965462),(511,9445818456958974992544),(512,69826370822199),(513,9408807865323961450646),(517,963886880704495670),(520,37480722248663321169739820),(523,42540468429276600668293093236641538089),(529,76473561164708686467727524),(530,77380587593332631518183569),(531,77380661434351572800413889),(533,117108995416116),(534,131956429430928),(535,8892375605649576943782),(540,118761685901447),(542,4169459613798752854093),(544,77078356138425126470737972),(545,14294900801),(547,4353940564784772931625),(548,9335151512112028197038),(550,1157494381789184064),(551,123153624596567),(556,495452588557656105),(560,604183958291987807583545737422),(563,9002984002601856114836),(564,534855082268683806469490794558),(567,3542202753600629358668),(568,572017630178107414),(569,14646962521644095184916),(570,50583239294995),(571,126457864577158),(572,4686035996358533046294),(573,531472590289100822),(575,9408979020803848511703),(576,571987392802971689),(579,999917878962077846),(580,50583239565331),(581,69827377856589),(582,972895730905170073),(587,77077322999152655997927478),(588,9335137994714465706148),(589,8486186877131357331511),(594,292764215503224854),(600,160630559239959010079923994436091422900228),(601,69827377897573),(602,35738288988177),(603,61578758774869),(604,1148550411634614491),(607,631423777976479276839243972660),(608,1153060609606910004),(612,36875927261441581319364686),(616,62128917159961),(619,9408979014206577369281),(622,3837386676580274069545),(624,8523427210078036091093),(625,34155733477834273908514848),(627,1085491219684565185),(629,4685981957011966451797),(633,1085494519158644788),(638,9408852906269715611783),(641,807172572984498698003656917070),(644,9445881510652964077758),(654,35667370430758767011749929),(655,3837386676579804192790),(658,257517220390960347236744241157),(659,71335183677927803335647284),(661,68726725288027),(662,508942495712141344),(665,9335178535360469500097),(667,633902378396466153429483135184),(670,1139540462795399220),(671,139103657705574),(672,382835107062423557),(673,29017724939481407440912404),(675,609133602643964089856338354214),(676,247720521171632135),(678,35665599322618872151064580),(679,604182749218571719067552497716),(681,132506789388328),(684,123709488152729),(688,10201243669),(689,36876591420795475506642981),(690,9408979012556504358964),(691,69827377619015),(692,1824004580007124998),(697,128108608659496),(698,132506789404712),(699,2292152471877200747525691607662596),(700,4353895502397200211990),(701,4685981958109330333737),(703,4685981960860659482665),(705,70126146885084519554785332),(708,21103522817663573781386730943262277636),(713,123325043930958643830816800),(719,279803768539697356875224891396),(720,549710667369639997507639894057),(722,59380540940356),(723,16913006645),(725,495452590638030889),(726,172883050719785020708821637428377553141780),(727,130300517253171),(728,9408979020804251230420),(730,14942277077601376845828),(732,572025877991931983),(733,8560320698773867495464),(737,13745371914248),(741,8707894651364685938852),(743,123158188236896),(745,9408924972660920426711),(749,1139548160047939757),(752,5172633486054134205238603736866857),(754,73752924578173869939130501),(758,631421964366411451708906930366),(762,69521425955105634350530710),(763,83569393967159),(764,42540468436704240904005374886506061865),(765,8449577176787116400692),(766,9371513496330056687701),(767,572025878663061569),(776,534855081420025466296696496169),(779,38085258954455229361668140),(781,37936842579973),(784,574473397570256365454703108148),(787,77380144799410672119767247),(789,6815169433920674243140822487138320),(790,633902378433346121429419016316),(792,69823915254531130474790952),(795,1040453574210543748),(806,9335088452919339302966),(807,9408924972111030395086),(810,17115128945972698464917962596919992324),(811,8523409190731657134287),(813,16980385985),(815,1139534415010627648),(816,38085517037722830534705174),(824,9445872508951737442468),(826,9076811514592278274198),(827,9408924975958380740660),(828,990910679572701236),(830,9408924972110090043444),(831,9408924972110090608680),(837,9408979014755862495296),(842,16980549684),(844,16443547700),(845,16443416628),(850,9445872508951534665768),(854,626470506440724837014913581108),(858,1572989),(864,4686036006805437251688),(868,118207634522244),(870,77077507516135194125549774),(875,35667370430758769427996751),(880,999917328870719671),(883,572024230267854903),(890,14295203927),(895,69826371108926),(896,1139544861982818491),(898,4058752127205888040982),(899,314470925711986937148620578848),(900,1153061708313092311),(903,1153061708313116862),(916,9335137992517187469517),(919,53332018651161),(920,216055242866692),(923,213858904293420),(924,222652312633348),(925,3318039),(926,172884214058017037191601902706234969505836),(927,314466089934835922396606816260),(930,3252489),(931,3350793),(932,1004420927289540672),(936,139104327958615),(937,3318031),(938,4132561619850535206916),(939,33853944789819433645621292),(941,3252503),(942,9408979020804720935127),(943,69825632911422),(944,3350807),(946,1148557009375387855),(947,3350811),(949,3219749),(950,3252517),(955,9408924967162288283820),(956,3285287),(958,33853944789827131569438764),(959,216057927548972),(960,240189082819655376915776192516),(961,217707194990636),(962,1031446924644491461),(963,222105241501740),(964,224854020571180),(967,37480832969660160073408558),(968,314472435319545782815871508505),(970,1139532216055480524),(975,2576138397908276654113774499119148),(976,9445872508950864920789),(980,3318085),(982,604183958402677279225192030418),(984,3252551),(986,3318087),(988,222657145061452),(989,14757823148216879308818),(990,217709342736460),(991,15052948535398095282194),(993,224307217989731),(994,3689713644246086500356),(995,8523395679932775022742),(996,9076798002144061317270),(997,3318097),(999,216060880781411),(1000,35738289020960),(1001,831933489464146074151954939920),(1004,1157557610485874752),(1005,3318111),(1006,968389382498730167),(1008,9408924972110560370878),(1011,1148557009375371469),(1014,22542136057861),(1015,1035951623716372582),(1017,247727118711201797),(1020,15301681193),(1022,688320655740154108318809391110),(1023,633898146676459607517467230240),(1027,117108257235078),(1030,117660630098006),(1032,119990241307606756188274692),(1034,572002786771132454),(1055,968391031027605556),(1056,9408979020803646873652),(1058,1148557009375043636),(1061,8117540287063797047348),(1062,990910129816936500),(1064,8117526774614707970100),(1065,58034564336143889590566964),(1066,1148557009375518772),(1069,238718270792998917),(1072,69219305198682468769243342),(1073,9408839394920943370390),(1074,116556621840449),(1130,382835107532316694),(1131,4685765758937326682129),(1133,67626139820100),(1135,69825297276990),(1136,572025328839942191),(1137,76473634920157584555679894),(1140,138551350526005),(1141,1153061708313116883),(1142,572024230469156911),(1143,572017629976780822),(1144,633902377325937933076073472041),(1145,247615816471723975772302065689),(1148,9408839395470833500310),(1149,140202162692249),(1150,3837138962656105013255),(1152,2029380564178746662916),(1153,4353927054535982620742),(1155,62128917282833),(1160,17114325164),(1162,508967237945262128),(1164,119307280056406),(1166,1842018978516606982),(1168,30240126828564),(1171,53332018757657),(1172,4685981960860726591535),(1176,69827176546366),(1180,117108257234996),(1181,1153060609002873052),(1183,3320765255823988736044),(1191,571992890495336480),(1193,9297843613625530097688),(1197,572022030372397118),(1202,572019281996005438),(1205,571992890495352870),(1207,9445881522749001547998),(1213,531458844581601318),(1215,468429892288651341),(1219,69827377856604),(1220,54431530385428),(1223,53332018872373),(1229,508960090515308561),(1230,218254266122244),(1231,414377898519330836),(1232,1153027619224346784),(1234,3579060193706555678737),(1236,563017029335531597),(1240,563009333223923732),(1241,563007134804615245),(1244,53332622876704),(1245,53332622934041),(1248,247720521641435143),(1254,9076770979996205498463),(1258,53332153114644),(1259,139103053717710),(1261,4649007398023202455628),(1264,1067415241476603952),(1266,16107995241),(1270,563012082607079492),(1272,68725181661204),(1276,79167588868105),(1279,2761029),(1285,9445746394417134698656),(1287,69827377741886),(1289,15435898921),(1290,1153060609606951141),(1301,1139544861982818427),(1306,1139534415213011092),(1312,138553900974145),(1313,2064449),(1315,16106987561),(1322,4169432557562009690129),(1324,1819489987478298665),(1325,27112513582),(1332,1787959290313760772),(1335,571992889958408224),(1336,1837530776884428881),(1337,35667149065325183895003177),(1344,4686022498754461556768),(1345,4648867771589467684908),(1346,567488741649006636),(1347,463926292258414633),(1348,3173083187703512612868),(1349,4648863265240792809516),(1356,2361467000100808409132),(1359,222652782518278),(1360,37480722248671019093557292),(1364,69822679752751),(1367,531458844581371923),(1369,69825498669088),(1370,572010485097603104),(1374,633902378470248625024578281678),(1376,106115690905654),(1378,391851654649405465),(1381,508960089911697440),(1384,13221855373),(1387,60480052568102),(1388,9408979023552426025150),(1395,9408965508355497582782),(1397,14967038078),(1398,609134207365628273693404889238),(1402,1153061708514320556),(1409,140203907358865),(1410,999917878962077719),(1415,73753035317191154599231637),(1416,9003002018100078477460),(1417,38387232159441056772317225),(1420,631425591586592153365460287678),(1423,4353900032388126400519),(1427,6494042131851214160008),(1429,463926291654434857),(1430,9408979020803647135934),(1431,118209782145156),(1437,972895723387936791),(1438,9408947495606255362220),(1439,9408974517205159870566),(1440,382828510462550021),(1444,17593863946245),(1445,1153054008711561361),(1447,1153060609002873019),(1448,1459212464192790532),(1461,6450120727607801106683782844825646),(1463,1824027674583752780),(1464,1783495277937418316),(1467,14967038156),(1470,9076798001593969074199),(1478,68725181661209),(1486,68726255427661),(1488,463906499438460975),(1498,123709890928846),(1500,53332622876737),(1505,3689691126247949647876),(1512,9003096605238333579428),(1515,508966138500735024),(1517,572019281391935567),(1518,9003002018649968648388),(1521,69827377872958),(1522,52232909922324),(1528,29139205824534),(1529,53329870921750),(1530,436884899660742676),(1532,1157564208629399648),(1536,76473450434700800018350225),(1538,9445881521099398504670),(1544,1153061708313141438),(1550,572025878461554743),(1551,9076798002144061571207),(1552,1080994217999245484),(1554,9076838537839242788999),(1555,9335137996365948010660),(1558,4686035998007800373303),(1559,508960090515251217),(1565,572025879736934462),(1574,571992890495377430),(1576,4169459613797343305769),(1581,680108418610380838),(1583,1108005919353659542),(1584,5132068673496107380244853864013857),(1586,1139543212245655772),(1587,7932955736241568268438),(1588,1148557009375502556),(1589,1153061699789250623),(1590,1139548161054703709),(1595,1031444175731146949),(1596,38386715538020300621275180),(1604,27112415278),(1605,454893802491289620),(1606,8191286718314249896081),(1611,1148557009375518910),(1618,572022030506639422),(1619,68725986951193),(1623,2292152472784079615701248995540996),(1628,34088551882790),(1635,968379483134885942),(1637,463926290647785513),(1639,454892702778163205),(1640,9408979023553500029150),(1644,531472589483352083),(1646,468430989786751023),(1647,391843405828882440),(1650,9335083949870810767524),(1651,139103322218702),(1654,9445872508951670333652),(1656,47832447107091),(1659,423386197419933721),(1662,17047142519),(1663,14362787959),(1667,508963937866604583),(1670,2515298598550983041090666382344268),(1671,688330328327469298499432153106),(1675,382851053470777349),(1679,4169459613797410512944),(1680,1475820599486753849348),(1682,391835709717291015),(1686,454892702778335252),(1687,17047535735),(1689,38387896309805347112812623),(1690,74357498236005668642668679),(1698,1148550411634647206),(1699,9076870068535266394247),(1701,463904850171043881),(1702,463901001410486280),(1708,13745371881480),(1710,391843405828792327),(1717,53330676531248),(1718,4686004471159463534630),(1720,1139534415213011077),(1723,292756517445337105),(1726,46734747738132),(1727,436884902143983641),(1730,35738289045529),(1731,8227819878902483312678),(1732,463904850170945558),(1733,2398315445652467793924),(1736,162179173105668),(1737,34156176249234388490338350),(1738,17114986961677228093904426061900455940),(1742,3837377684775725506565),(1745,572022031244599355),(1747,3689691127350883926025),(1751,1842020078028251140),(1757,572022029969711126),(1758,423386199433338905),(1759,68725987065881),(1763,62128917159968),(1765,30829748429675369062522886),(1767,1819524072808636460),(1776,436896996301938708),(1779,508963938873499696),(1790,4058752127206894788649),(1808,508967238012108845),(1809,626471413061252976014451916894),(1810,68726725247027),(1813,1148557008100139191),(1814,722988418703555085364703068164),(1817,1783455692431409196),(1824,12953264180),(1826,12952436760),(1827,382836208453361669),(1830,37783285780997898615840806),(1831,508966138500735047),(1832,105565330522165),(1839,1572917),(1840,4295393304),(1846,19608344260406572436115033634510094340),(1852,35187996393496),(1859,9003096605238333579460),(1867,98530332310453589293457414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40e07a83270205 0x2cb40868b3f0e1d 0x18cc376844d0a46 0x47e35180330012) (w 0x32e418c84890251 0x13c08e4129899a 0x1a0c3688035077a 0x1c3c38688350c3e)) (q (w 0x221438e87771c82 0x13e35980090066 0x4a402787e110f5 0x43413e84cd05ce) (w 0x1d400486330dda 0x40c08f86a30066 0x9f207ac01501ea 0x40e7238d4b0252))) (q (q (w 0x222207ac52301e9 0x22086c87706b2 0x4763768ac103f2 0x219a096c0f5002e) (w 0x516560814186d6 0x3d409683270dda 0x35140248246825b 0x352c34588ca8093)) (q (w 0x574156414f8066 0x1acc0a7861912de 0x2431986ed089a 0x1d74300851c829f) (w 0x5767228899110a 0xd410e835f1111 0x24351803302ba 0x1d4004814f0cfa)))) (q (q (q (w 0x15ac6d3414f8a46 0x199c71289a908a2 0x7bc2a389f10182 0x35340dd84dd0596) (w 0x2212060c4cd0d46 0x23ac576415d86be 0x21ec359871d1c82 0x24060815d0c32)) (q (w 0xcc00a814f0d66 0xd7c3a440c181d2 0x40c173854d0182 0x18cc376814f099a) (w 0xcc07a80150012 0x224400b812d0d46 0xc8c060c075111e 0x36e08e80da81eb))) (q (q (w 0xcac081c075111e 0x6cc10d81ee823b 0xf1c1e88cc710a6 0x224408e80330dda) (w 0x30407a8075111e 0x223c0a7811e823b 0x87c36e411f80ea 0x1ddc58c804e825b)) (q (w 0x13e36c8009111e 0x6ec488888f0a46 0x4b433386bd0596 0x5408f84cd0656) (w 0x1d407a80c10426 0x224408e86a30066 0x2412d88988183 0x3d61f883270182))))) (q (q (q (q (w 0x34c38786190035 0x143c004871b165a 0x6e004825b021a 0xb841d6410d865a) (w 0x19a4736411d8236 0xc6c06482e708ea 0x221434f84db171a 0x180406982130036)) (q (w 0x1864086811d0116 0x96c287871b0e1e 0xcc0048075111e 0x462045c0c101ea) (w 0xa340c5837d02ca 0x43408e808b07a2 0x223c38d80d30066 0x24060807501ea))) (q (q (w 0x2b0407a81410117 0x21ea045c08b0dda 0x22c037835f01ea 0x16c444c408b8182) (w 0x30601980090ff2 0x16cc004863305a5 0x2a069c0330b7e 0x5c069400b807a)) (q (w 0x26a43ab403d8116 0x390424d40f59c4a 0xcc509808a821b 0x6cc6a287f88233) (w 0xcc045801512f6 0x2408c803d0d46 0x5062f58278823b 0x53e30c81e110f6)))) (q (q (q (w 0xd40c5ce411065 0x24236814f1106 0x53e01985c50b66 0x6cc74385af0595) (w 0xdfc3fc8d450d32 0x223c14481ff099a 0x5c08c811d029e 0xf416086a31122)) (q (w 0xcc04580150012 0x22c0ee80c2802b 0x284c0194015802a 0xdac10e8876802f) (w 0x1f4a01ec009058a 0xc543c387cb06ee 0xdbc2e7408b899a 0x954130808b0187))) (q (q (w 0xcc13580090c66 0x17a01ec03d002a 0xb841e88749198e 0x36c19686ed078e) (w 0xf43768145007a 0xc7c098403d9122 0x9ac045405f8012 0x30c045c26104aa)) (q (w 0x24319803300be 0xd473c405f802a 0x1d4019832d0187 0xf402f80db1122) (w 0x2ee42788840807b 0x17e44c8009063e 0x284c03a803d111d 0x56c004403d8066)))))) (q (q (q (q (q (w 0x466291841681b7 0x230410581ab1915 0x1d435180090232 0x332c46241198066) (w 0x2408c87151196 0x36c09881198066 0x87400440db8012 0x1fd425881e4823b)) (q (w 0x155c01a86151b3a 0x22b45438ccb0b56 0x22bc44c81bb023a 0x954130837501b6) (w 0x2431986ed06de 0xcc01e86a3002a 0x80401e40db80ea 0x224406d803d023e))) (q (q (w 0x8bc1908a8281b7 0x85c72383190252 0x18cc0458014823b 0x3d2094c0330012) (w 0x3d6333866d0542 0x337407a8a850595 0x1a8c26682170376 0x436086888481eb)) (q (w 0x337407a8b9d07c1 0x1bb408e8129021a 0xcc00a80090c66 0xf601e80db1122) (w 0x393206dc21d1195 0x7fc00c801d0eaa 0xf200cc88f13aa 0xc7c33b4017802e)))) (q (q (q (w 0x7600480170c32 0xdd400e805f0815 0x76004810306de 0xef42f783770ffd) (w 0x1d943ae870909e2 0xf630c82530e2a 0x1a8c6458371000d 0x2401e889880bf)) (q (w 0x215201ec017002a 0x2264024820300be 0x54004803d025e 0xb0403a80170b16) (w 0x18b201ec033003a 0x47c4478333192e 0x18cc376803d089a 0x1d400480170c32))) (q (q (w 0xbba00ec891003a 0x146429883bd080e 0xcb400e403d89e2 0x7840a0886680bf) (w 0x157c2e4805f0016 0x22c44780170c32 0x18cc0198015003a 0x30a005c0750012)) (q (w 0xcc045800b00be 0x1d400a80090c66 0x1af436e400b803a 0x78401e85d5009e) (w 0x1724071804909e6 0x5c30c858b04a6 0x22c44782c1099a 0x7400586ed023a))))) (q (q (q (q (w 0x243198033002a 0x62c441403d80ea 0xf401a8e608093 0x1bb4005811d0116) (w 0x5400486330066 0x2e448801d00ea 0x7600580c1002d 0x24319808b01a5)) (q (w 0x7401980150016 0x25ec1178a84807b 0x53c00c404f8d46 0x1a8c10b808b009e) (w 0x74266803d0582 0x5c00486330dda 0x5400581e70b8a 0x2262005c8910066))) (q (q (w 0xc7c16c40179082 0x6418f80168033 0x5e005850f0012 0x6630c816d1131) (w 0x5e0058017092d 0x2c0ee801b111d 0x230423f8c688037 0x171406088cb0fde)) (q (w 0xcc00d80170b7e 0x1a5200bc00b0012 0x11fc1168c690232 0x226400b800b0012) (w 0x5e004800b0032 0x17142e980db1181 0x2400b85b30b7e 0x77444780330016)))) (q (q (q (w 0x12e402240178016 0x66106871b0c32 0x21a200bc0e1002d 0x2c00b801b813a) (w 0x17e4199806e803b 0x774004888f0e36 0xf635180330016 0x5c01e815d00dd)) (q (w 0x1dda00ec01d0016 0x186438783590032 0x94c43d871b0a1e 0x2400b888f002a) (w 0x72005c00b03ba 0x2234019800b1426 0x561af8c108017 0x2fd200bc8fb0015))) (q (q (w 0x365414d8ba10caa 0x5dc18e83110fe6 0x224444a882b1742 0x394443d80198536) (w 0xf3c29d401d802e 0x57c00940338a72 0x155c29a88930956 0x10240b785030986)) (q (w 0x371c52d87b50066 0xccc19c87130c02 0x5dc36c86b308da 0x2c34986cb02f2) (w 0x16944494013912e 0x276c48883c90bb6 0x18f4300860515ce 0x12f425083990baa))))))) (q (q (q (q (q (q (w 0x11b437685390a76 0x225c00586930d96 0xef424f816e8067 0xe9a01ec89707fa) (w 0x2b9c48885db08b6 0x15540af8ce5007a 0x18e448185971126 0xe5c0198409081e)) (q (w 0xfcc07488f9091e 0x5dc0098d7f0fa2 0x1acc44b88951056 0x2c3658299087e) (w 0x5c3958869003a 0x21ec4488523027e 0x218c07483f2803b 0x25bc00983fd0fa2))) (q (q (w 0x2254359800b157a 0x4fc4348aeb02ee 0x6452186ed0532 0x5c00e88691056) (w 0x2b2009c87b1122 0x4e43d8013063e 0x1f9c3b28795035d 0x4c44c800b0033)) (q (w 0x1c6455e401d864e 0xff466883aa8067 0x4c24886cd017e 0x4e005843f0d66) (w 0xf600980330055 0x1a3c24780b10565 0x25bc2ae835307fa 0xd74349871915b2)))) (q (q (q (w 0x11621f86b30d96 0x4c005803d0056 0xf41718012807b 0xc1a009c0130662) (w 0x1c64213403d97e6 0x17e04f8e5e809f 0x2c027c04f1131 0x1be72f832d0026)) (q (w 0x2d421581a10421 0x54404a408b81ba 0x5e440b409d8246 0x12ec04e88971122) (w 0x30841de84290446 0x21441c68029004a 0xe64045800f034e 0x10fc359836d184a))) (q (q (w 0x1b2c037869b0026 0xeac43d800b13ae 0x1b414380908053 0x1014007842d00c2) (w 0x54c0ac8911021e 0xe8c2478625074a 0xa431285ed0d66 0xa60058013087e)) (q (w 0xa6014806f0661 0x124427e86570a9d 0x34d2030c69b087e 0x93c155800f03a2) (w 0xd8c2c28c770da2 0x27940d3815f0ab6 0x1a6c03080290b66 0x10fc359801300de))))) (q (q (q (q (w 0x7447440138016 0xa600580130032 0x1bb400681150079 0x23ec196871d0016) (w 0x2244009800b0032 0x29a4180400d8052 0x19fc47d82f28053 0xf60058013001a)) (q (w 0xf4198801d10f5 0x7433f83aa803b 0x7600580130032 0x64006867f0b4d) (w 0x74056800b0026 0x760a9828a801b 0xffc00e85750ba5 0x4c006871b052e))) (q (q (w 0x1782006c00b0d66 0x2254359857916fa 0x2c21f86cb1ca2 0x226400682991426) (w 0x226402280328027 0x4e196800b0026 0xbca00ec6970bc9 0x4c005804f002e)) (q (w 0x42c17c4013865a 0xce006800b0026 0x4c0198e2b1131 0x6444c4013865a) (w 0x4e196800b0026 0xd40bb855f04a1 0x291c44b88fb1056 0x226443d86cb0032)))) (q (q (q (w 0x34005846d10d2 0xc8c54540198026 0x1a7c6bf844705f6 0x225c2aa889504da) (w 0x20ac42085650786 0xb04085889910f6 0x2c21f86ed0032 0x226200cc013001a)) (q (w 0x3914236803509ae 0x660098019001a 0xbc425f40338d6a 0x1e463b83bd0ab6) (w 0x123c0b084030086 0xf634d843f0d66 0x2a7c110876f033d 0xf40748121059a))) (q (q (w 0x6944ed8181093e 0x36fc3f6832f0812 0x27041af84d5194e 0x291c00586ed0562) (w 0x157c351889706de 0x3904236882b006a 0x21a4415816b001a 0x6400980331c82)) (q (w 0x8ec5be88f0807b 0x2cf42798a13112a 0x20ac01a80330e3a 0x11b401e8869002e) (w 0x2c21f86b30dda 0x20200bc013001a 0x4c00c8017064e 0x1cc52340139122)))))) (q (q (q (q (q (w 0x5e009800d0b66 0x2ed432b851f1129 0xcb434d808308ca 0x13f400688691132) (w 0xa5c0748491087e 0x2ac35980bf072e 0xc3c00b800b0026 0x3629180130016)) (q (w 0x10fc249893908cd 0xbfc09940138d36 0xa4404d8067029a 0x21ec031817b0ece) (w 0x1c1c40b840714e2 0x26e4483853b0912 0x2b2c55a81fb04c6 0x223444d88971056))) (q (q (w 0x29a41a24017801a 0x226c3838b7110f6 0x14e200cc897001a 0xbc00c899b195e) (w 0x2b2c55a81270a82 0x226c44b80cf11aa 0x5e00b800d111a 0x21a200ccca50ad9)) (q (w 0x21ec16e809f0bee 0x5c319888d063e 0xce20f83bc802f 0xf61a082370dfd) (w 0x1d6422b861b0e61 0xa6c01b8d0f000e 0x5c400b40078912 0x11404f887a808b)))) (q (q (q (w 0x5e00b816b1056 0x1662022c00d1135 0x3543018669037a 0x7ec44b8895131e) (w 0x11b444d8d2f0abe 0x224a027c00d002e 0x13e00b804f032e 0x20ac699816b0209)) (q (w 0x1a442c382e50baa 0xdfc0c781950ab6 0x226443d8665086a 0x263c22b899f1126) (w 0x1a740cb832d063e 0x7ec1318869112e 0x5c006804f1136 0xdfc0c78498809f))) (q (q (w 0x267c449889910f6 0x65c196831f08ae 0x5c02781fb04c6 0xcec01b8d8a809f) (w 0x18f444b40618902 0xdfc2d683c10932 0x13ec37b8b6f031e 0x115c449887b000e)) (q (w 0x1cbc1f48c891242 0x12040cb8329063e 0x226c0fd82630056 0x34236804f0d46) (w 0x8c40dc4007802e 0x91431383bc809f 0x2c9a031c7210e52 0x254c416406784f6))))) (q (q (q (q (w 0x1be12f864080db 0x2182039c6b71849 0x20b203cc5070a1a 0x341c11e408b89b6) (w 0x319a048c341046a 0x10c370868d0082 0x13a403c80628083 0x275c23040638922)) (q (w 0x26e21f83fb18be 0x123424389d70f59 0x58204ec107087e 0x17d204fc1170082) (w 0xa12055c5110666 0x5fc2ac8a0b07a6 0x2d6077839c8163 0x156c0e785730b51))) (q (q (w 0x36bc4ce8592817f 0x3066e380f101da 0xa2061c4f903f9 0x11ba014c7831b96) (w 0x12a46f389290bb2 0xa4182803d1552 0x34e10d86a3062e 0x1a8c14d82370121)) (q (w 0x35610b8e208123 0x22a205fc6b9017d 0x1c45240db800e 0x3c629f88ca81db) (w 0x21fa07ac00d07b9 0x3ac030410382aa 0x197c4534061989a 0x40e08188b2820b)))) (q (q (q (w 0x42e01080a110f1 0x3a00ac71f0029 0x2cbc471410d80e6 0xa3a08ac6bb1ae2) (w 0x7dc1a884e50066 0x1c8c34981811696 0x15d41498723084a 0x233400688ae8067)) (q (w 0x21b400688788233 0x47e1db83bc823b 0x48e469800d1165 0x229a094c0071145) (w 0x3443f412f800e 0x3445f41319116 0x154c33841419156 0x53e1fb8876828b))) (q (q (w 0xef20a8c511013d 0x13b427281b3085e 0x8ac1a084490596 0x86c49041538d26) (w 0xa6c05489ba82ab 0x190c538895b1532 0x10445b78c2f04e6 0x1e243e187870d3a)) (q (w 0xc5c268877f0f1a 0x104431586428153 0x1bc468f821882b3 0x5641d887bf0cde) (w 0x9cc22b8dcb12f6 0x50c00180010c36 0x2484239819d02ce 0x1f3434e829b018e)))))))) (q (q (q (q (q (q (q (w 0x1dfc3c687890f86 0x23120a1c7830eda 0x2daa0acc8b70142 0x9cc206893f0d8a) (w 0x1a74208863d0c7e 0x56e3bf87970f1a 0x5761a185010dfd 0x2fc46580a11171)) (q (w 0x5720acc86902b2 0x18040ad83af0762 0x1f7c3cb814302b2 0x50e05487890efe) (w 0x19bc28084350f75 0x1dec3bc87cf0fb6 0x32e401b81c70eea 0xcfc20083ef155e))) (q (q (w 0x1b1c14e869d06d2 0x564300827e806f 0x1a740548143006e 0x18fc2078aa0806f) (w 0x2aa404886c509f6 0x2a6305803f007a 0x21a444a80bf1125 0x1d6c2098156817f)) (q (w 0xf8c3de8d0d0e8a 0xbc31980bf0c5e 0x2fcc2688ab3024e 0x2a437680c702d6) (w 0xbe01b860b0456 0x18fc6f383c508dd 0x2463058aa90122 0xc00080fd0195)))) (q (q (q (w 0x1f7c3b58761033a 0x31c15d85010fae 0x2440ac862f07c6 0x238433386c50dfe) (w 0x8ac305802f060a 0x1a743768633006e 0x2fcc0688900805f 0x2dbc02c40378536)) (q (w 0x134418b87890f0e 0xc418040a982d6 0x34449080d301de 0x1ff2018c29b018e) (w 0x66c06b866b0046 0x60018001199e 0x2fc40a680a31339 0x9cc0598167009a))) (q (q (w 0xf241e683c10c86 0x364c2808019018e 0x1e243ef869d127e 0xc5c3c1877f0f1a) (w 0x31c1418bf08007 0x8e2b182ba8033 0x8c33582b70ae1 0x2fe20a82730c86)) (q (w 0x21c14f80230c85 0x1340a6899d010a 0xe1c05f80b302ce 0x2f9425384a10956) (w 0xc1d886c50dfa 0x1eac3c1869d0002 0x1e1c39d87890f9a 0x31c18b877f0f1a))))) (q (q (q (q (w 0x482000c3171532 0x40c45540038506 0xc430480008047 0x532043c0a9005e) (w 0x11544ce84df0146 0x15ac026808517e2 0x9cc31e80b302ce 0x379c1f380d10576)) (q (w 0x1bec37f86670cca 0x2a641d983af0d3a 0x1dfc3c187d50f1a 0x600083170f12) (w 0x2042c105113d 0x2a40188087018e 0x20445b84001805e 0xf41a081bf199e))) (q (q (w 0x1ba018c69d0536 0x333c02d406f8826 0x23b41da86670e8e 0x1d840ab405b86b6) (w 0x8bc3208a710e8e 0x2acc093801900b6 0xc4037816b17e6 0xc6063860b087a)) (q (w 0x1b1437f80910689 0x182c018830511c2 0x634e802f0002 0x1e2430b83ef00b1) (w 0x9ca017c16b062e 0x18f431f878d0826 0x134418b84110efe 0xdc08e402f805e)))) (q (q (q (w 0x22fa017c02f05c6 0x48c011800d0216 0x49c3f98d208047 0x3bc075816b0063) (w 0x1a8c11b806f0cc2 0xbc171811d0536 0x21ec00080c70046 0xdc44f08e228003)) (q (w 0x34456402f8dfe 0xc7c0004059918e 0x1fcc1b985888003 0x5ac01b83170032) (w 0x53202dc9210536 0x2dc409984d300d2 0x5ac23980310ec6 0xd040df86c5155e))) (q (q (w 0x16c104803f007a 0x21ea018c0c70d3a 0xc6018803d868a 0x14ec244801f0f89) (w 0x133c4938019133e 0x7e067816b05ea 0x226443d80991121 0x444b8031007a)) (q (w 0xc600f88a88003 0x401fc045111d 0x344684001863e 0x84326405b9162) (w 0xdcc0df858880d3 0x2a418b89210fe6 0x21a414d80c702d6 0x1be2e0887b05c6)))))) (q (q (q (q (q (w 0x14c02683170051 0x54c01988170166 0x226400b803d0536 0xa634e85b310f6) (w 0xce43e82dd10d5 0x40378029112d 0x397a000c31f112a 0x2264014c8910cb6)) (q (w 0x3444d8001009b 0xad40784001911e 0x6000846d00df 0xf2043c0c702a9) (w 0x60008087063e 0x22e201ec361028d 0x78c034812702d6 0x6540308791110a))) (q (q (w 0x11b408c80c71242 0x2a444b40698d46 0x2484449818f069e 0x21ec01088911916) (w 0x3444d80c70902 0x182034c00100d2 0x226c034829b10b6 0x1860438001001a)) (q (w 0x2a82034c5211919 0x2a24204829f1a5a 0x96430589290c82 0x371c00c8ab30256) (w 0x171c5f9816b0152 0x224416e846d010f 0x406388690142 0x1c446409180c2)))) (q (q (q (w 0x1140488e5e800f 0x23f402a8d908123 0x9942e381f50392 0x397a04cc191040a) (w 0x2ec434809905ba 0x24403080010322 0x302000c06f1132 0x1865f9816b0256)) (q (w 0x8540aa80eb026d 0x2fcc0b58019062e 0xa6c17480c7006e 0xd142c5887b030e) (w 0x21ec00b800d1136 0x89200bc001111e 0x5e00b80198512 0xde2df81f11135))) (q (q (w 0x1be0638329010d 0x400b80f5006e 0x62443d4087800a 0x3d401b80870123) (w 0x3d444d8001002e 0x16fc0f88030806f 0x11b403740878016 0x400b8037010e)) (q (w 0x26400f80328133 0x400b8037010e 0x184043806e803f 0x2c00f80308067) (w 0xcc16e401f806e 0x7c12b814f0226 0x16fc01b800b010e 0x618f8001002e))))) (q (q (q (q (w 0x223c00bc2891119 0xc60058112803f 0xce43d865b1121 0x183c0db88e10585) (w 0x4c201bc5bf0d3e 0x198c36b40238046 0xcec373879f0dfe 0x6000802880c3)) (q (w 0x223443481151125 0x1be112888e8053 0x22a2000c0011131 0xcb400040878016) (w 0x21ec273888c8003 0x28600d88908133 0x28e27f8bdb0b71 0x37f2000c0011055))) (q (q (w 0x2a61a685791676 0x2c2059c5371809 0x17c00040b1848a 0x106c28980b280bf) (w 0x1f1a059c71b0c9e 0x21ea05dc493087e 0x2c44d40bf985a 0x31e196801e8183)) (q (w 0x2a630180a900bd 0x1c8c000817d03ed 0x17c429940cb8d26 0xfec2fa867b06a2) (w 0x1a4c06589d70a42 0x5f4083843f1132 0x352a065ce5f0002 0x4bc46588bd0156)))) (q (q (q (w 0x40be810700be 0xe0c1be40ab9cbe 0x332c1998007116e 0x4176817d1a96) (w 0x17c06580ab0e46 0x4a445c40cf9cbe 0x32c05582ed019e 0x2462055ce5f0002)) (q (w 0x2ac24980cb800e 0x2ae196846d0002 0x3b4276838b17b9 0x148428d88bb077a) (w 0x233c2fa869105da 0x332c05483331186 0x5f4083805f1a96 0x33f444a8e5f0002))) (q (q (w 0x2a619680ab001a 0x2ae22984d90a85 0x4249846d0195 0x120c04d40a98152) (w 0x1a44249809d0bea 0x11b4011812301b6 0x40be836f001a 0xccc02c832d1cbe)) (q (w 0x15e46a58ccb01d2 0x33f423680a9119a 0x8e434805f001a 0xef423386931131) (w 0x1adc0838c5f07f6 0x8c21f8109100e 0x1232011c0010926 0xcb4011409b8746))))))) (q (q (q (q (q (q (w 0xcc44c4007800e 0xcb4003804c8047 0x397c1728000800f 0x1e840134007800e) (w 0x1c8c2f48ced0926 0x1fe401580e30ab6 0x397c2d98a471426 0x602f80070002)) (q (w 0x4003c3dd1131 0x600080c7065a 0x1232013c33b0c21 0x21a444a8b13072e) (w 0x226442689d70926 0x3444d8a130002 0x4152402b90f6 0xe8c1dc800e809b))) (q (q (w 0xaa02fc6b70212 0x17c02680011c82 0x17ec44c884d13ae 0xb840008493087e) (w 0x332015c0070002 0x4198405f8002 0x11c40748468813b 0x20aa054c6030676)) (q (w 0xcc443d40c78056 0x18c44882670197 0x2264002803f018e 0x99c44840cd8002) (w 0x2252067c005007e 0x1adc09f80d18152 0x124406e807907aa 0x33c2948a3509d2)))) (q (q (q (w 0x444b8005007e 0x31c44c80cd0196 0x405640cb8002 0x32c066c869015b) (w 0x123a065c89907ba 0xb1c29083a50d92 0x19ec34189d70362 0x1c8c1c184c11276)) (q (w 0x226c448826710f6 0x3421f80630bd2 0x99c01f40638002 0x1cfc1a640cf800a) (w 0x1e1408640d38482 0x101206bc43f0722 0x148403f8629080e 0x275c108853b0746))) (q (q (w 0xd941548b11097a 0x1484214407f8002 0x12c03981810126 0x49c0078227102e) (w 0x1fc05b80e502ea 0x339406b85cb074e 0x1fb406988950ab6 0x1a64215816b09a2)) (q (w 0x1401f8529087e 0x1a41de407f8002 0x15f406b853d021e 0x1b22049c0010716) (w 0x1a6290806900e6 0x1a44eb82bd06ad 0x1fb406988950126 0x205c0c0816b09a2))))) (q (q (q (q (w 0x6a40d68a5506a2 0xfc43d807f031e 0x10fc00280cf112e 0x1a60008063148e) (w 0x1e444a86b707a9 0x13a424880a901ba 0x225c4488033146a 0x18c5238069008a)) (q (w 0x40658899018e 0x2b4404a818c8067 0x11dc03281db047e 0x1b8404f8041008e) (w 0x1aec21f83910f0a 0xa9c01e8361022e 0x1b7c15740418002 0x8fc2aa813b07ea))) (q (q (w 0x76c2cd8163041e 0xe9420383970086 0x275c29d87dd0a42 0x10458884bd09ca) (w 0xb541b0803d0366 0xa9c35d843f0d32 0x408b85e91426 0x117c3c28c1e807b)) (q (w 0x374072800f087e 0x117421c40418002 0x374072800f13ae 0xaf421140438002) (w 0xcf401e80410086 0x18cc2f4809105ba 0x1401f869d0d32 0x21a435d88951122)))) (q (q (q (w 0xbac225855f0052 0x226406580330056 0x354208402b8002 0x3144537857f081e) (w 0x1a7419e826d1b46 0x225c04080010c06 0x224450988950056 0xfc01482eb10d2)) (q (w 0x14225855f0066 0x1c00080cb1132 0x76072801c800f 0x1a014c04d1055) (w 0xce43d802b81c2 0x47a01ec0011c89 0xca020c5150a16 0x27443d4033807a))) (q (q (w 0x1a8c061806a8087 0x35742cf404781e6 0x378406281250172 0x18e079816b09a2) (w 0x72032c02b0085 0x15ec44a401d8002 0x11ec74b4069807e 0x267421d8cf119b2)) (q (w 0x1e0c03cc0f30f62 0xc545a48d25064a 0xf143be407f894a 0x2acc4c3812d0123) (w 0x224454084d5194e 0x1a8c225855f0132 0xfc00388970d7e 0x5ac4484093911e)))))) (q (q (q (q (q (w 0x223c049844b0132 0x12442704093912e 0xc6c63c873c812b 0x13545598987025a) (w 0x1a8c2af8a810562 0x27e04980070d7e 0x16642fa866b18b5 0x14440c280b78666)) (q (w 0x22540dd8c3b0c06 0x21ec04f88910922 0x1c35180930b8e 0xb3c3d780b48173) (w 0x177c2b3866b0efe 0xd04360859d0b32 0x6ec61d8603067e 0x2d635185c7115e))) (q (q (w 0x30ec3018511016d 0x224424888950376 0x2d405c816502d6 0x1c35180930b8e) (w 0xea40074093807e 0x745da839b0cf2 0x27c44884910cae 0x4049843f0d6e)) (q (w 0x760b58032801f 0x3c00e80951121 0x1940158093111e 0x337a007c03f0066) (w 0x24e079801d8b86 0xa54044807b1769 0x74393804b13f2 0x225403588910082)))) (q (q (q (w 0x3cc351889710f6 0x122a00ec0ff000e 0x1e43de80418bba 0x36ec049805100aa) (w 0x7405186a301e6 0x3c0158065000e 0x31ac67b401d8066 0x22540dd8d890e0a)) (q (w 0x21ec181871d1426 0x3cc23688971136 0xcc007802b00ca 0x18c007404b803a) (w 0xd52035c04b0066 0x6ec38282c90c0e 0xbc203dc5c701e6 0x145c284803b0716))) (q (q (w 0x226c358871f06be 0x22542ad889110f6 0x3c015806b00f6 0x12c00e80070066) (w 0xb82003c00100ca 0x76415800f8002 0xbf2003c00710d1 0x13443f68d250f02)) (q (w 0x1ad2019c16b1b7e 0xac040403b85ba 0x149a003c0070002 0x1a0c000869918da) (w 0x261a015c5e9184e 0x2264036804b8b06 0x20b4005883b0056 0x154c0af8007054a))))) (q (q (q (q (w 0x5c4271402b8002 0x1ae19d895b00cb 0x256c032c065112d 0x1c44688690676) (w 0x1b60158cfd007e 0x1b2025c0010095 0x2601580070012 0xcec0dd8d870b41)) (q (w 0x3ec3b087b68057 0x16441518b1f073a 0x2c4c4b582c90c1a 0x1b619d81bb03ae) (w 0xfa040c7010421 0x2f44036ca1300da 0x225400085e90d32 0x42f4869917a2))) (q (q (w 0x1b60368894812b 0x74c356861d0101 0x17a404a81a900da 0x2c67e86991486) (w 0x244348001000e 0x9b46b54009911e 0x206003888c80db 0x33f419d895b00ca)) (q (w 0xfc00480070016 0x41bd400990d2 0x2560008e6080cb 0x26415800900c9) (w 0x11b40038c2d003d 0x12dc2dc84c8803f 0xfdc07384330d7e 0x157c00f886b029e)))) (q (q (q (w 0x7e319846d000e 0x11b400f80311485 0x5a00fc009000e 0x233204fc5ff000e) (w 0x17f444c82770c62 0x27c01888a911a2 0x4003800b08da 0x226403687508063)) (q (w 0x21d2036cc2d0676 0x234204fc86b0496 0x27c03688a90496 0x2c004801f0062) (w 0x2fc144401f800e 0x2c720887d1116 0x244158001000e 0x26000801f075a))) (q (q (w 0x14d429d84f50121 0x1cbc040401f9502 0x1882004c8690012 0x1c8435240318002) (w 0x4004804d1062 0x24600083d080db 0x37a04fc001057d 0x434a40a38002)) (q (w 0x2de000869a816b 0xa9a05cc0010d31 0x415440bf8002 0x316000819e8187) (w 0x20fa063c0010359 0x442240cb8002 0xd60008034819f 0x2132069c0011095))))))))) (q (q (q (q (q (q (q (w 0x471640d78002 0x36600080d881b7 0xc2206ec0010881 0x404140df8002) (w 0x38600082d68107 0x13ca072c00103c1 0x449c40e78002 0x3b600085ba81d7)) (q (w 0x390207ac00102bd 0x419e40fb8002 0x3fe00086ac81fb 0xeb2024c0010091) (w 0x412441038002 0x1de0008076820b 0x225a000c0010025 0x9a009c89900da))) (q (q (w 0xa244478891092a 0x1b600980090102 0x1f64058c4950161 0x3ec447806d1102) (w 0x20414488990012 0x9c443406d9056 0x20dc4588021092a 0x24009806d1176)) (q (w 0x4e04082891132 0x223c10e80b1117d 0x9e0048bf90512 0x20c407b822d1075) (w 0x2400380b9004e 0x16c00980811132 0x4e04082890026 0x1ad2013c0091121)))) (q (q (q (w 0x4e415801301f6 0x74c3008a2b0df5 0x1c05c85e901fe 0x2c639080b080db) (w 0x187410840f79132 0x3fe00380e701ca 0x2d3c07f80f71069 0xa242f48721111e)) (q (w 0xc9416f40f79132 0x3fe5078be3062a 0x762084c6d91481 0x16a46a380ff0456) (w 0x4e2085cbe30c02 0x144462f8637018e 0x38c2e48495020e 0x1adc085410d8d6e))) (q (q (w 0xcec084855b0b92 0x4c01380f7009a 0x43408c41098102 0x2040ee80130212) (w 0x4344424109804e 0x9c07d80130212 0x7bc0c7809e8213 0xcec07f8255036a)) (q (w 0x3ec40680f681ff 0x9c04081dd0212 0x26840ec41098026 0x1d5a085c5a91a8e) (w 0x18041df8be30682 0x31c74380e50726 0x261c018812d0baa 0x20bc35f808b0636))))) (q (q (q (q (w 0x172405981dd1076 0x3dc08488350ab6 0x20400380b90abe 0x402018c0270026) (w 0x41c288867501be 0x26c35b84950ab6 0x77445884950117 0x23240408837004e)) (q (w 0x1f22059c0310026 0x291c2a680ff01d2 0x40400880a3009a 0x226460e832509e2) (w 0x22c424a86b70166 0x33f40ee805b0676 0x20dc07d88870016 0x4c01380311192))) (q (q (w 0x4600380b90102 0x2264009c7210289 0x3d4009403181ea 0xc601880268027) (w 0x1c432830d0095 0xc202dc33b0012 0x2ac4464031864e 0xb244b580770cda)) (q (w 0x75c2df860d1ada 0x11b400480070abe 0x2ae0dd833b0d52 0x1aa444a806d1131) (w 0x11b401f80ab0676 0xc60088031064e 0x150a036c0070485 0x1b401340ab9352)))) (q (q (q (w 0x21f2018c0310167 0x2222063c007013a 0x136c02540df813a 0x37c063855301ea) (w 0x4e01380310026 0xc4009809d0261 0x4b41dd401388da 0x8444c404b88ae)) (q (w 0x31e018802710f6 0x183403b866d0155 0x2f8c50782c90596 0x2ae0dd85bf0d7e) (w 0x158426d804b130d 0x204055833f0682 0x33f423680090abe 0x4c003811b0016))) (q (q (w 0x4606386bf0022 0x1adc2e4855b0215 0xef41eb8e868097 0xdf402f86490c96) (w 0xd44025861d0422 0x38c35b8511030a 0x1c9c44a855b01ce 0x9c05c801110f6)) (q (w 0x11b401f80130062 0x21a444b802700da 0x4e40a84548023 0xfac3348d7d08dd) (w 0xd3422c859917ca 0x1dc2e386a90c06 0x237a018c1bb0482 0x2a2025c431139a)))))) (q (q (q (q (q (w 0x11b4415887b1232 0x226409f80270042 0x225400480110c66 0x9a40e0806080bf) (w 0x44301833b012e 0x247468b40618d52 0x14043eb87df0e62 0x1b142cb83eb08de)) (q (w 0x259407786630cca 0x180c47786fb155e 0x184021406d8d52 0x44319813f08da) (w 0x30c04f4061912a 0x205c0c180670422 0x21ec44c81a304e2 0xf6c58780270022))) (q (q (w 0x16041ec8393004a 0x1c07680b901ea 0x156c2b9809d0052 0x16c43d402580c2) (w 0x15cc04e80250d52 0x9623680f500c2 0x94008846d00d1 0x232c010888480b7)) (q (w 0x17c02d80850062 0x24003855f0b8e 0x9c012846d0022 0x20ac48c808a8043) (w 0x84013846d0012 0xcec6c240219132 0x94010801104da 0x99412c87868043)))) (q (q (q (w 0x240108022804f 0x150a018c3270043 0x16e5f18a0f0c12 0x11d422b85251785) (w 0x1584020805a80bf 0x21ec07d846d0012 0x84003888d0062 0x152402f405b8022)) (q (w 0x16c06484db0082 0x223443d80fb1056 0x171c01880070abe 0x2cc00880250042) (w 0x22fa010c03f0023 0x24010800b03ba 0x260038011010e 0x21a2008c0a30071))) (q (q (w 0x4408040098012 0x8605680088023 0x24542bf80d50615 0x3f42af8a6f1b46) (w 0x38469785bd04da 0x84003800b0012 0x7c4c340258c06 0x20ac0078008803f)) (q (w 0x132c21b80f88063 0x1ea42b485b50e72 0x1db402880da8073 0x98452c87830072) (w 0x10604080210abe 0x14410d80391b9d 0x6cc02081f303de 0x157c1998337028e))))) (q (q (q (q (w 0x2045a08a6f017e 0x842df800901fa 0x14d427d88f28073 0xf7c37484bd0a76) (w 0x1aec05c855f0096 0x20400480fd156a 0x127444b80390bd2 0xc408b811b000e)) (q (w 0x225444888990012 0xc6022800901c2 0x339c342854507f5 0xccc6328a1502a2) (w 0x106c1fa403986f2 0x319450a8ce70d0a 0x17a439080090d76 0xe4004811704a6))) (q (q (w 0x3f444c8721022e 0x2407080210d76 0x2252018c031112e 0xc400480e1004a) (w 0x133400f4031808a 0xc9c018401f8d7e 0x38412688cc8063 0x1c04380210012)) (q (w 0xc444740398016 0xc9400f81048063 0x1a8407e855f00ea 0x20414480210012) (w 0xc404081dd0062 0x7e01880070072 0x7c2de807d0049 0x1c45180870042)))) (q (q (q (w 0x92c018800901c2 0x21ec00f80210062 0x27a003c0090122 0xe541fd802d0d02) (w 0x4249810713ae 0x2dc07580d70196 0x290c4158007087e 0x2212004c88f111a)) (q (w 0x13405d83971656 0x124c0838b77090e 0x21f443f88290002 0x1c00488830206) (w 0x9d402981268003 0x3bc534878b00ba 0xc4c1f987830e6e 0xcec4a78aa9042e))) (q (q (w 0x413388688013 0x2b2000c89110f6 0x1c00ec01d006a 0x224a000c8910002) (w 0x25fc12e401f800e 0x2ee429d837909f6 0x112c0fd81710626 0x1a7400f833b12b6)) (q (w 0x236a010c8690002 0x13c12e89310702 0x14ec191831309f6 0x5c45dc85b706f2) (w 0xcec4ad801f099e 0x21a4000869d0042 0x434e806b1122 0x4a000c89110d2))))))) (q (q (q (q (q (q (w 0xc4c39c8dcb070a 0x74000887a8027 0xd2c22a4001800e 0x26740908437014a) (w 0x7cc0f780510ad2 0xdc43af856e803b 0x234136878f03d2 0x2b5c20c83a08043)) (q (w 0x6cc00e86f1005e 0x841bc833318ce 0x12f426384d90f72 0x1ed43e585b500e2) (w 0x2343c387830ea6 0xc8c5378b41017e 0xc0938d77064e 0x1a7407e812101d2))) (q (q (w 0x44484021816a 0xf2012c09d0003 0x940038001006a 0x4443c340019122) (w 0x9633687390ad6 0xb61c289891b39 0x400cc0191131 0xbc2ff887a805f)) (q (w 0x1bd4000402f8002 0xe600288888063 0xc6000813d0061 0x5e01880170001) (w 0x5c01e80470311 0x72a020c02f0002 0x1a9c2e08d330a56 0x1162eb86bf09f2)))) (q (q (q (w 0xdbc02484eb1059 0x2282023c00701f6 0x2232024c0071b7a 0x12627c804909d6) (w 0x114003809110e1 0xc400b80470092 0x22440008041005e 0x2200bc0b10003)) (q (w 0x1444008400982d2 0x2c446484b5103e 0xcec00084950056 0x339c60040118d3a) (w 0x20aa015c18305a2 0x223c44c80290022 0x5c00788748023 0x226444780111056))) (q (q (w 0x464158065064e 0x52c44c40098012 0x29a471940178002 0x36744b582c90326) (w 0x14a42ab81bb006e 0xbe2e2833b0002 0xaa018c17311ad 0xc444c88170a22)) (q (w 0x5c446802f112a 0x7c00880010012 0x52c4354009864e 0xae00480cc802f) (w 0x226400b830f1119 0x2a240538088802f 0x35dc0908003102e 0x14445a0811b0ac2))))) (q (q (q (q (w 0x1c8400b886901fa 0x44000802b1132 0x92004c3270012 0x26c423a8457025a) (w 0x2e3418d8549005a 0x8a00bc0c909b6 0x2400080258a52 0x2404c80008057)) (q (w 0xb400b8042805b 0x1a74008802b0d7e 0x10a008c009003e 0x2400f80110b8a) (w 0x2400d80008023 0x2644b888f0022 0x195c041838f01a5 0x2dc28880730c6e))) (q (q (w 0x712008c491087e 0x2b142ca80f10aea 0x3cc19d88ef0592 0x24193846d029e) (w 0xa404e887b015a 0x6e00c8008802f 0xae04a8029864e 0x1e43de84ff08f1)) (q (w 0x24c16d805100aa 0x1a9c00f80f31b76 0x429480a10012 0x5c014801b0056) (w 0x5e2bd8009912e 0x339c2a5840718c1 0xde41ef88950136 0x5fc288833b016a)))) (q (q (q (w 0x241368107092a 0x4447804d002e 0x20ac004804d0b8e 0x3c19388691132) (w 0x1244068400f9056 0x225200bc0090002 0x14a400b888d00da 0x3c004833b0002)) (q (w 0x6e0088000802f 0xc29687d10025 0x46c2b081690292 0x6c44680090676) (w 0xcec55780170b16 0x1a74007801f0b82 0x3a001c8690012 0x24001826d1b0a))) (q (q (w 0x82001c8690676 0x223454f801d0de6 0x1e0c3b480c51132 0x15410d8dcf0e6e) (w 0x6cc0f981ef00a2 0xccc19b830f028e 0x171c1368a6f06f2 0x240008529015a)) (q (w 0xc07e80bf001e 0x9444783270d3a 0x12cc00440018002 0x640008003803e) (w 0xe01f80018006 0x40608899000a 0x2bd44eb80d88013 0x22007c715019e)))))) (q (q (q (q (q (w 0x444d4009864e 0x274004887a8027 0x4d433586608013 0x22c200bc00113da) (w 0x22640068005001e 0x404340058026 0x3c35a8004801f 0x5dc03f4005807a)) (q (w 0x2401a86af01e6 0x2c0c40b400f800e 0xfc00789a510f6 0x21a2007c0010012) (w 0x1bc44c800f0076 0x225c0098005001a 0x70c01f400d9122 0x14000800910d2))) (q (q (w 0x18042d58894800b 0x145c00a835f0fc2 0x21ec00380091126 0x340098869000a) (w 0xc9c0504005912e 0x1416080dd1132 0x4c0068529112e 0xa002c001010e)) (q (w 0x171c00440038886 0x40018086801b 0x3e01a81408007 0x660008009000e) (w 0x6e000800700b1 0x185c3e580bd0c79 0x3412c826f004e 0x7600480010bae)))) (q (q (q (w 0x15da010c0030129 0x37843f684d11a4a 0x53c002844f02d6 0x24010801908da) (w 0x40078020804b 0xe2007c009000e 0xc012800f0122 0x22da012c001010e)) (q (w 0x8400c80050066 0x3562003c009000e 0x2b12013c00900ae 0x96400e8a831c9e) (w 0x175c001800d04ca 0x760048001000a 0x26cc20a89ff16a1 0x745eb8643015e))) (q (q (w 0xc6c00bc027002e 0x1c2eb806300f6 0x94002800d0006 0x64079846d19fe) (w 0x1e00080090042 0x14003803310dd 0x240108019004a 0x140198020800f)) (q (w 0x24444040198012 0x1c01280030032 0xc0114007801e 0x23a007c0070a52) (w 0x181c0c98397160a 0x23340dd85ab14e6 0x22d424885110022 0x21c0018005001a))))) (q (q (q (w 0x24000801b000e 0x754129837c8023 0x1c7c00a835f0c02 0x47435181850022) (w 0xc00281310036 0x4004800f000e 0x66001887a8023 0x21e4079807b002d)) (q (w 0xc6c00385290006 0x44350800d0042 0x3c002801f0bae 0x752001c0010012) (w 0x1ec00e80150c02 0xc6c00c800310d2 0x840038529003e 0x24008800f000a))) (w 0x24400c40018002 0x4a000c44b0002 0x10016 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h30 h36 h44 h58 h60 h64 h79 h92 h100 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3865,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u92 Z1035 92),(R u101 Z1998 101),Z2806⟩,⟨⟨(R Z349 u69 69),Z4070,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1217,Z2206,(R u121 Z2938 121)⟩,⟨Z542,(R u30 (R u21 Z1456 21) 30),(R Z2404 u15 15),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u79 Z811 79),Z1729,Z2589,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3917,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1105 85),Z2051,Z2841⟩,⟨⟨(R u1 Z415 1),Z4116,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1248 57),(R u37 Z2278 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u30 Z1513 30),(R u79 Z2426 79),Z3304⟩,⟨Z920,(R (R Z1789 u33 33) u36 36),Z2630,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4019,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),(R u121 Z2096 121),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u14 Z466 14),Z4141,(R u14 Z466 14),(R u14 Z466 14)⟩,Z1341,Z2332,(R u57 Z3111 57)⟩,⟨(R u30 (R u14 Z683 14) 30),Z1571,Z2472,Z3351⟩,⟨Z954,(R u37 Z1906 37),(R u60 Z2658 60),Z3668⟩⟩,⟨⟨⟨Z179,Z4046,Z179,Z179⟩,Z1193,Z2164,(R u57 Z2922 57)⟩,⟨Z500,(R u92 Z1423 92),Z2356,Z3205⟩,⟨(R u79 Z775 79),(R u79 Z1591 79),Z2547,Z3430⟩,⟨Z990,(R u101 Z1941 101),Z2770,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3871,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1050 21),Z2019,Z2814⟩,⟨⟨Z371,Z4077,Z371,Z371⟩,Z1221,Z2219,(R u121 Z2942 121)⟩,⟨Z547,(R u85 Z1488 85),Z2411,Z3258⟩,⟨Z822,(R (R Z1735 u33 33) u36 36),Z2593,Z3525⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3925,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1128 u94 94),(R Z2058 u100 100),Z2851⟩,⟨⟨(R Z429 u137 137),Z4123,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u121 Z1268 121),(R u37 Z2290 37),(R u57 Z3012 57)⟩,⟨(R u92 Z603 92),(R u30 (R u14 Z1517 14) 30),Z2435,(R Z3315 u124 124)⟩,⟨Z927,Z1811,Z2642,Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4026,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1167 85),(R Z2112 u97 97),Z2889⟩,⟨⟨(R u14 Z472 14),Z4150,(R u14 Z472 14),(R u14 Z472 14)⟩,(R (R Z1362 u28 28) u155 155),(R u14 Z2339 14),(R Z3129 u53 53)⟩,⟨(R u30 (R u14 Z690 14) 30),(R Z1577 u15 15),Z2482,Z3373⟩,⟨(R Z962 u17 17),(R u37 Z1910 37),Z2674,Z3691⟩⟩,⟨⟨⟨(R u14 Z262 14),(R (R Z4053 u36 36) u100 100),(R u14 Z262 14),(R u14 Z262 14)⟩,Z1197,Z2168,(R u57 Z2926 57)⟩,⟨Z512,(R u92 Z1431 92),Z2367,(R Z3209 u94 94)⟩,⟨(R u14 Z789 14),Z1597,Z2557,Z3488⟩,⟨Z1001,(R u37 Z1961 37),Z2790,Z3810⟩⟩⟩,⟨⟨⟨⟨Z35,Z3901,Z35,Z35⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2026,(R Z2827 u53 53)⟩,⟨⟨Z400,(R (R Z4105 u36 36) u100 100),Z400,Z400⟩,Z1225,Z2250,(R u121 Z2977 121)⟩,⟨Z554,(R u30 Z1501 30),(R u79 Z2415 79),Z3262⟩,⟨Z894,Z1758,Z2606,Z3557⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3931,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1133 21),Z2064,(R Z2858 u117 117)⟩,⟨⟨(R u65 Z446 65),Z4129,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1280 121),(R u101 Z2307 101),(R u121 Z3036 121)⟩,⟨(R u14 Z625 14),(R u30 Z1522 30),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3319⟩,⟨(R Z932 u81 81),(R u37 Z1875 37),Z2646,Z3645⟩⟩,⟨⟨⟨Z149,Z4033,Z149,Z149⟩,(R u85 Z1171 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2907⟩,⟨⟨(R u14 Z476 14),Z4164,(R u14 Z476 14),(R u14 Z476 14)⟩,(R (R Z1366 u28 28) u155 155),Z2343,(R u121 Z3143 121)⟩,⟨(R u79 Z752 79),(R u79 Z1582 79),Z2486,Z3384⟩,⟨Z972,(R u101 Z1932 101),(R (R Z2697 u100 100) u124 124),Z3703⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u15 15),Z4057,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,Z1202,Z2183,(R u121 Z2930 121)⟩,⟨Z521,(R (R u92 Z1442 92) u124 124),Z2382,Z3226⟩,⟨(R u14 Z793 14),(R u30 Z1608 30),(R (R Z2565 u58 58) u178 178),Z3496⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1973 37),Z2794,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3908,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1080 21),(R Z2037 u36 36),Z2837⟩,⟨⟨Z404,(R (R Z4112 u36 36) u100 100),Z404,Z404⟩,Z1235,(R (R Z2273 u100 100) u124 124),(R u121 Z2981 121)⟩,⟨Z558,(R u30 Z1507 30),Z2420,Z3294⟩,⟨Z899,Z1782,(R Z2616 u179 179),Z3609⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3938,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1143 21),(R u57 Z2076 57),Z2869⟩,⟨⟨(R u14 Z460 14),Z4134,(R u14 Z460 14),(R u14 Z460 14)⟩,(R u30 Z1305 30),(R u101 Z2322 101),(R u121 Z3040 121)⟩,⟨(R u79 Z660 79),Z1558,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3325⟩,⟨Z944,(R u101 Z1891 101),Z2651,Z3661⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4040,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1189,Z2152,Z2911⟩,⟨Z483,Z1384,(R u14 Z2347 14),Z3158⟩,⟨(R u79 Z767 79),Z1586,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3424⟩,⟨(R Z983 u81 81),(R u101 Z1937 101),Z2765,Z3754⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4064,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1213,(R (R Z2192 u44 44) u171 171),(R u121 Z2934 121)⟩,⟨(R Z533 u15 15),(R (R u92 Z1446 92) u124 124),Z2388,(R (R Z3232 u64 64) u191 191)⟩,⟨Z797,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2579,Z3503⟩,⟨(R u92 Z1026 92),(R u101 Z1987 101),Z2798,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1038,(R u101 Z2000 101),Z2811⟩,⟨⟨Z353,Z4071,Z353,Z353⟩,Z1218,Z2213,(R u121 Z2939 121)⟩,⟨(R u79 Z543 79),(R u21 Z1458 21),(R Z2406 u15 15),Z3251⟩,⟨(R u79 Z812 79),Z1730,Z2590,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3922,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1106 85),Z2052,Z2842⟩,⟨⟨(R u1 Z417 1),Z4117,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1251 57),(R u37 Z2281 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u30 (R u14 Z1514 14) 30),(R u79 Z2427 79),Z3305⟩,⟨Z922,Z1808,Z2632,Z3632⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4022 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1158 85),(R u121 Z2100 121),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z469,Z4144,Z469,Z469⟩,Z1352,(R u14 Z2333 14),(R u57 Z3112 57)⟩,⟨(R u30 (R u14 Z687 14) 30),(R Z1574 u15 15),Z2473,Z3352⟩,⟨Z956,(R u37 Z1907 37),Z2660,Z3670⟩⟩,⟨⟨⟨Z184,Z4048,Z184,Z184⟩,Z1194,Z2165,(R u57 Z2923 57)⟩,⟨Z501,(R u92 Z1425 92),Z2358,(R Z3206 u94 94)⟩,⟨(R u79 Z776 79),Z1592,Z2548,Z3445⟩,⟨Z992,Z1958,(R Z2776 u53 53),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3872,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2020,Z2815⟩,⟨⟨(R Z374 u136 136),Z4078,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1222,Z2220,(R u121 Z2943 121)⟩,⟨Z548,(R u85 Z1490 85),(R u79 Z2412 79),Z3259⟩,⟨Z823,Z1755,Z2594,Z3545⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3928 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1129,(R Z2060 u100 100),Z2852⟩,⟨⟨(R u65 Z434 65),Z4124,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1271 121),(R u37 Z2291 37),(R u57 Z3013 57)⟩,⟨(R u92 Z607 92),(R u30 Z1518 30),Z2437,(R Z3316 u124 124)⟩,⟨Z928,(R (R Z1813 u97 97) u100 100),Z2643,Z3641⟩⟩,⟨⟨⟨Z141,Z4027,Z141,Z141⟩,(R u85 Z1168 85),Z2117,Z2895⟩,⟨⟨Z473,Z4152,Z473,Z473⟩,(R (R Z1363 u28 28) u155 155),Z2340,(R u121 Z3132 121)⟩,⟨(R u30 (R u14 Z691 14) 30),(R Z1578 u15 15),Z2483,Z3378⟩,⟨Z967,(R u37 Z1911 37),Z2677,Z3694⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4054,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1199,Z2169,(R u57 Z2927 57)⟩,⟨Z515,(R u92 Z1432 92),Z2369,(R Z3210 u94 94)⟩,⟨(R u14 Z790 14),(R u79 Z1598 79),Z2560,Z3489⟩,⟨Z1005,(R u37 Z1969 37),Z2791,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3902,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1076,Z2031,(R Z2829 u53 53)⟩,⟨⟨Z401,(R (R Z4106 u36 36) u100 100),Z401,Z401⟩,Z1226,Z2253,(R u121 Z2978 121)⟩,⟨(R u79 Z555 79),(R u30 (R u14 Z1503 14) 30),Z2416,Z3263⟩,⟨Z896,(R (R Z1760 u97 97) u100 100),Z2610,Z3604⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3932,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1140 21),(R u57 Z2067 57),Z2859⟩,⟨⟨(R u65 Z450 65),Z4131,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1282 u81 81),(R u101 Z2310 101),(R u121 Z3037 121)⟩,⟨(R (R Z644 u5 5) u15 15),Z1553,(R (R Z2457 u44 44) u176 176),Z3321⟩,⟨Z936,(R u37 Z1879 37),Z2647,Z3647⟩⟩,⟨⟨⟨Z152,Z4034,Z152,Z152⟩,Z1182,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2908⟩,⟨⟨(R u14 Z477 14),Z4167,(R u14 Z477 14),(R u14 Z477 14)⟩,(R u92 Z1372 92),(R u14 Z2344 14),(R u121 Z3144 121)⟩,⟨(R u79 Z756 79),Z1583,Z2487,Z3388⟩,⟨Z980,(R u101 Z1933 101),(R (R Z2699 u100 100) u124 124),Z3706⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u15 15),Z4058,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z1203,Z2185,(R u121 Z2931 121)⟩,⟨Z522,(R (R u92 Z1443 92) u124 124),Z2383,Z3227⟩,⟨Z794,(R u30 Z1609 30),(R (R Z2566 u58 58) u178 178),Z3498⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z1983 u167 167),Z2795,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3910,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u30 (R u21 Z1081 21) 30),Z2045,Z2838⟩,⟨⟨Z405,(R (R Z4113 u36 36) u100 100),Z405,Z405⟩,(R u57 Z1239 57),(R (R Z2274 u100 100) u124 124),(R u121 Z2982 121)⟩,⟨Z565,(R u30 (R u14 Z1510 14) 30),(R u79 Z2421 79),Z3298⟩,⟨Z903,Z1785,(R Z2618 u179 179),Z3610⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3939,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1144 21),(R u57 Z2080 57),Z2875⟩,⟨⟨Z462,Z4137,Z462,Z462⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2325,(R u121 Z3041 121)⟩,⟨(R (R Z669 u69 69) u78 78),Z1560,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3326⟩,⟨Z945,(R u101 Z1895 101),(R u60 Z2652 60),Z3663⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4041,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1190,Z2154,(R u57 Z2919 57)⟩,⟨Z489,Z1393,(R u14 Z2348 14),(R u30 Z3178 30)⟩,⟨(R u79 Z772 79),(R u79 Z1587 79),(R u121 Z2516 121),Z3425⟩,⟨(R Z985 u81 81),(R u101 Z1938 101),Z2766,Z3755⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R Z4067 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1214,(R (R Z2193 u44 44) u171 171),(R u121 Z2935 121)⟩,⟨(R Z534 u15 15),(R u30 (R u21 Z1449 21) 30),Z2390,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u79 Z808 79),(R u92 Z1637 92),Z2583,Z3505⟩,⟨(R u92 Z1029 92),(R u101 Z1995 101),Z2799,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3867,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1044 21),Z2009,Z2812⟩,⟨⟨Z365,Z4072,Z365,Z365⟩,Z1219,Z2217,(R u121 Z2940 121)⟩,⟨(R u79 Z544 79),(R u21 Z1462 21),(R Z2408 u15 15),Z3252⟩,⟨(R u79 Z813 79),Z1732,Z2591,Z3522⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3923,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1109 85),Z2053,Z2849⟩,⟨⟨(R u1 Z420 1),Z4120,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1256 u17 17),(R u37 Z2284 37),(R u57 Z3010 57)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u30 Z1515 30),(R u79 Z2428 79),Z3306⟩,⟨Z924,Z1809,Z2639,Z3633⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4024,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1159 85),(R u121 Z2102 121),Z2887⟩,⟨⟨(R u14 Z470 14),Z4146,(R u14 Z470 14),(R u14 Z470 14)⟩,Z1355,Z2335,(R u57 Z3117 57)⟩,⟨(R u30 (R u14 Z688 14) 30),Z1575,Z2474,Z3353⟩,⟨(R Z957 u17 17),(R u37 Z1908 37),(R u60 Z2662 60),Z3689⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4049,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1195,Z2166,(R u57 Z2924 57)⟩,⟨Z505,(R u92 Z1426 92),Z2361,(R Z3207 u94 94)⟩,⟨Z777,(R u79 Z1595 79),Z2551,Z3447⟩,⟨Z995,(R u37 Z1959 37),(R Z2777 u53 53),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),Z2021,Z2823⟩,⟨⟨(R Z375 u136 136),(R (R Z4103 u36 36) u100 100),(R Z375 u136 136),(R Z375 u136 136)⟩,Z1223,Z2221,(R u121 Z2944 121)⟩,⟨(R u79 Z550 79),(R u85 Z1493 85),Z2413,Z3260⟩,⟨(R Z829 u78 78),Z1756,Z2600,Z3546⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3929,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1130 21),(R Z2062 u100 100),(R Z2855 u117 117)⟩,⟨⟨(R u65 Z437 65),Z4125,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1274 121),(R Z2299 u173 173),(R u57 Z3014 57)⟩,⟨(R u92 Z610 92),(R u30 (R u14 Z1519 14) 30),Z2439,Z3317⟩,⟨Z929,(R (R Z1814 u97 97) u100 100),Z2644,Z3642⟩⟩,⟨⟨⟨Z146,Z4030,Z146,Z146⟩,(R u85 Z1169 85),Z2124,Z2901⟩,⟨⟨Z474,Z4153,Z474,Z474⟩,(R (R Z1364 u28 28) u155 155),Z2341,(R u121 Z3137 121)⟩,⟨(R (R u14 Z693 14) u142 142),(R Z1579 u15 15),Z2484,Z3380⟩,⟨Z969,(R u37 Z1912 37),Z2680,Z3696⟩⟩,⟨⟨⟨Z285,Z4055,Z285,Z285⟩,Z1200,Z2170,(R u57 Z2928 57)⟩,⟨Z516,(R u92 Z1434 92),Z2372,Z3211⟩,⟨(R u14 Z791 14),(R u79 Z1599 79),(R (R Z2562 u58 58) u178 178),Z3491⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1970 37),Z2792,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3903,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1077 21),(R Z2033 u36 36),(R Z2830 u53 53)⟩,⟨⟨Z402,(R (R Z4107 u36 36) u100 100),Z402,Z402⟩,Z1228,Z2256,(R u121 Z2979 121)⟩,⟨(R u79 Z556 79),(R u30 Z1504 30),(R u79 Z2417 79),Z3292⟩,⟨Z897,(R (R Z1761 u97 97) u100 100),Z2613,Z3606⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3933,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1141 21),(R u57 Z2070 57),Z2862⟩,⟨⟨Z455,Z4132,Z455,Z455⟩,Z1288,(R u101 Z2313 101),(R u121 Z3038 121)⟩,⟨(R u79 Z656 79),Z1554,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3322⟩,⟨Z941,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2648,Z3649⟩⟩,⟨⟨⟨Z155,Z4035,Z155,Z155⟩,Z1187,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2909⟩,⟨(R u14 Z478 14),(R u92 Z1375 92),(R u14 Z2345 14),(R u121 Z3150 121)⟩,⟨(R u79 Z762 79),Z1584,Z2488,Z3420⟩,⟨Z981,(R u101 Z1934 101),Z2753,Z3749⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),Z4061,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1205,Z2188,(R u121 Z2932 121)⟩,⟨Z528,(R (R u92 Z1444 92) u124 124),Z2385,Z3228⟩,⟨Z795,Z1614,(R (R Z2567 u58 58) u178 178),Z3500⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1985 101),Z2796,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3911,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1083 21),Z2046,Z2839⟩,⟨⟨(R u1 Z408 1),Z4114,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1242 57),(R (R Z2275 u100 100) u124 124),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z566,(R u30 Z1511 30),(R u79 Z2424 79),Z3299⟩,⟨(R Z906 u17 17),(R (R Z1787 u33 33) u36 36),(R Z2619 u179 179),Z3611⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4017,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1154 u151 151),(R Z2086 u33 33),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z463,Z4139,Z463,Z463⟩,(R u92 Z1328 92),Z2329,Z3105⟩,⟨(R u30 (R u14 Z674 14) 30),Z1562,Z2462,Z3327⟩,⟨Z946,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2654,Z3665⟩⟩,⟨⟨⟨Z175,Z4042,Z175,Z175⟩,Z1191,Z2156,(R u57 Z2920 57)⟩,⟨Z495,(R u92 Z1421 92),(R u14 Z2349 14),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z773 79),Z1588,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3427⟩,⟨(R Z988 u81 81),(R u101 Z1939 101),Z2767,Z3756⟩⟩,⟨⟨⟨Z336,Z4068,Z336,Z336⟩,Z1215,(R (R Z2194 u44 44) u171 171),(R u121 Z2936 121)⟩,⟨(R Z538 u15 15),(R u30 (R u21 Z1452 21) 30),Z2394,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u79 Z809 79),(R Z1656 u94 94),Z2586,Z3506⟩,⟨(R u92 Z1030 92),(R u101 Z1996 101),(R Z2802 u117 117),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3868,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1046 21),Z2011,Z2813⟩,⟨⟨Z366,Z4075,Z366,Z366⟩,Z1220,Z2218,(R u121 Z2941 121)⟩,⟨(R u79 Z545 79),(R u85 Z1487 85),Z2409,Z3257⟩,⟨Z820,(R (R Z1734 u33 33) u36 36),Z2592,Z3524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3924,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1112 85),Z2057,Z2850⟩,⟨⟨(R u1 Z421 1),Z4122,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1265 121),(R u37 Z2287 37),(R u57 Z3011 57)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u30 (R u14 Z1516 14) 30),Z2429,Z3310⟩,⟨Z925,Z1810,Z2641,Z3635⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4025,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1166 85),(R u121 Z2106 121),Z2888⟩,⟨⟨(R u14 Z471 14),Z4147,(R u14 Z471 14),(R u14 Z471 14)⟩,Z1358,(R u14 Z2336 14),(R u57 Z3118 57)⟩,⟨(R u14 Z689 14),(R Z1576 u15 15),Z2479,Z3359⟩,⟨(R Z959 u17 17),(R u37 Z1909 37),(R u60 Z2665 60),Z3690⟩⟩,⟨⟨⟨Z247,Z4050,Z247,Z247⟩,Z1196,Z2167,(R u57 Z2925 57)⟩,⟨(R Z507 u78 78),(R u92 Z1428 92),Z2366,(R Z3208 u94 94)⟩,⟨(R u14 Z788 14),(R u79 Z1596 79),Z2553,Z3449⟩,⟨Z996,(R u37 Z1960 37),(R Z2778 u53 53),Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3900,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1066 85),Z2025,Z2824⟩,⟨⟨(R Z377 u136 136),(R (R Z4104 u36 36) u100 100),(R Z377 u136 136),(R Z377 u136 136)⟩,Z1224,Z2222,(R u121 Z2945 121)⟩,⟨(R u79 Z551 79),(R Z1496 u94 94),Z2414,Z3261⟩,⟨Z883,Z1757,Z2604,Z3551⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3930,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1131 21),(R Z2063 u100 100),(R Z2856 u117 117)⟩,⟨⟨(R u65 Z441 65),Z4126,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1277 121),(R u101 Z2304 101),(R u57 Z3015 57)⟩,⟨Z613,(R u30 (R u14 Z1520 14) 30),Z2444,Z3318⟩,⟨(R Z930 u81 81),(R u37 Z1873 37),Z2645,Z3644⟩⟩,⟨⟨⟨Z147,Z4032,Z147,Z147⟩,(R u85 Z1170 85),Z2135,Z2906⟩,⟨⟨Z475,Z4163,Z475,Z475⟩,(R (R Z1365 u28 28) u155 155),(R u14 Z2342 14),(R u121 Z3138 121)⟩,⟨(R u79 Z751 79),Z1580,Z2485,Z3382⟩,⟨Z971,(R u37 Z1913 37),Z2686,Z3697⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4056,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1201,Z2181,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z520,(R u92 Z1437 92),(R Z2377 u78 78),Z3225⟩,⟨(R u14 Z792 14),Z1606,(R (R Z2563 u58 58) u178 178),Z3495⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1972 37),Z2793,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3906 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u30 (R u21 Z1078 21) 30),(R Z2034 u36 36),(R Z2832 u53 53)⟩,⟨⟨Z403,(R (R Z4110 u36 36) u100 100),Z403,Z403⟩,Z1230,Z2262,(R u121 Z2980 121)⟩,⟨(R u79 Z557 79),(R u30 (R u14 Z1506 14) 30),(R u79 Z2418 79),Z3293⟩,⟨Z898,Z1765,(R Z2615 u179 179),Z3608⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3936,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1142 21),(R u57 Z2074 57),Z2863⟩,⟨⟨Z459,Z4133,Z459,Z459⟩,(R u30 Z1293 30),(R u101 Z2320 101),(R u121 Z3039 121)⟩,⟨(R u79 Z657 79),Z1557,(R (R Z2459 u64 64) u176 176),Z3323⟩,⟨Z943,(R u101 Z1889 101),(R u60 Z2649 60),Z3651⟩⟩,⟨⟨⟨Z158,(R (R Z4038 u36 36) u100 100),Z158,Z158⟩,Z1188,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2910⟩,⟨Z479,(R u92 Z1376 92),Z2346,(R Z3155 u117 117)⟩,⟨(R u79 Z764 79),(R u79 Z1585 79),(R u57 Z2490 57),Z3422⟩,⟨Z982,(R u101 Z1936 101),Z2764,Z3752⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4063,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1206,(R (R Z2191 u44 44) u171 171),(R u121 Z2933 121)⟩,⟨Z532,(R (R u92 Z1445 92) u124 124),Z2387,Z3231⟩,⟨Z796,(R u30 Z1620 30),Z2574,Z3501⟩,⟨(R u92 Z1024 92),(R u101 Z1986 101),Z2797,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3914,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u30 (R u21 Z1085 21) 30),Z2047,Z2840⟩,⟨⟨(R u1 Z414 1),Z4115,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1245 57),Z2276,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z567,(R u30 (R u14 Z1512 14) 30),Z2425,Z3300⟩,⟨(R Z908 u17 17),(R (R Z1788 u33 33) u36 36),Z2627,Z3612⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4018,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1156 85),(R u121 Z2093 121),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u14 Z465 14),Z4140,(R u14 Z465 14),(R u14 Z465 14)⟩,(R Z1339 u94 94),Z2330,(R u57 Z3106 57)⟩,⟨(R u30 (R u14 Z681 14) 30),Z1566,Z2467,Z3328⟩,⟨Z953,Z1905,(R u60 Z2656 60),Z3666⟩⟩,⟨⟨⟨Z178,Z4043,Z178,Z178⟩,Z1192,Z2158,(R u57 Z2921 57)⟩,⟨Z499,(R u92 Z1422 92),Z2350,Z3187⟩,⟨(R u79 Z774 79),(R u79 Z1589 79),Z2541,Z3428⟩,⟨Z989,(R u101 Z1940 101),Z2768,Z3757⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4069,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1216,(R (R Z2195 u44 44) u171 171),(R u121 Z2937 121)⟩,⟨(R u79 Z539 79),(R u30 (R u21 Z1455 21) 30),Z2399,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u79 Z810 79),Z1712,Z2588,Z3517⟩,⟨(R u92 Z1033 92),(R u101 Z1997 101),(R Z2803 u117 117),Z3854⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
