import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2612790 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 105563585773596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331929608) (lf 8486466154191170060422) (lf 893035)) (node (node (lf 9887797121270329483268) (lf 15772057652) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62126769446959) (lf 16040730831) (lf 2072827)) (node (node (lf 954862087519248530) (lf 138553498501216) (lf 954862087519248530) (lf 954862087519248530)) (lf 1531963) (lf 14564384967) (lf 3522841)) (node (lf 2214846481) (lf 12819226783) (lf 53332690051153) (lf 3490133))) (node (node (node (lf 9463472261) (lf 105563719991326) (lf 9463472261) (lf 9463472261)) (lf 10994736881380318609442) (lf 119310502125705) (lf 132507057627309)) (node (node (lf 113811198713999) (lf 13422362691) (lf 113811198713999) (lf 113811198713999)) (lf 106114751766697) (lf 62128917192777) (lf 139104127525053)) (node (lf 1269787) (lf 35738221977629) (lf 14832853147) (lf 3162411)) (node (lf 106113677910173) (lf 7121298999747529801888) (lf 1153045214430625952) (lf 3195245))) (node (node (node (lf 11208302727) (lf 13422362659) (lf 11208302727) (lf 11208302727)) (lf 7315234829) (lf 1794253) (lf 16040911023)) (node (node (lf 1220755) (lf 1597560) (lf 1220755) (lf 1220755)) (lf 12550840499) (lf 132505178579089) (lf 17248952513)) (node (lf 51129237020685) (lf 139101174472885) (lf 105181121517887267174711324) (lf 3211583)) (node (lf 29139809902597) (lf 11953832472922519257092) (lf 131407277777095) (lf 3449251))) (node (node (node (lf 4899086345) (lf 123156577386536) (lf 4899086345) (lf 4899086345)) (lf 7449468967) (lf 14832771277) (lf 9445818464107210014896)) (node (node (lf 5704491029) (lf 15772319828) (lf 5704491029) (lf 5704491029)) (lf 846777897163571364) (lf 51132995510293) (lf 3416479)) (node (lf 8117414157133615890572) (lf 1432179870104240174) (lf 139103053652125) (lf 3424585)) (node (lf 56627600613383) (lf 56630687899719) (lf 66528037642313) (lf 105562780467216)))) (node (node (node (node (lf 1204359) (lf 116558702215196) (lf 1204359) (lf 1204359)) (lf 97318121808009) (lf 44535120453641) (lf 1925347)) (node (node (lf 112710479093893) (lf 12885450816) (lf 112710479093893) (lf 112710479093893)) (lf 62126769446957) (lf 16040714383) (lf 2056379)) (node (node (lf 1761427) (lf 15436021862) (lf 1761427) (lf 1761427)) (lf 12685107355) (lf 119311441764553) (lf 3178789)) (node (lf 53328528793617) (lf 1581121) (lf 1585320401457348640) (lf 3359067))) (node (node (node (lf 10000375941) (lf 117658348077086) (lf 10000375941) (lf 10000375941)) (lf 1532079) (lf 128107132035209) (lf 9298240007368015970476)) (node (node (lf 44531361882121) (lf 14362001475) (lf 44531361882121) (lf 44531361882121)) (lf 132504104607917) (lf 101553901283135817486237712) (lf 1139548160517701820)) (node (lf 87421711769747) (lf 68723839311901) (lf 53332555817045) (lf 3309867)) (node (lf 123708011454623) (lf 9445602264933327044768) (lf 15906660549) (lf 3162479))) (node (node (node (lf 1368199) (lf 15435874339) (lf 1368199) (lf 1368199)) (lf 12684992677) (lf 1053962173398220994) (lf 1974385)) (node (node (lf 1269907) (lf 117661166649416) (lf 1269907) (lf 1269907)) (lf 12550824083) (lf 132506252353681) (lf 141304224555201)) (node (lf 85837127663781805736230924) (lf 103915996946589) (lf 139103053766869) (lf 3375425)) (node (lf 95119098552453) (lf 112713432342661) (lf 1071984270166999238) (lf 3187075))) (node (node (node (lf 110510650499207) (lf 131952670539816) (lf 110510650499207) (lf 110510650499207)) (lf 11879702671) (lf 15906480325) (lf 9445818463007429755056)) (node (node (lf 46732801187861) (lf 123159664394326) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163456660) (lf 186922681532436) (lf 3383707)) (node (lf 10551960966121102983182) (lf 12953575611) (lf 9298167940976811278492) (lf 3162443)) (node (lf 11342766215) (lf 98531217821735768159698950) (lf 16175145191) (lf 116557896908816)))) (node (node (node (node (lf 1089541) (lf 10469859356) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 12101424440460528091144) (lf 68727060930605)) (node (node (lf 918828892453707908) (lf 117660629778496) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446929) (lf 62127843434569) (lf 208915598770268)) (node (node (lf 1761415) (lf 983147) (lf 1761415) (lf 1761415)) (lf 16845856923) (lf 119311374647496) (lf 3326245)) (node (lf 6509830173) (lf 1441187619047702576) (lf 123709890961569) (lf 3375457))) (node (node (node (lf 13221666949) (lf 15771877406) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 8560226109437932765320) (lf 13503516619794991923246)) (node (node (lf 6493974569610265067656) (lf 15435874371) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030800529) (lf 132506252353743) (lf 140754267521214)) (node (lf 120409073885339) (lf 106115557187765) (lf 53332555767885) (lf 3326257)) (node (lf 123708011454609) (lf 581699) (lf 15906414757) (lf 3441009))) (node (node (node (lf 1140924423) (lf 16912449571) (lf 1140924423) (lf 1140924423)) (lf 15906349229) (lf 7315529805) (lf 13577312605488510992432)) (node (node (lf 14161240211) (lf 15772221512) (lf 14161240211) (lf 14161240211)) (lf 169328817643540) (lf 14430150867) (lf 3187075)) (node (lf 103914654638229) (lf 7084401006900703232156) (lf 139103322218709) (lf 3506497)) (node (lf 11342749829) (lf 14295867589) (lf 1071983720075411622) (lf 3441021))) (node (node (node (lf 110512261111941) (lf 12080144436) (lf 110512261111941) (lf 110512261111941)) (lf 16040583343) (lf 15906480269) (lf 1859795)) (node (node (lf 117108525670547) (lf 131955757547606) (lf 117108525670547) (lf 117108525670547)) (lf 1466535) (lf 121510330671253) (lf 3457297)) (node (lf 12819112095) (lf 12953575583) (lf 53332690034719) (lf 3293515)) (node (lf 15503515783) (lf 127008023060679) (lf 132506789404841) (lf 9664552976)))) (node (node (node (node (lf 2483134469) (lf 138548935098396) (lf 2483134469) (lf 2483134469)) (lf 385069) (lf 119310502125765) (lf 16175177933)) (node (node (lf 87420906365063) (lf 15772155968) (lf 87420906365063) (lf 87420906365063)) (lf 132503030849705) (lf 53331750395977) (lf 1711436585126035516)) (node (node (lf 18790744084) (lf 16107110512) (lf 18790744084) (lf 18790744084)) (lf 35738222026781) (lf 6376104027) (lf 3424553)) (node (lf 6509830161) (lf 1441187618913386528) (lf 123709622460577) (lf 3490145))) (node (node (node (lf 2617319431) (lf 11274616867) (lf 2617319431) (lf 2617319431)) (lf 4094009381) (lf 745549) (lf 16175194319)) (node (node (lf 7674638256168252850312) (lf 1925315) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855234388183685070992) (lf 132505178579145) (lf 17249050865)) (node (lf 981886983818403986) (lf 139100906021045) (lf 53332555702301) (lf 3506485)) (node (lf 303139) (lf 1859779) (lf 129757540286628) (lf 3539313))) (node (node (node (lf 1140924421) (lf 13087604776) (lf 1140924421) (lf 1140924421)) (lf 3288719399) (lf 5167947789) (lf 141303419363565)) (node (node (lf 5704425491) (lf 117661971955796) (lf 5704425491) (lf 5704425491)) (lf 101716973740197) (lf 14430134419) (lf 3260675)) (node (lf 8117288054694580748428) (lf 9298023808193998979228) (lf 139103322218653) (lf 3227973)) (node (lf 12148056197) (lf 7822338331541218279556) (lf 62129454243881) (lf 85771570872336))) (node (node (node (lf 900812293645844612) (lf 117659824472116) (lf 900812293645844612) (lf 900812293645844612)) (lf 35737416622121) (lf 7449747535) (lf 991335)) (node (node (lf 117110136348821) (lf 15033262176) (lf 117110136348821) (lf 117110136348821)) (lf 12416622761) (lf 990909030104334484) (lf 3408153)) (node (lf 2214846493) (lf 12953575583) (lf 52232909938719) (lf 3342673)) (node (lf 57727649128485) (lf 127007486173319) (lf 15638012073) (lf 86871887822876))))) (node (node (node (node (node (lf 1106053) (lf 10469531676) (lf 1106053) (lf 1106053)) (lf 10920940892388331913224) (lf 8486466157489704943750) (lf 909419)) (node (node (lf 86321394720901) (lf 131953475846196) (lf 86321394720901) (lf 86321394720901)) (lf 35737416605737) (lf 14027448463) (lf 16980599003)) (node (node (lf 954862087519248516) (lf 15435915366) (lf 954862087519248516) (lf 954862087519248516)) (lf 4228358203) (lf 14430134471) (lf 3490077)) (node (lf 4362346527) (lf 1564847) (lf 53332690051105) (lf 3539285))) (node (node (node (lf 10000343173) (lf 13087522846) (lf 10000343173) (lf 10000343173)) (lf 1433773) (lf 128106595147913) (lf 16980484301)) (node (node (lf 113811198828687) (lf 13423370312) (lf 113811198828687) (lf 113811198828687)) (lf 97318390276241) (lf 53331750363153) (lf 1153060609606910172)) (node (lf 17044376608787) (lf 68723839311925) (lf 14698569883) (lf 3195179)) (node (lf 123705863954589) (lf 9445602264933595545776) (lf 1153045214162190496) (lf 3244397))) (node (node (node (lf 13355786375) (lf 14227767331) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 1695939) (lf 131407143362735)) (node (node (lf 10403094675) (lf 16912449603) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 132506252353737) (lf 17248821441)) (node (lf 51131384569877) (lf 106115557073053) (lf 123709890978005) (lf 3277119)) (node (lf 10773096719422698307588) (lf 11953868503918561476612) (lf 131407277777063) (lf 3473785))) (node (node (node (lf 40134926016521) (lf 126455112319016) (lf 40134926016521) (lf 40134926016521)) (lf 91277957943850287122137102) (lf 15906513101) (lf 8892402629997261095088)) (node (node (lf 3556941829) (lf 131955623329876) (lf 3556941829) (lf 3556941829)) (lf 846777897163571348) (lf 186923151433796) (lf 3449251)) (node (lf 1302559) (lf 1432179870104240158) (lf 9298167940976811344076) (lf 3457353)) (node (lf 10847144907794593103878) (lf 47833655336967) (lf 66528037642281) (lf 9664225296)))) (node (node (node (node (lf 1597575) (lf 117658213859356) (lf 1597575) (lf 1597575)) (lf 101716168319113) (lf 57729796874309) (lf 2056427)) (node (node (lf 112711552966797) (lf 13087801408) (lf 112711552966797) (lf 112711552966797)) (lf 35737416572945) (lf 1071971074416623758) (lf 16846119099)) (node (node (lf 1302663) (lf 138553901154406) (lf 1302663) (lf 1302663)) (lf 16845873339) (lf 123709622509769) (lf 3195173)) (node (lf 53330676293663) (lf 35738356260897) (lf 1585320401457250336) (lf 3277149))) (node (node (node (lf 11074117765) (lf 123155906297886) (lf 11074117765) (lf 11074117765)) (lf 1925295) (lf 128107668906121) (lf 1957999)) (node (node (lf 82209907429036952849055752) (lf 14362894422) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030833297) (lf 123709085573321) (lf 1153060608667254972)) (node (lf 102815008792731) (lf 68723570810925) (lf 68725987057755) (lf 3326251)) (node (lf 106113677893777) (lf 9445602263833815416992) (lf 15906660517) (lf 3285391))) (node (node (node (lf 1630343) (lf 1925155) (lf 1630343) (lf 1630343)) (lf 11611185293) (lf 1679437) (lf 62129722695761)) (node (node (lf 1466515) (lf 123158724870216) (lf 1466515) (lf 1466515)) (lf 1482805) (lf 8855446076609906966728) (lf 141303419248833)) (node (lf 88521223397525) (lf 139100905971885) (lf 121510733455517) (lf 3408193)) (node (lf 11611218085) (lf 14295834821) (lf 1071984270166999206) (lf 3219847))) (node (node (node (lf 110512261111943) (lf 11275272232) (lf 110512261111943) (lf 110512261111943)) (lf 16040468655) (lf 13758931085) (lf 2056419)) (node (node (lf 46732801122309) (lf 126458199326806) (lf 46732801122309) (lf 46732801122309)) (lf 12819308711) (lf 121510599237843) (lf 3244301)) (node (lf 10551960982613844549646) (lf 106115691405471) (lf 9298154428528259072156) (lf 3195211)) (node (lf 15503532199) (lf 118211393167559) (lf 15638257865) (lf 117657408552976)))) (node (node (node (node (lf 1409359877) (lf 15771861020) (lf 1409359877) (lf 1409359877)) (lf 8560118005452542083208) (lf 12101532526851584983048) (lf 13429734148749316948012)) (node (node (lf 25840603750407) (lf 123158187999296) (lf 25840603750407) (lf 25840603750407)) (lf 91882494582086001678942224) (lf 62128917192783) (lf 208915598770236)) (node (node (lf 117658348568710) (lf 1925240) (lf 117658348568710) (lf 117658348568710)) (lf 9224227824150620029082) (lf 123159866687688) (lf 3211559)) (node (lf 53328528777233) (lf 1441187619047702560) (lf 141302345474257) (lf 3408225))) (node (node (node (lf 13221798021) (lf 131951999451166) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 8560262138234951729288) (lf 16175194343)) (node (node (lf 7674566190327676371080) (lf 15436636262) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607889) (lf 123709085573265) (lf 17181917374)) (node (lf 120409073901723) (lf 106115557187741) (lf 68725987057749) (lf 3391797)) (node (lf 864779649745649808) (lf 1614019) (lf 129757943185604) (lf 3457393))) (node (node (node (lf 2751537159) (lf 98967321215016) (lf 2751537159) (lf 2751537159)) (lf 15906218125) (lf 5436448781) (lf 111225344864161882050265136)) (node (node (lf 1220629) (lf 131954818023496) (lf 1220629) (lf 1220629)) (lf 169328347742228) (lf 14698586323) (lf 3195139)) (node (lf 121506840682645) (lf 9298023808194401697964) (lf 123709890928797) (lf 3522881)) (node (lf 99517413499013) (lf 117111747289221) (lf 1908841) (lf 3506557))) (node (node (node (lf 110512261177481) (lf 13087703092) (lf 110512261177481) (lf 110512261177481)) (lf 16040452239) (lf 8707854109071898083468) (lf 1859763)) (node (node (lf 117110136283283) (lf 14362280022) (lf 117110136283283) (lf 117110136283283)) (lf 1564839) (lf 990910679573217476) (lf 3522833)) (node (lf 10671579279) (lf 1581247) (lf 53332690001999) (lf 3342667)) (node (lf 1035923583082487942) (lf 118210990497927) (lf 128108608430249) (lf 131951059927056)))) (node (node (node (node (lf 2483200005) (lf 10603487262) (lf 2483200005) (lf 2483200005)) (lf 483373) (lf 110514274869385) (lf 16175177901)) (node (node (lf 113809185431687) (lf 131954281152576) (lf 113809185431687) (lf 113809185431687)) (lf 106114751783057) (lf 62127843418185) (lf 139105067180253)) (node (node (lf 18790645768) (lf 138554572243056) (lf 18790645768) (lf 18790645768)) (lf 68723839311931) (lf 6376087579) (lf 3457321)) (node (lf 6510092321) (lf 106115691421857) (lf 1153045214430691536) (lf 3514795))) (node (node (node (lf 4764803079) (lf 12080021539) (lf 4764803079) (lf 4764803079)) (lf 3020201997) (lf 12175328519692063703106) (lf 16175194287)) (node (node (lf 7674638256168252833928) (lf 16107044931) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827497287824) (lf 114912724066449) (lf 17249050849)) (node (lf 981886983952621714) (lf 139100906021021) (lf 68725987057693) (lf 3522869)) (node (lf 319523) (lf 1613893) (lf 129757942939812) (lf 3252619))) (node (node (node (lf 2751537157) (lf 109962437656616) (lf 2751537157) (lf 2751537157)) (lf 4228259887) (lf 7315628109) (lf 132507192107217)) (node (node (lf 46732801122323) (lf 123159530176596) (lf 46732801122323) (lf 46732801122323)) (lf 103916265447589) (lf 14698569875) (lf 3293443)) (node (lf 8117414157133615939732) (lf 1564735) (lf 139103053717709) (lf 3293509)) (node (lf 810742502202318980) (lf 1630279) (lf 66527500755017) (lf 86871082516496))) (node (node (node (lf 900812294115631238) (lf 123157382692916) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189333009) (lf 6375989319) (lf 991319)) (node (node (lf 117110136283269) (lf 15772418144) (lf 117110136283269) (lf 117110136283269)) (lf 12953526441) (lf 990910679573102740) (lf 3424537)) (node (lf 18144022470673) (lf 12819325087) (lf 52232641437727) (lf 3375445)) (node (lf 57727649128457) (lf 127008023044231) (lf 132506789159081) (lf 10469269532))))) (node (node (node (node (node (lf 1204357) (lf 13087506460) (lf 1204357) (lf 1204357)) (lf 92919941079177) (lf 1646665) (lf 1941739)) (node (node (lf 95118293082253) (lf 12080578612) (lf 95118293082253) (lf 95118293082253)) (lf 62125695672361) (lf 16040714439) (lf 16980598971)) (node (node (lf 1302675) (lf 15772467302) (lf 1302675) (lf 1302675)) (lf 4228341787) (lf 118761685926086) (lf 3522845)) (node (lf 6509830175) (lf 1564831) (lf 1585320401457348688) (lf 3359063))) (node (node (node (lf 11074084997) (lf 109961766567966) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 119310502109321) (lf 16980484269)) (node (node (lf 927837191354310790) (lf 14227767363) (lf 927837191354310790) (lf 927837191354310790)) (lf 132503030833321) (lf 62127843385361) (lf 1153060609606910140)) (node (lf 32437673631771) (lf 35738221912093) (lf 1126020867820241050) (lf 3244331)) (node (lf 106113677910161) (lf 9445602264933595545760) (lf 9445746396616225063072) (lf 3309933))) (node (node (node (lf 1171591) (lf 14362001443) (lf 1171591) (lf 1171591)) (lf 12685025453) (lf 1794255) (lf 16040714415)) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (lf 1532083) (lf 123709085524113) (lf 141304224686305)) (node (lf 51131384569869) (lf 139101174472877) (lf 139103322218715) (lf 3326271)) (node (lf 10773132750418740527108) (lf 117111747322053) (lf 128108608413863) (lf 3506553))) (node (node (node (lf 4899282953) (lf 11275165736) (lf 4899282953) (lf 4899282953)) (lf 11879702695) (lf 14027432077) (lf 9445818464107209818288)) (node (node (lf 5704425477) (lf 14228062292) (lf 5704425477) (lf 5704425477)) (lf 828761849185206420) (lf 1531274456545656852) (lf 3514795)) (node (lf 52231030448159) (lf 1432179870104141854) (lf 8265136760400524181660) (lf 3490121)) (node (lf 11745435815) (lf 56629748359175) (lf 62129453998121) (lf 13087408144)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 44535120437257) (lf 1941613)) (node (node (lf 918828891648401540) (lf 109964048269376) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446953) (lf 1712209) (lf 2072701)) (node (node (lf 14429708423) (lf 16107044971) (lf 14429708423) (lf 14429708423)) (lf 12819325083) (lf 123709622493385) (lf 3227941)) (node (lf 2214830097) (lf 35738221944865) (lf 1585320401323032608) (lf 3211615))) (node (node (node (lf 13221601413) (lf 126454441230366) (lf 13221601413) (lf 13221601413)) (lf 128655344124076) (lf 8560262142083443769540) (lf 62129856897103)) (node (node (lf 88520417992841) (lf 15033172035) (lf 88520417992841) (lf 88520417992841)) (lf 106114751733905) (lf 132505178595529) (lf 17249034479)) (node (lf 120407194837147) (lf 68723570810909) (lf 53332555816989) (lf 3359023)) (node (lf 123705863938193) (lf 1597507) (lf 15235326117) (lf 3309935))) (node (node (node (lf 13356032135) (lf 16107044899) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 5436448837) (lf 62129722499121)) (node (node (lf 1728659) (lf 126457259802696) (lf 1728659) (lf 1728659)) (lf 33538661720085) (lf 8265082710607389065360) (lf 1157563658807279808)) (node (lf 103914654638235) (lf 139100905971869) (lf 139103053766813) (lf 3440961)) (node (lf 99517145063557) (lf 117111478853765) (lf 1044962122311188646) (lf 3391869))) (node (node (node (lf 92918464454789) (lf 138549740404776) (lf 92918464454789) (lf 92918464454789)) (lf 11745419407) (lf 15906611405) (lf 2056403)) (node (node (lf 83418980840616371454885892) (lf 14362173526) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1564857) (lf 119311307530389) (lf 3326221)) (node (lf 10805829787) (lf 12953575611) (lf 9298167940976408625308) (lf 3244363)) (node (lf 127004935774343) (lf 127007486189767) (lf 15638257833) (lf 123154966773776)))) (node (node (node (node (lf 2483101701) (lf 131951865233436) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034123400) (lf 12101532530700077023240) (lf 13429788191944845393964)) (node (node (lf 43433863667727) (lf 126456722931776) (lf 43433863667727) (lf 43433863667727)) (lf 106114751783081) (lf 53331750412305) (lf 208915598639164)) (node (node (lf 153933775536136) (lf 16912449643) (lf 153933775536136) (lf 153933775536136)) (lf 1548349) (lf 123159866671304) (lf 3227943)) (node (lf 53330676293661) (lf 11806208975238779502624) (lf 123709890896033) (lf 3440993))) (node (node (node (lf 7231862348606289805445) (lf 10604183582) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288702989) (lf 8560262142083443769480) (lf 132507192058063)) (node (node (lf 7674638247921714299016) (lf 1925187) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7084346957107568115856) (lf 132505178595473) (lf 17181819070)) (node (lf 837756402579759250) (lf 139101174472891) (lf 53332555767837) (lf 3424565)) (node (lf 1008894837821505680) (lf 1630403) (lf 129757943185572) (lf 3482023))) (node (node (node (lf 4899020807) (lf 105564391079976) (lf 4899020807) (lf 4899020807)) (lf 8707709976289488437388) (lf 6241755205) (lf 13577312605488242360368)) (node (node (lf 1946329107) (lf 13422755912) (lf 1946329107) (lf 1946329107)) (lf 1387141674136010772) (lf 14295916691) (lf 3227907)) (node (lf 121508719763613) (lf 9298023808194401697948) (lf 139103322218701) (lf 3547567)) (node (lf 12148121765) (lf 13758931077) (lf 66528037642343) (lf 3539325))) (node (node (node (lf 756683911430455428) (lf 109963242962996) (lf 756683911430455428) (lf 756683911430455428)) (lf 8781505959783715618958) (lf 1695823) (lf 1728691)) (node (node (lf 99516339626117) (lf 138552827412566) (lf 99516339626117) (lf 99516339626117)) (lf 104465954128038) (lf 990910679573217428) (lf 3277077)) (node (lf 855771900802187406) (lf 106115691307167) (lf 53332690001951) (lf 3178833)) (node (lf 1384489) (lf 127007083520135) (lf 16175145161) (lf 9664659472)))) (node (node (node (node (lf 4630683653) (lf 92369580261406) (lf 4630683653) (lf 4630683653)) (lf 483375) (lf 119311039013063) (lf 139104396091597)) (node (node (lf 96217938927759) (lf 12885884992) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607919) (lf 62128917192781) (lf 139105067180221)) (node (node (lf 18790744072) (lf 16912449656) (lf 18790744072) (lf 18790744072)) (lf 68723570860085) (lf 1558297154291458074) (lf 3506473)) (node (lf 53330676293649) (lf 141300197728441) (lf 1013430876934635680) (lf 3539297))) (node (node (node (lf 9597689991) (lf 12885426211) (lf 9597689991) (lf 9597689991)) (lf 7315234853) (lf 1695949) (lf 132507191861423)) (node (node (lf 1204243) (lf 16107724912) (lf 1204243) (lf 1204243)) (lf 8855301943827363070096) (lf 132506252353741) (lf 17249050817)) (node (lf 1286173) (lf 106115557138605) (lf 68725718556749) (lf 3277117)) (node (lf 1351717) (lf 46734412161093) (lf 1892455) (lf 3408249))) (node (node (node (lf 4899020805) (lf 116559507521576) (lf 4899020805) (lf 4899020805)) (lf 3288719375) (lf 7315496973) (lf 141303419363561)) (node (node (lf 1946329093) (lf 126458065109076) (lf 1946329093) (lf 1946329093)) (lf 103916265447573) (lf 8043744303020015894674) (lf 3326211)) (node (lf 8117414157133615939724) (lf 35738356244511) (lf 121510330736797) (lf 3227975)) (node (lf 1368103) (lf 47834058006599) (lf 66527500754985) (lf 92368640737296))) (node (node (node (lf 900812294115631236) (lf 126455917625396) (lf 900812294115631236) (lf 900812294115631236)) (lf 62125695688745) (lf 7449731143) (lf 843863)) (node (node (lf 810733704834072708) (lf 131956428636256) (lf 810733704834072708) (lf 810733704834072708)) (lf 106115288703145) (lf 1761367) (lf 3473689)) (node (lf 35736342749213) (lf 1564859) (lf 12913148743045081579550) (lf 3391829)) (node (lf 10920940892388331929636) (lf 7896134315035445444742) (lf 1080992019110232232) (lf 92369446043676))))) (node (node (node (node (node (lf 1597573) (lf 109961632350236) (lf 1597573) (lf 1597573)) (lf 128104447402149) (lf 40136939708425) (lf 1958123)) (node (node (lf 112710479126669) (lf 138550545711156) (lf 112710479126669) (lf 112710479126669)) (lf 35737416605713) (lf 13893165199) (lf 2056411)) (node (node (lf 14429708435) (lf 131956831289446) (lf 14429708435) (lf 14429708435)) (lf 12819341499) (lf 123709622509781) (lf 3522847)) (node (lf 35736342749201) (lf 12819226783) (lf 12986944728738600452128) (lf 3539287))) (node (node (node (lf 13221568645) (lf 116558836432926) (lf 13221568645) (lf 13221568645)) (lf 1925293) (lf 119311039013001) (lf 15906480301)) (node (node (lf 1187857) (lf 14228676692) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 62128917192721) (lf 1153060609606779068)) (node (lf 50029859676187) (lf 68723839311917) (lf 1810525) (lf 3260715)) (node (lf 123705863954577) (lf 9445602264933595480224) (lf 1892579) (lf 3342701))) (node (node (node (lf 11208351879) (lf 15033172003) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 1794243) (lf 8855513644349823500462)) (node (node (lf 14161191059) (lf 116561655005256) (lf 14161191059) (lf 14161191059)) (lf 1466515) (lf 132505178546321) (lf 141304224686273)) (node (lf 85837127663781805736280084) (lf 139101174472861) (lf 123709890977949) (lf 3350935)) (node (lf 99517413531813) (lf 13758963909) (lf 131407143297191) (lf 3539321))) (node (node (node (lf 92918464454791) (lf 15771959336) (lf 92918464454791) (lf 92918464454791)) (lf 12819243183) (lf 14832738501) (lf 9445818464106941382832)) (node (node (lf 5704687637) (lf 138552693194836) (lf 5704687637) (lf 5704687637)) (lf 846776247694688404) (lf 186923151433748) (lf 3547567)) (node (lf 52231030431771) (lf 1432179320012783646) (lf 9298167940976811344028) (lf 3539273)) (node (lf 127005338443943) (lf 98531217785703672605851654) (lf 66527500509225) (lf 109960827043856)))) (node (node (node (node (lf 106662426886276) (lf 126454307012636) (lf 106662426886276) (lf 106662426886276)) (lf 8560118009301034123428) (lf 12101532530700077023300) (lf 68727060930637)) (node (node (lf 918828892453732493) (lf 116561118134336) (lf 918828892453732493) (lf 918828892453732493)) (lf 62125695639569) (lf 53331750412361) (lf 68726792364093)) (node (node (lf 1761439) (lf 16108052592) (lf 1761439) (lf 1761439)) (lf 12550824091) (lf 123159866687700) (lf 3309861)) (node (lf 4362346525) (lf 11806208975238779502624) (lf 123709890961617) (lf 3318163))) (node (node (node (lf 11074183301) (lf 10604077086) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 7969930299079227113608) (lf 62129856897071)) (node (node (lf 97317584773257) (lf 15033983072) (lf 97317584773257) (lf 97317584773257)) (lf 132504104607913) (lf 114912858284177) (lf 17181917422)) (node (lf 120407060603027) (lf 95509714816837451367415836) (lf 68725718605909) (lf 3211569)) (node (lf 123708011454621) (lf 565315) (lf 15637979301) (lf 3342703))) (node (node (node (lf 1122313) (lf 983075) (lf 1122313) (lf 1122313)) (lf 12684992653) (lf 6241787981) (lf 13577312605488510992464)) (node (node (lf 12013756563) (lf 13422649416) (lf 12013756563) (lf 12013756563)) (lf 169328817643556) (lf 8855378520966094717072) (lf 3162371)) (node (lf 121508719730843) (lf 139100905906333) (lf 123709890928845) (lf 3473729)) (node (lf 12148088997) (lf 13490495621) (lf 1071984270166769830) (lf 3416479))) (node (node (node (lf 110510650499205) (lf 105565196386356) (lf 110510650499205) (lf 110510650499205)) (lf 16040452263) (lf 14832738445) (lf 2056371)) (node (node (lf 99516339626131) (lf 15772336214) (lf 99516339626131) (lf 99516339626131)) (lf 1515687) (lf 121510599237781) (lf 3326223)) (node (lf 105014166282395) (lf 12953575599) (lf 53332690034775) (lf 3260747)) (node (lf 15503581351) (lf 113812943986823) (lf 132506789404873) (lf 126453501706256)))) (node (node (node (node (lf 4630585349) (lf 10469965852) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034107016) (lf 12101532530700077006856) (lf 16980517101)) (node (node (lf 9961593105863934074886) (lf 12885778496) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 97318524493969) (lf 62127843434513) (lf 1711436585126035516)) (node (node (lf 153933775536136) (lf 16913358972) (lf 153933775536136) (lf 153933775536136)) (lf 35738222026805) (lf 1794139) (lf 3326247)) (node (lf 4362346513) (lf 1441187619047604256) (lf 141302345441489) (lf 3473761))) (node (node (node (lf 1105927) (lf 138549069316126) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 8560262142083443753096) (lf 132507192058031)) (node (node (lf 7674638256168252850316) (lf 1597547) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8855301943827497320616) (lf 123709085556937) (lf 16779165886)) (node (lf 981871590655615122) (lf 103916399665309) (lf 68725987057741) (lf 3473717)) (node (lf 1008911880453079196) (lf 1728707) (lf 127558517031076) (lf 3506545))) (node (node (node (lf 40134925950983) (lf 11274838056) (lf 40134925950983) (lf 40134925950983)) (lf 1433647) (lf 7315497029) (lf 13577312604388730732592)) (node (node (lf 3556941843) (lf 138551887888456) (lf 3556941843) (lf 3556941843)) (lf 1387141674136010772) (lf 14698602707) (lf 3252619)) (node (lf 6936696433977169445004) (lf 9298023808194401632412) (lf 123709890863261) (lf 3178821)) (node (lf 11611185285) (lf 14295801989) (lf 62129454243913) (lf 3383707))) (node (node (node (lf 900799099506311300) (lf 116560312827956) (lf 900799099506311300) (lf 900799099506311300)) (lf 1450033) (lf 6376005711) (lf 137454121795762)) (node (node (lf 117108525670533) (lf 126458870415456) (lf 117108525670533) (lf 117108525670533)) (lf 12953526453) (lf 972894631594852500) (lf 3375385)) (node (lf 1318945) (lf 12953575599) (lf 53332689936415) (lf 3293521)) (node (lf 26940786647049) (lf 127008023109831) (lf 16175145129) (lf 138548129792016)))) (node (node (node (node (lf 4630814725) (lf 98966650126366) (lf 4630814725) (lf 4630814725)) (lf 876591) (lf 114912455614601) (lf 139104396091565)) (node (node (lf 113810124972175) (lf 138551351017536) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849681) (lf 53331750395921) (lf 141304224653533)) (node (lf 153933775536136) (lf 35738221977645) (lf 16846135515) (lf 3522857)) (node (lf 88521357631633) (lf 141300197695665) (lf 1153045214430691488) (lf 3178861))) (node (node (node (lf 1122439) (lf 1597475) (lf 1122439) (lf 1122439)) (lf 7315365933) (lf 1679555) (lf 16040911055)) (node (node (lf 1812111379) (lf 983107) (lf 1812111379) (lf 1812111379)) (lf 1482931) (lf 123709085556881) (lf 17248952545)) (node (lf 33537050976269) (lf 106115557138589) (lf 68725718556701) (lf 3326269)) (node (lf 29140078370853) (lf 46734143692805) (lf 61029808136231) (lf 3424633))) (node (node (node (lf 2751602697) (lf 117659019165736) (lf 2751602697) (lf 2751602697)) (lf 4228243495) (lf 14027432133) (lf 9445818464107210014928)) (node (node (lf 3557007381) (lf 14227955796) (lf 3557007381) (lf 3557007381)) (lf 101716973625493) (lf 1744981) (lf 3350935)) (node (lf 8117414155484147122316) (lf 35738356146207) (lf 139103053717661) (lf 3342663)) (node (lf 56628003282983) (lf 56630151028807) (lf 57731273269289) (lf 98965710602256))) (node (node (node (lf 1155085) (lf 12080472116) (lf 1155085) (lf 1155085)) (lf 35737416622097) (lf 14027448519) (lf 25233924200)) (node (node (lf 954848892909928580) (lf 15033368672) (lf 954848892909928580) (lf 954848892909928580)) (lf 105565532881064) (lf 188022797295686) (lf 3490073)) (node (lf 53328528793629) (lf 12819325087) (lf 1843297) (lf 3424597)) (node (lf 10920940888539839889416) (lf 8486430125394151096454) (lf 1925227) (lf 98966515908636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x247e37d87c10f29 0x3d40e9834905d1 0x3d40e682e89243 0xdb41bb822c9247) (w 0x249636185a486db 0x1bdc374878509fd 0x249e2ba86e9823a 0xb42494c57509fd)) (q (w 0x1f5c3c2492b81ce 0x24be3e787cc925b 0x162434889318f26 0x24d633985ca9267) (w 0x1a8a49bc66d0d5d 0x24ee34189398c2e 0x52e0a580c30269 0x5640b083090275))) (q (q (w 0x24fe33684f4927b 0xb8a4a0c6810d45 0x13da105c2e70416 0x251607d8943879a) (w 0x8b24a3c0df05a1 0x1a9a1b5c36b06ea 0x22724a4c6810d7a 0x252e47f88350352)) (q (w 0x1daa4a6c7cf0e95 0x1a04353494f8f96 0x254e1a0894892a3 0x1a9a4aac7d70f21) (w 0x255e35d86810696 0x195239ac7c10e69 0xde435949598baa 0x257635e889c92b7)))) (q (q (q (w 0x18cc358495f923a 0x258e3e7877c92c3 0x25543c249658f26 0x25560f585cc8f0b) (w 0xfc42e6496787e2 0x25ae3cd879892d3 0x2534399496d8ea2 0x1b8439982d292df)) (q (w 0x25ce3e0877e92e3 0x1a924bac3c509e5 0x1aec4a849778d02 0x25ee342831292f3) (w 0x13ea4bec2a10459 0x185c355497f878a 0x260e33786a49303 0x1dc2372c6e50e05))) (q (q (w 0x88421d87290f1e 0x261631d822c8e07 0xb0c17149878c0e 0xfcc007498981e6) (w 0x26360e382e89317 0x1caa4c7c3410d4d 0x1ef2395c2210dbe 0x1a9a4c8c7330f9e)) (q (w 0xd6c1cb4993869a 0x265e3e78732932b 0x1aaa460c8c1001d 0x266e2b089998c3a) (w 0x1e044cec79b0e71 0x26864b2858c933f 0xf142ae80f109f5 0xdf61be822c9347))))) (q (q (q (q (w 0x1e024d2c96f0731 0xed44c547818f36 0x269e3e087be9317 0x1a0c29249a98e9a) (w 0x26b62aa859a9357 0x25e2394c7290441 0x15644c949af8aa2 0x136c09785249363)) (q (w 0x26ce15783a8825f 0x522411c823001d 0x1cd43e849b58a76 0x1a544dbc2d10e6b) (w 0x26ee29d832d1373 0x1f043e849bd81be 0x270639a8694937f 0x14ec34a49c385ae))) (q (q (w 0x271e2ae897e938b 0xb424e4c3cb09ed 0x20c05849cb92de 0x117c23185b2939b) (w 0x27464a687cc939f 0x1cd416749d38726 0x275e1e585b693ab 0xb3a4ecc68b0ced)) (q (w 0x944eb49db9382 0x1a5406989b693bb 0xeec20749df89ea 0x278e0de85b493c3) (w 0x1e544f2c7c10ec1 0x27a634086ae93cf 0x439287bb0da9 0x18341dd85b293d7)))) (q (q (q (w 0x1b443ab83c293db 0x18a24f7c43b0ed2 0x27c62d985b7049a 0x1c624f9c34b0459) (w 0x27d63d887198f82 0x27ca4fbc52709f1 0x183434949f38672 0x1b843e6869493f3)) (q (w 0x27ee49886948f9b 0xc8c16749fd8b1a 0x280615f82e493ff 0x138a501c60d0b65) (w 0x15342924a0592ca 0x188c2d94a07825a 0xb2434286769413 0x28360ea82e09417))) (q (q (w 0x283e19d834f0459 0x19da36ec6df0db9 0x1df427146df8d0e 0xb1433b4a118dc2) (w 0x1b443ab83c09427 0x285e21d8769142b 0x139a50cc6830ced 0x16da50dc53501d2)) (q (w 0x24c42c64a1d8776 0x28861b483a4943f 0x1a424b2c9650b11 0x139c3bf86e30fa2) (w 0x1dfe4e986948dc7 0xb444b7c96f0725 0x288e07384e693a7 0x1122512c4a10b19)))))) (q (q (q (q (q (w 0x199c330847f0c42 0x27ec2c44a27876a 0x199c123865e9453 0x28b63c285889457) (w 0x1a4a517c6890459 0x28c6191839913a2 0x1c743b2c79b0ec9 0x1c0637387009467)) (q (w 0x3843ff4a35823e 0x28e64b987d0946f 0x18341dd869109ca 0x24aa51dc5b50b6e) (w 0x24e0c3231382 0x28ea36ac6d70daa 0xc8c4dc46d7837a 0x28f60de85ba9477))) (q (q (w 0x47251fc60d0d21 0x135c4ec4a4180be 0x290e22b869093b3 0x1da4368879f0c25) (w 0x34c27246d18876 0x291e15f82e0948b 0x8b238fc6e70e3d 0x179420a4a4983ce)) (q (w 0x29360328a4b8942 0xb4a527c12b02b9 0x1b9c39d4a5181ce 0x1cee4f582208dcf) (w 0x16324f5c1d5148d 0x6f450e4a5393ce 0x21544e0885294ab 0x1b843be84e694af)))) (q (q (q (w 0x163452dc79314b3 0x297e250840e94bb 0x1ada392c7250441 0x1db421d4a6186b6) (w 0x298e198822c8edb 0x29961a483370459 0x1a62533c8991002 0x1ed43d94a6993a2)) (q (w 0x1492535c7970f67 0x282a536c687025a 0x1f3c37c4a0b89b2 0x25c437c47cf8e66) (w 0x29be12482e292e3 0x1bf43b1c7b50ec5 0x28de0738a3694e3 0x47a539c08504a9))) (q (q (w 0x18943544a7594e2 0x19403087dc94ef 0x19453a8a4a94f3 0x29ee31285b494eb) (w 0x200253ec3bb09d1 0x1be253fc19b0322 0x14d42734a8192c6 0x1c6e3da871a9507)) (q (w 0x28543674a858dfa 0x182c51746cf8002 0x1d2a517c6b7142b 0x2a261cc8a878f9a) (w 0x2a2e2738a810231 0x2942546ca8109cd 0x6144934a8f8372 0x1bee3e086fa924f))))) (q (q (q (q (w 0x2a4e08c8a918e9a 0x46254ac2c50625 0x1a043584a9781a6 0xe644a6877c9533) (w 0x10461dd84108efb 0x4724a6c3d70b6d 0xc2c1ab4a9b9522 0x136c36f4a9d84a2)) (q (w 0x2a861c286b6953f 0x56a551c0e3023d 0x1ccc1684aa58252 0x267416846e18dc2) (w 0x267608c87338dfe 0x162a275c4eb0ced 0x472553c4ff0f0a 0x35c08c4a7194e2))) (q (q (w 0x2aae3e686f89553 0x10da556c3d709f5 0xf2c2794aaf8796 0x2ace06984f89563) (w 0x135455ac2c70ced 0x2ae61bf86b6956f 0x1e7255dc1eb10a9 0x1ce41684a35946a)) (q (w 0x2afe4b6858c957b 0x2e405884650995 0x26864d08a1a9583 0x3a44dc4ac38a6a) (w 0x34c2734ac5865a 0x25be4b782ce958f 0xc46188830f0ced 0x2b26308832b0d25)))) (q (q (q (w 0x15f421d894f0f19 0xd4e18483528afb 0xe623c6c6891571 0x1e663cc879b0ea2) (w 0x298a4a7c28b0731 0x7641724a63867a 0xd5411283589573 0x149c0bb85a086ab)) (q (w 0x2b2e4db869286b3 0xe62566c3bb09f5 0x134427b4acf9526 0xca40c7839895a3) (w 0x2b1629f8ac495a7 0x28e62738a390d29 0x118c3304ad58a7e 0x9b40524ad78cce))) (q (q (w 0x804542811e84db 0x80256cc0650bca 0x2b762f28adb80ca 0xea41d2829b14c5) (w 0x2b8629f84e695bf 0xa9c1b64ae381c2 0x1052572c3a50756 0x28c0ba4ae7894a)) (q (w 0x2bae04e80b895d3 0x44a576c5a70b99 0x8b2577c0050006 0x91415c4af18c82) (w 0x2bce1d483a504d6 0x230257ac4d70a09 0xdcc3594af78212 0x19402f87e695f3))))))) (q (q (q (q (q (q (w 0xccc1a1822c95f7 0x2bfe546811695fb 0x166a56ac0e115a9 0xbc4604b018ad6) (w 0xafc1718a470182 0x2c1612581609607 0x1ec2583c5a70b95 0xcb416a47b18f82)) (q (w 0xeac1b78afc85ab 0x2bf451047c18752 0x1f04154829d045a 0x2c2625885a29443) (w 0x13da585c5470b3d 0xf6c2e84b0d8b5e 0x195c3d88760961f 0x18c25284170ec3))) (q (q (w 0x2c4613283a88f63 0xda41b782a90459 0xbd2589c3a50756 0x26fc3df4b1583de) (w 0x130c2fa86668f7f 0x2c5e0958312937f 0x2be258cc37305e9 0x17744664b1b8d86)) (q (w 0x185c3524b1d8bce 0x2c8602185cc963f 0xb82591c0270b6d 0xeec20b4b258ce6) (w 0x2ca633982e4964f 0x173236ec6dd0001 0x16e2595c5a70bd2 0x18c20b4b2d848e)))) (q (q (q (w 0x2cc614e8a62965f 0x2c461b78b1105e9 0x23d2599c67b11dd 0xdbc5314b358cf6) (w 0x2e259bc3ab0752 0x17d43344b398132 0xe0c1be4b3b8986 0x2cf631586b086fb)) (q (w 0x1ac4137c26f05e9 0x10d259fc6810706 0x29bc1724b4187ea 0xa3414587f294df) (w 0x2d1618586769687 0x122a3a9c7550ea5 0x2cfc4f94b47813e 0x28543584b3f857e))) (q (q (w 0x2d2e2a884f49693 0x8b25a6c26b1429 0x2b825a7c345066a 0x19bc3584b5181d2) (w 0x2d562d385c896a7 0x226a5abc02709ed 0x1c1a5acc7e1051e 0x18ec50a47078eaa)) (q (w 0x203a5adc6b50d66 0x1aca5aec90b0652 0x178c4694b5f86b6 0x2cc45894b618bce) (w 0x19ac2dc4b31966e 0x8b41bf86b2966f 0x11c1364b63942a 0x9b61da8402808f))))) (q (q (q (q (w 0xffa201c6070c8d 0xed41fe43ff876a 0x13761db84dc87fb 0x10021ecc3b307b1) (w 0x18143144401876a 0x191e34e8a9c8c53 0x184a30ac6010c29 0x6ec0f146138c02)) (q (w 0xf0e1d783c283c7 0xfa21e0c3af0781 0xec41f343e98762 0x18c6301863087cf) (w 0x7120e1c1b90385 0x89c51341c58372 0x1ec614787b0944f 0x236dc6db0001))) (q (q (w 0x1b6400046d38da6 0x1b6639082208003 0x882390c7230441 0x1cb413142218e4e) (w 0x1c8e3b4843a84c7 0x10ea393c76b0875 0x1dc421d472d8ede 0x10ee3b9843a8ed3)) (q (w 0x98a28ec7890a39 0x1f5c28e42638fae 0x1bc63da86f08a3b 0x1c1237fc79b0dfd) (w 0x1d5437947058eaa 0x1d563e487a88de7 0x1c8a36cc7c90db1 0x1f2c38547238f92)))) (q (q (q (w 0x1dae3e587a08e17 0x1c82369c7cb0da5 0x1f2c39347218f96 0x1c363dd870c8e4f) (w 0x1d6238ac7bb0e29 0x1eec3ae47598f76 0x63d580008ebb 0x1cb2110c7ab0441)) (q (w 0x1e3c3ad472d8f56 0x1dbe3c787768eb7 0x1da236dc78f0db5 0x1d1c3a247698f1e) (w 0x1bbe3a386ee8e8b 0x1c5a388c7470e21 0x1d1c39f47178e8e 0x1bb63a386ec8e7f))) (q (q (w 0x3a398c7470e61 0x110c00747479172 0xede1db800e8887 0x3a1d9c3b3001d) (w 0x22dc0074771907e 0xeb61d6800e8ee7 0x3a1dac3b5001d 0x10fc00743b98772)) (q (w 0x111e223800e887f 0x3a3bbc859001d 0x229c00747899146 0x1e6e445800e8f1f) (w 0x3a3d0c8c5001d 0x22ac00747a9917a 0x1ed6459800e8f57 0x3a3ddc8af001d)))))) (q (q (q (q (q (w 0x1f9400747c990e6 0x3e402800e8f97 0x1122006c00d0891 0x2c2244007800e) (w 0x11262f287b08017 0x1ec626185f5155d 0x1c005800d1181 0xf3c21b47d79226)) (q (w 0x197a3f2c5f50986 0xb92402c619097a 0xe4a41fc1cf0586 0x15e43b448599352) (w 0x73417245798af6 0x21ce258859a8af7 0x222e31985f11269 0x18cc451c1eb0b95))) (q (q (w 0x22ae2fb85a7114f 0x129c10189f50cad 0xea2457c28f00be 0x269416748b386ee) (w 0x22e60cd8a24916f 0x105a45ec02f05c1 0x2a0427248c58942 0x27d65298416934b)) (q (w 0x1cee0ef81e10e75 0x7f2529c6810d65 0x8b2540c1bd03ba 0x10ea54ec2a70536) (w 0x1e3a557c493093a 0x37408f4b6581de 0x2da62b8858896cf 0xe625b5c2c1162d)))) (q (q (q (w 0x180c3284b6d851a 0x6e40fe4b6f8c02 0x135c5034b718376 0x1c043dc4a078d06) (w 0x244c54e87f496e7 0x14d407084e696eb 0x1da43d2861496ef 0x2dee087883496f3)) (q (w 0x2df633f871b0f85 0xd925bfc52909c5 0x2da210ec363043a 0x36408c43638a52) (w 0x2e0617b8a4686cb 0xb9a5c1ca5b0b11 0x88439e4b85837a 0xde4529473d865e))) (q (q (w 0x437a4b878d7a 0x1bd61f585048003 0x1e6a4bac55b12e9 0x2e26003800b001a) (w 0x2e2e041806f0175 0x2ce25c6c6bd14a5 0x149c2734b3980d2 0xe9a5c8c6a9171f)) (q (w 0x12742c64b9386f2 0x2e5e029811c972b 0x20825ccc0650239 0x34c4fb4b9b821e) (w 0x6ac0d087da93ef 0x2e7e299858c973b 0x2e8630086931229 0x1ada5d1c3730741))))) (q (q (q (q (w 0x142427a4ba586e6 0x23025d4c0f9174f 0x230259ccb8b1672 0x2bda5d5c107021a) (w 0xebc2714af78222 0x2ebe15f82e6975b 0x1ae45d8c38514a5 0x2e4e3608b929767)) (q (w 0x1dd625487230ee9 0xb8a5dac3f10a09 0x27a25dbc2bf05ee 0x1ae45294bb98d72) (w 0xe8c19e8b5a9777 0x2ef636082f706e6 0x2efe08881090f41 0x1a625e0c6010d21))) (q (q (w 0xc6c34a42338466 0x600080ec9787 0x3b602d80e5023d 0x1f1a5e2c341176d) (w 0xe143594bc78e02 0x2f2e31986669793 0x291a5e6c06503fd 0x15025e7c2f70682)) (q (w 0x1b543c580d901aa 0x2e9a5e8c76d0e5a 0x1af444d4ba789a2 0x1b0444f4bd38d72) (w 0x5aa5e9cbd31236 0x19fa0b5c25b04ba 0x18cc35a425d978e 0x2f561f885c8978f)))) (q (q (q (w 0x20da5ebc6330bde 0x134427c4bd9870a 0x2f7618a839297b7 0x2ea25efc0650829) (w 0xcc1d94ba989a2 0x2f8e032811e97c3 0x2f9618d835d0725 0xb9a5f3c4a3082d)) (q (w 0x3642734be981a6 0x8ce11b823297d7 0x1acc35b86330d99 0x47c542820297db) (w 0x2fc63b287c497df 0x13e25f9c6330b9d 0x19fa5fac4d101f2 0x2fe61cc8bf79352))) (q (q (w 0xe5a5c4c8991711 0x18e44f44bfb86be 0xd2c30f897697fb 0x300635c895097ff) (w 0x1a42601c00d0769 0xaa41d34c0588a2 0x1b041bc81a116b6 0x30262468434980f)) (q (w 0x472605c2f30d6d 0xa0c3944c0d923e 0x7bc2e54c0f84f2 0x1ae45ff4c118c6e) (w 0x2ef41548b5a9827 0x1eaa5dec6c106e6 0x23bc00680070016 0xbdc1b783a2982b)))))))) (q (q (q (q (q (q (q (w 0x162c4f3841686df 0x2ce60cf8b3893cf 0x305e5e189d117c9 0x1ada60cc74306cd) (w 0x17241798c1b8cd6 0xfc460ec63317e6 0x30861e2842e983f 0x308e1f984d10a09)) (q (w 0x1ae45ff837d0d65 0x1d341c94c258d02 0x2a4408f4c278df6 0x15842a687d69853) (w 0x1b041b68b5a9857 0x1bf43b18416985b 0xa741b68b48985f 0x2eda5a4c6c10552))) (q (q (w 0x307a618c33f01f2 0x1c6c1014c1f8bde 0x14242688bb49867 0x12b425c87d6976b) (w 0x30de04180b6986b 0x2d8a61cc6850d49 0x2ffc52989e904e2 0xd9407686d497ff)) (q (w 0x2c5f04c3b972e 0x30fe1c38b5a987b 0x1dfe29d83290efd 0x804620ca850239) (w 0x311624286b69887 0x1632623c5330b11 0xa74116449f893e 0x182c3574c498552)))) (q (q (q (w 0x247c2c54c4b8c0e 0x3a627c11f189b 0x300a628c0f901f6 0x1ea2601c3eb07e6) (w 0x314e487800d0016 0xed262acaaf0b19 0x13444a24c5781e6 0x1844534839898b3)) (q (w 0xb041734a69864e 0x31460798c5098b7 0x317621a80270859 0xb8a62fc0f309ed) (w 0x9c420148bd917a 0x318e52989e918c3 0x1bc1e484bb085d 0x319e043816098cb))) (q (q (w 0x250630e855b1281 0x31a614f809d016d 0x31ae31d83870d61 0xb8a58ac3811629) (w 0x202a636c0f914ca 0x2640584c6f81c2 0x13c627882e698e3 0x162a5f3c06117cd)) (q (w 0x31ce247840f08f6 0x2fa263ac27f17f5 0x2eb44524be9862a 0xf043ad87a498ef) (w 0x2da63cc6130f4b 0xe6263dc0b90042 0x15dc2c54c7d850e 0x32060f282f498ff))))) (q (q (q (q (w 0x1a4a453c5f1114d 0x32409d4c838646 0x321e06684dc990b 0x159e2b684410acd) (w 0x2422b6c96b0f89 0x8605b80b90042 0x13ea644c4ab0b45 0x31244594c8b8aa2)) (q (w 0x2c4e5898335169e 0x16ea5a4c6331691 0x1045904c8d8c1a 0x323e30c86689643) (w 0x1a92648c56d0b15 0x258c5a84c938c4a 0x325629985890f26 0x2c4a64bc6bd1531))) (q (q (w 0x1bb45574b138d8e 0x1954535858c8ddb 0x216c2ed886294d7 0x326e59485b69933) (w 0x2ea50fca1f0d31 0x17844344c9d810a 0x2b0e0ca8ac2993f 0x32860c585750b15)) (q (w 0x9ba651c5a70b69 0x3ec55c426f84e2 0x329e0778776994b 0x2c62654c3cb09f5) (w 0x32ae0f7864116a6 0x2522656c04903e5 0xe8a657c3470abe 0x13442794cb1848e)))) (q (q (q (w 0x1acc1378a149967 0x2ae265ac37d0d6a 0xcf45064cb781ea 0x69454e83a0941b) (w 0x2ac62868ab09973 0x7ca654c50d1951 0x15443554cbb84ca 0x32fe2618668997b)) (q (w 0x329a660c34913d5 0x24c434c4ca781ea 0x24c629b860f144a 0xc9c119c2330731) (w 0x142c26185a29987 0x331e28c84e6998b 0x13d2664c5a70ced 0x462665c4f30062))) (q (q (w 0x3840c88535134a 0x33360c8858c934b 0x462667c5331759 0x142c2cd4cd181be) (w 0xf3427d4cd38986 0x178452f4cd581ee 0x168252fc3af0762 0x33663628cd78992)) (q (w 0x18fc66dc3ed0b91 0x337e31986ae99bb 0x104a670c0891279 0x1a0449c4ce397e2) (w 0x339e31c86b499cb 0xb42674c3cf085d 0x179c2094ceb81d2 0x76a676c3af0762)))))) (q (q (q (q (q (w 0x18fc2e84cef849a 0x33ce5f8867e99e3 0x33b603285e719da 0x1a9267ac55f0d51) (w 0x33de3128681068a 0x26c267cc70d0385 0xe1c3594cfb8d02 0x13d423384f699fb)) (q (w 0x34060c5858899ff 0x1682681c28b072d 0x153c27d4d05835e 0x342602585049a0f) (w 0xf62685c3231255 0x185c2da4d0d9336 0xebc07384e89a1f 0x344e030811c9a23))) (q (q (w 0x31863578c610d65 0x297e52f85e119e5 0x25d268ac32105a1 0x22824bac4d10a12) (w 0x12b421b4d1794be 0x346e68888a49a33 0x272268ec66d1a11 0x63c1c94d1f81a6)) (q (w 0x348e25b859c9a43 0x3496293855318ed 0x30e2693c4d509e9 0x99c3324c398c2e) (w 0x34ae12986289a53 0x16da696c4d51391 0x1b244c74d2f8b4e 0x263e34385248d93)))) (q (q (q (w 0x10b2698c4810d69 0x68c2ce4d338796 0x129432a4d358aae 0x9443144d378522) (w 0x34ee26b8d089a73 0x195269ec9e50e99 0x21c05d4d3f851a 0x12b43334d418982)) (q (w 0x19a424086609a87 0x2ffe35c8bfe9a8b 0xfac25685f51a65 0x18f631e86609a67) (w 0x27226a3c1950725 0x15d42c44d4989a2 0x35361ff85049a97 0x22c2659c3cb1965))) (q (q (w 0x19c42d94d4f8cf2 0x354e3408b1a9aa3 0xebc1d88cf30825 0x16dc67785b29aab) (w 0x7ac1094cef8ce2 0x356636289809aaf 0x1a0430b86b90d45 0x35762a884f29ab7)) (q (w 0x1aca4d4c9a90731 0x35863408d5f8d76 0x78a658ccb112ed 0x92c0ed47158e2a) (w 0x359617c82e29ac7 0x359e17c81cf1401 0x22c45e3c6c1178d 0x21c26b4c3730cf2))))) (q (q (q (q (w 0x344429388c312a6 0x22944568c77199e 0x1ef4284850b12c6 0x33b42f1867f1142) (w 0x35a445d867b1152 0x22b42f98d1692a7 0x19cc2808b1b12aa 0xbec0f582f50cde)) (q (w 0x35a445d895310ae 0x22c433d88a906e6 0x258c68d49538cf2 0x19fc45687bd0a0e) (w 0x19ec45485e114be 0xfc42f98aec98ef 0x19ec4548c771142 0x31de33c88b103d6))) (q (q (w 0x345e2f980710425 0x18410682a30fc5 0x22842f08d55009e 0x4240e383ad1a2e) (w 0xbe417a837d0222 0x7ac63b8871057e 0x22c433d88a9116a 0x2a042e64c778cf2)) (q (w 0xafc2d385eb05ce 0x344418a80d310e2 0x258c0cd8bf909d2 0x1ef445288ad0e3e) (w 0x142428583f10f8e 0x178c14688a10cfe 0xebc63b885719da 0x19e4458867b1152)))) (q (q (q (w 0xe4a4a9c9531112 0x22ac42b4a818646 0x22c44a988bb19da 0x307c4504c778cf2) (w 0x22c44a988bb18ee 0x254e33d86791152 0x1e3a63bc06f085d 0x23840058007001a)) (q (w 0x2dae1bf8b6a9a2f 0xa7c1168a1514ca 0x21c0ac4d1b8556 0xb041704d558aae) (w 0xa544be4d69839e 0x1214021826c92fb 0x10ea6b5c42d086e 0x76a6b6c45b0a32))) (q (q (w 0x16cc1248d6f8066 0x35ce2d389549ae3 0x28425a3c4af168d 0x178433f4d758a66) (w 0x151426b89aa9aef 0x357e3368d5e9357 0x35e625584b70015 0x35ee2ed85e1120d)) (q (w 0x8b26bec37d1531 0x1a9c3518251060e 0x243c0038c529aff 0x33460bc8cd098a7) (w 0x36062ae854b18a5 0x360e01780230419 0x162a6c2c32d1389 0x2bb26c3c4a30312))))))) (q (q (q (q (q (q (w 0x2d842ee890707e2 0x189c2dc4d898ba6 0x35ce2f68d729b17 0x363613984890805) (w 0x27fa6c7c66f1621 0x117c33149ff8372 0x364e1ed84fe9b23 0x365617180c10ee1)) (q (w 0x2b82613cc270231 0x365e37c8ae192c6 0x6ec5e64d998232 0x3ec2bd41bb8372) (w 0x2f3633c88488af7 0x366e14685f51099 0x31620ddcb7d0375 0x19ec4274b7d8a12))) (q (q (w 0x1c7c6cd8b7098b3 0x6ec33f88410f8e 0xbdc41c883d1b37 0x367642785d305f2) (w 0x206c6cfc1830231 0x34c33e8845021e 0x1c042f68d671092 0x213c2e9867f0f8e)) (q (w 0x206c6cd88389037 0x213a40dc84f0ba6 0x298c1704d9b8376 0x2c6442581e5040e) (w 0xafc6ce881b107a 0x21042f58bcc840f 0x174c10388391b36 0x22f46ca4207909e)))) (q (q (q (w 0x365633f884e9037 0x84a6cdc1eb1799 0xdf26cec1cd0046 0x1dc401f8213038e) (w 0x81c42582f31b3a 0xbd26d0c0c105f2 0x213c15f8da11b36 0x3240894d9b85f2)) (q (w 0x366c6b34da183d2 0x5f60be83929b37 0x9bc583c1ef160d 0x213c5e68207057e) (w 0x369612e81189b47 0xa344268637160d 0x19fc3e3871f16e2 0x21041f88b2a9b4f))) (q (q (w 0x369c2f185e71b12 0x20e4103884f03de 0x368c17b883d1b36 0x19e44274207908a) (w 0x31641038b2b9092 0x35266a48842840f 0x169c33d8bd71089 0x179c42085dd1092)) (q (w 0x366c41c85e3109a 0x44440d4da3909e 0x213460f8bcc9037 0x369e427883d051a) (w 0x369c17b8a631035 0x366c41c82bf1096 0x210462c8845040e 0x1f1c38f8b710376))))) (q (q (q (q (w 0x366c41c884f0cfe 0x17c08f42079b46 0x178c1468b709037 0x2c006877096e3) (w 0x75453d4771800e 0x368e2f688389b37 0x13446d3c5091391 0x36ae3198a989b53)) (q (w 0x18346d6c3150d51 0x163432b8bf90a4e 0x36be14884a7033a 0xf626d8c5a717a9) (w 0x14cc2734db388d2 0x36de251858c9b6b 0x36e617e83311ad1 0x26ca6ddc18d023d))) (q (q (w 0x12141fe49b386e6 0x27fc41d4dbd8b96 0x152c3b849ff840e 0x13e23b8c84b0aba) (w 0x36f44aa4dbf8796 0x352e0c28d4a9b83 0xbd26a1c6391a85 0xf6c6b94dc3858a)) (q (w 0x371e36289389b8b 0x13e26e4c5311729 0x157c3534dcb8cda 0x373e31d8b4e9b9b) (w 0x25f26e8c2c5162d 0x267c2734dd3858a 0x375e0738a8f1bab 0x13da6ecc7d50d29)))) (q (q (q (w 0x14cc4dc4ddb81a6 0x259e2d389669bbb 0x35dc4274ddf9092 0x17843e38d949bc3) (w 0x1a0466f4de3909e 0x213c33c88491bcb 0x37a601983d89bcf 0x210a6f5c9671081)) (q (w 0xb3c54783151b9a 0x3736103883b0372 0x283c6f6c641160d 0x212c2af8def8d4e) (w 0x213c34086791092 0x21244258dee9be3 0x39c27385270cf2 0x37c442182071076))) (q (q (w 0x1a046e687390f02 0x12f43344dcd909e 0xc846904def8c3a 0x294c1ad8b1b107a) (w 0x37c16989970e96 0x81c41d8dcd0ff6 0x462690c6810372 0x1bfc69088470322)) (q (w 0x1fec06f82d30e72 0x81c41d81b91b9a 0x378c2f588409a43 0x6e416986e71a42) (w 0x368a6e6c2071076 0x13d428488410376 0x1fec421855f09a2 0x373406980df01ce)))))) (q (q (q (q (q (w 0x20ec4278c59108a 0x213469085d3040e 0x1e0450d4b2b9656 0x1ef46ca4d218e72) (w 0x141c5a54d95932e 0x379c5954da389a2 0x179c4204b2b90a2 0x21244558c1f1072)) (q (w 0x3164422867f0cf2 0x27fc4cb87bd109e 0x369c4204dcd9656 0x378e3198bcc9b4f) (w 0x1ac24c8c9910cfd 0x6ea6f1c84f1bc6 0x379e41c81bb8bce 0x21245eb88a71082))) (q (q (w 0x213c62c88450cf2 0x20f41b98de30cd6 0x14cc6eb48a79b9a 0x373659582071076) (w 0x178c42089671071 0x1ef433f8de10ba6 0x213462c8845132e 0x213c33c8849114e)) (q (w 0x13440dd8da69baf 0x31644228dcd1086 0x374c17a4da7909e 0x20e417d81eb0746) (w 0xc5406983731b4e 0x27fc16782d3107a 0x212c33c88491bae 0x2cac103883b0372)))) (q (q (q (w 0x17844f0484b909e 0x1dc44208bdb0942 0x35cc1ed83f707e2 0x27864278c59108a) (w 0xbd442082fb1bcd 0x1ad428285c707e2 0x2c6c1b9866d0cde 0x316442286791092)) (q (w 0x171e427884b108e 0x19e42e98ddf1081 0x2dc433f8d771072 0x1cdc4cb871b0f7a) (w 0x21142e3883d13fe 0x2cac453884d18b2 0x17844c845c7909e 0x142c4218841151e))) (q (q (w 0x212c42385c70a0e 0x316442288a7109a 0x171e103883b109e 0x178442488ab1099) (w 0x212e427867f0cf2 0x1ae441e89ff10a1 0x212c3e386e70d82 0x171c42781bb1072)) (q (w 0x19e44f08848914f 0x2a3c42187c50eca 0xb4c06f87fb01a6 0x20e442587c70dce) (w 0x20ec0dc884f0376 0x229c4268847040e 0x1b9c54788430a0e 0x6ec41c884b0f8e))))) (q (q (q (q (w 0x20ec4278c59108a 0x2dc441c48a7840e 0x1af44b3884d107a 0x14cc2e988510d72) (w 0x1ef442484e70cfe 0x265c33c871b0f02 0x39c54787370e72 0x142c28488471086)) (q (w 0x316442288a71082 0x171c103883b109e 0x13d41fb87708b8f 0x211426885c71ae6) (w 0x174c6f5473798b2 0x21243de867f1096 0x21145478679132e 0x81c41d884f18b2))) (q (q (w 0x212c5da88408ee3 0x1fea41ecc59108a 0xb4c06980df0e6e 0x6e441e87c70dce) (w 0x1dc442182071076 0x2e2a39bc84f179a 0x21323b8c1ad098a 0x179c2f18841183e)) (q (w 0x1cdc41c8c59108a 0x365442786791092 0x21145478d488ff7 0xb4c06985c718b2) (w 0x81c41d81b90ff6 0x6e40dd88408373 0x6e642787371072 0x33da0ddc4711a55)))) (q (q (q (w 0x1ae46d542078d7a 0x1cde2848cb28b8f 0x21ca3d8c50d0f61 0x6b46aa47fb8d7e) (w 0x20ee2848d329073 0x259a41ec6011ad9 0x152449d48418bda 0x21160c38c749087)) (q (w 0x2cc2423c5e31b11 0x18045bc484985ee 0x1dfe0ca877e9097 0x29a2426c5091845) (w 0xc03e484f8512 0x88c15e407b80f6 0x14081407d8576 0xe0c65541018202))) (q (q (w 0xaee29e8c048207 0xaf643580730fe9 0x2146435806b1181 0x229e29485310875) (w 0x326249dc00d1879 0x6e43674967963a 0x264635d89e88d9f 0x19a24f0c6bf19ad)) (q (w 0x267c16b49ff8556 0x1a94293831509ce 0x119c6f44a698d46 0x16842618510951f) (w 0x19f44844b2b8b3e 0x19da5b8c67b1663 0x3ec62b4b798d02 0x10ec29784e2979b))))))))) (q (q (q (q (q (q (q (q (w 0x30160dc86dd0d9e 0x258c29e8a4309c5 0x9843184c23925e 0x315e32086b6987b) (w 0x1fe23c2c78509fd 0x1f6262cc7db0326 0x5fe62c817f0312 0x17440c4c60715e1)) (q (w 0x12f42ab85a08fb3 0x964130865495e3 0x31d625585a098b3 0x326617d81eb1631) (w 0x193c32a82371095 0x32ce15f8d649957 0x31f266bc3270d29 0xe1c5744c7d832e))) (q (q (w 0x33de1f88af495d3 0xf9a63bc3cd18ed 0x12cc0034d2b8ebe 0x1aec5d84d33897e) (w 0x355631286a29a93 0x4726b2c67109f1 0x113c2c44d6d8306 0x6e439d4d898b16)) (q (w 0x1b4e0dc86d28e77 0x1b5236ec1b90db9 0x6e436d46d58372 0x1ca60dc87288db7) (w 0x1c92395c1b90e55 0x6e436c47258372 0x1c860dc87208db3 0x1c0a110c1b90441)))) (q (q (q (w 0x6e460747038372 0x1cf60dc873c981f 0x2f4261dc1b91875 0x6e40004bd18372) (w 0x9dc24686688003 0x365624787028373 0x1dda6d3c67910c5 0x1cb43c54dab81e2)) (q (w 0x1e2e2f58db08e5b 0xa1e3ba82870e05 0x172a6d8c0e713a5 0x37362d381eb0bda) (w 0x374e12682430cc5 0x2e0a6ebc4a10ca9 0x1eea6efc56f0a52 0x23ec00680070016))) (q (q (w 0x378636e843a8f77 0x19a26f1c1ab074d 0x1a0c2b24de78c2e 0x325a6f5c6a50d56) (w 0x11842174dcf9b9e 0x33fc66580231be3 0x941074df3878a 0x9440b04df5842a)) (q (w 0x75c2dd4df784a6 0x88c11483509bf3 0x37f617c8a469bf7 0x37fe0f683fb0b99) (w 0x38062b9856f0ed9 0x23a701c37d0d6d 0xc84675408f84a6 0x33ae1de8de084a7))))) (q (q (q (q (w 0x15ea6f0c5331a01 0x3ec27c457b85f2 0x19ac33983129c0b 0x2c3e0ee8b0e9c0f) (w 0x1742704cbd51665 0x10c1fe4e0b83ba 0x18243038e089c1b 0x182430388a29c1f)) (q (w 0x38462f485ca9147 0x384e2e5804d0b91 0xb8c33b80c70e8d 0x31e304860b117a) (w 0x24123a3c6791225 0x60408e4e158cf2 0x3866073811a9c2f 0xbd270dc6110e05))) (q (q (w 0x134433b4cad995a 0x387615f86090c16 0x2c9a70fc05f0401 0x1b746954b2780ca) (w 0x181c30586b09a57 0x33d44094e2186e6 0x35bc2d94e23922e 0x278c0fe4d6f8b6a)) (q (w 0x182c35b49e383ba 0x389e1b98e258c0e 0x181c26486bf0cbd 0x89c15a82b70c0a) (w 0x20c215ace270456 0xe143a983970316 0x19fc35b87c706b6 0x181c30588d10bce)))) (q (q (q (w 0x197e713889904ee 0x15d435b83851061 0x197a714c6070c16 0x219c30486071c12) (w 0xad615a88fb1226 0x197e01880c30769 0x1682704c67b1225 0x17a415a4e2b8aa6)) (q (w 0x389c1158227056e 0x15442688cca844f 0x89c3038dcc8457 0xc8c71142279c2a) (w 0x181430583150642 0x385615f82f4856b 0x1caa113c2271225 0x56a711c317063e))) (q (q (w 0x2702716c15d0052 0xc9c3814e2f8a66 0x38ce0cd83969c63 0x1c9271ac7471209) (w 0x14bc3484e378e1a 0x38ee03282029c73 0x1c0a3d7c72b0f5d 0xb341cc4e3d8c5e)) (q (w 0x39060de82d69c7f 0xe62721c0e70dc1 0x60c4184e459852 0x392618a82d09c8f) (w 0x2f7a725c5f11145 0x198c2e4848d07b6 0x89c30486050c0e 0x1d942f489130bce)))))) (q (q (q (q (q (w 0x219c2f3867f0f8a 0x243c3a389051c96 0x141c2ce42279226 0x393636c879e9c97) (w 0x2cca727c6db181d 0x18243a3890517ae 0x89c48788d11226 0x105c22a858c844f)) (q (w 0x1b4c39747478932 0x243e149805d00aa 0x105a728c25f1c3d 0x13142ce4e5380ca) (w 0x204c1a38cf49cab 0x182c0cd81911132 0xa341c84e578c0a 0x396e35d8c4a9cb3))) (q (q (w 0xd6c1c28e47072d 0x182c58d8e251132 0x178c33f87c70ea6 0x391e489822710ce) (w 0x397644c86c31c41 0x89c4338e47051a 0x397e1ad8e249c8f 0x36b2723ce4711f5)) (q (w 0x1af47104dad8a4e 0x2262730c9171c43 0x1d4c7198e279c4e 0x89c2f1867f0f8e) (w 0x397c48988671c8e 0x2e965d288989c8f 0x219c723828d1c4d 0x228c4824867844e)))) (q (q (q (w 0x244c451c5d30baa 0x23ea713c867044e 0x2a82723c9171cb6 0xff272dc6070c16) (w 0x4440634e638096 0x2204732c2f9057e 0x1d4c1c983150646 0x20c40c1867f0f8e)) (q (w 0x182c58d8e5b1132 0x244c72388fb10ce 0x397c7138e0911de 0x383e2f98e0e9ccf) (w 0x174c2ea8bd51209 0x182648986090c0e 0x12844688e0f1c69 0x325c44c819b0b16))) (q (q (w 0x181c33f87c512d6 0x244c733822710ce 0x241648b8e2706b6 0x66c2c48dad0725) (w 0x245c73386050c16 0x25ac3e38753120a 0x398444c46058f8a 0x389c489867f0c0a)) (q (w 0x241659989128c0b 0x38940cd83731131 0x66c5404bd5988e 0x38744408ba51503) (w 0x397c4828bd511c2 0x1d4c30286070c16 0x19fc3e2896b0f8e 0x2cca302c9131cce))))) (q (q (q (q (w 0x18262f088d10c12 0x1812063c315018d 0x116c32746059c4e 0xd345bb881291a3) (w 0x38a447788671cca 0xc5449548138c0a 0x2dde298858c9667 0xc7c18b82810e05)) (q (w 0x20c41c983970aee 0x1adc1c28cc706b6 0x182c409888101ce 0x181445a85ff0c0e) (w 0x1ef44b187c70ea6 0x1f144b5819b1b92 0x17fe11389130cfe 0x17fc302ce211131))) (q (q (w 0x23ba2ffc9171c8e 0x17fc4708e091c3a 0xad453083929027 0x1d4c30286070c16) (w 0x395c489867f0f8e 0x17fc47088131102 0x244c30489171c8e 0x34c6b342b5844e)) (q (w 0x60c72d88308bff 0x11ee23d840e8c0b 0x182647d86051cb9 0x11ee1dd847708f5) (w 0x1f1c3a980c70725 0xbe415f81110cfe 0xd6c304891310ce 0x312c36188991c4a)))) (q (q (q (w 0x244a063c8fb120a 0x18141c9460997ee 0xd6c44c83230c12 0x22046258e250d86) (w 0x31e15a88fb018e 0x1abc35b83730d99 0x1a3432486070c16 0x89c15a80c70afe)) (q (w 0x244c11388671146 0x89e07b8aac818f 0xad6211841b0b75 0xb3a302cbf70721) (w 0x14dc24f46078462 0x182642c867e893f 0x182e42284950e05 0x1ad2409c6e704a5))) (q (q (w 0x18cc1c288318d7e 0x80c12c81e2908b 0x17c101425983fe 0x219e327890c90b3) (w 0x22060d081af1055 0x301c44cc34316b5 0x22d635d8cfa9147 0x2092470c6bf1655)) (q (w 0x130c21648ef9a92 0x7140fe48fb8bde 0x244e18d8692920b 0x1c9248bc28d16dd) (w 0x7c42e64a618e2a 0x4c00d8202955b 0x9663898258974b 0x1c4e0df831f05ad))))))) (q (q (q (q (q (q (w 0x9f410082610ca5 0x2f562f48c1c8ca7 0x1c921bec0c706f9 0x1db2603c28504fa) (w 0x16ea60ec53d0a5e 0xb3a625c6170bea 0xd7c3924cfb863a 0x1c5c0f14dad86ba)) (q (w 0x78e1ee83e10876 0x168238bc6a10b71 0xc547204e098d86 0x27a418389849c1f) (w 0x2c7c625824916b6 0x358a4c2c0c70d02 0xdcc5c64d638056 0x1af435d8892971b))) (q (q (w 0x169c3198e109c3b 0xf043ad870e9c23 0x388633585b28eb7 0x2642712ce111219) (w 0x17a42d94e278c82 0x21f470888829c53 0x389671289029c6b 0x195a720c62503b5)) (q (w 0x7747084e47851a 0x38a62d38e289caf 0x8b21b6c0c706d9 0x31c1b5422d818e) (w 0x283e0638a0e86d7 0x27c2532c0c714c9 0x31c53149f1818e 0x2bf60638afc94c7)))) (q (q (q (w 0x21223e0c0c70f81 0x31c5a74849818e 0x27ce06389f2969f 0x2cfa5b1c0c716c5) (w 0x31c56f4b3f818e 0x1e063800695bf 0x2a72572c0c715c9 0x31c0054a9d818e)) (q (w 0x36063800c8017 0x2ffa612c0c71849 0x31c6164bff818e 0x31b60638c6c985b) (w 0x2d22624c0c71891 0x31c5894b49818e 0x28860638a209627 0x32d2601c0c71805))) (q (q (w 0x31c65c4cb5818e 0x35fe0638d7e9973 0x25f26bec0c71af9 0x31c68d497d818e) (w 0x35e60638d789a37 0x24ea699c0c71a65 0x31c701493b818e 0x29260638a489c07)) (q (w 0x1632063c0c71b9d 0x2f0448a41938326 0x8f611e81c49b9f 0x32b272dc23f0c25) (w 0x2c4615f83731622 0x2122656c33f176d 0x1c3e448498d96 0x397e31985c89cbb))))) (q (q (q (q (w 0x1ed2730c00d0f41 0x3996003800d0016 0x10ba64cc2bf1931 0xcf41b64e6780e6) (w 0x39ae1d483ab1cd3 0xa84531836d0749 0x1fe2735ce6b052a 0x2206440880d0352)) (q (w 0x37424dfc63b137d 0xa54150897d142a 0x39b60d083791746 0x3976006800b1cb9) (w 0xe941d582a106d9 0x72c30d85ba8757 0x19bc3594e6f8bee 0x39ce1be8b5a9ce3))) (q (q (w 0x39d6003800d0eed 0x39de1b6897d0751 0xcd45a7897d1165 0x31ac5b148b38756) (w 0x39e61be86b298d7 0xc4c17a816d1b41 0xd26d0c22d058a 0xc8c34c4e7b8106)) (q (w 0x73c2fc8c9a9cfb 0x34be2f68d2e9937 0x3986003800b1cc1 0x39fe18b831f0e51) (w 0x21ea740c3290ff9 0x1ae44c24e8381ce 0x3a160738882930b 0x1ad2743c38718ad)))) (q (q (q (w 0x283c4a84e898c56 0x3a2e0e78dfc92a3 0x3202746c1cf1a5d 0x29944c64e8f86fa) (w 0x39da4c6c38306fa 0x1b0c1d583330686 0x39de04e80b08757 0x472748c6bb12a1)) (q (w 0xbec1d54e9380a2 0x1acc1c18e909d2b 0x8b274bc6bb0d02 0x8b274cc299054a) (w 0x5840ad80850256 0x6bc4104e9b941e 0x6bc74a4e9d8346 0x263e4c7800c9d2b))) (q (q (w 0xdee1c0837b0459 0xe8c14a82a11b41 0x3a646a1438186e6 0x34005800e9b43) (w 0x118c2184e9f800e 0x130c2fd86669d43 0x4ac4be83a69d47 0x389c7484ea595fa)) (q (w 0x39d2754c5591d4f 0x18bc32a4e758016 0x1ed42f989549d57 0x3abe06087c89d5b) (w 0xabc2fd8d6b1d45 0x3a8e189822c9ad7 0x36e42fc897d042d 0x27cc5234db9839e)))))) (q (q (q (q (q (w 0xefe1df8cea9d63 0x1e22640c37b1901 0x285a675c3b91d5a 0x12c42d04a17875e) (w 0x28863658a209d5b 0x24e42fb86171c41 0x3ad6227840e9d67 0x3ade08581051181)) (q (w 0x205a6decdbd0b99 0x29946594eb981c2 0xafc4c682f503ca 0x16ec0dd80349d77) (w 0x3afe122837c9d7b 0x10ba760c5751069 0xdf2761c4b70792 0x23040f482f51982))) (q (q (w 0xafc75d80ef01ea 0x7ac5b84ebb8cf6 0x3fc577838505ea 0xafc27e84df0182) (w 0x5d275dcebb1ace 0x3aec4424ec59b1a 0x3044284ebb8cf6 0x7d42fc8d9d0426)) (q (w 0x27cc0f281cf1ace 0x367648e88d51d16 0x2212763c1cb14f5 0x3aee33d8ebb05f2) (w 0x1f5a764c6370b95 0x12fc3eb4ecb8a8e 0x28545b54ecd8966 0x6746db4b6b845a)))) (q (q (q (w 0x3b3e0c78a8a9b6f 0x1fd2768c8171d72 0x14d47684ed38172 0x29ec1164ed5902e) (w 0x9944f98d69164a 0xe826b4c213042e 0x73c6b44ed78356 0x16d40188db29ad3)) (q (w 0x14cc5454db38b6e 0x386e3078e1a9db3 0x3b6e2a385570019 0x1ad42a386390fad) (w 0x3b7635f88e115e2 0x47276fc6450d6d 0x30fc5b14c2f985e 0x3b8631f8990987f))) (q (q (w 0x3682765c5571d95 0x238476e8ecb06fe 0x16ea6d0c5fb0346 0x397276ec619078e) (w 0x9b2771c5450aaa 0x3b96219843708fe 0xff2646c3bb1919 0x35cc6e6804b0c7e)) (q (w 0x16ea773c4fd16e2 0x3adc2fc81d1079e 0x320c0c1860d106a 0x1b9c37f87d50232) (w 0xc8c33d82d10e72 0x1f5a774cebb01ce 0x60c4ce4eeb896e 0x24747748ee69ddb))))) (q (q (q (q (w 0x19c44f84ee78cf6 0x34062ba8d009dd3 0xed2777c7cf0231 0x267c1294ef18096) (w 0x2272779ca1b133f 0x3b9c33d88ff0d86 0x355e2f68d569deb 0xc541968e6d102d)) (q (w 0x1a5441a82fb123a 0x1e043c987d31a96 0x3aec07384e712c6 0x24742998ee7113a) (w 0x184a736cef50cf6 0x129c2c64e4d9c9a 0x6444b24ee78332 0x36b24b2ca1b0a6a))) (q (q (w 0x186c3324cf999f2 0xa447224ef58c72 0x167a77bc19700c2 0x3be60d184050a22) (w 0x1f5c77dc6871791 0x168446a84ab096e 0x3bb441a81a31df2 0x2704293853f102e)) (q (w 0x39b427e84df11fe 0x2274073891d0646 0x22747178ebb0cf6 0x3be633d891d1d76) (w 0x1fd277ec4bd0b49 0x5e45454eff8302 0x26ca780c8170a7e 0x18457f49b385f6)))) (q (q (q (w 0x6c440b87f50a7e 0x19ec4d98177035e 0x2ccc5c949b381ce 0x18408b4b93855e) (w 0x5dc0d287f51e07 0x1e0c37387011726 0x23fc29980e709ce 0x3c1633d8ebb1366)) (q (w 0x24a457f84090b0d 0x3c1441a8575030a 0x1dec4b1892d0f26 0x26cc47f853309ce) (w 0x102675d80e70cf6 0x205c39c878116a1 0x137c0d48da11726 0x3b2c47049b389fa))) (q (q (w 0x39c27e84df1e02 0x6bc6cc881691c3 0x26cc41a88e102ee 0x17ec15780e71a86) (w 0x85c1248e7291c3 0xbec1d18117009e 0x1c041bc8b9302ee 0x39c27387830dce)) (q (w 0x247447088ff0a66 0x302208bc5fb055e 0x2bfc2c383db009e 0x20d42ba81851252) (w 0x258c4968793022e 0x143c29984e70ef6 0x23542fd88e111fe 0x39b427e84df0812)))))))) (q (q (q (q (q (q (q (w 0x39c77c867b123a 0x1a1c4ad41179d76 0x118469884098fae 0xde40d4859f0b46) (w 0x168425b84088a1f 0x5d2204c1a918ea 0x3b2c32284891d4a 0xde435a81a90812)) (q (w 0x161e373892a8813 0x14442048ac5102d 0x3aec27e84df0a1e 0x19ec77c891d1cda) (w 0x39c74a8f008813 0x19ec2048835123a 0xe9a204cebb1df2 0xde415681a51666))) (q (q (w 0x352c77388350fea 0x1e0c4b186e70f26 0x102447f853309ce 0x3be407381171232) (w 0x19ec48e8e6d1d76 0x10266148392822f 0x1dee37c899704a5 0xe5a1d5c1af0755)) (q (w 0x1f5a470c19d0522 0x70a4d9c6a90c46 0x2bfe16882d3063e 0x19ec08b86bb11fd) (w 0x32ac3158aa09667 0x1bf429885810f66 0x22fc34681191516 0x15bc2b98ebb01ce)))) (q (q (q (w 0x15d441a895d0336 0x2ccc35c89190d02 0xe624aec67b022e 0x24b46c94b518512) (w 0x4645b886f71ae6 0x257c5c9c0e70336 0x25745998c098d1a 0x257633d81171d76)) (q (w 0x2cce2a285550fad 0x2a62614c5591d2d 0x205a54cc641070e 0x15647484c758a9a) (w 0x364e6ea82529957 0x149c2ac881701d2 0x1a9c67e8a0e9b33 0x2ec441a4cfd8d02))) (q (q (w 0x294a6d0c5751763 0x3a6431e4dd586fa 0x351231ec33b141e 0x185c31e8c391d32) (w 0x352408b463d8bee 0x39226a2c67b11fe 0x46437c8979132e 0x351441a8e6d8306)) (q (w 0x45c75d80e70ab2 0x1a8a6a2c67b11fe 0x388631183c71c42 0x205c0c7877b0231) (w 0x19ec75d80e71a8a 0x2e4e2ba8b928ef7 0x45c33d877b1762 0xe023bdcebb12ba))))) (q (q (q (q (w 0xe0617d88b30d02 0x2dc41c08103169d 0x1dec44e84fd05f6 0x45e08b867b12ba) (w 0x1a9a4aec4a30829 0x81c1b64bb1941e 0x81c1b68a529a8b 0x3a463d98dd6840f)) (q (w 0x206a520c1991481 0xebc1df4e978332 0x3a965c68896877f 0x3aee2e3861f06f9) (w 0x207277cc7cf0235 0x9240ed4f058352 0x81e4af82069e0f 0x16da784c68d0cf6))) (q (q (w 0x81a720c5b31c82 0x6f469742078d1a 0xf3c0ec85b69e17 0x24ec25686689e1b) (w 0x16cc3418c49078e 0x30e46244f0f8b6a 0x3c4e5b0885a9e23 0x3c3a78ac97d0429)) (q (w 0x185c58f8c390cd6 0x2d3c3208c969e1f 0x19042e54c979a8a 0x220c2f188529a8b) (w 0x218c2f189069e2f 0xf3c0e88d2e9e33 0x37ac23086689e37 0x3a5a6f5c6171302)))) (q (q (q (w 0xbd278ec7830e02 0x188c4bb4f1f86da 0x3c3e2fa8f0e9e43 0x34003800b0f11) (w 0x1f3e3e782d69e47 0x18de3308637169d 0x35161168a491a89 0x2272504c3c71411)) (q (w 0x8b2784cf090cf6 0x17bc46a4f258c3e 0x187c12286609e4f 0x3cae3198d7d1e53) (w 0x336a575c29f15d5 0x37441164cdb8c6a 0x39c0cd8b829ba3 0xd3c31d8d7c9e5b))) (q (q (w 0x1a0458f4f2f941e 0x3cac5b84f318d72 0x3cae2fa861712ee 0x3cce6b782430b69) (w 0x3cae35c8f2b11a9 0x37aa79ac55912f1 0x3ccc12480331a1a 0x169c6b785b30b6a)) (q (w 0x137c5b886170bd2 0xce35c8f2b080a 0x3392686c5e91945 0x221401986c51b32) (w 0x12bc05940339e12 0x35f43208a0e99cb 0x3cae3208d7c9bd7 0xada6f5c34f1bd5)))))) (q (q (q (q (q (w 0x3cde05d80b304d2 0x29a279cc74b0721 0x38843118467147a 0x18941bd8dd0947b) (w 0x15843514a698d52 0x1946274dd18c46 0x66c53a4e218336 0x3554183835094eb)) (q (w 0x391a79dc68112f2 0x63c7224f3d8c1a 0x34cc63d4e4580ca 0x292e02b8a4a9e7f) (w 0x23127a0c2811cfd 0x28ce0098ba51466 0xc4a5d2c55912a1 0xdf43eb82c50262))) (q (q (w 0x1aa43128623045a 0x3bcc63a8d7e9e87 0x28f454c87d714a6 0x2a662d38cdd0d02) (w 0x15842da893b0b65 0x1df234fc69f0a9a 0x1df650d8321032a 0x3d0a49dcded12a1)) (q (w 0x25463408ded141e 0x15843eb863f1541 0x254250dc6810a9a 0x17ac54c8cdd0d3e) (w 0x1df440b88d50b4e 0x21ac0198919051a 0x36b234fcf09110a 0x254238ac35f0e2a)))) (q (q (q (w 0x169c2f58a9999ba 0x62c5c1852718eb 0x235434f88350aea 0x2464146877d102e) (w 0x3c24442886b0066 0x38f63168e3c8d3f 0x23fa34fc69f16e1 0x24ec79d4ef39a92)) (q (w 0x33743eb854514a6 0xe242d385eb147a 0x1aec34088d51e12 0x2dc4442869f11fe) (w 0xe601c87148d3f 0x17ac66e8c2b12a1 0x221407488170b4e 0x1a7e34f88d516e2))) (q (q (w 0x286c5c1818b1069 0x3a1c53447158a4e 0x1edc4b58ca1106a 0x1a04354860d1c8e) (w 0x286c76087148f6f 0x2b3a49dcf090f6e 0x315a4a8c28d0336 0xd3c5078a3d86fa)) (q (w 0x1a042f2893b069f 0x1df440b869f0942 0x21ac0198919051a 0x1aca3becf09110a) (w 0x1a044bc8dfb1afe 0x3aa46cc893b8d76 0x22141c4877d11fe 0x13723becb711e12))))) (q (q (q (q (w 0xc4c068c0d10a46 0x1eda291c2c51426 0x352450d88ff0942 0xe410147b78bca) (w 0x1d4c38f839703fa 0x12840c58ca10f3a 0x3cd447f85e5051a 0x246448887b7106a)) (q (w 0xb3418a80e9102e 0x21ac2de8f09063e 0xcc3be88850d3e 0x1e64650403996e2) (w 0x20d447f84a10316 0x1e6614687b71e6a 0x21ac3cc8681069d 0x3a440b8f091232))) (q (q (w 0x221434f877d0072 0x23a019cb310066 0x142c67b403988e2 0xd3e15f857a811f) (w 0x3b72115c5070455 0x1aec5fe457b8bea 0x1e66361895a8d3f 0x27823dbc6c51bdd)) (q (w 0x178c48b495b834e 0x2e0e2f78cda922f 0x34aa1d7c3af0d9d 0xbf46dc46cf8762) (w 0x2dae5328b6a97fb 0x288262bc2fd1cd5 0xbec4594a21835e 0x336e35c8f2e9167)))) (q (q (q (w 0x3672588c2f71621 0xbe44c64cf785f2 0x34ae3008e1a931b 0x38f2287c6c30a1d) (w 0xde44514d998c06 0xe0635e83809147 0x228a0f1c3e303c5 0xec40f148a38d82)) (q (w 0xec65078a6883c7 0x29a65298e271afd 0x444b18a1709d1 0x3c926cec6f90a62) (w 0x36e635386ab0d0a 0x19ac3428ec70459 0x65c7814def8762 0x386e14c86689bf7))) (q (q (w 0xc547768cfd1069 0x259429388170d4e 0x1a047848da11e5a 0x4646ce8a8a92cb) (w 0x377c60485731d6e 0x244420289650336 0x23fc7848b93106a 0x2a2c2938e6c92cb)) (q (w 0x3c2477988350306 0x22143be89650afe 0x205c50d8dee92cb 0x24642508ac31bda) (w 0x286e1c285d30b8e 0x24242eb8bb31231 0x3c243bd88851436 0x259446a877d11fe))))))) (q (q (q (q (q (q (w 0x32ac49d49659a92 0x24245c98ded11fe 0x60c54585270cfa 0x174c1c48965106a) (w 0x2214784877d0ef6 0x1ae431e8c2a8efb 0x2f8c435463d9ab6 0x259611f86509277)) (q (w 0x286e25b84ab000d 0x2462561ca7d0b65 0x2d1a5c9c77d184a 0x4cc1894b478c7e) (w 0x27cc116837f0582 0x366c50487d71d0e 0x176448485a719ba 0xcba099c6810ba6))) (q (q (w 0x1d1439f83670432 0x162c29a8529155e 0x19421bfc3030b12 0xd9c10c86150266) (w 0x1c8c31587450f3e 0x15cc2b78aa10876 0x38cc6e4830306fe 0x2b3c3d987510f3a)) (q (w 0x46437e86ff0e02 0x58c6a488ff0336 0xb2c45f89110d1a 0x3c2414686810efa) (w 0x169c54c41339726 0x3b5438a8c748433 0x20d42ba8f0916e2 0x4ce46a886b0266)))) (q (q (q (w 0x25e44ab8f2b13e5 0x3c24768852716e2 0x1df435d86811362 0x4ce099837f91fe) (w 0x33da38ac18f0231 0x4ce099877d0d1a 0x194a318c7af0c61 0x1c6c3d981e31096)) (q (w 0x2fbc37e83bd0472 0x2b642b9856f185e 0x2544032811914ea 0xa342f2819b1c42) (w 0x22fc488868d0942 0xdfc0998b931e12 0xce462d437f90d6 0x169c53d8db31a8a))) (q (q (w 0x174c2eb8909039e 0x4cc202837f0ef6 0x1df478484df1726 0xdfe1608d448267) (w 0xef608e804f0861 0x169c2918a3d0459 0x137c27e8b7106fa 0x2ebc0ea834d0d02)) (q (w 0x4cc0698eb9069a 0x2afc47040338066 0x3b7a291c19d094e 0x99c35a4653870e) (w 0x18ec30b85f50cc2 0x1ae43408b1f13e6 0x1dee04f8ce48e8b 0x203a3bec0e10ff9))))) (q (q (q (q (w 0x1ac1d947af81d2 0x326c41f8d69079e 0x2546070880e907f 0x255e09980e71109) (w 0x25e614482810e55 0x255c41f82f90065 0x174c09980d311aa 0x3ae241fc033022e)) (q (w 0x18f601981330c7a 0x3ae41a6837f05cd 0x169c7638957039e 0x18f448c85d71212) (w 0x174c09980d3107e 0x21a2019c033022e 0x3c4a08bc5d50bba 0x1a92099cb61193e))) (q (q (w 0x18cc1be861f1e52 0xdfe34086b90b8e 0x175e43285e31219 0xca31ec4ab0b39) (w 0x35c468640338cf6 0x289c6a2483f8b4e 0x1c1dc49579d32 0x351251ec00b001a)) (q (w 0xbd43398a7b858a 0x21f254cc1eb06fa 0x233255fc8830baa 0x1fd25c9c8d30baa) (w 0x3bbc1694bef80be 0xc8479a88169813 0x60c41a4c5b862a 0x326e03288c698eb)))) (q (q (q (w 0x8b450984d30fad 0x9343408ded19ba 0x28241e589d70b66 0xcc47285a70bd6) (w 0x33962f4837e993f 0x388462c851903c5 0x128456c88b90e8e 0x246414685e514ea)) (q (w 0x1d8c3d9879d19ca 0x19408f86fd0e02 0x24440cd8c9f11aa 0x39040178c8a8e8f) (w 0x17ac1e589d70a1a 0x20fc6ac4c8b8b4e 0xe6241fc5e90c2e 0x24ec37f875118b6))) (q (q (w 0x12cc2ce493b851a 0x327e6a4883498b7 0x20fc48c893b0306 0x23fc2a88c8b11aa) (w 0x1d1e01988e50e8e 0x20fe2a4855b1ce9 0x1d1e442874710d5 0x46249dc5271449)) (q (w 0x15d42c58c8b923e 0x252664b894899ef 0x325e03284a1189d 0x1d1c67ec2071139) (w 0x253401784fa8e8f 0x19451a4d5987ae 0x97612e811e946b 0x35526b4c0650bce)))))) (q (q (q (q (q (w 0x1b745574d558d02 0x36760f7822c9ae3 0x36861c98f41072d 0x377e04180f702c1) (w 0x4b40b98d330165 0x15142aa8d1682e7 0x169c2f589d69bdf 0x188c1e885b89c43)) (q (w 0x38f60de8e209c4f 0x23923a3c67b0e8d 0x345440b4e418066 0x39b62af889d1cd7) (w 0x1a0474cce870761 0x30661108c189d83 0x24a2735cec11cd5 0x24b473588351b8a))) (q (q (w 0x22740cd81190dee 0x1bde3a38e411cda 0x37162a4855b0fad 0x1bfc44e819b0231) (w 0x221447f86f70e72 0x390625b84368def 0x169c6e0c1eb1b81 0xcc4d788e49cd7)) (q (w 0x367c37c89971c92 0x1bdc442889d193e 0x9c5f0820c8def 0x360c2f9851309ee) (w 0x19d4162897d1bea 0xdc417a81051d6e 0x25f60f582fb0216 0x39aa1c0c4fd0701)))) (q (q (q (w 0x6d478a807300ce 0x22cc1c08347066a 0x23944be81eb05f6 0x1a344af84fd0066) (w 0x252219ac5ed0712 0xcc47283350aa2 0x84219ac7470dee 0x7444a64381848e)) (q (w 0x156440446f78b4e 0x154475347478aa2 0x20c0d181729167 0x1a0435d8a6882e7) (w 0xcd633d833492bf 0x23024bec0f11549 0x12cc68b49af81e2 0xb5c118839894d3))) (q (q (w 0x157c5d84231863e 0x2ec60d38cd8954b 0xeca64fc1ad19b1 0xf5c1e8800b001a) (w 0x360e0cd860899b3 0x367e02a83e30dd1 0x2c5633a8b150761 0x1e3a12cc6d304b1)) (q (w 0x56c0b080830252 0x2ac379879c82b7 0x23142898acc8da7 0x2b3620280650bca) (w 0x32426fac1dd15b5 0x32a2648cd770942 0x1a0c6e34e498aa2 0x38fe71f82029cd7))))) (q (q (q (q (w 0x1bf437f871b0ea2 0xeec2244e6d823a 0x3a9e33d88fe8893 0x3752760c67b102d) (w 0x3b562af8ed19aaa 0x3a9a76ec2891b59 0x37c7608ed50d76 0x3aa446d4ea7866a)) (q (w 0x37c0198ea71012 0x3cac5524ea7866a 0x2a96340855f1aaa 0x23926aac12f0019) (w 0x157c6ad4ed58cf6 0x3b0606f8ec09dbf 0x21aa776c2271d6d 0xf6c4f28acd1ae6))) (q (q (w 0x15d46508aa70f2a 0x12840cd8eed106a 0x32bc33d8919113a 0x15fc27e84050a26) (w 0x3a9c760855f01a6 0x18fc66c4acd866a 0x3bbe2af8dbe9ddb 0x5840af816d15dd)) (q (w 0x1f5c3208089141e 0x33742e583f5076a 0x19c426a84d312aa 0x157c0f585f31dde) (w 0xf3458a84f882bf 0x25562af86811d6e 0xd7c73f80530db5 0x1c047198399023a)))) (q (q (q (w 0x86258ac19b0ea6 0x1b3c0298e6d0ba6 0x1e744948ca10926 0x255441a8b150f0e) (w 0x57c17f886b051a 0x38c06985bd09fa 0x22fc488855f01ae 0x66c56688d51232)) (q (w 0x3b04657867b113a 0xcc76a8ea7066a 0x205c35c8aa482bf 0x57c19a80df0cf6) (w 0x38fa0afc0331daa 0x47210cc7530e3e 0x15444af4335989a 0x35dc2b688b88d9f))) (q (q (w 0x25562ad8e5c8f0f 0x257e0af867b1109 0x2ca4aac54912a9 0x3a6a552c02d004e) (w 0x745194acd833e 0x264059401d8bca 0x2c561eb88c09467 0x313622f84810015)) (q (w 0x2722650c0d309f5 0x185c1e585f51aa2 0x152426984f29aa3 0x39b600c81c29c7f) (w 0xc4a74dc67505e9 0xbf41d14313826e 0x13c42dc4ea7855e 0x1fd403088d489e3)))))))))) (q (q (q (q (q (q (w 0xd141b680c69d83 0x3b562698676818f 0x35fe34083871afd 0x37c3e7c7cf023d) (w 0x29c420a4eef8642 0x3bce0328d6c94e3 0x2d3c6dc4f0391aa 0x3c261bb86b49b73)) (q (w 0x3c22789c18d1a25 0x35ec5c94f098c8a 0x3c56255859a9727 0xdf2792c0c101f9) (w 0x14e42c64f299456 0x2dc12780209e57 0xd141a08d6e8043 0x185c49c89810cd6))) (q (q (w 0xa7e14f822c9adf 0x2fe2796c1f105e9 0x1d0a797c28d0bc6 0xfbc21942218442) (w 0x3cae24e8f2a8e87 0x2d9a2a0c72d0a81 0x16c551472d80b6 0x245e48b890c80b7)) (q (w 0xc9619282830731 0x16e42dd85a70bf9 0x80c1dd860d037a 0xa3c0318b2f0cae) (w 0x14b45574063880a 0x240a551c58b0b12 0x180c4334b2f8b8e 0x6e45fc46038c02)))) (q (q (q (w 0x103c00b83c290cf 0x15b433f4b67882a 0x3cee5c688209e6b 0x70a03fc07f02c1) (w 0xb441678f418036 0x38c06b86dc9e87 0x17e41e584309e8b 0xd2c74789f29e8f)) (q (w 0x32ca747c2bf05f2 0x1f1c3808e8f152e 0x6e41cc4cb38cfe 0x2c7c29383150b1a) (w 0x1ae434086171ab6 0x1f144b587c70ea6 0x203c2ea88148373 0x22542ed888c9d1f))) (q (q (w 0x3d2e00383b69e93 0x21d27a6c0df1a29 0x22527a7c87d0bb6 0x3f27a8c89b0baa) (w 0x3c1442a4f538186 0x3d560c183969e0b 0x357e35d8d7f1abd 0x10b2536c4d314d9)) (q (w 0x5f26bfc4370086 0x12e4003417d8642 0x6b472a4f57895a 0x216614788589cab) (w 0x35a21b4c3691529 0xbe470a4f59831e 0xf5c2dc4e1583d6 0x1b1c44e4f5b83b2))))) (q (q (q (q (w 0x3d7e28585049ebb 0x30442e48a270459 0x1ac433586870d12 0xdcc36086331692) (w 0x3d8e42088ce9ec3 0x175e48685d70bc2 0x3d7a7b2c5d31ec2 0x237a7b3cb1b0cda)) (q (w 0x373c29385330e6e 0x3d9c47c8ea5122a 0x1ef4497838907e2 0x3a964768f650cfe) (w 0x2e341d383151741 0x23e43f886c30362 0x1fc61b984a1094a 0x9dc3f88ea5119d))) (q (q (w 0x24bc3d98b6f0c06 0x243433f87bd0f86 0x1fc647689031eca 0x1fc4752c5e91ec1) (w 0x395c0ff47f19206 0x2ebc46781bd00ca 0x38545d480f910ca 0x14cc43f881111be)) (q (w 0x320c18a83290a4e 0x2cbc48a8ba11b9e 0x225c48188ed0c02 0x320c4f5887e965f) (w 0x38440dc82eb122a 0xc541be86010bd2 0xe14417818b0726 0x2cbc1ad87c70ea6)))) (q (q (q (w 0x19fc3e3871f1206 0x12847b141b9912e 0x243448b860310ca 0x19fc3e187b30372) (w 0x6e644b890311da 0x1e2c43285e7119d 0x175e2eb86331156 0x6e633f87bf0371)) (q (w 0x204471282eb1981 0xdf4641832910fe 0x264435a89151742 0x180432486330d7e) (w 0xbe410747bf9206 0x3b1c6ea4811839e 0x21fc64189150d76 0x18042d385ed1022))) (q (q (w 0x6b42d0481183d6 0x219413b8810905f 0x1efc486891716de 0x1ef43e1892f0f66) (w 0x225c0dc88f90cfe 0x6e62eb89030fe2 0x240a2ebc0e10e29 0x17320dcc8ed0372)) (q (w 0x180a3dfc3f10be6 0x1b8a301c90d0942 0x204607387f18a66 0x6e633c81b91221) (w 0xc8c4db490d9222 0x141248acc8301ce 0x2d5248bc4d10a0e 0x1b2c68249b78c6a)))))) (q (q (q (q (q (w 0x5960b2811893d7 0x2a22597c0e70231 0x18346414b6f851a 0x330622e80809743) (w 0x318a6e7c4570c25 0x53409a4e158d76 0x1a9c0b680c90612 0x111442184ce82db)) (q (w 0x210e2a28ab10882 0x1a0c712c16d1355 0x210a72bc5450b3e 0x3d8e472884389a6) (w 0x11147b2cdc7099d 0x3da634185450882 0x15142cf816f0d65 0x357c292416f8d06))) (q (q (w 0x5be2a2868302de 0x5344d58deb11d5 0x1a0c0d986a70cf2 0x1314019816f0b3e) (w 0x357e1c485450b36 0x1a9a1cdc39b14a5 0x167c448839b0d06 0x167a1cdc0330a8a)) (q (w 0x357c1cd89ab02da 0x39aa0b6c5450d06 0x1c0408c439b8a8a 0x202c6bb80e10f8e) (w 0x389401988f11192 0x5b41cd84cf035a 0x166c3418441088a 0x5b62a2859f02ee)))) (q (q (q (w 0x5b40198e5711e5 0xe6e33d889082db 0x21e429283390295 0x1a0c33d84d31696) (w 0xd6c5294d5f8a8a 0x238c2f08deb8c12 0x1a9c18a8d5f118e 0x6c41cd84c90d06)) (q (w 0x166c0bb816f1ed2 0x5b472b85450b3e 0x389633d88d89abf 0x2d2c6658f530a49) (w 0x357c1658e2509a6 0x166c3418f69035a 0x395c0b685450b3e 0x1494184814a9abf))) (q (q (w 0x151434184d31696 0x1a0c6af86a711ca 0x5b40b785450b3e 0x2d2e2628f628297) (w 0x357e33d810911b1 0xc240a681351696 0x210c0b7859f0a4a 0x166c0a5816d098a)) (q (w 0x53634185450d4e 0x135c46c867b1ec5 0x52c2628843029a 0x52e0b685450b36) (w 0x1f1c0a6c7010239 0x223c5af860882db 0x15143538315068e 0x5be3f481810d06))))) (q (q (q (w 0x5bc64f8ea918c5 0x5be2a28445104e 0x5be0b78a071c49 0x2d2e2ea8dc711c5) (w 0x231c2f0893911c5 0x257c46c850b16bf 0x52c0b78b4b11ba 0x5be34185451326)) (q (w 0x3aa44c9c67911d5 0x52c0b7867b0a0e 0x13e42d4867682df 0x1a8c09a80cf0186) (w 0x23c2061c6a70612 0x1aca5a5c5e11b8e 0x8b41a880c306ea 0x1a8c292830904a2))) (w 0x1a0c46c84d30d4e 0x30e33d816f0a8a 0xc2617c82bf1901 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(14,34155733401252737667211269),(16,515044718533180521813973803150),(25,16979255381),(28,130302598054029),(35,113260906135695),(45,1261037035473600517),(49,500950148459636104447681762642802568929297),(61,109962438246537),(62,1080969475564830864),(63,8117414157133615890445),(71,1040455223679312073),(97,633901772974226565191168893012),(99,139104395731133),(104,117661972979867),(118,1261054627659644933),(128,116560313417877),(129,1153048511153373359),(139,1080956277666685031),(151,1126020867819806867),(153,1080973873006977129),(165,1153060607929049304),(166,29058400264),(173,36558070220434978329843901458767986772),(175,1139537711398051893),(178,1261060126694170644),(181,10551960975468025610271),(182,25300303880),(183,77380587521267887432998996),(185,68007944125088694094856325),(190,11806208975238309601309),(191,711654512695975969),(196,131407143190700),(201,12986944727638283100177),(220,8121049174),(221,138554573168781),(225,1315075283132653572),(226,1315079681447600132),(241,262470492369517729969126883367),(259,139101173907520),(261,6936791021115222950025),(268,8782540869556344792471200375939080),(270,174826644299806),(272,1436706559140151340),(275,990910679572783237),(277,1139534415213011077),(278,12483674284),(280,96725429056282854917668884),(281,940931148534558564588571697184),(286,1315111018065862660),(297,1387155418836803613),(300,49183545467200383874201322732220628996),(302,544992731664121864),(305,124825649438156246720233486),(310,1035945575865442438),(311,131403989008559),(323,1248986025796747394734326425294449235749904430),(335,1085469776657350801),(346,1062960026334036105),(349,1711436583582441549),(350,905298849701363728),(362,11363757328497979400212),(388,815247751365599391),(392,124258908332187),(393,5071142200200959281524266887250066),(402,11806208965891655467037),(410,436900846270414856),(423,117110136447109),(425,9298023808193998979227),(426,1135012671898681500),(428,1153045213624377377),(433,12986944727088862855199),(434,153937332404243),(436,1126006022332702874),(437,106115691282591),(438,12953575596),(439,9445602263833614090415),(445,12819202207),(446,1564844),(447,139104396050663),(448,71637414880632635242348680),(461,117660630065216),(469,1013416031379857565),(470,80273342496835),(471,2804229396311381688324),(472,9335178522161833042077),(473,108311694327940),(474,109411205955716),(475,116008275722372),(476,124804368744580),(478,84633367599133480162197536),(479,262470492295739760873408970758),(480,1459208065542299652),(481,1459212463857246212),(492,954875284611965060),(499,12027736546106405347334),(500,12027736550504854511622),(510,963883583378350214),(511,1035941177416278150),(512,1035945575462789254),(513,1080995317645164718),(516,2398355985746635161608),(520,12101951365465422479368),(541,15053020595190753755202),(543,112709740839044),(545,113809252466820),(547,120406322233476),(548,7268526131177983385617),(573,12101951378661038481481),(591,12987070831176427241489),(622,981902380739747986),(629,9224389971881160777906),(632,584376011005927966967250436260),(647,1013428676367474808),(654,1860038329325281306),(657,4169401060404111065105),(672,2515281262251981731506388558430236),(691,1135030266232471708),(694,3088737),(700,122407650373614628820762655),(701,132504910110884),(702,262472003637517751443241058334),(707,238049972158517),(739,139104396042430),(747,153937332674589),(767,12148088853),(769,13577884560991651110985),(770,4464580475937247166512),(771,1387141674136117293),(772,4464580475937247166496),(773,3568263527607189246879915393821370851401130001),(777,1639371844329504812),(778,1639378441399271468),(788,1135039063399170220),(792,33551602663459632861003820),(795,5192923329041194570895914067009712),(798,8302025743848468717728),(803,1130533811484336284),(809,137452846440607),(815,896324638145159302),(847,139104395993295),(868,9335178524913699397813),(871,139103724904661),(872,277331515939624790701357154348),(873,106690655276233193636855816),(874,1787965337157812228),(875,70126036028970345511034900),(876,1751958533056086060),(877,1823994134176776196),(878,1842008532686258180),(879,124259512500402),(880,229252201357332),(881,563009333223923732),(882,3514653),(883,3547445),(884,423386198426517512),(886,81304430810679363213336642),(887,3350799),(888,3481873),(889,3547409),(890,972895731106570441),(891,1044962121438535813),(893,3449113),(895,3514649),(896,3547417),(897,262470492037476332793191841836),(898,3547421),(899,3547423),(901,3219749),(902,3252517),(904,3350821),(905,11363487112520941248532),(906,153935990202388),(907,9335070436322008604836),(908,3449129),(909,3481897),(911,3547433),(912,1769972931565568044),(913,14352044320389790793794),(914,1783483730447679532),(915,14499618272979467206722),(916,1819512527466643500),(917,1842030525603495980),(918,1261030437799829509),(920,3350833),(921,154485410668564),(922,3121461),(923,120960709206217),(925,2150190453584585897409895756611588),(926,307041168527758110209454997532),(927,3350845),(929,70125667463443971597992071),(930,139104395796661),(931,1139534415614607388),(937,3547457),(938,3187055),(940,3252549),(941,1319596477093814276),(942,3252551),(944,12138466566639385706544),(945,3481929),(946,3514697),(948,14942340130748496445506),(949,3219821),(950,14610298737421724516418),(951,3318097),(952,8301940153461960220805),(953,80273342496875),(954,2271892346101135253292025345753104),(955,756685010740740136),(957,62569327476838052316414088),(958,756690505009790997),(959,563003284097843229),(960,3514709),(962,194070111248454),(963,4464621025928092917825),(964,900800198816596040),(965,130857387614409),(966,15973441695),(967,954843394345042004),(972,137454054547615),(973,864771401797632064),(976,1134987379439861884),(978,1643855650264489988),(980,1080944183911415920),(981,963850593599782998),(983,8486204891529061244949),(984,1085491219550249096),(985,3481969),(986,1035908187637710950),(987,9335137996365679403184),(989,1008926177124515936),(991,8523413693780588830886),(992,9445602261634255159453),(996,810728206269186100),(997,657604719426961424),(998,229256563753020),(999,2213847999418753777672),(1003,119860593524856),(1004,8523413684433733386406),(1010,8892344072204908036229),(1016,563009333559468052),(1021,1085491220020134095),(1026,9445818464106941522125),(1032,563009333559468085),(1033,1950105372258115613),(1037,1261030437799755793),(1041,711649014467035166),(1047,9445746396615687774353),(1048,132507124900030),(1052,8301958157414907936913),(1053,1085485721992159433),(1054,15053034108739421585474),(1055,9335047913926496157736),(1056,127008023060649),(1057,77380587521267891191816336),(1058,132506655137951),(1059,8855405520568055570473),(1060,1085491218207908000),(1061,37480722203628425615786028),(1062,118211795820679),(1063,4612194975767178092576),(1064,7416248718502241697832),(1068,10920981455571303825425),(1075,42540184510209608690311620194592063520),(1081,9445818456959310561487),(1088,869283245211238428),(1093,1085494515803168934),(1100,9445818439365111029917),(1105,132504104460445),(1107,123314344747336099095494722),(1109,16175128745),(1111,34156139369260885760835601),(1113,1139537714418983069),(1114,139103321890973),(1115,2398346974700163596320),(1116,12987016787981905764417),(1118,846777897163571333),(1120,80273342496888),(1122,99136086640987943144554504),(1128,111225344864159682288812109),(1136,11806425167262682431505),(1143,1139534414205222942),(1149,72846304040972138493558980),(1154,6004316231097827095129925926305796),(1158,876630),(1159,18610672720312785016853357643666948105),(1161,1711436585125814331),(1162,563009332753997877),(1163,123709488275654),(1167,2892057),(1168,828761848849604741),(1169,6936804533563372576901),(1170,8302025743848535761056),(1171,436896997308620808),(1172,1540284404713701407),(1173,169330495422517),(1174,3383639),(1175,3416445),(1176,37783101264009320020279328),(1177,4612172460519766851616),(1178,1071984270166614182),(1179,17181819091),(1180,1153060609606951132),(1181,12987503185538090344480),(1182,544759509646406076895413289100),(1183,1130524467246309524),(1184,1153060609002741965),(1185,7969952822025367224453),(1186,7969952822025367494789),(1187,169328817643549),(1188,139103724863681),(1189,725145517147291678),(1190,1044959372659425413),(1191,11806208974137992675345),(1192,1035913683047981077),(1193,14563614787),(1194,9335047913926496256052),(1195,42540184515161372906286351990369239209),(1196,111225640025578959729721392),(1197,1085491220019667089),(1198,99135754568056224639754248),(1199,139103724535895),(1200,1153058959735447742),(1201,3416405),(1202,111225344864159680141066285),(1203,1035937876733272169),(1204,8560329705974398525606),(1205,3514721),(1206,2892097),(1207,2398355985748044578848),(1208,154484940767252),(1209,3449173),(1210,1139528917520589001),(1211,140754468831420),(1212,15089945617330784911409),(1213,9334908288592877338778),(1214,66498779238544706425299091),(1215,8117540287063462060180),(1216,1153060609002799292),(1217,1153060608666992819),(1218,139104395796676),(1219,132507191689388),(1220,959370087072440467),(1221,968384434159108228),(1222,860287045972762772),(1223,8117513261617339646099),(1224,16980492513),(1225,126458199482454),(1226,1441256888481480736),(1227,3416373),(1228,9445872508950931939516),(1229,9445872508949925167261),(1230,32988905865236),(1231,1535774206540029981),(1232,29319845709414272392757277),(1233,7969952819276588228755),(1234,53332018757661),(1235,3449209),(1236,1697892797673504800),(1237,1139534415481462938),(1238,9445872500154570506445),(1239,7859020122464376094840),(1240,9445872513899069612189),(1241,76473782453573928690876536),(1242,703187724824897537175839735820),(1243,1085495069048955078),(1244,563000534983155732),(1245,563003283292266516),(1246,68725986730013),(1247,9445818456958035165359),(1248,563000536660975669),(1249,4612100382582011887636),(1250,1711436584387575837),(1251,7969952819276588228756),(1252,972894631594893460),(1253,176475643224084),(1254,53198639728292136364343429),(1255,127558517137613),(1256,3121473),(1257,2398355985748044546068),(1258,209460992057380),(1259,1044959372659728548),(1260,1017933926738911410),(1261,563000534983155748),(1262,8560307180828496044165),(1263,544758907139085310978716827701),(1264,1085491220019675281),(1265,732931838440609541394807521321),(1266,3449161),(1267,257520848090832965900827885576),(1268,17181941998),(1269,8892344074404401520797),(1270,127558516318277),(1271,262470492258846274375257702404),(1272,9298240004618700030148),(1273,139100905971886),(1274,257520848017045989605989679112),(1275,959382182504931349),(1276,208923115102268),(1277,194072191664188),(1278,4612122918174146920480),(1279,77380144848956864553394321),(1280,101167217803412),(1281,127558517031021),(1282,194069977014340),(1283,1139531116677685405),(1284,1139538264241840329),(1285,1139534964968611987),(1286,869295895300423853),(1287,139100905914525),(1288,229254349103172),(1289,137454121795771),(1290,16845750444),(1291,32039854985043498058162180),(1292,1139534965237235890),(1293,1013429776953188485),(1294,127558516768837),(1295,37782916796576829731733536),(1296,1085491218207932573),(1297,186923151433781),(1298,12987016787981905764384),(1299,633898146676441616215547707565),(1300,4612122919274463854624),(1301,9445818464106941382829),(1302,1544788004811014176),(1303,130854635815084),(1304,4612172442924828983328),(1305,62870046294216368882516103),(1306,1589810803387924500),(1307,98966516178965),(1308,563000536660934676),(1309,563000535318700052),(1310,124809201172684),(1311,208923115102300),(1312,153938137784337),(1313,1711436584052170821),(1314,1531305793096949828),(1315,103366442524836),(1316,1040433780048076967),(1317,99136086609449551411879943),(1318,12101573072442572193833),(1319,66497856896837421320347788),(1320,169330495365156),(1321,17181941950),(1322,127558515990565),(1323,58035080926042198874169384),(1324,229254349103124),(1325,194069977014292),(1326,3579082728199984250900),(1327,544997683828957251),(1328,32040297616812779986280454),(1329,106115557138606),(1330,103915996954781),(1331,7084401004151520624668),(1332,68010121088617062100770900),(1333,279807698175895011507852148768),(1334,990912328840241309),(1335,828761849185280148),(1336,3837283095438648672264),(1337,71333560125763489279221905),(1338,34155733401264833905893396),(1339,1139548159443697837),(1340,92368641007625),(1341,8560329705971982368937),(1342,186930197864468),(1343,105563586043937),(1344,11806479210458210877493),(1345,1531277205324406804),(1346,2433305),(1347,176480005619772),(1348,4612100385331260817440),(1349,50583239393300),(1350,154487558414356),(1351,995412079304810661),(1352,2629913),(1353,21542207508),(1354,1126004373065261210),(1355,18791702560),(1356,1044962119492403369),(1357,21542207496),(1358,106115355779217),(1359,124259512238227),(1360,16779165855),(1361,8276094662233603991441753449431069),(1362,7674732831760427630725),(1363,3579091736498750930976),(1364,153935184920595),(1365,154489773064252),(1366,1044962122311188615),(1367,123314603042287727034376258),(1368,1013430876733325513),(1369,990909030104334357),(1370,137454121795731),(1371,137454121820307),(1372,828761849185075333),(1373,1040437078246555688),(1374,235299515310100),(1375,8855473082259047522356),(1376,4868332964281059952614886513688712),(1377,12544848947193070657556),(1378,68725181423645),(1379,186926976696405),(1380,1711436585461260333),(1381,563009331076177940),(1382,76472675441731484377055377),(1383,292766964349403156),(1384,972895731307806868),(1385,1441220604597764125),(1386,68725181480989),(1387,9445818464106941358256),(1388,34154847844943360432537620),(1389,10920940906132697063462),(1390,10920981438529343397926),(1391,77378373754333815486283921),(1392,1878069769794723860),(1393,186925366026269),(1394,9445602263833815285905),(1395,99136086640974748803276808),(1396,932341340871843994),(1397,72845455265533977341075592),(1398,127558852591782),(1399,14362591365),(1400,9445818456958303469725),(1401,5192891141994123632034088530215056),(1402,120411020517574),(1403,14429487224),(1404,17181917377),(1405,109960826789897),(1406,106115557081245),(1407,93098061301628608352256004),(1408,5192920848324748566822155634442396),(1409,846777897163210872),(1410,66497856833789775383339156),(1411,130857454854319),(1412,9445818456959042052256),(1413,9445746396066468855965),(1414,8597155632980245651604),(1415,1071983720074371111),(1416,9445768899768605802656),(1417,1139543209829400736),(1418,959375032324243576),(1419,75564874335441879278280861),(1420,106115221569702),(1421,16779059393),(1422,1035937873579024425),(1423,1153060609606951100),(1424,1044962122310688903),(1425,1044959369370869893),(1426,1022420481855627428),(1427,12101951378660031799337),(1428,1022418282630906004),(1429,77380144799410671985524896),(1430,1017921279804940452),(1431,153937332576288),(1432,15436021847),(1433,1139534415615606904),(1434,138552827412601),(1435,138004548583588),(1436,515043811359123902082040602744),(1437,9445818463006959935664),(1438,140754267127919),(1439,1153060605512843445),(1440,70126220906302428157116551),(1441,1080943079768596521),(1442,1017928977191755954),(1443,8523328117690885988497),(1444,132506654875825),(1445,5132068667753710191948275175309385),(1446,138004749754540),(1447,139101174472878),(1448,11806425149670160703520),(1449,140753461821619),(1450,130857454854342),(1451,7969952822021810364549),(1452,8855301925678172479529),(1453,140753663148204),(1454,9298194926832661831741),(1455,5192923331760687279129431194280020),(1456,1080973869852729385),(1457,140749166706847),(1458,64079746868077093224218708),(1459,812186592599899358982828531782),(1460,12986944727639021322271),(1461,815247201609703581),(1462,11806425149670160670752),(1463,37783101241484723941089312),(1464,1884247),(1465,3023129),(1466,869296994543140880),(1467,12986944723789992796192),(1468,139103389237426),(1469,14429388830),(1470,968391031363379333),(1471,1531277205727518788),(1472,106115490029732),(1473,1085494518957596873),(1474,846776247694557221),(1475,16980123807),(1476,981897982156210240),(1477,62871559003799854209179781),(1478,2072769),(1479,186931808477204),(1480,102768029845774438715006996),(1481,1080990367828877417),(1482,12987016787981905797152),(1483,153934379614215),(1484,153936527171616),(1485,118210385412126),(1486,869283249304879120),(1487,12987070831176964505632),(1488,1711498158917820469),(1489,869298094524989600),(1490,1153060607928680605),(1491,990910129817329812),(1492,8117535783463566090397),(1493,118208171376760),(1494,186923151433795),(1495,103366241058964),(1496,9335137992517052784785),(1497,16980517023),(1498,127008023158985),(1499,106115490029716),(1500,16980517102),(1501,16980517054),(1502,16174817461),(1503,138552894587004),(1504,208915598762076),(1505,1711436584052072507),(1506,139101174407316),(1507,132506654875838),(1508,17181917343),(1509,9445818460808339390640),(1510,959376134184804486),(1511,139101174407332),(1512,20605184100368234123130393486312914948),(1513,141295566585920),(1514,16175128774),(1515,1085494518957662409),(1516,138551283908638),(1517,990910129817288852),(1518,1441255788969967648),(1519,12101532530700077023273),(1520,108312969494662),(1521,1261048030589878292),(1522,11806479192865621934111),(1523,12101532540045925842961),(1524,815249400095285269),(1525,186923151433747),(1526,9298285040065083605182),(1527,79172890599433),(1528,3088713),(1529,1085495069048881318),(1530,8117535783463230546077),(1531,21542936680),(1532,4464580475937112850464),(1533,11806208967541325561887),(1534,905329640121639048),(1535,139104395632799),(1536,139104395952316),(1537,8043748802220925706372),(1538,462804790350056340991316879557594156417028),(1539,14610330271413866733609),(1540,29139474317332),(1541,16779165863),(1542,23689691144),(1543,14905446628855839596585),(1544,1085495069049110703),(1545,139104395632813),(1546,981902380337037398),(1547,4612100385331193577503),(1548,3910993502291873857566),(1549,15973769406),(1550,119688268305299409180672066),(1551,132506655056073),(1552,65289853509026811628535944),(1553,229256563695693),(1554,16980517045),(1555,292768064666337300),(1556,16980385949),(1557,1139532215585316984),(1558,16174817452),(1559,3837283095438514454536),(1560,117110941851805),(1561,15680200863405396230152),(1562,1085487370991116408),(1563,62870636594536924620898437),(1564,1153060609002537147),(1565,14647975849154721423392),(1566,1648378493358686247),(1567,140753663000735),(1568,19931594760),(1569,3837138962656239288328),(1570,137452846637246),(1571,12987070831177568526368),(1572,132504104681649),(1573,1139543210366369956),(1574,1076480171736342663),(1575,3579091732647238598664),(1576,959366236432547868),(1577,1080983771162443888),(1578,8276094662233603991440655548694560),(1579,1153027619627016352),(1580,13577312602188096593959),(1581,8302025743848468381841),(1582,8560262142083443769477),(1583,7969952822025031950483),(1584,1153058959668330702),(1586,7969916788280344584325),(1587,66498484090639526938181777),(1588,72845455265533977341075596),(1589,1153058959734964383),(1590,7859141737249454276765),(1591,963856087936311317),(1592,53198639737299335484866695),(1593,871608923411475773052359835680),(1594,86869472190497),(1595,65289853509024612403519621),(1596,33853944681730844303654916),(1597,7674638256168252850309),(1598,1441187618913361937),(1599,12986944721041146249247),(1601,1711436585125814325),(1602,119859250970779),(1603,119861130461395),(1604,9445746394416597770400),(1605,23689691156),(1606,127554355568709),(1607,9445818460806795862192),(1608,4464621025928227135520),(1609,1153060609606516909),(1610,37782510954692559136620573),(1611,34155733495842073737429012),(1612,127006546501801),(1613,954873077802803209),(1614,62870636653085369849487496),(1615,9335137992517052768401),(1616,990910679573102613),(1617,129757943226532),(1618,959367887847833733),(1619,6678478045741919027240),(1620,1013430876733251732),(1621,139103321833629),(1622,106115020071060),(1623,139102516682909),(1624,77380587377136758519431341),(1625,9334867745746440749088),(1626,140749837844652),(1627,828761849185149061),(1628,58337681405932864185557137),(1629,1035925232349929606),(1630,9445872506202488479932),(1631,77380144848956865694474416),(1632,9887945740058032709636),(1633,114859759342597481028755488),(1634,9445818456958974894240),(1635,1531276106215890964),(1636,137454457340082),(1637,990910679573217413),(1638,1585320401323032605),(1639,1531292599292960835),(1640,153935184912413),(1641,9445818456959310553289),(1642,8117540287063193264261),(1643,1711436584052072493),(1644,119861063303365),(1645,139104395698333),(1646,1044962122311262409),(1647,140754267545831),(1648,4462669916623847844076646281920645),(1649,13909313446075121041416),(1650,16980517095),(1651,140753663287486),(1652,7969930299079226622085),(1653,59848063728020279710761032),(1654,66525352976425),(1655,8560239617486827618436),(1656,1040455772629680294),(1657,22079807592),(1658,9335178530960543547549),(1659,3579060207449847095316),(1660,262462935697557289666426953732),(1661,1387177408666705956),(1662,16979525696),(1663,972894631594926228),(1664,12986944727638753157151),(1665,11806208975237504303121),(1666,9445746396615688069277),(1667,8302007727800557535380),(1668,118761685926023),(1669,1387177410411634741),(1670,132506990731428),(1671,1139543212446990500),(1672,186922681524277),(1673,153936527097873),(1674,1387144422915022868),(1675,981901280825409620),(1676,72846340893922941463986312),(1677,8892145892378008592529),(1678,138003206561927),(1679,972894631594893333),(1680,1391665616876118045),(1681,8302025743848334500000),(1682,1531347583196438595),(1683,990910679572709523),(1684,77380144857966262831538351),(1685,309519165997544756919495245870),(1686,972894630990479507),(1687,127006747730084),(1688,140751515803838),(1689,1013429776952729733),(1690,8302007725051778162845),(1691,111225344864159680946511889),(1692,1135039063399170237),(1693,120411020517511),(1694,2695489),(1695,111225344864159681416273961),(1696,72845344589573134576918664),(1697,9445818460806728720560),(1698,8560329705972452130985),(1699,11806353092076257116189),(1700,16980385951),(1701,1585320401323089951),(1702,69521204589670402503540870),(1703,15436030019),(1704,9335137987568781041812),(1705,16980385985),(1706,9224362942036186472595),(1707,1040432680335081608),(1708,8560307184677793996933),(1709,16980517084),(1710,9335065929974743187652),(1711,116558098538580),(1712,16980385982),(1713,98967322140813),(1714,1022438075987951764),(1715,12148088980),(1716,544975689837969428),(1717,348489191385925354324619846342153684394153),(1718,153935990218760),(1719,77380587593332632524955816),(1720,2292174757820739162940198124306436),(1721,15503769769),(1722,1878069770600489028),(1723,206716307120201),(1724,1013429776953188487),(1725,1080990362527146057),(1726,140754468847788),(1727,8560262142083443753095),(1728,8855432568010047725680),(1729,4464580493529634553916),(1730,1711436584387518493),(1731,12986944728737324982289),(1732,1585320401457225760),(1733,1017926228882333860),(1734,131957436235919),(1735,9445863475360981967008),(1736,72846562344937562689806512),(1737,3394583751268568899604),(1738,17614238560735380151456110419145769004),(1739,1265580220472336404),(1740,279808000370424893023302664236),(1741,1139538264241643693),(1742,127006076666023),(1743,423386198627844103),(1744,1000352269977598010409617891360),(1745,1139534415213011092),(1746,66527433064468),(1747,126455112474664),(1748,118211795820692),(1749,64381498707634834069553192),(1750,14610298723676822274079),(1751,61151627840759837748313717404443615249),(1752,3136239260595290284064),(1753,8560307180278673342613),(1754,1531292599292960788),(1755,12986944727637813633041),(1756,9445872508950931841198),(1757,1261023839924658184),(1758,70126220951341722898841734),(1759,990909030104375444),(1760,70126220951341722898866310),(1761,104466155503782),(1762,1139532216055480440),(1763,1139548160853287132),(1764,12987016787981436035104),(1765,1130524467044843668),(1766,15973802153),(1767,1639371844329447468),(1768,1153060609606656157),(1769,8892402627796626940069),(1770,17181941932),(1771,111225344864159682557190192),(1772,237502900961340),(1773,972894631594852373),(1774,4612122914324513988628),(1775,66498779238544706290983045),(1776,106390084249006641368277023),(1777,77378373754336014173970577),(1778,140754468872423),(1779,9445872508951737270448),(1780,954875284611965093),(1781,77380587052830298093355040),(1782,15571148975),(1783,9335065932723455115348),(1784,66801121450496542247518344),(1785,65289853518034010883276933),(1786,10921224649953329414185),(1787,8744747577974843482260),(1788,1062977068563013765),(1789,1261048032200392721),(1790,103366241099940),(1791,8560329705974398263431),(1792,119687567288493311217205314),(1793,16779165868),(1794,8117526774614708363397),(1795,1022421581635739802),(1796,1013430876397641888),(1797,1071983720075411495),(1798,963883583378350217),(1799,1387212600152334356),(1800,16175128742),(1801,1071984270166999175),(1802,1139542662556950734),(1803,153933708402696),(1804,153937332576264),(1805,77380144848956864553410729),(1806,141304223498304),(1807,10920940892388331929617),(1808,127007888842916),(1809,15089914069593136472110),(1810,117661972242516),(1811,1139534964834541732),(1812,132506990731460),(1813,9445746392767397101725),(1814,8117414157133615939717),(1815,563003285440045109),(1816,20771337592410081520240230993746149422),(1817,1441205211435089968),(1818,810739199908823092),(1819,1319612968828518444),(1820,1711436585126027349),(1821,10920940906132697063460),(1822,127007888842789),(1823,1139531116745236676),(1824,70125999545371894375547016),(1825,229253879136309),(1826,22065294554938933353095188),(1827,111225344855152482161532969),(1828,1139534415078695060),(1829,8302025743299115614368),(1830,33853944816841031409844268),(1831,2150098845719447346883892655210500),(1832,89464347858003058472853521),(1833,12101532530700077006889),(1834,8302025743848065704081),(1836,11806425149670295044137),(1837,1639371844329504829),(1838,981897982156111924),(1839,1085495069049110726),(1840,1135026966690889852),(1841,117661570236615),(1842,1035947774888738918),(1843,65289669010057028514947217),(1844,106115691421877),(1846,1315075283132653581),(1847,132504305901737),(1848,17181425843),(1849,17181843628),(1850,981897982156013608),(1851,53199193144132843315757192),(1852,17181917356),(1853,59243416400319521383055493),(1854,14020088505352482988085),(1855,14905446628856040955950),(1856,6198808639032118452264),(1857,1008905279020638229),(1858,1080962874132307989),(1859,137454457053343),(1860,17181425775),(1861,12617949353),(1862,127006747828393),(1863,8855473069064907989020),(1864,128452537793668148296753200),(1865,153933775511559),(1866,123708011520157),(1867,1261061224729313297),(1868,9335178528212234002589),(1869,116011228922022),(1870,1013398437381013534),(1871,981897982155915292),(1872,71637415024765417651994760),(1873,75564874335436931207626906),(1874,16175128769),(1875,77380144655278989490167977),(1877,111225344837137533896097839),(1878,9445818456959310487712),(1879,810729855536627764),(1880,1139511872942620836),(1881,9445872508950931865769),(1882,99135754550044025355288644),(1883,10671390840),(1884,85769960726549),(1885,139104396091623),(1886,623994323909180582197724250245),(1887,12819341489),(1888,109960827437065),(1889,68010047270111171421732997),(1890,72544367756477362286616730),(1891,1139538264241578153),(1892,8892375605650314879142),(1893,1013431426018943096),(1894,1013429776952729720),(1895,414377899324579860),(1896,17181941980),(1897,62870636594528677679530000),(1898,1126024166355148978),(1899,58337681405931764137042065),(1900,563003285439774740),(1901,1013431426018943123),(1902,119687825583426245512011807),(1903,139104395894941),(1904,139103724904655),(1905,9335065932723052249140),(1906,574473699433001609407595872390),(1907,1585329197751697425),(1908,9298240004617693397188),(1909,8302016732800856170616),(1910,1076487319166034117),(1911,2398315440155849367560),(1912,13355860100),(1913,1261048032200564767),(1914,9445818447612588982445),(1915,4169292959169311309841),(1916,20736802824),(1917,17181663391),(1918,77380144799410672119685280),(1919,79172890533919),(1920,5755947166927203590164),(1921,10331077467177883082783),(1922,8301791526421677801502),(1923,851279296895164548),(1924,140751381471407),(1925,127006747729957),(1926,1044959371854258309),(1927,9445872508949656772796),(1928,9445872508949119860913),(1929,153936527073297),(1930,9445746396616225054921),(1931,8855247895680609230900),(1932,8855473075661977755750),(1933,127007083274373),(1934,1535780801998913553),(1935,869295895099048102),(1936,140754468577468),(1937,981897982156275784),(1938,98966516703364),(1939,1085495618804056136),(1940,9445818464106941382847),(1941,12987016787980898795549),(1942,1040435979876712583),(1943,4464621008333759127584),(1944,16980517052),(1945,8707908162161353302184),(1946,23690420328),(1947,4868293345967529398097962876371080),(1948,1873533183275270192),(1949,139098824638494),(1950,111229919670200760267186217),(1951,68010120926460533521105029),(1952,1315075283132653589),(1953,11364509433485181943848),(1954,1842008535035191302),(1955,7859249834636969582728),(1956,8486403099393105141824),(1957,8043730788922128744582),(1958,169329153187869),(1959,8486403092796035375156),(1960,8855473088856117289024),(1962,1441187619047604255),(1963,1085487370991116421),(1964,4464440864347389141012),(1965,1062973771169046661),(1966,1157564208629350464),(1967,1013428127752855750),(1968,132506722296001),(1970,5132068667753710169477012927348880),(1971,1013428127148851393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612790,get4 s2612790 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612790 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ac42f81e504e9 0xe643278e4704ee 0x1f0c1ad87530f66 0x23c46bb86090f8e) (w 0x12344218bb1013a 0x183435383150b42 0x23245a5818f0d46 0x1a0c2a2814b0a1a)) (q (w 0xa2c184885e86a3 0x19fc3e387530732 0xc541a881a70fd6 0x63c35389f30696) (w 0x52c28688c91696 0x2de2184c6830a8a 0x3cc06784f90b52 0x134c2928309026a))) (q (q (w 0xce433d88d91016 0x1b241cd86a70d46 0x5bc2a286830186 0x33e5af8dea8187) (w 0x33e06783150d4d 0x33e0678b1b111d 0x63c4138799111d 0x141c40480cf02f2)) (q (w 0x1a0c0b780c30a16 0x23c2061c14b0a8a 0x60c3ed40cf8bc6 0x6043f04135832e) (w 0x4520b7c1351042 0x8ac57b41158e66 0xd4628586f48613 0x4440848c5d076d)))) (q (q (q (w 0x142c25583eb06a2 0x169c6ce85d086a3 0x29e457d885a86eb 0x1a9e2858c888b53) (w 0x23ea364c05f1c2d 0x314c73283b31806 0x142c005800d000e 0x30540198d168e67)) (q (w 0x2d2e71288e49087 0x2d7e28286710ba1 0x2ec61da83b70a09 0x1392629c0651819) (w 0x1c04072811f002e 0x3963c989630f3a 0x18a2536c54b14d9 0x37140f683818702))) (q (q (w 0x1492631c3fd1c1a 0x8441238d45061e 0xf2c1e885b118c6 0x19dc445804307f6) (w 0x7b466c84d30d0e 0x29ea0f6c5a70bda 0x17b40f685b50396 0x134c2d386870cee)) (q (w 0x32c46041ed99b2 0x134c343867703da 0x17b437b85a719b2 0x7b628084008197) (w 0xc3e31f83f70b91 0x100608881090765 0x22522d8c32d128d 0x1a04354488b8cf2))))) (q (q (q (q (w 0x2f540268e10928f 0x33642a784f2809b 0x9fc140877494f7 0x1e3c5fa800e84ff) (w 0x3e29385330a76 0x1852031c4a500c5 0xdf2631c72b0f4e 0x2bf40b04c8194de)) (q (w 0x345e19183909913 0x253a6cec0c10225 0xc8c1684deb832e 0x385e33d88789c1b) (w 0x3432723c9371ebd 0x115475a4e578c2e 0x3aa60c586089cd7 0x16e275ac3290c11))) (q (q (w 0x155c6914f538c46 0x361639a8d849a47 0x1ada7b1c5770b09 0x3da635a86cd0d02) (w 0x23027b5c60f0d21 0x27e42dc4f6d8cf6 0x3dc633c87b49edf 0x3dce2998a590f79)) (q (w 0x167a7bac2f71631 0x65c1cc4f778a86 0x65c40d4f798522 0x12141b986b49037) (w 0x208a7bdc6c307fe 0x3dfe0c18f7d821e 0x1ddc07385ff0f91 0x1f1c380811d00ca)))) (q (q (q (w 0x1e242f08da51aee 0x3dfc1db88c11ebe 0x17fe1da89170f1e 0x3e0620285150a09) (w 0x1c045978cb30f91 0x1ddc460867f0f8e 0x32ce7bf8397051a 0xecc5ed80d31b49)) (q (w 0x12342848e669f07 0x149c45c858d1e46 0x3dfc1da83b31f06 0x1eec33f87c512d6) (w 0x111c21f84430bfe 0x1f2c659878f0fae 0xe5c146877711c2 0x110c2ff87bb1efe))) (q (q (w 0x33aa470c447087e 0x1f5c1da85e10baa 0xe5c146877711c2 0x111c21f84431efe) (w 0x1754675877691c3 0x32ce6bb867f0bc6 0x1d344d383b51182 0x81421948e191c2)) (q (w 0x1ed428489d70f7e 0x178c2ea8f230eee 0xee433f8d770ba6 0x110c1da83b3088e) (w 0x1e3c3a689a7087e 0x23843d08e2f1502 0x10fc22185ff0f76 0x192c3484ceb888e)))))) (q (q (q (q (q (w 0x269c4b5867f0b1a 0x1d2c3a68751125e 0xa3474587769ccf 0x399c1c98397062a) (w 0xecc67587c9001e 0x110c2ff87bb1efe 0x23843d08447087e 0x10fc22384430fae)) (q (w 0x17842938f8291c3 0x33ae28487890f0e 0x1e243d0800f0f0d 0xecc1dc850916f2) (w 0x17fc3dd82bf076e 0x399e223843f0886 0xf0262ac36318a9 0x2814072892f1ed6))) (q (q (w 0x1cac3ac8c550f26 0x208c1ae835f1b5a 0x1dcc007884f021e 0x3e0447083b3075a) (w 0x111c21f84430f76 0xed41db8f7f0bfe 0x3e4608e670f1e 0x1e82072c2bf16f1)) (q (w 0xee41db80e5001e 0x3e1db83b50a0a 0x17fc3dd8f7f19d5 0x2ec4223843f0886) (w 0x3c2c3da40e59182 0x178c2ea8a510eee 0x39c37c8da5132e 0xecc072878f165e)))) (q (q (q (w 0x230400787c91efe 0x3960738da4801f 0x3a7a1d6c50709ed 0xf0607087c9195a) (w 0x34c1d6878f01ce 0x17fe0328e18875b 0x32ca3b9c50709e5 0x2cbc1e047a1876a)) (q (w 0x24ec27c43c181a6 0x14141d985090f12 0x1e3a3dac3b7076a 0x46406987b50782) (w 0x111c221800f1712 0x25ac3e38701087e 0x6147be43c18f8a 0x3a543bb43c18782))) (q (q (w 0x46c0bc80651d3e 0x17847be83ad1b4a 0xf043dd8f5f0f12 0x2e2446087c70e02) (w 0xecc221843f001e 0x1e841db83b5088e 0x19ec60a43ad9182 0x1e3e13783748783)) (q (w 0x37dc2dc82491609 0xe9c1218b2c8493 0xeb47b68c148487 0x1e862238443087e) (w 0x1a1c34489570b91 0x337c31985f10cd6 0x17a469c47b58d7e 0x7647ad8baf0b6e))))) (q (q (q (q (w 0x16e2470c5a707ae 0x24ee16d86478c8e 0x13e433684d31365 0x239416f82db1b8a) (w 0x33644abc03312be 0x1a0c11683750c86 0x18fc4ab46858d0a 0x7c42e885cd0b5e)) (q (w 0x169c3428ab71182 0x30ca342c1d503b2 0x246403286fd051a 0x17ac2f488d51e06) (w 0x12c2e649578ba6 0x3adc41a89571367 0x6f40ec88c103e2 0x1a1c76a4b058b4e))) (q (q (w 0xff400183d9165b 0x2a7c1da4c338fae 0x1f5c61983f51e1a 0xafc2db85b508d2) (w 0xe0254fc5a705fe 0x3a342da84690836 0x39c4ce43818b4e 0xe04442841b8646)) (q (w 0x2394019891d1c22 0xe0644e81831c42 0x39c47280cb0b6d 0xfe41088277159e) (w 0x37040f583230086 0x169c442895f123a 0xbe4479889d0306 0x10c0f583808087)))) (q (q (q (w 0x179448c404391e6 0x23fc20988310197 0x19437e89270ec6 0x235478183bb05d6) (w 0x12141f685b70b96 0x169c021886b153e 0x10e44e83db11e6 0x7c61e823d0ca1)) (q (w 0x2b6c209870f0f5a 0x1c6c3b187b30af2 0xa3424d86e90922 0xb2c0328a710dfa) (w 0x2354781891912ae 0x17ac2f4886b05fe 0x60c02185d30bda 0x16f445f8911113a))) (q (q (w 0x52a021c3db11e6 0x12ec21842ff8d76 0xf2c2f589f10703 0x17c47288d50fea) (w 0x47475c804f00ca 0x1d3437d85a7159e 0x11a648c828d0732 0xafc17b80491631)) (q (w 0x1ba60348a328af3 0x1c3e34b89d116d9 0x253a3d6c329031e 0x61c1cc419d833a) (w 0x96c1b348318516 0x253e620820286cf 0x12644e8c5370b19 0x2a7e03283349467))))))) (q (q (q (q (q (q (w 0x3bba4dbc3f7136d 0xf2c6774c33831e 0x2ec24180b09883 0x27ec51244838356) (w 0x32ce14d8afc995b 0xb3a620cc411391 0x37063a58ceb932e 0x2a9a68bc28d1a2d)) (q (w 0x27c270cc573091e 0x1940b64e678a9e 0x152c24180069d1b 0x152c0034e9f8aba) (w 0xfdc2824ed58aba 0x3bf62a78efc9ddf 0x55a203c40702d9 0xb52785c0c10192))) (q (q (w 0x148409d42d581be 0x317e26a8c5e9edb 0x1b6c3978e930525 0xe4c12d87290e42) (w 0x179c71d4e938732 0x162423b84a89efb 0x14342ce44a98b1a 0x5641a981609eff)) (q (w 0x113622683c286a7 0x3e063e386e71c19 0x23ea7c1c0d70db5 0x152c27a4f8587e2) (w 0x3dfe2a98f7e9f0f 0xeba409c8130f39 0x2fac029806508b2 0x1cb408f814909ca)))) (q (q (q (w 0x38437f86e50f02 0xbc06283b4875f 0x61e0c38d02818b 0x2fea22cc6bf1795) (w 0x123c3b48703181e 0x330c2c683630932 0x24bc3a8879d1786 0x14cc37c86ff0e02)) (q (w 0x2fae6d683969797 0x2f2e0cd8bcb1731 0xaec2c68a431409 0x11142b44d038a66) (w 0xfac0034f89887a 0x141471f8c039806 0x29227c5c9750796 0x3b1c3df87c91416))) (q (q (w 0x2afc2d38f1b1bfe 0x36a2505c5d31e2e 0xf446834a498182 0x11042ab8ce09a0f) (w 0x3c6e13980a499c3 0x8b2579caf30d61 0x5c42d14f8d84e2 0x3e3e087881e82e3)) (q (w 0x3e4608681071761 0x1a927c9c00301f9 0x12f472e4bdd97ba 0x4243e44f958962) (w 0x1eb27ccc1111f2f 0x31743e447ad8a7e 0x199c1288f8c9f37 0x16127c6c3070cd2))))) (q (q (q (q (w 0x34c42d149fb93f6 0x28d651a8a249f3b 0x387a7cfc72b18a9 0xa1432b4e1f851e) (w 0x32cc57242858bca 0x12e464747c18f82 0x30ec3b64ae58bea 0x3e8633c887c9967)) (q (w 0x2d3e14e8b4f1e21 0x2ad2788ca7b1cb9 0x134406084f50a3e 0x18647144ab58b4e) (w 0x39747d2ccd91f47 0x1bdc3e48ab5136e 0x169c42988831bfe 0x21d47a785e70bc2))) (q (q (w 0x322c2c64fa78ba6 0x3e9c5da8fa09f53 0x37fc37b8f969f4f 0x174c7cbc5a71bff) (w 0x3d3c43a85e710a6 0x3aba7d3cfa70a12 0x150c68484f51996 0x3abe2688eef1e22)) (q (w 0x21d40c88d6910a5 0x2ed43ff8d2f1e23 0x13dc2a580d3005e 0x4443e483d71996) (w 0x3abc43d84d1156a 0x2ad60c88d688f93 0x16cc2f685eb1e21 0x34c2ae846d0ffe)))) (q (q (q (w 0x397466c8cff09e6 0x21ec2d384d10f92 0x1f262688eef1d5e 0x101c697c1851f1d) (w 0x1d945268065118a 0x21d46bb88530f8a 0x21ec4418fa70a12 0x3e5a203c7c90a0e)) (q (w 0x37fa203c4070bda 0x1f262d384070bd2 0x1d940ff8a550825 0x19fc3e387c50e3e) (w 0x77443a83db00ca 0x16f471a8bd717aa 0x214c2f486490b4e 0x101e7d384070f92))) (q (q (w 0x1f2657a8d3b07fd 0x1b5252ac4891e35 0x3abe02e8dff80aa 0x2afe7a784c3157d) (w 0x3c4643a85e11105 0x21ba78dcf350b19 0x12044f486bd0336 0x21ec293848d1e36)) (q (w 0x6642938f1a9e6b 0x12bc43d8a0b0fbe 0x385c24684ab095a 0x3e5e24089909417) (w 0x3cd42e98b551e9d 0x12047cb847f1416 0x28dc0c88a5c9417 0x153443b887b0ffe)))))) (q (q (q (q (q (w 0x282c72e89551dc6 0x25562308527091a 0xeec34885a71405 0x16343c98a05125e) (w 0x21e4087881f030a 0x123433c867b10fa 0x21ec44385d30a4e 0xff2501c95510ee)) (q (w 0x3972502cbd5009a 0x220a505c4ab011e 0x179c2f088530f6a 0x2afc70b8a0b10ea) (w 0x385a501c4611406 0x21e2501ca031f4e 0x207c52ec67b021e 0x282c43d8f1b030a))) (q (q (w 0x149c246867b10f2 0x158a55fca0308c2 0x19ec2228879080e 0x2afc4aa84610996) (w 0x385c49b8eee957f 0x2afc2c785930902 0x3b8e0bc8da496ab 0x151c43b87ff146e)) (q (w 0x2afc5aa8e5d0a86 0x280c2308a5d103e 0x3e5428f8cde94bb 0x3c6a2c9ca5d0b26) (w 0x337a55fc86f0336 0x123455f8b558d82 0x21ec52e8a030a4e 0x11842c985630a3e)))) (q (q (q (w 0x6443ff456392aa 0x66478d47ff8a96 0x149c24684b50fbe 0x29742c9887b1406) (w 0x39743ff8f1a92ab 0x149c246856312aa 0x164c43d8a0308c2 0x164e76286b68ac7)) (q (w 0x2c23ffc9370a09 0x158c7d04937953a 0x120423f87fe8ac7 0x280e30d8e2892ab) (w 0x25b6773896d1ef1 0x385a2b1c5631109 0x2d3a52ec877080e 0x2740104abf8d8e))) (q (q (w 0x19da010c29b034a 0x397426b8b4f85e2 0x17ac2e6863f1412 0x385c1f8878b0b4e) (w 0x22147d08681110a 0xf2404484729d8b 0x378e1598de29e6b 0x26da7a7c6391771)) (q (w 0xec1f449b78bd2 0x36fa1f4c40f082e 0x3d1a7d3c4d501e2 0x89a7a3c06b07de) (w 0x15c43814fab8aa6 0x3ebe20388849f5b 0x14927c9c0091f25 0xf0a32fc4f30cbe))))) (q (q (q (q (w 0x37fc3b64fb18eb2 0x344e0cc8d129bff 0xa6c54e8afd149d 0x3ece3438c60949f) (w 0x38c27dac3d717b5 0x2f94719839906be 0x1ae44a04e318336 0x3ede2478c7e9283)) (q (w 0x1db24c3c9871c05 0xf342004fb99d5e 0x169c2f68ec69f77 0xb423583d89f7b) (w 0x1adc33782f4805b 0x1ba625d86e89f7f 0x382a7e0c5e70cfd 0xa3469f82010c56))) (q (q (w 0x3f0e2d4811a9c17 0xff27e2c0df1015 0x5b47e04c45988a 0xd7436c4fc78306) (w 0xfd45564fc986be 0x33450a86769f97 0x89411485a7057e 0x223c1948808819b)) (q (w 0x21ac3d689189f9b 0x1eb64728817113a 0x7542da825105cd 0x3f3c6f6822c9f9f) (w 0xafc2d380cd0182 0x8b426e8b44819b 0x36cc30d844505ce 0x76478685b507fa)))) (q (q (q (w 0xce41164b458006 0xf547e782e70c52 0x2d142db85b51b66 0x7c41da81d91e1a) (w 0x169c2e585c9160e 0x3a8a583c0cd057e 0x19041be80d113e6 0x169c6cd8b790d02)) (q (w 0xf62068cb07057e 0x16d40ec8be11f96 0x1374220862913e2 0xafc2d38a150cee) (w 0x2c1c31980d1019a 0x36cc7e583b281a3 0x7547e785b70062 0x137606682bf0b4e))) (q (q (w 0x3c341fe40d181a2 0x190c2e6804b076a 0x3342d380d103de 0x25341d940d1960e) (w 0xed40ec8b078b6e 0x169c2e585c903e2 0x1ea25a2c0d1019a 0x3a8e0ec8d9b8f42)) (q (w 0x7c44d94fcf960e 0x34406685a71f9e 0x397a068cb450c66 0x3f3c0ec89b3876a) (w 0x2c1e2d380cd160e 0x1942f38ce31f81 0x2ab61fd8aac968b 0x1c19c86350c51)))))))) (q (q (q (q (q (q (q (w 0x2f841ea82e70b6a 0x18d62d383b30062 0x7641d686330f51 0x8b44ec86350b6e) (w 0x17342e481ef09ba 0x2ab458380cd057e 0x18a22e4c5a701a2 0x19dc0f78ec90d3a)) (q (w 0x1c4ec84d7045a 0x16d46d983d505ce 0x13741da81d90b6e 0x2ab458380cd057e) (w 0x17241fb83f10b4e 0x189c1be40cd81a2 0x137626c8b7881a3 0x20ca2e4c1090769))) (q (q (w 0x1c0431ac10f1ada 0x234c0328fc10f8e 0x17a443489190bd6 0x226a34ec0cd0bda) (w 0x17a415f869d1eea 0x286234ec0cd0b8a 0xf547a949d989ae 0xeb250cc1d9000e)) (q (w 0x169c4ec8a1909ba 0x1a741fb83fb057e 0x206c5f48f7889bb 0x2c1e19f8b80955b) (w 0x21640de8aad111a 0x1f1c3a987010e3e 0x2fa615f885b0cfe 0x129453c8cf30829)))) (q (q (q (w 0x2ab444e4be997d2 0x1c7c10181bd160e 0x10543b387530e02 0x2354760828f094a) (w 0x2ab615f8be910d6 0xafc0848cb71de1 0x2fa607a8034960f 0x2fa4671c1090759)) (q (w 0x80c0de85b90376 0x2d143e383bb0e3e 0x1f8457d828d0cfe 0x2ab43f387f50fba) (w 0x17ac2e985a700f6 0xbdc1fd83db0bda 0x2ab606685e9160e 0x24f405680af04e9))) (q (q (w 0x2994236837d021e 0x2fa417385b90692 0xed40ec83d501ea 0x169c55680870212) (w 0x3342e285c1057e 0x2472056c44107f6 0x5dc6d240af8f5a 0x3cdc7e147ad81a6)) (q (w 0x19fc3e387010f5a 0xb9c0698023015e 0x18340dd862708c6 0x7641ea85b91276) (w 0x42428183b50cee 0xafc2d382f505ee 0x17a42f685eb0ba6 0x2b41fd80cd0b8a))))) (q (q (q (q (w 0x2b6068869d09ba 0x338c0ec83d50b71 0x1a741fd85a7015a 0x34669c85b8815b) (w 0x205c75c828d1c89 0x137643588d5113a 0x1a7642d8b6d1119 0x1a723d6ca9b16d9)) (q (w 0x1b7a34ec11d14f2 0x3254dc00709ae 0x1b7e15f84d90dbe 0x2b436f8a9b0769) (w 0xfdc1fd82bf0b4e 0x12c1b88112815b 0x1b7e15f82f705ea 0x320254dc0ad1695))) (q (q (w 0xc43234aad857e 0xed40ec80f5117a 0x19dc55680c10dbe 0x12c1fe8445190e) (w 0x17ac15f85a705ea 0x191e05680cd0b8a 0x202c032818f04b9 0x19ec42f88911192)) (q (w 0x23cc01980ae955b 0xc42dc860d155a 0x2be0ec80d301ea 0x137433d8c6f1559) (w 0x9c0d380b2955b 0x16e403e86cd005a 0x299469c82750d6a 0xb9c18a8aad069a)))) (q (q (q (w 0xed408981d9015e 0xff423f8487087a 0xd340684b078096 0x1c7c71d40d185b6) (w 0x19fc42f88c90f8e 0x255c41a4b4b8cf6 0x255e2f6886b113a 0x217c448828d1695)) (q (w 0x17ac2e989570cf6 0x34449d4be98bda 0xf645f481bd05ce 0x2c1c00281050182) (w 0x10f42228c870cee 0x169c176804b07fa 0x17b42f585d3057e 0x3342f485c50b82))) (q (q (w 0x2a6c32382f7015a 0xb9c05780fe8c8f 0x2322057caad062a 0x3fe42f88f3168a) (w 0x2462021c0431069 0x191c4788a9b8cf6 0x2b606685e9015a 0x76402581050769)) (q (w 0x3342f48a9a8c8f 0x262473482f4955b 0x1b7e15f82f70dbe 0x3342f48aad11e1) (w 0x2c1e111837c955b 0x2b436f867b0085 0xafc06685c505ea 0x5d40d3851297d3)))))) (q (q (q (q (q (w 0x34438b813909f6 0x4141da83d711c2 0x121c13a807d17d2 0x12c1fe843d088a) (w 0x2c1c17a82dd05b6 0x17ac15f85a70452 0x2b436f85c10bda 0x4e606685e90b8a)) (q (w 0x23841da810517d1 0xb6c02583fd087a 0x17ac15f82f505ba 0x4e44f985c5015a) (w 0x34f42094487819a 0x21ac46a80650722 0x63c75a45c18c0a 0xa34435886d0ffa))) (q (q (w 0x9442dc83bb0b82 0xd6c183822d03aa 0x4e453289f3090e 0x17ac2e985a7062a) (w 0x2ab406683db0bda 0xc1e33d886a8273 0x255a243c0911e6d 0x2b436f81bd0c8e)) (q (w 0x3ada2e0c0cd0b8a 0x291c173804301f6 0xafc09c867b0b82 0x3342e280ad0dbe) (w 0x1d5461e86508087 0x11342dc87570c1a 0x2f7c0de801f0922 0x1d943d98add1c76)))) (q (q (q (w 0x1f1c3e287c30e3e 0x3fc14683bb0cfe 0x10c42f88f31192 0x17ac2e985a70b7a) (w 0x2b426f83db0bda 0x2272021caad019a 0x1b7c02180ff8736 0x10e05680cd0b8a)) (q (w 0x3d6c28f846d000d 0x2f3433b85c91f6a 0x10c1fd83f709a2 0x10e15f85a7015a) (w 0x34e2056c3ad0f51 0x3d6c173869b08da 0x4e607d8fb503b2 0x4e4056c1090159))) (q (q (w 0x169c26886770222 0x4e606685e9057e 0x21a444d8deb0fe5 0xeb63a987010d3a) (w 0x20d45b68a911e05 0x19fc4358919113a 0xeb60b783ad0f8e 0x29bc198878f14c5)) (q (w 0x10c15f82f7176e 0xc2c3c7822c889b 0xafc4c48a6f0b83 0x169c55b80f30086) (w 0x10c17787d88b8b 0x17142d38ab70616 0x6dc2ca898e8b93 0x2d405883d10902))))) (q (q (q (q (w 0xd24122824f1276 0x32455b84d50b92 0x174452a800500f2 0x10c2d385c505de) (w 0x3cc22683ad0012 0x17ac2f485ed020a 0x121a2e2c0cd0ba6 0x16442a785530b1e)) (q (w 0x75458684f90a26 0xeb42e282e70b5e 0x4e42f485d3057e 0x17b403c810509aa) (w 0x1406685eb0012 0x4721d6c0f3089a 0x1c0479b816f0b52 0x154c2c787c70122))) (q (q (w 0x144c33f85910a9e 0x754586895709f2 0xc5417381bd0b5e 0x17a42e982bf075a) (w 0x1e408284d50272 0x3342f580090bda 0x246079844d000a 0xe6a1d6c6890fb1)) (q (w 0x1a1c77644878272 0x3d6c1d981f10ba2 0xb9c1a482511276 0x10c15f85a703aa) (w 0x10c1d642518122 0xeb62d382bf0cee 0xdd41858ea305cd 0x9441d685c303e2)))) (q (q (q (w 0x24402180cd0bd2 0x9462d382bf0cee 0x626021818906e9 0x94453785c105c5) (w 0x10c15f85a70cee 0xdd633d882884a3 0xeb64348ef311a5 0xa341d9c67b10bd)) (q (w 0x1d4c0c18399075a 0xc5433f87c70e02 0x23222c8c1bd05ce 0xecc1468f7d0cf6) (w 0x1f1c380871f075a 0x174c15f85910cfe 0x3342f485ed0bd6 0x4e41ba839b0272))) (q (q (w 0xc5419b846886eb 0x60c0de82e71c4e 0x21ac44e8957106a 0x17a415f85a706ea) (w 0x62402180cd0bda 0x1d3437d8b9886eb 0x205c0c78ad3075b 0xafc58282e7066e)) (q (w 0x21ac14685eb11aa 0x3342f489190bda 0x24743428e2688d3 0x169c479889d08d2) (w 0x62404881390086 0x121e226848688d3 0xdd22c8c1d51b15 0x169c1e885910216))))))) (q (q (q (q (q (q (w 0x63c4054375889a 0x1f1c380867b023a 0xd4027867f090e 0xb9c2388469066e) (w 0xedc0ec8f5b1572 0x1134128818906ea 0x4e406685d3057e 0x169c1e885910122)) (q (w 0x42c16e83128273 0xafc344837d05ea 0x10fc0f887d903e2 0x10c09c80fb01f2) (w 0xf442c884410122 0x7545c041398b4e 0x1fe2128c36d14c6 0x2cb400542dd8306))) (q (q (w 0x10c0f885d10c7e 0xc4e2d382bf0272 0xb9c31283390311 0x3ec0ec8f5b11c2) (w 0x169c09c83131b36 0x24406685e9057e 0x3cb413782508123 0x7c42e882bf05ee)) (q (w 0x1e3a09cc0430b4e 0x22f41988a63067a 0x113409c80c11b36 0x3342f482bf05ee) (w 0x18d447841398086 0x3f043e387010cf6 0x21a403281391136 0x17ac2f488d30bda)))) (q (q (q (w 0x3bcc4144189819a 0x19ec084810504a3 0x6246bb87c70e02 0x366c0888b4a8627) (w 0xafc1728ab9037a 0x42c08882508663 0x2bc1a48f3684a3 0x2a940b740af8fd6)) (q (w 0x5dc057810f14aa 0xc54016802716da 0x366c0ec82e70b72 0x1944246860d04a2) (w 0xbbc2e8862b1a7e 0x17ac15f85a70662 0x19ec09c80910086 0x18c3808753051a))) (q (q (w 0x1d942e987c70e3e 0x35dc3e187b30f8a 0x3342f681890bd2 0xc545b640af8626) (w 0x20940ec818305ce 0x1d4c088810f1b36 0x17a415f867f0f8e 0x174c33d85eb1192)) (q (w 0x2bc4648109019a 0x33433d81890bd6 0xe6476e8392815f 0x4741b283151d5e) (w 0x20740ec818305ce 0x424088810f1b36 0x35dc3e387530e02 0x2bc42b885b10be))))) (q (q (q (q (w 0x17ac15f867b121a 0x3342f681890bd2 0x9ac1398c36815f 0xb9c0858a651b36) (w 0x6f424688270ba2 0x5dc0c187e903ba 0x2b7471d8e0b1012 0x1ecc569811d00c6)) (q (w 0x1d4c380871f0eca 0x35dc3e387c50f86 0x174c15f85a700ca 0x17ac46380430bd2) (w 0x17b4048885d051a 0x239c0488d5f019a 0x2be0c48091015e 0x60c0b7c10f1039))) (q (q (w 0x94633d8da510be 0x194412810f1191 0x1c046d2811b0306 0x19ec189c67f0f8e) (w 0x2bc069825101a6 0x3342f685eb0ba6 0x34401380b0815f 0x33842e8826b04e6)) (q (w 0x224c1778a670106 0x61455c82e71002 0x34c07087e102ee 0x1c0408d86c9023a) (w 0x35dc03281d90f8e 0x424088810f1b36 0x17a415f85a71736 0x22342f688550086)))) (q (q (q (w 0x223c33d88910bd6 0x34609c80cd0122 0x366a128cae31001 0x342139c0ef01ea) (w 0x2992057c189015e 0xc542e884dd0c82 0x169c50082e705de 0x17a448c8043057e)) (q (w 0x17b409c809111ca 0x34606685eb015e 0x7644a78eb718e9 0xa342e980d1037a) (w 0x4e444e85e91232 0x23542f6886b00ca 0x34606685eb015e 0x2cc306802d0b71))) (q (q (w 0x6b401f80450ca2 0x174447f82730c56 0x123425081bd102e 0x38ec56987f503ba) (w 0x1d440318adb1c16 0x1bfc38d87630f66 0xa342d3811b0dfa 0x235443580651232)) (q (w 0x227448e80d101a6 0x17a42f585d3015e 0x24402180cd0bda 0x37d42e8402d8272) (w 0x47437e863f0e36 0x366c41a8a190306 0x27640848111021e 0xcc14688f300ca)))))) (q (q (q (q (q (w 0x21ac46a8919113a 0x174c15f85a711ca 0x3342f685e90bd6 0xb409c80910086) (w 0x7bc1778eb0808b 0x18944bd822c815f 0xc417681370b72 0x27cc17382e104e6)) (q (w 0x286405785d10c86 0x4440878d9b03b2 0x17a415f85a713b2 0xc60168043019a) (w 0xc4c08d80331935 0x10e33f87c70e02 0xa347be834d1709 0x38447888c91016))) (q (q (w 0x56a057c0d30066 0x236c085834d0ab2 0x66c3f488271012 0x18c6b68177031e) (w 0x231c4718b9900ca 0xafc02180d3015e 0x1d943e3871f0e02 0x19fc3e187b30f8a)) (q (w 0x2174019885e8087 0xc4021c39b0086 0x17b42f485eb0ba6 0xb409c8091019a) (w 0x4240214031808a 0x17a42f585d30062 0x4e404880cd0bda 0x2d62016c045005a)))) (q (q (q (w 0x14cc3e640319686 0x11666c85b28087 0x4cc43580cb11a9 0x2be70b88848123) (w 0x32e472803311e5 0x33c2066c04b1b35 0x3e4a068c1f107f2 0x134c27b84f30a96)) (q (w 0x150c2a78e74826f 0x56e183885e8273 0x1c0a0c4c3cb1405 0xe4c34c825b08a2) (w 0x7be6618bc30732 0x395a170c0df1b75 0xc4e30b8e29151e 0x76417182c30f41))) (q (q (w 0x1ed442a42e385d2 0x20ba198c8931136 0x6b44f043398992 0x337c1338a1486eb) (w 0x14ac6ca426788b2 0xfe66c485890b16 0x3e3a226c6bb1da1 0x11a603280af1f8e)) (q (w 0x121e2a1854f0fad 0x2ea26ec12b02e9 0x45c78c45a9949e 0x16be2a88dee822f) (w 0x3c222e0c5ed0ded 0x90466045c38d86 0x7b602581ec8483 0x2be22e2c559193d))))) (q (q (q (q (w 0x142c78a45c98d0e 0x18d62858f848c0b 0x36e2321c6c71e1d 0x180463146478d8e) (w 0x1a160028ce08cef 0x282a34ccebf1f19 0x1b1c6b7469d896e 0xf761ee8e188dbf)) (q (w 0x33da37bc1ab149d 0x35c6044717830a 0xa1c10f827e8eab 0x9fe0328fc6843f) (w 0x18a0f7cbc103dd 0x9a4052406383ea 0x242a052c0bb0166 0x1162134c8d70bb6))) (q (q (w 0x175448542878986 0x1ea607388868f1f 0x1fce44d85e310a9 0x138619184e10f99) (w 0x6ee0dd8df706a5 0x32fa3c7c78f1235 0x9403a482f8c36 0x2bf4098836891c3)) (q (w 0xf1c7d141318d16 0x1c1da8bd486d3 0x337a345c00d0016 0x370a49dc6bf0d0e) (w 0xc9c63e495786fa 0x263e5a4845892f7 0x19ac50a82650b95 0x12c425e868a84cb)))) (q (q (q (w 0x174c319893b1456 0xbac359468b8d7e 0x9c3438211042e 0x12c425e83d9000e) (w 0x186c73781cb0cd2 0x174c3458967054a 0x176c40742eb8d7e 0x178448d43d9900e)) (q (w 0x1b0c682468b91ae 0x280e0038d9a93c3 0x1cca505c02d10a5 0x18d44db808f078e) (w 0x247231ac6490b7a 0x146434a4a4f8cf6 0x2a3e24c8b7694cf 0x89411484031c05))) (q (q (w 0x15641a68160955b 0x2b8e17b8f1e869b 0x2c162f583cf0b6d 0x25a62d385eb12d1) (w 0x167a374c0870dd1 0x153c7914b078d76 0x1b1465e4b0d8a86 0x2d0e0788d26965b)) (q (w 0x2d2e25984bf1cc9 0x34c073834d10f9 0x2dde6a9889496b3 0x2d2c5c0c6bb0b41) (w 0x38525a5c1ad0ab2 0x17165a584450b8a 0x2d2e475867b1211 0x166a5c2c6811ba1))))))))) (q (q (q (q (q (q (q (q (w 0x52c5c28e6512aa 0x2e1635d8b4b0ab2 0x2d6448383151ded 0x118c23284bd0d56) (w 0x23342e287ef0ab2 0x165c28388dd0a16 0x39925accb4b170a 0x3d925efcb591f2e)) (q (w 0x2d645ef84450d06 0x2d2c28586bb0b42 0x2ddc2ac85c5170a 0x2e9430b8e1a96b3) (w 0x2dde2e98d7b12ce 0x39c34089b110f9 0x5dc2cc8b7704ba 0x237435d88cd00c2))) (q (q (w 0x2e145a5850b0a0e 0x2d642e287ef1212 0xf5c6b285b68b8b 0x283c67a487d83a2) (w 0x66c62988b89363 0x2d664aa85a29697 0x2dde2cf84610b45 0x300a5c2c55319a9)) (q (w 0x151c2924ba59a46 0x150c5584525825a 0xf1c1c04bdf89a6 0x1a1c09685928703) (w 0x2bcc6c782b8825b 0xdcc1d483a5048a 0xe9634386b28573 0x3692237c46f016d)))) (q (q (q (w 0x3a842d94593830a 0x38045514af3878e 0x600086d50dba 0x242a551c3db19e1) (w 0x15dc3b44be98cf2 0x30de2bb876c9813 0x23aa1a2c3451961 0x30f62ee8879005a)) (q (w 0x19fa4e8caaf13a1 0x28ac1334c639e2e 0x18cc49d86b51f2a 0x66c5cf42678d7e) (w 0x2fae61d8bea98df 0x30ea640cc3b1b59 0xf4c27d4c878302 0xa7e155829e9937))) (q (q (w 0x1b2264fc5770e05 0x27746774cb18e02 0x1e1468049dd8ce2 0x100c51747858aea) (w 0x27fe30d89fe997b 0x1e9c21d86131c71 0x1a740848f9a997f 0x9c6fc469d8a16)) (q (w 0xa8c12382b500ee 0x2a640e5820f1aae 0x7ac6b985ed0096 0x22144208e169533) (w 0x35840c189949083 0xe5c7578dac932b 0x3e3c0c1811d06ca 0x84413b86510c22))))) (q (q (q (q (w 0x21fc7cc81d100da 0x101c43b85ed10e2 0x1f7c3e387010ea6 0x35dc3e187b31a6e) (w 0x2a6417d886f110a 0x7ac71a8dcd0c56 0x84642088750b7a 0x1a046a285031425)) (q (w 0x17b410888871d8e 0x3c42108c5a71ae6 0x385a203c8851c22 0x21040f584070422) (w 0x1b0c2e44211910a 0x210629d8ccc880f 0x284e1168a151425 0x43c78d8185103d))) (q (q (w 0x1f7c0378431091a 0x1a7443d83cf1dce 0x21d41f880030bd6 0x14cc631856d110a) (w 0x3c5c2f5869d10f6 0xfc44438c1f1106 0x84444288751d8a 0x1c8a2b6c8770006)) (q (w 0x193e71c864f0922 0x1f7c0698839146d 0x18fc031811b1cba 0x1ad4344810f190a) (w 0x179c3618b1b0b92 0x1f1c38f870100ca 0x1f0c3d987c50eca 0x220c234886f1f82)))) (q (q (q (w 0x2bc7d788770ada 0x1a76442821110a6 0x21ec2998d2f1449 0x3f043e2896b0d3a) (w 0x11a44378b8d110e 0x3ebc43b88850ada 0x8444298883015e 0x43c5e5881e88d3)) (q (w 0x1ad443786bf10f6 0x214c438887f178e 0x2bc7d788770ada 0x171c44386330422) (w 0x2be0578f9908d2 0x2212133c5e904cd 0x327c6f0446994ba 0x62c1b18be51a06))) (q (q (w 0x1aac2b186648adb 0x15b444386b90c3e 0x9e418a88830c66 0xe5c1c98277051a) (w 0x1f143a9892f12d6 0x21c443f87c70f7a 0x21e22b1c18b045e 0x19ec43a8f17183e)) (q (w 0x214c2b18fc10cfe 0x21bc1c2881f08d2 0x2bc1ad837d06e6 0x3c5a234c8850422) (w 0x3f0433f8875183e 0x221433d887910a6 0x99c43d45638422 0x60c40f426788d2)))))) (q (q (q (q (q (w 0x2bc1b9886f070a 0xa34133888288d3 0x158c3e38753072e 0xd6c1b9886f10a6) (w 0x2be2348211015e 0x472108c2790e49 0xd94133c76d1d5e 0x11a61b18a8f1f6e)) (q (w 0x2be44280af1f41 0x16322b1c3db0f09 0x14ec194856d83de 0x25c05f81688d3b) (w 0x2fe15d8774812f 0xae20b4c18508d1 0xeae36183ab0f82 0x1a72142c6110509))) (q (q (w 0x68c7bf4469832a 0x1e162228fb28d3b 0x31723e0c50b1749 0x3afc33247df8bd6) (w 0x305431c84b10d6a 0x185c58f85450aaa 0x2ba40fc6811b8e 0x171c475483994c6)) (q (w 0x130c2f7898e90a7 0x21c62618d6a90df 0x290a1a0c341015d 0x128478d487588aa) (w 0x21e62838f7690ef 0x21ee0c28575153d 0x26b243fc53511cd 0xc5403f48838d8a)))) (q (q (q (w 0x1bcc0698f790156 0x1843e3825d0ea6 0x1fe1488d77032e 0xa4657e86f71ced) (w 0x1372164c2c9162d 0x1bce54e82a706d6 0x10ca37bc953117d 0xb405748859f76)) (q (w 0x254e29989a0910f 0x366a4c7ca4f11e9 0x250a4d0c0f701e2 0x39c6ee494381ee) (w 0x290e78e8db4935b 0x2a32272cdcf09c9 0x361416a4a5d81ce 0x335437a8ed494c7))) (q (q (w 0x134408681071b36 0x4bc4c54a8f8a12 0xc741684a998d0e 0x6bc2a9859e962f) (w 0x2e9633d88f0963f 0x25fa631c45718f1 0xfbc216497f8a9e 0x321633c890687df)) (q (w 0x327e48c80af005a 0x36d2660c9631b69 0x1ef44b18ccd81ce 0x366c6c08cd499c3) (w 0x134408481110dea 0x39c76c4ce38a12 0x26f440a8ce311c6 0x234c48d867b11e2))))) (q (q (q (q (w 0x2e3447e81851232 0x43c5d24c9f993e 0x327e64f88331232 0x338e03780830521) (w 0x1f7a678c2f7015d 0x142c25b8c8507e2 0x33ce6018f668fbf 0x1f7c679808f1909)) (q (w 0x44405647df9232 0x2a6c47887df015b 0x15aa3efc8d3193e 0x1a302c605122e) (w 0x2c2c58485a50aae 0xb8254dc6cb035e 0xfac30242e180be 0x2b92302c43d088a))) (q (q (w 0x172473980070552 0x354c2858a9b0c0a 0x264a302c4c30d96 0x21bc1364a9b8cf6) (w 0x9421e84c30862 0x17d42bd83c90006 0x339c003457b8c0a 0x181636583730b92)) (q (w 0x181247dc3ed11f5 0x202a2bdc7df0af6 0x339c1e046058cf6 0x1f7c36583730b92) (w 0x10041da842c8783 0x130c28581110212 0x15ec3ef83c10bea 0x444084843e8783)))) (q (q (q (w 0x25fe286897e993f 0x21bc679c67b11d5 0x33d65de80ae90df 0xf0464f867910dd) (w 0x1e221e0c7df0af6 0x342458681091996 0x23322bdc4d10a0e 0x15ec77787898cf2)) (q (w 0x23322bdc4d10a0e 0xf043ef86791d4a 0x21be61880ae8783 0x2c36299853b1011) (w 0xe8c7538b491975 0x32ee33d88e8993f 0x2ef60578bbd0fbd 0x289267bc0230885))) (q (q (w 0xc5c4954d0194b6 0x276e19189da9a0b 0x238a508c4e11421 0x132a691c91b1c5e) (w 0x2a4c71944cb8902 0x13fe51684fe9527 0x28b66ef897d0f41 0x1e82265c4650995)) (q (w 0x16923d0ccd51686 0x15643554d27897e 0x34de193872a9a5f 0xeaa6a2c1830f59) (w 0xcc4054d57835e 0xdcc1a24d5f9012 0x35ae7b68156868b 0x35be2ab8547000d))))))) (q (q (q (q (q (q (w 0x257e46b895f1191 0x2d9640480f516c9 0x35ce16180f305cd 0x326e0038ed51935) (w 0x1bfc49787510465 0x27ea119c3270df2 0x313421a4d7b8a56 0x26e221ac4330b9e)) (q (w 0x284629983231422 0x210a626c63f0d69 0x1c005800d001e 0x3e1a007c5550aa2) (w 0xfb45a3484389a6 0x2d065908b40968f 0x36062c585190a81 0x31726c2c55f1015))) (q (q (w 0xca456a4a1b9436 0x12ac6bc8f4a98bb 0x2c842194d79896e 0x3a044364b2187ea) (w 0xfc02484349b13 0x36266c48854886b 0x362e44883291015 0x151c501c00b1405)) (q (w 0x280a6c7c5571db6 0x6b46934a03801a 0x27a631f89e89a4f 0x280a6cac00b1e95) (w 0x274a6d9c54d0ac2 0x156c5014db9862e 0x280a2adc9490a92 0x322c5cf4949896e)))) (q (q (q (w 0x47406b8eae9917 0x3a5c48f8ee69b77 0x371e32682009b87 0x374606f8ef90b61) (w 0x5c26eec1791339 0x2c020b8ce1512aa 0x3184357843d0902 0x113c6cc4b018f0a)) (q (w 0x35e2227c6510cae 0x2f7c558843709aa 0x155c6934d998796 0x37be1238df89a4f) (w 0x13d26fac50b0b3d 0x197e34185490cbe 0x2572341c29f18f5 0x2ba4aec7dd14f2))) (q (q (w 0x9ac63d4df7867e 0x382e1eb8ad084d7 0x3ed270bca3f0cc9 0x2aa436e4e1981ee) (w 0x259a554c5770876 0x386e2e980911ec2 0x17402a87011551 0x207433f816d0f8e)) (q (w 0x2bc183885f021e 0x14dc3fe885d1862 0x2e34436853b0a66 0x219442b85830a32) (w 0x160e4358e1b10b6 0x2bf431d89f90cc9 0x14ec3fe8de3062a 0x21b24fcc2b30d82))))) (q (q (q (q (w 0x21a424689f9171a 0x1f740c28c910b16 0x24bc2c183731b0e 0x19fc3e2896b0f7a) (w 0x160e435885b1c36 0x27e6183810f10bd 0x1dda2c1c583103a 0x44466a8aa98212)) (q (w 0xc1c42f8c318a12 0x14ec29987fd10ba 0x149c2c18b8d10da 0x361e0888aa88b07) (w 0x389e0c280e71515 0xcfc65382f705c5 0x5ba171c0af177a 0x361c00182e31c4e))) (q (q (w 0x10142c18c3110ba 0x2bc2bc82e2867f 0x1bd473a42e39c4e 0x1344284855d0a96) (w 0x2074171885d194f 0x160c202833f021e 0x1f741a18de285c7 0x21a425186c11ce6)) (q (w 0xdcc0c28a251e36 0x21ac33f87c512d6 0xb8c42d8e1b0b06 0x369a171c16f10d6) (w 0x322a016c0af005a 0x1df43718da50c96 0x4246528776867f 0x2bc17b8579057e)))) (q (q (q (w 0x2ef2325c7fd137a 0xcfc6d28c8b0816 0x192c42e877d134a 0x2e34436886b137a) (w 0x160c17187fd0322 0xcfe45e80ae85c7 0x13da171c2e30765 0xb8c435440b8cda)) (q (w 0x217426a84f885c7 0x97406980e7127a 0x216c70d818114f2 0x12dc22f84650fba) (w 0x34c46c78e75097e 0xdcc36185c910d6 0x6bc1d582f7015e 0x119640e82e310c2))) (q (q (w 0x13de02e80e30235 0x18341d385fd1e65 0x217c3718afd1ece 0x39c2e18c4d090a) (w 0x21742938d8f0cf6 0x1ad471585a10cd6 0x2bc4fc84650d66 0xeac1b9886d05ee)) (q (w 0x1924361886b1aa6 0xbde1718861035e 0xc542c88b4d074d 0x1df423380af1472) (w 0x1a1c42e856b158a 0x21b428385270cd6 0x168c2d086b50d66 0xb8c43086c31ac2)))))) (q (q (q (q (q (w 0x21ac1d982f70ffa 0x172473a43ab86e6 0x1b0c2c7846112aa 0x218433d885f0756) (w 0x21aa232c86b05c6 0x119e17b87fd1dc6 0x1f7453c818d02d9 0xe9473a84bf1aee)) (q (w 0x119c40e83791a62 0x37d442d81330efa 0x21ac33d885f08ca 0x192417188610d86) (w 0x11961d582f70ffa 0x21ac2b5c5070765 0x119442e82e310c2 0x34c409c859e8b07))) (q (q (w 0xb8c43086c306e6 0x119442e85830756 0x11965ef8e748757 0x160e04884b70956) (w 0x218436183731a61 0x328412e458f85c6 0x216c2678a7908be 0x164425b84648b23)) (q (w 0x192443585830b1e 0x16642ca81b102ee 0x119617188610756 0x45c25b808f1ce9) (w 0x217c4aa84670122 0x119442e867b0efa 0x1924361886b0b32 0xeac1c48f0505ee)))) (q (q (q (w 0x3d9a232c2e310c2 0x119c048811707e2 0x21ac33d877d10be 0xe2478282f70c92) (w 0x24617188610756 0x169c21b8b2111c1 0x24442e83cb1c42 0x21841d581b108ca)) (q (w 0x21ac6d385eb05c6 0x1f1c3808f12822f 0x21ac08b885b1aee 0x6c43ee82f70ffa) (w 0x15ac17188610756 0x2184435809110ba 0x2f1c6d3409185c6 0x244434886b06e6))) (q (q (w 0x1ff43be8a828123 0xb8e4db8966822f 0xbde05c8c7b00f1 0xeae6ef897d0eed) (w 0x3abc08c816b012d 0x2504436409780aa 0x5ae28b852b1cea 0x1d94735858116cd)) (q (w 0x472232c4df0f8a 0x1bbc3ab8465012e 0x10ec391876d1c62 0x1c043a9819b0a82) (w 0x1d9473587c70e0e 0x25e09e84df0f8a 0x14640b58c9110d1 0x219442b8fb7012e))))) (q (q (q (q (w 0x2574053896b0336 0x215433f87c50eca 0xa4a04bc3db0122 0x14ac21d87310c0e) (w 0x283c532886d015e 0x123424782f7013a 0x219442b8c910b16 0x20740cf80a7080a)) (q (w 0x5ae12d8277062a 0x2fd40578ab305a1 0x5ac2c0840f0776 0xeac18a8bf91b06) (w 0x66c04b881d033e 0x25744b587c70dce 0x1d941ed8e6b0a4e 0x24442a867f0f8a))) (q (q (w 0x13441fd83f710d6 0x2f3468a80ae812f 0x3ed43bb416b81a6 0x10ec36e80bd05ef) (w 0x104c639805d00aa 0x215c0b58bdb0776 0x1f1c373819b10ca 0xf6c735852712d6)) (q (w 0x215433f87c50eca 0x14b41fd886b0122 0x1dda04bc0970ffa 0x5ae50381071432) (w 0x169c2dc8e0f128d 0x2bc0738a7d0c46 0x281c2d38e7502d6 0x14cc40e87fd10da)))) (q (q (q (w 0x25c42e81690a6a 0x219442b83f707f6 0x258c3e386e70e02 0x1f14293896b0f7a) (w 0x21ac1d9886b0cfe 0x1ddc76a8fb4812f 0x41e1fb83fb020e 0x217407c867b10be)) (q (w 0x2eba0b5c0af10d6 0x76407a8c6914ca 0x145442f8f910106 0x2bc0b584df0cf6) (w 0x1e1c43484050afe 0x66c04b858d091a 0x1d944ae819f12d6 0x24442a867f0f8a))) (q (q (w 0x7ba0b5c3db10d6 0x3dc6d543ab94ce 0xecc1fd810708cb 0x258c0b58a2310ba) (w 0x21ac33f80970f7a 0x1b9c7a68886820f 0x1f1c40e81070ffa 0x24442a886b0cfe)) (q (w 0x7bc1918a0a820f 0x15c43198bb910da 0x1624434848f020e 0x25ac04b87870b1a) (w 0x1ef43e28753125e 0x215c435867f0f8e 0x369c04888550336 0x41e2f78286812f)))))))) (q (q (q (q (q (q (q (w 0x33fc6f980c10eed 0xfc6f8416b89a2 0x39d41e2816b09e6 0x2bd426885090dea) (w 0x2ba0b5c3eb0a12 0x12f444140f981f2 0x18ec69486b0850f 0x119e37c811887f7)) (q (w 0x287a28bc0df1339 0x1f222b5c49d0c1e 0xb0c0574583888a 0x163e2958a288587) (w 0x29a22c8c09110a9 0x22d40574595897e 0x1d1c0d38b808b33 0x30c47245c3827a))) (q (q (w 0x30e2e185970b2a 0x2c1a2cac67911b9 0x4f40d387470186 0x21d424d84168187) (w 0x126e3808714834f 0x14fc6ec87050291 0xd261a480ae8b87 0x2ba0e9c1d3015d)) (q (w 0xb9405741c7838e 0x181e49080ae85cb 0x2ba19ec33d015d 0xba405742e785ce) (w 0x183e49180ae85d3 0x2ba07ec2cb01f9 0x3bc05740f581ea 0x3ce07980ae81df)))) (q (q (q (w 0x2ba07dc0fb015d 0xbf405742df85be 0x7360e680ae85fb 0x2ba105c20b015d) (w 0xafc05742f985f2 0xb6616c80ae857f 0x2ba160c2c1015d 0x73c0574337866e)) (q (w 0x7560ea80ae839f 0x76a0ecc1d9015d 0xb2c1aa41db8596 0xb6e16d80ae86ab) (w 0x2ba1a5c34b015d 0xb2c52b4623948e 0x1bbe53280ae8c97 0x2ba383ca6f015d))) (q (q (w 0x2cfc057472393e6 0x1d1e58180ae8e63 0x2ba3abcab9015d 0x2c9405747c995be) (w 0x21d659480ae903b 0x2ba441cbc5015d 0x309405748b5979e 0x238660980ae917b)) (q (w 0x2ba490cbff015d 0xdbc057492397ea 0x25765d780ae86df 0x2ba4becbb7015d) (w 0x31b40574945928a 0x27ce62880ae934b 0x2ba4fccba9015d 0xb2c6774a07996e))))) (q (q (q (q (w 0x28665be80ae941f 0x2ba50fcd67015d 0x346c0574a019402 0x295e5e680ae948f) (w 0x2ba080c2cb0201 0x3814057434f869e 0x29a66fe80ae94cb 0x2ba537c2cb1d05)) (q (w 0x2ff40574a799622 0x2a0e64c80ae94fb 0x2ba51bc2cb146d 0xb2c7424ab396d6) (w 0x2b7e74580ae9573 0x2ba581cc57015d 0x263405748499092 0x2c1e78680ae931b))) (q (q (w 0x2ba0afc2cb02bd 0x13c405747458e8a 0x2c467ad80ae89e3 0xd4a590c2cb1e49) (w 0xb2c78343538596 0x2ca662f80ae964b 0x358a4c4c989015d 0x15e40574b3f8596)) (q (w 0x1ea616587a88af3 0x4da5a6cfcf015d 0x9cc05741378596 0x2d9e1658f9284e7) (w 0x6ea5b5cca5015d 0x2b8c05741bb8596 0xd361a680ae95c7 0x2ba4eec2cb13b9)))) (q (q (q (w 0x2d940574b7d9ae6 0x2e0664f80ae96cb 0x257a5d4c2cb1881 0x283405742cb8596) (w 0x5e00b84e8815f 0x2c124afc60d1595 0x5dc5454a0d8b4e 0x6bc302853f01c2)) (q (w 0x2a2e46c8d53131e 0x1b82541ca831535 0xf02565c7bd01d6 0x7047be82030bc6) (w 0x3a541d3885f04ee 0x181454586c306e6 0x1c7c6a9898f158a 0x258c00b8acb062a))) (q (q (w 0x23643e380eb0f7a 0x3d84067885e802f 0x19fc54d85d31d2a 0x2b143028017019f) (w 0x5e6a9898f11b2 0x236456280cf0c09 0x2b72067cd53131e 0x11e43188a1704c2)) (q (w 0xe9c13b86510cae 0xc5418e852f0d1e 0xb4461184e709d2 0x178c07389630cf2) (w 0x21c1e3847281d7 0x2a2c47680ea8383 0x1b9c38f87bd002e 0x33c3e187b30f8e)))))) (q (q (q (q (q (w 0x3a5442f83730d86 0x263c46c8ac50c0a 0x12f449240179aa6 0x101460a85110aae) (w 0x5c47883c119ce 0x2a2c36183730b92 0x263c46c8ac50c0a 0x1b2c59540179aa6)) (q (w 0x33c43e482b881d7 0x2c3c20a426186e6 0x6fc16b42b98402 0x1b9c49588d888f3) (w 0x5a067c0cf0f8e 0x354c4c780cf0656 0x42c08287aa802f 0x2a0c3618260819f))) (q (q (w 0x5e5458649002e 0x172467385571829 0x2b1430280eb06e6 0x5c47886cb1092) (w 0x23646a9898f1516 0x3ae0bc8d68802f 0x9862a5855d1405 0x4ea2e4cd650b71)) (q (w 0x1b0c7ce413b8f0a 0x302c2e7460586e6 0xfdc187863f0cd6 0x1f261768d608c63) (w 0x264431f8b330899 0x6cc0378ce89093 0x121465580ad171a 0x38540b884ab0d4e)))) (q (q (q (w 0x142c4c882711092 0x392435d80cb1ac2 0x31dc46040cb923a 0x2f240d9417180d2) (w 0x1214217817106e6 0x280c2d186af0d66 0x2f7c6968d790cda 0x14344e48ca90aa6)) (q (w 0x2dba138c97f0796 0x1b0c44e8329031e 0x27c42fc886b04e2 0x154c3388919102e) (w 0xf2c65489c90a4e 0x25fc28680cb0d1a 0x9c64e58b6c8197 0x366a255c4ab1291))) (q (q (w 0xbd430780c90092 0x3264c682bf05f2 0x3d7a137c26f0805 0x183e3df83f10ce2) (w 0xb06160833705cd 0x1e123dfc1af102d 0x168c66284ab011e 0x2c2c77585a49093)) (q (w 0x1a9e353850b1d96 0x16da010c0211071 0x129c769487590ea 0x2f8c46a4949891a) (w 0x272e18d8d36931b 0x19b431f8c0b16bd 0x8f250bc3f10a0a 0x26ba11ec6111c6e))))) (q (q (q (q (w 0x151c1ba461199aa 0x134428486f4935f 0x2d9c01183b49507 0x32a426a8d79085a) (w 0x2f7c55883cb1b32 0x1ccc3248a029517 0x10bc01f8cf68e67 0x2ac626883cb1392)) (q (w 0x2ac2582c7df1135 0x142c50184ab1806 0x292439b854f0a86 0x19e43994a499076) (w 0x150c2a78a49090e 0x68c57847338e6e 0x2ac634386ae9493 0xad615a84250a09))) (q (q (w 0x23d2212c6171659 0x293a585c837021e 0x35bc0d94a4f8066 0x19942cd85a3053e) (w 0xfdc5c48621097a 0x89433585d10a02 0x39cc66f86b505e6 0x43c31986bf1276)) (q (w 0xa7e08481110f36 0x12342ce8d6f1001 0x47420a817702f2 0x1f1c3e287010eca) (w 0xfdc44680651aee 0x2e6c1ed850107e2 0x226c08481110f36 0x225414f87f310aa)))) (q (q (q (w 0xfde33d88910cf2 0x1f1c38085ff110d 0x226c4468d77111a 0x1f1a280c89d111e) (w 0x319433f87e11962 0x142c0478a171712 0x140644e89170a02 0x221c0738da9111d)) (q (w 0x34c3808b99111a 0x61433f8da50f8e 0xfdc28045d1913a 0x21543f985d11126) (w 0xfde44e80ad1736 0x1a0470e8fbd1cf1 0x1a3c32745018afe 0x70c16884e70e12))) (q (q (w 0x29440738ac90c56 0x227c61188871b9a 0x1b9c44b88890a02 0x1ef449789630f8e) (w 0x178433f87c30f66 0x22340fa857f0662 0x17044474331913a 0x1ed405680110662)) (q (w 0xcc60fa8abb0c1e 0xa7e198829f07ed 0x582198c8871661 0x8941a183f79ad6) (w 0xd1635e83448a03 0xf1c30c85f50b65 0x183e39f87a68ba3 0x23d2046c02b0119))))))) (q (q (q (w 0x193e19183211b0a 0x1a54641845b0c25 0x73c2dd47098646 0x31e471c473f8bf2) (w 0xa741d144398872 0x3d5c21b429d8d82 0x34bc47a479b8bea 0xc5419083231016)) (q (w 0x23c47528a9a8f6b 0x22423f9c8f31122 0x11842b4464f8c9e 0x676543819c9577) (w 0x1b8213ec27d1d55 0x12c2194a87865a 0x64e25381929593 0x112587cb7111e5))) (q (q (w 0x28f62b48a3d0c2e 0x2cae40589bd11e9 0x134c4e480231641 0x118426184ad147a) (w 0x17d41e58433085a 0x27240628cc8965b 0x15a4062c4d30a3e 0x3e241368e2106d2)) (q (w 0x2cc633c880e8a3f 0xf2c4ba8e3f1479 0x2fa441dc83b0bea 0x15fc1f88b31137a) (w 0x12eb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,263407994123709836569747424195309331632810708187529220),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,76472860120873842840051777),(11,8301998720050741059670),(14,34155733401252737667211269),(16,515044718680813020649050218548),(22,92367097331752),(24,1080969473349263401),(25,16979255381),(28,130302598054029),(33,1878069770600489020),(34,8707908162163903733966),(35,113260906135695),(38,16175128711),(45,1261037035473600517),(49,7464738912278951523074799208570897),(61,109962438246537),(62,1080969475564830864),(63,36557015458371517283207853573744893969),(70,918828893057712269),(71,1040455223679312073),(72,12953387048),(75,60150258176829303877607464),(82,515045321926098099812703469702),(86,16107888772),(87,869295895099056180),(95,517249969179152949876126366038117977702416),(97,76472860080309007312625748),(98,4685783854137558582731345205960838),(99,139104395731133),(100,72542485913844124365258804),(101,8855450582408221589624),(102,131954751193220),(103,117658415562838),(104,127008761307271),(114,544992735221162016),(117,4464440851152578519060),(118,1261054627659644933),(119,86321663205428),(121,117107988783156),(122,86321663090740),(124,117108525670452),(125,117107988668468),(126,702643465285042229),(127,14362869824),(128,116558702747701),(129,1153048511153373359),(131,1085494518890438832),(138,270245116848013320),(139,12544542660628310564904),(150,72544035665544439613612189),(151,1126020867819806867),(152,986394433817002141),(153,1080973873006977129),(154,86871082803233),(155,8080646798915438436405),(156,8302030245798761267240),(157,77380107928421827247038610),(165,1153060607929049304),(166,29058400264),(173,14362673192),(175,139103723774005),(178,1261060126694170644),(180,871594416375427377095636434975),(181,7933059332228680843304),(182,25300303880),(183,118208774602782),(184,4381527899717055486441061929263224),(185,68007944125088694094856325),(190,11806208975238309601309),(191,711654512695975969),(195,11806208975237504294929),(196,1085494518085132461),(201,12987016787981905403921),(206,37782510945674365235437585),(211,940933566386292390880713711624),(220,8121049174),(221,5111761502976050173704969630416949),(224,71334740861516989435453585),(225,1315075283132653572),(226,1315079681447600132),(227,95119098552372),(230,92919806599220),(231,11342749748),(233,95118829854772),(234,11611185204),(236,11074052148),(237,774711505958502453),(241,262470492369517729969126883367),(246,126458401456327),(247,517282369375186869726752533728843304239136),(259,139101173907520),(261,6936777505367129137204),(264,119687567144357779625836585),(268,8782540869556344792471200375939080),(270,174826644299806),(271,152464114477142015958780081212701322723377),(272,1436706559140151340),(275,990910679572783237),(277,1139534415213011077),(278,12483674284),(280,96725429056282854917668884),(281,10367633169960086642720),(286,2535581007852476854415173825634308),(288,1207024624592855044),(289,633893611654915903385171763360),(292,68312426258419626032734356),(296,12544650747021246505024),(297,1387155418836803613),(300,49183545467200383874201322732220628996),(302,544992731664121864),(304,1080985420899664029),(305,124825649438156246720233486),(306,9261337509272361509036),(307,5679337159514505195041872379379730),(308,9298194951023394496617),(309,72240992355726661814173829),(310,1035945575865442438),(311,8855513642149189451954),(312,34154552751087973879250964),(313,1080950232232017972),(318,111225344837137533896089641),(319,544975691448655903),(322,111225787599515054718165033),(323,1139543211977146573),(328,4462608014786180301107984052879496),(334,8892199942722308997295),(335,1040455223410688064),(346,71334556403081252303044745),(348,446499651663900788226638423720145010892808),(349,1711436583582441549),(350,905298849701363728),(351,1466420),(352,842263300809064500),(353,12013690932),(356,75564874335441878003196051),(357,8523359642333554999349),(362,1387177408263913501),(364,101716839407668),(365,103916265316404),(366,711654507393851420),(367,101715899752500),(368,1261037035473575953),(369,72845713664088188186992745),(370,828760198978109492),(371,846774597487591476),(372,846777896022474804),(373,72846082621487660850421865),(379,544758604907441268785081794600),(380,12416524340),(382,106115288604724),(383,139103322202328),(387,11275001896),(388,1139534415213011064),(391,1044962122311327951),(392,124258908332187),(393,9335137995815655211208),(402,11806208965891655467037),(408,8053776436),(410,436900846270414856),(411,103916399468596),(412,9445818456959310078097),(414,106115557072948),(415,846777896961876020),(416,139101174472756),(418,139101174431917),(420,103915459944500),(421,139100905906228),(422,76472859846120726573711412),(423,117109330845748),(424,1044958823038181577),(425,5111711971772292256281481385705525),(426,1135012671898484789),(428,1153045213624377377),(433,12986944727088862855199),(434,153937332404243),(435,1432179320012808222),(436,132506654974153),(437,106115691282591),(438,12953575596),(439,9445602263833278537780),(442,1085491220019650705),(445,12819202207),(446,1564844),(447,139104396050663),(448,8560212598639050236040),(461,117660630065216),(466,17181663422),(469,517282369375194297971451155817807286337568),(470,176476515541024),(471,129660688737417497971785757),(472,9335178522161833042077),(473,117659019452456),(474,109411205955716),(475,116008275722372),(476,124804368744580),(478,84633367599133480162197536),(479,262470492295739760873408970758),(480,1013416027151532104),(481,1459212463857246212),(492,8486403079601895841820),(494,436896997912944672),(499,12027736546106405347334),(500,6653437518339196800118881595760708),(503,70125667467950870096281735),(507,465521675725584822268471689356),(508,479138343962291102634094280808997119688736),(509,9445858998153123594415),(510,963883583378350214),(511,1035941177416278150),(512,14430019716),(513,1080995317645164718),(515,15101288641),(516,2398355985746635161608),(517,1130522268021588116),(520,12101951365465422479368),(525,562996687028002848),(530,1139543211977121980),(538,70126220915314025458876551),(540,7707625168250736745645267675873284),(541,15053020595190753755202),(543,112709740839044),(545,113809252466820),(547,120406322233476),(548,7268526131177983385617),(550,16980386012),(551,500914421643819640010615308132436888911916),(556,8892375605650248040624),(562,7859069666459330330664),(563,27917549588),(564,63145470000283397004500115044417675293),(567,66800826302577616448790670),(572,11363464594522804396052),(573,12101951378661038481481),(577,62569032400989367489888392),(579,1013431426489106552),(589,238048629727252),(591,12987070831176427241489),(596,7140240110045289796707033200984080),(597,1080987620258488521),(613,8855513638850856026253),(622,7010605009111549714574),(624,126035128763687424691183637),(626,901323111426985699059974897684),(629,9224389971881160777906),(632,584376011005927966967048994868),(635,153936527269893),(639,3579091739247999762464),(640,477897147109524877472645136524),(647,1013428676367474808),(651,32988905865245),(654,1860038329325281306),(655,343044673393485977766981569555361030176902),(657,4169401060404111065105),(658,9224385467181551575197),(672,2515281262251981731506388558430236),(685,9335133492215490920641),(689,7342241041083630362655),(691,1135030266232471708),(693,37783101264017566625923104),(694,4237620758465098451033610514185888561751359520),(700,12953116724),(701,8302003224200594006088),(702,262472003637517751443241058334),(705,1035948325315731656),(707,238049972158517),(711,4612122919274396745760),(712,11274813480),(713,544992736026288148),(714,126458065264724),(716,139103321694260),(724,4462645154196284682130860201312392),(727,1139534415615606868),(728,169333179719709),(736,127007888580741),(737,37782068079683264107937804),(738,1139537164662710374),(739,139104396042430),(740,8707854111820072910996),(744,132506319429833),(747,153937332674589),(767,1261054629807300649),(769,13577884560991651110985),(770,1013428677307277472),(771,828757449729155124),(772,4464580475937247166496),(773,3568263527607189246879915393821370851401130001),(775,2990397),(776,544758907139044796178082349176),(777,1639371844329504812),(778,1639378441399271468),(785,103366442385460),(788,1135039063399170220),(792,127558852731087),(794,1085494518890553545),(795,5192923329041194570895914067009712),(798,8302025743848468717728),(801,1139543210366345404),(803,1139543211641413806),(805,58034638010511503456116776),(807,66801047699544089108652085),(809,137452846440607),(815,76472638737424211678650502),(827,4575283464424686731308),(833,72845455315073572302602373),(834,68009641239055924328562821),(837,9298239987019668201577),(844,9445818460806795747517),(846,8301994214252627615901),(847,139104395993295),(851,77379554458553868021375096),(868,153934379606033),(871,139103724904661),(872,277331515939624790701357154348),(873,106690655276233193636855816),(874,1787965337157812228),(875,70126036028970345511034900),(876,1751958533056086060),(877,1823994134176776196),(878,1842008532686258180),(879,9335137996365343760552),(880,229252201357332),(881,563009333223923732),(882,3514653),(883,3547445),(884,61964864567030738534408327),(886,81304430810679363213336642),(887,103915527053364),(888,3481873),(889,58337201664471312951812238),(890,972895731106570441),(891,1777731),(893,3449113),(895,3514649),(896,3547417),(897,262470492037476332793191841836),(898,3547421),(899,828760199582089268),(900,114861382656086962585641004),(901,3219749),(902,3252517),(903,309519165960660268824102510624),(904,3350821),(905,11363487112520941248532),(906,153935990202388),(907,436896997979709460),(908,3449129),(909,3481897),(911,3547433),(912,1769972931565568044),(913,139100905914420),(914,1783483730447679532),(915,14499618272979467206722),(916,1819512527466643500),(917,1842030525603495980),(918,1261030437799829509),(920,1153060605512843316),(921,123709488275657),(922,3121461),(923,120960709206217),(925,2150190453584585897409895756611588),(926,307041168527758110209454997532),(927,1062960026132750388),(929,70125667463443971597992071),(930,139104395796532),(931,846777894008979508),(937,3547457),(938,29139474317331),(939,828760197904244788),(940,3252549),(941,1319596477093814276),(942,3252551),(944,12138466566639385706544),(945,3481929),(946,3514697),(948,14942340130748496445506),(949,3219821),(950,14610298737421724516418),(951,3318097),(952,8301940153461960220805),(953,8302025743299115630788),(954,2271892346101135253292025345753104),(955,756685010740740136),(957,62569327476838052316414088),(958,756690505009790997),(959,563003284097843229),(960,3514709),(962,140753596367067),(963,4464621025928092917825),(964,126457259958344),(965,130857387614409),(966,15973441695),(967,9298240003512342618217),(972,137454054547615),(973,72845824385085578725621893),(976,66498890031621679220834417),(978,1643855650264489988),(980,1134975281522974741),(981,963850593599782998),(982,4169256927622238306312),(983,8486204891529061244949),(984,1085491219550249096),(985,3481969),(986,633896635039470614642577350709),(987,9335137996365679403184),(989,1008926177124515936),(991,1013416029835952156),(992,68010121102123462600949917),(996,16980385977),(997,657604719426961424),(998,229256563753020),(999,2213847999418753777672),(1003,119860593524856),(1004,8523413684433733386406),(1007,131954348261448),(1010,8892344072204908036229),(1016,563009333559468052),(1017,117655261069376),(1021,1085491220020134095),(1023,1153052360987828422),(1026,9445818464106941522125),(1032,563009333559468085),(1033,1589817402068475933),(1037,1261043632543268881),(1038,1022420481855488052),(1039,9445872508951267557462),(1041,711649014467035166),(1047,77380144830938617283477677),(1048,11806208974137992667153),(1052,106115557081140),(1053,5132046384530808502746700666445980),(1054,15053034108739421585474),(1055,9335047913926496157736),(1056,1585335794821365789),(1057,986407079945412756),(1058,132506655137951),(1059,8855405520568055570473),(1060,9445746394417134641312),(1061,37480722203628425615786028),(1062,118211795820679),(1063,4612194975767178092576),(1064,7416248718502241697832),(1065,9335137986467725099094),(1068,10920981455571303825425),(1075,42540184510209608690311620194592063520),(1079,117110941655092),(1080,42540184495352216104079567238062416041),(1081,9445818456959310561487),(1082,8560172056894273388596),(1083,36574175475930884628619296),(1084,9445746396066402181280),(1085,3579060207452598640671),(1086,8560280159228584427653),(1087,9298113844446847803421),(1088,869283245211238428),(1089,139101174136884),(1090,70125667499479366022774920),(1091,1892404),(1093,126456723087424),(1100,9445818439365111029917),(1105,132504104460445),(1107,123314344747336099095494722),(1109,16175128745),(1111,34156139369260885760835601),(1113,1139537714418983069),(1114,139101174267956),(1115,2398346974700163596320),(1116,12987016787981905764417),(1118,16980516916),(1120,80273342496888),(1122,99136086640987943144554504),(1128,111225344864159682288812109),(1136,139104395567156),(1143,1139534414205222942),(1149,72846304040972138896236740),(1154,6004316231097827095129925926305796),(1158,876630),(1159,18610672720312785016853357643666948105),(1161,1711436585125814331),(1162,563009332753997877),(1163,123709488275654),(1167,2892057),(1168,139104395452468),(1169,8117535783463230349364),(1170,8302025743848535761056),(1171,436896997308620808),(1172,1540284404713701407),(1173,169330495422517),(1174,3383639),(1175,3416445),(1176,37783101264009320020279328),(1177,4612172460519766851616),(1178,1071984270166614182),(1179,58337533705856942135672968),(1180,1153060609606951132),(1181,132506655138011),(1182,544759509646406076895413289100),(1183,1130524467246309524),(1184,139104395894989),(1185,7969952822025367298181),(1186,7969952822025367101492),(1187,139104060407996),(1188,435803256100726314392596783185),(1189,725145517147291678),(1190,1044959372659425413),(1191,3837138962656105070600),(1192,1035913683047981077),(1193,37782510914157413711216669),(1194,1153040266292764879),(1195,102816686637222),(1196,111225640025578959729721392),(1197,1085491220019667089),(1198,103365100077108),(1199,1067421835190509588),(1200,1153058959735447742),(1201,3416405),(1202,111225344864159680141066285),(1203,1035937876733272169),(1204,127008023060646),(1205,3514721),(1206,4169401060404111048721),(1207,2398355985748044578848),(1208,154484940767252),(1209,3449173),(1210,328068926016701090068051996223808369074229),(1211,140754468831420),(1212,15089945617330784911409),(1213,1441220604597739537),(1214,106115489759284),(1215,1013427027905683604),(1216,1153060609002799292),(1217,1153060608666992819),(1218,139104395796676),(1219,137455128232108),(1220,959370087072161844),(1221,968384434159108228),(1222,10331077467176272396308),(1223,16913186940),(1224,16980492513),(1225,126458199482454),(1226,11807055741579258363935),(1227,3416373),(1228,9445872508950931939516),(1229,9445872508949925167261),(1230,32988905865236),(1231,1535774206540029981),(1232,1080981019094589574),(1233,7969952819276588228755),(1234,7859141735599918260276),(1235,3449209),(1236,1697892797673504800),(1237,1139534415481462938),(1238,563003285440004149),(1239,1085491219952541841),(1240,9335178530960543432861),(1241,72846340961487377543512196),(1242,703187724824897537175839735820),(1243,132506655056079),(1244,563000534983155732),(1245,563003283292266516),(1246,68725986730013),(1247,9445818456958035165359),(1248,563000536660975669),(1249,4612100382582011887636),(1250,1711436584387575837),(1251,7969952819276588228756),(1252,972894631594893460),(1253,15089999660526313381934),(1254,53198639728292136364343429),(1255,127558517137613),(1256,67797767502730360792979213779187810336),(1257,2398355985748044546068),(1258,209460992057380),(1259,1044959372659728548),(1260,1139534965237276850),(1261,563000535318700068),(1262,574468561313742256950693929013),(1263,544758907139085310978716827701),(1264,1013430876397641885),(1265,732931838440609541394807521321),(1266,3449161),(1267,257520848090832965900827885576),(1268,140754468790479),(1269,8892344074404401520797),(1270,127558516318277),(1271,262470492258846274375257702404),(1272,9298240004618700030148),(1273,959348643239198748),(1274,257520848017045989605989679112),(1275,959382182504931349),(1276,8117535783463565893684),(1277,4612122919274464018492),(1278,4612122918174146920480),(1279,9445818460806795600017),(1280,101166076821556),(1281,131956026753228),(1282,1085494518152282312),(1283,828760198508224564),(1284,1139538264241840329),(1285,127004867723304),(1286,127007083233413),(1287,8560239617486022017077),(1288,15385147560759206092853),(1289,124258908225708),(1290,16845750444),(1291,1040450275608486089),(1292,968391031362986036),(1293,70125999554385140944257157),(1294,127558516768837),(1295,11342610484),(1296,1085491218207932573),(1297,186923151433781),(1298,12987016787981905764384),(1299,633898146676441616215547707565),(1300,4612122919274463854624),(1301,9445818464106941382829),(1302,4462657532085520261415322724122737),(1303,130854635815084),(1304,4612172442924828983328),(1305,12987070831176427577376),(1306,34155733486834874482688020),(1307,85767611654165),(1308,563000536660934676),(1309,563000535318700052),(1310,4888635186366281329820484740153500),(1311,208923115102300),(1312,153938137784337),(1313,4612122914323238649873),(1314,1531305793096949828),(1315,8892127868083760144436),(1316,9445818456958303461533),(1317,99136086609449551411879943),(1318,12101573072442572193833),(1319,8322211925),(1320,169330495365156),(1321,17181941950),(1322,131402243891334),(1323,959376132037197876),(1324,229254349103124),(1325,194069977014292),(1326,154487558414389),(1327,544997683828957251),(1328,32040297616812779986280454),(1329,563003283292323869),(1330,8117526774614707970100),(1331,1711436584253612092),(1332,103365435752500),(1333,279807698175895011507852148768),(1334,120410818732189),(1335,1008859098793811989),(1336,3837283095438648672264),(1337,71333560125763489279221905),(1338,34155733401264833905893396),(1339,1139548159443697837),(1340,9445768899767733321780),(1341,68010121106633660036661453),(1342,905329639316062260),(1343,105563586043937),(1344,11806479210458210877493),(1345,118211795869897),(1346,2433305),(1347,1878069767647240212),(1348,4612100385331260817440),(1349,574472188423310057507464118325),(1350,154487558414356),(1351,8855405546411947974813),(1352,2629913),(1353,3578961118363514044436),(1354,1126004373065261210),(1355,18791702560),(1356,66499000721093323551645828),(1357,15436791929),(1358,106115355779217),(1359,3579091732649990234144),(1360,16779165855),(1361,1040455772629418055),(1362,7674732831760427630725),(1363,3579091736498750930976),(1364,968366287855058984),(1365,154489773064252),(1366,1126031863674683579),(1367,123314603042287727034376258),(1368,17181819099),(1369,783720903834050612),(1370,4464548955136492544020),(1371,137454121820307),(1372,1080925488924762133),(1373,9298167940976811319452),(1374,235299515310100),(1375,139104395731121),(1376,4868332964281059952614886513688712),(1377,12544848947193070657556),(1378,68725181423645),(1379,186926976696405),(1380,8560262138234817020039),(1381,1697903792789823493),(1382,76472675441731484377055377),(1383,292766964349403156),(1384,972895731307806868),(1385,1441220604597764125),(1386,68725181480989),(1387,9445818464106941358256),(1388,34154847844943360432537620),(1389,10920940906132697063462),(1390,10920981438529343397926),(1391,12617850932),(1392,1878069769794723860),(1393,869292596161462324),(1394,1153054009516957872),(1395,99136086640974748803276808),(1396,932341340871843994),(1397,72845455265533977341075592),(1398,127558852591782),(1399,14362591365),(1400,9445818456958303469725),(1401,8560307176430450032776),(1402,120411020517574),(1403,14429487224),(1404,17181917377),(1405,109960826789897),(1406,106115557081245),(1407,93098061301628608352256004),(1408,5192920855881346659210373342331036),(1409,1153027618821636148),(1410,131948912115776),(1411,1044959371853865012),(1412,9445818456959042052256),(1413,138546787303454),(1414,954848891298914397),(1415,15436791928),(1416,1062973771168653364),(1417,1139543209829400736),(1418,959375032324243576),(1419,1387177408666705940),(1420,106115221569702),(1421,16779059393),(1422,1035937873579024425),(1423,9445746394417000358045),(1424,85771907268661),(1425,1044959369370869893),(1426,851272699623800885),(1427,12101951378660031799337),(1428,972894630654926900),(1429,9298122869238288531509),(1430,596753900057039817840644030517),(1431,153937332576288),(1432,126454307168284),(1433,1139534415615606904),(1434,138552827412601),(1435,138004548583588),(1436,515043811359123902082040602744),(1437,9445818463006959935664),(1438,140754267127919),(1439,92370050850869),(1440,70126220951342822947627143),(1441,990910679572783251),(1442,544975691784421417),(1443,1040445326866243729),(1444,132506654875825),(1445,4169401060404647960617),(1446,72544109484058575287402548),(1447,137454121795751),(1448,11806425149670160703520),(1449,140753461821619),(1450,137455128600769),(1451,7969952822021810364549),(1452,9445746394417134690464),(1453,140753663148204),(1454,9298194926832661831741),(1456,1080973869852729385),(1457,140749166706847),(1458,7822090597270244720668),(1459,85771907293237),(1460,12986944727639021322271),(1461,959367887646138420),(1462,11806425149670160670752),(1464,1884247),(1465,3023129),(1466,869296994543140880),(1467,1153045214162165920),(1468,139103389237426),(1469,14429388830),(1470,959370085729984564),(1471,1531277205727518788),(1472,5192893603971444587754761239969844),(1473,1085494518957596873),(1474,8302007727800288780421),(1475,16980123807),(1477,62871559003799854209179781),(1478,2072769),(1479,186931808477204),(1480,102768029845774438715006996),(1481,1080990367828877417),(1482,12987016787981905797152),(1483,153934379614215),(1484,153936527171616),(1485,118210385412126),(1486,869283249304879120),(1487,12987070831176964505632),(1488,1711498158917820469),(1489,869298094524989600),(1490,131955757621360),(1491,990910129817329812),(1492,574469468081893928822908158005),(1493,118208171376760),(1494,186923151433795),(1496,972895726811005060),(1497,16980517023),(1498,127008023158985),(1501,16980517054),(1502,106110388863028),(1503,138552894587004),(1504,208915598762076),(1505,1711436584052072507),(1507,132506654875838),(1509,2535563673064374704558034179661855),(1512,20605184100368234123130393486312914948),(1513,141295566585920),(1514,16175128774),(1515,1085494518957662409),(1516,138551283908638),(1517,990910129817288852),(1518,792359005730277243153231101984),(1519,123709756711113),(1520,108312969494662),(1522,11806479192865621934111),(1523,12101532540045925842961),(1524,138553901154425),(1525,435607954788799593032101026912852355842079),(1526,9298285040065083605182),(1527,79172890599433),(1528,3088713),(1529,1085495069048881318),(1531,21542936680),(1532,4464580475937112850464),(1533,11806208967541325561887),(1536,139104395952316),(1537,981902929958609095),(1538,462804790350056340991316879557594156417028),(1539,14610330271413866733609),(1540,1002763471934474052088797610015),(1542,23689691144),(1543,14905446628855839596585),(1544,1085495069049110703),(1546,981902380337037398),(1547,4612100385331193577503),(1548,3910993502291873857566),(1549,15973769406),(1550,119688268305299409180672066),(1551,132506655056073),(1552,65289853509026811628535944),(1553,229256563695693),(1555,292768064666337300),(1556,16980385949),(1557,1139532215585316984),(1558,16174817452),(1559,3837283095438514454536),(1560,66498853138133532540117032),(1561,292763115253374984),(1562,1085487370991116408),(1563,980480551227337207140613373983),(1564,1153060609002537147),(1565,14647975849154721423392),(1566,7895751456832732168233),(1567,140753663000735),(1569,3837138962656239288328),(1570,9224335917139552092294),(1571,12987070831177568526368),(1572,132504104681649),(1573,1139543210366369956),(1574,140752992198846),(1575,3579091732647238598664),(1577,194068701585440),(1578,67797767473017683897881847506126766111),(1580,13577312602188096593959),(1581,8302025743848468381841),(1582,68725181521949),(1584,1153058959668330702),(1585,4132561604457372418052),(1587,66498484090639526938181777),(1589,1153058959734964383),(1591,12987070831176964505665),(1592,53198639737299335484866695),(1594,86869472190497),(1597,7674638256168252850309),(1598,1441187618913361937),(1599,12986944721041146249247),(1600,46525129998359798981596954183455735839),(1601,1711436585125814325),(1602,131956831363184),(1603,119996218156275477900419089),(1604,66498041305731363125756044),(1606,127554355568709),(1607,9445818460806795862192),(1608,4464621025928227135520),(1609,1153060609606516909),(1610,37782510954692559136620573),(1611,34155733495842073737429012),(1613,65894427121817113412665477),(1614,62870636653085369849487496),(1617,129757943226532),(1619,66801084593037189833793576),(1622,37783101264017566357487648),(1623,139102516682909),(1625,5679337159514763458467752835358752),(1626,140749837844652),(1628,58337681405932864185557137),(1629,123159664599136),(1630,8855473096557329760428),(1631,67798335410198960808242130852264820780),(1632,1878069770600488980),(1633,114859759342597481028755488),(1635,1531276106215890964),(1637,990910679573217413),(1638,1531292599292960821),(1639,1531292599292960835),(1640,153935184912413),(1641,9445818456959310553289),(1642,8117540287063193264261),(1643,1711436584052072493),(1644,119861063303365),(1645,139104395698333),(1646,1044962122311262409),(1647,140754267545831),(1648,1697925785505669173),(1649,4462627823036804602467986711912581),(1650,16980517095),(1651,140753663287486),(1653,229252201357348),(1654,66525352976425),(1656,12953526324),(1657,126458199482470),(1658,16174817332),(1660,262462935697557289666426953732),(1661,1387177408666705956),(1662,16979525696),(1664,34155733486841473699938324),(1665,14020088499304699371552),(1666,1387155418836852789),(1667,1013428677710028948),(1668,118761685926023),(1669,1387177410411634741),(1670,132506990731428),(1671,1139543212446990500),(1672,186922681524277),(1673,153938138046481),(1674,1387144422915022868),(1675,96718677764131257546350633),(1676,72846340893922941463986312),(1678,138003206561927),(1679,972894631594893333),(1680,1391665616876118045),(1681,76171182027701718755057717),(1682,1531347583196438595),(1683,9445746394416463192209),(1685,309519165997544756919495245870),(1686,972894630990479507),(1688,140751515803838),(1689,1013429776952729733),(1690,8302007725051778162845),(1692,1135039063399170237),(1693,120411020517511),(1694,2695489),(1695,111225344864159681416273961),(1696,72845344589573134576918664),(1697,9445818460806728720560),(1698,4169256927622238298120),(1699,11806353092076257116189),(1700,16980385951),(1701,1585320401323089951),(1702,69521204589670402503540870),(1703,15436030019),(1704,9335137987568781041812),(1705,16980385985),(1706,9224362942036186472595),(1707,1080987618580562077),(1708,8560307184677793996933),(1709,16980517084),(1710,9335065929974743187652),(1711,1139528367697264668),(1712,16980385982),(1714,1022438075987951764),(1716,544975689837969428),(1717,4482878044082744748514611005898892),(1718,153935990218760),(1719,1013431426018943109),(1720,2292174757820739162940198124306436),(1722,1878069770600489028),(1723,206716307120201),(1725,4612122919274396909628),(1726,140754468847788),(1727,8560262142083443753095),(1728,3925099952609621026552091478920976908415139868),(1729,4464580493529634553916),(1732,9298023796647515365416),(1733,7896071240446439505981),(1734,131957436235919),(1736,72846562344937562689806512),(1737,3394583751268568899604),(1738,981900731069595794),(1739,1265580220472336404),(1741,131951194325124),(1742,117658348593286),(1743,423386198627844103),(1744,1000352269977598010409617891360),(1745,1139534415213011092),(1746,66527433064468),(1747,126455112474664),(1748,118211795820692),(1750,14610298723676822274079),(1751,61151627840759837748313717404443615249),(1752,3136239260595290284064),(1753,1139542661952815261),(1754,1531292599292960788),(1755,12986944727637813633041),(1756,2398355985198288732180),(1757,119996218102232283177287701),(1758,70126220951341722898841734),(1759,990909030104375444),(1760,176475643224100),(1761,4169401060402500108305),(1762,1139532216055480440),(1763,732894659433207862977368473608),(1764,12987016787981436035104),(1765,1130524467044843668),(1767,1639371844329447468),(1768,68723033743368),(1769,8892402627796626940069),(1770,17181941932),(1771,111225344864159682557190192),(1772,237502900961340),(1773,972894631594852373),(1774,270245116780978196),(1775,66498779238544706290983045),(1776,106390084249006641368277023),(1777,77380144655278989489971345),(1778,140754468872423),(1779,9445872508951737270448),(1780,954875284611965093),(1781,1441187618913329169),(1782,15571148975),(1783,1044942877569163397),(1787,106115556941876),(1788,1062977068563013765),(1789,1261048032200392721),(1791,2150158270771006149771421127090180),(1792,119687567288493311217205314),(1793,16779165868),(1795,1022421581635739802),(1796,1013430876397641888),(1797,972895731307413637),(1798,1387177409069359124),(1800,16175128742),(1801,1071984270166999175),(1802,1139542662556950734),(1803,940911810001746959790855135324),(1804,990910129816969349),(1807,10920981455571303841809),(1808,127007888842916),(1809,15089914069593136472110),(1810,117661972242516),(1812,132506990731460),(1813,9445746392767397101725),(1814,8117414157133615939717),(1815,563003285440045109),(1816,435582200996410978102041023924234304749599),(1817,1441205211435089968),(1820,1711436585126027349),(1821,10920940906132697063460),(1822,127007888842789),(1823,1139531116745236676),(1824,70125999545371894375547016),(1825,229253879136309),(1827,9445804946160092782790),(1829,8302025743299115614368),(1830,33853944816841031409844268),(1831,2150098845719447346883892655210500),(1832,89464347858003058472853521),(1833,12101532530700077006889),(1834,8302025743848065704081),(1835,139104396042404),(1836,11806425149670295044137),(1837,1639371844329504829),(1840,1135026966690889852),(1841,117661570236615),(1843,623994323909315723726549590212),(1846,1315075283132653581),(1847,132504305901737),(1848,17181425843),(1849,17181843628),(1850,981897982156013608),(1851,53199193144132843315757192),(1853,59243416400319521383055493),(1854,14020088505352482988085),(1855,14905446628856040955950),(1859,137454457053343),(1860,17181425775),(1862,207262841118752),(1863,8855473069064907989020),(1864,128452537793668148296753200),(1865,29233155003409966641638077603936292865329745510404),(1867,1261061224729313297),(1868,9335178528212234002589),(1869,116011228922022),(1870,1013398437381013534),(1871,4482939943200919493154118489407621),(1874,16175128769),(1876,36573843402994766265679903),(1878,9445818456959310487712),(1879,1787969188669833225),(1881,9445872508950931865769),(1883,10671390840),(1884,85769960726549),(1885,139104396091623),(1886,623994323909180582197724250245),(1887,12819341489),(1888,109960827437065),(1889,68010047270111171421732997),(1892,8892375605650314879142),(1894,1013429776952729720),(1895,414377899324579860),(1896,17181941980),(1898,995412629462950021),(1899,58337681405931764137042065),(1900,563003285439774740),(1903,139104395894941),(1904,139103724904655),(1906,574473699433001609407595872390),(1907,1585329197751697425),(1908,9298240004617693397188),(1911,1040450275608510671),(1912,13355860100),(1913,1261048032200564767),(1914,9445818447612588982445),(1915,4169292959169311309841),(1917,17181663391),(1918,77380144799408472895103136),(1919,79172890533919),(1920,5755947166927203590164),(1925,846764701413171340),(1933,4464580493531446640672),(1936,140754468577468),(1939,1085495618804056136),(1940,9445818464106941382847),(1941,12987016787980898795549),(1943,4464621008333759127584),(1944,16980517052),(1946,71334740861516989435453573),(1948,1873533183275270192),(1949,139098824638494),(1950,111229919670200760267186217),(1951,68010120926460533521105029),(1952,1315075283132653589),(1953,11364509433485181943848),(1954,1842008535035191302),(1955,7859249837935705792647),(1956,8486403099393105141824),(1958,169329153187869),(1959,16980517071),(1960,8855473088856117289024),(1962,1441187619047604255),(1963,1085487370991116421),(1964,4464440864347389141012),(1966,1157564208629350464),(1967,1013428127752855750),(1968,132506722296001),(1969,12986944727638283509791),(1971,1013428127148851393),(1972,1080994767486582974),(1973,1711436585461579853),(1975,14020543417298191360060),(1976,1035908187637710969),(1977,1697925785505669140),(1980,1441214007528095761),(1981,8486515693787071127686),(1982,10921017467326362361892),(1983,8301994214252627624093),(1984,1697925783357923348),(1985,14942159966418610733060),(1988,1135030266232430748),(1989,9335025397028341039305),(1999,3925084980185476502784120726723470467543597087),(2001,132506654974148),(2002,8892371094902989766861),(2003,990909029500035219),(2004,436899746758787092),(2005,1013428677709635717),(2006,17614238573113873849913672600012554271),(2008,1787975236655292420),(2010,990910129816895621),(2011,12986944720490987782175),(2012,262470492037476336642019180553),(2015,130854635896998),(2016,206716306792489),(2017,1261117858101985300),(2018,963856087936049173),(2020,14352044306644888551455),(2021,1044962122311213191),(2022,7822284264151601283133)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612790 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cac30b8e291535 0x2cb41e5867b12ea 0x2d7e2a88cba92eb 0x25d45af851f1659) (w 0x21c636588708a3f 0xf2c60a88fb1535 0x8c03a48fb97be 0x168c4ee81b11392)) (q (w 0x130c2fa83cb10e2 0x23ea438c6cb0f62 0x147e28f854f0cf6 0x1c401189dd1391) (w 0x8240ed48fb8796 0x2d7e33c88f693bb 0x147c3998b6f87e2 0x205a28fcb2d12ea))) (q (q (w 0x1ccc48e88ff137a 0x20ee28f87331076 0xda621e836904d9 0x198c3ea860d1cf9) (w 0x76c16a82090dce 0x12144388dd3113a 0x9b420f88fb1f12 0x149c2fa83cb1dca)) (q (w 0x6f440b883b165a 0x28f2104c51f123a 0x8241f68487018a 0x147c59683690bea) (w 0x277433140c59076 0xbc2428ee51ba6 0x185c6e2815f186a 0xf2c0628e3f1aa2)))) (q (q (q (w 0x147c4798b2d0bea 0x9dc51840c59076 0x63c35f86670c1a 0x3e242428871113a) (w 0x3b94136891d083e 0x3147108c4b0b76 0x2cb42fa83cb102e 0x15a2062c83b0a3e)) (q (w 0x19c403585d10f62 0x4dc4e48d511752 0xf2c062800316ce 0x356407e40c58bea) (w 0x13cc27d867109aa 0x3162fa83cb018a 0x17440358d190015 0x19c42698a0f076e))) (q (q (w 0xf2c27982271686 0x3d1a07ec0c50bea 0x365450783b7095a 0x4de2fa83cb09aa) (w 0x82600584ad07dd 0x8142e78f711181 0x16cc263865b00ea 0xee4219842d13ae)) (q (w 0x4dc4e480f1076a 0x3f42ae854b0412 0x8161e585f5018a 0x152c10288fb0f35) (w 0x17d41e580c501fa 0x8245838442818b 0x272442186711b2a 0x2ca42fa80f9138e))))) (q (q (q (q (w 0x28f207ec3cb018a 0xedc21684f30986 0x17d41da843f0886 0x3f41e580c51652) (w 0x82425c8d7e81fb 0x2c1c3388944840b 0xf2c10280fc8413 0x3f62fa80c50412)) (q (w 0x2ca42fa82091de1 0x10ca102c3cb018a 0x111c102826d807e 0x314594820901fa) (w 0x9b2062c3cb0bea 0x142454d40fd87e6 0x31420e8bd5018a 0x13542698d94840b))) (q (q (w 0x9b62848cba8413 0xb5615786c115c9 0x9b6062850d04d9 0x1eea1f7c03f0861) (w 0xfce33586870ba2 0x107630d81d50b75 0x107e63586590d6d 0x4da216c3cb1309)) (q (w 0xd5454a413789a6 0x152c2908c2d130e 0x1fca1aac37d0d0e 0x22ac54d44338cf6) (w 0x2a6a21fc0c50a12 0x110e06285091c42 0xd5400383ed1535 0xc012843106d2)))) (q (q (q (w 0x14242fa83cb03b6 0x10fc22180c5040a 0xc0c48a9a8007 0xe21680c50a12) (w 0x14240c4c8871535 0x306a001c003018a 0x13454d43698c72 0x2cac08280f70f56)) (q (w 0x9b406285090cf6 0x12c1f7426d885a 0x8142fa83cb07db 0x9b406285091b3a) (w 0x8245c18a9a840b 0x8146b28dbf0ba2 0xc06285090796 0xe06285090312))) (q (q (w 0x2302102c06b14f9 0x9b650f834f01e6 0x23cc1a7ce2116e1 0xfbe06285090006) (w 0x10fe479888716e1 0x110e06280030a12 0x1e741ed87010779 0x20d21dec58909fe)) (q (w 0x2a046a5835b083e 0x1f543e9875312d6 0x227220fc60d1cfa 0x19ac30d841f185a) (w 0x17d41e589d70b76 0x1424479850d11fe 0xc216891d0a4e 0x2be220fc443018a)))))) (q (q (q (q (q (w 0xf2c30d85b30cd6 0x1f3a242c5f50d82 0x2b9443582b317de 0x64419680df05aa) (w 0x247447f88170ad2 0x339c3eb42b38d82 0xdb41aa82b30aba 0x110c28686c1090a)) (q (w 0x6f40628003085a 0x27540f742b3883e 0x1e4c2b9856f0b1a 0x66c3e68a290e96) (w 0x6f4159889d0646 0x149c216891d083e 0x23cc28688ff117e 0x110c06285090006))) (q (q (w 0x33ec24f821e8567 0x1f5459c86e70fea 0x163441a81ef020a 0x15cc2b785750732) (w 0x1f34514874b0f26 0xc8c48888bf080a 0x2a041b3839883df 0x370216ac3230336)) (q (w 0xc44e84430646 0x244c39a8cfa86ab 0xd5463e82d50da2 0x1d040828b390fea) (w 0x15cc2ba8727106a 0x14ac1918911117e 0x22740cd81ef0a6e 0x192428488f30886)))) (q (q (q (w 0x314286800311fe 0x244c24a86d086ab 0x1b9c4b587d50b16 0x86e10d8cfb0e72) (w 0x1d2c2c5821f0731 0xb3c39c899712d6 0x3a4a1b3c19b0646 0x37ac63e82d701c6)) (q (w 0x1e743a987010dce 0x86c1b384950b16 0x86e0cd87550646 0x36fc6b285d10411) (w 0x26721b3c2b30796 0x2bbc09b441f81a6 0x359426a85d11672 0x86c3fa841f1b7e))) (q (q (w 0x7bc295853706aa 0x244445f86490796 0x66c159850911e6 0x110c191850d11fe) (w 0x10140628003113a 0x162c24f8e0083df 0x14402c896b0daa 0x34c16b87cf0e72)) (q (w 0x131c25687f506ce 0xc8c48888bf091a 0x23fc44e819b0eaa 0x142400188f30a1a) (w 0x110a028c443018a 0x298c40b405999d6 0xe6413b81ef0437 0xc8c02880590e96))))) (q (q (q (q (w 0x23fc44e819b0886 0x146062850d0006 0xc0288d5b1239 0x3aca028c1bd0566) (w 0x86a02cc6df0d8e 0xbec1d183a902a2 0x2b9409b8dbf06da 0x24740de850d11fe)) (q (w 0xc2fa82b300b2 0xf2c7378443018a 0x1b0402882af03a2 0x25c474b405180a2) (w 0x21ac1f684c70fea 0x36fc0698fa71182 0x17d41598051141e 0x23fc22181bd0796))) (q (q (w 0x2c8406280030a1a 0x17d41598a0f1b7e 0x14602884430796 0x35941b38b8316e1) (w 0x23cc1e58051005e 0xacc06285090006 0xbe33e88f28007 0x1a72001c00307dd)) (q (w 0x205c41a8bdf0956 0x66c0c7818311fe 0x2492028c003113a 0x12ac28681770aa6) (w 0x14400188ff17be 0x23fc286850e80b3 0x205c0bc883500a2 0x3c4696405980b2)))) (q (q (q (w 0x27c3798b38818b 0x1ba41044137895e 0x4dc13084f30f42 0xc48c83cb018a) (w 0x6643fa805102ee 0x64440b8185106a 0x42c41a413780b2 0x28b20f7c059030a)) (q (w 0x24640f78d9b19c6 0x1fd402881770006 0x205c0c288350332 0x21ba0f7c0590322) (w 0x381c2dc8157167e 0xdac31483330256 0x2ce41538a9d055a 0x13bc2ae855f095e))) (q (q (w 0xc1e581ef04c2 0x6643fa805102ee 0x64440b8185106a 0x20d4082813700b2) (w 0xef2028c059030a 0x41441a80598aea 0x10ac21388f311fe 0x3146d485270aa6)) (q (w 0x1a46cd80f11f4e 0x14400183cb00de 0x10ac02c88f2826f 0xf2c07880c51b52) (w 0x154c47f852700a2 0x23cc6068d4a80b3 0x23fc29380511b52 0x370c42841ef8aa6))))))) (q (q (q (q (q (q (w 0x1640f780d301ee 0x2464293855311fe 0x1663fa804f0006 0x249210dc4a70e2d) (w 0x34c10d88ff0a1a 0x23cc3fa80031232 0xace09b80590e6e 0x10ac124808d13ad)) (q (w 0xacc27d8d65127a 0x4dc1e580591f4e 0x16641a8445087a 0x2361e581ef09f5) (w 0x3f40f7c21b11e5 0x23406980f71182 0x109c21488ff018a 0xf2c41a80590956))) (q (q (w 0x1fd402780031232 0x230202cc445026e 0x3c4046c0f7007e 0x27c42448c1a81fb) (w 0x1d409485f902ea 0x10f400183cb1182 0x149c30685c88253 0x1e743dc8ee70cae)) (q (w 0xa3c48485d9029a 0x1c4012886b1c42 0x129c1bc8caf0252 0xf2c01f8f7f11fe) (w 0x13c02880031232 0x3f402c81370fea 0x27242af8ee880b3 0x164213842909f6)))) (q (q (q (w 0xc1e5843d01fa 0x1ac5928df680b3 0x9423888c102c2 0x10ac10489d70b66) (w 0xf2c27d8dbf1aca 0xc02c82611f4e 0x1641308fa7011a 0xc8c3d640598006)) (q (w 0xaf2094c89d01fb 0x2474191812912da 0x227402785270abe 0x3e9c0468d648253) (w 0xf2c28688ff0252 0x23602880031232 0x157c48e832304e1 0x250c27980d310a2))) (q (q (w 0x19c404680c51392 0x14400189190796 0x6743fa408d913a 0x17e4211886b02e2) (w 0x24744f883230852 0x154c2ae855f11fe 0x227400183cb0a4e 0x1e82094c0c5011a)) (q (w 0xc48c8129007e 0x15742af89f08253 0x76c0fa88511f4e 0x275c2d98025049a) (w 0xf2c04681290856 0x34e4105408d8006 0x4a600183cb0e7e 0x4de2d58d3912b9))))) (q (q (q (q (w 0x4dc2dd81bd129d 0x4a4435828d0bb2 0x27c409bc5a71212 0x3e9c161855d0abe) (w 0x14400189190796 0x23407c889d009e 0x19cc09b414d8856 0xf2c2ae855f13e2)) (q (w 0x13c02880031232 0x10ac04680f9113a 0x24242ec88ae826f 0x183442885cd0fea) (w 0x2c1c0348041037a 0x35945a689d70b66 0x108447f814d026e 0x24641e5850d0856))) (q (q (w 0x106001808d01f2 0x148c535835b1679 0x5c414687f5094e 0x174c214842310d6) (w 0x23fc4f886cd0252 0x154c2af86750ce2 0x272420589c70a4e 0x3e402080c509f6)) (q (w 0x24641e5889d011a 0xcd2020c0510006 0x1446d488f30aea 0x24642538835009e) (w 0x23fc0d587f50006 0x10402c81a1035e 0x54c39b81ee811b 0x20d43fa808d01a6)))) (q (q (q (w 0x6bc0d081ab11fe 0xc48c804100b2 0x1660af8b708083 0x1be4543808d923a) (w 0x37c0278051023e 0x9b2062c041102e 0x3b9a094c86b00d6 0x206c09bc0ab0282)) (q (w 0x1d4437d86f112d6 0x129c146874d0e9e 0x4fc3698ee68283 0x2aa09fc4a70286) (w 0x370c37e81450de2 0x5047bc813f023e 0x2055c28d094e 0x17644a7413f9e56))) (q (q (w 0x2df40de88871212 0x4fa0a0c89d051a 0x25ac396811f172e 0x2db43a687510df6) (w 0x230405e8141062a 0x2ac3fa806f00d2 0x22fc26f889d0252 0x205c02780511222)) (q (w 0x31400189190082 0xa6c04e846e8157 0x25f40d288390042 0x109c2938d4b106a) (w 0x135459480751b7e 0x31402083cb000a 0x1601b81f50156 0x1fd4253828f026d)))))) (q (q (q (q (q (w 0x1bc40028d9b00de 0x401b8b970dfa 0x244445f84df1e56 0xc48c804f00a2) (w 0x37406a80d3018a 0x1446068041102e 0x19341014001809e 0x17640de858d0d2e)) (q (w 0x24744848a010a76 0xc54441888719e2 0xfc46080f31312 0x1e7415f8cf116d6) (w 0x1bf4380892f0e36 0x144000811f0df2 0x24640208817009e 0x605580c50006))) (q (q (w 0xbf446080f310e9 0x17e41028071039e 0x31405580010122 0x26f448e40018796) (w 0x36a40118af6800b 0x366a000c00111e6 0x32c0018023007e 0x8600088ff0006)) (q (w 0x37c02780510229 0x13546ae891d065a 0x845948041102e 0x447f850d0796) (w 0x2dac0568b0e8003 0x860018887057e 0x36a450c80f31b35 0x17ac5b840418006)))) (q (q (q (w 0x2b3a055c8f300eb 0x44402040bd862a 0x2302065c8f3018b 0x3ec27780d58e86) (w 0x1a846e282e716fa 0x13bc56488c081bb 0x34e41738b7d01f6 0x400183cb01ba)) (q (w 0x2ca406a40dd88da 0x18a46e2869b09d6 0x3740ec81d50b56 0x11b400080030796) (w 0x19cc16c89d681ab 0x24246d4802e81bb 0x16cc2dd85a705be 0x841e580dd01aa))) (q (q (w 0xd3a03ac0cb00ea 0x1cdc479802105be 0x1cdc587402180ea 0x120410440cb80ea) (w 0xfd4709843115e6 0xc1e585eb169a 0x36fc6b280cb09aa 0x1d400083cb0042)) (q (w 0x12ac05584368043 0x23fc2868bdf0e66 0x1d600080030796 0x1603a80050041) (w 0x17e44f885a716e1 0x32e00183cb0157 0x35c36a8aab172d 0x15ac700899d01c6))))) (q (q (q (q (w 0x21ac51488bf1222 0x157454188f30196 0x144002881704c2 0x247403a80031232) (w 0x3d12002c5270042 0x2522065c119172e 0x1fd45ce809f0de6 0x352c773858d106a)) (q (w 0x27c52087f481ab 0x3760d0837902ea 0x20d4494867d07cd 0x15bc28e812101ba) (w 0x2e5c065875f0876 0x24b423a8911117e 0x32c055886a8197 0x1c0401083cb080a))) (q (q (w 0x23cc06a87910f3a 0x14400080751506 0x24bc7b580031232 0x2a0c47980d50f26) (w 0x227440b82610aba 0x1440028323065a 0x1d400189190002 0x162938021123a)) (q (w 0x16a440b832d0a2d 0x19045b140ab834a 0x1fd405586cd1ed2 0x1a443e9896b1dce) (w 0x24cc2ba883506f6 0x2ae48e89190afe 0x2fb474381a11911 0x35c2065c57f06f6)))) (q (q (q (w 0x15d44938aa700a6 0x354065883481ab 0x36fc435866d0eaa 0x366c00880f710fa) (w 0x14ec29588171f4e 0x18341ed83f50156 0x934579847108c6 0x38844f885b3037a)) (q (w 0x22fc1e585a70bd6 0x246400080511222 0x23cc010891d0006 0x2dc403a80050e6e) (w 0x6002873711e6 0x439b8a831b89 0x1402c88f2800b 0x39d2002c0210002))) (q (q (w 0x259c17180519f4a 0x13d40608bb080b3 0x16409c8d3b1996 0x1344399813305c6) (w 0x24ec02840758a0e 0x369c28384d11dde 0x1ff42d8886c80a3 0x342452b84650cbe)) (q (w 0x392c25f8a03122e 0x134408c8fc302ee 0x34c09c87330a0e 0x19fc3e386e70e02) (w 0x4e427a805100ea 0x369a028c50709a2 0x14426885071dde 0x1d635f8ce680a3)))))))) (q (q (q (q (q (q (q (w 0x1b72028c0510765 0x74c173403b8076 0x32e0ea82e68157 0xc8c02889c510c1) (w 0x216a06ac09110aa 0x14ac3818c311f6e 0x1a5411b85270a6e 0xe641c9825b1906)) (q (w 0x215c432818b17ca 0x19ec42f805110c2 0x1ff404888550646 0x3763c9874b01aa) (w 0x5ba02cc0590265 0x37633d885f01ba 0x218c0de860d1945 0x19e42e982cf1906))) (q (q (w 0x24442a83230cfe 0x320a06ec0dd132e 0x4861918399046e 0x1a5416a8fb71079) (w 0x1d040cd83231906 0x21941fc872b0e42 0xc8c1cc825b10ae 0x21840cd81211502)) (q (w 0x5ba094c09110aa 0x272209bc85517ca 0x14242688d0908ca 0x4a442d867b10be) (w 0x1d4c4b5819b026e 0x1ff406e87c70f8a 0x2184048885501aa 0x35633d885f00a2)))) (q (q (q (w 0x2f9a06ec55d18cd 0x164094c67f17e2 0x27e4491885b0776 0x19ec42f805110c2) (w 0x4447da8446826f 0x111422086871aaa 0x4e633d885f01f2 0x19ec42f80f91f69)) (q (w 0x19ec02c885e827f 0x248c09f840080b3 0x4fe06a867b10be 0x257417681d3145d) (w 0x2843bb86ef134a 0x25c24581090222 0x16443484b50c72 0x15742a587871cea))) (q (q (w 0x217c07c813f0a4e 0x215406a82bf0cf6 0x216c02888610122 0x152c02c8f1a812f) (w 0x4fe02888610a4e 0x128c09f8139026d 0x35442d80970fba 0x218404888550336)) (q (w 0x329c4fc409780a2 0x35433d885f012e 0x1ff46c489c4812f 0x1444308091012e) (w 0x1a1c02c40978d1a 0x218c1ad8bed176a 0x24433c88550efe 0x217c02888610cfe))))) (q (q (q (q (w 0x1f444d3868d0cf6 0x3b5455440d5812e 0xbda09bcc310222 0x152c343812f08ca) (w 0x4dc0998059009a 0x218c33f85d30c62 0x269c06a87fd0cf2 0x19ec42f80970fa2)) (q (w 0x34c7da80ac80b3 0x2154099819b1b4a 0x1444308caf1ab6 0x217c02c886d0abe) (w 0x3d3c41f40978cf6 0x11ec27c40d59ab6 0x15438a80d317a2 0x1c043b2816d00ba))) (q (q (w 0x1f1429385390a5a 0x35dc3c38c910f8e 0x219406a88690266 0x19ec42f84d110ae) (w 0x64442d805910da 0x14443080970ffa 0x20fa028c09110aa 0x21b433d885f02d6)) (q (w 0x217c39b805100b2 0x14643580510cf6 0x21aa02cc4ab0b35 0x129403f40978cf2) (w 0x3560738dfa80ff 0x342a099c3231c85 0x35dc09bc7c70dce 0x2154028885d0273)))) (q (q (q (w 0x21b44358a0b0122 0x218c42d8869089a 0x3d40b0413f812e 0x5a40b741418106) (w 0x1c044b5813f10c2 0x35dc1d987c70f8a 0x216c42b886510d2 0x4fe028885d10d6)) (q (w 0x270450541459ab6 0x536028885d0a66 0x201473a41538b22 0x17a4319893b0d7e) (w 0x21ac33d885f136e 0x514436815310c2 0x4fe04b8863027e 0x12ac50d8b411551))) (q (q (w 0x169c047850b0c6a 0x39d20a2c3f10bd6 0x5344368a09061e 0x51443088550b4e) (w 0x4fc2f5809102b6 0x2d3a0a6c09710c6 0x25a40a684d70d0e 0x218c2d3813f02b6)) (q (w 0x192c5054097812e 0x5360738ac2827f 0x21720a9c0e914b1 0x38c208bc051022e) (w 0x126c6ec415b843e 0x5be5b9811e82d7 0x21743fe83291471 0x164404b852700a2)))))) (q (q (q (q (q (w 0x5c6028885d0efa 0xd6c4b3818f0c11 0x151473a8d611dc2 0x5c443680970aaa) (w 0xdf20bac7fd10d6 0x1a0435d86a50c4a 0x21540ba83151ac2 0x5c60b8886d0122)) (q (w 0x21b20bac1d905cd 0xe242938559027e 0x369c04b805110ba 0x288a09fc17110d6) (w 0x4fc2c8417192c6 0x6f42e98a1c827f 0x25cc167867f09c6 0x1f442d386e7134e))) (q (q (w 0x19e434a88630faa 0x21ac028885d0646 0x24442a80970a4e 0x21aa0cec86b005a) (w 0xd6c5dd41ef805a 0x12846a388690407 0x204c52c858d0e96 0x21740ca80e90642)) (q (w 0x3a6048885500a2 0x24442a85271171 0x269c6bb886a8123 0x3d3c43480910f2a) (w 0x1ff42a685611cea 0x25c29381ef01d2 0x21b442d813f10c2 0x267c08b4091833a)))) (q (q (q (w 0xb4028885d0ffa 0x36cc325886c81d3 0x169c2f58c1f061e 0x217433c802d10c6) (w 0x24404b852700a2 0x11dc19183aa805b 0x25e52282e680a3 0xecc07483890059)) (q (w 0x369a016c59110d6 0x2184183885f028a 0xb64358091005a 0x24660186390ffd) (w 0x162074c0d305cd 0x16628586bb05fe 0x2662007c545001d 0x8c56841178aaa))) (q (q (w 0xb42e080ac827f 0x6762858e54828b 0xc540f7cadf0059 0x82e2938e16840b) (w 0x86e1fc8fb71f59 0xea11bc5e908b1 0x4e20b840f0026 0xee48e853311c9)) (q (w 0x9b6586887f1031 0x320a14dc3f11ebd 0x1e043ea84e9191a 0x39c16887390dce) (w 0x73c01642b38646 0x10f42228564839f 0x16fc74886fc85ab 0x19453a8ad9023e))))) (q (q (q (q (w 0xb660cd828d0bb2 0x15b216fc6c5103d 0x1ef449787c70ea6 0x10ba171c7c512d6) (w 0x85c01642f79eae 0x291c64e8ab2842f 0x5ec3f642ff95d6 0x5ee0bf882b101a)) (q (w 0x5fe3618b0314f1 0xb2183ca7b0fad 0x11fc33342138426 0x2f543198a051692) (w 0x1eea19ac5e90d82 0xd3e4db85e915ae 0xd56187866b16a9 0x1b043198ab1069d))) (q (q (w 0x33741f9434f9692 0x19ac1a785e9066a 0x1b0431983730d62 0x1484230800686cf) (w 0x5840ab84830176 0xdae041839d073e 0xdb60cd83ad0731 0xafc17a81e50ddd)) (q (w 0x14345c2439d85f2 0x21478583f6873f 0x23fa1d5c2250692 0x1bbc05543ad9976) (w 0x43c1d640ab9566 0x71c53443b39056 0xe7417a81e51566 0xe761c282bf05f2)))) (q (q (q (w 0x291c03c867b1671 0x366c3d584c905fe 0x1a17fc39d0f96 0x1afc03a8a49074a) (w 0x117c5328510877b 0x35bc5bb85a1096e 0x191405543e7800e 0x1acc35a866d07ce)) (q (w 0x3d40ba40ab81ea 0x122c03781ec87cf 0x53c699817318b6 0x28c13a8ae900fa) (w 0x1f635683e70dde 0x2acc37781d312b9 0xe2407a807d0ca6 0x5dc1de812d0156))) (q (q (w 0xf4c6b28b4c80fb 0x28e07a8d350a22 0x12fc22f807b0069 0x22407a85fd0146) (w 0x1fac33d87f480f7 0xf2401a806f0147 0x2240b082db00f6 0xbbc03e80071ade)) (q (w 0x4b407a839d057e 0x42c08282ff077a 0x66c0c183b3021e 0x281c1c28177032e) (w 0x43c085810505fe 0x66c0c183b3057e 0x20a203dc177032e 0x9aa03ec82d0cfa))))))) (q (q (q (q (q (q (w 0x160c35b859714aa 0x1bbc19b813b0d0e 0x6741ba8159127a 0x22604180f50282) (w 0x2cc60d80250b71 0xdf40508645154a 0x295415b8c7a8157 0x28540ab86b70192)) (q (w 0x1d431480ab0dde 0x2242a38d6f1a66 0xeac342834d06fa 0x44441180f50106) (w 0x1ec09a807d0212 0x5dc0cd81830766 0x19f4405407b8712 0x1ec40787f9021e))) (q (q (w 0xb7203dc183031e 0x60c415407d831e 0x2ae08780898336 0x205a064c88700f5) (w 0x9343114135831e 0x35841be873112ee 0x19e4416413b8d76 0x53e41a88870283)) (q (w 0x45a0abcced1141 0x18ac4b241178d8a 0x16242b886b70e06 0x124c24e896b0f66) (w 0x19fc78d87c50f86 0x1c0c5578c7e82b3 0x5ce0c5831f1c46 0x38220e9c6bf0b35)))) (q (q (q (w 0x299c2c741ed8352 0xb6e2fd802c84d7 0x2d9216ec4c30955 0x43c06742ef93e6) (w 0xbfe35f8eac819f 0x326a19bcccd149d 0x10f47d2434d81ee 0xece2858848873b)) (q (w 0x2b8a14ec3770539 0x1afc7394377857e 0xf263008e4c877b 0x28b213ec5d904f9) (w 0x20c74f43d3833e 0xfbe0d086f287db 0x167a1f9c6bb1bc9 0xc8c37043f7835a))) (q (q (w 0x8f6300823c87f3 0xa4203fc5e100fd 0x66c54941a5834a 0x105e2868a8a8523) (w 0xb2150c2a10059 0xa9401642a38546 0x7260e4802c854b 0xb20e3c1c70059)) (q (w 0xab40164295852a 0xabe157802c855b 0xb220fc5f70059 0x17e401644218bda) (w 0x109e2f8802c8847 0xb2214c5f30059 0xbf401642fb85f6 0xac6158802c85fb))))) (q (q (q (q (w 0xb214cc2990059 0x1cc0164297852e 0x1b6036802c80e7 0xb2033c0670059) (w 0x734016406b80d6 0xbe617c802c839b 0xb20f2c1e50059 0x7ac01641e783ce)) (q (w 0x72e0e5802c83d7 0xb20e8c1d10059 0x7a4016407180e2 0x83e107802c83d3) (w 0xb2106c20d0059 0x7d40f9402d842a 0x76e0fa81da83e7 0x17f210ac1f5056d))) (q (q (w 0x7d403c42b783ea 0x18e324806280f3 0x2da2074c1bd01d1 0x10ae3b681f58a56) (w 0x3dc41da8bd51b35 0x16dc12681da876b 0x7ac2e6442d8b66 0xed61da88c0885f)) (q (w 0xb5a218cb5305e9 0x3dba221c7cd13ee 0x110e4978443037a 0xee61dc89b31b35) (w 0xee2223c1e515f9 0x245a1dccd9b084e 0xea2231c7331ef6 0x299c17143a985f6)))) (q (q (q (w 0x163423b87bd125e 0x2c62171c7c512d6 0x66c5fc44659702 0x246c4d48d7688db) (w 0x9a2237c91d113e 0x4241da447b9c22 0x1a2a012c02508ff 0x25a45f4447b88f6)) (q (w 0x7ec0f5847b131e 0x1ef408f83990cfe 0x1ce44cb86ff0e96 0x63c33c8d151216) (w 0x3da20fdc0df0642 0x2eaa23dc3870c82 0x24aa242c5bb079e 0xa6411644899a42))) (q (q (w 0x128479e4299854a 0x122e47f8919128e 0x39f224acf5d1301 0xf3c75e44ab8a66) (w 0xbec58c44ad83a2 0x2e3c76844b783d6 0x18641e885ba8973 0x1356268877289a7)) (q (w 0x19a2275ce63085d 0x13be15786cb083e 0x13fe3fa8ec115cd 0x153c1e884d5161d) (w 0x13fe27f88d48a2f 0x13ba28ecddd1069 0x3de2277c4bd0c32 0x147e3fa84ff1a7a)))))) (q (q (q (q (q (w 0x13aa290c1e905e9 0x148e21e84eb8842 0x153c26a85a70a1a 0x24722a6c3d10a2e) (w 0x221c032815f01fa 0xf4426a88f30a9a 0x246428688d50a9e 0x3f62208517073a)) (q (w 0xf605d803d016d 0x8b205bc8870a2d 0x1a243208afd0486 0xdcc2d38af90d6a) (w 0x374440b81af0487 0x2dc0af891d00ca 0x1b0c28b850d11aa 0x153c1e884d511e6))) (q (q (w 0x10f427580fd113a 0x153c1e884d50a1a 0x148a05bc5170b4e 0x3dc75b40fd8b4e) (w 0x12fc04384730376 0x4d463a81970fea 0x5dc220839d113a 0x1354479815f016e)) (q (w 0xe7628b854f07a2 0x2dd4188833302b9 0x205c07883b5007a 0x13b475b883502f2) (w 0x205a053c0a702ee 0x42c41a893d02f2 0x372c27c8ab7076e 0x7b441a40f182ee)))) (q (q (q (w 0x29c3fa818102bb 0x2dc22085a701e2 0xe7428b854f07a2 0x16e412581da814f) (w 0x3f42d380a708e2 0xf4426a850d0a2e 0x7b434240a78a9e 0x5e40ae40f181ee)) (q (w 0x3f4078881681fb 0x153c05b8177014e 0x90c40b40a7873a 0x165c76687f5031a) (w 0x5dc220839d014e 0x29e28b83d1016e 0x11cc125802b03b5 0x29c44340b78b72))) (q (q (w 0x186405b40a78a2e 0x3d0416840b7897a 0x1c2c390831d19f6 0x3f61b983a881e3) (w 0x2a620aeced519a9 0x2a0c0ae8af50a96 0x2d626080b482f3 0x25320c6c2b1042d)) (q (w 0x76e21085a703a2 0x2d7c21483f11109 0x23f2121c8cb11fe 0xc46465824b8006) (w 0x134405680231391 0x23fa125c24b0c92 0x118439b433396de 0xccc57a87bb1842))))) (q (q (q (q (w 0x2c82125ca830496 0x9c09f43339996 0x4fe1528216804f 0xb21cec1cf1401) (w 0x2bb21d4c1eb084e 0x31c2220c1eb0842 0x11c6151808500ce 0x11ce17a8ebf041d)) (q (w 0x23da0c6c06d0319 0xd3e47e8893069e 0xc42260c0031195 0xc4647b85d50bb6) (w 0x11921b3c36716bd 0xdcc67882bf0af2 0x255c02481f288cb 0xa741578c490552))) (q (q (w 0xdda024c3730746 0xa7619e883903ca 0x1a8c391846107f5 0xaa6340861d1e42) (w 0x240433c8de511ed 0x1a0466f888a867b 0x1221bbcf31018e 0xdcc6f143fb85f6)) (q (w 0x13ae7528be889ab 0x199a276c88717d1 0x10c228bc63912aa 0x9a2218c63b03ca) (w 0x190c18945238006 0x17a430b86371302 0x79c764454d957e 0xd043524561884e)))) (q (q (q (w 0x156e4f4855a8acb 0x1c005800d0769 0x2e2aa8545000f 0x37a2006cf4f1ab6) (w 0xa642d98d0f0f6e 0x260449c830b0cd6 0x223a185c41f0c2e 0x2c76845459aa6)) (q (w 0xa94334455593d2 0x20622b4c41f0c36 0x34246a6415382a6 0x300c31c8e468ad7) (w 0x334c2ab85471cc2 0x15ce17c839c8adb 0x1164132ca2b04c9 0x8c03b44598c66))) (q (q (w 0x1904150822c80ef 0x1acc35a83a70d12 0x75c1ea8b368b23 0x190450981d78c4e) (w 0x19ac3368a03015a 0x2be42038c4d0d6a 0xe9450143d586e6 0x39c425b43a5989a)) (q (w 0x6bc578459786e6 0x1acc34380068b53 0x12c477a45ab80ea 0x12f431086648b6f) (w 0x170608883b48b7f 0x2c6c08483bd03ae 0x101c1b98075000e 0x153c1e880b68b93))))))))) (q (q (q (q (q (q (q (q (w 0x3bf400340b78cd6 0xf462838b0910f2 0x34322a7c29d03dd 0x150c16e45cf8c36) (w 0x181450145438b3e 0x150c2d145ed880e 0x19bc13745438a1a 0xbec58d86b507e2)) (q (w 0x20ba137c3731ece 0x132c05845f18bea 0x36344ac82770172 0x72c2da40b18c56) (w 0x93410b45f38c4a 0x33e40be424d848e 0x188a118c18b0462 0x73417245f7838e))) (q (q (w 0x7a4033820c8bf3 0x23740b4882c8bf7 0x25ac33c88b1119a 0x19fc3e387c50e02) (w 0x61407245fd9726 0x180e30188ce8c03 0xd2e17c834b0bed 0x24345af810f0bf9)) (q (w 0x20da2fbca9b09fa 0x17f646188d702d2 0x3cc2302c9790875 0xb8c514461999b6) (w 0x187633f83230a66 0x188e2c4820505c5 0x1c343d146278a66 0x219c78d41c38386)))) (q (q (q (w 0x185c7988527062a 0x66c35c841f1ab6 0x160c15480068c6b 0x17da154c6b91e9e) (w 0x18745f446358c6a 0x19fc3de89631a22 0x18de31a8a9b0156 0x188a322c10f0bf9)) (q (w 0x333c29987c512d6 0x32433f87bd12c6 0x1c0433d890d0c8a 0x19fc3e2896b0f8e) (w 0x19161dd8d748c47 0x263c454819b0c4d 0x25ac31a86370c46 0x188e33d867f0f8a))) (q (q (w 0x11842b4869916b5 0x356c7988f4f000e 0x11862c185d30d72 0x118447585db1191) (w 0x11867178269149e 0x117412d83050791 0xe4c1cc8147046a 0xf643a98705136a)) (q (w 0x34c3778dd90fe2 0x11cc1ce831503ca 0xbe406482bf03de 0x9a429981cf0ba6) (w 0x145423086490552 0x16542fb86231536 0xaa62478f62846b 0xcf211ac2351115))))) (q (q (q (q (w 0x2d7a19ec9010d72 0x12042d04235846a 0x1aec70a89910ab2 0x1f43128bdc88bb) (w 0x35846a48dd506b6 0x2062230c6bb0d02 0x1714230448183f6 0x8d433c890b08c3)) (q (w 0x2e4c33f87c70ea6 0x2e4c33f87bd0266 0x88611083608267 0x12e2099c1331115) (w 0x242c2e286bb12a2 0x19fc3de89630cf2 0x280a1b0c2351726 0xf405c80870136))) (q (q (w 0x15cc08882728137 0x6b40d187da8973 0x2b5425c8b308a2b 0x2a6c1b08133040a) (w 0x5f441641338b2a 0x35846a4880f06b6 0x1d4c33c890b0b8a 0x2a0bec67f0f8e)) (q (w 0x5f411a42058d3e 0x9a4102830a82fb 0x5f411a81330d7e 0x9a616f898e82fb) (w 0x3d3c30f800b0d55 0xc344d5400b8d7e 0x2c31d8007045a 0x35844c88f4f022e)))) (q (q (q (w 0x45e2ab80068017 0xb5c0e1c1c30e11 0x1b9c1918acb01ce 0x19fc3de892f0f8e) (w 0x4cc32483bd045e 0xef20bec23502fa 0x8d40be82df85d6 0x22f45f4417d8266)) (q (w 0xc3635f85aa85d7 0xbae0be82eb0265 0x9521b0c09f000d 0x1a1c00386210116) (w 0x1d45ad86b3038e 0x203c1ad83490d7e 0x22e1528ad50c12 0xba430380ef0769))) (q (q (w 0x19e4045831516ba 0xbe406483bd038e 0x5f409982350222 0x8d416f82eb0d1a) (w 0x135c292408b8266 0x82c17f41338d0e 0x4cc00384b10c72 0x4ce35f81a31492)) (q (w 0x1c22045c08b1535 0x60c3048fc90f3e 0x22c2ca417d8646 0x2e34485408b9116) (w 0xb7e04582358cf2 0x25ac3e3870102d1 0x61443b41698f8a 0x241c466882d0a66)))))) (q (q (q (q (q (w 0x2e4c087867911ee 0x31c1fd42df85be 0x31e36086791216 0xdcc1fd843115f9) (w 0xfec18a89ac85d7 0xa7423242ff8d82 0xb7c06386c105fe 0x22c16f83670116)) (q (w 0xb7e0878836818f 0xbfe33c8d531215 0x203c1fdc2fb1aad 0x153c17f8ac50cf2) (w 0x16aa17fc08b018e 0xbfc361837309de 0x164a045c08b018e 0x22c2ca40c781a6))) (q (q (w 0x2f4c1bb408b9536 0x10c62498c7e85ff 0xd740b986050731 0x10c43b48da106be) (w 0x34443e387531b92 0x25ac1b187bd12c6 0x1c0459741738f8a 0x7c3ad8afe88cb)) (q (w 0x7e27384e90a62 0x294400f84650f05 0x2cba00fc0e70336 0x66c00f87390dfe) (w 0x242c30c880e803f 0x7c44544ef84a6 0x7e045840516be 0x15642938a3709cd)))) (q (q (q (w 0x4dc5f4405980b2 0x19fc3de896300b2 0x4dc2b6848080b3 0x1afc66982050cfe) (w 0xc8c4af405980b2 0xf3c0e8878f0b76 0x4241a883b51c2a 0x22c07385d30222)) (q (w 0x130c2b483bc8adb 0x7c02c856d0d7e 0x7e2ca888b0116 0x263a02cc25b1831) (w 0x15b618a83231e62 0x12b22b9c3cf1cf5 0x7c54d44ad8846 0xcfc0f28722803f))) (q (q (w 0xd2c1be80ad05ea 0xba21a5c2bf05f2 0x32d418a81c7158e 0x333c299858905c6) (w 0x1f144b587bd12c6 0x19fc06482f9057e 0x23dc1a5890b0d9a 0xb8e00f86490cf2)) (q (w 0x56a09fc1c7027d 0x311c1b1815b88ee 0x1d4c611896b17ca 0x3c6c3e387bd0f8a) (w 0x242c41685330cfe 0x22c43a2810f0192 0xb8c33c88f7120e 0x243400f808b080a))))) (q (q (q (q (w 0xb8e54d888b0cf6 0x2c1c1a884031835 0xbe417a81e50846 0x3afc10b42e9857e) (w 0xbe421181ef05d2 0x4241da81cd00e2 0xba632481cd8222 0xd46297868f089d)) (q (w 0x16d41dd8673012d 0xba404540978b76 0xd2a174c01f05c6 0x113e00f808b0e8a) (w 0x246c62e84b91029 0x24400345ab9136 0x334c28585570a8e 0x6341da40918d7e))) (q (q (w 0xbe408481b3038e 0x244088810f077a 0xb6c0c6c6bf0766 0x22c174844f0b56) (w 0x1bba0e3c2e3003e 0x73c0f7847303ca 0xb8e17c82bf0846 0x12e20e3c1c71535)) (q (w 0x2d740b542e98c92 0x254429a834b0f1e 0x3d4447b82e91d1e 0x71c00f86490baa) (w 0x22c00f82e285d3 0x2544299816a889f 0x19e447b880f16ba 0x32143a2844f17d2)))) (q (q (q (w 0x5ae045801f05d2 0x114c3ba80a90239 0x1e4c6238b9f0aee 0x1c140a381271982) (w 0x34c2e18dd90e02 0x20844008a7f062a 0xbe417181ef073a 0x224c44f8533021e)) (q (w 0x1d140b58889112e 0x22c20282e9190a 0x6340e640a9803e 0x22c0e385d3003e) (w 0x83200fca9b0152 0x1652054c2f31d7e 0x61441b401f803e 0x28540508a02824f))) (q (q (w 0x108c2d9416b8d0e 0x71e1568ed6831b 0x26b477383150fde 0x25ac33c890b0a66) (w 0xdcc3ef867f0f8a 0xb20e6cb8d05f6 0xab403981c7088e 0x7345af407385f6)) (q (w 0x9b452c41cd880a 0x2402171c67f0f7a 0x2e34171880d158a 0x22c00f81cd146e) (w 0xb8e52d8ee6839b 0x1cc3c787ef0a66 0x1f7c2ea8373171a 0x1ce21180e7080a))))))) (q (q (q (q (q (q (w 0x2e347478ac50f1d 0x7342ea88f700e6 0x22c202801f0fbe 0x3d9c1f5826e80e7) (w 0x7c04580730d86 0x73616684e680e7 0x5a039c0731535 0x1cc2a740178cf6)) (q (w 0x16ea039c595003e 0x72c30d8217056a 0x2b9400384d7185a 0x1b0416d82af1a86) (w 0x1cc04582fb1536 0x66c072401f803e 0x17cc2818a1280e7 0x10845768ded0b4e))) (q (q (w 0x1a2c039408b83d6 0x39600f808b1c5e 0x232c47e81391201 0x39600f808b01ca) (w 0x224c6bb81691735 0x394444888d1136 0x36f2072c4fd121a 0x108457681398096)) (q (w 0x202a137c1eb0b4e 0x149c29a88291d32 0x1a043c38d7702d2 0xb2c45488ed11e2) (w 0x5a67178a4f131e 0x39600f80e504dd 0x369215ac6bb0aa9 0x178407382e98306)))) (q (q (q (w 0x4de6bb813705be 0x246c15981d10159 0x320a09bc421026e 0x1e043ea84e913da) (w 0xc8c16887390dce 0x22c073813711ae 0xa7c00f85a70842 0x7a072c01f01ca)) (q (w 0x2832072c0e504de 0x7ac4b4413783a2 0xeda159c01f01ca 0x284c00384db026e) (w 0x38bc4c785f31412 0x3f2c66e867b11d2 0x39421485a71bda 0xacc1cd82b3003e))) (q (q (w 0x136421a83b6826f 0x23c1f8829b1436 0x3c76842b38a16 0x18340c6400f8d76) (w 0x1f542748c830776 0xb4439c86e70f02 0x3374007898f0646 0x7c21482b30b4e)) (q (w 0x10a415988f101ce 0x4dc33d801f01ca 0x10a409b82b301fe 0x356a007c01f01ca) (w 0x7ac70840e58626 0x3e007801f01ff 0x116418784bd000d 0x24ec35f8cdf0cd6))))) (q (q (q (q (w 0xa840e4820e826f 0x108449a86411426 0x42474d86730772 0xbec0f584b70222) (w 0x636007801f06e6 0x72625b8673085d 0x3a6c33983451425 0xbec0f584b70206)) (q (w 0xee2081c6bd06e6 0x28541168afd0592 0xa8414a81d107ea 0x169c01682130b9a) (w 0x7ac09c81c88593 0x108409cc4b70ce6 0xbce007801f05a3 0x284c03882a10059))) (q (q (w 0x24d41fa86410772 0x72474d8673058e 0xdcc17d81eb096e 0x3c00f82f30852) (w 0xd54003402d831a 0x63631986c11562 0xbce25b866f1635 0x7a189c4290565)) (q (w 0xb60168345910e 0xd5603580710771 0x67c04282a30175 0x109c56b818c8177) (w 0x63615786c10c66 0xb4473808b003d 0x15dc29b86048547 0x3c6c5fc835d0a32)))) (q (q (q (w 0x12842f08ea91922 0x25a4463439b8316 0x43c413839b076f 0x229446f801f03d6) (w 0xa8c191802d11c6 0x3894016888f11b6 0xf0c1f442a3805a 0x12843b687590eba)) (q (w 0xedc5128a330a56 0x1f143b2896b0862 0x229446f85bd0cfe 0xe6e0c284fd03d6) (w 0x209c1cd85e1076d 0x238c056810f0022 0xb24089439b83d6 0xb442148fcb06aa))) (q (q (w 0x239c4de88090736 0x12dc0818673058e 0x7c1b982fb03d6 0xa8c01688db005a) (w 0x2362151c01f01fe 0xb400f867b0116 0x36b43868f428117 0xc8c0c181210c12)) (q (w 0x1f1c37387530bc2 0xb266bb87bd125e 0xb241aac10f104d 0xbcc189829f118e) (w 0x7c47182a311be 0x3894016808b11ce 0x4dc712408b805a 0x7c151808b084e)))))) (q (q (q (q (q (w 0x9d200fc345005a 0x79c1c3809d052e 0x5cc33f402d8c82 0x3214045c18b0bc6) (w 0xce019890d003e 0xcc0b9c10f0281 0x58c0448bea8067 0x2a6c0198b5e83cf)) (q (w 0x246c2ee861c8067 0x62c04588bb120e 0x43c50888368547 0xa8c2f1867f0f7a) (w 0x20ca189c4fd121a 0xa8c1898345821e 0x7c54d84fd121a 0x292a019cb5f0066))) (q (q (w 0x2e3444a42a387ca 0xce01983138cf2 0x27321c3cb8d1121 0x2a746c680ad00de) (w 0xdcc3438aad0d6e 0x1a423f439b8356 0x444052406980de 0xe6c00380870976)) (q (w 0x5ac701439b8356 0x2e2c05982a71b1a 0x10f425780ad0106 0x5ae0d580690736) (w 0xcc33c8ce11215 0xce00f85e30cfe 0x3212153c0db09cd 0x3cfa019cb5f0066)))) (q (q (q (w 0x2c121cdc1b1153a 0x1d4c23043b78bfe 0xcc2f1867f0f8e 0xee600f8679120e) (w 0x60c1e1c10f1059 0xee4485832316da 0x178c33f87c70ea6 0xee633c801f120e)) (q (w 0x3634364839b0fdd 0x1ad4344882d015a 0x2c6c2038373021e 0x1c041dc88950d86) (w 0x241c2f1867f0f8e 0xce33c801f0066 0x194472c860d0f69 0x2644529862b06b6))) (q (q (w 0x2a6a1dcc6bb051a 0x2d6470a40338066 0x18344a343e58d76 0x2e347b4862b0ca2) (w 0xec66d983b087eb 0x3da41fa863f1b65 0x20941c283f5971a 0x178c300442f900e)) (q (w 0xd6c1fa4435803e 0x1fe42368e33062a 0x94c3e187b30ea6 0x43c33f87c70dce) (w 0x7c2f1828d0066 0x2e6a1fac43505be 0xfd416f8f3b170e 0x4c449b43f5886a))))) (q (q (q (q (w 0xe041da8a030106 0x1a60d580690212 0x178c1c0cce10cfd 0x79a1fac3f5003e) (w 0x20aa21ac28d0e26 0x224c21a843d821e 0x1b9c3808753171a 0x1ef44b18d110f8e)) (q (w 0x243400f85e30cfe 0x111e1fa8a6f09fa 0x1fb2227c5ff1195 0x7c402380691c3e) (w 0x17ac31f864103ba 0x113c1f8878b12d2 0xcc21a889302c6 0x344438f87010ea6))) (q (q (w 0x13f448687bd12c6 0x178c33f87c70dce 0x111c4808ac5101a 0x10f41fa801f14de) (w 0xbc44ec406987ea 0x169c50481f1800e 0x164c2e988470c62 0xd140c28d6911a6)) (q (w 0xcc00f891b1572 0x3f02178c06911fa 0x2ae46918b051ee6 0x1a447e82f10d1a) (w 0x17ac1594069803e 0x1a415a803285e3 0xba62f182e887eb 0x19b414d85ff11ad)))) (q (q (q (w 0x1c04174889f1636 0xfd43d4867f0f8e 0x7c2f180690066 0xba60c18b6c8537) (w 0x178c33f87c70ea6 0xa6e14d801f0646 0xcc14f86c307a9 0xb7a14dc29b00d2)) (q (w 0x1f1a16fc29b07ea 0x178c191867f0b0e 0x17fc41243d5803e 0x1f1c38088810766) (w 0x1b0c2bf867f158a 0xb7c1ea829f021e 0x7c2f180690066 0xacc5b0429b8536))) (q (q (w 0xeda14fc01f0ba6 0x1b9c3808ab91c1a 0x246c14f867f0f8e 0x7c034829b056a) (w 0x17ac50440698066 0x2d1c1d8429b8b4e 0x357c60c816904ae 0x34143898e331052)) (q (w 0xe1c146808b04a6 0x1d4c47680330d02 0x23a474b87eb0dce 0x178c33f87c70e02) (w 0x7c33d806901ce 0xcc6da898e8067 0x19fc3de896301ce 0x7c33d85e311d2)))))))) (q (q (q (q (q (q (w 0xfe44c7403380d2 0x1f0c3a987b30772 0x39c33f87c70f7a 0x19ec01980171122) (w 0x2e94034801f0bc6 0x183c197401780d2 0x1944019c23f0c2a 0xd6c18186b70c56)) (q (w 0xa345b68dc9072e 0x1ecc3e387530192 0x19fc3e2896b0f86 0x1a0400b801f0bc6) (w 0x100c12b867680d3 0x194430686a905aa 0xc641ad86b70c56 0x2db41928397062a))) (q (q (w 0x1a409e81951e56 0x25ac3e38753051a 0x19fc3e187b30f8a 0x1a6340801f0bc6) (w 0x256432884510065 0xd6c18186b70c56 0xa342f18b6d072e 0x1f1c3a980c90067)) (q (w 0x178c33f87c30f66 0x23dc00b8681003e 0x18345c8406980d2 0xd6c35b862b0ca2) (w 0x3845b68397062a 0x1d4c1468069031e 0x1ecc3de89630f8e 0x7c2f1867f0f86)))) (q (q (q (w 0x1e945bf40698d02 0x124c11f884b0c2a 0x22e4ac8dd70ca2 0x22a0b4c3631965) (w 0x3b46e4835b1d12 0x1b340cd846d1c66 0x1a4480890b1186 0x1c044b1896b0f66)) (q (w 0x1ef43e287c30ea6 0xe24146867f0f8e 0x5a2034c01f0bc6 0xc4a045cdc90862) (w 0x562034cbe900d2 0xe5c1ad830306be 0x56633f87c70ea6 0x1a40b4c017110d))) (q (q (w 0xd8c1af8d2a80d3 0x7f40748cc6831f 0x63c2be8c1904be 0x11dc359866f0d22) (w 0x162478d831506b6 0x213c6818b6d072e 0x1c7c3a9828d09fa 0x333c3e2896b0f8e)) (q (w 0x24bc5e18bc112c6 0x14cc2f1867f0f7a 0x1a341c486cd0192 0x3a600b801f00d2) (w 0x38e40f080531b8d 0x22c06c857d180a 0x13f448684e701da 0x3c6c24e84930942))))) (q (q (q (q (w 0x24bc3e3871f0e02 0x16243de8963199e 0x178c33f87c512d6 0x22c41640d98a66) (w 0x25ac66780d9021e 0x1ef43e2870112c6 0x13f4486867f0f8e 0x281c05640d98bc6)) (q (w 0x43c3fc82bf19e2 0x36400b81850322 0x7c03480e91116 0x5a45af8017110e) (w 0x3664438b5e80d3 0x1a03cc0790149 0x3a633686871dde 0x1cea0b4c2b507c9))) (q (q (w 0xd941cb83030472 0x11bc56e8f7d01da 0x1d4c48588d70306 0x19fc3e3871f0e02) (w 0x63e14683890bc6 0x2db41cb83271b59 0x78614681831876 0x1d4c27e890d031e)) (q (w 0x178c33f87c70e02 0xa7e0bf889e847f 0x222a065c3490195 0x7c28586f7047e) (w 0x1a40bf806908ba 0x28455242b3802e 0x1c16085bb045a 0x76469983ab0c52)))) (q (q (q (w 0x2b43f080f50d0a 0x1c0415b81630d92 0xad62f1867f0f8e 0x1b0c5bb8b59000d) (w 0x55c2c1823f056a 0x1a422e801f002e 0x1f047af423f8566 0xca15ac66d0d0e)) (q (w 0x1f1c3e187530f66 0x227c48581830cfe 0x395216ac01f0bc6 0x78436487e31a4a) (w 0x1ef43a9870112c6 0x24342f1867f0f8e 0xad416a888b09fa 0xacc11f83b30d86))) (q (q (w 0x1a400f801708ba 0x8fe00b8887027a 0x55c1468995031d 0x178c33f87c70ea6) (w 0x223407080ea831f 0x7c0c780eb9002 0x784075418f80d2 0x55c27e890d031e)) (q (w 0x19fc3e387010ea6 0x5fc075c01f0bc6 0x5fe11f8069002e 0x20640c180e11b49) (w 0x63e00f85e3053e 0x1d4c62e880303c1 0x178c33f87c70e02 0x1ef44b1818f04a2)))))) (q (q (q (w 0xecc0b486c30cfe 0x178c00b817f0a16 0x13f44868069003e 0x5cc00b8887047e) (w 0x3d620b4c017110e 0x38640c889f01c2 0x235c4038c5d1119 0x63e57d811c82ff)) (q (w 0x1f1c3808177035a 0x19fa11fc5e30cfe 0x5fa14fc5e31d1a 0x8fc075829f11de) (w 0x7c034816902ee 0x63a075c017110e 0x1f1c38080eb0362 0x7c03485e30cfe))) (q (q (w 0x4ea075c16902ee 0x8e46d6413b8f92 0x2db41cb8c8710b2 0x230c44f87f7029e) (w 0x1c046a781e0829f 0x178c33f87c70ea6 0x14547288c1882ff 0xe5c18d832702fe)) (q (w 0x1c7c3a9817716da 0x5fe2f1867f0f8e 0x5fc74e86c90fc1 0x6b42cc8031029e) (w 0x1c043a981770346 0x178c33f87c70e3e 0x18c4fd121a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,138552760934520),(1,16174981321),(2,14295834744),(3,14631420108),(5,1139543211977138364),(6,16980517089),(7,7822284244907463188520),(9,8296317647994327530687072294838290),(11,1080980466922332213),(14,34155733401252737667211269),(15,14228070440),(16,117111478222900),(18,118208574070918),(19,972895731307323525),(22,1040427731861512232),(23,14362280039),(24,2676402520990140615303856674565514050251685929),(25,4103772719500183645960924578829532823105568796),(28,130302598054029),(29,1135023662383767645),(30,7674638256168252833927),(32,968391031362994228),(33,1878069770600489020),(34,8707908162163903733966),(35,113260906135695),(36,9445818459706277462200),(38,16175128711),(40,63144820480370397701593152072028954656),(44,3910993502292075184158),(45,1261037035473600517),(49,911223011752229737491532685329),(51,79723788034088),(52,72543814286613248599793749),(53,110510113611816),(54,79723788017704),(56,110510113595432),(57,4464580493530976755765),(58,132506252337342),(59,900801848755167366),(60,34564106562010543516367238040686460969),(61,126448199696417),(62,86871888109601),(63,544741980111174542949620391953),(68,123155906043937),(69,58491711169031809867253138237641981983),(70,68177774698549),(71,1040455223679312073),(72,1085491219684466845),(75,841870561897551867150017929268),(77,4868318109604165922084120947654791),(81,14362476560),(82,515045321926098099812703469702),(83,1013429227465842808),(84,7047507517652698464296),(85,123159731249185),(86,16107888772),(87,869295895099056180),(88,33617214073382753418512698437070616409984692183120),(90,72845344589564887233036424),(91,75868987524888536621162537),(93,62870525909568882736169000),(94,851216066922414100),(95,517249969179152949876126366038117977702416),(97,76472860080309007312625748),(98,118211795820596),(99,671102871911800863),(100,4362502177),(101,801735851965055028),(102,131954751193220),(103,10671390806),(104,127008761307271),(106,10330559527382212321297),(108,123153423269940),(110,64382863906313925882445969),(112,623979813995115824626876882985),(114,1139543212379766984),(116,1130530514560278732),(117,72543482231702525875986517),(118,1261054627659644933),(119,86321663205428),(120,973113962778582651645198696488),(121,117107988783156),(122,86321663090740),(124,117108525670452),(125,117107988668468),(126,1153027619291398184),(127,16175128616),(128,116558702747701),(129,139103724642344),(131,1085494518890438832),(138,270245116848013320),(139,1013431426824650909),(144,114859759342582636816474144),(147,1134993975838253089),(148,4464580493530171473937),(150,72544035665544439613612189),(151,1126020867819806867),(152,986394433817002141),(153,940907275939523994187988181117),(154,85769960562721),(155,1085495069049102551),(156,8560329699376322060328),(157,16980385844),(159,72846340749789057327202344),(160,126454441386014),(162,1080990918592077864),(165,1153060607929049304),(166,12544848947193070657589),(169,126039814556467958842564661),(171,109959283499049),(172,22837312432205113428451760998032917396262352060447),(173,239463847490822808757646063772642591097354346541039647),(174,7969952819826344042629),(175,139103723774005),(178,1261060126694170644),(180,72543482231680535643430997),(181,594280740024615654462810464401),(182,25300303880),(183,202862042972168),(184,229254349103157),(185,126458266591262),(186,846774596413726772),(188,8080646800016091455645),(189,1008893188419747873),(190,63140865400599303762923218637563461663),(195,11806208975237504294929),(196,14362288180),(198,1085494518219284520),(201,12987016787981905403921),(206,8302025743298309890193),(210,544751954929949145337651363976),(211,940933566386292390880713711624),(220,8121049174),(221,5111761502976050173704969630416949),(224,71334740861516989435453585),(225,7707625168249777370822851594330116),(226,1315079681447600132),(227,58337681405931762861875240),(228,1044962120432099368),(229,11611185192),(230,12544200348021551439909),(231,11073388584),(232,11074052136),(233,1085491220020134096),(234,11611185204),(235,138002468020357),(236,11074052148),(237,127007888285736),(241,262470492369517729969126883367),(242,11745419304),(243,435607957182175925487082736131202659721247),(244,11208286248),(245,15503515688),(246,1013430876397641887),(247,12616892456),(248,9335070433024144933031),(249,1035923583015108649),(250,12987070831177366765599),(253,9297717526028223946781),(257,16980516927),(258,139104395993309),(259,139101173907520),(260,117112150016204),(261,940911810001746966939828617341),(262,6789194543930004275240),(263,8560118009300832780328),(264,119687567144357779625836585),(265,8560118003803140194344),(266,8855301943827497320489),(267,8560118009300698333224),(268,8782540869556344792471200375939080),(269,3925101313739088668212658934113614508121653279),(270,174826644299806),(271,152464114477142015958780081212701322723377),(272,3910998008641085620268),(275,990910679572783237),(277,1139534415213011077),(278,12483674284),(280,3568538477255184797662616179262165912287084548),(281,10367633169960086642720),(282,126456790220921),(283,1085494518890496176),(286,309519165997400627436425879556),(288,1207024624592855044),(289,554662427527168846319212625960),(292,68312426258419626032734356),(293,8265114240753186971744),(294,8744801627218558124072),(296,12544650747021246505024),(297,1387155418836803613),(300,49183545467200383874201322732220628996),(302,544992731664121864),(304,1080985420899664029),(305,124825649438156246720233486),(306,633901169101698146527235145905),(307,5679337159514505195041872379379730),(308,1085491219616727126),(309,14020088499305101885472),(310,1135023664799686749),(311,127007955943464),(312,34154552751087973879250964),(313,1080950232232017972),(318,13577312601638340780073),(319,544975691448655903),(322,111225787599515054718165033),(323,1139543211977146573),(328,436884902143983636),(330,106114751782952),(331,97318524297256),(332,132503634845736),(333,139103724740809),(334,106115556081704),(335,544997682218082336),(336,106114751766568),(337,99136086636484343516962823),(338,132503030833192),(339,1531274456545533971),(340,12986944727638216351775),(342,106114751537192),(343,132504104607784),(344,132503030603816),(347,1080992019110232105),(348,446499651663900788226638423720145010892808),(349,1711436583582441549),(350,905298849701363728),(351,1466420),(352,842263300809064500),(353,12013690932),(356,2535600816102031307675343092252703),(357,8523359642333554999349),(360,1040449175090110504),(364,34155954870281758744846356),(365,132506789158952),(366,123709689569481),(368,1261037035473575953),(369,4169401060405452898321),(370,828760198978109492),(371,846774597487591476),(372,11806425149670160670751),(373,77380144821913824701685800),(375,671110017394835484),(376,127008694264009),(377,127008694083624),(379,596752993362621062023832731781),(380,12415565864),(381,12953526312),(382,106115287646248),(383,9335137936985071419456),(387,68010121106633660036661368),(388,1139534415213011064),(389,633901773564549400448321781800),(390,132506252312766),(391,1044962122311327951),(392,8486511197329034125408),(402,11806208965891655467037),(408,8053776436),(409,66498890031626626956173365),(410,1085494518152233153),(411,1531277205459083317),(412,9445818456959310078097),(414,1085490663821090912),(415,846777896961876020),(416,139101174472756),(418,131955824656414),(421,1139542661548900392),(422,8043753310768690602117),(423,8265109680521260826688),(424,4103507276490550193378779082299520044358828076),(425,5111711971772292256281481385705525),(426,118211727753246),(428,1153045213624377377),(432,981896879624298639),(433,12986944727088862855199),(434,153937332404243),(435,1085490668451602528),(436,132506386555070),(437,5213057168912366278167256118657157),(438,3578997148810605887529),(439,9445602263833278537780),(442,1085491220019650705),(443,1153060609001988160),(445,12819202207),(446,1564844),(447,139104396050663),(448,4612231011163414634549),(451,139102582915136),(461,68010121003036020837564549),(462,101165002293288),(463,1013427027636887685),(466,1153053461505999038),(468,8892371076208808493096),(470,15034138720),(471,129660688737417497971785757),(473,1153045214095024288),(474,9798992004),(478,16175079596),(479,262470492295739760873408970758),(480,1013416027151532104),(481,126458266435614),(484,4132561606655657492524),(488,9445818456958974992544),(489,544757999522153730336105742449),(492,8486403079601895841820),(494,436896997912944672),(499,846774597017706548),(500,6653437518339196800118881595760708),(502,547233879785268492816664821893),(503,7121240437007643189390),(505,139104396042465),(507,9445746396616224645265),(508,1878069768452743188),(509,1080987618580340776),(510,963883583378350214),(511,1035941177416278150),(512,14430019716),(515,15101288641),(516,2398355985746635161608),(517,1130522268021588116),(520,12101951365465422479368),(523,70125999563390690931212341),(525,562996687028002848),(526,1085495066699866164),(527,16175145000),(528,15638257704),(529,15638011944),(530,1139543211977121980),(531,132506789404712),(532,128108608430120),(533,65803925509050871031312208170699718687),(534,8560307171478016008233),(535,33617359029587839488746353848877001569500427173916),(536,12987016787981033013279),(537,117655865262144),(540,7707625168250736745645267675873284),(541,15053020595190753755202),(542,123159731503134),(543,14362279988),(544,15503769640),(545,8458527444099114428100972563103797),(548,7268526131177983385617),(550,16980386012),(561,8486515702034347860102),(562,238049972101152),(563,27917549588),(564,63145470000283397004500115044417675293),(566,4464580493529634537520),(568,52291945372594961009139752),(569,70124671235668553455927336),(572,11363464594522804396052),(573,8855477610052696006815),(576,9297861642869325439029),(577,62569032400989367489888392),(578,71335183614897754350018680),(579,1013431426489106552),(580,436895897126084637),(581,500937685811321084694425352213793478287401),(586,9335137989766125912128),(589,238048629727252),(591,12987070831176427241489),(596,7140240110045289796707033200984080),(597,114852565035850290759737397),(598,76171181978181916681084968),(603,127006546477096),(608,1085490669793574984),(613,8855513638850856026253),(617,1085495067840979108),(618,9445818439364976550033),(622,7010605009111549714574),(624,126035128763687424691183637),(626,901323111426985699059974897684),(629,1135039610201538681),(630,138546787590196),(631,762643910466486807086622056501),(632,584376011005927966967048994868),(635,153936527269893),(639,99139296554613400769724486),(640,477897147109524877472645136524),(647,1013428676367474808),(651,77380144830933670420930736),(654,5829711592236408610836),(655,495219541471385778237427163196),(656,855785096216633384),(657,76171219002310186616430697),(658,9224385467181551575197),(672,2515281262251981731506388558430236),(673,1153045213960806560),(674,1139534415010627648),(678,9445872508951670194369),(679,12952436776),(685,9445872508401914388673),(688,1085494518957334568),(689,7342241041083630362655),(690,9445872513899807907892),(691,1135030266232471708),(692,1153054009718054952),(693,8486475169637500305608),(694,1085485162303037493),(697,60754573674837807851438213),(700,12953116724),(701,8302003224200594006088),(702,262472003637517751443241058334),(711,4612122919274396745760),(712,77379775720397515298963496),(713,544992736026288148),(714,126458065264724),(715,140752992084008),(724,9445818456958303740061),(727,1139534415615606868),(728,169333179719709),(731,9445818456958437818541),(735,77380144857960215316136109),(736,14429601924),(737,37782068079683264107937804),(739,139104396042430),(740,132506252402881),(743,132506654711972),(744,132506319429833),(747,153937332674589),(758,8855450584057690726560),(760,9445818456958035165357),(764,6789203541231573303336),(765,6789194542829217570856),(766,7140101503077093847171415749173333),(767,1261054629807300649),(769,13577884612119143186529),(770,2292174755704676234238833057022001),(772,4464580475937247166496),(773,3568263527607189246879915393821370851401130001),(776,544758907139044796178082349176),(777,1639371844329504812),(780,16980517021),(788,1135039063399170220),(792,127558852731087),(798,8302025743848468717728),(801,1139543210366345404),(802,1878109354898235477),(803,1139543211641413806),(807,66801047699544089108652085),(833,72845455315073572302602373),(834,68009641239055924328562821),(847,139104395993295),(851,77379554458553868021375096),(868,153934379606033),(871,139103724904661),(874,1787965337157812228),(875,70126036028970345511034900),(876,1751958533056086060),(877,1823994134176776196),(878,1842008532686258180),(880,229252201357332),(881,563009333223923732),(882,3514653),(883,3547445),(886,81304430810679363213336642),(887,103915527053364),(890,972895731106570441),(891,1777731),(893,3449113),(895,3514649),(896,3547417),(897,262470492037476332793191841836),(898,3547421),(899,828760199582089268),(902,3252517),(903,309519165960660268824102510624),(904,3350821),(906,153935990202388),(908,3449129),(909,3481897),(911,3547433),(913,139100905914420),(914,1783483730447679532),(916,1819512527466643500),(917,1842030525603495980),(921,123709488275657),(923,120960709206217),(925,2150190453584585897409895756611588),(926,307041168527758110209454997532),(930,139104395796532),(931,846777894008979508),(937,3547457),(939,828760197904244788),(944,12138466566639385706544),(945,3481929),(946,3514697),(949,3219821),(950,14610298737421724516418),(951,3318097),(952,8301940153461960220805),(957,62569327476838052316414088),(962,140753596367067),(963,4464621025928092917825),(964,126457259958344),(966,15973441695),(967,9298240003512342618217),(972,137454054547615),(983,8486204891529061244949),(985,3481969),(991,1013416029835952156),(999,2213847999418753777672),(1003,119860593524856),(1004,8523413684433733386406),(1010,8892344072204908036229),(1017,117655261069376),(1021,1085491220020134095),(1032,563009333559468085),(1038,1022420481855488052),(1048,11806208974137992667153),(1052,106115557081140),(1056,1585335794821365789),(1058,132506655137951),(1062,118211795820679),(1063,4612194975767178092576),(1065,9335137986467725099094),(1068,10920981455571303825425),(1081,9445818456959310561487),(1085,3579060207452598640671),(1091,1892404),(1093,126456723087424),(1100,9445818439365111029917),(1105,132504104460445),(1107,123314344747336099095494722),(1113,1139537714418983069),(1114,139101174267956),(1115,2398346974700163596320),(1116,12987016787981905764417),(1118,16980516916),(1120,80273342496888),(1122,99136086640987943144554504),(1128,111225344864159682288812109),(1136,139104395567156),(1154,6004316231097827095129925926305796),(1158,876630),(1159,18610672720312785016853357643666948105),(1162,563009332753997877),(1163,123709488275654),(1167,2892057),(1168,139104395452468),(1170,8302025743848535761056),(1175,3416445),(1176,37783101264009320020279328),(1181,132506655138011),(1182,544759509646406076895413289100),(1183,1130524467246309524),(1184,139104395894989),(1187,139104060407996),(1189,725145517147291678),(1190,1044959372659425413),(1193,37782510914157413711216669),(1197,1085491220019667089),(1200,1153058959735447742),(1201,3416405),(1204,127008023060646),(1205,3514721),(1207,2398355985748044578848),(1213,1441220604597739537),(1215,1013427027905683604),(1217,1153060608666992819),(1221,968384434159108228),(1222,10331077467176272396308),(1223,16913186940),(1225,126458199482454),(1227,3416373),(1229,9445872508949925167261),(1230,32988905865236),(1232,1080981019094589574),(1233,7969952819276588228755),(1238,563003285440004149),(1239,1085491219952541841),(1240,9335178530960543432861),(1243,132506655056079),(1244,563000534983155732),(1245,563003283292266516),(1246,68725986730013),(1247,9445818456958035165359),(1248,563000536660975669),(1249,4612100382582011887636),(1251,7969952819276588228756),(1253,15089999660526313381934),(1255,127558517137613),(1256,67797767502730360792979213779187810336),(1257,2398355985748044546068),(1261,563000535318700068),(1263,544758907139085310978716827701),(1264,1013430876397641885),(1265,732931838440609541394807521321),(1266,3449161),(1267,257520848090832965900827885576),(1269,8892344074404401520797),(1271,262470492258846274375257702404),(1273,959348643239198748),(1274,257520848017045989605989679112),(1277,4612122919274464018492),(1278,4612122918174146920480),(1279,9445818460806795600017),(1281,131956026753228),(1283,828760198508224564),(1288,15385147560759206092853),(1289,124258908225708),(1290,16845750444),(1291,1040450275608486089),(1296,1085491218207932573),(1298,12987016787981905764384),(1299,633898146676441616215547707565),(1305,12987070831176427577376),(1306,34155733486834874482688020),(1309,563000535318700052),(1311,208923115102300),(1312,153938137784337),(1313,4612122914323238649873),(1316,9445818456958303461533),(1318,12101573072442572193833),(1319,8322211925),(1322,131402243891334),(1323,959376132037197876),(1324,229254349103124),(1326,154487558414389),(1327,544997683828957251),(1328,32040297616812779986280454),(1334,120410818732189),(1336,3837283095438648672264),(1337,71333560125763489279221905),(1339,1139548159443697837),(1343,105563586043937),(1344,11806479210458210877493),(1345,118211795869897),(1346,2433305),(1347,1878069767647240212),(1348,4612100385331260817440),(1350,154487558414356),(1351,8855405546411947974813),(1352,2629913),(1355,18791702560),(1357,15436791929),(1359,3579091732649990234144),(1360,16779165855),(1361,1040455772629418055),(1367,123314603042287727034376258),(1369,783720903834050612),(1370,4464548955136492544020),(1371,137454121820307),(1373,9298167940976811319452),(1374,235299515310100),(1375,139104395731121),(1376,4868332964281059952614886513688712),(1378,68725181423645),(1381,1697903792789823493),(1382,76472675441731484377055377),(1383,292766964349403156),(1385,1441220604597764125),(1386,68725181480989),(1389,10920940906132697063462),(1392,1878069769794723860),(1400,9445818456958303469725),(1403,14429487224),(1404,17181917377),(1405,109960826789897),(1406,106115557081245),(1408,5192920855881346659210373342331036),(1410,131948912115776),(1413,138546787303454),(1415,15436791928),(1416,1062973771168653364),(1417,1139543209829400736),(1418,959375032324243576),(1419,1387177408666705940),(1420,106115221569702),(1421,16779059393),(1422,1035937873579024425),(1423,9445746394417000358045),(1424,85771907268661),(1425,1044959369370869893),(1427,12101951378660031799337),(1432,126454307168284),(1433,1139534415615606904),(1434,138552827412601),(1435,138004548583588),(1436,515043811359123902082040602744),(1437,9445818463006959935664),(1441,990910679572783251),(1442,544975691784421417),(1443,1040445326866243729),(1445,4169401060404647960617),(1448,11806425149670160703520),(1451,7969952822021810364549),(1454,9298194926832661831741),(1455,126458870571104),(1456,1080973869852729385),(1461,959367887646138420),(1462,11806425149670160670752),(1464,1884247),(1465,3023129),(1466,869296994543140880),(1468,139103389237426),(1469,14429388830),(1471,1531277205727518788),(1478,2072769),(1481,1080990367828877417),(1482,12987016787981905797152),(1483,153934379614215),(1484,153936527171616),(1485,118210385412126),(1486,869283249304879120),(1487,12987070831176964505632),(1488,1711498158917820469),(1489,869298094524989600),(1490,131955757621360),(1491,990910129817329812),(1493,118208171376760),(1494,186923151433795),(1497,16980517023),(1498,127008023158985),(1501,16980517054),(1502,106110388863028),(1503,138552894587004),(1505,1711436584052072507),(1507,132506654875838),(1509,2535563673064374704558034179661855),(1512,20605184100368234123130393486312914948),(1513,141295566585920),(1514,16175128774),(1515,1085494518957662409),(1516,138551283908638),(1517,990910129817288852),(1520,108312969494662),(1522,11806479192865621934111),(1524,138553901154425),(1526,9298285040065083605182),(1529,1085495069048881318),(1531,21542936680),(1532,4464580475937112850464),(1533,11806208967541325561887),(1536,139104395952316),(1537,981902929958609095),(1538,462804790350056340991316879557594156417028),(1539,14610330271413866733609),(1540,1002763471934474052088797610015),(1543,14905446628855839596585),(1544,1085495069049110703),(1547,4612100385331193577503),(1548,3910993502291873857566),(1549,15973769406),(1550,119688268305299409180672066),(1551,132506655056073),(1553,229256563695693),(1555,292768064666337300),(1556,16980385949),(1557,1139532215585316984),(1558,16174817452),(1559,3837283095438514454536),(1561,292763115253374984),(1563,980480551227337207140613373983),(1564,1153060609002537147),(1565,14647975849154721423392),(1566,7895751456832732168233),(1567,140753663000735),(1569,3837138962656239288328),(1570,9224335917139552092294),(1571,12987070831177568526368),(1574,140752992198846),(1575,3579091732647238598664),(1577,194068701585440),(1578,67797767473017683897881847506126766111),(1580,13577312602188096593959),(1582,68725181521949),(1584,1153058959668330702),(1585,4132561604457372418052),(1591,12987070831176964505665),(1594,86869472190497),(1597,7674638256168252850309),(1600,46525129998359798981596954183455735839),(1602,131956831363184),(1607,9445818460806795862192),(1608,4464621025928227135520),(1609,1153060609606516909),(1610,37782510954692559136620573),(1611,34155733495842073737429012),(1622,37783101264017566357487648),(1626,140749837844652),(1628,58337681405932864185557137),(1629,123159664599136),(1630,8855473096557329760428),(1631,67798335410198960808242130852264820780),(1632,1878069770600488980),(1633,114859759342597481028755488),(1637,990910679573217413),(1639,1531292599292960835),(1640,153935184912413),(1641,9445818456959310553289),(1643,1711436584052072493),(1644,119861063303365),(1646,1044962122311262409),(1647,140754267545831),(1650,16980517095),(1656,12953526324),(1657,126458199482470),(1658,16174817332),(1661,1387177408666705956),(1662,16979525696),(1664,34155733486841473699938324),(1665,14020088499304699371552),(1667,1013428677710028948),(1668,118761685926023),(1670,132506990731428),(1672,186922681524277),(1673,153938138046481),(1675,96718677764131257546350633),(1678,138003206561927),(1679,972894631594893333),(1683,9445746394416463192209),(1688,140751515803838),(1695,111225344864159681416273961),(1696,72845344589573134576918664),(1698,4169256927622238298120),(1700,16980385951),(1705,16980385985),(1709,16980517084),(1712,16980385982),(1716,544975689837969428),(1717,4482878044082744748514611005898892),(1718,153935990218760),(1719,1013431426018943109),(1722,1878069770600489028),(1723,206716307120201),(1725,4612122919274396909628),(1726,140754468847788),(1728,3925099952609621026552091478920976908415139868),(1729,4464580493529634553916),(1733,7896071240446439505981),(1734,131957436235919),(1736,72846562344937562689806512),(1737,3394583751268568899604),(1739,1265580220472336404),(1741,131951194325124),(1743,423386198627844103),(1744,1000352269977598010409617891360),(1745,1139534415213011092),(1746,66527433064468),(1750,14610298723676822274079),(1751,61151627840759837748313717404443615249),(1752,3136239260595290284064),(1755,12986944727637813633041),(1756,2398355985198288732180),(1757,119996218102232283177287701),(1764,12987016787981436035104),(1765,1130524467044843668),(1767,1639371844329447468),(1772,237502900961340),(1773,972894631594852373),(1775,66498779238544706290983045),(1776,106390084249006641368277023),(1777,77380144655278989489971345),(1779,9445872508951737270448),(1781,1441187618913329169),(1782,15571148975),(1783,1044942877569163397),(1787,106115556941876),(1788,1062977068563013765),(1791,2150158270771006149771421127090180),(1793,16779165868),(1797,972895731307413637),(1798,1387177409069359124),(1800,16175128742),(1804,990910129816969349),(1809,15089914069593136472110),(1810,117661972242516),(1812,132506990731460),(1813,9445746392767397101725),(1814,8117414157133615939717),(1815,563003285440045109),(1816,435582200996410978102041023924234304749599),(1817,1441205211435089968),(1820,1711436585126027349),(1821,10920940906132697063460),(1822,127007888842789),(1824,70125999545371894375547016),(1825,229253879136309),(1831,2150098845719447346883892655210500),(1833,12101532530700077006889),(1834,8302025743848065704081),(1835,139104396042404),(1837,1639371844329504829),(1843,623994323909315723726549590212),(1846,1315075283132653581),(1849,17181843628),(1851,53199193144132843315757192),(1855,14905446628856040955950),(1859,137454457053343),(1862,207262841118752),(1863,8855473069064907989020),(1867,1261061224729313297),(1874,16175128769),(1879,1787969188669833225),(1883,10671390840),(1884,85769960726549),(1885,139104396091623),(1887,12819341489),(1888,109960827437065),(1889,68010047270111171421732997),(1894,1013429776952729720),(1895,414377899324579860),(1896,17181941980),(1898,995412629462950021),(1900,563003285439774740),(1903,139104395894941),(1907,1585329197751697425),(1913,1261048032200564767),(1915,4169292959169311309841),(1917,17181663391),(1919,79172890533919),(1920,5755947166927203590164),(1933,4464580493531446640672),(1939,1085495618804056136),(1940,9445818464106941382847),(1943,4464621008333759127584),(1944,16980517052),(1946,71334740861516989435453573),(1948,1873533183275270192),(1954,1842008535035191302),(1956,8486403099393105141824),(1958,169329153187869),(1959,16980517071),(1962,1441187619047604255),(1966,1157564208629350464),(1968,132506722296001),(1972,1080994767486582974),(1982,10921017467326362361892),(1984,1697925783357923348),(1985,14942159966418610733060),(1989,9335025397028341039305),(1999,3925084980185476502784120726723470467543597087),(2001,132506654974148),(2003,990909029500035219),(2004,436899746758787092),(2005,1013428677709635717),(2008,1787975236655292420),(2010,990910129816895621),(2011,12986944720490987782175),(2012,262470492037476336642019180553),(2015,130854635896998),(2016,206716306792489),(2018,963856087936049173),(2021,1044962122311213191),(2022,7822284264151601283133)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612790 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6c6b085d71031 0x227a0a7c28d072e 0x1d4c0bb814f0276 0x178c33f87c70e02) (w 0x5c03481690062 0x19e45ae413b803e 0x19fc3e3875316da 0x4ec128868d0bc6)) (q (w 0x5a40bb80170062 0x178c33f87bd12c6 0x2b2018c01f00d2 0x1c08e804f1d86) (w 0xc41f8808f142e 0x3ac285816902ee 0x178c33f87c70e02 0x7ca018c01f00d2))) (q (q (w 0x33c458c8cb50446 0x2e34580866f1a3a 0xbc4361850b003e 0x5a40758031035e) (w 0x15ca018c01700d2 0x3212034c1d900de 0xc600b88870062 0x5e01880170311)) (q (w 0x124420a847d1a7d 0x14c36a403180ca 0x164c6d680d70432 0x66c02d87531c66) (w 0xc7c33f87c70e02 0x237c1aa808f88da 0x178c14688db114a 0x3ae00f801711c6)))) (q (q (q (w 0xce340813d0065 0xd540ac81431b49 0x221c46e80331012 0x1ecc07580c91e5e) (w 0x19fc3e387c30ea6 0x236c2f188a511be 0x1a0400f88e3051a 0x86a019c01711ce)) (q (w 0xbbc0ba40eb9466 0x4ee15f8111015a 0x3cbc19188870b29 0x62c00f801711c6) (w 0x236c019810f104e 0x27443b64033802e 0x14c06b86d50dba 0x1c0402d811d1b4a))) (q (q (w 0x25ac0fa84310f8e 0x16e2f1867f0f8a 0x16a0a1c5371729 0x237c1aa805b830a) (w 0x236c5c688e7114a 0x53e00f801711c6 0x2b441380c70ead 0x53c15f810f19e2)) (q (w 0x236c00f88e30bc6 0x5c019888f002e 0xd6c7aa88268067 0x15146b08d49051a) (w 0x2db40c18354818f 0xcc06388e70646 0x53e00b801f11c6 0x3245b683150275))))) (q (q (q (q (w 0x239c1468ad3029e 0x19fc3e38753018e 0x7c47180330bc6 0xe6c3f440c7802e) (w 0x4440568a550d92 0x43c35a8689104e 0x1b0c58d840706e6 0x1f1c38080c7111e)) (q (w 0x5c47185e30cfe 0x35ea019c033003e 0x29840f1831d0ade 0xf8c1f084a118b2) (w 0x1b0c69385ec818f 0xcc712413b835e 0x3241cb4017802e 0x214c4c740339a2e))) (q (q (w 0x2c742e388d6829f 0x56600f85e7002e 0x5c3d786191215 0x258c68841698cf2) (w 0xcf433f808f0f7a 0x242a0bac01f002e 0x5640a78c1f1776 0x243400b81750bba)) (q (w 0x2eb20bac01f149e 0x79c39e88ad0a6a 0xe643de89630e02 0x5fe0c187c70ea6) (w 0x206415f83e7177d 0x5fc1928f31131e 0x1f1c3a98399062a 0x293c48680170cfe)))) (q (q (q (w 0x5fe0ba8183003e 0x53c3a28c1f1215 0x5fc0c7c5dd02b2 0x7c1ae835f02ea) (w 0x5d6527835b002e 0x307c4858bb31059 0x7c2ee8159029e 0xcf20a7ca4f002e)) (q (w 0xd6c00b814f00e6 0x3cc4276407382ea 0x5fe00b846d062a 0x78648089211055) (w 0x1cc0f0818f02fd 0xd6c00b801f02ea 0xddc4854073949e 0x7c2ee8159183e))) (q (q (w 0x5d600b864917a6 0x227a0bfc377002d 0x19245e9817f09d6 0x1ce039817f802e) (w 0x1f1c3a980890731 0x58c03983230cfe 0x62c2998a88831f 0x307c46541e18646)) (q (w 0x17742f388f703c7 0x7c0f08017031e 0x1cc0f083ad00e6 0x7867178072831f) (w 0x7841d6818f087a 0x37840fa8c08831f 0x25ac3948ccf1a06 0x1f141938963125e)))))) (q (q (q (q (q (w 0x62c33f8bf90f7a 0x7d40ad858c83c3 0x1d443ce8d031bc2 0x1be437f8701125e) (w 0x2a241938dad1876 0x17742f388871162 0xd741af818b03c2 0x14cc00f80170c92)) (q (w 0x24120adc4fd121a 0x306465f825f0e22 0x311c1938d0308ee 0x11b40cd80ed173e) (w 0x1f1c38f8701121a 0x258c66787c512d6 0x19fc3de892f1786 0x103463141f38a66))) (q (q (w 0x8045bf8e39002a 0x11dc12f857d03fa 0x330c68185891832 0x333c5e180c91e36) (w 0x1c7c4b1892f12d6 0x1f1c3de87c50ea6 0x7c00b86490cfe 0x56c27e890d0a66)) (q (w 0xf0a11cc073031e 0x56c11c85dd110e 0x56e039818f003e 0x19ec4868c3d03c1) (w 0x1a0f0c35d06be 0x19ec0f942398ba2 0x7c0f080170c92 0x7c2ee8cf283c3)))) (q (q (q (w 0x1cc0ad81e1110e 0x3660c780d9031e 0x2232021c0430f79 0x3b620adcf61183e) (w 0x30da0c7c0e7030a 0x30ec6238d0303ea 0x5a0f0cccf030a 0x25ac0f041f399ea)) (q (w 0x1f143808963125e 0x7c33f87c70f7a 0x225211fc4fd121a 0x17742f38bbd02b6) (w 0x7c0c7823f0ba6 0x13920c7c0170c92 0x26b440880e70656 0x192433f87bd12c6))) (q (q (w 0x1d043b58533002e 0x1cc06c818f043a 0x2254451880e843b 0x17742f3815b105a) (w 0x7c562821d0ba6 0x1cc06c818f002e 0x63e443888a80e7 0x10cc06c807303e6)) (q (w 0x1ce06c80170c92 0x1cc10ec3671125 0xf22039c01701b2 0x373c34b40d988ae) (w 0x8fe299892f1aea 0x1a54349853d0791 0x232c60f83ac84a3 0x1ad43198be88567))))) (q (q (q (q (w 0xad600b86bf1ac2 0x30ea16ac07306b6 0xe2c293859b0dee 0x36b41e482510d22) (w 0x112c324835d06be 0x24bc3e38701097a 0x1a5216fc67f0f7a 0x1f1c3a9839906b2)) (q (w 0x1fe2177c7bd125e 0x334c57d837512b6 0x1e9c30986910a4e 0x80400a81c50e22) (w 0xc6c60c825f03fa 0xb7c17783230652 0x1f1c3de871f125e 0x243400f86490cfe))) (q (q (w 0x12f422582d50cf6 0x1afc3598687000e 0x5c039835b00ea 0x5c3248250802b) (w 0xd7433f87bd125e 0xe2c61d41c586be 0x19ec4548dad038a 0x7c33f87c70e02)) (q (w 0x12f46c582ee838b 0x714414830d1492 0x1afc33d835b0cfe 0x7161c48073002e) (w 0x258408385ef04c9 0x41e26186bf0c66 0x243416a80150389 0x172444f40158cf6)))) (q (q (q (w 0x5dc61d41c5802e 0x166c2d087a30dee 0x1a5434985270c26 0x94625e844b0c92) (w 0x1941e085d11119 0xc0c110825f0402 0x1c335890d04a2 0x71403a86b30d0e)) (q (w 0x1fcc1ad8d610d7e 0x5433d80170c92 0x24bc3e3871f0e02 0x7c039867f0f7a) (w 0x19ac3438238802b 0x7c09b86b3163a 0x174c00b80750d7e 0x33cc08388c8838b))) (q (q (w 0x7c2ee85e7038a 0x8bc1de4107802e 0x1cc33d8107002a 0xcf200ac01706b6) (w 0x322039c0171c66 0xe4403981c58646 0x19fc3e38753072e 0x18344f14073802a)) (q (w 0x24bc34885e91c22 0x19fc3e387bd0e3e 0x306c2998017003e 0x224c33c88950c66) (w 0x806039817f002e 0x8041b3838103e5 0x1ce039817f002e 0xe4418a8f31002d))))))) (q (q (q (q (q (q (w 0x5433f87c70ea6 0x1d4c1cb818b17b2 0xcf400a867f0f8e 0x227a100c073002e) (w 0x192417f422186e6 0x1cc10080170442 0xe5c0e283908403 0x71633f87c70ea6)) (q (w 0x10c0ee81cd03f9 0x14cc00b888b1c22 0x1ef44b187c70e3e 0xefa021c01f0cfe) (w 0xdcc02141cd80ae 0x10c1b9818e8087 0x5c10081c5043a 0x2f62021c073002a))) (q (q (w 0xe4418a800b0306 0x5c15a8bf7072e 0x19ec1348043002a 0x540e28043002e) (w 0x1ad4319888a8017 0x1ce00b85c90d7e 0x19ec324800b0fe6 0x222a0e2c0170086)) (q (w 0x17a409b41dd86e6 0x77600b81dd03fb 0x7141b9800b1115 0x192400587f303fa) (w 0x2e021867b002e 0x10e50883231e71 0x62c798831513a5 0x10c0a7890b02d2)))) (q (q (q (w 0x177447b8015002e 0x15f20a7c01f0016 0x3b42c684770872 0x335c2c484e303c2) (w 0x24bc61186fb12d6 0x1d343a8853312c6 0x1ec719890b0e96 0x54324814f1776)) (q (w 0x13f448680170bce 0x2c2ee88b111ee 0x307c0ac414f803e 0x10c4434159802e) (w 0x53c0ac81e302d3 0x7c00585e7002a 0x10c277414f802e 0x1074322890a8087))) (q (q (w 0x1d2c4cb80430e8a 0x23dc416818b072e 0x174c00a8017163a 0x10e00f800b0bba) (w 0x39660f80e511ad 0x56600f85e7002e 0xdf402181e302d2 0x5400b814f070a)) (q (w 0x10e00f800b0bce 0x6f45088e57131d 0x265c33d82cf11d2 0x5c2b683910e96) (w 0x10c54d8887002a 0x378c52187ee802b 0x203c07389ad062a 0xdcc5de8175158a))))) (q (q (q (q (w 0xd3c0ad88950d82 0x17742e980170c92 0x1924219801f0bce 0x2c00a8043802e) (w 0x6cc03787e4802b 0xe140888109076a 0x24428583b30782 0x17743248cf3163a)) (q (w 0x5c35f801f0bce 0x54005867b020e 0x232416e8f28829f 0x53c31981371276) (w 0x1afc00f85e70ba6 0x2c33d8107002e 0x19412e400b802a 0x2fa200ac01f01ce))) (q (q (w 0x362083c0171776 0x14cc2558d751786 0x9e43248b5f125e 0x36633f87bd0506) (w 0xe143fc861917b1 0x5a661d8724829f 0x53c0c58609062e 0xcf4083825306b6)) (q (w 0x243400b8d1101b2 0x2c14182790cf6 0x258c3e386e70e02 0x36600f867f0f7a) (w 0x17d4042826d012d 0xc543fb85fd04aa 0x182430d88e103aa 0xd6c03d838506fa)))) (q (q (q (w 0x9dc00b833d020e 0x2c145867b121a 0x1ef44b187c70e02 0x7c33f87c512d6) (w 0x123c65f410781b2 0xe34681858d0952 0x1cac3b7879f047e 0x14cc5e187290db2)) (q (w 0x53e4978963199e 0x20ac0b4cbe502d1 0x1f1c3808753021e 0x1f144b5814f115a) (w 0x9e4141867f0f7a 0x7c14580170c92 0x364083807b0016 0x1a5206cc67b121a))) (q (q (w 0x7cc4454107863a 0x87406c817f0702 0x19ec4c9801701b2 0x53e35c8de681b3) (w 0x308c5e183c90d21 0x5a41e14175925e 0x22c4481874b0df2 0x2c00f828304f2)) (q (w 0x14cc0ba416980f6 0x2a6c717816882eb 0x131c0a7890b02ea 0xa2c13c82830fde) (w 0x177458e804311ee 0x192400f80d90ba6 0x3660058277002e 0x394443819b0029)))))) (q (q (q (q (q (w 0x263a00ac0d9002e 0x17a400a80e586fe 0x5fc19e80d9002e 0x5d43de4015802e) (w 0x53e13c82830cfe 0x5a63438fa3000d 0x5a4003861b1b21 0x37b45f68687142a)) (q (w 0x17a44db868d1ec2 0x2c13b80d90c66 0x15c40e64169802e 0x12342c28415081e) (w 0x186c41086630552 0xdf47b0815b070a 0x1d944b582a702d2 0x19fc3de87c512c6))) (q (q (w 0x2434299863304ee 0x2c00a814f0fe6 0x17a433d8649003e 0x5c06c8bd507b6) (w 0x393a0a7c0d9110e 0x104c0fb805719f6 0x2b2c1fc80db09c2 0x221c0f183db0646)) (q (w 0xd3c47c88ad17aa 0x1b9c3de85bd0c92 0x2c3e287650f8e 0x36400b867f002a) (w 0x7c33d814f11d2 0x5c0ac80e4802b 0x5406c80578ba6 0x221c29989da81b7)))) (q (q (q (w 0x2c00a81f901b2 0x5402180db003e 0x36400a85e70566 0x120200ac017003e) (w 0x10e6ad87f706ea 0x8140a98547022d 0x9dc2db80430a4e 0x2c00f828b0d7e)) (q (w 0x10e00a8017077a 0x3666b480d30195 0x19a42fa88d701c2 0xafc3fb861b0992) (w 0x1afc13b88bd00f6 0xa2c1c48017002a 0x1ef206dc00b003e 0xef406d867f0086))) (q (q (w 0x5c0fe8015002e 0x19ec00b8269002a 0x344854043802a 0x5fc02185dd00ae) (w 0x3600a8017003e 0x21401e8d6f00f1 0x13240d683390266 0x1f9c2db8807007b)) (q (w 0x1afc0058277003e 0x10e00a800d002e 0x19e43f7803d101d 0x5c35f82770b6e) (w 0x1ef4497800b0516 0x2b1400f80150cfe 0x9dc1de85f1001a 0x5400b86bf0016))))) (q (q (q (q (w 0x3462e8042807b 0x10e005801f0516 0x19e45ae8ad5101d 0x186c59d804301b2) (w 0x1ec1de868d0d7e 0x19fc3de892f057e 0x9dc00a800d003e 0x3601e80170016)) (q (w 0x3400b81fd0029 0x23342f883bc801b 0x174c2ee85e7026e 0x2c13b801f001a) (w 0x3600b80150d7e 0x132413b82371536 0x7c145800d0146 0x2e00b80150016))) (q (q (w 0x19243f981dd00e5 0x5c00a800b0cf6 0x86a006c5950017 0x231c29b835506ba) (w 0x9e460d8bd70d2a 0x4843048bf906b6 0x24bc31988a511be 0x339447383230f7a)) (q (w 0x5c00687c512d6 0x19fc3e3875311b6 0x236c0cd800b003e 0x3446c88870016) (w 0x1a00ac67b0016 0x6b44d78af10b6e 0x1aaa01ec2ab0d7e 0x16bc00385bf1d7e)))) (q (q (q (w 0x1a7c2e38ebb1afa 0x10e49d86330d7e 0x39cc1558ba10cc9 0x20c43f484c90c66) (w 0x1f1c3a986bf0646 0x7c33f87bd125e 0x10c4738845104e 0x2c00b8015001a)) (q (w 0x1324105837480af 0xe5c3f48fcd04ee 0x1ad41ad81870c12 0x1f1c3a986bf0712) (w 0x7c33f87bd125e 0x239c42288270c66 0x5c00a800d0086 0x5600580570192))) (q (q (w 0x231c00b8c1f1c49 0x542ee88dd0bce 0x3a3200ac00b003e 0x3a94447401f830a) (w 0x5c006800b002a 0x2f4431588d08017 0x1a341ad81650d6e 0x243a006c5190d02)) (q (w 0x1b46cd401580c2 0x13447c5404380ce 0x3dc05640578a12 0x36847c1811880e7) (w 0x5b402a805d001a 0x297c6488a250942 0x1ecc3e387010ea6 0x25ac0cd84310f86)))))))) (q (q (q (q (q (q (q (w 0x24343c4867f0f8a 0x5cc5c9834b09fa 0x36b46d0400d990a 0x195c75786db0512) (w 0x150408c845b01ae 0x243421882c903f6 0x1f1c380875309fa 0x146452f87c30f66)) (q (w 0x1f144b58a251922 0x12840b6805d00aa 0x137c0a0867f0336 0x27ca03dc7890016) (w 0x32d438380d30936 0x1ec15f82f90222 0x1ee33f87c70016 0x1f1c3a9812102f9))) (q (q (w 0x21633f87bd125e 0xbe407c87071969 0x11a440a8085057e 0x246c41981f51f6e) (w 0x43c03d88bb11a6 0x2434005800d0d9a 0x24bc3e3875309fa 0x19fc3e2896b0f7a)) (q (w 0x222c5af819b1726 0x174c0bd8da4801b 0x6dc55d8437014a 0x332c013802901a6) (w 0x3184056840b02ba 0x13442848111021e 0x1b343c28a03078a 0x9e0058a8300ae)))) (q (q (q (w 0x26f439b82611d1d 0x9c00640298f1e 0x356c2a48006801b 0x102a013c9411e9e) (w 0xbe42fc407b87ae 0x3efa042c0ad057e 0x28e0588afd03ca 0xa8414a83731979)) (q (w 0xa7419f80ac814b 0x37c59840d9857e 0x1c047d5807d0232 0x141c445867f0f8e) (w 0x2c5c980ad021e 0x295c042407d801a 0x141c684891700fa 0x3600584d1001a))) (q (q (w 0x37fa03ec1ab1581 0x10c408e814301ae 0x25ac0c2859303ea 0x1f1c38084f70f8a) (w 0x11c7df40858cfe 0x13c0d5807d0162 0x334408e87f71032 0x20dc09384a11a26)) (q (w 0x1f1c38089011216 0x2e4c33f87c30f66 0x3862023cb8d06e6 0x214668880d04c2) (w 0x2e4c33f87c70e02 0x28a027c4fd121a 0x2e743ed8ba30086 0x12844de8d130ff2))))) (q (q (q (q (w 0x11c027882b105a 0x366c282810f0dee 0x134408480a507fe 0x1ecc3e387010016) (w 0xdcc5c9867f0f86 0x11e006811105f6 0x32027c0830905 0x10c027407d846a)) (q (w 0x366c68987db055a 0x297c04287f90212 0x19fc3e38701137a 0x243400681111726) (w 0x2d7c03e804709fa 0x28cc7dc4047821e 0x35c0fa8fb7023a 0x246c4198593030a))) (q (q (w 0x1c0402388bb11fa 0x19fc3e2896b0f8e 0x13f44868b8d1726 0x118c3c4800d021e) (w 0x11e006800b0222 0x3402382fd01b1 0x1fe468f8592801b 0x134402b8be9137a)) (q (w 0x10140388243021e 0x2a0c056815d0e66 0xa4005800d0a12 0x142405680710486) (w 0x2c39980571506 0x3424020800d080a 0x2c268800d0a12 0x108c0e88216801b)))) (q (q (q (w 0x1af42ad402980e2 0x2c0a2800c8083 0x25ac6c08f1a801b 0x300a023c67f0f8a) (w 0x5740bc898b1346 0x29ca027ca830a12 0x13344de83d915fa 0x15a433084d30c72)) (q (w 0x148c2e9861b0396 0xabc0058311004e 0x3461682230d82 0x28e001800a80fb) (w 0x2c006802717d1 0x2f6c1dd8128814b 0x34c3c48db70a4e 0x3c4397829307f2))) (q (q (w 0x96c27e890d0016 0x25ac1918bf90c12 0x24bc37381210f8a 0x19fc3e387530f7a) (w 0x29400686490112 0xbec1a183a28113 0xabc3608c2d06e6 0x26f433c8895101e)) (q (w 0x2d7c00680a50112 0x2a5c27d4089821e 0x3c6c3e385270e02 0x296246800b0cfe) (w 0x2d7a058c6c101f9 0x10dc263817b014a 0xed402783cd00e2 0x43c68485050212)))))) (q (q (q (q (q (w 0x134404482db0a12 0x3407f800b001a 0x25341b48ed48113 0x34c1da81d11f6a) (w 0x2960888109133a 0x1d2c00d892f0385 0x2a044b789d3045e 0xf64052835b06fa)) (q (w 0x3d244de83230336 0x148c18880a300fa 0x2c00680270c92 0x3407f80890ba6) (w 0xed407d85f88037 0xafc17c81110212 0x6e005801b00fb 0x1a2414c841f0a2d))) (q (q (w 0x13442b586390d5e 0x22635f85070e66 0x2260448427026d 0x36005800d0036) (w 0x2e6a00dc527020d 0x296746819b030a 0x345b0867f0f12 0x3a34087812681b3)) (q (w 0x3645c680db91ae 0x3660068b610cfe 0x226c070c19b1d19 0x19fc48d88d3171a) (w 0x10ba072c00d16c2 0x11b404783150642 0x29446b888d051a 0x1ecc0ab84fd121a)))) (q (q (q (w 0x345b0867f0f86 0x36a072c0e501b2 0x19fc06c80e50082 0x106005800d16c2) (w 0x2c5da805717d1 0x19410c8d6881b3 0x1f1c449828d0156 0x232c480867f171a)) (q (w 0x3645b0804111fa 0x2944124041801a 0x13f4486810f00b6 0x55c5b0867f0082) (w 0x8a46b540a5801a 0xf5c2218a13062a 0x1ef426885a71f6a 0x20c28087c70dce))) (q (q (w 0x1ca206dc9a101b3 0x35c36d8fb50036 0x46c4d082a304fa 0x2b43fc882d09ee) (w 0xa14032810f0222 0x6e27e890d0942 0x6c072c10f1049 0x1fe406d87da8037)) (q (w 0x4240878111015a 0x39474681770332 0x2944de805b0036 0x55c02084fd121a) (w 0x1ef449787c70e02 0x1f0c3d987c50eca 0x345b0800b0cfe 0x234c00f83448037))))) (q (q (q (q (w 0x345b0867f0036 0x205402d87f88037 0x141402789bd1006 0x134400d8509021e) (w 0x13f4486800b001a 0x13e5af801b8082 0xa3419180ab0731 0x19fc3e387530082)) (q (w 0x6c00688fd0bc6 0x1fb406c880c814b 0x5dc0c080d301be 0x43c08e811b1056) (w 0x19402780ad0212 0x1c0400580411196 0x23f42f1867f0f8e 0x6c0528893001a))) (q (q (w 0x104284824a8083 0x3f0200dc00b0036 0x2e62020c00d01c2 0x1c0444f804f8336) (w 0x3446b8fc10f8e 0x2c00d802709d6 0x10400f8b9a814b 0x1b52020c00d1f82)) (q (w 0x38c06b8701172e 0x164c3e382831b5a 0x66c33f846d1b06 0x1a1c2a5812e8157) (w 0x38a4686804517c2 0x169c0268a130c36 0x13442e986311bda 0x2ac07240d98016)))) (q (q (q (w 0xc8c403878901b2 0x6c020888d137a 0x340ab84fd121a 0x7c0a04041814a) (w 0x43c3c48b1d0cfe 0x340208373178e 0x2c00d80030036 0x43c13f882a8083)) (q (w 0x10400683671126 0x6c02084c10036 0x3a347e0401b8016 0x221c3c440418192) (w 0x33c45b580ac814b 0x10400640ab99ea 0x2c15f80ab031e 0x10c471840418036))) (q (q (w 0x2ae0fa828d0286 0x2c06280410149 0x376c08d401b8036 0xeec7e087c70e02) (w 0x342688b4500ca 0x2c48b83db0a0e 0x6c399857b0036 0x107c647400d8016)) (q (w 0x35041b080b88037 0x11943ce4041833e 0x2e60cd858b014b 0x66c6dc86050521) (w 0x124c05c40c581ce 0x24345bd80c50aee 0x2b3a06cc8bf09fa 0x2abc06dc6051c46))))))) (q (q (q (q (q (q (w 0x3860cd80e70926 0x2e42bb80db114d 0x2dec1ae835f01c2 0x14a4073819b01b2) (w 0x22fc27e890d0a62 0x356a05cc6191232 0x3ed420040d98a4e 0x364293807317b6)) (q (w 0x3d32039c0b911ca 0x8c416b40b98dce 0x1e7402e87530dce 0x654190858b189e) (w 0xd74302405d81be 0x1742bb8c27159e 0x65419088bf1222 0x205c5bd80df0942))) (q (q (w 0x356c48c805711aa 0x332c59084f480bb 0x17602e88e481b3 0x17206dc00511a9) (w 0x205c29a85390a5a 0x309a02ec0730a4e 0x25ac7db876d1b76 0x2a043a687510df6)) (q (w 0x2bda039c19b0646 0x14ec40b88e51c32 0x174072c91d0a66 0x271c3eb405d8a4e) (w 0x213437a81790c22 0x2a7a078c4d10a12 0x66c381848f0aee 0x1ce039835d06be)))) (q (q (q (w 0x1cc14181bf116d 0x66c45f89110646 0x239400088d516f6 0x14cc29b852b0d1a) (w 0x8643ce40fd80ba 0x12840328c970b16 0x246446a85e5051a 0x15e0cd8d5b00ae)) (q (w 0x115422d87611ca5 0x15dc2f2828d0a82 0x15c48c85810ae2 0x244402e85271ab6) (w 0x137c07e891d117e 0x45e4848bb511aa 0x2f6c30684490fe9 0x11ec4d089b1159a))) (q (q (w 0xe246ad86811232 0x4345da88d50afe 0x149c4848117106a 0x205c07e891d00ba) (w 0x2f6c3b38b26821b 0xa3416c80d30432 0x356c02b89190b02 0x3f448e819b0a4e)) (q (w 0x235402e85df00ca 0x246202bc005021a 0x1bfc72b875116da 0x1943e7811f037a) (w 0x37c190819b11aa 0x2e9c2848332821b 0x43609e84d1021a 0x235416c8d5b1231))))) (q (q (q (q (w 0x37c0868909000a 0x247402e852700ae 0x185c0a6405781fa 0x122a086c5a70bd2) (w 0x24642f28b6d062a 0x258c3d98751021a 0x263437c86fd0dfe 0x39c0cd857f11aa)) (q (w 0x25a418781f0821b 0x45e2d385eb0536 0x432090c4650f71 0x15c4728909022e) (w 0x149c02e80fd123a 0x18ac0908650821b 0x29dc4a38e030c1a 0x1a04073819b017a))) (q (q (w 0xa3407e891d0a4e 0x43447289190bb2 0x205a02ec05d00ae 0x15c47285350c32) (w 0x15e02e80fd123a 0x3141af835d01c1 0x12fc003405d8926 0x5441e840bd8966)) (q (w 0x3166d184250d8a 0x337a070c9a109e9 0x1afc2b584bd01d2 0x342407087fb03a6) (w 0x141c39984d10a4e 0x38602b88ff11ca 0x12f419d82990035 0x52c43987d71336)))) (q (q (q (w 0x2a444c6401b8d8a 0x30a447f40e9872e 0xfe423340fd80ae 0x3f420d891c821b) (w 0x386070810f18ea 0xa1c0a58873000d 0x1b1418540fd8d8a 0x134428380d8822f)) (q (w 0x113448e853f11ca 0x15c47f80d98a4e 0x39da02bc0e1102e 0x25ac04540e1852e) (w 0x49e19584788243 0x692094c05719f9 0x6846ef808300da 0x23fc09480e48267))) (q (q (w 0x36440b40e58a4e 0x34244d040d981ca 0x4a628384d109ea 0x15c44e83fb01b1) (w 0x5bc32a413781ca 0x19414784a50302 0x1c6c3b182b88283 0x604315811f0dfa)) (q (w 0x19414784a50282 0x273c26741438bca 0xdcc57c8d310cd6 0xecc15b87851d9a) (w 0x101c76641458d86 0x20d40a189e10fea 0x39c0a285a7021e 0x167c46a850711ca)))))) (q (q (q (q (q (w 0x3640d789e10766 0x149c48c81370d86 0x4de0728057113a 0x39406c82fb1441) (w 0x51609b8057113a 0x23942d2853f0f7d 0x149c399850b0986 0x52e3658d53123a)) (q (w 0x1c0c0ef827b1885 0x49c58b841507be 0x1be437e89970ec6 0x43c41a8181131a) (w 0x27ac19c848d0fea 0x19445f89110a4e 0x239429e852f01ce 0x1b2c06c81af07a2))) (q (q (w 0x5142ef8d53123a 0x227409b814b11aa 0x49e48480e500ae 0x258c116861b0299) (w 0x263460886f90262 0x1fd408788350302 0x39c2d483390fae 0x23944db85a70bd2)) (q (w 0x49c36581af07a2 0x4dc0a5814501b2 0x39402b8527113a 0x26004893c80af) (w 0x235206cc389040d 0x239439b80e5995a 0x2464196819100ae 0x20428d86ec824f)))) (q (q (q (w 0x129c11d8019028e 0x32544e18705093a 0x49c6ec89530b86 0x15c06c891d065a) (w 0x64448c88bf1222 0x6640b80df11fe 0x1b843c98a2501b5 0x247419680df0322)) (q (w 0x205c00c8b8d0ace 0x6648c88ff00ae 0x1c043fa8d1311a9 0x289418a879d038e) (w 0xdcc17d88d501ca 0x24640878835030a 0x5e41a6408180ae 0x2b404085091506))) (q (q (w 0x36668088d48103 0x39c0b582e30fe9 0x39c06c80571232 0x246402b808111ca) (w 0x2060878835030a 0x10840e88b230425 0xbec05684b70ce6 0x2e3448e808103d6)) (q (w 0x190a00cc8ff0032 0x2d43eb4081862a 0x1a1c127863914aa 0x1b457c8c2d0d6a) (w 0x4441b981b515ee 0x43c36080b10092 0x12600c82fb055e 0x83c0da80670049))))) (q (q (q (q (w 0xbec0f583a91626 0x1240878427055e 0x26ec48e40258032 0x23fc40b80df004a) (w 0x15742a58006804b 0x5e42ae80068093 0x19e28480f11506 0xbec360818d05d5)) (q (w 0x11141f582f68163 0x2d60ae8071079a 0x6600c80b10049 0x2464250819b1f51) (w 0x15c47f889d11aa 0x15602a811c804b 0xd7c6d68e7f16a1 0x1b546d0810f106a))) (q (q (w 0x38c06b80550db6 0x1d4c380819b004a 0x235448c88b90f3a 0x244445f88ff113a) (w 0xd8c02e402580ae 0x2940cd8dc90b1a 0x14472810f106a 0x244402b8919004a)) (q (w 0x6444e819b117e 0x9c48e402591fe 0x1c54013c6f9150e 0x36c202ac89d01be) (w 0x2474190819b0406 0x205c02a88e51c5e 0x9447f8019113a 0x1624028858c80ab)))) (q (q (q (w 0x1c0449787510f3a 0x2eaa028c6f90dfe 0xac4536804100da 0x3d3c6158d5a8083) (w 0x14408c405d923a 0x1b602b88bf0336 0x16343fa848d0081 0x162020c0571b6e)) (q (w 0x2a041cc81071986 0x1e743c98753125e 0x244402b81630082 0x186448e83230336) (w 0xaa40fa82668083 0x1660cd80511466 0x330c1af80150239 0x1d4c4978a810732))) (q (q (w 0x20d402c879d0f26 0x14403680d70082 0x15c30c891d0646 0x22740cd88bf1222) (w 0x5646a864911fe 0x2394020ce2f00b9 0x23fc44e801500b3 0x5600c802500aa)) (q (w 0x15c0018d9311c9 0x2bda02ac0df113a 0x15440b8509016a 0x15440b889d00b2) (w 0x6447f8025002a 0x6651a88d4802b 0x38ec0d38fb1180d 0xb3438f892f13ca))))))))) (q (q (q (q (q (q (q (q (w 0x1e743c98795063a 0x28944fa89fd01c6 0x128403289110032 0x289200cc8d50bca) (w 0x9646a805718a6 0x23fc012818516f5 0x960028919002a 0x16637c87930115)) (q (w 0x235452c86f90bfd 0x239400a805701ce 0x6140b8805880bb 0x94472810f106a) (w 0x23fc45f891100ae 0x47a012c919002a 0x5446a8065004e 0x37c47f8191004a))) (q (q (w 0x26e2013c817000a 0x5741da405980ae 0x134408281110dea 0x314c2c6406d8a12) (w 0x378a045c1850946 0xdcc04587f51132 0x235408788350d82 0x23fc002889d00ae)) (q (w 0x24740288b988117 0x66c45f80571dbe 0x9c045806711aa 0x9e012801511fe) (w 0x39c033ca8d1319 0x204244408b8322 0x247444e80570116 0x239400a88ff158a)))) (q (q (q (w 0x152040c025004e 0x15c04580810712 0x239447f8025002a 0x9c02e4055804e) (w 0x2061a3864280bb 0x39c74b84d50fe9 0x26b418a8a5d0d82 0x227402e8081123a)) (q (w 0x23fc012801500ae 0x15440b802711ca 0x239402a88170082 0x5647f8025004e) (w 0x9619680df00b1 0x205c00a8d53123a 0xcb406f8114804f 0x542a981288083))) (q (q (w 0xfec0134055804e 0x2dd2013c015113a 0xe9c344862b0282 0x20d41b98b1b0d6a) (w 0xc540d786c3021e 0x15c56289b9102e 0x179400a8d53123a 0x239407388d51232)) (q (w 0x9e44e802700aa 0xa42dd8def0c51 0x1c425640298846 0x1ccc56288e480ab) (w 0x16600a8d53123a 0x205c0d786c30d4d 0x2274013801500b2 0x22742e48014804f))))) (q (q (q (q (w 0x8ac5904027804e 0x3b3c47240599b46 0x37c00a805700b2 0x270a02cc027102e) (w 0xc14392870d1cda 0x52456983930502 0x213c372874b028e 0x16448e8abd0dc2)) (q (w 0x4d448c891100ae 0x9c40b832101be 0x206614801480bb 0x2704472408b80ba) (w 0xc8c02b89de814b 0x154c28384d1004e 0x2474058c0a5002a 0x15c02e808b016b))) (q (q (w 0x154407e405d804e 0xac43fa408b8a0e 0x1be425880d50cd2 0x23941858e431666) (w 0x5436286170116 0x17420f88d5004e 0x29404480148117 0x17402b808b123a)) (q (w 0x22601388170642 0x2d42ac80c5022d 0x174013801500ae 0x19c47240898112) (w 0x22e184801480cf 0x19c04580411239 0x15c40b813501be 0x23540448065004e)))) (q (q (q (w 0x19e00a8c290083 0x10401380570161 0xe2020c067123a 0xd421b85bb098a) (w 0x108c03883cf03a2 0x1ccc080850b15ee 0x6a01ac0150082 0x54020850b0ab2)) (q (w 0x247200dc05d006a 0x9c02b801b1476 0x10439988e501ce 0x9440b401b802a) (w 0x204012c059123a 0x9c40878c74806b 0x39c013891d0646 0x54020873311ca))) (q (q (w 0x24401a89190036 0x5600a8041004a 0x50a00dc2cd03fd 0x6c440b87f501be) (w 0x23fc44e894b035e 0x3adc0958e2c804b 0x2bf41d082a1045a 0x1f5a013c37105f6)) (q (w 0xac1a94035814e 0x6ec1eb85b90492 0xc1a015c9a11b36 0x2e3448e4035806a) (w 0x190457e4039913a 0x1b0c0d785910d6a 0xd633680348083 0xbec01386411f7d)))))) (q (q (q (q (q (w 0x9e0d0837303d6 0x89c082810b1b35 0x205c168887b106a 0x15fc250853b0a26) (w 0x235448c801511e6 0x50c3fa40578a4e 0x341c41a80bd01a6 0x29c012850f124a)) (q (w 0x101c1d285970b4e 0x246402b88ff0d86 0xdcc293803911aa 0x6644f34025913a) (w 0x13cc3fa8ec10776 0xbec33a85d3038e 0xdcc46a84b70272 0x6846ef8eb680af))) (q (q (w 0x96012890880b3 0x117c08589a11b95 0xdcc1d2879903da 0xb3471d405d8d86) (w 0x194380871f0236 0x169c0a183fa80cf 0x143c1fb88350fea 0x14fc47f88170d86)) (q (w 0x2394288803b01ce 0x235444e8919004a 0x242401c868d002a 0xd457c40258a4e) (w 0x1474053850e806b 0x29c09d408181be 0x2264ce81810fea 0x962045c0a71a0d)))) (q (q (q (w 0x1946cf811d150a 0x224069808a814b 0x20440b805d106a 0x58423587d68103) (w 0x3a1c35b8afd0c7e 0x29b41bc84fb127e 0x2bf40e340898342 0x2c61b982fb005a)) (q (w 0x2c405ac0650235 0x210477388170fea 0x128437086f90f26 0x544798575106a) (w 0x102c0688b148163 0x98431f86b71836 0x37c40b81050112 0x15d441a80b101a6))) (q (q (w 0x246447988ff0a26 0x2261b9801511aa 0x1b0c2038c4d0069 0xd61b989090112) (w 0x9c7df863f04c1 0x9e1b981eb05f6 0x32e44d08b5706d5 0x1e340858eb70cda)) (q (w 0x98431f86b50d6e 0x1660d0837300b2 0x1643fa81990031 0x144c2ba8835004e) (w 0x5448c88f311fe 0xcb440b831509be 0xe940538b1e8033 0xcb440b80190d86))))) (q (q (q (q (w 0x661b98909006a 0x9e48c84a113f5 0x31341d284870101 0x235401388ff0d86) (w 0x2a8c27f402786e6 0x19cc2e981c704c2 0x12dc09c82fb00ae 0x2354250837303d6)) (q (w 0x31c00d40359232 0x179452681a70236 0x27943d9803500ca 0x1e5c380871f125e) (w 0x16143ce87930f2a 0x244447f85130942 0x5446a891911e6 0xcb440b832b062a))) (q (q (w 0x4ec3fa401b804e 0x1bf438d80a700c6 0x24642f280650236 0x3bfc052403591aa) (w 0x38c06b82cd01ba 0x1d9c3dc803501a6 0x17413b883500ce 0x154c0d783a70bca)) (q (w 0x6c36183a507f6 0x9c18a832d102e 0x246447988bf0032 0xdcc484801511aa) (w 0x1c042ff82d08033 0x239407384e70f06 0x5446a889d0032 0x6601289090072)))) (q (q (q (w 0x6400dc015005d 0x14ec0c880e48033 0x9e21481c8804b 0x62017c10b07a5) (w 0x23cc484815f0002 0x1b5c1694001802a 0x1e0c07386e70b4e 0x23cc48485eb066e)) (q (w 0x4472803b002a 0x24240af891d0032 0x33201ac01511e6 0x9c08082c700aa) (w 0x10b2013c3fb096e 0xf1c57c8a1503ae 0x9c2d385eb1bda 0x23fc36183a50002))) (q (q (w 0x24240af8373006a 0x6444e801511e6 0x600a88f30cfa 0x24fc00cc10b1341) (w 0x15d441a83850d66 0x10ec7a2899c804f 0x9c01acd9f07ba 0x149c295853b102e)) (q (w 0x544798911117e 0x24644988e2f11ca 0x144c656819b0646 0x1b340cd891911aa) (w 0x2474191857f0712 0x400a88f302be 0x247471788e5000a 0x54479890902be))))))) (q (q (q (q (q (q (w 0x3b42013c01b0002 0x9c47f86bb0aa2 0xac06887d68073 0x29b42a985a70116) (w 0x37c40b81050346 0xaa01dc99d01a6 0xe41c485a70216 0x9c47f855302ee)) (q (w 0xec0008135020a 0xc8c01388ff0712 0xee0008039123a 0x20d413780651a89) (w 0xc8c00a89190076 0x24240008039123a 0x1600d800511aa 0x17942ff8b731a7d))) (q (q (w 0x42c31583fd0882 0x6e00a88d51542 0x1a1c00d83850259 0x1fd42468ecd0966) (w 0x23542888ef70b3a 0x149c19180e71232 0x270429f88170346 0x144728a4f0002)) (q (w 0x9c47f801511e6 0x2a841238a148037 0x1f5c6c6809d1e6a 0x1bc041877b0166) (w 0x1fd416e8eb70ee2 0x26741c28197025a 0x68c293832301ce 0x293c4e0853f102e)))) (q (q (q (w 0xe647f801511e6 0x3ada01dc915149d 0x110420c85bb03a2 0x37e410a40558bd6) (w 0x4bc75b8b39079e 0x1540e087d70d0e 0x17ac6f6803b0c1a 0x270429f88170a4e)) (q (w 0x26740cb87f5168e 0x23cc527832301ce 0x131472a80150712 0xe44ce81970fea) (w 0x205c293832301ce 0x23cc52789c10a7e 0x9c00d88ff002a 0x6e00288e50002))) (q (q (w 0x293c00d8c750835 0x23cc000800511ca 0x545874001802a 0x227419a8000800b) (w 0x239200dc005002a 0x3c9c7b040278006 0x400d8405000a 0x19ac622401b913a)) (q (w 0xe145f985cb0096 0x4213863303d6 0x158c5f94039802a 0x163c01a81eb0a6e) (w 0xc8c01c88350aea 0x140af8427123a 0x44798911117e 0x23fc0cd801511aa))))) (q (q (q (q (w 0x23447940358036 0x14408f4039802a 0xee0cd80df0a76 0x230462280f700f5) (w 0x4145ea804d070a 0x144c71788e50002 0xe401d8817000a 0x23fc46a803500ca)) (q (w 0x1645f801b002a 0x163c24c828300e5 0x20d42ba887b06da 0xd401c8323000a) (w 0x244445f88ff0336 0x5446a801b11e6 0x4d406f810c800b 0xd600d8039102e))) (q (q (w 0x1afc1c28a490619 0x1401a80010077 0x1467158510809b 0x72c2dd848d0821) (w 0xf8420f85690c36 0x24ec5138bf280ab 0x242421381eb0c66 0x1d8c73982a500aa)) (q (w 0x1afc46a8d6d0dfa 0x400a88f30036 0x1442d14055800a 0x15476084c9035a) (w 0xd402688350d7e 0x1460028001002a 0x19f40de85cf1211 0x14473980651866)))) (q (q (q (w 0x1400086bf11aa 0x5600a88f30036 0x6c0268c750219 0x1a1c3eb40558072) (w 0xd6c03a86b3016e 0xdd43fa828b071e 0x15407388e50aa6 0x1afc3a88015102e)) (q (w 0x20d463a8ef30dfe 0x23540008051009a 0x6c01c8323000a 0x6c7178026800b) (w 0x5600080050072 0x1361cf81050769 0x401d8c751339 0x6c01c8323006a))) (q (q (w 0x9a00ac01511fe 0x4002801501ce 0x165488a408003 0x157c56640159bd6) (w 0x9e36185428037 0xf3c0e88e410051 0x132c13a40298846 0x8b414b80e10136)) (q (w 0x2640cf837b09ba 0x1a01ac19f08e2 0x42c1da4039895e 0x10c1f6403b820a) (w 0x41401d82ad0266 0x1c403583b48077 0x406f8ab480a3 0xd44d0801a80ab)))))) (q (q (q (q (q (w 0x1d7a01aca6d005a 0x11c22a83e90026 0x20a46d2843101ae 0x1fac5a18043006a) (w 0x3d346d785271016 0x40c448819b0f0e 0x1a0433d8cf303d6 0x128452f84df001a)) (q (w 0x25ac3b287c70dce 0x1f0c3d986030f8a 0x5c2f084051aee 0x19ec00040138002) (w 0x4c023c8f5006b 0x4202800d0a26 0x11d41a680ce8027 0x34405857d14da))) (q (q (w 0x5c33d81630002 0x180c52f800d0a26 0x178420287c30f66 0x14ac6488a33137a) (w 0x35dc3e2896b144a 0x20a202bc0130002 0x180c52f800d010a 0x10146bb87c30f66)) (q (w 0x1f6202cc0010bc2 0x19ec02c40638686 0x15e000801300ae 0x203c44a803b0fdd) (w 0x18fc1a683b48077 0x29fc77d810b020a 0x5c16886cd1ed2 0xec1c2868d001a)))) (q (q (q (w 0x10140068513002e 0x66c0008013137a 0x18a01dc0570332 0xb1c0e381130096) (w 0xbec0f58673058a 0x1fe43ed8373096e 0x66401d8821105a 0x26f402b819b030a)) (q (w 0x2e94000800d0026 0x13ea009c001001a 0x268420540198032 0x98431f80d11542) (w 0x202c41485a70032 0xeec00f867b11d6 0x342898017118a 0x1f143b2805500ca))) (q (q (w 0x4c2f384051f82 0xd447840138002 0x19e4000800d0026 0x40068cbb0002) (w 0x209c06187e88027 0x1b3c47a40199012 0x10200fc001001a 0x202c448803b86f2)) (q (w 0x400685b11c1a 0x1f1c3738701016a 0x400b801f1aee 0x20c06740418026) (w 0x41402180bb06a6 0x224403f87eb017a 0x34c346800d0076 0x5c53685530346))))) (q (q (q (q (w 0x34466c403b8002 0x169c0de85b90056 0x22440dd828d1efa 0x29b401d810500ba) (w 0x34c7e281a30aa6 0x35dc3e3871f0082 0x5c00f868d001a 0x2242015c0130002)) (q (w 0x23ac47682c905e6 0x2d401dc001001a 0x20a46bb87c70e02 0x2020c001001a) (w 0x2403c4043853e 0x6043f580bd010e 0xe9462686850086 0x1b0c0d78373080e))) (q (q (w 0xec2a980d3080a 0xac41480411f8a 0x4c00b88eb003e 0x2242004c001001a) (w 0x20a401d800904fe 0x4c475801f0056 0x19e4000800d002e 0x26000867b0002)) (q (w 0x2009c22b0159 0x45d2801f801a 0x3447540098012 0xee00688f48057) (w 0x2242020c00d1051 0x343f94043801a 0x12e00080090c92 0xaa02ac00d11d1)))) (q (q (q (w 0x23a202bc00101fe 0x10400f8845009e 0x3f043e387010056 0x4025800900ae) (w 0x24025805704fe 0x26000867b0002 0x200cc0191615 0x34454404b867a)) (q (w 0x433c8008809f 0x1142a486468013 0x26dc2d386170ac2 0x116363854d084e) (w 0x401d81030055 0x15c021800080af 0x231c00988ca80af 0x23a4085804c8027))) (q (q (w 0x13646488291016 0x4a00cc01911b5 0x2c2c00c804d176a 0x1fac0168acc8027) (w 0x23a2026cdaf0abe 0x66c6d240598d9e 0x3694000405d8002 0x2e4324801280c7)) (q (w 0x60c0cb867f0f8e 0x137c00740138002 0x1740318013001f 0x4e000802b0712) (w 0xed200dc02d0035 0xdc016c1db1f4e 0x360a01bc7290db6 0x10401b831706ba)))))))) (q (q (q (w 0x23a46d787eb0036 0x2324405855f1166 0x35c00b800d0d02 0x2e400980d301c6) (w 0x1f1c324802b0076 0x1f0c3d987c512d6 0x162009c0010cfe 0x65c0078019021e)) (q (w 0x1741c4804100c6 0x19fc3e380b90076 0x60c5fd400f8002 0x202c02688e88033) (w 0x5c00686810d9e 0x10400780d301be 0xa04015803b0032 0x25ac3d980570026))) (q (q (w 0x1f1c3e287c30ea6 0x192400080090cfe 0xec0228042801f 0x4582802b0fe6) (w 0x23c2009c00f0012 0x193c600401b801a 0x171c1ad8d83062a 0xac1c4801f0016)) (w 0xfcc02540378002 0xac01d801b006e 0x243400780010026 0x1f)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,983093),(1,16174981321),(2,176478126153745),(3,14631420108),(4,598069),(5,1736825),(6,1761401),(7,307040565577607425425668407336),(10,436884902009708561),(11,16107864185),(12,1441187618108071967),(13,131949516423254),(14,34155733401252737667211269),(15,1761333),(16,117111478222900),(18,60450903207243970324693021),(19,1013427027637182624),(20,5111761499349125181454081806344232),(21,126451958202454),(22,69823583609514499127689256),(23,66498779238544156535169137),(24,911223005000680860373295308841),(25,96718677764131257546309673),(26,712757),(28,981899631423725713),(30,1085491216865534097),(32,86869539471390),(33,105561237143616),(35,138552827412533),(36,121510330744989),(39,8120877123),(40,110510717607976),(42,123153423269974),(44,9335092950472994848854),(45,2535600816102031415762283904966687),(52,7416298264146329247796),(54,968391031363199133),(59,900801848755167366),(62,118211794599976),(71,20106723629185686712482752977600585759),(72,1085491219684466845),(75,841870561897551867150017929268),(81,16174882937),(84,7047507517652698464296),(85,479170744280093760136798083893159537147935),(86,16107888772),(87,869295895099056180),(92,238048629923869),(95,517249969179152949876126366038117977702416),(100,4362502177),(101,801735851965055028),(103,10671390806),(116,495212285887096527985060347924),(117,479138343962291096286975437379767795712031),(118,1261054627659644933),(119,86321663205428),(121,117107988783156),(122,86321663090740),(124,117108525670452),(125,117107988668468),(129,139103724642344),(144,71285530628461625143952281192840298527),(159,72846340749789057327202344),(175,139103723774005),(196,14362288180),(201,12987016787981905403921),(206,8302025743298309890193),(220,8121049174),(231,11073388584),(234,11611185204),(235,138002468020357),(236,11074052148),(237,127007888285736),(242,11745419304),(243,435607957182175925487082736131202659721247),(244,11208286248),(247,12616892456),(250,12987070831177366765599),(260,117112150016204),(262,6789194543930004275240),(263,8560118009300832780328),(264,119687567144357779625836585),(265,8560118003803140194344),(267,8560118009300698333224),(271,152464114477142015958780081212701322723377),(277,1139534415213011077),(278,12483674284),(281,10367633169960086642720),(286,309519165997400627436425879556),(288,1207024624592855044),(294,8744801627218558124072),(302,544992731664121864),(304,1080985420899664029),(305,124825649438156246720233486),(309,14020088499305101885472),(310,1135023664799686749),(313,1080950232232017972),(318,13577312601638340780073),(330,106114751782952),(332,132503634845736),(343,132504104607784),(347,1080992019110232105),(349,1711436583582441549),(350,905298849701363728),(351,1466420),(352,842263300809064500),(353,12013690932),(357,8523359642333554999349),(364,34155954870281758744846356),(368,1261037035473575953),(370,828760198978109492),(371,846774597487591476),(372,11806425149670160670751),(380,12415565864),(390,132506252312766),(402,11806208965891655467037),(408,8053776436),(415,846777896961876020),(416,139101174472756),(424,4103507276490550193378779082299520044358828076),(434,153937332404243),(438,3578997148810605887529),(439,9445602263833278537780),(446,1564844),(447,139104396050663),(451,139102582915136),(462,101165002293288),(471,129660688737417497971785757),(473,1153045214095024288),(474,9798992004),(478,16175079596),(503,7121240437007643189390),(516,2398355985746635161608),(523,70125999563390690931212341),(527,16175145000),(529,15638011944),(532,128108608430120),(533,65803925509050871031312208170699718687),(541,15053020595190753755202),(543,14362279988),(566,4464580493529634537520),(569,70124671235668553455927336),(578,71335183614897754350018680),(586,9335137989766125912128),(591,12987070831176427241489),(596,7140240110045289796707033200984080),(632,584376011005927966967048994868),(655,495219541471385778237427163196),(656,855785096216633384),(658,9224385467181551575197),(673,1153045213960806560),(679,12952436776),(690,9445872513899807907892),(692,1153054009718054952),(700,12953116724),(702,262472003637517751443241058334),(713,544992736026288148),(736,14429601924),(737,37782068079683264107937804),(739,139104396042430),(765,6789194542829217570856),(773,3568263527607189246879915393821370851401130001),(798,8302025743848468717728),(807,66801047699544089108652085),(833,72845455315073572302602373),(878,1842008532686258180),(881,563009333223923732),(883,3547445),(887,103915527053364),(893,3449113),(895,3514649),(896,3547417),(898,3547421),(903,309519165960660268824102510624),(908,3449129),(909,3481897),(911,3547433),(913,139100905914420),(914,1783483730447679532),(921,123709488275657),(925,2150190453584585897409895756611588),(931,846777894008979508),(937,3547457),(939,828760197904244788),(950,14610298737421724516418),(951,3318097),(985,3481969),(1038,1022420481855488052),(1052,106115557081140),(1056,1585335794821365789),(1063,4612194975767178092576),(1068,10920981455571303825425),(1091,1892404),(1113,1139537714418983069),(1114,139101174267956),(1116,12987016787981905764417),(1118,16980516916),(1120,80273342496888),(1158,876630),(1167,2892057),(1175,3416445),(1183,1130524467246309524),(1201,3416405),(1205,3514721),(1213,1441220604597739537),(1215,1013427027905683604),(1217,1153060608666992819),(1222,10331077467176272396308),(1246,68725986730013),(1247,9445818456958035165359),(1253,15089999660526313381934),(1266,3449161),(1271,262470492258846274375257702404),(1279,9445818460806795600017),(1283,828760198508224564),(1311,208923115102300),(1319,8322211925),(1334,120410818732189),(1336,3837283095438648672264),(1351,8855405546411947974813),(1357,15436791929),(1369,783720903834050612),(1371,137454121820307),(1375,139104395731121),(1385,1441220604597764125),(1389,10920940906132697063462),(1392,1878069769794723860),(1403,14429487224),(1416,1062973771168653364),(1434,138552827412601),(1435,138004548583588),(1445,4169401060404647960617),(1461,959367887646138420),(1462,11806425149670160670752),(1464,1884247),(1468,139103389237426),(1469,14429388830),(1478,2072769),(1484,153936527171616),(1505,1711436584052072507),(1509,2535563673064374704558034179661855),(1522,11806479192865621934111),(1538,462804790350056340991316879557594156417028),(1543,14905446628855839596585),(1547,4612100385331193577503),(1549,15973769406),(1550,119688268305299409180672066),(1559,3837283095438514454536),(1564,1153060609002537147),(1565,14647975849154721423392),(1567,140753663000735),(1571,12987070831177568526368),(1578,67797767473017683897881847506126766111),(1591,12987070831176964505665),(1597,7674638256168252850309),(1600,46525129998359798981596954183455735839),(1609,1153060609606516909),(1626,140749837844652),(1632,1878069770600488980),(1646,1044962122311262409),(1656,12953526324),(1657,126458199482470),(1658,16174817332),(1668,118761685926023),(1712,16980385982),(1739,1265580220472336404),(1745,1139534415213011092),(1772,237502900961340),(1787,106115556941876),(1788,1062977068563013765),(1797,972895731307413637),(1817,1441205211435089968),(1821,10920940906132697063460),(1822,127007888842789),(1837,1639371844329504829),(1843,623994323909315723726549590212),(1867,1261061224729313297),(1879,1787969188669833225),(1884,85769960726549),(1887,12819341489),(1920,5755947166927203590164),(1943,4464621008333759127584),(1966,1157564208629350464),(1984,1697925783357923348),(1999,3925084980185476502784120726723470467543597087),(2010,990910129816895621),(2018,963856087936049173),(2021,1044962122311213191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2612790 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xb2009c04f0001 0xed2016c5a71f96 0x169c0ed8fcb156e 0xde00586810ba6) (w 0x7c47588c911ea 0x240008013001e 0x982007c0010cf6 0xc2d3802d19ba)) (q (w 0x22cc40540138852 0x11b43e388e90172 0xa24000800b0cfe 0x171c44888f1063e) (w 0x57c01b837d0206 0x24165800f045e 0x11c000801f19e6 0x12ec01c400f803e))) (q (q (w 0x202c01787ea805b 0xc84327804100be 0x3cbc2c9825d062a 0x66c000800b0bc6) (w 0xe62f7837e806f 0x10401788590fd5 0xc5432782cd1f8a 0x66c7978037011e)) (q (w 0xa3400588ed1152 0x178c33f87c70e3e 0xe447880590002 0x57c0058b8d070e) (w 0x33cc165800f0002 0x3e0048001003e 0x2cd201bc5eb082d 0x19e4000801f001e)))) (q (q (q (w 0x34464400f8002 0xe6006880a803f 0x7c01580130015 0x3c4de80390012) (w 0x19e4000867b0002 0x6a42a1402b8002 0x3400588e90d86 0x1494003403b803e)) (q (w 0x25fc31e893f0412 0x102003c5530a1a 0x1a01dc0430076 0x1ccc7e288290346) (w 0xf2c733400781a6 0x1a3421485a7006e 0x7c0158055001e 0x2a6c01a80010012))) (q (q (w 0xac02a87330006 0xd40008009003e 0xe000800b027a 0x439980131535) (w 0x15400180390016 0x240158035003e 0x1c00540038002 0x1e0008009003e)) (q (w 0x7c00080a30035 0x6e00480138002 0x42f18f810cfd 0x2400780070076) (w 0xc000801b0afe 0xae19182e8800f 0x6c440582e10fd5 0x2c3998027035e))))) (q (q (q (q (w 0x1d4c380802b0086 0x178c003867f0f8e 0x7c001800f0036 0x3cba003c0010012) (w 0x6e00083230336 0x454d8e3d059d 0x19244de8039151e 0x13c0dc805b0082)) (q (w 0x178c33f87c70dce 0xfbc63d40278002 0xbc130809f019e 0x1b43f58a6d005a) (w 0xae02081a10c92 0x1f1c380801f1d2e 0x402185e30cfe 0x2164015402d862a))) (q (q (w 0x9c18a802d059a 0x16c4de8039003e 0x10c38f804f0372 0x178c33f87c70036) (w 0x15400580010026 0x3c0008009000e 0x6000867b0006 0x403e40038662)) (q (w 0x340008188800f 0x382a006c91d0013 0x3424460400f81f6 0x368c115850701e6) (w 0x22f4006401391fe 0x25ac45c401b8002 0x38ec27c871d0a4e 0x179414681bd0b5a)))) (q (q (q (w 0xb9c18a836c803f 0x34c15f8b79003e 0x2354268890905b2 0x221c000828d0042) (w 0x2274006801b1232 0x4c00080070012 0x400684d10012 0x7541b7822c8027)) (q (w 0x15944c1866b09e2 0x3d7455f84951872 0x41a083890c2e 0x22d40ec80ac8037) (w 0x34009801b0002 0x4443400d8012 0x24006843e8027 0x20742da400d8002))) (q (q (w 0xb0c07982e48037 0x3e000800e803f 0x2b4a00fc001003d 0xfc1094027851a) (w 0xae00081e905f2 0x141c00781090b81 0xfc14a820c801f 0x7a40f781cf1072)) (q (w 0xc479402d8002 0x148475f85fa8007 0x107c44e89190a3e 0xf84015802d0ba6) (w 0x2dac47983151182 0xbe400381ef003e 0xafc01088d5039e 0x400488871212)))))) (q (q (q (q (q (w 0x12d40508682800f 0x3e47da804902aa 0x543fa8af70002 0xb04173822d062a) (w 0x32c00788ff000e 0x400480f9057e 0x7e0ec8af6802b 0x560008009002a)) (q (w 0x9e4015c79d01d5 0x2e641b687010466 0xe2434683570602 0x1aca016c0010192) (w 0x2c4459b8c1b0cba 0x2bdc17683d71bf2 0x22fc488802d0c36 0x3440b83290a76))) (q (q (w 0x8447f800711aa 0x4004800f002a 0xd7c1ae802a805b 0x47c20487010466) (w 0xb9a015c53b0652 0xac06982bf005a 0x23fc0648015102e 0x23540038065001e)) (q (w 0x2448888bf0042 0x246400f8001001a 0x2bda00ac0010012 0x20d400a801f96d6) (w 0x2447982bf021e 0xf7c4f740158002 0x29c461785370a56 0xb64250801d1696)))) (q (q (q (w 0x137c0648015051a 0x19445f8911001a 0x242446a80070bbe 0x23cc00788ff110e) (w 0x1e00080090042 0x1c44e8cf1003d 0x400482bf11e6 0x1e000888716e2)) (q (w 0x85c122824d0035 0x25a006c001039e 0x44b1892f147e 0x1a4472d8694801f) (w 0x6e6cb898c802b 0x760c286ff0241 0x79a00fc00100d1 0x743a880ab123e))) (q (q (w 0x14cc427828d0afe 0x2c47240218336 0xb60008cf08057 0xafa017c00105cd) (w 0x40ea40358002 0xe600081d8806f 0x20e201dc0010ddd 0x4391403f8002)) (q (w 0x11600087468083 0x22d2023c0010ead 0x467a40498002 0x136000833e8097) (w 0x2aca027c001140d 0x42bc40578002 0x16e00080ee80b3 0x37da02ec001015d))))) (q (q (q (q (w 0x4139405f8002 0x19600080f480c7 0x8f2033c0010581 0x40e740698002) (w 0x1b600080c880d7 0x153a037c00105f1 0x40f740718002 0x1d6000839c80e7)) (q (w 0x22f203cc001027d 0x4065407b8002 0x3e0de800e8003 0x30fc01b861b0909) (w 0x26fc11640378bea 0x130c35f85690532 0x10ec297801480fb 0x15447f40158f4e))) (q (q (w 0x1fe00588f280ab 0x23fa021c0431139 0x7942394081802e 0x246448e841f0082) (w 0x1cc037806b006a 0x1c01540838012 0x474757821e810b 0x59c0928123072a)) (q (w 0x114c28d876d0afa 0x2104623814708ee 0x1d2c37c87930e0a 0x14cc66085c31bb2) (w 0xc5445f88ff102e 0x214036807501a6 0x13f448680090106 0x107c23981e50076)))) (q (q (q (w 0x1cc01a806f00d6 0x1da01dc0091232 0x15a403c807d0992 0x107c35f83bd044a) (w 0x1d4088803b1232 0xa01dc00900de 0xee01d80038012 0xd4027805b0769)) (q (w 0x83a02dc06f00ea 0x1bc157803f03ca 0x1c005889c807f 0x1ac039841f007e) (w 0x1c444d403f8076 0x2a201dc03b007e 0x79417a8af70046 0xd4004891d0082))) (q (q (w 0x1bc03a807300d6 0xaf40068cb48047 0x943c984230326 0x23fc40b85351982) (w 0x8c34686cd0012 0x34c0398315006a 0xec324806f00ea 0x214088805b0712)) (q (w 0x2bdc0288028801b 0x1bc03a850b0182 0x1b8a012c03b0c92 0x18475786eb0482) (w 0x235457b811d0022 0x1c140a38123004a 0x170c5708dd90df2 0x205c29f810f106a))))))) (q (q (q (q (q (q (w 0x8c3468009117e 0x44402d800d010a 0x1d40698073062a 0x36001806d00de) (w 0x1c00b80711139 0x36006803b0c92 0x2448c807b1239 0xc943ce8f9e802f)) (q (w 0x46440b87010a6a 0xe401780d300ca 0x643248035015a 0xc5414683970606) (w 0x22fc00e875116da 0x1b404284fd121a 0x2dec0068009002e 0x5c32480070102))) (q (q (w 0x10464940178012 0x1aec6b0838306fa 0x2448e8681002e 0x2f941088396802f) (w 0x12a200ccc811876 0x24bc3ce8c6f0576 0x30ec00ec6f90e02 0x14cc60787250ede)) (q (w 0x2f2c145828304f2 0xe4a011c533182e 0x1b419483af0ea2 0x2dea012c00d0a66) (w 0x2434036800d0046 0x22fc00b808509fa 0x30ec21540238012 0x95c4e580148053)))) (q (q (q (w 0x20d42be805704d6 0x139c06980010052 0x31bc2c484770576 0x258c49786fb12d6) (w 0x38cc3a5874d0ea2 0xd401288170046 0x13f4486806d001a 0x2447f8533117e)) (q (w 0x23fa00ac085002e 0x182a011c0090046 0x1e7463781f5093e 0x144bd80190e02) (w 0x1de400e400586ba 0xe6419389cb03ce 0x2fa00ecbcb0a66 0x31bc2c481f508ee))) (q (q (w 0x1d2c3a8892f12d6 0x2f2c1af8005003a 0x540118b7b0a66 0x2434036800d11fe) (w 0x22fc042801709fa 0x27fc0d940058012 0x2442fa84c30766 0x205a00ac3bd0d7e)) (q (w 0x1fd401e8eb90036 0xef400b806d0516 0x2400280851232 0x475c401b801a) (w 0x3a200ec03501a6 0x74006806d0036 0x240028919077a 0xdc00a401b810a))))) (q (q (q (q (w 0x75c57b40158d7e 0x6c1ad830d0d66 0x1435f83bd002a 0x1600483891232) (w 0x20408780211069 0x21427e890d000e 0x1400b8649117e 0x1c3a00ac00d0012)) (q (w 0xc5412b885900d2 0x7c017822d0fea 0xd403180670002 0x24242ec864900da) (w 0xe4008800d0026 0x67424b87f48003 0xc431688d50caa 0x149c29f8c1d102e))) (q (q (w 0x27942ec828d117e 0x6e3a787b30e9a 0x25404982bb1809 0x18bc131827d15b6) (w 0x213c5e187250e76 0x3b461d83650036 0x21427e890d00da 0x4c48485d9117e)) (q (w 0x24bc4b187490012 0x1d3437d87190e96 0x54019874f0f66 0x34002828d002e) (w 0xed200ec00916f6 0x5c08881090002 0x38ea000c009000a 0x446a82b7001e)))) (q (q (q (w 0x1bf438d87b306a2 0xc9c40b80190df2 0x1b45b68027062a 0x22fc04284fd121a) (w 0x176400b828d0c92 0x340098909000a 0x600e835d0012 0x320461d801b109d)) (q (w 0x1b4000874d0df6 0x21400b84fd121a 0x140098909117e 0x740048015001a) (w 0x6001800916f6 0x315402981230db9 0x1c143c9811d028e 0x6146ec8cc10e02))) (q (q (w 0x2434006805504da 0xe4024804f0022 0x11c069804d062a 0x1fc0848111076a) (w 0x4021802d006a 0x32d2001c0070056 0x12c48c80030d86 0x22fc41a8817123a)) (q (w 0xe402780490012 0x1740848111076a 0xd403f8043005a 0x3c02001c0070002) (w 0x164022805f1d72 0x2c44e8835005a 0x1c0158003149e 0x2dec47940018002)))))) (w 0x1c005800102c6 0x1316e2 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h44 h59 h64 h75 h81 h91 h111 h114 h122 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612790 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3946,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1014 u28 28),Z1815,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z270 u5 5),Z4045,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1191,(R u101 Z1987 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R Z508 u76 76),Z4139,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1447,(R u75 Z2205 75),Z3439⟩,⟨(R u12 Z782 12),(R u91 Z1596 91),Z2437,Z3713⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3966,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1853,Z2795⟩,⟨⟨Z336,Z4079,Z336,Z336⟩,Z1219,Z2028,Z3204⟩,⟨Z618,Z1512,(R u101 Z2311 101),Z3517⟩,⟨Z806,Z1653,(R Z2485 u111 111),Z3811⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3993,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1086 21),(R u101 Z1891 101),(R u127 Z2850 127)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R Z4098 u124 124),(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u121 Z1268 121),Z2053,(R u127 Z3299 127)⟩,⟨Z689,Z1539,Z2354,Z3608⟩,⟨Z897,(R Z1735 u50 50),Z2626,Z3861⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4025,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u21 Z1142 21),(R u101 Z1933 101),Z2907⟩,⟨⟨(R u12 Z472 12),Z4119,(R u12 Z472 12),(R u12 Z472 12)⟩,(R Z1336 u122 122),Z2135,Z3331⟩,⟨Z723,(R (R Z1575 u27 27) u63 63),Z2375,Z3654⟩,⟨Z946,Z1773,Z2664,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3950,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,Z1825,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z291,Z4065,Z291,Z291⟩,Z1197,(R u101 Z2000 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u91 (R u75 Z554 75) 91),(R Z4151 u124 124),(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,(R u85 Z1481 85),Z2251,Z3488⟩,⟨Z786,Z1606,(R (R Z2458 u44 44) u64 64),Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3971,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1066 85),Z1863,Z2803⟩,⟨⟨Z366,Z4083,Z366,Z366⟩,Z1223,Z2034,(R Z3209 u122 122)⟩,⟨Z645,Z1516,Z2330,Z3524⟩,⟨Z813,Z1657,(R u114 Z2573 114),Z3818⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4003,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u85 Z1107 85),(R u101 (R Z1904 u69 69) 101),Z2859⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4104,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u121 Z1280 121),Z2057,Z3306⟩,⟨Z697,Z1543,Z2361,Z3614⟩,⟨Z921,Z1751,(R Z2641 u123 123),Z3866⟩⟩,⟨⟨⟨Z174,Z4030,Z174,Z174⟩,(R u85 Z1158 85),(R u101 Z1937 101),Z2911⟩,⟨⟨Z478,Z4124,Z478,Z478⟩,(R Z1340 u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3341⟩,⟨(R Z746 u11 11),(R u91 Z1580 91),Z2379,Z3661⟩,⟨(R u91 Z970 91),Z1791,(R u114 Z2674 114),Z3907⟩⟩⟩,⟨⟨⟨⟨Z35,Z3955,Z35,Z35⟩,Z1038,(R Z1840 u44 44),Z2768⟩,⟨⟨(R Z298 u69 69),Z4069,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1202,Z2017,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u91 (R u75 Z558 75) 91),(R Z4156 u124 124),(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,(R u85 Z1493 85),(R (R Z2273 u76 76) u124 124),Z3496⟩,⟨(R u12 Z790 12),(R (R Z1628 u28 28) u64 64),Z2474,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3976,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),Z1867,(R Z2832 u63 63)⟩,⟨⟨Z400,Z4089,Z400,Z400⟩,Z1227,Z2045,(R u127 (R Z3259 u123 123) 127)⟩,⟨Z654,Z1527,Z2340,Z3551⟩,⟨Z823,(R u37 (R u1 Z1672 1) 37),(R u114 Z2586 114),Z3828⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4013,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1111 85),(R u37 Z1908 37),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z450 65),Z4109,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u121 Z2093 121),Z3318⟩,⟨Z709,Z1547,Z2367,Z3618⟩,⟨(R u114 Z925 114),(R u114 Z1755 114),(R Z2646 u123 123),Z3876⟩⟩,⟨⟨⟨Z183,Z4036,Z183,Z183⟩,(R u85 Z1170 85),(R u101 Z1941 101),(R u121 Z2942 121)⟩,⟨⟨Z492,Z4129,Z492,Z492⟩,(R u91 (R u75 Z1381 75) 91),Z2161,Z3395⟩,⟨(R u75 Z756 75),(R u91 Z1585 91),Z2386,Z3668⟩,⟨(R u91 Z982 91),Z1799,Z2680,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3959,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1044 21),Z1846,(R u114 Z2791 114)⟩,⟨⟨Z331,Z4074,Z331,Z331⟩,Z1215,Z2022,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44),(R Z4162 u124 124),(R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44)⟩,Z1503,(R u37 Z2278 37),Z3510⟩,⟨(R u12 Z795 12),(R (R Z1632 u28 28) u64 64),Z2479,Z3762⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3981,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1081 21),(R u37 Z1875 37),(R u127 Z2840 127)⟩,⟨⟨Z404,Z4094,Z404,Z404⟩,Z1231,Z2049,(R u127 Z3292 127)⟩,⟨(R Z669 u69 69),Z1533,Z2344,Z3569⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),(R (R u114 Z2592 114) u122 122),Z3832⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4021,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 Z1130 21),(R u37 Z1912 37),Z2887⟩,⟨⟨(R u12 Z463 12),Z4114,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1316,(R u121 Z2106 121),Z3323⟩,⟨Z719,Z1552,Z2371,Z3635⟩,⟨(R u114 Z929 114),Z1760,Z2654,Z3896⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4040,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1187,(R u37 Z1961 37),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z504,Z4135,Z504,Z504⟩,(R u91 Z1422 91),(R Z2168 u122 122),Z3433⟩,⟨(R u12 Z778 12),(R u127 Z1589 127),Z2395,Z3696⟩,⟨Z1002,Z1810,(R u114 Z2689 114),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3947,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1015 u28 28),Z1817,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z284,Z4046,Z284,Z284⟩,Z1193,(R u101 Z1988 101),(R u121 Z3137 121)⟩,⟨⟨(R Z511 u76 76),Z4148,(R Z511 u76 76),(R Z511 u76 76)⟩,(R u21 Z1449 21),(R u75 Z2211 75),Z3456⟩,⟨(R u12 Z783 12),(R u127 (R u91 Z1597 91) 127),Z2439,Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3968,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1060 85),Z1854,(R u114 Z2796 114)⟩,⟨⟨Z346,Z4080,Z346,Z346⟩,Z1220,Z2029,(R Z3205 u122 122)⟩,⟨Z619,Z1513,(R u101 Z2320 101),Z3519⟩,⟨Z807,Z1654,(R Z2486 u111 111),Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3995,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),(R u101 Z1894 101),Z2851⟩,⟨⟨(R u65 Z437 65),Z4099,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1271 121),Z2054,(R u127 Z3300 127)⟩,⟨Z690,Z1540,Z2356,Z3610⟩,⟨(R Z906 u50 50),(R Z1737 u50 50),Z2627,Z3862⟩⟩,⟨⟨⟨Z160,Z4027,Z160,Z160⟩,Z1154,(R u101 Z1934 101),Z2908⟩,⟨⟨(R u12 Z473 12),Z4120,(R u12 Z473 12),(R u12 Z473 12)⟩,(R Z1337 u122 122),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3333⟩,⟨Z724,(R (R Z1576 u27 27) u63 63),Z2376,Z3656⟩,⟨(R Z962 u27 27),Z1774,Z2665,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3951,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1029,Z1830,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z293,Z4066,Z293,Z293⟩,Z1199,(R Z2009 u111 111),(R u121 Z3150 121)⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z4152,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,(R u85 Z1482 85),Z2254,Z3489⟩,⟨Z787,Z1609,(R (R Z2460 u44 44) u64 64),Z3746⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3972,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1068 85),Z1864,Z2806⟩,⟨⟨Z379,Z4084,Z379,Z379⟩,Z1224,Z2042,(R Z3210 u122 122)⟩,⟨Z647,Z1518,Z2332,Z3525⟩,⟨Z817,Z1658,(R u114 Z2574 114),Z3823⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4006,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u85 Z1108 85),Z1905,Z2871⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4105,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1288,Z2058,Z3310⟩,⟨Z698,Z1544,Z2362,Z3615⟩,⟨(R u114 Z922 114),(R u114 Z1752 114),(R Z2642 u123 123),Z3868⟩⟩,⟨⟨⟨Z177,(R Z4031 u124 124),Z177,Z177⟩,(R u85 Z1159 85),(R u101 Z1938 101),(R u121 Z2939 121)⟩,⟨⟨Z479,Z4126,Z479,Z479⟩,(R u91 Z1372 91),Z2144,Z3375⟩,⟨(R Z749 u11 11),Z1582,Z2380,Z3663⟩,⟨(R u91 Z971 91),Z1796,(R u114 Z2676 114),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3956,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1039,(R Z1842 u44 44),(R Z2776 u50 50)⟩,⟨⟨Z317,Z4070,Z317,Z317⟩,Z1205,Z2019,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R u75 Z560 75) u76 76),(R Z4157 u124 124),(R (R u75 Z560 75) u76 76),(R (R u75 Z560 75) u76 76)⟩,Z1496,(R (R Z2274 u76 76) u124 124),Z3500⟩,⟨Z792,(R (R Z1629 u28 28) u64 64),Z2475,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3977,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),Z1868,(R u127 Z2837 127)⟩,⟨⟨Z401,Z4090,Z401,Z401⟩,Z1228,Z2046,(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩,⟨Z660,Z1529,Z2341,Z3564⟩,⟨(R Z824 u76 76),(R u101 (R u65 Z1692 65) 101),(R (R u114 Z2588 114) u122 122),Z3829⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4017,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1112 85),(R u37 Z1909 37),Z2882⟩,⟨⟨Z459,Z4110,Z459,Z459⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u121 Z2096 121),Z3319⟩,⟨Z710,Z1548,Z2368,Z3619⟩,⟨Z926,Z1756,Z2647,Z3878⟩⟩,⟨⟨⟨Z186,Z4037,Z186,Z186⟩,(R u85 Z1171 85),Z1957,(R u121 Z2943 121)⟩,⟨⟨Z495,(R Z4130 u124 124),Z495,Z495⟩,(R u91 (R u75 Z1384 75) 91),(R Z2164 u122 122),Z3399⟩,⟨(R u75 Z761 75),(R u127 (R u91 Z1586 91) 127),Z2387,Z3670⟩,⟨(R Z985 u81 81),Z1800,Z2683,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3961,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1046 21),Z1848,(R u114 Z2792 114)⟩,⟨⟨Z333,Z4075,Z333,Z333⟩,Z1216,Z2023,Z3192⟩,⟨⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z4163,(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44)⟩,Z1504,(R u37 Z2291 37),Z3512⟩,⟨(R u12 Z796 12),Z1635,(R Z2482 u111 111),Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3983,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1082 21),(R u37 (R Z1888 u5 5) 37),(R u127 Z2841 127)⟩,⟨⟨Z405,Z4095,Z405,Z405⟩,Z1233,Z2050,(R u127 Z3293 127)⟩,⟨(R Z670 u69 69),Z1536,Z2345,Z3570⟩,⟨(R u21 (R u1 Z842 1) 21),Z1712,(R (R u114 Z2593 114) u122 122),Z3854⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4022,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1131 21),(R u37 Z1913 37),Z2888⟩,⟨⟨Z469,Z4115,Z469,Z469⟩,Z1325,(R u121 Z2109 121),Z3325⟩,⟨Z720,Z1553,Z2372,Z3639⟩,⟨(R Z930 u81 81),Z1765,Z2655,Z3897⟩⟩,⟨⟨⟨(R Z192 u76 76),Z4041,(R Z192 u76 76),(R Z192 u76 76)⟩,Z1188,(R u37 Z1969 37),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z505,Z4136,Z505,Z505⟩,(R u91 Z1425 91),(R Z2169 u122 122),Z3434⟩,⟨Z779,(R u91 Z1591 91),Z2400,Z3707⟩,⟨Z1008,Z1811,Z2692,Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3948,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1018,Z1818,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z287,(R Z4047 u124 124),Z287,Z287⟩,Z1195,(R u101 Z1996 101),(R u121 Z3138 121)⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z4149,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,(R u21 Z1461 21),(R (R Z2217 u111 111) u123 123),Z3458⟩,⟨(R u12 Z784 12),(R u127 (R u91 Z1598 91) 127),(R (R Z2456 u44 44) u64 64),Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3969,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),Z1859,(R u114 Z2797 114)⟩,⟨⟨(R Z352 u69 69),Z4081,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1221,Z2030,(R Z3206 u122 122)⟩,⟨Z621,Z1514,(R Z2325 u111 111),Z3521⟩,⟨Z811,Z1655,Z2487,Z3816⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3997,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u85 Z1104 85),(R u101 Z1895 101),(R u127 Z2852 127)⟩,⟨⟨(R u65 Z440 65),Z4100,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2055,Z3304⟩,⟨Z691,Z1541,Z2358,Z3612⟩,⟨(R Z908 u50 50),Z1749,Z2630,Z3863⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4028,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u85 Z1156 85),(R u101 Z1935 101),Z2909⟩,⟨⟨(R u12 Z474 12),(R Z4121 u124 124),(R u12 Z474 12),(R u12 Z474 12)⟩,(R Z1338 u122 122),(R (R Z2139 u41 41) u44 44),Z3337⟩,⟨Z734,(R (R Z1578 u27 27) u63 63),Z2377,Z3658⟩,⟨(R u91 Z967 91),Z1775,Z2666,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1036,Z1831,Z2753⟩,⟨⟨(R Z296 u69 69),Z4067,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1200,Z2011,Z3158⟩,⟨⟨(R u75 Z556 75),Z4154,(R u75 Z556 75),(R u75 Z556 75)⟩,(R u85 Z1487 85),Z2260,Z3491⟩,⟨(R u12 Z788 12),Z1620,(R (R Z2461 u44 44) u64 64),Z3752⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3974,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1865,Z2812⟩,⟨⟨Z384,Z4085,Z384,Z384⟩,Z1225,Z2043,(R u127 Z3239 127)⟩,⟨Z648,Z1519,Z2333,Z3536⟩,⟨Z818,Z1659,(R u114 Z2577 114),Z3824⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4009,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),(R u37 Z1906 37),Z2875⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4107,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1305,Z2059,(R Z3316 u124 124)⟩,⟨Z700,Z1545,Z2365,Z3616⟩,⟨Z923,Z1753,(R Z2644 u123 123),Z3874⟩⟩,⟨⟨⟨Z179,Z4032,Z179,Z179⟩,(R u85 Z1167 85),(R u101 Z1939 101),(R u121 Z2940 121)⟩,⟨⟨Z484,Z4127,Z484,Z484⟩,(R u91 (R u75 Z1373 75) 91),Z2147,Z3380⟩,⟨(R u75 Z751 75),(R u127 Z1583 127),Z2381,Z3665⟩,⟨Z972,Z1797,(R u114 Z2677 114),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3957,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1040,(R Z1843 u44 44),(R Z2778 u50 50)⟩,⟨⟨Z320,Z4072,Z320,Z320⟩,Z1213,Z2020,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R u12 (R Z586 u11 11) 12) u28 28),Z4158,(R (R u12 (R Z586 u11 11) 12) u28 28),(R (R u12 (R Z586 u11 11) 12) u28 28)⟩,Z1500,(R (R Z2275 u76 76) u124 124),Z3501⟩,⟨Z793,(R Z1630 u64 64),Z2476,Z3760⟩⟩,⟨⟨⟨Z87,(R Z3978 u124 124),Z87,Z87⟩,(R u21 Z1079 21),Z1869,Z2838⟩,⟨⟨Z402,Z4092,Z402,Z402⟩,Z1229,Z2047,(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩,⟨(R Z665 u69 69),Z1530,Z2342,Z3566⟩,⟨(R Z825 u76 76),(R u101 (R u65 Z1698 65) 101),(R (R u114 Z2589 114) u122 122),Z3830⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4019,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1128,(R u37 Z1910 37),(R Z2884 u64 64)⟩,⟨⟨(R u12 Z460 12),(R Z4111 u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,(R (R Z1313 u25 25) u58 58),(R u121 Z2100 121),Z3321⟩,⟨Z713,Z1549,Z2369,Z3620⟩,⟨(R u114 Z927 114),(R u114 Z1757 114),Z2652,Z3879⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4038,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1180,Z1958,(R u121 Z2944 121)⟩,⟨⟨Z502,Z4131,Z502,Z502⟩,(R (R u91 Z1389 91) u123 123),(R Z2166 u122 122),Z3417⟩,⟨(R Z774 u111 111),Z1587,Z2389,Z3689⟩,⟨Z989,Z1801,(R u114 Z2685 114),(R Z3915 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3963,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1050 21),Z1849,Z2793⟩,⟨⟨Z334,(R Z4076 u124 124),Z334,Z334⟩,Z1217,Z2025,Z3193⟩,⟨⟨(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44),(R Z4165 u124 124),(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44)⟩,Z1507,(R (R Z2299 u41 41) u61 61),Z3514⟩,⟨Z797,Z1645,(R Z2483 u111 111),Z3764⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3987,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1083 21),(R u101 Z1889 101),Z2842⟩,⟨⟨Z406,Z4096,Z406,Z406⟩,Z1234,Z2051,(R u127 Z3294 127)⟩,⟨Z671,Z1537,Z2346,Z3602⟩,⟨Z883,Z1723,Z2594,Z3859⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4023,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u21 Z1132 21),(R u37 Z1915 37),Z2890⟩,⟨⟨(R u12 Z470 12),Z4117,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1326,Z2112,Z3327⟩,⟨Z721,Z1556,Z2373,Z3645⟩,⟨Z936,Z1770,Z2656,Z3900⟩⟩,⟨⟨⟨(R Z193 u76 76),Z4043,(R Z193 u76 76),(R Z193 u76 76)⟩,Z1189,(R u37 Z1970 37),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R Z506 u76 76),Z4137,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1431,Z2170,Z3436⟩,⟨Z780,(R u127 (R u91 Z1592 91) 127),(R Z2408 u63 63),Z3708⟩,⟨(R Z1011 u28 28),Z1813,(R Z2698 u124 124),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3949,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1019,Z1822,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z288,Z4048,Z288,Z288⟩,Z1196,(R u101 Z1997 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u75 Z551 75),Z4150,(R u75 Z551 75),(R u75 Z551 75)⟩,(R u85 Z1475 85),Z2250,Z3467⟩,⟨Z785,(R u127 Z1599 127),(R Z2457 u44 44),Z3724⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3970,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1064 85),Z1862,(R u114 Z2798 114)⟩,⟨⟨Z353,Z4082,Z353,Z353⟩,Z1222,Z2031,(R Z3207 u122 122)⟩,⟨Z622,Z1515,Z2329,Z3522⟩,⟨Z812,Z1656,(R u121 (R u114 Z2516 114) 121),Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3999,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1106 85),(R u101 Z1898 101),Z2855⟩,⟨⟨(R u65 Z441 65),Z4103,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2056,Z3305⟩,⟨Z694,Z1542,Z2359,Z3613⟩,⟨Z920,(R u114 Z1750 114),Z2639,Z3864⟩⟩,⟨⟨⟨Z173,Z4029,Z173,Z173⟩,(R u85 Z1157 85),(R u101 Z1936 101),Z2910⟩,⟨⟨(R u12 Z475 12),Z4122,(R u12 Z475 12),(R u12 Z475 12)⟩,(R Z1339 u122 122),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3339⟩,⟨Z740,(R (R Z1579 u27 27) u63 63),Z2378,Z3660⟩,⟨Z969,Z1788,Z2667,Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3954,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1037,(R Z1839 u44 44),Z2767⟩,⟨⟨(R Z297 u69 69),Z4068,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1201,Z2016,Z3178⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z4155,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,(R u85 Z1490 85),(R (R Z2272 u76 76) u124 124),Z3495⟩,⟨(R u12 Z789 12),(R Z1627 u28 28),Z2472,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3975,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,Z1866,Z2813⟩,⟨⟨Z396,Z4086,Z396,Z396⟩,Z1226,Z2044,(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩,⟨Z651,Z1525,Z2335,Z3546⟩,⟨Z819,(R u37 (R u1 Z1666 1) 37),(R u114 Z2583 114),Z3825⟩⟩,⟨⟨⟨Z141,(R Z4011 u124 124),Z141,Z141⟩,(R u85 Z1110 85),(R u37 Z1907 37),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z449 65),Z4108,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2060,Z3317⟩,⟨Z707,Z1546,Z2366,Z3617⟩,⟨(R u114 Z924 114),(R u114 Z1754 114),(R Z2645 u123 123),Z3875⟩⟩,⟨⟨⟨Z180,Z4035,Z180,Z180⟩,(R u85 Z1168 85),(R u101 Z1940 101),(R u121 Z2941 121)⟩,⟨⟨Z491,Z4128,Z491,Z491⟩,(R u91 (R u75 Z1375 75) 91),Z2156,Z3390⟩,⟨Z753,(R u91 Z1584 91),Z2383,Z3666⟩,⟨(R u91 Z980 91),Z1798,Z2679,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3958 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1041,(R Z1844 u44 44),(R u114 Z2790 114)⟩,⟨⟨(R Z323 u5 5),Z4073,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1214,Z2021,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u44 44),Z4159,(R (R u12 (R Z587 u11 11) 12) u44 44),(R (R u12 (R Z587 u11 11) 12) u44 44)⟩,Z1501,Z2276,Z3506⟩,⟨(R u12 Z794 12),(R (R Z1631 u28 28) u64 64),Z2478,Z3761⟩⟩,⟨⟨⟨Z88,Z3979,Z88,Z88⟩,(R u21 Z1080 21),Z1870,Z2839⟩,⟨⟨Z403,Z4093,Z403,Z403⟩,Z1230,Z2048,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨(R Z666 u69 69),Z1532,Z2343,Z3568⟩,⟨(R Z826 u76 76),(R u101 (R u65 Z1703 65) 101),(R (R u114 Z2591 114) u122 122),Z3831⟩⟩,⟨⟨⟨Z151,Z4020,Z151,Z151⟩,Z1129,(R u37 Z1911 37),(R Z2885 u64 64)⟩,⟨⟨(R u12 Z462 12),Z4112,(R u12 Z462 12),(R u12 Z462 12)⟩,(R (R Z1314 u28 28) u58 58),(R u121 Z2102 121),Z3322⟩,⟨Z718,Z1550,Z2370,Z3632⟩,⟨(R u114 Z928 114),(R u114 Z1758 114),Z2653,Z3881⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4039,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1182,(R u37 Z1960 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z503,Z4134,Z503,Z503⟩,(R u91 Z1421 91),(R Z2167 u122 122),Z3432⟩,⟨Z777,(R u127 Z1588 127),Z2391,Z3694⟩,⟨Z1001,Z1808,(R u114 Z2686 114),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3964,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1052 21),Z1851,Z2794⟩,⟨⟨Z335,Z4077,Z335,Z335⟩,Z1218,Z2026,Z3198⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z1511,(R u101 Z2310 101),Z3515⟩,⟨Z805,Z1650,(R Z2484 u111 111),Z3810⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3990,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u21 Z1085 21),(R u101 Z1890 101),(R u127 Z2849 127)⟩,⟨⟨(R u1 Z411 1),(R Z4097 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 (R u91 Z1265 91) 121),Z2052,(R u127 Z3298 127)⟩,⟨Z688,Z1538,Z2348,Z3604⟩,⟨Z894,Z1727,Z2613,Z3860⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4024,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1140 21),(R u101 Z1932 101),Z2906⟩,⟨⟨(R u12 Z471 12),Z4118,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1328,Z2117,Z3328⟩,⟨Z722,Z1561,Z2374,Z3651⟩,⟨Z943,Z1771,Z2657,Z3901⟩⟩,⟨⟨⟨Z247,Z4044,Z247,Z247⟩,Z1190,(R u101 Z1985 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R Z507 u76 76),(R Z4138 u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,(R (R Z1446 u76 76) u124 124),(R (R (R Z2192 u11 11) u41 41) u44 44),Z3437⟩,⟨Z781,(R u127 Z1595 127),Z2435,Z3710⟩,⟨(R Z1013 u28 28),Z1814,Z2700,Z3944⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
