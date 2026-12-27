import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2687855 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123159664394326) (lf 57349) (lf 57349)) (lf 62126769446929) (lf 119311441649815) (lf 3195179)) (node (lf 96217938927759) (lf 1548349) (lf 1843297) (lf 3490145)) (node (lf 8191210140627843072142) (lf 811075) (lf 62129722662989) (lf 10940039198)) (node (lf 8560081976655523119240) (lf 7315497029) (lf 7315628093) (lf 15772057652))) (node (node (node (lf 1089541) (lf 131956697071716) (lf 1089541) (lf 1089541)) (lf 3959857203) (lf 1008925627905638600) (lf 3359031)) (node (lf 172051) (lf 106115557138605) (lf 1876069) (lf 3211631)) (node (lf 29139809902597) (lf 56630687883271) (lf 7584210991) (lf 136350046027806)) (node (lf 4094042157) (lf 7449731143) (lf 141303889133792) (lf 12885450816))) (node (node (lf 2617319431) (lf 34638307581975) (lf 6510321741) (lf 3547567)) (node (lf 5838921751) (lf 106115691405495) (lf 131407143297191) (lf 3449251)) (node (lf 56627600613383) (lf 119311039013063) (lf 132507192107217) (lf 1335403)) (node (lf 4228259887) (lf 53331750395921) (lf 3514795) (lf 14362001475))) (node (node (lf 1140924421) (lf 136902151184567) (lf 6376087639) (lf 3490125)) (node (lf 18790662152) (lf 106115691389089) (lf 136904835899593) (lf 3441023)) (node (lf 1384489) (lf 12175328519692063703106) (lf 2039989) (lf 126455112319016)) (node (lf 8781505959783715618958) (lf 132506252353681) (lf 3522845) (lf 14362935382)))) (node (node (node (node (lf 548883) (lf 15772336214) (lf 548883) (lf 548883)) (lf 132503030849705) (lf 122060287959190) (lf 3326251)) (node (lf 927837191354310790) (lf 499771) (lf 1585320401457348688) (lf 3375461)) (node (lf 123708011454609) (lf 1459208065340948484) (lf 7315693645) (lf 105563719991326)) (node (lf 385069) (lf 14832771277) (lf 208914457788476) (lf 12214362166))) (node (node (node (lf 4630585349) (lf 131956831289446) (lf 4630585349) (lf 4630585349)) (lf 92484965266054652776169490) (lf 6241869907) (lf 3506487)) (node (lf 3556941829) (lf 35738356244511) (lf 1603336999258325028) (lf 3375473)) (node (lf 55528894275589) (lf 127007486189767) (lf 132507192058063) (lf 12215148598)) (node (lf 7315234853) (lf 14027448519) (lf 3162371) (lf 117660629778496))) (node (node (lf 4765048839) (lf 1396149973036613654) (lf 123709890928845) (lf 3342661)) (node (lf 118208171532435) (lf 106115691307167) (lf 127558852591782) (lf 3187075)) (node (lf 88859811084653856798556166) (lf 128106595147913) (lf 9445818464107210014928) (lf 16643981347)) (node (lf 7449468967) (lf 123709085573321) (lf 3326221) (lf 15301640259))) (node (node (lf 110512261111943) (lf 136901614280873) (lf 6376054815) (lf 3277139)) (node (lf 6107160603) (lf 106115288670369) (lf 132506789159081) (lf 86871082516496)) (node (lf 1333091880732508196) (lf 1925325) (lf 136354744402100) (lf 136350717116456)) (node (lf 35737416622097) (lf 6107586579) (lf 3227941) (lf 1638507)))) (node (node (node (node (lf 1335429) (lf 126458870415456) (lf 1335429) (lf 1335429)) (lf 132503030833321) (lf 119311441764553) (lf 3326257)) (node (lf 7674638256168252850312) (lf 4362575917) (lf 9445746397716005191888) (lf 3539301)) (node (lf 319523) (lf 125908377215173) (lf 132507057627309) (lf 14228373534)) (node (lf 1417379) (lf 15906611405) (lf 25636487262) (lf 117659958689846))) (node (node (node (lf 10000343173) (lf 16643981419) (lf 10000343173) (lf 10000343173)) (lf 1387141674136125476) (lf 14967087323) (lf 3309887)) (node (lf 2080563219) (lf 4362592303) (lf 1892455) (lf 3482023)) (node (lf 125905424130181) (lf 127007083520135) (lf 1076488969238724782) (lf 1597603)) (node (lf 11879686285) (lf 16040714439) (lf 3252619) (lf 12885778496))) (node (node (lf 10134610055) (lf 104465954168998) (lf 6510338139) (lf 3293511)) (node (lf 118209782210711) (lf 35738356260913) (lf 128108608659625) (lf 3416479)) (node (lf 100616656707719) (lf 128107668906121) (lf 9445818464106941382832) (lf 105564391079976)) (node (lf 11879702695) (lf 123709085556937) (lf 3375385) (lf 876611))) (node (node (lf 756683911430455428) (lf 1116998273120764072) (lf 123710025195679) (lf 3490135)) (node (lf 1279055281267048460) (lf 9445602264933595545760) (lf 1925227) (lf 105562780467216)) (node (lf 101716705222823) (lf 1794243) (lf 3080313) (lf 13087703092)) (node (lf 26941055115281) (lf 990910679573102740) (lf 3227943) (lf 14363033686)))) (node (node (node (node (lf 1597575) (lf 136354475212896) (lf 1597575) (lf 1597575)) (lf 132504104607913) (lf 123709622493385) (lf 3424565)) (node (lf 10134659219) (lf 4094074925) (lf 9445746397715736690848) (lf 3457383)) (node (lf 1368227) (lf 8412634141899923931268) (lf 1957999) (lf 126454441230366)) (node (lf 1532079) (lf 5436465223) (lf 141303956250849) (lf 12214689846))) (node (node (lf 11074183301) (lf 1387141674136010772) (lf 6510321755) (lf 3408193)) (node (lf 3691241495) (lf 4228309039) (lf 1612349146651181094) (lf 3252619)) (node (lf 30239724216359) (lf 8486430125394151096454) (lf 1657386792662171728) (lf 14362632278)) (node (lf 15906349229) (lf 1712209) (lf 3350935) (lf 1638467))) (node (node (lf 13356032135) (lf 106115288719541) (lf 53332690001951) (lf 3244363)) (node (lf 963870385950048390) (lf 175926223028272) (lf 136904835915977) (lf 3539325)) (node (lf 127005875298439) (lf 8560262138234951729288) (lf 679987) (lf 14228455464)) (node (lf 11745419407) (lf 123709085556881) (lf 3490073) (lf 16107724912))) (node (node (lf 9887797121270329483268) (lf 4228341787) (lf 122610245099679) (lf 3318163)) (node (lf 10551816850382935736334) (lf 1597507) (lf 1941739) (lf 117657408552976)) (node (lf 101716168319113) (lf 5436448837) (lf 17249018073) (lf 123157382692916)) (node (lf 62125695672337) (lf 1540282755446358086) (lf 3424553) (lf 1736811))))) (node (node (node (node (node (lf 155653) (lf 125358687682646) (lf 155653) (lf 155653)) (lf 91882494582086001678942224) (lf 122609976533143) (lf 3244331)) (node (lf 113810124972175) (lf 35738222026805) (lf 53332690051153) (lf 3514795)) (node (lf 106113677910161) (lf 1614019) (lf 62129722662957) (lf 92369580261406)) (node (lf 8560118005452542083208) (lf 7315628109) (lf 25502253148) (lf 131953475846196))) (node (node (node (lf 872488965) (lf 136354743648356) (lf 872488965) (lf 872488965)) (lf 3557187603) (lf 1117012018962530504) (lf 3408183)) (node (lf 3556941843) (lf 103916332548268) (lf 59930162274341) (lf 3285391)) (node (lf 55528894308389) (lf 12027664488512300269574) (lf 7449927759) (lf 11275624488)) (node (lf 7315267629) (lf 7449862223) (lf 141303889133760) (lf 13087801408))) (node (node (lf 4764803079) (lf 1396149973036711974) (lf 794717) (lf 3178821)) (node (lf 47832447049751) (lf 106115691405471) (lf 130857454854342) (lf 3473785)) (node (lf 56628540203047) (lf 128107132035271) (lf 141303419363537) (lf 1925283)) (node (lf 7449485359) (lf 62128917192721) (lf 3547567) (lf 14362894422))) (node (node (lf 2751537157) (lf 136901614297257) (lf 52232909938719) (lf 3359055)) (node (lf 18790645768) (lf 106115691323553) (lf 128108474212521) (lf 3473791)) (node (lf 26940786663461) (lf 1695949) (lf 1876181) (lf 11275165736)) (node (lf 1450033) (lf 8855446076609906966728) (lf 3522847) (lf 15034024032)))) (node (node (node (node (lf 9518817198302440767492) (lf 131955757547606) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106114751783057) (lf 118761685827734) (lf 3457327)) (node (lf 26939175837705) (lf 35738221977645) (lf 193520556818512) (lf 3391845)) (node (lf 105563922088080) (lf 117111747322053) (lf 7315693613) (lf 10603749406)) (node (lf 876591) (lf 15906513101) (lf 208914457788476) (lf 13087719478))) (node (node (node (lf 2483200005) (lf 136354877866086) (lf 2483200005) (lf 2483200005)) (lf 1482805) (lf 6241869851) (lf 3522871)) (node (lf 3556941829) (lf 4362592315) (lf 13134568224772871192612) (lf 3408241)) (node (lf 88253503491431971867082756) (lf 113812943986823) (lf 131407143362735) (lf 12886237248)) (node (lf 7315365933) (lf 16040730831) (lf 3187075) (lf 123158187999296))) (node (node (lf 10134560903) (lf 105015777091735) (lf 121510666338508) (lf 3162439)) (node (lf 118209782145171) (lf 105015911309471) (lf 130857387475110) (lf 3219847)) (node (lf 88859811120685952352403462) (lf 114912455598217) (lf 9445818464107210014896) (lf 16644333688)) (node (lf 4228243471) (lf 132505178595529) (lf 3522835) (lf 15302418532))) (node (node (lf 110510650499205) (lf 136902151184553) (lf 6375989279) (lf 3359063)) (node (lf 10404369013426501148690) (lf 141300197695665) (lf 136904835670185) (lf 10939924496)) (node (lf 1333088032240467976) (lf 1695939) (lf 2039929) (lf 100067638165556)) (node (lf 62126769446959) (lf 12470404365078690807826) (lf 3309861) (lf 1925320)))) (node (node (node (node (lf 1597573) (lf 15033262176) (lf 1597573) (lf 1597573)) (lf 106114751766673) (lf 123709622509769) (lf 3227955)) (node (lf 7674638256168252833928) (lf 4362575917) (lf 8302034753247350751392) (lf 3359079)) (node (lf 417827) (lf 117111478853765) (lf 1080994218402152620) (lf 117658348077086)) (node (lf 1532077) (lf 15906480269) (lf 25636487230) (lf 123157516910646))) (node (node (node (lf 11074084997) (lf 16644923512) (lf 11074084997) (lf 11074084997)) (lf 1387141674136125460) (lf 14967070875) (lf 3326271)) (node (lf 3691175955) (lf 4362592287) (lf 56631493189671) (lf 3359091)) (node (lf 6641602578041397330052) (lf 127008023109831) (lf 1974385) (lf 1638563)) (node (lf 15906250925) (lf 16040845519) (lf 3260675) (lf 15772155968))) (node (node (lf 11208351879) (lf 104465954168982) (lf 53332690034719) (lf 3342663)) (node (lf 118209782145159) (lf 1441187619047702576) (lf 136905372803303) (lf 3441021)) (node (lf 127005875314855) (lf 8560262142083443769540) (lf 9445818463007429755056) (lf 11274838056)) (node (lf 12819243183) (lf 132505178579145) (lf 3408153) (lf 1925187))) (node (node (lf 900799099506311300) (lf 4228358203) (lf 123710025162959) (lf 3539287)) (node (lf 1279072875734843412) (lf 9445602264933595480224) (lf 893035) (lf 13087408144)) (node (lf 97318121824393) (lf 1925339) (lf 3080313) (lf 13423247412)) (node (lf 62125695672361) (lf 1761367) (lf 3309863) (lf 15034122336)))) (node (node (node (node (lf 1335443) (lf 126459138850916) (lf 1335443) (lf 1335443)) (lf 132504104607889) (lf 136904298930389) (lf 3473717)) (node (lf 10403111059) (lf 499765) (lf 9445746396616225063072) (lf 3178861)) (node (lf 1351717) (lf 8412670172895966150788) (lf 7584211047) (lf 10604077086)) (node (lf 1925295) (lf 6376005711) (lf 141303956250817) (lf 15772074038))) (node (node (lf 13221798021) (lf 846777897163456660) (lf 6510321755) (lf 3440961)) (node (lf 5838725143) (lf 4228309023) (lf 1612345298024710182) (lf 3375481)) (node (lf 56628003282983) (lf 8486466157489704943750) (lf 1657386792662171696) (lf 15033720928)) (node (lf 15906218125) (lf 62128917192783) (lf 3416479) (lf 1638595))) (node (node (lf 1122313) (lf 101717107974313) (lf 6510338127) (lf 3260747)) (node (lf 153933104447496) (lf 175926223011888) (lf 136904835915945) (lf 3359103)) (node (lf 6715398561535624495238) (lf 8560262142083443769480) (lf 203416228479026) (lf 117659019165736)) (node (lf 16040452263) (lf 132506252353737) (lf 3522841) (lf 16643981379))) (node (node (lf 112161729912964) (lf 12819341499) (lf 122609976598687) (lf 3375457)) (node (lf 88521357615255) (lf 565315) (lf 1958123) (lf 126453501706256)) (node (lf 101716705222793) (lf 6241787981) (lf 17249018041) (lf 125356405981236)) (node (lf 35737416572945) (lf 1540282755446358038) (lf 3457321) (lf 1925332))))) (node (node (node (node (node (lf 286727) (lf 126458199326806) (lf 286727) (lf 286727)) (lf 91882494649641645491191824) (lf 122060287959238) (lf 3260715)) (node (lf 783713206245908614) (lf 4362575931) (lf 1585320401457348688) (lf 3539297)) (node (lf 123705863954577) (lf 1630403) (lf 7584194637) (lf 98966650126366)) (node (lf 8560118009301034123400) (lf 100344827939109294114897932) (lf 25502253116) (lf 136351522422836))) (node (node (node (lf 1409359877) (lf 15435915366) (lf 1409359877) (lf 1409359877)) (lf 3959873587) (lf 1794139) (lf 3424567)) (node (lf 172037) (lf 1564735) (lf 1603340847750594628) (lf 3309935)) (node (lf 55528088969221) (lf 12027736546106338197510) (lf 7449927727) (lf 12080021539)) (node (lf 4094009381) (lf 7449731087) (lf 141303889002688) (lf 13423345728))) (node (node (lf 2617434119) (lf 1396149973036711958) (lf 761933) (lf 3227973)) (node (lf 84023517546408279781031942) (lf 106115691372719) (lf 130857454854310) (lf 3506553)) (node (lf 56628540137479) (lf 128107668906183) (lf 141303419347177) (lf 16107044899)) (node (lf 4228243495) (lf 12396644407632502292496) (lf 3383707) (lf 15033172035))) (node (node (lf 2751602697) (lf 106115288703145) (lf 6376087583) (lf 3178833)) (node (lf 1269787) (lf 141300197744817) (lf 136905372803273) (lf 3506559)) (node (lf 22542605918217) (lf 1679555) (lf 1876149) (lf 15771959336)) (node (lf 35737416622121) (lf 6107619411) (lf 3178789) (lf 15302459492)))) (node (node (node (node (lf 1106053) (lf 136353804124246) (lf 1106053) (lf 1106053)) (lf 132504104607919) (lf 122060220711062) (lf 3178801)) (node (lf 7674566190327676371080) (lf 4362575925) (lf 193520556802128) (lf 3424613)) (node (lf 123156108132496) (lf 125907840344261) (lf 110016382146554406048989228) (lf 13087522846)) (node (lf 10994736881380318609442) (lf 14832738501) (lf 208914457788476) (lf 13423263798))) (node (node (node (lf 4630683653) (lf 16107044971) (lf 4630683653) (lf 4630683653)) (lf 33538661834789) (lf 6376087579) (lf 3211583)) (node (lf 98966046916740) (lf 35738356211743) (lf 1603340847750348836) (lf 3441009)) (node (lf 88255274378863047984037892) (lf 127008023060679) (lf 1080995317913796814) (lf 548899)) (node (lf 11879686309) (lf 14027448463) (lf 3195139) (lf 125357211287616))) (node (node (lf 11208302727) (lf 101717107859607) (lf 1826911) (lf 3211591)) (node (lf 100615985488007) (lf 105015642808479) (lf 132506789404901) (lf 3375485)) (node (lf 100617059377319) (lf 128107668971721) (lf 8892402629997261095088) (lf 98967321215016)) (node (lf 7449600047) (lf 132506252353743) (lf 3277079) (lf 15435874371))) (node (node (lf 110512261111941) (lf 864792845495992488) (lf 105784551419033653416149022) (lf 3408215)) (node (lf 120409073901723) (lf 7121298999747529801888) (lf 9150666052579048063144) (lf 92368640737296)) (node (lf 1333091880732508168) (lf 1794255) (lf 3080313) (lf 105565196386356)) (node (lf 62125695688721) (lf 14832804037) (lf 3326245) (lf 16107765872)))) (node (node (node (node (lf 1204359) (lf 15772418144) (lf 1204359) (lf 1204359)) (lf 132504104607917) (lf 136904298930391) (lf 3375413)) (node (lf 1543675923) (lf 532541) (lf 9445746397716005191840) (lf 3408231)) (node (lf 811043) (lf 125907571875973) (lf 1080994218401956012) (lf 123155906297886)) (node (lf 1925293) (lf 8707854109071898083468) (lf 25636356158) (lf 125356540198966))) (node (node (node (lf 13221568645) (lf 136355548954736) (lf 13221568645) (lf 13221568645)) (lf 1387137825643986964) (lf 122060556427418) (lf 3350935)) (node (lf 5838659603) (lf 4228341815) (lf 61029808136231) (lf 3391859)) (node (lf 8412526040113556504708) (lf 127008023044231) (lf 62129856946225) (lf 1736739)) (node (lf 12684992677) (lf 16040714383) (lf 3293443) (lf 131954281152576))) (node (node (lf 11208417415) (lf 101167352037526) (lf 53332690001999) (lf 3162443)) (node (lf 819742003734659206) (lf 1441187619047702576) (lf 132506789404873) (lf 3473789)) (node (lf 127004935774343) (lf 7969930299079227113608) (lf 811091) (lf 13087604776)) (node (lf 16040468655) (lf 114912724066449) (lf 3424537) (lf 1597547))) (node (node (lf 1140957189) (lf 4094124083) (lf 123710025162911) (lf 3440987)) (node (lf 1279072875734794252) (lf 9445602264933327044768) (lf 909419) (lf 13422952464)) (node (lf 128104984289447) (lf 1053962173398220994) (lf 3080313) (lf 14228553780)) (node (lf 35737416605713) (lf 52232641470535) (lf 3375401) (lf 15302557796)))) (node (node (node (node (lf 1597587) (lf 15301697636) (lf 1597587) (lf 1597587)) (lf 8855234388183685070992) (lf 136903762026697) (lf 3506485)) (node (lf 84672462880915) (lf 499757) (lf 6913040483) (lf 3309933)) (node (lf 29140078370853) (lf 1630279) (lf 62129856897103) (lf 15771877406)) (node (lf 1053944579064430754) (lf 7449747535) (lf 141303956119745) (lf 131953610063926))) (node (node (lf 7231862348606289805445) (lf 1499191) (lf 761947) (lf 3506497)) (node (lf 3691175943) (lf 4228243487) (lf 1612349146650951718) (lf 3408249)) (node (lf 30239321546759) (lf 119310502125765) (lf 1657386792661942320) (lf 15302156388)) (node (lf 1433647) (lf 62127843434513) (lf 3449251) (lf 1736771))) (node (node (lf 1140924423) (lf 136901614297269) (lf 53332689936415) (lf 3293515)) (node (lf 18790662164) (lf 106115691421873) (lf 128108608430249) (lf 3383707)) (node (lf 8486285992611741450374) (lf 8560262142083443753096) (lf 2040037) (lf 123156577386536)) (node (lf 16040583343) (lf 123709085524113) (lf 3293467) (lf 16644595832))) (node (node (lf 1171471) (lf 12685107355) (lf 1008928926708908190) (lf 3408225)) (node (lf 8191210140627843104918) (lf 581699) (lf 1941613) (lf 15771762704)) (node (lf 6789194545579406164104) (lf 7315529805) (lf 16711884985) (lf 126455917625396)) (node (lf 62126769446953) (lf 1540278906820018198) (lf 3522857) (lf 16107864176))))) (node (node (node (node (node (lf 548871) (lf 14362173526) (lf 548871) (lf 548871)) (lf 106114751783081) (lf 999917878962077846) (lf 3309867)) (node (lf 927837190414786694) (lf 4094124085) (lf 193520556818524) (lf 3342691)) (node (lf 123708011454623) (lf 1613893) (lf 7584194605) (lf 100066161770526)) (node (lf 8560118009301034107016) (lf 14027432133) (lf 25502122044) (lf 105565330604086))) (node (node (node (lf 2483101701) (lf 15772467302) (lf 2483101701) (lf 2483101701)) (lf 3691405331) (lf 6376104027) (lf 3473719)) (node (lf 434197) (lf 35738356244535) (lf 1603340847750594596) (lf 3342703)) (node (lf 55528894341157) (lf 118211393167559) (lf 110620845065368920025317422) (lf 12080930868)) (node (lf 3020201997) (lf 100949364644900102929432590) (lf 141303352131776) (lf 14228652096))) (node (node (lf 4764917767) (lf 1396146124410372118) (lf 123709890978005) (lf 3293509)) (node (lf 100615985488019) (lf 106115691372703) (lf 1071984270166769830) (lf 3539321)) (node (lf 88858040197222780681601030) (lf 119310502125705) (lf 141303419314353) (lf 16107462768)) (node (lf 3154436111) (lf 12396716465226540220432) (lf 3178761) (lf 15033983072))) (node (node (lf 9740061023700435124228) (lf 136902151184565) (lf 6376054863) (lf 3244369)) (node (lf 3959676955) (lf 106115557105825) (lf 136905372803241) (lf 3539327)) (node (lf 26940786647049) (lf 1794253) (lf 1745077) (lf 131952670539816)) (node (lf 62125695688745) (lf 5839151123) (lf 3195173) (lf 15436677222)))) (node (node (node (node (lf 1204357) (lf 125359358771296) (lf 1204357) (lf 1204357)) (lf 106114751766697) (lf 123709622509781) (lf 3211569)) (node (lf 7674638247921714299016) (lf 4362575925) (lf 123710025212113) (lf 3457381)) (node (lf 303139) (lf 112713432342661) (lf 132507057823949) (lf 13423067166)) (node (lf 1433773) (lf 15906480325) (lf 7449862207) (lf 14228570166))) (node (node (node (lf 4630814725) (lf 16108052592) (lf 4630814725) (lf 4630814725)) (lf 33538661720085) (lf 12765570287955625000986) (lf 3277119)) (node (lf 1237015) (lf 4362592311) (lf 1062977070777794724) (lf 3457393)) (node (lf 95119098552453) (lf 118210990497927) (lf 1080995317913600174) (lf 1335363)) (node (lf 12685025453) (lf 14966972615) (lf 3227907) (lf 126456722931776))) (node (node (lf 13355786375) (lf 855785096552431766) (lf 53332690034775) (lf 3227975)) (node (lf 118208171532423) (lf 1581121) (lf 128108608659657) (lf 3391869)) (node (lf 127005338443943) (lf 119311039013001) (lf 9445818464107209818288) (lf 100066832859176)) (node (lf 91277957943850287122137102) (lf 123709085573265) (lf 3326231) (lf 15436636262))) (node (node (lf 110512261177481) (lf 1116998273120780468) (lf 123710025195735) (lf 3424599)) (node (lf 102265185853586) (lf 9445602264933595545776) (lf 9150666052578913616040) (lf 98965710602256)) (node (lf 1333091880732491784) (lf 1925327) (lf 3080313) (lf 12080144436)) (node (lf 35737416605737) (lf 14295802005) (lf 3211559) (lf 16644636792)))) (node (node (node (node (lf 1335431) (lf 131956428636256) (lf 1335431) (lf 1335431)) (lf 106114751733905) (lf 136903762043081) (lf 3391797)) (node (lf 82814444134824463330082835) (lf 4094074925) (lf 9445746397716005126304) (lf 3424615)) (node (lf 1351843) (lf 117111747289221) (lf 1067481769849749676) (lf 125354929586206)) (node (lf 1433763) (lf 1695823) (lf 210014103650366) (lf 126456051843126))) (node (node (lf 10000375941) (lf 11363464594523139899412) (lf 1810525) (lf 3375425)) (node (lf 2080563207) (lf 4228341791) (lf 1612349146651181126) (lf 3539315)) (node (lf 1368103) (lf 7896134315035445444742) (lf 62129856716849) (lf 1736867)) (node (lf 15906218149) (lf 8781650092566125265038) (lf 3326211) (lf 136352327729216))) (node (node (lf 13355901063) (lf 104465886920854) (lf 6510338135) (lf 3195211)) (node (lf 963857191810515078) (lf 175926223028284) (lf 132506789404841) (lf 3506557)) (node (lf 127005875364007) (lf 8560226109437932765320) (lf 811059) (lf 13423149096)) (node (lf 12819226791) (lf 132506252353741) (lf 3473689) (lf 16107044931))) (node (node (lf 5167521805) (lf 4228341811) (lf 123710025097375) (lf 3211615)) (node (lf 1302559) (lf 9445602263833815416992) (lf 876643) (lf 14228258832)) (node (lf 101716168335497) (lf 1679437) (lf 3080313) (lf 117659824472116)) (node (lf 62126769446957) (lf 52232641372183) (lf 3408169) (lf 15436775526)))) (node (node (node (node (lf 873787397950718084) (lf 15772450916) (lf 873787397950718084) (lf 873787397950718084)) (lf 3691421747) (lf 136904298930377) (lf 3522869)) (node (lf 1220629) (lf 106115557187765) (lf 106993846205060452603936802) (lf 3342701)) (node (lf 55528357437477) (lf 56630687948871) (lf 7584211023) (lf 131951999451166)) (node (lf 3288703013) (lf 6375989319) (lf 141303419248833) (lf 136351656640566))) (node (node (lf 1543577607) (lf 34638307680295) (lf 6510321741) (lf 3522881)) (node (lf 5838659591) (lf 96111964126363120197550110) (lf 128108608413863) (lf 3424633)) (node (lf 56628540153895) (lf 128106595147973) (lf 1657386792527724592) (lf 15436374118)) (node (lf 3288719399) (lf 62128917192781) (lf 3482023) (lf 1736899))) (node (node (lf 2751537159) (lf 106115288719529) (lf 6510338079) (lf 3342667)) (node (lf 153933104447496) (lf 106115691389105) (lf 132506789388489) (lf 3408255)) (node (lf 8486322024707295297670) (lf 745539) (lf 2040021) (lf 125355600674856)) (node (lf 16040452239) (lf 132505178546321) (lf 3326235) (lf 1736904))) (node (node (lf 87420906365063) (lf 104466222637210) (lf 1004422578034032798) (lf 3440993)) (node (lf 8191210140627843104910) (lf 680003) (lf 7584194661) (lf 136349106503696)) (node (lf 8560118009301034123428) (lf 6241755205) (lf 1153058409375531192) (lf 12080472116)) (node (lf 62125695639569) (lf 1540282755446259734) (lf 3162411) (lf 16644735096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb5a1f1c34d07c5 0x11541fc4837855a 0x1b0433f4839863e 0xaec2ca483b8baa) (w 0x20fe26e8356907b 0x1aac420c6d10d15 0x171433583fe9087 0x159c18d48458ba2)) (q (w 0x11641ff48478aca 0x212e36e866a9093 0x1b3a426c6dd0c41 0x214633e884f8da2) (w 0x10fc429c4870b06 0x146c2c948558a12 0xfec42585d090af 0x16f4370859490b3))) (q (q (w 0x11c41ba466f8cde 0x15641fd485b88ee 0x217e10f824490bb 0x1b34430c6dd0db5) (w 0x11a42c3859510c7 0x11cc193840690cb 0x21a642786aa90cf 0x8ca435c5390b06)) (q (w 0x2ec424486d814e 0x171436d85969093 0xb0c164819c90df 0x21c624e84b68587) (w 0x1edc3d2841d0f4d 0x1b6c36e86ba90e7 0x18da43bc57110eb 0x1afc2b9486f90de)))) (q (q (q (w 0x19fe33f88798b7a 0x206439081070f6d 0x21f6368863890f7 0x19ea43fc6cb0cad) (w 0x220e36d88818dba 0x1acc2ad48858916 0x1b6c2ca46b38b8a 0x1862443c6370b8a)) (q (w 0x213430a46198d82 0x222e275857e9113 0x1322440c8810cd5 0x1a0c340488d82a6) (w 0x185a448c63d111f 0xb4e169889390fa 0x8d244ac32d0815 0x22142ca4897804a))) (q (q (w 0x226635e8572910b 0xcbc203489b8b76 0x227e1578594913b 0x18ea450c6dd0c6d) (w 0x229616c88a390f2 0x1b6c2e2863705b1 0x22a636e86cc914f 0x15fa455c84d0c6d)) (q (w 0x115c24448ad89ca 0x22be107819c8913 0x8d444dc89b0c2d 0x71c12148b1843e) (w 0xc2c1f841c78396 0x188631082428397 0x1aa2459c21f0469 0x22de34988b58dba))))) (q (q (q (q (w 0x197245cc6d10d55 0x6341b086070cf2 0xe961d285909177 0x18260c685b90c11) (w 0x22f630b86d10d79 0x165a45fc5570951 0xe1c1ad48c18a36 0x16e42e7438786b2)) (q (w 0x230e36886168b9f 0x1f763a587dd003d 0x93a462c32f0815 0x228436d48c7829a) (w 0x232645385969143 0x232e27f851b10d5 0x60a466c219030d 0x1afa467c1170232))) (q (q (w 0x234e31d88d18d82 0x1d1a46ac6dd0d25 0x63246bc8cf09d2 0x10dc24d46078c0e) (w 0x22d645a86da91b3 0xec429848db8a7a 0x237e2cf855091bb 0x952470c38f0a91)) (q (w 0xe341ba48e382a6 0x126424d83af0862 0x229e453885691cb 0x1c36380870d003d) (w 0x152a473c44301e9 0x23a62748187036e 0x23ae27482190309 0x1b4a476c8ab05ad)))) (q (q (q (w 0x161c11986198c32 0x23be05384430536 0x1b0436948f1843e 0x8e430c858691e7) (w 0x23de2af87de91eb 0x18e447cc2af05ad 0x87c11986170b76 0x23f6221858691f7)) (q (w 0x90a47fc1e305b5 0x87c476c2af11da 0x21f643e86ce9203 0x1b442fb490385ae) (w 0x115c1fc49058c2e 0x24262e2866b120f 0x1a861b0887f0d41 0x1b04312490b8a4e))) (q (q (w 0x1ae42d746258dc2 0x243e0058603121b 0x14540d981b7030d 0x2c48686588a2b) (w 0x21442c3490d86c2 0x244610f823090a3 0x1882489c2810b09 0x155c12146218b8a)) (q (w 0x245e10f8242922b 0x165248cc1230951 0x117c442491b9106 0x16e42db48858566) (w 0x16e634186708b6f 0x26c06c46718c52 0x247e0918168923b 0x19ac2e2867b090d)))))) (q (q (q (q (q (w 0x248e15789169243 0xb5a492c1230959 0xb5a493c4871122 0x121a449c2331126) (w 0x6cc2a4485190a2 0x24a62a485170aa2 0x10741a085510ff9 0x7440b8815a9257)) (q (w 0x24b643e858482e3 0x23b2497c28f05b6 0x91a476c21f051e 0x30410f83ff0ce2) (w 0x141c2c2467188ae 0x24ce22184869263 0x1e9a49ac5350b09 0x9ac3c7877511da))) (q (q (w 0x23b609b815304d2 0x1e3a2edc5c30bb5 0x24e6130893791e2 0xcdc49dc4790811) (w 0x1c440fd86f707be 0xe2c442892f06ea 0x152c1dc83a909fa 0xe2e3fd83050aa2)) (q (w 0x22160fe84ff125d 0x113422b84090fe1 0x17041dc86810916 0xb6c27e863d0a92) (w 0x1ff41c581e3125e 0x9b4147824d110a 0x23b43ac89390f4e 0x15742be87750fea)))) (q (q (q (w 0x12fc02c85610abe 0xd043ef426d8982 0x24ac3ef43418a92 0x13f449781e30717) (w 0xd0644287fd0682 0x1d640a989010f1d 0x12fc09b828f0682 0x54c49b43418982)) (q (w 0x1a060f1891e8b83 0x19412980af01c1 0x86c0ce86f70582 0x1fc2476c7fb042a) (w 0x15543ef83f9065a 0x160c29f84a70906 0x175c47687fd09fe 0x19ac34586cf0d5a))) (q (q (w 0x17142dd85bd0b7e 0x17d42fb85f90bf6 0x78c0e8815b0d02 0x16409b8119063a) (w 0x16122dec7590246 0x23ba2ebc6d50536 0x16fc34784a70aae 0x1d6427f81230bae)) (q (w 0x17042de838b0b82 0x1fd41a087a70982 0x15fc2b087750aba 0x9b613684bf0abe) (w 0xd062d885af0015 0xbba1c5c29b0b0d 0x5aa2d7c1d703a2 0x13fc3f645b1826e))))) (q (q (q (q (w 0x19407045bd8fca 0x170630486a68b7f 0xee42ebc4fd0a99 0x1a061c085828bf3) (w 0xb5a345c1530ead 0x1a2c3c648ed852a 0x17f62e185fc8d17 0x187a315c5c30c55)) (q (w 0x243c0c645c38b86 0x180e301818c9203 0x67232cc65906c1 0x1b3c2c3490f853e) (w 0x1ac4357492b8b76 0x185c36885d28d5f 0x171436d889e8c2f 0x24de12e8252925f))) (q (q (w 0x2a49cc0b90491 0x24e22d4c5ab0b52 0x1ac42fd45ab8576 0x24f605783fe8bf7) (w 0x23e449fc92b0c71 0x250e05e80e09283 0x9222eac6c10ba9 0x4640b842ad855a)) (q (w 0x149c15585c082e3 0x17062c88595039a 0x1f7a4a2c21f048d 0x1c424a3c7f1065a) (w 0x14dc245494988be 0xff42ac82468a6f 0x16ec36785829297 0x25362ae87f48b77)))) (q (q (q (w 0x110c2c1494f89fe 0x23ba4a7c94f12a3 0x15843ba89070ab2 0x1b342e2866b063a) (w 0x15ec12948ef929e 0x253e05480e28af7 0x15ee2ca82a50af5 0x122c2c281e30bf1)) (q (w 0x18dc33d86cd05b6 0xffc057857a8bf3 0x17e42e2866b0db6 0x166c3d3828f08ae) (w 0x19c43c788ef0ffa 0x130425f8137063a 0x251c13685610eea 0xffc440848a84db))) (q (q (w 0x171605782528af7 0x402136c55f04d9 0x1d422fcc0ff123a 0x2142335c78702a6) (w 0x117c338c4430536 0x23be27f85829103 0x247628382990b09 0x19de1b0887f0ced)) (q (w 0xb6a43fc0af07f9 0xa84487494783f6 0x164445a853a921f 0x255629081e712a7) (w 0x124a4abc8890465 0xc1c1f8495988ea 0x25762fe816892b7 0x1a224afc29505b5))))))) (q (q (q (q (q (q (w 0xacc2ca49618dba 0x129a4b2c46912c7 0x25a611a89678aae 0x1904360861f0d1a) (w 0x35a30fc6d90da6 0x12da4b5c01b002e 0x243a4b6c3fd0aaa 0x25be17a82f10416)) (q (w 0x22ea4b8c51b0b21 0x1b6a073c0e701d2 0xf6c27640e992c2 0x164236dc35506b2) (w 0x104c36d48db91b6 0x258636086e08db7 0x35e007800d01ad 0x16144b9c8f30d19))) (q (q (w 0x25de239840492eb 0x102a4bcc46f0809 0x19437a497b8196 0x25fe05d871092fb) (w 0x1a4a4c0c55f0ee9 0x12e42c286939152 0x952454c49d09fe 0x14ba4c1c05700b2)) (q (w 0x149445d49858762 0x1b0435649878a46 0x13fc25c86970a76 0x262628d88a88d5b) (w 0x1ab624e851b0d59 0x14ea4c5c4691079 0x146c25b498d9086 0x264628d853a931f)))) (q (q (q (w 0x1a324c9c3d10935 0x25cc253468d8d82 0x162e285811f0b16 0x1c124b0c9610d2d) (w 0x216e3b8878110b6 0xbc417b82150585 0x1a663588698932b 0x162a4cbc4750931)) (q (w 0x11cc24c458b853a 0x13943fe4999879a 0x13fc2c2499b8fbe 0x102c25f8254933b) (w 0x267e0578254897f 0xfc2347c6b10d1d 0x74417a49a1886e 0x268e150890f0586))) (q (q (w 0xbc417b82130585 0x82c04081e08427 0xa8448789a30586 0xa942e240818426) (w 0xb1410a819c83c3 0x82e17882f70582 0x171609b831d0991 0x1afa4d1c15704a1)) (q (w 0x15b42c386bf91e6 0x269642586ba91e7 0x16524d3c56d07f6 0x103c20449a990ee) (w 0xc4019823a9357 0x26b6038835a8477 0x26be3fe851b0fed 0x13224d8c4691351))))) (q (q (q (q (w 0x26942b649b3809e 0x137c1ed8550934b 0x16de2db800a936b 0x243a4dbc6bf0ad9) (w 0xb1448749b9841a 0x21924ddc2f705ea 0x76c12848658566 0x26fe24e84b8937b)) (q (w 0xd6a4e0c6bb0ad9 0x22e429d49c38662 0x190431f46cf8d9e 0x22e624e84ba8c7f) (w 0xb0e08382c305e9 0x1a5a4e2c05504a1 0x66415146978d82 0x19042f142a3831e))) (q (q (w 0x1b0620f88ac8bc7 0x82a4e3c2b31149 0xbda4dcc9bb1372 0x1652150c2a1042a) (w 0x13ec29849bb88d2 0x14b627d852c8a63 0xce219dc3050675 0xc1419b4339860a)) (q (w 0xc6e181831a866f 0xc62423c303108d 0x104c43343198606 0x56e08c815a90cf) (w 0x5720afc11902bd 0x13ec297415d8232 0x144e27c85128a5f 0x4ca28bc4f90a2d)))) (q (q (q (w 0x45c09a4133822e 0x237627d88dc826b 0x1b024c2c4fb1309 0x13cc28646c18b32) (w 0x51e08881468a1b 0x5220a5c1110295 0x44c11441498222 0xfae17f83ea8453)) (q (w 0xc92191c2fd0645 0x43c095432585fa 0xc2617d83088257 0x127a293c4f50a4d) (w 0x43c096449f89ee 0x23a610888e8825b 0x1452472c30311c9 0x40c109451589f2))) (q (q (w 0xe9623383a48427 0x2024c3c4f5130d 0x15844c040818206 0x16d62da800a9393) (w 0x2a2d6c5ad0015 0x172c04b400b8b66 0x16ce2ff818c812f 0x6322e5c6010319)) (q (w 0x182c0e7418d8c0a 0x8a63098228839f 0xd822ffc65506c1 0x196c1b046018cae) (w 0x182e32e83608c0b 0xe121b0c65f06c1 0x198c1d343858cc2 0xfae33483ea874f)))))) (q (q (q (q (q (w 0x127a217c675085d 0x1ad42ad449f8d0e 0x156e35b855a8c27 0x184a1d3c6dd074d) (w 0x1ac40e746138da2 0x176634185d8839f 0x17821c2c6830709 0x190404b45e18c82)) (q (w 0x1906364864a812f 0x17fa2d9c6c90b65 0x1b2c2f345ff8d92 0x16b636585ac8bcf) (w 0x18022e5c6cb0b95 0x1ae42f446018d96 0x17c635c85f08bd3 0x193a322c6b90c89))) (q (q (w 0x1ae4114464b8d72 0x2e351800a8453 0x18120c6c6a30319 0x19e42ee46058d46) (w 0x191e33c86468bbb 0x16d2327c6790ca1 0x19e430545b58cf2 0x18ce31a86328c17)) (q (w 0x177a2f6c6350bd9 0x18d42e445df8c6a 0x184631a86108b93 0x7a1b5c36b003d) (w 0x1f5400f43038606 0xbe617c801e8c6b 0x7a182c305003d 0xdc400f436586ca)))) (q (q (q (w 0x19463aa801e86e3 0x7a32ac7cb003d 0x1efc00f46578f76 0x19763d1801e8cb7) (w 0x7a32fc7d9003d 0x1e2c00f46618f86 0x19a63e7801e8cc7 0x7a33ac7c7003d)) (q (w 0x1bcc00f46798ee2 0x7600e8374803f 0xdd2341c73106e9 0x641ba40138026) (w 0xdd63a186828033 0xbe231ac7410c69 0x45424f42f98e5e 0x127e3918650822b))) (q (q (w 0x195a328c73d0ca9 0x1cdc32d46558e66 0x196e395865c8caf 0x198232ec7470cbd) (w 0x1ca4331465f8e72 0x198e39f86688cc3 0x19e2334c73b0ce9 0x1bac00f46758e4e)) (q (w 0x19e60918968803f 0x8c2341c8a305b5 0x2402343c123117e 0x484351c2230442) (w 0xd72358c2390466 0x1ad61ed84df0622 0x1a1e46188410d0d 0x4c00c801d0fb9))))) (q (q (q (q (w 0x259c11846b79066 0x1b6436985c30d1a 0x1ae609184ff0b0a 0x1b26373862b0489) (w 0x1b2e2b788bd0465 0x234c16b46d1843e 0x1bae15986dd8ae2 0x1bce1ed84e906b5)) (q (w 0x1df2394c28d0dd5 0x164a397c7830a36 0x190c18447318a32 0x240239fc5ff024a) (w 0xd0209dc13b0282 0xefc1b047418166 0x29407147438776 0x1dc609f89be8eab))) (q (q (w 0xb6a229c453090d 0x2c2e6478b83fa 0x1404486400b818a 0x147c1b047a3824a) (w 0x2cc11382448f77 0x1efe1638252844f 0x1f1e12c87c381a2 0x15dc3e5c5fb0d85)) (q (w 0x1f3e09c86028aef 0x121a3eac451090d 0x156412247d99236 0x1f5621d87d49147) (w 0x22f619684110809 0x22fe05980a101b9 0x12ea469c0d10811 0x2842da490d827e)))) (q (q (q (w 0x259e24e898e9237 0x4c00c801d0cb5 0x272e12c825292d3 0x1c2205ec0bd0e81) (w 0x2e4122474181a2 0x2276067889c939b 0x1f244e7c4ff0949 0x16124e8c2fb0602)) (q (w 0x26743fa49d389e6 0x275e22f848a93ab 0x213c3fa84ff12a1 0x164a4a8c5750d7a) (w 0x2766305860704e6 0x161a4a8c56712a1 0x159c3ff49db8512 0x164a4a8c95113bb))) (q (q (w 0x18324efc1c10386 0x1992306c2050b66 0x27861e385ff8bfe 0x192618485b70c91) (w 0x10224f1c2fb005a 0x13dc25349e58822 0x9dc114860293cf 0x814308836084ef)) (q (w 0x277c0d084f30a12 0x23cc228845b0b06 0x7040df8248840b 0x183413a86128c23) (w 0xbfc39687d10602 0x23cc10289df0342 0x13cc2c14205909e 0x12341cd89e113d3)))))))) (q (q (q (q (q (q (q (w 0x142422886c5111e 0x15d435e884f0b06 0x180c114861293d7 0xbfc39680090602) (w 0x27a410289eb050a 0x21844ef86bd109e 0x23cc0d085750d76 0x1414488ba8e5b)) (q (w 0x25430285cd018a 0x17362b387bc800b 0x19407180e1000a 0x1b1c2ed822b0e5a) (w 0x223c246839b13d2 0x277c228845f0d8a 0x23cc0d086bb10c2 0x1af442785830a12))) (q (q (w 0x1d1445d40058aea 0x164c28c854f0fae 0xb3c16882850b4a 0x1cb60d089df03c6) (w 0x894293849d0c25 0x182c35288bb13b2 0x444087816a8d4b 0x18141f586a48223)) (q (w 0x38404a81110b9a 0x1cb4102806501c6 0x68427e8509000a 0x23cc228858313be) (w 0x17f42ed89510902 0x27a435d88610d8e 0xe6c1dc86bd109e 0x15d4362888f091a)))) (q (q (q (w 0x4460d0858c800b 0x160a102c2850b0d 0x1424343eb8a12 0x162ba86c5111e) (w 0x26fa2e6c0470975 0x1b0a302c1c3037e 0x15cc25386a58d1e 0xe8c25b472d893a)) (q (w 0x1142e64745873e 0x17362ed86c6808b 0x12a24ecc57301c2 0xc224f5c125005a) (w 0x127425249ed86f2 0x27c627a859093df 0x15d24f9c2ab0b29 0xcb426149f58b9a))) (q (q (w 0x27e624e804493ef 0x116c245839d0b21 0x279e27989e693f7 0x27f628581a10b09) (w 0xc0a4ffc2ab05ad 0xaa416b403b8076 0x110c00242a9850a 0x250e02f8942800b)) (q (w 0x5aa500c5670fe9 0x117c2434a038056 0x1942503c88f140b 0x2826009801d0032) (w 0x442002c0051401 0x18c0b741118346 0x104444a4125824a 0x283615882d89417))))) (q (q (q (q (w 0x372507c45f1351 0x27d406e4a118bb2 0x26a250ac09f1427 0x45c01d4a17889a) (w 0x286622684068077 0x1a0a4b4c7b312d1 0x142b387a7052a 0x5b414e87ce9437)) (q (w 0x199c1e3806511e6 0x176c4a188bf0682 0x121c1cd86c70bfa 0x276c362888f091a) (w 0xf1e2ba86bd109e 0xf1a333c7c71291 0x1e3c3fc87bd0e6a 0x49424383eb0cce))) (q (q (w 0x1b142fe884f111e 0x159c2ba86c70d7a 0x110c00289511436 0xf1e14088f2800b) (w 0xfae057831d1431 0x199e2b986990d85 0x160a3e7c01d0609 0x1a7428648bf86fa)) (q (w 0x1a9c29349438c16 0x160028a009293 0x27fa4a8c83b01c1 0x7bc30349ff850a) (w 0x6432f4a0183ca 0x2866404801d0026 0x1600285670fe1 0x214250dc63f13fd)))) (q (q (q (w 0x34c2054a1d852a 0x18fc16b4a1f865e 0x288e44382d69443 0x22ea2d8c5b104ad) (w 0x25cc25249f393e6 0x25ce28483790b06 0x2896124858f0ee1 0x289e10d810305e5)) (q (w 0x12ea002c00513b9 0x4fc24e87710742 0x28a634a84ba93bb 0x12481c9030b0d) (w 0x24b416b40058ac2 0x116c2288658925b 0x188631085f49457 0x243a448c891090d))) (q (q (w 0x84c040896f03ba 0xf0424640818206 0x854106819c8427 0x20ee41d848a8783) (w 0x1bda4b7c3350815 0x1cdc3fd87110102 0xc9c19787ce8103 0x7400c865c8f9f)) (q (w 0x21341224a2d905e 0xc3c1ae4a2f8c6e 0x28ce43e82da9463 0x28d61c3831b06b1) (w 0x132426181db02b5 0xd6c01a8352946f 0x28e618d8352806b 0x14ea51dc04b06a9)))))) (q (q (q (q (q (w 0x28f625389bf02c6 0x220e24388830b21 0x28f251fc0b90e25 0xb6251ec49d0a36) (w 0x1d142454a418c0a 0x290e02483228e8b 0x2f4522c145048d 0x291e30386030b6a)) (q (w 0x29261ce8399096d 0x7d416d47458e8a 0x117622e848a9497 0x1692526c14d04a1) (w 0x2e41564a4f8902 0x294633f8486855b 0x1b12529c28f0b09 0x1a6c2864a55911e))) (q (q (w 0x214e221885294af 0x139452cc59b0afd 0x22b620e88ac94b7 0x11dc52ec3c90931) (w 0x254e28d895294bf 0xce2530c3af0675 0x1344d94a63809e 0x299628785529367)) (q (w 0x121c33d884b07f5 0x299e2218a508cf7 0x1640ed84c102b9 0x13061dc835680b3) (w 0x29a6261826d0989 0x26ea4dec1dd1379 0x271449b4a6b854a 0x271602a815c926f)))) (q (q (q (w 0xe9a536c51f0b21 0x157c21043a5874a 0x12744e743a78afe 0x25c445a85388843) (w 0x23544b648b58a36 0xee429e496d9096 0x7460e8815c939f 0xf6c2a94a6f849e)) (q (w 0x29ce4b0859294e3 0x19ea53ac49d094d 0x19ee21c844f07ca 0x446149811105b5) (w 0x126253bc8770b25 0x29ee2098a7987b6 0x26941fec0c107f9 0x15b24d2c2ff05fa))) (q (q (w 0x29fe4e88a7d8d4a 0x15c4540c84d0d75 0x2a1610f82329507 0x1872543c2af0489) (w 0x29c1198a899422 0x2a3605380dc9517 0x1b3416a89350b25 0x184c35986390dbe)) (q (w 0xc0417f821f051e 0x242435d4935855e 0x184c35e49098ae2 0xc0417f8a8f8ae2) (w 0xf6c20984909523 0x2a5620887b89527 0x15c4363863f11f1 0x15bc35284a491f3))))) (q (q (q (q (w 0x2a5e19484c28d4b 0x242617f82fd1211 0x246254cc44d0b29 0x28e254dc30105f6) (w 0xa5447c4a39806a 0x2a7618884ae91f3 0x1a4254fc3cf0931 0xebc2054aa18b86)) (q (w 0x87c4e64aa38812 0x2a9e51782d6954b 0x2a92554c28f1339 0x15c2044aa58576) (w 0x157c3de4aab880a 0x15420b840a955b 0x12944218538955f 0x15744d98a349087))) (q (q (w 0x3426c83310abe 0xc0417e898e9563 0x3400a80ac9567 0xbfc17e8906802b) (w 0xbfc10f8a8e920f 0x18fc47642ff8602 0x2272547c5710d8e 0xaec4d4489d88ea)) (q (w 0x2ade28d8a76956b 0x24c255cc4770925 0x87c54349318526 0x132255dc0c1150f) (w 0x13641968a37155e 0xbfc2b3876e955f 0x1ef455687db0f12 0x1e26188835285ff)))) (q (q (q (w 0x2ab619383cb09be 0x101255ec459090d 0xa6c4794abf8672 0x2b0e1ed835c9583) (w 0x22e2562c1530305 0x10643de4ac78cce 0x1f0448487c50f72 0x2acc3eb4909952a)) (q (w 0x242648487bc952b 0xd52564c28f05ad 0xe3c18d4acb80d6 0x91a566c353006a) (w 0x7432b4acf90ba 0x2b463fd80190026 0x22ba569c1d50a5d 0x13c19d48af840e))) (q (q (w 0x2b561a9835d0762 0x2b5e1c1842706c1 0x2b6615a82b91175 0x12dc25d81c9028d) (w 0x2b76131888a95b7 0x912352c4ff0d49 0x212c42680c110ba 0x20bc0098a2c95bf)) (q (w 0xe4018817c945b 0x1a8e35182328073 0x1652570c29b11f9 0xacc4d44ae388ae) (w 0x2872573c46915cb 0xb145264a1d8886 0x2ba627f84a6949b 0x5aa575c43711e5))))))) (q (q (q (q (q (q (w 0x17340714aed80ca 0x159c39a45cd8ae2 0x2bc606083fe95df 0xabc579c6250b25) (w 0x2bde226897095eb 0x123257cc4570b21 0xa6c3924afb8886 0x43c089823115de)) (q (w 0x43e4618aef0e4a 0x2262089c12f030d 0x157c3a4410f821e 0x256a087c735021e) (w 0xacc16b4725813e 0xf6c20c849a8e6b 0x226647f8a708e93 0x14c247fc28d0471))) (q (q (w 0x256e2a585530756 0x25c2577c4fd0a91 0xc0408a496192c2 0xc0612e8936822b) (w 0x1ad244ec4131139 0x104455646b58832 0x2ab62798ad6926f 0x25ca4dcc2591371)) (q (w 0x264205497386f6 0x2bf609188b095af 0x246a48cc49d1231 0x1e1a48dc10f014a) (w 0x29f448c47418e82 0x254022890094fb 0x8d411881c104e6 0x170c48b824702d2)))) (q (q (q (w 0x4fc10f862b0bfa 0x6841184901821e 0x17f42e1890102d2 0x5a2480c13f043e) (w 0x4fc30281cd0c42 0x2542da46058ee2 0x12a4123802d008a 0x230c420884d046a)) (q (w 0xbfc10f85f70bea 0x4fc091849d047a 0x225c480402d821e 0x8f417f821f0b86) (w 0xa41c083088c43 0x188434884a9094e 0x181c323802d02d6 0x87c302849d027e))) (q (q (w 0x43c3b884f50246 0xfa61f4855a912f 0x156e32c86450611 0xfa432449018702) (w 0x12a425383811202 0x8f417f86210d22 0x10c3b884f513ba 0x127409f84bb02d6)) (q (w 0x17c0b543e9821e 0x212c56741418282 0xf7424d4621909a 0x8d455084a88c93) (w 0x125c1ed84228ee3 0x16dc3dd4423892a 0x43c1f283e70b22 0x9cc13a82428f77))))) (q (q (q (q (w 0x245648a84b89203 0x28224eec0c101bd 0x10642484a09903e 0x2544f14aff87b6) (w 0x278e08780e301c2 0x1232580c0b507f5 0x1aea52ac56d14aa 0x2c0e060856f0c42)) (q (w 0x64009801d003d 0x97c1274b058dfa 0x210433c4b07858e 0x1b1c35e85c30cf3) (w 0x28bc16a4b098ae6 0x22ea517c2af043e 0x12a425383810a06 0xcb44bc4381821e))) (q (q (w 0x2b2e1898aca9617 0x1642586c4610b21 0x118c1fd4b0f88d2 0x194c19244638176) (w 0x118423388ba9623 0x2ec0704b13821e 0x122c1bd8486962b 0x170608785c0962f)) (q (w 0x261a073c10f01cd 0x43c3584987821e 0x4ee087813a8d63 0x16a23d1c10f0f45) (w 0x43c2d645a9821e 0x16de08785b68b5b 0x16d21a0c10f0681 0x43c30345b5821e)))) (q (q (q (w 0x182608786088c0f 0x16ca301c10f0c05 0x43c2e545b3821e 0x636087818c8b97) (w 0x27ca005c10f0015 0x43c45d49f3821e 0x9de08782769177 0x1832500c10f1401)) (q (w 0x43c05e460d821e 0x291e0878a46817b 0x1a8a56cc10f15b1 0x117c2ca410f821e) (w 0x17cc0a446a38566 0x158c40145f38b6a 0x2c6e26789f69633 0x22ea58ec5b50c0d))) (q (q (w 0x153258fc9e103ea 0x28843734b218a62 0x1a8e15986a31443 0x19e03385a90b8d) (w 0x171e09685b50bd5 0x17ae30185f1028d 0x7400980190cd1 0x16dc1b04b23902a)) (q (w 0x91c2ab84b8964b 0x1b1c35d862b11aa 0xae45798916964f 0x1022579c1430a4a) (w 0x48c11a4b298196 0x614019817e9657 0x8cc01585c6965b 0xe6c29c45c78462)))))) (q (q (q (q (q (w 0x1aec430851f0b22 0x149a597c6c30d5e 0x22ac41b4b318386 0xfc40188354906f) (w 0x13643f54b338626 0x87c0608244966b 0x11a405d83fa966f 0x2cee20f87ea9673)) (q (w 0x2cf627d8b3514d1 0x2cee59e8b3b1029 0xb7c59d8b350afd 0x54c26542df85ca) (w 0x13ec1ed8548966b 0x21845714b3b89f2 0x2b8e152856d0d76 0x2cf637e821b105d))) (q (q (w 0x9140578a0b0fd5 0x87c2b786c70c56 0xb1c507871c967f 0xda41b78b23054a) (w 0x2cfc3cd4a0f86e6 0xa945718a19141e 0x2c8c3fd82df1066 0x283e1b9836906de)) (q (w 0x2a6420480af1519 0x1b1c35d85db10c2 0xe2a54cc2a50ade 0x125436f8437109e) (w 0xb1c38e847f1376 0x2024152837306de 0x1b1c3158b36967f 0x202459f879b0ade)))) (q (q (q (w 0x1b4254cc2a51532 0x2a645074b3f8536 0xb9416f883305c6 0x48c257881e941f) (w 0x4dc19e81690236 0x13e427d84c50986 0x2a662b986c70bfa 0x27b40e485b30c85)) (q (w 0x12b429f853b0052 0x2104357891f02de 0x1b1c35e86c30bfa 0x1ae42ba8299050e) (w 0x2824417812309fe 0x1d9454c84cf09aa 0x13c41b9836f06d2 0x10643fd46439066))) (q (q (w 0x20245718a99902a 0x78c32184dd13ee 0xb7c4198a0f09f6 0x159c3c042df8fd6) (w 0xd143f542df85be 0xb7e16f87fa8c87 0x283e50c84130fd5 0x2b8e32c864b0649)) (q (w 0x25762b7895d0d8d 0x24e25a0c13f122d 0x19459e4939827e 0x29dc0b6851b1687) (w 0x78c163879b027e 0x15cc36385fd054a 0x215a5a2c2df104e 0x29ec3f54b4790c2))))) (q (q (q (q (w 0x26ec22f8a19102a 0x8643b28b450e3a 0x1aec4308857105e 0xa944d4856d089a) (w 0xdbc1b982e505c6 0xb7e16f882706d2 0x20cc172c55f0ff5 0x1e6a16fc2df14f7)) (q (w 0x2d1609b813f04a2 0x207c5a4c5630ff5 0x17fe2ff83c49697 0x2c0a5a6c5071175) (w 0x5741284b4f827e 0x2d4e09f816c96a3 0x48c5aacb4502d1 0x1436387810bfa))) (q (q (w 0x128416f81e30ade 0x259a5abcb4b0eca 0x20bc276835b063a 0x1bf43f5821b07ba) (w 0x1d94258805b00ca 0x5b25accb4b0942 0x199c5ac4b45968a 0x199e2b587eb0826)) (q (w 0x205433385771689 0x1d9416f81e316ae 0xda41b783731432 0x48c12c87808aef) (w 0x2d4c0b7879b168b 0x199c2b786c70bfa 0x199e5a5876503c6 0x259c29e831d0981)))) (q (q (q (w 0x86c41784ed0a36 0x16c03286fd0fd6 0x2354357830702de 0x1b0c0918a7d0bfa) (w 0x15bc3c086c70d76 0x78c3338b23000a 0x28643b284a10962 0x15ac1b4836f06e6)) (q (w 0x181a250c5771696 0xb430281ab050e 0x210446a8231094e 0x5a42fb85f51186) (w 0x1e0409f821f0246 0x78c13082670f36 0x1d945a5849d09e2 0xad40d58896805b))) (q (q (w 0x230c10f8b410462 0x129c2fa88d5109a 0x127409185f71082 0x9444e282528983) (w 0x66c260879b0aef 0x20cc01684b105be 0x2d545a587650942 0x2d2c16f81e30246)) (q (w 0x1284419802d0eca 0x128441985610f02 0xc061808b508943 0x1884124858f137d) (w 0x5b42fa884d11aa 0x17d609f80c100ca 0x1ab4417821b160a 0x78c180879b027e))))))))) (q (q (q (q (q (q (q (q (w 0xdcc1b783690336 0x2d2c3b284b105be 0x13fc5a143018942 0x17f40f1872d02de) (w 0x1d945a585730d8e 0x272c4e282508c0b 0x12c416f819b0ccf 0x27162c78248912f)) (q (w 0x4fc5a780c11449 0x18ac46a88970f36 0x1d942b986c70d76 0x2d2c18088330942) (w 0x225e2ec8a8c8603 0x12c416f819b0aed 0x2c162608168944b 0x48c512879b027e))) (q (q (w 0x2d2c0f183010f02 0x48c30243018eca 0xc0401688330eca 0x1ab459e402d9696) (w 0x9643cd85f5027e 0x1284180802d0f02 0xb60f187651696 0x1abc4c884ff1695)) (q (w 0xb94419856f0d86 0x78c0168219105e 0x15fc1308170805b 0x13ec55884d9098a) (w 0x9420b8c02d104e 0x126a180c16d026e 0x29c11c44a18212 0x107c0b845f58246)))) (q (q (q (w 0x136453488150b3a 0xb441384fb0fd6 0x163c4e7849882e3 0x113438e8245020e) (w 0xff41ff898b0ab2 0x18ac42588610d5e 0x15c436386bb0d86 0x21c2fc46058182)) (q (w 0xdbc0cd815b042e 0x15408045f985be 0x1c7408385f900a6 0x4dc567898b089a) (w 0x131c315884b10c2 0x15c418e86c70d76 0x78c3cd80c10c0a 0xb441389f71012))) (q (q (w 0x2cec41784fb05be 0x28222fcc1711066 0xd742b183070d4a 0x5b42aa805b0ff6) (w 0x11342fe884b07f2 0x15c424c86c70d76 0x1d9410e83dd0212 0x130c09b8153063a)) (q (w 0x2cec41785f9098a 0x20240cd819503c6 0xb441384fb13ee 0xdbc1b981711066) (w 0x247c50445f986d2 0x1fec4e585630f02 0x17f442583ff015e 0x1d942b886c70d76))))) (q (q (q (q (w 0x130c09b8153063a 0xdbc1b481e3098a 0x115c0b8883306e6 0x13ec4fb880905be) (w 0x131a356c02d104e 0xffc09b8991863a 0x15c435d884b0c42 0x115c356879b0182)) (q (w 0x27dc40485f91646 0xdbc1b981711066 0x13ec016882706d2 0x273e06086208bf3) (w 0x2a622fcc5f90fd5 0x289606083ff08ae 0x28943cd86ad1531 0x20242b686bb1096))) (q (q (w 0x13ec18e87eb13ee 0x5c4419802d104e 0xb441385f90986 0x41c08045f989f6) (w 0x1c74226805500a6 0x5d42d5862102b6 0x30416f819b026e 0x135410e46ad8f36)) (q (w 0x1ab42654a2589ba 0x15cc363862b0d76 0x17e427d802d104e 0xdcc50781711066) (w 0x1e02356c36906de 0x113448f8b03000a 0x40c26781011412 0x14c03286fd0fd6)))) (q (q (q (w 0x56c38e816d00aa 0x4dc0ba85ab0eca 0xdbc1b4819b03c6 0xb441382df06e6) (w 0x14e0b888330f36 0x132a080c5b71621 0x18ac3568b2300a6 0x209c2b986c70bfa)) (q (w 0x20cc2fc84fb005a 0xda41b7837302e2 0x160a081c5f90c86 0x18144174643886e) (w 0x1fac19684d51012 0x5c441981e3063a 0x1e6c2fc802d104e 0x4dc2d546ad8206))) (q (q (w 0x13ec23a84cb0e3a 0x190c3d18380941f 0x15541f283e714da 0xfec0248139056a) (w 0x3043028b0315be 0x126c2268a0f1012 0x282408483dd0932 0x133c5128765105e)) (q (w 0x6540f184dd09aa 0xdcc1b783690336 0x1b1c31587d309e2 0x212c35e884f1082) (w 0x209c2b986bb10c2 0x1fac0b88833005a 0x40c2fc879b0d5a 0x132c19687ea8207)))))) (q (q (q (q (q (w 0xe06016882709f6 0x282432681250b59 0x137426783250eca 0xf9c02483a10fd6) (w 0x269c1ff86210b22 0xe0440480c108ae 0x21840818b2300a6 0x1aec31585fd1096)) (q (w 0x78c3cd85730d8e 0x20cc01688270fa6 0xda41b7837302e2 0xa044ce40538bf2) (w 0x95c18e893c8207 0x1fea302c4cb0b5b 0x247c3c086ad8ace 0x282430281370f47))) (q (q (w 0x78c26e84cf0eca 0x17f41b9836f06d2 0x15b435d884b0d8e 0x209c22b81711066) (w 0x1fac27d82df005a 0x1448f87808c0b 0x1d943f584cf1412 0x28641c0813702ea)) (q (w 0x15b436385fd0c0a 0xdcc1b7836903c6 0x5c4419802d104e 0x96408182f08703) (w 0x20bc504891f0f02 0x1bf426a84cf0212 0x213c0b680650fd6 0x15cc36386bd0bfa)))) (q (q (q (w 0x78c09b81750eca 0x209c1b9836f06d2 0x5c441982df005a 0x190a081c381102a) (w 0xfe405f87bb0a02 0x126c092844d07fe 0xd0c4048a090932 0xda419684cf068a)) (q (w 0x1f4c278837306de 0x212c35e884f063a 0x1fac2b986bb10c2 0x78c417821d0212) (w 0xe0440a819b032a 0xb441381030996 0x1d940b8883309f6 0x5bc5a283008207))) (q (q (w 0x133426a8a0912fa 0x78c3b281030436 0xdcc016882705be 0x14c2fc836906de) (w 0x40e26e87ea80a7 0xb441385f900a6 0x5c441985730f96 0xb4081882680a7)) (q (w 0xb7c17582508207 0x1e8c504405380a6 0x5d43b287eb099e 0x17f40f18053026e) (w 0xb441385750d8e 0xdbc1b981711066 0x29c57e405386d2 0x1d942b38781024b))))) (q (q (q (q (w 0xda41b984cf1412 0xb441387fb06de 0x14c3cd81711066 0x1314029c1030fd6) (w 0x40e016882709f6 0x15c436385fd0f45 0x40c09b8b491412 0x5c441981e30eca)) (q (w 0x40e1b4836f06e6 0x1aec315884b1295 0x1e6c06085710d8e 0x130c09b8153063a) (w 0x13ec4fb8809098a 0x1fac0b888330206 0xb6016882700a6 0x1a0a029c3e70c25))) (q (q (w 0xa5401687b303c6 0x257a016c02d0f66 0x228c1fe410383c6 0x212c363862b0182) (w 0x6ac25341718d76 0x73445d4175834a 0x4fc0918b04843b 0xbae5558abe85bf)) (q (w 0x180a180c2a5151d 0x182435343458bd2 0xb60168a7a86e7 0x171a1c0c0a71125) (w 0x2d041198245012a 0x24c44ce8145043e 0x170c315828f1246 0x215c36f884f0dce)))) (q (q (q (w 0xa6c35c44cd855e 0x14ec16888568a03 0x213c35486e3133a 0x13fc34a88d50d32) (w 0x224416d42d18a36 0x181642e86c88bf3 0xabc060889f0cde 0x1b2616889668c87)) (q (w 0x215a3d1c1230461 0x48c57447bb8c4a 0x110c52a47cb893a 0x115c20388089123) (w 0x38424580af089a 0xf7c3b286fd00ca 0x152c2748343069a 0x13e427d854f0772))) (q (q (w 0x176c44787eb005a 0x20542b686c70d8a 0xd3641782e51066 0x1faa449c2a5142d) (w 0x13ec2a7834d07b6 0xd36417802d09f2 0x20ca451c45715e1 0x15341dc82e51122)) (q (w 0x224627c84fb005a 0x2052491c137137d 0x20bc3d9859f1122 0x1af44278ae09123) (w 0x88411849318ada 0x116c2918590927b 0x8d40548308934f 0x283e031894e9413))))))) (q (q (q (q (q (q (w 0x191450482230682 0x1b1c2e185db0fa6 0x48c17288330ada 0x289621c84869413) (w 0x14245048a2b0cb2 0x48c53e872d0282 0x1b1c2fe87d309e2 0x21844d386c5111e)) (q (w 0xb94419856d0d76 0xa9412c86668e5b 0x115c5a789a90f36 0x209c3968781000a) (w 0x13a426a881f0eca 0x205444887eb09be 0x66c3d9834d0b3e 0x199e41782e51066))) (q (q (w 0x124a396c2cf149d 0x2c723d9c475081e 0x2294113852513fa 0x1f4c27882af14ee) (w 0x27fc35e884f0c56 0x20cc2b886c70c7e 0x16cc34d489185ca 0x28262da8a008d37)) (q (w 0x293e08f81ef02dd 0x13a42a683db0b49 0xb3c01684f909f6 0x1cb22d2c7eb05ca) (w 0x28040b6472d85ca 0x1f4c27885b50276 0x293c4fc809513d6 0x25624e80e101c6)))) (q (q (q (w 0x2274068815d04ad 0x66c15282b30e3a 0x18c448879b151e 0x18fc4ff809500be) (w 0x1af442086bb11aa 0x15bc36385db0bfa 0x209c3b282e51066 0x1064565807a8337)) (q (w 0xcec3fd8369032a 0x414049809100fe 0x66c4048ae70e3a 0x25402d80650dfa) (w 0x1d94016836f13fe 0x17f42ed863f104e 0x235435e88410d8e 0xb94419856f0d76))) (q (q (w 0x137c26a881f102a 0x1cb440a83db0a9a 0x13e427d87eb0b4a 0xd34333882f005a) (w 0x1fe2098958805b 0x2561cd851f0a79 0x5b20cac563103d 0x4f41a0419b838a)) (q (w 0x109c2c1413d8c06 0x122c21c8742869b 0x2fc2db4369890e 0x18c1a0436f816a) (w 0x13e6143858489e3 0x68445d44fb9176 0x6564ce81948b4b 0x252a333c25f05e9))))) (q (q (q (q (w 0x1bf606080430082 0x14142c1837b0a71 0x1b0c35786bd109e 0xa6c0ca802c8e3b) (w 0x15bc35e884f0ff6 0x1ab43c082e51066 0xac41558606805b 0xb961638666832b)) (q (w 0x922333c50b1175 0xf842a746ad826e 0x84e21f82128e5b 0x1d960e281cd0971) (w 0xb5448b81630461 0x58e31f862b0b86 0x17c3c0c0bf01bd 0x1f4e05d8a128f37))) (q (q (w 0xfe43f5c3a10b21 0xe7c3f547fb88ce 0x2026082849a8fd7 0x52a40ac50b0b09) (w 0x52e0b5816f037e 0x5aa40fc06502dd 0x14e441648278092 0x20ce1578592905f)) (q (w 0x164c448c4b50491 0x13cc52987b0913b 0x23fe09188fe9297 0x256614581270471) (w 0xd4a4f5c2931029 0x1322527c4d507b6 0x4640ce4a6d82b2 0x94c12a82c1058a)))) (q (q (q (w 0x945014a7b805a 0x2a6627b86b29407 0x165255fc2b50b29 0x79c3014acf84e6) (w 0xa1c49e4adf83e6 0x209e0218826927b 0xa5e08e82970471 0x5ba574c9870979)) (q (w 0xb40ce4af18352 0x239601688e4833b 0x24a2487c02d121d 0xb44ca4929805a) (w 0x26e601689b8932b 0xb0a105c02d0415 0xb400942c3805a 0x6601680188027))) (q (q (w 0xf0200ec02d0039 0xb43e743c1805a 0xb601688ae8f9f 0x26e211fc23f0d65) (w 0x4c33a48af8b3e 0x7240e28a769607 0x4c00e8660960b 0x7400c86629623)) (q (w 0x8641724b3b8026 0x86415082c285cb 0x645814b3d8b3e 0x7424f4b03803a) (w 0xa2c3034b438026 0x12742544b458506 0x2d2e2748a709693 0x9525a7c4ff0959)))))) (q (q (q (q (q (w 0x3824b5c11912d6 0x2ec546405d80ba 0x2d56083870696a3 0x2d5e16682cb0339) (w 0x2d661ed84e90aa1 0x2c425a1c0191685 0xb040ce4b118032 0x2d760a9825096b7)) (q (w 0x2d625aacb550f25 0x2d7e10c84e915aa 0x164a5adc2c516b5 0x2cc416a4b618a42) (w 0x277c16a4b318b26 0x2d96290853a96c7 0x2d9e596813502fd 0x14c25b4c12d0469))) (q (q (w 0x26142624b6b8796 0x2dbe20f888a96db 0xd524c2c1dd1309 0x243a5b8c3d1061e) (w 0x29ac1284a4d949a 0xd5e19d835694d7 0x1ada434c8691339 0x16642bf4b7388ee)) (q (w 0x57c01c4b7589ce 0x57e4ef8b648073 0x2d32508c0c11421 0xc342574b4d8a0a) (w 0xac45b1430d8a1e 0x2d8e28c84c68a1f 0x12ba29ac53514a5 0x12be2718131062a)))) (q (q (q (w 0x1432539ca73137d 0xf0c246469b8d36 0x2206440872096cb 0x154a5bbc3d70935) (w 0x107c53c4b7987a6 0x2b365668a7094f3 0x5fa5bdc4db0afd 0x61208bc1170232)) (q (w 0x2df60a9888d068e 0x2c96190831f1649 0x2d8a0a2c1451639 0xd140964b63863a) (w 0x2dfe15988c0868b 0x95a5c0c06106dd 0x9c11c4b8382a6 0x2e1e0378186970b))) (q (q (w 0x1a242fe88d507d1 0x127409184a70d22 0xf7c2a94689843e 0x9442d785769713) (w 0x2e2e2e182388b5f 0x1e325c6c529098d 0x37a5c7c793083e 0x41c3814b918c2e)) (q (w 0x2e5629485509727 0x233e467802d0309 0x13225cbc86112e1 0x6432a4b6d96da) (w 0x2d9a5ccc01d0026 0x8e20a6c25f029a 0xca45c646178c2e 0xf2e1e58b9496cf))))) (q (q (q (q (w 0x2a5a5c6c4710025 0xabc5114a978a52 0x2d8e09b8b62972b 0x16542c882ab130d) (w 0x26364c68a749737 0x3a64f880e913cd 0x8c24f3c05f01c1 0xb4c119411d823a)) (q (w 0x2c2a118c21f055e 0x137c1864b0b8826 0x2d9e26a8b66861b 0x2a5a53cc59914f1) (w 0xf942314a9789aa 0x40617e810088c7 0x2b8a526c2651499 0x99459e4ae385fa))) (q (q (w 0x2df626e8b7c967b 0x2c925a6c4f31699 0x29c3e942fd85fa 0xfa609183e88fa7) (w 0x2cf22e0c9f10b81 0x17ec1f44b25820e 0x11c45b94b3d91aa 0xf441e4801296e7)) (q (w 0x3b6076827e973b 0x1c3255cc3c91571 0xe644f04b9f803a 0x2e8658b848b0faa) (w 0x8d242cc85901b9 0x2a2611180b51512 0x21625d1c9fb0b81 0x3725d2c3e7016a)))) (q (q (q (w 0x4a40874845908a 0x19e24acc9590472 0x157c3ac46799186 0x2ea61e78492974f) (w 0x202210ec3a10439 0x52a404c41907ba 0x1064324414b8242 0x1c0c03286e88c93)) (q (w 0x74c0ce46e98176 0x2eae28c859083a7 0xb6a5d6c2b31445 0x10dc5284baf9142) (w 0x14642d684c694a3 0x115c2ca8591054a 0x2232263c8611096 0x4bc56245ad860a))) (q (q (w 0x31c2d6824b16ae 0x6d40ce424b819a 0x11841f2842e836b 0x16c4cf80de885f) (w 0x2ec601484a8933f 0x5c25d9c2210465 0x164c2b885191322 0x30442686ad10c2)) (q (w 0x172a4c8c9c10d5b 0x17cc2f783e71532 0x1bf40d282730292 0x277454281c5004e) (w 0x170c4258b37048e 0x1b1c35d862b0bb6 0xbfc10f88b10ae2 0x16420a4c0c1047a)))))))) (q (q (q (q (q (q (q (w 0x17ce451862116c6 0xa2c11c819f05b5 0x212c43085f28517 0xffa2f9c4570182) (w 0x2fc4f346fd8092 0xb5c1558a0093cf 0xf941fd4a9985b6 0xae409c891696c7)) (q (w 0x2ed609184a6922f 0x1c9634387250471 0x16d24a4c6091291 0x241411c4bb78156) (w 0xb4c3d1416f82de 0x2cac05583e885a7 0x189c46185fb0d32 0x30454540ab8c46))) (q (q (w 0x217411943e9843e 0x174c2e888c31096 0x189e05385fb951a 0x225c31447a38176) (w 0x225e59385728c53 0x2caa1f4c28107d1 0x1a442fe85c31406 0x87c091868914ea)) (q (w 0x185c0714689827e 0x241620e888a8c2f 0x1e8a501c3071249 0x2a8411c47a388d2) (w 0x216623488589517 0x2a12550c7490ee5 0xf242484b27814e 0x2eee04c80ac9773)))) (q (q (q (w 0x2ef620c83d10921 0x153a4abc957166d 0x11dc24c4bbf8a62 0xad43034bc1879a) (w 0x2f160e488ba9787 0x12325e3c0a501b9 0x79416c4bc98882 0x19bc30285949797)) (q (w 0x30e15d80c30c0b 0x223c2df8ba11145 0x1aec36285db1096 0x13541e5466f8d8e) (w 0x2e861588bca8797 0x235435e88411479 0x28f636186af0d76 0x3c2061c4690185))) (q (q (w 0x176c05280e30046 0xefc5e440238bc2 0x2f2e031836e814b 0x21c23aac0630ea9) (w 0x27ea28ec51d063e 0x7bc16d4bcd90c2 0x73429342918522 0x11c57145278b22)) (q (w 0x130a571c3f907f6 0x2c325e7c31d099e 0x13d44174bd18a36 0x28c2db482f89e6) (w 0x8b453a4bd38152 0x15541fa84b6845b 0x2e5e5cb89c097ab 0x253e4a781291761))))) (q (q (q (q (w 0x17942d487d10b65 0x88411180bf025a 0x37414582390382 0x29c34182d70466) (w 0x170c2ed863f051a 0x38a2d9c5710d8e 0xa3405385b3170a 0x15c436385c30bb6)) (q (w 0x233c16082508b67 0x16d405a80dc8bcb 0xb6c1558a011236 0x1b1c2ed863f0dba) (w 0x2e4c3a847d18aea 0x28060668256919f 0x15b436385db1519 0x218411f8592970b))) (q (q (w 0x227644e8170847f 0x2e4e05f832107fd 0x25b2580c3e71601 0xffa5d8c0bf0642) (w 0x5c4425896d0b1e 0x25b606085750d76 0x9fa40fc1ff103d 0xabc356427f8582)) (q (w 0x28060ac8a008d5b 0x20725ebc0c113b1 0xa3c496481d976a 0x2f662078404976b) (w 0x2f6e20983270809 0x1dfa5eec55f0ff1 0x16143fc85670536 0x13cc2b886bd109e)))) (q (q (q (w 0x94a5eecbdd1062 0xacc5da427184e2 0x2f7e43b8590976b 0x130a3dfc2610f7d) (w 0x98452c4be189b2 0x2f8e22b867094b3 0x4f2351c28d0d45 0x14d42c941398272)) (q (w 0x18542e188610db2 0x4f610f82330462 0x8c623884470925 0xb925d4c4771751) (w 0x260c19b42e58b3e 0x132412a85290802 0x2f41234401898a 0x87c05180a90272))) (q (q (w 0xae40a18a72817b 0xb0c14f83c094e7 0x16da14fc2a1132a 0x2c61b080b1016e) (w 0x216205bc25f118d 0x11cc5dc42a18176 0x21662398bda8587 0x1ce59680730309)) (q (w 0x297209dc13b02d9 0x293a0b6c41308e6 0x28b459d83030f9e 0x104c00c801d0026) (w 0x29762398a9e932b 0x2254202847501a9 0x32c1814a9f8826 0xa6c5934b2d81a6)))))) (q (q (q (q (q (w 0x2cee0848090964f 0x22ea08ec2990239 0x14fc0b4837b034a 0x2f6e22288ba9773) (w 0x12ea5dccbb903e6 0x27e407080410086 0x7a40f589e093f3 0x7ae065809c83d3)) (q (w 0x22942b88a810c21 0x8940208b1c8c23 0x9141248bc701c2 0x18ac11385db0c22) (w 0x1012020c5710d8e 0x1b4c2c24227860a 0xa3c16a461190f2 0x21e6097817c85ab))) (q (q (w 0x2b124f0c44d0b21 0xb92540c26309b6 0x10545ba42e5820e 0x255e10f8956958b) (w 0x1322466c4e71199 0x2c7639c832d0232 0x5a208bc219022d 0x17f408f8a750346)) (q (w 0x47e35e88410d8e 0x148c0b4c67708d9 0xe7e1cf88ba88db 0x2f6233bc61915c1) (w 0x11244c94be58672 0x2d1e5a386369327 0x164a5f3c56d0fb9 0x290c25b4be9856a)))) (q (q (q (w 0x159c39b4a438972 0x2fb621c858297d7 0x1af25f7c5630cad 0x186a5f8c5750b76) (w 0x186e10f8615167a 0x1cda59ec55f0cad 0x9ac5b74bf38abe 0x41c4cb4b6f8b3a)) (q (w 0x2fde1c4849497eb 0x14ea5fcc4d90ca9 0x21a627f851b10d2 0x125239ec5630e79) (w 0x2ff62378bfb888e 0x2f961b6846f17c9 0x195239ec99d0e79 0x159c32b4bff8622))) (q (q (w 0x300e1968a9e9803 0x1252602c4fd0b05 0x80416d4c078b46 0x302e15d89cc9813) (w 0x15bc35e884f0e79 0x445f987dd0cae 0xdd239ec0170036 0xa6c39e4bf39752)) (q (w 0x6c0088beb0cea 0x111c1ba473d802e 0x170c5934beb8892 0x1fa606c56f0d8e) (w 0x1054202407f87ba 0x30460378358981f 0x102c609c4110ca9 0x2a9a60ac73d060a))))) (q (q (q (q (w 0x195260bc21f051e 0x306e1138c19882e 0xdac1b8848108fa 0x2f8432a4c1d8e7a) (w 0x229c46486630a32 0x229e39e830503fa 0x19d2464c4db0b59 0x15742b086511552)) (q (w 0x198c5bf86df109e 0x1134453849f1192 0xacc60e8b23181e 0xdac18283710e1a) (w 0x102a453c73d06ca 0xc1445380d11832 0x24bc31b48a78e7a 0x306a497c2af05b2))) (q (q (w 0x7f44978aa9889a 0x2dfe45386610e7a 0x3042554c73d1551 0x7c5cc841709d6) (w 0x127c554892f0402 0xdc4453866116fe 0xd941b583050606 0x24be5f388a78e7a)) (q (w 0x11d42cb85371645 0x2e4386840d089a 0xb640fb8041015e 0x1b1431f8861111e) (w 0xabc49786c70d76 0xc141b882f90c6a 0x1f7439e836506d6 0x146459a4041914e)))) (q (q (q (w 0xc1446085970cc6 0x7f424f88770e7a 0x103c32b42d9914a 0x344386845f1646) (w 0xdc4226840d044e 0x1cf41b2836b060a 0x195a113c0410cc2 0xacc38680d1182a)) (q (w 0x229c3ee822705b2 0x1952020c0410cc2 0x76c2974227899e 0x13ba16cc4c90986) (w 0x14de54f8475181e 0x2f22cbcaaf0ca9 0x1b1c0f98adf0c56 0x1f742b78afd12ba))) (q (q (w 0x1433a81230b2e 0xaec38685371646 0x53c330849f056a 0xdc417c863502ae) (w 0x89c32883f306ca 0x1cf4182836b05b2 0x19520a7c1370a66 0xb640ad815789ba)) (q (w 0x14cc39e830506d6 0x17c278414f829e 0x5ac111822115be 0x56e0918b2b123e) (w 0x2674597843d1771 0xadc15e84ff11de 0x18d433a87c70e1a 0xdc4020896905f2))))))) (q (q (q (q (q (q (w 0x1b1c2fe813706ca 0x1b0c35786bd109e 0x53c0a9849f0ade 0xdac16c82270ca2) (w 0x1f74299873d060a 0xd54247847c83e7 0x104445e83f101a2 0x27c02d86571416)) (q (w 0x7cc091815b02d6 0x15bc36385fd0b86 0xbe431a87dd09de 0x89c328830306e2) (w 0x1cf4182836b05b2 0x54c24f81370a66 0xdac16c8bf9029e 0x53e299873d060a))) (q (q (w 0xdac1828bf905b1 0x23a0adc5330e7a 0x104c1f1835100f6 0x7cc4f0840483e7) (w 0x17f4430881f003e 0x13bc2b786c70d76 0x127c091815b0fba 0x63c569851906ca)) (q (w 0x53c265852f03be 0xdac16c82270ca2 0x56e299873d060a 0x2bc0f9c05b13b1) (w 0x1f74463817d06a3 0x25a40ad88c904be 0xa941b283710082 0x89c115813515a6)))) (q (q (q (w 0x132c297818f05b2 0x1cf41b58305029e 0x55c16c415b8a66 0x14cc39e830506d6) (w 0x5f4092849e82fb 0xb6411386510fba 0x14cc39e830506d6 0x165a092c15b0cc2)) (q (w 0xb640ad812509b6 0x14cc39e836b060a 0x140ab849e824b 0x89c092867507e6) (w 0xdac299830505b2 0x96412841578e7a 0x2c8c0be84ef1806 0x49433a856102ae))) (q (q (w 0x14cc16c8227029e 0xdac0208969060a 0xa9439e836506e2 0x101443089e0824b) (w 0x19542ba84130d76 0x344330414f8fba 0x1144206870d15b2 0x1c744d3844d08be)) (q (w 0xbe431a891d0b22 0x19d428d873d060a 0x218435e884f1802 0x494331856d0d76) (w 0x55c59e86b682af 0x1cf41b2836b06e2 0x94434b892282af 0x25c406a86e104c2))))) (q (q (q (q (w 0x113423a840b0ca2 0xc1460784150aba 0x146c152804112d2 0x55c59181250cc6) (w 0x1cf41b8836506d6 0xc140ab8b23029e 0x1cf41b2837106d6 0x10609286630a36)) (q (w 0x10459e8a170fb9 0x10460984048083 0x10639e83050cae 0x1942092c09f1341) (w 0x2c220a7cbef0a02 0x2d4033415789fe 0x12742e680dd13f2 0x5f622a88ba82b7))) (q (q (w 0x122c21c81ed03f2 0xf0c5b282130a7e 0x10fc21c817c83db 0x14fc52a848b0386) (w 0x28c0ad417d8a72 0x27e44a789e300ce 0x20fc331849d13de 0xc1418183b9077e)) (q (w 0x235442086c70bb6 0x7b400f806f0d76 0x1abc35e884f09f2 0x15cc362888f0d86) (w 0xbe40208a1909fe 0xdac1b88b990c6a 0x53c24f873d06ca 0x14fc4fe817c80cf)))) (q (q (q (w 0x223c17c863500ce 0x13e436186af0d8a 0x13fc2b986bd109e 0xd941b580411432) (w 0x1f74591873d06e2 0xdc45cc841d0832 0x10639e836506d6 0xfc4033c22b0159)) (q (w 0xc0c2b186510082 0x26dc2c440418e7a 0x194427f84370536 0x1042af85630fba) (w 0x300433a40418cae 0x57c45d40418082 0x111421e8289053a 0x11cc555414f933a))) (q (q (w 0x5f62378aaa82b7 0x18245a6829d0b09 0x167c1f084a08387 0x7c4578858483db) (w 0x2cbc0a741f1853a 0x1af442784ff0b06 0x1b0c35786bb10c2 0x12743b28a40829f)) (q (w 0x13641948a3883f3 0x28c0918a88844f 0x6b40db895a86d7 0x41c52f41ad831e) (w 0xf8e0fe82d487c3 0x29d434786d51339 0xecc202447d89fe 0xccc4bb448f8986)))))) (q (q (q (q (q (w 0x102c0258184893f 0x55626b833502aa 0x1a0a250c44916ed 0x8e2261c1ab0346) (w 0x16fa265c0a70536 0xa1c09c44ef8176 0x244408e80a30152 0x18ac2e182471166)) (q (w 0x18245564139843e 0x2fc02e820289e3 0x181c2e585b50c1e 0x17616d82d70382) (w 0x124229bc46f0811 0x5fa29fc3cd0b32 0x293a2c4c2650432 0xf4428a4597865a))) (q (q (w 0xc5618a84af06ba 0x6860d0819f0471 0xa54157821f0701 0x12be2b887848703) (w 0x2b228ac51116f1 0x112459983f115ae 0x1e22347c30b0822 0x115c42844e189c2)) (q (w 0x1f3c19380128f13 0xd8c1d582268f9f 0xffa113cbe105b2 0x171642589cf0b8a) (w 0x2c0a40fc4471605 0x2221e7c3d9079e 0x218c47741df83be 0x7760ee819c87b3)))) (q (q (q (w 0x192e3258a2b12e1 0x1a5e31586971229 0x11bc1e683d71605 0x2dea41fc4950936) (w 0xf6c3b9487784d6 0x230620c8772914f 0x41c37784ef0e09 0x13fc51e44ef8212)) (q (w 0x23264608774918f 0x14f41e781ff0ddd 0x126424a83b9088e 0x1cbc4b8844d1192) (w 0x1aec43087750f06 0x1df42b786c30d5e 0x1134460849883ff 0x152428c87750b22))) (q (q (w 0xf3e2b786bb10c2 0x13f42c184371541 0x13bc0ff88a7079e 0x1af43ba85db109e) (w 0x1e143a6856f0d8e 0x244c17941ff9302 0x29dc35e82a5109e 0x154427e85190ae2)) (q (w 0x8644c087850aa6 0x7721e7c8a703fe 0x9ec2a985510372 0x1441d6808683bb) (w 0x11a438280ff01fa 0xb413e88db089a 0xbc40f18207042e 0x21e1dc872705ea))))) (q (q (q (q (w 0xfd407ec4b3047d 0x25b44308591112e 0x15bc3b586bb0182 0x2bac24b40ff84be) (w 0x161c20c88d8840f 0x164436f884f0ee6 0x21c1408207089a 0x29dc15280ff05e2)) (q (w 0xf3c3c1872f0eea 0x7fc4c087850efa 0x1df45cb8782810f 0x14645ef423f88d2) (w 0x1dcc11f821916b2 0x21c083870508d2 0x21e4c0878503fe 0x26740ffc5630ef5))) (q (q (w 0x15b435e884f0eea 0x13fc0ff423f8f06 0xa0417681e30a76 0x11a43828107047e) (w 0x1abc2c98971054a 0x15b435d86c310c2 0x1cbc3c1877d01fe 0x1e14043859f0eea)) (q (w 0x158c3ba40ff9302 0x1d342b988c70ef6 0x21c2cf878301fe 0x21e4c087850efa) (w 0x5a415e82b70385 0x3444d540ff86c2 0x207a13ec76b047f 0x103c41f89990942)))) (q (q (q (w 0x1524106853085db 0x2d4c2d7876a85e3 0xb8c17382e900ca 0xeb60f1874d0efa) (w 0x20ea1e7c0d10ed5 0x222a1e1c5bf0786 0x27243c243f5882e 0xbc61788552903f)) (q (w 0x164c37386970dc1 0x1b8606887be8d2f 0x2184325c64b1485 0x304302483b91aa) (w 0x13642bf483f88ae 0xf4c53248a7883e 0x231e20887729183 0x29520efc3b503bd))) (q (q (w 0x29da1dac4370772 0x111c3ba48c98576 0xed43bc83c91606 0xe2640f87730712) (w 0x29121dac8391175 0x11ec5814839808a 0x32433a447988f2 0x101418e84b68193)) (q (w 0x76c264447b8aaa 0x14b4297832d099e 0x14b622f8ab483b7 0x1652297c137158d) (w 0xe2424a45278a4e 0x32c12a48d98932 0x86c2cf872c91b7 0x231620888c48e5b)))))))))) (q (q (q (q (w 0x1dac15d89a9103d 0x23140678705143e 0x1dcc2088aab089a 0x22de45b8538918b) (w 0x21c2489c2950dd5 0x29443c2491585a2 0x2c0a491c44d0abe 0x1de4239892f8892)) (q (w 0x1dca491c4311246 0x11cc581894f8616 0x256e49183f108de 0xfc2064c0cf0191) (w 0x69425640cf929e 0x10e445d850b0b0a 0xadc243885513f6 0x73406784790e0a))) (q (q (w 0x213c430888f0b22 0x1af435d86c51082 0x256c3bc856d1352 0xfc42b183070ef6) (w 0x1dfc3b7844d1246 0x102223cc55f0f0a 0x1dac29687050192 0x231418986751652)) (q (w 0x11e42af87850ee6 0x8945e240c98ef2 0x2b6453b82450492 0x116c228c48708a2) (w 0x1c14068876b090e 0x2bc0d58509140a 0x10243bd88f30b06 0x3241f88563086e)))) (q (q (q (w 0x1b14315884f111e 0x1de42ba86c70d7a 0x157c3c2877f0ede 0x23bc0ff40c988f2) (w 0x41c4cb859f0f06 0x1e142b686bd109e 0x1d942c944ad8abe 0x14244c388bb0a5b)) (q (w 0x1dbc2b1877b093a 0x1aec43088d50efe 0x23162af87850ada 0x1bbc2a782190759) (w 0x1cbc396859f05da 0x231423285910a32 0x160c27e84ad0e0a 0x17f442788610eda))) (q (w 0x1aec14a8289053a 0x15b447986c70d7a 0x1df41cb855f0f0a 0xe242238b03093e) (w 0x64c0c9086e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227353051177),(5,212945636025492529259076435972),(9,119860593524869),(10,12080816263),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,238048294158341),(22,869296994543542434),(26,8560262142083443769477),(28,4665409825786960047547857780129925),(29,108312969494662),(32,80273342496881),(34,1612345298024325127),(41,1878054926522138643),(44,131404995559591),(46,29233155003409967067571156671931067075947470667780),(51,81923415244853),(57,574464631308591724591334948998),(63,68010194889099754821902481),(64,77379074744119415330291728),(67,70126184053338429637451828),(74,1657386791655301168),(75,130869245464505973024653331),(82,193521630584909),(85,93997782959210404992401449),(88,262470492037476332791379714052),(91,7121298996998146695318),(94,65969227100266819955277148344132378645),(97,5838921759),(100,547234787291456602058850992180),(103,66498890031623879787708468),(107,117658348609669),(115,262466865186185465618499887131),(116,58830650851364),(118,986392784616775839),(126,124825649622822524750848039),(127,517247975215440057590963044655368036171839),(128,3763487110841554223108),(129,21476286529),(135,51177427936563469212387987540404125700),(136,1711543786435780653),(137,70124486732196270763475077),(138,224307217989731),(139,8892375584756775329955),(142,1387137825644060713),(143,13909308957866978517030),(146,972894630654484501),(149,10773132750418941878276),(150,10773348923201055662084),(153,810742502202318980),(154,1026919682631049348),(156,1072088112990577050584747376662),(157,402911936794586905668454704529739794677764),(158,34154552760099022364385300),(160,1333122117302255623),(162,17614360195764928077432756408097587204),(163,10846928735012546469894),(164,36573769570976976991485972),(165,6004321182253595136336352428212229),(166,4706083587042524787242653369860265),(167,1697919189040013378),(170,596756922371597852265510412423),(171,4464621028124498665492),(173,1013428677844263047),(174,1035923583082487942),(175,1720577375379226671),(177,1072075721353374567144484126761),(180,2150173131189928875084353894891550),(182,9445746393866841956512),(183,18135842865286575351300104),(184,1697904892972613687),(186,1603336999258267693),(190,1013430327178879111),(198,1806001728584532012),(202,1819512527936544812),(205,10920756244804012417032),(206,102266259734690),(208,1387137825576951828),(214,9445818460808271995045),(218,851282595832701090),(225,8296446396479455611627101567270958),(227,1396146124410445839),(229,8117540287063462060180),(231,128452426897000134244352014),(232,1035925232349929606),(233,860289795288826018),(237,8855513641600037798089),(238,633898146454972586095898132642),(239,131402243891334),(240,101167351193623),(244,2150158271677774314969489882882095),(245,968374535534575763),(246,8892344074404938391697),(248,14020858586250724122632),(249,9194905622),(252,13209309965288424874031),(255,117110068772916),(258,208913383825467),(259,77379554490082913703370812),(261,633898145016036472505312231584),(265,193520556679185),(270,2251609936497299083896645445173292),(275,5050914272654343878444839620649158),(276,14646976032994075500562),(278,107598382906348208862437427),(280,68010158000121807321170079),(285,846777897163235461),(287,8302034750498370150559),(293,4706091014078297540169694620868744),(310,1121523314164293729),(312,74960485221615859894911126),(315,262462330902642123870004674578),(318,557140120994469053006256455732),(319,869298094726373530),(325,11807303351597028188180),(328,175926222889001),(331,1387137825308483604),(335,5192893613642961807120188782674079),(336,47834258989076),(337,12685050031),(340,175926223003679),(342,1396151622304055327),(353,77379554481080116186833097),(360,1616854395546017857),(361,250083535267882063511752671273),(362,1441187619047645232),(364,1080991469421576390),(367,3800484172986658979881),(370,8892344059559316627615),(373,8486502191785355886792),(376,633898146602654646518383493313),(380,80273342496835),(382,262474421489161483201370275844),(383,1491011),(384,12818784321),(385,887298196832829572),(386,896305396087570564),(388,178125984538628),(390,1085493418036633764),(394,39881545959620071414608820899624845445),(396,1026932878649892996),(397,1026937276964839556),(401,1468220762757849094),(402,1468229558850871302),(411,963883583378350214),(412,1035941177416278150),(413,1035945575865442438),(416,1787965337157812228),(418,262473513614020486333089488900),(422,208914457813083),(424,10134560889),(427,4706088545150464936051577227116678),(432,15053020595190753755202),(434,923326993851793540),(436,123323420617485105863835714),(437,454911394677334035),(439,1842020080779714564),(440,986377388634980484),(441,1652879341253935148),(442,119860593524899),(448,4362526773),(450,129661279064764051601522700),(451,8560262140434176327816),(452,121510062096436),(453,25502122037),(463,2150170653798176453410861072367660),(466,1022653928924204386568060395590),(467,77380439978843247753101496),(474,3813571725788089097428966604677465285943738412),(480,1085473625552068770),(481,4169401061502011752465),(483,12684566620),(485,9445818460256972906672),(487,7932910687049342173236),(492,210564060848220),(496,77379554463060768935387295),(497,11806425149670294986793),(500,103909687746613),(501,972895723387936791),(506,9445854480257496055977),(510,1540278906820018231),(512,596757225156464094129975386278),(528,1603343596663906372),(529,5192910949640395843681501287448736),(535,1891562427138105370),(552,3925353125183095248457996448483642372404903958),(553,1585320401323122719),(558,1585320400517718047),(561,188022595969055),(566,18445188631978360631351094354817597470),(572,67405584405346448969990196),(573,108207052182773762571952211),(574,508963389520183332),(580,1585320401323090000),(583,8560329700476840435910),(591,1040455223477985487),(592,77380144799408472895103136),(599,206724830494772),(607,70428452361209932601024662),(608,10957829906074121445417),(609,66527768879149),(611,124830151204892793897754711),(613,20669964324),(614,4169428067708224069685),(624,75264081852691056560775366),(631,693314431198420225735925334057),(632,2211045118801780238390740591689772),(636,208914457518133),(637,63140520562491190380812954459311554604),(640,62129185398825),(646,13429734148748914294828),(647,1720550983878541359),(649,131957302001836),(650,77380144830927622167199917),(651,130307430383788),(654,13208377720165559361615),(659,14094960851357212065870),(662,14094924821460748615727),(663,752167665137393734),(664,131407076245678),(666,14020034463804409946161),(667,1013430327178879126),(671,75264524615086170844102863),(685,32039854985043497856811012),(699,8486358059002946240680),(701,3579091736498750930966),(708,72846340790325854235574436),(709,454917444608565289),(715,72846304040972139433107652),(722,2150158270771006118243477641109550),(724,1751936540138848260),(725,170427993604127),(726,574474000446768720772995268740),(727,633894820470041541673427067048),(728,89467521238471766490513416),(729,4464562473633566859304),(730,1823994134176776196),(731,1842008532686258180),(732,3514711),(733,27985281116),(734,131956697792621),(735,153934379532305),(736,115456548303288441397321772),(737,3547445),(738,124830151204843860328374294),(739,51177306242105847302383458256748167174),(740,3350797),(741,1769972931565568044),(742,8120336392),(743,3350807),(746,3449113),(747,8892402627796626964589),(748,3514649),(749,3547417),(750,3318043),(751,3350811),(752,3547421),(753,3547423),(754,70124818809623892112752776),(755,3219749),(756,3252517),(757,262460819745340580137078677510),(758,3350821),(760,3252519),(761,15238055566997742870583),(762,1387164214594281513),(764,3579091739246523285552),(765,3468379732013882720276),(766,3547433),(767,262472305868950137102397882384),(768,14499618272979467206722),(769,1783483730447679532),(770,423386197889835030),(771,1819512527466643500),(772,1842030525603495980),(773,14942340130748496445506),(774,277330607695589446404865884176),(776,8121057340),(777,229254751731762),(779,270245117116448776),(780,3121461),(781,93393320049403090404974596),(783,14056905428455328612372),(784,15237433991081509568534),(786,3137847),(787,423386197755600918),(788,20871290902),(789,3547447),(793,3350847),(794,80273342496875),(799,3547457),(800,3187015),(801,51682885509175),(802,3252549),(803,3318085),(804,77379554481078465979482257),(805,4259929636046356571905761915381018138847576130),(807,3318087),(808,1026900988382969956),(810,109960961769604),(811,116558031536260),(812,14610298737421724516418),(813,864771401797632064),(814,1080944183911415920),(815,963850593599782998),(816,819735405523927094),(817,1035908187637710950),(819,2211045120615058287353740191547438),(820,1008886589873487968),(821,8523260544995784310824),(823,62642141193712377745685398156508209174),(824,6510329909),(826,810728206269186100),(827,20737433653),(828,15385071001762416369684),(829,53332421566486),(831,2891897),(832,208913383923781),(833,66524816048176),(835,15385039458423552778281),(836,3984960646211910934569),(837,1040441476292984872),(838,3449189),(839,557138005300475246858940760244),(841,3121511),(843,495452588020785190),(844,3481959),(845,277331515939669825596911108140),(848,13540387581146570522690),(849,53330676457503),(850,544997684097597508),(854,124830151204858703735431223),(855,3481969),(856,51177427936563469212387987541813526534),(857,227055728476210),(858,8892362091552025682056),(859,1117012568181407864),(860,508962287257034793),(863,3121529),(864,1121528813467541688),(868,508963389520265281),(869,544968543817842708),(871,1715933587817988144),(872,544968543952085012),(877,41210733388109899868707539066578862216),(878,66524816064572),(880,1121514517668749471),(884,6198817656678209740809),(885,66524816048159),(889,72846082639502610793832584),(894,12617996332613679366151),(902,711649014467035166),(910,207265526038605),(914,69292256807205571728195901653097193508),(916,66524815990815),(918,8892402629996791210129),(919,1080990366486618164),(920,25637543998),(922,175926223011871),(926,1335409),(927,2150185509078721687470102641188901),(928,7932964725840985636894),(929,123314603042287727034376258),(930,13209454080476299665487),(932,77380144799410671918325920),(938,18790817797),(946,1612345298024652847),(952,30528992813381748808515604),(960,1261055725761789959),(964,53332488675388),(965,1441214007528095785),(973,1261055727171174407),(977,47832782774303),(985,68010194889106355112902815),(989,170981642264638),(991,1121502422369558678),(993,968380035106267295),(995,968380035039142047),(997,13134590743870720876585),(999,8043748802220925706402),(1000,2454434031626752461518774110044164),(1001,66526292385823),(1002,23623114843),(1004,53332622934078),(1006,1116972980930379896),(1013,25636233287),(1021,1720563079983022159),(1028,77379554481078465979474065),(1034,208913987764269),(1038,107602810147447198309589033),(1039,12080578612),(1043,1333104525116211207),(1047,202326246514768),(1049,210014103412791),(1051,1400655222267109407),(1052,108210298300759652438523911),(1053,562165247730158334401667718816080211836994),(1054,210013029589023),(1055,53332152926263),(1056,3416421),(1057,34156213174253781957345348),(1058,423386198426435604),(1059,112163407962244),(1060,1540284404713701407),(1061,3383639),(1062,3383607),(1063,3416445),(1064,53332622934076),(1065,7248552030),(1066,55531847532621),(1067,210014305050686),(1068,123709488226505),(1069,8302039248048467902494),(1070,1540282755446104086),(1071,1396149973036736534),(1072,3383679),(1073,3137917),(1074,414378998836461599),(1075,1013428127551529110),(1076,508963389520183344),(1077,508967238280904784),(1078,169328817643570),(1079,176478999003198),(1080,1612349146651205702),(1081,119309897498688),(1082,3137913),(1083,9445854489054595784873),(1084,55617081735402543207481477),(1085,9150310206077084893214),(1086,3121473),(1087,1540314091527749702),(1088,1116979577060335669),(1089,60479649857628),(1090,508962287592579113),(1091,21542715454),(1092,2548021),(1093,9445854480807251869865),(1094,1044962120432017577),(1095,3514721),(1096,93695846661227923003334678),(1097,14966841465),(1098,1040450275608436886),(1099,4464607518425262374934),(1100,6491004971315137190306889545031740),(1101,2531449),(1102,945900142709974453117105135638),(1103,210013029670967),(1104,3137857),(1105,1540284404713701431),(1106,66524816064560),(1107,9445854489055199830200),(1108,4169459613248996737062),(1109,2629943),(1110,9445854494551952662712),(1111,72846082535909922618753184),(1112,544965795038658580),(1113,1387138925356941332),(1114,508966138433749072),(1115,1616854396015837264),(1116,1612345298226036774),(1117,262470492037476332793191841836),(1118,1040453574143418569),(1119,208913383956557),(1120,77380144830940816575373488),(1121,3416373),(1123,977399330935046196),(1124,66527835906079),(1125,508963389520445520),(1126,75264524470950088624341128),(1127,8301791526421677801502),(1128,3449209),(1129,999917878961954975),(1130,3383655),(1131,7416419872882348327024),(1132,77379554490087313092378676),(1133,968375087236694163),(1134,131407076188334),(1135,72846562326919316090921136),(1136,77380144857964063808397509),(1137,1040432681274646678),(1138,77379554463061318557016224),(1139,1279075624513863692),(1140,633898146676301985933656662152),(1141,72845197092194933510815880),(1142,21475369022),(1143,208914793406556),(1144,6510010421),(1145,8120926268),(1146,414364154623983636),(1147,2040008),(1148,8120705079),(1149,292766964819337236),(1150,25502163004),(1151,11363649248705133223956),(1152,1396149423549374502),(1153,50581897461820),(1154,9445854479157984428201),(1155,188022998622275),(1156,14563614787),(1157,2271904730338006202848682145497134),(1158,13208332681418425950249),(1159,869298644079460514),(1160,1387141674270367780),(1161,8120705055),(1162,4169459613248996819009),(1163,1396146124611772457),(1164,13134545706772720951337),(1165,222655533981702),(1166,208914793013293),(1167,10920927384338698674214),(1168,188572754493532),(1170,13134568224770857803817),(1171,3579091739246523301948),(1172,77380144857964065150599372),(1173,27985150012),(1174,59377990484028),(1175,68010231796105301280063540),(1176,8120967221),(1177,23623114846),(1178,508943595894923317),(1179,8892362086054467592393),(1180,11437445230550092947487),(1181,986407080079646870),(1182,169328750534692),(1183,21542699068),(1184,50581897445431),(1185,2271899778577775274351287710793772),(1186,1396146124611698710),(1187,1441187618913329169),(1188,277332120402588641210264829996),(1189,208920095055925),(1190,16711843940),(1192,23689609224),(1193,508966138433749040),(1194,508966137829384233),(1195,3210012724991399206932),(1196,51177428023221085793878941840464576518),(1199,21475369008),(1200,197369921331294),(1201,210013029670943),(1202,210012559908895),(1203,1612350795918647366),(1204,981897982156210240),(1205,963871487609299102),(1206,544992185599705143),(1207,1040450275608019079),(1208,210014305050718),(1209,55531914534989),(1210,23958749244),(1211,1013428677844263110),(1212,1013430327178879174),(1213,972895730301067411),(1214,109960826789897),(1215,116558836457495),(1216,16711581748),(1217,109413756493959),(1218,131957435982015),(1219,33551491928950896100589612),(1220,508963389520183334),(1221,210012559826975),(1222,34156213174254881670037540),(1223,1612350795918622790),(1224,8560329648241446993975),(1225,77379554463064067738771616),(1226,4564081967666118052877509807964262),(1227,77379554463065167451390111),(1228,77380144799408473029337248),(1229,136904835760240),(1230,208914793406524),(1231,10331005444225240211476),(1233,1040435979876753583),(1234,66526292500535),(1235,210013633912911),(1236,8120942654),(1237,1013431976379195542),(1238,4706053881015717925517961905356932),(1239,131956832108655),(1240,66526292459551),(1241,127558852092039),(1242,77380144857962415681773744),(1243,3121273),(1244,77380144655275140729553056),(1245,210012559884319),(1246,131403989049519),(1247,1612349146651205670),(1248,3375225),(1249,70126220906302428157116551),(1250,11437481277489053745174),(1251,66524815949855),(1252,2039860),(1253,869299193969549462),(1254,1396149973036711967),(1255,1860038328989442086),(1256,195728371490883),(1257,25502244924),(1258,1711493216954359868),(1259,193520556703775),(1260,8120352776),(1261,25502122043),(1262,1261055728110698504),(1263,25635987503),(1266,999917329072070806),(1267,153937466695687),(1268,25502244956),(1269,208913987805229),(1270,178126320082948),(1271,1603340847884836932),(1272,25636462686),(1273,63472786966907651102848931733105393708),(1274,2302073),(1275,1071984270166909129),(1277,210030344020047),(1279,21475369019),(1280,1040435979809448071),(1281,13134969048988199067689),(1283,235851754471455),(1284,2150098845719447346883892655210500),(1285,1040449725718405270),(1286,175926222913583),(1287,153935184994309),(1288,235851083079700),(1289,8120352788),(1290,10000211990),(1291,14966267966),(1292,981902380337037398),(1293,29058670651),(1294,6510329921),(1295,972895730502393991),(1296,210560839303228),(1297,51681409089596),(1298,193520556818523),(1299,77380144655278989489987729),(1300,1873554076412198950),(1302,1080983771162443888),(1303,2398346975800010866710),(1304,70125667467949770584162437),(1305,209461327659056),(1306,574473094970082794893887996036),(1307,8560329690579020873862),(1308,574473094970082798742581878982),(1309,65289669010057028514799751),(1311,963857187447693335),(1313,108210888628097960200814670),(1315,421967749342159459622661963987299036446724),(1316,1612345298024800335),(1317,1441187618913361937),(1318,7121294493398921978018),(1319,72846304040972138493558980),(1320,121504155836510),(1321,208914457567285),(1323,14315177864286972772396),(1324,9187564043775398912183),(1325,9187564034978299257016),(1326,77379554463065167384281233),(1327,77379554463060768935116959),(1328,1035950524204638342),(1329,1035941177416278153),(1331,8120967262),(1332,1121527164670107745),(1333,14094141235261988331551),(1334,1044962120432017543),(1335,569509848836932696514374058118),(1336,77380144848956865694474416),(1337,495452590638030895),(1338,1603340847884836900),(1339,8121073726),(1340,9187564039927510933664),(1341,869295895434592406),(1342,4464575992129231691817),(1343,125352446664771),(1344,9187518980837935972488),(1345,2547833),(1346,1387141674270367764),(1347,1396151622304178198),(1349,1607818055877165076),(1350,18790916118),(1351,8120705086),(1352,8120721458),(1353,77380144799411771899830473),(1354,196828688343107),(1355,132506654990537),(1356,14906410421716555104297),(1357,1603336997177827369),(1358,8707908163812835532964),(1360,633898146196772224353516650548),(1361,118761685901462),(1362,170427993727007),(1363,2398355985748178911254),(1365,122060287959175),(1366,15053034108739421585474),(1367,9187518998432269648040),(1368,1121523315305422983),(1369,196820165517379),(1370,66526762164255),(1371,66528037625918),(1372,68010194893606655735627935),(1373,1396163717603188789),(1374,1585320401323089951),(1375,210013029621815),(1376,8120926261),(1377,72846340934460285912645768),(1378,9187564039927041032361),(1380,175926223028277),(1381,65289853509024612403519621),(1382,348489191426497603892315798599155198771376),(1383,210013029638203),(1384,119860996194508),(1385,131957436039345),(1386,591805464962424588981524570308),(1387,972895730300788883),(1388,262470492037476332793527459884),(1389,886453927976544622506294968326),(1390,9445854480807251861673),(1392,25502162997),(1393,6936846558568276579038940627583052),(1394,66526762246175),(1395,66526292484127),(1396,7261357680959025961826367155044390),(1398,1333088032240467985),(1399,9445818464106941382765),(1401,56628540252207),(1402,170981440626743),(1403,210021687107687),(1404,210014103674967),(1405,23623114832),(1407,77380144799411771899814089),(1408,188022797295635),(1409,981897982156111924),(1410,8120557607),(1411,7121267464103569645718),(1413,1040455223679312073),(1414,210014103625815),(1415,210014103592991),(1416,981897982156128310),(1417,262472003526792244406432153644),(1418,153937466613768),(1419,193520556818509),(1420,117662039179350),(1421,1071983720276877513),(1422,1044962120633180246),(1423,152464114477142015958780054190553332850734),(1424,596758434119235748101247860910),(1426,72846082535908822301819039),(1427,20669980725),(1428,999917878961954963),(1429,11363649242107862130708),(1430,7932987261437885997188),(1431,207265526022223),(1432,7748786737421893099561968374104124),(1433,66498890031625530464845957),(1435,1396163717401862197),(1436,188022327492639),(1437,68009752068149049088393352),(1438,136898996650116),(1439,66524144902164),(1440,11437445230550093045801),(1441,981897982156013608),(1442,14905446628856040955950),(1443,176479200403518),(1444,1603338098971279396),(1445,77380144848953015792959657),(1446,34156176199688194714189870),(1447,1603343596529418276),(1448,153937466794015),(1450,7121262956101197283358),(1451,860288145685758111),(1452,77380144857960215047700649),(1453,869299743725289634),(1454,1040435979876753577),(1455,348489191385925354324619846342153684394153),(1456,210014304714799),(1457,1540282755714834454),(1458,1585329197751697425),(1459,1085494517682479270),(1460,6247705145132758223098010373619716),(1461,8892407130296810021038),(1462,1080991469421314214),(1463,1121520015763841193),(1464,68010047270111171421732997),(1465,9150598493085333971064),(1466,9187564039927108141225),(1470,69823472874997517238272169),(1472,15089828501747421814793),(1473,1040435979809530006),(1474,8120606742),(1475,70125113957525223174865041),(1476,77380144848956864083656849),(1477,1950091627557322772),(1478,8302039249149591019653),(1479,1121515616441466934),(1480,169876023050248),(1481,1540287703718486023),(1482,51681409073207),(1483,66528037625950),(1484,119860593524936),(1485,945817323322278858333910212652),(1486,1013429776953188485),(1487,65894058146376852752597022),(1488,175926222905385),(1489,945892579618686710395859116076),(1490,51682885140499),(1491,16711483432),(1492,68010194893606652984156305),(1493,25637544030),(1494,51681409073183),(1495,210560839286832),(1496,1860047126156468231),(1497,1387141674538803220),(1498,59377990410271),(1499,14942159966418610831366),(1501,98966181159044),(1502,77379554490089514330595529),(1503,633898146602645627224366383278),(1504,77380144799408472492081311),(1505,14905446627756126617644),(1507,18790662149),(1508,193520556703821),(1509,15089828501748629823497),(1510,227072774250575),(1511,1071983720276762695),(1512,1720437186975457367),(1513,1842008535035191302),(1514,13208364209366274596947),(1515,66526292402184),(1516,1013431976379195590),(1517,262471399174571908733356851244),(1518,107),(1521,6510272565),(1522,69521536649080877033783430),(1524,210014103363639),(1525,1013431426489106595),(1526,208914457829467),(1527,125903880372356),(1528,8121057372),(1529,4564086920333338493970164621762705),(1530,77379554463065167451660447),(1531,77379554490087315038904480),(1533,77379554490088964776173728),(1534,77379554476576516559511712),(1535,8449568160791298883716),(1538,25503309916),(1539,614090803336760247347798605984),(1540,1441214007528095761),(1541,170427993702431),(1542,8120623157),(1543,1121520017173307590),(1547,292768064330965014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687855,get4 s2687855 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687855 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4c21a809b06e1 0x102455587730f9e 0x1c9c06483f1080a 0x33e06780c988f2) (w 0x18ac4478451079d 0x1b1c362829d0e0a 0x15b4479845f08b6 0x10dc224877914a2)) (q (w 0xddc20480af019e 0x1dfc3b784790192 0xafa064c55f0f0a 0x73456788bb0526) (w 0x182c31885950b22 0xa262268a66819f 0x157c3c287790812 0x1dac297825685db))) (q (q (w 0x1c144d482a50576 0xc74204844d08ea 0x22541e8868f0efa 0x1e1417685630ef6) (w 0x1282176c7730abe 0x284c3c243ad8b3e 0xbb4057809f0abe 0x2bc20442ed8192)) (q (w 0x157c3c2809f1426 0x157c3c282890192 0x11bc2398b028513 0x2bc4338772879f) (w 0x157c5818785142a 0xbb414487790192 0x101c5998bba88a3 0xde41de80fe880f)))) (q (q (q (w 0x129429c897110ae 0x210442786a90dc6 0x1a5446a86990dde 0x1cbc27f89670212) (w 0x1dfc3b787830b46 0xde63be849d0ef2 0x1b7438282af04f9 0x167c3b682950dd6)) (q (w 0x1244203831d06f2 0xf3c06483f30926 0x1dec223842505da 0x1de42288b0b0ac6) (w 0x3262af87850512 0x1e0c13ec14f0add 0x1dfc3b780c907b6 0xa243bc85630ef6))) (q (q (w 0x3263b9855f0f0a 0x111c4974289918e 0xc4c5968a0a85db 0xc8c320866486f3) (w 0x1241cc8201078a 0x12e448a88b512a6 0x13fc24e851b05a2 0x6541c1860a877b)) (q (w 0x164c2c2858708ce 0x218436c8b0d0b22 0x74a1e2c6150b86 0x298a0d7c27b035e) (w 0x74e551840b0692 0xdca1e7c0a70eed 0x16542938acf039a 0x1e9a1b9c461161a))))) (q (q (q (q (w 0x21d457c4407852a 0x10432e44518ae2 0xcd619a8a6c88b7 0x2d0a23cc73d0e8d) (w 0x257a252c4470892 0xf4c1ae44ad83f6 0xdf445d452f8616 0xb6c16b858d0382)) (q (w 0x2972088c111040a 0x279c1a042058212 0xe0c35045398eaa 0x109c47985851662) (w 0x213c363863f0b0e 0x15bc35d88610d7a 0x163653b89a90746 0x18c62ca81cd0b21))) (q (q (w 0x190622384490d6d 0x11e232ec73d11ad 0x11d411f4117822e 0x2de16280b6847f) (w 0xb0a332c4491779 0x9ac46642c38826 0x1fe082807e8d1f 0x138234cc4df1181)) (q (w 0x104c2cb44e1883a 0x133649a84cc8b2f 0x772247c333091d 0x13d44a441af835e) (w 0x5360c7814c83bb 0x265214fc59f053d 0x62c0f446a186ea 0x7a603683148317)))) (q (q (q (w 0x33a0c5c18b163d 0x27a408840cf93e2 0x2d6c12f8b5c8223 0x86412f817e862b) (w 0x1ade1498a4a8d53 0x116a36ec8e11251 0x118429346e38026 0x2442377c6a706c2)) (q (w 0x170c14c85850352 0x1c9e35e884f0d8e 0x161a0e1c1c306c1 0x228439a473d884e) (w 0xa6c436474792ca 0x9d4139824490db 0xa4012877084eb 0x1304488816b0c36))) (q (q (w 0x48c24e821f027e 0x111c2248b98804b 0x186e398854c8053 0x1cc61578a211065) (w 0x1dc623a8bf7132d 0x21d63c386c90f29 0x22861ce839b0b21 0x2e1a393c7270ae1)) (q (w 0x73425e4217842e 0x11c45fd48c1838a 0x95425f815c88e3 0x2d7225fc4031306) (w 0x35c06c824b04c6 0x78c0bf40d9801e 0xd4c1c68a388497 0x231e28d8696918b)))))) (q (q (q (q (q (w 0x102c53d818f097d 0x115c25a8590897f 0x1b408948cd92da 0x54c5be84008227) (w 0x176c3428bcc91af 0x4c40c346858ba2 0x17960a985e491c3 0xb045ad802d10f1)) (q (w 0x3745e580e2805b 0x24463a18bc890f3 0xda422a844f06c2 0x1156144877486d3) (w 0x6ee0dd83930a2d 0x32620980c90ee9 0x14244c380e7085d 0x160c2c886310b16))) (q (q (w 0x113442d89db072e 0x23641d6843705da 0x1dd427784190e92 0x1dfc2cf80c90eee) (w 0x1274274874d0ede 0x176c46884d50efa 0x218435e884f0d8e 0x5d42c240c98d76)) (q (w 0x5d642788410a16 0x115c362888f1449 0x10be22b86308727 0x14b624e89870a59) (w 0x9f2100c20112bd 0x162e40f876f0efe 0x191e303864713d9 0x207e27f8bed0e85)))) (q (q (q (w 0x2a9a321c4570c85 0xfc242dc285044a 0x26f42bb4317862e 0x2b0c0bd8b4a91a3) (w 0x1db246cc38d0722 0x1b4518491591da 0x22ec50d86e69247 0x28cc4f5492f93e6)) (q (w 0x2f3249ac29303de 0x252631b863d111e 0x12ba4a7c4c30b09 0x299c3c244af9302) (w 0x1d224a9c4571302 0x9c44adc59f020e 0x2e0c15289810ee6 0xffc05780bb0e0a))) (q (q (w 0x21842ca87eb054a 0xbb423386bb1096 0x1e142b88775072e 0xdfc25542719302) (w 0x142401085830256 0x2c4c06386750bd2 0xac412b8a010c06 0x1dbc3bf82a50556)) (q (w 0x155443f412b93d6 0x164c152812b04ae 0x2234262831d0a32 0x12c43bd89eb0b82) (w 0x54c26b816104e2 0x212c35e884f1082 0x1e0c25786bb10c2 0x1e143b68ae70e0a))))) (q (q (q (q (w 0x4ae3ba85631302 0xb9412f8a6b0e09 0x12bc35d88610256 0x2a82095c78302a6) (w 0x1e0c3ba859f09de 0x15c436385db0e9a 0x5864c087850ef2 0xa543aa89e70fa1)) (q (w 0x1b1c2ed876f0efe 0x1d344c087850ae2 0x1de409581610eda 0xbb454b87728257) (w 0x1de43ba87830256 0x5860a7877a8257 0x4ac2b1827d0ef5 0x1dbc3bf89530eea))) (q (q (w 0x1dda095c9810f0a 0x4ae095827188aa 0x1cbc4c084510f09 0x114621b8c0484fb) (w 0x2e6a255c2cf1229 0xaac15881a31626 0x1dbc3bf891512be 0x161421e8445059e)) (q (w 0x213c43082950b0e 0x1b1c35e86bb0c7e 0x1ddc095877d095e 0x1232257c7750512) (w 0x2f1c17e41118222 0x10fc45f848489df 0x21fe2218abc8ceb 0x212405d8b0109dd)))) (q (q (q (w 0x19fc43f44ef88b2 0x19fe13889810f0a 0x19d42c38393019d 0x19fc11e876f1142) (w 0x1aec43086bd109e 0x115c362888f090a 0x2382067c2710886 0x33c2b8448580da)) (q (w 0x1dea067c9810f0a 0x1dcc064c0c909be 0x1db4095856f010e 0x1de44c08785095e) (w 0xffa043c271019e 0x1c742ad40cf8176 0x1474017872f161a 0x210446a886114ea))) (q (q (w 0x15b435286bd0d76 0x26043c2876f0efe 0x1df424e84550eee 0x158c3bd84ff0256) (w 0x21e04387830eea 0x2b64485813f023d 0xe742218488823f 0x1dbc3bf858b023e)) (q (w 0x21842ca8af9085e 0x1ddc22b86750d76 0x223c35e884f0512 0x21c3b585710d8a) (w 0xe4c0ff89810f0a 0x1e142b882890eee 0x1dd43bc874d1302 0x21c2f9876a823f))))))) (q (q (q (q (q (q (w 0x1de414487770257 0x13a44c087851382 0x233431041ff823e 0x3042b886bb10c2) (w 0x1ddc22b81ff0efa 0x21c3b587790512 0x1aea0ffc9810f0a 0x7fc13e84dd0256)) (q (w 0x47c14487770ef2 0x1dd44c087850ae2 0x10e4485411f8ee6 0x1dac15784aa8257) (w 0x15c4363863f010e 0x7fe4c087850eda 0x1dd2138c4d513ed 0x47c0ff859f15fe))) (q (q (w 0x1c144ad877484fb 0x218413e844d107a 0x47c3b9856f0d76 0x1dac4c0878503fe) (w 0xf84176427d810e 0x30c3ba87050832 0x1dac08f81ff0b3e 0x160a144c27d010e)) (q (w 0x29dc427851915de 0x15c415d86bd0192 0x1ddc2098bf50e0a 0x47c0ff859f0512) (w 0x21c3b589810f0a 0x1dcc13e8389086e 0x1aec4e289ce810f 0x32606086c70c56)))) (q (q (q (w 0x1dbc3bf856302c1 0x15bc3ba80870f06 0x1f3a043c9810f0a 0x2a0c552411f86ea) (w 0x7fe1ed8b5e82c3 0x2a1213ec37f0d01 0x1ce44878087079e 0x32444b42898502)) (q (w 0x5f40ad80188193 0xbb62078bfc82b7 0xe8c45d8b611285 0x1f6a1c4c5950b26) (w 0xde41ac43939212 0xde64b7845a86b3 0x2b8a18bc449062d 0x228a1cec4570ff6))) (q (q (w 0x157c3fe43cf896a 0xcb41308a3687c3 0x2dbc26c8ab1114e 0xfd222ac41f0b3a) (w 0x19430643f584d6 0x12ae3e1880a8913 0x23ac34781d70369 0xbdc13d81af069e)) (q (w 0x86408b888b05ea 0x6be272859b04d6 0x166c4568be30fe1 0x1fda0daca5b082e) (w 0x30431085f3027e 0xfa43f841d788ae 0xfa62df86f684f7 0xa9438885d1144e))))) (q (q (q (q (w 0x30430280c303ae 0x1e3c3f8827b08ae 0x13942cd875903af 0x9ee0da8261035e) (w 0x9ea257c4fd1711 0x9ee4e483e10abe 0x68c48b89010911 0x2ac012816b09e6)) (q (w 0x48c34482df0982 0xb3c3fa813f043e 0xb7e30f8582804b 0x2d02244c0250f1d) (w 0x1222055c21f0156 0x6d4130855d0abe 0x984557855f0fee 0x157c3ac81af036a))) (q (q (w 0xf844e481af04f6 0x2abc3f841af91ee 0x2b0a0dac55f0fee 0xf6c4728a61009e) (w 0x22b436087f2809f 0x1e3a13dc59b04c2 0x24a2244c49b0892 0xecc1d7878f09c2)) (q (w 0x126c21884891622 0x1e4c5c783db14f2 0x6bc13d84e50b36 0x1574494427b87c2) (w 0x10c42728ad10766 0x107c2cd83db0936 0x21b2244c55f14f2 0x2b0c02d80a71722)))) (q (q (q (w 0x13940608489071a 0x166c1ed849b043e 0x157c3f8438d883e 0xe4408f438d871a) (w 0x11542af88c505e2 0x10c41c6816d0aba 0x107c1ed8a790936 0x203a0b6c4e50b36)) (q (w 0x157c3f9438d8aba 0x6bc13d816d08ab 0x5b647b89c907c2 0x1d5c0d7c1230995) (w 0x21b44448aa484f7 0xaec4ab4489843e 0x41c38880a70536 0x5b40eb87f30f1e))) (q (q (w 0x1fc447b84e50b36 0xfcc01281b483af 0x157447b81d70f1e 0x1efc38840258eb2) (w 0x21720dac0af0176 0x230c4258b2b08ae 0x29c06e85d30ba2 0x1fd43f887f3036a)) (q (w 0x296436084170eb2 0x23dc272802504c2 0x284430e40258aba 0x6d610f80a710da) (w 0x1e42012c55f0049 0x1b643c485c3150a 0xa6c3f98ae10886 0x2dac2a541d7814e)))))) (q (q (q (q (q (w 0x23a428b44c18aa6 0xd3e1e9834f0a82 0xbbc10b82c70219 0xd8c28b81b9035a) (w 0x13041a785510a62 0x166c135888b16de 0x15741158219029a 0x2dbc0eb8b7d09ca)) (q (w 0x222c1fa89050432 0x940b6859b04d6 0xf84012c9c911ee 0x53633b84ca821b) (w 0x14940a189df039d 0x4e20a1c2b9038e 0x189441e41398246 0x24c441a416d954a))) (q (q (w 0x4346068834835b 0x160450183f0838f 0x7140a241cf886e 0x51610f885f048e) (w 0x72a0e2cab50e3d 0x159c3fe41cb8892 0x71c10bc08703af 0x91e2b38086838f)) (q (w 0x1b1444784571265 0x4340d6434f8ae2 0x4020d6c817042e 0x2c5c1cc804309de) (w 0x2f1c1ff8b010916 0x1b142ed884b111e 0x19ec4ec86c70d76 0x40622c80bb0ae2)))) (q (q (q (w 0x48c2d4838314ad 0x1e6c2c382970b0a 0x21c053829b0996 0x132c1118121042f) (w 0x88c029429790da 0xcb4276835c80a7 0x112418b8b330062 0xc5e189841307a2)) (q (w 0x48c1ccc89b0995 0x159c04388351042 0x216451643f58ac6 0x34c065845a88b3) (w 0xfd61fa87fc8917 0x116c594889304a5 0x104c245840b065e 0x26c438f44c184be))) (q (q (w 0x94a270c2a5058e 0x130440584e104be 0x13b63e9824689c3 0x1304277c80b0ffa) (w 0x31c22d44c18ece 0x1384260871f019a 0x2e1404344c18ece 0x22ea270c0af03ae)) (q (w 0x2354430852d0ff6 0x11142ac82211096 0x1af435d8175087a 0x15c424e88f30d96) (w 0x158c053829b1042 0x20b40eb87fd010e 0x2c1c0a988290fae 0x75e12f84ab09c2))))) (q (q (q (q (w 0x22e409b802d04a1 0x1b412f8479063a 0x1162016c6bb11aa 0x104c036897916e2) (w 0x7a627181e888b3 0x20a42b7802d08b1 0x97c20981e91042 0x97c26e85e4805b)) (q (w 0x7a401684ee83d3 0x130403681d70e3e 0x1e7441a83f50ece 0x4343f681c7035a) (w 0x248c0898516805b 0x8642748a71090a 0x6b61ed859f04be 0x2dc20e3c2a30aed))) (q (q (w 0x11bc201801303e6 0x29ec057841308e6 0x7ce1c8851683af 0x29c42a784d511a1) (w 0xe461ed859f05ce 0xfd626a832d0069 0xf6c42c85310aa1 0xb0c5ec844a88b3)) (q (w 0x23741b1836d08e6 0x11cc1db44798a62 0x285401e43b7864e 0x25e4057833f0692) (w 0x6dc1db80130a6e 0x11e42a785110376 0x2d6c162808508b2 0x82c2d7810905c6)))) (q (q (q (w 0x442cf8bf5001a 0x104c0d683db07ea 0x6e423c854e807b 0x167c5ad82c505ba) (w 0x8342bb408587b6 0x167c1c882f48417 0x7cc0eb8a92841b 0x8320dcc59f0372)) (q (w 0x71a0ebc0850416 0x16bc0eb81b90aca 0x6b41ed83f50022 0xf20dcc59f0826) (w 0x2141e0845909be 0x167c0dc82c1058a 0xf6c20983f50022 0x21614d8610807b))) (q (q (w 0x6e621b8ac1010d 0x11340e3cbab0a9d 0x2120ebc3db1526 0x21840eb81f389fa) (w 0x21c0dc85730d76 0x75e01e859f04b2 0xba424d84371581 0xf412c808703ae)) (q (w 0xf62cf83db0826 0x132a0ebc0a7010d 0x85428a420b8b86 0xb7608d8398841b) (w 0x1b1c14d81231715 0x75c2b987590fea 0xb74186433f8456 0x7a41ab42dd867e)))))))) (q (q (q (q (q (q (q (w 0xd8c00684e900da 0xf6c16e81e9861e 0xfa43ac42dd807a 0x1fc44fa830f92fe) (w 0x22bc08383498212 0x7a400882dd010e 0x11fa0f4c03d07b6 0xb76332844912b6)) (q (w 0x167c1b1836703d2 0x135456141e9807a 0x2ccc1f8833b0062 0x341ed8013088e) (w 0x293a19dc3130832 0xba453743298652 0x13f45f842e385c6 0x10dc06b82e30a9e))) (q (q (w 0xec424c8aff020e 0x341ed859f14c2 0xc4c19d8329035a 0x96411d40d78832) (w 0x23cc140829b010e 0x35c5998355086e 0x35e1ed84190626 0x41c24c8a5f1719)) (q (w 0x1264218849a8477 0xf6c2cf83490653 0xd24225849a8677 0x167c0d6823b0676) (w 0x26d40dd423b87b6 0x24c04881df0e5a 0x167c084821b00d6 0x2c3a006c00d07b6)))) (q (q (q (w 0x1c4410c8b590a32 0x1b1c2ed859f061e 0x145a035c6bb10c2 0x13a45a58113090a) (w 0x24e2cf825f0432 0x34035c06b0fe1 0x88c10b400d8ae2 0x1fc43ac808710da)) (q (w 0x213c00681071372 0x1b1c35e85db0b86 0x8ec1c980930ae2 0x8401e81e901ae) (w 0xb42cf810d0022 0x1ef414b8758801b 0x1af42ed85c3109e 0xb942b887f10d8e))) (q (q (w 0x167c08389b9010e 0xa84388403d8e6e 0x75c43685590fe2 0x4240354093810e) (w 0x170c39b8093115e 0xf4035c5710d8e 0xb1c1e38a26807b 0x424324870d086e)) (q (w 0x1b1c2ed8071162a 0xd540ff805b0ade 0x741818305149e 0xf6c2cf83750032) (w 0x26e404340938832 0x167c58a8ac10e02 0x16c2b986c70bb6 0x10dc20c83db06aa))))) (q (q (q (q (w 0xebc1f6859f0e92 0x167c3a4849914be 0x173206bc41907b6 0x1b1c2ed80dd0dd2) (w 0x159c0eb41138ae6 0x6ee27481138226 0x44e08381090225 0xecc56a83ed15fd)) (q (w 0x44c10c8b590796 0x10641ed859f0376 0x35c08481070126 0x1aa2049c03d0126) (w 0x63c0db853102a6 0x13a45ac8b4b0a2e 0x26b206bc59f0432 0x2112089c15900b2))) (q (q (w 0xfbc04e80af014e 0xdc403880871586 0x132418e83310ace 0x10cc22685170322) (w 0x35c494811315fe 0x111c0f6836d0ac6 0x2761ed84190b3e 0xba413f896b0781)) (q (w 0xca404e8a7105ce 0x10cc4ad83db0832 0x2762cf844715fe 0x14c4178818f0a2d) (w 0xf6c2cf8929013a 0xe1204ec56306da 0x9f4284897300ee 0x272089c987088a)))) (q (q (q (w 0x111c4ad81ed0376 0x24e01e84190126 0x1354402849d0225 0x7c42c885191252) (w 0x1b142fe884f10c2 0xadc36386bd0d76 0x1d6c03289a90ade 0x35c22687130df2)) (q (w 0x2bfc4ad81ed1006 0xdb421284470ac6 0x1f0420c83db0b3e 0x111421e873e813b) (w 0x35e5f88a7513de 0x44e25184cb048d 0x5663ad8919048d 0x167c3a489b90371))) (q (q (w 0x1ad449441b78e72 0xf6c19583b100e2 0x2d9c0ac88048373 0xc44038804d1006) (w 0x6e41a9835b060e 0x13620c83db0b3e 0x13f457f843717e1 0x8645ac8b4b0766)) (q (w 0x15bc35e8841009a 0x1360db81090b3e 0x21040ac811301ad 0x201436386bd0b86) (w 0x13542b7875b1006 0x2f7402684e909be 0x27450c83970f82 0x34016803d0126)))))) (q (q (q (q (q (w 0x2cb41828352807b 0xd4a026c0d30196 0x1f3c00c801d0606 0x104c42c804d0a6e) (w 0x2761ed87370127 0x424102832906e9 0x2bc29b837481af 0x7c36d85bf064e)) (q (w 0x1b1c2ed80d700e2 0x6c00b87230ade 0x102a06bc31b0826 0x104c18286db06a2) (w 0x25ec29b87ce8227 0x620acc4130196 0x104c069817d10ce 0x137c26a8112836f))) (q (q (w 0x24c0ac830309d2 0x2a4a049c1b707b6 0xdd45f5811388de 0x135406b41b790b2) (w 0x6dc04e84df09d2 0x167c086803d0126 0xf6006802d07b6 0x45a04ec4d51639)) (q (w 0x2b206bc25f09d2 0x112418583f10ace 0x2b6209801b0e6e 0x16408bc1f30a9d) (w 0x12fc17182e104ae 0x264043897b1586 0xfc42b3836500e2 0x264c1858a1f03da)))) (q (q (q (w 0xf6c2cf86650892 0x16625880ad0826 0x2efa038c413143d 0x2d6c16283c10a22) (w 0x15a20dbc3630582 0x95c0e8869900b2 0x167c1ed81b71396 0x12c403883650196)) (q (w 0x6dc129825f015a 0x12c403883650196 0x16605683db0b3e 0x13a4106804d14f5) (w 0x104c1ed859f04be 0x144426a8bbe8373 0x29ec0c782150a2a 0x6ee1b183db0b3e))) (q (q (w 0x1b1c37d85fd15d9 0x7440ec856f1676 0x6dc12b813702ba 0x1c43b0812303a6) (w 0x167c26f84d51036 0x964043841307b6 0x1c605681b90376 0xd8c1ed81f305e1)) (q (w 0x9642cf8071010e 0x1c620988950376 0x1c406980cb06c9 0x72a02cc0ad00b2) (w 0x167c16e40718832 0x1be2056c36706c6 0x576187875b0b7e 0x5720ddc21b1675))))) (q (q (q (q (w 0x97c475415d93ea 0x14402581bb02ba 0x2bc1ed80cd00aa 0xd94063806a80a3) (w 0x2b439b80ad00a2 0x2dc2988b5880a3 0x167c12f821911c6 0x21840e3405586c6)) (q (w 0x81c35d84fd089a 0xbcc14085730c22 0xcfa056c3db0b3e 0x2b410a8133061a) (w 0xb1c08389b9010e 0x167c39b805500d6 0xd9c02c82dd00a2 0x434006803d06c6))) (q (q (w 0x1e8a006c02d0b3e 0x1c3c123803d8536 0x9ea028c7e1020e 0xa5c3ab40559136) (w 0x213c5a8870f05ca 0x1b1c35e85db0b86 0x21c3f087b90ae2 0xb42cf80511372)) (q (w 0x2e62028c00d0e66 0x103c4cc84a105da 0x64c18a805480b3 0x21c21a87e501de) (w 0x11bc59485670ac6 0x1ccc0148b9917ca 0xa6207815b047e 0x276c0f180a10275)))) (q (q (q (w 0x213c2a780db03e2 0x1af427e85db0bfa 0x25f42b78bf10d8e 0x1bd43f487b90eae) (w 0x7cc04340558fce 0x15410c85670a9e 0x19541d884370042 0x2ca45ec8491015e)) (q (w 0xf342398aa3093e 0x424207815b0052 0x45a014c59f00b2 0x293415180870a62) (w 0x97c1b181b705de 0x54c03940558432 0x86402a815509ae 0x9ec123405584be))) (q (q (w 0x1542b786c70b86 0xa41eb85630fca 0x14420780590212 0x34399802d0b3e) (w 0x14600687df0053 0xa642c281a90471 0x16649887e280ab 0x1ae15b82bd1175)) (q (w 0x1ce36385c30be9 0x2b62e5862d057d 0x2a6205bc86115f1 0x171a063cba1168a) (w 0x102a066c2330146 0x261426240db849a 0x98c26d8251111a 0x24841ff410982a6))))))) (q (q (q (q (q (q (w 0x4ce1968226822f 0x42409dc55f0f1d 0x55610586908213 0x16ec33c809f039d) (w 0x2c0429c415d9082 0x6ee2ce88a68327 0x6ea0e3c2930c11 0x14043fa41bb84c2)) (q (w 0x6ee0dd87570397 0x1e9c3ac88850fe9 0x1584043855f0376 0x6ee09d81090aba) (w 0x73e09188c30e49 0x7460e784371255 0x268a0ddc1bb07c1 0x122c1bc41d3858a))) (q (q (w 0x136420b813283b3 0x77e0848ba68267 0x4ca002c005010d 0x14040ef41338abe) (w 0x1f942b0808707c2 0x1652099c55d0266 0x1b7c40f89d7057e 0x48c33c861f0cfa)) (q (w 0x25540c6862f0c12 0xa64143845709fe 0x157c3fa418d8d72 0x2d3c13e830883bf) (w 0x5aa0f4c841109e 0x7a42fb866d0dfa 0x19141a0805f017e 0x28c14c82870c06)))) (q (q (q (w 0x1ef40c686b90152 0x3a444284ff12aa 0x77c2af812308ae 0x157c3f8855d07c2) (w 0x27240848ba70266 0x1f7a074c1bb08aa 0x2e9a084c55f0d82 0x42422a413384c6)) (q (w 0x13f444c410981d2 0x170c31c86d914a6 0x1d620b5c28f1186 0x5ac0eb82390246) (w 0x157c3d38087051e 0x1fd4074859909a6 0x158447b855f0aba 0x424131826108aa))) (q (q (w 0x4aa084c55f0f1e 0x10bc5e6848710aa 0x1b34430845715f2 0x4d2095c6d7111e) (w 0x84432e8a8101b2 0x238c02b832d068e 0x15fc26488d70802 0x15842ae826302a6)) (q (w 0x36607484d30276 0x1fc41478baf15f1 0x12bc529418d90e6 0x1d640fd812b0dee) (w 0x1fe43de88730fe2 0x4340c681e30fea 0x1574258856b074e 0x158404384810a66))))) (q (q (q (q (w 0x424534851901b2 0x3a4269857f0abe 0x279c5db8238831b 0x18fc2ed85c3018e) (w 0xa3c09186e706d6 0x1fc43d3875915f2 0x9843fa87f90f7a 0x1584043855d031a)) (q (w 0x14642af80d90276 0x3a4269810914d2 0x15fc20b87de81b3 0x364074855f09a6) (w 0x42413680da831b 0x21bc56440db8276 0x102412b844d054a 0x75e35187108377))) (q (q (w 0xcb43d281bb01a2 0x9842be80db0992 0x4ec2b08087031a 0x42453485190abe) (w 0x36606c80e909a6 0x36e33e86df1745 0x3a406c859b0f4d 0x221c564418d8abe)) (q (w 0x1720f4c4570377 0x2a405185b513ce 0x17ec01f895883e3 0x252434281f101c6) (w 0xac41558195125e 0x10e406d88c303d2 0x2154095885113d6 0x1fe43de87f508ae)))) (q (q (q (w 0x13206dc28f0fe2 0xfcc44a83f5013a 0x29a4043854301b6 0x23dc2b0855f0af2) (w 0x14cc2ae84b1031a 0x36409d810909a6 0x167443b404d81d2 0x36e2278b6281b3)) (q (w 0x13ea074c2a710b5 0xabc09e4109923a 0x4ee10f81628257 0x6240f282d30a19) (w 0xe8c305890b0d3a 0x227c2c984270706 0x1b9c2c389d30b0a 0x8f417f813b0db2))) (q (q (w 0x1d6209dc28f043e 0x13fc16f413d8396 0xabc09d41638246 0x6264d989c28277) (w 0xd720c6c2af0099 0x2e7401a41cb87aa 0xf441e4896883cb 0x7c60608a3e83d3)) (q (w 0x1ea0fdc2950ea1 0x1ee048808d0362 0x23600e80190dc5 0x2722048c51f1699) (w 0x2a1a0d8c04d11e2 0x1bc0e541ff95ea 0x6c60d8845480df 0x1ff43ac859916b1)))))) (q (q (q (q (q (w 0x7fc517851903c6 0x272409d828f0182 0x6c43f884b1009a 0xb5429a81fe8277) (w 0x188c426884f0c6e 0x134060818d166e 0x1e9c09d87f11392 0x2b1416c413b8abe)) (q (w 0x2abc264848f02ee 0x2c2c0f2855f146a 0x8f409d832d0aba 0x4ee0d884d9009a) (w 0x27220bbc3d10119 0x4342af855d027a 0x3660d8813b01b2 0x36420b841d0fe1))) (q (q (w 0x1340da89c881b3 0x1362af87df01b2 0x2a1206cc28f0255 0x29c14d85850c32) (w 0x2f605e86028257 0x21a09dc2af182d 0xa6c4ea413d84d2 0x6362b0855f010e)) (q (w 0x25c40d8c55f0fed 0x15740c686cd10c2 0x6361f0804d089a 0x6d64b888631339) (w 0x72e38b84751005 0x79602481bf0bd5 0x27bc27c81290c8d 0x13fc53a8a73116a)))) (q (q (q (w 0x213c48e88410a36 0x26d20ffc9710dbe 0xecc51c86f302f6 0x8161ed8363075e) (w 0x23141ba87cf009d 0xf6c24d832911b2 0x145c538404f840a 0x24a446e81d5031e)) (q (w 0x42a103c3db1472 0xe3c56a806f08ea 0x13c46e81d514e2 0x4342ae82070d82) (w 0x139c02685990a66 0x13e0c683db083e 0x154436e817b1585 0x13c566406f87b6))) (q (q (w 0x1574037853103aa 0x1664273804d040a 0x6341ed86c1083e 0x652027c8f70abe) (w 0x29d429d864f033e 0x1a343578a4310ae 0x1b4c36a8a4910c2 0x1274477886b0d9a)) (q (w 0x1be27f851b05a2 0x262443481370495 0x81c46c8490831b 0x1342cc8b7507b6) (w 0x1cd20cfc41f09d6 0x1e520eac2b3168e 0xaec3dd4205899a 0x46c0c64207954a))))) (q (q (q (q (w 0x636275828f08fa 0x1e3c0cf84cd0ff9 0x2dbc3d38add0aba 0x67e20f804d0fee) (w 0x98c2ae818d0fe9 0x16643fe84cd0f1e 0x1fdc2b08087033e 0x2dbc027804d0f4e)) (q (w 0x20ea027c55f11ee 0x23bc43586cd077e 0x63624e851b09fe 0x10fc24188b70c95) (w 0x12744b889a7031a 0x26320c6c51b09fe 0x67e0fb8503024e 0x21a0fbc46f1685))) (q (q (w 0x14cc012420b84ce 0xeb45e08b42804b 0xb3c38188cf08e2 0x6361ec818c841b) (w 0x1d6420c80c30419 0x343a7859f0eb6 0x8365d387690a66 0x1d6415d8a170cc9)) (q (w 0x1da4299800d0e9e 0x104c5fa8703174e 0x856106859f07b6 0x129410a81f715fd) (w 0x7de106859f0eb2 0x39c2f1807d01f1 0x142428586c7076e 0x2fc42b785190a4a)))) (q (q (q (w 0x22f43af876114ee 0x1d8c3a98759126e 0xf6c5fa87030576 0x1da4299800d0e9e) (w 0x10dc2398397174e 0x7dc43380af0586 0x3610684130b3e 0x1da400689310eb9)) (q (w 0x159c3ac400d974e 0x1d7a006c00d010e 0x1d4c0a7807d8ac6 0x15c400687670ec6) (w 0x212006cba70ed2 0x3f444b40e789fe 0x146c4b8896d17aa 0x3e643088d50182))) (q (q (w 0x1c7423382b90385 0x2c342c88a7717d2 0x1aec43086bd109e 0x253c0ca40fd8ae2) (w 0x1f627f807c8387 0x23ca0fbc55f0ed1 0x11cc29f420d83f6 0x8840e083b4842b)) (q (w 0x10e456482db0ab2 0x212c31e82330516 0x17442ec88c31256 0x24aa10bc28f0ba6) (w 0x85e2e98217087e 0x250210dc43910a1 0x277c29e4227851e 0x2674066423b8a42))))))))) (q (q (q (q (q (q (q (q (w 0x33648e82870442 0x25a2110c0a70515 0x1b642c3424b852a 0x9342f080f4849b) (w 0x96612e8086849b 0x21a12ec847010d 0x99404342638aca 0x96e12d808684cb)) (q (w 0x4d2133c22b04dd 0x1f1c04341358456 0x206040808684d3 0x21a136cb25010d) (w 0x8ac5dd426f853e 0x21e2c4808684f7 0x1fda00ac22b0029 0x9fe3ff822b809a))) (q (q (w 0x1ae235846500d5 0x164c2ca83a302d1 0xa601487f08517 0x7c44fa8a8d048d) (w 0xa43c887f1020e 0xe0c333880283e3 0x98c2358465044a 0x161441e89cd0b0e)) (q (w 0x6f41648713154a 0x170c42788610512 0x1b1c35e86bb0c56 0xbdc15282810ae2) (w 0x1f0440381f105ea 0x86401487910b3e 0x303413241bd9016 0x1d6c0148791037a)))) (q (q (q (w 0x9cc4ef85a48053 0x1844597853b069a 0x1b0c35786bd109e 0x1aec430859114ee) (w 0x3fa0dec56f0e3a 0x2e7a07fc46508d6 0x1e2a0f8c0190026 0xf240bb4289927e)) (q (w 0xa5e2b187fe82ef 0xa864ce829f9046 0x11f20e3c285038d 0x64a151c299024e) (w 0x18dc31d884b0baa 0x115c30586591532 0x2e920c9c4410876 0x180c4f383411236))) (q (q (w 0x2e843aa82ab032a 0x252434282d70522 0x2e920c9c4570326 0x1e041a040a18142) (w 0x3aa03ac0750116 0x1d407880f50856 0x181c30182230bba 0x17844af86b70466)) (q (w 0xa5431f85db0b86 0x213c5294075814e 0x1c5c226816c8117 0x1eb42cf8bf50922) (w 0x1e5412380f18702 0x3d620983db0ac6 0x8fc38b8729048d 0x208c2cf87ad01ea))))) (q (q (q (q (w 0x3d62b1855f15fe 0x1e540288ae50f59 0x157c123882301e2 0xfcc07a844d0396) (w 0x158c1ed85330826 0x5ec0b9825481e3 0xd741a9854d0806 0x164418584e90a32)) (q (w 0x74443081f10e06 0x1af435d82b309fa 0xa3c2b789a90c22 0x10f449540f5889a) (w 0xdc0f9839482db 0x157c3db824707a2 0x2ba20b9c0710616 0x95c0b688d5026e))) (q (q (w 0xadc35e86bb0a16 0x26a42b78085054a 0x113418e832d0f5e 0xd945948ad70132) (w 0x1cac384829b02e6 0x158c3d687a10f6e 0x1c41bb8a1f047e 0x5b620982470abe)) (q (w 0x13fc43089711035 0x1442b780850d76 0x4dc0e78a2882e7 0x6e40db876904ae) (w 0x12740da802d0b3e 0xa6c0b988231056 0x91c2af83d10ac6 0x113404c801b001e)))) (q (q (q (w 0x2b5c196831d1652 0x5da007c0710826 0x5ce2098b3312f2 0x21844b880ff10ad) (w 0x1f2438b881b109e 0x13fc28286bd0d76 0x91c19680850ade 0x144299804102e6)) (q (w 0x287c11f85630902 0x3fe1f98bdd0826 0xc74150869312cd 0x16c20bdc32d1056) (w 0x73c00985f7036e 0x11bc20180650246 0x6b424886ff0ed2 0xb41ed859f03da))) (q (q (w 0x1d2c42c832d02f6 0x91c14d85631046 0x104c50f80ff0fba 0xf6c0b941ad8abe) (w 0x3fc3ee81ad1666 0x3fe2af8413143e 0x3fc00d800f02b1 0x3fe5d68720801f)) (q (w 0x1c641de80f50e3d 0x104c1f984810396 0x11bc2268859047e 0x3fc07ac44d15ca) (w 0xf440b6855f051a 0x564226832d06ee 0x6c1238b2912f6 0x3c11f85630826)))))) (q (q (q (q (q (w 0x12442a285a281ff 0xdc07a835d072a 0x157c1bb85630062 0x3c0b6830b048e) (w 0x3d620983d100e2 0x8fc07a86eb0e19 0x3c0b68247051e 0x3d62098a1f01fe)) (q (w 0xcb45278b3303b1 0xc2c1e880ff0826 0xe5427e8bb482b3 0x3d439087dd006e) (w 0x5b42af824702b2 0x8fc1e8830b00e2 0x3fc0078413143e 0x23c2a385a281eb))) (q (q (w 0x1244249835d0216 0xf740858c06811f 0x664044808f07b6 0x10d4018803701de) (w 0xc4c00983f108de 0x104c50f823f0abe 0x3d407f800f10b2 0x157c48987dc8113)) (q (w 0x8fc044870d0cb6 0x3fc0078413143e 0x1a84299808c801f 0x167c09d87ae8113) (w 0x2c2c3cb846f15fe 0x39c414408f801e 0x102412380af011e 0x20ac2b1881b0826)))) (q (q (q (w 0x23e585846f0abe 0x1ebc38c81070f65 0x3be42f8a870576 0x113423a8ab50e31) (w 0x2a0c07780af1356 0x91c1e8800f0f2e 0x2164047808881df 0x157c077882a811f)) (q (w 0x12c22d40ef811e 0xcb40b9809906aa 0x1c407785971416 0x104c04783d10616) (w 0xcbc51d840a8097 0x6cc1338038811f 0x1ecc2898107031e 0xdc18b80d5072a))) (q (q (w 0x3c2b1809908b6 0x157c038804b0962 0xf44185808f048e 0x7fc3cf40398826) (w 0x23e5cb88311046 0x23c3ce81c51069 0xe44d5844d08ea 0x157c025800f0ac6)) (q (w 0x13a43a74039848e 0x13f4039859f05e2 0x21414d856f0f0e 0x12c459f87070e52) (w 0xd742a2839480e7 0x26ac13d8031006e 0x1cc23a80318cca 0x27c1238363001e))))) (q (q (q (q (w 0xf44185803901e2 0xde02580710826 0x227c390895b0f6d 0x18544268861154a) (w 0xdc3cf821f10da 0xe4123855f001e 0xdc2268030806f 0xc2c03882470072)) (q (w 0x4a018c41307a2 0x26ac13d80fb086a 0x5ea01bc03110b2 0xe641188350536) (w 0x163c0a2847b012d 0x217c4598275034a 0x18ac226821f0da2 0x1aec46a86c70b86))) (q (q (w 0x1cc0a7879480e7 0x1abc41785a3005a 0x39401c856f0d86 0x4c1dc83db086a) (w 0x124c24a80210abe 0x26ac01b80af04f6 0x158c209885917b2 0xc4025800f05fe)) (q (w 0x86123844d013e 0x544d5809901a9 0x3c2268021048e 0x14dc08f840a802b) (w 0x104c42c815b01aa 0x72010c031001e 0x104c04c88670a6e 0xb42d140398062)))) (q (q (q (w 0x124c24a83db011e 0x11d412380370abe 0x104c00a80390042 0x56025800f0ac6) (w 0x3c3308c0d0fb9 0x91c1f883130abe 0x104c018801502b6 0x102404d8434801f)) (q (w 0x2164007801d08de 0x2d2a007c4130062 0x25da00ac59f0432 0x104c00d801d0f9e) (w 0x860078449088e 0x232016c02d0f69 0x3c224844710b2 0x4fc2d581f08063))) (q (q (w 0x24c2cf8b1117ea 0x18ac42785870496 0x12942b786c70d7a 0xc14181835309d2) (w 0x22400c8beb0026 0xf6c2af88590c82 0x111c22480210062 0x3e209800f086e)) (q (w 0xabc388826d0f4d 0xb5a010c7370576 0x1b1c31f82cf080e 0x863fe80210ae2) (w 0x104c1ed859f17e9 0x10dc03f86f68063 0x11b201bc8f3095a 0x12d43fb4039887a))))))) (q (q (q (q (q (q (w 0x18842f983ff0b22 0x15c435d884b10c2 0x3043ac87df09d2 0x19ba025c7f108ae) (w 0x30429987bd0ff2 0x15c402587f108ae 0xddc0768ad08097 0x154c56c85290782)) (q (w 0x13f414081ab0a92 0x125c21b85830b0e 0x1714226846708c2 0xa943d3859f020e) (w 0x1fe426a89910d5a 0x1c4406087bd0e6e 0x322039c3db0186 0x1fe06087f7027e))) (q (q (w 0x1aec03f884f00e5 0x1fc43ef85710d7a 0x108a039c04b0fe6 0x15ac2cf801508a2) (w 0x18ac55d802080ff 0x2eaa010c5710d8e 0x86403f8b59089a 0x843d3859f020e)) (q (w 0x1c44299804b0fe6 0x218435e884f0186 0x863f885710d76 0x3044c8858f0b89) (w 0x1fd2025c5710d76 0x12c3ef84cf029e 0x1fdc3fc87bd01fa 0x1fc42b886bb01f2)))) (q (q (q (w 0x1d6401087de8097 0x8602587fd00e6 0x235412185571219 0x12e36386bb0c56) (w 0x275c1dc8acb0f4d 0xf0c36286f1111e 0x122c3a0845f0aea 0x1ce3da80af047a)) (q (w 0x1eac03fc00f0f4d 0x275a039c75100e6 0x1bc43d5806512a2 0xfd41dc83df07b6) (w 0x32c3a0865b00e6 0x1d44057823d01a6 0x1124223896880e7 0x25ec03485ac8113))) (q (q (w 0x104c0f483871246 0x25a4395832d09ba 0x2363d2847308de 0x2184046883d0f0d) (w 0x1c24226856d0d76 0x23602687b708ea 0xcb420980731129 0x1e1c3d2804d0f6e)) (q (w 0x11d4384808d156a 0x1ce02687b7089a 0x22ea025c13f0095 0x4dc12a408d93f6) (w 0x23e28d82d1137e 0x9ba049c2af118d 0x279c5e94097820e 0x257a04cc36910f2))))) (q (q (q (q (w 0x18fc3a98b9b0346 0x213c2c283830d8e 0x1aec43088f30d7a 0x22440b8409b8ae2) (w 0x18ac06082af1066 0x32635d88610d8e 0x8c479842b0135 0x16d42b886c7052a)) (q (w 0x158c3af89eb032a 0x1d8c2c78b010eb2 0x212c35e884f0ea6 0x2a3c19085710d76) (w 0x161426184f08197 0x1d4c3b1829511e6 0xac42b886bd109e 0x164423380d58556))) (q (q (w 0x3962b886bb10c2 0x26c14985eb0975 0x2e4c1fc855507ca 0xaac072858f0196) (w 0x235442587630562 0x2a3c2b880c90d76 0x1af442781c28137 0x15c4363863f05ae)) (q (w 0x32e08284928193 0x1d6a072c00f0ead 0x1d5a076c0e509da 0x10dc10680ef801a) (w 0x3b438181051752 0x26c06a85c081db 0x1d441008a8f0d6e 0x1b1c31f839701de)))) (q (q (q (w 0x1d6c2b786bb10c2 0x26e07686ed01ca 0x324222843d0c15 0x3563a9876311e6) (w 0x27fc02e80eb0045 0x17740fa863f0bb6 0x15c406486830d8e 0x8c408286ed0142)) (q (w 0x14cc3a98763084a 0x1d6c0fd86eb0e06 0x8e077875101ca 0x1fec2ac8233048d) (w 0x182c2e1884b10c2 0x32436386bb087a 0x1c404f857111e6 0x1d8c0118b4306ee))) (q (q (w 0x1d6c0fd809b0ea6 0xf6c077875101ca 0x8c23380d48047 0x3943ad81fb0ea2) (w 0x1842011c75701de 0x8c3b381fb00fa 0xafa006c757001a 0xf9431983fb0182)) (q (w 0x1d5a011c90b0dde 0x232006c00d0832 0x10fc21c81a313fe 0x161c529850f0d06) (w 0x2184363863f051e 0x15c4362888f0d76 0x3bc0fd88fc80bb 0x7dc4db800d0eba)))))) (q (q (q (q (q (w 0xf1436c891c801b 0x1242f540718b86 0x1f61418bb28093 0xce2006c00d0eb1) (w 0x23620a897902fa 0x26e232846b06c1 0x236026836d0119 0x27e28d8af708f5)) (q (w 0x259a014c0291019 0x16d406340d592c2 0x119c1d240c7941e 0x39643088a10a46) (w 0x3b615c87271785 0x3be05480630c2d 0x176c2fe8141018d 0x18fc08840f18c7e))) (q (q (w 0x223c35e884f0d8e 0x277c50640f58d8a 0x182c1b080c9038e 0x1b1c31f82130faa) (w 0x1b1444786bb10c2 0x61c00640c98ae2 0x3ee0c1800c81f3 0x20cc07ec3a303b9)) (q (w 0x70408740ff8b2a 0x18fc2e182d70442 0x284c34186c7007e 0x29c14685710b9a) (w 0x44602688048217 0x195a022c04501bd 0x4e412e411f801e 0xc2c328856f0d8e)))) (q (q (q (w 0xbe431a87370ac6 0x19540608303001a 0x40c2a841378cbe 0x18dc37385930a32) (w 0xabc124884d0c56 0x1394331872b027e 0x1d2c0268599021a 0x30432a83db026e)) (q (w 0x34020845b0cbe 0x47c32a41038606 0x4de1858654823f 0x1f7402881030cc1) (w 0xc6428b8015021a 0x644020845b17fe 0x5609b811f0606 0x7c082823117e5))) (q (q (w 0x1b1c21b863f128e 0x1c04006856f11e6 0x1d2a081c2950e8e 0x47c32f81030abe) (w 0xf6c18180150e56 0x4dc18c841908b6 0x7c03a825c8207 0xbe431a810513fe)) (q (w 0x1cac09b811f0cbe 0x18fc1818701002a 0x8c455c8374803f 0x2184287801f0832) (w 0x10dc36386bb0c7e 0x2b9c47985710e02 0x197c081804f0fba 0x116c18c83db023e))))) (q (q (q (q (w 0xc0c00a872b052a 0x5632b8bff026e 0x195200fc9190009 0x13e181845b013a) (w 0x183c300873d0435 0x7e414a86830406 0x1af442786c70c7e 0x1d62b686bb11aa)) (q (w 0xd84059802b0b6d 0x223c3ea89d90b9a 0x2c841cb856d0d8a 0x87c02d834b1072) (w 0x1aa410c86610302 0xec17c8635010e 0x1b1c31581970232 0x198c2b686bb11aa))) (q (q (w 0x116c27480150cd2 0x32403a402b8606 0x1954015872b0e8a 0x6a400684fd0a12) (w 0x223c5a4801f13de 0x1aec362884111aa 0x198c24e856d0d7a 0xbe431a8041009e)) (q (w 0x543348303060e 0x2cf43a5401f8ca2 0x7e181801f0057 0x15541ce87fb06e5) (w 0x249425481ab0a12 0x21040918a7d0d0e 0x1aec430884b0d7a 0x4343ee825d0ae6)))) (q (q (q (w 0x194418386350082 0xc2c00f80150cd2 0x1f544f9404f8cae 0x704284845713f6) (w 0x184416b80758346 0x18fc430888f0d06 0x1b1c35d86c5052a 0x194417c86350ae2)) (q (w 0x1cac00a8669003e 0x1a42043c303009e 0x48c48c836b01e2 0x1d2c02686631392) (w 0x18d4027872b010e 0x1944181830705f2 0x2f5a027c655003e 0x35c0c0866100b6))) (q (q (w 0x116c10c865509d2 0x3418181190076 0x1842027c01f009e 0xa54547868300ea) (w 0x2184447804f0e56 0x18d42b686bb0d8a 0x19a4328830305f2 0xc0c015801f002a)) (q (w 0x13a4006401597de 0xae1ed8176803f 0x1a6a027c4191325 0xbec2ad407589e6) (w 0x2462908090810f 0x74204ec31f01c9 0x139c00640b382ba 0x35e107800c8193)))))))) (q (q (q (q (q (q (w 0x32072c2110019 0x86400640f1825e 0x466275800c8207 0x3208fc4d10019) (w 0x135c006412f89c6 0x4e626e800c826f 0x320a0c26b0019 0x994006414584be)) (q (w 0x56e104800c82b3 0x32034c0690019 0x54c006415d84b6 0x4c6098800c82a7) (w 0x32036c06d0019 0x544006416d82f2 0x4f609e800c82a3 0x320b8c17f0019))) (q (q (w 0x6040064173830a 0x5de1478216801b 0x114a0bcc4f30711 0x40c0b9417b8872) (w 0x5fe0a984c882fb 0x6062b981d10d79 0x60e0a98145049d 0x61659e89310fb9)) (q (w 0x1762b886bf00b9 0x1f72020c0410219 0xfc421b80411582 0x23ca020c01500ce) (w 0x157c3ee4187851e 0x19c1f88437030e 0x56020865b002a 0x5600a84190ca9)))) (q (q (q (w 0x19a2020c0550159 0x5632b8015030a 0x92411281c901fd 0x541234067848a) (w 0x1cf407a40158cae 0x12341cd86bd109e 0x173207ac6c5111e 0xe8401140ff804e)) (q (w 0x2be44518675157e 0x115c321883f085e 0x27ac03340239316 0x8d2033c2af1066) (w 0x61605480df004e 0x360a981370019 0xcc0b688db0029 0x5b60a2817c8067))) (q (q (w 0x3ec12880f116b5 0x9c5c540f1828a 0x15c408585cd0d8e 0x1022085c0a7051a) (w 0x6720bec40d067a 0x4ea072c0e502b6 0x227c2268409015e 0x8520adc4151392)) (q (w 0x11d43884187882a 0x15c12941918fe2 0x5fc5ad8145066e 0x4ee060813a80af) (w 0x3041fe84b31289 0x1f4c38741958aaa 0x4c60988170832f 0x520ccc4ff0165))))) (q (q (q (q (w 0x76c1d58189006a 0xd61968b1b099e 0x6262b781990d79 0x67640b80a702ad) (w 0x10e021804701bd 0x1f3c21983ef03d5 0x2cb40be86690816 0x287c39d83130616)) (q (w 0x5f61478180808f 0xd62072c0e50a99 0x1220c0c139065a 0x12e442b815f056e) (w 0x1a5435586df096e 0x27c35940498a36 0x6d204fc8d510c2 0x3c409a415f8536))) (q (q (w 0x54c0b980fb01ae 0x218403340d78272 0x1af435d862b109e 0x146c03840678d8e) (w 0x54c09b817281e3 0x4d61438bb281f7 0x5ce0a9811f0991 0x68e15885250b25)) (q (w 0x5be031812102dd 0xe7a049c13f0125 0x164c43885910eca 0x129a0d2c49d130e) (w 0x142c4ba850b024e 0x115c5c941278532 0x6400980148353 0x11c44cc8013803a)))) (q (q (q (w 0x6620781070ee2 0x7623884770025 0x126424a84470055 0xecc23f402b8832) (w 0x12641948929003a 0x34c12a41ad875a 0x1172069c15d02a2 0x2e042e641518776)) (q (w 0xa641a241b39426 0x6de36888b1026a 0x19620b2c1651161 0x28c1a085b71222) (w 0x283c0708a1300be 0x5ec0a886c70bb6 0x2c42ba86c5111e 0x176c507815102f6))) (q (q (w 0x1b1444780a50d8e 0x6ac2c1405f8aea 0xa1c2c340b191e6 0x24cc22180f481c3) (w 0x3d6362888f052a 0x6c00880170029 0xbfc08587868023 0x6e0e680ac802f)) (q (w 0x15fa0a8c8fb0f39 0x3920bdc78f0266 0x2d5c1e9851111ba 0x94c00982cd0596) (w 0x3442058aa31276 0x105c064804d0266 0x2a2c48c40e58022 0x44c04641ab8246)))))) (q (q (q (q (w 0x258c0c8408d8b32 0x12444308113889a 0x4c47f83d70c2a 0x61c2cc808d0fea) (w 0x4e20a83f30aba 0x1e3c0c888d30e21 0x4c3fe88fb03aa 0x4e20a828f07e6)) (q (w 0x15fc09983810f1d 0x23620a80c90b32 0x3442ae808f0fe9 0x7543c787110266) (w 0x4c04687fd0702 0xa3c13f87f3014e 0x4e22184370abe 0x2363ff800f0fdd))) (q (q (w 0x4c047c4431032 0x61e0a0857e8027 0x1b3a0c8c4430fe5 0x686283891d0342) (w 0x15fa0c8c55f0321 0x1f0a0dcc4170232 0x110c40c41c1828a 0x2b4c09841918322)) (q (w 0x236c2628333002a 0x47c0a9817f066a 0xa6c35c88228263 0x71623588ba8387) (w 0xbaa0e3c9870b21 0x13460784910752 0x57c3fa41cb882a 0x1e3a0afc27f0ffa)))) (q (q (w 0x73613f87fd040e 0x15fc20283430395 0x41c38881cd04c2 0x167420a84950922) (w 0x64404784370abe 0x11342ae815e8323 0x57e047855f0322 0x57c0c8c55f0f4d)) (w 0x23c012808f0026 0x4e009808f0322 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026874047126208553),(5,212945636025492529259076435972),(6,72846303851798961427906600),(7,123709488275657),(8,163),(9,118205553811509),(10,9798992004),(11,7084369445964216713269),(12,77380144799407923139190943),(13,274854727617041208801543684126),(14,633893310419688775145080750239),(15,132506789158952),(16,117661972242487),(17,520014602125248721002092638702306058584119),(20,74961702814816608776273960),(21,9445746397715535306912),(22,16107044928),(24,8892344071655152689311),(25,64986515060305552884154408),(26,72544072604082880648913042),(27,53173683905935753919458020592443686953),(28,18445188631978360631364605153699708958),(29,108312969494662),(30,5838905375),(32,517280375147758077080263517948184031903764),(33,153936392781831),(34,108209191496115227516272647),(35,554662427527168882060119433312),(36,69122147960527926850088461862730792991),(37,13909308940825689251881),(38,2040039),(39,9445746392767196111008),(40,1013416031312355440),(41,1878054926522163219),(42,1711537186748604436),(43,38552297644281607723498172451260743720),(44,123158725074997),(46,4464589500728956428341),(47,299615645572612768877494214687),(51,113945391028774002347139094),(52,110510113611816),(53,32040039443471537736613919),(54,110510113595432),(55,34156065577783193741475905),(56,6267544375226615797937212406333493),(57,8523409194579947683904),(58,33853944789819433645621292),(61,62871669612198455084646532),(62,1387144423317872660),(63,1013428127148802112),(64,77379074744119406673248272),(66,8121057333),(67,3911115110478942609412),(68,8302030245798761463872),(69,229255422681141),(70,136354543100024),(72,4169464120146420842554),(73,508963387104223273),(74,1657386791655301168),(75,72846082535910471099473972),(76,7140101461063453352937273613000745),(77,15053020597939398524959),(78,227056064061519),(79,124829560836986354019352626),(80,6308945939),(82,193521630584909),(85,3800484176835083935785),(86,262462633466165444101101944862),(88,208915330203693),(89,126038486647591035025661993),(91,227056533905495),(94,51509734935509093791522634584239185941),(97,5838921759),(99,6491064351629503831385582300446726),(100,136905372803112),(101,68010268698602297355395217),(102,940927521314260766042702020614),(103,1540282755446259743),(105,968374534258720808),(106,508963389520461894),(107,38386083265389311663699432132508557352),(108,508942495712190484),(109,1540284404982276118),(112,208913383776309),(114,75264524570038627214811176),(115,66528037609525),(116,35738087776278),(118,14905514205390574116917),(119,270245117452124165),(120,6267544374017579297858140974317621),(122,207264451936321),(124,8560118009300698333224),(125,72846303856306410151280680),(126,33854018585813373099032620),(127,66522936672261),(128,544993835538374687),(129,132504104607784),(132,63140621979495804942315924278577897518),(133,544993833457819701),(134,16711688304),(135,51177427936563469212387987540404125700),(136,136903559790678),(137,14094325904840030076993),(138,224307217989731),(139,3579091739247999762454),(140,136904835670056),(142,1387137825644060713),(143,128108608659496),(146,972894630654484501),(147,55531914305581),(149,7248207925),(150,10773348923201055662084),(151,128108474212392),(152,72544072604082328812576808),(153,136901614297128),(154,169328750534676),(155,132506789404712),(156,128108608430120),(157,47833118335029),(158,136901613223976),(160,136902151184424),(161,128462463042699176935047215),(162,106115288719400),(163,10846928735012546469894),(164,36573769570976976991485972),(165,6004321182253595136336352428212229),(166,6509994020),(167,1697919189040013378),(168,72542264296159477179523092),(169,127005875298344),(170,23958298660),(171,4464621028124498665492),(172,106115287646248),(173,14094433992330799751223),(174,101717106917416),(176,66524144902175),(177,4169419074801815068692),(178,36572035423903963441954825),(180,2150173131189928875084353894891550),(181,765124324423195948504941338677),(182,72846340790326953545629736),(183,2213848006016427524101),(184,8560118009300832780328),(185,1040457421293019176),(186,229254953189421),(187,5699619573047866805023912954863636),(188,7748150369749968561456634812383276),(189,77380439978838849571176488),(190,65289853117156460314665001),(191,1044962120432017448),(192,4685771473528129174796431166341160),(193,8523265061247782141992),(194,11364455386441161293829),(195,9445854489604351598632),(196,65289853117163059800350761),(197,18611342099260499994968268333807779889),(198,279806489213199925879352508482),(200,16711680064),(201,262472608211112520201905078313),(202,103374595022301687643037749),(203,900806795013578805),(204,126038486647593783804731433),(205,10920756244804012417032),(206,72543813863213859053412393),(207,34156213151735781605679149),(208,11363703316639673327636),(209,210013633650735),(210,63477898163842262124171923865874153516),(212,1540287703919812615),(213,31133566403657354145243156),(214,348489191426497603892315807609103702302880),(215,169331569106985),(216,16711991398),(217,15089981635682510209041),(218,508963389520461884),(219,51177732271754816462289417625934135300),(220,9445854480257496055848),(221,51681409089589),(222,4464621033075992510530),(224,968380035038961704),(225,9150611947253259477033),(226,2150170653798176430888464083681311),(227,945817323322278858333910155308),(232,126038486647587183983501353),(233,1040437629144195247),(235,954849988931231797),(238,33854018585804027250196524),(239,16711975012),(240,101167351193623),(242,262464748901864311817639362599),(252,13209309965288424874031),(258,68915486841840082688155701),(261,136902151184436),(269,53332622925884),(270,2251609936497299083896645445173292),(272,1441321209911746605),(275,50581897404469),(276,14646976032994075500562),(277,16711843942),(278,107598382906348208862437427),(285,1720577375378997295),(287,1013428127954034847),(291,1744948),(294,50581561573388),(300,136901614297140),(305,1876020),(308,968380035038961716),(312,1085498367583903945),(315,262462330902642123870004674578),(318,25501999173),(324,508957339790311465),(325,7748142940900807074601850343243806),(331,16644874360),(335,16643981412),(336,1711504205896622140),(337,508963389520125997),(340,175926223003679),(342,1396151622304055327),(382,262474421489161483201370275844),(383,1491011),(384,12818784321),(401,1468220762757849094),(402,1468229558850871302),(410,1044962121572868231),(416,1787965337157812228),(423,8120967255),(432,15053020595190753755202),(439,1842020080779714564),(448,4362526773),(453,25502122037),(454,136904230862944),(457,16644776003),(482,765080193649506005272215650348),(487,103367253218159251729866791),(497,11806425149670294986793),(501,972895723387936791),(528,1603343596663906372),(535,210013231177775),(554,16711942240),(561,188022595969055),(574,508963389520183332),(580,3691421727),(609,66527768879149),(611,124830151204892793897754711),(613,20669964324),(614,508963387104223285),(646,13429734148748914294828),(647,1720550983878541359),(659,14094960851357212065870),(663,72846340893926240267346056),(701,3579091736498750930966),(710,299615343341180383219142869052),(725,170427993604127),(729,4464562473633566859304),(730,1823994134176776196),(732,3514711),(734,131956697792621),(737,3547445),(740,3350797),(741,1769972931565568044),(742,8120336392),(743,3350807),(747,8892402627796626964589),(748,3514649),(749,3547417),(751,3350811),(752,3547421),(755,3219749),(756,3252517),(758,3350821),(760,3252519),(764,3579091739246523285552),(765,3468379732013882720276),(766,3547433),(767,262472305868950137102397882384),(769,1783483730447679532),(771,1819512527466643500),(772,1842030525603495980),(777,229254751731762),(781,115461308166817683556663358),(784,15237433991081509568534),(787,423386197755600918),(788,20871290902),(789,3547447),(792,25636356143),(799,3547457),(800,9150598491986426708088),(807,3318087),(812,14610298737421724516418),(821,8523260544995784310824),(824,6510329909),(826,1711561378957606989),(828,15385071001762416369684),(829,53332421566486),(837,1040441476292984872),(838,3449189),(843,495452588020785190),(849,53330676457503),(855,3481969),(856,51177427936563469212387987541813526534),(857,227055728476210),(860,508962287257034793),(864,1121528813467541688),(868,508963389520265281),(872,544968543952085012),(880,1121514517668749471),(910,207265526038605),(915,66524144902189),(920,60477502095415),(922,175926223011871),(929,123314603042287727034376258),(931,47833118375967),(938,18790817797),(946,1612345298024652847),(964,53332488675388),(973,1261055727171174407),(997,13134590743870720876585),(1000,2454434031626752461518774110044164),(1001,66526292385823),(1002,23623114843),(1004,53332622934078),(1013,25636233287),(1021,1720563079983022159),(1028,77379554481078465979474065),(1034,208913987764269),(1038,107602810147447198309589033),(1043,1333104525116211207),(1047,202326246514768),(1051,1400655222267109407),(1056,3416421),(1057,34156213174253781957345348),(1061,3383639),(1062,3383607),(1063,3416445),(1064,53332622934076),(1065,7248552030),(1066,55531847532621),(1067,210014305050686),(1070,1540282755446104086),(1072,3383679),(1074,414378998836461599),(1076,508963389520183344),(1078,20669964338),(1082,68915856087475428927258678),(1085,9150310206077084893214),(1086,3121473),(1088,1116979577060335669),(1089,60479649857628),(1090,508962287592579113),(1095,3514721),(1102,945900142709974453117105135638),(1105,1540284404713701431),(1106,66524816064560),(1108,4169459613248996737062),(1109,2629943),(1117,262470492037476332793191841836),(1120,1612345296145604655),(1121,3416373),(1124,66527835906079),(1125,508963389520445520),(1129,999917878961954975),(1130,3383655),(1135,72846562326919316090921136),(1139,1279075624513863692),(1142,21475369022),(1143,208914793406556),(1144,6510010421),(1145,8120926268),(1146,414364154623983636),(1147,2040008),(1148,8120705079),(1151,11363649248705133223956),(1153,50581897461820),(1155,188022998622275),(1163,1396146124611772457),(1166,208914793013293),(1167,10920927384338698674214),(1171,3579091739246523301948),(1174,59377990484028),(1176,8120967221),(1178,55529699647529),(1180,11437445230550092947487),(1182,169328750534692),(1184,50581897445431),(1186,1396146124611698710),(1189,208920095055925),(1190,16711843940),(1196,51177428023221085793878941840464576518),(1197,72846082657523606574604447),(1199,21475369008),(1208,210014305050718),(1209,55531914534989),(1213,972895730301067411),(1219,33551491928950896100589612),(1220,508963389520183334),(1223,1612350795918622790),(1229,136904835760240),(1230,208914793406524),(1231,10331005444225240211476),(1234,66526292500535),(1235,210013633912911),(1236,8120942654),(1239,131956832108655),(1245,210012559884319),(1251,66524815949855),(1252,2039860),(1256,195728371490883),(1257,25502244924),(1260,8120352776),(1262,1261055728110698504),(1263,25635987503),(1266,999917329072070806),(1267,153937466695687),(1268,25502244956),(1269,208913987805229),(1271,1603340847884836932),(1272,25636462686),(1277,210030344020047),(1279,21475369019),(1283,235851754471455),(1284,2150098845719447346883892655210500),(1289,8120352788),(1294,6510329921),(1297,51681409089596),(1315,421967749342159459622661963987299036446724),(1321,208914457567285),(1327,77379554463060768935116959),(1331,8120967262),(1338,1603340847884836900),(1339,8121073726),(1343,125352446664771),(1351,8120705086),(1352,8120721458),(1354,196828688343107),(1357,1603336997177827369),(1358,8707908163812835532964),(1362,170427993727007),(1366,15053034108739421585474),(1369,196820165517379),(1370,66526762164255),(1371,66528037625918),(1373,1396163717603188789),(1376,8120926261),(1377,72846340934460285912645768),(1388,262470492037476332793527459884),(1389,886453927976544622506294968326),(1392,25502162997),(1401,56628540252207),(1403,210021687107687),(1404,210014103674967),(1405,23623114832),(1408,188022797295635),(1410,8120557607),(1415,210014103592991),(1417,262472003526792244406432153644),(1420,117662039179350),(1427,20669980725),(1428,999917878961954963),(1435,1396163717401862197),(1436,188022327492639),(1448,153937466794015),(1450,7121262956101197283358),(1456,210014304714799),(1458,1585329197751697425),(1459,1085494517682479270),(1460,6247705145132758223098010373619716),(1462,1080991469421314214),(1465,9150598493085333971064),(1481,1540287703718486023),(1482,51681409073207),(1488,175926222905385),(1496,1860047126156468231),(1511,1071983720276762695),(1512,1720437186975457367),(1513,1842008535035191302),(1517,262471399174571908733356851244),(1518,107),(1521,6510272565),(1528,8121057372),(1540,1441214007528095761),(1541,170427993702431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687855 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x23c43cf81c11101 0xa6430140259032 0xe043db408f850e 0x2794226867082bf) (w 0x1edc351872101a2 0x1fbc3ff815f0f3e 0x532012c0251032 0x158c411814d8246)) (q (w 0x963ff80251032 0x920afc00f0ffd 0x4404b4025811a 0x15e0088056811b) (w 0x35a04bc0110301 0xec56140118022 0x7c00a806d01f2 0x161c43e83e28077))) (q (q (w 0x9206bc28f0566 0x23dc01240f98abe 0x1fe40c687f48303 0x23bc04f86cc831b) (w 0x23c4408838d093a 0x27e20b804d043e 0x23bc38c8a070dad 0x1343cb881b0dc2)) (q (w 0x6363de818c8383 0x702024c84f0091 0x157c1f9855d031a 0x4cc0dc418d813e) (w 0x1c520e0c5a70f0e 0x23bc27f81270092 0x1e4c40786e1093a 0x7040c6855d1022)))) (q (q (q (w 0x126026809f17ba 0x1fc0a0859d0371 0x6041c080498092 0x1e3a04fc013004a) (w 0x157c2d381b90266 0x60402482cf013e 0x253204fc013004a 0x2f7402687f700de)) (q (w 0xfcc024809f001e 0x1260c080250026 0x1be053828d02a1 0x27e024802d047a) (w 0x1e7409985a70371 0x604024810d013e 0x3c3fe409f804a 0x604024809f0283))) (q (q (w 0x27e02681b08093 0x157c05381630fe9 0x94009802d0aba 0x2ac41041518092) (w 0x221440d40ab9052 0xabc055804d0126 0x234a049c04d0aba 0x77a055c86115ee)) (q (w 0x20820b1c55d110a 0x1240b1855d029a 0x1e520a6c151004a 0x2ac3664163910a) (w 0x35c40d85870e2e 0x15740b18885051e 0x24c20b804d0026 0x54401281810092))))) (q (q (q (q (w 0x1240a088168093 0x5ea024c14d0302 0x1fcc20a859902b6 0x161c36688610192) (w 0x1e9a049c55f051e 0x124299810d01f2 0x3940eb40ab804a 0x24c2af82270f1e)) (q (w 0x59c2ab80448127 0x29c47a82330d62 0x170c46a82db03de 0x1b34158863f0bb6) (w 0x1ef42c389030db2 0x1343fb8093051e 0x4c055855f17ba 0x4e01280490302))) (q (q (w 0x13140c7852b00ad 0x9608f815316da 0x23545d881470971 0x19642f881090d9a) (w 0x4d40d088ba808b 0x12608486d90b86 0x1244c481bf10d1 0x13fc28d80a70536)) (q (w 0xdfc1bd88428093 0x20c43ed804880af 0x146c27f849d00ae 0xc7c23380d48093) (w 0x210411686128127 0x10a45e881b50dbe 0x1274049804908c2 0x203414b882309fe)))) (q (q (q (w 0x267c00840498026 0x1b640a281530bb6 0xa6c095899d0f3e 0x4641184ff014e) (w 0x1edc024882b052e 0x2db2024c8350fde 0x24e0a9813903a6 0x70a055c8270649)) (q (w 0x12641a8049052e 0x2f44022838300ad 0x1f6c415851b093a 0x13fc009880d1062) (w 0x1164ce86cd10c2 0x54c26388091031 0x1bfc3cf80450272 0x21846048abb0a1e))) (q (q (w 0x1b64366863f0c56 0x158c4118885133a 0xa3c3a38721086e 0x1fbc3ff8013101a) (w 0x20d402482cf0b46 0x1b7c42782a0808b 0x11428f84670b22 0x203441a8049051e)) (q (w 0x2dcc06540458026 0x1ae42b180108093 0x1ffc14d85631046 0x1edc3f7882b106a) (w 0x165431880ac8023 0x1184425886108c6 0x25cc017808680af 0x1274465842114ea)))))) (q (q (q (q (q (w 0x20c42b1882309fe 0x1a344b884670ffe 0x203436686d310c2 0x441c5802f8026) (w 0xa7a065c835008a 0x2f4436f884f11de 0x4c40680110196 0xaa008c835008a)) (q (w 0x2064082804f16e6 0x221409c8153098e 0x4c40685631046 0x20ac5e8802e8197) (w 0x1e7c3ff87ef0196 0x21846048abb0dfe 0x1b34390863f0c56 0x161c2d188650db2))) (q (q (w 0x11400882cf051e 0x4641a8013101a 0x189a017c17701b9 0x14c5234045851a) (w 0x4c5f1880c8197 0x158c20c81ac81ab 0x190206bc59f07b6 0x167c4ad841914be)) (q (w 0x35440c887b0ffe 0x1edc00880f70fde 0x39401e872081cb 0x2f6a072c013101a) (w 0x119c2c3850f0442 0x2184427828f08c2 0x4d42ec863d0ba2 0x3e62e988c3014e)))) (q (q (q (w 0x119c32c84450499 0x2822084c28f08c2 0x1dc084411f8556 0x1841b7834106c2) (w 0x3e4071846708c2 0x18605a80bf014e 0x12403d80830c81 0xc4c03086ff020a)) (q (w 0x1ffc20c8ac30a5e 0xf6c234872101ba 0x206407c80e300b6 0x20c400887ef08ae) (w 0x203407280a70fb6 0xdfc04340498026 0x18c09181ab11ea 0x135400f88231056))) (q (q (w 0x3e4071804909be 0x20c43ed846108ce 0x1fbc0088013101a 0x12605380e5051a) (w 0x14640f1801f0bad 0x16444af80c714a6 0x21842ec86390db2 0x185430e88c30b86)) (q (w 0x1ffc2b1882312b2 0x20c43ed8a230562 0x1fbc06a881907b6 0x17ec05a80bf0022) (w 0x3941468049014e 0x2d92008c013101a 0x69c11b4049911e 0x3ac001822300f2))))) (q (q (q (q (w 0x2943a185df0b92 0x110c14d8afb16ca 0x215c13c842d08be 0x223c47380f312e2) (w 0x1b5c2e185e110c2 0x202c57086d90d9a 0x13440288070f82 0x4400984430536)) (q (w 0x4840774061814e 0x17e405f811e80ef 0x2f8c0304079924e 0x1ee08c818680c3) (w 0x186008806108a9 0x1e5a041c8f70021 0x167403d40878702 0x5543e5407b883e))) (q (q (w 0x1ec3d340a58246 0x4203dc0110abe 0x2944a640b58abe 0xb403d80b50456) (w 0x1ee03080110106 0x4c05380d90f21 0x3c4190810e814b 0x7e4266879910ea)) (q (w 0x22c09486390d2a 0x81427f847d0546 0xa6c05380870ac6 0x13405282ff059e) (w 0x1e3a043c07b0022 0x21c02687f7099a 0x1ec037807b0022 0x21a409a81e480df)))) (q (q (q (w 0x67c03888a90d92 0x26bc3fc87bd0fea 0x1fc43fb80a70536 0x157c11e804d0026) (w 0x157c3fe80110aba 0x1be03d801100de 0x2c62038c0130fe1 0x206a043c8850026)) (q (w 0x22e442804d0ac6 0x155c11182fd131d 0x230c427886d1296 0x18e421e844511aa) (w 0x257c0b782890c6e 0x7f4167829b014e 0x44043808b014b 0x8aa043c06f00f6))) (q (q (w 0x1ec0438071014a 0x261a038c01100de 0x10f4222863913fe 0x24d447a81d1078a) (w 0x1574410812311fe 0x134414829b083e 0x1ff4053882d0fae 0x1ec03780711016)) (q (w 0x18400880130106 0x61406d82fc80c3 0x2c0410f80c11146 0x1a400a406f88ae) (w 0x2d43f8401580da 0x4343d440138026 0x2dc1e7862080d3 0x642036c4571096))))))) (q (q (q (q (q (q (w 0x440308533021a 0x1c43148aba80e3 0x1e3a03dc0130182 0x1fca03dc07b016a) (w 0x157c3ef841f17c6 0x4c03d81330afe 0x1ee00880610192 0x166409d8be30f25)) (q (w 0x44009806100f6 0x269c0c5408380e2 0x16e431f86e505b6 0xbf42bd83ff0ce6) (w 0x86c01780a90146 0xaac1478789087e 0x1ef40f084570376 0x115c0dd80b50ff2))) (q (q (w 0x27c00981330a66 0x4403880610106 0x4403d859908aa 0x143c358402f80c2) (w 0x64c03b807880f7 0x115c14680450142 0xbc03887f90f7a 0x132a009c0b50026)) (q (w 0x15743fa812302d6 0x1f7c4cd87f30b32 0x4401780610a66 0x460388013016a) (w 0x51409840139262 0x204c0854025804a 0x2d82017c0110f8a 0x382022c1e70336)))) (q (q (q (w 0x1b1c2e18135024a 0x42030c6bd109e 0x2540b440718216 0x244056859113be) (w 0x4d4282843d0516 0x4405380851582 0x17c40a5834080ef 0x514163825080f3)) (q (w 0x15446080ac8107 0x21e0088135156e 0x1eb2045c5630f29 0xa6c4ce85630b66) (w 0x5c00840958022 0x26a407e8a76802f 0xcd4019409f815a 0x40c0a2816d02e2))) (q (q (w 0x2072019c153026e 0x2052050c4f309ee 0x3f42ca40a38532 0x15409a80ad14ee) (w 0x1af442786c70b86 0x442b886bb10c2 0x20440a98250814b 0x2b61638145085e)) (q (w 0x2d627a8af91025 0x204205bc9070f89 0x29da05fc8250202 0x71a063c525057a) (w 0x161c284843d0136 0x49a04dc29b0b0a 0x2c1448f40d5893a 0x218436385fd13be))))) (q (q (q (q (w 0x366008856f0d76 0x29c11c80ff0259 0x3140c240db8022 0x104c0398404818b) (w 0xc0624073865a 0x1e94019878c8007 0x3160a087ec8067 0x25ec00a80970f79)) (q (w 0xe4c3dc87c1065a 0x442b582ff0f9a 0x1fd40b9878e802b 0xd64bd8034812f) (w 0x277206ecbdd00e1 0x3044a285db02ca 0x442b886c70c56 0x1f0400787bc81c3))) (q (q (w 0xac027801c81c7 0x4d4020401d8832 0x13e0978a9c8083 0xd84047843911e5) (w 0x1040548bd30682 0x2c042ca867500de 0x10bc22b805d0202 0x6a448389a7016a)) (q (w 0x1b1c2e185db0902 0x218442586bd109e 0x15c4362888f0d76 0x170c02a405d8022) (w 0x15635e884f0d8e 0x1da037c85d0309 0x9c0054077964e 0x2c9c43684cb0446)))) (q (q (q (w 0x5450985cd007e 0x442b886c70b86 0x1a7c2f680da8017 0xcc3f340158a1a) (w 0xa43d440338fc2 0x51404940299002 0xc4388403f8f22 0x29c005408f8f4e)) (q (w 0x12f43f583228017 0x40c2864f0482 0x87c0a181b701da 0x170c2ed862b0d86) (w 0x1aec43088d50d8e 0x4b2000c0110ade 0x8d42f385cf0006 0xc8c2ab864d0ca6))) (q (q (w 0x1043f580430eca 0x176c02a8001010e 0x1af442786c70b86 0x6f427f8ab710c2) (w 0x1aec46a8ab30a36 0x1c2a000c0110ade 0xbfc3e287bd047e 0x11140d280148007)) (q (w 0xa6c4798585087a 0x235435e884f00aa 0x170c09a86bb10c2 0xc00885710d8e) (w 0x4008856b0052 0x1c3c2cf80188003 0x2001c7a50fbe 0x6009800b014e)))))) (q (q (q (q (q (w 0x65c34580830f19 0x2e00887e70f4a 0x22c02781831035 0x1fdc0c1878e802b) (w 0x9c06f80af002a 0x196415285e9025a 0x5627e811b02f2 0x443de856314fd)) (q (w 0x5404a87a68033 0x156422287fb0032 0x132c4798585133a 0x213c2ed829b10da) (w 0x15c430884b0d7a 0x170c09a81490d76 0x442b880550d8e 0x2e00881490016))) (q (q (w 0x1eac38a80ad0f25 0x442b886bb10c2 0x1e94028878c802b 0x1e3c5aa802a8033) (w 0x2ab2013c0510b3e 0x1bc447985850366 0x22424981050536 0x19ac3d38b670832)) (q (w 0x9c3d787a10e12 0x119c00a801907b6 0x213c0528631089a 0x15c435d88610d7a) (w 0x2c01680110292 0x1445aa80d68017 0x4c053800a802b 0x614065400b8002)))) (q (q (q (w 0x6545798727056a 0x87c4d28b370182 0x170c2ed862b0d7a 0x15c435d884b0d8e) (w 0x6145b440278022 0x21c3b283f70aae 0x3342f48bd30c12 0x2ec427f865906c2)) (q (w 0x247454a81bd0e3a 0x215c5e8851b12e2 0x1b1c2e185db0a66 0x218446a86bd109e) (w 0x442b886bb013a 0x11145604029804e 0x1fcc2b1880f034a 0x218446a87c50022))) (q (q (w 0x1b1c2e1813500ae 0x9c2b880550d76 0x6943d6402b8022 0xb42b180150f42) (w 0x1443c740438032 0x14244f7404f8f4e 0x10c3d6808384fa 0x7c0278563002a)) (q (w 0x4d402b802b0032 0x1b1c2e183f300aa 0x235435e884f1082 0x442b886bb10c2) (w 0x29c014802d004e 0x600980010016 0x113424983b9105d 0x167c4f489f1086e))))) (q (q (q (q (w 0x7442788610d5e 0x1af435d86c30832 0x1c6c08385710ff2 0x43f487b11026) (w 0x5fa000c0130022 0x20043c98139065a 0x212005c8110fc6 0x1e943c680250b7a)) (q (w 0x5629980110fce 0x2012012c0e70021 0xcb404b4027807e 0x1ea2014c00f0fee) (w 0x14cc0128029004e 0x4c244800b002a 0x40c46f40158002 0x1ebc03987a8804f))) (q (q (w 0x1e44007878e8053 0x2c01480510057 0x5401684890066 0x2e00080130022) (w 0x247454a806b12e1 0x1c7442788d510c2 0x2adc2b786bd0d76 0x5600885330a36)) (q (w 0x18406a86090135 0x158c2088047101e 0x20043e287e30fe6 0x218435e884f018e) (w 0x18ac55287930d76 0xa600885710d8e 0xce00881610031 0xac028807f0f51)))) (q (q (q (w 0xa40198489007f 0x4c008800b002a 0x401e8bdd0002 0xa3c4ce85b28003) (w 0x442b886bd109e 0x173402d800c8017 0x78c3e687d70236 0x257c03884cb002e)) (q (w 0x18ac31f8abb014e 0x213c4a586c70b86 0x4416785710d7a 0x43a006c0010016) (w 0x170c1af84611726 0x15c435d884b0d8e 0x1c56d40178022 0x17bc00b88bb05fa))) (q (q (w 0x1d42ab82230252 0x15411982390b96 0x252c46a85c300fa 0x2aec43081a3059e) (w 0x1aec04e86c70c56 0x1af442785850706 0x4414788f30ae2 0x4006800b014e)) (q (w 0x2e07187b8800f 0x4003800d81ba 0x60008013005e 0x3c008817d1631) (w 0x1abc03b40078832 0x1b0c02a85c310c2 0xb42b986c70d76 0x41c00e859f002f)))))))) (q (q (q (q (q (q (q (w 0x120400880a70e26 0x1c3d488070016 0x2c62014c00f0002 0x44244803f0312) (w 0x4003800f0832 0x158c3f240078052 0x103c008817d0053 0x1b443c6402d8fc2)) (q (w 0xbe008870f047e 0xbc01981890051 0x103c00880a70536 0x4003802d0fc2) (w 0x1c440188016800f 0x1e9c00587f90fe2 0x29c00684810022 0x1fdc19680348017))) (q (q (w 0x14cc01280150fea 0x104c244803f0056 0x443fc87f10016 0x1c3ef8007001a) (w 0x24c40d7880e800f 0x15c436385c30ac6 0x400987f30022 0x14240d24007800e)) (q (w 0x2cc49e809f00ae 0x48c0be80d90146 0x1af442786c70b86 0x15c435d886111aa) (w 0xa3c03d400b8022 0x1e5402887ac801b 0x4400580710ac6 0x18c03c400b8832)))) (q (q (q (w 0x215c08a80530b6a 0x10430386090c06 0x1e6c00681350bfa 0x1af4427891d0bb6) (w 0x18fc2e186bb10c2 0x4e00885710d8e 0x119c032871d0bfd 0x18c402285210476)) (q (w 0x4d400680570026 0x17f42ed863f0f36 0x1aec43086c70b86 0x213c48e86c30d5e) (w 0x4e00885710d7a 0x1af40058199014e 0x106424080110ae2 0x2a6c2b187c88017))) (q (q (w 0x1c9c15a80bc802f 0x2c59b80e1122e 0x210400b86c70c56 0x2e00885710d7a) (w 0x210400585630141 0x2e00885710d7a 0x244055822f0b09 0x1a9c190879b0a4e)) (q (w 0x18243f5864f0b6a 0x27c4067811d0c0e 0x21741f382b7057a 0x11a42318b0f00de) (w 0x2c05d8b391376 0x170c2fe85db002e 0x1af442788410d8e 0x15c435d88611096))))) (q (q (q (q (w 0x154006400b8022 0x170c2ed863f0f36 0x15c435d88610d8e 0x1c4027400d8022) (w 0x4401087f90f7a 0x55c009401787e6 0x120405380138022 0xfcc01087f90f7a)) (q (w 0x1f4c008800b002e 0x3400c400b8022 0x1ee43f4801101c2 0x400380a70016) (w 0x4e0708012802f 0x2c3dc87e90902 0x40038017014e 0x5c07b8196802f))) (q (q (w 0x4400380010016 0x14240d2809e8017 0x235435e80d90cf2 0x4d402a86bb10c2) (w 0x442b886c70b86 0x203c2b187f2802f 0x10bc02e80a4804b 0x3402b8017004a)) (q (w 0x170c0708055026a 0x1aec43080b50d8e 0x2d4405380110ae2 0x442b886c70bb6) (w 0x2d40538012801b 0x212c05b800d10c2 0x26400885710d76 0x1b1444786c70bb6)))) (q (q (q (w 0x218405b800d016a 0x442b886bb1096 0x2fc5e7880e8027 0x540ce83ff0a32) (w 0x2ec234805f161e 0x2d400685330026 0x1aec42580b710c2 0x2c02c80110ae2)) (q (w 0x60008011000e 0x44e4400784c6 0xbfc03680228017 0x212c35e884f047a) (w 0x1b1444786bb10c2 0x202a006c0c10ae2 0x20dc1564011818a 0x120405a800c8027))) (q (q (w 0x362b886bb10c2 0x5622284c300e9 0x12200bc001048d 0x15c404086c50886) (w 0x5643fe84810b42 0x410540238002 0xa60008228804b 0x12016c00104ed)) (q (w 0x413440058002 0xc60008258805f 0x4f2019c0010119 0x40ae40358002) (w 0x600080d2807b 0x3f2012c0250065 0x26a453b82850526 0x22ac49c40338b1a)))))) (q (q (q (q (q (w 0x12a020c2af0e6a 0x21842ca824907d6 0x1aec363862b027e 0x11600587fe8087) (w 0x20d2023c1111019 0xa454840498016 0x3d42b8404b8012 0x1ffa029c0170f7a)) (q (w 0x14e0298055802e 0x1fca02bc0170fe1 0x14e0298059802e 0x14e02980170f4d) (w 0x186a02ec45f14cd 0x13f43ef8ad9003e 0x27ec3ea83b906fa 0x110c57d8bf10162))) (q (q (w 0x1b144278861111e 0x15c408186bd0d76 0x1c44017878f0046 0x5c3fc87bd00ba) (w 0x1c002805900a6 0x2c02a805700b2 0x8e27f8852800b 0x1a5c5ca85090071)) (q (w 0xa5449689410082 0x12017c13f055e 0x28743db4039869e 0x2c00284570072) (w 0x9cc14e821c8083 0x21543ec8883022e 0x115c221867b10a2 0x34418882300a7)))) (q (q (q (w 0x1411e82ff0182 0xa7400d400d800e 0x220c3ec80bb04e6 0x208c22180530f12) (w 0x3401c87db1062 0x1402082cf08ae 0x36020810d000e 0x115c01180070fe9)) (q (w 0x164002800d002e 0x1400787e4800b 0x1c40187f5000e 0x1c00b87f4801b) (w 0x23cc00a85848037 0x27fc35e884f052a 0x143c2b886c70c7e 0x2184363863f052a))) (q (q (w 0x1f9200ac5710d76 0x30c38b8107003a 0x1eb42cf800d0fea 0x1c4108005002a) (w 0x740288794803b 0x1c00280150f5a 0xd4064857e802b 0x213431b88ec803b)) (q (w 0x106c00e813f0492 0x13440d80050b32 0x1fd400380c1055e 0x208400680151046) (w 0x1b043f2400d800e 0x1400687950062 0x1c41080151046 0x3408687ac801b))))) (q (q (q (q (w 0x3600380151046 0xcc00ac0831175 0x26a44ef83a308ca 0x210415989c714ee) (w 0x18fc4ff86bb10c2 0x1af442789eb0d8e 0x9a011c00d0ade 0x1f7a00fc3db003e)) (q (w 0x12c3014027847e 0x271c154802313be 0x1aec43086c70c7e 0x15bc35e884f13d6) (w 0x78c01d4023801a 0xf40008b2912be 0x104c007802b0226 0xc041294001800a))) (q (q (w 0xf400b871101a2 0x18fc00080230f1a 0x15bc35d88610d8e 0xda000c8f917ba) (w 0x140078711052a 0xae2b786c70c7e 0x143c680270e1d 0x40158bdd0046)) (q (w 0x647c8bdd0046 0x7c13880430fed 0x1e9c15d88c90a32 0x14209800f011e) (w 0x772007c56f0002 0x155c1128175002a 0x13d423584650392 0x232455a85ab1816)))) (q (q (q (w 0x1b1c315823d05fe 0x15bc35e884f1082 0x140078003001a 0xfc00c40038002) (w 0x15c0018001000a 0x16c0f180fa8003 0x95405789d9114a 0xf40a98251054a)) (q (w 0x1400080108007 0x3e0af80048003 0x10f428581c90389 0x4c3988a23088a) (w 0x3a414a8941125a 0x400787ee8023 0x2e4008400f8016 0x1b043f040118576))) (q (q (w 0x4403440138062 0x201c3e0800d0e26 0x440680130f22 0x1fc2008c00f000a) (w 0x142cc801d0836 0x14240802e802b 0x6401287a88033 0x1f040068011002a)) (q (w 0x4c3c88047100e 0x3c0028001101a 0x3c0008048801f 0xabc44e80668003) (w 0x2184363862b0182 0x3400085710d76 0x2c0401486b2801f 0x694589860307ca))))))) (q (q (q (w 0x1fdc24e80830346 0x1ef43c7800313fe 0x3c4f580170ff2 0x213c42086c70c7e) (w 0x218446a884b0d7a 0x3400085710d76 0x5c010804e8007 0xfcc00280030023)) (q (w 0x2a42001c0550002 0x274c3e88009005a 0x213c14a8a8f0eaa 0x2e842ed89e70d7a) (w 0x3c2b786c70c7e 0x15bc35e884f13d6 0x44000800d0006 0x15400083f3000a))) (q (w 0x5c3fe40018016 0x53c00d40018002 0x15bc35e884113a2 0x60038bdd0002) (w 0x80170089 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h12 h14 h16 h28 h36 h42 h44 h52 h58 h59 h62 h63 h64 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687855 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4124,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1202,Z2205,Z3519⟩,⟨Z334,Z1500,Z2435,Z3762⟩,⟨Z775,(R u37 (R u1 Z1678 1) 37),Z2765,Z3962⟩,⟨Z1038,(R u37 Z1911 37),(R u62 Z3178 62),Z4045⟩⟩,⟨⟨⟨Z35,Z4144,Z35,Z35⟩,(R u57 Z1242 57),(R Z2271 u76 76),Z3572⟩,⟨(R u14 (R u12 Z460 12) 14),Z1537,Z2541,Z3820⟩,⟨Z897,Z1785,(R u63 Z2815 63),Z3978⟩,⟨(R u21 Z1078 21),(R u37 Z1970 37),(R (R Z3311 u126 126) u127 127),Z4065⟩⟩,⟨⟨(R u1 Z91 1),Z1358,(R u14 Z2344 14),Z3620⟩,⟨(R u12 Z522 12),Z1580,Z2639,Z3861⟩,⟨Z946,Z1849,Z2888,Z4007⟩,⟨(R u21 Z1131 21),Z2026,Z3337,Z4083⟩⟩,⟨⟨(R u12 Z152 12),Z1427,(R u63 Z2394 63),Z3677⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1638,Z2687,Z3883⟩,⟨Z989,(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2976 121) 122),Z4027⟩,⟨Z1180,Z2057,Z3458,(R Z4104 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4128,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1215,(R (R Z2219 u105 105) u123 123),Z3525⟩,⟨(R Z352 u69 69),(R u62 (R u14 Z1510 14) 62),(R (R Z2459 u16 16) u64 64),Z3775⟩,⟨Z823,(R (R Z1734 u36 36) u42 42),(R u62 Z2770 62),Z3966⟩,⟨(R u21 Z1044 21),(R u101 Z1933 101),(R (R u62 (R Z3182 u61 61) 62) u64 64),Z4051⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4150,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1256,(R u37 Z2281 37),Z3578⟩,⟨(R u12 Z473 12),Z1556,(R (R Z2565 u52 52) u58 58),Z3826⟩,⟨Z903,Z1797,Z2838,Z3986⟩,⟨(R u21 Z1083 21),(R u101 Z1985 101),Z3317,Z4069⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1366 u28 28) u59 59),Z2366,Z3641⟩,⟨Z551,Z1587,(R (R Z2644 u113 113) u123 123),Z3866⟩,⟨Z959,Z1854,Z2906,Z4011⟩,⟨(R u21 Z1142 21),Z2042,Z3380,Z4087⟩⟩,⟨⟨Z177,Z1435,(R u63 Z2401 63),Z3703⟩,⟨(R u14 Z622 14),Z1649,Z2692,Z3897⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1892 101),(R (R u122 Z2998 122) u126 126),Z4031⟩,⟨Z1190,(R u57 Z2083 57),Z3491,(R Z4108 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4134,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1221,Z2251,Z3551⟩,⟨Z404,(R u14 Z1514 14),Z2482,Z3783⟩,⟨(R u21 (R u1 Z842 1) 21),Z1752,Z2795,(R Z3970 u42 42)⟩,⟨(R u85 Z1061 85),(R u101 Z1939 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4055⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4156,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2304 101),Z3611⟩,⟨(R u12 Z513 12),(R u63 Z1562 63),Z2594,Z3830⟩,⟨Z925,Z1801,(R Z2858 u127 127),Z3992⟩,⟨(R u85 Z1105 85),(R u101 Z1996 101),Z3322,Z4073⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1389 u89 89) u123 123),(R u63 Z2385 63),Z3649⟩,⟨Z557,Z1608,Z2677,Z3875⟩,⟨Z970,Z1864,Z2910,Z4019⟩,⟨(R u85 Z1156 85),Z2048,Z3432,Z4091⟩⟩,⟨⟨(R Z188 u76 76),(R Z1446 u76 76),Z2412,Z3722⟩,⟨(R (R u14 Z692 14) u16 16),Z1655,Z2700,Z3903⟩,⟨Z1020,(R u101 Z1898 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4037⟩,⟨Z1194,(R Z2165 u105 105),Z3501,(R Z4114 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4138,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1226,Z2260,Z3566⟩,⟨(R u65 Z434 65),(R u62 Z1518 62),Z2486,Z3789⟩,⟨(R u85 (R u65 Z868 65) 85),Z1761,Z2806,Z3974⟩,⟨(R u85 Z1066 85),(R u37 Z1959 37),Z3307,Z4059⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1314 u28 28) u58 58),(R u62 Z2332 62),Z3615⟩,⟨(R u12 Z518 12),(R u63 Z1571 63),(R (R Z2616 u52 52) u59 59),Z3854⟩,⟨Z941,Z1814,(R (R Z2880 u52 52) u64 64),Z3998⟩,⟨(R u85 Z1111 85),Z2011,Z3328,(R Z4079 u36 36)⟩⟩,⟨⟨(R u65 Z130 65),Z1421,Z2389,Z3665⟩,⟨(R Z562 u76 76),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2681,Z3879⟩,⟨Z982,Z1868,(R u57 Z2928 57),(R Z4023 u42 42)⟩,⟨(R u85 Z1167 85),Z2052,Z3437,Z4096⟩⟩,⟨⟨(R Z270 u5 5),(R u21 Z1461 21),Z2421,Z3756⟩,⟨(R Z745 u16 16),Z1659,(R u101 (R u85 Z2736 85) 101),Z3908⟩,⟨Z1029,(R u37 Z1906 37),(R u122 Z3090 122),Z4041⟩,⟨Z1198,(R (R Z2191 u44 44) u59 59),Z3510,(R Z4118 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4125,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1205,Z2214,Z3521⟩,⟨Z335,Z1501,Z2437,Z3763⟩,⟨Z811,(R u101 (R u65 Z1692 65) 101),Z2766,Z3963⟩,⟨Z1039,(R u37 Z1913 37),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4046⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4145,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 Z1245 57),(R Z2273 u76 76),Z3574⟩,⟨(R u12 Z462 12),(R (R Z1551 u78 78) u126 126),Z2560,Z3823⟩,⟨Z898,(R Z1787 u36 36),(R u63 Z2823 63),Z3982⟩,⟨(R u21 Z1080 21),(R u37 Z1972 37),(R (R Z3312 u126 126) u127 127),Z4066⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1363 u28 28) u59 59),(R u62 (R u14 Z2345 14) 62),Z3632⟩,⟨Z531,Z1582,(R (R Z2641 u113 113) u123 123),Z3862⟩,⟨Z954,Z1850,Z2893,Z4008⟩,⟨(R u21 Z1133 21),Z2031,Z3339,Z4084⟩⟩,⟨⟨(R u12 Z155 12),Z1429,Z2395,Z3680⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1640,Z2689,Z3884⟩,⟨Z990,(R u101 Z1889 101),(R u122 (R u121 Z2980 121) 122),Z4028⟩,⟨Z1182,Z2058,Z3467,(R Z4105 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4129,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1216,(R (R Z2220 u105 105) u123 123),Z3540⟩,⟨Z365,Z1511,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3776⟩,⟨(R (R Z824 u76 76) u78 78),Z1749,(R u62 Z2771 62),Z3967⟩,⟨(R u21 Z1052 21),(R u101 Z1934 101),(R u62 (R (R Z3183 u58 58) u61 61) 62),Z4052⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4151,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1288,(R u37 Z2285 37),Z3579⟩,⟨(R u14 Z476 14),(R u63 Z1557 63),(R Z2566 u58 58),Z3827⟩,⟨Z904,Z1798,Z2851,Z3988⟩,⟨(R u21 Z1085 21),(R u101 Z1987 101),Z3318,Z4070⟩⟩,⟨⟨(R u65 Z116 65),Z1373,(R (R Z2380 u78 78) u126 126),Z3642⟩,⟨Z554,Z1591,(R (R Z2646 u113 113) u123 123),Z3868⟩,⟨Z962,Z1857,Z2907,Z4012⟩,⟨(R u21 Z1143 21),Z2043,Z3410,Z4088⟩⟩,⟨⟨Z180,Z1438,(R u63 Z2402 63),Z3716⟩,⟨(R Z644 u5 5),Z1650,Z2693,Z3899⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1894 101),Z3052,Z4034⟩,⟨Z1191,(R Z2086 u42 42),Z3495,(R Z4109 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4135,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1222,Z2254,Z3557⟩,⟨Z405,(R u62 Z1515 62),Z2483,Z3784⟩,⟨(R u21 (R u1 Z847 1) 21),Z1753,(R Z2801 u126 126),Z3971⟩,⟨(R u85 Z1062 85),(R u101 Z1941 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4056⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4157,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2317 101),Z3612⟩,⟨(R u12 Z515 12),(R u63 Z1563 63),Z2610,Z3833⟩,⟨Z930,Z1808,Z2859,(R Z3994 u36 36)⟩,⟨(R u85 Z1106 85),(R u101 Z1998 101),Z3323,Z4074⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1390 u89 89) u123 123),Z2386,Z3651⟩,⟨Z558,(R (R Z1627 u16 16) u28 28),Z2678,Z3876⟩,⟨Z971,Z1865,Z2911,Z4020⟩,⟨(R u85 Z1157 85),Z2049,Z3433,Z4092⟩⟩,⟨⟨(R Z189 u76 76),(R u21 Z1449 21),Z2413,Z3724⟩,⟨(R (R u14 Z694 14) u16 16),Z1656,(R u37 (R u21 Z2710 21) 37),Z3905⟩,⟨Z1021,(R u101 Z1901 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z4038 u36 36)⟩,⟨Z1195,Z2170,Z3505,(R Z4115 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4141,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1228,Z2261,Z3568⟩,⟨(R u65 Z443 65),(R u62 (R u14 Z1519 14) 62),Z2487,Z3810⟩,⟨Z883,Z1763,(R u63 Z2811 63),Z3975⟩,⟨(R u85 Z1068 85),(R u37 Z1960 37),Z3308,Z4060⟩⟩,⟨⟨(R u65 Z71 65),(R Z1335 u89 89),(R u14 Z2333 14),Z3616⟩,⟨(R u12 Z519 12),(R u63 Z1572 63),(R (R Z2618 u52 52) u59 59),Z3858⟩,⟨Z943,Z1817,(R (R Z2881 u52 52) u64 64),Z4000⟩,⟨(R u85 Z1112 85),Z2019,Z3331,(R Z4080 u36 36)⟩⟩,⟨⟨Z141,Z1422,(R u63 Z2390 63),Z3666⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2682,Z3880⟩,⟨Z983,Z1869,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4024⟩,⟨(R u85 Z1168 85),Z2054,Z3439,Z4097⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u85 Z1475 85),Z2426,Z3758⟩,⟨Z751,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101),Z3911⟩,⟨Z1032,(R u37 Z1907 37),(R u122 Z3091 122),Z4042⟩,⟨Z1199,(R (R Z2193 u44 44) u59 59),Z3512,(R Z4119 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4126,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1206,(R (R Z2217 u105 105) u123 123),Z3522⟩,⟨(R Z347 u69 69),(R u62 Z1504 62),(R (R Z2456 u44 44) u64 64),Z3764⟩,⟨Z812,(R u101 (R u65 Z1698 65) 101),(R u62 Z2767 62),Z3964⟩,⟨Z1040,Z1931,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z4047⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4148,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 Z1248 57),Z2276,Z3575⟩,⟨(R u14 (R u12 Z470 12) 14),Z1553,(R (R Z2562 u52 52) u58 58),Z3824⟩,⟨Z899,(R Z1788 u36 36),(R u63 Z2824 63),Z3983⟩,⟨(R u21 Z1081 21),(R u37 Z1974 37),(R (R Z3313 u126 126) u127 127),(R Z4067 u36 36)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1364 u28 28) u59 59),(R u62 (R u14 Z2349 14) 62),Z3635⟩,⟨Z538,Z1584,(R (R Z2642 u113 113) u123 123),Z3863⟩,⟨Z956,Z1852,Z2896,Z4009⟩,⟨(R u21 Z1140 21),(R Z2033 u36 36),Z3341,Z4085⟩⟩,⟨⟨(R u12 Z158 12),Z1431,(R u63 Z2398 63),Z3689⟩,⟨Z618,Z1641,Z2690,Z3885⟩,⟨Z992,(R u101 Z1890 101),(R u122 (R u121 Z2981 121) 122),Z4029⟩,⟨Z1187,(R u57 Z2076 57),Z3488,(R Z4106 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4130,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1217,(R (R Z2222 u105 105) u123 123),Z3545⟩,⟨Z401,(R u14 Z1512 14),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3778⟩,⟨(R (R Z825 u76 76) u78 78),Z1750,Z2776,Z3968⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R Z4053 u36 36)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4154,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1293,(R u37 Z2291 37),Z3608⟩,⟨(R (R Z506 u76 76) u78 78),Z1559,(R (R Z2567 u52 52) u58 58),Z3828⟩,⟨Z906,Z1799,(R Z2853 u127 127),Z3989⟩,⟨(R u85 Z1103 85),(R u101 Z1988 101),Z3319,Z4071⟩⟩,⟨⟨(R u65 Z117 65),Z1375,Z2382,Z3644⟩,⟨Z555,Z1596,Z2674,Z3873⟩,⟨Z967,Z1861,Z2908,Z4017⟩,⟨(R u21 Z1144 21),Z2045,Z3427,Z4089⟩⟩,⟨⟨Z183,(R Z1441 u76 76),Z2404,Z3718⟩,⟨Z660,Z1653,Z2695,Z3900⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1895 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4035⟩,⟨Z1192,(R u122 Z2160 122),Z3496,(R Z4110 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4136,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1223,Z2255,Z3563⟩,⟨(R u1 Z408 1),(R u62 (R u14 Z1516 14) 62),Z2484,Z3786⟩,⟨(R u21 (R u1 Z849 1) 21),Z1754,(R Z2803 u126 126),Z3972⟩,⟨(R u85 Z1064 85),Z1957,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4057⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4162,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2325 u105 105) u125 125),Z3613⟩,⟨(R u12 Z516 12),(R u63 Z1566 63),Z2613,Z3835⟩,⟨Z934,Z1811,Z2863,(R Z3995 u42 42)⟩,⟨(R u85 Z1107 85),(R u101 Z2000 101),Z3325,Z4075⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1391 u89 89) u123 123),Z2387,Z3661⟩,⟨(R Z559 u76 76),(R (R Z1628 u28 28) u64 64),Z2679,Z3877⟩,⟨Z972,Z1866,(R u57 Z2926 57),Z4021⟩,⟨(R u85 Z1159 85),Z2050,Z3434,Z4093⟩⟩,⟨⟨(R u14 Z258 14),(R u21 Z1452 21),Z2415,Z3737⟩,⟨(R (R u14 Z697 14) u16 16),Z1657,(R u37 (R u21 Z2716 21) 37),(R Z3906 u36 36)⟩,⟨Z1022,(R u101 (R Z1904 u69 69) 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R Z4039 u42 42)⟩,⟨Z1196,Z2181,Z3508,(R Z4116 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4142,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1231,Z2263,Z3569⟩,⟨(R (R Z455 u89 89) u105 105),(R u62 (R u14 Z1520 14) 62),(R u57 Z2490 57),Z3816⟩,⟨Z894,Z1765,Z2812,Z3976⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),Z3309,Z4061⟩⟩,⟨⟨Z87,Z1341,(R u62 (R u14 Z2339 14) 62),Z3618⟩,⟨(R u12 Z520 12),(R u63 Z1573 63),(R (R Z2619 u52 52) u59 59),Z3859⟩,⟨Z944,Z1846,(R (R Z2884 u52 52) u64 64),Z4002⟩,⟨Z1129,Z2021,Z3333,(R Z4081 u42 42)⟩⟩,⟨⟨(R u12 Z146 12),Z1424,Z2391,Z3668⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1634,Z2683,Z3881⟩,⟨Z985,Z1870,(R u122 (R u121 Z2974 121) 122),Z4025⟩,⟨(R u85 Z1170 85),Z2055,Z3447,Z4098⟩⟩,⟨⟨Z300,(R u85 Z1481 85),(R Z2432 u127 127),Z3759⟩,⟨Z773,(R u37 (R u1 Z1672 1) 37),Z2753,Z3913⟩,⟨Z1036,(R u37 Z1908 37),(R u122 Z3094 122),Z4043⟩,⟨Z1200,(R (R Z2194 u44 44) u59 59),Z3515,(R Z4120 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4127,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1213,(R Z2218 u105 105),Z3524⟩,⟨(R Z349 u69 69),(R u62 Z1507 62),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3774⟩,⟨Z813,Z1712,(R u62 Z2768 62),Z3965⟩,⟨Z1041,(R u101 Z1932 101),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z4050⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4149,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 Z1251 57),(R u37 Z2278 37),Z3577⟩,⟨(R u14 (R u12 Z471 12) 14),Z1554,(R (R Z2563 u52 52) u58 58),Z3825⟩,⟨Z901,Z1796,Z2829,Z3984⟩,⟨(R u21 Z1082 21),Z1983,(R (R Z3314 u126 126) u127 127),(R Z4068 u42 42)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1365 u28 28) u59 59),Z2356,Z3639⟩,⟨Z550,Z1585,(R Z2643 u113 113),Z3864⟩,⟨Z957,Z1853,Z2903,Z4010⟩,⟨(R u21 Z1141 21),(R Z2034 u36 36),Z3351,Z4086⟩⟩,⟨⟨(R Z164 u36 36),Z1433,(R u63 Z2399 63),Z3691⟩,⟨(R u14 Z621 14),Z1646,Z2691,Z3886⟩,⟨Z1001,(R u101 Z1891 101),(R u122 (R u121 Z2982 121) 122),Z4030⟩,⟨Z1189,(R u57 Z2080 57),Z3489,(R Z4107 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4133,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1219,Z2250,Z3546⟩,⟨Z402,(R u62 Z1513 62),Z2463,Z3780⟩,⟨(R u21 (R u1 Z836 1) 21),Z1751,Z2791,(R Z3969 u36 36)⟩,⟨(R u85 Z1060 85),(R u101 Z1937 101),(R u63 Z3231 63),(R Z4054 u42 42)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4155,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1305,(R Z2299 u61 61),Z3610⟩,⟨Z512,(R u63 Z1560 63),(R Z2590 u113 113),Z3829⟩,⟨Z921,Z1800,(R Z2856 u127 127),Z3991⟩,⟨(R u85 Z1104 85),(R u101 Z1995 101),Z3321,Z4072⟩⟩,⟨⟨(R u65 Z118 65),(R Z1388 u89 89),Z2383,Z3645⟩,⟨Z556,Z1606,Z2676,Z3874⟩,⟨Z969,Z1862,Z2909,Z4018⟩,⟨Z1154,Z2046,Z3430,Z4090⟩⟩,⟨⟨Z186,(R Z1443 u76 76),Z2409,Z3719⟩,⟨(R (R Z665 u69 69) u78 78),Z1654,Z2699,Z3901⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1896 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4036⟩,⟨Z1193,(R u122 Z2163 122),Z3500,(R Z4111 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4137,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1225,Z2257,Z3564⟩,⟨Z429,(R u14 Z1517 14),Z2485,Z3787⟩,⟨(R u85 (R u65 Z862 65) 85),Z1756,(R Z2804 u126 126),Z3973⟩,⟨(R u85 Z1065 85),Z1958,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4058⟩⟩,⟨⟨(R u65 Z66 65),(R Z1313 u58 58),Z2329,Z3614⟩,⟨(R u12 Z517 12),(R u63 Z1569 63),(R (R Z2615 u52 52) u59 59),Z3841⟩,⟨Z936,Z1813,Z2869,(R Z3996 u42 42)⟩,⟨(R u85 Z1109 85),Z2009,Z3327,Z4076⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1393 u89 89) u123 123),(R u63 Z2388 63),Z3663⟩,⟨(R Z560 u76 76),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2680,Z3878⟩,⟨Z980,Z1867,(R u57 Z2927 57),(R Z4022 u36 36)⟩,⟨(R u85 Z1166 85),Z2051,Z3436,Z4095⟩⟩,⟨⟨(R u14 Z262 14),(R u21 Z1458 21),Z2417,Z3752⟩,⟨Z724,Z1658,(R u37 (R u21 Z2719 21) 37),(R Z3907 u42 42)⟩,⟨Z1023,Z1905,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4040⟩,⟨Z1197,Z2188,Z3509,(R Z4117 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4143,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1239 57),Z2266,Z3570⟩,⟨Z459,Z1527,Z2511,Z3817⟩,⟨Z896,Z1782,(R u63 Z2814 63),Z3977⟩,⟨(R u21 Z1077 21),(R u37 Z1969 37),Z3310,Z4062⟩⟩,⟨⟨(R u1 Z90 1),Z1352,(R u62 Z2343 62),Z3619⟩,⟨(R u12 Z521 12),Z1574,Z2630,Z3860⟩,⟨Z945,Z1847,(R (R Z2885 u52 52) u64 64),Z4004⟩,⟨(R u21 Z1130 21),Z2025,Z3335,(R Z4082 u42 42)⟩⟩,⟨⟨(R u12 Z149 12),Z1425,(R u63 Z2392 63),Z3670⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1637,Z2685,Z3882⟩,⟨Z988,(R u37 Z1882 37),(R u122 (R u121 Z2975 121) 122),Z4026⟩,⟨(R u85 Z1171 85),Z2056,Z3449,(R (R Z4103 u36 36) u42 42)⟩⟩,⟨⟨Z331,(R (R Z1496 u89 89) u125 125),(R Z2434 u127 127),Z3760⟩,⟨Z774,(R u37 (R u1 Z1677 1) 37),(R u62 Z2764 62),Z3915⟩,⟨Z1037,(R u37 Z1910 37),(R Z3103 u123 123),Z4044⟩,⟨Z1201,(R (R Z2195 u44 44) u59 59),Z3517,(R Z4121 u42 42)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
