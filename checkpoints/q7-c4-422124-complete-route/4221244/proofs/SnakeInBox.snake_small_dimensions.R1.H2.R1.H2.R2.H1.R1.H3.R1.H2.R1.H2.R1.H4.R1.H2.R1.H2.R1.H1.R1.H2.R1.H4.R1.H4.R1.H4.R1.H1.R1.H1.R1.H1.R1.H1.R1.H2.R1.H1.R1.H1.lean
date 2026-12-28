import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2080349 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13422461000) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532077) (lf 12617996332616565440534) (lf 9445872513899808129212)) (node (lf 25840603766799) (lf 846776247694688404) (lf 14967038159) (lf 3473717)) (node (lf 14429642887) (lf 1630403) (lf 128108608430249) (lf 3506547)) (node (lf 35736342732825) (lf 1679437) (lf 958515) (lf 15033172003))) (node (node (node (lf 13221601413) (lf 14362173526) (lf 13221601413) (lf 13221601413)) (lf 15906349229) (lf 123709622395033) (lf 70926889525313)) (node (lf 1812111379) (lf 31339638497305) (lf 123709890961617) (lf 3490121)) (node (lf 119307817394325) (lf 1026932878448541828) (lf 68727060930661) (lf 92368640737296)) (node (lf 417827) (lf 7449731143) (lf 2056403) (lf 11275165736))) (node (node (node (lf 7305658333200028598407) (lf 131956831289446) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446929) (lf 51133398294557) (lf 3252619)) (node (lf 29139004497941) (lf 35738221977629) (lf 13134604257418382426180) (lf 3473751)) (node (lf 981871590655615122) (lf 7896134315035445444742) (lf 9298240007368015970476) (lf 123155503644696)) (node (lf 125906229436549) (lf 123709085573321) (lf 7852433461) (lf 138550545711156))) (node (node (lf 110512261111941) (lf 1532083) (lf 1135028616763637916) (lf 3440925)) (node (lf 1237015) (lf 1564859) (lf 13208400238163494748198) (lf 3457381)) (node (lf 86441664369572614550798358) (lf 8560262138234951729288) (lf 13577380161132188794928) (lf 126454307012636)) (node (lf 31338833158153) (lf 6107603027) (lf 16980599003) (lf 1597524)))) (node (node (node (node (lf 1204359) (lf 138551887888456) (lf 1204359) (lf 1204359)) (lf 128655344124076) (lf 122610110881991) (lf 16846282943)) (node (lf 927837190414786694) (lf 9002857884217955877012) (lf 1843297) (lf 3309881)) (node (lf 31338296188949) (lf 55530505183301) (lf 132506789159081) (lf 3219847)) (node (lf 53330676293657) (lf 14027432133) (lf 974899) (lf 16107044899))) (node (node (node (lf 7231862348606289805445) (lf 125359358771296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 91277957943850287122137102) (lf 123159866572952) (lf 8657838145)) (node (lf 10403094675) (lf 4362543129) (lf 141302345375905) (lf 3293515)) (node (lf 972865490711134356) (lf 56630687899719) (lf 139104396091621) (lf 117657408552976)) (node (lf 55528088969221) (lf 16040730831) (lf 1728691) (lf 12080119860))) (node (node (node (lf 40133852274697) (lf 16912449643) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849681) (lf 51132995575837) (lf 3416479)) (node (lf 46731190509573) (lf 103916399665309) (lf 134705812644037) (lf 3211615)) (node (lf 51129237069845) (lf 1477224663142154308) (lf 132507192058063) (lf 15771828248)) (node (lf 1368103) (lf 132505178579145) (lf 974951) (lf 688192))) (node (node (lf 7379382255801213173892) (lf 33538930286629) (lf 52232909938719) (lf 3522847)) (node (lf 10268893331) (lf 1564831) (lf 131407277777063) (lf 3408231)) (node (lf 105014166282395) (lf 745549) (lf 141303419363537) (lf 98966650126366)) (node (lf 128104447402149) (lf 14430134419) (lf 16846119099) (lf 15033983072)))) (node (node (node (node (lf 1089541) (lf 15435874388) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 999917878962176198) (lf 140754267390142)) (node (lf 82209907356971112272592904) (lf 12752142502) (lf 12987084341976450695200) (lf 3522881)) (node (lf 10330428900450345582600) (lf 97926681079912863791333380) (lf 893035) (lf 3473789)) (node (lf 88521223381137) (lf 15906480325) (lf 811059) (lf 11274838056))) (node (node (node (lf 2617434119) (lf 131956428636256) (lf 2617434119) (lf 2617434119)) (lf 11745419407) (lf 14967087323) (lf 17249050849)) (node (lf 14161207443) (lf 12685107355) (lf 9445746397716005126304) (lf 3391829)) (node (lf 1269787) (lf 118211393167559) (lf 139104396091565) (lf 92369177608216)) (node (lf 95119098552453) (lf 14966972559) (lf 958565) (lf 12080283700))) (node (node (lf 92918464454791) (lf 132503030800529) (lf 139103053766813) (lf 3244303)) (node (lf 86321931657363) (lf 139100905971885) (lf 9003074085041039229124) (lf 3375457)) (node (lf 103914654638235) (lf 114912455614661) (lf 16040911055) (lf 10469269532)) (node (lf 11342766215) (lf 123709085524113) (lf 70376663973944) (lf 15435874368))) (node (node (lf 24740957921293) (lf 93091568025198314593337380) (lf 15101321435) (lf 3260711)) (node (lf 10268893319) (lf 96718788228421268288241696) (lf 1044962122311188646) (lf 3309933)) (node (lf 1318945) (lf 1679555) (lf 9445818464107210014928) (lf 138549069316126)) (node (lf 1044931881915957412) (lf 12544200348022960848916) (lf 70926889492541) (lf 15436636262)))) (node (node (node (node (lf 10000343173) (lf 16912449620) (lf 10000343173) (lf 10000343173)) (lf 12684992677) (lf 999917328870719638) (lf 8658067569)) (node (lf 7674638256168252850316) (lf 104465551376534) (lf 123710025179345) (lf 3375433)) (node (lf 88520954929289) (lf 125907840311429) (lf 1958123) (lf 3309953)) (node (lf 725166411895472272) (lf 1695823) (lf 2007267) (lf 117659019165736))) (node (node (node (lf 11208302727) (lf 131956697071716) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 14698569883) (lf 3162371)) (node (lf 46730922074131) (lf 16845856923) (lf 6913040483) (lf 3539285)) (node (lf 10404369013426366930962) (lf 127007083520135) (lf 130307497500845) (lf 13087473688)) (node (lf 125905424130181) (lf 62128917192777) (lf 8389566549) (lf 126455917625396))) (node (node (lf 84122371432581) (lf 3557187603) (lf 139103053652125) (lf 3408153)) (node (lf 99516339658901) (lf 1135011022429847708) (lf 9003074085041038983332) (lf 3539297)) (node (lf 1302559) (lf 128106595147913) (lf 1974385) (lf 10469531676)) (node (lf 15503515783) (lf 8265082710607389065360) (lf 8590884920) (lf 16912449600))) (node (node (lf 112710479093893) (lf 93091568025198314593222676) (lf 15101321423) (lf 3522863)) (node (lf 118208171532435) (lf 581699) (lf 128108608659657) (lf 3457393)) (node (lf 53328528793629) (lf 1925327) (lf 9445818463007429755056) (lf 1597475)) (node (lf 1044931881915941000) (lf 12544308438262509764628) (lf 139105067180221) (lf 16107044931))))) (node (node (node (node (node (lf 1106053) (lf 123158724870216) (lf 1106053) (lf 1106053)) (lf 1925293) (lf 12618104422856248672278) (lf 9335178535360133824700)) (node (lf 43432789811215) (lf 1098981675319574692) (lf 14967038111) (lf 3506485)) (node (lf 7895918115861830975622) (lf 1728707) (lf 132506789388489) (lf 3252619)) (node (lf 53328528777233) (lf 5436448837) (lf 1007735) (lf 15301640227))) (node (node (node (lf 11074183301) (lf 15772336214) (lf 11074183301) (lf 11074183301)) (lf 15906218125) (lf 123159866687688) (lf 70926889394241)) (node (lf 1812127763) (lf 3825639465) (lf 123709890961569) (lf 3162443)) (node (lf 119307280490633) (lf 1630279) (lf 62129722662989) (lf 98965710602256)) (node (lf 811043) (lf 7449862223) (lf 2056371) (lf 15771959336))) (node (node (node (lf 1122313) (lf 138553901154406) (lf 1122313) (lf 1122313)) (lf 91882494649641645491191848) (lf 68725987057749) (lf 3293443)) (node (lf 46731190542357) (lf 68723839311925) (lf 13134604253569890156580) (lf 3490135)) (node (lf 981886983952629915) (lf 8486430125394151096454) (lf 9298226494919463764140) (lf 125354526933016)) (node (lf 810742502202318980) (lf 132505178595529) (lf 16980549861) (lf 548928))) (node (node (lf 92919001391241) (lf 1466515) (lf 1135030266232406172) (lf 3522845)) (node (lf 47830836387863) (lf 12819325087) (lf 13208400242012120989734) (lf 3506533)) (node (lf 86441664369572614550798350) (lf 8560262142083443769480) (lf 132507192107217) (lf 131951865233436)) (node (lf 10920724719606218145800) (lf 5704933395) (lf 16980598971) (lf 14362001475)))) (node (node (node (node (lf 1597575) (lf 14362001492) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 119311441649815) (lf 16040845503)) (node (lf 927837191354318991) (lf 1098981675319459988) (lf 70925010329693) (lf 3244351)) (node (lf 31337759285257) (lf 55531042054213) (lf 1080992019110461640) (lf 3391869)) (node (lf 88521357631641) (lf 14832771277) (lf 1007715) (lf 16912449571))) (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 6376104027) (lf 70926084087873)) (node (lf 12013707411) (lf 3825541145) (lf 9445746397716005191888) (lf 3342667)) (node (lf 972861642219094152) (lf 47833655336967) (lf 132507057823949) (lf 131951059927056)) (node (lf 55528894341157) (lf 14966972615) (lf 1126034062429536434) (lf 12080144436))) (node (node (node (lf 40134926016521) (lf 16913358972) (lf 40134926016521) (lf 40134926016521)) (lf 97318390276241) (lf 68725718556701) (lf 3547567)) (node (lf 46732801187861) (lf 139100906021045) (lf 128108474179749) (lf 3277151)) (node (lf 85837127663781805736280084) (lf 1477220814650114056) (lf 132507192058031) (lf 131951596797976)) (node (lf 10846892702916925472774) (lf 132506252353741) (lf 974935) (lf 14362001472))) (node (node (lf 7379454313395251101828) (lf 33538930286613) (lf 52232641437727) (lf 3227941)) (node (lf 118207768879251) (lf 12819226783) (lf 131407143297191) (lf 3457383)) (node (lf 122608365609119) (lf 745551) (lf 132507057856721) (lf 10603724830)) (node (lf 97318121808009) (lf 981902380672499858) (lf 2072701) (lf 15301640259)))) (node (node (node (node (lf 2483134469) (lf 876628) (lf 2483134469) (lf 2483134469)) (lf 12685025453) (lf 999917878962176150) (lf 140753462083774)) (node (lf 82209907429036952849055752) (lf 12752142486) (lf 12987084341976316379168) (lf 3547567)) (node (lf 88520954929301) (lf 125907840344261) (lf 909419) (lf 3506557)) (node (lf 123705863938201) (lf 15906611405) (lf 679987) (lf 13087604776))) (node (node (node (lf 4764917767) (lf 138553498501216) (lf 4764917767) (lf 4764917767)) (lf 16040452263) (lf 14832853203) (lf 17248952545)) (node (lf 14161240211) (lf 16845873339) (lf 9445746397715736690848) (lf 3424597)) (node (lf 17044376608787) (lf 127007486189767) (lf 132507057627309) (lf 98966247473176)) (node (lf 125905692598437) (lf 16040714383) (lf 958549) (lf 117659824472116))) (node (node (lf 92919001325703) (lf 797232803100295312) (lf 139103322218701) (lf 3522833)) (node (lf 99516071190675) (lf 139100905971869) (lf 9003074085041039229092) (lf 3408225)) (node (lf 8117288054694580748428) (lf 110514274869385) (lf 16040911023) (lf 92369446043676)) (node (lf 15503532199) (lf 132505178546321) (lf 70376663973944) (lf 876608))) (node (node (lf 42333143965709) (lf 93091568025198314593337364) (lf 123710025162959) (lf 3408169)) (node (lf 118207768879239) (lf 96718788228420168508112928) (lf 1071984270166769830) (lf 3285391)) (node (lf 18144022470681) (lf 1794253) (lf 9445818464107210014896) (lf 11274616867)) (node (lf 8560081976655523119240) (lf 12544308438262509879316) (lf 114852675792889672658419804) (lf 1925187)))) (node (node (node (node (lf 11074084997) (lf 123159664394326) (lf 11074084997) (lf 11074084997)) (lf 11611185293) (lf 123709622509769) (lf 8658067553)) (node (lf 7674638256168252833928) (lf 35737953542185) (lf 123710025179297) (lf 3408201)) (node (lf 119307817394327) (lf 1026932878649893058) (lf 1925347) (lf 83572547584016)) (node (lf 1008894837821505680) (lf 5436465223) (lf 2007251) (lf 123156577386536))) (node (node (node (lf 13355786375) (lf 138553766936676) (lf 13355786375) (lf 13355786375)) (lf 62125695688721) (lf 9224371956933029675162) (lf 3187075)) (node (lf 29139004465171) (lf 9224227824150620029082) (lf 15504023779) (lf 3359063)) (node (lf 120407060603027) (lf 127008023109831) (lf 139104127393965) (lf 109961363914776)) (node (lf 99517413499013) (lf 53331750363153) (lf 8389566517) (lf 12080472116))) (node (node (lf 92918464454789) (lf 1482931) (lf 1135030266232520908) (lf 3473689)) (node (lf 99516071190661) (lf 1564735) (lf 1892455) (lf 3375461)) (node (lf 52229017165847) (lf 8560262142083443769540) (lf 70926084202605) (lf 13087506460)) (node (lf 1035923583082487942) (lf 8855378520966094717072) (lf 2056315) (lf 13422362691))) (node (node (lf 112711552835717) (lf 103915996881045) (lf 15101321375) (lf 3244337)) (node (lf 14429642899) (lf 680003) (lf 128108608659625) (lf 3482023)) (node (lf 35736342749209) (lf 1794243) (lf 974965) (lf 13422362659)) (node (lf 483373) (lf 1761367) (lf 9445872513900345131228) (lf 16107724912))))) (node (node (node (node (node (lf 1204357) (lf 126457259802696) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 12618104419007622332438) (lf 9445872510601273245884)) (node (lf 9961593105864873598982) (lf 1098981675319574676) (lf 14966972575) (lf 3522869)) (node (lf 1253401) (lf 1859779) (lf 132506789388457) (lf 3449251)) (node (lf 53330676293661) (lf 5167947789) (lf 974947) (lf 15435874339))) (node (node (node (lf 13221666949) (lf 131955757547606) (lf 13221666949) (lf 13221666949)) (lf 3288719375) (lf 123159866687640) (lf 8657969249)) (node (lf 82814444134824463330082835) (lf 3825639449) (lf 141302345474257) (lf 3195211)) (node (lf 720660063086346376) (lf 47834058006599) (lf 68726792429645) (lf 9664200720)) (node (lf 1351717) (lf 14027448519) (lf 1859795) (lf 131952670539816))) (node (node (node (lf 40133315338247) (lf 16107044971) (lf 40133315338247) (lf 40133315338247)) (lf 97318524493969) (lf 53332555767837) (lf 3326211)) (node (lf 46730922074117) (lf 68723839311901) (lf 13134604257418382180388) (lf 3539287)) (node (lf 981886983952621714) (lf 8486466157489704943750) (lf 1957999) (lf 126454038577176)) (node (lf 1026915284316102788) (lf 132506252353743) (lf 16980549813) (lf 1597504))) (node (node (lf 110512261177481) (lf 1482805) (lf 1826911) (lf 3408159)) (node (lf 47830836371475) (lf 12819226783) (lf 108203214782563297027211302) (lf 3539301)) (node (lf 86441664369572614550765582) (lf 8560262142083443753096) (lf 132507192107185) (lf 138548935098396)) (node (lf 97318121824421) (lf 6107619411) (lf 2056411) (lf 14362894422)))) (node (node (node (node (lf 1597587) (lf 15033172052) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 122609976631495) (lf 140754267521246)) (node (lf 927837191354310790) (lf 12013854871) (lf 12987084341976450695248) (lf 3408193)) (node (lf 10330320810210796666888) (lf 55531042086981) (lf 1080992019110461608) (lf 3416479)) (node (lf 88521357598865) (lf 15906513101) (lf 1007699) (lf 98967321215016))) (node (node (node (lf 1543626759) (lf 15033262176) (lf 1543626759) (lf 1543626759)) (lf 12819243183) (lf 8255168603) (lf 14167680481138104336448)) (node (lf 14161191059) (lf 11511056563710483300376) (lf 8302034753247350751392) (lf 3178833)) (node (lf 972865490711134344) (lf 56629748359175) (lf 132507057823917) (lf 85772107743256)) (node (lf 88253503491431971867082756) (lf 16040714439) (lf 2007157) (lf 13087703092))) (node (node (node (lf 40134926082057) (lf 138554572243056) (lf 40134926082057) (lf 40134926082057)) (lf 132503030833321) (lf 139103322218715) (lf 3383707)) (node (lf 46732801122309) (lf 139100906021021) (lf 130307497435301) (lf 3293535)) (node (lf 85837127663781805736230924) (lf 1477224663142154248) (lf 16175194319) (lf 138548666662936)) (node (lf 11745435815) (lf 132505178579089) (lf 7986798679) (lf 15033172032))) (node (node (lf 1155085) (lf 31339638464533) (lf 12913153249393756454942) (lf 3309861)) (node (lf 10671562903) (lf 70922862583865) (lf 1071984270166999238) (lf 3506535)) (node (lf 122608365592719) (lf 12175328519692063703106) (lf 141303419347121) (lf 10603749406)) (node (lf 128104984289417) (lf 51132995510293) (lf 70926889607277) (lf 15302418532)))) (node (node (node (node (lf 4630683653) (lf 1925204) (lf 4630683653) (lf 4630683653)) (lf 11879686285) (lf 972895731106496662) (lf 137454927200446)) (node (lf 6493974569610265067656) (lf 11946737814) (lf 123710025212121) (lf 3178821)) (node (lf 84122774184073) (lf 112713432342661) (lf 876643) (lf 3383707)) (node (lf 123705863938193) (lf 15906480269) (lf 111830139851395718072385586) (lf 109962437656616))) (node (node (node (lf 4765048839) (lf 126459138850916) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 16846135515) (lf 141304224686305)) (node (lf 7748434236364146507923) (lf 12819325083) (lf 9445746396616225063072) (lf 3473749)) (node (lf 32437673631771) (lf 127008023060679) (lf 139104127590605) (lf 10201071640)) (node (lf 99517145063557) (lf 8781650092566125265038) (lf 958517) (lf 123157382692916))) (node (node (lf 110511187370119) (lf 1080961229026328720) (lf 123709890863261) (lf 3358995)) (node (lf 99516339626131) (lf 139100905906333) (lf 8707908163813707907236) (lf 3440993)) (node (lf 8117414157133615939732) (lf 119311039013063) (lf 131407143362735) (lf 98966515908636)) (node (lf 127004935774343) (lf 132506252353681) (lf 7919796280) (lf 1925184))) (node (node (lf 9887797121270329483268) (lf 93091568007182266614972436) (lf 15101321431) (lf 3244331)) (node (lf 14429659287) (lf 1597507) (lf 1071983720075411622) (lf 3408241)) (node (lf 18144022470673) (lf 1695939) (lf 9445818464107209818288) (lf 12080021539)) (node (lf 1044928033423917192) (lf 12544308434414017740820) (lf 114852675792889672658419772) (lf 1597547)))) (node (node (node (node (lf 13221568645) (lf 125358687682646) (lf 13221568645) (lf 13221568645)) (lf 15906218149) (lf 123709622509721) (lf 8658067521)) (node (lf 1204243) (lf 35737953542169) (lf 123710025113761) (lf 3424585)) (node (lf 119307280507017) (lf 918844288368394372) (lf 2056427) (lf 85771570872336)) (node (lf 303139) (lf 7449747535) (lf 2007219) (lf 125355600674856))) (node (node (node (lf 13355901063) (lf 15435915366) (lf 13355901063) (lf 13355901063)) (lf 62126769446953) (lf 1810525) (lf 3195139)) (node (lf 46731190509587) (lf 1548349) (lf 1053968771944571074) (lf 3408215)) (node (lf 120409073885339) (lf 118211393151111) (lf 9298240007368016167084) (lf 10201235480)) (node (lf 125906229502117) (lf 62127843385361) (lf 7852564565) (lf 15772057652))) (node (node (lf 92919001325701) (lf 12550840499) (lf 1008927827197264028) (lf 3244315)) (node (lf 99516339626117) (lf 1432179870104240174) (lf 13208400242012121219142) (lf 3391845)) (node (lf 52228882915351) (lf 7969930299079227113608) (lf 13577380161132323242064) (lf 117658213859356)) (node (lf 1384489) (lf 1728595) (lf 8389615675) (lf 13423370312))) (node (node (lf 918828892453732493) (lf 134702859460773) (lf 14967070935) (lf 3375413)) (node (lf 10671546503) (lf 811075) (lf 132506789404873) (lf 3539313)) (node (lf 35736342749201) (lf 1925339) (lf 1007733) (lf 688163)) (node (lf 10994736881380318609442) (lf 52232641372183) (lf 9445872513900345131196) (lf 16912449603))))) (node (node (node (node (node (lf 1597573) (lf 131954818023496) (lf 1597573) (lf 1597573)) (lf 1925307) (lf 12618104422856248573974) (lf 17248805055)) (node (lf 783713206245908614) (lf 1098977826827436180) (lf 8265145767599913156766) (lf 3211577)) (node (lf 31337759301653) (lf 1613893) (lf 128108474212521) (lf 3187075)) (node (lf 35736342700049) (lf 7315496973) (lf 974931) (lf 1925155))) (node (node (node (lf 13221798021) (lf 138552827412566) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 119311374549144) (lf 8657969217)) (node (lf 10134659219) (lf 4362543145) (lf 123709890896033) (lf 3244363)) (node (lf 7969714099905612644488) (lf 56630151028807) (lf 110016824881924623630434348) (lf 9664364560)) (node (lf 55528894308389) (lf 14966989007) (lf 1859763) (lf 138549740404776))) (node (node (node (lf 40134925950983) (lf 16108052592) (lf 40134925950983) (lf 40134925950983)) (lf 132503030849705) (lf 68725718556749) (lf 3350935)) (node (lf 46732801155093) (lf 68723570810909) (lf 130307497681061) (lf 3359067)) (node (lf 1286173) (lf 1646665) (lf 16175194343) (lf 10201423896)) (node (lf 1026919682631049348) (lf 123709085556937) (lf 16443547829) (lf 13422362688))) (node (node (lf 110512261243017) (lf 31339638579237) (lf 53332690001951) (lf 3440927)) (node (lf 47830836371463) (lf 1564847) (lf 131407277777095) (lf 3359079)) (node (lf 88521357615255) (lf 647245) (lf 132507192074449) (lf 92369580261406)) (node (lf 92919941079177) (lf 14698602707) (lf 2056379) (lf 15033172035)))) (node (node (node (node (lf 106662426886276) (lf 15301640276) (lf 106662426886276) (lf 106662426886276)) (lf 7315234829) (lf 122609976533143) (lf 140754267521214)) (node (lf 1187857) (lf 12819161239) (lf 12986944728738600452128) (lf 3473729)) (node (lf 10330428900450345598996) (lf 55531042021381) (lf 1080992018976014504) (lf 3441021)) (node (lf 123705863954585) (lf 14832738501) (lf 811091) (lf 11274813480))) (node (node (node (lf 2617368583) (lf 15772418144) (lf 2617368583) (lf 2617368583)) (lf 12819226791) (lf 104576584825608357357961242) (lf 17249050865)) (node (lf 10403111059) (lf 12819341499) (lf 9445746397716005191840) (lf 3375445)) (node (lf 972865490711117960) (lf 56630687883271) (lf 139104396091597) (lf 10200834072)) (node (lf 99517413531813) (lf 16040845519) (lf 1024117) (lf 109963242962996))) (node (node (lf 84122371432583) (lf 132503030833297) (lf 123709890977949) (lf 3178765)) (node (lf 83417800140907063963435012) (lf 103915996946589) (lf 134705543946405) (lf 3318163)) (node (lf 88521223397525) (lf 1477224663142137864) (lf 16175194287) (lf 86871887822876)) (node (lf 127005338443943) (lf 132506252353737) (lf 8590901364) (lf 15301640256))) (node (node (lf 15944059559941) (lf 93089501971846011145191444) (lf 123710025195735) (lf 3211559)) (node (lf 118208171548823) (lf 70922862534689) (lf 1071984270166999206) (lf 3178861)) (node (lf 8191210140627843072142) (lf 1695949) (lf 141303419117745) (lf 131951999451166)) (node (lf 792726454291169416) (lf 12544308438262509879364) (lf 70926889492573) (lf 15435874371)))) (node (node (node (node (lf 9463472261) (lf 16107044948) (lf 9463472261) (lf 9463472261)) (lf 15906250925) (lf 999917878962077846) (lf 2105473)) (node (lf 7674638247921714299016) (lf 12752044182) (lf 123710025212065) (lf 3342661)) (node (lf 119307280507029) (lf 125907571875973) (lf 1941739) (lf 3244417)) (node (lf 123705863905425) (lf 8707854109071898083468) (lf 2056437) (lf 11274977320))) (node (node (node (lf 10134560903) (lf 15772450916) (lf 10134560903) (lf 10134560903)) (lf 16040452239) (lf 14967070875) (lf 141304157569248)) (node (lf 1220629) (lf 16845889723) (lf 1859683) (lf 3490133)) (node (lf 50029859676187) (lf 118210990497927) (lf 139104127590573) (lf 10201096216)) (node (lf 125906229469349) (lf 1712209) (lf 8389566565) (lf 125356405981236))) (node (node (lf 110512261111943) (lf 1466419) (lf 139103322218653) (lf 3178773)) (node (lf 86321931657349) (lf 851282596235411612) (lf 9003056068993060733092) (lf 3514795)) (node (lf 8117414157133615890572) (lf 114912455614601) (lf 8855513644349823500462) (lf 10469507100)) (node (lf 15503581351) (lf 8855446076609906966728) (lf 8590901304) (lf 16107044928))) (node (node (lf 95118293082253) (lf 93091568025196665124454420) (lf 123710025162911) (lf 3309867)) (node (lf 10671546515) (lf 565315) (lf 132506789404901) (lf 3441009)) (node (lf 35736342749213) (lf 1794255) (lf 9445818464106941382832) (lf 524323)) (node (lf 1044931881915957384) (lf 102762974726246480931749908) (lf 114852675792889672658288700) (lf 1925315)))) (node (node (node (node (lf 11074117765) (lf 126458199326806) (lf 11074117765) (lf 11074117765)) (lf 12684992653) (lf 119311441666201) (lf 70926889525345)) (node (lf 1543675923) (lf 4362543157) (lf 141302345490593) (lf 3457353)) (node (lf 88520954912905) (lf 1026930679425286276) (lf 1941613) (lf 86871082516496)) (node (lf 319523) (lf 6375989319) (lf 2056419) (lf 126455112319016))) (node (node (node (lf 13356032135) (lf 15772467302) (lf 13356032135) (lf 13356032135)) (lf 62125695639569) (lf 68725718605909) (lf 3227907)) (node (lf 46732801122323) (lf 68723839311931) (lf 1876069) (lf 3424599)) (node (lf 837756402579759250) (lf 127008023044231) (lf 8855504637150434525356) (lf 117657945423896)) (node (lf 125905692565637) (lf 101553901350691461298487312) (lf 7852564533) (lf 131953475846196))) (node (node (lf 110511187370117) (lf 12148170899) (lf 1135030266232520860) (lf 3375389)) (node (lf 810733704834072708) (lf 12819325087) (lf 13208400242012121219110) (lf 3424613)) (node (lf 86440483642843358226989070) (lf 8560226109437932765320) (lf 13577312605488510795824) (lf 123155772080156)) (node (lf 31338833174565) (lf 5839167571) (lf 2072827) (lf 688195))) (node (node (lf 17043571204103) (lf 134702322458773) (lf 14967070879) (lf 3391797)) (node (lf 14429708439) (lf 1614019) (lf 132506789404841) (lf 3359091)) (node (lf 53328528793617) (lf 1053962173398220994) (lf 958547) (lf 14362001443)) (node (lf 1433773) (lf 12618104422856248672326) (lf 9445872513900345000124) (lf 16913031292))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a427c32907fd 0xa2a428c04f00b2 0xb3c140c2810b3a 0xa4a145c0dd0376) (w 0x6d4140485384b6 0xf7c201485581ba 0x17cc2c683ee90af 0x15402f800e90b3)) (q (w 0x217638686dc90b7 0x100620385870801 0x101e30285970c01 0x1c2a300c7150d75) (w 0x217e36986058e1a 0xb9c30782330531 0x101c16682d50412 0x13542cc84d890c3))) (q (q (w 0x22611b808889ab 0x183226cc5a709dd 0x2a409f48638b42 0xac40a240a9829e) (w 0xdfa0a2c15302ae 0x17ea0a7c47908e2 0xf7c1f948658bbe 0x34c06d800e90cf)) (q (w 0x11cc198841690d3 0x17cc30286f490d7 0x1bcc338486d8aba 0x1f0429487b68ce3) (w 0x14a440746f38f7e 0x1372437c8171032 0x1c5435748718972 0x1c3434648738d76)))) (q (q (q (w 0x21de2ef85fe90eb 0xfd243cc7150da1 0xf7c2d983ff10e6 0x193437f859490f7) (w 0x177c16885fe8c9b 0x1bec36046ff8c62 0xa5a43fc6eb10fb 0xba4149488185d2)) (q (w 0x221638686b09107 0x141c3e748878da6 0x1aea444c78f0f8e 0x74c278487990f2) (w 0x1f44446c3351117 0x223e3e5878f0f8e 0x1cfc39d888d0e61 0x21d433f48918e8a))) (q (q (w 0x223c28087d090eb 0x2242447c78f0f8e 0x1d1439d87310a02 0x224e19a84149123) (w 0x198444ac7050d65 0xfe4443848e912f 0x10843e648878b66 0x177c2fe48998f8e)) (q (w 0x227619b84169137 0x227243dc5cb10f5 0x18c443b489f88ea 0x228e1e784b49143) (w 0x9be13c858104dd 0x9e62ce85a30bf9 0x1aa22c0c5c50f61 0x7f41b686770d9e))))) (q (q (q (q (w 0x229e0e88294914b 0xa02454c337001d 0x15fc1fc48ab835e 0x74414b43f187e2) (w 0x22b60e8804087f3 0x22be16985c50bfd 0x22c61b0838906c5 0x19fa459c2110411)) (q (w 0x14bc203467f8e1a 0x1b5c34148b588b2 0x22e613a88b78d6e 0x1bec35a48bb87ea) (w 0x130c1fa88bd8dc2 0x16d414f85d2917f 0x230e16982849183 0xbca462c2e10411))) (q (q (w 0x164c1fb48c790ea 0x1b5c35b427784ee 0x22ee2e088ba9193 0x1052454c3011151) (w 0x64c3e648cb8b52 0x233e28f8406919b 0x105a44ec46f1139 0x1c54373447788ee)) (q (w 0x234e2d4829491a3 0xfd246ac5e10875 0x19dc0fe48d78b26 0x14040ea81f68cef) (w 0x236e1c8857091b3 0x7d4173821104a9 0x17ea12ac29703ee 0x218643088dd8b3a)))) (q (q (q (w 0x7e246fc6270e95 0x9342bc48e1849a 0x8742b948e38a62 0x230a472c50903f2) (w 0x3a461c25b0b8a 0x9ba473c0f101d2 0x231e0d3823d118e 0x4ba474c5830bed)) (q (w 0x17a42d548eb81ae 0x1b54382869c8bd3 0x23b62ef860c8dab 0x19d4477c7030c7d) (w 0x8742a046758002 0x7e2478c4d109ae 0x23ce2a08217043a 0x23d616582d10411))) (q (q (w 0x23bc35348f7850a 0x17da477c36d0002 0x6ec143485f90be 0x1ac4386869a91f3) (w 0x23f629a84d091f7 0xb3616682d50411 0x1a8a322c6470c89 0x191e1b6864f0e0e)) (q (w 0x1b741f7858f0981 0x1b0a327c6490d62 0x35446146c38dae 0x23fe13082088dbb) (w 0x16aa480c0dd1185 0x32c1f949038bc2 0x130a482c5c1088a 0xc2c3e34907834e)))))) (q (q (q (q (q (w 0x21d417849098f9e 0x14cc1bf487584e6 0xc042bb8573074a 0x217e42f84909217) (w 0x24362bb82170ae1 0x8222a1c5710a86 0x1b5c350490f8bce 0x244618583ee8d43)) (q (w 0x1c3a489c0c30ea9 0x18fc000470f912a 0xf9c2f4463f8c82 0x1ebc18587b68bd3) (w 0x75c47f82928c83 0x2456013831e912b 0x16aa48bc25b0505 0x73c10442b7856e))) (q (q (w 0x1a1632586849233 0x245a0fec67503f9 0xee41a44675837a 0x24762c584c09237) (w 0x822353c6a706d9 0x1d5c164c2cf0592 0x16342fb491f8faa 0x1924358870b07de)) (q (w 0x1be637d86f88e17 0xc2c24986d50691 0xc2c1a446d58772 0x248e42e869a9243) (w 0x1a442b0864b0df9 0x1a4610c82848c97 0x1bf62e080c704e9 0x196c492c6fb0d3d)))) (q (q (q (w 0x244e06389128cb7 0x192632486b107e1 0x1962493c53709a5 0x18e40004929910a) (w 0x1a1437e46398c76 0x1bf628e890e8c77 0x23da487c5df0c1d 0xba430a48f784b6)) (q (w 0x24b60e9878e9257 0x24be2f382e10c29 0x1012498c067025d 0x86416c493381c2) (w 0x24de05883ea926b 0x1b6a49cc3e90b55 0xe342b9493b8e2a 0x24dc2d5493d8aee))) (q (q (w 0x14741be851b0fee 0x24fe22583f2926f 0x250609a81371149 0xd741b083cf0a19) (w 0x25162a982089287 0x104247dc8fb069d 0x10524a3c3e708de 0x15e24a4c0fb07d2)) (q (w 0xfca4a5c57509d2 0x18424a6c85710e6 0x16f41fa494f88f6 0x254e3e7890912a3) (w 0x10124aac8830ed5 0x25524abc4e310fe 0xa0a4aac0e101c6 0x2566100825d038a))))) (q (q (q (q (w 0x1012086c65b0219 0x1ba232dc69f10fa 0xfc14a469f8e1a 0x694140487d807a) (w 0x242432d834a92b7 0x13ba32dc34707be 0x1c1437b495d8976 0x257e11781da8def)) (q (w 0x257a4b0c1c909bd 0x105414a829310fa 0x21cc202495f81ea 0xf7c2e6832910ce) (w 0x4bc00d828690cf 0x112c13b496381b6 0x12d213bc0cb058e 0x10ba4b2c453078e))) (q (q (w 0x1c1436f442f826e 0x259e45e84c08dbf 0x52c36387150cbd 0xf961f28137085e) (w 0x1ac2217c6fb0dd5 0x19041fa465f8d3e 0x12ca34fc34707be 0x7f2363c3c508e6)) (q (w 0x4d4099807f0102 0x4d60ba816102ca 0x13d20fec5210be9 0x1a0413b46eb8646) (w 0x17bc26242778d6a 0x1b6e35786db07de 0xa5401c801900d5 0x1b824b4c12d0252)))) (q (q (q (w 0x6409446e18df6 0xabc49a46fb825a 0x214249ac287050a 0x65c096812901a6) (w 0x158437b869c92d7 0x1a7602583bd069e 0x77e26181df09bd 0x105c056887d001d)) (q (w 0x6c14046f78826 0x11d4208496d8032 0x1a76290869c92df 0x20624b8c2ab0e69) (w 0x173c4b9c5af0b66 0x25de29485fc92eb 0x1014261893b0d75 0x24ee25c83290616))) (q (q (w 0x173a459c22d1165 0x172c2e749798c2e 0xa0a4bec61912f7 0xd3a4bfc5990b4e) (w 0x169c1434981877a 0xe3425a49838b32 0x19163228000930b 0x52c0a680711281)) (q (w 0x11d420b407182ea 0x250630c85ce82eb 0x76a4c3c1d90529 0x183c148854f0a8e) (w 0x262e17082b31313 0x140c255838f0641 0xd742ba85790c16 0xb9c462498d879e))))))) (q (q (q (q (q (q (w 0x94c10282d8918b 0x70414342538426 0x5240b0498f8b8e 0x1abc33383f507de) (w 0x1aec35f87150e0a 0x16f41ef830b0806 0x8ce11982908d77 0x1afe2ef82e70c1e)) (q (w 0x96c429822f0529 0x26462f18209045f 0x151c3e884b903bd 0x4d4232860d0a8a) (w 0x1b5c33286e90dc6 0xfbc35886b70e1a 0x82c10f8029060e 0x262c4c482d905b6))) (q (q (w 0x1f4c3e1877703ba 0x1f6422580110ed6 0x25043eb41358eae 0x1f241ef813503bf) (w 0x165c2e2827d0fb2 0x263c3e785b10b96 0x53a09ac2a704b6 0x14f424e8497072e)) (q (w 0xb84159898b0c22 0x1afc104427d85b2 0x7c013827d0596 0x77409a828711f2) (w 0x96c4c787d50f8a 0x25f43eb427d854e 0x6ec3ec88c51312 0xa1414085970b8a)))) (q (q (q (w 0x16c43ea81dd04fa 0xa9c12d898f0f9e 0x14f625c84de84fb 0x65c08c827d0e49) (w 0x1f2c07680e10326 0x3c443488e701ea 0x13d213ec2a70f8a 0x19964c48547051e)) (q (w 0x1f5c30c823f0d39 0xc8c19487d10cca 0x1c943e389090cb6 0x214442d87d90f92) (w 0x165c2cc85c50086 0x1f3c13e8963025e 0x21a43e5898f0b96 0x3c407a80e911ce))) (q (q (w 0x96c3e281dd01c2 0x16cc2e7423f854e 0x196e348828684fb 0xca4433815d07fd) (w 0x1af433087c70296 0x1f5c3868705131a 0x24fc30c86b10d66 0x8843ec844b04fa)) (q (w 0x1f1415e82d104a6 0xf7c2e485b30eae 0x242426146658f92 0x1f5c36b898d0dc6) (w 0x9f449f86190d6e 0x1f3c25c889b0fb2 0x69445981bd043a 0x17241ef86650506))))) (q (q (q (q (w 0x16cc0ba87d10f96 0x21a43e4887d03b2 0x196c05b80db023e 0x5c43e2896b03ba) (w 0x64c3ab818f0ed6 0x2314170825b052a 0x1f5a332c7d510a6 0xd3c1db83bd1296)) (q (w 0xfbc358870d0d36 0x77a348c7c71212 0x50c238860d0a8e 0xf7c348885b016a) (w 0x1d5c22587c50b96 0x11d420946918086 0x94c11086908d3b 0x1f2c3ec872503ba))) (q (q (w 0x87434842538d3a 0x76c12982811166 0x1f540ee812b0072 0x1f643e2896b0e4a) (w 0x23ba129c69d0f96 0x17b42f881a907ca 0xc1c07284c10986 0x53c4a184030702)) (q (w 0xca430687c708ca 0x14f427085450742 0x12e435e86e90dc6 0x1adc3e8870d0dae) (w 0xac43e81d90d62 0x47c434827d127e 0x172c1ef8253016e 0x1f24225869d0f96)))) (q (q (q (w 0x17142e387d90f9e 0x19942cb859b0b5a 0x8bc17088c50392 0x1dac3ab8853052a) (w 0x7740b8818f0326 0x1f0c3bb87d50f8a 0x8fc153825b0fa6 0x34c42d8968829f)) (q (w 0x25ac0a78129025a 0xa9c3e2825b047e 0x25ec3e5414f83ba 0x16bc30b80f5047f) (w 0x8fa129c6310fb2 0x16bc32d859b0d3a 0xe862e5827c847f 0x36c37b87c90f96))) (q (q (w 0x214c4628607047e 0x1f5431887d904a6 0xa9c12d86170f8a 0xacc2d5414f829e) (w 0x94e1de8560847f 0x8741f2c8c510a5 0xa14141889b022e 0x18c42e286bf11ea)) (q (w 0x75c3e845ed84b6 0x231449d82090522 0xa1432d81a51316 0xf7c3ea825b050e) (w 0x1c941ea809a8ccb 0xa0410f81350426 0x2624462828b0376 0x18643eb86650b2e)))))) (q (q (q (q (q (w 0x122444c81dd0c2e 0x1f2c2e587c90b66 0x1f542f687d9083a 0x47407880ed01c2) (w 0x239c4c787cf0236 0x53c12d81170f8a 0x172c3e485b30b9e 0x26e0a7841d0f96)) (q (w 0x151c4a584990c19 0x6ee25c84e0826b 0x4d43e884998652 0xfbc358870d0dd2) (w 0x247c10982210896 0x1262332c1c907be 0x4d438a87d10dce 0x694459821d0db6))) (q (q (w 0x18643eb86650502 0xf7c2d987d50c2e 0x24242e781c90b96 0x196c2cb85c70f9e) (w 0x16cc24488990842 0x10743e585cb0f92 0x171c0de8282826b 0x12e40a587cf057a)) (q (w 0xffc270815b02ba 0x1c1435e86e90cc2 0x1acc19488670e1a 0x112c49f87d10d62) (w 0x364434875703b2 0x23140e48135016e 0xa54117876b05c2 0x1f6404d888310a6)))) (q (q (q (w 0x16cc1ef85cb0bda 0x1f5444c87c90f96 0x96c20e84890f8a 0x173424c409b829e) (w 0x25c4153809a826b 0x96c35f88f48137 0x26e153809a829f 0x1ea20adc6190741)) (q (w 0x26e04d82a3054e 0x12662e080cb127d 0x2532330c4bb09d9 0x1a4c334466587be) (w 0x1a4607681288cd3 0x1ac615182ab0e65 0x184c308854f0df9 0x210c16287608d67))) (q (q (w 0x1874313884c8d6f 0x96c07688828daf 0x82417186108dcf 0xc2c41d42e38dfa) (w 0x86c0e246f79012 0xecc044401f803e 0xd1618083448113 0xd0a2abc5190aad)) (q (w 0xc1425e43438602 0xd061808340897b 0xfaa18dc2ff0635 0xbfc19043eb8606) (w 0xc7617f831c8643 0x21aa18fc2ff063d 0x145c29f47058836 0x150628b85408a7f))))) (q (q (q (q (w 0x149a386c2ff1229 0x67c0e545278a22 0xc4617b83108397 0x1bfa0d6c19d0359) (w 0x106c44f46ff8b8a 0x216e02b88d890a3 0x213a434c5c3124d 0x16fc483484f8b9a)) (q (w 0x227e2dc893e90d7 0x239213bc5b904ed 0x80c48548d9849a 0x239e28b88f291cb) (w 0x255a463c29b118d 0x171447b48f38b9a 0x1b6e2de86da91ef 0x24ea430c5df10c1))) (q (q (w 0x190c00048f98b9a 0x631e80008c87 0x8a2052c6550149 0x1a8c1b642298cf2) (w 0x1956352836c8c7b 0xdb233cc6a906d9 0x1c042ca436d8d56 0x29638a80a48b2b)) (q (w 0x194a331c6930cc5 0x1a4c11446538d26 0x18f6383863c8453 0x1952000c7090001) (w 0x1c0c33546558e12 0x1a4e36786cc8cd7 0x19e2321c6cf0c85 0x1fdc00746798d9e)))) (q (q (q (w 0xdd61ba800e8d47 0x3a181c303001d 0x1de400742ff85fe 0x1aa63fa800e8d4b) (w 0x3a17ac2f5001d 0xc1400743018602 0xdc61b8800e860b 0x3a1bdc37b001d)) (q (w 0x1fb400746ab8f26 0x1b3e3ee800e8d9b 0x3a380c7e1001d 0x1ffc00747038f8a) (w 0x1c263fd800e8e0f 0x3a38ac7e5001d 0x1ce400747798fe2 0x1e4e3f4800e8e73))) (q (q (w 0x3a3d6c7ad001d 0x341bf400f8eb6 0x1e003837e801b 0xa5a005c00b06fd) (w 0x3a4381437f912a 0x6c0e2475b81e2 0xd9200dc2870cb6 0x1f1628183cf062e)) (q (w 0x1f7607880e905fd 0x15c20fec5b703f9 0x2a3f0c52b0796 0x17fa3f2c47108f2) (w 0x71a3f4c53f0442 0x140442d81f50422 0xb6414241c783aa 0x7562d185e70cb6)))))))) (q (q (q (q (q (q (q (w 0x1fb60db825f050d 0x17523f8c8c50525 0x148412947f5853e 0x14241b142538482) (w 0x16c440747f7879e 0xca43dc47fb8b66 0x151c2b947ff8f5e 0xa7c3e0485b89fe)) (q (w 0x22562e785d50c3a 0x19e623584690cf1 0xa1a483c6270ba1 0x242e2e2825b036a) (w 0x75248ac5cb10ad 0x74418141d58b2e 0x1fa42fd492791a6 0x11e41e284aa8fd3))) (q (q (w 0x16c42da87b69277 0x96409980a4927f 0xa4417088b2814b 0x13fc26c81f703ea) (w 0x136212cc1d30a8e 0x1aaa4a1c54709fe 0x174a4a5c0f101d2 0x3a43d6494d8c3a)) (q (w 0x74c277495781e2 0x8c14149698a8e 0x25664ac825d12d7 0x7e140801f02ad) (w 0xf8e1f183e111dd 0xfc2477c0c307e1 0x130a4b8c1111252 0x2dc2c78281034a)))) (q (q (q (w 0x21742de83f107de 0x119420c497d910a 0x221446b82729313 0x177c30848d78cfe) (w 0x9744ac82849317 0x26361c7832092b3 0x11943064993804a 0xe4c29f49958a8a)) (q (w 0x26662f185fe932f 0x175e2eb857b0bb1 0x1c0a4cdc3930bfd 0x2676003800b001a) (w 0x1daa4cfc6250bad 0x148426049a181fe 0x17762ee85f69347 0x269617d82f707dd))) (q (q (w 0x149a4d3c2e91315 0x1446288863d0dde 0x23b2377c25b0509 0x151c47649a98c5e) (w 0x26b6317898a9357 0x26be292830d0c9d 0x1daa15fc2bf0bb9 0xcc27045dd8906)) (q (w 0x26ce4d3876a9363 0x17524dac5c90ba9 0xc44d849b78b62 0x26c62c385d48063) (w 0x177c17484830c21 0x243a4dcc7d90ed6 0x151c2bb49bb8a8e 0x26fe25c84c0937b))))) (q (q (q (q (w 0xa424e0c25b0529 0x18bc3eb49c384b6 0x17fa4e3c7d9138b 0x1f542e285df029e) (w 0x4e40b049c98fb2 0x13b209cc1fb05ba 0x12e401841fb866a 0x17240dd40318b92)) (q (w 0xb7631485d68377 0xbfa2fac91d0be9 0x186c2eb491d804e 0x3400586cc9397) (w 0x172429e49cd800e 0x27462a384f2939f 0x26724e9c6170bad 0x2314487499d8faa))) (q (q (w 0xb4447a854f13ab 0x1f543ec85df0bfe 0x185c314861b0fae 0x1f624ebc99f0bae) (w 0x175c4ecc6290c36 0x15d24ebc9d70b8a 0x153447649db849e 0x277e218845c93bb)) (q (w 0x171416885311135 0x23d41c9889a93c3 0x10c4240854f133a 0x17143ea86b3121e) (w 0x1f544f088c513c2 0x185c31489d90fae 0x275e4eb899f0bae 0x21da4acc9590411)))) (q (q (q (w 0xc0243bc5c50c5e 0xa3c20c49e3801a 0x13ba4f3c61513cb 0x27824f4c54b03ae) (w 0xb743e549eb8c5e 0x2c38a49d793ae 0x27b6411800d000e 0x27be19b81010829)) (q (w 0x18bc4f088c50c21 0xf841f749f18bbe 0x256647a895887c3 0x82447a85310bf9) (w 0x27d617586b293e7 0x220a4fbc2cf0592 0x87448b49f981fe 0x146428e860c93f7))) (q (q (w 0x110c290864e93fb 0x2174260464f8b7a 0xcc419b89e293ff 0x34005870893c7) (w 0xc841b04a01908e 0x146c25e4a039162 0xd8c00e835a897b 0x281e190835a940b)) (q (w 0x155a4b5c96b0509 0x262c4768a09846a 0x28362a2853c9417 0x283e19b8101082d) (w 0x27e2508c3e90605 0x15342a149f984b6 0x285611788f49427 0x16dc18485250981)))))) (q (q (q (q (q (w 0x149418688588613 0x216630288850b6e 0xe6e1ce839b09b9 0x146028805b0e05) (w 0xe760e682e70521 0x104250bc1cd0521 0x8340d64a1988fa 0x151c27e84ec841b)) (q (w 0x25a627f89689437 0x173a332c5b30cc9 0x161c2e74a1d8b92 0x28862c185ce943f) (w 0x103c1a0485f90be 0x117a207c03d0756 0x12ca22fc46306e6 0x15435544638782))) (q (q (w 0x252c094812d01a6 0x289614f878e9447 0x289e02f80db025d 0x1084512878d1446) (w 0x28a64bd87989447 0x18744bd4a2b81ea 0x28be449895e945b 0x28ac2108a2d0f32)) (q (w 0x16b42e287a70c3a 0x16b612d878f0b36 0x1e8c47a86310d7d 0x44c12d85ad050a) (w 0x24bc275835c9457 0x8140ed84a9093e 0x13ac24e8a04893f 0x127c307861109d2)))) (q (q (q (w 0x814159829103b6 0x9c515893505b2 0x464143865b050a 0x64c089894b01e2) (w 0xace2d6825b0842 0x1aac42883a10f31 0x196c3cb80d301b6 0x16b412d87a30fe2)) (q (w 0x1e3c30e878d0566 0x12a631a85fa893f 0x177c0a789fb0bf9 0x127c3d386310fe2) (w 0x1e3412d85ad0566 0x1e8c511878f053e 0x127e10e889a8567 0x245c12d86310fe2))) (q (q (w 0xa1408984e98b8a 0x16b62e2825b0f46 0x1e8c2d68631029d 0x18c40a784e88b5b) (w 0x17b44b144e98f46 0x17142d684e91296 0x17ea274c7a304b6 0x28943c645ad8a52)) (q (w 0x188412944e989d2 0x173c38988e884a7 0x18861f785ed9192 0x1c4e2dc8a1f0616) (w 0x196c4c7894b0fe1 0x17b444f80b711d3 0x287c389879d0b8e 0x96c22585b90f46))))) (q (q (q (q (w 0xa7c30e878d125f 0x1e3c16282b30f2a 0x13a43d381930ea6 0x18cc1ed49fb8f2e) (w 0xdcc21b84ad095e 0x1640a2815306ee 0x4bc4a580e9002e 0x1d4c21e80d90252)) (q (w 0x5643ca892f0e26 0x4bc4b6894a82a7 0xb143a980d90252 0x3643484437857a) (w 0x24bc0a987530ece 0x1e3430e8797086e 0x28a20a9c7950f3a 0x18742d78153083a))) (q (q (w 0x1e8c06c88e882a7 0x10de3c685c704b6 0x1d4c162892f0f2d 0x18743c68153086e) (w 0x1e9c1598795053e 0xfda0a9c9fb09d2 0x54c3c742b39192 0xfde185834a82a7)) (q (w 0x1054239803b0685 0xe409544378826 0x21e420144ad852a 0x3d420944038922) (w 0x1194233879909d3 0x35c02c812e8d23 0x5e40bf87530e42 0x5c44a580ed0ece)))) (q (q (q (w 0x3d4469841490f3 0x27ee273855691d3 0x100a511c0550605 0x1d9c1ef85cb08ce) (w 0x3d407688790f32 0xc3c1f0440381c2 0x20c33b88a50c86 0x58415f802d0102)) (q (w 0x2214302885902c6 0x1b6436981310cd2 0x124404e80b50416 0xa0434886ab038a) (w 0xb243b3872112da 0x62c0c882db0072 0xa54117812b02e2 0x186c20181290526))) (q (q (w 0x16742e287a70886 0x1e443b987a30b36 0x3640a9879b0f42 0x16f4512878d0f1e) (w 0x104c3cc402d8f3a 0x6a01cc46508ce 0x1e3406c812b04b6 0xb63cb802d144a)) (q (w 0x230c20184430f4d 0x54c3cd802d0c52 0x1e343c780d90f2e 0x263c4a5402d944a) (w 0x28943c680d904b6 0x196c1f24083805a 0x3643d1808304b6 0x28943c6802d0b8e))))))) (q (q (q (q (q (q (w 0xe41f48798805b 0x16cc50e403988ce 0x1e9c162885e8107 0x1e8c069803911ee) (w 0x1640954039830a 0x27637d80db0336 0x16cc355822f0071 0x1e7a01cc4450806)) (q (w 0x96c14a81d90106 0x27401c84450806 0x1d4c22284030ece 0x28943c686e70f36) (w 0x18a401681530f2e 0x17ca016c1530f36 0xe636986051442 0x1e5a016c02d0f1d))) (q (q (w 0x107c3cc85cb04fa 0x4c6314878e813b 0x54c3cd802d013a 0x18e434a8310813b) (w 0x226044861482c7 0x2220e2c0f50845 0x27421140898b46 0x134a15fc153005a)) (q (w 0x173a1f0c52d037a 0x127c10444038b5e 0x25ac48b894b045e 0xa7c3c6825b0b8a) (w 0x127e170878f0f46 0x17144b5894b0525 0x127c14f878d04b6 0x1714142449f8f1e)))) (q (q (q (w 0xa7c3c6867784b6 0x76450e879e8d23 0x96c2d986ab052a 0x45c069879701b6) (w 0xb414f86910f1a 0x127e24f86170f1e 0x21741fa826d0985 0x2442348c5bd110a)) (q (w 0x213c43986958b7a 0xafe1fd82be8db3 0xa7c3c680f51429 0x1e8c24f82bf0f32) (w 0x24bc3a942bf8f1e 0x127e3d182bd0592 0x3643a982c5125d 0x130a390c25b050a))) (q (q (w 0x1a540d286b50dc2 0x3642c285870502 0x1c4c16287530b9e 0x1c842e3879d0616) (w 0x16bc3118443093e 0x1e9c3c7822f0f2e 0xb414f81c50f1a 0x1e3c15f809d0f2a)) (q (w 0x8ca04ec1530f36 0xc2c47741c5846a 0x14842db80388467 0xafe33586a68073) (w 0x1bf224fc2a90f1d 0x23143098611038a 0x19ae18588be8c47 0x2602390c5af1439))))) (q (q (q (q (w 0xf3c2bc47678092 0x19d616786748f2b 0x1cc23d1c0dd131d 0xfc204ec09d093e) (w 0xf3c259449f8616 0x23aa42fc41b10b3 0x112c4d2487380ba 0x22dc13948798b72)) (q (w 0xf3c20d84aa914b 0xbdc17c891a916f 0x23be31785fa91d7 0x12c247bc5b30fbd) (w 0xccc276491187aa 0x151c30643338aa2 0x24be03c81449237 0x1f7c4b6c5b30ba9))) (q (q (w 0x153423c86129303 0x5040a1800d056a 0x506319845708a6 0x2856006800705e9) (w 0x19c0954a21878a 0x28861e58a20944b 0x281a514c1bb0fdd 0xfd43ef4a05940a)) (q (w 0x55c00b8126940f 0x1a14372401781ae 0x6340318124824f 0x6362a284dc80c7) (w 0x1842372c7f31441 0xd2a15ac2b9056a 0xf420942b98d42 0xcf420b46a18822)))) (q (q (q (w 0x183450486109443 0x28ae43d87de9413 0x16b2516c27d0fbd 0x261420345ad8b86) (w 0x28ae05b8a2a930b 0xd72503c0b7140d 0x2192518c3c70626 0x12ba432c5c30a52)) (q (w 0x2c3724a3388ea 0x17841e583c50dcb 0x18d429485fb096a 0xfa405a4a358fe6) (w 0x28de07580d304be 0x2276382889d0015 0x285251cc4750955 0x1fcc3724a158016))) (q (q (w 0x2852372c38b078a 0x8b42ba4a158fe6 0x28860798a209477 0x22723e2c05f0f89) (w 0x15407983371462 0x235623788d4913b 0xfd24bbc5c312ed 0x11cc50a48a5914a)) (q (w 0x179421d4a3188de 0xf9c3504a3d88e2 0x29064428878947f 0xfa44494a438dd2) (w 0x6e033801a948b 0x15da523c6290ba5 0x13843f74a498786 0x281e17d8a069497)))))) (q (q (q (q (q (w 0xdd2526c54d0ae1 0x17417a4a4f80aa 0xd0c2084a5180a6 0x2524527836094a7) (w 0x293e3f989e3142a 0x29561f3847d0825 0x1fc2527c0f5149e 0x3d43f9895f0366)) (q (w 0x135417a826307d2 0xd841c68337066a 0x173a4afca4f06ca 0xfa45174a4f8c52) (w 0x19c02a82f504c6 0x104a4afc0f512be 0x28545188a2f87ce 0x11945174a57878e))) (q (q (w 0x11141c68887142a 0x8c3ac87df09aa 0x4ac0b880b701ae 0xe9452b87e7025a) (w 0x17c1b28361076e 0x257e07a82f712be 0x1eac52bc2a30ba9 0x16cc0e085c90f22)) (q (w 0x1f7c17a87ef0372 0xfa419e833b09ae 0x104c20b859b0b4a 0x285219ec48101ea) (w 0xcf607a833d14aa 0x28b452ac6290f85 0x13442d2869c94b3 0x189c3e14a5b8a56)))) (q (q (q (w 0x296c2cd869c94bb 0x173c52dca5d0ff2 0x1f7c2d98a590fce 0x4aa19ec0f5067a) (w 0xfa417a84d70046 0x5d434e833f0b36 0x17243f784bb01ea 0x27043d54a5f867a)) (q (w 0xa9c016829f03a6 0x29542eb402d8f86 0x297c3f3802d14c3 0x3d419e85c90fde) (w 0x171c06987ec867b 0x1e443d58a510fdb 0x1f0c2eb82a7053e 0x74c21b4a5f94aa))) (q (q (w 0x294413183e9052a 0x218c34e443781ea 0x1fbc3fc8a310a8e 0x172430b8a5d14b6) (w 0x1f7c2d985d50bae 0x3d421b87910136 0x257c19e8a5f0fce 0x257e2e585d4867b)) (q (w 0x1f7c518c5cb12d9 0x298e1e7836494b7 0x1f8c532c5cb1181 0x1db2533c629067a) (w 0xa1a3b6c4670dce 0xa9c3c881b71456 0x96c2e3876d0ba6 0xbe43148a670f56))))) (q (q (q (q (w 0xcf43f185cb05ee 0x1f8a3b6c7e70f86 0x281a19ec33d12f6 0x74c0fa4a0785ee) (w 0x7240e98a4a9457 0x26c0a981b903ea 0x54e17e82f90baa 0x11343728a4d1429)) (q (w 0x170c2948a3508a6 0x185c3e1861d0ffa 0x188a17eca5d0ff2 0x12a410c85a7092e) (w 0x14a44bb84d509a2 0x18743fe85c30bbe 0x29743fc82fd0f86 0x4b217ec7f30c2e))) (q (q (w 0xbf419e46e580aa 0x12b217ec8f70eda 0xb42eb433d81e2 0x17243f78a5d01ea) (w 0x1752256ca5d04fa 0x1db652a87e70136 0x1e443f785c904fa 0x12b43fc850509ee)) (q (w 0x12b617e87df0b66 0x28b251aca5d1459 0x26c52d4a2d8b96 0x1e445168a550fce) (w 0xbf451a87f90a0a 0xbf625687e30b96 0x1fe404d85050f21 0x12b652a8a5d0fce)))) (q (q (q (w 0x1f9a516c61d0bad 0x4742e7815314aa 0xbec20286c1085e 0x38417c80f50fc6) (w 0x3c407482f511ee 0x54c25685ce82a7 0x172c17e88f71302 0xdfa0a9c0f50fc6)) (q (w 0x17621bfc7f3118a 0x1e44256c7ab0546 0x1e4247bc1b3037a 0x239c3d585d70546) (w 0x21a429685390b8e 0xdfc47b84d509ae 0x15ec0a98a5f0976 0x1f9c52a85c90fde))) (q (q (w 0xbf42e587e3083a 0x239e15387c282a7 0x13ec3c888f78bae 0x10743f38a5502a6) (w 0x172c2e487e30fde 0x16d42e9415385fa 0x18342a68a149303 0x17ec24a8453089a)) (q (w 0x1ff42e185df0a52 0x1f0c313861d0ff2 0x28d630b8a550fce 0x170c2ef852911dd) (w 0x1f7c51a827c91df 0x28a20a9c15305fa 0x173a17ec1c903a6 0x28d62d88a298c4a))))))))) (q (q (q (q (q (q (q (q (w 0x16c42e58a550b9d 0x29360a987eb1497 0x1f0a52dc5b50bb1 0x299e2eb8a5f853e) (w 0x175c2e4802d0fdd 0x16c452a80f50b9e 0x74c50e87ee805b 0x29a62d888f70f22)) (q (w 0xa5412d8a670f55 0x3d4533ca5514d2 0x54c3f58a4d0fc6 0x29a630e87c2949b) (w 0x29ae3e1829f0bae 0x2314229853b0bf5 0x166c1f3898b142a 0x5d423a86310676))) (q (q (w 0x3d420e85df0d3a 0x172c2e487e30fde 0x285652687e70fe6 0x285452fca5f0ba9) (w 0x1fac2d88a6b0ffa 0x50415d4a1582a6 0x27cc462887708e2 0x1afc4f0814f13e2)) (q (w 0x1fe42e285df0dce 0x185c5348a5d0ffa 0x96c52687e70fe6 0xa520a0ca150f56) (w 0x1fbc07a8a6983a6 0x96c2e585c90fc6 0x173a50aca150f56 0x5040a987eb0b62)))) (q (q (q (w 0x175a0a9c791142a 0x1f9c0a98a158136 0x21420a0c141149a 0x94095415381ea) (w 0x10dc0354851803a 0x4ac0948353032e 0x3d442882f51292 0xfa434e406b8282)) (q (w 0xbf617c82fc886f 0xa5c13082350411 0x1fcc0e981b3052a 0xdfc0de84ac9293) (w 0x1f7452a87df0b66 0x8641bf44ad8282 0x1f0c30e87fd1136 0x12b43f38a150c2e))) (q (q (w 0x5043ee84cf099a 0x1ff4434837e895b 0x285425d87c30c3a 0x12b40a087dd06ff) (w 0x12b453087e6895b 0x29440fa44ad91ce 0x13bc14a894904c6 0x1f74256879103a6)) (q (w 0x1e42256c4bb0282 0x740138a2b06fe 0x23da1bfc141095a 0x1e441bf87e714aa) (w 0x12b400e80271456 0x239c4af437f8282 0x1e441bf80f50fc6 0x12b400e80271456))))) (q (q (q (q (w 0xdfe3ef85b30282 0x12b612d85c7050d 0x1f7c2d9876d0b9d 0x34c14344cd8b92) (w 0x4b2267c5c7036e 0x16cc52f476d80ce 0x1eac2e488e78fbe 0x13343c88263099e)) (q (w 0x23de17a837f0fde 0x9c2568a5f0f55 0x1f7c2d98141004a 0x25261bf87ef0b92) (w 0xa5c0fa81b31189 0x1f7447b81d100a6 0x1fbc26687911292 0xdfe0a087f306fe))) (q (q (w 0x1fe43f78a5d0105 0xdfc3ef850509f6 0x96c50382868fe7 0xa8c34d87ab110a) (w 0x28543f385d711d6 0x13dc3ed87f914ba 0x1e4426687ef09f2 0xdfc26484cb0fe6)) (q (w 0xdfe3ef85b30282 0x214420e8a670fcd 0x1fac0a08347063e 0x172c3f180f506fe) (w 0xb40ba87e68993 0x13243ed841f066a 0x17243f187ef01ea 0x13261bf87eb0b96)))) (q (q (q (w 0xdfc3f5841f0059 0xb452587e2805b 0xa1a016c37f0fd6 0x1eac3fe825b0b8a) (w 0x1d641fa80cb10f2 0x4bc35e8193110a 0x247400e8025080a 0x3c407487dd0fc6)) (q (w 0xbec17c80e101ea 0x1f7c2d9814105ee 0xb43f384210992 0x6e00d812a8997) (w 0x21ec23286310955 0x1f8a17bc2f705f2 0x34c17a82f702a6 0x1f7c2e2801b016e))) (q (q (w 0x21441908389071e 0xb43f384210996 0x6e12d814106fe 0x1f0c016c61d0b9d) (w 0x1ff426487df0b66 0x1324473401b8036 0x6e00d81538f56 0x221448588790ff9)) (q (w 0xa7c35e87910f56 0x1d643e18405054e 0x3840c987e312be 0xbe4428812f00d6) (w 0x13243ef85b305f6 0xc7c012801d0006 0x1ae0a0837f0036 0xa543ac8a4305f9)))))) (q (q (q (q (q (w 0x1fac3ef811b0326 0xa1c2e287fd00d6 0xc7c012870d04b6 0xbd60a0837f0036) (w 0x51435e8a410eb1 0x49407080ed080a 0x13243ef82fb05f2 0x84012801d000a)) (q (w 0xc6c1c78373063e 0x860a0837f0036 0x1f0c3c8861d1429 0x17143fe802105ea) (w 0x94386825b050e 0x5041bf801b063e 0x54c035841d0fc6 0x1f9c2648a588037))) (q (q (w 0x11e44ee401b8036 0x1ae0db84ac8043 0x175a0a0c2ab0bad 0x1840fa41458552) (w 0x102c14a41538a02 0xdbc1e28a1285eb 0x3438042f78c66 0xbf640a800b000e)) (q (w 0xb2416c82af0521 0xdfe12d82810426 0x105c209833f1421 0x6dc12e82828713) (w 0x1d5c45787a88993 0x70a265c0c3018e 0xb4c3ab4027804e 0x138411381ca8387)))) (q (q (q (w 0x12ec44541cb89ba 0x13362d88940844f 0x138605f80cd0c89 0x175a385c4430e15) (w 0x3439c470d853e 0x1d663a480070016 0x1e4622683e711a9 0x1f6e2d08631129d)) (q (w 0x1f761e083c70015 0xa943efc5b50ba9 0x88415782088fc7 0x28023f3c5ff0bf6) (w 0x7ba3f5c847000e 0x2862011c0230032 0x36c32d47ef87ce 0x3d420e84168fe7))) (q (q (w 0x89e27d82268ff3 0x8de11b83b30aad 0x23e23fec0f50efd 0x21fc200485187be) (w 0x263a200c329026a 0x3a4352887981b6 0x7ba43dc25b01e2 0x3d420a487f8426)) (q (w 0x239e08088a691ab 0x196c0f488c50521 0x7a612d8787050e 0x1874475c2a70bad) (w 0x23e623a87f891ef 0x1dcc2808a1d0f09 0x23de30e85af11ee 0xa5406d81d10d49))))) (q (q (q (q (w 0x96c43d806b099e 0xa542e587fc899f 0x1e2428581d3099a 0x17243c247fd8f06) (w 0x133c3fe85cf09fe 0x23dc30e85af04b6 0x67418584c28ffb 0xaa42ec48f78346)) (q (w 0x16bc3fe872f1293 0xa9c2ec47fd8c3a 0x16bc30e87fd0ee6 0x1ff630d83a08bb3) (w 0x25222ecc5d90eed 0x1df42d987770c52 0x74407882949293 0x34c06d86a513bb))) (q (q (w 0x1e2c2e2825b03d2 0x252439781e98bb2 0x27844bb89589403 0x1e1c317814f0d7e) (w 0x25662ef85c504b6 0xa540de81d90a19 0x34c35280f107ca 0x1e1c4b582850506)) (q (w 0x1e2c4ac85c504b6 0x75c28649e18bb2 0xf94462887b0522 0x25644f082d111ea) (w 0x1e2c12d87870e5e 0x1e224f0ca010bb2 0x17643c58959133e 0x278450087730556)))) (q (q (q (w 0x278631385d692b3 0x1dfc3c4847513e1 0x17542eb85cb0c4e 0x1e2c3c3877d0b66) (w 0x1ddc4ac87810bb2 0x280606d890a8bb3 0x281e07880e90d49 0x26c39781e90ee5)) (q (w 0x1e043bb85d90552 0x18741d041e992b2 0x1df43c587770bb3 0x3d4503877f1402) (w 0x7e4033877a92b3 0x187422582130e26 0x1e2c3bb875105b2 0x171415e82c9055e))) (q (q (w 0x1e1c14382810efa 0x2564429822f03d2 0x133e267878304b6 0x1e1c26781af07c9) (w 0x36c35244cf92b2 0xa540e884cf01a6 0xada267c25b12b2 0x6bc0db8209097a)) (q (w 0x28b213fc78704fe 0x1e2c3bb82b78552 0xaa44a647138b8a 0xa0c168878b0eee) (w 0x9fc17082090e26 0x1e1c056877d0b66 0x214c11784cf0e5e 0xa540e987850b92))))))) (q (q (q (q (q (q (w 0x1c4c4b5427f84b6 0x7e417082090426 0x9fc35281b50032 0xa54117885303a2) (w 0x1cbc0f4825b0f0e 0x640fa427f899e 0x6bc4624713836a 0x1c4c352803703ea)) (q (w 0x29c0f48787051e 0x256630e878a8e27 0x1724503c2a90ba9 0x1df42d987771423) (w 0x1c4c14881d30f0a 0x133c397825b04fe 0x1df42ec878a84ff 0x3dc07e86a51216))) (q (q (w 0x3de13f825b1106 0x1e1c47a894d0f15 0x9fc03587830b62 0x133c39785cb0552) (w 0x744057810281fb 0x82414882bb0207 0x165c0d783e5118a 0x1e1c07e82850502)) (q (w 0x3dc1fd827f04b6 0x3de12d839d099e 0x8b435281b503e1 0x734117829101f6) (w 0x3f612d88e703d2 0x6d4485837f03e1 0x1e1c14a80fb0d4a 0x96c473827f03d2)))) (q (q (q (w 0x26dc3c140fd81fa 0x133c39782a900d6 0x3f40e987850b92 0x1ddc13f80f70efe) (w 0x1ddc15385d481ef 0x21ec3c185b10b96 0x8bc39780f50efe 0x183a07ec0f70ee6)) (q (w 0x1e2a0f4c5cb12f2 0x175c30b861d0d7e 0x1dcc12d87770556 0x257207ec0fd01ee) (w 0x16cc3be427f83ae 0x1e021cec5d506ff 0xdfc2e944cf88ea 0x1dcc153877686ff))) (q (q (w 0x1bf42d540f781ee 0x1c4e2e484de8d7f 0x1e1207bc0f70bad 0x67c19183350376) (w 0x125e24b812890f7 0x1e1c47a89590eed 0x1a9207ec0f701fa 0x11e43f2800d000e)) (q (w 0x21dc4f88453089a 0x189c3c0878b0f12 0x3dc3c386290c3a 0x1a9207bc77701fa) (w 0x1c07ec00b001a 0x1f960de88688d4b 0xc720fdc4bb03f5 0x13943c2494d8722))))) (q (q (q (q (w 0x173a272c5450a8e 0x14c09249598c36 0x1534524495d81e2 0x285613082909427) (w 0x1dda50cc29f0eed 0x28643ba4a418c52 0x10844514a4381ee 0x2926521896c9147)) (q (w 0xe561ca82230a7d 0x1a52498c4211261 0x115c2ff48bd917a 0x9c406582bd0ea2) (w 0x17040ce81a104ea 0x12d2525c0f70eea 0x29243be4a4d874e 0x64c5194a498b96))) (q (q (w 0x1dfc314878108ae 0x5c07e4a339492 0x1e1c22b819308de 0x175a00bca490efe) (w 0x9d406587511466 0x1df40ce81a10b6a 0x3f63bb80f70eea 0x23da352c7870d49)) (q (w 0x23de07b87750b6a 0x29243bf887b11a9 0x234437088f70ef6 0x166c07e867d0d02) (w 0x28643be85c30f06 0x223207ec0f70eea 0x3ac52246818976 0x1e0e31387768ef7)))) (q (q (q (w 0x261400b487b8bae 0x104c22b819308e6 0x292c06585a10ea2 0x9d4524877f0efa) (w 0x16d40ce8271057a 0x5e0d080f70eea 0x1dd43c48a1910f5 0x290c1bf427181ee)) (q (w 0x1f9c1c586a48efb 0x11f448682e70902 0x151c4dd89d50c1a 0x1e1c2e487850bbe) (w 0x1392352ca490efe 0x19f4191860d11a2 0x177c00b817508ea 0x1a943be8a410f02))) (q (q (w 0x29243bf81a3033e 0x3d41388a4301fa 0x1e0200bca490efe 0x5c20e80fd9482) (w 0x1dda00bca490efe 0x5c07b87750e1a 0x13961528980802f 0x1cbc352c2a50bad)) (q (w 0x1df607b8775002e 0x23141668531080d 0x115c23a89ad05ce 0x1e1e524877f0f0e) (w 0x3f243dc5c90fc5 0x1df43c187890f0e 0x151c389878481fb 0x60417887830f12)))))) (q (q (q (q (q (w 0xb6c2a287770582 0x67c23a898b0c1a 0x1a3433e88d10346 0x1d4406082750cfe) (w 0x5c39782a501fa 0x3dc3ba81a10b6a 0x177c524877f033a 0x3044a487808183)) (q (w 0x224a00bc0170e5e 0xb6c4c540c1883e 0x17244d5878481fb 0x676521839d04e2) (w 0x67e0cb83d50965 0x1dcc52082a30bad 0x1e1423a84ff0f02 0x1dd4524877f0b92))) (q (q (w 0x674138801701ee 0x2864520878b06fe 0x67426780f70eea 0x5e524877f0f16) (w 0x187407b870d0ee9 0x151c1a14017802e 0x6763f78a3f0c1a 0x1dd200bc0170eed)) (q (w 0x5c30b80f714b6 0x5e07b87751432 0x26ea00dc01b0e6d 0x107c3bd40f78c5e) (w 0x68e319893a8343 0x1f12138c5c70ce9 0x171c26442f18842 0xe7627d868086ff)))) (q (q (q (w 0x752052c0bb0149 0x107c44e40bb8bbe 0xbde1bc82f683ab 0x71a264c6270e19) (w 0x170446b41c78006 0x19d62dc89ae899f 0x287a2f6c5af0bd9 0x172c332457f8afe)) (q (w 0x19fe2e289f28ccb 0x1fd22fac5b70be9 0xa9c04e46818b66 0x1c4e2de88508d1b) (w 0x19d20e3c057038d 0x945014675888e 0x1fec2e9472f86c2 0x1d462e48a568e6f))) (q (q (w 0xca426e899507fd 0x1dce37486bd0b2e 0xe56203839502ad 0x165c2a884790c19) (w 0x1dde47d83ee8eeb 0x58a3bdc3df0616 0x18c44764163802e 0x1dfe31989108efb)) (q (w 0x130a3c0c4570ead 0x49e2df8275024e 0x12bc25883cf084d 0x109e06d875a84eb) (w 0x16fe25c832909b9 0x16aa3c1c8371399 0xb4420347858bbe 0x1b9c3b847878a62))))) (q (q (q (q (w 0x7d23b8c7c10e9a 0x37a3c4c05303a2 0x11b23c5c0090006 0x106232ac6550d92) (w 0x10fc1f746c987ce 0x5c322816306da 0x18e432b80ce8f8b 0x34c09440cf802e)) (q (w 0x60c3a7463981d6 0x5fc38e46578e3e 0x251232bc65702f2 0x1c7e27a871d8a32) (w 0x12ba3a7c59d14d1 0x11d420c4837949a 0xf2c22a84b090a3 0xf0423c84b0911b))) (q (q (w 0xdc01d84169127 0x227619a89468077 0x108404d876d0139 0x23de31889a691af) (w 0x1fa447dc5370bf5 0x1c600b80709223 0xf8a000c0170001 0x5c32243e3802e)) (q (w 0x18fe00b863e8c8b 0x1382321c0170c85 0x7440fb4017802e 0x13e40fd44e180a6) (w 0x27c050816083f7 0xc2c34886e8813f 0x2862e684b90b7e 0x1e4a0b0c4b90cd5)))) (q (q (q (w 0x20bc00680070016 0x14bc1e485708b9b 0x24ee322836c8cd7 0x25161f480fb0825) (w 0x23724a3c6290e19 0x1ac404e48dd8b46 0x88c11081568d63 0x6fe0df84d49293)) (q (w 0xa5c3f881cd11fd 0x2616462861491ff 0x265631386190fb1 0xa524d7c47513f9) (w 0x17244ac49bb81ea 0x29c09749cd8b66 0x3c435149f3825a 0x18941d04a0381d2))) (q (q (w 0x287e2cd84189433 0x2872519c4031095 0xc72520c6190b62 0x16bc4a04a43804a) (w 0x29261948348948b 0x1342525c5b31029 0x1a8a013c4d3004e 0x272526c0d301b6)) (q (w 0xb744174a518136 0x295e469841294ab 0x173a52cc1450e91 0x11d430a4a5b8c4e) (w 0x205252ec5190a3a 0x16741484a5f9462 0x294e3508a5294c3 0x299e4d78a5f1045)))))))) (q (q (q (q (q (q (q (w 0x5d2535c03f0685 0x31c2674a6d81ea 0x248c1a4429d853a 0x12542fd44cf8982) (w 0x1c3e38786949247 0x8342604a6f8be6 0xadc3ea420d8986 0xff40e542b78e92)) (q (w 0xc625c85c90062 0x6a60d4830f0985 0xadc425862f108d 0x1f541548a66856f) (w 0xaa452a8749056e 0x1f5215bc7490faa 0x18c44d7430f94b2 0x211e1528a308e93))) (q (q (w 0xadc18786270fa9 0x27f41748486856f 0xde428c851d0c1e 0x18c4306430f86fa) (w 0x1a8a1bcc5190a3a 0xadc09686fb0076 0xd641a984d486fb 0x4b40298a4c86a7)) (q (w 0x138a1acc2b70252 0x248c3be44878392 0x146428e85c50c62 0x24dc24b44e38a2e) (w 0x17ec15b825b06f2 0x18c428e85170b8a 0xa040c982d886f3 0x4be02e81b5025e)))) (q (q (q (w 0x212c24bc5b30059 0x1f542e584e3102a 0xb640f3828089c7 0x74452683790256) (w 0x80c1ac82950326 0xb6612d82b7040e 0x280c50080db025d 0x297c52884e305b2)) (q (w 0x20bc15b82070406 0xedc3bb412f87f6 0x1f5414f8a5e8407 0x24d2097c12f0f7a) (w 0xdf4526859b0326 0x3d44a2887d0826 0xadc20e8a6d04b6 0x81e52e84750e92))) (q (q (w 0x1ef216cc9d3135d 0x1f5416c829f040e 0x4be417812f1046 0x175a103c9470f79) (w 0xc3c30b82d98d1a 0x1f54097848907f6 0xde63fd85ce86b3 0x280c2d589270fda)) (q (w 0x146c28e8a010b8a 0xfec18786170b96 0x96c15b812f0912 0xc3c30b85cb1466) (w 0xd64097848907f6 0x81e09787d5040e 0x20fa187c5af12b1 0x175c3468a69143a))))) (q (q (q (q (w 0x292c097862904b6 0x81c41182b701ea 0x1ef44a3812e840f 0x2892097c7d5040e) (w 0x107c3b64207883e 0xd662d48418856f 0x262a1bec47b11ed 0xf3c21244e38c62)) (q (w 0x269a28bc36106be 0x1b5c418876f08f6 0x9d223dc6170c4e 0x1a3451842758c66) (w 0x1f341be876a8a33 0x113c22a899c8a37 0x1a8e235851a8a3b 0x28c237dc2ab1461))) (q (q (w 0x1bee37d8749813a 0x1ed23b7c51b0fb1 0x1dde3b487c106fa 0x1c005800d0f59) (w 0x1f6437f83e48f7b 0x4bc1f247d5825e 0x7e167801e902b 0x208e29485030af1)) (q (w 0x2192417c0d91185 0x1f043db87bf0c62 0x20bc3ab483f8f6a 0x212e3d487350fb2) (w 0x1f643eb89eb07c9 0x2642461c7a9025e 0x76427848f7825e 0x1104224893a9247)))) (q (q (q (w 0xa8c51844418192 0x24d609789d4924f 0x1a9a462c12f1189 0x1f3221fc447087e) (w 0x27043d447818f02 0x28c404d87cc926f 0x21943eb45198a32 0x25aa432c7d90f9e)) (q (w 0x1d6c12d814f0b8a 0x4bc3d487350fb2 0x1bec50c89c71186 0x28c434689270a32) (w 0x20c228cc5190ffa 0x2162461c6310c5e 0x18c43e648598842 0x1f1c4668858924f))) (q (q (w 0x264639a87570f9a 0x1e4a245c48b0b9d 0x27c442249a781e2 0x1ed431a87be935f) (w 0x2756078870693a7 0x263c32d83e501d2 0x1d3441d85c704b6 0x1ef21f2c12f0f82)) (q (w 0x1efc22684530042 0x4bc3da8631107e 0x263e09789ae8f7b 0x1daa220c0bd0881) (w 0x154c3be49af8dce 0x1342501c8f513fb 0x280c3e84a1989ee 0x280e09785c51142)))))) (q (q (q (q (q (w 0x1df42a385510fd5 0x286625d8a18944b 0x1ee437987bf0b86 0x4bc10446f38f6e) (w 0x218609788608413 0xb22166c12f0599 0x4bc47842c9825e 0x150e097854291e3)) (q (w 0x23d2459c12f1165 0x4bc17148f5825e 0x53e097814e85c7 0x9623f8c12f0fe1) (w 0x4bc0034259825e 0x2e097800a800f 0x27c2006c12f0019 0x4bc33f49f1825e))) (q (q (w 0x27de09789f68cff 0x188a4f1c12f13c5 0x4bc0ea4623825e 0x1f9e09787e683ab) (w 0x26123eec12f0fb9 0x4bc48c4985825e 0x4be09788fe9233 0x256228cc1dd0a31)) (q (w 0x3a44d348ff8b66 0x1dfe3bf87229467 0x4a4021834d1131 0x1c3d6434d824a) (w 0x8f611e85609497 0xb242b0c1c51309 0xa1c1408597059e 0x1ed43af825b01b2)))) (q (q (q (w 0x26443eb4a4d8e82 0x295606987029323 0xa144c281c511e9 0x171412d85df0cb6) (w 0x2976462861094b3 0x297e31885df0dfe 0x299e39987410e9a 0x1de2536c00d0e0d)) (q (w 0x2894003800d0016 0x1cc2538c44d08a6 0x173a37dc5190df6 0x1cc62e585b313b2) (w 0x1b0c20281071461 0xe7c1d188710dda 0xfbc4d2830d0caa 0x172c2d983df07e6))) (q (q (w 0x148c292862c820f 0xbe432a830d0982 0x19c438c8031080a 0xf7c23686cb0d26) (w 0x12e428c85cb0b66 0xe7c1d188708063 0x234437085cf0062 0x41c35786b50c02)) (q (w 0xa42018c5cb0b66 0x1dac496825b05d2 0xc4083c5190fa2 0x27dc45586228063) (w 0x1dac3eb875704b6 0x283217cc0b70186 0xba414886130392 0x234432682570ed6))))) (q (q (q (q (w 0x185c17c83f30d5e 0x172c2d983df0b9e 0x26542e742f98972 0x172c2d982f9061b) (w 0x1194018842d020e 0xc639886fb0e6a 0x2dc061891f0501 0x7c42a28960820f)) (q (w 0x1f1c1e785090aee 0x23442e584b910ce 0xf7c2d983f30d5e 0xe7e27f89d085f3) (w 0xbe43e8842d83a6 0x1abc30084050646 0x6bc126810707e6 0x1f5c319862303fe))) (q (q (w 0x96c2e585b307be 0x38c3e6830d020f 0x11942e585b30e6a 0xc601884670df6) (w 0x1ea4071c7e30e69 0xc62e5803105f3 0x25e2186c5190e91 0x1f62236c5cb0b66)) (q (w 0x16fc3e845258ffa 0x184c326c5450a8e 0x185c3eb865585d2 0x1abc46885cf1282) (w 0x172c2d983df0d2a 0x19c449887c68ce3 0x14643c78465016e 0x19c63b587cd031e)))) (q (q (q (w 0x1f5c42c86550f8d 0x1abc30b899511a2 0x63c33883f30742 0x1f643b585250f9a) (w 0x11942e585b307be 0x142453145258062 0x2264183865580ce 0x1f3434a83ef0f8e)) (q (w 0x4ac19189328ce3 0x1a4e21080670fee 0x1a4c3e3864d0c19 0x19c4357860111a2) (w 0x250405d87d70c66 0x1e3c2e585b307be 0x1b2e28c87cd0fb2 0xf3c53189930955))) (q (q (w 0x74449b47318a12 0x36c08987030e93 0x1e3c46686cb01a6 0x196a365c2650a32) (w 0x96c462860d0b2e 0x1abc468864d0c26 0x1f5c3e386330ce2 0x16cc1ef89411262)) (q (w 0x14643e6878f0b96 0x1d26078874890b3 0x24ce06980db0e06 0x1e3c13286cb10b2) (w 0x1f42365c7d90a32 0x130c25b84b912d2 0x28c44a0826d0fae 0x242434a86b50dc2))))))) (q (q (q (q (q (q (w 0x172c2d983df0f8e 0x24c428c878f097e 0x2dc0658757119a 0x21663e685190f1e) (w 0x226403387310d25 0x1652349c7cd0f8e 0x1f4425c816104ce 0x18342cf85db12d2)) (q (w 0x1f5c51886930c9a 0x185c4ca860111a2 0xfcc1d086af1192 0x1f6436587a910b2) (w 0xc429284670f1e 0x172c2d983df097e 0x292a018c4650a32 0x13520b0c00d0016))) (q (q (w 0x99e28281b30a5a 0x149607682e9025d 0x5ba2cac8c50d65 0xba444180630112) (w 0x1f1a031c95d01da 0x1e542bc80430406 0x934296830703f2 0x14142ca81b304ce)) (q (w 0x185c4ca87cd0fae 0x1f643e783a10ffa 0x16cc1ef80310f1e 0x26ca018c4650a32) (w 0x119c23283a10c2e 0x245c0d786228113 0x224493825b029e 0x11942e582f90b8a)))) (q (q (q (w 0x3b601885190f1e 0x1bba044c0890061 0x2dc0b7c5c5029e 0x1df42b183948407) (w 0x177c2ff84070b86 0xb5452e43958962 0x1d5c3c088cd072a 0x2dc10187a90196)) (q (w 0x119e3e685df08ca 0x14643c7893302dd 0x11ac03845db84ca 0x534392876b00e6) (w 0x1f0c0b88197031e 0x22449385da80e3 0x7ba2edc03101da 0x273c3e381c900ce))) (q (q (w 0x1f3c2a887d10142 0x14dc10e8217133a 0x1f9c44d844d08a6 0x177c28c878f07be) (w 0x7ba326c2350a8a 0x2264033812b051e 0x8ec03846938f8e 0xef4262855f04d2)) (q (w 0x85c3eb86930616 0x1d5c28f8531043a 0x1f340cb8725119a 0x44291893a898b) (w 0x29418383210982 0xff4197806706ba 0x28443884b90f8e 0x841d687d10fae))))) (q (q (q (q (w 0x128c253899d0eea 0x16cc1ef844d08a6 0x14643c787c30b96 0x1df42a2846911a2) (w 0xc862e187cf08ca 0x12ac28583c10aad 0x44c09081f914d2 0x87410b84c5023e)) (q (w 0x1d5c19084070a62 0x198c28c878f119a 0x1ad437c86e10d72 0x167411a85450d46) (w 0x231432685c30f9e 0x11943be85df0c22 0xfcc35788d11462 0x1f341ef85b308ce))) (q (q (w 0xa4229831a823f 0x7bc10b8215080e 0x29a43ad805d0362 0x1f1c05087d1125a) (w 0x14643c783df1262 0x29a42ab41218f9e 0x101c1d48563022e 0x226218dc4b1095e)) (q (w 0xea43e884b30142 0x1134229899d0eea 0x1f3c08f81210636 0x1e3c326859d0b86) (w 0x28c435788d10a32 0x1f343be82350a8a 0x11942ef8611118a 0x16cc1ef846707e6)))) (q (q (q (w 0xd411d8228823f 0xdb438c86450c5a 0x1bc03984050cf2 0x1c94040815d0266) (w 0x65c038814b029a 0x198c3e687c302e2 0x24b40f7403588d2 0x2843bd87d10086)) (q (w 0x17ec1db85c30f9e 0x1e3c2d983df0962 0xef41a640718a32 0x219c194872501c2) (w 0xecc3eb87d10132 0x267401083a90aa2 0x1a4c038844d08a6 0x1ad449285190f1e))) (q (q (w 0x15142ef86111462 0x16cc1ef83f30efa 0x1c444c40818f9a 0x7ba038c7cd095e) (w 0x22640918329090e 0xea42a884b30fa2 0x1c42268453133a 0x8643ab80350102)) (q (w 0xb541098221043e 0xb6c462811f057a 0x1a8c3be86110a8a 0x28c42ed87a90a36) (w 0x1ae4357860111a2 0xf7c23383f30742 0x17ac23285cb0b66 0x3b42ef85190f1e)))))) (q (q (q (w 0x2243e68031124e 0xa440b381028063 0x4bc10482610576 0x1c631483a0806b) (w 0x2c53640818062 0x17640184089800e 0x1c1c16488548133 0xaa451840ed839a)) (q (w 0x155a08fc0310207 0x18cc0e2836f03a6 0x188c4c2807d0522 0xa4140821f118a) (w 0x3a405d8707036a 0xcf409581970326 0x19c210825b1262 0x185c39886d68243))) (w 0x108403381210742 0x14643d383070dee 0xca421688428243 0x1338646))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(11,15089819494550180372486),(13,548888),(15,564567155512712779746717704340),(16,1153060609002840271),(17,792726454291046533),(19,604186074354943536044875022504),(22,68727396532289),(24,3911137636174399184960),(26,5071132296680644939931974741794968),(28,13023977845518307729500),(29,999917878961578119),(40,761188611106349120),(49,8191115565035668316308),(53,125906229469332),(56,53332153114689),(64,3911146645023256928341),(65,8590778453),(68,1135026966690889852),(76,4612163452220866224213),(77,15099961385),(78,11274756136),(79,86441664369572614550757395),(80,2231320102578363596560092187009077),(82,124824616379946375282081811),(84,837758051981418645),(93,138000857268372),(96,8523364151435908554902),(103,163423802254450952530827460612),(113,83570803081269),(118,623976489928920904892375154812),(123,139104396042430),(126,140754468716607),(129,47834460594201),(131,2509136035653732305964160110537842331647942678),(134,12138101729434332725256),(143,3911137636174399184921),(144,343042513418277702182066516765340630294593),(147,250093509127236798688449036308),(151,104465148747926),(152,92367634571304),(153,76171218727541678595973191),(154,13208332683068834390054),(156,29050534432369215519751869764128434144891308785682),(160,8590270489),(162,8590467097),(167,140754468446389),(169,8523301078498788278405),(173,68727060750421),(176,981897982156111924),(177,247610980104290664207699984388),(183,140754468380820),(186,1013428677844189334),(198,13208945181965079560262),(206,5192915901400442291225160788328648),(207,77380144799411771630887057),(208,1040449724912705683),(209,1085491220020134095),(212,107598678045244541303595013),(214,10773132750418941878276),(221,1612345298226036774),(223,8707908163811694452869),(225,1139514621720789020),(227,8523422693281852891271),(229,886453928529969478109954899974),(234,8449622213886123122823),(239,1080932637965451328),(244,1126030761477963863),(253,1071983720276877513),(254,114852675792889672457035836),(257,140754468380693),(259,7933005268139210096788),(260,12483674284),(262,7221260810945512785523048309915652),(275,127008962560169),(279,12148138134),(281,102762421323924269040902169),(283,131957436235919),(286,111225898279994890608189481),(287,9003029036947452944562),(297,111225787599526599590420497),(298,72544109227327558272549000),(300,132506654679176),(307,1085493417432424617),(311,11363464596172608667668),(312,125906229502109),(314,72846082666534654992187544),(315,128150748948012475185659933),(316,1153060608666992819),(318,8590901333),(319,1071984270167023791),(320,103366241058964),(325,99517413433477),(334,126033652947598134902956057),(345,129661574212671980068962324),(346,140752388055195),(347,7933005268139679883414),(348,1932084377014534152),(351,10810269458237556883522),(356,103915996954781),(358,139100905914525),(364,11275337793),(366,6510092344),(369,1153043562075881631),(376,8892362091551219982469),(378,977399329995505830),(379,9298244508218461790415),(380,98966248013888),(382,119860593524820),(383,108311694327940),(384,109411205955716),(385,116008275722372),(386,124804368744580),(388,13134644785966536564809),(390,11275001941),(391,8389574753),(392,11953940561512800755716),(397,23386847566909392632124665875771310544878067458197),(398,112163609419908),(399,125357748953220),(409,1044962122311262409),(416,963883583378350214),(417,1035941177416278150),(418,1035945575865442438),(425,8707894637619850805385),(428,999917328065257622),(438,15053020595190753755202),(440,112709740839044),(442,113809252466820),(444,15301869686),(445,120406322233476),(446,16980385951),(447,1031427681311695017),(452,8523395679932774531204),(458,5192923324204974729536496257441940),(461,13208400238163494838351),(462,1040457422434017449),(463,1085494517078237350),(464,8590647381),(496,73753367372096930460377261),(497,262468981064678267941168398340),(498,9297825614070897082392),(501,119861130453138),(504,1531274456545656852),(507,12101519022649973981192),(508,104464947265671),(512,31133566520765789206003734),(513,8590958710),(515,1153060608667254972),(519,122608969900183),(531,815235655328243776),(535,3481959),(539,1013428677843796115),(543,119688268305299409180672066),(544,262471398990104467994314973190),(559,138553499295900),(561,77379554490087314904653984),(566,17247690837),(571,8302007728899599098006),(573,1080934835511894046),(581,531488534214467677),(587,68727396278337),(588,12544348966810663952413),(591,12544240884268099248148),(596,76473782561672966145056988),(598,125906229428372),(606,15436906723),(612,7583834165),(613,633901773896568201549988438037),(614,68727396507749),(615,287234733838021518402490253380),(618,1062977070777794724),(620,1071984270166614182),(624,1044931881915850887),(625,139103322226878),(626,70376663457817),(628,999917878962176153),(648,307042983687519092713074475052),(651,596757224529202736931106128008),(652,5839167529),(654,1013431426018943040),(658,94569342689433),(659,13429788193594314162220),(670,13208400242012121243686),(671,1080994217999302828),(672,1135039063399170220),(673,633901471333153050184327495884),(683,1080995317645164718),(688,1126021964580118700),(703,1048659),(704,139104663273524),(714,140753663410348),(726,9445872513900143747292),(735,108203214782563297228677193),(742,1008926177124515936),(747,1048632),(748,68725315903553),(750,122609975427102),(756,9003029041897000100018),(758,1535797850066878524),(762,940942028977764203123356237884),(768,3383639),(770,3416445),(784,316950433268979310536967094332),(785,140752387981484),(796,7969961813278951940243),(797,130869356172006858332340249),(798,14352044320389790793794),(799,1787965337157812228),(800,8412616116498780954676),(801,1823994134176776196),(802,1842008532686258180),(803,9924825742699498405954),(804,1878051627853185044),(805,11843386218203490943024),(807,126035128889805808591347780),(809,3547409),(810,72846082639502610659614873),(811,711654512695975969),(813,1098977826827509908),(815,2941269),(816,1071984270167023814),(817,3547421),(818,3468402264857574031380),(820,3547423),(821,77380587593335931865243849),(824,462824065433955398632589764829383175585856),(826,1878069770868924493),(827,139100838862996),(828,122407650373614628820762655),(831,77380587633869974691815598),(832,64876890824757),(834,3547445),(838,11274821689),(840,1032472521756897108152470151221),(842,12544240884268099321929),(846,1013428677844287638),(847,6896583820305423996690734640431124),(848,999917878962176135),(849,9334484899093902123072),(850,8590368793),(851,14610298737421724516418),(852,80273342496875),(853,756685010740740136),(856,98967322034233),(857,1153054010657718444),(859,9298194926832661831741),(861,160630060596891669320068071977207424327702),(863,9003029036946714640556),(865,3514711),(867,77380144799408473029337248),(868,999919528229519510),(870,1026900988382969956),(871,900800198816596040),(874,2596428234245248338204961542815776),(875,138554572283969),(876,255046176938135870873455444041),(877,1020101584840976847032262623268),(878,139100368904339),(879,3449189),(880,3481957),(882,7969898751338826875015),(883,12148007065),(885,1071983720075149383),(887,134153036538004),(889,626456903884949910397247062068),(891,9298185943824139460677),(892,3481969),(893,92369177993301),(894,16845750444),(895,1139534415548293293),(896,80273342496852),(897,80273342496832),(898,1013428127551529110),(899,1134987379439861884),(900,1080944183911415920),(901,1032480683002443306715641839676),(902,8590467125),(903,14056873898312282554441),(905,31133566489239492302766102),(906,963850593599782998),(910,131407143190700),(911,8523413684433733386406),(912,8590958695),(919,70126110225834137407889544),(923,125352916467768),(924,684627416702812184),(932,761192458725359668),(935,134705677934742),(936,63778587058217),(940,981897982155882520),(941,84122774044736),(947,12101573059248096747537),(950,7969898756287098986646),(951,68176163897374),(952,1134975279308193816),(953,8438116294470269357984880819585097),(955,810716109090488350),(956,1035908187637710950),(958,139104194666718),(959,596755109204251875004301869072),(960,1139532208202579996),(961,1026940575633997924),(962,1139544861311647922),(963,9445872508950931742893),(964,1044928033289609351),(965,98966516703367),(968,1139534415481462938),(969,1008886589873487968),(970,77380144848956865694474416),(977,1031423832416821381),(982,810728206269186100),(990,76471199476999763895517236),(994,254429624301692745535370697258088378467820620463783940),(1002,8302025724603189395520),(1005,1139534414944387231),(1006,1013429776953188487),(1007,7919304757),(1008,77380144857964065217847501),(1009,7919280153),(1010,9335097462319832539309),(1011,77380587633871626241040558),(1012,633901773896676373164203933900),(1013,1080983771162443888),(1014,1031423831812808851),(1015,120411020517574),(1016,11946786966),(1017,9002826357370961207429),(1018,64878971199541),(1019,72846082639502610793832584),(1020,1013431976379072665),(1021,1867893),(1022,68725987008597),(1023,8486403092793753395252),(1034,12148113558),(1041,77380587593330982452273328),(1047,139100368904345),(1051,9445746396616225054880),(1055,66497561465179073204191284),(1059,47834460495897),(1061,558481541655920664),(1063,12618036868861838114889),(1064,1013428127752831126),(1065,12752167062),(1066,846776247090651269),(1067,12618104422856248696854),(1069,9445818463007362384041),(1070,3416421),(1071,77380144799411771564171424),(1072,9445872506202152476822),(1073,140753462083795),(1074,9445723825834549870656),(1076,9335097462319832473764),(1077,13134536697924198768681),(1078,2596457951153752811172501671084112),(1079,1067421288924741716),(1080,13208400242012121243718),(1081,7969754636151019479173),(1082,21270000853023623231395072899421569044),(1083,1139543211641372853),(1084,1031423832416788613),(1085,6912647193),(1086,13356122247),(1087,6973648475517619568776),(1088,11141374102),(1090,3416405),(1091,240188780772708476631948460052),(1092,1049393693591076904),(1093,1044962122311188649),(1094,77380144799411770892746909),(1095,8338387735762541477928),(1096,68309917077839401898541080),(1097,9445746396615621025952),(1098,1135006070063661121),(1099,2793757),(1100,977365238221963328),(1101,1153060609204256956),(1102,8523409192380991725769),(1103,12544348966810663755796),(1104,1139544861244620988),(1105,77380144799410671112683673),(1106,2352969988615760613365304105779220),(1107,97867877499015),(1108,968384434159108228),(1109,846776247359185044),(1110,7305671843998910709895),(1111,9445872513898734067869),(1112,8560262140434176327816),(1113,105015844151461),(1114,9445872508949925167261),(1115,77380144799411771899830473),(1116,103065206019002957306298388),(1117,210474592166826171374978236436),(1118,13171430182774224076873),(1119,287232618107098182663197196308),(1120,70376663556149),(1121,141304223629408),(1122,1564844),(1123,2596428234244067602451461721817108),(1124,3514709),(1125,972895730301034646),(1126,725165861937872960),(1127,1153060607593250925),(1128,3383655),(1129,14161330326),(1130,972895731106496665),(1131,8301940144665598804025),(1132,77380144857947019029061768),(1133,77380144857964063808397509),(1134,1153060608667254963),(1135,1080947482110205976),(1136,8892375573760652378248),(1137,77380587593332631719485609),(1138,633898146676441616215547707565),(1139,118209446748295),(1140,972895730300928153),(1141,8590467113),(1142,140754468847838),(1143,139104396026076),(1144,623995533130310267332200071364),(1145,33249260460539738727956502),(1146,139100905971886),(1147,1139548706582134934),(1148,123709488152729),(1149,77380587633871626845257901),(1150,76473561146694288360972484),(1151,68727396376661),(1152,139100368904325),(1153,9335151503865624019122),(1154,12544222866021097578525),(1155,531488535287963704),(1156,1026930671908069440),(1157,1139510222869659781),(1158,9445818464106941382829),(1159,140754468847806),(1160,633901773896676373163666931885),(1161,810733700538114069),(1162,1540282755446382614),(1163,134153036538020),(1164,1040433780048076967),(1165,1153058959735447774),(1166,108312969494662),(1167,851279847052804124),(1168,12101519022650443767878),(1169,1044962122311188615),(1170,3481929),(1171,141304223498304),(1172,2793753),(1173,137454927200415),(1174,127004800712744),(1175,4462669916623847844076646281920645),(1176,8301940149613870915732),(1178,140754468847788),(1180,9224471039423098011795),(1182,9445818464106941358256),(1183,15302295669),(1184,68727396532337),(1185,1085494515803168934),(1186,122060287959187),(1187,6510092341),(1188,8744747577974843482260),(1189,756688860172288040),(1190,130305551278212),(1191,1153058958661370015),(1192,12544240880419607183380),(1193,102767107283307751627292692),(1194,801688566722928663),(1195,810732055700734004),(1196,68727396532321),(1197,103366240927781),(1198,761196308224704647),(1199,7785340984),(1201,73752444805181622010978437),(1202,77380587521266241387438240),(1203,12581201935207095877700),(1204,132506655146153),(1205,1098981675319574661),(1206,7919542328),(1207,1013428677844287686),(1208,227806659411186194648897060872),(1209,2064501),(1210,16912482422),(1211,9445872513900143747260),(1212,17247944820),(1213,8590884951),(1214,126037453485803870320500804),(1215,124807187701924),(1216,70376663482421),(1217,124806717800596),(1219,127005539614855),(1220,968389381894357087),(1221,140754468716734),(1222,125359158239364),(1223,1139532763663040619),(1224,633892399629606370329428721688),(1225,125359158239381),(1226,16912490609),(1227,1080994217999442092),(1228,9445872510600199241915),(1229,77380587633871627382005948),(1230,119860593524800),(1231,7584096312),(1232,118207633948702),(1233,107599010154200109897498692),(1234,1531287651155091523),(1235,8264830478787793682528),(1236,139104396099806),(1237,1153060609002889438),(1238,139104395968702),(1239,99516070494238),(1240,7785308216),(1241,1153060607726452766),(1242,7785472056),(1243,7919673400),(1244,1153039710428856350),(1245,118209446723737),(1246,9445818460808339390640),(1247,13134604257418516668484),(1248,12148064406),(1249,12752167078),(1250,141304223629376),(1251,141295566585920),(1252,1153042463033622592),(1253,8389402680),(1254,68726389743701),(1255,1612349146651205670),(1257,9482765963555997745204),(1258,9297848146915528573052),(1259,99512312578104),(1260,16912490593),(1261,77380144857966262831390865),(1262,97867877523591),(1263,1008928926910218396),(1264,7583834168),(1265,8043748802220925706372),(1266,8191322758108935610535),(1267,75566645376010738036424871),(1268,1085495069049110703),(1269,139104395632813),(1270,981902380337037398),(1271,972895731106521223),(1272,139104395968693),(1273,972865490711109768),(1274,9445818455307022860447),(1276,14429888671),(1277,8855513643798457016494),(1278,1139537714419056815),(1279,15385107034410947723332),(1280,1139510222869700741),(1281,76472860125378540301238336),(1282,70126110225837986101665990),(1283,64878971199513),(1284,9445858997602965242062),(1285,9445872508401847353550),(1287,999917878962102407),(1288,63778587156505),(1289,9445818460806728720560),(1290,12752216230),(1291,104465551450281),(1292,9003096605238333579460),(1293,1085494518957547718),(1294,8590884967),(1295,1103503968926482582),(1296,8191327264457945718919),(1297,7785431306752970793092),(1298,76473081499819325693460592),(1299,7969898762884168753285),(1300,64878971592801),(1301,1044962118485704840),(1302,8389140536),(1303,999919528296767638),(1304,5839167544),(1305,1008890439305035872),(1306,64878770167905),(1307,968373436022988947),(1308,9445746396616225120464),(1309,77380144857966262831538351),(1310,1013430877135978650),(1311,999919528296767623),(1312,68727060881509),(1313,112163609419925),(1314,8389574769),(1315,531488534214221880),(1316,12101528030949210136644),(1318,67708036991431079761248280),(1319,64878971461697),(1320,15100870713),(1321,69521425955105635693084872),(1322,6678410487348455309376),(1323,999917878961815702),(1324,139103120564372),(1325,64878971592769),(1326,140754267390124),(1327,1139534415682830517),(1328,16443228326),(1329,72846340934460285912645768),(1330,70374583181365),(1331,67103500240619670923018264),(1332,127005539770518),(1333,1035941177416278183),(1335,21270183535851542844617151759216427081),(1336,76472860125379091734855782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080349,get4 s2080349 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080349 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29a40e481bb1085 0x172c20280e11382 0x19c3fb415d84b6 0x4cc40481bb8842) (w 0x173c36b815d0646 0xfbc357860111a2 0x12fc08f874d0242 0x11942e585b307be)) (q (w 0x20cc28c87a70062 0x1c1a040c0810132 0x1d343f688790f12 0x1b5c2828a310552) (w 0x20441d81b70742 0x2643d3803104b6 0x172c2d988950a32 0x189c1d040818062))) (q (q (w 0x119408189f10e96 0x101204cc0810062 0x108432a41038656 0x57625c84c2823f) (w 0x71647a85df0ac1 0x22b2114c9f11061 0x14c078887d046e 0x28943c2830513e2)) (q (w 0x297c226845307d6 0x185c31388ed0452 0xfec52c80d30742 0xc34500825b0b8a) (w 0x119404c80710453 0x1efa04cc0810062 0x1cca11bc74b018e 0x8ee489872d0196)))) (q (q (q (w 0x1cca190c2cd080d 0xcbe2e585b3140e 0x241a19ec29f1461 0x197c2df434d853e) (w 0xf7c32087af07de 0xece25f85cb0b66 0xecc1dec5090f29 0x151c298824d0f72)) (q (w 0x1ed43de87bf118a 0x230c2f585190f1a 0x23b44c5833d0a8a 0x20404c80711186) (w 0x16cc52d84650062 0x122c018c0310b96 0xa42038c5cb0b66 0x23141b8808183a2))) (q (q (w 0x180c0d781b70a7e 0x1b744808877122e 0x17142ef825b05a6 0x20cc49888088133) (w 0x14240fb42d38f4e 0xaa44af43b384a2 0x1d042d987cd085b 0x28cc40a446780e2)) (q (w 0x712234c1af036a 0x20cc2e2891705a2 0x4142348a4d0896 0x119428c879b08ce) (w 0x71612d80710062 0x1e7200fc271003d 0x18cc3d187a5099a 0x7c40a86231296))))) (q (q (q (q (w 0x1bec3a980d90326 0x7e12d85190b96 0x6bc46285610069 0x96c37782810b2e) (w 0x247c4628a16806b 0x77a138c25b059e 0x23140d781ef049a 0x74414a8291006e)) (q (w 0x215401a80d50e06 0x96c2e583fb04e2 0x112c00f85b3006b 0x7142328031087a) (w 0xb3e2e585b3005a 0x16cc396842d0ead 0xa440e8870288cf 0x86c40a88c5015e))) (q (q (w 0x96c0ab81550502 0x16cc0ef415590aa 0x119c16782750b96 0xc421e81c50896) (w 0x22aa0abc3fb08ca 0x86e17388c50592 0x172c2d9802d02ad 0x556138815482af)) (q (w 0x16cc06c8193005a 0x21fc14042758b96 0x46446281af059f 0x119e12d82950522) (w 0xb3a016c02d0ead 0xb2167c1af00ba 0x112c00f815704ea 0x10f423285cb0b66)))) (q (q (q (w 0x1e9a00fc1c50062 0x1f62016c51914be 0x53c4504157885a 0x9d63b285c50c62) (w 0x16cc5338a5f02ad 0xa3c4bc861082af 0x1084095442d8b96 0x3240d6448780ce)) (q (w 0x221442e83f50986 0x202437b81350dd2 0x10b440a820b090e 0x7240e988430972) (w 0x14642d983df08ce 0xf940c980bb00d6 0x229c38340c9820a 0x32406980db0226))) (q (q (w 0x9d422486790cda 0x6c016825b0326 0x55c0828a5f0ee2 0x10f403881c5003e) (w 0x3b2064c4650062 0x2574429829101d2 0x3b612d80d90436 0x3a446282cf0e0d)) (q (w 0x6b612d82950522 0x49437680430571 0x210c21681350652 0xc2c0d681c903a6) (w 0xf944ae80bb05a6 0x3b408285190b66 0x36c4ee87068177 0x297c06480bb01a6)))))) (q (q (q (q (q (w 0x71400f802d02ae 0x10f4232807104b6 0x22543d4401f8062 0x2ee21087f6805b) (w 0x32631882cd0729 0x172c2d985eb0059 0x1fc0af402d803e 0x3b6220814901ce)) (q (w 0x3b426086df0ccd 0x22143b940ed87da 0x16cc1ef869f0293 0x55e3db84b90b96) (w 0x3b40ab83bd0f5d 0x93448d87b90972 0x16cc3df85270a62 0x177c28c878d0f56))) (q (q (w 0x170c3db820b0c62 0x296c076c4490f82 0x1c8c22486790de2 0x5c40c981970eaa) (w 0x1eac23285cb0b66 0xc6c064415788d6 0x1f9c2ce877d059a 0x18c42ef861105ce)) (q (w 0x1efc076877e8193 0x19e437885cf0c4e 0x3243aa844902ee 0x23143f3832f02ae) (w 0x11ac30882db05ce 0x1ea43bb85df0c62 0x1c43da802d0f82 0x16cc00f87ab0f1a)))) (q (q (q (w 0x10f423285190b96 0x3c41fc401f8062 0x91c1268208805b 0x55e0c5876a81db) (w 0x55c3c780630ed5 0x1c0c174802c80c7 0x34406b878f0ed6 0x1f32016c75700c6)) (q (w 0x1c400f8063867a 0x57e423801e80e3 0x7c0af833d0e69 0x5de244876e82bf) (w 0xefa0c5c1930ead 0xd241a58941008a 0xcac20286c1124a 0x5c49880e70f8e))) (q (q (w 0x16cc1ef80b707da 0x41400d84890b96 0x99c4844017888e 0x18cc2ca88a3008b) (w 0x29243e841c5860e 0x179435a891b124a 0xf140e2899d07ea 0x26443eb83b70796)) (q (w 0xf7c30b86190962 0x1e3c08284890b66 0x1f1a0e2c18b0a32 0x173a105c8990eda) (w 0x172c2d98017038a 0x14643c7802d087a 0xdb431e86ad0316 0x7c018842b088e))))) (q (q (q (q (w 0xb423581050036 0x1c40af851908ca 0x1f640648756802f 0x14643c7818b002e) (w 0x1c4018843d08ca 0x39c081401782be 0x7c19e80168207 0x10ec074813e802f)) (q (w 0xf1c2ab899d0e9e 0x1f1c25583cf0782 0x166c0c784891132 0x294008863e84eb) (w 0x1d3c07080a58eb6 0x234408185bf0fa2 0xd1c4a986af0c02 0x1f9c2e187cf04ea))) (q (q (w 0x1a9c2a282e705c2 0x18c4351860d0c22 0x1f640bb878f0bbe 0x119428c85cb07be) (w 0x6c244842b087a 0x7c0658147020a 0xc400b84490896 0x172c340815f00e2)) (q (w 0x2943a742b9803e 0x40c1a487d107fa 0x28c430089250142 0x24244a986af0d6a) (w 0xedc3f385c30f9e 0x151417384211132 0x1df44c584af0962 0x1e3c3ec85df0c62)))) (q (q (q (w 0xf7c0bb846b0d4e 0x10f423285190b96 0x6c03884890856 0x7c065815f020a) (w 0xc400b84490896 0x7c2e586810572 0x171c0db8916802f 0xb9416f8208803f)) (q (w 0x1c625c81ca8063 0x2dc050c9550cc9 0x96c3ec81c30cee 0x29406180a0814b) (w 0x172c39a82f904b6 0x172c2d98a4f0ffa 0x26604c87568143 0x110c21e86fb0fb2))) (q (q (w 0x293c05087a9088a 0x28600b85cb0b66 0x28413285cb05f1 0x212a050c0a1128e) (w 0x26bc3d440a5820a 0x1f640b787a88207 0x199430b80b702bf 0x57a0bbc7fd0742)) (q (w 0x443a487a914aa 0x28c415686870002 0x185c08180e701ca 0x6c3fe81770742) (w 0x39618681050a32 0x39422184450149 0x58c3378070814b 0xeac07e40018002))))))) (q (q (q (q (q (q (w 0xac03f834502ca 0xd7c3e883230002 0x1f1c033850904b2 0x1c941db83830776) (w 0x5c40ab8191091e 0x1d5c18381050036 0x267416a88b48003 0x1dac23f84850a4a)) (q (w 0xb63ab87d9005a 0x1c609488730eb5 0xd141d583ad0c19 0x123c0bf872480ff) (w 0x1fc1af83b707a6 0x108c033850904b2 0x44ae802d00e2 0x1f643ab87d70bbe))) (q (q (w 0x10bc36883ef060e 0x33405f8669110a 0x1b0430080b70196 0x186c31286c50d7a) (w 0x215c332809d0c2e 0xf7c1fd8a310742 0x146424485cb0b66 0xb6462812e8003)) (q (w 0x14243e786d90f8d 0x2672072c3df0a0a 0x21841e480e788a2 0x241442787570f8e) (w 0x1b4c36888850c02 0x22d407340fd87be 0x40e29882d510c2 0x1c9423f83cd1339)))) (q (q (q (w 0x5e40c1876b1366 0x3f424781030eae 0x238c2b983b70752 0x14c442d87d101ca) (w 0x1f643eb802d049a 0xe8430b861b0c4a 0x600080e1061a 0x1f5c072c53110c1)) (q (w 0x14241b040fd938a 0x12e434883071212 0x46412c87d100fe 0xf7c1fd80f10236) (w 0x3f40164103897e 0x158c2a7832081fb 0x4a446c89348253 0x1424348830706be))) (q (q (w 0x1af408188730846 0x172c1ef8a3110ae 0xfec2ef80f100fe 0x17412c87d10972) (w 0x1f5c07e80e10eb6 0xe8430b862510ca 0x11143c787d90eae 0x294000843d0886)) (q (w 0x28400b84890a32 0x36410d88528003 0x2863d387650f82 0x3a052c62f01c9) (w 0x3e003800d0016 0x14c40fc8219080d 0x3963178509049a 0x172c2d98a4f0001))))) (q (q (q (q (w 0x90c09c80848003 0xe140488093044a 0xbe2042c36d0706 0x172c2d9849b006a) (w 0xfec21281470df6 0xd40aa82f8806b 0xd60a386fb0b96 0xd424a810705f1)) (q (w 0x231201ac6fb0b96 0x151c2cf860f121a 0xd6c02b834512d2 0xf3c01ac03514c6) (w 0xe641b383110f9a 0x19a405b83fb010a 0x146418386c50ca6 0x19ec32e86510d16))) (q (q (w 0x1c5c31686450d2e 0xf7c1f780150c7e 0x215c35e8885134a 0x14241a385b30b96) (w 0x1cd4084810b0172 0x185c3eb8a31028e 0x1bec00b86650742 0x7441a240858002)) (q (w 0xecc28b82591426 0x196284806504a2 0x1f341e782f70069 0xdac1b487c5097e) (w 0x14240328725010a 0xc1c05b83fb068e 0x18b42f586170fae 0x1cd405c863f0e2e)))) (q (q (q (w 0xf7c1f780150df6 0x1af444289a50cca 0x42d985cb10ae 0x1ea201ac0170742) (w 0x1f1c34a87cf00d6 0x2dc37d83df006a 0x215c35e88850cca 0x1a2201ac0170b96)) (q (w 0x30c05e82ad0c86 0x28c428c80350eae 0x22141f78015134a 0xf7c2e588570d7a) (w 0x5600b86650b66 0x74c0f3807f0a2d 0x1bbc14082910b2e 0x51c12d82710436))) (q (q (w 0x1ac48480358a12 0xc1c05b87d70f52 0x1d5c061873480cb 0xfec00a802b00ca) (w 0xe8430b86650df6 0x215c35e888507de 0x16cc1ef80170b96 0x5430c815e802b)) (q (w 0xe843328617016e 0x96c4aa4015802e 0x54015c7350f52 0x9c44ad86da802b) (w 0x1f3c0a3861702be 0x19605b83ed00d6 0x96c10d80810069 0x21f402b8516806b)))))) (q (q (q (q (q (w 0x142401a80d50e06 0x7c42a87d712a6 0xfd41838271132a 0xfec12d809900ca) (w 0x185c21e85b307be 0xd63d486fb028e 0x10f43ab844b1391 0x180444280350f52)) (q (w 0xe8442b86170d7a 0x5c00a802b0b96 0x250433887d6802b 0x2214035815f0f9e) (w 0x199430b86bd016e 0x16cc1ef83a110ae 0xfba015c30d0b96 0x24243e384b90292))) (q (q (w 0x1ac243865b0f9e 0x23142e585b307be 0x96c53487d110a6 0x1c0a01ac3a10c2e) (w 0x1f3401a80d301b6 0xac070829503a2 0x552015c30d04b6 0xd60a388cd01b2)) (q (w 0x112c0af84270fa9 0x10f43e680350eae 0xc343d4802b08da 0xf428083448057) (w 0x11e424e835d06ca 0x15e238899c806b 0x17fa032c53508f2 0x52040c5c511ea)))) (q (q (q (w 0x5600080170056 0xaa405b816f0e99 0xb2015ca310cca 0xaa43a6874b13d6) (w 0x189c01580e11462 0x1bec1d086170c3a 0x1ce2015c017002a 0x21639680d501ba)) (q (w 0x1d343a5814f10ed 0x18743138a310552 0xac21e83a10c2e 0xae00a832f002a) (w 0x80a048c25b114d 0x24e1d086650c2e 0x205423482d10505 0x38404cc5c504b6))) (q (q (w 0x14643cd88330126 0x1bdc01a81208127 0x46408d830707f6 0x1bda05cc06b02de) (w 0x121a05ec06b02de 0xfbc05e89310172 0x185c35e80b7110a 0xe8442b86650d1a)) (q (w 0x172c2d983df1462 0x34c00586aa8173 0x1fcc23c847108a6 0x171411486ff0cb6) (w 0x14643d3825b102a 0x1b5c099880881bb 0x1abc30083ff02de 0xf7c30b80bd07de))))) (q (q (q (q (w 0x121c1d085cb0b66 0x27ac38340bd81c2 0x205414a81d10e12 0x36c1d0862704b6) (w 0x38406e80bd01a6 0xac2ec80930172 0x24e00b8001002a 0xfbc3208307023d)) (q (w 0x1efc3de8885097e 0xe8442b86270d7a 0x1e342e585b307be 0x2e63e087b50a32) (w 0xf7c34a8a5b0f79 0x1ebc3e085cb0b66 0x74c4a187be817b 0x173c3ff862714d2))) (q (q (w 0x2f4357860107fe 0x1e342e585b307be 0xc8c3fb40bd8a32 0x189c30087bf07fe) (w 0x2dc1f983a10d5e 0x2f403384870842 0x16cc1ef80b901c2 0x1ed428c878d0b96)) (q (w 0x5401585d90126 0x269a049c0170002 0x2645008287014e 0x20cc2e2825b08d2) (w 0x7a204cc5190f36 0x165c4e780b98a8a 0xa3c0e982871086 0x1c1c0d681b50392)))) (q (q (q (w 0xf9412d80e901e2 0xc342d9816f020a 0x1b0421783a10c2e 0x7e205ec5cb10ae) (w 0x9ec3f580ed0ad6 0x17ec450838d0596 0x11c44ea85df0b8a 0x45441b84af096a)) (q (w 0x44c06980db022e 0xe8430b830d017a 0xf9435d8808817b 0x5bc08287710142) (w 0xe8430b830d090e 0x146421e80bd0b96 0x27040e887068143 0x37437f802c81bb))) (q (q (w 0x28406ec0d301b6 0xbb41778627017a 0x10f41868a310742 0x1bb436183fe8143) (w 0x210c09a8329017b 0x270440481c903a6 0x3f608285cb07ca 0x121c07e863102dd)) (q (w 0x284070830d07be 0x542ec80930132 0x37401580170002 0x10f418680a101c2) (w 0xac2ec80930132 0x26600b8001002a 0x100404f802f019d 0x2ec3d786bb0d3e)))))))) (q (q (q (q (q (q (q (w 0x17412c87b900fe 0xfec4ab80f10022 0x2214082801b0b66 0x1b1433481650d7a) (w 0x392008c5cb10ae 0x1aec3d7802f80ce 0x4401680a50eaa 0x1ddc3df883f0b5a)) (q (w 0xe8417682ef0c4e 0x14643c685cb1462 0x1ed43e086310bbe 0x16cc52d87be8023) (w 0x2f409a409f8b96 0x1ee42e587af0ffe 0x216c14a81c9005e 0x14c4126883f11ba))) (q (q (w 0xf7c016809f0ab2 0x1f0431885190f1a 0x26400880e10f6a 0xac2ec8093087a) (w 0x4600b8001002a 0x56008800100c5 0x4451882a50e69 0x1f42015c011067a)) (q (w 0x10fc34a87cf044e 0xca4192832b0c7e 0x41400d83df0646 0x23cc37e80b8805f) (w 0x7240e6828f049a 0x14140dc81f503f2 0x9643e887130f9e 0xf7c038875b023a)))) (q (q (q (w 0x1e3c49887c70b66 0x112031c18b0a32 0xb4021834b060e 0x9b40314045824a) (w 0x1d5c0228a3101c2 0x1b0449289410fae 0x24c43e3802f07fe 0x172c2d983df0f1e)) (q (w 0x2fc05b80170a32 0x44065818b019a 0x29a2017c0150056 0x1c0c3e8804584c6) (w 0x1f1c4ae805d0652 0x38404e88d7024a 0x180448a83ff1462 0x172c1ef802f0d5e))) (q (q (w 0x62c05b80170a32 0x5401580110196 0x3a4497875a805f 0x21844a4802c80c7) (w 0x11e4238899d00c6 0xdf43c087570192 0x62c3c787d9124e 0x2dc065802f00c7)) (q (w 0x5400880010a32 0x1e4014402f8056 0x11c402e80d7000e 0x1c0c18381b908f2) (w 0xfd43ab8953038a 0x10f43eb88851146 0x199430b86190d7a 0x3a407883a110ae))))) (q (q (q (q (w 0x172c2d983df01c2 0x1c628c878f0316 0x254c183826703bd 0x172c2d983df07ea) (w 0x1f44496839e80f3 0xc8c049c3290fae 0x1abc30083ff1282 0x172c2d983df00f2)) (q (w 0x82c1a3878f0f8e 0x62c3c78071005a 0x6ec3e340718a32 0x4dc31f86a7064a) (w 0x1dac039806f0146 0x5340a587d70e4a 0x6c0b88197031e 0x6e0198323020a))) (q (q (w 0x27400d80930415 0x3841ff8a310646 0x1abc33286630c02 0x112c163815b0d72) (w 0x172c1ef80710932 0x4400080170a32 0x6e017802b002a 0x2674430853b0059)) (q (w 0x35c23c84710eb6 0x249c3c087570192 0x62c031878f0fb2 0xb8413a87e68067) (w 0xd430888ed05ce 0x46408d85df0f8e 0x14d429b807c806b 0x170c0dc85fb0052)))) (q (q (q (w 0xc1c01a834712a6 0x1af421e888507ea 0x1d6c08988570cca 0xf7c1fd80e10232) (w 0x177c0cb85cb0b66 0x12742ab88ec806b 0xd841ae85010782 0x273c2ad84c080c7)) (q (w 0x129c2fd406f8972 0x1f3c1b185c30a6e 0x1f440e4806f1112 0x1b8453482950b9e) (w 0x1abc35a80ab11a2 0xc1c01283f501be 0x16cc05d87d700c6 0xd1c01681ff0bbe))) (q (q (w 0x18e210848700ce 0x24b412c850104a9 0x121c3c5806300fe 0x172c1ef83fb00ce) (w 0x18e2ef81970a32 0x254c21e85c311f5 0x15444ce406f87e6 0x1f9c27a844d08a6)) (q (w 0x29a43a782970b4e 0xc8c19487d1125a 0x1bc357860107fe 0x7fc03187c700e3) (w 0x177c4938035005a 0x172c2d983df0fb2 0x12ba01ac5190f1e 0x1084449896500ae)))))) (q (q (q (q (q (w 0x262c03285fa80af 0x1bc4a988c50b86 0x22143ec85df00ae 0x199430b86bd087a) (w 0x16cc1ef83a110ae 0xd1c03840578b96 0x1f6410585df124e 0x15c070802d03fe)) (q (w 0xcc0a3878f006a 0x14642e585b307be 0x400b802f0036 0xac00a801104ca) (w 0x29a2000c011067a 0x74c148401184b6 0x5e15d8208802b 0x6e47a822d03dd))) (q (q (w 0x7240e984df1079 0x2122015c5150a26 0x1f4c30e8627131e 0x172c2d984650b9e) (w 0x2112017c0010f76 0x1874313884913d6 0xa443e988c50067 0xcc3e9403584b6)) (q (w 0x1b0c48a80e1102a 0xe8401a802b0dda 0x14643d085cb005e 0x1f4c19e80010f76) (w 0x84c46240018002 0xbe14881ef0057 0x21a200dc27b0035 0x152c27740338366)))) (q (q (q (w 0x15e31a85ac806b 0xdfc4bf88690411 0x7d40fc822b11ea 0x18e0db80670a0e) (w 0xa02032c70f0bed 0x2532037c0d90592 0x1c626b84d3004a 0xa0412e81af0411)) (q (w 0x259c1f74073850a 0x1f611a82cc80f3 0x21c203fc9f505c5 0x1df2049c6af11a2) (w 0xc4c26a40998aa2 0xc2c03c409f8a56 0x1134229816080f3 0x6e418b84d48143))) (q (q (w 0x1a6c49040a38a0e 0x2ae43e8300814b 0x12d205cc4fb1455 0x92c0f740bb8796) (w 0x98438e84d8817b 0x91410440bf8522 0x116407340c98496 0x69c45c83f2819b)) (q (w 0x376150809c819f 0x37e18b81c109ad 0x1232072c55309dd 0xf3c41140e78da6) (w 0x1134229899c81fb 0x82448c80e48207 0x41e18988fc81cb 0x1c0a084c1b311c1))))) (q (q (q (q (w 0xa1414a80d303b2 0x24d2085c25b0eb6 0x45616682d50a9e 0x9e013821109a5) (w 0xedc28f8323099d 0x24d42a982cc8233 0xe343f4411b85aa 0x47e15782d6823b)) (q (w 0x9fa08ec11d0bf5 0x10e41f541218aa6 0x1be411e40b38166 0x4be20d889c824b) (w 0x21e2099c47d0d91 0x140c04f413584b6 0x863188020813f 0x37a09cc62908f5))) (q (q (w 0x18d407e40df8b8e 0x52617d83e281fb 0x1d4201cc6190071 0x17ac37941558b62) (w 0x56e2de81a882af 0x1c2a08ac62f0229 0x1ef43e0415f8b72 0x4a6317812882c7)) (q (w 0x25420b2c5bd117d 0x1924374416f8616 0x61c024811082ef 0x63e1c785fa830f) (w 0xd720d4c99b1135 0x23d403941ad9326 0x27ac46280f680e7 0x3b447280e48373)))) (q (q (q (w 0x71615487328387 0xb20e5c2af1315 0x1ca084c9570212 0x266410440738b8a) (w 0xc120efc5c511ea 0x79e005800d000e 0x7a62cf85990bfd 0xa442d3826101c9)) (q (w 0x712072c1d3118a 0x18a441841c5853e 0x16d43d842038c4e 0x113422982fc8417) (w 0xc14180888a844b 0x45608a88b48453 0x15d2022c0e90089 0x267211ec5310426))) (q (q (w 0x1f9a121c7eb0c56 0x1002122c5df05d6 0xa4414981c901c2 0x976238891a84ab) (w 0x1ea2136c3c306c5 0x9d615282718552 0x1f2213dc8df0e69 0x440680010c52)) (q (w 0x231423886b28507 0x12a4297822105fa 0x8411285df0bfe 0x26623c8098855b) (w 0xab42c087f50f91 0xab600085cb0c2e 0xab440b86270f91 0xab614180010ff6))))))) (q (q (q (q (q (q (w 0x47a0efc78703bd 0x8f4157822d0cfe 0x11e42a686130aea 0x226c22b8225078a) (w 0x205c43785df11de 0x185c2f587c90c4e 0xab42e184bf0002 0x153411242838506)) (q (w 0x23bc1e785030ae2 0x17ac313881710de 0x822156c4bf0c2e 0x9143ed42498492) (w 0x74c4e142458c62 0xaee185864e8573 0x1042060c0f50181 0x1f4a167c4750836))) (q (q (w 0xb743e942d38552 0x21242a3877c85ab 0x175c313861d108a 0x1f4c16a882d08ea) (w 0x1f4a16ac83d1042 0x1a343e942df853e 0x3d416f87bb0022 0x208416a82d30e8e)) (q (w 0xbc14042d3907a 0xbe12d81d3036a 0xb5619a850109e1 0xc2c093859302c9) (w 0x16cc4da42df834e 0x16cc50842e39026 0xb4c40987d305cb 0x2c00386a885d3)))) (q (q (q (w 0x28bc2cd87e708a6 0x262c2ef89450d3a 0x20c40942eb88ea 0xeb417382ea85db) (w 0x11d43be86311316 0xba43a342eb82ea 0xbbe2e487de85d3 0xbb63e9862905d9)) (q (w 0xbb4416841d05d5 0xa7c3dd42eb81ea 0x1aa43f887f30fa6 0xfc2cd85a905c6) (w 0x23e44a2869d14ae 0xfe07a8475083a 0xfc41689cd1025 0xb4c17482eb1092))) (q (q (w 0x1524330403f9042 0xb8e2cd841085a7 0x1fd203ac38700e9 0x18c450542e98b6a) (w 0xac40a8813e85d7 0xa2176c167015e 0x804111821d0152 0x14fc1a883570602)) (q (w 0x101c2e184110d42 0x2bc0b382ed0bfe 0x209415489068053 0x253a0b3c5b30e7e) (w 0x1134257816982d2 0x91421d42238bc2 0x88e22685e10446 0x88c2cd81690875))))) (q (q (q (q (w 0x5a622684af0bc2 0x88e41286270e6d 0x88c122c029145d 0xdcc3f4859b0876) (w 0x178445781c50002 0x5443c881668447 0x178411185c30bfe 0xf440cc83cf0002)) (q (w 0x5a422684af0956 0x1e4408d881e82cf 0x2092111c5c902a2 0x166c21d824513c2) (w 0x7140b382230bfe 0x17841b98199115e 0xf3c0008169095e 0x59e22684ab07a2))) (q (q (w 0xf9c3c880290825 0x12ac1e785e106e6 0x260a014c44d095e 0x24442d582d7098e) (w 0xdcc2ff85fb023a 0x1d3c40f42238bc2 0x230446385c90f32 0x20743d980cb0582)) (q (w 0x189c00085c30b8a 0x4fc12f8222848b 0x244415882d70152 0x10e42f083730bfe) (w 0x101c100853e8447 0x91405782ed027e 0x11341b982230b86 0x20940c9875d02e2)))) (q (q (q (w 0xbca111c3cf0002 0xb5c0318a510c96 0x244415e851f0396 0x166c2ff85fb023a) (w 0x90431382230876 0x59c0c98029104a 0x12bc0b885e106e6 0xf3c0008169076e)) (q (w 0x1f2a0b3c44d0956 0x4bc50541cb8002 0xddc0b381cb0447 0x59e22684ab079e) (w 0xf440b382230e51 0x11342558377079e 0x1a841a141678002 0x65c0ce83da8447))) (q (q (w 0x17841bb84ab095e 0x6760b38373089a 0xa7c48d89b5103d 0x297c3d942458b66) (w 0xf6c0ce87cb048a 0x17841b98377032e 0x422684af0956 0x27a4104419d82ce)) (q (w 0x15ac20886a10686 0x5440f484070a62 0xddc1f38791027a 0x4f622684ab095e) (w 0x12bc0cc812911d9 0x12ac1ea819d02d2 0x189c0a24129889a 0x43e5873f104a)))))) (q (q (q (q (q (w 0x8042e1853e83d3 0xbb409f85ff080e 0x7a43c88a2f015e 0x67409483db032a) (w 0x17841b9837702ce 0x5a422684af0956 0x14fc1ea81988253 0x17fc20382010b86)) (q (w 0x28bc05782ed027e 0x12ac25785e106e6 0x2be3c88169089a 0x2bc0ca813d07b5) (w 0x12ac257837306ee 0x246c1ed40af889a 0xf9c057819714a6 0x12ac2f0837306ee))) (q (q (w 0xde2057c44d095e 0x202c02b85cb0506 0xdcc1bb819707b6 0x113425584af0bc2) (w 0x175a09ec0af0252 0x1cf440582a90506 0x4a4057813d0f92 0x2a615880a8815f)) (q (w 0xbcc3cb81250d1d 0x904156812594a2 0x5c40cc87c9090e 0xbb40a880a90e4e) (w 0x5a41db84af0876 0x47409483d1102e 0xaf425580af079e 0x11342fd851f0bfe)))) (q (q (q (w 0x9d44c040a98bc2 0x1cf40cc88af0f62 0x262a09ec2830b96 0x18c0924151823e) (w 0x64c3e4824102a2 0xf9c4058283027a 0x244415e851f0152 0xdcc2ff85fb023a)) (q (w 0xedc25781710bc2 0xf4440b81690e4e 0x113425580af079e 0x299440540638252) (w 0x205c3e480290c4e 0x2bc03183cf0b02 0xa6094844d0956 0x1f9a031c08d0129))) (q (q (w 0x43d940958b36 0x438040a98f62 0x22144d883f2815f 0x118a092c5b30ce6) (w 0xbf2094c41b08e6 0x13d209ec9ed0002 0x25ba0a8c4110b4a 0x10420b3c3010606)) (q (w 0xa20b4c3010606 0x16cc105419588de 0xea42b483d6832f 0x13b20cec6150c22) (w 0x20ca0f4c5510676 0xa7c4a388750586 0x11d40cd420b8406 0x295c0b5830101ae))))) (q (q (q (q (w 0xadc10388e913de 0xa5c13188d3083e 0x3d414a82610192 0x9162e48a288483) (w 0x97e3e687d10fae 0x82c3dc82450f7d 0x17241a6420b832e 0x82c41588310f6a)) (q (w 0xc0419f819704be 0x181c0cd889b01ae 0x5c40b580b708ea 0x4b4474812b14ae) (w 0x96c2ce825705b6 0x3b406481ed04c6 0x8b410482170426 0x3d414a8261052e))) (q (q (w 0x5b41d8808a82d7 0x104204816a8117 0x22c45980530f12 0x8b414a82610192) (w 0x28aa020c0f5052e 0xd0c180816b00ba 0x22cc13184090756 0x3d414a8261052e)) (q (w 0xa4a020c0410482 0x138a018c03101fe 0x3ec05a408b88ea 0x1f2205ac3e904c6) (w 0x17411440c98396 0x1140e981f50f12 0x5b6000880c82d7 0x7b616f858f02dd)))) (q (q (q (w 0x82e240847d02c1 0xd22114c4750ef9 0x25da116c39b064e 0x1062120c5df0c5e) (w 0xe941a142578686 0xab62bf83f284bf 0x39a158c62b0289 0x39e1dc84430576)) (q (w 0x227a0f6c0c703d9 0xb062bf844b0bda 0x174a156c5b30559 0x233c26042c384ea) (w 0x1074077847685af 0xbb60a2873885b7 0xbb2179c4830831 0x11d40b4841d0c4e))) (q (q (w 0x90e12185d682d3 0xdc41ba81690b9a 0x1f9a176c55906f6 0x171420c845d0c0e) (w 0x3d4117882f10a6 0xaa414f87590f5a 0xc041bd85df05da 0x5a4181837106ea)) (q (w 0x44122877885db 0xa7c3ac87ad01ea 0x5a42e682a90d1a 0x9161bd837106ea) (w 0x16bc12285590485 0xdd40b485cd0e0e 0x5a6176837b06e2 0x90e12d85c50f09))))))))) (q (q (q (q (q (q (q (q (w 0x2672122c2ab13ad 0xdc41ba837b02d2 0x5a405789ec82d3 0xbb61bd837106ea) (w 0x5ba17cc25b0b55 0x16e4537416f9252 0xee415d80a485f7 0x13b40e9850e814b)) (q (w 0x11bc35042bb89ea 0x179c0e184ec85fb 0x151c27f859f0bca 0xa20e1c6331236) (w 0x15f403c430d8c62 0x17cc03cc58d0b16 0x36c02e802e8623 0x4402280f10e2a))) (q (q (w 0x1ecc40f873f005f 0x13242e482a90d1a 0x116313827d0bae 0xc5e2e4802f103d) (w 0x2804413861d0e41 0xa7c3d9802f103e 0xbe34682a90e7e 0x1c52048c0f10121)) (q (w 0x209a18dc0e901e2 0x34c1178073092e 0xbc38a831b1016 0x1cfc3d983170122) (w 0xbe154868d053e 0xb5a039c33b05a5 0xa741fa82bd0b1e 0x2462e0888510ba)))) (q (q (q (w 0x26f214ec46f145d 0x3ac20a42d38c66 0x278c198800685af 0xe9c1c58160862f) (w 0x3ac3d6431b8862 0x162c4ff432181e6 0x16dc2ae886d0dea 0x8d410443258a42)) (q (w 0xc8c46582988653 0xcae26f84dd0392 0x5820abc30702ad 0x65436380a10176) (w 0xf141e581608177 0x15dc1108328865f 0xc7a194c2af0af2 0x1e417d4331804a))) (q (q (w 0xbee4da87b880f3 0xd0a19ec20b0825 0x175a1a2c7ef147e 0x10740544349838a) (w 0x105c1ab825e869b 0x1600480050712 0x117c22d813b0169 0x1ecc19080050246)) (q (w 0x1eb42d7861b12f6 0xe2c18d8059009e 0x1f02002c7c10f6a 0x13e30b861b11da) (w 0x1df202cc1970b9d 0x16205ac3a90636 0xea405a87b5009e 0xd6453440598636))))) (q (q (q (q (w 0x175c0e2868d01ea 0x1642e487b90f52 0xc6c05a87b5009e 0x13e05483a9074a) (w 0x22141f7869502ad 0x173c36985870b92 0x15643d481850926 0x10641aa87af07ae)) (q (w 0x10f41db80f5145e 0x65c21980a90636 0xe2c0b084510eaa 0x13c05087b50f62) (w 0x2d631487a880b3 0x16402780a10f6a 0x2d413885d680b3 0x2843da80590e66))) (q (q (w 0x107c274404f809e 0xf04097816080b3 0x1ac41ce87b68247 0x186424985d70072) (w 0x4ec0c487a88277 0x10cc208841f0e66 0x48c19a87b508b6 0xedc3d880010f66)) (q (w 0x1f041c5831b087a 0x116a091c7bf009e 0x175a09dc3d706ee 0x616399815784ea) (w 0x13c3e087bf0c32 0x427487b28313 0xc6c0b084330f62 0x9c625081890716)))) (q (q (q (w 0x173c2e588f90f65 0x18642d78271074a 0x62402787c10f7e 0x48c027838b0276) (w 0xcbc21a891a8247 0x4ee091831b094a 0x62630d84e90309 0x4cc03b833f00c5)) (q (w 0x3d449588c505ce 0x246c2a3819d0ade 0x62421480050322 0x48c3e0831b07b2) (w 0x10d41bb845f0f6a 0xe2c09d845b0866 0x107c0c24005809e 0x10cc00283350822))) (q (q (w 0x186c1c5831b08b6 0x13c3e0813b0f6a 0x25643da40058152 0x1efa031c5af079e) (w 0x17240318077948a 0x13c3e080050f72 0x13c20187c080c7 0x48e00287b90b92)) (q (w 0x1fbc21982fd04bd 0x186c3da84a1065e 0x1402787c10246 0x1ee42e4807700c6) (w 0x2a402787c1000a 0x13e2f682ac800b 0x18e2e480c10f71 0x1ed44e9841b0329)))))) (q (q (q (q (q (w 0x3e43d640778152 0xebc38281990076 0xc5c0b083630376 0xd7a07cc41b079e) (w 0x7940f5836505ea 0x27e1e4809f0626 0x48e18b826d02c1 0x1eb4068829d0335)) (q (w 0x239c15b82070246 0x140c1308031013e 0x3b4128824d083e 0x282018c32100ce) (w 0x27e05480570e0a 0x14a405480a30061 0x27c52787b48063 0x1ed204fc0a900c6))) (q (q (w 0x27c19082f1148e 0x169405480630d1a 0x170c01880270b3e 0x1ea40cb85030a52) (w 0x9c25d82fa8063 0x65c28185290b86 0x9e3d48031038a 0x15c04fc2dd0f69)) (q (w 0x114c07c85708247 0x1dc20d80bb08ae 0x156405487b513a6 0x178c09182dd000a) (w 0x9c051825101da 0x14a43d48031038a 0x3f404f40278a06 0x28c0844027804e)))) (q (q (q (w 0x14a40e2868d00ce 0x9e3d480270a06 0x16aa018ca1d0f71 0x5841f38133051a) (w 0x13e42788551020e 0x170c19a81fb0976 0xd2203bc5df0152 0x1ea431380a9083e)) (q (w 0xcf204fc0270f7e 0x6cc2d284d50626 0x141c01685370066 0x2a40e2868d01ea) (w 0x174204fc09f0f52 0x1ea4313809f032e 0x1ee42e480270f7e 0x189c1a4402780ee))) (q (q (w 0x27e05480f500ef 0x55a051c47505d5 0xe440c740bb8c4e 0x3b62cd840d06ba) (w 0x472031c0631469 0x17c5114005800a 0x1ee42e48a3481f3 0x9c3db8417066a)) (q (w 0x1ccc04f80a9083e 0x181c14940fd8176 0x107c2ef80ed020f 0x3f42d4820b013e) (w 0x1ccc05483e901f2 0x41c00240ed8176 0x9c2cd85a901da 0x3f404f85df0ab2))))) (q (q (q (q (w 0x1ccc01387b700c6 0x252002c0a90176 0x1c1434e80a1046a 0x1ed4114808b0c62) (w 0x2ec399841f000a 0x1ea404f85df0152 0x106c05084aa800b 0x2a43da89d3079e)) (q (w 0x8423a80050f7e 0x143df80a90f6a 0x24fc05a85ce8043 0x246c3dc85c90042) (w 0x143df862f0bbe 0x151c0184063804e 0x18bc013893f0cd6 0xb62013c0050f7e))) (q (q (w 0x1ea431480270a12 0x1efc05480630416 0x26a2002c021000a 0x1ca010c54d0902) (w 0xcbc255402789ee 0xd340508475061a 0xfba031c62f0152 0xa52039c0c50292)) (q (w 0x282204ac26301f6 0x8d4476409f8bca 0x2862ef86110fce 0x2d642e86050be9) (w 0x205406981bd0959 0x1fec3fa85808177 0x11d411288ef0142 0x205c141880b0042)))) (q (q (q (w 0x18a43138819101a 0x3162e486170c3a 0xce25d84fb0065 0x940fc856509a9) (w 0x6d403585050032 0x3e62e4837881db 0x248a07ec58f024d 0x8d414c41078672)) (q (w 0xa12084c1d704fe 0x214a08ec25b055e 0x171c056811d0162 0x171c25d825b0d7e) (w 0x32058c201040a 0x1c42d583330bca 0xe441108289015a 0x8240de84d709a6))) (q (q (w 0x171c12d84bb03ae 0x18242d5411d8162 0x96c05380ad0532 0x12ec08e84ef0b8e) (w 0x134c1108288815b 0x82208ec5c7037a 0x2c4056811d0242 0x8fa056c25b0976)) (q (w 0xddc144820907d6 0x134c1a080710a5a 0x171c00181c101be 0x150416582088163) (w 0x1c418c811d0512 0x37c05884d709a6 0x9fc0ec83010382 0x96c25d84ef09da))))))) (q (q (q (q (q (q (w 0x5a058c0ad0b8e 0x154c46280b311ea 0x12ec3f287850bbe 0x5e05885c704b6) (w 0x70448e81070639 0xdcc2a088f109a6 0x12ec37e85ab07d6 0x5c05685c704b6)) (q (w 0xbfa00bc0b10a8e 0x135c0128071020e 0x96c25d81bd023a 0x5c059c0ad0b8e) (w 0xc0406f8340802f 0x155408484f1007a 0x96c25d801703ae 0xf8200bc0b1015a))) (q (q (w 0xbb438440b18b8e 0x41e19f892281bf 0x1c16585490a81 0x247418c828909a6) (w 0x171c25d82ff004a 0x5a42a387088213 0x17a408484d70382 0x13b40eb80b30412)) (q (w 0x2b42e3825b09e2 0x42625d8017020e 0x75c01a85f90a81 0x17a41f382090b56) (w 0x1c418c8289000e 0xc040e084d709a6 0x2b42e3825b0166 0xcec19a84bb020e)))) (q (q (q (w 0x240a00bc0170212 0x26542eb407187ce 0x2ce3468734815b 0x1f5a084c0f1130d) (w 0x1f2a08ec9950dae 0x1f9a090c8250c4e 0x8a4081808b0aa6 0x189c31287cd0132)) (q (w 0x282091c5df0c2e 0x80c04c847514e2 0x185c26d81230fae 0x13dc2e382830242) (w 0x5c27b811d002e 0x4d408480de824f 0x42600b84f704b6 0x13ec34681270bad))) (q (q (w 0x196c3f84135802e 0x50439a413b84b6 0x1e3c09380f502af 0x1f2400087cb09f6) (w 0x49c0a04161802e 0x4d400b84fb0f1e 0x1cd405d8108802f 0x5e09a8161002e)) (q (w 0x2ee39e80010e7d 0x7dc084c2611165 0x5ac0338a69052e 0x1e3a093c1d30a02) (w 0x4d63e687d70386 0x1d2039c07307e1 0x11c41864075841e 0x5a61f382fc82c3))))) (q (q (q (q (w 0x39a0c2c3e905ad 0xa840f640e78c3e 0x63e01583288313 0x2420c8c5bd0621) (w 0xf3c1694091818e 0x1d3406387c0832b 0x18cc2f2825c832f 0x6764628a148337)) (q (w 0x13ba0ddc8db0a85 0x7062cf86fd0456 0x37a0ebc3c50769 0xc0c46a41d9800e) (w 0xf143c141eb8602 0x440741ed8796 0x2407d825683f7 0x61c2c3816e840b))) (q (q (w 0x209a0b7c2a912da 0x1d9a0c3c8190002 0xb8a086c049021a 0x163c15942078446) (w 0x83e1e580888417 0x8861ad838f1409 0xb7c35c85910c75 0x31e06381a70312)) (q (w 0x59645d859102c9 0x62600080f5104d 0x96c06d80d30155 0x4450e88428447) (w 0x1f642d985d70d1a 0x2064000882701ea 0x1194443422593b2 0x3cc20f86e48457)))) (q (q (q (w 0x10740758436847f 0x6260c4881884af 0x5d42cd82230275 0x20cc20e81890d3a) (w 0x20640008827044a 0x5260ad81488313 0x31a022c0451049 0x522063c1dd01ba)) (q (w 0x92206ec58f0612 0x165c3064149849e 0x81e2cd820682b7 0x5aa112c1b102a5) (w 0x1eb2124c4fb0366 0x5ac0d8821109c2 0xaec305841882d7 0x1eb4054833f049f))) (q (q (w 0x97612481270362 0x1ed4301843d0da9 0x18340be841d0c6e 0x85c020872314ae) (w 0x1740f7824b0426 0xc8c273833f0f5a 0x1da42d187b1049e 0x1ea43df86271102)) (q (w 0x9243db81270f5e 0x98c4a1825d02d6 0x234c14a859d0b4e 0x2a401681d3052e) (w 0x1064f087be805b 0x250c3d4802d038a 0x6fa016c1d3052a 0x85c1a98069003a)))))) (q (q (q (q (q (w 0x9240f880b90496 0x13ec01e80e50366 0x10200ec1d3044e 0xf612687a904ea) (w 0x13fc3df80770f51 0x174399803d03e2 0x25ec3d9404183a6 0x189c01e873301ea)) (q (w 0x9640f787bf0f52 0xb400e893f03a6 0x172c13a85d4807b 0x1ccc034c0fb0f66) (w 0xdc02089570f5a 0xb400e893f007a 0xdc03487ac807b 0x1da020c9570e66))) (q (q (w 0x9643df87a912ae 0x24fc01e81b10082 0x185201ec02d003a 0x82438f8553081e) (w 0x542d185a704c2 0xb40e9803d118a 0x1ea430e82c2802b 0x1ccc07d87b30b96)) (q (w 0x39411289570f5a 0x1428081c70f82 0xb400e893f002a 0x23ac3c6400583a6) (w 0x1e3415382dc802b 0x1ea2016c0050f52 0x1f02002c005002a 0x189c30e87bf1356)))) (q (q (q (w 0x1ecc23a80050c2e 0x1ec401687b50002 0x7144db40058f52 0x2a4010806302c6) (w 0x18a43df87c10f6a 0x1ee42e486270c3a 0x140184015800a 0x1ea43d885b3002a)) (q (w 0x561bb809e800b 0x172401789b71039 0xc60158574805b 0x11e42a683c50c26) (w 0x25dc226845313da 0xf62ef80570a52 0x114c2978031080d 0x151c04c89ed0796))) (q (q (w 0xb440f80f70336 0x48430b87cb007a 0x209c30e87ca805b 0x18a43e5402d805a) (w 0xba2016c02d1036 0xbc4b640318b92 0x11c423c89ec807b 0x15e2cd813a8083)) (q (w 0x52031c1231329 0x8fc06f406988fa 0x37a03bca270c72 0x165204fc10101f6) (w 0x172440f40a988ea 0x26d440240b98b96 0x4860c4874c81cb 0x1a091c16d1035))))) (q (q (q (q (w 0x148403c41278632 0x11941ee841080f3 0x110c03c41638646 0x2940b1816b8c3e) (w 0x31c3e340a581ce 0x25c2063c7cf0f92 0x5920b1c0c30302 0x1cd20b2c2df0b1e)) (q (w 0x113c00340c7818e 0x82c435416d88aa 0x9dc13786e10d06 0x112c0d382c70196) (w 0xd3c02380dc82fb 0x11e18589250dc2 0x37618581a702c9 0x1920b2c2530e35))) (q (q (w 0x3cc06f40658b72 0x148418580b481e7 0x3ce0798388816b 0x3ce07980eb0711) (w 0x6441d180470e21 0xc2c073816b064a 0xee430f84430a42 0x25f415e815e808f)) (q (w 0x2c0ec40e78886 0x1204476415f801a 0x3f445d416b8aa2 0x6061e3815e81fb) (w 0x12ac259819308c1 0x120c8c37706de 0x13f40ca41bf92d6 0x1f740d684aa832b)))) (q (q (q (w 0xee0b483370076 0x1e942a389b50f3d 0x274114878f0c4e 0x1e3a0b4c7970b66) (w 0x5a43cc41ad8c3a 0x5a60d687a70506 0x4c60b481310f35 0x5a62a78a3b0c1d)) (q (w 0x177c307823d023d 0x71615f820c835b 0x1203fc48300fd 0x11f41a240d981b2) (w 0xb144ce41c786ee 0x12007c00f0112 0xa1c00241af835e 0x82e145800483b3))) (q (q (w 0x12106c8530009 0xa240024217850a 0x89e1408004844b 0x1211ec8550009) (w 0x34c00240d581aa 0x36e06d800481a7 0x1211fc5c50009 0x6d400242498b8e)) (q (w 0x94e12d8004836b 0x120dbc1b70009 0xb4400241bd837a 0x96e48b800484b3) (w 0x1212ec91f0009 0x1b9c002425f8592 0x9c647a800484db 0x120a7c14f0009)))))))) (q (q (q (q (q (q (w 0x8bc0024275902a 0x9de4b18004845f 0x1213fc9830009 0x99444a42819216) (w 0xa1e4f88004850b 0x12144c9eb0009 0x27e4002428b90ee 0xa6651b8004851b)) (q (w 0x1214ec7f30009 0x12b4002406b80d6 0xab650180048543 0x12157c8f70009) (w 0x99411d42b39382 0x21604280048477 0x12008c0110009 0x99411b401b8036))) (q (q (w 0x7e00f8004846f 0x1210dc21b0009 0x42c002406f80de 0x6e60dc80048217) (w 0x1208fc265023d 0x77c00242b78572 0x206040800483bf 0x1215cc2f90009)) (q (w 0x90c0024245848a 0x3b607680048487 0x120cbc265032d 0x2c4002413b8276) (w 0x5e00b80048163 0x120c4c1890009 0x48400242238446 0x1de03b80048243)))) (q (q (q (w 0x1202bc0570009 0x9940d6400581ce 0x6b620e81c681cf 0x13ca132c0b70581) (w 0x15442cf85a513ce 0x7a619d848103d2 0x79e277893d03cd 0xada0c0c3c10301)) (q (w 0x1694167421b8436 0x5215dc2d5066a 0x12cc42f8181025e 0xa3c30a401588ea) (w 0x168420b855102a2 0x1ce2097c3350822 0x114c18b42bf83d6 0x63443142c3889a))) (q (q (w 0x11d40ba869d0646 0x18320c6c6330836 0x57a164c5e508fa 0x106c09489650052) (w 0x4a607a87348053 0x5b40cc42cb8556 0x15d425584b30292 0xcec4ce85330796)) (q (w 0x8042cf84f50816 0x2a448d8613051e 0x11d42a386330336 0x3ec080870301fe) (w 0x170c063823e81ff 0x1f5c2eb8063023a 0xb8c03185d682db 0x1f5c23a816d0836))))) (q (q (q (q (w 0xb464cf87d6851f 0x1f34147833502d9 0x3d43c782cb05a2 0x132c019895282db) (w 0x249c04c810314ba 0x268a147c4890bbe 0x86a168c7cf1212 0x175c0fe80b704d6)) (q (w 0x2324388875712a6 0x1e437186e10896 0x1e63e387cf05a2 0x7439a841d14ad) (w 0x11d40ee892d054a 0x62c43941fd802e 0x70c39a841d01e6 0x175a079c75708ea))) (q (q (w 0x1f6408e807903fa 0x161c2c285830af6 0x122423a81350386 0x1e60ee892d0576) (w 0xa3c4a980cb01e5 0x77449682bb0b0e 0x26408189fd0102 0x249c2ef8a5d0066)) (q (w 0x3ce03c84750912 0x9cc152812914d1 0xaf408d87570196 0x1b84260851f080e) (w 0x3cc35c86b50d0a 0xcc2ce87cf1212 0x40c52e80810fce 0x22c493809913fa)))) (q (q (q (w 0x15ec2c480790bbe 0x11d449682bb0b0a 0xce3e481dd0912 0x1e601980ff02d9) (w 0x16a41f489870605 0x1752079c09f0832 0x1e42d2888f0596 0xcd420d8175059e)) (q (w 0x41426d83fb0f8e 0x25b208dc7c90b66 0x14405e416d8596 0x144086872480a3) (w 0x82c3ab80c302e6 0xa9415b81b5118a 0x1e44b687c880a3 0x7448440bd820a))) (q (q (w 0x1e3c49680bd00a2 0x46c1a387d70f92 0x268404f80fb01c2 0x1f24082807902da) (w 0x2b408182ac803b 0x136c063850f03d2 0x46c1a38475020a 0x14615581dd0fae)) (q (w 0x49c3f8853909a1 0x3cc2cd85a9133a 0x7423a88510266 0x502028c0510976) (w 0x1f5c2ce806380c6 0x2f64ca814080f3 0xa5427582290159 0x743eb805100f2)))))) (q (q (q (q (w 0x166c03140518556 0x18e00e87d710a2 0x18c27382290179 0x7a402840638fae) (w 0x1f8c008405180c6 0x74028878f0066 0x13a407a8056803b 0x1461e081908067)) (q (w 0x572031c02d0bad 0xac2b940798dc2 0xaac04e40ad921e 0x14b40de84d4817b) (w 0x2ce05e80b281e7 0x12aa05ec8c50c1d 0x4c42eb41038302 0x1074274409d813a))) (q (q (w 0x22c03e8406821b 0x1f622b86310452 0x11d431881610205 0x1e435a41038836) (w 0x1e62de849f0616 0x46e2fe89970bfd 0x6bc39c82af1271 0x7c12d81bf097a)) (q (w 0x239c534823f04e2 0xb02093c22f04a6 0x28743a24131858a 0x18742d7825314d2) (w 0x2cc14f81270e9a 0x439e41418e6a 0x2ee0a080ba82c3 0x2dc3a6861d0261)))) (q (q (q (w 0x1cf4113872d047e 0x1ce40da823d037e 0x58401788e701f6 0x1cd414f82530166) (w 0x287444841418176 0x17b405b869504fe 0xaf4153804f0afe 0x187414f81b50b62)) (q (w 0x7341738a60809f 0x1cb4042825f03b2 0xbc473804f0896 0x50414f81b504a6) (w 0x94c05988e70e72 0x1cd401780fb053e 0x91c011404f8176 0x1d341388281039a))) (w 0x239c07d8739009e 0x94c0598001005e 0x50405d8735053e 0x238e86))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,712789),(2,1032480683002375752721231282228),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,9298140911131769929789),(8,127004935634996),(10,9445746394417134641312),(11,15504023604),(13,626455393059919477110750642228),(14,8855477610603994415129),(15,125906699231284),(16,139104395911375),(17,8892357547811632783384),(19,1085494519158989007),(20,633901773527655913400615641248),(21,12819341489),(22,14362353750),(23,117653516066873),(24,6912745525),(25,8191327264454321799220),(26,8892375605650314879142),(28,1589839395522650204),(29,5192861427203010442523198950121607),(30,963835197215383617),(31,876630),(32,1013432526067826774),(34,1080981564085149761),(35,309519165886913842519774666793),(40,633901470742785173434081550489),(43,116008544272436),(44,999917328870744217),(49,14362001464),(50,2596457951153199314260952569421884),(52,1153053461439013079),(53,125905423990836),(55,783716505653289012),(56,9335151503865624060082),(57,56494542842844044950830547780260536326),(58,1207024624592855044),(59,72543519138702024550588468),(60,31133566511757490439618580),(62,1139540463198068893),(63,1153054010187808927),(64,9445872513898734010420),(65,8590778453),(66,5608481308422950846488),(68,1135026966690889852),(69,139103322169534),(72,69291202203611429227845843462421651481),(73,12581210943505996488774),(74,14429765779),(76,139103724904655),(77,15099961385),(78,1376296),(79,131955824976004),(80,1153060609204142300),(81,9335133491666540486862),(82,534855081346283545791690350665),(84,1153054010859249836),(85,109413353537668),(86,77380587593335932133900477),(87,80273342496855),(88,8892375604550803234868),(89,11275534393),(90,1032480683002429798115783024700),(92,15436791927),(93,83572950507544),(94,140754267521196),(95,1044962119895056550),(96,1040449725517078681),(98,70925412892737),(99,8412616101104208748585),(100,1753152),(102,1139532215585316928),(103,19275854690057908903513061305759375380),(105,84122639949876),(106,86321663205428),(108,86321931657268),(109,84122639835188),(110,30528513220555479965835284),(111,131951194325124),(113,83570803081269),(114,1035937873243209784),(115,633901773564607940644863967285),(118,8892407129744369295412),(121,8892375604548789968948),(123,139104396042430),(124,15301869671),(126,250089580118323051143631241236),(127,72846304040971585449025600),(129,9335133488917425873097),(131,1044962122311327879),(132,105015374389413),(133,73752998239015284913995828),(134,1013431976379170969),(138,1153060609002676381),(140,586846752337671729101654270020),(141,633901773896676373164203671724),(142,16913399937),(143,860291444220592181),(144,138546787024920),(145,15034138720),(146,1337619672568627220),(147,76472490951768900383440920),(148,118207633948696),(151,8523395679932774998217),(152,4722929479556673019924),(153,120410953269398),(154,8523395622750183227432),(156,131950052909086),(157,134150486130740),(158,119861130412236),(162,8590467097),(164,132503634845841),(167,140754468446260),(168,71939609662750368669941926),(169,8523301078498788278405),(170,56631627259945),(171,83571474169897),(173,140753931976926),(174,13134604254669603110948),(175,131956026753228),(177,227806659411226740239951405064),(178,7464303111441699172723523613892632),(179,8302007728896109232260),(180,9445858998153123594415),(181,1153060608331669711),(183,30528513220560425888940049),(187,1616842849465696276),(190,2535588433074086209254664836554781),(194,972895730300821651),(195,16913186940),(196,138548733771828),(197,1013398437112578076),(198,7261699393216243923646199915929698),(199,9445818460806795747517),(200,633901470742785173434148708505),(202,1085494518890438832),(203,9297843628468399939605),(205,132506655138011),(206,12550766758),(207,77380144799411771630887057),(208,1040449724912705683),(209,1085491220020134095),(212,9445872513900344877244),(214,8486515704233505390745),(215,95119098552372),(218,92919806599220),(219,125905424130100),(220,139104396042292),(221,633901471333153050184327495877),(222,125905692565556),(223,1098981675117879348),(224,9261337509272361509036),(226,32519705018130611771997883612756118769364868857860),(227,1035948325315731656),(229,14361993280),(234,8449622213886123122823),(235,72846562295392469364818062),(236,1098976176620339252),(239,9445872508950931685428),(243,5192893617573409778595009349943462),(245,7969961797884849471620),(246,8892357587952733921380),(253,15301640279),(257,131956428775489),(258,69521425950599287018160275),(259,74055192953587822306640072),(260,12483674284),(261,95118292983860),(262,12751913012),(263,76171218979794942963597436),(267,1098981675118002228),(272,70126110248360382553465030),(273,109411675840564),(274,9002857882567748780084),(275,103365100077108),(276,139104194666711),(277,552150577366989016878408794132),(278,886464204399436202458544152644),(279,11745280052),(281,102762421323924269040902169),(283,8855121764102300934165),(285,702645110458195989),(287,16980549684),(288,139104396026044),(289,139103389237300),(290,436896446344929305),(292,16443547700),(295,39881525674734889878969593107135848598),(297,1466420),(298,57430543936511419664228425),(299,123709487784083),(300,139100905906228),(301,134153036398644),(302,851275991380033564),(306,5497706263442931286045),(307,1085493417432424617),(310,10671562804),(311,11363464596172608667668),(312,139100905914420),(314,11543953460),(315,73752444791660927054290996),(316,1153060608666992819),(317,131951596937240),(318,8590901333),(320,1139503624390484020),(321,16979599447),(322,1134971985068564533),(323,139104395968564),(324,139104395567156),(325,1139543211641372724),(326,14429708340),(332,968358592548855860),(334,9002812843821957685300),(336,125905088446516),(344,62128917061657),(345,11141300276),(346,140752388055195),(347,127006345076788),(348,1126034062429536308),(351,7969961794035753451544),(352,4722929479556337475604),(353,9335065932723656401095),(356,140753462059223),(358,139100905914525),(361,8892375605650248040624),(365,1013428126947205273),(370,56630553616409),(372,7919378485),(375,6912671797),(376,8892362091551219982469),(377,968389381894430870),(379,9298244508218461790415),(383,108311694327940),(384,109411205955716),(385,116008275722372),(386,124804368744580),(388,13134644785966536564809),(391,8389574753),(399,125357748953220),(405,7261637493191042538691022826561634),(408,125357748953237),(417,1035941177416278150),(440,112709740839044),(442,113809252466820),(445,120406322233476),(446,16980385951),(504,1531274456545656852),(507,12101519022649973981192),(515,1153060608667254972),(591,12544240884268099248148),(606,15436906723),(612,7583834165),(614,68727396507749),(618,1062977070777794724),(620,1071984270166614182),(626,70376663457817),(628,999917878962176153),(648,307042983687519092713074475052),(654,1013431426018943040),(670,13208400242012121243686),(714,140753663410348),(742,1008926177124515936),(747,1048632),(750,122609975427102),(784,316950433268979310536967094332),(803,9924825742699498405954),(811,711654512695975969),(817,3547421),(826,1878069770868924493),(840,1032472521756897108152470151221),(850,8590368793),(859,9298194926832661831741),(870,1026900988382969956),(871,900800198816596040),(880,3481957),(885,1071983720075149383),(891,9298185943824139460677),(894,16845750444),(896,80273342496852),(897,80273342496832),(899,1134987379439861884),(902,8590467125),(906,963850593599782998),(919,70126110225834137407889544),(924,684627416702812184),(936,63778587058217),(956,1035908187637710950),(961,1026940575633997924),(968,1139534415481462938),(969,1008886589873487968),(1008,77380144857964065217847501),(1009,7919280153),(1015,120411020517574),(1016,11946786966),(1020,1013431976379072665),(1021,1867893),(1064,1013428127752831126),(1070,3416421),(1071,77380144799411771564171424),(1072,9445872506202152476822),(1073,140753462083795),(1080,13208400242012121243718),(1085,6912647193),(1086,13356122247),(1090,3416405),(1091,240188780772708476631948460052),(1094,77380144799411770892746909),(1099,2793757),(1101,1153060609204256956),(1106,2352969988615760613365304105779220),(1108,968384434159108228),(1112,8560262140434176327816),(1113,105015844151461),(1115,77380144799411771899830473),(1118,13171430182774224076873),(1120,70376663556149),(1122,1564844),(1128,3383655),(1129,14161330326),(1134,1153060608667254963),(1138,633898146676441616215547707565),(1139,118209446748295),(1140,972895730300928153),(1141,8590467113),(1142,140754468847838),(1143,139104396026076),(1148,123709488152729),(1151,68727396376661),(1156,1026930671908069440),(1158,9445818464106941382829),(1159,140754468847806),(1165,1153058959735447774),(1168,12101519022650443767878),(1170,3481929),(1174,127004800712744),(1186,122060287959187),(1187,6510092341),(1206,7919542328),(1209,2064501),(1210,16912482422),(1213,8590884951),(1220,968389381894357087),(1221,140754468716734),(1222,125359158239364),(1226,16912490609),(1230,119860593524800),(1238,139104395968702),(1242,7785472056),(1244,1153039710428856350),(1245,118209446723737),(1247,13134604257418516668484),(1251,141295566585920),(1253,8389402680),(1260,16912490593),(1261,77380144857966262831390865),(1263,1008928926910218396),(1266,8191322758108935610535),(1273,972865490711109768),(1277,8855513643798457016494),(1282,70126110225837986101665990),(1287,999917878962102407),(1292,9003096605238333579460),(1293,1085494518957547718),(1294,8590884967),(1295,1103503968926482582),(1296,8191327264457945718919),(1298,76473081499819325693460592),(1302,8389140536),(1306,64878770167905),(1308,9445746396616225120464),(1310,1013430877135978650),(1312,68727060881509),(1313,112163609419925),(1323,999917878961815702),(1329,72846340934460285912645768),(1333,1035941177416278183),(1336,76472860125379091734855782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080349 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x13e47380fb0e71 0x7d2011c0230e79 0x2f201bc1d1006e 0x13540fc859f0ada) (w 0x9400c826709ae 0x29c01b873901da 0x92403581b70a0a 0xa7c05980bb0046)) (q (w 0x6c14840238e6a 0x6fc00c8271039a 0x94c11f8127013e 0x64098874c8033) (w 0x2cc0428001005e 0x8c13d8735053e 0x59200cc0b70e7a 0x2d40f786f500b6))) (q (q (w 0x1d3439d82bd0056 0x6d41408153044e 0xadc00881d3013e 0x4603587430e96) (w 0x1d0c14084cd0e99 0x1d3200dc5c900d6 0x6c02781271482 0x1ac3a180110e8a)) (q (w 0x401788e70032 0x1d2c12980b30e7a 0x1cd414f802304f6 0x1cd430e85d70023) (w 0x6e00f809c8033 0x4d200fc4750191 0x272011c7cd08ea 0x6dc04e402583f2)))) (q (q (q (w 0x13e07a822e806f 0x272029c0530139 0xe2c2b8405b83ea 0x21607a827480d7) (w 0xb02059c52f0b99 0x119412a40b58186 0x226c10e825a81db 0x18c404588c5029e)) (q (w 0x91405940fb847e 0x26b444d808b08fa 0xa2401088c50c5e 0x6a2059c3fb047e) (w 0x18cc51c41278bbe 0x4d6284809c8263 0xbca0a0c9b50ef1 0x251c38140ef81de))) (q (q (w 0x11d448d814082a7 0xdc41bd813d0bbe 0x18d438085c106ea 0x1e4c381829f01be) (w 0x1020a0c70702a6 0x1204097404188ea 0x5620d8014825f 0x1da0a9c3e90409)) (q (w 0x18cc0544077883e 0xa642f80288153 0x5f20b0c5b50509 0x106c01d41658b76) (w 0x2b631780ac8077 0x272073c62f01cd 0x93404e416d8496 0x5f60d8809c82eb))))) (q (q (q (q (w 0x2720c0c1af0139 0x13ec04e41a98a0a 0x6c627f809c835f 0x2720dbc5010139) (w 0x79404e41c384a2 0x7a6123809c83cb 0x272033c0670139 0x6d404e405d80ba)) (q (w 0x7360e6809c836b 0x2720e7c1cf0139 0x6cc04e41d383a6 0x186030809c8367) (w 0x2720e8c1d10139 0x7bc04e41f183e2 0x7d60fb809c83df 0x76a04ec1f30139))) (q (q (w 0x77428641db83ba 0xc0c182824283bb 0x135a0a0c7070282 0x13c20f9c249006e) (w 0x20c3bc41f783a6 0x1c0a0fbc30503ee 0xc3c0a041f983a2 0xc0450d87790b92)) (q (w 0x1c520fec0df060a 0x130a0f5c5cb03d6 0xc2c2c28587117a 0x1b3a102c5af11fe) (w 0xdc366820503fa 0x3c06c8227034a 0xdec1b88375057a 0x1c043c981410bd6)))) (q (q (q (w 0x3660d481f2801f 0x23fc18585870c41 0x1e4c00781fd0d9e 0x1c0c30e87010b5e) (w 0xc1406c86cd0282 0x9f2007c0df05fe 0x3c09e841d03d6 0x504381861d0e02)) (q (w 0x3e1ba837b06e2 0x1e4c09e841d057d 0x504380800f0886 0x4141ba837b06e2) (w 0xa9c5168140801f 0x59a007c703001e 0x2bc38a80d9883a 0x2bc4e58792815f))) (q (q (w 0x3e00781410546 0x7dc04181b10ef1 0x50430d830101be 0x4f2007c00f0e02) (w 0xdd4007879301b2 0x13b2007c37106f6 0xc1406f85470602 0x1c0a057c0df0362)) (q (w 0x3660a085d70c3a 0x1ce406c82a90e05 0x17404a800f801e 0x2764054883281b3) (w 0x37e033805a8153 0x184462817d00b5 0x4f60e8800e820b 0x5060ba81e90411)))))) (q (q (q (q (q (w 0x23a20b3c29b01b9 0x4d41b141eb83a2 0x18bc08a41f380ce 0x4b4078800e822b) (w 0x14c007412d93e6 0xb9c0ed412d825a 0x68413180950526 0x17c0338055001e)) (q (w 0x26ea02ac0f50256 0xe2c203405f83a6 0x59618581648257 0x89a0d0c8a903d5) (w 0x2720edc0db036a 0x74c06c409d834a 0xa5408481f481b3 0x7341044109852e))) (q (q (w 0x1fc44628261052e 0xde01b82a083d7 0x7c202dc10900b5 0x4aa084c2910056) (w 0x17342978571015a 0x177c48d854708fa 0x25b4406412b82d6 0x80c3e641f18b92)) (q (w 0x5de185817683ef 0xa9c0f881b91055 0xe2c0b441b99066 0x14bc09385fb04e2) (w 0x1f32093c23f0bbe 0x26d441541698372 0x177c091847d1236 0x26d20dcc5b5054e)))) (q (q (q (w 0x200a0f8c5b5054e 0x13dc27e882901ba 0x32c0f8882b0256 0x376091880d054e) (w 0x173406e81150ebd 0x843e681690372 0x4aa06ec8330246 0xba43e6412b8362)) (q (w 0x374095882b0b92 0xa1a095c8330246 0x4ac09385cd08fa 0x187441981230042) (w 0x48e30b81f70f9a 0x9c44ce854f0591 0x26ea095c021024e 0x1abc46884df0392))) (q (q (w 0xc1c3f183f10e6a 0x134c26a85a7096e 0x1d440b4c5c90352 0x47c3e880cb0432) (w 0x262c48d85450f92 0x14a42ef847d0592 0x3343ab843d0b86 0x4ac2da802111de)) (q (w 0x16d43a8411f8482 0x7940ce81408373 0x6a40b485790366 0x32c3e885450372) (w 0xe2c3e48a1901ce 0x14a408f899d071e 0x3343ab843d0b86 0x904095802111de))))) (q (q (q (q (w 0x10a4075813281cf 0xae208fc1c70686 0xfa42ef87e3047e 0x3ac20941698b92) (w 0x47c0b48735083e 0x136c1f4811f88fa 0xd0c033836482d3 0x8ac20c4185830a)) (q (w 0x1f1c1a189090776 0xfa40758185083e 0x1fc392865701c6 0x136c2bc81750386) (w 0x1f243ab80cb0b92 0x4dc0bc814a80ff 0x175428882691372 0x2494370822d0982))) (q (q (w 0x1ad40d5866311a2 0x127c03c86b90d5e 0x1fc09a87c71212 0x49c1c587c90196) (w 0x5a44ce83810a5e 0x136c2e484b9097a 0x39c3e785b10f86 0x840668757087a)) (q (w 0x2674297806a80f3 0x1f442a381b10592 0x39c010898d00f2 0x2b4203406b801e) (w 0x6c4164899d0a5e 0xcaa03cc0210a8e 0x1cd446880eb083e 0xc7c1f887e30d5e)))) (q (q (q (w 0x3c03f818f060e 0x32c3e784b90b92 0x1fe3e48757088a 0x1cd444380eb1311) (w 0x242439287e30306 0xedc1e483cd0686 0x1d5c065844500fe 0x2b42a2854f059a)) (q (w 0x172400783e90042 0x1f24093852f0fa2 0x53444b849e80ff 0x1b4065844502f2) (w 0x159c16683970eae 0xaf43e4852f0a9e 0x32c222888680db 0x2b44308756815b))) (q (q (w 0xedc1e6872502fe 0x1b4487802b0aea 0x3ac3b5841908ca 0x24243f1873501de) (w 0x4d43e38343063e 0x49c3e4840700fe 0x3c1f480210a5e 0x1f3c03c87d10b92)) (q (w 0x1b408f899c80db 0x1ac03c87d1097a 0x39c00783e90042 0x1f4425e816880d7) (w 0x842ef847d1236 0x161c067406d81ce 0x32c22285d50b12 0x1d5a03cc2a30b62))))))) (q (q (q (q (q (q (w 0x49c3e48079022a 0x1f3c035806d133a 0x1ae00780e70042 0x16407a83430265) (w 0x1cd202cc47d07ce 0x843e8805910f6 0x1f1c0bb853c80db 0x940f781350392)) (q (w 0x5d43f1873500ba 0x23b42ca854502fa 0x1e422280cb0b92 0x1fe3e481150eae) (w 0xedc1dd80970e49 0x4d43e38909110e 0x5f40ba808d004a 0x1740f581ff00f6))) (q (q (w 0x1fc23280e301ea 0x32c222807902f2 0x1f243ab85c902b2 0x4543e787d11372) (w 0x1b6010806d000e 0xa0c016806b01ce 0x48c31486250c36 0x94c038407b8c2e)) (q (w 0x1ec11f8127000e 0x1ac0738021097a 0x189430d8283005a 0x1c630b81230c52) (w 0x6c4496814103cd 0xb8408a875700f2 0x1f2409380f70a8e 0x151c16480210f9e)))) (q (q (q (w 0x151c164800700f3 0x84312806b00e2 0x186c141802d01ce 0x1c630b81230c52) (w 0x151c16480790015 0x40414a407b8042 0x2374001800903f2 0x1f3c03d87d102aa)) (q (w 0x2c23e859480ff 0x8403f85310a5e 0x14bc4ef859480ff 0x8640f7408d8a62) (w 0xa54029817504f2 0xbbc15280bb03d6 0x33404681f90202 0x554001800900fe))) (q (q (w 0x39c3e7807b0fa2 0x33404640038042 0x8fc095828b1136 0xb401080710006) (w 0x48c31486170506 0xd2004c12313b2 0x1f5a01ac1b1039e 0x48c31280090c52)) (q (w 0x14e14f80fa8013 0x2104038c5c912da 0x2842268453144a 0xb423a86170b86) (w 0x1ee31380090506 0x2414180710059 0x3f44fd809c80e3 0x10c2c4816d0832))))) (q (q (q (q (w 0x4443f1872b01c2 0x5ec32c816f021e 0x43413d82370122 0x166c09c88c503a6) (w 0x5ac53880a10102 0x201c18580711082 0x8d42ef84750c2e 0xb4029808b0452)) (q (w 0x1ec41c80090506 0x1f8c13d40438c4e 0x21042e488f901f6 0xb0c229844d144a) (w 0x11d440b80430206 0x24141802d0c4e 0x59c08682368087 0x29c405080810b36))) (q (q (w 0x185c038884102d6 0x8a411a85df08ea 0x24141802d0116 0x14e03d86271072) (w 0x11345028a2503b9 0x106c16184a708a6 0x14c40380290206 0x205c23a804300f6)) (q (w 0xa0c01680090c2e 0x3400740298c4e 0x1134003c0070016 0x314408400b88a6) (w 0x1e0c0f68396801b 0x2292021c3070616 0x10c4b685890b0e 0x4fc15e821f0f22)))) (q (q (q (w 0x14c403e84070476 0x16541be82e102a6 0x77c14f88ef0116 0x81c20e82290a9e) (w 0x22dc2ef891b0142 0x8423a86170016 0x10e141802d0012 0x34021829f01c9)) (q (w 0x22dc47781df0ff6 0x8448d854f0016 0x185c23a85df0452 0xa4141802d0012) (w 0x10e11180328053 0x12dc2b981190aed 0x152c01a81e909e6 0x21a01ac1b1039e))) (q (q (w 0x288416d81510462 0xcec0eb841d033e 0x17243e8405388e6 0x28c1d688f880e3) (w 0x24141802d0452 0x1c43f180fa80f7 0xb403d827b0052 0x43203dc0090506)) (q (w 0x5ac00580a10b36 0x7413d407d88ea 0x185c014807b00fa 0x1ee0048283005a) (w 0x77c103841d01c5 0x2c03888b70142 0x8d403d80211236 0x22c23a85df0452)))))) (q (q (q (q (q (w 0xa4141802d0c2e 0xf2c4ce40298012 0x4c40d1820e805b 0x15e2038c41d035a) (w 0x1ee0d4852d02ea 0x1f63a682a912d9 0x3442185c900e2 0xa4004811d0c3a)) (q (w 0x4c40d1802c80e3 0x1652016c41d035a 0x2430b809b00f6 0x25b403dc029023a) (w 0x214203fc00908ea 0x3c055859b0202 0x1d5c12e820b04b6 0x1d2040c1ff04a6))) (q (q (w 0x53409b80130c8e 0x26fc2f880c30296 0x1b84116830902ba 0x1ad433188d1124a) (w 0x8cc04786b90d5e 0x16e40a3844b0332 0x89a03ac4b902e2 0x1d5c12e808101aa)) (q (w 0x7fc0c080750103 0x26c14685950ed6 0x2423a811d0c2e 0xa43ec87d30f86) (w 0x1f3c4b687350b92 0x185c258807f1212 0x21ec2e4800908ea 0x76203ac7c70e6a)))) (q (q (q (w 0x2c407985a71486 0x1ca03fc249037a 0x21c42f7832d064e 0x217433a88d1137e) (w 0xd3c34d8699110a 0x82403f89090f9e 0x15142a78567056a 0xf9c1648049147a)) (q (w 0xf2c1ea899d0e4a 0x21ec03a83b7078a 0x16e42e4802d0e6a 0x1f4c3e387d90fa2) (w 0x47430b80710f92 0xb6014800908ea 0x210c2e481610311 0x1f4024c0290c3a))) (q (q (w 0x187400688430b92 0x29ac52b40718052 0x107423a88f901ea 0xf140c840738012) (w 0x4c09b81c480eb 0x26fc2f8814d0296 0x2494370822d02ba 0x1abc35a866311a2)) (q (w 0x12e42dc83f10d72 0x107403a80728027 0x2423a811d0c2e 0x1b8418440738052) (w 0x8cc0b986b50026 0x202009c4b90186 0x4c3e7407d83fe 0x1f1c3e987c31212))))) (q (q (q (q (w 0xf2c52180f28027 0x4c03d81a90542 0x16543b5818100fa 0x47430b809b051a) (w 0xa43ec800908ea 0x21ec4b685c90f92 0x1f442e480730e6a 0xb421e80710f92)) (q (w 0xbc40ea800e8027 0xc5402c8460805b 0x19c19b88a914c6 0xf3c20d813503e6) (w 0x63202cc19304ae 0x9bc33e88d101ea 0x26c0d382c70196 0x95c01687cf0972))) (q (q (w 0x36c01d800e80e3 0x62c2e480710066 0x1243e487d90fa2 0x95c028802d00b2) (w 0x4c45b80150836 0xa423a811d0c2e 0xb943a640158012 0xa430e800d1086)) (q (w 0x1ec2ea400d802a 0x2423a811d079e 0x172401487d90b72 0xfc42a28092805b) (w 0x18453183070376 0x1d5c0618945001e 0x88428e8323066e 0xf3c20d813505ee)))) (q (q (q (w 0x47430b88b7087a 0x1724014800908ea 0x26d2019c7cf0f92 0x2401680330136) (w 0x1cd401487d90b72 0x5400687d10f92 0x1874064400d8026 0x36014800d030e)) (q (w 0x13dc01387e10111 0x13b447286fc8027 0x151c0d880350282 0x223200ac5e70b3e) (w 0x1d43b280890326 0x20640cb80cb083a 0x9e40c8167030e 0x84c1cb83310449))) (q (q (w 0x15d4459802d842a 0x56c30980a90a66 0x5401385e70b46 0x20ec2d9891b0dee) (w 0x61c23a85470026 0x340cd88091032 0x241e5861d0c2e 0x1d92019c029023a)) (q (w 0xcc21e845502c6 0x9c090804d0136 0x4c37b883b002a 0x61c23a891b0a8e) (w 0x187440488190b66 0x47400680090336 0x13d2009c6170052 0x4c044833b13ca)))))))) (q (q (q (q (q (q (q (w 0x246c43186130b3e 0x66c30b818708ea 0x3408e85470012 0x61a009c61d0052) (w 0x24340e0860d08ea 0x4c1e784fd032a 0x151c00486170c3a 0x4e014800d023a)) (q (w 0xb200ac4f70fc1 0x165429985750422 0x8c255841d018e 0x168c0ad89950912) (w 0x4c06484751236 0x342a380150796 0x185c0048029023a 0x72437583f6804f))) (q (q (w 0x49435a81e3124a 0x1c9405b804b07e2 0xac4598149044a 0x1d5c2ba81650472) (w 0x9c21e851d0726 0xf2c00a89090f9e 0x1f243ec819b133a 0x26c2a3815b0c26)) (q (w 0x1f1c4ca84890046 0x246c2f385a30b3e 0x2400980c908ea 0xa408e800d0c2e) (w 0x14c07f8418802b 0x11d443180150676 0x151c00486170192 0x4c014800d023a)))) (q (q (q (w 0xb4c48681c0802b 0x7c30640238a8e 0x541e784fd0046 0x47400685470026) (w 0x2601480090c2e 0x361e585330ae9 0x1724009c0090b9d 0x251c3e840158b6a)) (q (w 0x96a00ac0151056 0x9d4138801f8302 0x8e11f80f5045e 0x9e07480d30275) (w 0xa612982770259 0x4ec15980db0279 0x6d40ec402b804e 0xac0788113001e))) (q (q (w 0x8c21180270052 0xb600a823f04a6 0xa9400840338c6e 0x2401dc5d7006b) (w 0xaca019c0330093 0x7a025c1d10202 0x3a00fc23f04b2 0x7440df8217014e)) (q (w 0x231414881cd04e2 0x94c11f801f03d6 0x20aa019c6370066 0x1f42026c80d0106) (w 0x14e3e480518106 0x46a02cc0b90b9d 0x6e0a7801f0036 0x1740ed82130049))))) (q (q (q (q (w 0x142c0a18299001e 0x8040c0824900de 0x214027804b0056 0x1a4007c26d01ea) (w 0x4a00ac0150066 0xb44b980150172 0x96004803b002b 0x6e2ef823f0035)) (q (w 0x462eb82a90021 0x28743e8402d8012 0x25cc004802d0077 0xcc00a80250036) (w 0x96004827c802b 0x92435b80651069 0x13c015818100de 0x161c2e480f5010a))) (q (q (w 0x110c00480250b06 0x401780230312 0x28744024033853e 0xce2d980090066) (w 0x175a027c0090bad 0xa2019c0090066 0xac01381170226 0xb2013c249006e)) (q (w 0xa7c02740298066 0x244ba80230057 0xce01488110b92 0x94c46280ed03f5) (w 0xde1448027050e 0xcc4ba880b128e 0x20442e480150012 0x2400880291002)))) (q (q (q (w 0x24026800900a6 0xa60048082802b 0xce014802b0fa1 0x44007c1ad001d) (w 0x2e401e404d8012 0xcc00a8001009a 0x2042019c00900a2 0xcc3e4800f0062)) (q (w 0x1f240048011002a 0x132440b400f8066 0x6e318801a8063 0x6c01ec97312f5) (w 0x1f24007880b0062 0x3e00a80090066 0x1d42d4887d0685 0x6e20e810d0ff2))) (q (q (w 0x2400880230311 0x18cc00d40238056 0x17ac00a8475001e 0x174a00ac02d0046) (w 0x5405c801b805e 0x8e00480010b66 0xda005c00b0141 0x202c2e480091182)) (q (w 0x444058009007a 0x8c4008811002a 0x24029800f0012 0x56004803a801f) (w 0x6840fe40238b6a 0x107c02a80d101ae 0x2438680228063 0xc036806a8047)))))) (q (q (q (q (q (w 0x15643ec89c701ce 0x6fc0e682708007 0x1fc4462809f0522 0xce11f8253003e) (w 0x1d8201bc2c50169 0xc402a86b704ca 0x444218009083e 0x942e4882b0066)) (q (w 0x8c00780090ab2 0xf6019884c8063 0x9c02a82230e5d 0x4d40088067083e) (w 0xc401285c91082 0xec011800f0012 0x2402c85b30012 0x10c47c40318b66))) (q (q (w 0x942e4874508ea 0x3c018841b0046 0x960048036801f 0x3e0048145001d) (w 0x3c014c0290fa1 0x400d80c8801f 0x3c05c80090b66 0x6e01687c8801f)) (q (w 0x8c004802701f1 0x24008800f1022 0x16a007c00f0f92 0x41c0e980f501b2) (w 0x175a011c1af0976 0x28d42c285870d22 0x93c19189210d36 0x234c2d389090f9e)))) (q (q (q (w 0x3d44dd8023052e 0x1f5c3e687350772 0x74c004802b0f8e 0x8e00486a5001e) (w 0xa7c013c00100c5 0x8e01180c9005b 0xc620e80f514ad 0xc4015801d0e69)) (q (w 0x3c0e9802308ea 0x8c02280c88047 0x22c40af40238002 0x19c20f87ef025e) (w 0x8c0248335036e 0x231405f402b801e 0x19c06f81f50422 0xb2018c1d3036e))) (q (q (w 0xc439a40378056 0xdc3e585cb09ca 0x3c01180090056 0x74c26c89ba8047) (w 0x1e4164899c8057 0x15643ec89c70042 0xac01a40218a8e 0x6c42a380090bae)) (q (w 0xb4011c00f0046 0x32011c0230192 0x183405e804102ea 0x151c0e984ef0b3e) (w 0x20ca006c6330362 0xcc09087d90562 0x17a015c023007a 0x2943e7402d84a6))))) (q (q (q (q (w 0xc600480110f8e 0xce3e680250ebd 0xc43eb80250ec5 0x231400c820b0066) (w 0x2540258291015e 0x10a412981d3002e 0xac011800f005a 0xa4408280ae804b)) (q (w 0x94c0e980950096 0x8c0078025036e 0x62400887d8804b 0x42412d40118012) (w 0x13bc0578599036a 0x94c0e980950096 0x3c01285470362 0x231414840258046))) (q (q (w 0x7e12981d3003e 0x94000802f00c5 0x2a012c0250192 0x11d4318823f0132) (w 0x3c01180250022 0x640a2801c8017 0x940118009005a 0x9a005c00b001e)) (q (w 0x400580c9005e 0x94000800f001a 0x2438687c88017 0xb400d400d8016) (w 0x46006800b001e 0x36007800d003d 0x4440585cb0025 0x2e005800d12e6)))) (q (q (q (w 0x3600582a3009d 0x96414e810b0029 0x2c1538253010a 0x340c4823f0b66) (w 0x13a007c0090bae 0x4e0058011854e 0x2c00ac00902ae 0xc0a007c00f0037)) (q (w 0x1544a28a0f01b6 0xa200ec41f09d2 0x11c3e3401f8026 0x5c00e80238f9e) (w 0x2c00680110fa6 0x2c00a801f001e 0xe400b87ce802b 0x110c00484910022))) (q (q (w 0x1dc00b8022804b 0x2401f85d7054e 0x1194012817107f6 0x3400f80150036) (w 0x1f32007c00f0016 0x2c007800911d6 0x5604d804e801f 0x1f5a007c00f0016)) (q (w 0x3e005800f0022 0x3c0e582a700c5 0x1f22007c00b0002 0x3e00780118026) (w 0xe00080030f95 0x48439a82890109 0x43e582450037 0x2ca00fc00b001e))))))) (q (q (q (q (w 0x6c00f88330256 0x271c00087cb0016 0x83200dc00f0ab2 0x175c00582ab0252) (w 0x7e009800d0012 0x6c00780210005 0x1f642ac89c701ce 0x4c4e380dd001e)) (q (w 0xe00785590016 0xaf41918a1f04b5 0x78434d80650696 0x142c18587034a) (w 0x1f3c48488ff040a 0x743e38029002e 0x24155801901ea 0x342eb84430016))) (q (q (w 0x276c39240058012 0x1774462817f0a66 0x1204003860b0c0e 0x123424883b708fa) (w 0x1e232800f0012 0x5c02b80c11211 0xfcc3e880f5016e 0x161c2e4801907de)) (q (w 0x175c2e782a30556 0x1400386d3110a 0x16cc00580090886 0x7c00180130f9a) (w 0xc47587ca8007 0x54000800b0012 0x110016 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h44 h52 h60 h81 h91 h92 h96 h106 h127 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2080349 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4103 u106 106),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1062 85),(R Z2192 u44 44),Z3208⟩,⟨Z308,(R Z1335 u92 92),(R u127 Z2425 127),Z3568⟩,⟨(R u91 Z558 91),(R u101 (R u65 Z1698 65) 101),Z2683,Z3840⟩,⟨Z789,Z1905,(R u57 Z2918 57),Z3999⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4127,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1111 85),Z2267,Z3279⟩,⟨(R u1 Z411 1),Z1408,Z2472,Z3658⟩,⟨Z604,(R Z1763 u106 106),Z2764,Z3900⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1970 37),(R u121 Z2940 121),Z4028⟩⟩,⟨⟨⟨Z139,Z4150,Z139,Z139⟩,Z1202,Z2336,Z3322⟩,⟨Z471,Z1512,(R Z2562 u52 52),Z3721⟩,⟨(R Z666 u69 69),Z1813,Z2803,Z3931⟩,⟨Z929,Z2042,(R u57 Z2956 57),Z4048⟩⟩,⟨⟨Z183,(R u121 (R u91 Z1274 91) 121),(R Z2380 u106 106),Z3454⟩,⟨Z512,(R u127 (R u91 Z1592 91) 127),(R Z2618 u52 52),Z3780⟩,⟨Z747,Z1868,(R Z2885 u52 52),Z3954⟩,⟨Z1003,(R u57 Z2070 57),(R u121 Z3137 121),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4112,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2201,(R u127 Z3252 127)⟩,⟨(R Z349 u69 69),Z1339,Z2435,Z3586⟩,⟨Z577,Z1724,Z2692,Z3868⟩,⟨Z796,(R u101 Z1932 101),(R u57 Z2922 57),Z4009⟩⟩,⟨⟨⟨Z87,Z4133,Z87,Z87⟩,Z1154,(R (R Z2275 u106 106) u124 124),(R u60 Z3283 60)⟩,⟨(R u65 Z437 65),(R u60 Z1413 60),Z2481,Z3668⟩,⟨(R Z614 u92 92),Z1773,Z2790,Z3908⟩,⟨Z899,(R u101 Z1987 101),(R u121 Z2944 121),(R Z4035 u96 96)⟩⟩,⟨⟨⟨Z159,Z4158,Z159,Z159⟩,Z1218,Z2347,Z3331⟩,⟨Z477,Z1532,Z2581,Z3752⟩,⟨Z678,(R (R Z1839 u44 44) u52 52),Z2838,Z3935⟩,⟨Z936,Z2049,(R u60 (R u57 Z3001 57) 60),(R (R Z4068 u96 96) u106 106)⟩⟩,⟨⟨Z189,Z1299,Z2395,Z3467⟩,⟨(R u91 Z541 91),(R u127 (R u91 Z1598 91) 127),Z2627,Z3786⟩,⟨Z753,(R u37 Z1875 37),Z2893,Z3964⟩,⟨Z1019,(R u121 Z2106 121),(R u121 Z3150 121),Z4086⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4117 u106 106),Z35,Z35⟩,(R u85 Z1103 85),(R Z2217 u123 123),(R u127 (R Z3260 u123 123) 127)⟩,⟨Z375,(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z2458 u44 44),Z3619⟩,⟨(R Z591 u44 44),Z1735,(R u37 (R u21 Z2710 21) 37),Z3877⟩,⟨Z814,(R u101 Z1937 101),(R u57 Z2927 57),Z4020⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4137,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1167 85),(R u101 Z2304 101),(R u127 Z3293 127)⟩,⟨(R u65 Z447 65),(R u85 Z1481 85),Z2485,Z3708⟩,⟨Z618,Z1796,Z2794,Z3922⟩,⟨Z921,(R u101 Z1999 101),(R u60 (R u57 Z2948 57) 60),(R Z4039 u106 106)⟩⟩,⟨⟨Z173,Z1227,Z2365,Z3385⟩,⟨Z486,Z1544,Z2588,Z3758⟩,⟨Z700,Z1845,(R u127 Z2849 127),Z3941⟩,⟨(R u91 Z970 91),Z2055,(R (R u60 (R Z3074 u52 52) 60) u188 188),(R Z4072 u96 96)⟩⟩,⟨⟨Z261,Z1310,(R u127 Z2411 127),Z3503⟩,⟨(R u91 Z546 91),Z1629,(R Z2644 u123 123),Z3816⟩,⟨Z777,(R u101 Z1890 101),Z2906,Z3979⟩,⟨(R Z1037 u92 92),(R Z2139 u44 44),Z3173,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4122 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1107 85),(R Z2222 u123 123),(R u60 Z3275 60)⟩,⟨Z403,(R (R u91 Z1393 91) u123 123),Z2466,Z3652⟩,⟨Z596,Z1757,(R u101 (R u85 Z2742 85) 101),Z3891⟩,⟨(R Z824 u96 96),Z1958,(R u121 Z2932 121),Z4024⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4144,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,(R u101 Z2320 101),Z3317⟩,⟨Z463,(R u85 Z1493 85),(R u57 Z2490 57),Z3715⟩,⟨(R Z643 u5 5),Z1801,Z2798,Z3927⟩,⟨Z925,Z2028,(R u57 Z2952 57),Z4043⟩⟩,⟨⟨Z178,(R u57 Z1245 57),Z2375,Z3433⟩,⟨Z497,(R Z1550 u96 96),Z2593,Z3764⟩,⟨Z724,Z1854,Z2859,Z3947⟩,⟨(R u91 Z982 91),Z2059,(R (R u60 (R (R Z3078 u44 44) u52 52) 60) u188 188),(R Z4077 u96 96)⟩⟩,⟨⟨Z291,Z1314,(R u127 Z2416 127),Z3543⟩,⟨Z551,(R u37 (R u1 Z1672 1) 37),Z2676,Z3829⟩,⟨Z781,(R u101 Z1896 101),Z2911,Z3990⟩,⟨(R Z1041 u92 92),(R Z2143 u44 44),Z3193,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4105,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1064 85),(R Z2193 u44 44),Z3209⟩,⟨Z309,(R Z1336 u92 92),(R u127 Z2427 127),Z3569⟩,⟨Z560,(R u101 (R u65 Z1703 65) 101),Z2685,Z3854⟩,⟨Z792,(R u37 Z1906 37),(R u57 Z2919 57),Z4001⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4128,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1112 85),(R (R Z2270 u106 106) u124 124),Z3280⟩,⟨(R u1 Z417 1),(R u60 Z1409 60),Z2474,Z3661⟩,⟨Z606,Z1765,Z2765,Z3901⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1972 37),(R u121 Z2941 121),Z4029⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,Z1204,Z2341,Z3325⟩,⟨Z472,Z1513,(R Z2565 u52 52),Z3722⟩,⟨(R Z668 u69 69),Z1814,Z2804,Z3932⟩,⟨(R Z930 u81 81),Z2043,(R u121 Z2977 121),(R Z4065 u96 96)⟩⟩,⟨⟨Z184,(R u121 (R u91 Z1277 91) 121),(R Z2381 u106 106),Z3458⟩,⟨Z519,(R u127 Z1595 127),(R Z2619 u52 52),Z3782⟩,⟨Z748,Z1869,Z2888,Z3957⟩,⟨(R Z1014 u52 52),(R u57 Z2074 57),(R u121 Z3138 121),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4114 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,Z2205,(R u127 Z3257 127)⟩,⟨(R Z350 u69 69),(R Z1340 u92 92),Z2438,Z3609⟩,⟨Z579,Z1726,(R Z2694 u124 124),Z3874⟩,⟨Z804,(R u101 Z1933 101),(R u57 Z2923 57),Z4013⟩⟩,⟨⟨⟨Z88,Z4134,Z88,Z88⟩,(R u85 Z1156 85),(R u37 Z2278 37),Z3284⟩,⟨(R u65 Z440 65),(R u60 Z1414 60),Z2482,Z3670⟩,⟨(R Z615 u92 92),Z1774,Z2791,Z3914⟩,⟨Z901,(R u101 Z1995 101),(R (R u121 Z2945 121) u123 123),Z4036⟩⟩,⟨⟨⟨Z160,Z4159,Z160,Z160⟩,Z1220,Z2348,Z3339⟩,⟨Z478,Z1533,Z2583,Z3754⟩,⟨Z694,(R (R Z1842 u44 44) u52 52),Z2839,Z3936⟩,⟨(R Z957 u27 27),Z2051,(R u60 (R u57 Z3002 57) 60),(R Z4069 u96 96)⟩⟩,⟨⟨Z190,Z1300,Z2400,Z3491⟩,⟨Z542,(R u127 Z1599 127),Z2639,Z3789⟩,⟨Z760,(R u37 Z1879 37),Z2897,(R Z3966 u96 96)⟩,⟨Z1027,(R Z2112 u106 106),Z3158,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4118 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1104 85),(R Z2219 u123 123),(R u127 (R Z3262 u123 123) 127)⟩,⟨Z379,(R (R (R u91 Z1390 91) u92 92) u123 123),(R Z2461 u44 44),Z3620⟩,⟨Z592,Z1750,(R u37 (R u21 Z2716 21) 37),Z3878⟩,⟨Z816,(R u101 Z1939 101),(R u57 Z2928 57),Z4021⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4139,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1168 85),(R u101 Z2307 101),(R u127 Z3298 127)⟩,⟨(R u65 Z450 65),(R u85 Z1482 85),Z2486,Z3710⟩,⟨Z619,Z1797,Z2795,Z3923⟩,⟨Z922,(R u101 Z2000 101),(R u60 (R u57 Z2949 57) 60),Z4040⟩⟩,⟨⟨Z175,(R Z1229 u96 96),Z2369,Z3399⟩,⟨Z488,Z1545,Z2589,Z3759⟩,⟨Z719,Z1848,(R u127 Z2850 127),Z3943⟩,⟨(R u91 Z971 91),Z2056,(R (R u60 (R Z3075 u44 44) 60) u188 188),(R Z4073 u96 96)⟩⟩,⟨⟨Z262,Z1311,Z2413,Z3509⟩,⟨Z547,Z1632,(R Z2645 u123 123),Z3823⟩,⟨Z778,(R u101 Z1891 101),Z2907,Z3981⟩,⟨Z1038,(R Z2140 u44 44),Z3179,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4124,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1108 85),Z2254,(R u60 Z3276 60)⟩,⟨Z405,Z1405,Z2468,Z3653⟩,⟨Z598,(R Z1759 u106 106),(R u101 (R u85 Z2745 85) 101),Z3895⟩,⟨(R Z827 u96 96),(R u37 Z1959 37),(R u121 Z2933 121),Z4025⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4146,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1192,Z2325,Z3318⟩,⟨Z465,Z1496,(R u121 Z2516 121),Z3716⟩,⟨Z651,Z1808,Z2799,Z3928⟩,⟨Z926,Z2029,(R u57 Z2953 57),Z4044⟩⟩,⟨⟨Z179,(R u121 (R u91 Z1265 91) 121),(R Z2376 u106 106),Z3436⟩,⟨Z499,Z1553,Z2594,Z3775⟩,⟨Z731,Z1865,Z2861,Z3948⟩,⟨(R Z985 u81 81),Z2060,Z3105,Z4079⟩⟩,⟨⟨Z292,Z1331,(R u127 Z2418 127),Z3547⟩,⟨(R u91 Z554 91),(R u37 (R u1 Z1677 1) 37),Z2677,Z3830⟩,⟨Z783,(R u101 Z1898 101),(R u57 Z2914 57),Z3993⟩,⟨(R u21 Z1046 21),Z2170,Z3205,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4107,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),(R Z2194 u44 44),Z3210⟩,⟨(R Z326 u5 5),(R Z1337 u92 92),(R u127 Z2428 127),Z3570⟩,⟨Z565,(R u101 (R u65 Z1704 65) 101),Z2686,Z3861⟩,⟨Z793,(R u37 Z1912 37),(R u57 Z2920 57),Z4003⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4129,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1132 21),(R (R Z2272 u106 106) u124 124),(R u60 Z3281 60)⟩,⟨Z429,(R u60 Z1410 60),Z2475,Z3663⟩,⟨(R Z612 u92 92),Z1770,Z2770,(R Z3903 u96 96)⟩,⟨Z883,(R u101 Z1985 101),(R u121 Z2942 121),Z4030⟩⟩,⟨⟨⟨Z148,Z4154,Z148,Z148⟩,Z1214,Z2342,Z3327⟩,⟨Z474,Z1516,(R Z2567 u52 52),Z3724⟩,⟨(R Z670 u69 69),Z1817,Z2806,Z3933⟩,⟨(R Z932 u81 81),Z2045,(R u121 Z2979 121),(R Z4066 u96 96)⟩⟩,⟨⟨Z186,Z1288,Z2382,Z3462⟩,⟨Z525,(R u91 Z1596 91),Z2620,Z3783⟩,⟨Z749,Z1870,Z2889,Z3959⟩,⟨Z1016,(R u57 Z2076 57),(R u127 (R u121 Z3143 121) 127),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4115 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1083 21),Z2207,(R u127 (R Z3258 u123 123) 127)⟩,⟨(R Z352 u69 69),(R u91 Z1381 91),(R Z2456 u44 44),Z3615⟩,⟨(R Z587 u44 44),Z1729,(R Z2695 u124 124),Z3875⟩,⟨Z808,(R u101 Z1934 101),(R u57 Z2924 57),Z4017⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4135,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1157 85),(R u37 Z2290 37),(R Z3288 u63 63)⟩,⟨(R u65 Z441 65),(R Z1415 u27 27),Z2483,Z3689⟩,⟨(R Z616 u92 92),Z1775,Z2792,Z3918⟩,⟨Z904,(R u101 Z1996 101),Z2946,Z4037⟩⟩,⟨⟨⟨Z161,Z4163,Z161,Z161⟩,Z1221,Z2358,Z3341⟩,⟨Z479,Z1536,Z2586,Z3755⟩,⟨Z697,(R (R Z1843 u44 44) u52 52),(R u127 Z2840 127),Z3938⟩,⟨(R u91 Z967 91),Z2053,(R u57 Z3013 57),(R Z4070 u96 96)⟩⟩,⟨⟨Z247,Z1302,(R Z2406 u63 63),Z3495⟩,⟨(R u91 Z544 91),Z1613,(R Z2641 u123 123),Z3791⟩,⟨Z770,(R u37 (R Z1888 u5 5) 37),Z2900,Z3967⟩,⟨Z1034,Z2135,Z3160,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4119 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1105 85),(R Z2220 u123 123),(R u127 (R Z3263 u123 123) 127)⟩,⟨Z400,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2462,Z3632⟩,⟨Z593,Z1751,(R u37 (R u21 Z2719 21) 37),Z3881⟩,⟨Z818,(R u101 Z1941 101),(R u57 Z2929 57),Z4022⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4141,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),(R u101 Z2310 101),Z3304⟩,⟨Z455,(R u85 Z1487 85),Z2487,Z3712⟩,⟨Z621,Z1799,Z2796,(R Z3925 u96 96)⟩,⟨Z923,Z2009,(R u60 (R u57 Z2950 57) 60),Z4041⟩⟩,⟨⟨Z176,(R Z1232 u96 96),Z2370,Z3401⟩,⟨Z491,Z1546,Z2590,Z3760⟩,⟨Z720,Z1849,Z2851,Z3944⟩,⟨Z972,Z2057,(R (R u60 (R (R Z3076 u44 44) u52 52) 60) u188 188),(R Z4074 u96 96)⟩⟩,⟨⟨(R Z270 u5 5),Z1312,(R u127 Z2414 127),Z3521⟩,⟨(R u91 Z548 91),Z1659,(R Z2646 u123 123),Z3827⟩,⟨Z779,(R u101 Z1894 101),Z2909,Z3983⟩,⟨(R Z1039 u92 92),(R Z2141 u44 44),Z3180,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4125,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1109 85),Z2256,(R u60 Z3277 60)⟩,⟨Z406,Z1406,Z2470,Z3654⟩,⟨Z600,(R Z1760 u106 106),(R u101 (R u85 Z2746 85) 101),Z3896⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1961 37),(R u121 Z2934 121),Z4026⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4148,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1200,Z2329,Z3319⟩,⟨Z466,Z1500,(R Z2537 u81 81),Z3718⟩,⟨Z654,Z1809,Z2801,(R Z3929 u106 106)⟩,⟨Z927,Z2030,(R u57 Z2954 57),Z4045⟩⟩,⟨⟨Z181,(R u121 Z1268 121),(R Z2377 u106 106),Z3445⟩,⟨Z502,(R (R Z1575 u27 27) u63 63),(R Z2615 u52 52),Z3776⟩,⟨Z737,Z1866,(R Z2880 u52 52),Z3951⟩,⟨Z989,Z2064,(R u57 Z3112 57),Z4080⟩⟩,⟨⟨(R Z297 u69 69),Z1332,(R u127 Z2420 127),Z3563⟩,⟨(R u91 Z555 91),(R u37 (R u1 Z1678 1) 37),Z2679,Z3832⟩,⟨Z785,(R u101 Z1901 101),(R u57 Z2915 57),(R Z3995 u106 106)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2188,Z3206,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4110,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1073 85),(R Z2195 u44 44),(R u127 Z3247 127)⟩,⟨(R Z347 u69 69),(R Z1338 u92 92),Z2430,Z3582⟩,⟨Z568,Z1712,Z2689,Z3866⟩,⟨Z794,(R u37 Z1915 37),(R u57 Z2921 57),Z4006⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4131,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),(R (R Z2273 u106 106) u124 124),(R u60 Z3282 60)⟩,⟨(R u65 Z434 65),(R u60 Z1412 60),Z2476,Z3665⟩,⟨Z613,Z1771,Z2777,(R Z3907 u106 106)⟩,⟨Z898,(R u101 Z1986 101),(R u121 Z2943 121),Z4032⟩⟩,⟨⟨⟨Z151,Z4155,Z151,Z151⟩,Z1215,Z2346,Z3328⟩,⟨Z475,Z1519,Z2574,Z3733⟩,⟨Z671,Z1818,(R u127 Z2837 127),Z3934⟩,⟨(R Z934 u81 81),Z2048,(R u121 Z2981 121),(R Z4067 u96 96)⟩⟩,⟨⟨Z187,Z1290,Z2389,Z3463⟩,⟨Z530,(R u127 (R u91 Z1597 91) 127),Z2626,Z3784⟩,⟨Z751,(R u37 Z1873 37),Z2891,Z3963⟩,⟨Z1018,(R u121 Z2102 121),(R u127 (R u121 Z3144 121) 127),Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4116 u106 106),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1086 21),Z2214,(R u127 (R Z3259 u123 123) 127)⟩,⟨Z353,(R u91 Z1384 91),(R Z2457 u44 44),Z3617⟩,⟨(R Z588 u44 44),Z1732,(R Z2699 u124 124),Z3876⟩,⟨Z810,(R u101 Z1936 101),(R u57 Z2926 57),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4136,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1166 85),Z2299,(R u127 Z3292 127)⟩,⟨(R u65 Z443 65),(R u85 Z1475 85),Z2484,Z3707⟩,⟨(R Z617 u92 92),Z1785,Z2793,Z3920⟩,⟨Z920,(R u101 Z1998 101),(R u60 (R u57 Z2947 57) 60),Z4038⟩⟩,⟨⟨Z172,Z1224,Z2359,Z3372⟩,⟨Z480,Z1543,Z2587,Z3756⟩,⟨Z698,(R (R Z1844 u44 44) u52 52),(R u127 Z2841 127),Z3940⟩,⟨Z969,Z2054,(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u188 188),(R Z4071 u96 96)⟩⟩,⟨⟨Z258,Z1309,Z2409,Z3500⟩,⟨Z545,Z1625,(R Z2642 u123 123),Z3810⟩,⟨Z775,(R u101 Z1889 101),Z2905,Z3977⟩,⟨(R Z1036 u92 92),(R Z2138 u44 44),Z3172,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4120 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1106 85),(R Z2221 u123 123),Z3264⟩,⟨Z402,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2465,Z3641⟩,⟨Z595,Z1754,(R u101 (R u85 Z2736 85) 101),Z3889⟩,⟨Z821,Z1957,(R u121 Z2931 121),(R Z4023 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4143,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1171 85),(R u101 Z2317 101),(R (R Z3316 u96 96) u124 124)⟩,⟨Z459,(R u85 Z1488 85),Z2488,Z3713⟩,⟨Z622,Z1800,Z2797,Z3926⟩,⟨Z924,Z2011,(R u57 Z2951 57),Z4042⟩⟩,⟨⟨Z177,Z1235,Z2371,Z3412⟩,⟨Z496,(R Z1547 u96 96),Z2591,Z3763⟩,⟨Z723,Z1851,Z2855,(R Z3946 u96 96)⟩,⟨(R u91 Z980 91),Z2058,(R (R u60 (R (R Z3077 u44 44) u52 52) 60) u188 188),(R Z4075 u96 96)⟩⟩,⟨⟨Z287,Z1313,Z2415,Z3524⟩,⟨(R u91 Z550 91),(R u37 (R u1 Z1666 1) 37),Z2674,Z3828⟩,⟨Z780,(R u101 Z1895 101),Z2910,(R Z3987 u96 96)⟩,⟨(R Z1040 u92 92),Z2142,Z3181,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4126,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1110 85),Z2258,Z3278⟩,⟨(R u1 Z408 1),(R u60 Z1407 60),Z2471,Z3656⟩,⟨Z602,(R Z1762 u106 106),Z2753,Z3897⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1969 37),(R u121 Z2939 121),Z4027⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4149,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1201,Z2335,Z3321⟩,⟨Z469,Z1504,Z2541,Z3719⟩,⟨(R Z665 u69 69),Z1811,Z2802,Z3930⟩,⟨Z928,Z2035,(R u57 Z2955 57),Z4046⟩⟩,⟨⟨Z182,(R u121 Z1271 121),(R Z2378 u106 106),Z3451⟩,⟨(R Z510 u106 106),(R u91 Z1591 91),(R Z2616 u52 52),Z3778⟩,⟨Z745,Z1867,(R Z2882 u52 52),Z3952⟩,⟨Z991,(R u57 Z2067 57),(R u127 (R u121 Z3132 121) 127),(R Z4081 u106 106)⟩⟩,⟨⟨Z305,Z1334,(R u127 Z2424 127),Z3564⟩,⟨(R u91 Z557 91),(R u101 (R u65 Z1692 65) 101),Z2680,Z3833⟩,⟨Z786,(R u101 (R Z1904 u69 69) 101),(R u57 Z2917 57),Z3997⟩,⟨(R u85 Z1060 85),(R Z2191 u44 44),Z3207,Z4100⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
