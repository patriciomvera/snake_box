import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2733471 : Store4 := (node (node (node (node (node (lf 57349) (lf 1351717) (lf 47833655336967) (lf 16040911055)) (node (lf 110512261111941) (lf 15906250925) (lf 6375989319) (lf 3293443)) (node (lf 10182836931262867980292) (lf 846776247694688404) (lf 123709622509721) (lf 3277117)) (node (lf 102814874558611) (lf 7084401006900703232156) (lf 123709957996704) (lf 3506559))) (node (node (lf 11074084997) (lf 56628003282983) (lf 963883583378350214) (lf 130857723297968)) (node (lf 774704907479523460) (lf 4228243471) (lf 44535388905489) (lf 3277077)) (node (lf 30238247673875) (lf 12282306713) (lf 53332555702301) (lf 3490121)) (node (lf 10478164998020038606860) (lf 69823216672799) (lf 61029942616135) (lf 100066161770526))) (node (node (lf 79187223900077411688054791) (lf 127005875364007) (lf 8560262142083443769540) (lf 16980599003)) (node (lf 927837190414786694) (lf 35737416622097) (lf 14027399313) (lf 3522847)) (node (lf 87421443301511) (lf 12819325083) (lf 69825364418591) (lf 3293533)) (node (lf 10551960982613777399830) (lf 140200551833759) (lf 57731273498665) (lf 123157516910646))) (node (node (lf 22541666164741) (lf 8560081976655523119240) (lf 7315529805) (lf 210015244632158)) (node (lf 1812111379) (lf 11879653521) (lf 52232641372183) (lf 3457327)) (node (lf 1261021641035644936) (lf 106115557187765) (lf 140202699514015) (lf 3285391)) (node (lf 106113677910169) (lf 42336097181701) (lf 16980484325) (lf 106113677910169)))) (node (node (node (lf 1204359) (lf 10773348927599370608644) (lf 12027736550504854511622) (lf 16040714415)) (node (lf 7379454317793767399558) (lf 12684992653) (lf 14966989007) (lf 3482023)) (node (lf 12147925139) (lf 170428463505430) (lf 123709622395033) (lf 3440961)) (node (lf 120407194820755) (lf 1564735) (lf 15436906723) (lf 98965710602256))) (node (node (lf 11074183301) (lf 56628540203047) (lf 44535120453641) (lf 129757943038128)) (node (lf 17043571204103) (lf 12819243183) (lf 123709085573321) (lf 3424537)) (node (lf 47830836387863) (lf 12953395353) (lf 1826911) (lf 3260747)) (node (lf 86322065875085) (lf 140200686117051) (lf 1612349146718330918) (lf 125354929586206))) (node (node (lf 13355786375) (lf 1035923583082487942) (lf 8560262142083443769480) (lf 16846119099)) (node (lf 10035389073414974177288) (lf 11215841098488869093392) (lf 1728659) (lf 3326247)) (node (lf 118207768879239) (lf 9224227824150620029082) (lf 123710025162959) (lf 3408225)) (node (lf 122606218076311) (lf 9371810785588751483038) (lf 15638257893) (lf 1638472))) (node (node (lf 40134926016521) (lf 1532077) (lf 14027432133) (lf 140203773386943)) (node (lf 10403111059) (lf 12550840499) (lf 1540282755446259734) (lf 3309873)) (node (lf 153933305774088) (lf 139100906021045) (lf 1843297) (lf 3252619)) (node (lf 123708011454623) (lf 125907840344261) (lf 16980484269) (lf 123708011454623)))) (node (node (node (lf 4630585349) (lf 99517413499013) (lf 127008023060679) (lf 140203773255855)) (node (lf 9887797121270329483268) (lf 1433647) (lf 13893165199) (lf 3490055)) (node (lf 12147957909) (lf 12819292311) (lf 1558297154291458074) (lf 3547567)) (node (lf 981886983818403986) (lf 35738356211759) (lf 128108474179749) (lf 1245208))) (node (node (lf 1105927) (lf 10847144912193109417990) (lf 12101532526851584983048) (lf 1859795)) (node (lf 96216999387271) (lf 11745419407) (lf 14027448465) (lf 3293467)) (node (lf 47832446984211) (lf 105565331456152) (lf 53332690001999) (lf 3359063)) (node (lf 720662262378037388) (lf 106115691307167) (lf 131407143297191) (lf 1376296))) (node (node (lf 13355901063) (lf 10920940888539839889416) (lf 181425459019852) (lf 139105067180221)) (node (lf 6493974569610265067656) (lf 106114751783057) (lf 14161584277) (lf 3506473)) (node (lf 118209782145171) (lf 68723839311931) (lf 123710025097375) (lf 3539297)) (node (lf 8191210140627843104918) (lf 175926223028284) (lf 15638257833) (lf 1867876))) (node (node (lf 110510650499207) (lf 3288703013) (lf 13758931085) (lf 140203706269886)) (node (lf 15944596496403) (lf 1482805) (lf 999917878962176150) (lf 3424565)) (node (lf 7969714099905612644488) (lf 139101174472885) (lf 193520556818524) (lf 3375485)) (node (lf 123705863938193) (lf 15369609413) (lf 130307497500845) (lf 123705863938193)))) (node (node (node (lf 4630683653) (lf 1026915284316102788) (lf 118211393151111) (lf 15906709713)) (node (lf 112710479126669) (lf 7449485359) (lf 8781650092566125265038) (lf 3440913)) (node (lf 12147925125) (lf 12282405033) (lf 68725987057755) (lf 3227975)) (node (lf 51131384569883) (lf 69823350956079) (lf 1044961022799544484) (lf 100066027552796))) (node (node (lf 1543626759) (lf 100616656707719) (lf 128106595147973) (lf 1024101)) (node (lf 113811198713999) (lf 16040452239) (lf 123709085556881) (lf 3440925)) (node (lf 84023517546408279781031942) (lf 4094124059) (lf 53332689936415) (lf 3539287)) (node (lf 846764701413179532) (lf 140200551866551) (lf 1071984270166769830) (lf 1474612))) (node (node (lf 13745036271623) (lf 11879653543) (lf 14631420108) (lf 139105000063164)) (node (lf 7674638256168252850312) (lf 106114751766673) (lf 118761350267028) (lf 3244331)) (node (lf 118209782145159) (lf 35738221912093) (lf 140202699612319) (lf 3539303)) (node (lf 88521357631633) (lf 12953559201) (lf 15638012073) (lf 88521357631633))) (node (node (lf 84122371432581) (lf 7315234829) (lf 5436465223) (lf 3195139)) (node (lf 29139004497941) (lf 12685058213) (lf 15101272279) (lf 3424567)) (node (lf 10404369013426501148690) (lf 103915996946589) (lf 123710025113761) (lf 3359103)) (node (lf 123708011454609) (lf 1630279) (lf 69826438291503) (lf 123708011454609))))) (node (node (node (node (lf 141838207991812) (lf 55528357437477) (lf 56629748359175) (lf 16040911023)) (node (lf 92919001391241) (lf 12684992677) (lf 5302181903) (lf 3326211)) (node (lf 10268876947) (lf 1499191) (lf 15101272265) (lf 3350935)) (node (lf 120407060603027) (lf 9298023808194401697964) (lf 1013431976446263456) (lf 3539327))) (node (node (lf 10000375941) (lf 30239321546759) (lf 1035941177416278150) (lf 1071986469257216176)) (node (lf 918828891648401540) (lf 7449600047) (lf 53331750363153) (lf 3277079)) (node (lf 47830433718291) (lf 12953493673) (lf 68725987057693) (lf 3539273)) (node (lf 10478164998020038557708) (lf 69823216607263) (lf 57731273252903) (lf 105563719991326))) (node (node (lf 9597689991) (lf 127005338427527) (lf 7969930299079227113608) (lf 16980598971)) (node (lf 1187857) (lf 35737416605737) (lf 15101206673) (lf 3178789)) (node (lf 100615985504407) (lf 16845889723) (lf 123710025195735) (lf 3342685)) (node (lf 10551960982613777399822) (lf 140200551768223) (lf 57731273269289) (lf 1490998))) (node (node (lf 40133852209157) (lf 385069) (lf 6241755205) (lf 210015244632126)) (node (lf 1812127763) (lf 12953460881) (lf 188022797295686) (lf 3178801)) (node (lf 1261021641035644936) (lf 106115557187741) (lf 9371954918371161194702) (lf 3309935)) (node (lf 123705863954585) (lf 55530236715013) (lf 15906676941) (lf 123705863954585)))) (node (node (node (lf 9798992004) (lf 125905692598437) (lf 118211393167559) (lf 140203773452495)) (node (lf 7379454317793767399556) (lf 15906349229) (lf 16040730831) (lf 3514795)) (node (lf 86321931657349) (lf 170427993604118) (lf 1008925627905540248) (lf 3473729)) (node (lf 120409073901723) (lf 35738356244535) (lf 1876069) (lf 1179664))) (node (node (lf 13221666949) (lf 56628540137479) (lf 57729796874249) (lf 2056419)) (node (lf 9961593105863934074886) (lf 11879702671) (lf 14027448521) (lf 3473689)) (node (lf 30238247673863) (lf 105565331554472) (lf 53332690034775) (lf 3293515)) (node (lf 103914386186381) (lf 106115691372719) (lf 1612345848116068390) (lf 1294366))) (node (node (lf 11208351879) (lf 1035927981531652230) (lf 8560262142083443753096) (lf 2072701)) (node (lf 10035389090457605750796) (lf 11215908654132681342992) (lf 14698602707) (lf 3408169)) (node (lf 118209782161559) (lf 1548349) (lf 140202833862871) (lf 3440993)) (node (lf 105014032031887) (lf 1581121) (lf 128108608659657) (lf 1753174))) (node (node (lf 40134926082057) (lf 1532079) (lf 15906513101) (lf 140204511707358)) (node (lf 12013756563) (lf 12148170899) (lf 1540282755446259734) (lf 3326257)) (node (lf 10268876937) (lf 139100906021021) (lf 53332690051153) (lf 3449251)) (node (lf 88521223381137) (lf 15369576645) (lf 15906480301) (lf 88521223381137)))) (node (node (node (lf 1409392645) (lf 125906229502117) (lf 118210990497927) (lf 1144045712428351662)) (node (lf 86321394720901) (lf 3288719399) (lf 16040845519) (lf 3244301)) (node (lf 99516339626117) (lf 12282290327) (lf 14967070875) (lf 3178821)) (node (lf 981886983952621714) (lf 35738356211743) (lf 130307497435301) (lf 138548666662936))) (node (node (lf 1006706695) (lf 100617059377319) (lf 12101532530700077023240) (lf 1859763)) (node (lf 113809185431687) (lf 16040452263) (lf 123709085556937) (lf 3326235)) (node (lf 47832447049751) (lf 105565197238424) (lf 69825498701911) (lf 3424599)) (node (lf 846764701413228692) (lf 140200686117039) (lf 1071984270166999238) (lf 100067638165556))) (node (node (lf 13356032135) (lf 10920940892388331929608) (lf 1695949) (lf 16980590828)) (node (lf 7674566190327676371080) (lf 12953460911) (lf 14564237461) (lf 3522857)) (node (lf 100615985488007) (lf 35738221977645) (lf 140202833862815) (lf 3359079)) (node (lf 8191210140627843072142) (lf 175926223028272) (lf 15638241481) (lf 1884262))) (node (node (lf 92919001325703) (lf 4094042157) (lf 15906480269) (lf 1148555359906676926)) (node (lf 29138736029715) (lf 33538661720085) (lf 972895731106496662) (lf 3506485)) (node (lf 1269787) (lf 106115557073053) (lf 193520556818512) (lf 3391869)) (node (lf 123708011454621) (lf 13758931077) (lf 1135037413527748780) (lf 123708011454621)))) (node (node (node (lf 4630814725) (lf 1026919682362613892) (lf 127007486173319) (lf 15906709681)) (node (lf 112711552868493) (lf 4228243495) (lf 1712209) (lf 3457297)) (node (lf 6641530511650192507012) (lf 12282405017) (lf 53332555816989) (lf 3375433)) (node (lf 51131384569877) (lf 69823350956063) (lf 1062975421309026468) (lf 123155772080156))) (node (node (lf 4764852231) (lf 127005875314855) (lf 119311039013061) (lf 1024053)) (node (lf 96217938911367) (lf 8781505959783715618958) (lf 14027432081) (lf 3522845)) (node (lf 87421443301523) (lf 4228341787) (lf 69825498701855) (lf 3359067)) (node (lf 1302559) (lf 140200551866527) (lf 1071983720075411622) (lf 139650057355316))) (node (node (lf 22541666164743) (lf 11879653541) (lf 1679437) (lf 16980476092)) (node (lf 7674638256168252833928) (lf 12953460909) (lf 14094467220) (lf 3260715)) (node (lf 6715326495144419672198) (lf 68723839311917) (lf 140202699579599) (lf 3342697)) (node (lf 106113677910173) (lf 869299194305052832) (lf 1049465172316979368) (lf 106113677910173))) (node (node (lf 92918464454789) (lf 11879686309) (lf 6376005711) (lf 3227907)) (node (lf 29138736029701) (lf 12685058197) (lf 14564384969) (lf 3473719)) (node (lf 87421711769747) (lf 139100905971885) (lf 123709958062288) (lf 3383707)) (node (lf 7084274890716363292816) (lf 47834058006599) (lf 69826438094895) (lf 7084274890716363292816))))) (node (node (node (node (lf 1106053) (lf 55528894308389) (lf 56630687948871) (lf 17114718415)) (node (lf 110511187435657) (lf 11611185293) (lf 7449862223) (lf 3350935)) (node (lf 99516339626131) (lf 34638307581975) (lf 15101272217) (lf 3375425)) (node (lf 120409073885339) (lf 9298023808194401632412) (lf 123709555343520) (lf 85771570872336))) (node (node (lf 11074117765) (lf 56628540153895) (lf 1035945575865442438) (lf 130857723101360)) (node (lf 918828892453707908) (lf 91277957943850287122137102) (lf 12396576851988690042896) (lf 3375385)) (node (lf 17044108140551) (lf 12953493657) (lf 68725718491165) (lf 3162443)) (node (lf 88521223397525) (lf 106115691405495) (lf 61029808136231) (lf 117658348077086))) (node (node (lf 10134560903) (lf 127005875298439) (lf 8560226109437932765320) (lf 17114816731)) (node (lf 44533509398537) (lf 35737416605713) (lf 1761491) (lf 3211559)) (node (lf 118208171548823) (lf 12550824091) (lf 140202833862875) (lf 3318163)) (node (lf 10551960982613777367054) (lf 7084410014100092207262) (lf 57731139051561) (lf 123158187999296))) (node (node (lf 22541666230281) (lf 163831125229612) (lf 7315497029) (lf 210015244501054)) (node (lf 10134659219) (lf 7084346957107568115856) (lf 188022797295638) (lf 3211569)) (node (lf 153933305790484) (lf 139101174472891) (lf 9371954918371161129118) (lf 3342703)) (node (lf 106113677910161) (lf 1459221259950268420) (lf 15906676909) (lf 106113677910161)))) (node (node (node (lf 1089541) (lf 125906229469349) (lf 127007486189767) (lf 140203773452463)) (node (lf 1155085) (lf 15906218125) (lf 14966972615) (lf 3547567)) (node (lf 10537345173) (lf 1396149973036613654) (lf 1794139) (lf 3506497)) (node (lf 120409073868947) (lf 35738356244511) (lf 130307497681061) (lf 98966247473176))) (node (node (lf 13221798021) (lf 10846928735012546469894) (lf 12101532530700077023300) (lf 2056403)) (node (lf 9961593105864873598982) (lf 16040468655) (lf 15101206735) (lf 3490073)) (node (lf 47830433718279) (lf 105565331554456) (lf 69825498701915) (lf 3342667)) (node (lf 103914654638229) (lf 106115691372703) (lf 1612349146650951718) (lf 139648580960286))) (node (node (lf 13355835527) (lf 1384489) (lf 647245) (lf 8389369917)) (node (lf 10035389090457605750792) (lf 97318524493969) (lf 14430134419) (lf 3424553)) (node (lf 100615985488019) (lf 35738222026805) (lf 123710025162911) (lf 3490145)) (node (lf 7010483411371519295630) (lf 1441187619047702576) (lf 128108608659625) (lf 139652339056726))) (node (node (lf 84122371432583) (lf 12483674284) (lf 14027432077) (lf 140204511707326)) (node (lf 7748434236364146507923) (lf 12550856883) (lf 122610110881943) (lf 3375413)) (node (lf 14563942553) (lf 106115557138605) (lf 1585320401457348688) (lf 3187075)) (node (lf 123705863938201) (lf 13490495621) (lf 139104127590605) (lf 123705863938201)))) (node (node (node (lf 2483134469) (lf 125906229436549) (lf 127007083520135) (lf 16040960209)) (node (lf 112709673787525) (lf 4228259887) (lf 14966972559) (lf 3211535)) (node (lf 10537312389) (lf 855784546461073558) (lf 16846119067) (lf 3227973)) (node (lf 1286173) (lf 69823350956087) (lf 1062977070778040516) (lf 139648178307096))) (node (node (lf 1543577607) (lf 96218610196615) (lf 12101532530700077006856) (lf 1728691)) (node (lf 96217938927759) (lf 12819226767) (lf 14027432137) (lf 3375389)) (node (lf 47832446984199) (lf 1531963) (lf 53332690001951) (lf 3473751)) (node (lf 846764701413228684) (lf 140200686117023) (lf 1071984270166999206) (lf 105565196386356))) (node (node (lf 7305658333200028598407) (lf 10920940892388331913224) (lf 1794253) (lf 139105000063164)) (node (lf 7674638247921714299016) (lf 11879702673) (lf 14497235140) (lf 3162411)) (node (lf 118208171532423) (lf 35738221977629) (lf 140202699612375) (lf 3424615)) (node (lf 8191210140077751713934) (lf 175926223011888) (lf 15638241449) (lf 2064508))) (node (node (lf 110511187370119) (lf 3288702989) (lf 1062963875027648652) (lf 3162371)) (node (lf 29139004465171) (lf 1387141674136010772) (lf 999917878962077846) (lf 3522869)) (node (lf 32437673631771) (lf 139101174472877) (lf 193520556802128) (lf 3416479)) (node (lf 123705863905425) (lf 15369543813) (lf 1957999) (lf 123705863905425)))) (node (node (node (lf 9463472261) (lf 1026919682631049348) (lf 127008023044231) (lf 15906513073)) (node (lf 112710479093893) (lf 3154436111) (lf 53331750412361) (lf 3522833)) (node (lf 1237015) (lf 12953510057) (lf 68725718605853) (lf 3424585)) (node (lf 10478020865789331144716) (lf 69823216705591) (lf 1062977070777794724) (lf 1277980))) (node (node (lf 2617434119) (lf 127004935774343) (lf 128107668906181) (lf 827445)) (node (lf 113810124955783) (lf 1450033) (lf 15101206729) (lf 3359007)) (node (lf 100615582834835) (lf 12819341499) (lf 69825364451415) (lf 3178845)) (node (lf 52228882882575) (lf 105015642808479) (lf 1908841) (lf 105565330604086))) (node (node (lf 40133852209159) (lf 11342749833) (lf 5436448837) (lf 2089087)) (node (lf 1204243) (lf 11879686289) (lf 14497120404) (lf 3309867)) (node (lf 1253401) (lf 68723839311901) (lf 122609976598687) (lf 3178861)) (node (lf 123705863954589) (lf 1613893) (lf 1941613) (lf 123705863954589))) (node (node (lf 92919001325701) (lf 12685025453) (lf 7449747535) (lf 3252619)) (node (lf 29139004465157) (lf 12148056213) (lf 14564384921) (lf 3506487)) (node (lf 102815008792731) (lf 139100905971869) (lf 1013431976446263456) (lf 3441023)) (node (lf 8265006124671624773784) (lf 56630151028807) (lf 1648378493358686254) (lf 8265006124671624773784))))) (node (node (node (node (lf 1204357) (lf 55528088969221) (lf 56630687883271) (lf 17114718383)) (node (lf 7379454317793297612932) (lf 15906218149) (lf 14027448519) (lf 3449251)) (node (lf 10537312403) (lf 170428463505446) (lf 14564270233) (lf 3408193)) (node (lf 102815008776339) (lf 9298010295745849426076) (lf 15504023779) (lf 86871082516496))) (node (node (lf 13221601413) (lf 56627600613383) (lf 1646665) (lf 130857454665904)) (node (lf 1171471) (lf 11879702695) (lf 12396644407632502292496) (lf 3408153)) (node (lf 30238650343447) (lf 12148088985) (lf 12839492372788972978204) (lf 3244363)) (node (lf 103914654638235) (lf 106115691405471) (lf 1612349146718330950) (lf 123155906297886))) (node (node (lf 11208302727) (lf 819750800968704134) (lf 8560262138234951729288) (lf 17114816699)) (node (lf 10035244958226898321416) (lf 35737416572945) (lf 1794259) (lf 3309863)) (node (lf 100615582834823) (lf 16845856923) (lf 123710025195679) (lf 3375457)) (node (lf 122606352326807) (lf 9371810785588751548590) (lf 1621353597059760168) (lf 1572928))) (node (node (lf 40133852274697) (lf 1433773) (lf 7315496973) (lf 1720444884026638398)) (node (lf 10403094675) (lf 12282405043) (lf 188022327394326) (lf 3244337)) (node (lf 153933305790472) (lf 103916399665309) (lf 9371950412022486253726) (lf 3482023)) (node (lf 123705863954577) (lf 13758963909) (lf 16980484301) (lf 123705863954577)))) (node (node (node (lf 1409359877) (lf 125905424130181) (lf 113812943986823) (lf 131407143362735)) (node (lf 42333143965709) (lf 8707709976289488437388) (lf 16040714439) (lf 3383707)) (node (lf 10268876933) (lf 1396149973036613654) (lf 6241869851) (lf 3522881)) (node (lf 837756402579759250) (lf 69823350956091) (lf 130307766132901) (lf 125354526933016))) (node (node (lf 7231862348606289805445) (lf 10847144907794660253702) (lf 12101424440460528091144) (lf 2056371)) (node (lf 87420906365063) (lf 12819226791) (lf 123709085573265) (lf 3522841)) (node (lf 47832447000599) (lf 100067639099544) (lf 53332690034719) (lf 3178833)) (node (lf 103914386137229) (lf 140200686117047) (lf 131407277777095) (lf 98967321215016))) (node (node (lf 11208417415) (lf 57727649128457) (lf 745551) (lf 1711436585126035516)) (node (lf 10035389090457605734408) (lf 11879702697) (lf 14698569875) (lf 3457321)) (node (lf 118208171532435) (lf 35738222026781) (lf 140202833862863) (lf 3514795)) (node (lf 8191075032088930599054) (lf 1441187619047702576) (lf 15638257865) (lf 1835104))) (node (node (lf 92918464454791) (lf 1417261) (lf 15906480325) (lf 140204511576254)) (node (lf 1220629) (lf 12282388627) (lf 999917878962176198) (lf 3391797)) (node (lf 14563877001) (lf 106115557138589) (lf 1585320401457348688) (lf 3219847)) (node (lf 106113677893777) (lf 125907571875973) (lf 139104127590573) (lf 106113677893777)))) (node (node (node (lf 2483200005) (lf 810742502202318980) (lf 127008023109831) (lf 16040927409)) (node (lf 95118293082253) (lf 3288719375) (lf 16040714383) (lf 3293455)) (node (lf 12147990677) (lf 12953510069) (lf 1126021967331868826) (lf 3342661)) (node (lf 33537051025429) (lf 35738356146207) (lf 1062977070778040484) (lf 86871887822876))) (node (node (lf 2617319431) (lf 127005338443943) (lf 119310502125765) (lf 137454121795762)) (node (lf 113810124972175) (lf 16040583343) (lf 15101206733) (lf 3391773)) (node (lf 84023517438318590189256710) (lf 4228358203) (lf 69825498701903) (lf 3490135)) (node (lf 846763051944411276) (lf 105015911309471) (lf 1044962122311188646) (lf 123157382692916))) (node (node (lf 1122313) (lf 11342766245) (lf 1794255) (lf 16980590780)) (node (lf 7674638256168252850316) (lf 11879686313) (lf 14497235092) (lf 3195179)) (node (lf 118209782210711) (lf 68723839311925) (lf 122610245099679) (lf 3457383)) (node (lf 88521357631641) (lf 12953559217) (lf 128108474212521) (lf 2080894))) (node (node (lf 110512261111943) (lf 7315267629) (lf 1695823) (lf 3187075)) (node (lf 15944596496389) (lf 103915996995749) (lf 999917328870719638) (lf 3359031)) (node (lf 10404369013426366930962) (lf 139101174472861) (lf 123710025179297) (lf 3539325)) (node (lf 123708011454617) (lf 1026932878649892996) (lf 69826438291535) (lf 123708011454617)))) (node (node (node (lf 10000343173) (lf 1368103) (lf 1035945575865450695) (lf 130857723298000)) (node (lf 112711552966797) (lf 7449468967) (lf 53331750395977) (lf 3178773)) (node (lf 17044108140563) (lf 12953510041) (lf 68725987057741) (lf 3457353)) (node (lf 10478164998020038606868) (lf 69823216672815) (lf 1892455) (lf 98966650126366))) (node (node (lf 4764917767) (lf 100617059360903) (lf 119310502109321) (lf 17114833147)) (node (lf 113811198828687) (lf 35737416622121) (lf 123709085524113) (lf 3490079)) (node (lf 118207768879251) (lf 12685107355) (lf 69825364418639) (lf 3277149)) (node (lf 10551960965571011592206) (lf 140200551833775) (lf 57731273498697) (lf 117659958689846))) (node (node (lf 13745036271621) (lf 15637749925) (lf 6241787981) (lf 69826438225983)) (node (lf 1543675923) (lf 12953460905) (lf 1761367) (lf 3326251)) (node (lf 13745439023113) (lf 95509714816837451367415836) (lf 140202699579551) (lf 3309933)) (node (lf 88521357598865) (lf 55530505183301) (lf 1639370194458083372) (lf 88521357598865))) (node (node (lf 110511187370117) (lf 11879686285) (lf 5436465167) (lf 3260675)) (node (lf 10182728842672787832836) (lf 103915996881045) (lf 123709622509769) (lf 3522871)) (node (lf 120407194837147) (lf 139100905906333) (lf 123709958062240) (lf 3473791)) (node (lf 8265006124671490523280) (lf 56630687899719) (lf 17114718439) (lf 8265006124671490523280))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x138a3ecc39307a1 0xd2c32c47db87fe 0x1aa43b5874a8fbb 0x19923f0c5710fbf) (w 0xecc13647e38742 0x1cc427443a98752 0x1f960b386a50d1e 0x11c405147e78a6a)) (q (w 0x1fae29a84e88fd3 0x1c6c3f6c77b0e61 0x1a243ab85aa8fdf 0x89427486898e6a) (w 0x1bda3f8c3ff0b86 0x1fd635287f38ef6 0x1fe60b287f78612 0x1dca3f1c53b0fc5))) (q (q (w 0x18400147738eea 0xae406047fb80b6 0x1ffe31985b48ffb 0x116405280b301a9) (w 0x2006316866a8167 0x135c2f0802b07ed 0x131c320865309aa 0x20163f686a49007)) (q (w 0x20260b3880789ca 0x1ccc343877d0cc9 0x202e31684d68d0f 0x4cc184480d8ca6) (w 0x204631f8652901f 0x1de2409c14509e1 0x1a1c27248158ef6 0x20660998541102f)))) (q (q (q (w 0x206e2a4840b09e9 0x207608c83ed09b1 0x9b23f5c1290fd5 0x1f221d3c3a70762) (w 0x1f2240fc7910a0e 0x1e44410c7cf0a12 0x1ade3ba86b69047 0x135a412c63f0cad)) (q (w 0x7a43e348278222 0x2042414c7cf0f56 0xca43d8482b8bc2 0xdc441243298f8e) (w 0x20be3bd8746905b 0x20ce2b988318ef2 0x20d631f837b0cad 0x1bc241bc3c304d9))) (q (q (w 0xed433746f18ed6 0x1d9c39a48398abe 0x175c2ca483b8eae 0x20be4178730907b) (w 0x1d3c3a6483f89c6 0x15cc420c70d0e9b 0x211620884f29087 0x1352423c68b0f01)) (q (w 0x18fc32a484987ce 0x212e20984f48cab 0x1c12426c3950cc9 0x1fcc382484f8ef6) (w 0x214e0eb81cc90a3 0xa76150829d060d 0x161242ac3e709b9 0x4443dc4857897a))))) (q (q (q (q (w 0x216e2f0865a90b3 0x114436e87450e55 0xdc432b485d84ca 0x99434286de90bf) (w 0x218626284d68dbf 0x9b2431c37d0cad 0x157c40948658c86 0x219e13d826c9027)) (q (w 0x196a434c7750ddd 0x41c26e486b8bce 0xee4136486d87ce 0x1de6427877890df) (w 0x7dc3da484f87a6 0x7b40b848718f6e 0x1d4e3bd875282e3 0x145a439c5e10c3d))) (q (q (w 0x1b7413248758c82 0x78c2a985828dbb 0x1a3c39884e490ef 0xf4243dc74710f3) (w 0xfd426c487d90a2 0x1e3e31c878e90ff 0xc1a440c395060d 0x22161ca888390fa)) (q (w 0x221e366876b0e11 0x1ce2444c5130ac5 0x222e37f84eb0d1a 0x18da446c3eb0b31) (w 0x1cdc271488f8c92 0x14cc18386fd0d16 0x1dac3994891872a 0xf4a449c77d0e67)))) (q (q (q (w 0x1cc427148958736 0x1dac38e47318d1e 0x10cc44bc74b0e3b 0x19aa44dc5731133) (w 0x1dac37c489d8c7e 0x199418386f98efa 0x22861538626913f 0x1b32451c37b04d9)) (q (w 0xda445146cd8ed6 0x229629984e29147 0xf4a453c17f0a2d 0xdfc13648a9872a) (w 0x20c4332436b86d6 0x22b629d85731157 0xd041e348af8736 0x1a0a458c1d3039e))) (q (q (w 0xbac07646838d0a 0x22ce17686368d0b 0x1bf445ac74f0e6d 0x22e61ca889e916f) (w 0xc1a45dc6410c6d 0x1a2e39b868b0dfa 0x15c439bc84107a1 0x20fe41f8570917b)) (q (w 0x116245fc5e30b29 0x189c31084870bd6 0x189c140861e9183 0x231641785709187) (w 0x231e30f88c30be5 0x9661538259048d 0x189a464c64704d9 0x4a43f348cb890e)))))) (q (q (q (q (q (w 0x1c863a787208fcf 0x233612984330da2 0xa357c68d0d5d 0x5a2467c67d0cf6) (w 0x5f40e847e18fc2 0x234e032816691a3 0x1b4a46ac4cb111d 0x1a3437f46d38d1a)) (q (w 0x1bd246bc3070dff 0x225c2ba468d8d1a 0x1b6636c82648deb 0x114246cc06b0861) (w 0xd8413647278e4e 0xde41b3826c86c3 0x19142ac88a691b7 0x237e2f0859691bb))) (q (q (w 0x1bbe37787750d4d 0x1c7a3bac283042d 0x2386355871f8ece 0xf4a471c0930371) (w 0x1f7c2ba48e58e12 0x165a474c16911cf 0x49c18648eb8bde 0x23be3fa816691db)) (q (w 0x19d633b86750005 0x1b3a33bc3a111d9 0x23c635586cf8ece 0x13a2479c80509cd) (w 0x156433948f5823a 0x4ac0b348f78c8a 0x19ec3fd800311f3 0x1dac354467b8cfa)))) (q (q (q (w 0xc32354c7090cfb 0x18fc33647fb8726 0x1e8609487a091f7 0x1ea247ec06302d1) (w 0x1d1c2b847a98c7a 0x24061fa859891ff 0x240e1ea86a902cd 0x1ac0b3490580d6)) (q (w 0x242607d8168920f 0x242e10285c504a1 0x1a3e34786f70615 0x35a37bc17b0365) (w 0x20bc2b9490d812e 0x23840b3490f89d2 0x244616e80d691c3 0x136a489c3f509b9))) (q (q (w 0x1ac485491581de 0x245e0bd80ec9217 0xeec3394919820e 0x247642085749237) (w 0x6ca40cc3a11031 0x1314278491f82fe 0xd1c1a286369243 0xe0e19f8382868b)) (q (w 0x30248dc6471235 0xb1c1ea40c18562 0xc3c45b84e69247 0xd861b68360861f) (w 0xf521b6c4c509b1 0xe6c33248b786ba 0x11ac31049258a82 0x23bc47649278c4e))))) (q (q (q (q (w 0x23c40b44929824e 0x24b603582529257 0x110a497c0b501b1 0x211c33244bf897e) (w 0x9a41e448478d5a 0x1834136493184ce 0x24d62a484ee9267 0x24de0a884cd09e5)) (q (w 0x9b249cc1510015 0x19ba1b1c36306e6 0x1abc0b1493b8aa6 0x24fe14281b8927b) (w 0x25062fb85f910b9 0x16d24a1c4bd0895 0x12cc2c249458b0e 0x1d5e3b38756928f))) (q (q (w 0x160a4a4c4ad0b05 0x16ea4a5c4ad0a92 0x2d415d494d87f2 0x25460be8348929f) (w 0x24824a9c89309c9 0xaa4433495589f2 0x255e08884d890cf 0x25662dd862b0cd9)) (q (w 0x2924adc5ff0cd5 0x1a0c001447388e6 0x257611287d28d07 0x10d24afc54309e9) (w 0xffc187496180d2 0x258e05a81d2861f 0xe12437c3bf10dd 0x1c44387496584d6)))) (q (q (q (w 0x259e01281b88e1f 0x254e2a089531249 0x19b24b4c2c70f15 0x173c224496b9192) (w 0x1dac3aa4449897a 0x178c1f485948eab 0xdd41b2826c8ed7 0x99c135838692db)) (q (w 0x25be2c385b2870f 0x1122360c7110d81 0x181c4644449882a 0x213a4b8c6710cde) (w 0x25c2427c9250736 0x25ce2ff891b106e 0x194c4bac62b0b35 0x9b41dd866e92ef))) (q (q (w 0xa1410c49799192 0x125c3fe497b804a 0x1fa601387e88ffb 0x206a060c04b0181) (w 0x4cc3fd481b89fe 0x1a06340800292fb 0xa33cc6790005 0x1a4402040038cfe)) (q (w 0x19fe36a82648083 0x992348c6d704c9 0x1b8415242658db6 0x1b563928450854b) (w 0x114236bc72908a1 0x1cb422846db8e56 0x144639d851088a3 0x144235ec77b0d79))))))) (q (q (q (q (q (q (w 0x1d9c34d45118ef6 0xa963b382a48d37 0x1afa356c74f0d59 0x1d3c02046bf8e9e) (w 0x1aee38886ba8083 0x19fa34ec7110d39 0x1db436a467f8eda 0x19e63b786788dab)) (q (w 0x1c52348c76f0d21 0x1da438c46e18ed2 0xe3b080028e23 0x1b5a132c76104c9) (w 0x1d1434b46d78ec2 0x1ac63a286b08d2f 0x1a0238ac7450e81 0x1d1436d46818e8a))) (q (q (w 0x1ace38186b28db7 0x1baa364c7030d91 0x115440146eb8e06 0x2ce00280b28e07) (w 0x1c66400860508b1 0xe4c40788510799 0x1ca62a784588e4b 0x203426385e70e32)) (q (w 0xfb4005471989ae 0x135c26e84c90e57 0x174c1f5844a8e5b 0x51c09e800a8e77) (w 0x51e1c9880e827b 0xc223a0c23b0b6d 0x203a3a2c7830dfe 0xadc1e2474f8742)))) (q (q (q (w 0x1d8631f889d0cde 0x153c3b3c4ad0af5 0x1db6264800a8ed3 0xd54392476f904e) (w 0x1dee2fa86628e4b 0x342401c34b07a9 0x10d2407c2a9056a 0x14a427b46f58dea)) (q (w 0x195c140886492ff 0x18fc33742818cb6 0xb64168826c90cb 0x260e09088ce9303) (w 0x13ca4c2c52d0cc9 0x3dc0b449878c5a 0x262e11285a89313 0x25424c6c52f0ae1))) (q (q (w 0xc14129498f85d2 0x132c453430582ce 0x3b24c8c6410aae 0xbac4c9c4cd029e) (w 0xc124cac10502f6 0x1a8a182c6d30d5e 0x4e609c86a38006 0x4ac3414997807a)) (q (w 0x18402d86829333 0x267641885709337 0x1a0c4cfc1210611 0x95412982070446) (w 0x1f0a111c99f1336 0x14b42b8499b862e 0x268e2aa84589343 0x269607782010601))))) (q (q (q (q (w 0x1c024d3c6430cad 0x952132c35f04ca 0x1b3433e8169134a 0x1c061da886486bf) (w 0x2682001c0030d41 0x11c405246a18a36 0x26a609381669343 0x94c07880f7132d)) (q (w 0x1b4c357816902ce 0x26ae01683f6932f 0x26b609080f102c9 0x199a4d7c2250b55) (w 0x88a4d8c3a10a76 0x135a111c6ff0da6 0x46426b49b3822e 0x15742ab8458936b))) (q (q (w 0x26e60788680936f 0x2a3bfc77f0cc1 0x13c4209814f136a 0x21244db89b589de) (w 0x4940b349bb898a 0x4ac4c149bd80b6 0x26fe09383089307 0x212e00581551095)) (q (w 0x26d626284fb1369 0x26b40b380f71331 0x13ec4dd499982d2 0x5a41ee8914935b) (w 0x26b43e4806b086a 0x1b040e04915898a 0x205433249bb8f06 0x11c401383f69383)))) (q (q (q (w 0x270e08b81b909b6 0x45c4e2c4fb09ad 0x53c0aa800a938f 0x24e60ac8938829f) (w 0x272614a82990cc5 0xcc24e5c0ef02d1 0x9424e6c30105ce 0x1abc02d8167007a)) (q (w 0xe9c1ed49cf8da6 0x1dec31249d18bd2 0x1cbe36a872e8ef7 0x104427744a5894a) (w 0x253e1de894e93a7 0x11424eac3c110c9 0xa4c18646eb8dd6 0xc08049d7852a))) (q (q (w 0x40610089cc8007 0x273614c82930b51 0x120624084850b4d 0x189a242c8cf0dcd) (w 0x127439346e78bfe 0x1cfc078852693b3 0x276e39386d7119e 0xe9a4eec4c51389)) (q (w 0x274432d49df8bd2 0xc04317865693a3 0x278e1c7866493c3 0x136a4f2c5ff0ce1) (w 0xce40e149e7898a 0x233c36c838d07a2 0x10ca4dec139137a 0x11f433049e980d6)))))) (q (q (q (q (q (w 0xf424f5c5370ae6 0x13144e349ed871e 0x27be06f8002938f 0xf424f8c02d0015) (w 0x10d24f9c351071a 0x90418a49f58946 0x76427d89c293ef 0x27e6262837d1366)) (q (w 0x16c4e789a502d1 0x16c47c49a58d5e 0x5e00b825091f3 0x9524e7c3dd13cd) (w 0x21124fdc20700c2 0x27ba422c4c509f6 0x94c0b38169007a 0x5a4478825493fb))) (q (q (w 0x954077810093ff 0x76c0c9410182d2 0x131408b84da8327 0x280e0ab83149403) (w 0x57435786d30201 0x181444e4101849a 0x2dc25880d6940b 0x180420b8498940f)) (q (w 0x28262ae80b70962 0x76c4b882db07b5 0x1d7c2ef4a0b876a 0x1d942fe4a0d8db6) (w 0x28463ef8166941f 0x277e1ed89df0c51 0x27bc34186a108a1 0x181c4514a1381be)))) (q (q (q (w 0x27b61a889ec942b 0x285e15f82c30db9 0x286630182410b69 0x225e2b988970869) (w 0x94a4e0c9c10e09 0x27f250dc3d3110e 0xf8c35786d3132e 0x1ac2ba86f50ea2)) (q (w 0x27f64ce884c932f 0x271e29189c70f39 0x1e7250ec62b0ce5 0x20c44264a1f86ba) (w 0x288631c87d09063 0xcc4511c93909e1 0x2896262881d0a52 0x289e209815909e5))) (q (q (w 0x289c005810909ad 0x19ba514c4c5103a 0x28ae31f883510de 0xd3c516c70f07a1) (w 0x10cc42e8723071e 0x13dc3ce83f90a42 0xb0c3c584c513f2 0x17143e382c7057e)) (q (w 0x28be3e4806b0fa2 0x40638788030201 0xfe4401c4c509ed 0x28bc08087230866) (w 0x1ac3e885c50ad6 0x14dc3e385290f92 0x28be29d87ab0a5a 0x273a44cc8990ae9))))) (q (q (q (q (w 0x1c740b4843101de 0xd3c1e887090cfa 0x21741c789f90f3a 0x13dc1fc8899093e) (w 0x1ac3e885c5098a 0xb1c3c582c3057e 0x28ce1ac86dc9463 0xf4c1ea838f0732)) (q (w 0x94c01e8a12946b 0x19f4366816702d2 0xf8c3ce8a350e12 0x1e2c36d843113f2) (w 0x128c24f87230ea2 0x13dc4cb810107f2 0x55c51784c51462 0x14dc296853b0f56))) (q (q (w 0xbc42948a2b0fae 0x171451087d50f8e 0x1f0c3e4806b0fa2 0x285441249978f96) (w 0x284e41a886f11f6 0x27041e84a158faa 0x149c515c34f1383 0x1b5442e873d071e)) (q (w 0xc5410f8250945f 0x86439189310da6 0xf74100802d0862 0xdf408b8a010602) (w 0x28bc28d879d13f2 0xfe444d845f093a 0x17143ea824d09ee 0x28543eb82e70fa2)))) (q (q (q (w 0xb1c3c582c3057e 0x992518c4c50f8e 0x7041e881990672 0x19f41cd86bd0e12) (w 0x55c0b387ab0d4a 0x272c4f34339823a 0x225c3a883dd0d5e 0x114c4d549cb8ae6)) (q (w 0x45c50085650602 0x146c3ce89f906fa 0x117c24e8a2f0a1a 0x1f542b48a311396) (w 0x1e2c17387d10b8a 0xafc1618339058e 0x1f240358a150fae 0x276a19cc2f10f8e))) (q (q (w 0x5a44fd8253007a 0x1c2433e86cd02ce 0x1b6c39e8527146a 0x1b5603585c50daa) (w 0x1eac1af839b11c9 0x146c3ce89f906fa 0x1f442e287d50daa 0x128c24e878b00d6)) (q (w 0x4043a8857308be 0x1ac3e885c50672 0x28543eb82e70f92 0x120c05543398f8e) (w 0xfc33c89bd0d2a 0x171437a889907c6 0x5a406f86c10e1e 0x15c43a886af02ce)))))))) (q (q (q (q (q (q (q (w 0x278c42e435f80d6 0x6dc0b985108dab 0x1cf61be830112f6 0x228c12085ab0fa5) (w 0x4e410f89a5007e 0x17141c4839b062a 0x37c08e87c305ce 0x1ac357816702d2)) (q (w 0xf440cb851092f7 0x1d4c38780f712f6 0x65e03586af02d2 0x1b540cb873d0f39) (w 0x3bc1af849d093e 0x5a416382bf0586 0x1d1c3578101102a 0x1f5c19c85710ea2))) (q (q (w 0x1f0c1738997142a 0x1f543e387cb049a 0x1ac3e885c51442 0x267c33d41018f92) (w 0xf7c37f86af0e4e 0x15d437a875107c6 0x21320cbc06b0b8a 0xc0c1984339902a)) (q (w 0x406126815d0202 0x5a21afca150661 0x13ec51445118d52 0x1cf640a86668cf7) (w 0x1de61e987790ccd 0x1f0a4bdc6430cb1 0x4043e5867b8cf6 0x57427d8a24932f)))) (q (q (q (w 0x26dc4da49a5849a 0x7040cc83d09357 0x1a9433e86bd0e12 0x26ac3d5812702ca) (w 0x13ec26284d701de 0x26cc424879d13fa 0x26941ca84c509f6 0xd7c3eb8101132e)) (q (w 0x57412687cb1442 0x26dc27a41018f8e 0x1fcc184435f829e 0x25762dd895c932f) (w 0x10d24d2c3a912e1 0x25aa4d5c6ab0e3e 0x25ae16d82d30752 0x1f5c510882d0fa9))) (q (q (w 0xf8c21849b58202 0x4ac27b88cf07f2 0x1d424dec11d0242 0x17142ba8197060a) (w 0x26f4185430580d6 0x1a9435587f30e3e 0x148439384511332 0xaec0ed821f0f3a)) (q (w 0xb4c05f860907b6 0x19041d3826d08b2 0x179c2f4862d0c86 0x1ac2e2865b0cae) (w 0x1c4447c84089333 0x1c9c35787531316 0xf7c3a887470cbe 0x226437a8575032e))))) (q (q (q (q (w 0x14b429b806b0b8a 0x10263fb8166832f 0x1eac4cd8999032d 0x26d429b852d0a76) (w 0x28843ea83710a52 0x1f443e581010f92 0x1c462f4865a832f 0x1e2c4c5c1e513a1)) (q (w 0x1f2415e81970946 0x40451087d506e2 0x65e4da853b0f56 0x14dc3e483050fa1) (w 0x1e0c3bd43058a5a 0xe241d382230bd2 0x114417181e507b6 0x126c251849f0f16))) (q (q (w 0x266c4cc8197060a 0x14dc296853b0f56 0x1f242e287cb0a52 0x1f541b889b50fa2) (w 0x1e720cbc1011442 0x26641ed851b03b6 0x116423b89b7074e 0x9b416986410bce)) (q (w 0x195c321865b0bd2 0x49c42381668447 0x1f2c11187ab0742 0x894128422380d6) (w 0x49c48a87aa860b 0x1d2c357871d02ce 0x1ac2e2856f0ea2 0xe8409384088adf)))) (q (q (q (w 0x10244c587aa8813 0x15bc251878b05c6 0x65c18b87c30446 0x26d451087d506e2) (w 0x1f2c3e887c900d6 0x18e43ea41978202 0x14a44d288350447 0x15be477830c8813)) (q (w 0x1162204c4090fad 0x26b43d5477b8c82 0x7941ed48478a76 0x211c3e548ef85c6) (w 0x7944ef44098812 0x1f42423c2e30982 0x10260cb81010812 0x245627d84c513a5))) (q (q (w 0x42432080b30015 0x196c26b86570bd2 0x102c27740b39366 0x2124059498b88b2) (w 0x207431c87d506e2 0x15c3e884c509f6 0x1943c584c105c6 0x2ce0cb81010f96)) (q (w 0x26662e089150fa5 0x16ac08e83f909e9 0x1d1c357875302ce 0x271c2b8499b8ea2) (w 0x262e320898a935b 0x26f60b387f50ced 0xdc4424898b0cad 0x8944cd89ad0faa)))))) (q (q (q (q (q (w 0x131427d89150fa6 0x16cc159826c9317 0x17a431586430b6e 0x26f24cdc65b0cae) (w 0x262c3e549ad824e 0x1f4433d80b31332 0x10240cb81010f96 0x1a941d089968203)) (q (w 0x4740a781670f56 0x131427d881d09e6 0x12d422c44098822 0x13ec42444118956) (w 0x1eac4db898b898a 0x10243e98225135a 0x65c080867b0166 0x1f8a059c9b50f96))) (q (q (w 0x1992080c6770df2 0xadc4bc4197933a 0x102641a8865113a 0xf4a33dc6030b71) (w 0xe5418446f98a22 0x266629d86648fc7 0x2676335862b0b65 0x1b6a4d6c3c312e1)) (q (w 0x1c9a4dac5370a5a 0xf324dec5370a5a 0x16e24e3c253110e 0x1d1a4e8c601082e) (w 0x1e0c333473d8e7a 0x24a61c9892893a7 0x59a4efc8410ae1 0x278e12988f191e2)))) (q (q (q (w 0x15c24fcc48f0ce5 0xb4c13649fb8a46 0x1f7c2b949fd85b6 0x10742794a1582d2) (w 0x28a608c800a944b 0x1c12205c40b08b1 0x131440e4a2f932e 0x28a60848a289463)) (q (w 0x239251ac395132d 0x1c141e948e58cfa 0x136251bc395146a 0x13340054a398212) (w 0x28f635787589477 0x6e2463c605118d 0x179c4084a3f8132 0xb5405a80d69483))) (q (q (w 0x181c1e1866c9487 0x291e05780d0948b 0x292629d839b0ef1 0x27d2525c1270f49) (w 0x27341e949f580ce 0x49c1c98308939b 0x293e23783f6949b 0x15ca528c3f9085d)) (q (w 0xe4c0e244818902 0x8a41834a53824e 0x8ac1854a558722 0x1b7436c86811306) (w 0x11f423c85a694af 0x10b2240c48108f3 0x7406b4a5987f2 0xb141ea4a5b81b2))))) (q (q (q (q (w 0x297629c8572858b 0x108a3fdc1270ff5 0x177a2d7c5af091e 0x128c2b94a5f8eba) (w 0x36400e80a494c3 0x1784329401d81ae 0x2996243842094c7 0x15c24b5c5ff12d5)) (q (w 0x52c278487b90f6 0x1d603a800a94cf 0x136a534c09701b5 0x84c2cb4a6b898e) (w 0x14d42b94a6d8bca 0x29c62c3859694df 0x13a2539c4c509e5 0xddc4124a7587fe))) (q (q (w 0x20ee41d85a694ef 0x29e628183eb09a9 0x92253dc4f910c1 0x12f43144a7d854e) (w 0x71c0e481b094ff 0x1464295887a838f 0x2a0609784e68393 0x135a541c5870c6d)) (q (w 0x592542c4d50056 0x181c3384a8781f2 0x2a2e28288269513 0x16ca546c4c30b01) (w 0x2fc0e94a8f881a 0x2a4e1a588249523 0x204e26284fd1025 0x181454ac54f0ce1)))) (q (q (q (w 0x2a661438216952f 0x16ea54dc3770cb5 0xddc32b4a9d8c16 0x19562f08654953f) (w 0x1362550c3f509b5 0x15445484aa387d6 0x2a962a986709523 0x2a9e30285610ce1)) (q (w 0x2a12554c33f0cad 0x18fc5224aab898a 0x20164028164948b 0x2ab6278848d09e5) (w 0x65a557c80509cd 0x20142754ab18726 0x2ace51783d0900b 0x1f6255ac2c707a5))) (q (q (w 0xe844df4ab78e0a 0x13bc02884f0937f 0x2aee35f86fc9573 0x49c52683930382) (w 0x2af60aa84f6949b 0xfda55fc4b70b09 0x59a560c5e10bce 0x89444f4ac380ce)) (q (w 0x8944484ac5872a 0x2b1e299884c9123 0x135a564c41909ed 0x2b2e26284fd021a) (w 0x195a566c4ab0895 0x2aa40c74acf8c5a 0x7cc1b781b2831f 0x2b461f584dc9553))))))) (q (q (q (q (q (q (w 0x132426b4ad38222 0x2b5e2f0897a95ab 0x21d2551c4c91545 0x122c33848758a86) (w 0x2ae40054ad98912 0x4cc445874e95b7 0x222e31686528e9f 0x11a42358add89aa)) (q (w 0x2b8609787e295bf 0x199a4e9c6ff13a5 0xe5434348339066 0x26406d4ae38a66) (w 0x9342ed4ae58976 0x21fe087887e95cf 0x13ba574c5350ae1 0x141c5694aeb8846))) (q (q (w 0x44427e886095a7 0x2bbe26584f095db 0x18c42cc8a990b29 0x2a8e0818aa29533) (w 0x2812578c2c70799 0x17942cb4a058a9e 0x2bd61e0831495e7 0x231e22984ad118d)) (q (w 0x232446d83bb131d 0xb7416a898f84da 0x13c420e8a3a95ef 0xb3c31044f589ea) (w 0x28ee32d836b0c06 0x2be61ce839f10b9 0xa0c57dc02d042d 0xa7c1164afd8b2a)))) (q (q (q (w 0x1d02116c5a70b56 0xdac4bd45ab8b0e 0x424342474184da 0x132c43a497b8992) (w 0xd061a0819090eb 0x2bfe25484b308b1 0xc22580c86f11f5 0x2c163f98b03825e)) (q (w 0x194c145833d04d9 0xd040e74b078cae 0xd062f8859a839f 0x13922d5c5cd0b55) (w 0x205449245f18a66 0x1f9a585c7051613 0x1be2586c06b07fe 0x28c237cc065058e))) (q (q (w 0x4a44a94a3189f6 0x25161208944961f 0x5a2588c5330cc1 0x130c2c24b1380ca) (w 0x17fc47d4b1583ea 0x25fe1fc897e962f 0x19ea58cc4a30ae9 0x47427b467b846e)) (q (w 0x2c761f584da9637 0x136a42bc50910ad 0x181c4b64b1f8c5a 0x141456784d69643) (w 0x2c8e2448584959f 0x149a592c39b07a1 0x140c2c24b2788be 0xbb44a84b29897a))))) (q (q (q (q (w 0x179c25b862892a3 0x7d426185829657 0x2cbe1bb886a965b 0x19ea551c5071545) (w 0x140c396467b8ba2 0x28ee2e88a3a8e5b 0x22604480050115 0x1162045c0f71371)) (q (w 0x96c21d86270c12 0x11bc10c83f704be 0x135c26d826d005a 0x18b43218641050e) (w 0xdf443189e10cb6 0x894185425b822e 0x10ee320886284bf 0x96e1be885b04b5))) (q (q (w 0x139a431c46f0cb5 0x27861ff89b98246 0xb22598c80702c9 0xcdc1834b33890a) (w 0x2cde14c85a8966b 0x196a59cc3ff0b4d 0x15ea59dc5e906f6 0x139259ec4bd0a06)) (q (w 0x7cc2c24b3f8246 0x139a5a0c4bd0a06 0x132c27b44e787fe 0x82613882089687) (w 0x1f3629d85350f99 0x1f343d285330f59 0x182420f80548f5b 0x183433947cd8572)))) (q (q (q (w 0x20be41784e8968b 0x2d1e099854109c9 0x16ea5a4cad50015 0x2c8c2bf49339266) (w 0x2d2e25b85809647 0x4da5a6c4f909a9 0x4de1848307007a 0x2d3e29e853f10b9)) (q (w 0x59a5a8c63109b5 0x117c2b84b538252 0x127442e4b558ae6 0x1e4427e87ca96af) (w 0x26661cd899896b3 0x2d6e34086c7045d 0x2c9c36bc6d70e7d 0x70401c81c28e7f))) (q (q (w 0x188c24b80d48073 0x1e0a593c5e9050a 0xe6c4cc8b5d945a 0xa1c13d86229333) (w 0x2d7e341845084f7 0xf441ea838b142d 0x2c8659088fa96c3 0x6e25b1c62f0ca5)) (q (w 0x24825b2c28d0516 0x9ac1c0414b8296 0x10742db4b6784ce 0x21443ec423d847a) (w 0x2da61c9830910a3 0xfb4087850709b9 0x137400f844296d7 0x46426d401f87da)))))) (q (q (q (q (q (w 0x18ac31983488887 0x253610f894c8693 0x16d25b6c0490841 0x14c2d94b6f8b92) (w 0x107455e4b718b6a 0x23b611288ec957b 0x283a5b9c6ad150d 0xfe447a4a0f8dbe)) (q (w 0x2a47ac5bb062a 0x28da015c02b01ce 0x2b8c27440e7825e 0x13145a64a378a66) (w 0xd341a986de969b 0x2dde3f687da96eb 0x21725bcc06b1435 0x2df61a88b7b86b6))) (q (q (w 0xc525bfc5f90db1 0xf0449d4b81823a 0x2e0e09487e49277 0xf525c2c0530845) (w 0x21f458142f385e6 0xe543a2866690fb 0x139a5c3c533025e 0x1a0436344e78fda)) (q (w 0x169444f4b89845a 0xe545c38533146e 0x80417a45a5825e 0x2e2e1fb84d4946f) (w 0x2c443be87330fb5 0x277c1ea4b118a66 0xf4c3548b5293bf 0x2e3e28883d4971b)))) (q (q (q (w 0x2e461ea888704a9 0x85a5c9c04d0845 0xe244c24b958052 0x14dc2fb8660972f) (w 0x1d7633f875c9733 0x80e10182c304a9 0x2462253c72f094d 0x1cbe26482ef029a)) (q (w 0x127c21a84630ae9 0x18c02e84849233 0x1ac21a44858592 0x48c09686829737) (w 0x8bc34886c4973b 0xe641c786dc973f 0x2e8e08a89129743 0x16a25d2c0270371))) (q (q (w 0x4da14dc29b0546 0x154c4ea41378d46 0x1a8e2a98a8c8b53 0x17fc2a983c10ce1) (w 0x9541498230974f 0xb0c36c423184a2 0x94410482529753 0x282c1b989708413)) (q (w 0x282e319831486e7 0x1e343c9882d0f29 0x1e4e12285b68f1b 0x25ba00bc00f002d) (w 0x16725d5c5c90bfe 0x1b625d6c5e10ba6 0x2b25d7c38d072e 0xcec0d04bb18542))))) (q (q (q (q (w 0xd2c51b89768677 0x219251bc5e110b6 0x17fc33643af875e 0x161c2ff8b6e9767) (w 0x2ed6315859496df 0xf425dbc5c90b29 0x161c5db4bb98336 0x2eee1c886dc976f)) (q (w 0x90416a8603129d 0x2ef60f38a8c929f 0x2a224b8c86f12e1 0xba43b04a898786) (w 0x2f40e781d28ec3 0x24c01740bd8282 0xd341a986dc839f 0x2f061e18670977f))) (q (q (w 0x1e125a2c3c31689 0x1e1a3c2c1d703be 0x1e163c2879703d6 0x59a3c3c0b501a1) (w 0xb5c136479780b2 0x4a45434bc3859e 0x2f1e0be826c978b 0xdac0dc81b3012e)) (q (w 0xef41db826c9793 0x1234247866a9797 0x17a44084425884a 0x12f42ec86269023) (w 0x2f3e2a98408979b 0x17442ff82d70c41 0xeac1d2826c97a3 0xa8e15185fc874b)))) (q (q (q (w 0x16021d5c6150b71 0x234413645fd895a 0x17845da48d19796 0xf6a5daca630baa) (w 0x5340054bd393fa 0x82c475414d82a6 0x4ec0a0800a91d7 0x50630185b48277)) (q (w 0x2f5625784b908b1 0x21ea344c6891501 0x2f660998bd78a6a 0x17f25edc55108b1) (w 0x18243124bdd8aa2 0x2f862ac845897bf 0x2b8e2998ae309c9 0x2b8a4a9c13312a5))) (q (q (w 0x1410e4be3825e 0x2f962dc87d2843b 0x19ca472c8e502cd 0x26ac0b34be78c22) (w 0x2a360f88a8c9357 0x219444e82b7160d 0x2fae38f843297d3 0x138a4bcc9ad12f1)) (q (w 0x101429f85f71076 0x139e27386a49077 0x22724d6c49b14b1 0xfa42ce4a598c16) (w 0x15143944bed8bc6 0x2f862b08be097df 0x2fc62ba884107a9 0x177a5f9c21f0615))))))))) (q (q (q (q (q (q (q (q (w 0x12b422c475d8eba 0x2ebe4678bae97eb 0x151c5fbc4b708b1 0x16145fcc57f1646) (w 0x2ff61de831497f7 0xf425ffc54508b1 0x5fc0d845118a22 0x101c2028b5e9803)) (q (w 0x101e2458458880b 0x251a245c4210b75 0x2d7e3e787c91046 0x196c601c5e904d9) (w 0x301e58b87d2980b 0x23ea5ddc38b1775 0x1dea604c60d0786 0x1dee5ee8a63096e))) (q (q (w 0x298c31486431785 0x1dee2ea85e10ef6 0xbb4605c14104d9 0xbb65e583150c66) (w 0x14a429989d50fad 0x15041d787d6981b 0x30343d54c0f8a52 0xdac4cd4c0d8a6a)) (q (w 0x1bfc3f1467b8cf6 0x304609481649337 0x22c2609c36b0cad 0x183e3078493092e) (w 0x2192458c4a312c1 0x258631f866d0926 0x16e260ac34b05e9 0xdc457d4c178c02)))) (q (q (q (w 0x2bee2ca859706ea 0x9b2271c7ef09c5 0x4cc3d547ef8176 0xfbc10a85989833) (w 0x306e4b683da87df 0x1eaa60ec60d11f5 0xea460e4c1f8252 0x2f4a60ec96d06ea)) (q (w 0x4bc40b4c21874e 0x1bbe37782f4902f 0x305a56bcad713f9 0x17a45e8440d881a) (w 0x190c50c8c0497a3 0x24ba602c6570c56 0x1804547492f85aa 0xc5415988a0951f))) (q (q (w 0x2c02450c26d1796 0x305e1b5837f0c0e 0x19624eacbe113a9 0xeec41b4c238c82) (w 0x20de1ff88908777 0x18ac3218a1904d9 0x309e5e581d2984b 0x2c02538c5c914e1)) (q (w 0x15442bd460d8c1a 0x27fe03289fe9853 0x11dc615c29110b9 0x30b636d8ba088ef) (w 0x285202dc05b02cd 0x30241b54a1580d6 0x9045fe4c098cae 0x2e3e0358b8e97fb))))) (q (q (q (q (w 0x1a92617c2830b35 0x2ffc2bf4c31960a 0x42e08588e297ff 0x122a471c06d0015) (w 0x122e05f80bb0572 0x2d0a4d0c0271341 0x13f40a54b438aaa 0x2aae27c8aaa8297)) (q (w 0x10325f6c5d317d9 0x79c351440d8b9e 0x2a3e2e78a8e8d47 0x1d82619c55f0811) (w 0x2405e476185ce 0x183e305860e817b 0x1f32245c2b10915 0x8a459b47cd8c06))) (q (q (w 0x2c9e16e8b26966f 0x19ea1b9c3b506e5 0x16fc59c467b8ba2 0x2f622b80bc9673) (w 0x2c9a3e6c2b30f99 0x4a45eb4b278962 0x30d634786a497af 0x195c32d86431805)) (q (w 0x111261bc36b1807 0x19c0b44c39881e 0x18be31783149877 0x30da5edc54717b5) (w 0x258c4684c3d9512 0x2c8c5ff48d19796 0x23924b1c7cf16be 0x15c22248e580ca)))) (q (q (q (w 0x2f845e04b5f82ce 0xf0c5f34bc1931e 0xabc5b743c38ac2 0x12bc2c04be7962e) (w 0xc3e112830e895f 0x16025fdc1e317f5 0x29525ffc1dd17b6 0x274e1ca85f913a6)) (q (w 0x29c252ac5470afd 0x21ba57ec58715fa 0x145a5e8cb1717a2 0xe243334c3f8316) (w 0x16e431985f5062a 0x13941fc811d0b6e 0x14cc3f68815114a 0x28ee2f08a3a9883))) (q (q (w 0x269e45189a704d9 0xc52621c62b0cad 0x18f43e84c459796 0x2cc2624c7b9188f) (w 0x132448b4c4b8246 0x302631f8c08922f 0x1372626c4c708b1 0x2bf442d4c4f8052)) (q (w 0x2b5257ec5c90bc2 0x30744124ad5820e 0xfd46278900983b 0x1ee457e8c46989f) (w 0x251c5ed857e95fb 0x31463e788290f56 0xa061ed82d10501 0x74a629c0b512d9)))))) (q (q (q (q (q (w 0x315e2a88c55816e 0x31662c385cb1119 0x2dc0e9848901b1 0x4a417687aa98b7) (w 0xfe4557823b023a 0x161c2e685ab11d6 0x16ae57e863d0fa2 0x1ee2475c2a904d9)) (q (w 0x2c1c43245ab8b56 0x16ac3e14aaf8c7e 0x190442484588b57 0x2c943eb4afd8c5a) (w 0x30145e8834b18bb 0x209449287d697a3 0x2fae5f586aa98bf 0x28ca068c1ab01a1))) (q (q (w 0x222c42441ab869e 0x16ac3c8488b8bce 0x28ce09781648b57 0x18b42648a9f0235) (w 0xfac2818a7909ba 0x1bde08386f698c3 0x1f5a631c12f10f1 0x31965818389162e)) (q (w 0xd4c17a827107a9 0x31a651985aa98cf 0x1a943f987e318c9 0x31962d5812f18d2) (w 0x1f1a631c53318c5 0x1dec3e84c6598ca 0x2d1c3d588290c7a 0xf2c51986a50fda)))) (q (q (q (w 0x318c352477b8ad2 0x1dee3bd87cf1466 0x31943bd8c1d0fad 0xe4c43e477b8b56) (w 0x1dee3bd87b8968f 0x16ac3bd8303065d 0x17c63f685f08b57 0x16ac3c8477b8d4a)) (q (w 0x8dc61b87988b57 0x2db42dc47998476 0x17f430e861504c2 0x2caa30ec5d10b02) (w 0x16d430084591786 0x174431586430c82 0x187410e842096db 0x17442c083ab0bfa))) (q (q (w 0xeae2818ad0843b 0x54c26b843714c9 0xbb43188b510c4e 0xdfc50c82cf0c06) (w 0x1744602867b186e 0x18763d384378476 0x2f7410e854708b1 0x179c32b837f03ba)) (q (w 0x159a10ecb6d0ca6 0x103426b81dd098e 0xdfe2818b3d1652 0x87626f821d0f51) (w 0xdfc10e8b0f0f8d 0x1e7451d84df0cba 0x16ac07c80ef0f32 0x1f14587861c843b))))) (q (q (q (q (w 0x137c10e87c10f36 0x8762d580f901de 0x1ffa1bfc2c704a9 0x1162206cb630c32) (w 0x874199456787e2 0x186611d8c40843b 0x1f1c21b8bd10f55 0xcb430c87050f3a)) (q (w 0x3e407784df0ba2 0x876199821d0b56 0x100602e84010fc9 0x2d943f483a50501) (w 0x142a140c3770372 0x116414081f3151e 0x190426d84d710c6 0x2a6c62186570c5a))) (q (q (w 0x137c3e1879d06ee 0x8742d580f901de 0x33c34e8750843b 0x16e096805a8503) (w 0x1ee2200c12d0801 0x131c453421d843a 0x2fd45ff44378c82 0x874181832c8c33)) (q (w 0x293c0f98ba4843b 0x135c22c8a8f0a16 0x195c316864109b6 0x2cbc54d885b1886) (w 0x137c07c879d06ee 0x1ee410e85ab01de 0xcb629988fe843b 0x285a179c2f304a9)))) (q (q (q (w 0x18761ea83d1071e 0x304a33dc4c70acd 0x183631f88110c1a 0x136a3cccc1710d5) (w 0x4bc3d0479b87ce 0x2c141a58ab68f43 0x195c3e387c30f56 0x29dc3068c090712)) (q (w 0x1f5c3ce863f162e 0x16ae2d580f9043a 0xbce38786d305e5 0x2c041a5887d0f65) (w 0x307440886570f6a 0x2c5c1c485ff0c7e 0x87610e85ab0f76 0x3fa306c53d09c9))) (q (q (w 0x3fe00786750d3e 0x276234fc1d91791 0x1e9e5aa85730d42 0x15210ec21d0f21) (w 0x125e20d85bb092e 0x2fda3d4c0af01a5 0x1ed62c28b230e06 0xf423e0c50510ae)) (q (w 0x1e741cd83551616 0x7dc3eb87c70f56 0x8743e081ed03c6 0x190c2f48c208f8b) (w 0x1f3a3f4c6570cb6 0xc843d747c58f8a 0x254c42787b3058e 0x78c3cf81f50f12))))))) (q (q (q (q (q (q (w 0x1f04438821d0f82 0x8743e287bb0f6e 0x1e7e3f487aa8f13 0x13523d7c4c709ad) (w 0x89434747b3898e 0x1eee61a81648f6f 0x1f1609488071789 0x2c1a3ffca45186d)) (q (w 0x20921dfc3bf0c7e 0xbc4197480792da 0x215e3e28790865f 0x1d1a431cb770e35) (w 0x2ddc352487196ee 0x1f0a453c16910fb 0x4cc3db48ff863e 0x29045f087008f6f))) (q (q (w 0x2c0c5b986fc92a7 0x22240e949d98266 0x222605a8c5b039a 0x29045f08a89155d) (w 0x291609788d29477 0xec0558697142d 0x71427481750906 0x1afc45a82c70382)) (q (w 0x25f438286fd079a 0xe4c09982250f6e 0x5d63f981468077 0x5b40b789a1101d) (w 0x120e263870309b6 0x74318816d104d 0x1ede24684891266 0x131c2418507104d)))) (q (q (q (w 0x290412d87b708b2 0xaa431f895b106a 0x44458b82b5055e 0x1ac26087c88907) (w 0x1e440fe8167003a 0xf34163878b0906 0x1f4c58b82a9056a 0xda445182910076)) (q (w 0x1e7429a85690696 0x4cc41a8a4104b6 0x5d435287050726 0x284c3e187c70f62) (w 0xee3dc88250f56 0xaa63c580670f91 0xad65208be10811 0x20941ba83a91641))) (q (q (w 0x1e0038a4e86d3 0xf12070c0e11499 0x11621e2c26704d2 0xe844ec44098bda) (w 0x76c1bb87e88907 0x1ede5f581688bdb 0x3e4377c6ef02d1 0x238421947e986aa)) (q (w 0x2ed43208566901f 0xe24582483594c6 0x24ce0fb87c091c3 0x1ed61ec8b290f69) (w 0x1892527c62d09a9 0x12b42fe8a658926 0x166c5ca84da955f 0x25b44fe8bde95a3))))) (q (q (q (q (w 0x15144ad436586ca 0x1e2c1cd8af09603 0x1f045fd81f50f56 0x1ac5a94af18a0a) (w 0x1e7a583c7c91607 0x1f4a3cfc3cb1052 0x2572476c7f311da 0x2576099830d043e)) (q (w 0x2574590c31b0f85 0x18243f9857b091a 0x2bc422c8705095a 0xd2c2f387d70736) (w 0x1c643d58631098e 0x2fec5458acf101a 0x269c3d881110a0a 0x25b4601495d9676))) (q (q (w 0x2a9e1da8aa6959f 0x1d3a1d9c3b31529 0x12dc2bd474f8a82 0x2d8e5428b8a95e3) (w 0x1a225b6c8f302cd 0xffc3444b73844a 0x7dc5914b8b844a 0x18441d94b958a0a)) (q (w 0x140c254857a8767 0x2e96072811a8c23 0x31325e1cb8b0f91 0x15ea5e2ca790c22) (w 0x1e72259c5030966 0x64c0db485790ae 0x2c143528b528327 0x2db25e8c06b1793)))) (q (q (q (w 0x2fae08e8bdf87fe 0x1fa2540c3f91501 0x18b45b147e9840a 0x1ed432d86570bce) (w 0x1c9616387248f6b 0x2b725fbc4ad1851 0x3042204c5670812 0x296256ec3931862)) (q (w 0xe545e44a598a9e 0x16e43f68a809793 0x15bc0b3821f0d4a 0x2cec4d34a81825e) (w 0x2e0e2a08b8297f7 0x285a5c5c5c31715 0xb5400e4c038db6 0xa440d54c0584ce))) (q (q (w 0x1b6c59d89a716c2 0x15c45aa849d0a36 0x6ac5b049a78ae6 0x127c290857496c3) (w 0x304e15f83d29813 0xdfa5b0cb610722 0x2ada1bfc20100d2 0xfb42214ab782ea)) (q (w 0x304e1cc8c1287db 0x308606b82890039 0x298c42d862b15f5 0xbfc26d4afb8bc2) (w 0xb54136497792ee 0xfac28384d49853 0x293e52786569863 0x2e7236bc6d70a4d)))))) (q (q (q (q (q (w 0x1844c44c4180c2 0x18603089089313 0x3012484c81513d5 0xb0c1ea49eb816a) (w 0x24c1fb4c0586b2 0x31962998b7698b7 0x1c4a151c2a30cc1 0x13845af46618cea)) (q (w 0xb5444444e187f2 0x146c29089da8e27 0x31a63018ace93b7 0xf921d1c3a30ccd) (w 0x46219842d0022 0x1a0a543c12f150d 0x20fa635c0fb01e6 0x11a42ca4c6d8a42))) (q (q (w 0x95c18a4c6f88d6 0x3bc60a4c718c66 0x30563158b510cb2 0x2b4246cc3ff11b1) (w 0x140c4454c2f985e 0x31ce0878a989117 0x237263ac08b0355 0x12422048dd898e)) (q (w 0x54c18a444b8896 0x31e60998a3498ef 0x2e261ff89e11711 0x16cc2da80530841) (w 0x22c47e868098f7 0x11be237865891fb 0x2fea63ec24518ed 0x164c1804c7f84d6)))) (q (q (q (w 0x1fb43a98b888b27 0x15cc02e80630e8e 0x1b8a5c4c3ff1136 0x10c2371c2c90cfe) (w 0x146c41f4c818e36 0x229c07b8b9d08a2 0xbc415a803a914f 0x1f5c4488b208077)) (q (w 0x1e4419287c70076 0x31243d883ff0f9e 0x127c45387e4856b 0x1f0c606889b093a) (w 0x1e742e0806b16e6 0xffc3e787d10f62 0x1f4c15a8c4904b6 0x22461c7885c856b))) (q (q (w 0x1f1a15ac2b50f91 0x31243c8895d1266 0x126c45048a7856a 0x1f9408e886313d2) (w 0xb9c59d8c7f0b82 0x284c3eb8b830f56 0x2ce2431c3ff00d6 0x1c3c3a983d30cbe)) (q (w 0x240a32fc7230e36 0x1b6c22881ab173a 0x197c46c83df07c6 0x14f45de878b058e) (w 0x1eac43185290a7e 0xc5c3eb87c71706 0x1ac5e187c31426 0xad45fd8291114e))))) (q (q (q (q (w 0x312412d879d0bb6 0xffc3d887d10b82 0x202215ac7c90fa6 0x1e443e1806b025e) (w 0x1f5c2998325062e 0x80a1f1c7b1183a 0x1b3445286d50852 0x1c2424e87ed102a)) (q (w 0x1a842b98b550e0a 0x2fec1488831134e 0x96c3ce85330b8a 0x176e3018bfa8853) (w 0x59a32fc1291011 0x2ff45fd477b8ef6 0x197c3d5877b023a 0xb9c18d879100d6))) (q (q (w 0x1f5c29984290f86 0x1f441f187c70076 0x1f2415a8c490f62 0x253c34f403b8f9e) (w 0x10a663c870487c7 0x24cc3e3895d1891 0x1f0c50987d68cbf 0x317c1a587d9164a)) (q (w 0x1a9435688150e1a 0x2ef44b4477b960e 0x2024386852907aa 0x2ff408e81670d5a) (w 0x1ec4198806b05ce 0x8743c887c717f6 0x186c15d48098cbe 0x309424582411796)))) (q (q (q (w 0x196c32b8c430662 0x1dec3d588090696 0x1e443d884df0f8e 0x8745fd8b3b0bb6) (w 0xec15a87c90cbe 0x1f5c40c87c28917 0x30741b883170f3e 0xad432f821d0916)) (q (w 0x13ba01dc03b0ad2 0x23ba245c4c509f2 0x13be1d681d318a6 0x2d322edc60112dd) (w 0x184c13d461b8ace 0x9ee1338453096a 0x197e26e8c7309a9 0x2e32048c4670121))) (q (q (w 0x12f438144678726 0xadc1e3457b8af6 0x1dee0298314878f 0x9b20c7c641031d) (w 0x1c423cfc3a513ee 0x108c3cf880986ea 0x3a40c680eb09ee 0x7cc075c18f0012)) (q (w 0x132c43a845703d2 0x6362a1857b09fe 0x21d4265845701d5 0x3ae2a1857b09fe) (w 0x63e05a89811835 0x3043fe840d0629 0x13dc0268423031e 0x62c1d6815703a6)))))))) (q (q (q (q (q (q (q (w 0xf6a0c7c4cb08ae 0x6144fe85e9074a 0x63c07583771536 0x16042bd84ff10ea) (w 0x195a075c18d0a86 0x636320818587b2 0xad2075c0eb0f95 0x57410e850314c6)) (q (w 0x934075864110be 0x1ee442b87aa831f 0x63c2bf8a550a52 0x1904075818d10be) (w 0xc743d840eb82ba 0x1e42075c0eb031b 0x2a7c075818f9266 0x2ca415a40eb8c82))) (q (q (w 0x298c18e8317043a 0xf5c5578566875b 0x3ac1ba865115a2 0x18b418b862b063a) (w 0x2bf21bac3ad10b6 0x87415a85031646 0xc741d68375062e 0x1f4c18b8788856b)) (q (w 0x1f2403387e507fe 0x1e2c2bb8503075e 0x303c3c8812903f2 0xc762b483cb1052) (w 0x12a41bac48d003d 0xeb62298bc518c2 0x1f2403383ff0fc9 0x87420487d3075a)))) (q (q (q (w 0x31243c880eb062e 0x20a40948c0f063a 0x1e2c3c885690796 0xad618b82b503f2) (w 0x289c20589370015 0x13e455587b51316 0xad43e580eb098a 0x288c2a48408863b)) (q (w 0x1f2c26284f91556 0x3ae15a831d01d6 0x3aa15ac48f0c49 0x18c42dd40eb863e) (w 0xeb62438458863b 0x194a1d7c5430af5 0x105c2d943d7930e 0x3c0b2440d8c16))) (q (q (w 0xd6c5c8400f82ce 0xe5455944578586 0x294c55d897c8953 0xc019c033006e) (w 0x1a94070800f02ce 0x4bc29a817515ba 0x2eac0298b6e806f 0x16ee2b384d48aef)) (q (w 0x114219fc33f0709 0x45c53d46518a32 0xbbc0a880ec8f3f 0xd544cc40ed899a) (w 0x14d429188bc85df 0x1ed6251889a899b 0x5923fec53d0fb5 0x29c2273c0f909ce))))) (q (q (q (q (w 0xe5433148318bc2 0x218e243842290af 0x1dfa43ac5390ad9 0x26d45d0477f8eae) (w 0x229e2a589549143 0x2bd2481c5430afd 0x28a426d494f82ae 0x166c141893e92bb)) (q (w 0x141426e428396ca 0x15440f180bc927f 0x25a62a48ab8817b 0x11ba4b7c5431571) (w 0x21fc005446f8c56 0x13f42788ab9027e 0x3cc33c44f18c62 0xa6e14d89cc8cf3))) (q (q (w 0x95243fc5c10901 0x147c2ba48f191e2 0x105c2ed4981893e 0x2dc25880d28bb7) (w 0x269e2ab8aee930f 0x2476251891d1245 0x2736298849d121d 0x1741158c3502cd)) (q (w 0xc16035830493d3 0xf602e803d02cd 0x28e249ac4171269 0x1e5c16449f78992) (w 0x1a4434086e5025a 0xf541e882950dba 0x1b960458a16852b 0x6c60d883830371)))) (q (q (q (w 0x2bba1c1c45d07c9 0x155c2b343e58a86 0x1e5e1fa81ce88bb 0x137249fc10d127d) (w 0x1d1c57449fd87e2 0xadc1364a13960a 0x13ce20584f29447 0x30ea51cca070c25)) (q (w 0x13d2473c4a311ce 0x1408d44f5829e 0x2956112888494a7 0x18a4313828b1445) (w 0x157c1b94a23867a 0x1d163a2866486e7 0x96240bc533102d 0x9662d985b500a6))) (q (q (w 0x2b5a557c3f91685 0x2eda55dc2d312da 0x13da568c5670bc6 0x1744674ad782ae) (w 0x15dc2104aef80c6 0x4c0b44afd9756 0x199a009c05f0192 0x308202fc53b0736)) (q (w 0x32616881e5016a 0x1d2168c53b0ae5 0x156c44e407580fe 0x17242ed407f8c0a) (w 0xa8e15186648bb7 0x15b23d4c06d0f51 0x21722b6c537093a 0x4340b8489d8a5e)))))) (q (q (q (q (q (w 0x2c8629d857082e3 0x145a529c00914a5 0x2552592c4d50056 0x26f43d34955823a) (w 0x6260c489929677 0x2dea4c9c3f513cd 0x27cc1e983d5072e 0x2d9631f8be89687)) (q (w 0x2ad252ec49d14b9 0x2d6426b4b8d872a 0x19e607d86789723 0x9f619e827d11d5) (w 0xcf6210848d13f1 0x23ae1f9809508e9 0x27e608f8125175d 0x2e7608f8125119d))) (q (q (w 0x29b220ac4150f25 0x223a5d7c5cb0b0e 0x286422c826d099e 0xc4c34244cf951e) (w 0xb9c2f184ce8627 0x161c20a83ef0016 0xc5220acbaf0b96 0xade1208945056e)) (q (w 0x54422c876b0841 0x16dc2da8315091e 0x18dc1a186490012 0x133e2c382e70992) (w 0xd1426781090625 0x9b2189c5870992 0xc4c2c3824114da 0x9b417e8af2899f)))) (q (q (q (w 0xc4c17380e5056e 0xa2c18042b78b0e 0xadc60582130b2e 0xb9c2c38313099e) (w 0x159c45f8458856f 0xc541a18637098e 0xb9c2d8842100a2 0x161c50c8a6d04da)) (q (w 0x85400543138c02 0x24040054343848a 0xd0e1228343099f 0x161c15b83130b6e) (w 0x2c10a84ce8627 0x161c1a185b4899f 0x10542ca4343856e 0x161c1a1831307d6))) (q (q (w 0x161c15b84ce8627 0xadc20e8792856f 0x22ea15bc5870626 0x172415b43138996) (w 0x84c1bd8300856f 0xd0610983408687 0x1f521bdc5670b29 0x106c54e44158c76)) (q (w 0xb9c199441d848a 0x43c00544cf862a 0xb1c45b45b18206 0x172e07c81688b6f) (w 0x1a164c4805b119d 0x15c42b9851916ad 0x9e4048476b96aa 0x9e62a2857a8123))))) (q (q (q (q (w 0x315a085c1eb0215 0x140c424457b83ce 0x2126265896e8f27 0x1e5a0b8c50502e1) (w 0x170c46c4797822a 0x22ee13e8a22911f 0x258a45fc1d911a1 0xfec4e648239046)) (q (w 0xc162e1830491a3 0x239246cc2c713fd 0x25dc32d48e5858e 0x1eee09787ba928b) (w 0x133222fc45f0e7d 0x4ac4f444cd86ba 0x258e25e86e68e7f 0xb124b7c6451601))) (q (q (w 0x25ac37342c586b6 0x259613389648dcf 0x6d24bbc12f10f5 0xec41d38363012e) (w 0xec62a58ab886c7 0x1d9a4e6c54d0afd 0xdac32c47678a92 0x10cc1c1843093d3)) (q (w 0x10c61c98bd08707 0x29e2330c6610705 0x1d4448449ff898e 0x35250cc6a50d5e) (w 0xb1c50d42b98572 0x19142ac866e9437 0x2a762638a8a9447 0x15c2579c1ed1645)))) (q (q (q (w 0x1ac3f04b018f5a 0x59462081688fc3 0x2ebe25e887696af 0x13725e1c3511565) (w 0xb746144bc587e6 0x2fa60ee858497a3 0x2ff61cd853b032d 0x2e363c1870f1719)) (q (w 0x1c14386874d1211 0xd742918bf09213 0x2e365c68ac697e3 0x20be29a882f15d1) (w 0x226a605c39507a1 0x20fa606c49d07f6 0x1d8c1514c0f8a56 0x25c48847638db6))) (q (q (w 0x306e29185749223 0x30a613688c91165 0x2c72620c49d0ae5 0x4a42744c438992) (w 0x19fe1c8867e9893 0x2e4a146c28d08e5 0x153c4a444738922 0x17f62a785fc9293)) (q (w 0x1b9a1b0c3610f71 0x1ee2373c4bd0b9e 0xdc43dc43238646 0x21244b4845886e3) (w 0x161c2e48a6c92d3 0x240e27c890294db 0x283a257c551095d 0x179c23a429f853e))))))) (q (q (q (q (q (q (w 0x1a743914b938976 0x315e2ad89a298a7 0x291262fc1491449 0xc2e097830b0fea) (w 0xa923fac9831379 0xa742fc8229166e 0x44442a429d873e 0x103c22041118a12)) (q (w 0xe8429d8744854b 0x12540e6439f824e 0xc5c3dc444183a2 0x24dc1f2840a862f) (w 0x21520a8c4ff02a2 0x1c0c944958a06 0x18b428a834709b6 0x2c415d4007836e))) (q (q (w 0x14bc2284193847e 0xd1e5aa86d6836f 0x187228ac2590c4d 0x13a2297cc13177e) (w 0x2cfc342461d918a 0x22c4179872290ab 0x55451242f380d2 0x24de1ad86de918b)) (q (w 0x289620b855d09ed 0x210e29d88431129 0x1f82059c0b30f71 0x4241804b378a76) (w 0x9dc1ea4b3f85d6 0x1ab43b9870d0c9e 0x2f0a630c35b0d4e 0x205442b4bc38716)))) (q (q (q (w 0x182e3058a9498e7 0x65a18ec0470639 0x1ea254ac53b0742 0x5cc0d047a983be) (w 0x2a0c17b865882e7 0x292a0d0c641098e 0x318c19642f7825e 0x18d42688592865b)) (q (w 0x34c13f80a489a3 0x1a5405640a581b2 0x9fe58d856e81a7 0x14ae295851b10f5) (w 0x20ca2c9c73d0ae1 0x22ac168473d8bf6 0x26fa168c53b0742 0x279243dc7830dfe))) (q (q (w 0xe2c33f49bf876a 0x190459284d68cff 0x292e5e88a5a93cb 0x132e2658557187d) (w 0x7a1b7c36f0f71 0x21ec4d8401f884a 0x20b641687b8884b 0x142a43dc95d0f71)) (q (w 0x13623cdc4d70f36 0x12ec06d495d8c5a 0xfcc60084589363 0x2a0e0ec809313ce) (w 0x197e28383eb0cbd 0x1ee24b1c5cf12c5 0x45c3dc479f8f3e 0x17842b38bb6822f))))) (q (q (q (q (w 0x25e62af8978964b 0x310261fc519181d 0x6940e94c638a62 0xbac3dc41a583aa) (w 0x14140878bc485d7 0x31e61e08a22978b 0x319a192c3250f71 0x72c1b14c7f81f2)) (q (w 0x72e1d382d9121a 0x1ee216cc3790f71 0xc043dc42118422 0x46e178811a8603) (w 0x1ee2089c1130f71 0x4243dc4105820a 0xbee17d87b88213 0x1ee208cc1190f71))) (q (q (w 0xc9c3dc42fd85fa 0xc6618c87b8864f 0x1ee218dc31b0f71 0xbc41c042e785ce) (w 0xba617487b886c7 0x1ee21b3c3670f71 0x84c3dc420d841a 0x85610a87b88427)) (q (w 0xcaa199c2f10665 0xbc410b432b85e2 0x86e178821a842f 0x1ee217cc2f90f71) (w 0xdf43dc42ff85fe 0xdf641387b886f3 0x1ee21c0c8db0f71 0x228c3dc482792ae)))) (q (q (q (w 0xe1e17883869147 0x1ee246dc9b30f71 0x1dbc3dc490d932a 0x255e61987b88edf) (w 0x1ee24caca010f71 0x20743dc49b39386 0x270e56987b8903b 0x1ee2500caa90f71)) (q (w 0x2a2c3dc485f90be 0x2aa657687b89517 0x2a624bdc97b0f71 0x28c43dc4a9985e2) (w 0x2b4e57b87b89463 0x1ee221dc43b0f71 0x28a43dc425b84b6 0x110e22187b89453))) (q (q (w 0x1ee2576c2f116cd 0x263c3dc47618ec2 0x2bde5e787b8931f 0x1ee25b3cbc10f71) (w 0xbc42d543ef87de 0x1e2617887888b57 0x1ee25e0c2f1185d 0x2fec3dc4945928a)) (q (w 0x876178821c979f 0x6c25d2c2f11749 0xbc43ba41b185e2 0x27de4fb87b88eeb) (w 0x1ee215bc2b70f71 0xd0c3dc43418682 0x294e1788a528687 0x1ee254eca9d0f71)))))) (q (q (q (q (q (w 0xfb43dc4b3f967e 0x44608887b887db 0x1ee2536ca6d0f71 0x13443dc41a18342) (w 0xbc6178865e89a3 0x197e129894d0865 0x18da2e5c0670b95 0xc0231bc64705d2)) (q (w 0xd821b3c2e906ce 0x1d4c4d740c98192 0x135c0728ada86c3 0x229c2a584c51556) (w 0x24da3dcc4f90c8f 0x43c489493786a2 0x1be450c8c2c821f 0x146c1ac819b1626))) (q (q (w 0x19f442a46f98a42 0x215638287090fda 0x21541e88c051741 0x146c29986db0e4e) (w 0x22c62549138a42 0x2e8436c805b119e 0x30146098989071e 0x244c4848a1907a2)) (q (w 0x2d5436a405b8a66 0x286440a87510d42 0x304c60286a50d5e 0x244e0788c4a8dab) (w 0x12941c4887f180d 0xd2c213892307a2 0x20ac41287d10076 0x15cc5aa851b049a)))) (q (q (q (w 0x1f5c4fd87d50ae2 0x1abc36a87530ea2 0x244c42a86850d4a 0x24419d86d8894b) (w 0x16dc4c482bf0d26 0x277c45e84a5180a 0x1abc38783190f62 0x1dcc32787510d76)) (q (w 0x1f0c4fd835d0e92 0x1eaa048c63b12ee 0xcee40a814d124a 0x544349c4c50f25) (w 0x131427f8a8482a3 0x13fc2628a270016 0x2a145d2415182a2 0x56c1f284f28dab))) (q (q (w 0x1162279c4ff12d2 0x104c27f881b12be 0x54426284f290ab 0xf9422c41518d26) (w 0x1a4c27f80e51036 0x5442a68b3c81cb 0x52442a40e581ca 0x1a4c5b581030016)) (q (w 0x131427f84d701ca 0x5460ee8b4a81cb 0x13ce32285550cd5 0x196c5558ac11699) (w 0xf942b344ff81ca 0x131427c8b4d155a 0x178c2e9859487cb 0xd5455943e987d2))))) (q (q (q (q (w 0x304c60288908cb7 0xfd4221466b87a2 0x1a4e17589168887 0x2a8c03a85070e75) (w 0xbc62e982f08e77 0x20f4223846b0759 0x18c428383eb0bae 0x1cec5518075098e)) (q (w 0x1a3a03ac9c305e2 0x1d461842f18266 0x111e5d6841480eb 0x18c42648c4f0235) (w 0x1d41f584d509ba 0x2b3422c446b8ba6 0x2a6400583e900ee 0x2e8c56a8631098e))) (q (q (w 0x11ac2e983eb09aa 0x116425582a488d7 0x11ac4fb800a854b 0x12d422545d787d6) (w 0x18c440e42a5854a 0xa942eb43ef87de 0x174c23583ef07d6 0x1e8417b87be854b)) (q (w 0x1e4403288e885ef 0xfbe3e7878b0f62 0xa961f587b30549 0x112e00580771871) (w 0x111402380450629 0x146028877a88d7 0x175e2f282130b39 0x2d42347c2430281)))) (q (q (q (w 0x11aa39dc16501de 0x1eb4332446b80a2 0x1be637c805a8ef7 0x21bc5e5877b0fad) (w 0x2c3c3d5477b8712 0x1f5c40dc7c70f43 0x11ac43783a51796 0xfac2eb8427103e)) (q (w 0x18cc15284fb0f96 0x1cea40ec5d3111a 0xeec3d581750d4a 0x1cee0978be30fae) (w 0xe9c3eb87ad0e89 0xe2439d87c70752 0x174c2eb85030f9e 0x1f2c3e1812f07d6))) (q (q (w 0x109c152881f09f6 0x3640f7828c8e77 0x1c4222804d01aa 0x894185878b05c6) (w 0x109c40f83230f62 0xfac2ce84fb0f96 0x1462c87d30ba6 0xda026c2a50f86)) (q (w 0x1eac41780378a46 0x11642228a2307f2 0x1f5c198844b00ee 0x1cec02687c717c6) (w 0x1440e87c3025e 0x109c40f80750012 0x13ec3e585030f9e 0x22341f58bed054a)))))))))) (q (q (q (q (q (q (w 0x4245a8404d8ba6 0x1341f6830b8016 0x174c446863107d6 0x1abc52287b0809b) (w 0x15cc3e387510646 0x19b43eb853317c6 0x13ec3e587c30e76 0x167430a849b0c56)) (q (w 0x1f3c213881f0f16 0x223402684c10a06 0x112e15283eb0ba6 0x16dc07783670f39) (w 0x8fc3e38b1304da 0x59c08e8315062e 0x1abc40a86650712 0x15cc3a887470e1e))) (q (q (w 0x1cee40f80650a66 0x1ec23d6c86f0cd9 0x1f5c18583190e76 0x1e2c1f6844b0f5a) (w 0x13424d84c10c2a 0x167431586330c62 0x140c3e78427111a 0x175c15284fb0f96)) (q (w 0xfba026c3eb0ba6 0x3bc08b879d0a46 0x12ac6268b1d0f9e 0x1d424d84c1096a) (w 0x13410682a50a06 0x1cbc5eb87aa8617 0x20543bd846b0016 0xfb617387cb0e8e)))) (q (q (q (w 0x11ac17e8c430015 0x1f2c57487ab1796 0xfac2e985d709f6 0x140c3e782e7042a) (w 0xfb43ce43ef854a 0x1d243b9864f06ba 0x1774213881f07de 0x85427d830b0b2a)) (q (w 0xfac2e985d7009a 0xfb615285030f9e 0x21bc5e587a10fad 0x2c74264800b08d6) (w 0xfb4291879d022e 0x140c3e78427103e 0x13ec3e5830b05ce 0xa942eb804d042a))) (q (q (w 0x1f1a1f6c3eb0ba6 0xfb61f683ef862e 0xd22225c5d30c3d 0x29f413684cf01d2) (w 0xbe42258629055a 0x175c03a846b0016 0xb9c15b821507d6 0xc2c1f6858d062e)) (q (w 0x3a62e9804d041a 0x1eac31482bd109d 0x3a44378bcb0fae 0xfb42c683170f8e) (w 0x175c27d87cb0616 0xa9402683eb0ba6 0xde01b8bd881d3 0xea41dd87c70f56))))) (q (q (q (q (w 0x207c1c488170fae 0x18b45f08672855b 0x2d4458e860707d2 0x148c3ce8117131e) (w 0xfac2e985d7055a 0xdc3d58be30fae 0x13ec3e580e90f86 0x109c40f85030f9e)) (q (w 0xfa45b3430b854a 0xdc3d5898f0c0e 0x1f5c1f585d30bae 0x1f2c07487c317c6) (w 0x1f3c213881f09f6 0x45c5a882a50a06 0x11842ba403787d6 0x1dcc3a8885d0c9e))) (q (q (w 0x1a9c3578c610722 0x22da1d4c1670ade 0x16b412787590e1e 0x15c22283f916e6) (w 0x1f4c2fa82250752 0x7245e18587143a 0xd745f187d7025e 0x13844dc86808753)) (q (w 0x1fb45b088f9001e 0x1ddc3b8870f0d5e 0xea42ca85dd0c9e 0x2441ae85290a62) (w 0x4bc18580370f3a 0x8343d882ad103e 0x175c07487c3009a 0x13ec3e583eb0ba6)))) (q (q (q (w 0x109c15285030f9e 0x14cc4d287d6806f 0xfac2e985d70a52 0x140c3e784fb0f96) (w 0x1abc5af4091854a 0x18743a883f9055b 0x4bc2e985230ae2 0x103c156430b8f96)) (q (w 0x139400584590e72 0x2d4453584c907d2 0x1e7408b812f163a 0x1f1c04882150616) (w 0x1f0c1f585d3006e 0x13ec3e5804d01d2 0x109c40f85030f9e 0x8945f24037854a))) (q (q (w 0x126c2ba4091843e 0x1e2c46986af0ea2 0x8343d880370982 0x3a43e1812f009a) (w 0x140c3e784fb0f96 0x1361528427103e 0x148c58e81170f39 0x12d42558c4d009a)) (q (w 0xa9428187cf006e 0x2c7417f8658806f 0x2eb42ca862b0c62 0xfac01b87d50bc2) (w 0x13631d80378ba6 0xcec1e8838918e1 0xa438387c30eea 0x21a42d286590fba)))))) (q (q (q (q (q (w 0x1f5c3158b510dda 0x20ac2ca8c150fa6 0x1343ea85e10b56 0x174c03a83eb0f8e) (w 0x140c3e78427103e 0xdc15284fb0f96 0x2ed457d40298402 0x174c1f58029082a)) (q (w 0xdc1f58447006e 0x1a140788b568053 0x67400a82f4806f 0xc0200ac6b710d2) (w 0x295c5cf404d8426 0x2b4c0498a0681d3 0xa961b8885a833b 0x196a0d0c1a11061))) (q (q (w 0x2d72156c3930266 0x2a185c9250736 0x1e4c52984c9003e 0xecc22c8adf092a) (w 0x20b460e896d04f2 0x18fc412850314ee 0x7e07287d702ba 0x15a43c881f71045)) (q (w 0x24cc3ca4279884e 0x24f200fc01f04f2 0x19943c5878300ca 0x2c8c2a083a103f2) (w 0x1f2c22c8c51025e 0x63c00f83cb0ad2 0x293c1f3864101ca 0x18b426b80ef06e2)))) (q (q (q (w 0x7e3d8850310be 0x2cf45e6849308b1 0x19041f3801f05be 0x140c1b8885f149e) (w 0x140c4ff8408803f 0xcee623801e84f3 0x184454f83750235 0x9e431684c915fe)) (q (w 0xcec53c89ff0756 0x63c0ae8503003e 0x2c8c1ec885a803f 0x2d8c31681848237) (w 0x2c8c229801f0236 0x61607c879c8237 0xe843eb83b3100d 0xbdc0c287f91052))) (q (q (w 0xf2c2b481f303d2 0x61608d84f90606 0xe242a78ad90b01 0x63e24189d90fae) (w 0x1e740c78bdd0f55 0x61408d84f90f96 0x20642f687aa830b 0x61453b87cb0fae)) (q (w 0x1f2a08dc11b09f2 0x1e420c2c7c914ea 0x2f0208dcb950236 0x18ac31686410ace) (w 0xec2f0885b14c6 0x63e08d801f0f96 0x46c0c78835188d 0x9e62a18458831f))))) (q (q (w 0x2cac31285af07ad 0x294c5d28adf0bce 0x135c1bb82d308b2 0x13e427f8acf075e) (w 0x46c00f8aab098a 0x1f2a08dc18f1266 0x216c191818f8076 0x46c1b8801f09fe)) (w 0x3f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1918587496001439842308),(3,41709335863388912284651536530642469004),(7,153933305790469),(8,812186592599971416576866459718),(9,84634842762101855451463685),(10,126032730542820661523546117),(11,10920940888539839766533),(14,515044718053547161499015979150),(15,139103321989175),(20,1876169),(21,108312298430598),(25,232759023920552554471440326663),(27,123627313031446085668937753),(28,10551960982613777399815),(29,1139536063473451095),(30,1261048030455603207),(32,129659876868988179732037639),(38,8449455560357066211380),(40,896320791733747847),(45,2576106208142118839890548996939801),(47,14093884489946423107615),(48,1261037035473543173),(58,15369576601),(63,140204712845519),(68,900812294652559497),(69,1823973793681547270),(72,8781695123054638997543),(82,515044717463179285298995593348),(89,8412152194057900466201),(94,8301967165713808564359),(96,113260906021007),(100,515044718680813020649050218548),(104,467994533489602041545992814728),(105,14462598659850004193286),(112,28412155085388391460806675),(114,15101255881),(115,4685864843627626627097),(116,421959773000579567318779125059917411565572),(117,139103321989303),(118,968374535534575763),(127,1033125766064871907334),(128,4685909874125201203225),(130,86321663205428),(132,10000425012),(133,846763051877277829),(135,125908578148485),(136,1013422629590343732),(137,86321663090740),(139,10537312308),(140,10000310324),(155,6287759921559154397826974975311876),(156,25993897505195122300600324),(157,87421443301508),(158,100615582834820),(160,1044962122311000230),(163,1396163717603188767),(165,122060220588185),(166,100615985488004),(167,118208171532420),(168,1013431975707664541),(184,1013396238090027144),(185,10478448742390829391884),(186,1860034479222349855),(194,12618536826695666352150),(196,8080642276071874658451),(198,12953509928),(199,1139536064413237416),(201,71938096854073946101915783),(203,572010485298987070),(206,631411987850383259507547480116),(208,9335115477818055286836),(210,67102393467518591308046478),(213,1819489987679600669),(216,623979814585573784367605579829),(219,15052980065542886490143),(227,8227964015537009361036),(228,563003285842878486),(229,62871263923448669401227409),(231,59243416400319521383055493),(257,89464348029149190027550728),(260,6004316231099598000573751083728900),(262,125905424130100),(264,95118829854772),(265,125905692565556),(266,125905155432500),(267,774711505958502453),(269,1026913085091250229),(270,1139537709519003701),(273,2064485),(278,886453928013460628651850924038),(280,6004321182859828938078344638955526),(286,8560329705974398263431),(300,8781695141208057626801),(301,16979828788),(303,1396172513025007638),(306,37478951172067865758367772),(316,1013432526134952140),(317,76775349870719781553152165),(318,12819341489),(319,4503227309703474267309133080502280),(320,13023761630398553096200),(321,69219341984059482428383380),(326,130302598029444),(330,435607954403384291147500871791284314062852),(333,13209309965838314905647),(334,1052357243690982083009507156015),(335,4095636594410358407207),(337,14094960859603549274190),(338,139103590424628),(340,109960826658825),(342,3210026233041367851037),(346,1062963875161890992),(347,127008962437172),(348,72240992360238507778736264),(354,1441220604597739537),(360,572010484359159839),(364,103915459944500),(371,12282388532),(372,12550823988),(373,12013690932),(374,70126220757663846895968406),(375,4685909879623765975069),(376,1860034478551121951),(377,17281931519695260432695030251784413201),(379,963870386418819095),(380,12684927028),(381,12684795956),(382,11074183220),(383,103914923008052),(384,846774597487591476),(386,89464311009554755215458329),(389,572004985794428959),(391,31133049917342388060495894),(393,1139534965237276850),(395,12953509940),(396,12282306612),(397,12282175540),(398,8781690626611434561671),(401,12953395252),(402,12953264180),(403,11342651444),(404,10268180520),(405,105565331456053),(406,4685909894469454848025),(407,100066833662005),(409,105564391800885),(412,1860056471401144375),(414,77078245336349749439611014),(415,9298023808193461977243),(416,8449626711987856973876),(417,9335083923479846879284),(418,124258908332187),(419,871547267936407506831356313628),(420,1022421581635739802),(431,7969961825925885845636),(432,15237479035874883067945),(433,7084401006900166230069),(434,9335115465172194959549),(435,842263300809064500),(436,17114833089),(437,139100905914525),(438,118761685811348),(439,106115556941876),(440,139101174472756),(441,1148536115432775837),(444,139100905775156),(445,8707908163813708087502),(446,118761349914676),(447,89466598545441380863647761),(448,103915527053364),(449,812186592599971412728172576772),(451,1135011021691519029),(463,572010482681241625),(465,14093884489946221633567),(466,106115691372716),(467,106115691282591),(470,119860794851527),(471,1139534415481471191),(472,9408852906269715611783),(477,140200551743647),(479,140204712648887),(481,1148555357825917087),(482,864796144030818462),(483,9372022455321329352886),(497,76473081310633502633525393),(498,125909182636182),(503,12281446452),(512,423386198627786759),(514,31133160660864922755940356),(515,131406270963916),(517,981902929958609095),(518,9408884439714182652111),(520,14631444681),(522,2064437),(526,9408879933364500881543),(530,4685968444011242053657),(532,11843381700307326525471),(536,26296830094017161244958745),(539,1139532766213562525),(541,139102919041076),(544,7637807818416556556438),(545,125908175331380),(548,8523409190730717003911),(552,224306412503116),(555,37782769078483210838769672),(558,8449613206687204286623),(559,4575211414528773963804),(563,26296534901072136656592904),(567,1139535514053419196),(569,126457260597391),(571,7637740225933668204588),(572,1612345848116158543),(576,13209454081026391023695),(578,1480737233094692327419541605974025),(581,123709958054086),(586,123708817088660),(587,69823804943402543954854023),(594,982953711112097327789247799321),(595,3542180230654153293840),(596,571992890830938134),(599,1013423726350557329),(601,123709957972169),(607,68010047252095123510665352),(613,1126020317795803295),(614,37782510923156367232720925),(616,8744788131264694026292),(625,180875971715142),(627,31133049917337438513209366),(631,626464762382658490173450535057),(632,1031449124137525401),(633,140203706245335),(634,8523395679932774604932),(639,139103322169532),(648,2398355985746165399560),(650,8781695141208057839798),(661,436899197472710678),(663,14906410433261427138601),(691,125908712800453),(694,12987079838376689000521),(695,2287643984011888607240),(699,140203236565127),(701,8301967182756440096913),(713,4685968444013859799102),(722,38387195238940657437827097),(724,1148557008301383839),(728,10268876934),(731,11806479192864413949969),(733,1031444175932506318),(741,10330505473189151449105),(747,1044961020786090036),(749,127008962699471),(758,139101174227101),(760,1860056471602651158),(766,140202833731744),(773,1148544913673674942),(774,1540300897656692758),(775,591805161882311353947127013526),(780,1013429776617300125),(781,1031448024357462222),(791,1130507972356915350),(795,1148542163887808564),(803,140202833805527),(808,15053106167432971141196),(810,140204712960188),(815,446499651663900788226638423720145010892808),(816,6652887871751758288414238459346948),(821,6490685537142221997966909744947229),(826,213856219611140),(827,11437553313091718209561),(828,1769943792292634630),(829,125908243038405),(830,3449113),(831,1751935993403334700),(832,222652312633348),(833,224851335888900),(834,119996218165268932454457362),(835,188574767759422),(836,31435871731111196889497625),(837,188570405363750),(838,3547445),(839,1044962122311000199),(840,216057927548972),(841,5866771763054439981108),(843,3318031),(845,3481873),(846,3547409),(847,9334836215053907296401),(848,1585336894333083677),(849,140202833338513),(852,2629913),(854,3514649),(855,3547417),(856,3318043),(857,3350811),(859,3416349),(861,3547421),(862,3383583),(863,3514655),(864,3547423),(868,3350823),(870,3449129),(871,3481897),(873,3547433),(874,65289742594346048333979701),(875,4575211414528572620828),(876,217707194990636),(877,222657145061452),(878,222105241501740),(879,224854020571180),(880,3252549),(881,2140043014223769698320),(882,160949736339449430612774133766),(883,1148544913673625793),(885,167681563672652),(887,2213847999418284015624),(888,3449141),(890,31435650392705809278074888),(891,846764701547470995),(892,2576106208142118839880102831136785),(895,3547447),(896,1148557008100139167),(897,139102919524552),(903,3547457),(904,16980082861),(905,42207532655818064186526380050776989832),(906,3318109),(908,1148557008301654164),(910,3449161),(911,3481929),(912,3514697),(914,215421213909605466986906886161),(915,217709342736460),(916,1148541615004664012),(917,110514140233862),(918,123708548219014),(919,100615985537171),(920,227055460081734),(921,3449175),(923,194068164886588),(926,38386973864497126689980463),(927,463910897484767239),(928,1139540459775164573),(930,572008833883758614),(934,3514721),(935,572004986129932319),(937,3383655),(938,3449191),(939,3481959),(942,4021840609816753848364),(944,77078356052838589326934068),(945,115457101705610653489283148),(947,123709555400911),(948,140202833805519),(949,871547570167862399491385966636),(950,14161068164),(951,972861641145221172),(953,3416445),(956,4685968442362645954608),(959,197370860912734),(962,725163654659670032),(963,53199193144132843315757192),(964,9372085527150213128245),(966,7121127828872801714200),(967,125354527137816),(971,8449347462419258081413),(972,1148557006959206557),(973,8265105230804615889044),(975,123709487816756),(979,119696643221686665119080477),(980,7674561691126296838279),(983,14698610836),(985,14698610884),(986,31435650401709160040374280),(987,31435023117833409453522952),(988,17114603735),(989,391843406701338644),(992,139103321718937),(994,3468379728164115685401),(998,72241213829253783685759111),(1004,1441187618913443871),(1005,1540287703718486089),(1006,139105000063037),(1007,2892057),(1008,29319919527911915526496276),(1009,1396185707835744278),(1010,3468379737509561810952),(1011,3579060201952221798408),(1012,30527775260712291088408584),(1013,12618009843414641926169),(1014,3383639),(1015,837764099362381959),(1016,31133308234815862091358230),(1017,3383607),(1018,314466089934835922396606816260),(1019,154485544902678),(1020,279253415144636436),(1021,11437274089914821238809),(1022,12618144960200965808201),(1023,140204712386717),(1024,140203706269907),(1025,122060220711062),(1026,3468379737509561810964),(1028,16980123821),(1029,16846094484),(1030,139104060375188),(1031,31435023117833409453539336),(1032,17114833069),(1033,140202162249881),(1034,3383679),(1036,69824827285535),(1037,864777998397267993),(1039,14563213336),(1040,119307280056392),(1042,17114833084),(1043,972892981387534388),(1044,88517129011230),(1045,17114833125),(1047,3579082729298824781846),(1048,139103724937380),(1049,4685968444013859700798),(1051,314467903397401870129397424169),(1052,1148555358362935455),(1053,572014334193623119),(1055,436900847076171846),(1056,2892097),(1057,4685909887870908629023),(1058,127008023060630),(1059,76473118285205137123434641),(1060,1013430327178879111),(1061,67103352950436193197244548),(1062,1720444882952658999),(1064,1400655222267109407),(1065,57429843203460139597349006),(1067,1720444884026400823),(1068,10268876852),(1069,16980418748),(1070,3320765255823988736044),(1072,14497276052),(1073,1035942826683719814),(1074,140204712902846),(1075,105015844151461),(1076,3416373),(1077,16980222140),(1078,972890232944042131),(1079,140200551833772),(1080,1589827299619561545),(1081,1139541563179573456),(1082,12986944727638283509791),(1083,9408852906269245431961),(1084,227055460081686),(1085,115461875351604),(1086,1265568126448885833),(1088,1396185707835744294),(1089,292768064666525734),(1090,571992890830938150),(1091,2629929),(1092,345764107516461582118808967110381446242440),(1093,139103322087625),(1095,99135717629532080812924953),(1097,3137879),(1098,1441221704109391903),(1099,31435650401713008532815880),(1100,31435650392705809278091272),(1101,31435650401713008532832264),(1102,240189082487614001732624154655),(1103,572008833883758630),(1104,38386973868998526354579500),(1105,139100905914420),(1106,1540300898059345990),(1107,140202833797270),(1108,1441221704109449264),(1109,194072325898302),(1110,572010484359217183),(1111,572010484359241759),(1112,99135754568056224505733137),(1113,1126024165750956215),(1114,3514711),(1115,1441220604597764125),(1116,572008834085085222),(1117,127557309030589),(1118,3579091739246523301948),(1119,67102135271649454511538321),(1120,8781695134059420057773),(1121,130857454665901),(1122,8523368657784919023751),(1123,9408974512256620175567),(1124,140204578291884),(1125,1071984268556165296),(1126,257515709381291302889053274120),(1127,218254266122244),(1128,436896997912944662),(1129,1261030437330010129),(1130,1017933926738911410),(1131,238048428613670),(1132,31434469571377318393446417),(1133,118761349947444),(1134,140202430685341),(1135,1139538264443338916),(1136,1860091655303389209),(1137,689131017068421252),(1138,2398355975300804952081),(1139,3579082721599223398417),(1140,3579082725447514095624),(1141,1062963875027230853),(1142,124830076656737784900608025),(1143,869299194304913553),(1144,31433842382078812268707848),(1145,154487222747158),(1146,56829324605287432133439569433671221335),(1147,1148548761561579679),(1148,1261038134985170951),(1149,140204713033918),(1150,122414069741441198682423302),(1151,12953264182),(1152,1044961022799282309),(1153,123709756727456),(1154,22065294554938933353062422),(1155,1261048030589820950),(1156,176480139878479),(1157,89464237222577360865640473),(1158,968361341596360756),(1159,3579091736498750930966),(1160,7674624745370176069774),(1161,423386195674996755),(1162,127008492937417),(1164,106397573658627413568462856),(1165,1148548761762881695),(1166,29319845655362830996938769),(1167,8080520668986331078804),(1168,122060287959190),(1169,1441187618913329169),(1170,1720444882482896927),(1171,130857454641328),(1172,2398324448454548594696),(1173,163279154610184),(1174,89464347903039054343880729),(1175,7674633752569565028488),(1176,1144019871287582878),(1178,8523409190731657134287),(1179,1842040971433844782),(1180,118209782145156),(1181,1148555359033942175),(1183,123708212748441),(1184,38387490413869084560539692),(1185,8560302678878136598664),(1186,9335115476717268402228),(1187,1013428677173125280),(1188,1148541614534811808),(1189,1013428677844263072),(1190,1071983720074371111),(1191,9408807852129016660127),(1192,75564874335441879613825181),(1193,140204712665247),(1194,123709958053911),(1195,1148557007630098484),(1196,9408911461310067622054),(1197,140204511650014),(1198,138003206406292),(1200,140204712779966),(1201,1148544913673625776),(1202,1135012671898640540),(1203,6936718953624775065733),(1205,140203236270257),(1206,139101174472878),(1207,140203236532443),(1208,140202632208556),(1209,1148544913472061599),(1210,1130533264211607716),(1212,140202162356383),(1213,84672462872628),(1214,11437373174605322436639),(1215,968389378672681031),(1216,1585335794821341257),(1217,1787959290313760772),(1218,1720444883154198590),(1219,7637672709877039988872),(1220,1261030437598470149),(1221,14430085321),(1222,1585320401323122719),(1223,9408623198495705374772),(1224,1139531116677685405),(1225,125908510998661),(1226,118210654609460),(1227,227053312335894),(1228,572010483352567839),(1229,1950128462002315286),(1230,9408911461862038290630),(1231,1396149973036507155),(1232,108313439338637),(1233,1148540514956067020),(1235,986407080079646870),(1236,1261038134314082312),(1237,31435023117832309941911560),(1238,12102005474083973177412),(1240,7563957791725995524232),(1241,68916520251368111275745332),(1242,1824027674583752780),(1243,122609976574111),(1245,14130629332913430413334),(1246,1783495277937418316),(1247,1148544913472233631),(1248,572008834085142588),(1250,118211594494100),(1251,257511175503594342411764285448),(1252,210015244132399),(1253,532345652543115231215155879944),(1254,1013428677843878047),(1255,14429618245),(1256,1044962121573064870),(1257,4685936917165254303791),(1258,1148557006892097695),(1259,1396146124343336982),(1261,2515258979330831625076551089963012),(1262,14430052500),(1263,3579091739246523285552),(1264,12618036865012607426579),(1265,31433842382079911780335624),(1266,9335052420825329844358),(1267,14430011540),(1268,1139548160517324957),(1269,62871669679760696973426833),(1270,1441221708136063035),(1271,1918587497101152796676),(1272,108312969494662),(1273,1441220604597854239),(1274,99135754568056224505602065),(1276,19647369056666439204921348),(1277,1585335794821480477),(1278,125908578574484),(1280,8301904114219379490868),(1281,7932955736241568268447),(1282,140204712927439),(1283,7637744768021773295756),(1284,1040449725315408017),(1285,1022421581300023446),(1286,4021840617514677665836),(1287,4095636594410358423596),(1288,194065480204296),(1289,29319845718411576177057817),(1290,29319919473868719998050324),(1291,1819489987478298665),(1293,31434469665955660219686920),(1294,1148548762098712766),(1295,85770296107069),(1296,1867901),(1297,140202430939295),(1298,8523364151436311257238),(1300,10000318516),(1301,4685896368825488072733),(1302,238048629997628),(1303,176475777458198),(1304,118210989957172),(1305,1261055728110739476),(1306,1860056469454905366),(1307,11364333886018043682836),(1308,5152323844186031364923433679986828),(1309,17114833055),(1310,2941209),(1311,7564011834922329342097),(1312,17114833101),(1313,7674633752569565028492),(1314,10330568524684251570193),(1315,53198639737299335484866695),(1316,4685968444011913281567),(1317,7674683292164526555269),(1318,3468280650071825137689),(1320,12101960372664677203976),(1321,702645114753835061),(1322,4685936901222000156713),(1324,1148557008704381135),(1325,7674638256168252850309),(1326,1585320400450560031),(1327,1747456585514975276),(1328,1585320401457192977),(1329,16980590821),(1330,1062972121566273712),(1331,8191327264458147291289),(1332,62870636653085369849487496),(1333,14698446996),(1334,127008962355252),(1335,1585320400987488287),(1336,129757876101284),(1337,118761685827734),(1339,140204712665245),(1341,15101255828),(1343,1062977070509400240),(1344,589329584920166268654061821960),(1345,64987363579003348823711877),(1346,14497235077),(1347,10330568524685056909337),(1348,140202632143007),(1349,123709152239668),(1350,123709957578897),(1351,127008761307337),(1352,68009715161149554038136982),(1353,17114832957),(1354,572010485164466207),(1355,140202833731774),(1357,139104060186781),(1358,123709756219444),(1359,139104999710877),(1360,125908175454341),(1362,1148548761964232863),(1363,140201625657503),(1364,14429659188),(1365,15101255813),(1366,972895731106570390),(1367,1148538315932352583),(1368,38386973864503722820165663),(1369,292768064666525718),(1370,1441187619047546897),(1371,391848905736118303),(1372,999917878962176135),(1373,139103590424753),(1374,8523395679382683246727),(1375,123709555318944),(1377,1261048029516054545),(1378,4685936917165254303785),(1379,14093884482798926438455),(1380,8191322758109539254407),(1381,14429692057),(1383,16980123822),(1384,1040457422635385037),(1385,9408636702147627589684),(1386,14496800915),(1387,8191322758108935544991),(1390,3210026233039891406868),(1391,139102718140621),(1392,11437553330685716389913),(1393,4685909891719199383574),(1394,7563957791726800871560),(1395,1049465172316979241),(1396,1585320401323089951),(1397,569519521424225367597751271558),(1398,864795044049289269),(1399,1787969185918369801),(1400,123709958062285),(1401,1013428677306982553),(1402,9408663734191356371094),(1403,1148557008301187124),(1404,38386715538020300621275180),(1406,9408879935014238273736),(1408,12987651859855224610908),(1409,10330568534579856269337),(1410,1860034479021023257),(1411,10331077449034330529817),(1412,1860056470931382303),(1413,1445725305213296671),(1414,31133418915280303409061913),(1416,4685968447312595968073),(1417,1261030437329993745),(1418,123709554892945),(1419,140204712976574),(1420,1585320401322975249),(1421,999917328870719511),(1423,16845930644),(1424,1585336894333091871),(1426,1139537714687459534),(1427,76473118312215738227761288),(1428,15101141152),(1429,1139538264174731440),(1430,1013431976445812881),(1431,139101979811997),(1432,423386195406536724),(1433,121332028120386467543837097988),(1434,1396149423549374502),(1435,314466089824141939459288670228),(1436,13208364209366677250121),(1437,119696643221686663911120925),(1438,15101313225),(1439,103365100068916),(1440,123708548587677),(1441,792319407395271588921607585823),(1442,9408965504507206557855),(1443,3210026235790281138201),(1444,118757189009540),(1446,15101255876),(1447,38386900045993434027507756),(1448,15235317908),(1449,1261055726500126728),(1450,193520556818509),(1452,14563328024),(1453,30829305680793252013326340),(1456,14906410399175895490589),(1457,1026939476390805704),(1458,17114833118),(1460,292766964819157014),(1462,391851652166107144),(1463,140203236565158),(1464,1071984270166999175),(1465,31435871731111196889522201),(1466,1842007985816510510),(1467,1860043277261791305),(1468,257513593465923043311625748505),(1469,309512213530320782689804173358),(1470,37782252628212986168188974),(1471,14610393324560448962604),(1472,855784546461073431),(1473,4685864846374794895368),(1474,1035941177416278183),(1475,38387453493357689371549721),(1476,17282053273581863058021672398012874777),(1477,3800421132487614603289),(1478,38386973832963681350393873),(1479,22065294554938933353062420),(1480,115458653732888),(1481,1139523418821107852),(1482,123708951240857),(1483,1720480069539602523),(1484,1720444883556900943),(1485,99135754491495030840434713),(1486,1787946096174227460),(1487,30829748429675369062522886),(1488,1819524072808636460),(1489,125908578181253),(1490,5756068781163868618805),(1491,1148544913673478303),(1492,14610114072242869878825),(1493,140203236565190),(1495,9408852906268775669913),(1496,9961593115210722435078),(1497,140204511649982),(1499,129757876101316),(1500,11806335077677747380245),(1501,1819489987813892140),(1502,123709957595281),(1503,1819489987679658030),(1505,562985691509088278),(1506,123708816695429),(1507,783720903834050715),(1508,38386604798997516188327944),(1509,105015642783903),(1511,16979968052),(1512,12483698833),(1513,869299194305134752),(1514,123709689569425),(1517,123710025072799),(1518,123708950970527),(1519,3800421132485601181704),(1520,140202699489439),(1521,4685909891719199383577),(1523,1148557008704413871),(1524,1013428677374107805),(1525,5571380628855558709256),(1527,140202833862860),(1528,4612122911576070422557),(1529,170435509936150),(1530,123709689569484),(1531,123709555335327),(1532,1013428677441224863),(1534,572010485164548127),(1535,1013424279059161245),(1536,8080394567646874599564),(1537,27203708975713964821717033),(1538,1441187617906696221),(1540,1585320400316342301),(1541,1441221704109490231),(1542,31435650401716857226207240),(1543,436899747497435206),(1544,1261055726500126740),(1545,1441221704109383721),(1547,1148557005885464733),(1548,86867257516055),(1549,1585335794821365789),(1550,140204712976577),(1551,86867257270295),(1552,515044718533180521813973803150),(1553,139104060399804),(1554,9335183032362355581100),(1555,67102135271650004401569934),(1556,9408857406568660320428),(1557,6456765792650860642348),(1562,154485075001366),(1563,16979968157),(1565,1261048029516038161),(1566,1148557008099860637),(1567,563003285842878534),(1568,1585320401457242185),(1570,6752310066280509202582),(1571,1867829),(1572,12617996332615759814681),(1574,14161658060),(1577,2695441),(1578,67103020796430335752716433),(1579,140202699579596),(1581,68916298890444174362026125),(1582,1441291523097853983),(1583,8523368657784918974599),(1584,1265580220942393389),(1585,1585320400987480137),(1586,15237582618668124790857),(1587,11807303351597028188180),(1588,139104261824705),(1589,1842001386330562566),(1590,3579091736498549604381),(1591,1044961022799651021),(1593,1860056472474886199),(1594,19647295278696244109811718),(1595,7010587004609114660999),(1596,140202430881951),(1597,71939646596776410226475208),(1598,8523251546600273862791),(1599,96725429056282854917644313),(1600,15200585531234789654536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733471,get4 s2733471 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733471 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114c00e80b904d9 0x18b45458790803b 0x17463a40b98cae 0x59c1e888a91392) (w 0x1ab438287831466 0x4bc37e87f30dfe 0x1e741ca8309072a 0x96c09787c70fae)) (q (w 0x2e400f88250f96 0x1eac57b87d68173 0x46e1e887d9072a 0x1fcc57b81470f55) (w 0xb4c51a87d685a7 0xd2c08d8705025e 0x7c3e380b90f22 0x116205cc3270f96))) (q (q (w 0x1f0208dca410ed2 0x139c3ce42d383c6 0x1e4425b8be9025e 0x1eac5fb82d308b2) (w 0x1f5c3c488190fa6 0x109c2b487030236 0x2d1c54487aa8237 0x2094520834b17de)) (q (w 0x1e2c2948bbc8613 0x1a9445a8ac309d2 0x2b844cb87ab0dfa 0xc243eb83951032) (w 0x139c1ff879d186e 0x8743c887d3025e 0x2e43e5811b0a0a 0x63a05cc01f0f8e)))) (q (q (q (w 0x189205cc0b9084e 0xce4382411b8bce 0xc2628d8c0e831f 0xee04180850075) (w 0x16f42e2823d0f61 0x49c1d087f8810b 0x184340852e847b 0x1ec037800a8673)) (q (w 0x454541433b8f62 0x8b6363822c86eb 0x1c9c25386e10021 0xe862448a648023) (w 0xea63b58a5d1139 0x19d21d5c0691435 0x4e21d9c1210256 0x24ac182403f807e))) (q (q (w 0x260c59d43d780d6 0x5a40b28c0900c6 0x19921f4c6ad0e9a 0x12453943eb9376) (w 0xb7e16f87b087db 0x2a106c20d0f61 0x263a09fc13f0292 0x5264978ad314d2)) (q (w 0x1eac3ce85231529 0x1cc3d844098f86 0x103e11288cc80e7 0x232a223c5e50c49) (w 0x2eac2ff8afd12d6 0x18ac4ad444b8b92 0x16d2206c55b081a 0x102a235c12f17e6))))) (q (q (q (q (w 0x104c262898b13ca 0xe3c16186de8817 0x304c5ba83d107aa 0x120e16e828e8827) (w 0x4160bd81050365 0x1ec20e6c0af0399 0xc943c644938bb2 0x12d632484ca8957)) (q (w 0x2b42260c509175d 0x140c4a344cb88a6 0x12be0f384ae899f 0x52270c5311819) (w 0xdbc064401581fa 0x1e00381b88193 0x1ec2179c2c705e5 0x17543d842d785ae))) (q (q (w 0x13a62e687b089cb 0x1ec2284c5d10f61 0xb843d843238646 0xb3e16787b085c3) (w 0x1ec2166c2cd0f61 0x1f43d840838106 0x1ee03d87b080fb 0x1ec2037c06f0f61)) (q (w 0xc843d8407780ee 0xc6618c87b08643 0x1ec2119c2330f61 0x8dc3d84235846a) (w 0x8ee11d87b0846f 0x1ec2105c20b0f61 0x2043d8420f841e 0x95e12b87b08103)))) (q (q (q (w 0x1ec212ec25d0f61 0xc9c3d842398472 0x98613087b0864f 0x922123c24d048d) (w 0x93410c4249849a 0x85e12682168433 0x22210dc24d0435 0x9341724089849a)) (q (w 0xcc6126833085cb 0xcca043c24d010d 0x9341974333849a 0x936126832a865f) (w 0x200a195c5191319 0x8342cc452f8abe 0x163615782468ab7 0x1b8a2adc4e50ab5))) (q (q (w 0x132426d45ab9392 0x12fe28184be8b5b 0x982202cb550809 0x145a2d7c2d70416) (w 0xb844d845178c92 0x174627286228b9b 0x169a2e9c53b1561 0xb3c13645d58bee)) (q (w 0xffc62445d985ae 0x9e2308c7c90f96 0x45426d42798a92 0x167230ac4c507e6) (w 0x18a230ec5e307e2 0x1154265464985be 0x1e2c17086288cb7 0xbd437986ad1876)))))) (q (q (q (q (q (w 0x12dc3c887c706ae 0x1f54324866581de 0xdec3158b510ca6 0x18742f18201041a) (w 0x196c3e985c3096e 0x115422985bd0f92 0x1926281850507e2 0x178c16f84e50c51)) (q (w 0x85c18b46c7896e 0x2f4a370c0250dbf 0x7cc0d781a90692 0x166c5a880230142) (w 0x169a011c3a50dc2 0xc5c2fa85cb147a 0xb6c04f86250f3a 0x1e2c25b84750046))) (q (q (w 0x2e2c3e183ff0c92 0x1f2428287910d8e 0x2d343e587d30a06 0x922011c5e307e2) (w 0xf6c5298315070e 0x2d441718317174a 0x3ac282859b0c66 0x26c1d286df03f2)) (q (w 0x12e447584750132 0x2e2c3e185e30046 0xfc45a687cb0d8e 0x140c3e485050f22) (w 0x11e400840238fa6 0xd740d184330a3a 0x1f5435b87530e3e 0x21ac35386a50d56)))) (q (q (q (w 0x116c07782ff02d2 0x27e03583ff0ad2 0x10cc28e847b0021 0x1fb438f81a30fb6) (w 0x1a9c35286ab0d6e 0x31120d1c3ff02d2 0x9443d5811d043e 0x1abc3698b0702ce)) (q (w 0x1a0c38b83830e46 0xd740d180f701e2 0x132400587d50062 0x27c58f84db0ca6) (w 0x116c100821705ce 0xffc324858b0ad2 0x1f0c03580230f8e 0x1f2428287911716))) (q (q (w 0x2d343e587d30a06 0xd740d1409f87e2 0x2d4432980ef0faa 0x1e7404f859b12ea) (w 0x11d404680990136 0x162c2b4845b11d6 0x2d343e587d30c92 0x1ac01187c707e2)) (q (w 0x14143c885030f92 0x198204fc4b90186 0x24b412a82270036 0xffc39986cd13c2) (w 0x6e38e888f00d6 0x2b204fc5e3013d 0x80401888f10252 0x1a5c2d683010016))))) (q (q (q (q (w 0x1b741738117013a 0x16dc16283570f3a 0xcdc150886b0faa 0xb1c49183d30696) (w 0x154c60f87e4815b 0x11fc05641a38a52 0x11d404680c7019e 0x1c2434c84b70bc6)) (q (w 0x27c3c582c70036 0x162c0358b8b0f86 0x1f4c28287910c92 0x1f241f88b4d0f96) (w 0x27e01187c70a06 0x83432986650fa9 0x16743158b510402 0x114c2f184e506f6))) (q (q (w 0x1f241f8850508aa 0x8e04f80230a06 0x10e06d804301ad 0x85a011c65b0045) (w 0x166c23a8285004a 0x2a04fc4b70bc6 0x904122826d0302 0x161c1078900815b)) (q (w 0xfd41b640c789d2 0x6062628ab881af 0x2aec0c083a10ac9 0x1141f641818bc2) (w 0x5f43f7800a8353 0x5ee0e881d302f6 0x161c2e484b10a29 0x89e30b866c835f)))) (q (q (q (w 0x198a122c06f148d 0xad212ac3990bf2 0x299427b42b5890e 0xbfe211880285b7) (w 0x189219bc56713cd 0xa3e2f5828f08da 0x13da003c027000d 0xad416d43498912)) (q (w 0x142411b814085b7 0x189428486128283 0xe0e388897086db 0x187c3128ae70bb1) (w 0x179416b8628870f 0xec457543a189ca 0x27c1d043a58a96 0x11d442c86310142))) (q (q (w 0x159c4fe85e309aa 0x7b425b8bc5162a 0xb9204fc505157e 0x141458a40a18556) (w 0xb962a285808557 0xe8625b85eb0c49 0x27321edcabf08b1 0xf6a0f4c4f903d2)) (q (w 0x13e41edc94b1206 0x82c2f28a7087db 0xb9439485828867 0x115628184cf097a) (w 0x11b62f7820b0b2d 0x1ce039807d0015 0x116203ecb7508a1 0x290422c447595ca))))))) (q (q (q (q (q (q (w 0x13942eb897888f7 0x122624e887488ff 0x12e654b8a2308b1 0xe0a267c0b708b1) (w 0x1e6460b84590aaa 0x103422c438380fe 0x1162206c5ff09e6 0x13a603f8a4109e6)) (q (w 0x11ea206c9270819 0x176446044f3940a 0x154c48d8973133a 0x14564b785090bfe) (w 0x9b228ec2b10491 0x259c18045658c6e 0xb6402641138226 0xba617488d4809b))) (q (q (w 0x8221d4c9810751 0x5c1d9815f0d86 0x57e0e38b44802f 0x268a025c04b0a39) (w 0x21940e3c07f1482 0x2dbc2bb858c8767 0x19bc32284588a3b 0x228a2c0c54b152e)) (q (w 0x163632a84e90c0e 0x6760ce807908e9 0x12120aac1551591 0x694529447580ce) (w 0x2c04c8244834b 0x11fa122c37508b2 0x13c27b448587ea 0x1394130459b970a)))) (q (q (q (w 0x13c022859d841a 0x912022c41909ee 0x83c3cb404f83b2 0x91604c85cc841f) (w 0x260ea80090321 0x161c53682370ac9 0x7ac572419196de 0x70c0718176846f)) (q (w 0x133c06c4177838a 0x11620e1c1d915ca 0x2b940e184198962 0x157461344cf85c2) (w 0x55c25880b71222 0x104c228456583b2 0x21722d3c52d093e 0x11021d1c9410746))) (q (q (w 0x1a3463345ad82fa 0x76426745cd8e1e 0x235a2ebc057099f 0x199c3bc87830526) (w 0x178e1ca85370bf6 0x30ec0b485d70f15 0xa5c36081768baf 0x17e41d187790f06)) (q (w 0x17dc419417784c6 0x1202131c537093a 0x11b214bc7510eb2 0x178432c87410c56) (w 0x1162236c36b0fa2 0x1884315860918de 0x71c5b244818c52 0x17ae07d8b32838f))))) (q (q (q (q (w 0xf4c53085d706a6 0x1abc3a687ab07a2 0x1e0452681210e1e 0x143c4e987450f06) (w 0xe54286852d130a 0x11d22f7c7c90e7e 0x210c44b835301c2 0x8f629d8999047a)) (q (w 0x17de1548b1b1355 0x18242e884b1075a 0x1eac4c889b708b2 0x11b414882cf047a) (w 0x18f43e884e50bc2 0x1b5c22f845b08c6 0x192c3e982630bde 0x1e443e484c5032a))) (q (q (w 0x71c3eb83951596 0x15cc5ba87368bdf 0x14dc24e85e30e86 0x178e1ca86d70a4e) (w 0x29841a982930bd5 0x1eac1e883d30bae 0x4ac38786af0e9a 0x1e0c3c08a4d0242)) (q (w 0x26142878745113e 0xe543e4850d0a5a 0x282420b85f68bd7 0x1f244c889b708b2) (w 0x210c14c823c8bef 0x127c2fb87ab084a 0x17ac2f1845b08c6 0x13140ca864b0bde)))) (q (q (q (w 0x1e443e481c70fae 0xff42ea423d9596 0x55c13782ec87fb 0x26641e887ab1742) (w 0x2dd45d0873c8bab 0x175611d85d506a6 0x1d4c1fe87d30a12 0x15cc3a887470e1e)) (q (w 0x14dc24e87430e2a 0x1b8a1fec6d70a4e 0xf4c5308353069a 0x1e04387874d07a2) (w 0x17be29689850f06 0x1cbc1708565009d 0xaa425189ca809f 0xa6a2b2c7c90f16))) (q (q (w 0x1e0c3be870f0eaa 0x18ba14dc9850bde 0x24e432186030792 0x12ec30a87dd0c46) (w 0x8ec4e884590bce 0x266414d87d30a12 0xb8402787ab0736 0x1f5c286852d0aca)) (q (w 0x1e443e483cb038e 0x17e4371429b9596 0x20cc1a9834d0186 0x14ec4cc88430aca) (w 0x4544c98c468187 0x26dc22c81550016 0xf2626289910e5e 0xf243d5839b0185)))))) (q (q (q (q (q (w 0x71c3eb8acb0f22 0xf2614c8a0e8187 0x210c4198353069a 0x1eac29d839b1332) (w 0x30c3e985f70bf3 0x113422d8463093e 0x8f43e1829b07fa 0x13140ca864b0f92)) (q (w 0x71c3eb8acb0f22 0x8f60148c468187 0x15cc3a388151731 0x1f4a14dc49d0a6e) (w 0x1d44387829b0baa 0x12743a187150ae6 0x1b5c29387c30a6e 0x1c7421743fd8bc6))) (q (q (w 0x22141e885a30e12 0xb40a745a3872a 0x18ac27b88df0b2a 0xeb415485a30fba) (w 0xb3c30486230962 0x16fc3e8846d0bc2 0x2b2c3c884c50fa6 0x8f43e481c70fae)) (q (w 0x264422c89b70b7a 0xaa410f827e875b 0xeb4504841713a2 0x1eac4c889b708b2) (w 0x1f5c2628395115a 0x2b2c3c881c7047a 0x121c311427f8b7a 0x26dc22c84f70c12)))) (q (q (q (w 0x22bc3d5899102ae 0x1f4423685e1059e 0x71c3eb84c50b7e 0x26442fc43ad8b7a) (w 0x1f4c11d89d108b2 0x127c13f87c3075a 0x1f5c226845b08c6 0x8f406185bd0f92)) (q (w 0x114c1d6427f838e 0x1e2c31984a306f6 0xe6c3d5804f1406 0xa4411985ef0712) (w 0x16fc3e8846d0bc2 0x71c11e87c90fae 0x18ba1d6c50d0b7a 0x26643ee8c251262))) (q (q (w 0x105e3eb83cb0376 0x99c042862b13d1 0x1eac39782ed0016 0x132c49c87d1082e) (w 0x274422c85e70c2a 0x1f0c1d687d30476 0x9fc1fe850d0bd6 0x8f43e480c30b7a)) (q (w 0x65432581c70fae 0x1c32061cacb0f22 0x195a13fcc0b07d2 0x1744315861315da) (w 0xf2c62384e506f6 0xeb42658c46875b 0x15942f384bb05c2 0x14a44db85570aba))))) (q (q (q (q (w 0x137c5ac82ef0f56 0xeb63ce81c70fae 0xb8416b81ff184d 0x311c2f085d085af) (w 0x2b5c2118863091e 0x1e7417787ab0f86 0x12d41b1865887fb 0x178419b85af0c82)) (q (w 0x8e40248c4709ca 0xb5c1fe8a5302aa 0x2b5c0ab856908e6 0x1f2407c827f0f86) (w 0x1eac26283550796 0x1e740e387d705de 0xbb42198c468473 0x8e4284823b8476))) (q (q (w 0x9fc3e183ad02ae 0x137c5ac84fd01f2 0x1f5c17787ab06aa 0xb5e3e4879d038e) (w 0xbb64db83f1188d 0x269c5568567188d 0x2a1426a814f06c7 0xbbc3d584c505ae)) (q (w 0xb5e3ce81c70fae 0x2a144db840b06bd 0x1eac16b84fb1316 0x1e740e387d705de) (w 0x49c5b442d7898a 0x95c501435f86aa 0xdec10586331796 0x179c31e87d10c3a)))) (q (q (q (w 0x16f44db85570aba 0x82c11d82388417 0x1f2413f87c302ae 0x2d6427d84fd01f2) (w 0x1eac2de835509be 0x1e740e387d705de 0x1eac26283628417 0x2a1426a814f05de)) (q (w 0x1f5c17787ab0416 0x82e262879d038e 0x13140818c5f0015 0x30c10582d68207) (w 0xd540c78c0a8187 0x82e0868b90831f 0x1162061c0c30829 0x8ee2ed82398996))) (q (q (w 0x2c48589930fa1 0x3cc09c8031007a 0x184483816901de 0x1ac26f86cd0cfa) (w 0x1862ae845c807b 0x127438a8a171085 0x210a12bc6d70a4e 0x113424f88330792)) (q (w 0xa7c5bc42d78736 0x8c214fc39b1492 0x1e0c36986c10072 0x17c21280398d8a) (w 0xa7c15f83c90d22 0x1ac3e885c5040a 0xd341a9839b0f92 0x1f4c11d87d71332)))))))) (q (q (q (q (q (q (q (w 0x113c286850f038e 0xd4c1a682d704ae 0x14a40e387d71332 0x30c3e4863b0faa) (w 0x15cc01e874a8463 0x1b5c3e1849d0e5e 0x71c3eb879d0bc6 0x1eac061863b0faa)) (q (w 0x3bc521869e86c7 0x1bbc0ec80990976 0x1f442e282050aca 0x26443e4806b0476) (w 0x28fc2698b9286f7 0x1f421d6c1d90132 0xaa1fec5c50476 0x28fc0da84d5118a))) (q (q (w 0x15940ec8099075a 0x26dc1bd834b07fa 0x1f2411887ab1322 0x14a43e9879d098a) (w 0x8f4061863b0faa 0x18ec5b287d48057 0xe2118c02b036b 0x1a4402f8425040a)) (q (w 0x8ec15f83c90fa2 0x143428783fd053e 0xd3416b8257089e 0x14ec4cc839b06a6) (w 0x1ac31d82310fae 0x1f4c01589150f92 0xd2c1d640398186 0x11641ba837b09ea)))) (q (q (q (w 0x26441fe85651412 0x17da02fc9150f92 0x14dc36b845b08c6 0x1f5c02f852d0ad6) (w 0x1eac4c883fd16ca 0xac48a87c90072 0x1f5426280c30fa6 0x225a015c79d0c76)) (q (w 0xe612b845f08c6 0x17e38786af0671 0xfac3c18125023e 0x98c01c850f130a) (w 0x1ac4cc839b069a 0x86c24140398b86 0x290c030836b0e82 0x2642f384bb1726))) (q (q (w 0x15744db81d906ea 0x1f5c2b280390f56 0x18ec3ea8529038e 0x30c3e485c30f3a) (w 0x14ec01c40998056 0x126402480868073 0x2fc25886090386 0x1a7c19b899305aa)) (q (w 0x20545cb40bf9322 0x2c35280af034a 0x4540838169029e 0x311a083c15d01de) (w 0x127c1b140bf817e 0x2fc0778107142a 0x1e743ea815d0aca 0xe43d585c300d6))))) (q (q (q (q (w 0x1f2404c81b50fae 0x41e061863b0056 0x3bc17980bf0f15 0x2e6c39186af02d2) (w 0x15ac29b86d708c6 0xe43d581070a5a 0x170c04c81b50fae 0x1f5406187c900d6)) (q (w 0xac3ce815d0c76 0x20c43e8402b847a 0x1ac37787e90402 0xe607c83550f92) (w 0x277427d86d51089 0x654262815d0072 0x1f5c14b866a8073 0x1ab435781c70e1a))) (q (q (w 0x1f2403585c302d2 0x3e401c87d3047a 0xac290851b06aa 0xae31d87d50186) (w 0x1845338a550f85 0x71c3eb82ef0f56 0xd5431e87d1098a 0x1f4c3ea8acb0f3a)) (q (w 0x2e4454284d50206 0x30c26f84c516b2 0xae01587910c76 0x29ec1f681ad09fd) (w 0x2c4c35489228073 0x1f3c01c84148133 0x54422c40bf8056 0x82a061c1dd0bfa)))) (q (q (q (w 0x20c1224107898a 0x6961e58332822b 0x7ec170836d1655 0x21ac57681a507da) (w 0x9e420a84b70bce 0xf2c2a4854b0a9a 0xac27c87ce834b 0xebc3b38458835b)) (q (w 0x6b420a820595e2 0xac3e780bf034a 0x190c3098386834b 0x2aac04f86530206) (w 0x150c2a480e514f6 0x9e42f383db0af2 0x21ac5768501040a 0x14041e5820504f2))) (q (q (w 0x69405f865d013f 0x2fe20a802b0f9e 0x140405f86470fad 0xae01587cf034a) (w 0x2fe53185e10901 0x216a0d2c2cd0f0d 0xac62387c706ee 0xad41a48364835b)) (q (w 0x19041fa85671272 0x178455d8a63146e 0x1a9c43484c510b6 0xa43e4806b02d2) (w 0x3e4623802b0f8e 0xcbc3c881ad0f3a 0x82e16887aa835b 0x298c2728641017d)))))) (q (q (q (q (q (w 0x1f1c05fcacf05be 0x6b60d68c470056 0x59a10dc1c70fad 0x1ed2118caef1306) (w 0x9163e4878b0552 0x1f0a0d6c1ad0829 0x186a00fc01f01d6 0x197a075c5430a92)) (q (w 0x105212bc6cf0e3e 0xad63e3829f803e 0x4fc556402b8056 0x2d6454284d50ace) (w 0x137c531862d0c82 0x6b43ea8c4702ba 0x148c083879c827f 0x57426f87cf027e))) (q (q (w 0x7dc1f64107835a 0xae0158106827f 0x41e20a80bf188d 0x1e2c15484a311d1) (w 0x281c22c41ad8f92 0x6d62af81b4859b 0xd7c13f87ab0fae 0x1e7407c87c706aa)) (q (w 0x302445042d18f22 0x1d4463f83d10ae2 0x1ab435788690e1a 0x16aa16bc3550d4e) (w 0x31fc1e883d5071e 0x1adc40a86f10e0e 0x38c0cf86b50d72 0x5a401a80630272)))) (q (q (q (w 0xd5417782d702ca 0x2d92071c0f911ce 0x1d443ea85710a52 0x67e01586af0c76) (w 0x6da0dac1b50f55 0x6de2b88c090912 0x1c3c2e689f907a1 0x47c34181b70ea2)) (q (w 0x5a401a8063036a 0x38c3eb819f02ca 0x3e41aa802b09be 0x41c3ce82d10f8e) (w 0xd63e487cf0f22 0x15b4149849f00f9 0x26141e888a90aea 0x205438687511102))) (q (q (w 0x1a9435686af0fe6 0x127c2ba407d872a 0x260c38689bd0e9a 0xe5455983d1117a) (w 0x127c615869e81c7 0x15d42b6878b0a5a 0x3a20dacb190ae2 0x1f8c44089c90256)) (q (w 0x1c3c37f88151152 0xd340da87510e8e 0x3ec07980e306a6 0x1f544c885d701de) (w 0x174c3d5807d0c76 0x71c20a40e98056 0x1f1c07481b78fae 0x13a074c7c90f9e))))) (q (q (q (q (w 0x47c23a404f9322 0xf4c0b281690532 0x164c3a8870f0d5e 0xe6c29d8b2106a6) (w 0x13c20a411f9332 0xac0d6811f0f56 0xfc217411f8f92 0x1d2c357871d1586)) (q (w 0xaa458c84a30ea2 0x137c0dd804f0f16 0x59a01fc7c30f92 0xa6423a86d9173a) (w 0x1d4438786af112a 0x2c841a9834d0b26 0x13e4cc839b0a76 0x1eac20a89cf007d))) (q (q (w 0x3bc07d80f3009e 0x1f3c3e3802b023e 0xfe07487c30f92 0xfc3eb83830829) (w 0x41c01a80e90f86 0x13ba01ac23d0f22 0x1f1c0f2832f02ae 0x1f5459082d70f56)) (q (w 0x67c31d87510fae 0x1f840b485290d5e 0xac3e481ad00d6 0x1e4407c87cf006a) (w 0x1f5a01fc79d047a 0x17b40e387ab166e 0xd401f87c9082a 0x8f401587910f9e)))) (q (q (q (w 0x169c3eb404f8f8e 0x1f542ba81c7093a 0x1abc31d870d0ea2 0x1ac3f081690d5a) (w 0x13c11e802b0f92 0x13e01a87cf0f22 0x279c54f800707ed 0x2cbc1bb885b1536)) (q (w 0x1e3e380ef082a 0x1a074ca111641 0x1d340da4007847a 0xce41a9834d0e1a) (w 0x1f2403e80e311f2 0x15d42b685a680fb 0xf4384874b0ae2 0x1f5c03e87c30e5e))) (q (q (w 0x6ec3e4802b038e 0x49402f403d882a 0x6dc59080e90ea2 0x1f24035803d0f56) (w 0x3cc00389c50056 0xfc02780ef01f6 0xd43e78791098a 0x240c5ea8584800f)) (q (w 0xc52015c1f909f2 0x11cc56b86350096 0xf61c487f6806b 0x81201fc06502c1) (w 0x1c025c4f901d6 0x40a003cc47082a 0x74a027c4d7150a 0x2d644904065806a))))))) (q (q (q (q (q (q (w 0x1c0a284df02ba 0x13541f887d080fb 0x26dc03e40e98c7a 0x17842d8880c80fb) (w 0x1f431e87d10302 0x19743e3870301d2 0x1c0ae8b59098a 0x1f60db841509be)) (q (w 0x5745ac84c5009d 0x4fc03e404f89be 0x237a03ec7c7000e 0xbd4294820109e2) (w 0x302c3838869031e 0x3f409b40e986aa 0x139407440eb81ea 0x1fcc075863d0fa2))) (q (q (w 0x302c44287050456 0x71c3eb82ef072a 0xd54003815d09be 0x29543eb40e98f3a) (w 0x18ec3ea81c701d2 0x3a603e879d06aa 0x1c2808647013d 0x1f3c04fc07d082a)) (q (w 0x1eaa074c7d301d2 0x1f5c26a82ef05da 0x13143ce807d038e 0x137c003815d16b2) (w 0x1f0c003814b082a 0x1a03ec7cf01d2 0x8f404f807d009e 0x13c5658006809f)))) (q (q (q (w 0x25ac2ff840c800f 0x1960ab8064809f 0x1f611089c904a5 0x27e2dd802308b1) (w 0x2cc2074c02313f9 0x1004468845118d6 0x1c40287ca81d7 0x1f5c553847a81eb)) (q (w 0x1c0c07c80f50a66 0x17b43e7850b0f3a 0x1e4400387cb003e 0x64c5e340f58f8e) (w 0x296c0a6800b0882 0x3ee25880b71222 0x1f4c1ff80f50829 0x3d63e480070f96))) (q (q (w 0x3f622984ad17fd 0x40e56187df14c1 0x1f2c083c21d0829 0x3d607a811f800e) (w 0x4bc09bc18d0f85 0x1f2c3e3879101ea 0xf7451b40f5800e 0x1f44434871f111e)) (q (w 0x5a431e86a70d56 0x1f1c2f6879d01f2 0x1e4403580070f96 0x10543e487d301ea) (w 0xa7c3e740f5823e 0x3d611e80f4823f 0x14ac36d842b0459 0xffc60488d1121e))))) (q (q (q (q (w 0x3e4543816300ba 0x1eac29a87910252 0x4fe00387cb01ea 0x1d3c3eb8a770829) (w 0x1f2c1ff80f50f56 0x1e7409b87c7000e 0x1d1c58687c7027e 0x1cd43f686af0eae)) (q (w 0x1e443e986110e72 0x1f2c07a87ab0a6a 0x1f2c08380070f92 0x1f3a07ac23d000e) (w 0x101a07ac0f5056a 0x1c0c310862915be 0x2bbc43887a6826f 0x3e4299887d02d2))) (q (q (w 0x275209fc4e70246 0x1f0c09f87d71482 0x1e443e484e7025e 0x4fe20a80070f96) (w 0x1f3412e8a0b11bd 0xef411980bb0576 0x2e8c236814d0016 0x51656a858b09ca)) (q (w 0x36c5728c5b0f65 0x76424d833b0386 0x1f442df82451712 0x1f2c3e483ff028a) (w 0x25420a2c7c315aa 0x17641b58643076e 0x14cc3e18145059e 0x30f20a2c7cb0b4a)))) (q (q (q (w 0x1ffc3eb414b97c2 0xaa20a2c7d5028a 0x5120a6c057099e 0x3d4003850b0c76) (w 0x1e443e7813f0f3a 0xa8405541458fa6 0x1b5c28781bf0382 0x14d4468882f16aa)) (q (w 0x7245aa80ea8157 0x1b043a386950156 0x1ce43f680670cf2 0x1fac3f38401100a) (w 0x1eac09485350f8a 0x1f2c3e983ff028a 0x1e443e780070f92 0x19e00387cb020e))) (q (q (w 0x117c2288c6b0fc1 0x17c39c40ab893e 0x226c09180ab0ffa 0xffc29984010fca) (w 0x17e03585c309c2 0x1f5c055cc171049 0x1f0c09f879d00be 0x1f4c5868b8b0f56)) (q (w 0x3d43e587d5043a 0x1f3c3c880070f92 0xfd44ae405f80ce 0x17e31d805e80cf) (w 0x1ac434081790029 0x1f5c5d0853d071e 0x21a438685a918fe 0x48c35386ad0f86)))))) (q (q (q (q (q (w 0x172c288812f025a 0x1f241aa80f909ce 0x6ec3e5821d0fa6 0x14a45de878b0552) (w 0x3d43c8805f000e 0x10dc0a88618802b 0x14a402f80150f3a 0x305c05c87c2802b)) (q (w 0x1f5c3ce88251056 0x1eac094854109ce 0x17c3e48791002a 0x1f2c3ea821d0fa6) (w 0x1cc43524015800e 0x184c08d8bda81d7 0x12bc1708bbd125e 0x1e2c02b81e70986))) (q (q (w 0x16a407585cb02d2 0x3e4273812f0f86 0xffc02f87910f3a 0x1f2c3ea821d0fa6) (w 0x3ae00a87c9000e 0x3e65ed843708b1 0x290459c877f0fad 0x189427285f50fa2)) (q (w 0x3e42f38b2b096e 0x3ac61b80fd059e 0x8743e9805f0f92 0x5400387cb0faa) (w 0x2fbc5df8c5c81d7 0xb8457286810522 0x30dc3878a8d03e2 0x15c154806301e6)))) (q (q (q (w 0x1f94402879d0e72 0x4a43e286110802 0x1e4407a80eb0f56 0x8743e983ff00be) (w 0x1f2400387cb0faa 0x3d41e58333002a 0x237406140158c76 0x30e1de8a9080bf)) (q (w 0x3ae1e081510971 0x234a00ac23d0029 0x1eaa079c9230d52 0x1f2c29485350e02) (w 0x2dc05240f5800e 0x3e61948014814b 0x17842e48c690c41 0x1f4c62380fd9576))) (q (q (w 0x1c3e587f1020f 0x14cc00a88ff0f92 0x46e11e80070f96 0x1f4401480f50309) (w 0x97c37e863d116a 0x30743e9831f0f86 0x1f5407c811b0fae 0x18ec3e38015000e)) (q (w 0x14cc4df87d681eb 0x222434f40f98a52 0x1d1c5bb81068237 0x1f2400387cb0faa) (w 0x23bc444896c820f 0x20241d3413f85c6 0xf74640413f827e 0x13642de83ff16ee))))) (q (q (q (q (w 0x3f426481370fa6 0x5ac01d800b0bc2 0x1b403c805702de 0x29843c582e3027e) (w 0x7843eb8533020e 0x15a43e587c9002a 0x4744a980070faa 0xc7c3e181330f56)) (q (w 0x1f5407a80150f8e 0x18ec11e80070f96 0xffc2e1889a81eb 0x41e1d3817a81fb) (w 0x298209bc533031d 0x3fc217413f8e6e 0x2ddc376871b05ea 0x138c21640ff87fe))) (q (q (w 0x8bc364875b0b8e 0x1f4c2dc83f91172 0x1394130820101fe 0x136c1ee83f70b16) (w 0xabc049849b098e 0x69449784cf078e 0x20c08d826b0522 0x1e2c170869f022a)) (q (w 0xc0c299815d027e 0x4d4098811d072a 0x75c3ea810d15c6 0x1eac3e481370f3a) (w 0x1c3e585691032 0x543eb80f50796 0x22041608b9e8107 0x1c3c37f8b7707a6)))) (q (q (q (w 0x1e2c53087510e8e 0x1bdc48f8073099e 0x20c1a58353069a 0x2b8c09a83950a66) (w 0x4dc3ce81d7021a 0x1f2c40c87ab0f92 0x543eb80f5000e 0x3d418183cb049a)) (q (w 0x1f0a041c63b047a 0x3fe00a80830642 0x3f603484a301f9 0x1c3e58c650f91) (w 0x318c22841158fae 0x1d1c2098c090d42 0x2104491411b8e0a 0x318c3b1413194c2))) (q (q (w 0x20542998c090d42 0xfec45241358236 0x104c3b285330546 0x1d4438787ed102a) (w 0x3fc08d8115026a 0x1f2c3eb80f50f92 0x1e44714115800e 0xb7457282cc8237)) (q (w 0x540868c010362 0x4de1de8712826b 0x4d607a83cb0269 0x9b4057817d10a5) (w 0x24c04b800b1796 0x46c09b869f026a 0x1e140a1810d0e5e 0x266409887ab0f16))))))))) (q (q (q (q (q (q (q (q (w 0x1f0c3eb8533002a 0x1c3e587c90106 0x1e7407a80ff0ad2 0xb1c1404135822a) (w 0x23403484a314c2 0x75c1f181b90f16 0x128c1638842811b 0x313424b800a826f)) (q (w 0xfdc26d8b510992 0x85c05688310076 0x6cc0dc813d012e 0x1e2c0f58a3f0216) (w 0x14cc04687ab026e 0x1f2404187c30fae 0x4343e5834b01fe 0x3d409a83570faa))) (q (q (w 0x5408a879d000e 0x2f441de88888077 0x6cc0be869f0236 0x4340a181d70dee) (w 0x1ff44498984811b 0x1d1c5808a6f08be 0x1eac1cd8b0904c6 0x1f4c07e878b011a)) (q (w 0xd2c1ab87d50076 0x3fc08a879d026a 0x3d42b480150f92 0x1c3e587d70a66) (w 0xee11e80830f86 0x1052041c09b01b5 0x20fa046c03b1476 0x22cc136409b8a46)))) (q (q (q (w 0x181c41588110b12 0x2c5c4b088fb189a 0x2b61df8a410c7e 0x3fe31d80fd8faa) (w 0x2343d582ad0f86 0x1c3e580f50076 0x52c55b87aa811b 0x1f2c52088250696)) (q (w 0xec046879d082a 0x3d607a87c3000e 0x74c34d80a70199 0x4c449185290e16) (w 0x33603484a3058e 0x1e7401d80ab0829 0x47c01dc0f5011a 0x2fba055c7c7011b))) (q (q (w 0x3d62bf858508d2 0x78c2828bf910ed 0x1f3c16984148217 0x1eaa08ac0150076) (w 0x1c3e58115055a 0x15f208ac7c30156 0x9c5ed8c0117ea 0x24fc0f68505178a)) (q (w 0x2b540394027821a 0x1414013813b02e2 0x9e00a803b0f9e 0x1e0c49280f50fad) (w 0x9c3d581470dfe 0x4543ce81ed127e 0x5400387cb0a0a 0x2ac3e1803b0f9e))))) (q (q (q (q (w 0x103a013c0150642 0x1c943c5407387fe 0x1f2c0f181f50f56 0xec3e78015000e) (w 0x1f0420a40ab804e 0x2343e380ab01eb 0xec3e780150f3a 0x2e543d78458811b)) (q (w 0x4340f68505157e 0x1f0c013808d049a 0x23600a803b0f9e 0x2f52039c5c300e5) (w 0x2ae2bf85850a8a 0xe6c1638b0b0799 0x1f1c3d5878b06aa 0x1f2c0fb81e303ea))) (q (q (w 0x1f3c0138015000e 0x3d400a40078076 0x1f5c003803b0f9e 0x1e04680ff0f3a) (w 0x1f3c00381ed01e9 0x3aa003c0150076 0xd1c2b840158aa6 0x20403b800a804f)) (q (w 0x147c24f88988077 0x6e00d87088103 0x236531862b11bd 0x1882075c4bb08b1) (w 0xb742f280971472 0x23cc58140f584ce 0x230c43740ff8252 0xf92086ca970c0a)))) (q (q (q (w 0x81208acaab1272 0x26041d1411f89f2 0x4d65cc853b0656 0x116209ec4b717e9) (w 0x310436d413f97ba 0x50e60486a1136a 0x193a0a2c3450a2d 0x127c28f842d08ca)) (q (w 0x52e2ed8b24828f 0x12b4305810d0a39 0x2772086cafd0b92 0x280a0a8c16501de) (w 0x157462a41639796 0x1840aa800a82d7 0x55626285671326 0x17a0b8c51f0ca1))) (q (q (w 0x2a5c22c405f8aa6 0x154c63c83c10966 0x250c224872a82f3 0xee28184930076) (w 0x1154170886d03f5 0x140c01d88c708b2 0x25bc28a86e712c6 0x135a01dc0290926)) (q (w 0x9b20c0c4dd0cf6 0x12c44888bcb0b5a 0x28fc22c4185816e 0x734005418d923e) (w 0x300404b80931796 0xa0a049c72f02fe 0x158c2b388bf16a2 0xb9422c40938126)))))) (q (q (q (q (q (w 0x2aa04bc949157e 0xc9a055c50503ea 0x6ac335417f800e 0x1c554418f8286) (w 0x1c1bc8658833f 0x6941bc84d0834b 0x2dc44f841ad800e 0x1d040eb81050c06)) (q (w 0x2702082c00706f2 0x6c61ca85330696 0x146c1ac834f08ed 0x270422c826d0a42) (w 0x19643208643032e 0xfc4082879d0362 0x161c5368831176e 0x14cc3e987ab0b92))) (q (q (w 0x20dc40c83950bc2 0x1c0bf80750f92 0x6c6003831a820b 0x4140dac31b0f85) (w 0x20ac3eb4105800e 0x1f4a082c7cb020a 0xe4c3eb830f14b2 0x2f43d588190266)) (q (w 0xc6c3e481ad0f86 0x135c405810f0ede 0x1f3c282818109ba 0x1d442c817f020a) (w 0x67c3e380070f96 0x2f600383250faa 0x9b4082c00705d1 0x176c0a0855b0ace)))) (q (q (q (w 0x43e003858714da 0x15dc063876d0321 0x1c19140c7800e 0x60600383188283) (w 0xb3c11a806f0b39 0x18d4180406f800e 0x1c08b837911b6 0x17840d0814a8323)) (q (w 0xf2c198414b800e 0x7fa0d6c3030343 0x243415389a101aa 0x218c00580870492) (w 0x2b5c032803500a2 0x55c26283f500c2 0x1c17381631796 0x2ae2032c9e7006b))) (q (q (w 0x2c26284d300c2 0x18600381090232 0xa920dbc3030661 0x202c0d241bf800e) (w 0x73605e8790838f 0x261460482310e4d 0x3dc40a867d0e9a 0x1c14384870d01e2)) (q (w 0x1e741a583d104fe 0x18ac13181a50cb2 0x139408788df0fa6 0x8343e383950bc2) (w 0x1f5c00380290f92 0x1c0c087c30b1a 0x35e08c80d683c3 0x2fc3ea81e10399))))) (q (q (q (q (w 0x12c3e740bf8faa 0x2fe3ea80bf0097 0x78605f80bd036d 0x159424d8bd10c45) (w 0x18243d5853b115e 0x190c22c80350e82 0x13418083f10b22 0xde44ca81a51846)) (q (w 0x1f1c2b480bd022e 0x16343eb85e1039a 0x1f540a587d30b86 0xb9c05f80290f92) (w 0x79600381e10f86 0x11645e8849b0039 0x190432183f1115e 0x1f5c2f0865913ce))) (q (q (w 0x4dc3c580070b1a 0x2fc05e87ab03fa 0xa43e487c70ad2 0xd0c0f2858d0fae) (w 0x1f540f087c305ce 0xd426d401d800e 0x2f41a1801d026f 0x15a401480bf098a)) (q (w 0x1f0c17387d50296 0x63a00ec00703c2 0xa5c03e86a11812 0x2054367870d0ea2) (w 0x1a9435586ad0d5e 0x98c4ed418f8b86 0x14ec1cd8125117a 0x7ac09b87aa83d7)))) (q (q (q (w 0x3bc1a1801d0696 0x63c4c48169120e 0x1f0c17381e50f3a 0x52c3eb87d303c2) (w 0x1f5426280bd0b1a 0x1f1c2b480bf00d6 0x1c01487c9039a 0x1f5200ec7d50096)) (q (w 0x23200ec01d037e 0x1f54003820d09ca 0x129418487268097 0x45c0e3408d8a66) (w 0x2e844e040bf800e 0x304c0b488fd18ea 0x1d4438786af180a 0x100425289130f4e))) (q (q (w 0x1f4a09bc06b0a66 0x1f0c4518b8b17ce 0x4dc3eb80ad0caa 0x1f242f080bf0f3a) (w 0x15a428580070052 0x1f2c05e87910052 0x12c3e387d5003a 0x1f4c00d83d48297)) (q (w 0x18942de85c9057a 0x159c256860910e6 0xd2c3168641128a 0x178442d8a63179e) (w 0x1e4401487c90b16 0x1f1c00e87cb017a 0x1f540a587cf0096 0x763ea81bf000e))))))) (q (q (q (q (q (q (w 0x2952025c17f0f21 0x67c3e540bd86ba 0x6fe00386928297 0x6be0c6860f035d) (w 0x24bc1ee89ad0b71 0xe042cc86030486 0x1d43e481af05f2 0x6fc08d858703be)) (q (w 0x6be00385c910b2 0x71e00382150f2d 0x183c20d80911101 0x2942048c303031a) (w 0x93c1ee85b90936 0x16643018243125e 0xd2c17c8381079e 0xc0c2e481af0122))) (q (q (w 0x77c03a87c9072a 0x46c0e3800b0b0e 0x1e740038859037e 0x1d3441b89fb0fa6) (w 0x47438786ff0e3a 0x1e043e487ab0f16 0x2e343a287830efa 0x20642998395158e)) (q (w 0x2463e3801d00ea 0x14a45ed8c1909d5 0x46e28281ed0afa 0x1a2c08d80bd0f39) (w 0xe543e983ff044a 0x2a7422c84ad0f92 0x2dc43b7411b800e 0x1c2c385051746)))) (q (q (q (w 0x78c5ed8582835f 0x1e741ae830b0f56 0x46c30085c9035e 0x11642568075003a) (w 0x141442c89fd153a 0x24600380910f9e 0x1f1a08dc50515e5 0x1e44025814b0122)) (q (w 0x62617581888123 0x6be2a885470471 0x71e003836f0319 0x1c04883250f21) (w 0x52411b84188123 0x4ec0df800b00da 0x75c42c8ad3033a 0xf4a036c00711ba))) (q (q (w 0x2d544f98c631806 0x14d40e487050e8e 0xe4c09987cf02ea 0x8942e189c68293) (w 0x1f4c1ae8069058e 0x2cb4086879d0f16 0x3a422c8bef0236 0xe4c0a48505153a)) (q (w 0x1d43e48859003a 0x137c3eb83250f8e 0xb1c039411b800e 0x220a039c4a300d2) (w 0x170c1b0419d844a 0x51c42e41cd87fe 0x1c143b8871b180a 0x6741c8838b039a))))) (q (q (q (q (w 0xd7404d8c3f0a62 0x1cc3c5806d0f3a 0x1f1c3eb85c307fe 0x240204dc007064a) (w 0x135a0a3c007042a 0x51c09d81d302da 0x1234248833d0c5a 0x15dc28e8afd0b92)) (q (w 0x26c3e985871756 0x1f2442c8303003a 0x1f3c08d87ab0fae 0x42c003807509be) (w 0x1f5c0a5811b0f56 0x1d63c8809102fe 0x2c1fa807b039d 0x76407a826d00de))) (q (q (w 0x83408b890d06ce 0x35a037c00709ca 0x1934516407b800e 0x644fa86f50e46) (w 0xaa42518c3b13de 0x49c3d5806f0f16 0x1e741ca801d0cba 0x43c3e987c90e7e)) (q (w 0x24600380750052 0x1d343c181350f55 0x1bf437f835b00de 0x2f0c3f18ab30552) (w 0xa43e4809102ce 0x7432e810f0fa6 0x2463ce839500ea 0x26141e8898116f9)))) (q (q (q (w 0x1c343a8829d01af 0x1abc3f98753102a 0x24435286ab0d5a 0x43c3e9829b072a) (w 0x246014801d0f92 0x4c160869101a5 0x1a7445489ed058a 0x168442b40d38e1e)) (q (w 0x34c3918783085e 0x128c61d89ef0032 0x1eac037878b0552 0xa6c32e81270256) (w 0x743e4810f0fa6 0x2443ce802900ea 0x1bc10540d3800e 0x1d43e482a90856))) (q (q (w 0x1be32e810f0052 0x1bc03a80d302cd 0x35a037c79d0122 0x2054386875104aa) (w 0xa6c35286ad0d5e 0x9fc07b80e28123 0x244037852306ba 0xa403a87c9072a)) (q (w 0x1f3c00e810f0fa6 0x24619187c680df 0x552037c00700de 0x1eac486847f11ba) (w 0x1c08b8075024e 0x2c022859a81a7 0xc107859d01ba 0x3c02b805d0552)))))) (q (q (q (q (q (w 0x1f2403a816702ca 0x176408784c50052 0x8343ce811706ce 0x8a45bd40d7800e) (w 0x1fec3ec832b14ba 0x11422c40dd9302 0x243424288dd0016 0x1c343a880dd0f56)) (q (w 0x1a9435686af0fe6 0x17640698bc301ae 0x1f243ce811706ce 0x43c3e98029098a) (w 0x834272861d18ae 0x1160038075003a 0x2eec0ea827502e5 0x1aec1e888b70712))) (q (q (w 0x34e1ae85230e1e 0xeec180833f03a9 0x177c2cb826f0c66 0x1ddc4c0864f0bba) (w 0x1d7c03080d30ea2 0x1eac47e847308fe 0x484093812b09ee 0x1f24325858b023a)) (q (w 0x315c0878029098a 0xf2c10684e50c3a 0xd74291819500ea 0x186003801d008a) (w 0x2cfa069c8510ff5 0x14c005824b12ca 0x1eac242814f09ee 0xc0c325821f01a6)))) (q (q (q (w 0x315c08784c500ea 0xf2c10684e50c3a 0x1c00e835d032a 0xaa4170859c80a7) (w 0x59a02bc00700ae 0x114029805700c2 0x1d72029c0750052 0xf444c0838b0722)) (q (w 0x1dcc38687510c9e 0x1a9c35686af18c2 0x114291835d00a6 0xa43e4801d0b16) (w 0x1f3c03787d70122 0x25542544045800e 0x834272861d04f2 0x740a087c706ba))) (q (q (w 0x1f2c022879f0f3a 0x22ec59f4053800e 0xec4245800b10c6 0x9e402987d70b02) (w 0x834272861d021e 0x13e403d84c50052 0x11600387cb008a 0x38420080630005)) (q (w 0x1c29a87e715ba 0x1eac0a68b6c80a7 0x1e7408b87af00a6 0x4bc0ae84df0a16) (w 0x14e00387cf0f92 0x59c0408c6110b9 0x1a2410f822900ae 0x4bc46881c91786))))) (q (q (q (q (w 0x193a02bc7c907fe 0x1c3c3b9829504ee 0x306c5f887510e92 0x3c0b2842b01e2) (w 0x148c0978bc302ce 0x2604506406186ba 0x31843b987510c9e 0x15c03086a70d5e)) (q (w 0xffc029852306ba 0x1f5c2c580c70fa6 0x7446881c917c6 0x1f2403a8045025e) (w 0x1f1a029c7cf0052 0x14e02980578282 0x59c1a5891f0299 0x77438286a507a2))) (q (q (w 0x20641ca87ab132e 0x1860038117025e 0x1e2c1c987f71585 0x2fbc02f8a8d0f56) (w 0x4bc3e480610fae 0x1f5c25c87aa80bf 0x1861c483950726 0x4bc02f8a1f1565)) (q (w 0x1d40148045003a 0x1394106861d00c2 0x11602b800700a6 0x60c136868f0015) (w 0xdbc19b81b3020a 0x17240a38a6d022e 0x14e00385db0b0e 0x1d40ae81ad0089)))) (q (q (q (w 0x71c0e5816a80bf 0x22c421a878b0936 0x27bc36880190e42 0x1e7c3e7806b002e) (w 0x76c08b85c3044a 0x1c095811d0f3a 0x2be4296876a8033 0x26041838271073a)) (q (w 0x1b3c3a8807d04a6 0x1aac35787f3102a 0xa6c1eb81690d4a 0x642e1822500d6) (w 0x1f3c11281010f56 0x66003879d0f3e 0x41a030c2251869 0x12c44888a5b029e))) (q (q (w 0x28fc0e389b7016e 0x184561878b05c6 0x4043d581db0032 0xdbc3cf87cf022e) (w 0x6600382250f3a 0x1eac093806102cd 0x1ac00c87d706e6 0x14ec08140198f3a)) (q (w 0x1eac3c587d7024e 0x17240ed81ef009e 0x1f1c00c87d300a6 0x11400e858b00be) (w 0x1e743cf87cf0f92 0x66003802900ea 0x1c1435288fd16c1 0xfe41b0812b0242)))))))) (q (q (q (q (q (w 0x13e2e1811d0a5e 0x19fc327898114bd 0x1abc63087730ea2 0x13c0b3856f0d4e) (w 0x2f449487d70f56 0x148c3e4806b06ba 0x26f44fd404f844a 0x260c368874d1302)) (q (w 0x1ac0b48989002e 0x5e00385c3044a 0x9c425186e90595 0xc1412985750286) (w 0x2054367875100fa 0x1ac35286ab0d5e 0x59a029c5c3044a 0x148c0358053002e))) (q (q (w 0x159c3158340802f 0x20e44bc8a2308b2 0x14e00383b5154e 0x1eac0938c351351) (w 0x1f1c00b87d700a6 0x1ac00e858b009e 0x1f2411280750032 0x19ca00bc0450052)) (q (w 0x17fc28e86450aaa 0x624005404f8476 0x51c2ab8abd1452 0x161c26285c90476) (w 0x6541818409000e 0x5c3e98019003a 0x13c3eb40538f96 0xc0c00b87d300a6)))) (q (q (q (w 0x10200bc7cb008a 0x1b0c33a80a90806 0x58407880f70412 0x1bec37e86cf0d5a) (w 0x1eac3c581270cee 0x89403581e90056 0x2f43e380070b86 0xf64198402b8f92)) (q (w 0x1b3c1828201167e 0x2a5c1c4830d0df6 0x8940ae8303012e 0x53c0ad8863000e) (w 0xec41d2848b023a 0xac3eb854b114e 0xc0c00e858b0b3e 0x1f24022807502ba))) (q (q (w 0x1ec00c84c50052 0x1f2c00b87cf09f2 0x135c4248a288033 0x643e98935013e) (w 0x131400b87cf09f2 0x16e200bc0070f96 0x6604380470836 0x1e2c17184b10385)) (q (w 0x14cc3e387ab0206 0xae0978be31032 0x1063eb844b0661 0x18040a380190056) (w 0x1f4c2c383030b92 0x11643e480451716 0x15a428589fd0f5e 0x1d40ae801709be))))) (q (q (q (w 0xae00381170052 0x2a0435285f518e5 0x11e1ca812f02ce 0x642da892f048d) (w 0x63200ccc7b16e2 0x6430186010702 0x23940ee878b0986 0xc0c5e483950f56)) (q (w 0x45c097806b02ba 0x1f5c2c385c9028e 0xac3e784df021a 0x1d400b8b8b0fa6) (w 0x1c01487c9008a 0x144c30084588033 0xb8c2618a8d0c4e 0x7cc50081b90146))) (q (q (w 0x51c00c87c706de 0x1f4c2c38a6d0b92 0x11403a80171716 0x1f3c07480290f92) (w 0x6600381170056 0x1162015c5230659 0x18041368c4d028a 0x1a943f9846b0c06)) (q (w 0x1eac0d78a6d0b0e 0x172401587cf1032 0x2e2c3e980190f3a 0x5c01487c9008a) (w 0x13e003801d00ea 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1918587496001439842308),(3,53),(4,4503234731298638596564564281770119),(7,153933305790469),(8,54500457445397355960292241890641231888),(9,84634842762101855451463685),(10,1148541612319826077),(11,15368634423),(12,15369216055),(13,6510911005433887160928992816865305),(14,1876092),(15,16980385985),(17,125909182652621),(19,106390047355518494284824604),(20,1876169),(21,38388006895679899986796569),(25,232759023920552554471440326663),(26,2564897433701866336187131998084823471197716521),(27,123627313031446085668937753),(28,139103322169501),(29,77078319199900981972369448),(30,154494201946134),(31,10330361342607443001361),(32,571997517049125908062569218089),(33,7674638256168252833927),(34,15368380456),(35,574473998380364036015659360264),(37,327704),(38,8449410521610939695156),(39,1265637403063738423),(40,896320791733747847),(43,524328),(45,2576106208142118839890548996939801),(50,2564897433701866336185620508719365114760953897),(51,1130529415048102021),(54,1148505326691229841),(57,255044967753976258722785468433),(58,15368380440),(59,110510113611816),(61,125908578656389),(63,140204712845519),(64,37782769222615993248432136),(65,62871706577759590912499848),(66,69823804979414295523401801),(67,7379382251952721133609),(68,900803498022608937),(69,1823973793681547270),(70,21103462042242237387738099981326983193),(73,2832506376084213546327005016042376603286798481),(75,1148541614534820000),(76,2398346968101550194705),(77,26421509936893234311782991870485258281),(80,7084346956006177234985),(82,4219253766396932070222623862227076),(85,140202833289361),(86,17114833079),(89,8412152194057900466201),(92,9335079445721493610551),(95,139104060375197),(96,113260906021007),(97,68009715129624356646543510),(100,62871669760841433184608308),(102,31572410479138607038716874064442761233),(104,467994533489602041545992814728),(112,28412155085388391460806675),(114,15101255881),(115,4685864843627626627097),(116,125909182554260),(117,119860794867857),(118,968374535534575763),(121,2398346968101550211089),(124,8523265044199580098647),(125,39548731803861732893332468178619613329),(126,17114259580),(127,3210062270083918716953),(129,3579091728798478155793),(132,10000425012),(133,140202833338521),(136,1013422629590343732),(137,6936777500419930759220),(138,125909182636215),(139,10537312308),(140,10000310324),(143,139103322226903),(152,29319919442339125835145233),(155,314466089639674511917003808793),(156,25993897505195122300600324),(157,87421443301508),(158,15101280465),(159,1013429776617308319),(160,1581096),(161,14943448036599069745181),(164,554634919741775587652596473887),(166,65893836582785428941381641),(168,1261126106652811286),(175,5172633488772741807573294371733644),(177,7932924208294994952351),(184,1837537373954220110),(186,1860034479222349855),(187,25760382595489226053896558349919545527977566789660),(188,1148541613527982239),(189,549702807765541161659186462852),(192,1499176),(194,512562491040582404105995206801),(198,62266616406588479379767441),(199,5699671566529516727944512568270856),(200,139102717771933),(201,71938096854073946101915783),(203,572010485298987070),(207,1761433),(208,100065759207465),(209,77077323039616329543000072),(210,139105000063133),(212,118761685328007),(213,1819489987679600669),(216,1499289),(218,10268098612),(219,105563317264425),(223,716158662482231443),(257,89464348029149190027550728),(264,95118829854772),(265,125905692565556),(266,125905155432500),(268,1026915284114505769),(269,16980303998),(273,2064485),(275,1148555359570870449),(280,119996218102226233984172036),(290,60451604111452380955459609),(291,819750800901324841),(292,1035923583015108649),(299,70620065061555931141512658512138018824),(300,8781695141208057626801),(301,16979828788),(306,37478951172067865758367772),(317,76775349870719781553152165),(318,12819341489),(326,130302598029444),(327,8781573520375263109284),(333,572013784035090505),(340,109960826658825),(341,15100747921),(347,127008962437172),(348,72240992360238507778736264),(359,11879702568),(361,139103321710745),(364,103915459944500),(365,71334556403085101264928918),(368,11879456808),(371,12282388532),(376,1860034478551121951),(379,963870386418819095),(381,12684795956),(382,11074183220),(383,69521425950597087591841926),(384,846774597487591476),(393,1139534965237276850),(395,12953509940),(396,12281348136),(398,8781690626611434561671),(402,12953264180),(405,1585335794821455903),(408,105565331324969),(435,842263300809064500),(436,17114833089),(440,139101174472756),(444,139100905775156),(446,118761349914676),(447,89466598545441380863647761),(448,103915527053364),(463,572010482681241625),(464,1071980420131061933),(467,106115691282591),(468,871547570167767815652068655135),(469,31434764827383183528214545),(471,1139534415481471191),(473,140204712845502),(477,140200551743647),(481,1148555357825917087),(482,864796144030818462),(500,1062190940680626183650712690708),(502,15101255840),(503,12281446452),(512,423386198627786759),(514,7139663225453400296478476538626052),(520,14631444681),(526,9408879933364500881543),(532,11843381700307326525471),(536,26296830094017161244958745),(541,139102919041076),(545,125908175331380),(547,1071982619355644077),(548,8523409190730717003911),(552,224306412503116),(554,140202833682592),(555,37782769078483210838769672),(563,26296534901072136656592904),(567,1139535514053419196),(569,126457260597391),(570,180754056774254434499455762441),(572,1612345848116158543),(585,15638011944),(586,123708817088660),(594,982953711112097327789247799321),(595,3542180230654153293840),(596,571992890830938134),(597,869264005636980760),(604,1148541613729366175),(607,8301940165559205372040),(608,1148541613527785625),(614,37782510923156367232720925),(624,3837359664329499680776),(628,140204713033943),(633,140204712927450),(639,139103322169532),(644,15638257704),(648,2398355985746165399560),(650,1148544913673281576),(661,436899197472710678),(663,1148536115768320150),(690,64987142150491329417429017),(701,8301967182756440096913),(713,4685968444013859799102),(731,11806479192864413949969),(745,4685909894467978453023),(760,1860056471602651158),(774,1540300897656692758),(803,140202833805527),(830,3449113),(832,222652312633348),(833,224851335888900),(834,119996218165268932454457362),(835,188574767759422),(843,3318031),(845,3481873),(849,140202833338513),(854,3514649),(855,3547417),(857,3350811),(862,3383583),(863,3514655),(871,3481897),(875,4575211414528572620828),(876,217707194990636),(882,160949736339449430612774133766),(883,1148544913673625793),(885,167681563672652),(890,31435650392705809278074888),(892,2576106208142118839880102831136785),(895,3547447),(903,3547457),(908,1148557008301654164),(910,3449161),(911,3481929),(912,3514697),(915,217709342736460),(918,123708548219014),(919,100615985537171),(934,3514721),(937,3383655),(944,77078356052838589326934068),(948,140202833805519),(953,3416445),(956,4685968442362645954608),(967,125354527137816),(973,8265105230804615889044),(980,7674561691126296838279),(983,14698610836),(987,31435023117833409453522952),(988,17114603735),(989,391843406701338644),(1004,1441187618913443871),(1008,29319919527911915526496276),(1010,3468379737509561810952),(1011,3579060201952221798408),(1014,3383639),(1017,3383607),(1018,314466089934835922396606816260),(1022,12618144960200965808201),(1024,140203706269907),(1025,122060220711062),(1029,16846094484),(1031,31435023117833409453539336),(1033,140202162249881),(1034,3383679),(1036,69824827285535),(1037,864777998397267993),(1039,14563213336),(1040,119307280056392),(1043,972892981387534388),(1044,88517129011230),(1053,572014334193623119),(1059,76473118285205137123434641),(1061,67103352950436193197244548),(1062,1720444882952658999),(1067,1720444884026400823),(1068,10268876852),(1072,14497276052),(1073,1035942826683719814),(1075,105015844151461),(1077,16980222140),(1079,140200551833772),(1084,227055460081686),(1085,115461875351604),(1091,2629929),(1093,139103322087625),(1095,99135717629532080812924953),(1100,31435650392705809278091272),(1105,139100905914420),(1108,1441221704109449264),(1109,194072325898302),(1118,3579091739246523301948),(1123,9408974512256620175567),(1124,140204578291884),(1127,218254266122244),(1132,31434469571377318393446417),(1133,118761349947444),(1134,140202430685341),(1136,1860091655303389209),(1138,2398355975300804952081),(1142,124830076656737784900608025),(1143,869299194304913553),(1146,56829324605287432133439569433671221335),(1147,1148548761561579679),(1150,122414069741441198682423302),(1154,22065294554938933353062422),(1155,1261048030589820950),(1156,176480139878479),(1158,968361341596360756),(1161,423386195674996755),(1164,106397573658627413568462856),(1165,1148548761762881695),(1166,29319845655362830996938769),(1169,1441187618913329169),(1175,7674633752569565028488),(1179,1842040971433844782),(1180,118209782145156),(1181,1148555359033942175),(1184,38387490413869084560539692),(1190,1071983720074371111),(1191,9408807852129016660127),(1195,1148557007630098484),(1196,9408911461310067622054),(1197,140204511650014),(1202,1135012671898640540),(1207,140203236532443),(1208,140202632208556),(1210,1130533264211607716),(1213,84672462872628),(1214,11437373174605322436639),(1215,968389378672681031),(1217,1787959290313760772),(1218,1720444883154198590),(1219,7637672709877039988872),(1220,1261030437598470149),(1221,14430085321),(1223,9408623198495705374772),(1224,1139531116677685405),(1225,125908510998661),(1226,118210654609460),(1228,572010483352567839),(1229,1950128462002315286),(1231,1396149973036507155),(1236,1261038134314082312),(1237,31435023117832309941911560),(1241,68916520251368111275745332),(1243,122609976574111),(1252,210015244132399),(1259,1396146124343336982),(1262,14430052500),(1263,3579091739246523285552),(1265,31433842382079911780335624),(1269,62871669679760696973426833),(1271,1918587497101152796676),(1272,108312969494662),(1273,1441220604597854239),(1274,99135754568056224505602065),(1278,125908578574484),(1286,4021840617514677665836),(1289,29319845718411576177057817),(1291,1819489987478298665),(1294,1148548762098712766),(1296,1867901),(1298,8523364151436311257238),(1300,10000318516),(1301,4685896368825488072733),(1303,176475777458198),(1304,118210989957172),(1306,1860056469454905366),(1309,17114833055),(1312,17114833101),(1314,10330568524684251570193),(1317,7674683292164526555269),(1325,7674638256168252850309),(1326,1585320400450560031),(1328,1585320401457192977),(1333,14698446996),(1334,127008962355252),(1341,15101255828),(1343,1062977070509400240),(1344,589329584920166268654061821960),(1350,123709957578897),(1351,127008761307337),(1352,68009715161149554038136982),(1353,17114832957),(1355,140202833731774),(1358,123709756219444),(1360,125908175454341),(1362,1148548761964232863),(1367,1148538315932352583),(1370,1441187619047546897),(1374,8523395679382683246727),(1375,123709555318944),(1377,1261048029516054545),(1378,4685936917165254303785),(1390,3210026233039891406868),(1395,1049465172316979241),(1396,1585320401323089951),(1402,9408663734191356371094),(1410,1860034479021023257),(1416,4685968447312595968073),(1423,16845930644),(1427,76473118312215738227761288),(1428,15101141152),(1429,1139538264174731440),(1434,1396149423549374502),(1437,119696643221686663911120925),(1438,15101313225),(1440,123708548587677),(1441,792319407395271588921607585823),(1444,118757189009540),(1446,15101255876),(1447,38386900045993434027507756),(1448,15235317908),(1449,1261055726500126728),(1450,193520556818509),(1452,14563328024),(1453,30829305680793252013326340),(1456,14906410399175895490589),(1457,1026939476390805704),(1465,31435871731111196889522201),(1471,14610393324560448962604),(1472,855784546461073431),(1473,4685864846374794895368),(1475,38387453493357689371549721),(1477,3800421132487614603289),(1479,22065294554938933353062420),(1485,99135754491495030840434713),(1488,1819524072808636460),(1491,1148544913673478303),(1492,14610114072242869878825),(1496,9961593115210722435078),(1497,140204511649982),(1500,11806335077677747380245),(1509,105015642783903),(1511,16979968052),(1512,12483698833),(1517,123710025072799),(1519,3800421132485601181704),(1525,5571380628855558709256),(1527,140202833862860),(1534,572010485164548127),(1537,27203708975713964821717033),(1538,1441187617906696221),(1540,1585320400316342301),(1544,1261055726500126740),(1545,1441221704109383721),(1552,515044718533180521813973803150),(1553,139104060399804),(1554,9335183032362355581100),(1556,9408857406568660320428),(1562,154485075001366),(1567,563003285842878534),(1574,14161658060),(1577,2695441),(1584,1265580220942393389),(1590,3579091736498549604381),(1595,7010587004609114660999),(1596,140202430881951),(1598,8523251546600273862791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733471 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1e2c26180c911dd 0x1f3c097804f1586 0x20643d583a70056 0x172402387c714da) (w 0x2e2c3e980190f3a 0xa43e4806b002e 0x1c00e8075008a 0x13c0118abe809f)) (q (w 0x1ac02388191052 0x1e742e4802b0f9e 0x1145c587d30032 0x1d400b80290f92) (w 0x5741818041003a 0x5c5c587d309be 0xa43e4804500ea 0xb9c11f8c76802f))) (q (q (w 0x22402a4019800e 0x8fc05d841f031a 0x6cc0be826d0186 0x1c0a981dd022e) (w 0x1e4400b81b48047 0xc643e1402b800e 0x24da020c007002e 0x5c41a886b302ee)) (q (w 0x2ff44cc851f0a32 0x1eaa022c53b0736 0x45c026804500ca 0x1040ae82e70f3a) (w 0xadc3e9829b0796 0x4543e7801d0f92 0xa401580170f86 0xb6c3094045800e)))) (q (q (q (w 0x58c2f282dd088e 0x1c17382b70492 0x189c2c78624808f 0xb540b183010566) (w 0x126c023826712ca 0x47401884031132 0x1e2c07780f10272 0x5a44c489070f56)) (q (w 0x148c0c78999123a 0x1974022819506ba 0x170c03582e70c96 0xadc3e987c90082) (w 0xf2c014802b098a 0x1f0c3e581150f9e 0x116003801d002e 0x19f434d80130d05))) (q (q (w 0x5c406f8125037a 0x264384870b0a72 0x248c098891d01e6 0x45c4c940138946) (w 0x69c0684047800e 0x21c18a80ed0562 0x64c02389390016 0x181c009878b17a2)) (q (w 0xd9c180826d0696 0x1040ae87c9003a 0xa401581150f9e 0x45c173804d10de) (w 0x4e00380170f86 0x29744f98c031685 0x1d3438589190656 0x94436886cf0e42))))) (q (q (q (q (w 0x85449c8315043e 0x170c03580130402 0xadc3e987c90082 0x4543e780290056) (w 0xb9c026886f003a 0x1c00b87c3022e 0xd4028887a8027 0x4c3d581570a5e)) (q (w 0xb9c08b804d10de 0x131415b804102ba 0x4541e580290056 0x4e00380170f86) (w 0x14a43f086e513bd 0xe1402883351006 0xc41e582e710de 0x1162018c00702b2))) (q (q (w 0x12c425d8899155e 0xb7414480430936 0x1e7403581590062 0xea2018c91d0f16) (w 0x318415f80358ea2 0x47448389050d5e 0x21bc1c28315066a 0x1c1e582e70c96)) (q (w 0x218c2298c208087 0x14a427b82ff08e6 0xb9c18a8389117a 0x25d43374047800e) (w 0xc4403d83f509da 0x179416e80471272 0x259401882490086 0xadc3e985c30c96)))) (q (q (q (w 0x148c48e878b098a 0x1f2400e879d06ba 0x7f401487cf0082 0x1f0c08a80130376) (w 0xf2c015815d002e 0xe3401a4031800e 0x14443578c61072e 0xd6291835d02d2)) (q (w 0x3bc17380310601 0x1f3c009879d006a 0x1ac00b87c3022a 0xa43e4802b0082) (w 0x2832018c007003a 0x193c48c832b14ba 0x1b443b987210e9a 0xc5410f82510d96))) (q (q (w 0x85422b886f1272 0x162c01882010426 0x1042e1806b05ce 0xac15b87d30f92) (w 0x1e74291835d0052 0x4543e7801d0026 0x4e00380170f86 0x28a4124826700c9)) (q (w 0xf044a7852f00a2 0xb9c15b802902ae 0x1f0c08a802b02ba 0x1eaa018c007002e) (w 0x1143eb80310026 0xfbc1e587cb0082 0x4e00380170f86 0x2f2c0c282d501f5)))))) (q (q (q (q (q (w 0x45c02681bf0126 0x17d43ce811d03b2 0x2c4409b87e5048a 0x170c173865d0a66) (w 0x1f9c3d5856909be 0x1f0c15b87d307fe 0x1040358013002e 0x1c01580290f92)) (q (w 0xf0c033800a8063 0x1cbc4c784590032 0x45c02689fd0f5e 0x5c3e183c105ce) (w 0x28343274019800e 0xdc3538c610ee6 0x643ce835d0a46 0x142c2c580310fae))) (q (q (w 0x1eac0ae84df0ad2 0x30fc22887270fce 0x7427083ff0102 0x1ac15b87d30b86) (w 0x1f24009802b0082 0x1c00b87c30052 0x8c089800a8033 0x1c0ee872f05ce)) (q (w 0x5ec62684428047 0x45c07481dd1522 0x8c1c08beb000e 0x1340748bcb17b6) (w 0xadc3e982e7022e 0x1f24020806b02ba 0xac014801309be 0x643e780170f86)))) (q (q (q (w 0x62c22c4023800e 0xb1c00d85b68063 0x15ec018401b8b86 0xc65ed81e703a2) (w 0x1dcc29284610c9d 0x1a9c29f853d094e 0xd60b387e5101e 0xc65e5803104d9)) (q (w 0x36c6268aa1010d 0x308414480af016e 0xc410982dd0602 0xb9c01480e913d6) (w 0xac0ae80170f86 0xc600381e70986 0x11e400883e1111d 0x1d4c38f86810ffa))) (q (q (w 0x1aac1c78a170fda 0x14445c787b70d4a 0x4b401880ef02d2 0x1e2c01a811d0246) (w 0x8c3ce835d0036 0x742c58b830f56 0xac02085c300d6 0xa43e4801307fe)) (q (w 0x5c3e182b70fa6 0x4600380190f9e 0x12e200dc3ff01fd 0x24ec1e0897507e2) (w 0x84c2f2801b0f56 0x443eb81a312e2 0xffc015804100d6 0x1f4c01487c90026))))) (q (q (q (q (w 0x1f3c00b87c3056e 0x1f0c1f780070032 0x236a008c007002e 0x50c5b04013800e) (w 0xb6200bc70f0e9a 0x1c1084019800e 0x7600383168037 0x45a011c0070601)) (q (w 0x1c0844029800e 0xc600382fa8057 0xbf201ac0070231 0x1c1734037800e) (w 0x10e00383708083 0xdf2022c00706f1 0x1c42c4047800e 0x13e0038380809b))) (q (q (w 0x228a029c007104d 0x1c486405f800e 0x18e003895680c3 0x992032c0071365) (w 0x1c0014067800e 0x1be00389ee8007 0x25ea03ac0070165 0x1c518407b800e)) (q (w 0x206003843a80fb 0x12aa048c00704b5 0x1c3b04093800e 0x27e0038bce8133) (w 0x442051c0071329 0x1c54e40a9800e 0x2ee00383248167 0x1f22003c0070225)))) (q (q (q (w 0x3aa05ec7cb1716 0x1e42061c0d50962 0x2a3c22c40c7833e 0x31e06387ca8193) (w 0xa068c0111441 0x66c07087c900ba 0x26a4007816502a2 0x1c1435287d90ba6)) (q (w 0x1eac093853b146a 0xe7c3d1405d8f86 0xe7c3d240d38f7a 0x31c069805d0f7e) (w 0x13ec425405d8f9e 0x262c01589b700fa 0x27c4011407d93ba 0x17d42d98abd0c66))) (q (q (w 0x298442b83f90a52 0x1c8c3a88783085e 0x34e25183dd098a 0x5a41fb800d00dd) (w 0x1b5c09586af08b6 0x14dc37a89ab0e46 0x159425189f50a5a 0x5341ee81d90f16)) (q (w 0x6544c880a300ca 0x443ea87c9098a 0x59c000898280df 0x6ac23a86d911fa) (w 0x1bfc357899f1392 0xf441a788a904e6 0x27240d54001872a 0x43a880d58286))))))) (q (q (q (q (q (q (w 0x35e1ca83d11152 0x6ac2b887f513ad 0x50c60480f71772 0x1bfc06ec74d07d2) (w 0x1e7406b87830f02 0x34403e87c900de 0xe541e8834b1152 0x2c237808480df)) (q (w 0x2d6c512800d08b2 0x267c59a811d0256 0x19c06986ff1336 0x5340ec878b0582) (w 0x1844c880a300ca 0x1f5426281950052 0x1f4c2de834b04e6 0x1f43e487d10b7e))) (q (q (w 0x1e02006c011072a 0x22a437f800101ba 0x352000c39507a2 0x1e7400087510f06) (w 0x22a41e8806f001a 0x3441ca807d0f92 0x3dc1188b3a8003 0x363a683e91812)) (q (w 0x128c530897f085d 0x7640b3878b023a 0x28c032814d07ba 0x343ce80451322) (w 0x1c7433e874d133e 0x1c14384870d0fe6 0x1f2406887d50002 0x13143e1839500fa)))) (q (q (q (w 0x4402e80c700ea 0x192000c7c70f96 0x1f3a006c011008a 0x1d40c040018002) (w 0xac01a800a80bb 0x6c402e87908057 0x63e780110002 0x33c06580591761)) (q (w 0xf4c0628166806b 0x22ac38286a50ae6 0x202cc395146a 0xb410c405d8282) (w 0x1e4403a805c80c3 0x4400080bb0f9e 0x183423e86ea8003 0x1a1c2b982c916aa))) (q (q (w 0x16413982991156 0x39c5c383950952 0x12c09785330f8e 0x6c43e140598002) (w 0x1640c087c280bb 0x19e2f4821880b3 0x18c426383e70191 0x1f4c023c04709ba)) (q (w 0x182037c507158a 0x2fc0c884dd0bd2 0x1c03340618022 0x18b431a81a50046) (w 0x75c0088045001a 0x1e0c00b8780801b 0x1f24006879d109a 0x14cc40c87ab00de))))) (q (q (q (q (w 0x1e4402e8001009a 0x3602c87d50f8e 0x1c9a00bc15d036d 0x9e5aa80270d0a) (w 0x22f44ef838f1751 0xd2c02f805b0522 0x2c9c3c5405d8a66 0x65c22c843f0df2)) (q (w 0x19643208b1f1016 0x17432e85e904f6 0x232033c533094a 0x20ec22283f918da) (w 0xb40108a6b0822 0x167c29980670432 0x19e00887d10b82 0x195c58f843d1015))) (q (q (w 0xd6402d89de80df 0x19a03ec5330586 0x14cc252805d00de 0x164c1a78b7e80cf) (w 0xe3c36c406f917a 0x1f403380858732 0x1e74252805d0046 0x17602085330122)) (q (w 0x250436c82bf0ef1 0x148402d851b069e 0x1f4299806f0a66 0x1e74252807d010a) (w 0x16e299805d0052 0x2d4453585e70191 0x864612802d034a 0x10402280230b9e)))) (q (q (q (w 0x1e6c22c402d8022 0x694315862d151e 0x11401685e91846 0x1d344c28026805b) (w 0x1c3448488150cfa 0x1b6460987050e12 0x1f429989131456 0x14cc252807d010a)) (q (w 0x16c01687d2804f 0x1e74014815d09be 0x182016c001004e 0x1e74014802d0a16) (w 0x137c3ea87c3004e 0x5c3e3800102ba 0x360688059001a 0x14ac3dd80f70809))) (q (q (w 0x2dcc3a3812f1226 0x1f4c2e082250be2 0x1f5404887d10f3a 0x2ec3c8812f0a66) (w 0x211c3c540178022 0x29143ea80430f56 0x5c2e788790d4a 0x1e44299812f1032)) (q (w 0x743e140178176 0x340a08017004f 0x238447740178002 0x40c483878b0d4a) (w 0x1f5402187c90f56 0x1e4440c812f0a66 0x5c0a080270176 0x445108001001a)))))) (q (q (q (q (q (w 0x443e840018f9e 0x1e4405d87c6801b 0x9e040813e802f 0x47a016c02b0e59) (w 0xb5406140438a9a 0xac0fd81a90162 0xfb45b1805f08e2 0x131427f8b4d14f6)) (q (w 0xe427c8011075e 0x5741e580e50faa 0x43ea80430002 0xe400f87c68073) (w 0x1f2c00087d5018e 0x9a01cc00d0c72 0xae2013c04510d6 0x1dc5ed81fb051a))) (q (q (w 0x2ca453f8627000a 0x124c445802d167a 0x2443e482cf097a 0x1f0c0a080b9013e) (w 0x1f52016c0110302 0x574016804381a2 0x12c000803909be 0x9e0ee8026808b)) (q (w 0x1c01182850431 0x1e00880290372 0xe6c55a84290f85 0xaac3d5878b0362) (w 0x2ec3e3800105a6 0x1e4401c80450086 0x5740d080448087 0x18d400340598086)))) (q (q (q (w 0x7c111400780ca 0x402c87c7003f 0x7c40d4059801a 0x10c01c800d0002) (w 0x222c5ed8b3c803f 0x400f800d0446 0x239410f8b8080b7 0x1761de80410756)) (q (w 0x2cac0438c7d15cd 0x2d44f5892f14b6 0x10426181e705aa 0x17e00883bd004e) (w 0x233c045820711b1 0x1861c786d91742 0x19610188871809 0xe4489840100c1))) (q (q (w 0xd2030c00d0b8a 0xf7c0478b9b18a6 0x18429f8b4f0942 0xe3c0328ba10d2e) (w 0x17c3c582c700ba 0x27c01382910f3a 0x1f1c0dd815d0072 0x164000801f003a)) (q (w 0x1f24035800d0b8a 0x88c022804300b6 0x86c3e54001801a 0x264189401f8002) (w 0x1fc520866908b2 0x16241e584e90766 0x1f2c3ea87d70b3e 0x1f5c03180110002))))) (q (q (q (q (w 0x9e00087cb0faa 0x5d456e87051771 0x1f3a01ac3931426 0x1eac3ce8035005a) (w 0x1f5c0ae8a3b0122 0xa016c00109be 0x2b7435280e1001e 0x4bc29a803502ea)) (q (w 0x1f0c016804a8007 0x3132007c7d5004e 0xa400984950ed2 0x18e400740138a06) (w 0x88a006c181001a 0x1f4c3e885ff09d2 0x43e587d7001a 0x2a4c3ec400f8022))) (q (q (w 0x5d426687050faa 0x9e00087d70726 0x14d400180331501 0x28ec111402d8726) (w 0x17fc01680358f56 0x343e987d10a12 0x3c02587c30fae 0x26a2016c0110002)) (q (w 0xc0ba86a50066 0xaa423340038a6a 0x189c01d82bd05c2 0x25bc09e84f30f56) (w 0x1f0c28485ff0a2a 0x3c3eb800d0fa6 0x12c0ae802d0f9e 0x1f5a006c1810002)))) (q (q (q (w 0x3402b400f8002 0xb626f801e801b 0x7043ec819915d1 0x1fcc35f874d0e0a) (w 0x25f409985350dfa 0x1e7451d87ab0726 0x24c11287cb0f8e 0x343ea802d0f9e)) (q (w 0x134023402d8002 0x1e4440f87c90fa6 0x3c3ea8091005a 0x1e42016c0d10f86) (w 0x6c401640338362 0x28424c402d8f22 0x14c2f984390c4a 0x18144638801078a))) (q (q (w 0x2ec05584c1152e 0x2a422c854f097a 0x1c64008800d0166 0x20843e481b1009a) (w 0xb6007802d0ad2 0xe60068b410661 0x1d2016c02d0f21 0xd201dc00d0022)) (q (w 0x3c01d87d10006 0x1f52001c011005a 0x3c06887c706d2 0x1f3c3e18003006b) (w 0x10e51080fc8007 0xe0018011001e 0x1f2a00ec01d0f8d 0x154c59e404581ca)))))))) (q (q (q (q (q (q (w 0x12e5f78b3c808f 0x11244764053892a 0xac60880710d4a 0x7ec1c9805301de) (w 0x1143e180470f56 0xb40ae84550072 0xf2c0018503001e 0x30d401f4039801a)) (q (w 0x1e2c112805301de 0x4bc37381f90fa6 0x1f2c22a87c30f8e 0x394007802d0072) (w 0x12a01cc00d0006 0x2f44147403f87ce 0xc401b8bef0cd2 0x14459e83b910de))) (q (q (w 0xac038803f097e 0x4c0bc81fb00a6 0x104016815d08aa 0xf2c001800f0072) (w 0xe3e48039003a 0x2d2426b80490639 0x2d4411382588027 0x2bc23880d9163e)) (q (w 0x12ec2ff804d0f52 0x2f4423880da805b 0x132403d818709b6 0x13409d802d0016) (w 0x17fc47b84590976 0xb7425d80828017 0xfdc5358458805b 0x13400583bb005a)))) (q (q (q (w 0x12c4052400b8022 0x4a005c00b08a6 0x17fc026800b02de 0xfcc04a802e8017) (w 0x1564322895a8027 0x246c525402d88b2 0xb42588561016e 0x13400580790026)) (q (w 0x89c2dc40138bfe 0x24bc06d82471192 0x17fc210802d0976 0x261c00683bb000a) (w 0x2c01080250036 0x2d6443040058026 0x1f0c3d581490f96 0x3404887d50052))) (q (q (w 0x9c00f82228017 0x1f443e187ab0f3a 0x2e008800b0f9e 0xd2c00c83bb0199) (w 0x440034013801a 0x4ec0098007801a 0x57a00dc1d7084e 0x2740278013163e)) (q (w 0x109c22c800707e6 0x95a009c8dd0052 0x248c1dd870b143a 0x1584003834b0032) (w 0x1f4c2ff801b0026 0x128c16385c500e6 0x1f443e187cb00d2 0x75c409878b0f9e))))) (q (q (q (q (w 0x44006842700da 0x77c00240078f22 0x26c48e87d30f16 0x1e743e5852306ba) (w 0x109c40987cf0f86 0x40068a3b0faa 0x28ec3ea80070f1e 0x4400780030016)) (q (w 0xcc400640058066 0x16002815d0796 0x3c00280110085 0x2562003c017000b) (w 0xbc4582821f0712 0x17fc0b383f90d4a 0x2f43d587d30fce 0x3426f82f70f86))) (q (q (w 0x2e006806b084e 0x3bc3f2894d0f75 0x2ecc315862d09ae 0x1f4c1da85ff01f2) (w 0x2f43e3850b025e 0xec26f815d0f86 0x109c01d800b001a 0x1c3e7800d00d6)) (q (w 0x74002800f0006 0x2d643234005800a 0x28bc1e640078f96 0x4cc1c9879d06ba) (w 0x1e2c3d581ed058e 0x4f404b87c30faa 0x1414055810b0e32 0x1e44006804d0166)))) (q (q (q (w 0x1e002800f000e 0x600081b10f29 0x2b43ea81b10f1d 0x5c00880070002) (w 0x1e3dc87ca8003 0x2e00684310f55 0x17fc0b3803d1549 0x2e2c005812f0fa6)) (q (w 0x1c3e1800d00d6 0x1400780010006 0x2e15e83a0800f 0x2bd406080090491) (w 0x9a400a83c118f2 0x25c43d586a304ce 0x231c0d1811d0252 0x1f4c57383ff17be))) (q (q (w 0x2b4020806b084e 0x30a2004c011001a 0x87c12089e30016 0x14a4315862d11ea) (w 0x2a5c3388bb308b2 0x344b785ff0082 0x8c1bf878a8017 0x17140148019151a)) (q (w 0x4e008800d0fa2 0xa2c20e802b0045 0xe843128459050e 0x1e741ae83cd057a) (w 0x1044ad862b0026 0x4f42ff80ad0faa 0x154015401392de 0x224011821f0622)))))) (q (q (w 0x2f44433827d13c6 0xe841fc80a7057a 0x14a45f781a3038a 0xe241dc886f0026) (w 0x1fb4367870d0016 0x1a9435586ad0d7a 0x2e9c3d5812916a6 0x1ee43e580090bfe)) (q (w 0x57421387d10b8a 0x3c001800100d6 0x340038041000a 0x350022) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h44 h58 h60 h64 h81 h92 h106 h110 h120 h123 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2733471 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z883,Z1774,(R u120 Z2838 120)⟩,⟨Z183,(R u85 Z1106 85),(R u37 Z1969 37),Z3325⟩,⟨(R Z484 u42 42),(R Z1339 u122 122),Z2256,Z3602⟩,⟨Z650,Z1547,(R (R Z2485 u110 110) u128 128),Z3885⟩⟩,⟨⟨(R u65 Z64 65),Z943,(R Z1813 u97 97),(R (R u120 Z2907 120) u128 128)⟩,⟨(R Z294 u69 69),(R u21 Z1143 21),Z2024,Z3417⟩,⟨Z515,(R u92 Z1428 92),Z2344,Z3658⟩,⟨(R Z695 u16 16),Z1572,Z2600,Z3965⟩⟩,⟨⟨Z113,Z980,Z1865,(R u121 Z3137 121)⟩,⟨(R Z349 u69 69),Z1190,(R u120 Z2056 120),Z3467⟩,⟨Z543,(R u85 Z1487 85),Z2401,Z3747⟩,⟨(R Z747 u16 16),Z1598,Z2651,Z4056⟩⟩,⟨⟨Z155,Z1038,(R u37 Z1908 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u1 Z411 1),(R u120 Z1227 120),Z2188,Z3540⟩,⟨(R (R Z586 u16 16) u28 28),Z1527,Z2428,Z3823⟩,⟨Z809,Z1725,(R u120 Z2790 120),Z809⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z908 u17 17),(R Z1791 u33 33),(R u120 Z2842 120)⟩,⟨Z192,(R u85 Z1110 85),(R u101 Z1986 101),Z3335⟩,⟨(R u106 Z495 106),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2267,Z3616⟩,⟨Z657,Z1553,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3901⟩⟩,⟨⟨(R u65 Z69 65),Z954,Z1825,(R (R u120 Z2911 120) u128 128)⟩,⟨Z305,(R u85 Z1157 85),Z2042,Z3434⟩,⟨Z519,(R u92 Z1437 92),Z2382,Z3666⟩,⟨Z702,Z1583,(R (R Z2616 u49 49) u59 59),Z3973⟩⟩,⟨⟨(R u65 Z118 65),(R Z985 u81 81),Z1869,(R u121 Z3150 121)⟩,⟨(R Z375 u16 16),(R Z1205 u56 56),(R u121 (R u106 Z2100 106) 121),Z3506⟩,⟨Z547,Z1496,Z2413,Z3759⟩,⟨Z763,Z1603,(R u120 Z2674 120),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨Z160,(R u85 Z1062 85),(R u101 Z1932 101),Z3257⟩,⟨(R u65 Z443 65),(R u121 Z1268 121),(R (R Z2195 u44 44) u59 59),Z3550⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1533,Z2435,Z3854⟩,⟨Z813,Z1750,(R u120 Z2794 120),Z813⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z926,Z1799,Z2852⟩,⟨(R Z270 u5 5),Z1129,(R u101 Z1997 101),Z3347⟩,⟨(R u106 Z501 106),(R u92 Z1373 92),(R (R Z2299 u41 41) u61 61),Z3620⟩,⟨(R Z669 u69 69),Z1558,Z2583,(R (R Z3937 u60 60) u124 124)⟩⟩,⟨⟨Z88,(R Z962 u17 17),(R Z1842 u44 44),(R u121 Z2942 121)⟩,⟨Z332,(R u85 Z1167 85),(R u120 Z2047 120),Z3447⟩,⟨Z528,(R (R u92 Z1445 92) u124 124),Z2387,Z3716⟩,⟨(R Z719 u110 110),Z1587,Z2639,(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1013 u28 28),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3193⟩,⟨Z400,Z1216,(R u106 Z2152 106),Z3514⟩,⟨Z554,Z1504,Z2417,Z3764⟩,⟨Z773,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u120 Z2680 120),(R (R Z4145 u60 60) u124 124)⟩⟩,⟨⟨Z174,(R u21 Z1077 21),(R u101 Z1938 101),(R (R Z3262 u123 123) u128 128)⟩,⟨Z460,Z1288,(R Z2219 u123 123),Z3566⟩,⟨Z613,Z1539,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3873⟩,⟨Z818,(R u106 Z1755 106),Z2798,Z818⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z932 u81 81),Z1809,(R u120 Z2897 120)⟩,⟨Z288,(R u21 Z1133 21),Z2009,Z3394⟩,⟨(R u106 Z505 106),(R u92 Z1422 92),Z2332,Z3645⟩,⟨Z681,Z1562,(R Z2591 u122 122),Z3945⟩⟩,⟨⟨(R u1 Z99 1),Z970,Z1847,(R u58 (R u57 Z2951 57) 58)⟩,⟨Z336,(R u85 Z1171 85),Z2052,Z3454⟩,⟨Z538,(R u21 Z1455 21),Z2391,Z3724⟩,⟨(R Z723 u110 110),Z1592,(R Z2645 u123 123),(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨Z146,(R u92 Z1020 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3209 u110 110) u122 122)⟩,⟨Z404,Z1222,(R (R u106 Z2167 106) u122 122),Z3521⟩,⟨Z558,Z1514,Z2424,Z3792⟩,⟨Z805,(R u92 Z1644 92),(R u120 Z2692 120),Z805⟩⟩,⟨⟨Z178,(R u21 Z1086 21),(R u37 Z1959 37),Z3319⟩,⟨Z471,(R u92 Z1325 92),(R u106 Z2250 106),Z3575⟩,⟨(R Z644 u5 5),Z1543,Z2470,Z3880⟩,⟨Z823,Z1765,Z2824,Z823⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z896,Z1775,(R u120 Z2839 120)⟩,⟨Z184,(R u85 Z1107 85),(R u37 Z1971 37),Z3327⟩,⟨(R u106 Z489 106),Z1341,(R u106 Z2260 106),Z3613⟩,⟨Z651,Z1548,(R Z2486 u128 128),Z3886⟩⟩,⟨⟨(R u65 Z66 65),Z944,(R Z1814 u97 97),(R u120 Z2908 120)⟩,⟨(R Z296 u69 69),(R u21 Z1144 21),Z2029,Z3427⟩,⟨Z516,(R u92 Z1431 92),Z2345,Z3660⟩,⟨(R Z697 u16 16),Z1573,Z2604,Z3966⟩⟩,⟨⟨(R u65 Z115 65),Z981,Z1866,(R u121 Z3138 121)⟩,⟨Z353,Z1193,(R u120 Z2057 120),Z3488⟩,⟨Z544,(R u85 Z1488 85),Z2409,Z3749⟩,⟨(R Z748 u16 16),Z1599,Z2657,(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨Z156,(R u21 Z1044 21),(R u37 Z1910 37),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u1 Z417 1),(R u120 Z1228 120),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3545⟩,⟨(R (R Z587 u16 16) u44 44),Z1529,Z2429,Z3824⟩,⟨Z810,Z1728,(R u120 Z2791 120),Z810⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z922,Z1796,Z2849⟩,⟨Z193,(R u85 Z1111 85),(R u101 Z1987 101),Z3337⟩,⟨Z496,(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2274 u124 124),Z3617⟩,⟨Z660,Z1554,Z2541,(R (R Z3915 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z70 65),Z956,Z1837,(R u121 Z2939 121)⟩,⟨(R Z323 u5 5),(R u85 Z1158 85),(R u120 Z2043 120),Z3436⟩,⟨Z520,(R (R u92 Z1442 92) u124 124),Z2383,Z3668⟩,⟨Z705,Z1584,(R (R Z2618 u49 49) u59 59),(R (R Z3978 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z126 65),(R Z988 u81 81),Z1870,Z3158⟩,⟨(R Z377 u16 16),(R Z1206 u56 56),(R u121 Z2102 121),Z3509⟩,⟨Z548,Z1500,Z2414,Z3760⟩,⟨Z764,Z1606,Z2676,(R (R Z4130 u60 60) u124 124)⟩⟩,⟨⟨Z161,(R u85 Z1066 85),(R u101 Z1934 101),(R (R Z3258 u123 123) u128 128)⟩,⟨(R u65 Z449 65),(R u121 Z1271 121),(R (R Z2196 u41 41) u59 59),Z3551⟩,⟨(R u92 Z605 92),Z1536,Z2437,Z3861⟩,⟨Z814,(R u106 Z1752 106),(R u120 Z2795 120),Z814⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z927,Z1800,(R Z2858 u117 117)⟩,⟨Z284,(R u21 Z1130 21),(R u101 Z1998 101),Z3375⟩,⟨Z502,(R u92 Z1375 92),(R u101 Z2317 101),Z3632⟩,⟨(R Z670 u69 69),Z1559,Z2586,Z3938⟩⟩,⟨⟨(R u1 Z89 1),Z967,(R Z1843 u44 44),(R u121 Z2943 121)⟩,⟨Z333,(R u85 Z1168 85),Z2048,Z3449⟩,⟨Z531,(R (R u92 Z1446 92) u124 124),Z2388,Z3719⟩,⟨(R Z720 u110 110),Z1588,(R Z2641 u123 123),Z4034⟩⟩,⟨⟨(R u65 Z130 65),(R Z1014 u28 28),(R u101 Z1889 101),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨Z401,(R u120 Z1217 120),(R u106 Z2158 106),Z3515⟩,⟨Z555,Z1511,Z2418,Z3784⟩,⟨Z775,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u120 Z2685 120),(R (R Z4151 u60 60) u124 124)⟩⟩,⟨⟨Z175,(R u21 Z1078 21),(R u101 Z1941 101),(R Z3263 u123 123)⟩,⟨Z462,Z1305,(R Z2220 u123 123),Z3569⟩,⟨Z618,Z1540,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3874⟩,⟨Z819,(R u106 Z1756 106),(R Z2804 u117 117),Z819⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z933 u81 81),Z1810,(R u120 Z2898 120)⟩,⟨Z289,(R u21 Z1140 21),Z2011,Z3395⟩,⟨Z506,(R u92 Z1423 92),Z2333,Z3652⟩,⟨Z690,Z1563,(R Z2592 u122 122),Z3952⟩⟩,⟨⟨(R u1 Z101 1),Z971,Z1855,(R u58 (R u57 Z2953 57) 58)⟩,⟨Z343,Z1180,(R u120 Z2053 120),Z3458⟩,⟨Z539,(R u21 Z1461 21),Z2392,Z3733⟩,⟨Z724,Z1595,(R Z2646 u123 123),Z4049⟩⟩,⟨⟨Z149,(R u92 Z1026 92),Z1905,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨Z405,(R u120 Z1223 120),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3522⟩,⟨Z559,Z1515,Z2425,Z3800⟩,⟨Z806,(R Z1656 u128 128),(R Z2697 u124 124),Z806⟩⟩,⟨⟨Z179,(R u85 Z1103 85),(R u37 Z1960 37),Z3321⟩,⟨Z473,(R u92 Z1326 92),(R u106 Z2251 106),Z3577⟩,⟨Z645,Z1544,(R (R Z2482 u110 110) u128 128),Z3881⟩,⟨Z824,Z1770,Z2826,Z824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z898,Z1782,(R u120 Z2840 120)⟩,⟨Z185,(R u85 Z1108 85),(R u37 Z1972 37),Z3328⟩,⟨Z491,Z1358,(R u106 Z2262 106),Z3614⟩,⟨Z654,Z1550,(R (R Z2487 u110 110) u128 128),Z3896⟩⟩,⟨⟨(R u65 Z67 65),Z945,(R Z1817 u97 97),(R (R u120 Z2909 120) u128 128)⟩,⟨(R Z298 u69 69),Z1154,(R Z2034 u56 56),Z3432⟩,⟨Z517,(R u92 Z1432 92),Z2349,Z3661⟩,⟨Z698,Z1580,Z2613,Z3971⟩⟩,⟨⟨(R u65 Z116 65),Z982,Z1867,(R u121 Z3143 121)⟩,⟨Z372,Z1196,(R u121 (R u106 Z2093 106) 121),Z3500⟩,⟨Z545,(R u85 Z1490 85),Z2411,Z3756⟩,⟨(R Z749 u16 16),Z1600,Z2663,Z4070⟩⟩,⟨⟨Z158,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1911 37),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z434 65),Z1229,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3546⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1530,Z2432,Z3825⟩,⟨Z811,(R (R Z1737 u33 33) u42 42),(R u120 Z2792 120),Z811⟩⟩⟩,⟨⟨⟨Z35,Z924,Z1797,Z2850⟩,⟨Z247,(R u85 Z1112 85),(R u101 Z1995 101),Z3339⟩,⟨(R u106 Z498 106),(R (R Z1366 u28 28) u59 59),Z2276,Z3618⟩,⟨Z663,Z1556,Z2574,Z3923⟩⟩,⟨⟨(R u65 Z71 65),(R Z957 u17 17),(R Z1839 u44 44),(R u121 Z2940 121)⟩,⟨(R Z326 u5 5),(R u85 Z1159 85),(R u120 Z2045 120),Z3437⟩,⟨Z521,(R (R u92 Z1443 92) u124 124),Z2385,Z3670⟩,⟨Z709,Z1585,(R (R Z2620 u49 49) u59 59),Z3980⟩⟩,⟨⟨(R u65 Z127 65),Z989,(R u37 Z1873 37),(R u58 Z3177 58)⟩,⟨(R Z378 u16 16),Z1214,(R u121 Z2106 121),Z3510⟩,⟨Z550,Z1501,Z2415,Z3762⟩,⟨Z771,(R (R Z1627 u16 16) u28 28),Z2677,Z4132⟩⟩,⟨⟨Z172,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1935 101),(R (R Z3259 u123 123) u128 128)⟩,⟨Z455,(R u121 Z1274 121),Z2203,Z3563⟩,⟨(R u92 Z610 92),Z1537,(R (R Z2456 u44 44) u64 64),Z3866⟩,⟨Z816,(R u106 Z1753 106),Z2796,Z816⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z929,Z1801,(R u120 Z2888 120)⟩,⟨Z286,(R u21 Z1131 21),(R u101 Z1999 101),Z3384⟩,⟨(R u106 Z503 106),(R Z1393 u123 123),(R u101 Z2322 101),Z3635⟩,⟨Z671,Z1560,(R Z2588 u122 122),Z3939⟩⟩,⟨⟨(R u1 Z90 1),Z968,(R Z1844 u44 44),(R u121 Z2944 121)⟩,⟨Z334,(R u85 Z1169 85),(R u120 Z2049 120),Z3451⟩,⟨Z532,Z1447,Z2389,Z3721⟩,⟨(R Z721 u110 110),Z1589,(R Z2642 u123 123),Z4035⟩⟩,⟨⟨Z139,(R Z1015 u28 28),(R u101 Z1891 101),(R (R Z3206 u122 122) u128 128)⟩,⟨Z402,(R u120 Z1218 120),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3517⟩,⟨Z556,Z1512,Z2420,Z3787⟩,⟨Z776,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u120 Z2686 120),(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨Z176,(R u21 Z1079 21),(R Z1957 u110 110),Z3317⟩,⟨Z465,(R (R Z1309 u25 25) u28 28),(R Z2221 u123 123),Z3570⟩,⟨Z621,Z1541,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3875⟩,⟨Z821,(R u106 Z1758 106),Z2806,Z821⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z934 u81 81),Z1811,(R u120 Z2901 120)⟩,⟨Z291,(R u21 Z1141 21),Z2016,Z3399⟩,⟨Z512,(R u92 Z1425 92),Z2339,Z3654⟩,⟨(R Z692 u16 16),Z1566,(R Z2593 u122 122),(R (R Z3958 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z102 1),Z972,Z1858,(R u58 (R u57 Z2955 57) 58)⟩,⟨Z344,Z1182,(R u120 Z2054 120),Z3460⟩,⟨Z541,(R u85 Z1475 85),Z2394,Z3742⟩,⟨Z742,Z1596,Z2647,Z4050⟩⟩,⟨⟨Z150,(R u92 Z1029 92),(R u37 Z1906 37),Z3211⟩,⟨Z406,(R u120 Z1224 120),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3524⟩,⟨Z565,Z1516,Z2426,Z3810⟩,⟨Z807,Z1712,Z2753,Z807⟩⟩,⟨⟨Z181,(R u85 Z1104 85),(R u37 Z1961 37),Z3322⟩,⟨Z476,(R u92 Z1328 92),(R u106 Z2253 106),Z3578⟩,⟨Z647,Z1545,(R Z2483 u110 110),Z3883⟩,⟨Z826,Z1771,(R (R Z2829 u53 53) u56 56),Z826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z899,Z1785,(R u120 Z2841 120)⟩,⟨Z191,(R u85 Z1109 85),(R u101 Z1985 101),Z3333⟩,⟨(R u106 Z492 106),(R (R (R Z1363 u25 25) u28 28) u59 59),(R u106 Z2264 106),Z3615⟩,⟨Z656,Z1551,(R u121 Z2516 121),Z3897⟩⟩,⟨⟨(R u65 Z68 65),Z946,Z1818,(R (R u120 Z2910 120) u128 128)⟩,⟨Z300,(R u85 Z1156 85),(R Z2035 u56 56),Z3433⟩,⟨Z518,(R u92 Z1434 92),(R Z2354 u42 42),Z3665⟩,⟨Z700,Z1582,(R (R Z2615 u49 49) u59 59),Z3972⟩⟩,⟨⟨(R u65 Z117 65),(R Z983 u81 81),Z1868,(R u121 Z3144 121)⟩,⟨(R Z374 u16 16),Z1199,(R u121 (R u106 Z2096 106) 121),Z3505⟩,⟨Z546,(R u85 Z1493 85),Z2412,Z3758⟩,⟨Z757,Z1601,(R (R Z2669 u56 56) u60 60),(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨Z159,(R u85 Z1060 85),(R u37 Z1915 37),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u65 Z437 65),(R u121 Z1265 121),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3547⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1532,Z2434,Z3830⟩,⟨Z812,(R u106 Z1749 106),(R u120 Z2793 120),Z812⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z925,Z1798,Z2851⟩,⟨Z262,Z1128,(R u101 Z1996 101),Z3341⟩,⟨(R u106 Z500 106),(R (R Z1367 u25 25) u59 59),(R u37 Z2285 37),Z3619⟩,⟨(R Z665 u69 69),Z1557,Z2580,Z3932⟩⟩,⟨⟨Z87,(R Z959 u17 17),(R Z1840 u44 44),(R u121 Z2941 121)⟩,⟨Z331,(R u85 Z1166 85),Z2046,Z3439⟩,⟨Z522,(R (R u92 Z1444 92) u124 124),Z2386,Z3689⟩,⟨Z714,Z1586,Z2626,Z4017⟩⟩,⟨⟨(R u65 Z128 65),Z1008,(R u37 Z1879 37),(R (R Z3182 u61 61) u64 64)⟩,⟨(R Z379 u16 16),(R u120 Z1215 120),(R u121 Z2109 121),Z3512⟩,⟨Z551,Z1503,Z2416,Z3763⟩,⟨Z772,(R (R Z1628 u28 28) u64 64),(R u120 Z2679 120),(R (R Z4138 u60 60) u124 124)⟩⟩,⟨⟨Z173,Z1076,(R u101 Z1937 101),(R (R Z3260 u123 123) u128 128)⟩,⟨Z459,(R u121 Z1277 121),(R Z2217 u123 123),Z3564⟩,⟨(R u92 Z611 92),Z1538,(R (R Z2457 u16 16) u44 44),Z3868⟩,⟨Z817,Z1754,Z2797,Z817⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z930 u81 81),Z1808,(R u120 Z2892 120)⟩,⟨Z287,(R u21 Z1132 21),(R u101 Z2000 101),Z3388⟩,⟨(R u106 Z504 106),(R u92 Z1421 92),(R Z2325 u110 110),Z3641⟩,⟨Z677,Z1561,(R Z2589 u122 122),Z3940⟩⟩,⟨⟨(R u1 Z91 1),Z969,Z1846,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z335,(R u85 Z1170 85),(R u120 Z2051 120),Z3452⟩,⟨Z534,(R u21 Z1449 21),Z2390,Z3722⟩,⟨(R Z722 u110 110),Z1591,(R Z2644 u123 123),Z4041⟩⟩,⟨⟨Z141,(R u92 Z1017 92),(R u101 Z1895 101),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨Z403,(R u120 Z1221 120),(R (R (R u106 Z2166 106) u110 110) u122 122),Z3519⟩,⟨Z557,Z1513,Z2421,Z3789⟩,⟨Z804,(R u92 Z1643 92),Z2689,(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨Z177,(R u21 Z1080 21),Z1958,Z3318⟩,⟨Z470,Z1319,(R Z2222 u123 123),Z3572⟩,⟨(R Z643 u5 5),Z1542,Z2468,Z3879⟩,⟨Z822,(R Z1761 u97 97),Z2823,Z822⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z936,(R Z1812 u97 97),(R (R u120 Z2906 120) u128 128)⟩,⟨Z293,(R u21 Z1142 21),Z2022,Z3412⟩,⟨Z513,(R u92 Z1426 92),Z2343,Z3656⟩,⟨(R Z694 u16 16),Z1571,Z2594,Z3964⟩⟩,⟨⟨(R u1 Z103 1),Z979,Z1859,(R u121 Z3132 121)⟩,⟨Z346,Z1187,Z2055,Z3465⟩,⟨Z542,(R u85 Z1481 85),Z2399,Z3746⟩,⟨(R Z746 u16 16),Z1597,Z2650,Z4055⟩⟩,⟨⟨Z152,(R u92 Z1030 92),(R u37 Z1907 37),Z3231⟩,⟨(R u1 Z408 1),(R u120 Z1226 120),Z2170,Z3525⟩,⟨Z567,Z1525,Z2427,Z3816⟩,⟨Z808,Z1724,(R (R Z2776 u53 53) u56 56),Z808⟩⟩,⟨⟨Z182,(R u85 Z1105 85),(R u37 Z1962 37),Z3323⟩,⟨(R Z481 u42 42),Z1331,Z2254,Z3579⟩,⟨Z648,Z1546,(R (R Z2484 u110 110) u128 128),Z3884⟩,⟨Z829,Z1773,(R u120 Z2837 120),Z829⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
