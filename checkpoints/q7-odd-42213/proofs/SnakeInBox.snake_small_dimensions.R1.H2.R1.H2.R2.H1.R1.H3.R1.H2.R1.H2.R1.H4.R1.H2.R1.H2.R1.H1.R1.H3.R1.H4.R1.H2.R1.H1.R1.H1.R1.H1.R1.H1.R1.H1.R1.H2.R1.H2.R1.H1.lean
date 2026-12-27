import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2687362 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424615) (lf 57349) (lf 57349)) (lf 4228243471) (lf 53331750412361) (lf 131957436039342)) (node (node (lf 113809185431687) (lf 116558433779736) (lf 113809185431687) (lf 113809185431687)) (lf 20804255794) (lf 1761367) (lf 8389615707)) (node (node (lf 10805780631) (lf 123159530176596) (lf 10805780631) (lf 10805780631)) (lf 1441187619047702576) (lf 139103322218715) (lf 3293449)) (node (lf 125906229436549) (lf 44535120437257) (lf 59930162274341) (lf 3506497))) (node (node (node (lf 10000343173) (lf 3441009) (lf 10000343173) (lf 10000343173)) (lf 62126769446959) (lf 132505178595529) (lf 1153054011731837136)) (node (node (lf 7674638256168252833928) (lf 1884262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 94905178124558541550665754) (lf 9076770979996205891734) (lf 14020088513050138345532)) (node (node (lf 10551960982613844549658) (lf 138553766936676) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 55530505183301) (lf 6376087639) (lf 3326235)) (node (lf 127005338427527) (lf 972888033719779464) (lf 1612349146651181094) (lf 3490121))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (lf 106114751766673) (lf 1728595) (lf 2007251)) (node (node (lf 46732801122323) (lf 109962437656616) (lf 46732801122323) (lf 46732801122323)) (lf 11658630518499585720364) (lf 119311307448473) (lf 210014909087838)) (node (lf 35736342700049) (lf 117111747289221) (lf 1843297) (lf 3457321)) (node (lf 11342749833) (lf 14027432133) (lf 68727060930605) (lf 3490133))) (node (node (node (lf 79791760533807327459983364) (lf 98965710602256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102266662445202) (lf 51132995510293) (lf 16980549861)) (node (node (lf 118208171548823) (lf 109964048269376) (lf 118208171548823) (lf 118208171548823)) (lf 532543) (lf 14967070875) (lf 3187075)) (node (lf 1008911880453030032) (lf 12027736550504854511622) (lf 123709622460577) (lf 3506485)) (node (lf 11879686309) (lf 7449731143) (lf 1135039063399170220) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (lf 11879702671) (lf 53331750395977) (lf 62129856946225)) (node (node (lf 113810124955783) (lf 126454038577176) (lf 113810124955783) (lf 113810124955783)) (lf 12953493673) (lf 188022327492678) (lf 8255135803)) (node (node (lf 14563942553) (lf 138552693194836) (lf 14563942553) (lf 14563942553)) (lf 1441187618913386528) (lf 139103322218701) (lf 3391763)) (node (lf 1368103) (lf 1477224663142154248) (lf 13134568224772871192612) (lf 3227973))) (node (node (node (lf 11074117765) (lf 3539313) (lf 11074117765) (lf 11074117765)) (lf 62126769446957) (lf 123709085556937) (lf 1153054011731607728)) (node (node (lf 10403094675) (lf 98966650126366) (lf 10403094675) (lf 10403094675)) (lf 12819325083) (lf 119311441764553) (lf 139105067180253)) (node (lf 7010483411371519295630) (lf 55530236715013) (lf 105784551419033653416149022) (lf 3522847)) (node (lf 26940786663461) (lf 1695949) (lf 131407143297191) (lf 3244363))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (lf 132503030800529) (lf 6107619411) (lf 2023603)) (node (node (lf 46732801122309) (lf 125355600674856) (lf 46732801122309) (lf 46732801122309)) (lf 139100906021045) (lf 15101272217) (lf 1720442135247568958)) (node (lf 10625612834976808763408) (lf 1026932878649892996) (lf 1585320401457348640) (lf 3195179)) (node (lf 483375) (lf 14832738501) (lf 13429788193594314162220) (lf 3424599))) (node (node (node (lf 110512261111943) (lf 117657408552976) (lf 110512261111943) (lf 110512261111943)) (lf 1387141674136125476) (lf 1531274456545656852) (lf 16443547829)) (node (node (lf 711652314142883974) (lf 125357211287616) (lf 711652314142883974) (lf 711652314142883974)) (lf 516155) (lf 1810525) (lf 3260675)) (node (lf 29139809902597) (lf 127008023060679) (lf 9445746397716005191840) (lf 3424567)) (node (lf 12684992677) (lf 100949364644900102929432590) (lf 62129856897103) (lf 3195235)))) (node (node (node (node (lf 1409359877) (lf 3162479) (lf 1409359877) (lf 1409359877)) (lf 16040452263) (lf 53331750395921) (lf 1657386792662171696)) (node (node (lf 1187857) (lf 1376296) (lf 1187857) (lf 1187857)) (lf 1581225) (lf 122610110881991) (lf 138555311210682)) (node (node (lf 1270064574955216914) (lf 131955757547606) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 12953559217) (lf 53332690034775) (lf 3408153)) (node (lf 6912548903) (lf 110514274869385) (lf 1099008066820260004) (lf 3211591))) (node (node (node (lf 13221798021) (lf 3506547) (lf 13221798021) (lf 13221798021)) (lf 62126769446929) (lf 123709085556881) (lf 1007667)) (node (node (lf 12013723795) (lf 117658348077086) (lf 12013723795) (lf 12013723795)) (lf 1548349) (lf 123709622509721) (lf 9445872513900345131228)) (node (lf 8191210140077751713934) (lf 11953940561512800755716) (lf 123710025162911) (lf 3227941)) (node (lf 1333091880732508196) (lf 1679437) (lf 1108012517094375590) (lf 3359055))) (node (node (node (lf 40133852209159) (lf 3441023) (lf 40133852209159) (lf 40133852209159)) (lf 1466419) (lf 14698586323) (lf 1859795)) (node (node (lf 117110136283283) (lf 105565196386356) (lf 117110136283283) (lf 117110136283283)) (lf 864795044787683500) (lf 6376087635) (lf 141304224686305)) (node (lf 123705863954585) (lf 56630151028807) (lf 141302345490653) (lf 3326251)) (node (lf 1532079) (lf 14832738445) (lf 132507057823917) (lf 3178845))) (node (node (node (lf 110512261111941) (lf 131951059927056) (lf 110512261111941) (lf 110512261111941)) (lf 12148170917) (lf 121510599237829) (lf 16577781975)) (node (node (lf 1253401) (lf 116561655005256) (lf 1253401) (lf 1253401)) (lf 106115691405471) (lf 53332555767885) (lf 3416479)) (node (lf 55528894275589) (lf 127007486173319) (lf 1859683) (lf 3359035)) (node (lf 15906218125) (lf 14966972615) (lf 7449927759) (lf 3375461)))) (node (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (lf 1450033) (lf 62128917192721) (lf 141303419363565)) (node (node (lf 7674566190327676371080) (lf 1736788) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1531963) (lf 122609976533143) (lf 68726792364093)) (node (node (lf 102265185853586) (lf 131956428636256) (lf 102265185853586) (lf 102265185853586)) (lf 17248559265) (lf 6510338135) (lf 3522841)) (node (lf 6912532487) (lf 119311039013061) (lf 1099008066820014244) (lf 3375433))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (lf 106114751783057) (lf 132506252353681) (lf 1666398938913718322)) (node (node (lf 7748434236364146507923) (lf 131951999451166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35738221977645) (lf 123709622493385) (lf 9335178535360133824700)) (node (lf 53328528793625) (lf 125908377215173) (lf 1008928926708973774) (lf 3309863)) (node (lf 11342766245) (lf 5436448781) (lf 68727060930661) (lf 3375445))) (node (node (node (lf 22541666230281) (lf 83572547584016) (lf 22541666230281) (lf 22541666230281)) (lf 483379) (lf 14698569875) (lf 2072821)) (node (node (lf 810731505810817156) (lf 123157382692916) (lf 810731505810817156) (lf 810731505810817156)) (lf 35738356244511) (lf 16846135515) (lf 17248952513)) (node (lf 123705863905425) (lf 56630687948871) (lf 123709890961617) (lf 3375413)) (node (lf 7315267629) (lf 6376005711) (lf 139104127590605) (lf 3318163))) (node (node (node (lf 7379454317793297612932) (lf 92369177608216) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12148056213) (lf 9003002018649834406036) (lf 2105561)) (node (node (lf 153933305774088) (lf 126457259802696) (lf 153933305774088) (lf 153933305774088)) (lf 105565935485086) (lf 12839366271999406669900) (lf 3514795)) (node (lf 125905692598437) (lf 1035945575865442438) (lf 15436906723) (lf 3375425)) (node (lf 7449485359) (lf 14966972559) (lf 132507192058031) (lf 3506533))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (lf 7449600047) (lf 62127843434569) (lf 131407076245678)) (node (node (lf 113810124972175) (lf 117657945423896) (lf 113810124972175) (lf 113810124972175)) (lf 20804157478) (lf 52232641470535) (lf 8389615675)) (node (node (lf 10268893321) (lf 125358553464916) (lf 10268893321) (lf 10268893321)) (lf 1441187619047702560) (lf 139103053766869) (lf 3211535)) (node (lf 810742502202318980) (lf 1477224663142154308) (lf 1603340847750594628) (lf 3522881))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (lf 35737416605737) (lf 114912858284177) (lf 1153054011731837104)) (node (node (lf 1204243) (lf 1966192) (lf 1204243) (lf 1204243)) (lf 12685107355) (lf 9076798002144061472918) (lf 1711436585126035516)) (node (node (lf 10551960982613844549646) (lf 131956831289446) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 42336097181701) (lf 6376054863) (lf 3359007)) (node (lf 95668787273862) (lf 972891882211819656) (lf 1612345298024710182) (lf 3539273))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (lf 132504104607917) (lf 5839167571) (lf 2056439)) (node (node (lf 29138736029701) (lf 116559507521576) (lf 29138736029701) (lf 29138736029701)) (lf 11658900736126696767532) (lf 14564368537) (lf 210014909087806)) (node (lf 53328528744465) (lf 125907840311429) (lf 53332690051153) (lf 3506473)) (node (lf 11879653513) (lf 14832771277) (lf 68726792429645) (lf 3539285))) (node (node (node (lf 84122371432583) (lf 105562780467216) (lf 84122371432583) (lf 84122371432583)) (lf 1482805) (lf 1531274456545771588) (lf 16980549845)) (node (node (lf 118207768879239) (lf 116561118134336) (lf 118207768879239) (lf 118207768879239)) (lf 35738356146207) (lf 14698569883) (lf 3195139)) (node (lf 1351717) (lf 118211393167559) (lf 141302345375905) (lf 3522869)) (node (lf 12685025453) (lf 5302181903) (lf 1135037413527748780) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 62127843418185) (lf 62129856716849)) (node (node (lf 113811198828687) (lf 131951596797976) (lf 113811198828687) (lf 113811198828687)) (lf 1581237) (lf 188022797295686) (lf 16980599003)) (node (node (lf 14563877001) (lf 123159664394326) (lf 14563877001) (lf 14563877001)) (lf 12953575601) (lf 139103053717709) (lf 3178773)) (node (lf 3154452519) (lf 1477224663142137864) (lf 1603340847750348836) (lf 3260741))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (lf 35737416572945) (lf 132505178579145) (lf 1153054011597390000)) (node (node (lf 12013707411) (lf 105563719991326) (lf 12013707411) (lf 12013707411)) (lf 12550824091) (lf 14564384981) (lf 139105067180221)) (node (lf 8191075032088930599054) (lf 55531042086981) (lf 123710025195735) (lf 3244321)) (node (lf 22542605918217) (lf 1794253) (lf 1108016365720846534) (lf 3260747))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (lf 132504104607889) (lf 5839151123) (lf 2056419)) (node (node (lf 10182981044251920580612) (lf 126455112319016) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 139101174472885) (lf 14564270233) (lf 17249050865)) (node (lf 10625756967207516225552) (lf 1026937276964839556) (lf 12986944728738600452128) (lf 3244331)) (node (lf 163831125229612) (lf 15906480325) (lf 13429788191944442740780) (lf 3473751))) (node (node (node (lf 84122371432581) (lf 123154966773776) (lf 84122371432581) (lf 84122371432581)) (lf 1387141674136125460) (lf 121510330785989) (lf 16443416757)) (node (node (lf 963857191877664914) (lf 126456722931776) (lf 963857191877664914) (lf 963857191877664914)) (lf 4228341791) (lf 53332555817045) (lf 3293443)) (node (lf 55528894308389) (lf 118210990497927) (lf 9445746397716005126304) (lf 3473719)) (node (lf 11611185293) (lf 14027448519) (lf 62129856897071) (lf 3228003)))) (node (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (lf 16040583343) (lf 62128917192777) (lf 13577312605488510795824)) (node (node (lf 26940249612297) (lf 1474612) (lf 26940249612297) (lf 26940249612297)) (lf 1581209) (lf 119311441649815) (lf 2072701)) (node (node (lf 1270064576834289691) (lf 138552827412566) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 12953559201) (lf 6510338139) (lf 3424537)) (node (lf 56627600613383) (lf 119311039013063) (lf 1062975421309026468) (lf 3227975))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (lf 91882494582086001678942224) (lf 132506252353737) (lf 811091)) (node (node (lf 14161207443) (lf 123155906297886) (lf 14161207443) (lf 14161207443)) (lf 35738222026805) (lf 14564384969) (lf 9445872513900345131196)) (node (lf 1318945) (lf 11953940565911115702276) (lf 123710025097375) (lf 3309861)) (node (lf 1333088032240467976) (lf 5436448837) (lf 1108016365720617126) (lf 3211601))) (node (node (node (lf 40134925950983) (lf 3473791) (lf 40134925950983) (lf 40134925950983)) (lf 434227) (lf 14295916691) (lf 1859763)) (node (node (lf 117108257235077) (lf 109963242962996) (lf 117108257235077) (lf 117108257235077)) (lf 1135012671898730668) (lf 6376087579) (lf 141304224686273)) (node (lf 106113677910161) (lf 56630687899719) (lf 123710025212065) (lf 3457327)) (node (lf 12483674284) (lf 15906480269) (lf 139104396091597) (lf 3277149))) (node (node (node (lf 110511187435657) (lf 138548129792016) (lf 110511187435657) (lf 110511187435657)) (lf 12148170901) (lf 121510330671253) (lf 2105591)) (node (node (lf 18143619751945) (lf 117661166649416) (lf 18143619751945) (lf 18143619751945)) (lf 106115691307167) (lf 68725987057749) (lf 3449251)) (node (lf 10773132750418941878276) (lf 127008023044231) (lf 6913040483) (lf 3391803)) (node (lf 1433647) (lf 16040714439) (lf 7449927727) (lf 3391845)))) (node (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (lf 35737416622121) (lf 101553901283135817486237712) (lf 141303419363537)) (node (node (lf 7674638247921714299016) (lf 1753174) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228358203) (lf 9076798002144061571270) (lf 1711436586065690716)) (node (node (lf 119859250946194) (lf 138553498501216) (lf 119859250946194) (lf 119859250946194)) (lf 9445602264933595480224) (lf 53332690001951) (lf 3195163)) (node (lf 10847144907794660253702) (lf 972891882211819716) (lf 1892455) (lf 3408201))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (lf 132504104607919) (lf 8855446076609906966728) (lf 2023669)) (node (node (lf 1220629) (lf 138549069316126) (lf 1220629) (lf 1220629)) (lf 68723839311925) (lf 15101272277) (lf 9445872510601273245884)) (node (lf 35736342749201) (lf 117111478853765) (lf 1008928926708908190) (lf 3375401)) (node (lf 11879653543) (lf 6241755205) (lf 62129722662989) (lf 3391829))) (node (node (node (lf 40133852274697) (lf 1179664) (lf 40133852274697) (lf 40133852274697)) (lf 417811) (lf 981902380739747986) (lf 2007269)) (node (node (lf 87421443301523) (lf 125356405981236) (lf 87421443301523) (lf 87421443301523)) (lf 4362592315) (lf 14832853147) (lf 17248821441)) (node (lf 123708011454617) (lf 56630687883271) (lf 123709890961569) (lf 3391797)) (node (lf 4094009381) (lf 7449747535) (lf 139104127590573) (lf 3375457))) (node (node (node (lf 112161729912964) (lf 98966247473176) (lf 112161729912964) (lf 112161729912964)) (lf 9002857884217955877012) (lf 9002984002601856041108) (lf 140753999134936)) (node (node (lf 153933775577096) (lf 131954818023496) (lf 153933775577096) (lf 153933775577096)) (lf 1581121) (lf 12839492374438441861196) (lf 3547567)) (node (lf 125906229469349) (lf 1646665) (lf 1876069) (lf 3408193)) (node (lf 4228243495) (lf 16040714383) (lf 132507191861423) (lf 3539301))))) (node (node (node (node (node (lf 155655) (lf 3506535) (lf 155655) (lf 155655)) (lf 91277957943850287122137102) (lf 62128917192783) (lf 1974385)) (node (node (lf 113811198713999) (lf 123155503644696) (lf 113811198713999) (lf 113811198713999)) (lf 20804255782) (lf 1540282755446358086) (lf 1007707)) (node (node (lf 14563877015) (lf 126458065109076) (lf 14563877015) (lf 14563877015)) (lf 11806208975238779502624) (lf 123709890928845) (lf 3293455)) (node (lf 1026919682631073957) (lf 12101424440460528091144) (lf 1603340847750594596) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (lf 26941055115281) (lf 132506252353743) (lf 1085498367919390896)) (node (node (lf 10109185075051814354963) (lf 2064508) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 16845873339) (lf 9076798001593970114710) (lf 141304224768237)) (node (node (lf 88521357615255) (lf 138553901154406) (lf 88521357615255) (lf 88521357615255)) (lf 55531042054213) (lf 6376054815) (lf 3440927)) (node (lf 126455112851590) (lf 972891882211803272) (lf 1612349146650951718) (lf 3162443))) (node (node (node (lf 13355835527) (lf 3473789) (lf 13355835527) (lf 13355835527)) (lf 132503030833297) (lf 6107603027) (lf 2023651)) (node (node (lf 46730922074117) (lf 117659019165736) (lf 46730922074117) (lf 46730922074117)) (lf 11658900734477227950124) (lf 15101272265) (lf 210014908956734)) (node (lf 53330676293657) (lf 125908377182341) (lf 53332690051105) (lf 3522857)) (node (lf 792726454291169416) (lf 15906513101) (lf 68726792429613) (lf 3359063))) (node (node (node (lf 110510650499207) (lf 109960827043856) (lf 110510650499207) (lf 110510650499207)) (lf 29140480991253) (lf 1531274456545771540) (lf 16980549813)) (node (node (lf 118208171532435) (lf 117660629778496) (lf 118208171532435) (lf 118208171532435)) (lf 4362592303) (lf 16846119067) (lf 3227907)) (node (lf 29140078370853) (lf 127007486189767) (lf 9445746397716005191888) (lf 3359031)) (node (lf 11879686285) (lf 7449862223) (lf 1957999) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (lf 12819226791) (lf 44535388905489) (lf 62129722499121)) (node (node (lf 927828394321764486) (lf 138548666662936) (lf 927828394321764486) (lf 927828394321764486)) (lf 1482921) (lf 1540282755446358086) (lf 16980598971)) (node (node (lf 7969714099905612644488) (lf 125358687682646) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953575585) (lf 1135030266232520908) (lf 3277077)) (node (lf 56628003282983) (lf 114912455614661) (lf 130307497435301) (lf 3293509))) (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (lf 62126769446953) (lf 114912724066449) (lf 1007715)) (node (node (lf 14161191059) (lf 109961766567966) (lf 14161191059) (lf 14161191059)) (lf 16845856923) (lf 123709622509769) (lf 141304224653533)) (node (lf 8191210140627843104910) (lf 55531042021381) (lf 123710025195679) (lf 3293473)) (node (lf 26940786663433) (lf 1794255) (lf 1108016365720846502) (lf 3293515))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (lf 7084346957107568115856) (lf 6107586579) (lf 2056403)) (node (node (lf 10182981059645083369476) (lf 131952670539816) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 139101174472877) (lf 8265118743802991411352) (lf 17249050849)) (node (lf 88521357598865) (lf 1630279) (lf 1585320401457250336) (lf 3260715)) (node (lf 1433773) (lf 13758931085) (lf 139104396091621) (lf 3490135))) (node (node (node (lf 110510650499205) (lf 125353990062096) (lf 110510650499205) (lf 110510650499205)) (lf 1387137825643986964) (lf 121510330785941) (lf 2023655)) (node (node (lf 963853893275631750) (lf 131954281152576) (lf 963853893275631750) (lf 963853893275631750)) (lf 516143) (lf 68725987057755) (lf 3326211)) (node (lf 55528088969221) (lf 127007083520135) (lf 9445746397715736690848) (lf 3506487)) (node (lf 15906218149) (lf 14966989007) (lf 7584211023) (lf 3309923)))) (node (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (lf 16040452239) (lf 53331750363153) (lf 1657386792661942320)) (node (node (lf 44533509398537) (lf 1572928) (lf 44533509398537) (lf 44533509398537)) (lf 1384601) (lf 122609976631495) (lf 68727732019293)) (node (node (lf 1270064576834265106) (lf 125359358771296) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 12953460897) (lf 53332690034719) (lf 3473689)) (node (lf 3154436103) (lf 114912455614601) (lf 1099004218327990436) (lf 3293511))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (lf 91882494649641645491191824) (lf 123709085524113) (lf 811059)) (node (node (lf 12013756563) (lf 125354929586206) (lf 12013756563) (lf 12013756563)) (lf 68723839311931) (lf 119311441666201) (lf 9445872513900345000124)) (node (lf 18144022437905) (lf 117111747322053) (lf 122610245099679) (lf 3211559)) (node (lf 1333091880732508168) (lf 6241787981) (lf 9076870067985174806694) (lf 3293521))) (node (node (node (lf 22541666164741) (lf 3506559) (lf 22541666164741) (lf 22541666164741)) (lf 3959857203) (lf 14698602707) (lf 1728691)) (node (node (lf 117110136316053) (lf 116560312827956) (lf 117110136316053) (lf 117110136316053)) (lf 1564735) (lf 14967087323) (lf 141304224555201)) (node (lf 123705863954577) (lf 47833655336967) (lf 141302345490641) (lf 3178801)) (node (lf 3288703013) (lf 1695823) (lf 139104396091565) (lf 3342685))) (node (node (node (lf 110512261177481) (lf 1245208) (lf 110512261177481) (lf 110512261177481)) (lf 12685058213) (lf 9003002018649834406084) (lf 2023641)) (node (node (lf 1261025489527668744) (lf 123158724870216) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 105565935583406) (lf 68725987057741) (lf 3457285)) (node (lf 10773348923201055662084) (lf 963883583378350214) (lf 194620404039779) (lf 3178813)) (node (lf 3288719399) (lf 13893165199) (lf 13503521126143398363182) (lf 3424613)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3375473) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 26941189333009) (lf 101553901350691461298487312) (lf 141303419347153)) (node (node (lf 7674638256168252850316) (lf 1835104) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094124083) (lf 8191327264458147414166) (lf 1711436586065690684)) (node (node (lf 1302559) (lf 126459138850916) (lf 1302559) (lf 1302559)) (lf 1613893) (lf 6510338127) (lf 3277083)) (node (lf 127005338443943) (lf 7969930299079227113608) (lf 61029808136231) (lf 3424585))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (lf 132503030849681) (lf 8855378520966094717072) (lf 2056437)) (node (node (lf 29138736029715) (lf 98967321215016) (lf 29138736029715) (lf 29138736029715)) (lf 68723839311917) (lf 123709622493337) (lf 8255168575)) (node (lf 53328528793617) (lf 125907571875973) (lf 1008928926440472734) (lf 3408169)) (node (lf 11342766217) (lf 7315497029) (lf 62129722662957) (lf 3424597))) (node (node (node (lf 40134926016521) (lf 86871082516496) (lf 40134926016521) (lf 40134926016521)) (lf 12148170899) (lf 1744981) (lf 2007253)) (node (node (lf 118207768879251) (lf 126455917625396) (lf 118207768879251) (lf 118207768879251)) (lf 4362592303) (lf 14967070931) (lf 1157563658807279808)) (node (lf 123708011454609) (lf 12027664488512367419398) (lf 141302345474257) (lf 3424565)) (node (lf 7315234853) (lf 5436465167) (lf 139104127393965) (lf 3408225))) (node (node (node (lf 9961593105863934074886) (lf 105563317338136) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228276263) (lf 9003002017000365523092) (lf 2056315)) (node (node (lf 1261025489527668744) (lf 138551887888456) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35738356260897) (lf 12839492372788973043788) (lf 3383707)) (node (lf 125905424130181) (lf 44535120453701) (lf 59930162520101) (lf 3440961)) (node (lf 3154436111) (lf 8781650092566125265038) (lf 131407143362735) (lf 3359079))))) (node (node (node (node (node (lf 141838207991812) (lf 3539303) (lf 141838207991812) (lf 141838207991812)) (lf 11879702695) (lf 53331750412305) (lf 62129856946257)) (node (node (lf 96217938911367) (lf 125354526933016) (lf 96217938911367) (lf 96217938911367)) (lf 170428463464486) (lf 188022797295698) (lf 1007675)) (node (node (lf 10805780629) (lf 131955623329876) (lf 10805780629) (lf 10805780629)) (lf 1441187619047604256) (lf 139103322218709) (lf 3358995)) (node (lf 1026915284316102788) (lf 1477220814650114056) (lf 1603336999258325028) (lf 3178821))) (node (node (node (lf 10000375941) (lf 3506545) (lf 10000375941) (lf 10000375941)) (lf 62125695672361) (lf 123709085573265) (lf 9445818464107209818288)) (node (node (lf 10134659219) (lf 92369580261406) (lf 10134659219) (lf 10134659219)) (lf 12819325107) (lf 123709622509781) (lf 141304224768221)) (node (node (lf 88521357582479) (lf 138554572243056) (lf 88521357582479) (lf 88521357582479)) (lf 46734143692805) (lf 6375989279) (lf 3490079)) (node (lf 1384489) (lf 181425459019852) (lf 127008828350631) (lf 3195211))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (lf 132504104607913) (lf 5704933395) (lf 2023635)) (node (node (lf 46732801155093) (lf 123156577386536) (lf 46732801155093) (lf 46732801155093)) (lf 139101174472891) (lf 123709622395033) (lf 210014103650366)) (node (lf 53330676293649) (lf 954875284611965060) (lf 1585320401457348688) (lf 3162411)) (node (lf 385069) (lf 14027432077) (lf 13429734148748914294828) (lf 3408215))) (node (node (node (lf 110511187370119) (lf 116557896908816) (lf 110511187370119) (lf 110511187370119)) (lf 33538661720085) (lf 1531270608053633044) (lf 16443547861)) (node (node (lf 118208171532423) (lf 123158187999296) (lf 118208171532423) (lf 118208171532423)) (lf 4362592287) (lf 9224371956933029675162) (lf 3252619)) (node (lf 55528357437477) (lf 113812943986823) (lf 8302034753247350751392) (lf 3408183)) (node (lf 15906250925) (lf 7449731087) (lf 7584211047) (lf 3539297)))) (node (node (node (node (lf 9798992004) (lf 3342701) (lf 9798992004) (lf 9798992004)) (lf 11745419407) (lf 62128917192781) (lf 1657386792662171728)) (node (node (lf 927837190414786694) (lf 1294366) (lf 927837190414786694) (lf 927837190414786694)) (lf 1482905) (lf 119311441748167) (lf 16846119099)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (lf 17248559295) (lf 1826911) (lf 3375385)) (node (lf 2751782919) (lf 119310502125765) (lf 1099008066820260036) (lf 3342661))) (node (node (node (lf 13221666949) (lf 3424627) (lf 13221666949) (lf 13221666949)) (lf 62125695639569) (lf 132506252353741) (lf 1007699)) (node (node (lf 10403111059) (lf 116558836432926) (lf 10403111059) (lf 10403111059)) (lf 9224227824150620029082) (lf 15101272279) (lf 139104127525053)) (node (lf 8191210140627843072142) (lf 11953868503918762827780) (lf 123710025162959) (lf 3178789)) (node (lf 10920688686960707141640) (lf 14631420108) (lf 1071983720075411622) (lf 3342667))) (node (node (node (lf 22541666164743) (lf 3408255) (lf 22541666164743) (lf 22541666164743)) (lf 8855301943827497320616) (lf 14430150867) (lf 2056371)) (node (node (lf 117108257235091) (lf 138549740404776) (lf 117108257235091) (lf 117108257235091)) (lf 139100905971885) (lf 6376104027) (lf 17249050817)) (node (lf 106113677910169) (lf 47834058006599) (lf 1585320401323032608) (lf 3309867)) (node (lf 1532077) (lf 15906611405) (lf 132507057823949) (lf 3539287))) (node (node (node (lf 110511187370117) (lf 126453501706256) (lf 110511187370117) (lf 110511187370117)) (lf 1387141674136010772) (lf 117112149942421) (lf 2023639)) (node (node (lf 963857191877664902) (lf 138551351017536) (lf 963857191877664902) (lf 963857191877664902)) (lf 516127) (lf 68725718605909) (lf 3350935)) (node (lf 55528894341157) (lf 127008023109831) (lf 9445746396616225063072) (lf 3522871)) (node (lf 15906349229) (lf 16040730831) (lf 7584210991) (lf 3342691)))) (node (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (lf 8781505959783715618958) (lf 62127843385361) (lf 1657386792527724592)) (node (node (lf 6493974569610265067656) (lf 1638472) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 105565197238424) (lf 118211661586583) (lf 68727732019261)) (node (node (lf 120407194820755) (lf 126458870415456) (lf 120407194820755) (lf 120407194820755)) (lf 17248559281) (lf 53332690001999) (lf 3490073)) (node (lf 6912598055) (lf 119310502125705) (lf 9003074083391570215076) (lf 3342663))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (lf 132503030849705) (lf 132505178546321) (lf 679987)) (node (node (lf 14161240211) (lf 126454441230366) (lf 14161240211) (lf 14161240211)) (lf 68723570860085) (lf 14564384921) (lf 9445872513899808129212)) (node (lf 35736342749209) (lf 125907840344261) (lf 122609976598687) (lf 3227943)) (node (lf 1333091880732491784) (lf 7315529805) (lf 1941613) (lf 3342673))) (node (node (node (lf 40133852209157) (lf 3539327) (lf 40133852209157) (lf 40133852209157)) (lf 3557187603) (lf 14430134419) (lf 9224480056518695862450)) (node (node (lf 117110136283269) (lf 117659824472116) (lf 117110136283269) (lf 117110136283269)) (lf 4362592315) (lf 14832853203) (lf 17248952545)) (node (lf 123708011454623) (lf 56629748359175) (lf 141302345490593) (lf 3211569)) (node (lf 4094042157) (lf 5436465223) (lf 132507057627309) (lf 3211615))) (node (node (node (lf 6198790635083801870468) (lf 86871619387416) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12685058197) (lf 8117540287063797563540) (lf 2105589)) (node (node (lf 153933775577108) (lf 125357748158536) (lf 153933775577108) (lf 153933775577108)) (lf 105565935583390) (lf 68725718556749) (lf 3482023)) (node (lf 10773348927599370608644) (lf 1035941177416278150) (lf 15504023779) (lf 3350935)) (node (lf 4228259887) (lf 16040845519) (lf 132507192058063) (lf 3457381)))) (node (node (node (node (lf 9463472261) (lf 3408241) (lf 9463472261) (lf 9463472261)) (lf 62125695688745) (lf 123709085573321) (lf 141303419347121)) (node (node (lf 7674638256168252850312) (lf 1867876) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8254890043) (lf 9076798002144061571222) (lf 1711436586065559612)) (node (node (lf 52231030431771) (lf 131956697071716) (lf 52231030431771) (lf 52231030431771)) (lf 46734412161093) (lf 6510338079) (lf 3293467)) (node (lf 127004935774343) (lf 936859236700815496) (lf 1612349146651181126) (lf 3457353))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (lf 132503030833321) (lf 8855446076609906966672) (lf 2007267)) (node (node (lf 46730922074131) (lf 105564391079976) (lf 46730922074131) (lf 46730922074131)) (lf 68723570810925) (lf 14564368585) (lf 7449862207)) (node (lf 53330676293663) (lf 125908377247941) (lf 1004422578034032798) (lf 3424553)) (node (lf 11879653541) (lf 7315628109) (lf 68727060930637) (lf 3473749))) (node (node (node (lf 40134926082057) (lf 92368640737296) (lf 40134926082057) (lf 40134926082057)) (lf 12550824083) (lf 51132995624981) (lf 2007221)) (node (node (lf 87421443301511) (lf 131953475846196) (lf 87421443301511) (lf 87421443301511)) (lf 4362592287) (lf 16846151899) (lf 3162371)) (node (lf 864779649745617040) (lf 12027736546106405347334) (lf 141302345474209) (lf 3473717)) (node (lf 7315365933) (lf 6375989319) (lf 1080994217999302828) (lf 3440993))) (node (node (node (lf 87420906365063) (lf 109961363914776) (lf 87420906365063) (lf 87420906365063)) (lf 170428463464486) (lf 9003002018649834291348) (lf 1024123)) (node (node (lf 10268893333) (lf 117661971955796) (lf 10268893333) (lf 10268893333)) (lf 35738221944865) (lf 123709890978005) (lf 3178761)) (node (lf 125906229502117) (lf 40136939708425) (lf 55531981545509) (lf 3473729)) (node (lf 7449468967) (lf 1712209) (lf 131957436235982) (lf 3408231))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f7a494c3530909 0x24b6389892b906e 0xbbc497c67f0d89 0x24ce22184869263) (w 0x24d634d862f08c5 0x1bcc37b88430f7e 0xc942c587f50fee 0x18bc36249378b72)) (q (w 0x19c037800e9273 0x24f642087f29277 0x185c2c5893f903e 0x1bf43e2848a9283) (w 0x18f435b49438e1e 0x31c135463d8d76 0x1f1235dc2530d6f 0x251e3cc8945909a))) (q (q (w 0x18d414149498916 0x1be4401876d0b46 0x122c3e587cd0dee 0x1d924a5c3530322) (w 0x253e387894d909a 0x94c07b89518502 0x24c24aac0c712a7 0x210441f49578a3e)) (q (w 0x1a6c4adc7dd12b3 0x16624afc54912bb 0x9fa2c9c5930c7e 0x5d40e582ed0316) (w 0x1b84373872f0e96 0x166600386df0dca 0x16b2047c215011d 0x1b0a4b0c6490ca6)))) (q (q (q (w 0x20404d49638bce 0xd224b2c3af00f6 0x11d423c85cd005e 0x1144331868b0d62) (w 0x25a6054811892cf 0x121c4b5c9450e1d 0xa024b6c05b01f6 0x25c6362896f8c62)) (q (w 0x1bcc37c88510eda 0xeba4b9c7c90f9a 0x121a4bac5330a5a 0x190423b49778c6e) (w 0x193423c447788fe 0xa0223fc6630d62 0x110c232497984a6 0x127c338837692f7))) (q (q (w 0x2134425497d893a 0x3a4c0c83d12ff 0x121a06fc0db01be 0x260e221852512e6) (w 0x127624e86470945 0x11ea251c52f06c6 0x261e06b89858676 0x1a6c4c4c959103d)) (q (w 0x18b4364498b8c1e 0x263e14a88be931b 0x241c48485cd1205 0x1b3c36688e69323) (w 0x265632186b09327 0xbc617882f303a5 0x2352179c5730b3d 0x238a4cbc8d3097e))))) (q (q (q (q (w 0x23c24ccc8e1097e 0x22024cdc4c30996 0x266e4cd887f097e 0x267626584c911e9) (w 0x267443f84c51109 0x1f1442687b8933f 0x26364c6859e9343 0x263a4d1c8410ef5)) (q (w 0x20ec3d3498f8526 0x56c0a788b2934b 0x269e42687da82b7 0x26ae2a689a99096) (w 0x20ae37e882b0c71 0x19ea4d6c6590cf5 0x212c36249af8cba 0x1d724d8c7790dfa))) (q (q (w 0x20ec3a449b3906e 0x200c41287ca936b 0x26e64a68758936f 0x1eea4ddc6330b0d) (w 0x26fe3ee89bd9082 0x12144d3c9a70f89 0x270e1b485b09383 0x1e043f1c7e50fc5)) (q (w 0x268c3ad49c58a9a 0x27263f1854a938f 0x21f24e5c3690941 0x27364c788790522) (w 0x1ef24e7c67f0d81 0x1d8413649d1906e 0x127a4e9c7c10df2 0x18bc36049d58a62)))) (q (q (q (w 0x1dd24ecc48513af 0x1be442a49db9072 0x1bc43ee854e93bb 0xcd423a49df8f76) (w 0x278e33f86c293c3 0x19fc4f2c2e10d89 0x27a6426877893cf 0xc1a38dc83b0e35)) (q (w 0x27ae42586fd0ef2 0x22424f6c94d0ef1 0x132c46949ef852a 0x8040fe827e93e3) (w 0x80619a847683fb 0x9fa4f9c2e1060d 0x10cc2b749f58eca 0x27e6129826c93ef))) (q (q (w 0x1ff44fdc84d1039 0x27fe2e6863c93fb 0x188a500c9ed060d 0x1f643d64247848e) (w 0x280e0e583a70e9e 0x3a502c65f11a5 0xf9c4ec4a0781a2 0xac435a43e387c6)) (q (w 0x1bbc3a843e789d2 0x190425047518396 0x282649c848493b3 0x74a505c6350b0d) (w 0x179c3634a0d8d1a 0xe841e083a2941f 0x284e420875a9423 0x230250ac5d30c79)))))) (q (q (q (q (q (w 0x1f943b04a17852a 0x274c2334a198f82 0x132c25b88f29437 0x1fdc41287be943b) (w 0x28862c38467143f 0x212a511c36b0941 0x27ac36349e993d2 0x277e4ef846893d7)) (q (w 0x18f2512c7e50f81 0x14c424e4a278b6e 0x28ae42687fc9453 0x1a143624a2d8fe2) (w 0x28c631886c4945f 0x119a519c68b09cd 0x1d3c0e54a358c6e 0x27ee4fd884a8e9f))) (q (q (w 0x15a251bc6c70c2a 0x27ec3614a3989b6 0x28f61f986029477 0xeba51fc3cb0c41) (w 0x290e26a8a418792 0x29162b6856f07e2 0x167a523c5e50d8d 0x1ad2524c6fd0ffa)) (q (w 0x24e42434a4b8c86 0x38c06e800e949b 0xdbc1b288f2949f 0x68c0e8826094a3) (w 0xc0a529c2910516 0x26cc4214a5593da 0x295e41b88429367 0x9bc52cc9b30d3d)))) (q (q (q (w 0x281e06b8a0694b7 0x1dec52ec2e10605 0x94c135875b0de2 0xe94011827a94bf) (w 0x11dc28583c305a6 0x114c1d7800f066a 0x195a530c65508a2 0xebc12e8a6389b2)) (q (w 0x11e419d8335001e 0x29865038a6108f6 0xcd41d283c308ed 0x114422983af1276) (w 0x178c31286dc94cb 0xe341d7850314cf 0x11ec23c83350672 0x33c0074a6594ca))) (q (q (w 0x29965328a6981a6 0x1a7a535c0730219 0x1d74379867f1086 0x5ac12982bb04d2) (w 0xa5414988c511ca 0x196c486865f11ae 0x23fc32c891309e6 0x19fc34f4a6d8cba)) (q (w 0x27c081812e94df 0x51c09f88691162 0x38409741038266 0xd0426c850c94e3) (w 0x98432b847b08f2 0x293e07f80dd149e 0x290e23d8a4308f1 0x137c3484a7394d2))))) (q (q (q (q (w 0x260434e4a7583a2 0xd141a08a6694ef 0x39400780d708f6 0x253441e4a67889e) (w 0x113c539849e94f3 0x1bf4425895694f7 0x29e413f4a7d8ef2 0x29e633f82e10d3e)) (q (w 0xa3c46a4a7f8576 0x1a9c32b4a819102 0x3fc06e847904c2 0xa12541c44f14f6) (w 0x1de4542c6fd0eca 0x2a261708a87860e 0x1d94545c2e104fd 0x2a3e3ac8a8d8dfa))) (q (q (w 0x2a461708a5504fd 0x29fa4d1c9a3107d 0x210439e4a9384a6 0x20dc3be4a958eb6) (w 0x138429c4a978e7e 0x2a66097812907e2 0x2a6e32b86a708f1 0x27cc546ca8d0ef1)) (q (w 0x12c1b28a64953b 0xce42ca4a658b52 0x2a863478656953f 0x68c0e681d114c1) (w 0x2a8e28c848494c3 0x2982552c6fd0f8a 0x197425f828b051a 0x2a9e053800e94c3)))) (q (q (q (w 0x204a554c1d10d21 0x204e2fa83a7134a 0x1f345044aab85ca 0x1db437986f910a2) (w 0xb8428c827f0ed2 0x2abe41b87c8955b 0x2ace2428ab190a2 0x2ab4318863713ca)) (q (w 0xb9c1834aad8a32 0x20dc3ce4ab5827e 0xe2455cc7df156f 0x20dc3b44abb8a9a) (w 0x9fc55ec8510ed3 0x17442c4abf8d8a 0x2b0e41a86e49583 0x163c2ca81ed0bc1))) (q (q (w 0xb3e16781d2958b 0x1cfa563c02d0305 0x2b2e4108ac9906e 0x1ea2167c2c9059d) (w 0x2b0e1d380071586 0x2b124aec95d0a8d 0x94c1344acd868a 0x2b4641a87a8959f)) (q (w 0x1e6a569caa50f71 0x27d256ac7bb1082 0x2b5e3cc89f58dfa 0x164256cc5d90b1d) (w 0x18d413f4adb8bb2 0x2b7e129827e95bb 0x1b12570c16b0b0d 0xaa417a4ae39352))))))) (q (q (q (q (q (q (w 0x1e6217ac12f0256 0x1bbc3764ae5929a 0x118c31b827e8ddb 0x118c31985828ddf) (w 0x2b9e37887bb0fe6 0x294c32b84e50d21 0x4b409780af092e 0x1f8c2a34ae98096)) (q (w 0x255c28f8aeb90aa 0x2bbe3f287cc95db 0x1b41d24af18eda 0x2bd6138829695e7) (w 0x195a57bc16b0361 0xbf44974af989c6 0x20f442885490d3e 0x1f2437e86f30fb6))) (q (q (w 0x19fc22184850f8a 0x5ac49b4afb89e6 0x2bf633f869a926f 0x2afa57fc2e115bd) (w 0x1a2c32b4b0185c2 0x147c1778abe9607 0x5ac2c54b058cfe 0x1a6c4ad854e960f)) (q (w 0x27064e0854892b7 0x2c26474832511c1 0xc6a585c65b0cf5 0x27c4314b0d8562) (w 0x1f6c2a481330286 0x110c24287c50dfa 0x1212587c4f311ca 0x271c1814b118886)))) (q (q (q (w 0xaec58ac26b1627 0x23a40638253028a 0x1d9456f4b1791b6 0x153a58cc83d0dfa) (w 0x5144698b1b8826 0x2c6446b88d106d2 0x2c6641f86f10fba 0x16dc2dc8591162d)) (q (w 0x2c5e2798b190d36 0x2c6631481e70c41 0x19ea58ec9a70a91 0xc1a58fc65d0956) (w 0x2c642f14b21845a 0x18a44834b198c42 0x68a591c4bf0726 0x1a72592c2070376))) (q (q (w 0xaec1848b279346 0x2cae15d8a909653 0x2394596c253028a 0x68c146829111ae) (w 0x5ac46b4b2f8312 0x23942c8828b121a 0x6d40d9822d02c6 0xe243d086f90e86)) (q (w 0x24442f0805f0826 0x81c0ce8629118a 0xea41f58b2f039a 0x23fc25f837511e6) (w 0x16a40258189069a 0x19b433d86930b4e 0x17c4a48388965f 0xa0a598c34d0826))))) (q (q (q (q (w 0x94c2458b3395e2 0xd3459bc519166b 0x2cee28c8b309673 0x265e59c8997117a) (w 0x18a459ccb3711bd 0x265c591837507d6 0xd3414581a3040e 0x23b259ec04b0312)) (q (w 0xdd41f58629155a 0x22fa59fc34d1646 0x2cfc55689991662 0x6241a681a3040e) (w 0x2cf4598c5190096 0x16a4336867b165e 0x2cfe3f287a0967b 0x2d0e1c48b418e86))) (q (q (w 0x8b45a2c413036a 0x2ab459a88d0968f 0xa445a5c5191693 0xd345978b3d051a) (w 0x1bec38c4b2f8312 0x212459ec0fd0e33 0x2cbc58f8898969b 0x197444c4b2f8cda)) (q (w 0xe22597c875165e 0x2d0c0d94b4f80be 0x16e431188de9687 0xc942314b518b6e) (w 0x2d5632f889296a7 0x18a43ee83ff0a9d 0x2c5c41f88df0de2 0x2ab41708b178d36)))) (q (q (q (w 0x23445a8867f028a 0xa3414881b90376 0x16a40c4834d16aa 0x2c5a5abc4f30b4e) (w 0x51455682e10b6e 0x6e40dd88d10b22 0x236c33f865b0522 0x169c2d48189069a)) (q (w 0x210a58bcb5709e6 0x1a6c2348b5793a2 0x16442ca85b7063a 0x1bf43b2828296b3) (w 0x2d760c4883d16b7 0x16dc2dc862311d9 0x2d644748b5d0d36 0x16a40c4867f165a))) (q (q (w 0x94c06384f30b4e 0x1a7c317846496bb 0x1be442187c116bf 0x2d863ae87610de6) (w 0xa441468b5d162d 0x72a5aec1bb0372 0x1b94373874b8e96 0x18dc1414b63800e)) (q (w 0x1bcc3b287bd08ca 0x31c41e88430dfa 0x238412388fa96cb 0xc942dc889b06d2) (w 0x110c23485b70b52 0x91e27980c708ca 0x1b9637386e5000d 0x91c373cb5b0f71)))))) (q (q (q (q (q (w 0x1a6c5968253113e 0x19fc279818916ca 0x2d9615886ba848f 0x2c5c5ae865b048d) (w 0x196c5ac4247851a 0x1bcc3de8464962f 0x1a7c13588430c6e 0x196c2c74b5d96c2)) (q (w 0x11a456a838496cf 0x188c10381a296d3 0x2a8c4864b6b8096 0x16dc2dc81630b26) (w 0x210c3b0869b04da 0x1bf437986f90f8a 0x11943dc87bd0f82 0x24325b6c67f09e6))) (q (q (w 0x2dbe2db85b916ce 0x58c0b58b171219 0x1bcc3ae826d16e3 0x110c5b7869b1086) (w 0x2db633f84f316da 0x2b4e2218ad308c9 0xc745b58b6d1221 0x1f0434d84690b6e)) (q (w 0x1d8437986f91086 0x94c5b8826d0eba 0x2b4c2d385a906d2 0x1d76279867f069a) (w 0xc6c34d81331699 0x81c31182970b6e 0x18dc2324b4d841a 0x2dae3ad87bb04da)))) (q (q (q (w 0xc6a5b6c1890365 0x225a5b8c20d040e 0x1cf45b68b7380be 0x1d742798b6b0de2) (w 0x2cbc43a8247018e 0x104c2c9891e96d7 0x1a6c2a7831d0b6e 0x1eec41f87df08d2)) (q (w 0x1c4438986f10de6 0x13cc02f8b4d01fa 0x23a40d18b710266 0x58c0b58b1711ee) (w 0xac415d875d16d6 0x169c2d4804b16ba 0x31c131824709e6 0x1d7633f8b2f10ea))) (q (q (w 0x22425a6c3ff0c41 0x21d459782470eba 0x1a4427280b88ebb 0x9e40c08657001e) (w 0x2bb25b5c1d104e2 0x4c431488a907fe 0x1a441d584e5158a 0x2c0188a530cae)) (q (w 0x81c5b582970306 0x7340e8820f041a 0x2db632d86930346 0x188c31483c50bc5) (w 0x2dde02f8b4696eb 0x2de646488e9123e 0x2de40e6820716e9 0x62446d828b0346))))) (q (q (q (q (w 0x104c2dc895a96f7 0x81c0a28b75119a 0x19fc0d188bf039a 0x256e34988bd0516) (w 0xa2c5beca8b11d9 0x16dc5a885b90c46 0x18cc31b82190b06 0x1fcc3a18463036a)) (q (w 0x1bc437c87650f76 0x1e643cd87a10dfa 0xc944ad805f070e 0x13cc349818916f6) (w 0x73e0e786908df3 0x1a6c2db8b6d0b21 0x13cc41f87f38cfe 0x17841ff862892b7))) (q (q (w 0x165418e83cb070a 0x2db40e682070b22 0x1a4c025834d0346 0x1bc43cd84f300be) (w 0x123c248849312b6 0x150422e867b099a 0x1d741bd834d0df2 0x169c5978875048e)) (q (w 0x2d46336804b0b52 0x22fc5b6c2e10509 0x1d9c5a888bd0516 0x1244249895b0de2) (w 0x19b433d84cd091e 0x11742d381890a82 0x91c3ae86f906f6 0x12c2d48875165e)))) (q (q (q (w 0xd3437c865b069a 0x2cbc12385a90096 0x6ca37cc75d10ea 0x152434d80f30b02) (w 0x1ee43ed883d08c6 0x2a8c3e286fd0e76 0x235c221851915a6 0x22f446d83690cfe)) (q (w 0xd3432f865b140a 0x2442502c4f30312 0x2ab45874b5196de 0xe5c1c98b510a32) (w 0x15041a684cd071e 0x16e447d4b5188ba 0x6245a8836911ee 0x83c145867b0b4e))) (q (q (w 0x68c0e6820716ea 0x1d7437c8a051126 0x21d459782470cda 0x2d462d486930096) (w 0x23ec0a282e11641 0x23125b7c8c111c2 0x51455682e11642 0x239428c8b0e9643)) (q (w 0x14645908910961f 0xe4c58781450a92 0x1f745b78369072e 0x1a6c41f86f10ef6) (w 0x83c1038b7516a2 0x224c14581a3039a 0x12c0c4834d0cfe 0x19ec27986930b52)))))))) (q (q (q (q (q (q (q (w 0x91c3ae86f9140a 0x2d463368875165e 0x22c25bdc05901f5 0x4c45bfc5190a3e) (w 0x1f7405980b70a92 0x14e434886f10cae 0x3c1d58145107e 0x6042f08b0f0d36)) (q (w 0x165431485b704e2 0xe3c1cb83930b1e 0x15041a684cd06ca 0x19fc279845d0d26) (w 0xe3e3de86ee8167 0x16543798767063a 0x2dac17088430de2 0x123c47087f312b6))) (q (q (w 0x2cc1b484910926 0x744107820d040e 0x224c14581a3039a 0x1be4502867b16a2) (w 0x2cbc27982470eba 0x16a402581890cda 0x2ce34988750b4e 0x1bf43798765071d)) (q (w 0x60a123c83d1086 0x17c1c3438f8062 0x234c19288da872f 0x31c15d8b5c8ddf) (w 0x1d7617d82968df3 0x18923f9c7511035 0x153c34d83ff0b6e 0x1bcc3ee884312b7)))) (q (q (q (w 0x13cc3dd87bd0de2 0x1f6c41e895a8f77 0x1d945b647bd89e6 0x68c10387bd0dfa) (w 0x19fc2d4804b0312 0xbec36e8875028a 0x256e05985410d26 0x281618e85950ddd)) (q (w 0x1d9413f863708c6 0x1eec3de82e10dfa 0x256c14681b90376 0x16a40c486770df2) (w 0x13cc1b4867f0b4e 0xbec36e8875028a 0x1eee2a080b30d26 0xc1a4adc3bd0d35))) (q (q (w 0x1ef63bc87bd0432 0x11a2587cb731121 0x24ac39f4b2f8176 0x1bec3a2473f8a9e) (w 0x24ae37d876e8e8b 0x74a5a8c2e115ad 0x1b6446f4b6b833a 0x2e0646d88d10b72)) (q (w 0xe225c1cae11199 0x2e1e02f8b858826 0x1d8a4fcc0c713f1 0x94c3734b898df6) (w 0x1bc43cd83828dcf 0x1a6c46f883f0826 0x23445c086ef0db2 0x11a25c0c4f311a6))))) (q (q (q (q (w 0x31c27981890dce 0x27e2373c67f1702 0x5ac5c5c69b1366 0xa4447d88c10b72) (w 0x1b9c58483250db2 0x2cc33f8b8109e6 0x151a373c875069a 0x2e06379850f0fbe)) (q (w 0x1eec1b486e7113d 0x2d9c2db8b8a8dcf 0x68c0e681830062 0x31c58b81b902c6) (w 0x2e045744b178cfe 0x2bb41c488a90f3a 0x104c02f81d1041e 0xa4446f88bd0346))) (q (q (w 0x234436c8319061e 0x19dc3738b1711a6 0x169c025866d069a 0xda4059869310ea) (w 0x1a6a373c7bb09e6 0x7440d14ae98b6e 0xeac32b869115db 0x3c1a3845704ba)) (q (w 0x12c5b385910062 0x81c04d4b178cb6 0xa2c0d18863041e 0xffc20a80250056) (w 0xc741e58385068e 0x69c22e804b069a 0x20fc378879b00be 0x19fc27985b70d36)))) (q (q (q (w 0x22ac07281309703 0x139456286d912ae 0x83453a86910756 0x1a4c0d181d1041e) (w 0x115c12e86570cb6 0x19b42ca8181001e 0x2e0445f4b8b8cb6 0x7342f086d911c2)) (q (w 0x212c5c583cb0346 0xa3434d883d0dfa 0x21d42d3804b0b6e 0x2cc279869306d2) (w 0x2e0637387bb0cfe 0x2e042c8817b162d 0x11742d3866d0dce 0x1b9e32d869306d2))) (q (q (w 0x6ba58bcab90a9d 0x21c411584150e7e 0x6be0a2805f168e 0x1cfe3188b6104d5) (w 0x1be637c82bb018e 0x2d8634d8b5708c9 0x20f4232862f0d35 0x18dc5b04b818f72)) (q (w 0x18b42c14b8b8c62 0x2e3e36c8894971b 0x1e6a3d4c7a9074d 0xc941c1869b12b2) (w 0x228c44b84130b72 0x19fc1a684f3113e 0x2cc1b487bb171e 0x209441146e78dce)))))) (q (q (q (q (q (w 0xe0a411c7e10f77 0x104c192854f1572 0xe0a5c8c8c9171f 0x2c943144b93864a) (w 0x1d6c4208710972b 0x2e660188346972f 0x18f413a81e90305 0x2d9c01883470792)) (q (w 0x2bd60dc8af49737 0x13a41e1809b035d 0x1e6a0d7c63d0c46 0xe5c5cec58b127a) (w 0x174c48f8325173f 0x8c01481af0b6e 0x6be5bb8163030e 0x25025d0c5d91735))) (q (q (w 0x217c46682310832 0x8c192809b035e 0x61c5bc820f040e 0x1aac1e983c503a6) (w 0x6242db85dd0ba6 0x6be34682fb02c6 0x18845bc8b8f1145 0x25061a684e90786)) (q (w 0x2e3e13a81e90309 0x2e840d789410c7a 0x2bd432b868b075e 0x6241a682fb028a) (w 0x6be32c81b908ba 0xa2c0c281cd0345 0x2e6c44a81858372 0x22fa4a0c1b908ba)))) (q (q (q (w 0x6144748b09173e 0x294a0c2c1b902c6 0x9c457a81830016 0x17641d7868b0cae) (w 0x25042db81ed030a 0x6e4025834d035e 0x19ec24788970cb2 0xda42d385a90cda)) (q (w 0x61632c887506de 0x6ca0d7c22d15ed 0x17c5c287a30e8a 0x250647088bf11da) (w 0x230447d822d1511 0xf3403c809a94a7 0xe0a5cdc0310782 0xffc3a18325167e))) (q (q (w 0x8c014809b0366 0x2e6c5b3818716f2 0x2ddc544822b10e2 0x25040a28a5300be) (w 0x81c448834d02c6 0xebc0d181cd041e 0x12c33686570d16 0x2bd432c836f0b4e)) (q (w 0x61436786cb0372 0x294e43a818906d2 0x225a544cb911181 0x5141a68a8916ee) (w 0x2e3c35c88a309d2 0x115c007803116ce 0x169c0258a530c9a 0x1b2c0dc89410cb2))))) (q (q (q (q (w 0xda40b181850d9e 0x294e1a6818910ea 0x162c544c93d0e79 0x247c02f83250366) (w 0x2e4a5c7c8fb119a 0x2de42098325173a 0x185c37d88289723 0x2dbc11684190f06)) (q (w 0x2e3c5c888c110ca 0x68c10782070136 0x8c01485d9078a 0x115c22a800f075e) (w 0x294c2db86a50cae 0xd340dc8af51282 0x169c02581890cda 0x196443a836f06d2))) (q (q (w 0x61436586cf02c6 0x23845468b6e830b 0x294e01180789283 0x9b2546cb771121) (w 0xbbc4aa4af5818e 0x1ad433c849e971f 0x153c2a684e90a1e 0x2e4632a864f0cb2)) (q (w 0x5145cdc2e112a9 0x224c43a8895173b 0x22525cfc291051a 0x20943cf4ba1828a) (w 0x227a5d2c7151747 0x2e4c1c2831d0b2a 0x1c5437b879f0826 0x1e7e06388928def)))) (q (q (q (w 0x2d4205ac0b504c1 0x2d462098b9304a6 0x27925d3cba501f9 0x212c5458ba98c62) (w 0x15343ed86fd0eca 0x4e45c7484b828a 0x2a3654688949757 0x2a325d6c77d060d)) (q (w 0x2e7c43a834d0312 0x1bde37b80fc951b 0x2ebe02f805b10bd 0x1bde09781530dee) (w 0x2e125d8cb8f114d 0x1bdc5d8805f174e 0x4bc44746f7818e 0x224c37b81330272))) (q (q (w 0xa2c0d1820f041a 0x1b3c33d84910926 0x12c336834d151a 0x61432c88750b4e) (w 0x4bc45646f7973e 0x153a546c1330272 0x16425d9c0fd125a 0xda444b4bb58bb6)) (q (w 0xc7423346f78dee 0x1bec3f34bb78b2a 0x2a2c158876f1722 0x22b237dc2511522) (w 0x234c05a8b8f0262 0x195c37d88e10516 0x188c2e983af0d16 0x83c1068207151a))))))) (q (q (q (q (q (q (w 0xffc0c481a303a2 0x123c32c86cb172a 0x1b2c33d84910926 0x16a4025866d11f6) (w 0x19641b783690b4e 0x28145c788b48edf 0x2ec445e4a05864a 0x17c5028b68951b)) (q (w 0x2dc43cf8133151a 0x139c09884e90d5e 0x19641a6828b016a 0x68c106820f03a2) (w 0x2252357c68b0096 0x195c3578ba10df6 0x174c2e683af0d16 0x228c5ca862307fe))) (q (q (w 0x19b424884930cf2 0xdbc1b485a90312 0x12c0d182070cb2 0x6145cf86f70ede) (w 0x2a2a357c5a710ea 0x1c3c07d4a059462 0xa144a780fa951b 0x2dc6170805f16d3)) (q (w 0x1b2c47688cd028a 0x19b4357867b0d9e 0x1bdc3b786590312 0x1e62357c875173e) (w 0xc941708397150a 0x1b2c5bc88ed119a 0xebc33d8adb0d9e 0x1dbc3578455091e)))) (q (q (q (w 0x19640c28b9f0dee 0x169c0c4866d069a 0x1c420c2c87506de 0x1bde23386af937a) (w 0x1b7e37086df000d 0xa12370cbab1175 0x614452476f85de 0x25143ac41858dce)) (q (w 0x2de641287408dcf 0x25ac2444b918e2a 0x2ec622180f7173f 0x2ee63e689dd0d81) (w 0x1f6a5ddc4431545 0x2ccc2444bbd954a 0x13cc0638ad2977f 0x2bee28c8afa95a7))) (q (q (w 0x2e2457a4bc191a2 0x2f1635780f69787 0x276c4084bc788ca 0xf6c30385f50582) (w 0x1b040ef829b0406 0x151c34f869b125e 0x1bcc3ed883d10a2 0x2a8c3e287c90dfa)) (q (w 0xd3433f851915f6 0x2b4c22184f30b36 0x1ef2408c89b069a 0x1b741708a8b129a) (w 0x22923dec8e50a82 0x204643a81851022 0x1dec378883f14dd 0x1b3c44a49db94ba))))) (q (q (q (q (w 0x1c4a569c81114bb 0x2f263be8afb906e 0x2f2e0c4834d1559 0x14644e04ad395a6) (w 0x614569889a9383 0xd345dd889a95a7 0x235a5e6c7c5030a 0x24445cd8b21051a)) (q (w 0x2c943148145155a 0xd345e686fd0ef2 0x21d42d4804b0312 0x2b4c33d84cd0726) (w 0x61433688110cb2 0x224a1c9c54108ba 0x226c0c48519166a 0x6141c988950516))) (q (q (w 0x2cc44724185869a 0xdd21c9c8e30956 0x2442408c8ff097e 0x294431488c516ee) (w 0x29461a683eb06de 0xffc1d786fb1605 0x241c31486230ba6 0x123c47888c316ee)) (q (w 0x20441b48b1f0926 0x12c0c4834d14a2 0x19ec0c285a70b52 0x21d40a2866d0cb2) (w 0x1bee2408b308927 0x81c0ce83930926 0x19ec0c288750b52 0x1fca249c6590cda)))) (q (q (q (w 0x1b1410185f505b6 0x2e5c13648118d82 0x2c8602581a295a7 0xfac1ba44938926) (w 0x2c8e30286291646 0x1204591834d1671 0x2d2a598c6590cf6 0x624249828d069a)) (q (w 0xda425f88fe8927 0x2d2e0c288989673 0x124c5a584ab1135 0x124e32c866d0cf6) (w 0x19ec5988b231221 0x2d6c3cc4b238cb2 0x2cc6129805f170a 0x2f3646288d711e6))) (q (q (w 0x2f325e7c2530505 0x12ac25f8b23132e 0x265e32c867b069a 0xffc4c8816b1685) (w 0x2cc44838b950c46 0x2cdc59c88f100be 0x2c944cb88c311aa 0x19ec24982910516)) (q (w 0x12c0c4866d069a 0x1a4c0c288750b52 0x146444d44938cb2 0x2ec27484789323) (w 0x2c8e28183ae932f 0x2ce623d84790792 0x11d4591c50b1645 0x2ce4053800f005e)))))) (q (q (q (q (q (w 0xdbc255844f093e 0x264432c804b0cda 0x2ddc47949918a1e 0x2d0e4728911118a) (w 0x2d225bbc60b0a99 0x6241b4889b069a 0x212a5a4c6cf1322 0x225444b88a30826)) (q (w 0x1b3c4c886cb0312 0x21d42498b4b1692 0x19b41b28a609323 0x2ce2530c5a70096) (w 0x19641ba84ab089e 0x2cec3b28b7c9673 0x18dc3ed89410dfa 0x13a45d089c10a92))) (q (q (w 0xd340d38b430a32 0x1e641cb8b6e9283 0x2a8c3e286fd0ef2 0x11e423b8441063a) (w 0x12c50386591282 0xd340c481a71686 0x298459c836f0cf2 0x12c50386cb0d9e)) (q (w 0x21d42498b4b1322 0x2d0c28c884a8dfb 0x230459c841306de 0xd3445f88cd14c2) (w 0xa340258a070312 0x1b2c5a589910dfa 0x124e43a84930d9e 0x165237ec28d1121)))) (q (q (q (w 0x18dc244484b868a 0x124c14582d29283 0x299a4c8c1d1039a 0x1f7c074854f07fe) (w 0x1c4c32b86f304ba 0x2e841d780fb09b2 0xa2c02f84e90792 0x225c23c847b093e)) (q (w 0x2c7c255844f1486 0x16a42a0866d06de 0x197c24988750b4e 0x73437e804b140e) (w 0x2942379ca61040e 0x62433c83930df6 0x12c1ba81850b52 0xc4007439390ea))) (q (q (w 0x1954229827b0df7 0xe4c503847908ee 0x81c146804b0cbe 0x1434379899114c2) (w 0xeb41d485410926 0x12c53086f306ea 0x2f2407d43938516 0x1c4e02f80fa8de7)) (q (w 0x12c14683930345 0x264628c85488727 0x6160c283931131 0x6ca1c9c0c301f9) (w 0x295456f49c182d6 0x224459888a29487 0xd3444a82910db2 0x2cb44524a518312))))) (q (q (q (q (w 0xda444b818914a2 0x226a528c49310ea 0xd340c48a51166e 0x9ac318869e94a3) (w 0x1bc6378875b107e 0x146424589a70a99 0x269e5d280fa907f 0x29561f884df0a71)) (q (w 0x2312530cb0f01f5 0x29444494a678a32 0x2cc4524185830a 0x1f9a059c493030a) (w 0x6162a480bb167a 0x224a249c7db1321 0x2c3e0598a51851e 0x162a596c0b708b5))) (q (q (w 0x2292598c7e50ff2 0x1745a34b398cb2 0x287448888e510d2 0x1cf44e04b3b918a) (w 0xac4134875b1082 0xeac26a85df0d72 0x4a4086853b009a 0x94413080b50156)) (q (w 0x15ec13181890cae 0x18242c5475b82d6 0x1d0c3fc86c115ee 0x1e8441b87e510a2) (w 0x23b42098b930f3a 0x5ac2bd88e11612 0x2c061298b009687 0x1d6c33e8b439686)))) (q (q (q (w 0x1d6e28785410312 0x2b6c5a4c38f0b1d 0x2df658088e89697 0x16525a5c5d91695) (w 0x9840058183068e 0x2d2c1d7868b0cae 0x4340558260972b 0x2d1c33e804d0cae)) (q (w 0x23dc474891f16fa 0x125424c875b172a 0x98c1a681890a1e 0x83410781d1039a) (w 0x10ea24ac04b0346 0x21b404f8097078e 0x247c5a3804d00ba 0xf1e2a088f711d2))) (q (q (w 0x2e543adc455075d 0x147c4474b479696 0x98432b867d1686 0x6244be80e101ba) (w 0x1dac57f497d84c6 0x1d060d78741104a 0x213431687f11705 0xc9428f87651602)) (q (w 0x1d0447d88b915fe 0xbbc56b8b929697 0x23b4455841304a6 0x125c0978b4b11c2) (w 0xf1c106849512fa 0x7340e88a83168e 0x2c940d1820f04c6 0xa4c0c4834d0096))))))))) (q (q (q (q (q (q (q (q (w 0x12dc14a867b0d96 0x25f63a088a2892b 0xb8457f822d1401 0x25f6099897d123e) (w 0xa4c0c48495112a 0x19ec5418b470d96 0x12c0d181cd03a2 0x125613184b7052a)) (q (w 0x1d94500c84d0e75 0x238c3a089068ecb 0xa4c0c484951206 0x19ec5418b470d96) (w 0x12c0d181cd03a2 0x125613184b7052a 0x22fc4668b511191 0x2d1c24a88c3142e))) (q (q (w 0x68c0e681d11506 0x19ec14a82930d96 0x19b40c484b706de 0x2cc2d3804b069a) (w 0x226a24acb0f04c6 0x18a23a0c4951796 0x4cc41f4a178d96 0x274035807a907f)) (q (w 0xea41a6883f013e 0x2d1241fc3f507d6 0x20fc431805d045e 0x239447088ed0826) (w 0xdd41a681890d9e 0x69c0d18207039a 0xbbc4c1483f8096 0x238c09788ab1307)))) (q (q (q (w 0x130c084810511ca 0x285c41f867b0526 0x69c0d18207041a 0xdd41fa83eb07e2) (w 0x19b43a0898f0096 0x125624a80b30b52 0xd3455683691135 0xa4c44a8189092a)) (q (w 0x2dc32b44958166 0x125445247418236 0x94c58244959672 0x285e5808894907f) (w 0x72a541cb1304d1 0x17d23a4c83b0e92 0x13cc44c47f38fe6 0x2c4e2dc869a95af))) (q (q (w 0x2d43488b2d0cad 0xaa654c812b0552 0xaa4099814f0f79 0xdd412983ad07ea) (w 0x12c0c484b70996 0x117413186930a82 0x1a4c12987bc829f 0x115422b811a8553)) (q (w 0x4c409982a9093e 0x744107820d025e 0x53c14a82930346 0x22aa0a7c04b0312) (w 0x53c129829314fe 0x19b40c4850f0a32 0x19dc05985a90b4e 0x53e24a84f30cfe))))) (q (q (q (q (w 0x285a154cb011155 0x1ef633f81890526 0xadc1ed82030fe5 0x1b0449781df0c0e) (w 0x214434d869f0a8e 0x213441b883d0fb6 0x19fc5dd87c50f92 0x53c3de47c989e6)) (q (w 0x1d020a7c4950166 0x139457c47418d22 0x4c405a84e58e82 0x744107820d0e83) (w 0xa5414981a30552 0x1ef6131804b0312 0x29ec1498b0111c5 0x238a50bc189096e))) (q (q (w 0x29cc47f8293155a 0x14e41ba84dd0996 0x12c1a68189142e 0x19b43de83f10a82) (w 0x19dc34980b30b4e 0x1ef60a784950cfe 0x22c250bc36f14f5 0x83c1068a170e82)) (q (w 0x130c14a81a303a2 0x2cc2d3804b0cda 0x2a423a0c4950d26 0x83415d812f0266) (w 0x68c4718253041e 0x1d0445782950526 0x53c3de850f0a32 0x1254059804b0312)))) (q (q (q (w 0x23fa0a7c67704c6 0x62445780e1166e 0x13a434d4741869a 0x21341a2883d08ee) (w 0x122c15487c501be 0x19fc1a681890a32 0x40c1298b2a81bf 0x16dc2f180df11ca)) (q (w 0xdd41d483eb0c4a 0x12c59286930312 0x113c52740df81fe 0x83c1068a6501be) (w 0x68c36e81cd03a2 0x130c14a8293164a 0x16a42d3804b0cda 0x125434980b30a82))) (q (q (w 0x37e0a7867704c6 0x139207fca931155 0x3fc06d812d04c2 0x68c0e8820f041a) (w 0x62414a82930202 0x195a07fc2630d26 0x1f22081c2ad0556 0x13cc07f42a98a32)) (q (w 0x12c33680df0e82 0x19dc24a80b30b4e 0xa5457640df829e 0x137406d865704c2) (w 0xfc452a85390a7a 0x53c06f804b0932 0x2cc2a085a70cda 0x20fa06dc67704c6)))))) (q (q (q (q (q (w 0x36e06d84950312 0x37e2e082bf0d39 0x1f5a07fca750cad 0x12220a7c3a7134a) (w 0x137614382ad95e2 0x2c4a06dc0db161d 0x74416944e5908e 0xa540d142d3839a)) (q (w 0x26ba29ec0b30096 0x2e642c845a78986 0x1d062d388988cef 0x2cec3dec2a91781) (w 0xa4c084810b013e 0xfac31484b7051e 0x166c25b84cb06ea 0x24dc476410b869a))) (q (q (w 0x1f2646888e911c2 0x2d0c5a5850f14e1 0x1a6a1e3c97d078e 0x1bbc17085b9048e) (w 0x1f241e388df11b6 0x22f2123c67f09e6 0xdbc123898f1526 0x2dd43de8a6d06d2)) (q (w 0x19ec14782930cb6 0xd342cd81890216 0x1d04279820f0d26 0x81c0ce804b041a) (w 0x2cc06d853d039a 0x2ce24a866d0b52 0x164206dc9b904d5 0x2d5c231410b8796)))) (q (q (q (w 0x91e19286a3033b 0xe921e3cacb0369 0x113c23d44958046 0x16a642687f08a7b) (w 0x1d0629282e70d89 0x9b43dec6350b09 0x20dc3b187f50f93 0x1d8e42488430f0a)) (q (w 0x162c31a846104d9 0x1d643f8869b0b0a 0x1f5e2dc816b107a 0x133249bc2e116d1) (w 0x6d24bec36f06ca 0x28ec308498f80be 0x285e2f386c0934b 0x1cd251dc83710a1))) (q (q (w 0x24ba4dac1cb136a 0x16c24eec71713ba 0xe2a527c66d0aee 0x295c3fa4a5595aa) (w 0x29962c5869d14af 0x126a536c52f0935 0x1282538c4550a56 0x18b434d4a7388ae)) (q (w 0x119253fc58314f7 0x2192549c9331342 0x2012565c05f00b2 0x2c242334aed8fca) (w 0x1e8657687a095f3 0x280a576c3f30c01 0x168a580c5f10be6 0x27f42cf4b0f8c66))))) (q (q (q (q (w 0x251c1c349fd8c22 0x2cb641b88209657 0x25ec59bc9a10911 0x24c259dc44306a6) (w 0x18dc2464b438a4a 0xa1e3b587cb050e 0x18d43f288050b45 0x179c2cf448d8f9a)) (q (w 0x122424684dc8f9b 0xbbc2928286891b 0x1424214856e850f 0x1fd641b87f489bb) (w 0x1aca50fca1f0b05 0x28ec4004b458b6e 0x200e41288029477 0xdec22186ef08cd))) (q (q (w 0x2d1e212856c8ddf 0x15b25a5c5310ad9 0x1ff25a8c4250a5e 0x16e434e47fd9402) (w 0xc942dc8a649403 0x2df61c0858a94cb 0x1a823e0cb310f81 0x1fda598c58b14ae)) (q (w 0x2cb43ce47f7904a 0x105c1c586170f3b 0xd342d84b2d80ba 0x2c3c2444b838312) (w 0x2e4e02381a2961f 0x243a5cac5cd0d65 0x1f125e0c9050886 0xc9424485870b52)))) (q (q (q (w 0x16c22d4c57306a6 0x35423d47c58082 0x1a6c4c486169793 0x2f2e18e838a9313) (w 0x18a25e6c3c50add 0x1bb40034bd18866 0x262633f89888ddb 0x16825e9c3530919)) (q (w 0xdb41d14bd58ae6 0x8b4115887097af 0x1e0e3c2878297b3 0x2f6e1a985730b45) (w 0x222a5eec67d0d65 0x241a42cc859045e 0x21925efc867045e 0x3aa432c8fb045e))) (q (q (w 0x2002075c0ef001a 0x141c23c40ef906e 0x2f8628785689003 0xb1e16682c703a5) (w 0x2a4a5f1c5770b55 0x8bc4764a938886 0x1ca25f3c86317cb 0x29dc49747298f0a)) (q (w 0x1f063e084628f0b 0x1d0253bc4e917c1 0x2b443c447418cfe 0x1ad2568c331074e) (w 0xc944904be9941a 0x7ac0c34beb91fa 0xfec04741878052 0x128e25684a2811f))))))) (q (q (q (q (q (q (w 0x2d258fc66f163d 0x198456d40b58556 0x2a7e3338a9e8557 0x212a56dc6611769) (w 0x19ac5e4484b8cce 0xf8e29183e2976b 0x2a6a566c6671599 0x8bc5964a9b8cc6)) (q (w 0x1bae3758006965b 0x1a371c6e3000d 0x1bd400e40078dd2 0x1ba638380a4803b) (w 0x72a052c7090149 0x1d340e546f58e8e 0x8163a982048397 0xa82383c7710541))) (q (q (w 0x1e941d342a18ee6 0x1d1e3d383a68e13 0xe9a3a6c7ab074d 0x1ebc1d347538f5a) (w 0xfa63d883e8874f 0x15d23b8c7eb0ae9 0x1fa42ba47738fde 0x15d63f685748f4b)) (q (w 0x18e23d3c82d0c71 0x20cc31c47ab905e 0x18e641886388f5b 0x1ba2391c84d0e45) (w 0x213438346e9909a 0xfa642683e88e0f 0xa82052c8410149 0x21043d342a19082)))) (q (q (q (w 0x76412801c8f4f 0x1eaa102c8250409 0x1f9438b47ab906e 0x1c9e3f287268e2f) (w 0x1c2237ac8390de9 0x20ec37147099072 0x1d1e41d87468dc7 0x1cc23d2c83b0f49)) (q (w 0x20d439b4731906a 0x1e2641a87888e6f 0x1dc23c9c8350f25 0x205c3c54771906a) (w 0x1e40b80068f17 0x1d320e5c8170395 0x1f64380474d902e 0x1c163ec87048e03))) (q (q (w 0x1cb238fc7d90e3d 0x1f643c6472d8fb2 0x1e563ec87948f1b 0x1baa3d7c7d90f69) (w 0x1f643a946eb8fb2 0x1c863bb87208ea7 0x25923bbc3ab12cd 0x5ac3e447b18012)) (q (w 0x5ac50582688f6b 0x1f6619d800e8f93 0xaec45247e588a6 0x95c12a8b628fd3) (w 0x1fb619c83a48fd7 0x24f43e447ef8866 0x24f42c247c99426 0x1fd43de8268902f))))) (q (q (q (q (w 0x1a7442488431712 0xa023dec16b0b72 0x24ac140482585be 0x1ad2417c857105b) (w 0x1934418c5df03de 0x198c23c84770796 0x25e2419c50708fe 0x10cc1d1483585de)) (q (w 0x7641de8a02906f 0x1b9241cc5850b0e 0x121c245844b06aa 0x237c2f388dc9077) (w 0x209612988249083 0x1ac2426c2bb1125 0xc742c148319062 0x25964b9893291bf))) (q (q (w 0x1d7c4b3c7f70b09 0x1ef41348a0b8c5a 0x1ef431885b902d6 0x2f260a28b1a8f7b) (w 0xcba5f6c215012d 0x1c240b68bef8f0e 0x104c20285850b06 0x18b434084f309ea)) (q (w 0x1eec50086a30c2e 0x1dec3bf893d12b2 0x1a8e11685b90612 0x24f44ac8a7b0b09) (w 0x111c2228ac294f7 0x2fce209838a97e3 0x3f45fac6af08d1 0x2c5e58b838a97ef)))) (q (q (q (w 0x284c4de8a3504d5 0x1ad40f38a0c946b 0x1cfc5ae4bf98c7a 0x6340c98b628e7f) (w 0x90411c81d28327 0x9060b3874e8473 0xe9a5aec513145d 0x1282202c405081e)) (q (w 0x6b41424bfb8c9a 0x2f525ffc0f917fb 0x14542a44c018322 0x300e12c8b628a2b) (w 0x301630a86bf0a99 0xb1637a87750589 0x3012603c71901f5 0x301660387e71052))) (q (q (w 0x172e3a9880d0b95 0x3da604cbf108c5 0x13c3764c0b817e 0x302c07d8c0d80aa) (w 0x13c428e83a6981f 0x3046202854f0a9a 0x26a42a44c13981e 0x13ac2898b5d182b)) (q (w 0x16ec2f683a6982f 0x1f843dd86170c2a 0x30666078c13080a 0x62c3a882590501) (w 0x306e0db81b502ce 0x306a60ec25b0501 0x2de4606cc1d181a 0x2bec4a687df1822)))))) (q (q (q (q (q (w 0x305c60c870f0e2a 0x13ac28985489823 0x307e2748a269837 0x119228ac4eb0a29) (w 0x1f6c4de897f1272 0xa02610c5490fba 0x2bec60c4c238c6e 0xb841838c170efa)) (q (w 0x3096072800e9833 0x1c3864c2781ce 0x1c243e884fc800f 0x30ae17088949853) (w 0x168a616c0d7001d 0x30c62b98c2f8322 0x30ce177851f0d8d 0x303261acc0d074d))) (q (q (w 0x25c261bc92b0e8a 0x278261cc49b0a1e 0x35c23c4c3b8a16 0x14dc29a83ae987b) (w 0x1f362b987cc987f 0xe2c0db85810c2d 0x9fa620c05f0826 0xda44504c438c62)) (q (w 0x17c192838a988b 0x31260c78282988f 0xa04062818f1805 0x2ffe60e8bff050a) (w 0x1b12601c40f0a9d 0x13c07d42eb85d6 0x311662288969897 0x30ca5fecbfd01f5)))) (q (q (q (w 0x2ffa626c51f16ee 0x25fc3874bff85de 0x24ac4bf8970989f 0x153a4b8c7e70fb6) (w 0x19fc5004c5189e6 0x1bd43ba82c098a7 0x31405f86e48583 0x288e0738a2298ab)) (q (w 0x1a7a62bc5370939 0x19ac4c34c598d06 0x316e2dc8afc930f 0x1b0a62ec6710935) (w 0x312a62fc1f703f2 0x1d1c3d94c618e32 0x1c2440485c88e8f 0x7d46218c5e98c7))) (q (q (w 0x1bd43aa4c6583ee 0x162a634c23518cf 0xda424d4c6b8032 0x7642e44c6d8ce2) (w 0x31be1b183ae8b93 0x6419786ed0f1d 0x113c254849e8033 0x1b7c3aa823498e3)) (q (w 0x7dc0fa8284846b 0x170c1958ae68eab 0x31ce15a8c5895cf 0x29fe2e183b314fd) (w 0x2f52003c0070199 0x3f263ac1f903ea 0x167a63bc055018a 0xcba63cc3df07ca))))) (q (q (q (q (w 0x1c3c780fd00be 0x18d4140478f8dda 0x31f62b9858298f7 0xbc2635c16d18d5) (w 0x193c35a4c7f8baa 0x1a1c3624c8184f6 0x62642c2db1907 0xefc2c1401988c2)) (q (w 0x32063328c80990f 0x1612644c3690b55 0x16dc3584c8b8ae2 0x15341ed86c0991b) (w 0xb6c1814c8f8a3a 0x2e365c6869c9923 0x1532649c4010711 0xb641814c9587ba))) (q (q (w 0x5c0d942d9856a 0x5b402a81b6992f 0x113c25489ca9933 0x327638b80f69937) (w 0x323a64fcc2d11c5 0x58c2c54ca18c5a 0x329634386c29947 0x329e1d983b71269)) (q (w 0xedc3a9880d0b8d 0x312c6058b629953 0x1e0c38c82d918ee 0x280a655c2230436) (w 0x14546398ca707b2 0x1f9c424854f0a92 0x88c10d8cab0f86 0x16dc315451589e6)))) (q (q (q (w 0xaf45b14ca78d36 0x31dc6258c0b05c6 0x1c64183830905b2 0x13cc2a487e70f06) (w 0xc6c63f862a85b3 0x302e15a8c9085c7 0x31fe10d82230e9d 0x1534648cab90715)) (q (w 0x31cc4d18c0a9957 0xc1c54b81b49347 0x1a7c6038848952f 0x62c16e8a96995b) (w 0xb5c3798302995f 0x31fc61b4cb1856a 0xe9c1c587a31962 0xb8428e85430ea6))) (q (q (w 0x150e02f84ed09ea 0x5b402a8c6b0039 0x153c37283b30772 0x1fd43f18c1d1896) (w 0x2114423892b0e32 0x170c34d88491086 0x86c111874b1406 0x30342e183a6803b)) (q (w 0x25344ac8ac90d36 0xc1c3bc877b0efa 0x19fc28e8513003a 0xc0a00ec9a305c2) (w 0x321450143b98f06 0x303622284629347 0x30a442b8719181d 0x88c10d89a3074e)))))))) (q (q (q (q (q (q (q (w 0x25345648c349347 0x1c0e381807c986b 0xa02642c6eb18fd 0x2ea64a6897f1752) (w 0x6d2658c3070ef2 0x2a240d94cb38ffa 0x32d62b981910b0e 0x17d265bc1910365)) (q (w 0x1f436487051032 0xe40c8818b0c62 0x25fc091876f0502 0x3ec3878723129a) (w 0x1a2c1d7403985de 0x1c1652b858280fb 0x32e62e183b30d36 0x28ac14286bf1801))) (q (q (w 0x64407d870f129a 0x92c0a9831a9977 0x10dc0a982e2997b 0x168a0a9c6d30496) (w 0x6442b98c0107c2 0x12a42278c6c85c7 0x32fe2f286c098db 0x1e5c1ae4cc18c52)) (q (w 0x28ac60782e30b46 0x15cc3f387db0e32 0x49c04d435d8322 0x253c3b741278142) (w 0x8440e94cc381f6 0x192c34685b10b56 0x331631e86b50baa 0xd763f38c6106b9)))) (q (q (q (w 0xeba663c3690745 0x332e2108cc98856 0x33363b78abd12ad 0x14ec05d84d508f1) (w 0x16cc38c85f701ea 0x33344ab818910ae 0x145416c4ccf8a82 0xd2228ac51f05b3)) (q (w 0x334623c847b0792 0x1432669c00b01a2 0x1a343594cd5875a 0xc1c0d6876e99af) (w 0x24ba66cc7831256 0xb8400e8c15982a 0x253c60e4cdb89e6 0xe9c3728c0f19bb))) (q (q (w 0x30746424c0f8f52 0x1e0c4958c0b060e 0x3216170892f10ae 0x145636585151241) (w 0x127c24d804901d1 0x197c22784ab19a6 0xc741c34cdf8cde 0x35c5d1847b19c3)) (q (w 0xd3407d800f0e2a 0x334c24f849b01ce 0x19bc32f844f0956 0xaf42e28b3099c7) (w 0x290423d4b3182ce 0x323c41c4a4188f2 0x18d412c818b0352 0xa145ae83070c62))))) (q (q (q (q (w 0x1c4449e82e10502 0x1df4387897f129a 0x339607d8afb0fbe 0x337c6728ce311ed) (w 0x24ac4034ce581e2 0x3074625878e99cf 0x1cec3a1894d0e2e 0x2c9e59383028e87)) (q (w 0x33a628e85130ea5 0x1b146428c6110ad 0xad463f8ce918c3 0x6d40d98581164e) (w 0x19fc19483210e86 0x150c00e474385c2 0x1b146038856803b 0xb8433f8743003a))) (q (q (w 0x1b0c55e8c1c8a87 0x20641d385f50dda 0x3214674851d0a26 0x19fc17083290642) (w 0x162c34c854899d7 0x1e0c49e87e30606 0x215c427885502da 0x33ac00e86c5190a)) (q (w 0xb842a1818b031e 0x5b463045438cfe 0x6443a18cb5003a 0x76170867f0a86) (w 0x1ea22a1c21b195d 0x3ea3a1c51d0a26 0x1e3a630c6e519ba 0x215c4958719183a)))) (q (q (q (w 0xf842008aba8f1f 0x1e3c5ae86c70f52 0xca41908c610e86 0x329463f478f85c2) (w 0x1e8c3cc8c3712fe 0x1e4c2fa8361072e 0x33a43a183a71032 0x30de289851d05c2)) (q (w 0x1024630c9a70715 0x1e3c0c88543186e 0xb12642c937031e 0x17542fc81d30532) (w 0x75c10c862b0c52 0x152214cc303060e 0x1f8c5ae8c299852 0xa643bc878112fe))) (q (q (w 0x32ac1ff84010812 0x63c482878f190a 0x1b2c2a189370322 0x240c170801d1212) (w 0x18141318ce511e2 0x32be6718cde990b 0x3c464288e111c6 0x32540914c8596e6)) (q (w 0x1c3c57d87230fbe 0x8ac5d647df81f6 0x1f7c07d803915f6 0xe9c3408b308fbf) (w 0x31437586ed0e9e 0x2fdc2008409017e 0x2cc619284f3162e 0x2cc415a86831959)))))) (q (q (q (q (q (w 0x1cea598c54309e6 0x59c0db49f593ea 0x1e443ca874918fe 0x311c1c3840106c2) (w 0x3ec38a8b791746 0x62c0c8832505ae 0x10044d14791831e 0xc942788c371956)) (q (w 0x31460749a39662 0x2c5c5fb84010812 0x100461a4b31982e 0xc1c65587790efa) (w 0x2cc427889a3186e 0xe5a4d1c325182e 0x18144d14b319746 0x1e440c7818b0322))) (q (q (w 0x225444f8897126e 0x2eb65b98c850f23 0x11d423d84e90309 0xe1a0c2c44f0956) (w 0x1c542508ba3069a 0x28125fbc0fd01ce 0x11e2502c94d12fe 0x30a261ac44f0956)) (q (w 0x25fc3f08b5d125e 0x1b1a614c7991746 0x3ec38c85f510ae 0x20561b08793102a) (w 0x102440a8c29072d 0xc7440accab0802 0x181432f8185112e 0x25fc5234c298a1e)))) (q (q (q (w 0xa6424887790b66 0x32ac36583ff0cf6 0x241400e878f1212 0x197c1318c2911e2) (w 0x6240c5818f0cde 0x143c49b819105c2 0x2774490401d8c0a 0x19ec05d86cb01fa)) (q (w 0x14dc22784ab1482 0x7445a89030a6a 0x1814337865f0fbe 0x327a00ec2e10a1e) (w 0x14dc52080bb17ee 0x100401c88ab0a6a 0x61418e8cab082a 0x334c470850f0cde))) (q (q (w 0x197c471844f0956 0x2eb45b98605003a 0x168a00ecb730f22 0xe62b981911966) (w 0x2e8c5c38ce31171 0x126c1a680fb0e2a 0xa66337844f0956 0x2dba3c7cb9101f5)) (q (w 0x1e465b981a70de6 0x2da249bc0f1195d 0xb844d189dd8322 0x268c0c78b689347) (w 0x241c4d1c54305c2 0xa6249bc91f126e 0x4760788cdf023a 0x2b2455b87bb1881))))) (q (q (q (q (w 0x240c4f9877d0efe 0x11845e44299845a 0x2adc3f180fd0716 0x104c3be878115f6) (w 0x24dc116829913e6 0x104c6304299823a 0xa6447688e31612 0x743c88b73023a)) (q (w 0x20540c88a04823b 0x3c07e80330e1e 0xebc52083410176 0x1f7c45c85350a6e) (w 0x150c0c2831d05c2 0x113c2558cd30a1e 0x23b44d1865f120e 0x743c88b73123e))) (q (q (w 0x301c3f34185823a 0x61420982998a9a 0x2dcc3c8811d0a1e 0xfac21d401d803a) (w 0x15242788c0e823b 0x13cc2a441859836 0xd7465d85488a87 0x90c11d81d286bb)) (q (w 0x76145801c8f23 0x2e8240acc910a8d 0x7600e89378516 0xf7420d87af0e9d) (w 0x152c12c85c30b8a 0x1f8c14081230d36 0x2154495872912b2 0x24c40c58857109e)))) (q (q (q (w 0xbbc28f867f199a 0x33646678c6c87bb 0x64442b88a1188a 0x22544528ccd1262) (w 0xbbc227851f06f6 0x12cc337865f0837 0x15c434c88de8e53 0xda42d883030736)) (q (w 0x24143c1893d112a 0x64442b884f09e6 0x333449883dd0312 0xf76177851f06f6) (w 0x201c492834d1861 0x13466c8cc70746 0x18141ee88ef0fbe 0x240a1eec2ef0a3e))) (q (q (w 0x21ca28ac8e90a2a 0x10dc431886705b2 0x147c394851507ba 0x223c259866f0d96) (w 0x311461c42d9803a 0x1de42f3894d12fe 0xb7c116830713d6 0x113c28f88951146)) (q (w 0xf76259837b0cde 0x6142a683db1865 0x13c66c87e710ae 0x147c48387df00aa) (w 0x8b4658418585de 0x616177851f030a 0x305c6268c4f1825 0x1c645ff472985de))))))) (q (q (q (q (q (w 0x89c39487e71256 0x30444744729843e 0x61447188ed0e52 0xb641ee818585de) (w 0xa0216cc01d111e 0x261a1eec779129a 0x14dc24d4729889e 0xcd463747af86c6)) (q (w 0x11ec63884a109c2 0x97406880e50172 0x1941d149a3889e 0x28441a583a080cb) (w 0x268c394800e96df 0x288c32f866f0966 0x268e33784b3089e 0x68a5b9c2e11751))) (q (q (w 0x2ea62d885ab0422 0x226444f8cdb1149 0x8b46084bad912a 0x225444f82e11146) (w 0x268c5d686cb1132 0x2fde4df8468975b 0xb6600e8bad05b1 0x10fe1d18a11087d)) (q (w 0x19bc32f841b111d 0xe8a20dc6cb0966 0x10fe24d843f07da 0x97406885791535) (w 0x1dc21f8369001e 0x10fa54dc44f0e52 0x2a6c1b584a1007a 0x3c4227841b0dba)))) (q (q (q (w 0x12cc33781a70a82 0x1dc5b7441b8122 0xe8c012839a887f 0x115429d84211537) (w 0x2c07484a1093a 0x147c3ef4bad887e 0x22d23efc8b705be 0xe43ef45158a2a)) (q (w 0x333201cc0590456 0x22ac47788eb0322 0xe61a683690072 0x10843efc34b0735) (w 0x127422a853b0752 0x245b7803d0942 0x1b2c28a8039175a 0x69c2a080f10c0a))) (q (q (w 0xe604884b30cde 0x22e4457822b1831 0xe40c288ab116a 0xe616c801d0836) (w 0x2a5a0c2c2e11961 0x1456170841b8322 0x30fc1d784550935 0x10fc54d84210856)) (q (w 0x24604881a701e2 0x281449781911249 0xb84183877912fe 0x13cc1ae443f8456) (w 0x23a447788e311d6 0x143c2d8843f06bb 0x2dbc24e8651007e 0x24400480e71446))))) (q (q (q (q (w 0xc1a048c05906f6 0x2816170843f8de6 0xda41ae80590456 0xdec33786cb0122) (w 0x2f92048c0590966 0x106414c435d8456 0x164502429980b2 0x30146084a0586ba)) (q (w 0x23a447188ed0832 0x244502835d00b2 0x7416c80391346 0xb9c28f89ea8073) (w 0xb660c88a868123 0x119220cc0d108f5 0x2d124d1c549137e 0xe433d4a058562))) (q (q (w 0x74259866f0cbe 0xe626c8690803b 0x1b02511c457001d 0x2eb62a48b459352) (w 0x226c49b828b0039 0x24de1f78600803b 0x15325f2c79706c1 0x2ffe200838307be)) (q (w 0x301619085c30b05 0xd22607c34d0935 0x1441b04c118796 0x15321b0c38b0706) (w 0x28942314c1398f2 0x65c13f4c198ff2 0x6641414c2985ba 0x167a618c74f0dd6)))) (q (q (w 0x304e60983db07ae 0x7e04f801f0139 0xeba61bc2bb0d39 0x31062828c3989fe) (w 0x1241f8849906e9 0x313620f856c8933 0x19fc4c54c4f8a66 0x1e9c427498b8bce)) (w 0xbdc0e882f898e3 0x9c1e8807a85ef 0x9e04c809f03ca 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,3099287203109908037636),(12,28110329535436439895031814),(14,8412530502476195242009),(15,7674638256168252850309),(19,66800826099900788803485832),(28,138555311235258),(50,7969930299079226695815),(62,139105066926284),(71,131401304367238),(72,4058720581117305683999),(82,15384953880132746117139),(89,127006949040225),(90,12081062043),(109,1400652473018236948),(111,14020088513050473570349),(117,117658348617879),(119,3449191),(127,623996137740767002339090776239),(129,9076897086833086128283),(133,9003042556543501901988),(142,8855446076609772716231),(147,62870636590030026458628232),(167,192970331111500),(169,76473450326598463895363729),(173,869283249036984350),(194,51681408974880),(195,125355601207437),(201,31131979875570177766735876),(206,1715922041267961924),(215,89464680070542517336350758),(229,220455974060076),(231,138555311210669),(254,170427658133519),(256,8117540287063462060180),(258,128452426897000134244352014),(282,2271788346745054205059548183576580),(284,106115355779217),(288,14905424107008606674981),(291,309517654545131344502293340220),(323,1909574075458830367),(332,34155733495824480947347473),(336,126035017979635242799349786),(340,37782695435645196773670965),(341,1139536614974398628),(342,170979897262150),(352,2361457992901419450412),(354,4575067281746565644332),(355,139101174472878),(359,139100905971886),(361,138551351550127),(364,3800322047248028737568),(369,1612345298226110505),(373,1720442134173540383),(376,106115691282591),(377,1612349146651205702),(378,67102467322050530428240014),(379,12886466718),(430,1080969466973855761),(432,6653437517734143567478510691319833),(455,887308094182588581),(457,10330415389651463372805),(459,12101392913613734617113),(467,224306412503116),(476,1950094376940568608),(483,1661854653530554376),(494,21542453298),(497,1720563079982997519),(499,9445872513900343959613),(500,124825649582289029129879566),(514,1837530776884428881),(524,73752444949314404689027219),(525,31132238211055851418157064),(543,2398355979149565435912),(571,990910679573102740),(575,77380587570808037050065044),(582,3800421137436423733286),(585,1855536378965319712),(586,7969930299079092641925),(588,122608969900183),(590,999917878962077846),(593,1013428127551529110),(622,77380587521266241387438240),(626,15790975944126590918748),(650,3800322039550977507336),(670,9002984003701568995476),(673,12987070831177568526368),(698,222108194734179),(713,129757741613220),(716,6287794582671144164476847489335300),(723,140753998880921),(724,31133566489239492907048996),(740,13429788193594314162225),(741,37480722248671019093557292),(796,1927607717301207090),(798,1153060608667254972),(827,604186074244249553108765049029),(849,309519165702428369790305640480),(855,2793753),(859,11363577188362316300313),(861,1387155418501259289),(879,213856219611140),(880,76168156365348616037376025),(881,216055242866692),(882,218254266122244),(883,2810165),(884,15237379927543069704211),(885,222652312633348),(886,224851335888900),(887,841868142126996347231526092820),(888,15385147558008749203476),(889,176473763946504),(890,213858904293420),(891,1265558230038773780),(892,4612100396326712680473),(893,108312969494662),(894,1482792),(896,3318025),(897,14462598659849064669190),(898,1715930838434857028),(899,124826092160020613624643610),(900,213861052039244),(905,1261048030589878297),(907,3514649),(908,3547417),(909,3219739),(911,3318043),(912,3350811),(913,3383583),(915,3514655),(916,7969961830873889677445),(918,3318049),(920,3252517),(923,3252519),(927,4612100396326377136148),(928,1720443782971269151),(929,217709812637772),(930,3547433),(931,185273749717068),(932,216057927548972),(933,217707194990636),(934,220458121805900),(935,222105241501740),(936,224854020571180),(937,222657145061452),(938,20804149295),(941,118211661643980),(942,98967322034241),(945,14056905428455328612372),(946,2548009),(948,3449143),(951,20804059167),(952,218259904036963),(953,224307217989731),(955,633901773564526881900697657544),(961,3547457),(962,4612235516961863745596),(964,3252549),(965,3285317),(966,3318085),(967,163279624413192),(968,132504104681649),(969,3252551),(970,3318087),(974,3023177),(975,98961750958101),(976,2941257),(978,216060880781411),(979,1878068121400131634),(980,217709342736460),(981,1896082519909613618),(982,1945622115810689074),(983,74356907868128919269482655),(984,539804728798110070748749037703),(986,107605761626495690282967060),(989,3481969),(990,4612194980714644938793),(992,32644723786275777512243236),(994,9076838540034977112199),(996,15385039458423552778281),(998,1612350795918647366),(1003,1020100375804530819952653279273),(1004,959377234770149510),(1007,564565947730748943468454264964),(1009,3514721),(1010,959382732597141638),(1012,138542827675701),(1013,1955584580685928644612),(1014,8449581680390435315848),(1015,72846230253995844460683400),(1017,33854018585804027250196524),(1018,3449189),(1019,3481957),(1022,2941225),(1024,76473561115161943271424148),(1025,3481959),(1032,945823066384058867567972327468),(1033,33854018585810625662386222),(1034,29319919527915765965029384),(1035,1878060425020194852),(1041,3023201),(1042,170428664815647),(1045,1860053722890649650),(1046,29058646066),(1047,25703202866),(1048,633901773896676373164203933900),(1049,633901773527669425848832401556),(1050,20804182047),(1051,8892344072204908544136),(1052,7220787912409933663545093641322532),(1053,14648255077280830267396),(1055,563003283292340255),(1056,1080990366486618164),(1061,1031448573777313925),(1062,98964435640381),(1068,8855121781692070961176),(1074,8855337954475728314409),(1135,1603389776487817314),(1172,12618036868861838114889),(1173,3547447),(1174,2892057),(1175,210015110283326),(1176,210015110283295),(1177,188022797295701),(1178,114860497212369227316109380),(1179,131957436063918),(1180,210013029818430),(1181,110511187443849),(1182,3416421),(1183,3023205),(1184,188022327394355),(1185,154487692648518),(1186,3383639),(1187,2810185),(1188,180875971715142),(1189,463922444504735785),(1190,3383607),(1191,2547993),(1192,18858098738),(1193,279252316102795284),(1194,382840056743985177),(1195,210015110307871),(1196,3416445),(1197,14020088513049064480837),(1198,37783433354953239219109968),(1199,37783433354953239219109920),(1200,130857387319462),(1201,1720442135448969278),(1202,51682885673022),(1203,1914089222039158820),(1204,102265185853589),(1205,2810137),(1206,28412966863747914834059281),(1207,20804755518),(1208,23690199102),(1209,23019110462),(1210,123710025072799),(1211,188022797295667),(1212,20804255797),(1213,1531274456680013844),(1214,69823731201487537983512728),(1215,3383679),(1216,3137917),(1217,5839167519),(1218,73752444949314405024301189),(1219,7969952822025367494789),(1220,4612194984565083340848),(1221,4612194984565821636688),(1222,115465624137406452391788606),(1223,10920801280799883444249),(1224,1585320401323089952),(1225,141304223498304),(1226,9445872512251077689564),(1227,9002984002601855197205),(1228,977386677893398592),(1229,119302649348120),(1230,119307280056392),(1231,119303454654488),(1232,2810197),(1233,29319919527918515347783700),(1234,4501514521223411253296),(1235,180871810457608),(1236,3137889),(1237,1724931989905735712),(1238,140754468913368),(1239,140753998905557),(1240,176479804309566),(1241,3121461),(1242,162181857787948),(1243,2941271),(1244,2548021),(1245,1603336998251692068),(1246,3416405),(1247,2892117),(1248,10920927384338228887560),(1249,9076838540038265970854),(1250,1445708813008764960),(1251,2629941),(1252,15827743316089871400992),(1253,74357461274957479163797654),(1254,4295295000),(1255,210015110414430),(1256,3449173),(1257,1535756613347213332),(1258,74357239914028594648834198),(1259,210014103650387),(1260,9076901584935490994326),(1261,563000535318757408),(1262,3800308524903200661512),(1263,29319845709414273399390228),(1264,73752592536779443454714057),(1265,210015110414398),(1266,210014908956737),(1267,210015110283329),(1268,3137857),(1269,4058707070319363227680),(1270,2629943),(1271,1253416),(1272,977380085454143540),(1273,175926222913568),(1274,163281637883942),(1275,77380144799410672119652512),(1276,1387155418031357977),(1277,3137905),(1278,34156213174254881468891184),(1279,9445872508951536042172),(1280,14020088513050473963580),(1281,3320765255823988736044),(1282,9445872513900344090685),(1283,117110136283270),(1284,14094852755069543694398),(1285,1391679912071176228),(1286,139105066664108),(1287,1720437186975481918),(1288,972890232944377992),(1289,3416373),(1290,9445872508950931939516),(1291,1720442135448969310),(1292,2793781),(1293,25692699239112873404039188),(1294,119307279974472),(1295,1535786853340037188),(1296,30528992889958886600376340),(1297,118211661054084),(1298,3514709),(1299,1153060607593250925),(1300,8302007728899599098006),(1301,3383655),(1302,2941285),(1303,210013029883966),(1304,210013029646387),(1305,9335052421375286984858),(1306,15384967400829514850324),(1307,4169459608299785142320),(1308,77379554490088964775739547),(1309,3137895),(1310,131407076188334),(1311,9445818464105330745541),(1312,73752518749803148616515732),(1313,2398355985748044595232),(1314,77379554463061318557016224),(1315,210022760693822),(1316,1860047126156558406),(1317,9445872512251077558460),(1318,1720563080452825150),(1319,127008962560166),(1320,1253428),(1321,7379454324941129851014),(1322,1535771458297954312),(1323,3121509),(1324,1391681012522254396),(1325,37783433282875301464145940),(1326,17249050688),(1327,292766964684947476),(1328,1261117858101067801),(1329,74357940935342691024781490),(1330,309521886228262385869476298788),(1331,963862685744357416),(1332,117108257235078),(1333,65289410570967669760229521),(1334,74357239914028594649227462),(1335,208915598639164),(1336,9076811514592278274246),(1337,9076770979995400192147),(1338,138555311251631),(1339,9445746394413442785373),(1340,4612100385331260833830),(1341,15385147566807594008612),(1342,176480005660703),(1343,114861087508175737731031117),(1344,116553870114840),(1345,19647332235247982129479712),(1346,27716468774),(1347,292768063861080096),(1348,2924841),(1349,170428664791078),(1350,226501543010312),(1351,169878908977190),(1352,292766964483670048),(1353,423388948346871828),(1354,2531625),(1355,19647332181198188725927944),(1356,554661822473859659052858130574),(1357,972891882211819653),(1358,292761466791313440),(1359,1031448573777617060),(1360,74357940935341590908985522),(1361,1540284404713799750),(1362,1860039978257104966),(1363,83023128215684),(1364,138555311210671),(1365,277332120254960645426268086335),(1366,436896997308899366),(1367,3449175),(1368,3137879),(1369,1724930340168548422),(1370,1441205211434975263),(1371,3449161),(1372,2892105),(1373,29319919473868721944264712),(1374,3137847),(1375,549490835746865190),(1376,5608458756888971116553),(1377,3320765255821304053764),(1378,76171329727819428086251716),(1379,810742502202318997),(1380,3449129),(1381,900799093062967305),(1382,76171182104325592368906373),(1383,169328817643556),(1384,30226466255621554296102916),(1385,1265540635704983572),(1386,2793801),(1387,116556621946973),(1388,9335151505515361181892),(1389,1139536614974136484),(1390,170430946590758),(1391,170428463489062),(1392,13134536697924198768681),(1393,194071990353982),(1394,2695479),(1395,15385147562958699274317),(1396,1711498158918287452),(1397,1724931989905834064),(1398,131957435981998),(1399,3514711),(1400,2810167),(1401,7969930299079092478085),(1402,11363577184513824161817),(1403,10920927384338698674214),(1404,841868142865338988141386137620),(1405,3449113),(1406,208915598770268),(1407,170428664815654),(1408,4095641104608263618604),(1409,76473634987712128990462130),(1410,563003283091013663),(1411,13134568224770857803817),(1412,8412616123095850721344),(1413,140753999012056),(1414,9445602264932790042685),(1415,13209409044479287541798),(1416,1540282755446382662),(1417,14020088513050473963612),(1418,19647332235247982129446932),(1419,29319845686892426971840520),(1420,77380550699847784177729740),(1421,12987016787981905764384),(1422,1544788004811014176),(1423,17181630677),(1424,109413085282471),(1425,139103053717710),(1426,11879637126),(1427,37783433354935644885319712),(1428,37783433354935644281241632),(1429,1544774809060671496),(1430,4169450589554852831249),(1431,1531305793096949828),(1432,15680061263913387630617),(1433,23018749990),(1434,423386198426689574),(1435,187472571678790),(1436,2007164),(1437,3800443658184346378260),(1438,1950076232515354632),(1439,3514697),(1440,2695465),(1441,210015110225951),(1442,194071990485086),(1443,77380144799411771631329440),(1444,604186074244249535514431258789),(1445,77379554463065167451390111),(1446,1153054011731837009),(1447,12101424440460527869977),(1448,77380144799408473029337248),(1449,12544240884268099321929),(1450,2007092),(1451,3121493),(1452,4949474988139360190908788021829652),(1453,27716370470),(1454,210013231210558),(1455,114860497212360430753120276),(1456,37783433354950489835978772),(1457,2140029502323630850052),(1458,1387212594783625241),(1459,129757741859012),(1460,279244069765586952),(1461,1040433780048076967),(1462,20804280358),(1463,68916741666347340694356100),(1464,2693517391279912386585),(1465,27716730945),(1466,77380550699847784177467564),(1467,106389641590200916993515552),(1468,3481897),(1469,1261030437799796753),(1470,107598382897330015296585737),(1471,117658348167263),(1472,15200680126069894455316),(1473,1108012517093335079),(1474,12101573072442572193800),(1475,99136086609449551411879961),(1476,3547445),(1477,4612172457770383466516),(1478,114861087508179586625601596),(1479,382835107532365849),(1480,2433305),(1481,95668787273879),(1482,77380587633871627650638012),(1483,2531609),(1484,954875284611965093),(1485,382841706011426841),(1486,436895897461628953),(1487,154487222845510),(1488,105559626096665),(1489,3481929),(1490,2695449),(1491,1481701871268823048),(1492,9076838540037124849798),(1493,436895896656142361),(1494,4501501003276764282912),(1495,756683907134595081),(1496,3210116313278843133972),(1497,29319845686869884097691656),(1498,7969952822025031950489),(1499,841872979638681768751480324116),(1500,188574432346206),(1501,1540284404713824326),(1502,1589824000614875206),(1503,391858252256002086),(1504,1035945576267300947),(1505,15975263202941212065817),(1506,187468880224276),(1507,3394583760613008416788),(1508,106389641527147772022104089),(1509,1477288985042165768),(1510,77379997225458082443272352),(1511,20804182054),(1512,9445818464106471563440),(1513,3800421137436625059878),(1514,1612349146651205670),(1515,8523368653936024158343),(1516,1080943079768596521),(1517,13208332683068834390054),(1518,9445872510601272983675),(1519,8855391997672062066729),(1520,9445746396616224669791),(1521,1108016365720871110),(1522,15053002578593220976646),(1523,8855301925678172479529),(1524,77380587606836832189661356),(1525,9298185943824139460677),(1526,72239811764105944402854024),(1527,14315051745353585434628),(1528,3136320334185749331972),(1529,12101573072442572177416),(1530,1265562078530797588),(1531,1589821251701473300),(1532,77380587606836832189685934),(1533,9261373529272213880982),(1534,93702081476065156072210457),(1535,106397573627092320303743008),(1536,1612349146651205673),(1537,12987016787981905797152),(1538,13134644785966536564809),(1539,238046415101960),(1540,841827035144207538489986695172),(1541,1441220604597854240),(1542,1531274456948449348),(1543,9076798002144061571143),(1544,1067478469435760772),(1545,108211847827261846859669536),(1546,4612122919274463871008),(1547,436899197338763296),(1548,1607835650211070020),(1549,1585320401255964704),(1550,20804255763),(1551,1153060605445120093),(1552,29319919527918514005606420),(1553,20804427838),(1554,968361341193601156),(1555,118208171532420),(1556,1396172513696170031),(1557,1572927),(1558,959366236432646278),(1559,1612345298024710185),(1560,767553956336838364962102591492),(1561,210014103674911),(1562,1098999269787607188),(1563,14020088513050138124341),(1564,1013431426489106636),(1565,76473561074627897156280521),(1566,73752592536779443454517381),(1567,122609976574111),(1568,123709890928846),(1569,170432557203494),(1570,118210855485512),(1571,99135643833552435346219033),(1572,170427658084359),(1573,1261030437799796743),(1574,77379554490087314904653984),(1575,77379554463060768935116959),(1576,12987070831176964505632),(1577,1711436585461653564),(1578,1787975782988161030),(1579,7969961827575153287318),(1580,1711436584052031547),(1581,1711436585461653596),(1582,8523395679932775022790),(1583,210014908588079),(1584,2951807851951869337608),(1585,37480832969667857997201452),(1586,210027525054511),(1587,167679415926828),(1588,33852284393686771224117264),(1589,13134568224769045602309),(1590,1040453574143418569),(1591,981902929958609095),(1592,1724945734069534770),(1593,1711436584052072507),(1594,1612345298225864751),(1595,10330559509787811454981),(1597,20804558910),(1598,1603340847884836932),(1599,1819489987478298665),(1600,77380587498732848476881044),(1601,210013029646395),(1603,13134536697925876686916),(1604,9076870067985174945993),(1605,1603406269162233892),(1606,9445872513900345000045),(1607,14094897806459651350560),(1609,12101501004952929615880),(1611,10920657160112907026437),(1612,10920927381589449711621),(1613,9076838533990817800342),(1614,235847391846420),(1616,14094897793815267631136),(1617,1603372184301772868),(1618,210014103388219),(1619,940911810001611834206425399388),(1620,33853944789827131770781740),(1626,3800484180132679155720),(1627,1333122117302255624),(1628,37783433323428591449022541),(1630,77380144655278989489987729),(1631,210022760923230),(1632,115461861591644696692605022),(1633,171154380106702856),(1634,5192923330552647033851778346565820),(1636,1085487370991157449),(1637,132505782591689),(1640,604183655912936430039030988932),(1641,604183655912936430039031259283),(1642,1135030266232430796),(1643,9445872510601272983739),(1648,1477288984572379144),(1651,2941239),(1652,222657614962764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687362,get4 s2687362 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687362 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ea17cc3f106f1 0x19fc4d243d18cba 0x19c00749a58b72 0x321636886b098f3) (w 0x1852648c5cd0d61 0x170c3504c958f76 0x12c407089d48d43 0x1f1601f87c493ab)) (q (w 0x327e3ed8945090d 0x1522655c62f090d 0xfc41bb4c9f993e 0xd442cf4cad893e) (w 0x208c2a74caf8bd2 0xc944ef48238c2a 0x26f43ee89909963 0x1e1c198499188ca))) (q (q (w 0x5fc2c84cb38dbe 0x16e44c44cbb8ba2 0x1f0619287c0998f 0x33362d580b30b59) (w 0x2d9a667c5770b21 0x336e2db8cd98aee 0x230266ec44f0941 0x2b8c2a44cdf8966)) (q (w 0x19b42bb8ccc95c7 0x33962f686c099c7 0x17b41a783e307d1 0x167a1f1c97f128a) (w 0x33ae24583e9936e 0xe6a4dbc9b70b45 0x183a676c4b306d2 0x113c23a4cef93f6)))) (q (q (q (w 0x33ce19c847499e3 0x1e641c44cf58972 0x33e6283863c99ef 0x1b0a67dc4330c55) (w 0x287c2334cfd9476 0x34064a2848899ff 0x1612681c32508d1 0x10cc2b64d058ae6)) (q (w 0x1192684c4ad1a0f 0x195a685c4cf09a2 0x343e32d8d0d8aee 0xa02688c25304d5) (w 0x32743b04d1385c2 0x345615d87bc993b 0x345e3b3867f0f4d 0x11e268cc6db0ad1))) (q (q (w 0x197468dc475005e 0x1dac40185a29a3b 0x2cc659887149a3f 0x3da5facbf501ed) (w 0xb844b94d21828a 0x28641354d238a32 0x10cc25685649a4b 0x1b4421c856a9a4f)) (q (w 0x34ae1b285aa9a53 0x1e62644c6711911 0x19c42504aa5954a 0x34be0f681829a5b) (w 0x11ea4e5c6711395 0xda41d04d318672 0x1f7e54d87de9a67 0x200269ac82d0f9d))))) (q (q (q (q (w 0x109c2b64d378cc6 0x34ee5c487fa9a73 0x34f624f83f10941 0x34fe33784ab093d) (w 0x9aa535c14d14d5 0x30d26a0c82b0eb2 0x1e9c3b34d438a16 0x351e336867a9a8b)) (q (w 0x20026a1c6591a85 0x11ea6a4c6590976 0x29ba6a5c4790792 0xf741814d4d9092) (w 0x354611583069a9f 0x1e9a6a9c3691421 0x2bbc31c4d5584a6 0x35665c4826c9aaf))) (q (q (w 0x356e24d8049093d 0x3576337844f0956 0x16ac0d083f70c01 0xfb43ad4d5f8b62) (w 0xe8c50884a1093a 0xfc023866f0966 0x12bc36b867a8eb7 0x19046af8d618cde)) (q (w 0x11c25784a1093a 0x358e33783730b62 0x12826b2c5cd0b21 0x24fc3074d67808e) (w 0x251c244493f8b06 0x35a602f8947870e 0x197432d87c516dd 0x241b6867b0c7e)))) (q (q (q (w 0x9d42c84d6b8cda 0x35be323867a9adb 0x2a2a6b8c05b01f5 0x35d64038d739256) (w 0x279a556c1911559 0x199c6984d778a32 0x30ee3318c3a9a63 0x11e26bcc44f0952)) (q (w 0xe826bdc4e309b6 0x19846484d7d86da 0x35fe32686b49923 0x28e25e6cbcd0c79) (w 0x4dc1814a3989c2 0x360e19c84769b03 0x139a66bc5cd19ad 0x114c6984d858a02))) (q (q (w 0x36262bb85949b0f 0x2e526c5c52b1465 0x34942334b958cc2 0x363617083009a4b) (w 0xdbc227852f18b9 0x363e32686b098bb 0x198c1e083c508ea 0x344e1298d129b23)) (q (w 0x16c26c9c22d0c29 0xda43378ba90eb6 0x26ae4d586c68eb7 0x3e26cac5770eb5) (w 0xce41cd4d978d5e 0x366e1b184211b33 0x188a6cec1630b25 0xd941d145fb8bf6)))))) (q (q (q (q (q (w 0x36861bb849a9b3f 0x127a678c33919e1 0x19442c74da388aa 0x369e10586029b4b) (w 0x34be2ca8d2f0b1d 0xe926d4c6410ca2 0x33c6c34dab8866 0x36b636889fe9b0f)) (q (w 0x32362c184e91919 0x11d2132c2650f4d 0x14ea6d7c5070cc6 0x7ac0c14db18756) (w 0x36d615d83029b67 0xe6c54d83cb0695 0x36e606380f69b6f 0x288a6ddc9770505))) (q (q (w 0x19c424e849f06e6 0x29e42a28abe9447 0x36f6170867f1522 0xd2a6dfc20b0c01) (w 0xe1a6e0c02f08e6 0x370e5ed83530356 0x37161df84cf074d 0x280a64dc6711935)) (q (w 0x26ba6e3c2e905da 0x19fc4af49af8976 0x7a41c7495f89e6 0x192c6e4c59116ce) (w 0x1b2c2e689ff0d62 0x373633f8bac9b97 0x4fc42e4dcf89e6 0x3243764dd1828e)))) (q (q (q (w 0x11546c54dd38182 0x10a41d74d8b8a02 0x25dc1404dd5883e 0x9826ebc945129a) (w 0x1f0a6ecc0ab04e6 0x1fac1354ddb9256 0x33c63338cf08fd7 0x27826eec2bf0d3d)) (q (w 0x194431f89e18a0a 0x1cc462481749bbf 0x37863a7874b0dd6 0x29326f1c3d706bd) (w 0x24ca6f2c2e10a32 0x379e4bc876d15de 0x122a2d4c4430b51 0x1ff42d04de9869a))) (q (q (w 0x37b62dc85849bd7 0x161a394c4a90e51 0x275c2434def864a 0x37c602c80fc93af) (w 0x121a6f9c8030b41 0x37d628c8b339666 0x34c26fbc17f15b5 0xaaa6fcc44f0952)) (q (w 0x2af43614dfb8302 0x1cf26ffc2e11bfb 0x14643604e01902e 0x13cc4bd4e038cfe) (w 0x381e1f983749c0b 0x17943074e098b5a 0x38361e2858e9c17 0x27da707c4c50cf5))))) (q (q (q (q (w 0xac451349f7898e 0x300e2788c02944f 0x3362708c5190a8d 0x2e244034e1388e2) (w 0x141c6bf88009c2b 0x15ba6bfc663097a 0xb9c1814e1787da 0x13f61da84fc9c33)) (q (w 0x386e21984b90add 0x38761df83b50c2d 0x1cfa70fca1908c9 0x113c4c24e2189e6) (w 0x174c217862a930b 0x2f362848bcc9c47 0x38960ac84390ad9 0x113c33184a71001))) (q (q (w 0x37061e48dc09003 0x34fa61ac65d1869 0x12a46784d3f889e 0x361e2608d8699e3) (w 0x1fba6efc4b91bbd 0x19b466647ef8972 0x33d63338cf4999b 0x36426a9c4b31aa5)) (q (w 0x198466b4d918786 0x343e3368d0e99af 0x366a61ec66b1879 0x140c3bb4d9b8952) (w 0x334e3358cd28eef 0x32e2573c4f715cd 0x4fc0484cb9876a 0x372e32d8dca8123)))) (q (q (q (w 0xf8a66ac3a919a9 0x19142d943e38a46 0x114c66945af8b5e 0x29fe1da8a7e8b67) (w 0x29ca1f1c40307c5 0x13c41d34a73814e 0x15cc5704cd389d6 0x2b2c560887e95c3)) (q (w 0x389e13284669583 0x644129892b0505 0x80c4fa81b09c53 0x27d6600819118ea) (w 0x94c63acb5b0e75 0x1eb2716c1911c57 0x1bac1978681088e 0xdfc1de86090b92))) (q (q (w 0x161c2c28839002a 0x6c401b8e290ff6 0x1e344048e2d0366 0x168c171874f0dea) (w 0x94c4fa85730322 0x1eb22e4cc0102d6 0x1eb2226c689089a 0x1e24341832f17e2)) (q (w 0x1e361de87a918c6 0x1eb436f844517dd 0x17243c68689089a 0xdfc1de860903b2) (w 0x38a43fd85870b0a 0xdc0d88c0105c6 0x15cc0c885a30366 0x11363b9882a85c7))))))) (q (q (q (q (q (q (w 0x118a344c17104d9 0x110c192878d94aa 0x119450c826e8f5b 0x1ac435984e90562) (w 0x20e60c882829013 0x161a4fac5f71999 0x28ac5d187f71b86 0x110c5a987b90f7e)) (q (w 0xf2c31e4a198ae6 0x25344a28dba97df 0xd4c5cf80f898c7 0x2e62717c05f1c5b) (w 0x38ce2c88e318792 0x2d4c2338dd319a5 0x9b469d85869c6b 0x3dc4b589329c6f))) (q (q (w 0xa6c14e827e92d7 0x2b7656e85a09c73 0x167a0fbc1f903ee 0x38f62b98e3b86a6) (w 0x38fe21984b90ac9 0x1222720c3591585 0x16ec2c14e4386a6 0xc8631983211c8b)) (q (w 0x32cc1d384ef08c5 0x96c1414e478dda 0x13dc4ad84629c93 0x21c24adc959137a) (w 0x293220ac413082a 0x216a438c52505de 0x36f209ec88f027a 0x15a26dec2530576)))) (q (q (q (w 0x18bc6724e179c2e 0x392e49e87b499cb 0x183c30a81d90b95 0x94c1ee83009c9b) (w 0x1272727c2e107bb 0x288a728c03d0082 0x394e005853101ca 0x16141de85bd1405)) (q (w 0xda45384e558b0e 0x14843604e578ce2 0x1e5c1af4e598d0a 0x148c5014e5b8dda) (w 0x1e0c1804e5d8a42 0x95435b4e5f9092 0x10c421383ae8d6f 0x15341da85489cc3))) (q (q (w 0x19bc36589ac9cc7 0x36061738d80935b 0x399625584c31105 0x399e47f84b71101) (w 0x39a648486cb120d 0x147c518813f1629 0x4540904e6b85ce 0x1c843e884fd0182)) (q (w 0x398c1ed83a70e12 0x1de439185490a9a 0x4fc18187810fc6 0x1a1c5ae892f0d8e) (w 0x39ac173851f0d8a 0xd5e1ab85a2822b 0x231227ece651ccd 0x215a390c90d02d6))))) (q (q (q (q (w 0x4fc17381150772 0x7b40f08624822b 0x189636f86fe8773 0x1bfe0ba86eb0e65) (w 0x1b1a391c4130c29 0xb5c63f4e678a32 0xe0a735c3030612 0x2b7a736c401069e)) (q (w 0x65c2f982ed1bfa 0x2fbe1e48bee9bfb 0x94c737c16b04d9 0x39ce2e18a029ce3) (w 0x13e273ac0c71131 0x127273bc7090fa2 0x1dca73cca2306ee 0x39ee1a983551ba6))) (q (q (w 0x39f60e681d105a1 0x19c40cf83730b61 0x3a060fc85f49cff 0x11da741c31f1585) (w 0x3a1619d80d30982 0xcec23b80210739 0x3a260d185b49d0f 0x16aa745c04106e9)) (q (w 0xd7a746c5ad0096 0x2b7a3c9c7a90f26 0x6441424e8f8322 0x3a4e33f89629d23) (w 0x3e274ac0c701f1 0x17045014e978e32 0x3a6631a8e3a8b83 0x9a417481df0b91)))) (q (q (q (w 0x253450982531d1e 0x24f42c2873b1456 0x3a6e2b9816b0e7a 0x6c250cc3251431) (w 0x112c0034e9d9d36 0x2f2e02f8bca9d3f 0x1642750c5b90c21 0x25041414ea382c6)) (q (w 0x2d265a485909d4b 0x3a9e01780a9001d 0x61628c81450309 0x3aa628c8d230915) (w 0xdd2755cc230911 0x346a756c4af098a 0x3abe2838663089e 0x3ac61738137060d))) (q (q (w 0x3ace39a81db0e91 0x3ad60ed81df0b09 0x3ade15982b90ea1 0x3a724e3c9c70601) (w 0x1be274ec19102d6 0x356c6d04eb989e6 0x3aee1928ae09b43 0x2c3a312c62500c1)) (q (w 0x5141834b0f86b6 0x3afe398874a9d7b 0x3b0634084ef0d35 0x359a761c05f036d) (w 0x12e441b4d678096 0x3b1e2f58a029d8b 0x1ff657b87fd17a9 0x5ac6828a2d0b91)))))) (q (q (q (q (q (w 0x16e43de82bf056e 0x25dc41786c6945b 0x3b2628c82e11a46 0x25e26dec1911b79) (w 0x3b3642b8ecb9256 0x2afa767c2e11d26 0x348c75489770b3a 0x16761708ec90a32)) (q (w 0x3842768c34d170d 0x16ec5014ed38826 0x25dc4174ed58b7a 0x279c76cc9731daf) (w 0x2d5c5a94edb85c2 0x2acc50b4b578d36 0x3b7620586169567 0x214431980ef1c75))) (q (q (w 0xd4c2f38a171566 0x38ee0b582689567 0x280276fcabd1d25 0x1141bb4e5f9cbe) (w 0x37b60b58dec9dc3 0x9aa771c32508cd 0x122a772c31b0562 0x9541344ee78a32)) (q (w 0x9fe12c827e9dd3 0x3bae28e85f10d81 0x3bb606383251469 0x303619284ef1819) (w 0x3bbe0b38223036d 0x161a3a3c7470839 0xe9a778c16d065a 0x17b430a4ef38a46)))) (q (q (q (w 0x17c1c54ef587b2 0x3be621a85669def 0x3bee3a5818f0dc9 0x101277ec22d0601) (w 0x3bfe2a4854d09da 0x3c0634182b70d39 0x19fc50b4f039406 0xaf411483009e0b)) (q (w 0x18540ec860e9e0f 0x36d60a28db49e13 0x3c2e3a687d309f5 0x13c42a74f0d8776) (w 0xdc01a8ea49e1f 0xf641ef83829d4b 0x3c464da819a87b3 0x3c4e17282db0e9d))) (q (q (w 0x66a4adc44312b5 0x6241424f158e6a 0x3c661ff878c9e2f 0x285c78dc62d0b41) (w 0x1dd41614f1d8bce 0x66458742c38dea 0x2b7c0d482688eeb 0x1e0c4958b890602)) (q (w 0x26ee19289ba8353 0x4aa587c1471aa1 0x3243724f1f808a 0x37d61298df49e43) (w 0x3e2120c7530481 0xec0da4f23809e 0x1222792c35f006e 0x118a793c6ed06b6))))) (q (q (q (q (w 0xd7a643c32b190e 0x1bb43cb83a7181a 0x3cae2e2869c9e53 0x6da796c6851055) (w 0xec0d94f2f80b2 0x3cce33e86c09e63 0x393279ac6830d39 0xb843614f378bce)) (q (w 0x541bf8ad09e73 0x342c24480f907be 0x119423383bb1266 0x256c1d3437f8886) (w 0x2b4629085230cfe 0x3caa79dc2fd1461 0x291c2d74f2b857a 0x3cf615a8f34948f))) (q (q (w 0x3cfe193834f1585 0x18f464085b71945 0x325e0088c969903 0x5e0088017036d) (w 0x328e1eb83e10c1d 0x9ba10ec21d0e95 0xbaa7a0c1650572 0x1a141d342eb8d0e)) (q (w 0x1b1c36283e11e87 0x3cfc73d8f2c9e8b 0x3042218325063e 0x3cb628083ae9cf7) (w 0x1662641c2e91905 0x16660b5825302ca 0x3d1e3768f290ee5 0x3d26343829b0d89)))) (q (q (q (w 0x10947a5c42f075d 0x1e2c1a783309e9b 0x13ec3e887d30e12 0x87c3a543318776) (w 0x13bc3d4478b844e 0x89410e47d389ee 0x7d431281b2843b 0x876372874b043a)) (q (w 0x6c2112c2b71dd1 0x32ca10ec193043a 0x189623284670776 0x3ba618f83551e7d) (w 0x3cc279fc151111d 0x119a798c489006e 0x3c2a786c4651e1a 0xa46d94e1d9c3a))) (q (q (w 0x3bd42678e1c8053 0x387619884889b67 0x64474786bf0b49 0x64435e844c8d7f) (w 0x13ea226c2830502 0x14c1c344fb899e 0x6442d24f4f86aa 0x3d4e6d984629ea3)) (q (w 0x20aa7aac64b0b1d 0x1af612d8c1d0d7a 0x163a7abc5db0305 0x9644154f598aee) (w 0x5de0ee81769eb7 0x3d6a7aec4cf1e15 0x55c43b4f5b8d06 0x185a0adc15b110a)))))))) (q (q (q (q (q (q (q (w 0x313c1d74f5f845a 0x3d8e2f286289ec3 0x223a4d0c9a11c85 0x16427b2c89d02ae) (w 0x1dca2e8c1790ba2 0xae43a74f678ea2 0x31c46c4f698566 0x50442d4f6b910a)) (q (w 0x3dbe1aa84889edb 0x15b27b8c5730b0d 0x1e7c43a4f73886a 0x3cfe79f889c9eeb) (w 0x74a7bbc5b90b15 0x7147bcc237047e 0x3df60f4863c9ef7 0x9a27bfc01b0c49))) (q (q (w 0xeba7c0c2b902de 0xae437f44318862 0x17ac30a46ff8036 0x3e160fd819a9f07) (w 0x3a0a7c3c2d5025d 0x3143764e83864e 0xc941bf4f89817e 0x17bc3614f8b88ce)) (q (w 0x26f42b98c869f1b 0x1a147854c87927a 0xeba7c7c359142e 0x98c7ba4f918a66) (w 0x7760ee82689f27 0x2d8a7cacc5f0601 0x3d527cbc0c10192 0x3e6664885cd0cc2)))) (q (q (q (w 0x180a7cdcca31cb5 0x76c0ba4f9d8842 0x382670485b09f3f 0xb027d0caed0b59) (w 0x215478e4fa383be 0x3e963e58aef1006 0x39720bcc17915b5 0x17e42d64fa784b2)) (q (w 0x110c5e284669f53 0x26de4db8488978b 0x24ca7d5c32b1e15 0x2d4a7d6c5191a46) (w 0xdfa4d0c4431342 0x1db44de871715de 0x1e9478a4faf8ece 0xf8c1a78cf68f4b))) (q (q (w 0x3c563688c9099ef 0x161a7d8c7831051 0x2ef47694c199832 0xd4c59b8466977b) (w 0x3ece2218325166f 0x38f41c185e51699 0x3e241d34b4d86a6 0x20b631a882c9c7b)) (q (w 0xa027dac03b1cb5 0x3a5c3e74fb78ece 0x3ee602680f89d2f 0x1a1c12c8c711949) (w 0x31c66738bd48d0f 0x118a2e0c5bf0b81 0x18b42724a1f943e 0x16e42318a1f144a))))) (q (q (q (q (w 0x3eee7d8830689cb 0x39b272ac62d1ca9 0x118a7dec3e30f32 0x4c6cb4c8d991a) (w 0x12478f4fbf88ce 0x3f060ff86c29e3f 0x2caa7e1cea501f1 0x251a595cf6f06aa)) (q (w 0x2cac7c483a7069e 0x143c76d4fc58886 0x3f2614688929f8f 0xe227e5c3471589) (w 0x21544c64fcd9746 0x12143e58aef1006 0x26361ac85230be2 0x287a7e7c8170e21))) (q (q (w 0xc942b98b4d0b6e 0x1efc5d187b91456 0x164a5a6c44316a6 0x4827e8c5cf066e) (w 0x2dac7d44fd3821e 0x192c3468fd583a6 0x200c74c82809faf 0x390c3e787cb1256)) (q (w 0x3f6628483ae9d33 0x26f47134fdb8a02 0x110c72185a90f8e 0x2c422d4c573064a) (w 0xd3c4f38ab19562 0xdc3c94b118a46 0x3e449984890a46 0x389e22187110f8e)))) (q (q (q (w 0x3d1a7cac2e51f29 0x160c65183550182 0x1fd43dd848908ce 0x210c422894513a2) (w 0x28042d48171107a 0x91c27b832514ca 0x3ca2532c4430b72 0x390c2448ca306aa)) (q (w 0x24f44a28a25103e 0x30406487f10ff2 0x29943168cff0b06 0x110c192824709ee) (w 0x3247cd42478b72 0x12242b9803b0182 0x20ac3dd828304d6 0x21144958b89128a))) (q (q (w 0x110c5008849107a 0x3e2532c2530b72 0x3c9c7794cff80a2 0x3bce2218e271266) (w 0x25e2793c2bb048d 0x3ca617086bb1372 0x3c9c5324f479116 0x3d1c7e482bb0cfe)) (q (w 0x1b5c7e482bb052a 0xe941f583789e4f 0x3c9c4524f478742 0x3e6e2f285ae9e4f) (w 0x33ae291835919d5 0x25e27eec609186d 0x3c9c44f4fdf9f5e 0x15d43ba8dd29e4f)))))) (q (q (q (q (q (w 0x200c577875304d6 0x284c56887a712b6 0x1dac3b685230a42 0xb8414089650ece) (w 0x94c15d84430cfe 0x1c5c512837e8eeb 0xdfe3ac8761128a 0x1c4407c4ad18d76)) (q (w 0x3f242bd87749fc3 0x1652793c8a51e4e 0x3ed27f1c63b0c8a 0x1224499828307be) (w 0x15f434e4fb58886 0x284c4ac87a704d2 0x2f5667e8bd48afb 0xaec7938f291109))) (q (q (w 0x2efa793c2951f92 0x3f961aa8b2b006a 0x343a0f3c1e70bc1 0x6241414fe788b6) (w 0x3c9e7d68f269fd3 0x146e28d82df1bcd 0xdfa6f3cf271149 0x299606386bb14ca)) (q (w 0xf8c793cdc712f1 0x1ee427b84ef1256 0x2be45b082bf0f86 0x110c2bd85b9048e) (w 0x91e1bd867f018e 0x280a1f1cde71129 0x33ac6f3c4f709de 0x110c2dc857316c2)))) (q (q (q (w 0x19fc6fe85e70cfe 0x27e42bf846699d7 0x389c50989bd0f4e 0x33ac5b084f709de) (w 0x94c06384430b72 0x19fc53282bf056e 0x5d400d8fbe94cb 0x1bd617686f50e5e)) (q (w 0xf8a272c32509c9 0xc7466d43e38522 0x18b41f44cdb8c1e 0xfa655983531252) (w 0x1d9a675c5e70a32 0x110c3ba82810afa 0xb84129867f0576 0x11944df85468afb))) (q (q (w 0x26fe217856e8eeb 0xafc4fc86f50501 0x1bd61bf8faf056e 0x1aec692832506fd) (w 0x341e2628d069f7f 0x94c06384431f7d 0x3fae14a88749f7f 0x22547f6c57d1f91)) (q (w 0x3fc66db8cfa9fdf 0xe7a7f9cb970d75 0xc745f5804d069a 0x119c07c84890872) (w 0x1c5c577857b10e6 0x1db47d78141137a 0xb844bc89550ece 0xa5444680c70886))))) (q (q (q (q (w 0xe7e7f788ef1f92 0x2fae0d38fed1399 0x31c5684fef914a 0x23b41238a6495a3) (w 0x3f241cf8fef1fda 0x91c37a8ad0848f 0x31c0d3844304a6 0x3b2a123cfc91fde)) (q (w 0x119c5e287c305fa 0x31c22183251f7e 0x143c7b98872873f 0x25544b281330282) (w 0xb7c4aa46f585c2 0x131437a4955826e 0x1f541dd84fa8deb 0x1d445e38bc512d6))) (q (q (w 0x3ebc4bc82dd05fa 0x3efc1cf82b90566 0x91c47786f511fa 0x110c2a08fef018e) (w 0x2732123c3e31f92 0x1464549439f834e 0x13cc5f580c707c7 0x91c7e48fed11ce)) (q (w 0x3822123c291114a 0xd6c72044fb8cda 0x1f561a68f9a8deb 0xb8422185e71d31) (w 0x189400d846694cb 0x189650989bd04da 0x11925e2c5d9075d 0x2fae4de84671f56)))) (q (q (q (w 0x1194244801b0661 0x26f4577826d08ce 0xa043b3876d1426 0x3d1200dc2530886) (w 0x215c2318bbb09e2 0x1db449589bd15de 0x24ca198c4430ece 0x3afc0ba4bbb9a6a)) (q (w 0x9ac37f8af482eb 0x2fac7db46ff818e 0x110c291852105c2 0xd6c5df4beb84a6) (w 0xdd42da4d358332 0x1484170801a9c13 0x28d47bf826e8037 0x1ac251aca13137a))) (q (q (w 0x19842ec83371eaa 0x1f3c5c486ba9c83 0x25ac4998bbb05fa 0x2c3217ec253018e) (w 0x76c1614b0d85aa 0x6a75fc29b0587 0x1b3444e401b97d6 0x3b2e28c824717d7)) (q (w 0x3b2c7a2c2fd1fd5 0x29741234ecb9f92 0x102c7854a5d9d96 0x1e641c184631d97) (w 0x13242b643838f72 0xfa62f383e89eab 0x3dfe7e480c71fd5 0x70c6b28e230695))))))) (q (q (q (q (q (q (w 0x20dc54d839b0382 0x6c17e4f9b8866 0x3dfc3498fc91fd6 0x14647a2401b848e) (w 0x323200dcfc90036 0x19f4123c9bd127a 0x110c72185a90f8e 0x9aa2d4c573064a)) (q (w 0x2c0479943e787ce 0x27e415881db0d6a 0x2bbc5c488550d76 0x13a427584f10f9e) (w 0x2eec549848705d2 0x94c06384430a32 0x1ad45c48b64991b 0x2a4c24384e90f9e))) (q (q (w 0x33325b2c0c70886 0x19f442a8cbf997e 0x23ac799caef0c96 0x1464646848716ca) (w 0x3d1632c84430522 0x25344a286bd1de5 0x1d64509832b065a 0x31c22186bb1a4a)) (q (w 0x313a35ec52104a6 0x14045e383af0266 0x3da5e3c4e90a12 0x1ad409982b11fe6) (w 0x14944558bc70ad2 0x19ec3218b650a1e 0x31c32c8443098a 0x192c0b18bb6978f)))) (q (q (q (w 0x1f1c35a89f9137a 0x390c27488e906fe 0x19642218b3b1f66 0x23847df82b1018e) (w 0x29747a288e7178e 0x2ede7e48291073e 0xba41768eb30335 0x2e244bc828313f2)) (q (w 0x2be47f287c31256 0x31c221857b064a 0x2be64708fbf04a6 0xaac27d8009068d) (w 0xa0c0b181891b12 0xdfc7d7857713f2 0x2edc4758af911d2 0x1964240845d178e))) (q (q (w 0xe7c7a288e7018e 0xa4412981a714ba 0x28ac171439f9f92 0x38dc3ac832d09f7) (w 0x5ac2b98e9b04da 0x5a42cc4a5d84a6 0xf9e1f38b3a8b33 0x251451586bf0909)) (q (w 0xc9450d46bf929a 0x29dc2324af982d6 0x1d844a28a25090e 0x119253bc4430eb2) (w 0xa4c43a49d393a6 0x6241a68bbe976f 0x15aa5e3c5ad0b56 0x151a692c3f107d6))))) (q (q (q (q (w 0x19ea659ccb30766 0xbd2759c66d0996 0x3bce2fe83f707f6 0x84c10a8a99149d) (w 0x22527a2c6010422 0x38742334f7f976e 0x14844de8aef08ca 0x392459987670eda)) (q (w 0xe12984430006 0x1fec3f8874509f5 0x94c2b9816b0b0a 0x2e1602e8b8489f7) (w 0x3d12165c2cb1125 0x381c5d44e1d9de6 0x2dee0a18b7a9c0f 0x19645b28f331265))) (q (q (w 0x90c3154f338a32 0x2d9c2c88399071e 0x1b3c32c85cd0aee 0x3dfc3678f328487) (w 0x23221c7c28b1126 0x27e423381ab0afe 0x1c645c489bd01f2 0x1f3c3e38aef0c72)) (q (w 0x2d944998b330cfa 0x15fe063844304a6 0x228211cc2390635 0x50c6f84c8d991a) (w 0x1b3c1c78c8c9be3 0x3d8a646c6591efe 0x21842d0824b086e 0x1c3c31a88d316f6)))) (q (q (q (w 0x6446318b331296 0x24cc3e58803117a 0x2186221828b11ba 0x24cc31a8df30f95) (w 0x237442081911666 0x1464430828b0886 0xa2c45e48418d9e 0x1f32420c84110c3)) (q (w 0x21026f9ce590dea 0x3dfc1cf838f191a 0x1964121857e871f 0x2882420c2630d9e) (w 0x396657c8c8d8c6a 0x33642c885091731 0x3cce2bb85cd1b96 0x117442084cd0afe))) (q (q (w 0x1b3c07886590902 0xcac233484184c6 0x1d845098a251c4e 0x24540b58e2793f2) (w 0x110c1bd84c50486 0x90e2cd80c704c6 0x3ebc509816b13f1 0x3d1606389790ece)) (q (w 0x110c0b58af91c4d 0x113257cc253018e 0x3e40b2870f0ea2 0x3ebc1bf805f13f2) (w 0xba41768af911ee 0x31c22182531e8a 0x13347998e278a42 0x117442085210486)))))) (q (q (q (q (q (w 0x98c07886590902 0x5bc4da42438b36 0x27e417482ed0336 0x24ac5c489790506) (w 0xc942338fe50f86 0x66e12980c70886 0x15dc2e68ea313f1 0x23040cd88c906fe)) (q (w 0x19ec12188c7098a 0x166c06386cf0cb2 0x210632c857e8487 0x13a418d820b17f1) (w 0x2f1c16a81330562 0x3d144b58ad11526 0x26d6063844304a6 0x27e438c81ab01f1))) (q (q (w 0x24cc1bf8b330f9e 0x2fe6063844304a6 0x293a74bce971265 0x26d2751c34d0312) (w 0x1964420857b0aee 0x2be448a48418d9e 0x26d62908e27098a 0x1d4407c844d0e1d)) (q (w 0xa0c4fc81650356 0x3ebc1bf82e905da 0x31c22182531e8a 0x16ac1088936889b) (w 0x13a41a6856b149e 0x26f44a2897b0912 0x110c07c87110e1e 0x1132713c577018e)))) (q (q (q (w 0x19ec42089b50af6 0x21062cd86cf0cb2 0xd417687a50c71 0x2eec2bd867d15de) (w 0x2d944998e971666 0x94c06384430afe 0xbb40ed81748f4b 0x25e44fc805705d2)) (q (w 0x23247d7837f1c4e 0x383c4608fbf0336 0x143c29288a702ae 0x196442088c70f4a) (w 0x90c2cd80c70d9e 0x5ac1928e5882eb 0x90e2268bf88337 0x1136063891714ba))) (q (q (w 0x1e960638a5d15f1 0x210636786591c1d 0x23e2226c175089a 0x1134121819b14ba) (w 0x11360ba80c70886 0x217c34682d50471 0x16c35a813312f2 0x13a45d882b11f5e)) (q (w 0xd4c7df85a91c5a 0x231c42088c11676 0x1964221844d1196 0x5d60ba80c70d9e) (w 0x236211cc5251d2d 0x1964707844d8516 0x1e7a420c1750d9e 0x365c37749b58516))))) (q (q (q (q (w 0xa2c2bd88d300be 0x10c7c382848ddf 0x293c5d48189008e 0x25344a28489069a) (w 0x22a4287870f02ae 0x15dc11c8e9701f2 0x110c46988db00be 0x8e64da86ef0516)) (q (w 0xa2c46e8e2f11a5 0x21042268239136a 0x5d443081750886 0x5d67bf839f071e) (w 0x90c2bf85210f49 0x8e42bd82428473 0xe7c7bf86cf0cb2 0x313c79686b48473))) (q (q (w 0x230415884c509ba 0x229c2b985a90d7a 0x90e32c8b650a4a 0x142428086751ec1) (w 0xac41f386b51182 0x55c1218ad106fe 0x94c5b28525114e 0x31c11c88c71196)) (q (w 0x1b3c7bf839f0cb2 0xe3c0ba866d0c86 0x8e6145889282eb 0x90e29282ef1775) (w 0x1ed20bac1750471 0x1f0c3df8b890fee 0x24f42db87b486ff 0x1f3c3e3863d1712)))) (q (q (q (w 0x110c549848709d2 0xe7e1bf8464871f 0x33320bac1751129 0x2e2413743e78bca) (w 0xe3c49982b10f9e 0x289c3da438f82d6 0x28e46c2444d84de 0x1664136457f8a5a)) (q (w 0x1af65cb80f88b53 0x1a22377c157114d 0x2cca3d2c0c91c3e 0x328c3c94841831e) (w 0x236e129824290c3 0x3241968c8d0f49 0x17bc2f68e548f4b 0xbae17586c70d8a))) (q (q (w 0x19842c78f570b29 0xcf40c08594936b 0x28e602385b0944f 0xcdc1d784210c55) (w 0x2b462c7868b0f22 0x9aa57cc6611ac9 0x2464263825314ee 0x335c3258ad0898f)) (q (w 0x29de2e68661172a 0x2b4619e817d1b11 0xb8a59dc7dd0a8d 0x24f45bc88031de2) (w 0x5ac2b987670ed6 0x215c78e4b6584a6 0x2fe633e8abe9763 0x328e515897f1e39))))))))) (q (q (q (q (q (q (q (q (w 0x24f42328c1f0f69 0x16c23daca13137a 0x3e7c35d4c1f9f42 0x13a46404cd793f2) (w 0xc944de893d16a6 0x2b6619b8ad89903 0x74a4fac64b13e9 0x192c3468ccd0bf2)) (q (w 0xd941d74d658baa 0x1464063896a9b0b 0x22740ba81451126 0x3acc43a866d1c1e) (w 0x34aa6cbc6cb112e 0x81c3114d2b8bee 0x365a103c5f91f52 0x267414b4d978cb2))) (q (q (w 0x387e2628896933b 0xb84713cb651d1d 0x26764ce867a9c5b 0x3412717c9b91d1d) (w 0x20243af85b70fee 0x228272ac16b04de 0x365c44f81751c5a 0xc0c4f48a309b2f)) (q (w 0x224a518c2e11522 0x51c0304d979b2e 0xe640f0862a80c3 0x15dc66c8b490b22) (w 0x15dc66c8d471c66 0x19146e48b948733 0x1b2c2e686610c86 0x392416b8de09b93)))) (q (q (q (w 0x5a44958e8f1852 0x11944e987c302ca 0x30a60c882530886 0x1db419887e31965) (w 0x374c1708aff0a32 0x34d461480c90182 0x132c47c82530322 0xbec221899d052e)) (q (w 0xe64274857b02ea 0x19ec22e85cd1b96 0x365c33086cb1b92 0x32ce00481828663) (w 0x51427484431321 0x383c3cf817511b2 0xcc44f888d310f6 0x1b2c6e58dc90cf6))) (q (q (w 0x1642198cd970cc2 0x1f520f0cb4903c2 0xcc4448487b8312 0x228450c889e8663) (w 0x1f060b587c09323 0x9a24c8c4e91321 0x334c5c48c190c6a 0x3d3c71a86ed0f86)) (q (w 0xc943e4879b1cda 0x304064844302d6 0x24a473688108f93 0x25144bf8b3f0cfa) (w 0x13a43f887f90d6a 0x146422187c10b16 0x1f06192816b02ea 0x2d4c3dc897f13c9))))) (q (q (q (q (w 0x18f435984e90cfa 0x1f2415c87c10b6e 0x196430284430336 0x1f060ba85190d96) (w 0x227a408c3531559 0x1f240cd47c18f82 0x1f04158889f0886 0x2a623e0c3311126)) (q (w 0x13a45a647c9841a 0x19ec32186b51142 0x19643ae84c91a8e 0x24a644e81750d96) (w 0x2c1c3fd8b89159d 0x264432186b10b6e 0x1d742648d470cf6 0x5d4192816b0cb2))) (q (q (w 0x1b2c49482b1113a 0x224c44f83310f82 0x16445f78b988f83 0x19645ca864b16ce) (w 0x9a2494c5cd0d96 0x15c40b185a31c2a 0x22822d1c58f0b26 0x1ee24c8c1751022)) (q (w 0x168c18e84630d7e 0x245c1a982530322 0x110c4c882970992 0xe64274817505f6) (w 0x196433d85cd1b96 0x24a415886cb1b92 0x23622d1c45d06f6 0x237414b84c91022)))) (q (q (q (w 0x37241cc867b0b46 0x11743e085cd1b96 0x1964198817505f6 0xe7a198c8910d96) (w 0x3cec4d1439f8886 0x11943dc897f0a32 0x3acc44545a38886 0x168c4e947c191f6)) (q (w 0x11943e18b8904de 0xbf40ba45a38886 0x218455142fd8a32 0x1cf43e3881f1e62) (w 0x13ac17e87c10f6a 0x166c32c844309e2 0x18f44ce85b702d6 0x5d4336865905f6))) (q (q (w 0x1f0628c893285fb 0x24641168db3071d 0x1d7c4a287bb0f82 0xbf4158826f0eb2) (w 0xbf60ba869302d6 0xe3e325867d197d 0x21824c8ca5d1245 0x213c7988aa3142e)) (q (w 0x1ed439e87c7103e 0x146427884eb1322 0x1842430c16b0886 0x179c3da8991903e) (w 0x218448c8917045a 0x1ad42db867d073e 0xe7e0ba84430c7a 0x9bc3ac89450f81)))))) (q (q (q (q (q (w 0x36cc7c747c182d6 0x246448b822d0f9a 0x1194233832b0f82 0x28ac4bf87bb144a) (w 0x9bc3ac875f0ec2 0x110c0b5839f0562 0xe7e0ba86590d26 0x22723e0ce2d1245)) (q (w 0x13a417e45a38b46 0x227c0ba816b0b46 0x13a41cf42fd8662 0x227c0ba816b0b46) (w 0x20e217ec33105fa 0x2284129839f96ca 0x3dd444b889f1d66 0xbf632c82fd0b47))) (q (q (w 0x26423e0c7c102e9 0x1ed631e87b50b6e 0x28ac4bf82571be5 0x9bc33e87591a82) (w 0xcac3da82b11caa 0x15cc2f38a21065a 0x5d4116816b0886 0x19b470788968f6b)) (q (w 0x64c45048618cb2 0x9543a285bd035e 0x1e943e1837f04ae 0xdfe0b5846513a6) (w 0xdfc27487b51141 0x19640ba84430f82 0xbf41988861113e 0x383a17ec6590b46)))) (q (q (q (w 0x14cc2b2437f8cda 0xbf444845a3883e 0x264104824e85fb 0x3eb40ba42098142) (w 0x1b343dac89d0f4b 0x2b7a17ec2fd0f83 0xb740c581af0eca 0x1d644a28932835f)) (q (w 0x1bac7b4826910c3 0x94c0b584431082 0x3240608519035e 0xf246ce88089323) (w 0x1d9a404ce410bb2 0x218413546258c4a 0x3c43ae8174933b 0x210400186248ebb))) (q (q (w 0x94c17081911d1e 0x5d434984431246 0x22842748c288007 0x19640ba82b10d6a) (w 0x15fc1d746258c86 0x28d43bd8d8c8aff 0x21024e9c1750886 0x95c4ce49f184a6)) (q (w 0xc11689f113a6 0x351c31281750886 0x15ec3d286590cf6 0x131c0a888b88007) (w 0x8b472744c79232 0xc29284c7133b 0x19ec6a382970c4a 0x15ec0ba865905f6))))) (q (q (q (q (w 0x1d744cf88970f4a 0xe19882fd0f4a 0x229c0a88c4f0afd 0x190c323880911b6) (w 0x231c2628e0f052e 0x110c3d280031182 0xbf40ba865905f6 0xbf655e8a0e8007)) (q (w 0x1d9410e44c79d1e 0xacc4508d351d1e 0x393c12982670572 0x351c451822d05c2) (w 0x3240ba86590886 0x267c44880c70182 0xcc400180c70f4a 0x99e70e8ce28007))) (q (q (w 0x364c30883b70b95 0x172e1a68ba88aff 0x121a001c7c10005 0x13744ba462595e2) (w 0xe00188928ebb 0x20c23d2c0091c0d 0x3a0c1c14809878a 0x202640486b08707)) (q (w 0xdec4cfc4cd1a8d 0x146e28d88b893a7 0x104c11682e1146d 0x41408482670a36) (w 0x12046a38ce30bca 0x227c133c51905f6 0x1964240845d13a6 0x146e0ba84430336)))) (q (q (q (w 0x146c4518ceb1141 0x38745e3451b8886 0x42412988db1166 0x351c2bb84cd020a) (w 0x110c240845d0cda 0x274e48a837b05f6 0x2e243dd8f410afd 0x3c3411687c30f7e)) (q (w 0x179c1f485230a42 0x146c48c89d3122e 0x5d40cd86590d26 0xd1c4da419b8886) (w 0x146a2bfc0090a37 0x3df456d49d38016 0x132414b49f18bb6 0x5d432c82fb1a8e))) (q (q (w 0x7a42cb419b8336 0x228c53288a083d3 0x267a0cdc1750336 0x267e1bd848108ba) (w 0x26f423182531cf5 0x2ef43ee87db06aa 0x3d3a507c4431da6 0xe9c6e98355154a)) (q (w 0x118427884eb1f7a 0x1f22230c443141e 0x12c1ba81a307ea 0x22cc70e85ad0b56) (w 0x99c082810911b6 0xbec2408d470aee 0x227a082c66d06f6 0x41444e88a31322))))))) (q (q (q (q (q (q (w 0x5d40cd8659133e 0x1afc69a8382820b 0xfa4291852104a6 0x118448b810986a6) (w 0x1a4c22181051146 0x66a082c19b0182 0x13246a342679eea 0x99e082865904ce)) (q (w 0x99c45181091141 0x66c06081050a82 0x44a082c6930886 0x414448410989a6) (w 0xc744da41058f82 0x99e1108f688337 0x2eec3e38635048d 0x91e19284431266))) (q (q (w 0x224a1c1cb4117e5 0x36cc4994105820a 0x1e6459f8945104e 0x17c1168c470f5a) (w 0xcc4082800288c3 0x4162f48ec68007 0x263a198c16504d1 0x138c22d45e98e8a)) (q (w 0x271c13540b7816e 0x3822271c25305c2 0x21e0458087042a 0x3aba35fc4ad1cad) (w 0x196c6a347c1894e 0x661dd80188f93 0x383a4c8c6d11c45 0x1b5c683499f8cb6)))) (q (q (q (w 0x283e3348a26936b 0x7da043c20f010d 0x100c67b41f7832e 0x1a1e17486869433) (w 0x3e6a171c16b05c5 0x2fc47234a278da2 0x1964366837e946b 0x2a8e02f80f894cb)) (q (w 0x2a962e68d6d1729 0x5d47d68a651139 0x11947ae8932955b 0x1db44de8c8715de) (w 0x644142898d0ece 0xb842218917122a 0x4cc5f0498d9f5a 0x143c7b9885a9683))) (q (q (w 0x3dc49981330282 0xa143b6871715de 0x131436688a10322 0x5d41708693131a) (w 0x6447d78284931b 0x5d47d682e1122e 0x10d41d14b4d8af6 0x504026834d10b6)) (q (w 0x2bbc07b80f90912 0x644142876d0e2e 0x26345a684c51142 0x5d41708443155a) (w 0xa3c43a498d912e 0x2244001898d155b 0x2d364de8ee2931b 0x119a2f4c5e90f45))))) (q (q (q (q (w 0x251460e84891dd2 0x1c3c29089bd129a 0xb845518e970e22 0x2d960ba844300be) (w 0x251460e8f311d05 0x20a440e892b0e8a 0x3dbc7414bbb8886 0x1cec4a68945183a)) (q (w 0x2eec7af8381036e 0x2d9c2ca85b702c6 0xe061168443063a 0x26344488b651559) (w 0x6c0ba498d8006 0x16c07e498d931a 0x2de41714b658282 0x17e41674bbb9456))) (q (q (w 0xd1c2178bef0c42 0x15dc667858f0302 0x2ef62e686d10cca 0x9b25f0cb5b0e1d) (w 0x51443a4c1982d2 0x1bd429084869853 0x1d9c3b68c8715de 0x12360c8848d050a)) (q (w 0x1bd64db8635177d 0x26de1b681a1149d 0x10fe02c8141087d 0x2cfc4de88271ea5) (w 0x3f142058ef70f36 0xe0c0db43818702 0x1d9c63d8a1e8707 0x1acc64084e90b6e)))) (q (q (q (w 0x216a50fc3250d6a 0xffc2068629047a 0x504694885a881b 0x1eb463084e90266) (w 0x287c16785f9081a 0x143c29185210f52 0x19643668443048e 0x91e192817505c2)) (q (w 0x3bbc0c582590e95 0x1d9c39e82850502 0xb3c3558206881b 0x91c325840d1902) (w 0x227c1928b2b0dca 0x110c06280bf00be 0x5d417086cd0176 0x14c59542078cda))) (q (q (w 0xe9c2058460848f 0x91c4b28f890a42 0x227c45183251432 0xb84221869300be) (w 0x21d42a0820702ea 0x1964366837f112e 0x2282103c28f1122 0x31405f889f091a)) (q (w 0x18943b742478886 0x91c43a440d8a4a 0xa3c1708891040e 0xc0ba87b5131a) (w 0x6d40798306840f 0x25341168b790ef2 0x2a9414288a30ed6 0x228432186450322)))))) (q (q (q (q (q (w 0x19643668a65133e 0x6445e9424785c2 0x2864290838088c3 0x15dc451822d12ca) (w 0x17c23088a1177a 0x11743498247112e 0xb8432c85410886 0x2634448887502ea)) (q (w 0xa3c10380030f6a 0xbbc71340038006 0x91e17084c6840f 0x1daa1c0ced50b05) (w 0x3a9407d44618f76 0x1df44a6894515f6 0x1b2c6a3448d8ef2 0x5d400d80028c4b))) (q (q (w 0x5d617086c68007 0x15a2162c2230589 0x3a355c5010a5a 0xb3c5f4476f86da) (w 0x148c72d42cf8cca 0x1eb625f867a8ccb 0x24e43608c8f1555 0x18bc3f388571cc6)) (q (w 0x23c44d788f48f6b 0x284c49e844c92cb 0xc44c444d82d6 0x95c64e826c931b) (w 0x250e4a180f6943f 0x26ba555ca131c95 0x230c4638b2b8d9a 0x385c6c883ae977b)))) (q (q (q (w 0xeba355c6ab0ade 0x1a2c4184bcd979a 0x372c70984cc97a7 0xe625f4c6250b9a) (w 0x17346e58be9135e 0x33821ccc66d0d96 0x24b407b4be9869a 0xb423b4c7b8a9a)) (q (w 0x321e1a2884b1903 0x3c4c1818267060d 0x32762bb8a9e84cf 0x1ed2242cbb90909) (w 0x121c2a684490826 0x1c644a287e70a32 0xdd42d747b58e1e 0x105c7e687149773))) (q (q (w 0x22725b2cb6500b6 0x8a47894ce1828a 0x15dc0be884a99d7 0x341e283889899ef) (w 0xc22670cce101ed 0xd22675c30319d6 0x71c7b44d298782 0x9aa133c26719d6)) (q (w 0x21ec4eb4ceb84aa 0x2caa43dcee718c6 0xc44c8d418cda 0x365e7d08a4e9b1b) (w 0x3dc6708ba111cd 0x3b9c3ea89d699c3 0x344c0c488e70a32 0x25344a2897f0506))))) (q (q (q (q (w 0x94c6c68ce10e1e 0x25144bf887a8fab 0x2074705487b8a32 0x1f5614887d493af) (w 0x3484670c87b0e1d 0x2cac46888d91b1b 0x1f5446a866d0522 0x234614b87d58006)) (q (w 0xba4243844b0b51 0x94c141818f0a32 0xc5518bbc8b53 0x1aaa5dec5410cda) (w 0x12ec28386ab82ae 0x367636788c3114e 0x1f2422686ab1169 0x37ce36784bb0a0e))) (q (q (w 0x16b41f98dbf1dc9 0x240c2bb8399149e 0x37cc45781571cde 0x196424088711b3a) (w 0x2344367866d0006 0x25143888a1314ca 0x6244bc82d512fe 0x1f54387894d0506)) (q (w 0x2ef44b24d9d84a6 0x19b43ea80031b3a 0x29942a088d10d9e 0xe1c004819a92cb) (w 0x16b41a683f306ea 0x19b448a8577149e 0xa0c0c485a906f6 0x25145d18e6f12f2)))) (q (q (q (w 0x1c3c38a8a13129a 0x2244551805f0e22 0x259412987d50902 0x259633687ac8337) (w 0x22645dec6cf112e 0x16a46eb4d9d8006 0x1c3c509894d128a 0x66c6ce45a98e22)) (q (w 0x22a20cdc8d10cb2 0x12ec28388710d56 0x1aae367800311aa 0x25fc355887b11b1) (w 0x234c551870f128a 0x22f446886cf12ca 0x19643ea819b11aa 0x360a0cdc8750006))) (q (q (w 0xcfc1d746ab8972 0x11f42058bca8fab 0x20ec22084490f52 0x1e1c1994871890e) (w 0x5ac0b28de09153 0x12ec3e4883291a3 0x66c05d889d0d9a 0x236625d889c91ab)) (q (w 0xdb43f24bcb8c4a 0x12fc1d183a508f2 0x114c3e2800e8fcb 0x11e423b80250ca2) (w 0x1f9633684bf0fca 0x344c6918abd1499 0x22526c1c51905c2 0x37866c18d9d8522)))))))) (q (q (q (q (q (q (q (w 0xba42cc878b036d 0x1b943e789731256 0x1e645c3835510e2 0x17c50c85190e76) (w 0x1666448865910f6 0x13a4769887b0fb5 0x2f406180bb0b32 0x22522ccc8a31bc2)) (q (w 0x23546c18599177a 0x2f2a2ccc19b0cb2 0x75c11a48718cb2 0x9a40db818b031e) (w 0x224444f816b1382 0x2984079814304a6 0x1cec3ac8d9d0732 0x21c46c1887b0e1e))) (q (q (w 0x16643028625097e 0x2f406186590902 0x5046b8419b8336 0xc0cd8898846b) (w 0x94c468419b9126 0xac01280988733 0x21d2438c3490b33 0x112424348d18336)) (q (w 0x1b7c38580ca91ab 0x1c2e22584868197 0x2866176818b15bd 0x217e116823110bd) (w 0x298642f8bd91199 0x22aa029c0530dd5 0x1fc04c4bbd8a4a 0x35c61f783ae9797)))) (q (q (q (w 0x1ddc7a54de18782 0x27dc6f9c56f1c2e 0x12f636884bd0a0e 0x333a4fbc3491b5d) (w 0x271c71d4e098cc2 0x382e1298e3a938f 0x173419c8da51a61 0x114423a4da58cc6)) (q (w 0x384e33185031c1f 0x284c4a2897704d5 0x387607b87110e1e 0x48c2f985f10e05) (w 0x1c9c42b86c90dc6 0x112c02a804f00b2 0x330c3b6892b0c5e 0xbbc0c88e91081a))) (q (q (w 0x17540f186268247 0x1b266eb8a8c881b 0x1ac468e8c1108e9 0x325c73747038cc6) (w 0x34143fd87451712 0x644129816b09f6 0x223c09c812289f7 0x48e43a848116fe)) (q (w 0x225c177805f0d91 0x12045bf888f0272 0x48c450896510ea 0x48e14986631122) (w 0x33343fb85b71915 0x9a42fc875f0c46 0xb1e15882c70622 0x200c0d9805505c5))))) (q (q (q (q (w 0x227c3b58e9b02d6 0x1b2612981910506 0x33345bd85711f9d 0x2c8c65e85f710b6) (w 0x35942ea86b505e2 0x2c8a178c6630b6e 0xbc431e86b313ea 0x227c331816b058e)) (q (w 0x224443a86c91142 0x35c431142c784a6 0x192c5ca83110c56 0x142c33d84710b1e) (w 0x372c2e68dc90a06 0xb1c09142f18cc6 0x38ea091c2f10526 0xb1e12984fb140a))) (q (q (w 0x190c32386750e05 0x19d64d3838885e3 0x32447cc868b0fa9 0x1f543458c908d93) (w 0x338c66c85f708e2 0x11c633186250b9a 0x2efc14186331a3d 0x269e7f485b08e07)) (q (w 0x16a628c85a91545 0x1bd637a86370e05 0x2c1a4fac28b1129 0x386c6f94a8d863a) (w 0x11d25cac5070626 0x34ec1374c8b8c9a 0x165c563847c992f 0x2b1e0c88bda88fb)))) (q (q (q (w 0x22e04585330261 0x4c60b683290b0d 0x5e47bc85fb03a5 0x17ee2e6864b0d1a) (w 0x141c3318d1b13ed 0x17ee2fd86c893ef 0x1b260c883530de9 0x17f40d083710b69)) (q (w 0x15940ab853e8deb 0x12e420f85648a7f 0x341605380d89987 0x347e25c84290ac9) (w 0x2a8a06dc0db12f1 0x192c6b64ad395a6 0x173464889ff1b96 0x35b6178867a9acb))) (q (q (w 0x35c625d86630a0e 0x174c6ebc64d13ed 0x198c5ca8cf90d6a 0xc4c2b74b958a0e) (w 0x388e35a88091be7 0x11d46c88df317dd 0x2e54711864d13ee 0x36ba4fbc5070cc6)) (q (w 0x33e435a8c110c9a 0xa1a5cac27701ae 0x143c70e4c119006 0x2e563318b9499f3) (w 0x198c4048d911bad 0x190c5954d918a0e 0x375e2838c911657 0x12ec3318d6f1a91)))))) (q (q (q (q (q (w 0x2f146c78dae9adf 0x363e28386630faa 0x141c3318b2b0d69 0x25141a68eaa9657) (w 0x62438785af129a 0x293a5b4cb6901f6 0x2241fe4daf8372 0xb1e71782c69be7)) (q (w 0x293270ec21b060d 0x388e17789731dae 0x74a70ec2e51c39 0x78c127423d847a) (w 0x2acc31783e883c7 0xce4260847487d3 0x198c64586b49567 0x328e0c88ca29917))) (q (q (w 0x17d2711c5251c45 0xe9a101c6c10406 0x108c1d745f58812 0x269e1a689a69c4f) (w 0x1ce2211c4231b3d 0x120c2cf47958f2a 0xdc74f44838c66 0x3dc243848b0022)) (q (w 0x542c54d9f81f6 0x384c1d7458b8026 0x38be46888889c5b 0x21ec4b9870f1b3d) (w 0x11f24b9c51905c2 0x1bbc45f41e983d2 0x1bbe6ea83a488fb 0x367e1d280410735)))) (q (q (q (w 0x3c52144c2891125 0x17ee36885070bf6 0x121a719c1c10749 0x2ea2332c4890cca) (w 0x3cba71ac6490ca6 0x163413d4e3b845e 0x23841f488ec9c83 0x264c367851911d6)) (q (w 0xb841634e478d96 0x23e447b88c111a6 0x299c1f488cc858f 0x232e24088c71196) (w 0x234c47d8519048d 0x91e47c88f51182 0x94c170851917f1 0x230446982c70322))) (q (q (w 0x232a163c8f911ea 0x231c46088bf0246 0x1b2445041239c8e 0x48c5fcc8971197) (w 0x234c36488bc8247 0x48e09188bd91ba 0x231a469c51907d1 0x23766c189170d92)) (q (w 0xb1e0918663058e 0xb1c36588dd048d 0x8ca091c8bd0246 0x12ec6b6424798ce) (w 0x141c163c6630d9a 0xa3c43c41238246 0xd4c75488c6917b 0x48e09186c913ea))))) (q (q (q (q (w 0x18dc2418ce70501 0x48e09188a08907 0x14642ce8d231955 0x48e09188968b3b) (w 0x48e09186cd1ae2 0x5143dac7b501f5 0x23762cd887500be 0x98c45e814512e5)) (q (w 0x22f446e8896917b 0x19b42d388d10006 0x22f644e86cb0246 0x2fcc7af8581036d) (w 0x2e8c5bc8413045a 0x51c42d48dd8f76 0x25ce6c18892828f 0x6123dac05f0f69))) (q (q (w 0x1ed447d4c67845a 0x2244614887518ce 0x22f42cd8973051e 0xbaa3dac89d0246) (w 0x27d446842eb945e 0x225245ec1230f6a 0x1ed445e89738526 0x1ed46a081228f6b)) (q (w 0x38dc31b8a208247 0x2f8a3dac16b064a 0x190424d48bd8bee 0x28be4c08c369443) (w 0xee2238c6cb08e1 0x7341d4842b0c06 0x9642e0869c8773 0x32ae0c58efa98cf)))) (q (q (q (w 0x1de46a0c94d1a25 0x1fa411683dc9ae3 0x1f4c06543dd94a2 0x1b5c45140cb8dca) (w 0x1b0a1eec3dd113a 0x2e244bf88491fba 0x94c13584e30eb2 0xf7444844e38cfe)) (q (w 0x13fc2b343dd852a 0xb841ee4e478a5a 0x1fa408a888e87bb 0x171a725c3dd14a2) (w 0x14dc1bb43bd877a 0xa0a72ac49f0942 0x94c05e80c31956 0xbb40cb8bd49caf))) (q (q (w 0x16b459085aa97ab 0x28945778f8a9643 0x2b1272cc4430e2e 0x462731c63b0c8a) (w 0x49609280af0546 0xeac1d687770879 0x10cc67a88088eef 0x39b6280868b0eee)) (q (w 0x26b444d4e7b88a2 0x3a5e1d583ad087a 0xc1c309cfb10c25 0x243c2f3823105c2) (w 0x19bc472891110d2 0xdfc2198809133e 0x196435885b707fe 0x1a2c2808e971d3f))))))) (q (q (q (q (q (q (w 0x24141a986749d2f 0x1894440886700b6 0xeb421e877711e2 0x1dde32c83ff0756) (w 0x8c42f386130609 0x219c482890705c2 0x267c3238e6d11c6 0x1ddc1bf84331012)) (q (w 0xac42db8e970006 0x1a2c32c86b50d62 0x55c2b283ff0266 0x14042b4815502a2) (w 0x184e3318e7a860b 0xdda3bbc0031135 0x49408c849d001a 0x18ec6d041258546))) (q (q (w 0x1e6a092c1250d6a 0x2bc0744da19556 0x4943388da31ab6 0x1a2c1d684551b16) (w 0x2be2808569060a 0x4cc21c83131d2d 0x1a2c28086590d6a 0x20a43c18d809cdb)) (q (w 0x239448785e70c1e 0x177c488815d0f92 0x16dc0f78e6d087a 0x196435a86b10562) (w 0xeb405788b11106 0xffc2b4868b0756 0xc18285010aca 0x3a7c18986b48bbf)))) (q (q (q (w 0x39b621a81330cb2 0x15942b4868b0bbe 0x39b22efc0030a02 0xc2b285690d16) (w 0xa3c46b4e6d8a02 0x231448785b709f6 0x196414a86250d62 0x368a46bcf15121a)) (q (w 0x362c09286710202 0x39b421e88d708aa 0xeb400185df02b2 0x15942b4868b0756) (w 0x2262092c3050a02 0x2bc0ac843d8c26 0x49428085690aca 0x139c1518968815f))) (q (q (w 0x140434584511a6e 0x2abc42a8a088547 0xd4c09087250e4e 0x241408782ef0a4a) (w 0x19ec323866d09ce 0xa8c45788ff11e2 0x1a2c05786590d6a 0xc1428085690266)) (q (w 0x10d421e40af824a 0x14042b280af024a 0x50409b885c815f 0x22ac09a8862821f) (w 0xb3431e4121821e 0x23c2151c5d5024b 0x3a1a02dc86700b6 0xd8c24d42cd87e2))))) (q (q (q (q (w 0x10f6189863c860b 0x177e1f583c5075d 0xc12309c32518f9 0x3132182c52f095a) (w 0x126a392c4ad0a5e 0x5ac65a48d78ca2 0x2826071800e92d3 0x2652626c52f1a71)) (q (w 0x14ac05749958c76 0x18ee31d8a2098fb 0xe8a510cc7d075d 0x37541d7852f1ca2) (w 0x12b463e8c6f001e 0xc4c5f74cb58daa 0x1374214803d073a 0xe761b584ad0daa))) (q (q (w 0x1ac25fdc64317f5 0x27665fd899513b2 0x27646bc85d91b6d 0x10a425686d50a12) (w 0x32d4007839d06d6 0x12b436a8a20873b 0x288600480e893b3 0x2fee28e85ed0d8d)) (q (w 0x31407e801508d1 0x1f744de87e70e32 0x34e619c8592996b 0x362e07d801101ed) (w 0x394615e82b51cb9 0x2bec60e8d8b0dd9 0x362e3bc877d129a 0x5f42ca80250389)))) (q (q (q (w 0x2f8e3368be29cdb 0x280a198c2bf0661 0x185c0d883b503b6 0x89c11682c0876b) (w 0x19fc72f42c1876a 0x2adc5c243b585c2 0x45615d8114970b 0x36a72fc2bb0601)) (q (w 0x7446240db84a6 0x1ed43198ee29cf7 0x3a5e36b8d469d0f 0x3822697c65b1a5d) (w 0x21345374e098b9a 0x53e0a785289d3f 0x165a294c22d0769 0x30479045978bb2))) (q (q (w 0x3abe22384649d4b 0x303a759c4e91625 0xfac1bb4c0f8a1e 0x3b4e7dd87229d8f) (w 0x32925fbcbf70a8d 0x31c7434ca585d2 0x3b5e0a189de9d0f 0x24d618f85bf1269)) (q (w 0x1d7a4b3c62d12cd 0x2eee12987591776 0x1222772c6dd1a8d 0x55c5a546e78dce) (w 0x3bc617784c69dd3 0x15a26cbc66d1b2d 0x13fc2b44efb8786 0x3c764ac8c529e1b)))))) (q (q (q (q (q (w 0xdd2790c6711385 0x12bc24d4d259a4a 0x3845144f2d8cde 0xaf478944b18962) (w 0x94c15d8d4e9453 0x3cc62df869a9e5f 0x3482799c37d0b05 0x24d2690c76d0e2e)) (q (w 0x314375493589ee 0x8443004f3b817e 0x26a7a0c5b10b56 0x200c5d84f4580f6) (w 0x3a525d8c76b1256 0x19ac23a4e9580be 0x3d4e32d8ac49e97 0x11945b089670f7d))) (q (q (w 0x3d5e3368f4092cf 0x11d27aec66d1751 0x1abc7714f61897e 0x356a7b1c4431546) (w 0x38345624f738a56 0x34e069847a9c1b 0x1a371c0bd0dc5 0x1aea7bacc1d12f2)) (q (w 0x1f7a373c4430dce 0x5ac50f4f7986ca 0x26ec2314a1f817a 0x6da4ddc9bd127a) (w 0x13d42a7478f8f1e 0x3e1e1b788bc9efb 0x2b4a7c5c191179d 0xc46404ad384a6)))) (q (q (q (w 0x36a619c8da89903 0x34c27c7c5cf0b1d 0x14d46d14da99b52 0x2a0e15d8a829f33) (w 0x1c0a7cdc22d1da5 0x3ea381c19106a6 0x666028819917c2 0x1f525f0c1cd0c01)) (q (w 0x288c25084d507e2 0x126a7cfc671089e 0x3e8633885ab07ee 0x3ea61f983f70939) (w 0x3ea65bc05f196d 0x28e45d44fab80a2 0x19c41b78a6c9473 0x1066335841894db))) (q (q (w 0x10624dfc505137d 0xadc655441988a6 0x3ece1ef87929f63 0x121c2448ef51e49) (w 0x3c961d983329deb 0x27da7ddc6cd163d 0x100c76549f78daa 0x3ef62958da29d97)) (q (w 0x3efe21286d70ac9 0x1f526c4c65b1b11 0xcec0694fc58a6a 0x3f3630e83a481a7) (w 0x19ac22980d108f1 0x3f3e25989ac8cd7 0x1d3a09dc13b1aa1 0x3de26a8ce1d19d2))))) (q (q (q (q (w 0x16ac7a083a907de 0x24b649687129ef3 0x2e0c2454fe58a9a 0x3aca5c1c94518c6) (w 0x109461c4eb392b2 0x26fc4ba8f550ad2 0x109636b81510992 0x196c4f083391ea5)) (q (w 0xb024bac6470c8a 0x215c58989e7099e 0x24ac4ac8b790f76 0x19fc14287670ed6) (w 0x17bc1da82b50b72 0xb8411689a50bda 0x33f667e8c008583 0x19fc49889811625))) (q (q (w 0x160c3198b569303 0x3d5658988430fea 0x17b415a82bd1bcd 0xb8411689a5076a) (w 0x383e32e8e0e9fd3 0x3512542ca850e75 0x351612d8e490896 0x24ac0c88c4319f9)) (q (w 0x1eb2621cc01100e 0x2ec46dd4e498d96 0x288a6ddc1911f4a 0x2406c4c27984e) (w 0x24ac0778adc9f4b 0x15bc2958f4c81df 0x1e747af4add8ad2 0x2d444df8c388f3b)))) (q (q (q (w 0x180a56ec4a715ba 0xbca11dc6210476 0x210c51587f51e66 0xe2a179c573107a) (w 0x1e842d24b5180ae 0x50c14c45a5970e 0x1e8612c8caa8533 0x5b60b68e011931)) (q (w 0x25923d6c65d0f59 0x1b6433d49658cba 0x8ee11d862a9c03 0x1b0c42b80ef10a1) (w 0x3b6676c892e81df 0x3b62799c34f1dcd 0x12c6924fed8a32 0x267c2bb8be30b5a))) (q (q (w 0x12c5924d258cda 0x25ea7f7c5ab0b5a 0x195a4bdcaa30d5e 0x29c055849f09be) (w 0x3e7c05886568157 0x2ac23c847b09b2 0x15dc3388667089e 0x137e3388f8689b3)) (q (w 0x1b922e7c5cf1eb1 0x3a7a7c3c05700a2 0x3846d14e9f89d2 0x126a7cfc66f096e) (w 0x3fce33784ab089e 0x3d4a7fac5b91ebd 0x12fc69883390ca2 0x147c17386c69ea7)))))))))) (q (w 0x3fe63178f389fef 0x35e419c8c6f0735 0x38453544a98952 0x15dc10885b094d7) (w 0x17fc300867106d2 0x1ff7 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(3,3099287203109908037636),(11,1333091880732368901),(12,3431418694817707868166),(13,92914571714625),(14,8412530502476195242009),(15,7674638256168252850309),(19,66800826099900788803485832),(20,98967322140813),(28,138555311235258),(41,14942191485018731257860),(45,7822320286348798533641),(48,5354796317494725334120294602817540),(50,7969930299079226695815),(62,139105066926284),(67,609136323133382041685091147919),(69,68009715161149553970987158),(71,131401304367238),(72,495449289687171103),(82,15384953880132746117139),(85,4990076945549871644891738849583251),(87,9445872500154973249752),(89,127006949040225),(90,12081062043),(91,117661972979867),(101,309513120224451282288920018948),(105,73752444949314405024342149),(109,34088887427092),(111,14020088513050473570349),(117,117658348617879),(119,549499634591449126),(127,623996137740767002339090776239),(129,9076897086833086128283),(130,34156250045217882449068076),(132,1270067325613359131),(133,9003042556543501901988),(135,711647910324084761),(138,563003284097769503),(142,8855446076609772716231),(144,864777999537676313),(145,9335079439123485098071),(146,9445872506202152771757),(147,62870636590030026458628232),(152,13134536697924534214661),(157,11806208975237504294929),(158,86871083065377),(163,79171347292193),(167,29017724957496355706208286),(169,76473450326598463895363729),(173,869283245211238424),(182,32644723813277031559536645),(186,210014103650369),(187,10773389486384832880644),(188,1139536614974136489),(194,436896996973215769),(195,125355601207437),(201,31131979875570177766735876),(204,3800358069446904061959),(205,9335092931777203462169),(206,1715922041267961924),(212,130868618329269356206637097),(215,4169419059958408142889),(229,220455974060076),(231,138555311210669),(238,11363685274753373192237),(240,73753182891143742128267432),(241,8855301950424768430248),(243,1135039063399170225),(244,332154806985943009991273135773550443397288),(251,1612459097813557295),(254,170427658133519),(256,8117540287063462060180),(257,945896811228035281817214500927),(258,128452426897000134244352014),(259,3800484189479333339167),(260,4868293345967529398097962876371080),(270,402911437705313977339673357268952100683780),(274,1387177408666705956),(282,1261048032200433681),(284,1581108),(285,77380144848955765042036929),(286,1085469776657350801),(288,250091091644622525645348741157),(289,47834460471327),(291,33852062992223840661471248),(306,126035018141776923609833493),(307,14906410425564845744160),(319,170428463538214),(323,1909574075458830367),(324,12953395252),(332,4169401061502011777041),(336,126035017979635242799349786),(337,9445872508950931841197),(340,37782695435645196773670965),(341,1139536614974398628),(342,170979897262150),(352,37783101282017120050552870),(353,4575080794195117850661),(354,307028777038107060260615602217),(355,9335079445721897410760),(357,139101174472756),(358,552187756411311228135876927621),(359,9445872497403442348204),(361,138551351550127),(364,3800322047248028737568),(369,886454532439467931273647169540),(373,945893788581395307921410392095),(376,77380587620352031266087112),(377,115154243088435036375621705),(378,67102467322050530428240014),(379,12886466718),(380,1035950524204638342),(382,1400681613432176702),(386,9076811512392852299977),(400,13134590742770001485897),(408,11363757328498919055401),(427,13208332681418627137543),(430,1080969466973855761),(432,6653437517734143567478510691319833),(447,1153055660529426633),(448,7220817623877866079342034374049838),(449,279803768023152502811975254024),(455,1720513061867757662),(457,10330415389651463372805),(459,12101392913613734617113),(460,767540355736882242499033317380),(462,76472860093842898354847876),(463,3800484189479333412905),(467,224306412503116),(474,4612194980714980540464),(476,8892366584155731239077),(478,13429734148748914237484),(483,1661854653530554376),(488,972894631594852500),(492,1477232909882040388),(494,1157563652967759937),(497,436899747228983316),(499,127008760520801),(500,508963389050642505),(514,1837530776884428881),(518,77380587593335930254500013),(522,1080943081916342345),(524,972894630655205523),(525,31132238211055851418157064),(529,8523368653386268418184),(530,1085491219549905049),(536,1013429776953229457),(542,9445872506202152771745),(543,2398355979150169415697),(550,1032519373351505834276999733268),(560,3023159),(568,9335137995816192090209),(571,990910679573102740),(574,8301791526421677801502),(575,77380587570808037050065044),(577,4058747619210361987134),(578,4501501001627026997318),(582,1445703311289425927),(585,1855536378965319712),(586,7969930299079092641925),(588,122608969900183),(590,999917878962077846),(593,1013428127551529110),(596,76473007681313984837451977),(600,1013428126947205273),(606,9335137992516583030937),(611,4169428083101185515561),(620,571997517233665424539738333316),(622,77380587521266241387438240),(623,1085494519158989007),(625,37783101119885884734742548),(626,37783101282031965672456265),(637,486445391383273513),(638,119302783664152),(650,3800322039550977507336),(653,5132016674573996467982646822371460),(660,4612194980714980540457),(670,9002984003701568995476),(671,42539859952037641271460856831965405345),(673,12987070831177568526368),(698,222108194734179),(702,562997787881906229),(703,5132016674573996467982646822371463),(709,1603340847749865477),(713,129757741613220),(715,76473561133181838802059428),(716,7674732831760427630725),(718,56631359103041),(721,77379554481080115649912991),(722,2292184663154700393794776561139737),(723,140753998880921),(724,29319661187915495556456468),(727,130857387475110),(729,8412688192242479177875),(736,37783101318059662709833774),(740,108202661339683947062591529),(741,9076838540035111305287),(743,9003096602489420095684),(744,9003096601389706879145),(751,130306759336135),(756,12138286389664713850905),(762,15052980062794308763721),(765,9335137994716412027049),(777,13134568225872584286281),(786,1139544862318452952),(796,1927607717301207090),(797,1103503968993730758),(798,1153060608667254972),(818,846781817689703084653488947204),(821,990910679572979859),(826,2951807853051380965384),(827,604186074244249553108765049029),(835,60479716868155),(836,11363649242107861958661),(848,114852565098902885036040252),(849,309519165702428369790305640480),(853,8449622216635707891860),(855,2793753),(859,11363577188362718978073),(861,1387155418501259289),(862,169876224376840),(863,1040455223679312073),(868,56630687899689),(879,213856219611140),(880,76168156365348616037376025),(881,14499379546461262888964),(882,218254266122244),(883,3210116313280722411545),(884,15237379927543069704211),(885,222652312633348),(886,224851335888900),(887,8302016736648811282568),(888,15385147558008749203476),(889,176473763946504),(890,9076838540037728886919),(891,1265558230038773780),(892,4612100396326712680473),(893,108312969494662),(894,1482792),(895,419244493120719170118102331269154959671302),(896,3318025),(897,463918595274326057),(898,1715930838434857028),(899,124826092160020613624643610),(900,213861052039244),(901,188022797295635),(905,1261048030589878297),(907,3514649),(908,3547417),(909,3219739),(911,3318043),(912,8412679160296561352741),(913,13577312605487772540976),(914,9445746393866841956512),(915,3514655),(916,968391031363379333),(918,3318049),(920,3252517),(923,3252519),(927,4612100396326377136148),(928,1720443782971269151),(929,217709812637772),(930,3547433),(931,33853465129440271045066768),(932,216057927548972),(933,217707194990636),(934,220458121805900),(935,222105241501740),(936,224854020571180),(937,222657145061452),(938,20804149295),(941,1040455773166575784),(942,633901772974244580690599608479),(945,14056905428455328612372),(946,2548009),(948,3449143),(951,1040442028197036164),(952,218259904036963),(953,224307217989731),(954,29319919527918515348176916),(955,16980295765),(961,3547457),(962,4612235516961863745596),(964,3252549),(965,1783487578738401321),(966,27808430166968156451012616),(967,1771072098454196133896),(968,132504104681649),(969,30830929165428868883472390),(970,2679079),(974,12138466566637774970921),(975,98961750958101),(976,1881766076444584329220),(978,609138741169542762574323712133),(979,1878068121400131634),(980,217709342736460),(981,1896082519909613618),(982,140753998880969),(983,74356907868128919269482655),(984,539804728798110070748749037703),(986,30528992889953937791459348),(989,3481969),(990,4612194980714644938793),(992,1139534415213011077),(994,1108012517093875847),(996,140752992379096),(998,1612350795918647366),(1001,1783494178157273166),(1002,1031444175731146949),(1003,1020100375804530819952653279273),(1004,959377234770149510),(1007,68916741666351189388239046),(1009,3514721),(1010,73752998383163463440081044),(1012,138542827675701),(1013,762589200042650530362150666244),(1014,8449581680390435315848),(1015,8892362091552025682056),(1017,33854018585804027250196524),(1018,3449189),(1019,3481957),(1022,33249260523574189116170278),(1024,1139534415213011092),(1025,3481959),(1028,633901773896676373164203933905),(1032,3800466176181677858857),(1033,33854018585810625662386222),(1034,29319919527915765965029384),(1035,1878060425020194852),(1041,34156213124709237045723168),(1042,170428664815647),(1045,1860053722890649650),(1046,29058949182),(1047,25703202866),(1048,633901773896676373164203933900),(1049,633901773527669425848832401556),(1050,20804182047),(1051,8892344072204908544136),(1052,170431214927913),(1053,14648255077280830267396),(1055,563003283292340255),(1056,3468379744108309454855),(1061,1031448573777313925),(1062,98964435640381),(1068,8855121781692070961176),(1071,756683909819277361),(1072,169880855437397),(1074,8855337954475728314409),(1080,564563529583925776382690467982),(1085,227064654078039),(1108,14315123807345938309124),(1118,9076883578784258318534),(1125,126449676263465),(1128,1139537711398584407),(1129,508963389251969097),(1130,188022797328471),(1131,9076820523440800456902),(1132,14564368480),(1133,47834460495903),(1134,1052283189273656539128162230280),(1135,1603389776487817314),(1172,9335137994715539505340),(1173,3547447),(1174,1589810803387924505),(1175,210015110283326),(1176,210015110283295),(1177,188022797295701),(1178,114860497212371975625351241),(1179,131957436063918),(1180,210013029818430),(1181,110511187443849),(1182,3416421),(1183,34156213174253781957345348),(1184,188022327394355),(1185,3468379737510031597588),(1186,3383639),(1187,3210102804131778953224),(1188,180875971715142),(1189,463922444504735785),(1190,3383607),(1191,2547993),(1192,18858098738),(1193,279252316102795284),(1194,382841706011418649),(1195,210015110307871),(1196,3416445),(1197,15385147574503235821645),(1198,37783433354953239219109968),(1199,4612172460519766794272),(1200,130857387319462),(1201,1720442135448969278),(1202,140752992248009),(1203,309517654545131344502293037076),(1204,3800484180133484503048),(1205,3468379745756368805908),(1206,28412966863747914834059281),(1207,20804755518),(1208,23690199102),(1209,1253440),(1210,623996439824661465305504719049),(1211,188022797295667),(1212,20804255797),(1213,27808503967451399732797460),(1214,69823731201487537983512728),(1215,3383679),(1216,4612194980716926959647),(1217,5839167519),(1218,73752444958323253546483845),(1219,7969952822025367494789),(1220,4612194984565083340848),(1221,4612194984565821636688),(1222,16980279383),(1223,10920801280799883444249),(1224,1139543211977056432),(1225,141304223498304),(1226,1153060609405583580),(1227,9002984002601855197205),(1228,977386677893398592),(1229,119302649348120),(1230,508942496047734825),(1231,1153056759906836681),(1232,3800484193329906098249),(1233,29319919527918515347783700),(1234,4612194985665198800944),(1235,11438089338217015337010),(1236,3137889),(1237,4058720597062372016160),(1238,139104395919575),(1239,140753998979285),(1240,176479804309566),(1241,3121461),(1242,1085491220154228896),(1243,1040457421494280327),(1244,2548021),(1245,126034243351505880654315556),(1246,3416405),(1247,77380144799408472895103136),(1248,10920927384338228887560),(1249,9076838540038265970854),(1250,1445708813008764960),(1251,250083535267882063511752671273),(1252,15827743316089871400992),(1253,8523368657784919367830),(1254,4295295000),(1255,210015110414430),(1256,3449173),(1257,5132016674573996467982646822371475),(1258,9076811512392851906713),(1259,1855614445700350032),(1260,76472860093845647872565441),(1261,563000535318757408),(1262,3800308524903200661512),(1263,29319845709414273399390228),(1264,73752777004220180550230217),(1265,210015110414398),(1266,210014908956737),(1267,210015110283329),(1268,3137857),(1269,4058707070319363227680),(1270,2629943),(1271,1253416),(1272,9445872502354264948909),(1273,175926222913568),(1274,1482816),(1275,76472970819351584565690561),(1276,1387155418031357977),(1277,3137905),(1278,34156213174254881468891184),(1279,9445872508951536042172),(1280,14020088513050473963580),(1281,3320765255823988736044),(1282,9445872513900344090685),(1283,117110136283270),(1284,968358042658816132),(1285,1391679912071176228),(1286,139105066664108),(1287,1031448572972146821),(1288,972890232944377992),(1289,3416373),(1290,9445872508950931939516),(1291,1720442135448969310),(1292,170427859460137),(1293,25692699239112873404039188),(1294,119307279974472),(1295,3726481016211716120595),(1296,711652314142883973),(1297,8523395679932774531204),(1298,3514709),(1299,42041784871396667034535587710961762473),(1300,1819522973297008701),(1301,3383655),(1302,4612194981816908029993),(1303,14130768977492395434037),(1304,423374103127572512),(1305,9335052421375286984858),(1306,56494725369673081465992047972109565956),(1307,4169459608299785142320),(1308,9076838540037124849815),(1309,3137895),(1310,131407076188334),(1311,9445818464105330745541),(1312,73752518749803148616515732),(1313,2398355985748044595232),(1314,77379554463061318557016224),(1315,14094352912690812010558),(1316,1860047126156558406),(1317,9445872512251077558460),(1318,1720563080452825150),(1319,127008962560166),(1320,1253428),(1321,7379454324941129851014),(1322,1535771458297954312),(1323,3121509),(1324,1391681012522254396),(1325,37783433282875301464145940),(1326,3800484189479333339156),(1327,292766964684947476),(1328,1080956279209861169),(1329,74357940935342691024781490),(1330,139103724904649),(1331,963862685744357416),(1332,117108257235078),(1333,65289927264452617086075025),(1334,8523409190731657134287),(1335,208915598639164),(1336,9076811514592278274246),(1337,9076770979995400183955),(1338,138555311251631),(1339,77380587593330981982445756),(1340,4612100385331260833830),(1341,15385147566807594008612),(1342,176480005660703),(1343,14021128846212858519629),(1344,116553870114840),(1345,37781330218939061262123040),(1346,19931840550),(1347,292768063861080096),(1348,2924841),(1349,170428664791078),(1350,13134969048988199067689),(1351,169878908977190),(1352,292766964483670048),(1353,423388948346871828),(1354,2531625),(1355,19647332181198188725927944),(1356,554661822473859659052858130574),(1357,972891882211819653),(1358,292761466791313440),(1359,1031448573777617060),(1360,74357940935341590908985522),(1361,1261048030589820948),(1362,633901773896676373714026905781),(1363,83023128215684),(1364,138555311210671),(1365,15385071001762416369684),(1366,1482776),(1367,3449175),(1368,1724930340168572998),(1369,73752924596187168736092313),(1370,1441205211434975263),(1371,3449161),(1372,2892105),(1373,29319919473868721944264712),(1374,3137847),(1375,549490835746865190),(1376,900803498021822473),(1377,3320765255821304053764),(1378,76171329727819428086251716),(1379,13208332683068834390057),(1380,3449129),(1381,900799093062967305),(1382,76171182104325592368906373),(1383,169328817643556),(1384,9003051565391755419781),(1385,2693463348084249665556),(1386,2793801),(1387,116556621946973),(1388,9335151505515361181897),(1389,1139536614974136484),(1390,9445818456958974992544),(1391,170428463489062),(1392,13134545706772720951337),(1393,4501442454832206561312),(1394,2695479),(1395,1878069770868924493),(1396,1711498158918287452),(1397,1724931989905834064),(1398,131957435981998),(1399,3514711),(1400,2810167),(1401,7969930299079092478085),(1402,11363577184513824161817),(1403,10920927384338698674214),(1404,1139543212245663908),(1405,3449113),(1406,208915598770268),(1407,170428664815654),(1408,4095641104608263618604),(1409,76473634987712128990462130),(1410,563003283091013663),(1411,13134568224770857803817),(1412,8412616123095850721344),(1413,140753999012056),(1414,9445602257235134111805),(1415,11806353092076256960529),(1416,4612077878329515515969),(1417,14020088513050473963612),(1418,19647332235247982129446932),(1419,29319845686892426971840520),(1420,77380550699847784177729740),(1421,12987016787981905764384),(1422,1544788004811014176),(1423,17181630677),(1424,9076870067985174610088),(1425,139103053717710),(1426,11879637126),(1427,37783433354935644885319712),(1428,37783433354935644281241632),(1429,1153060607929000124),(1430,4169450589554852831249),(1431,1531305793096949828),(1432,10367398970685036765209),(1433,423386199231971366),(1434,423386198426689574),(1435,31133049971396579913400340),(1436,2007164),(1437,1873550777609060432),(1438,1950076232515354632),(1439,3514697),(1440,9445746396616224137249),(1441,210015110225951),(1442,194071990485086),(1443,77380144799411771631329440),(1444,73753182891143742128226472),(1445,77379554463065167451390111),(1446,15385039467770878173204),(1447,12101424440460527869977),(1448,12101424440460393521157),(1449,12544240884268099321929),(1450,2007092),(1451,309521886043794948981476966473),(1452,4949474988139360190908788021829652),(1453,27716370470),(1454,210013231210558),(1455,114860497212360430753120276),(1456,37783433354950489835978772),(1457,2140029502323630850052),(1458,34154847944035745501708305),(1459,129757741859012),(1460,71939609054679744297246728),(1461,1040433780048076967),(1462,20804280358),(1463,68916741666347340694356100),(1464,2693517391279912386585),(1465,27716730945),(1466,77380550699847784177467564),(1467,106389641590200916993515552),(1468,3481897),(1469,1261061224729354257),(1470,107598382897330015296585737),(1471,117658348167263),(1472,15200680126069894455316),(1473,15238118617401183158359),(1474,127243611915489679723798545),(1475,99136086609449551411879961),(1476,3547445),(1477,4612172457770383466516),(1478,114861087508179586625601596),(1479,382835107532365849),(1480,2433305),(1481,95668787273879),(1482,42540427879315699914566099891750609045),(1483,2531609),(1484,954875284611965093),(1485,382841706011426841),(1486,436895897461628953),(1487,154487222845510),(1488,105559626096665),(1489,3481929),(1490,2695449),(1491,1481701871268823048),(1492,9076838540037124849798),(1493,436895896656142361),(1494,4501501003276764282912),(1495,756683907134595081),(1496,1400681613432176678),(1497,29319845686869884097691656),(1498,7969952822025031950489),(1499,1581080),(1500,71939609626716073085943942),(1501,11400551763843016368132),(1502,864777996249784384),(1503,391858252256002086),(1504,1035945576267300947),(1505,15975263202941212065817),(1506,1139541013222342862),(1507,74357719596934544566665266),(1508,106389641527147772022104089),(1509,62870046294216368882516103),(1510,633901772974222062692798529696),(1511,20804182054),(1512,9445818464106471563440),(1513,633901773675297423283573186764),(1514,549499634591768623),(1515,8523368653936024158343),(1516,1080943079768596521),(1517,13208332683068834390054),(1518,9445872510601272983675),(1519,8855391997672062066729),(1520,131957436039341),(1521,130857387729094),(1522,15053002578593220976646),(1523,8855301925678172479529),(1524,1477290092405530632),(1525,17249050720),(1526,72239811764105944402854024),(1527,1153060606586691772),(1528,3136320334185749331972),(1529,12101573072442572177416),(1530,3394583752916427022356),(1531,29319919527918515213860884),(1532,126457259679785),(1533,1720437186572705854),(1534,93702081476065156072210457),(1535,106397573627092320303743008),(1536,1612349146651205673),(1537,12987016787981436035104),(1538,13134644785966536564809),(1539,238046415101960),(1540,841827035144207538489986695172),(1541,1441220604597854240),(1542,12544348975607361216585),(1543,9076770979996205047879),(1544,1616840099679748127),(1545,108211847827261846859669536),(1546,4612122919274463871008),(1547,436899197338763296),(1548,11363433067675876753413),(1549,1585320401255964704),(1550,20804255763),(1551,9076879075184429351078),(1552,29319919527918514005606420),(1553,20804427838),(1554,968361341193601156),(1555,8523395679932774604932),(1556,83569393803297),(1557,1572927),(1558,959366236432646278),(1559,1612345298024710185),(1560,767553956336838364962102591492),(1561,210014103674911),(1562,120960709206164),(1563,14020088513050138124341),(1564,1013431426489106636),(1565,9335025395928628043977),(1566,8117540287063797440645),(1567,122609976574111),(1568,123709890928846),(1569,495452590638088233),(1570,118210855485512),(1571,99135643833552435346219033),(1572,170427658084359),(1573,1261030437799796743),(1574,77379554463065167384281233),(1575,77379554463060768935116959),(1576,12987070831176964505632),(1577,1711436585461653564),(1578,1787975782988161030),(1579,7969961827575153287318),(1580,1711436584052031547),(1581,1711436585461653596),(1582,8523409190731657158863),(1583,210014908588079),(1584,2951807851951869337608),(1585,227055460081702),(1586,210027525054511),(1587,7707625171273862973942379900723246),(1588,33852284393686771224117264),(1589,13134568224769045602309),(1590,1040453574143418569),(1591,981902929958609095),(1592,1400679964164792358),(1593,1711436584052072507),(1594,19931742246),(1595,10330559509787811454981),(1596,905307647540011140),(1597,3579091732647238639636),(1598,9445872500154771898583),(1599,1819489987478298665),(1600,990910679572848773),(1601,25636356155),(1602,76473782561672966145056988),(1603,8449626720235536687237),(1604,1071983720075550921),(1605,77380587498748243787415740),(1606,30528513261094473547677716),(1607,14094897806459651350560),(1608,9445872513900143747292),(1609,12101501004952929615880),(1610,1914091971422060592),(1611,1607818055877165076),(1612,10920927381589449711621),(1613,1040449725718405270),(1614,1040457422299799716),(1615,3579091739247999860768),(1616,14094897793815267631136),(1617,1860048775423967273),(1618,25636487227),(1619,940911810001611834206425399388),(1620,33853944789827131770781740),(1621,2140020493476518051844),(1622,4990042280206309504225034221305990),(1623,13208377720165357969481),(1624,250093207781356229803358027796),(1625,810742502202318983),(1626,13023815693936053395461),(1627,10920936402532599889945),(1628,4612235513113841639501),(1629,9003096601389706944685),(1630,77380144655278989489987729),(1631,14094352928081022034014),(1632,115461861591644696692605022),(1633,77379554490089514330611913),(1634,5192923330552647033851778346565820),(1635,4612194980716792643632),(1636,1085487370991157449),(1637,132505782591689),(1638,130857387704417),(1639,1099008066954502308),(1640,604183655912936430039030988932),(1641,1837521980522930254),(1642,138553499295951),(1643,762659319474357767117593583620),(1644,129757876101316),(1645,111229698831694382343258181),(1646,9076770979996407218326),(1647,977399327914262568),(1648,154496886644823),(1649,130857387728993),(1650,1720437186371412047),(1651,2941239),(1652,222657614962764),(1653,1387141674538803220),(1654,1040449725382860996),(1655,1724940787072729168),(1656,1031445275377049801),(1657,73752924596188818204934345),(1658,8449622216635707965641),(1659,1040457422299537541),(1660,67400824447229518799904788),(1661,9445818463006959935664),(1662,4501501006575768682537),(1663,1261048029516038151),(1664,227054990278726),(1665,12544240884268099248148),(1666,810731505945059460),(1667,139103322218580),(1668,77380144799411771564171424),(1669,1531276106215890964),(1670,75566940623003906559590578),(1671,1126026915805282482),(1672,169328817643540),(1673,20804280373),(1674,4612194980714980483113),(1675,1400688210166300722),(1676,8302034753247350628512),(1677,9003002018649834406021),(1678,990910679573217413),(1679,77379554490089514330595529),(1680,1400672814788452372),(1681,188572754436161),(1682,633897239723808981262551138464),(1683,77380144799411771899830473),(1684,1026935627428962436),(1685,9076883578784056991945),(1686,8523368657784919343254),(1687,8449626707038980866180),(1688,8449581680390569533588),(1689,8523368657784315347080),(1690,463918595878305799),(1691,9335065929974743187604),(1692,1062975420436652196),(1693,2924853),(1694,9076770979996205965462),(1695,122060220833942),(1696,27716493365),(1697,1139528917520588948),(1698,549493036447744019),(1699,140753864810712),(1700,1139534415078768788),(1701,9002984002601856114836),(1702,237502900961340),(1703,292768064666484768),(1704,6490611262250948313148962162155552),(1705,1040449725181534344),(1706,1878068121400131637),(1707,1544801748974714930),(1708,1950087779065298964),(1709,9076798002144061571207),(1710,122060220833927),(1711,74357793383910848532627591),(1712,134156593668311),(1713,1040455773837779079),(1714,77380587606848379813593256),(1715,9076770979996205637767),(1716,26297162171447533185081369),(1717,1153048512697016455),(1718,633901773675243375689729745096),(1719,1153060607929000084),(1720,21542477877),(1721,238048629899302),(1722,197366699671590),(1723,1720443783642538049),(1724,1139528917520589001),(1725,9002997515050206584980),(1726,8523368650087397916807),(1727,77380587521264590978752660),(1728,1441187618913247257),(1729,53332152950837),(1730,1040451374381867207),(1731,1031441426146336915),(1732,127008962543780),(1733,15090882341861807300614),(1734,8522832659050785873940),(1735,633901773121827541580049457358),(1736,5192923328738667936553635034046664),(1737,13577312605486631624745),(1738,1040457422434017448),(1739,8855477612803756769446),(1740,8449581680390435315910),(1741,8892362086054467592393),(1742,1384512),(1743,972891882211803271),(1744,12138444044789535285268),(1745,9076798003793396162710),(1746,76473450452711899523522708),(1747,131407076245681),(1748,567041827846181653771925487748),(1749,8892344072204908527752),(1750,9335137994716412084412),(1751,1040457421292904613),(1752,1008928925903593630),(1753,111225750706035704868872240),(1754,96718677692073663508422681),(1755,71637267500358471861739718),(1756,1261054628464951321),(1757,508963389050642473),(1758,4612149942519683522601),(1759,131957436039345),(1760,125359158239381),(1761,7261914757906635710466344683380773),(1762,1837528577726980174),(1763,405366852517617708),(1764,9335165022911514181800),(1765,9335137994716076212392),(1766,4612181467719021592608),(1767,4612181467719021535264),(1768,711647912471830561),(1769,1842018980395655174),(1770,123709689569481),(1771,9445872508951536083157),(1772,12483715221),(1773,2793783),(1774,14020088513049064284205),(1775,1022440824767094985),(1776,131406270963909),(1777,12027736547755672788998),(1778,1720563080654151745),(1779,37782363340203724858834988),(1780,188029843783767),(1781,1337629569381580838),(1782,107599010140682713743925289),(1783,13134536697925339783204),(1784,10330613552982870097937),(1785,71939277558301698171330695),(1786,436896998114107430),(1787,1139536614974202029),(1788,1031442526463664276),(1789,9335083949870273699973),(1790,67077121941551),(1791,170982246301761),(1792,1108019664926736577),(1793,1720443784515035223),(1794,12544348973408069525524),(1795,609138741169542762574323712134),(1796,1139543212379906212),(1797,1387164214594281513),(1798,76171329727819428086292676),(1799,990912329042010308),(1800,1585320401323090000),(1801,1139531116745236676),(1802,2941237),(1803,9445746396616225054880),(1804,1441187618913255455),(1805,77380144799410671918325920),(1806,1441187618040913952),(1807,15101272136),(1808,4612122914324513988628),(1809,712735),(1810,77380144799411771630887057),(1811,981899631423725713),(1812,238051180060713),(1813,19931766822),(1814,9335025395928359600324),(1815,9334863232799689334808),(1816,995412079304810661),(1817,7969930299079092674725),(1818,1040440377587597446),(1819,30528992813381748808515604),(1820,170428396429350),(1821,10920981420936351916049),(1822,27203967239144241109311494),(1823,77380144799411771899814089),(1824,604186376475573839181181763732),(1825,1540287703248683081),(1826,13134590742771008118852),(1827,68010158000121807321170079),(1828,9335160520961959829705),(1829,1157563653303771201),(1830,7464233777429770628539699872514124),(1831,35738154868784),(1832,37782437136186119910039598),(1833,8523409190731656716435),(1834,4990042280206309504225031536951430),(1835,93693891081161283605831701),(1836,15827698275144519852052),(1837,30830486416546749686530052),(1838,3505273228957730586668),(1839,11806479192865823432752),(1840,123709689569425),(1841,9298271534214339461316),(1842,119311306506264),(1843,1720435537305329726),(1844,1157541660789178452),(1845,14906410399176231034912),(1846,73752924623188422783451269),(1847,11363649242107862130708),(1848,1387164214124421140),(1849,309517956776577237110430744620),(1850,116551789518869),(1851,3542193746401240399948),(1852,549710667369995835210221011076),(1853,68916667739741308687400985),(1854,105565801316527),(1855,1040455773166313607),(1856,13503521126143398363185),(1857,27203967239142594794635270),(1858,990909029500002437),(1859,102762421292392473237463065),(1860,609138438938087850119192182918),(1861,963883583378350217),(1862,1108016365720846471),(1863,1396172513494868009),(1864,170431215026217),(1865,1720443784716410942),(1866,10330559527381406916633),(1867,1099010815733539032),(1868,4058747614811979849790),(1869,1337625720956297257),(1870,463926290513526825),(1871,1711489366516277313),(1872,13577366650333441073200),(1873,127008961519655),(1874,1787975784867209222),(1875,108312298430598),(1876,53332152991809),(1877,1540401502702059582),(1878,1013429226996031622),(1879,1531274456545263635),(1880,1441187618107940889),(1881,15385579921719079870565),(1882,1603336999258267693),(1883,1842007985816510510),(1884,4612122914324849532953),(1885,107598198429891477224464425),(1886,11806353092076257017881),(1887,4575080795294830805029),(1888,1711436585126027349),(1889,10920801280799883427865),(1890,8892344070555641102472),(1891,1035942826683719814),(1892,60479649800257),(1893,37480869804610860333277257),(1894,25703202869),(1895,563012082741026869),(1896,99139259521501017833545753),(1897,279807697917532493240246599712),(1898,34156176249234388490338350),(1899,240188176051521727687334985745),(1900,68725785681982),(1901,68725785681985),(1902,13577312604386918735920),(1903,1400688211173105726),(1904,1035941177416278159),(1905,12544240880419607224340),(1906,76171329727820527463760064),(1907,188022998622278),(1908,77379554463065167451660447),(1909,1720442134777831503),(1910,126034243319974085320417305),(1911,10920927390935567114248),(1912,4169428083100581437471),(1913,72241841050086833722220694),(1914,500952475217239648821273494983497316958249),(1915,12101424440460393652249),(1916,68010268698602296885641361),(1917,77379554490087315038904480),(1918,11806425149670295044137),(1919,123323420671532149682978848),(1920,1711436585125765173),(1921,7707625167041774001019491640000556),(1922,1720443784716410974),(1923,11806479219254303899693),(1924,1657386792661942317),(1925,4575224926977527496780),(1926,77379554490088964776173728),(1927,12986944723789992796192),(1928,30829748429675369062522886),(1929,222105711403052),(1930,9335178533710396661980),(1931,20805115966),(1932,63169768658624990138630152),(1933,1612356293946564646),(1934,1878069771674361916),(1935,8191250673024489439367),(1936,1040455773166575782),(1937,1261030437329993735),(1938,11953940565911451246596),(1939,11437386692552439537708),(1940,382841706481360921),(1941,14020088513049668362285),(1942,1013431976379171014),(1943,562985691710398496),(1944,14020088513050473889869),(1945,1540284404713775177),(1946,1711436585125773371),(1947,7464233777429512374122667938791500),(1948,210014909087809),(1949,1824004580007124998),(1950,1711436585125814331),(1951,88520954478622),(1952,9076879075184429613254),(1953,224308627095628),(1954,515044718053547153251739172996),(1955,69521204585161854402232454),(1956,210013029638203),(1957,8117540287063797563573),(1958,132506252427473),(1959,12101455965657785245703),(1960,1612349146650951721),(1961,76171182104318444939321492),(1962,2535603291982183791527822849810500),(1963,1080990919330218182),(1964,1099008066954502340),(1965,1860055372158091323),(1966,1040455772025454726),(1967,13577312604387119996969),(1968,9003002017000365564100),(1969,30528587061584315375886356),(1970,106113677393950),(1971,3763586205429203845164),(1972,1819489987679658030),(1973,8264952076524132671509),(1974,79169199546393),(1975,1540278906820042759),(1976,1603338098971279396),(1977,74357239927539943622721671),(1978,11437359662154890919940),(1979,13134644792563807584292),(1980,4990067043541046722797699061063878),(1981,8892168405978568753288),(1982,12987070831176628936736),(1983,524312),(1984,11363649248705133297709),(1985,13577312601638340788271),(1986,10847144917140509089798),(1987,1787969185918369801),(1988,1842018978516606982),(1989,170431214952489),(1990,1720442135448633391),(1991,9003096601389707141316),(1992,1013432526336262303),(1993,83568588398613),(1994,14094753691269427855407),(1995,25691813727839492241530886),(1996,9076784491345179041942),(1997,279807697917532493240246542368),(1998,8892407130296810021038),(1999,999919528229200025),(2000,69823804983961882663182534),(2001,4021678471983831351342),(2002,810731505810817159),(2003,3505273228957260824620),(2004,1076479072627450006),(2005,1261048029985841159),(2006,53332153114689),(2007,11474325221644538421268),(2008,309503447895647244559117860868),(2009,30831113686912801507434502),(2010,6937351638104046737247820914507780),(2011,27917795378),(2012,153940822007828),(2013,139103322169557),(2014,9076811514592278274198),(2015,8892344075504718643407),(2016,1720442132025958439),(2017,103374595819432220456812551),(2018,69219231389185426411004063),(2019,122603935817793),(2020,1384500),(2021,5111771407403391016002445263831172),(2022,77682376308355324911845512),(2023,139104395911369),(2024,1085493418036633764),(2025,10552235719785313468447),(2026,74357830277398993468489897),(2027,76473819464168312482922665),(2028,1139534415615705294),(2029,139103322218702),(2030,940872213290266487855325290545),(2031,30226355606674611573563412),(2032,228700096462856),(2033,135805055565988),(2034,29319919473868719998107673),(2035,619039843558363570424115511442),(2036,309519165702410366387248021545),(2037,1384472),(2038,68725987008574),(2039,1108016365720846513),(2040,42540184490400455946929042787837460656),(2041,122060220833990),(2042,111225787599526600060182569),(2043,1720435537305149471),(2044,210014103560257),(2045,8855513641600037798089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687362 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c27fec96f1e71 0x80c3624db18752 0x18e0318bca8407 0x2f2e28e84010a8d) (w 0x260273fc5771cfd 0xbbc4d549818a4a 0x30260628c089fff 0x34fa696c3731a59)) (q (w 0xd22553cd5d154e 0x14141d743499b62 0x3e960068fa4a003 0x3a9e23a8ea709cd) (w 0x30d27b0c65d1ec1 0x113c2558d1d154e 0x2c3e1708b0ea007 0x401649e89591719))) (q (q (w 0x5e2803c2130c01 0xf341a341798aee 0x100c50150098056 0x263c77b861103fe) (w 0xe446c44611845a 0x15dc0de81c10b62 0x18640f3500b8cda 0x1b8a0f3c5ad038a)) (q (w 0x1dac68946e38186 0x403e00a832ea01b 0x298a808c6331c6d 0x1164550501388b2) (w 0x40561d781d31543 0x5fc2c881ef04f5 0x5146e741ef8cd2 0x32ee3348cba9b9f)))) (q (q (q (w 0x3c0c0884b001d 0x2c0e22a8b029097 0x6041d783430b2d 0x4dc44745978cd2) (w 0x3ac409b86f2a02f 0x220400188828de7 0x40663bb88989d63 0x406e46180031189)) (q (w 0x6d45f3cbd917cd 0x1f542c7501d9582 0x3e9423d501f8cce 0xf3466c502188a2) (w 0x2aa4576502387a6 0xc047c68e509553 0x2bbc3c1895b10aa 0x409633f87cf0f8e))) (q (q (w 0x28042f78a7f1ca1 0xe927fac67f1fea 0xa6c7d150278856 0x3e127d1c69b0d3e) (w 0x31323cac35f0f2a 0x1774092502982ba 0x3d647188e08824b 0x1b5c3e445dd8b9a)) (q (w 0x34363338d0c9c13 0x38c61408f850505 0x1b7c79d84471dc5 0x14402b872f0e66) (w 0x302660484688e5f 0x1a7262acc550fa5 0x3d6615e830103b2 0xab622182ad0509))))) (q (q (q (q (w 0xff4021820f0345 0x19643124f858b5e 0x3e7e29a8f9e8c4b 0x347a56cc66115b1) (w 0x1b346b74d1f8a0a 0x2cae3668b2a9adf 0x2782559c6671565 0x19b42d549e18972)) (q (w 0x3dce22a8f72a057 0x3e3a700c65b1c01 0x12fc6cc502d8cb6 0x392632c8e489b33) (w 0x1f9253bc6d314ed 0x196c6b247e58cba 0x3f5e3218fd69acb 0x1e527d0c36f1f41))) (q (q (w 0x94c17147958076 0xbc633982f085c7 0x25d2339c5771b2d 0xc944dd4975897e) (w 0x2a963308aa49377 0x7a2115c22b087d 0x19b47bc41e98cce 0x365e1ef8dc6887f)) (q (w 0x3de61298faf0505 0x180a2e7c3370b9d 0x2c62817c5e3039a 0x14841014a3f947e) (w 0x80e7a1881b074e 0x1a7a40dc51f1ffd 0x240a340c681099e 0x36027a1c90d0006)))) (q (q (q (w 0x3ea3a0c74113d2 0x3c3a4f4c7431f0e 0x3e2407b4f0f8812 0x16127ffc0fb00a2) (w 0x210c3fa861703aa 0x75631988450f76 0xa6e14e829b0501 0xa7633885771385)) (q (w 0x2b14338c3711179 0xf3c228800f075e 0x15dc23b847b0832 0x40b433883ae8feb) (w 0x38da338c66d0aee 0x6cc5dd80150022 0x94c0c88e9b159e 0x121a008c16b0ae6))) (q (q (w 0x251424489791b2e 0x6447d94015929a 0x122424384f709de 0x25142328c490506) (w 0x1c4438789bd129a 0x22f606382530886 0x270e2448fb3090d 0x256c02a80c51fc1)) (q (w 0x280a567c7931cb6 0x1e0c4ac895b1eb2 0x2b3c24487cf0f8e 0x14840c58191031e) (w 0xb8476d82850a46 0x28a41834acf8886 0x3dc79d8c7f1cd6 0x28a638c87831896)))))) (q (q (q (q (q (w 0x2eee02a80c501f1 0x18c413e8f591955 0x2d2a13ec25b04b2 0x316a6cbc5311df6) (w 0x26c470c4e6b9fd2 0x9f414249b185ce 0x2f2213ec2e10502 0x182496c145125a)) (q (w 0x3c941c34061828a 0x14b478643878712 0x33ec1fb902e9c33 0x3b146cc81c31632) (w 0x278421984bb1a8e 0x3bee4d786470cba 0x11e405d87e904d5 0x12bc22785050cba))) (q (q (w 0x3c344aa89089e1b 0x22ec1d787671426 0x14c4295852f1a26 0x1abc74a495584a6) (w 0x2cde2218b369e1b 0x3a62792c4431dc5 0x3ff2241c2e10906 0x201c401892b10a6)) (q (w 0x8c44f94e9985c2 0x1e746234fb38282 0x1cf449e8dee8f3b 0x9646558eef02ce) (w 0x37be14082850c6a 0x8b464c8eef1955 0x310e2f38c429fc3 0x3fa61cd83c90fbd)))) (q (q (q (w 0xb8a542ca85131d 0x6cc3b580551006 0x3ff60b58e9b0506 0x284c73780c305c5) (w 0x1dac4018b790ece 0x1f0c31a8bc2a05b 0x31c0b58e870f6a 0x20e04185989787)) (q (w 0x33d2646cc8d1435 0xeba743c45109fe 0x29aa817ca3f07ee 0x6443fe4a6b896a) (w 0x3de60c88f788ffb 0x84c1ba80491531 0x21e57683f3010e 0x2ea41d480091f95))) (q (q (w 0x39ba818c5771e82 0x110c4208dd310c2 0x6ac4fc486184a6 0x1f3c38c8b8901f2) (w 0x110c06389331666 0x6bc7b4503384a6 0x40de1ba8ba8a06b 0x2dea6ddc5191b75)) (q (w 0x375454d503999c2 0x11142238e82a077 0x2262741c46908ca 0x184264dc8971936) (w 0xc942dc89351e6a 0x211449e881f167e 0x1fe45128c0d0fee 0x21167c48be48c23))))) (q (q (q (q (w 0x14441d384051ef9 0x178a202ceff0a2e 0x1921e9c1f107a6 0x379c231406586da) (w 0x1fe43088a25056a 0x16d45f885710b06 0xd3401d85e503fe 0x3bbc1cb8ea10312)) (q (w 0x1e6c40f8c99131e 0x17c11685b90e7a 0x2f960a28c508c23 0x168257ec4e915f9) (w 0x2d5a2f5c5eb031a 0x324a5abc5c309ee 0x19fc79c4c51869e 0x3bfe28c8eda9927))) (q (q (w 0x3cd615a82591a9d 0x6543f18d8b0809 0x88475e8a870f02 0xab40664195828a) (w 0x3ec07b8035006e 0x2502000c001000a 0x251414282810076 0x1c34000870f129a)) (q (w 0x3c1c18382210396 0x3aaa000cf35091a 0x1222002c94d128a 0x3362218edb204a) (w 0x36220e5c34108ed 0x6240b18a4f17d2 0x2adc56481b51d86 0x379c798434180be)))) (q (q (q (w 0x24bc15a8e510bda 0x3c1c1808f8d0d86 0x19fc3be884310a2 0x1c3642b8f38891b) (w 0x8f24a0c1c319f5 0x25046d5423d848a 0x3582122c3c9079e 0x2a9c66849418cb6)) (q (w 0x1f145d44be9889e 0x1b743e44de79d16 0x364c1a088209d17 0x8b42098ce30bca) (w 0x20863ee8f0e8683 0x2082755cfff074d 0x76c5be482195ce 0x8a42de83090c2e))) (q (q (w 0x12e474f856683b7 0x151c1db869a8b7b 0x7cc5904b7d89ea 0x13bc4094e9f8fe6) (w 0x7260e48c7309ee 0x3b820b9c72f02e5 0x177c1d0472f87ea 0x104c03045df8b1e)) (q (w 0x6dc7af818f0b16 0x2de43fb87bb0362 0x5ac6b88307201a 0x94c4e38f690e02) (w 0x162e0d782e1045a 0x17b476a882f16b9 0x1c0415980610e46 0xb8412989c71ed2))))))) (q (q (q (q (q (q (w 0x6c40c781b7035e 0x1a22030c16b045a 0x18400b82811372 0x94c8068b790f76) (w 0x5e2c582e1045a 0x17b44bf8b5d1da9 0x5c18389eb0ef2 0x3da42c585bb19d2)) (q (w 0x94c0d789c70566 0x32ea00bc2e1045a 0x25dc6a740618aee 0x6de0a28d230a32) (w 0x162e49c8ce51b8d 0x34b20e5c5050395 0x96c3d045bb81c6 0xda431f8ba88e03))) (q (q (w 0x1b6c1488d6b06fe 0x31a21bfc66f098a 0x77c0d98a1900b2 0x3a6c74e902d1c72) (w 0x119202cc4fb0022 0x19fc3c241df89e6 0x1e864c688a48f0b 0xf8a417c0c71c41)) (q (w 0x11a21f1c0c709e6 0x25344de8b81077a 0x1d4440782830ece 0x15dc48781911bfa) (w 0x1c8432d867f16b2 0x39bc19882b702c6 0x13cc0638d1113f2 0xef61298291118a)))) (q (q (q (w 0x18bc1258437194d 0x37c42328869101f 0x2e2438b8a251092 0xf8c46283bd0ec2) (w 0x31c14886d909e6 0x22c40a98868877b 0x253438b88351be2 0x1c844fc87590ec2)) (q (w 0x54e00180c714ee 0xef4639c7771149 0x21ec0c88904877b 0x219a631c51918c6) (w 0x22bc3878cbd16f6 0x3b647118c6305aa 0x6447fe4c638a32 0xef61de8898994f))) (q (q (w 0x21b412584371981 0x841d04cbb8a32 0x12fc19c8d311a5e 0x32ec81688a0997b) (w 0x121c1a6862f197a 0x2bbc42b8b7b1dce 0x98c3b6892b0e2e 0x1eb4323864512ca)) (q (w 0x2dee12985190db2 0x34c454f802d1a5d 0x20e265dc4bf0672 0x247441cc25316f6) (w 0x19143238cbb12ca 0x2dee13186d90f5a 0x228c14888390779 0x1b644b288a10472))))) (q (q (q (q (w 0x224411c88a3077a 0x2c3400848398522 0x3a748168adf0432 0x231448782530322) (w 0x191c65d8839121a 0xef44b287ad0c8a 0x228c14886d904c6 0x5ac02c43bd8472)) (q (w 0x227c02cc19104a6 0x1d8c34d483985f6 0x18ac1098f9c961b 0x20e2109c30b0c46) (w 0x188e33784b31c02 0x37c40ef880f10dd 0x2e2438b8a251092 0x94c2798e6f0ec2))) (q (q (w 0x241448e8925018e 0x380458f8fcf0c46 0x12cc33d863f0eb6 0x2244148866f0db2) (w 0x228c11c8291077a 0x1d6c47f43bd912e 0x188e31f865d120a 0x351c33d866f121d)) (q (w 0x84c18d46238c46 0x442db82190562 0x259444484fb1d3a 0x84e14888790db2) (w 0x203e19889b31bb9 0x64428c84431665 0x1f2433788891106 0x94c43c86d91c02)))) (q (q (q (w 0x13cc7528a92997b 0x330612984431082 0x1dd45b083b70b8d 0xedc59d4b6189e6) (w 0xede27985c712b6 0x101c20889d11469 0x1a6c4ae81491086 0x30406483b712be)) (q (w 0x3304395880b16c2 0x146446d880f1082 0x13cc12984430cfe 0x12cc4418eb1114a) (w 0x21e417d845d197a 0x21fc1488239110e 0x5264518293077a 0x380432286471975))) (q (q (w 0x221c0a4899b1102 0x21fc148823904c6 0x5264518293077a 0x84e43f82131101) (w 0x355406487ff05c5 0x15cc52e8e9b0cfe 0x3ac44448443114a 0x1174337866d1106)) (q (w 0x324174821c876f 0x297474d8abf1a8a 0x94c0b581910ae6 0xaa46b585ca843b) (w 0x1464420821d1112 0x203c31f887f0886 0x1964446867f09e6 0x101e43c82530cf6)))))) (q (q (q (q (q (w 0x220c3ad839f1111 0x94c43c887f080e 0x1b641db867b0c7e 0xe7e109829110f2) (w 0x378c1f08b451c21 0x1e5c10e82a906be 0x94c430880f1082 0x146433f84f30886)) (q (w 0x12cc4418eb1114a 0x524109845d073e 0xef443f829110f2 0x52645182390526) (w 0x291417c80411b55 0x366481742138866 0x259428382130736 0x1314219856f09aa))) (q (q (w 0x31c549421d936a 0x4d47e982ae8553 0x219c32186490e4e 0xc443c8899f0eda) (w 0xbbc41a830b0496 0xfdc45786291632 0x143c15483af189e 0x10cc2b784d509d2)) (q (w 0x4d64da84c50db2 0x19ec1098dc90fbd 0x87409a865914ca 0x131414886d904c6) (w 0x226209ac9b50866 0x143c09a85050552 0x10cc2b784e9136a 0x4d644d84c50db2)))) (q (q (q (w 0x3fa411d83cf18dd 0x1c944a0837f163e 0x26d42b784d5026a 0x227436c84c50866) (w 0x8e4451814910ea 0x242a09ac8970526 0x243c532831302a6 0xc80d890d14ba)) (q (w 0x5267e7845d018e 0x94c0cd8ca71209 0x98c46188ff1206 0x87627d88a082a7) (w 0x87448a8b7b1219 0x224436c8fcf12ca 0x1acc35a85b70a0e 0x54c3d683130c86))) (q (q (w 0x19647e786d90292 0x5241898a768293 0x23141f188c28293 0xf8c6314153918e) (w 0x1b643d68313043b 0x240445e8db88477 0x267c3d681330476 0x22940a9889b0db2)) (q (w 0x1eb44cf867b0966 0x226a11dc65b0db2 0x14947b2424b8cde 0x226409980c712d6) (w 0x1b64125821d0553 0x2e3c23e8152843b 0x32ec452821d1186 0x8ec32286470cde))))) (q (q (q (q (w 0x98c09982fb0626 0xaa41f18898843b 0x87211dc89b026a 0xa4c09a88970292) (w 0x52411d88a4843b 0x52609a8293112e 0x39bc3b087171b71 0x20e4311891d018e)) (q (w 0x18fc3ad84810266 0x12cc36c866f0cf6 0x4d444b814904a6 0x1fca09ac891043a) (w 0x16445041499602 0x259417d889f1122 0x225c10e81350db2 0x16614988750522))) (q (q (w 0x146464f862f15c5 0x16602c8238826b 0x94c653421d9146 0x65c0fb82048477) (w 0x7de17681fd0be6 0x7f641a8abd1261 0xa0414d81fb0585 0x11da102c2530506)) (q (w 0x92e2748699151a 0x3745348985001d 0x802071c4b501c6 0x24ac61142018a0a) (w 0xc2e1b3839a8537 0x2262188c3691535 0x13542b7435f8f3e 0x14ac69343678ada)))) (q (q (q (w 0x80625c8200873f 0x621dbc0c71209 0x25fc7014019817a 0x101e36c8600877b) (w 0x36242c8833f0bc1 0x407a23ec5770cb6 0x60c23e45cb978a 0x9e43fa8cd88c47)) (q (w 0x19b464e8339141e 0x34b234cc5770cb6 0x2c82393c3731472 0x1cae2f081cd0c02) (w 0x1e4630081cd1691 0x5e47eb85dd1921 0x17762ee8d648f3f 0x15843facfef0c51))) (q (q (w 0x16440c08b488ac3 0xea456285e1068e 0x16ac0e681a106ea 0x202e2bb8b210b5a) (w 0xef670283bd0f71 0x180241ccad508d1 0xea41e084070c56 0x2d2401881cd068e)) (q (w 0x78632d8b6703c2 0x17942098cdb17e5 0x17721e0c577199a 0xacc35b45dd8cb6) (w 0x218655083ae9083 0x2b341a283cf19b1 0x3a2a45ec577190e 0x343a46dc2fb0a82)))))))) (q (q (q (q (q (q (q (w 0x17845a4493188b2 0x257e33f8b288bc3 0x34ca21dc3ef0875 0x1eec1e049858966) (w 0xf064288853156e 0x241c4338b2d11e1 0x12bc63e49d19186 0xd0c1d74a458d9a)) (q (w 0x2344366890a8687 0x29de3a088ae91a3 0x242a0e7c1cf1a1d 0x30da546c8990006) (w 0x29dc47f49b39366 0x135c6874a779102 0x2c7424544d78d1e 0x13cc22184e48917))) (q (q (w 0x99e67482668d1f 0x51446e87150e25 0x92a549c05f11bb 0x24f453d8aab0176) (w 0xb9c175424b82d6 0x1dec49e877912fe 0xbae3ec83a085cf 0x29b424e86511471)) (q (w 0x2c4a3ecc36f0a5e 0x16e4279867f0ec6 0x2adc7688ff28ec7 0x316c4ae88430a1e) (w 0x210e33f85b90826 0x380a550c0e71a59 0x211c5c64acd99de 0x2b563df8a250fee)))) (q (q (q (w 0x9aa580c2bd0ea1 0xaec31b862f1366 0xc9456a8ee29367 0x345444a4ad58b72) (w 0x2f0c4704b1d913e 0x10fa594c8e911c6 0x227a59dc4b306d2 0x2d8644b8b459786)) (q (w 0x17c7f28c0f0ce9 0x2dee5e189208ceb 0x2e36586862f12cd 0x19d23b1c0c70ec5) (w 0x271455a4b8f8826 0x22624e2c13f0a3e 0x744494bc58956 0x308e5bc89c0981f))) (q (q (w 0x323261bc1231135 0x225a3dac7b50c66 0x225443a8a939526 0x19444e54c4f913e) (w 0x32365ab820298c7 0x21f264fcb6110e9 0x327c44c4b299652 0x32f615d8740994f)) (q (w 0x10725b0cb611121 0xd3c7c487b714fe 0x211c1cb8c471e9e 0x1efc5128ba30fee) (w 0xef447247b78282 0x22421deceb9018e 0x5ac3da4cc19786 0x406445247b5864a))))) (q (q (q (q (w 0x339675c8c0e99b7 0x251438b8fc31385 0x1d8427b84ef129a 0x31c35d86f90eb2) (w 0xc45282bb0886 0x34561aa8e3c99df 0xf7c4d3825b1cb5 0x2e0c7918bbb0912)) (q (w 0x1f0c3dc8719128a 0x110c2cd8faf08ce 0xe8c30d89369a47 0x293c7ae8211007e) (w 0x8b475049378aee 0x13dc27780149a4f 0x2b4c4bd870f02ca 0xc45284431d2a))) (q (q (w 0xea42bf497b818e 0x15dc57686011752 0x34b636585dc8aff 0x16e415d89b315a9) (w 0x1b346a349b3818e 0xf0c1cd4ad58cb2 0x5ac71b4d2f866a 0x35c14b4d3384a6)) (q (w 0x23526a2ce8508ee 0x1b646a345118a22 0x39bc69d8f7691ab 0x29b45204d3b82d6) (w 0x2e8433a4d6589fe 0x113c25584749b73 0xdc4e14dc98cba 0x33345c189d6806f)))) (q (q (q (w 0xb740ca49d78cda 0x6560a284050ea2 0xe8a16bc2d71e69 0xe842d782dd9bc2) (w 0x2e0e06f8f02880b 0x25fc41581d50b15 0x33342b88b83107a 0x2b342f285ef0bda)) (q (w 0x104c4ae84ed09ea 0x16e428c867f04a6 0x162e6f48a4e83ab 0x20f449589451f69) (w 0x2af4689495d9092 0x126c2878abd8d8e 0x25fc79c4acd85c2 0x37762f28acc9707))) (q (q (w 0x378e346825f1a1d 0x37a642b8ff908c5 0xd1c6f18b6b0539 0xa760bc800b08ae) (w 0x1d9c49589bd1bd1 0x37742d74de995fe 0x377633683690966 0x316a6f8cccd1139)) (q (w 0x1f4c7414a5794ae 0x35543b987711ba6 0x1f2444f4771937a 0x1fd42ac8d248ee7) (w 0x15663e485770cda 0x35bc3e48b95052d 0x12ec3668a650a0e 0x2c8457689368feb)))))) (q (q (q (q (q (w 0x2e563e485770cda 0x374e74b865f052d 0xb844d285ef1cd5 0x38464ac8e05845a) (w 0x388614087010509 0x1a142f785ed0701 0x27943638c830c5a 0x1dec49e877912fe)) (q (w 0x218c2dc8b2c8703 0x2edc6154e3991da 0x6a612981a89857 0x71c10d89c70b8d) (w 0xf943a98813101a 0x279c36184cf077e 0x212442b8a6f0d3a 0x179474f41c78352))) (q (q (w 0x3b5476e421b8b36 0x17bc2f68eb51406 0x1b14363862d0d0a 0x63c7cb43bf9906) (w 0xae457b81af1cde 0x226411682530566 0x227c4488253138e 0x1dec3be8a131592)) (q (w 0x41c42f8d6f060e 0x15ba0acc13302b2 0x2f320d7c5071b22 0x279442b81a90562) (w 0x143c404867d0d16 0x171e70b85690ade 0x216c4478d710275 0x40641b78c4d0962)))) (q (q (q (w 0x171c2808509075e 0x228c0ac81af13de 0x1f243128a650cb2 0x4ee26486cd14a2) (w 0xaec129867f038d 0x204c269870682b3 0x5620e3c3e50fe6 0x227409d88a50b36)) (q (w 0x27bc7f588751856 0x282451144b190ea 0x197c74b88a289a7 0x227426484b11126) (w 0xaec4ce44b190ea 0x23241ee87c88b8f 0x224c15d84c918a6 0x344a1eec8a5051e))) (q (q (w 0x1c1e42486c59256 0xa3c44985c707ba 0x227409d88a50962 0x22547f588751856) (w 0x7345ba413b976e 0x3d521eecfef1642 0x12c633f83250b72 0x347406785bb001d)) (q (w 0x32fa067c44f186a 0x1d64316857112fe 0xc7405d8e6f1c6e 0x5ac1298f6108f2) (w 0x203615f8fb09013 0x37626980dd1445 0xf9a269c0e118ad 0x17f42bf48138ae2))))) (q (q (q (q (w 0x734311457f8cda 0x16142748a568c47 0x333432885711012 0x92c4278e030bca) (w 0x146432e85b90f7a 0x1a6625f86988497 0x26767bf8c290275 0x562031c14d00c5)) (q (w 0x288e4498a0985c2 0x169c52bc6190db9 0x19b46c48591068e 0x196c7bf82fb0a82) (w 0x169e09d8ce30aee 0x2f5a085c10b1b11 0x25344bc4af78f8a 0x5ac5414b758ef2))) (q (q (w 0x3b346bb4bcd84a6 0x30ac44d8f7f0276 0x23225ebc87514a2 0x1f242e38c4d8b72) (w 0x143c36e82e10f0a 0xbec09d854101ba 0x3dfc15d86931fd6 0x2c7206ecbd7096e)) (q (w 0x2244017802d1b12 0xbec7f5806b021a 0x2f5c25b8f7f0266 0x2f5c07080dd028e) (w 0x224c14b8f7f0276 0xbe7bf8feb05f6 0xbe017828f1339 0xb8414781591125)))) (q (q (q (w 0x223c017888b119a 0xbe7bf8feb0b36 0x23347bf859b1445 0x3134593406b9fd6) (w 0xb8433f87c90b8e 0x224c03582bb0dba 0x3fac17d8541051e 0x12dc7bf813b0d26)) (q (w 0xbe43a802f17ae 0xbc09d81151125 0x3c5c2d7406b9efe 0x1ae147806a81bb) (w 0x21e41168a7d060d 0x4fc16f8feb00d6 0x1ae017813b1efe 0x4362598c630eb5))) (q (q (w 0x4ec7bf869311b5 0x2f5c035888b096e 0x247c5e68a508b8f 0x1ac44588cd0b8e) (w 0x3fac01782df027e 0x1fca017cf7f0276 0x2242035cc0b1c3a 0x224c302859b02b2)) (q (w 0x3dfc0178c2b155a 0x48c481402f9fd6 0x25fc4b786c282b3 0x1c8c414881d1256) (w 0x3dfc09d822d05c2 0x309c47945c78bca 0x4cc4f58519143a 0x28e45d48ef30012))))))) (q (q (q (q (q (q (w 0x171c47b88ad0aee 0xbec336822d0122 0x4ec7bf82e11fd6 0xfcc1fb85e510ea) (w 0x1e1625b84d28b8f 0x53442f89eb14ce 0xb8417d8ef30266 0x179443a813b1efe)) (q (w 0xfcc33685771472 0x206a42fcfeb1192 0x104c42f88a7027e 0x3dfc7f585c71182) (w 0x2b6a09fc5e50276 0x2f6404d8f4503d6 0x1e1448841eb8432 0x3bcc09989eb0a32))) (q (q (w 0x240f580911172 0x293c51c8ba9007e 0x249c466891f0aee 0xfec1f983ef027e) (w 0xbec33685e50bee 0x3dfc170802f1fd6 0x2461d488750276 0x4fe25b84c31e85)) (q (w 0x22d20acc00302b1 0x24341b784d3138a 0x247c116841302b2 0x232447b813f0c4a) (w 0x3fac0488ce31242 0x21d409d8f7f005e 0xa3c31287908123 0x2f8209fc5770cb6)))) (q (q (q (w 0x56632d8b491b96 0x176466c83c9051e 0xbc7f588a5075e 0x338c2bb809110ea) (w 0x1b72048c13b113e 0xfcc1d78ad90b9e 0x15dc67187c9126e 0x4ec2a08feb0cb6)) (q (w 0x132c44f8f7f05f6 0x32ea048c09110ea 0x3fac1478cdb08a2 0x15dc0488875005e) (w 0x98468743c9913e 0x146c300845103a2 0xeac1d686250d16 0x18c43945c78aee))) (q (q (w 0x388c3c188bb161e 0x399c30d802910ae 0x244c46786dd0b4e 0x15043e4828f0b8e) (w 0x3dfc170802f05f6 0x338c2f283ab10ea 0x40dc004800d0276 0xeb444f85770792)) (q (w 0xa63368feb0122 0x23cc4888b8510d1 0x27ac18385190efa 0x4cc0438dd080c7) (w 0x1147a281eb00c6 0x3d046df843b069a 0x146c66c8df70b9a 0x130c452901b068e))))) (q (q (q (q (w 0x40dc6f380090052 0x3fac2a0866d0792 0x21d47bf82e1005e 0x15dc04883ab075a) (w 0x4ec44f8ce30bca 0x33c4e982608053 0x2c0c30086ad03a2 0xeb43368625027e)) (q (w 0x15dc32d80910756 0x3fac6ca813b19c6 0xa425b87c9051e 0xd1a031c89f10ea) (w 0x336401886fb09b2 0x18c36e86190b22 0x365422a87c90e4e 0x15dc6718029096e))) (q (q (w 0x2441d5889f0cb6 0x15047f5866d10ea 0xa67bf82fb0276 0x40d2031c02f1149) (w 0xe0c06080c900a6 0x94c0b587b5138e 0xc94461405385c2 0x147c09d40879182)) (q (w 0x18c31288a28123 0x22641928052827f 0x3dfc09d822d14a2 0x3fac4488029027e) (w 0x2ad44474053912e 0x86404d8a60827f 0xfe45b98779027e 0x134c7f9850f07da)))) (q (q (q (w 0x140c1d7802506de 0x33c6a18cd10056 0x4ec029844f0a7a 0xa42bd8feb1efe) (w 0x33e03186250cb2 0x7ae22785bb14d1 0x185c2c2840f0481 0x27946418ed50c5a)) (q (w 0x25fc49e87bb16ba 0x1dec3bf85ef0bda 0x8b418389eb0ef2 0x7ac029424185c2) (w 0x15ec61b4053819e 0xa47f580532032 0x130c66d405380c6 0x21d40178053096e))) (q (q (w 0x143c614824080a7 0x14646368882819f 0x222c61482410a1e 0x3fac7bf813b10f2) (w 0x14c3368e490052 0x231400b891083d7 0xebc2288808802f 0x1974014813b1646)) (q (w 0x12fc0f5828f1126 0x10b41d2438380a6 0x108c1c183350793 0x3dfc09d814700e6) (w 0x9040f58053097e 0x22447bf80290276 0x4ec28c88a31fd6 0x1ce33680531c92)))))) (q (q (q (q (q (w 0x1cc00b80e30219 0x39240f5828f1126 0xa47bf813b1fd6 0x2294029866d0cba) (w 0x3fac4484017805e 0x4fc04882e6805f 0x434070822d111e 0xbc0b590191146)) (q (w 0xbec09d8625052e 0x5c0298feb1efe 0x1ce014826300c6 0x24626584b31d61) (w 0xda432880cf0935 0x21e4758888b0eb6 0x18940398893051e 0x14c00b80630122))) (q (q (w 0x3fac09d8f7f0052 0x7444e40178cda 0x5c2408d951122 0x197c6a386cd051a) (w 0x14e4b88b768053 0x146476481851cd2 0xb8434980170006 0x1a2c12e893080c7)) (q (w 0x26dc2fe83af001e 0x338c5078b9515b2 0x2a34312828d0aee 0x197c6a386cd0052) (w 0x238c0a2806280e7 0x2a34039801d0006 0x5c36680292036 0x197c1458d47051a)))) (q (q (q (w 0xbb42798fa28053 0x21ec76c88e3107a 0x18e33f8eff0a32 0x18a039c7e70329) (w 0x4052048c8930516 0x1b7403085cf0bf2 0x3c7ae825d07e6 0x283c145865f0cda)) (q (w 0xdb449b40cf8aee 0x231400e8ce3019e 0xa3400b85410122 0xa4452865f1a8e) (w 0x24dc5f140919126 0x38e64c8caa819f 0xb043d5816d0e01 0x227c221848d0b72))) (q (q (w 0xb8433f82bd1132 0xed444f413b845a 0x33c21f85710276 0x197c6a3828d002e) (w 0x224c44d8029114a 0x3e34633413b845a 0x25344bf89590502 0x19fc18087790ef6)) (q (w 0x33444c413f85c2 0x2294116813b069a 0xb84449889b0052 0x224c14588951146) (w 0x336449828d1122 0x9f209dc0cf0fbd 0x20f4387892b1776 0x122400287cf0ef2))))) (q (q (q (q (w 0x2272002c44305c2 0x197c6a380cd0dae 0x3bd2048c8930122 0x251456487bb0f2e) (w 0x1de43be877f1b16 0x8b409b83070002 0x332c188400185be 0x39429a86dd001e)) (q (w 0x24ac06e40cd81ce 0x279c09d88570c36 0x229428786dd1b62 0x126c06688b305be) (w 0x19b41b4875b0ca2 0x1f6a0a3c8e7021a 0x230c0a2854316e6 0x5c00e88bf119e))) (q (q (w 0x365424080290516 0x1d6c328849b0a1e 0x5b63368369051a 0x36fc30082150139) (w 0x2c94107809c832b 0x1dc0ca85af1726 0xe8c09d83cd007a 0x15542ab903b19da)) (q (w 0x51c74b86bf0fb2 0x434328849b02da 0xa4048875b06d2 0x351c146801701e2) (w 0x224c336865f0516 0x1f646ef83ae8053 0x246336875b0d7e 0x17944e78b3d10ad)))) (q (q (q (w 0x13401f81210b5e 0x1941d783a31c8e 0x11e400780bb06da 0x15442aa85570cd6) (w 0x2764c389e10a1e 0x4ee1708a61150d 0x10d40a3c121112a 0x16bc0c4803f0746)) (q (w 0x3408c81d10c02 0x158c17a411986da 0xfc0d080430746 0x24fa0b6c36d008e) (w 0x65647688e90b72 0x1e0c4518fb310b5 0x10d40ca8f3910ae 0x3a820cac67f07fe))) (q (q (w 0x23b44748863045e 0x25fc3dd8f39117e 0x7ae33f870f0e2a 0xe8c099804d01ea) (w 0x17940ca856700ca 0x2ec08c816d0b5e 0x15c423c831d09ce 0x3d0427f8e0f0c96)) (q (w 0x278434c836d075e 0x2994452828d013a 0x19b414580291d2e 0x5c449865f1a8e) (w 0x3c61c866a813b 0x261c32f89e1013a 0x227a04ec8930052 0x466427895918b6))))))))) (q (q (q (q (q (q (q (q (w 0x16bc1fe80850345 0x3ce408c88a282db 0x1c1462d41198cfe 0x46447688e90b72) (w 0x13a42a8816d0bca 0x3d7403b866b0ae2 0xa3400b80f1001e 0x1a64452828b1a8e)) (q (w 0xe8c32f8e9714ca 0xd9420f839b063a 0x23944c088e8832b 0x464120c8ab11da) (w 0x1794274855f1de6 0x2ec09980f4851f 0x7ac14784790ace 0xfc2d785e507ee))) (q (q (w 0x1340ca8065007a 0x27420f83650746 0xa2c6a38017130e 0x3a5c5328699114a) (w 0xa3401480910cbe 0x30b43f240919126 0x114c328866d15ee 0x3d742828d84813b)) (q (w 0x11446ea8af7013a 0xa3433680910ca2 0x1b72048c0291126 0x3d741b283af0a16) (w 0x197c1458d47051a 0xe8204ec4510ca2 0x37320cac36d0f8a 0x23c17a88a516fe)))) (q (q (q (w 0x1794078806d02c2 0x17e400780171742 0x5c07880ed199a 0x14e466483a5113a) (w 0x3d7404e83650c4a 0x113c229846b032a 0xa2c146865108a2 0x3a036c4e90cda)) (q (w 0x3aa473d408f8832 0x122a04ec017051a 0x2e8404e88e50a32 0xce444e828b002e) (w 0xd341b4836d011e 0x23e036898709d2 0x320c0eb860b0fe5 0x2a1c51881f31fee))) (q (q (w 0x6240d188570a96 0x3742d7892b12e2 0xebc16f83d507ee 0x39428784d5114e) (w 0x23140a2810d18da 0x5c2cd801d117e 0x34274828b051a 0x27620c8339066a)) (q (w 0x3760a282e10269 0x2e8409ac87b0925 0x5c44e809d02c3 0x27604784e90516) (w 0x261216fc4e90269 0xf426a85af05ba 0x3c0868c6d1ace 0x5c067801d118a))))) (q (q (q (q (w 0x261c32f8d47051a 0x2e8416f40cf8cda 0x1b41458017019e 0xa4048809d011e) (w 0x1b6048889d1126 0x11e01e80470809 0x3632047c33b1a89 0x16aa04ec0170176)) (q (w 0x11dc32884511bc2 0x27400e40cf88f2 0x9e464e8891002e 0x197c14689f5019e) (w 0x3b2400e409d8cda 0x179414680171122 0x218c81c88e4819f 0x4342d780cf117e))) (q (q (w 0x1941d1803d007e 0xa3400b809d1b32 0x19ac007889d0516 0x1dbc146828b011e) (w 0x244036866b011e 0x224c146828b0052 0x23d46b4890a8053 0xfcc666803f918e)) (q (w 0x113c23b8375063a 0x30f406b84410ca2 0xa3400b834d001e 0x19445d440658cd6) (w 0x194146866d187a 0x23b2032c66b001e 0x3722036c8bf189e 0x113c7f98aa10692)))) (q (q (q (w 0x238477f88fc811f 0x24643d870f0e26 0x2e841468e7b0246 0x233a04ec0170516) (w 0xa2c04e88bf1dfe 0xa3400b8e7b0246 0x33e5bc901c813b 0x24047809d1139)) (q (w 0x1a9452b408f80ca 0x9cc13c8d0f0b22 0x197c1458d4708f2 0x1f5433842dd8aee) (w 0x11bc72042df8bee 0x9e46c442e78caa 0xb9c35c431188ee 0x7bc0e986dd0592))) (q (q (w 0x114416f831108de 0x68416e864d0caa 0x23c2bb8be3149e 0x19432f8d470516) (w 0x6863ea8310811f 0x68418e809d007d 0x1941b9837108a2 0xa34220808f069a)) (q (w 0x2e7c551403f802e 0x27446388f51216 0x68401f84770176 0xa3400b844108a2) (w 0x23c1b98371069a 0x2cc4551403f80ca 0x5c04e88c711ea 0x23c1b9834d051a)))))) (q (q (q (q (q (w 0x2ec7a5831d00ca 0x27632f803f08f2 0x2742bb82dd0b59 0x194047804b007e) (w 0x9e423e403f8cda 0x19cc22881cd08f2 0x212c1b8804b0faa 0x197c74b866b0aee)) (q (w 0x11f2032cad50622 0x11e413c8273039e 0x8bc3c7408f8cbe 0x22fc47688631596) (w 0x58c04ec7b10276 0x11bc0f7824f08fa 0x159c099808f0caa 0xeb437a83ef0312))) (q (q (w 0x3d045f18a4f1abe 0x1f1456a828b00ca 0x15dc4258311067e 0xa3433580170cda) (w 0x19632f803f1d2e 0x3b6c470896d10c5 0x263c15a80e2811f 0x227c7838c53045a)) (q (w 0xb8444b88a31122 0x24ac3a28959183a 0xb8442b884f0f06 0x22540d0c9e701c7) (w 0x3c43fa88a50a1e 0x17945b441cf802e 0x226c02f822d134a 0x225c4518891113e)))) (q (q (q (w 0x4cc44a827385c2 0x3a5c0e78be90ace 0x1fd445280650cbe 0xa3400b80f10516) (w 0x224c0148009007e 0x159c0998272839f 0x19447464273802e 0x1794336831d08ea)) (q (w 0x2294071867f1e72 0x3a5c00b80f10fea 0x2a8c5d28ef68593 0xffc44b889105bb) (w 0x2ec44a82c9002e 0x240e78d2908ee 0xa3414580650cbe 0x73e4498029007e))) (q (q (w 0xfbc2da82d30345 0xa2c146866d07d6 0x3f1c13942c99126 0x229432f8e97051a) (w 0x2434294891084e7 0xa3413988c505bf 0xac4452865f1d2e 0x218c0aa808284e7)) (q (w 0x16e47118b2d1156 0x23a447088ed11ca 0xebc1648273117e 0x11dc0e5827b063a) (w 0x19543288451089e 0x3c61e80d71902 0x197c74b866b039e 0xa2c3fa88a500ca))))) (q (q (q (q (w 0xfc146801701e2 0x33a01fc8930052 0xa141fe876b084e 0x17942da81890086) (w 0x38c76d86c30a1e 0xdc433f80f105c2 0x19616f88e48087 0x3942041c22d027d)) (q (w 0xebc45185ef0762 0x38c76d80430d86 0x226c33f889505c2 0x33e6f9888e8087) (w 0x2644518b6510b5 0x294c44b834d07ea 0x10c44a83af1752 0x113c236827b030e))) (q (q (w 0x13fc07886550ca2 0x33a021c2b10a0a 0x38c08c8b430bca 0x226c1d78371112a) (w 0x5c06b8aa7001e 0xa0c3b2901c819f 0xfd40c480970397 0x194c71a89611fde)) (q (w 0x3b413d828f04a2 0x2401880250056 0x359466883d11482 0x3c43368043019e) (w 0x157428284ff09d2 0x22442d985510abe 0x5c1468507114a 0x10e158865f1d2e)))) (q (q (q (w 0x9444b081890395 0x3c437d887104f6 0x22aa04bc65f002e 0x2de409082870276) (w 0x83408d901d0116 0x16b404d81d10312 0x61c5298b211fde 0x11ec32a865104f6)) (q (w 0x19b41a683f5012e 0x16cc1d7828d01e2 0x22e00b865f1d2e 0x226c076828f1f0a) (w 0x15442af855d01e2 0xa3428388a51122 0x10c05d82b1002e 0x197c74b85b3075e))) (q (q (w 0x359204bc4ff0a0a 0x28e414740cf889e 0xdc408dc6511d1a 0x25c00483af19a2) (w 0x19b402180bb019e 0x13fc32f8e97051a 0x10e28388a50a0a 0x141c452866d0235)) (q (w 0xebc1b885511aba 0x2a8a04bc4ff0a0a 0xf4470802703d6 0x17941fd828f0232) (w 0xebc2af855d09d2 0x9e05d84ff0a0a 0x22409089db1129 0x334401383fd0102))))))) (q (q (q (q (q (q (w 0xebc6ae8371012e 0x141427f84e90012 0x229444885510aba 0x3a5c00b828d0a0e) (w 0x2382013c0430cbe 0x228a040c8e91c72 0x3b6c5ec8521027e 0xfd40b640818102)) (q (w 0xc740408599051a 0x16cc00780d707a2 0xb4c0f1408187aa 0x22441fe801f0116) (w 0x3c1d780d7051a 0x7e32f8e970b66 0x7c1fa80851d11 0x7e1d7828d0cda))) (q (q (w 0x4844ed8bbd011d 0xfd404582d305ea 0x1104328801f1f0a 0x194076828f0102) (w 0x3c06b83af019e 0x16cc4488043004e 0xa34274801701e2 0x141427f865f1d2e)) (q (w 0x22942a8855f0aba 0x74401c401f8a0e 0x381c12e8b211a1e 0x9e2bb866d001e) (w 0x8240b181210139 0x5c127847d00f6 0xe633685770f8a 0x4ec42b8b431155)))) (q (q (q (w 0x226c14181211256 0x164412881f10132 0x3bcc01c817f03de 0x19cc1fd8a390312) (w 0x1bd474687c506e2 0x11cc3ea8a6d004e 0x15dc45e8ac508d6 0x19b42ae855f003e)) (q (w 0x197c74b828d002e 0x141c452850509fe 0x16e41ae8988803f 0x9e47488ed10c6) (w 0x228a01cc22b10d9 0xb845ec8039198e 0x10e1ff8427004e 0x27c04c81e500f5))) (q (q (w 0x2060d0824080cb 0x23b44318417004d 0x3fd444d402791c2 0x24f44ac87bb1146) (w 0xe44f9877b0efe 0xb8408c81a117b2 0x2d0c4474027804e 0x55412080e31136)) (q (w 0x10c2b68133004e 0x3a5c14680171122 0x9e32f87c9114a 0x9c28785330101) (w 0x3a5c14684e9002e 0x7c3e48507114a 0x13fc1d78c5d0cbe 0x242a00fc28b0a0a))))) (q (q (q (q (w 0x7444840279cf6 0x230454988fa8073 0x10e47a88e111ee 0x3c4036892d1145) (w 0x224400b8043113a 0x1b65b9870e8087 0xa2c00f84e90085 0x9c46864043851a)) (q (w 0x1ab466c859108d6 0x15dc32f866d0d4e 0x7c02187c90dba 0x9c426b40438516) (w 0x1864667901f03a6 0x1842bb865f0bf2 0x216671889c8103 0xe2040ccd50102))) (q (q (w 0x20444e8ba1026a 0x197c02186251a8e 0xfc145801f09d2 0x224c14680170052) (w 0xe62878ff2803f 0x263c7f08db31e91 0x207c4278efd183a 0x17c3bd87670e7a)) (q (w 0xefa01fc2e1045a 0x25fc4138efd1b66 0x1e8c3cc8b3f0f06 0x2afa021c2e1045a) (w 0x1a14267818f0c6a 0x181c76588450b06 0xc940218c47072e 0x17b401f893d05c2)))) (q (q (q (w 0x11141908f0a8103 0xc942f6808108ce 0x20601f893d137a 0x31405f892b1bdd) (w 0x11143618ee310ae 0x226170805f0d0a 0x24f40218ecb188d 0x26f40408089007e)) (q (w 0x246448a88e7007e 0xfe48088c711ea 0x26ec3dd81db02e5 0x2c5c3c189bd127a) (w 0x1f9c3ee87e1196a 0x21c0a28bc90826 0x22fc46088c3119a 0xa6c3d14043918e))) (q (q (w 0x17c1928c470f1a 0x63c542408185c2 0x326471040899812 0x1f0c49587451dde) (w 0x224170822d00be 0xb84040840b0806 0x24644738325045a 0x10c00e890111ea)) (q (w 0x2322021c4811126 0x2112040c915003a 0x311c1cb818f0806 0x1d145d180f9131e) (w 0xc943e187bf0e32 0x23a2044c22d00be 0x22e279868f125a 0x5145a986af01f5)))))) (q (q (q (q (q (w 0x13cc04588ed123e 0x17c00188a50886 0x241c46e89028117 0x22e02f808b11c6) (w 0xb5c15e8a2900e5 0x51400188a50d46 0x238447b88fb11e2 0x1f4c27240738116)) (q (w 0x251c1a783550dca 0x3d8c19280c5017e 0x3b02045c44300be 0x211c1d38ec302ee) (w 0x1f0c512840b0e8a 0x1ccc3e984630f1a 0x2fc7c48f3b0dca 0x2a8a047c05f018a))) (q (q (w 0xd3c1aa808f0dee 0x23e221805f128e 0x25e3c0876d04f9 0x2d4c3e187b7180d) (w 0xd3c1aa86e50fa6 0x27606280bf128e 0x33e7a7818f0bd1 0x38e49582e11ee9)) (q (w 0x21243858ff51a4d 0x38c3e787fb1052 0x5c11680cf000e 0x31ac5448c98819f) (w 0x16e41168017019e 0x32641708e20819f 0x40144a68b79057a 0x2a8c388870f0e2a)))) (q (q (q (w 0x16e41168017019e 0x1c5c4ac8096819f 0xdf430b40978e22 0x112c3e788290912) (w 0x16e4116800701c6 0x63c16040078652 0xca404b8aa3000e 0x1e4818017019e)) (q (w 0x326204bc9070f42 0x1cf2067cbbb1722 0x257479e40e39c22 0x270a08cc7011956) (w 0x256457389451d82 0x2fc07c87110e1e 0x3bbc0da818f0232 0x211208cc0cf0886))) (q (q (w 0xe2407e8d9307c2 0x63c55b8afb0f76 0xc1c54b877d0efe 0xffc099822d00be) (w 0x15ba08dc5650ad2 0x27cc09981210862 0x143c298852b0702 0x8b419282e10236)) (q (w 0x38144ac86108243 0x26943ce85ed0816 0x8b419282e10b72 0x46c29781208277) (w 0x224231411b85c2 0x13a47ec8a6d0882 0x22943668a450236 0x5c336859b0276))))) (q (q (q (q (w 0x226c44f88a3064a 0x3f2a044c899112e 0x46e2bb880b0f4a 0x486449865f1dc9) (w 0x23c209fc34111c9 0x5b647088f31f5a 0x5c013813f1221 0x238c1a08906827f)) (q (w 0x5b409f800300e6 0x224400b8121151a 0x224c1468029003e 0x48600f889880e7) (w 0x62c047831f1cb9 0x4ec54282bd056a 0x2244336822d0106 0x148458882e1051a))) (q (q (w 0x48456a88a51db6 0x23e4498073002e 0x247c5ab8e3d1ec5 0x141a683552062) (w 0x2c4476d8521011e 0xa3401488910cda 0x2294449865f0cfe 0x5c00f807315aa)) (q (w 0x23a2047c1210886 0x343a045c8ed0116 0xc7422d8d8904e2 0xeac4a3800d1552) (w 0x202c08d834d1c0e 0x23c04585772062 0x2b54452866d0886 0x7c448805f00e6)))) (q (q (q (w 0x224c32f828d0052 0x22e44d8121002e 0x23dc64c82bd1c41 0x40c456487690106) (w 0xd3424685230a42 0xb84002822d1db2 0x238447d88f311e2 0x1cc56a88a50116)) (q (w 0x7c014866d1122 0x224c32f828d002e 0x20e51c849c80e7 0x22e0c083431b11) (w 0x1c545d184150709 0x21aa047c14501f6 0x23c4638919165a 0x2aa4590408f975e))) (q (q (w 0x97422b8d0f14ea 0x3ef4045800f1cf2 0x358c336828d0fb2 0x74459041218aee) (w 0xeac6878aa90d22 0x15dc0078fcb04ba 0x4ee336865f2062 0x22c2c883ab0e55)) (q (w 0x48424b813b0302 0x1b7481887d91ac6 0x351c146866d0aee 0x120404441218cbe) (w 0x4841468891112a 0xa432f8d470dba 0x2260398893003e 0x1d0c3d485ed1355)))))))) (q (q (q (q (q (w 0x2fc6908c1c8243 0x4840a28c611f0e 0x51427884eb0826 0x230c46682e1010e) (w 0x10c01f801d117e 0x224c24080810b36 0x5c00f8029112e 0x1b343498073051a)) (q (w 0x224449865f1a8e 0x312c6018ac2807f 0x147460e804398ee 0x27ac4a68afb0fc6) (w 0x17943bc877d0f02 0x8b46718c171d7a 0x23c447a82e1028a 0x5c47088c111f6))) (q (q (w 0x3af41118d508243 0x25fc3c08ca50d8e 0x514170870f0e2e 0xb1209dc1450e26) (w 0x3af41818e1d194a 0x1f9c3ed878312fe 0x1794483813b1e1e 0x5c67181450682)) (q (w 0x1b3401f81210d26 0xa400f865f1a8e 0x2241708893051a 0x197c6a386cd113a) (w 0x23a09fc0891126 0xc7480480250136 0x4746df82150b6e 0xdbc57685911b12)))) (q (q (q (w 0x20c0c08dfb069a 0x206c28788a7184e 0x338c0a285e51356 0x4fc46688c70826) (w 0x1cc00b866d05c2 0x1b3401f81210aee 0x7c32f8d470112 0x23e449828d0052)) (q (w 0x3ea208ec4551b71 0x2aea09fc36f1472 0x309c1a6850f1742 0x47409f85971e82) (w 0x104c2f28c331156 0x23b4671805f0782 0x48404788e7117e 0x224366803f0aee))) (q (q (w 0x5c3368d4700e6 0xa4449828d0cbe 0xfe449828b003e 0x2d5c1aa85211c79) (w 0x110c0028edb1622 0x240446388e71ec6 0x19fc03188f5122a 0x9e44988a5004e)) (q (w 0x1aa039c8d70105 0x3ce41f2814f026e 0x2b9c4bf8f59181a 0x1e643c189bd12b2) (w 0xd341cb87a30f36 0x12042cd850f00e6 0x1ae17083250cfe 0x1d1c1d381411ffd))))) (q (q (q (q (w 0x30341cb8c4707ae 0x1c644de8ae7156e 0x279c42b884f10a2 0x231c473832500d6) (w 0x19b447a88a51202 0x1d5475e406b802e 0x1c3c38b894d0f02 0x147450183a71ffe)) (q (w 0x276c57182bd056a 0x13cc33f8821182e 0x230c46782e1028a 0x1ac00e88bf1182) (w 0xa401384810102 0x3c46e98605003e 0xa3400b828b0c4a 0x229a013c893007e))) (q (q (w 0xec445688ab0276 0x333c0c08347184e 0x147c2f2861919b2 0xa3400b828b19c6) (w 0x1ae287865f1a8e 0x94093822b10d5 0x368c30e861f2012 0x60404585911b12)) (q (w 0x143c26f8577184e 0x1ac47382e1118e 0xa2c00b80f11ba6 0x197c6a3828d0cda) (w 0x1c3c10d8b828103 0x1bcc07d82d70446 0x20445981370a4e 0x231c473805f0cfe)))) (q (q (q (w 0x181403588f5114a 0xa2c31280f11ba6 0x15dc14680170cda 0x3c46e9889c80d7) (w 0x20614680170516 0x215c495871917f9 0xb840a286c713d6 0x373c4674083912a)) (q (w 0x179404188bf1186 0x1894035808119c6 0x1ae14680170516 0x229414580631135) (w 0x224c014802700d6 0x227401f8625003e 0xa3401f828b1ba6 0x7e449801701e2))) (q (q (w 0x2abc1428ea30911 0x3ce442b88511256 0xa6c42b402785c2 0x9e1708f39004e) (w 0x19fc2f2889b112a 0x19b42b085588053 0x229401486d70aee 0x224c36b828d0bba)) (q (w 0x7c00b80f1099a 0xfe2bb810a8053 0x9c46878aa92061 0x46c1d5845b007e) (w 0xa34703800d0cbe 0x35c66d0aee 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,170159960874930899593334035410140734414873),(1,16979255381),(2,37782141979270442767425561),(3,314458794333007365481875886638318754365481),(8,463926290983329833),(10,124824911681001982666383404),(11,1892376),(12,28110181947964255511945222),(13,92914571714625),(14,8412530502476195242009),(15,15503917108),(19,8523427153446072672321),(20,596756922851208709977104973876),(23,327704),(27,6936836651420926546700976972685321),(28,118211795796063),(31,1099005318041018532),(33,479164097896686301396210441315409404829714),(35,69823509836049005923197063),(41,34156250018198482768502816),(44,132504104075336),(45,7822320286348798533641),(48,1085494519158710445),(49,69823288366991942131310644),(50,62871669612198455084646532),(53,5111761503580919078544782545977525),(54,18858360897),(57,74357461301979627019354280),(62,139105066926284),(66,130857387729120),(67,7822320299544079278120),(72,5111739208871745759874469285068825),(75,39881525674730653915666935654415499305),(78,93546336426957418497236026126697193732333234070659080),(82,15384953880132746117139),(85,4990076945549871644891738849583251),(87,9445872500154973249752),(89,127006949040225),(90,12081062043),(91,117661972979867),(101,309513120224451282288920018948),(102,349852148562383248277065689997079112573079),(103,3726625135248686653445),(105,73752444949314405024342149),(109,34088887427092),(110,436899747228819481),(111,14020088513050473570349),(113,89767354301366932544692265),(117,117658348617879),(119,549499634591449126),(127,623996137740767002339090776239),(129,9076897086833086128283),(130,34156250045217882449068076),(132,1270067325613359131),(134,1040449724912828566),(135,711647910324084761),(138,563003284097769503),(140,27039174234215544366244986509185290041127092822024),(145,9335079439123485098071),(146,9445872497405053116589),(152,13134536697924534214661),(154,1040384846411259936),(157,33249039050066310174416921),(158,86871083065377),(159,609138741169542763674842292392),(163,72542633483293663431016473),(164,277332119812184743360990658604),(167,29017724957496355706208286),(169,554661822953375906528936394777),(172,5132041436397724013013412529733800),(173,869283245211238424),(176,8523260506514756657177),(186,210014103650369),(188,1139537714687090857),(194,436896996973215769),(201,31131979875570177766735876),(202,74357461319994024589295751),(204,3800358069446904061959),(205,9335092931777203462169),(206,1715922041267961924),(212,15975173135897138208809),(215,5192923328738667936553635033972896),(219,3579060199205523390489),(227,4605269959903074637720606312798449234463801388),(228,7707625168251474691976557152968763),(234,571966081251127721717981061173),(238,11363685274753373192237),(239,12544348973407935283220),(240,39715473589785673621053993222625624229),(243,349852148866651581191082690796977967628424),(244,39216871107069651019518920144669016232),(251,15681344921750932439087),(254,68725785403423),(256,1013427027905683604),(257,123324527417623729115086924),(258,11437539807242182107173),(259,3800484189479333339167),(265,42540184495352216362342998616412053664),(270,12952928328),(274,1387177408666705956),(277,292768063391211537),(282,1261048032200433681),(284,1581108),(285,463926290513469465),(286,132503634845841),(289,47834460471327),(290,633898146196776729604089520297),(291,33852062992223840661471248),(293,2576030109790079125302692620399165063611883556),(306,126035018141776923609833493),(307,792315780876143723259682529312),(319,170428463538214),(324,12953395252),(332,4169401061502011777041),(334,5132021627240958690710157740286099),(336,126035017979635242799349786),(337,9445872508950931841197),(340,64080189607920120550039577),(341,1139536614974398628),(342,391859901523542054),(353,4575080794195117850661),(355,9335079445721897410760),(357,139101174472756),(358,552187756411311228135876927621),(359,9445872497403442348204),(363,68723839295520),(364,3800322047248028737568),(366,2951807851952473317396),(369,108209781791927237704228868),(373,65289853477497762254749830),(376,9335165015764084891848),(377,115154243088435036375621705),(379,12886466718),(380,1035950524204638342),(382,1400681613432176702),(386,9076811512392852299977),(389,7969930302377963323527),(400,13134590742770001485897),(408,11363757328498919055401),(416,571997513322419674482397749273),(427,13208332681418627137543),(431,116560312344597),(432,6653437517734143567478510691319833),(435,9445746396066469249184),(447,1040455223410761921),(451,812186592452325402544458235908),(455,1720513061867757662),(457,10330415389651463372805),(459,12101392913613734617113),(460,767540355736882242499033317380),(462,76472860093842898354847876),(463,77380144799410672321093833),(467,224306412503116),(475,8486457093106046279701),(476,8892366584155731239077),(478,529896369865665727575628357657),(483,1661854653530554376),(484,7969916788280210366600),(488,972894631594852500),(489,138554371768461),(492,1477232909882040388),(494,5192920854672457769115987945996456),(497,4612122915425703338009),(499,127008760520801),(500,508963389050642505),(515,1157556509699743918),(518,77380587593335930254500013),(524,972894630655205523),(525,31132238211055851418157064),(530,1085491219549905049),(542,9445872506202152771745),(543,594281042735798506675244703942),(550,1032519373351505834276999733268),(560,3023159),(568,9335137995816192090209),(571,990910679573102740),(575,77380587570808037050065044),(577,4058747619210361905217),(578,4501501001627026997318),(586,7969930299079092641925),(588,122608969900183),(590,999917878962077846),(593,1013428127551529110),(596,76473007681313984837451977),(600,4612194980716792684617),(606,9335137992516583030937),(611,4169428083101185515561),(617,7969961827575153287321),(620,571997517233665424539738333316),(622,77380587521266241387438240),(625,37783101119885884734742548),(626,37783101282031965672456265),(637,486445391383273513),(638,119302783664152),(648,188022998655063),(650,3800322039550977507336),(653,5132016674573996467982646822371460),(670,9002984003701568995476),(671,42539859952037641271460856831965405345),(698,222108194734179),(702,562997787881906229),(703,42041703736808003575542824551149109416),(709,12618613403836478111831),(713,129757741613220),(718,56631359103041),(721,77379554481080115649912991),(722,2292184663154700393794776561139737),(724,29319661187915495556456468),(727,130857387475110),(734,63142893891654086006130401708679864385),(736,37783101318059662709833774),(740,108202661339683947062591529),(741,9335083949871146377422),(743,9003096602489420095689),(744,9003096601389706879145),(750,633901773564576426993888329896),(751,4949474988141352849144150815703176),(752,5111771407403391015998045606477992),(757,13208377720165357707305),(762,15052980062794308763721),(765,9335137994716412027049),(777,13134568225872584286281),(785,5111761501162993580262941139468420),(786,139104396042456),(796,1927607717301207090),(797,1103503968993730758),(798,1153060608667254972),(818,846781817689703084653488947204),(821,990910679572979859),(825,1080990919531282598),(826,40878142403238240929875604352962658329),(827,604186074244249553108765049029),(832,1711436584253612092),(835,60479716868155),(836,11363649242107861958661),(848,114852565098902885036040252),(853,8449622216635707891860),(859,11363577188362718978073),(861,1387155418501259289),(862,169876224376840),(866,29058670645),(868,56630687899689),(879,213856219611140),(880,76168156365348616037376025),(881,1769943792292634630),(882,218254266122244),(883,3210116313280722411545),(884,15237379927543069704211),(885,222652312633348),(886,224851335888900),(887,8302016736648811282568),(888,15385147558008749203476),(892,4612100396326712680473),(894,1482792),(895,419244493120719170118102331269154959671302),(897,463918595274326057),(899,25569009717),(900,213861052039244),(902,237502699782209),(905,1261048030589878297),(907,3514649),(908,3547417),(909,3219739),(911,3318043),(912,8412679160296561352741),(913,13577312605487772540976),(914,9445746393866841956512),(916,968391031363379333),(918,3318049),(919,126457260597391),(920,3252517),(923,3252519),(927,4612100396326377136148),(928,4612077867333123825689),(929,217709812637772),(930,3547433),(932,216057927548972),(933,217707194990636),(934,220458121805900),(935,222105241501740),(936,224854020571180),(937,222657145061452),(941,1040455773166575784),(942,633901772974244580690599608479),(945,309519165702428380784952115225),(952,567611759686266038007222782675465624002566),(953,140752992272484),(954,29319919527918515348176916),(955,16980295765),(961,3547457),(964,3252549),(965,1783487578738401321),(969,30830929165428868883472390),(970,30830486416546752706707495),(975,5192923329948073398542925179715753),(976,14228095063),(979,1878068121400131634),(980,217709342736460),(982,140753998880969),(983,74356907868128919269482655),(989,3481969),(990,4612194980714644938793),(992,1139534415213011077),(996,140752992379096),(998,1612350795918647366),(1001,1783494178157273166),(1002,1031444175731146949),(1003,1020100375804530819952653279273),(1007,68916741666351189388239046),(1009,3514721),(1012,138542827675701),(1013,762589200042650530362150666244),(1014,8449581680390435315848),(1015,8892362091552025682056),(1019,3481957),(1022,4058747622506614882345),(1024,1139534415213011092),(1025,3481959),(1029,343045504566678583783647656607873219756200),(1030,37781182604447477131264004),(1031,37783433282871452972195881),(1032,3800466176181677858857),(1033,127001042903137),(1034,29319919527915765965029384),(1035,1878060425020194852),(1037,495449290693672991),(1041,34156213124709237045723168),(1042,170428664815647),(1045,1860053722890649650),(1046,29058949182),(1047,4612122914324513988633),(1048,633901773896676373164203933900),(1049,633901773527669425848832401556),(1050,20804182047),(1051,8892344072204908544136),(1052,1481734860644581396),(1053,14648255077280830267396),(1055,563003283292340255),(1056,11363577191111498047513),(1057,35727322849484357592518500144143212569),(1061,8449626716384896630918),(1062,98964435640381),(1068,8855121781692070961176),(1072,609140252142259762632718696595),(1074,8855337954475728314409),(1085,227064654078039),(1108,14315123807345938309124),(1118,76171182113334441092489349),(1125,126449676263465),(1128,77682819003190395255586912),(1129,508963389251969097),(1130,1099010815733465281),(1132,14564368480),(1135,1603389776487817314),(1172,9335137994715539505340),(1173,3547447),(1175,210015110283326),(1177,188022797295701),(1178,114860497212371975625351241),(1180,210013029818430),(1181,110511187443849),(1182,3416421),(1184,132506520920279),(1185,3468379737510031597588),(1186,3383639),(1187,3210102804131778953224),(1188,180875971715142),(1189,463922444504735785),(1190,3383607),(1191,2547993),(1192,18858098738),(1193,279252316102795284),(1194,623989790105401180408663941145),(1195,210015110307871),(1196,3416445),(1197,15385147574503235821645),(1199,4612172442924828983328),(1201,1720442135448969278),(1202,140752992248009),(1203,309517654545131344502293037076),(1204,3800484180133484503048),(1205,3468379745756368805908),(1209,1253440),(1210,76171440408283870276526281),(1211,188022797295667),(1212,20804255797),(1213,3210116314929519992857),(1214,69823731201487537983512728),(1215,3383679),(1217,5839167519),(1218,1040449724913057928),(1219,7969952822025367494789),(1221,4612194984565821636688),(1222,16980279383),(1223,10920801280799883444249),(1224,1139543211977056432),(1225,141304223498304),(1226,1153060609405583580),(1227,9002984002601855197205),(1228,977386677893398592),(1229,119302649348120),(1231,1153056759906836681),(1232,3800484193329906098249),(1233,29319919527918515347783700),(1235,11438089338217015337010),(1236,3137889),(1237,4058720597062372016160),(1238,139104395919575),(1239,140753998979285),(1240,4501428928088258117663),(1241,309519165702374330993159348249),(1242,1085491220154228896),(1244,2548021),(1246,3416405),(1247,77380144799408472895103136),(1248,10920927384338228887560),(1249,846781817800406072595334103046),(1252,15827743316089871400992),(1253,8523368657784919367830),(1254,4295295000),(1255,210015110414430),(1256,594275299304876420691143589956),(1258,9076811512392851906713),(1259,571996606628104516302503862352),(1260,76472860093845647872565441),(1261,563000535318757408),(1262,3800308524903200661512),(1263,29319845709414273399390228),(1264,9003024534998502449353),(1265,210015110414398),(1266,210014908956737),(1267,210015110283329),(1268,693275741956162296411813257234),(1270,2629943),(1271,1253416),(1272,9445872502354264948909),(1273,175926222913568),(1275,76472970819351584565690561),(1276,1387155418031357977),(1277,3137905),(1278,34156213174254881468891184),(1279,9445872508951536042172),(1280,14020088513050473963580),(1281,3320765255823988736044),(1282,9445872513900344090685),(1283,117110136283270),(1284,4612190477665108926505),(1285,1391679912071176228),(1286,139105066664108),(1287,1031448572972146821),(1288,972890232944377992),(1289,3416373),(1290,9445872508950931939516),(1291,1720442135448969310),(1292,170427859460137),(1293,25692699239112873404039188),(1295,3726481016211716120595),(1296,711652314142883973),(1298,3514709),(1299,42041784871396667034535587710961762473),(1300,1072093856089241533619342934041),(1301,3383655),(1302,4612194981816908029993),(1303,14130768977492395434037),(1305,9335052421375286984858),(1306,56494725369673081465992047972109565956),(1307,4169459608299785142320),(1309,3137895),(1310,131407076188334),(1311,77380550699847784177729733),(1312,73752518749803148616515732),(1313,2398355985748044595232),(1314,139103322202327),(1315,14094352912690812010558),(1316,1860047126156558406),(1317,9445872512251077558460),(1318,1720563080452825150),(1319,127008962560166),(1320,1253428),(1322,1535771458297954312),(1324,1391681012522254396),(1325,37783433282875301464145940),(1326,3800484189479333339156),(1327,292766964684947476),(1329,74357940935342691024781490),(1331,963862685744357416),(1333,7933005262641651941521),(1334,8523409190731657134287),(1335,208915598639164),(1336,9076811514592278274246),(1337,9076770979995400183955),(1339,529902415712438076163777634364),(1340,4612100385331260833830),(1341,15385147566807594008612),(1343,14021128846212858519629),(1344,116553870114840),(1345,37781330218939061262123040),(1347,292768063861080096),(1349,170428664791078),(1350,1139533865390080096),(1351,169878908977190),(1352,292766964483670048),(1354,2531625),(1355,19647332181198188725927944),(1356,554661822473859659052858130574),(1357,972891882211819653),(1358,292761466791313440),(1359,1031448573777617060),(1360,8523368657784919023751),(1361,1261048030589820948),(1362,77380587633869977577865397),(1363,999917329071644804),(1365,15385071001762416369684),(1367,3449175),(1368,1724930340168572998),(1369,8449599694789079015577),(1371,3449161),(1372,2892105),(1374,495447640419844149),(1375,549490835746865190),(1376,900803498021822473),(1379,13208332683068834390057),(1381,900799093062967305),(1382,609131789255712101701691908149),(1383,421970906644067232909768373813455072993298),(1384,9003051565391755419781),(1385,2693463348084249665556),(1386,139103724904664),(1387,116556621946973),(1388,1139536614974398665),(1390,9445818456958974992544),(1391,170428463489062),(1392,13134545706772720951337),(1394,2695479),(1396,1711498158918287452),(1397,1724931989905834064),(1398,131957435981998),(1399,3514711),(1400,2810167),(1401,7969930299079092478085),(1402,11363577184513824161817),(1403,74357461319994025059098759),(1404,1139543212245663908),(1405,3449113),(1406,208922041360492),(1407,170428664815654),(1408,15089999637986056552494),(1409,76473634987712128990503090),(1410,563003283091013663),(1411,13134568224770857803817),(1412,8412616123095850721344),(1413,140753999012056),(1414,309521886043794948979329105940),(1416,4612077878329515515969),(1417,14020088513050473963612),(1418,19647332235247982129446932),(1420,77380550699847784177729740),(1421,12987016787981905764384),(1423,17181630677),(1424,9076870067985174610088),(1425,139103053717710),(1426,11879637126),(1427,37783433354935644885319712),(1428,564564738362135384879714967593),(1429,139103322153148),(1430,4169450589554852831249),(1431,1531305793096949828),(1433,423386199231971366),(1434,423386198426689574),(1435,3800421139085892550676),(1436,2007164),(1437,72544072599584778579771593),(1440,9445746396616224137249),(1442,8412098143715613548569),(1443,77380144799411771631329440),(1444,73753182891143742128226472),(1445,77379554463065167451390111),(1446,15385039467770878173204),(1447,12101424440460527869977),(1448,12101424440460393521157),(1449,12544240884268099321929),(1450,2007092),(1451,37783433323421443952320585),(1452,4949474988139360190908788021829652),(1453,27716370470),(1454,210013231210558),(1455,114860497212360430753120276),(1456,8412616109901711056921),(1457,2140029502323630850052),(1459,129757741859012),(1461,1040433780048076967),(1462,20804280358),(1463,68916741666347340694356100),(1464,2693517391279912386585),(1465,27716730945),(1466,21542453301),(1467,106389641590200916993515552),(1468,3481897),(1469,623990693146725068796143673369),(1470,114860939934234693262360653),(1471,117658348167263),(1472,15200680126069894455316),(1475,99136086609449551411879961),(1476,3547445),(1477,4612172457770383466516),(1478,309517654545131344500346880020),(1479,40878142403238241520247975905333608473),(1482,72544072604082879709167784),(1483,2531609),(1484,954875284611965093),(1485,382841706011426841),(1486,436895897461628953),(1488,105559626096665),(1489,3481929),(1491,1481701871268823048),(1492,9076838540037124849798),(1493,436895896656142361),(1494,4501501003276764282912),(1496,1400681613432176678),(1497,29319845686869884097691656),(1498,7969952822025031950489),(1499,1581080),(1500,71939609626716073085943942),(1503,391858252256002086),(1504,1035945576267300947),(1505,3726625148993387438105),(1506,14564384852),(1507,74357719596934544566665266),(1508,106389641527147772022104089),(1509,1585320401323024457),(1511,20804182054),(1512,9445818464106471563440),(1513,633901773675297423283573186764),(1514,549499634591768623),(1516,1080943079768596521),(1517,13208332683068834390054),(1518,9445872510601272983675),(1519,8855391997672062066729),(1521,130857387729094),(1522,106390084249001693230407705),(1523,1080969473349263401),(1524,604183656134310872472079630468),(1525,17249050720),(1526,72239811764105944402854024),(1527,1153060606586691772),(1528,3136320334185749331972),(1529,12101573072442572177416),(1530,3394583752916427022356),(1531,29319919527918515213860884),(1532,126457259679785),(1533,1720437186572705854),(1535,106397573627092320303743008),(1536,1612349146651205673),(1538,13134644785966536564809),(1541,1441220604597854240),(1543,8412152194057900466201),(1544,1616840099679748127),(1545,108211847827261846859669536),(1546,4612122919274463871008),(1547,436899197338763296),(1548,11363433067675876753413),(1549,1585320401255964704),(1550,20804255763),(1551,9076879075184429351078),(1552,29319919527918514005606420),(1553,15680187355355293204488),(1554,968361341193601156),(1555,8523395679932774604932),(1556,83569393803297),(1559,1612345298024710185),(1560,767553956336838364962102591492),(1561,210014103674911),(1562,120960709206164),(1565,9335025395928628043977),(1567,122609976574111),(1568,123709890928846),(1569,508963389520199721),(1570,118210855485512),(1571,99135643833552435346219033),(1572,170427658084359),(1573,1261030437799796743),(1576,12101501009351378804744),(1578,37782363340203722644037638),(1580,1711436584052031547),(1581,1711436585461653596),(1583,210014908588079),(1586,210027525054511),(1588,33852284393686771224117264),(1590,1040453574143418569),(1591,981902929958609095),(1592,1400679964164792358),(1593,14362312789),(1594,19931742246),(1595,10330559509787811454981),(1596,905307647540011140),(1597,3579091732647238639636),(1598,9445872500154771898583),(1599,1819489987478298665),(1602,76473782561672966145056988),(1603,8449626720235536687237),(1604,1071983720075550921),(1605,77380587498748243787415740),(1606,4549871992728564480285814716893645783601627209),(1607,14094897806459651350560),(1608,9445872513900143747292),(1609,210015110414401),(1610,1914091971422060592),(1611,1607818055877165076),(1613,1040449721489588296),(1614,1040457422299799716),(1615,8412616101105618034729),(1616,14094897793815267631136),(1617,1860048775423967273),(1618,25636487227),(1619,8412670170693921841193),(1620,33853944789827131770781740),(1621,2140020493476518051844),(1622,4990042280206309504225034221305990),(1623,13208377720165357969481),(1624,250093207781356229803358027796),(1625,810742502202318983),(1627,10920936402532599889945),(1628,4612235513113841639501),(1630,4612077867332654063641),(1632,6198560919062917324825),(1633,77379554490089514330611913),(1634,5192923330552647033851778346565820),(1638,130857387704417),(1640,604183655912936430039030988932),(1641,1837521980522930254),(1642,138553499295951),(1643,762659319474357767117593583620),(1644,129757876101316),(1645,14363033724),(1646,9076770979996407218326),(1647,977399327914262568),(1648,154496886644823),(1649,130857387728993),(1650,564538440425052069116923682841),(1651,2941239),(1652,222657614962764),(1653,1387141674538803220),(1654,1040449725382860996),(1655,30830818516487424524591129),(1656,1031445275377049801),(1657,73752924596188818204934345),(1658,8449622216635707965641),(1659,1040457422299537541),(1660,67400824447229518799904788),(1661,9445818463006959935664),(1662,4501501006575768682537),(1663,1261048029516038151),(1664,227054990278726),(1665,12544240884268099248148),(1666,810731505945059460),(1667,139103322218580),(1668,77380144799411771564171424),(1669,1531276106215890964),(1670,75566940564456010818404530),(1671,1126026915805282482),(1672,169328817643540),(1673,20804280373),(1674,1825632291588037695523162335420437),(1675,1400688210166300722),(1676,8302034753247350628512),(1677,9003002018649834406021),(1678,990910679573217413),(1679,9445746397715535339721),(1681,334876235092653922224198150416058621829140),(1682,633897239723808981262551138464),(1683,111225787599531549271793705),(1685,9076883578784056991945),(1686,76473450461726245536727208),(1687,8154433775210881163462),(1688,8449581680390569533588),(1689,3726683693039764185108),(1690,463918595878305799),(1691,9335065929974743187604),(1692,1062975420436652196),(1693,309519165702297758803371040788),(1694,9076770979996205965462),(1695,122060220833942),(1696,27716493365),(1699,140753864810712),(1700,1139534415078768788),(1701,9002984002601856114836),(1702,237502900961340),(1703,292768064666484768),(1705,1040449725181534344),(1706,1878068121400131637),(1707,1544801748974714930),(1708,1950087779065298964),(1709,9076798002144061571207),(1710,122060220833927),(1712,134156593668311),(1713,1040455773837779079),(1715,9076770979996205637767),(1717,1153048512697016455),(1718,633901773675243375689729745096),(1719,139103322153108),(1721,238048629899302),(1722,197366699671590),(1724,1139528917520589001),(1725,9002997515050206584980),(1726,8523368650087397916807),(1727,77380587521264590978752660),(1728,1441187618913247257),(1729,53332152950837),(1731,1031441426146336915),(1732,127008962543780),(1735,633901773121827541580049457358),(1739,77379554463065167250063519),(1741,8892362086054467592393),(1742,1384512),(1743,972891882211803271),(1744,12138444044789535285268),(1746,76473450452711899523522708),(1747,131407076245681),(1748,567041827846181653771925487748),(1749,8892344072204908527752),(1750,9335137994716412084412),(1751,1040457421292904613),(1752,123160269267102),(1753,111225750706035704868872240),(1754,96718677692073663508422681),(1755,71637267500358471861739718),(1756,40878142403238244434833543401881018393),(1757,508963389251969065),(1758,4612149942519683522601),(1759,131957436039345),(1760,125359158239381),(1761,7261914757906635710466344683380773),(1762,1837528577726980174),(1763,405366852517617708),(1764,120960709206212),(1770,123709689569481),(1771,9445872508951536083157),(1772,12483715221),(1773,2793783),(1774,69823399128562963753476149),(1777,9335092958719131476115),(1778,1720563080654151745),(1780,33248854623155220946264102),(1781,1337629569381580838),(1782,107599010140682713743925289),(1784,130857387704544),(1786,436896998114107430),(1787,1139536614974202029),(1788,1031442526463664276),(1790,67077121941551),(1791,170982246301761),(1792,1108018014853988545),(1793,1720443784515035223),(1795,609138741169542762574323712134),(1796,1085494519159070936),(1797,1387164214594281513),(1798,76171329727819428086292676),(1799,990912329042010308),(1801,1139531116745236676),(1802,2941237),(1803,9445746396616225054880),(1804,77379554476576516424859807),(1805,77380144799410671918325920),(1806,1441187618040913952),(1807,15101272136),(1808,1396149972298440708),(1809,712735),(1810,77380144799411771630887057),(1811,981899631423725713),(1812,238051180060713),(1813,19931766822),(1814,9335025395928359600324),(1815,9334863232799689334808),(1816,11438305440068817715206),(1817,7969930299079092674725),(1819,30528992813381748808515604),(1821,10920981420936351916049),(1823,77380144799411771899814089),(1825,1540287703248683081),(1826,13134590742771008118852),(1828,1139545961829933257),(1829,1157563653303771201),(1830,7464233777429770628539699872514124),(1831,35738154868784),(1833,8523409190731656716435),(1834,4990042280206309504225031536951430),(1835,93693891081161283605831701),(1836,15827698275144519852052),(1838,3505273228957730586668),(1839,11806479192865823432752),(1840,123709689569425),(1841,9298271534214339461316),(1842,119311306506264),(1844,1157541660789178452),(1846,73752924623188422783451269),(1847,11363649242107862130708),(1848,1387164214124421140),(1849,309517956776577237110430744620),(1850,116551789518869),(1851,3542193746401240399948),(1853,68916667739741308687400985),(1854,105565801316527),(1855,1040457422433755271),(1856,13503521126143398363185),(1857,102762089251001896586608646),(1859,1031448024424554697),(1862,1108016365720846471),(1863,1396172513494868009),(1864,170431215026217),(1865,1720443784716410942),(1866,10330559527381406916633),(1867,1099010815733539032),(1868,24092983361),(1869,1337625720956297257),(1870,463926290513526825),(1875,41543324325933788479261859339272626310),(1876,53332152991809),(1877,693273625967052098187840192537),(1878,1013429226996031622),(1879,1531274456545263635),(1880,1139528367697231896),(1881,15385579921719079870565),(1883,1842007985816510510),(1884,4612122914324849532953),(1885,107598198429891477224464425),(1887,4575080795294830805029),(1889,10920801280799883427865),(1890,8892344070555641102472),(1891,1035942826683719814),(1892,60479649800257),(1895,563012082741026869),(1897,279807697917532493240246599712),(1899,240188176051521727687334985745),(1901,68725785681985),(1903,1400688211173105726),(1905,12544240880419607224340),(1907,188022998622278),(1908,77379554463065167451660447),(1909,1720442134777831503),(1910,126034243319974085320417305),(1911,10920927390935567114248),(1912,4169428083100581437471),(1914,500952475217239648821273494983497316958249),(1915,12101424440460393652249),(1916,68010268698602296885641361),(1917,5192920853160710131223450944585897),(1919,68725987008577),(1920,1711436585125765173),(1922,1720443784716410974),(1924,1657386792661942317),(1926,12581062304373972213785),(1927,12986944723789791436832),(1928,30829748429675369062522886),(1929,222105711403052),(1930,9335178533710396661980),(1932,63169768658624990138630152),(1933,1612356293946564646),(1934,1878069771674361916),(1935,8191250673024489439367),(1936,1040455773166575782),(1937,1261030437329993735),(1938,12544240881519320178708),(1939,11437386692552439537708),(1940,382841706481360921),(1941,14020088513049668362285),(1942,1013431976379171014),(1943,562985691710398496),(1945,1540284404713775177),(1947,7464233777429512374122667938791500),(1948,210014909087809),(1949,1824004580007124998),(1950,1711436585125814331),(1951,88520954478622),(1952,9076879075184429613254),(1953,1139536064413335652),(1955,69521204585161854402232454),(1958,132506252427473),(1960,1612349146650951721),(1961,76171182104318444939321492),(1963,1080990919330218182),(1964,114859759342613973703311405),(1965,1860055372158091323),(1967,13577312604387119996969),(1968,990909030104375492),(1969,30528587061584315375886356),(1971,3763586205429203845164),(1972,1819489987679658030),(1973,8264952076524132671509),(1974,79169199546393),(1975,1540278906820042759),(1976,1603338098971279396),(1977,9076811514592278274183),(1979,13134644792563807584292),(1980,255045874448395006292185522196),(1981,8892168405978568753288),(1984,11363649248705133297709),(1985,13577312601638340788271),(1988,1842018978516606982),(1989,170431214952489),(1990,1720442135448633391),(1991,9003096601389707141316),(1992,1013432526336262303),(1993,83568588398613),(1994,14094753691269427855407),(1996,9076784491345179041942),(1997,279807697917532493240246542368),(1999,120410952949913),(2000,8523413694331284504783),(2001,940872213290171886424493031470),(2002,98966248267911),(2003,3505273228957260824620),(2005,1261048029985841159),(2006,53332153114689),(2007,11474325221644538421268),(2009,1441214007527809041),(2011,27917795378),(2012,153940822007828),(2013,139103322169557),(2015,8892344075504718643407),(2016,1720442132025958439),(2018,69219231389185426411004063),(2019,122603935817793),(2020,1384500),(2021,5111771407403391016002445263831172),(2022,77682376308355324911845512),(2023,139104395911369),(2024,1085493418036633764),(2026,74357830277398993468489897),(2027,9335183037310157815977),(2029,139103322218702),(2030,940872213290266487855325290545),(2031,30226355606674611573563412),(2033,135805055565988),(2035,619039843558363570424115511442),(2036,68916926151808524284928198),(2037,1384472),(2038,68725987008574),(2039,1108016365720846513),(2040,42540184490400455946929042787837460656),(2041,122060220833990),(2045,8855513641600037798089),(2047,15090697706924220350489),(2048,1013431426824708302),(2049,122060556394709),(2051,131957436039359),(2052,116561655931021),(2053,1040457421494231177),(2055,11953868503918762827785),(2056,30528439411059537521967124),(2057,74357940935342691024519315),(2059,86865780940825),(2060,16980295892),(2061,1139528367697362984),(2063,8707894651365021622478),(2064,604180935829842289425464361095),(2065,127008962617485),(2067,8892303533760948240520),(2068,77379554463065167384551569),(2069,130857387704518),(2073,3468379745757778223129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2687362 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176428482750c79 0x17f403e40818556 0x3f9a03ec2cf0d6a 0x9d403e85010d52) (w 0xd1c6c48cd904e2 0x240358df70102 0x15dc32f8e07001a 0x51a035c28d0cda)) (q (w 0x19468780b7025a 0x19600b855b0d52 0x26c5658bd9152d 0x1ee09982e100f6) (w 0x1f6471800311c9 0x1ec66c80651a49 0x3c03c834704ba 0x2046fb901b1fde))) (q (q (w 0x16b41078189041a 0x3ab41f883eb1642 0x1f45f185771d1a 0x133433c806b1016) (w 0xa3400f801701e2 0x19633688930cbe 0x24444798b2d10d1 0x9404d89d10006)) (q (w 0x36242db831d2012 0xfac03281810b22 0x3fbc80d8ead041e 0x2f8c7468b210b5a) (w 0xa3433c806b1016 0x15dc449865f0cda 0x7c00b80f1099a 0x19fc01340298052)))) (q (q (q (w 0xd340c482ac804f 0x9c2f28be30b5a 0x242c54688a505c2 0xa4262890111ce) (w 0x9e2bb801f0cda 0x7c014c4af1139 0x2d8a013c02700cb 0x387460e8c4b18ee)) (q (w 0x1e0c49587191816 0x20a477a406b85c2 0x1e5c16b8a290f9e 0x8b42218f8901e6) (w 0x44c0524079809e 0x1b9438e87c704b6 0x13bc3e9874d1386 0x2d6a03dc44309ee))) (q (q (w 0x259c5c08b8b0356 0xf6c79e807a80fb 0x25643dd8d271ebe 0x13bc4e187c70f96) (w 0x13c03c807d09ee 0x407180cf0232 0x622185b9045a 0x215c4958c1d159d)) (q (w 0x19fc2218f390d0e 0x7cc0d1407985c2 0x3d643c98e5d0066 0x25644ad87790392) (w 0x6241428767129a 0x19fc2cd85e50b5e 0xd34290852305c2 0x1e4416885680f7))))) (q (q (q (q (w 0x3b6c002807b1e72 0x231c000867f05c2 0x229448a837b0b36 0x2c4a000c0171216) (w 0x1e627b832b033a 0x13345468fc90001 0x7c00b80f111ce 0x7a000c065004e)) (q (w 0x2747b1407b9c3e 0x1f6192844300be 0x110c7928c5516a5 0x3232040c355069e) (w 0x139403e8e310c62 0x3cec37287390fa6 0x166c06280bf1f12 0x24ac1aa834f0886))) (q (q (w 0x2043dc897f0f86 0x6c448407d802e 0x5c03d807d1ec6 0x2e8c1cb86fc80fb) (w 0x224c03e84890f96 0x5c03d83250886 0x1f6290893280f7 0x3e2403e8a7f074d)) (q (w 0x28943fb8847188e 0x3dbc1a780810f7e 0x110c3cd87c70912 0x26f4040407d9ec6) (w 0x22fc02f807d128e 0x1ec4708b091f92 0x7c26280170886 0x444f8c731136)))) (q (q (q (w 0x1072000c065004e 0xf6477b87b31972 0x9644bb83290e92 0x38840c586310c6a) (w 0x1c17082850502 0x8d47779019114a 0x1c4439e879b0f8e 0x17c48188ff0ece)) (q (w 0x7c48084c511e2 0x17943864007802e 0x15c414083dd1256 0xb8433686350c5a) (w 0x24ac42b8c9280f7 0x17143108e210bca 0x15aa03ec2e10b6e 0x2bf421c86d71f8e))) (q (q (w 0x1db438b80fb0266 0x1f42c281671c42 0x69c349807b0262 0x219c21c805f1206) (w 0x5c36b82e10456 0x131447888ff19b6 0x256449e801f1202 0x23c447f8097000e)) (q (w 0x1e00f8901098a 0x238c003828d1185 0x224c01380650002 0x224c145801f11b2) (w 0x161443d87f08003 0xd3c4a48c50800f 0xd0400b40278a2e 0x2e84670871280cb)))))) (q (q (q (q (q (w 0x224400b80010472 0x102409d407b9136 0x3ce442a87e30a9e 0x22945d0867f15ae) (w 0x338c2f280170472 0x34b4451407d8002 0x7c255837b00fa 0x1ec240801d00ca)) (q (w 0x22540008893002e 0x2fd2032c8910472 0x3f24032407b864a 0x23ec25f890680cb) (w 0x23fc77f800080fb 0x7c03288f10966 0xd341588cc48103 0x4d475481b709d2))) (q (q (w 0x2044848e6905c2 0x19b447884b311fe 0x40a288930cbe 0x8744cc807d002e) (w 0x48a040c01f00ca 0x2304479809108e2 0x51404084bf0956 0x1f47e480170002)) (q (w 0x7c032821d1332 0x39ec00e8cde80fb 0x400f8893002e 0x12cc488401d80ca) (w 0x17e4506408191f6 0x15dc6718061154a 0x204365828d003a 0x400f88930006)))) (q (q (q (w 0x226a00ec07d00ca 0x20600f80618966 0x20e0008fad00f9 0x1940418081112d) (w 0x7403188a48107 0x2394000807d08ba 0x20c00f88e10966 0x225a00ec065043a)) (q (w 0x2b5c7d1406380ca 0x21ec41e8063097e 0x3bfc33f8fed05da 0x225c0408001003e) (w 0x12ac479406380ca 0x31451a407d897e 0x12cc47f4081817e 0x2662041c07d11e2))) (q (q (w 0x2dda044c0031d92 0x2dcc0a281850fb6 0xc28c80891332 0x1f425990188113) (w 0x19444b801f00ca 0x7c00b82390112 0x229400e80650002 0x12cc44b400180c6)) (q (w 0x7e0058260803b 0x74031c19b1135 0x4131801701e2 0x41318062803b) (w 0x3b4a031c01701e2 0xd82032c1f503fe 0x19dc66c407d8776 0x32cc0d140898aee))))) (q (q (q (q (w 0xfcc2fe8a4f0372 0x3432045c00104c6 0x9842e584510d16 0x3c2298de2811f) (w 0x293a048c1d3033e 0x146c24885db16d6 0x19641d58a330112 0x18c255801d06f6)) (q (w 0x2c05a86550aee 0x25e000826304c2 0x1ae4367817905a1 0xebc2ec86b102b2) (w 0x4131864f012e 0x25e67185770cb2 0x25fc57a8f3911c5 0x94c388870f1426))) (q (q (w 0x22ac5d588e2813b 0xacc7d58f10814b 0x27cc1818a8b03ae 0x3ce442b87831256) (w 0x2e8444a825305c2 0x123c687867d013a 0x3d040d3829103e6 0xfc0ac81630c02)) (q (w 0x25c58183af0bb2 0x98c00b866d0b36 0x338c2f284ab0002 0x18c00e85770cb2) (w 0x22545ce8898812f 0x12ac00080170522 0x7c68740b780c6 0x2d242ec86a90a36)))) (q (q (q (w 0x18047a081cd091e 0x196400082630cda 0x18c255801d06f6 0x338c04b80b70aee) (w 0x1b2c3cf85dc803f 0x12ac00e837b0cb2 0x7c44e409780c6 0x7e03184af012e)) (q (w 0x74425786010109 0x7e0318097003e 0x2bfc042cddb08cd 0x2de48088e7018e) (w 0x2a4415886790d69 0x74c3468253028a 0xea404485db0422 0x362418e80b70cb2))) (q (q (w 0x39fc22b800f02fa 0xa4452781890882 0x12bc4be85ab0afe 0x15dc336801701e2) (w 0x18c255801d06f6 0x25c00f800104c6 0x16ac2bf8291112a 0x5c07884af12fa)) (q (w 0x741bd85770cda 0x413180630956 0x3b5a05fc097003e 0x23b443180c70826) (w 0x8c443340c591c6 0x5146f48a9d120e 0x13a4592809b018a 0x402401280b7017e))))))) (q (q (q (q (q (q (w 0x3c0be8d89063a 0x624129844108ae 0xfec1f785e5149e 0x16ac2bf8e7f0522) (w 0x5c07884af12fa 0x741bd85770cda 0x413184ab012e 0x3da05bc063003e)) (q (w 0x1db4099871706be 0xa9c0748283025a 0x40c6f18d0f094a 0x74c73f868d016e) (w 0x8442bf83f707f6 0x293c2d585db0312 0x7c1d4897d0112 0x3c43368577012e))) (q (q (w 0x5c000825304c6 0x12bc00e837b0cb2 0x1f200fc0630956 0x15341338bfb0f2e) (w 0x1de442b87511636 0xae41108ba30fc6 0x1db44a6892b0566 0x2bfc5488a9d0ed6)) (q (w 0xb840a2841304a6 0xc0c1598f1080fb 0x1c5c3bc8f811f56 0x1d9c3b6894d1426) (w 0x25e5e280628113 0x74660801f113d 0xa440008017012e 0x18f42ea8fd6816f)))) (q (q (q (w 0x2c5427482b10d6a 0x94c0a282e100f6 0x196444e8895018e 0x25c03184af003a) (w 0x98c05b82970d96 0x227c00b80f10002 0x2e5c344407b803e 0x1d9a05bc0570726)) (q (w 0x1b947188447169a 0x404450d40bf8e6e 0x2fc3888cfe818b 0xbb4161874b1dda) (w 0x5bc063825305d2 0x25e4572838a819f 0xc845f840e380a2 0x24f442b8ee317f6))) (q (q (w 0xa043b3892b137a 0x31420980cf01c6 0x3140b88253018e 0x23a458488ed019f) (w 0x2ca4063837b04a6 0x38e1bd80f1173a 0x33a079c1710189 0x94c46688c9010e)) (q (w 0xdec07182fb018e 0x7c5a2801c819f 0x33c00b8001012e 0x25c03d80e30522) (w 0x7403184ab003e 0x166c00b80010d26 0x36cc4fd8f8c8207 0xc9477184690c5e))))) (q (q (q (q (w 0x42c36287c28217 0x3e2085c2e1018e 0x144089c76d0e2e 0x31c12980bf1a26) (w 0x111477140bf9786 0x100c42787a9137a 0x42c51b86c70816 0xacc17f874b0bde)) (q (w 0x3140b78b9b05c2 0x42e1928253018e 0x42c77687671a25 0xa440b888e7017e) (w 0x2f0c19288c7018a 0x1ec08189151232 0x94c2cd8097018e 0x7434980170002))) (q (q (w 0x7600f8063095e 0x344a00fc0c3016d 0x2702031c0650112 0x19602f825318ea) (w 0x351a03dc6bd1cdd 0x25e00e80898cb2 0x2e8405bc6cf1a8d 0x31600e80170cb2)) (q (w 0x22600e86cf0111 0x104c03e867500c5 0x237a031c2e104a6 0x2a741d085710c12) (w 0x6240de8c890fe2 0xa5c28785e516e6 0x31146368acd1bba 0x166c4518063112e)))) (q (q (q (w 0x113c06282530cda 0x7431280891136 0x407882630336 0x22640448895002e) (w 0x215c495883480c7 0x18c5f5809680fb 0x3c26c87d480c7 0x39fc67b80c59b92)) (q (w 0x15dc7d082971646 0x1b344688915089e 0x98c00b80f1012e 0x196405b801d0002) (w 0x1b3c3b940b7803a 0x22c7164103803a 0x15dc64e833915b2 0x23a085c179003a))) (q (q (w 0x18041ba81d1001a 0x307a047c5771e82 0x19b404785fd0122 0x74312800104c6) (w 0x42c67b81790aee 0x39fc59180c4811f 0x33dc047844f1f42 0x227c2bb8ce3052e)) (q (w 0x5c07880b70206 0x23e00e800104c6 0x206c2878c27115d 0x39b447884131356) (w 0x3d046df8ffb0166 0x66c47f86590cda 0xa5c2bb8625120e 0x514078800104c6)))))) (q (q (q (q (q (w 0x1b3c47182e1002e 0x240467185e50f92 0x23c481801d15aa 0x16c07d409180c6) (w 0xac1d187170136 0x6f40dd876d001e 0x293c68984571b12 0x3e841f783fb0116)) (q (w 0x5e473f809106de 0x238c14b8ce3028a 0x1f2456a86cf1202 0x23c47f89030aee) (w 0x4131819b00c6 0x18e00e801701e2 0x624141831d0109 0x22c52784411b12))) (q (q (w 0x31c129836f1f42 0xa5c0bc857700c6 0x413187c90d9e 0x21600b80f1003a) (w 0x11a4470854513d1 0x25fc5128f390d82 0x18bc3ac8761013a 0xfc0b18a1b13f2)) (q (w 0x94c18e829d0762 0x3fec2f280c708ba 0x36fc736800f0146 0x2147a080b30cb2) (w 0x15dc336806319c6 0x1f2436782971cfe 0x5c078800104c6 0x292045c01d0c4a)))) (q (q (q (w 0x3e644bf850f02ea 0x2d4058875909ce 0x58c1d78d0f13f2 0x36242ec86ad0d4a) (w 0x3c22b808b19b2 0x3d046df80b31cda 0x19643368e7f010a 0x15dc031845d0c4a)) (q (w 0x1b3c14b8ce30bca 0x7400082630f92 0x2392042c01701e2 0x1f243678085173a) (w 0x7407882630336 0x21600b80630002 0x5c0008b9d00c5 0x66c04488e50117))) (q (q (w 0x5c078800104c6 0x23e4a78e948113 0x94c65580918506 0x1d8438b8e948137) (w 0x812051c9f9013b 0x28c74a870f129a 0x28c04e86ba8147 0x225c0718291019e)) (q (w 0x189434980010b36 0x5c031845d003a 0x284204ec08b010a 0x3940078c3f00e2) (w 0x12840528aa10936 0xda43678651052e 0x3c43368d471676 0x189432c800104c6))))) (q (q (q (q (w 0x5c031845d003a 0x2740458089010a 0x18e0ab8d96803b 0x2272042c08f1069) (w 0x7604b86cd003a 0xfc1e284950305 0x7342f08b49066e 0x98c36e8291172a)) (q (w 0x15dc32d801d0002 0x3f3466c40898f92 0x235414b900b0f92 0x3c400082630cb6) (w 0x186c5f1408b802e 0x97c430408f871a 0x2bdc0078fd5012f 0x2b442e8808b011e))) (q (q (w 0x23542e78d2b052e 0x196c2bb87c90112 0x413180f10cda 0x58444d4089802e) (w 0x5c23c84e9113a 0x14644a1408b91aa 0x2274047c89b1742 0xd341b4808b0176)) (q (w 0x22e46a8459002e 0x16c40de861b0745 0x235414b808b2056 0x4131801701e2) (w 0x3d5c045c66d1a8e 0x28e00e86dc813b 0x2abc41a8ee71161 0xe3c42b88511256)))) (q (q (q (w 0x2a4094865716fe 0x433680a71bb2 0x244c0fe88b0814b 0x4b409e8b7f026a) (w 0x11e46bd84e909aa 0x2bb410a809f014a 0xc5c18c889d199a 0xe341c880a3061e)) (q (w 0x22c04e834d06d2 0x22400e80010696 0x19b404b800b1a8e 0x404a045c3af08b2) (w 0x19b47b0847b1bb2 0x33bc473409d88b2 0x238a051c9011216 0x5c1de88ff1d92))) (q (q (w 0x296000801d114a 0x2a679081bd1309 0x2ce05183e70149 0x3c42cd82970152) (w 0xdec0008263002e 0x22d43eb88a68153 0x273c0fe897f115e 0x3fa05ac67f16fe)) (q (w 0x45c54c812d0162 0x17942038215016a 0x1164000866d199a 0x1f5a058c01d114a) (w 0x231c48a84431a02 0x19fc05889011216 0x10fc3ad834d114a 0xa4418783191146)))))))) (q (q (q (q (q (q (q (w 0x22c04e80a911aa 0x7400083af012e 0x22e6a3866d0112 0x110c3eb80790029) (w 0x347203cc7bd057e 0x229204bc45114c6 0x98454c8097016a 0x179420381d1042a)) (q (w 0x3c076889d199a 0xebc7a0875b06da 0xa4418783191146 0x98c00b80f111aa) (w 0x19b4044801d0002 0x28a04bc08b1a8e 0x400b859b014a 0x40ac30d87de813b))) (q (q (w 0x2a41b480b28153 0xdec00e859b0dba 0x404b8d470112 0x186c36e40a9802e) (w 0xcec1d28df1003a 0x351c1b6800f00e2 0x98c04b82970116 0x2a400b80f10002)) (q (w 0x67c0de82ea8163 0xa5c05480b10b62 0x5c078808b012e 0x22e336800104c6) (w 0xa441f78af71751 0x34ac1b286dd2056 0x743368d470116 0xa446b58ba88117)))) (q (q (q (w 0x19b42d88211080e 0xd2c0ca4097a056 0x6f42d840a98012 0x22c32e80a91752) (w 0x3a2058c66d0112 0x2744e5849b0a6a 0x2c45b7800b075e 0x1f7c2f283ef012e)) (q (w 0xdec00b80f12056 0x22c32e80a90c82 0x2ca04ec66d0112 0xdec00080170b36) (w 0x24042218bc68153 0x94c3368ccd1216 0xd478840b18002 0x25e407c8e6f03f6))) (q (q (w 0x1f3c49587191712 0x12245df82bf056e 0x240406384430dce 0xd6129890b122a) (w 0x2c42f282fb0149 0x29ec00c8f76814b 0x1f1c0c7893d1556 0x16e41298489177e)) (q (w 0x18cc003401982d6 0x1e2dc816b0032 0x1c00cc29102a5 0x240c05288e3043a) (w 0x229401a837b07c6 0x2241a68369003a 0x1e2cd80170002 0x16e414887211719))))) (q (q (q (q (w 0x13cc75c88e5043a 0x29647f890d018e 0xda44528035000e 0x22c32e809d069a) (w 0x7400b80010b36 0x242a045c08906f6 0x229400b8001014a 0x1fc46f6409d803a)) (q (w 0x2961f1887b1206 0x240403c85212065 0x87433f80a5122a 0x98c07881a7052e) (w 0x1e61bd80170002 0x22940008019002d 0x3bfc4714019803a 0x1e400c80a307c6))) (q (q (w 0x15c400b80010b36 0x22404e801d114a 0x7f4459401986f6 0x445283af0a6a) (w 0x22ba03cc50f003a 0x24241d7853503fa 0x276287801d0002 0xc7438c8fb90741)) (q (w 0x2962a38bf70fce 0x13cc1d785350dc1 0x1e404e80c7014a 0x1f7c28783ff07da) (w 0x19b400c83690936 0x22400e80170002 0x291a03cc08b0ca2 0x3c4958d6710ae)))) (q (q (q (w 0x346c41a82ef014e 0x14d426a88bb186a 0x126c287801d0002 0x308c467409d8cda) (w 0x62402681bd0ed6 0x22ec2d783a3106a 0xebc3d783f707da 0x740008921013a)) (q (w 0x19b41b4849b1396 0x1d9c759821c813b 0x22d4141829708f2 0x7f40c481bd14e6) (w 0x16bc1d180e90cfe 0x1ebc1fb83ed008e 0x94c13180f1075a 0x272c1bd80170002))) (q (q (w 0x19b41b4849b0a1e 0x87469d88a6808f 0x359c6ee88ab0522 0x29c18e800f116a) (w 0x372468d81fd0176 0xebc29a84d5186a 0x126c287809d008e 0x94c33683691396)) (q (w 0x18fc328837b0002 0x2760b5824a808f 0x227444d8eff1129 0x226c04e889e814f) (w 0x227404ec0011122 0x11c053821d0522 0xdec044808b00f2 0x22cc29281fc808f)))))) (q (q (q (q (q (w 0x7445240799216 0x7402388a48117 0xd341b4808e808f 0x352c7b080bb1a5e) (w 0x37241e18cec814f 0x309429d40b1866a 0x3c840de8d528167 0x18fc32e80a9016b)) (q (w 0x23a05bc291008e 0xd342298d4b0176 0x6f403885b1001e 0xcd40ca80b7002e) (w 0x11c14880b50152 0x10ac36e408f8cda 0x2a419a808f074a 0xa44023801d016a))) (q (q (w 0x29a047c0b71a8e 0xa440238017066a 0x1a405940a7816e 0x354c4e5849b00e2) (w 0x1944053801906d2 0x11c1d583a90cda 0x37fc689408f811e 0x1d41e440a78cfe)) (q (w 0x2ce1708d4e8153 0xaec054886b0282 0x166c05188e7066a 0x11c1bd800104a6) (w 0xa4400b808f0116 0x36c2051c047016a 0xda44e5849b019a 0x351c3288047003a)))) (q (q (q (w 0x28c31f82910cda 0x13a40a089da816b 0xcd40548f6110d6 0x239c15d80b50032) (w 0x23c05186510522 0x40458047002e 0x640038096811f 0x1d8a003c0470752)) (q (w 0x1c47f890d0e42 0x23c0008089002e 0x22c44e837b043a 0x8740478089013a) (w 0x1e045889d06f6 0xd7c44c8ad70149 0x3940078a9b07fe 0x2c401e850f0a76))) (q (q (w 0xda40868d5300e6 0x4131866d000e 0x11c1d583a9002e 0xa5c44e808f0116) (w 0x413180f1011e 0x1b5c5e84007802e 0x31c2f28219120e 0x5c06d80a71c9e)) (q (w 0x7445282e10576 0x29a00cc0070002 0x1de472f867f1fba 0x25e43b3894d12b2) (w 0x2294000804785c2 0x6644a8019003a 0x1aec3ac894d134d 0x227a039c2530dce))))) (q (q (q (q (w 0x8047a987671e3a 0x3a5c27180bb1a26 0x229432e82e10576 0x228c000801d000e) (w 0x6432e8e97112a 0xaa444d4019800e 0x10d443440898a82 0x1cf42748e3b0ade)) (q (w 0x31c2dc8aab161a 0x23fc48688c50e42 0x36fc803831a811f 0x110c3738bc70562) (w 0x224047889904a6 0x229400b80010cfe 0x25943e4837f003a 0xd341bd821d0c0a))) (q (q (w 0xa446b58ba906ca 0x1b6c6a3863f0cda 0x270a003c0070032 0x342c50d84650776) (w 0x94c81984431892 0x1d644a2894d018e 0x664fc8761144a 0x23943178b130439)) (q (w 0x242c67284f303be 0x2e2451288490032 0x166c06389f90ec2 0x229425984c5002e) (w 0x15ec1bd801d000e 0x403a044c00102d6 0x1e1c2c385850b86 0x13c02a87f70dbe)))) (q (q (q (w 0x94c737807b0ebe 0x13d4350404f82d6 0x3c4c10e8998811f 0xcbc2c485c50b72) (w 0x1b7c4068787011e 0x25e462482830dd6 0x2e244a687f71092 0x5ac12987590ebe)) (q (w 0x18bc25f84c51202 0x18cc225804f0186 0x7445280890106 0x5c000837b000e) (w 0x1d9c2dc8816812f 0x20344cc8283043a 0x30c04b82690576 0x94c319844b009e))) (q (q (w 0x40b5801d114a 0xdec00380890106 0x37d4000404f802e 0x20c26284bf1202) (w 0x13c1bd80070112 0x1d644a28664812f 0x2760c7880d1c16 0x156061805500f5)) (q (w 0x16e458383b30c2d 0x1fdc3dd85111386 0x1d7c0d6821d128a 0x39bc03d89990eb2) (w 0x27450f80bd028a 0x13c04b818f00aa 0x166c04480831202 0x12fc262801704a6))))))) (q (q (q (q (q (q (w 0xdec00e8007114a 0x345c140404f8002 0xf7c2d887950ae2 0x166c2448487069a) (w 0x7445282530cda 0x20e0c4800106f6 0x34440b782b71e21 0x7ec39a86e304da)) (q (w 0x24ac5c489791c62 0x94c2cd80830f9e 0x13c000801d114a 0x204c3d34083802e) (w 0x2bbc42a867f1c06 0x166c01a84890f8e 0x12fc262801704a6 0x7400388a50966))) (q (q (w 0x20a01ac57b0002 0x239201dc0350076 0x23fc4628eb90522 0x12fc26280171216) (w 0x7400388a50966 0x13dc01b40838002 0x31c2328d0b01f2 0x14644804037937a)) (q (w 0x1db438b8aef006e 0xec1418b330ece 0x94c2cd8083006a 0x12fc26280170002) (w 0xdec00e8007114a 0x13c0414035809e 0x3bfc1488998806f 0xdc22189011186)))) (q (q (q (w 0x12fc262804f006a 0xdec00e8007114a 0xa0c0c4858a806b 0x215c428892b155e) (w 0x338c2f285191c06 0x412989011206 0x1c45284bf098a 0x239a01bc035003a)) (q (w 0x15dc03982bb0522 0xdc1f188c7122a 0x229426280170cda 0xd4000801d000e) (w 0xde00384b31136 0x348a01dc061000d 0x24546c48577063a 0x31c00c83e302c6))) (q (q (w 0x5c000866d0b36 0x7400388a5098a 0xec01b803506f6 0x1e00384bf1132) (w 0x400a00cc21d11c1 0xd62278a6d1882 0x2f2c268831f1b8d 0x273c36181df08d2)) (q (w 0x1d844bf8a250fc6 0x2d640b1826d0eb2 0x179441782bf0cfe 0x94c32d857719c6) (w 0x1c47084f3018e 0xde00080171d72 0x1a6c28982ed1ce5 0x19fc5e589cf0d86))))) (q (q (q (q (w 0x3c9a01dcccd0bca 0x1a6c31c85c3088a 0x1f74495867f1796 0x94c5128847137a) (w 0x1f0c5c489f902de 0x15c427980c71a06 0x1f743dc897f0076 0x5bc5128847137a)) (q (w 0x2e2435d82b713f2 0x3ae44708d030f86 0x5c27980c7000e 0x3ae401b88e90002) (w 0xde0458001002e 0xebc80f83cf1b91 0x3e8400784d90faa 0x15dc255844f19ee))) (q (q (w 0xa5c01b88991cfe 0x5c000826301e2 0xe9c7d586ec8077 0x1a7c2c084ed17fe) (w 0x7c33f8b27011e 0x2f4541800711e2 0x94c0a282bb162a 0x2bec55b877b12b2)) (q (w 0x36d43c087e30efa 0x240c1708001002e 0x30d427489da809f 0x13c1708b150176) (w 0x22540a282bb0076 0x22c00b8253006e 0x235445140378002 0x1ea01dc65d0956)))) (q (q (q (w 0x4e463d404f80be 0x186209804f114e 0x101a03dc8431121 0x1f2445e813f0c46) (w 0x98c336857719c6 0xa4446a801d0002 0x22b2041c65d0956 0x3c55088b500c2)) (q (w 0x18605d844f14e6 0x22445c385b91b41 0xd3424c8c9b113e 0x182044c0bb08ba) (w 0x3344287808903fa 0x4129866d17d2 0xa442278007002e 0x20c01d865d0956))) (q (q (w 0x1ec44f40618116 0x18468e84e9112e 0x113c14880830076 0x22c00380170956) (w 0x18615f874a8077 0xa4444c8c9f1121 0x1c01d800101e2 0x7842c8407b802e)) (q (w 0x196c003800104c6 0x356442440838aee 0x16dc5ac869b02c6 0x196c12980830cfe) (w 0x5c0638ce30aee 0x22c14884f30002 0xec44c807b0076 0x1c44b4037806e)))))) (q (q (q (q (q (w 0x5c0038b608077 0x1f2203dc2910002 0x1ec44e84af0db6 0x14c40fe888e80f7) (w 0x226401ac0350a1e 0x403d889d095e 0x203dc01d114a 0x3ce201ac4af006a)) (q (w 0x13dc7ca8f2b038e 0xb84234867f13ce 0x1dec4278a251092 0x3bb43ac87611712) (w 0xd7c4d983250d76 0x227c15d80351132 0x98c2cd8897112a 0x4003801704a6))) (q (q (w 0x227403d801d114a 0x4cc5f6810e8107 0x70454186730b5a 0x394c0b181bf0372) (w 0x3f2c007803f2046 0x5c00082530cda 0x358c7048007003a 0x196c17084af0aee)) (q (w 0x6246b988488113 0x942db81e70d3a 0x5f46c4803f0b22 0x19b415d80350112) (w 0x15dc000801d04a6 0x196c33f84af0f92 0x20c44e8297112a 0x3c401b88a500f6)))) (q (q (q (w 0x740008263002e 0xaec05940359136 0xa5a01bc253028a 0x19b401fc9af0db6) (w 0x4131801701e2 0x1ba408f810880f7 0x5a41cc883b0896 0x1d3c72b871f15a6)) (q (w 0x62c4bc89450e96 0x20e129894d0506 0x11245f9834f1ced 0x1e1c7ad8333070e) (w 0x2f437586df0aea 0x34440b4869f0b7e 0x89434186b71e02 0xcc46248083056e))) (q (q (w 0x284c4ac894d1746 0x94c388870f0e2a 0xba44bc408980be 0x1c24454408f929a) (w 0x9e01384ed17e6 0x1bac24385751aad 0x13e41aa84490d02 0x1a7c3c387d1070e)) (q (w 0x2d3c30681b4812f 0x25c36f8355031e 0x3c0434f85bf004e 0x23c41e873b0f32) (w 0x17c12982b70d06 0x2a8c06180bd1d2a 0xd541c340278112 0x6d43c587890dca))))) (q (q (q (q (w 0x20c655873b0f32 0x2a54761408380be 0x23e11381650662 0x30c74a80bd0105) (w 0x23c04480271546 0xd400b859b04a6 0x2abc79940278002 0x214406f84ed1406)) (q (w 0x1f6c2a38b7d05d2 0x3fb41768e03107a 0x104c33f887b0a32 0xd40008ce30bca) (w 0xbb47b34083913e 0x3f7c31c82bf056e 0x31c2218e5900e6 0x22633f82530b36))) (q (q (w 0xa44461807b118d 0xd4000866d0112 0x225203dc577002e 0x20c44f807b008e) (w 0x2013c001004e 0x5203dc03503aa 0x1ee427b84ef057e 0x110c77184e500e6)) (q (w 0x11c6ce4015818e 0xfc46140738002 0x5c078866d002a 0x9c01a800104c6) (w 0x299c4eb401580e6 0x1cc00a88c70826 0x9c2dc80350902 0x1ee03d8026802b)))) (q (q (q (w 0x160c0638e590ff1 0x231c01f80871186 0x98c078866d00f6 0x400b8035000e) (w 0x542b880270b72 0x2f4655401580e6 0x23c02a804f056e 0x9c00a87bd00ca)) (q (w 0xec000801704a6 0x20ea00ac01d114a 0x30c3a58e5715e2 0x87401dcaa3004f) (w 0x5c01a8001002a 0xfc01d88e0807f 0x94c38787590662 0x5c01a80070002))) (q (q (w 0x146477f887b0116 0xd47f682ed05d2 0x54451403b8116 0x20ec5788e30807f) (w 0x2ee2027c05700a2 0x80c0c485e507aa 0xd5442a8b351c06 0x20ec3728aef0066)) (q (w 0x12042cd87510e96 0x2df47f682ed05d2 0x1f6c28c867f107a 0xce06180bd10f6) (w 0x15615f81dd0d39 0x166c019804f01f1 0x1cd43a5870f0a32 0x20f43ac80550e92))))))))) (q (q (q (q (q (q (q (q (w 0xbb4129867f10f6 0x2384019cfed05d2 0xcc10e404f9dfe 0x5c000803b009e) (w 0x22c00a8035000e 0xdd46d78d888077 0x17dc80483d300fe 0x18a431580a1013e)) (q (w 0x230c02d82490872 0x1204003801d002e 0x19b436b89af006a 0xafc788401d809a) (w 0xa0c35d82e905da 0x39643b6876112f2 0x3dc0288133003a 0x94c2cd8aa301f2))) (q (q (w 0x22c00b80350002 0x5c000826306be 0x7633686d7135e 0x24cc7b785230ee1) (w 0x226406384431dc6 0x1c4438789bd128a 0x166c36b89af003a 0x22c33f80170002)) (q (w 0xec44e80350cda 0x33bc478401d807e 0x23d447086d7135e 0xec00e821d11f6) (w 0x400b866d0b36 0x7600a8035000e 0xee456824311e1 0x90c3b68d131155)))) (q (q (q (w 0xfe12980c71cb2 0xfc4578cbd11c5 0x1b5c4d78898807f 0xa44453404f8cda) (w 0xfc027897b0486 0x19b436b89af0076 0x5c01a800704a6 0xee00e808b0002)) (q (w 0xcc02a80270b51 0xba4176883d0eb2 0x94c28c8fed10f6 0x5c00080790cfe) (w 0x5401a8481000e 0x601d801d0116 0x87447a8eff11c1 0xd4003803b0002))) (q (q (w 0x22e2000c08b002a 0x5401a80011c46 0x11c4494001803a 0xa344528291112a) (w 0xb8455e40079146 0xa34148889311c2 0x447c88fb0bce 0x5543ae40158a1e)) (q (w 0x3ecc41a88691162 0x1b1c42b87831256 0x220c48782e10bce 0x5e28788e51222) (w 0x141c67a8c3b1061 0xb8417e8d12803b 0x7448388e3120a 0x191c33780170006))))) (q (q (q (q (w 0xa5433d88930c86 0x5414884c5051a 0x400386590d9a 0x14cc30140078a1e) (w 0x1d40e1815f17a2 0x3e9473e82f91d8a 0x141c23c86b51c36 0x36ac2e9834a802b)) (q (w 0x240348c851922 0xfc410983790aa6 0x19143238015144e 0x19644d6867b0c86) (w 0x131414682950002 0x29dc47140158dae 0x21f437388e4802f 0x864158801712be))) (q (q (w 0x16347bd81c5055e 0x5445282950b6e 0x190c6b0828d1126 0xd346d5867b0c92) (w 0xbdc03488370096 0x181410e84c50dae 0x6fc2c84017800e 0x14b427080170c56)) (q (w 0x1914219834b075e 0x36ac00486d70cf6 0x5e00384c500d2 0x28fc315820b1479) (w 0x20dc00b83370796 0x1b5c00080691b56 0x87400a8433098a 0x1b0200bc0070c0a)))) (q (q (q (w 0x224c287867f145e 0x87400a88a5051a 0x238a00ec0070c0a 0x7443e88e512d6) (w 0x138407580b90176 0xf2c00783af0a5a 0x2f4467d85e50b6e 0x20dc1cd8a9b0386)) (q (w 0x143c000801705f2 0x10cc302821d052a 0x19ec32486471ac2 0x5e26280070dae) (w 0xfdc41b81c317a1 0x9141d7401d87e2 0x5c099856f06ce 0x1b5c262801d0866))) (q (q (w 0x31bc1094017800e 0x15bc1b382451fd2 0x178c67d40278866 0x28f4019c20b039a) (w 0xd621987df1632 0xaec33f82e1164d 0x181410e8015114a 0x9c099828d1126)) (q (w 0x1b5c26280170cb6 0x16dc44a8001000e 0x87451e820b19f6 0x1c00086d70c0a) (w 0x28fc0e18daa804f 0x3fc201dc4330c52 0xec301820b004e 0x400e80170cb6)))))) (q (q (q (q (q (w 0x5421984c50dae 0x5e0038605043a 0x1fbc01d80330c05 0xbe41f889e100d2) (w 0x1eb458f8efb0c8e 0x131400a80170cba 0x181410e86d70002 0x17ec1784015800e)) (q (w 0x215c4f388a50a0e 0xa344498d131256 0x238436b850f135e 0x1c302821d002a) (w 0x25540fe88ac802f 0x6c4798531135a 0x21fc287828d1126 0x181410e88e1052a))) (q (q (w 0x5400b88f1000e 0x12bc00d88f2803b 0x238400b88f1003a 0x1c302821d002a) (w 0x347c66183ae800f 0x22943668507015e 0x5e00088a0802b 0x2ba00dc4ff1c1d)) (q (w 0x39424f401d8d9a 0xaec794402788ae 0x4062019c8a51fd6 0x1964366867b0cde) (w 0xce44b84c50066 0xee41a82ef1dbd 0xce7e480331b39 0x19ea01fc2e11e5d)))) (q (q (q (w 0x2262023c6590d9a 0x1c1c2de40338066 0x141427f83af083e 0xa4400388951126) (w 0x12e1468033112e 0x2254027c2bb13b5 0x12c099828d1126 0x297a025c4e90522)) (q (w 0x225405d82bb1eda 0x19ac229889308f2 0x1c403a8069001e 0xce474386ee80a3) (w 0x25fc4b188a280b7 0x19fc17083030ef2 0x248c500891c80cb 0xc0c3bd895900ca))) (q (q (w 0x3db2032c2e10cfe 0x2132038c1331df2 0x40388065051a 0x14402d8895098a) (w 0x12c14884c50cba 0x1c44b80331fd6 0x4cc42689da8097 0x38fc14684e9112a)) (q (w 0xa4402586d7136a 0x5400388970066 0x225c26280070066 0xcdc7198fd0800f) (w 0x31c457f40158856 0x12e3378a708067 0x140c3318ea708f1 0x1f5423a40518d16))))) (q (q (q (q (w 0x19678f837880b7 0x1c6337844f0609 0x3c12039c3ab17a5 0x140c039407595d6) (w 0x1e603e8c3280e7 0x2eb203dccf31061 0xd8c269407d8c5e 0x20e2978fbe80ff)) (q (w 0x2d7a043c6d30545 0x224a044c7c31092 0x9ec449408b81aa 0x25e13180d8811f) (w 0x224a04ec0d11125 0x35c449409f84ee 0x28e13c88928143 0x224a052c6691125))) (q (q (w 0x98c14b40a982f6 0x2c61318182815f 0x224a059c2751125 0x261c44940b5976a) (w 0x2e65038892816f 0x39f2062c7291125 0x98c7b540cd84c6 0x3465078892819f)) (q (w 0x224a06ac2630335 0x98c71740d7859e 0x37e13181e881b3 0x224a071c2631a09) (w 0x212c44940e98832 0x3b6131902081d7 0x36a207dc2631f49 0x448240ff84c6)))) (q (q (q (w 0x24bc1f2814e8207 0x2fca084c67f0d86 0x18cc2d0410b974e 0x179c6f581b2821b) (w 0x4360868464821f 0x267a089c1130505 0x30c60c41178db6 0x1d644a68bce8233)) (q (w 0x65c1108a9c8237 0x47e32c8d6c823b 0x30c02b83230215 0x30746528c311406) (w 0x1474129894d12fe 0x179c20989ab0a26 0x183c75b8dc480af 0x1f6c40e83031792))) (q (q (w 0x8a428e80570ef2 0x51408e8ed31356 0x94c20982e10bce 0x113c333805a80af) (w 0x1944698405b894e 0xe9402080b901d6 0x2c02020c0e90736 0x328c3ed40eb856a)) (q (w 0x47619a8f608217 0x1c41d7852b2005 0xeba08ec44f023a 0x47428284ff00e2) (w 0x4764c688fe80e3 0x2292090cb551ac1 0xcdc7c741278006 0xb40f680b08253))))))) (q (q (q (q (q (q (w 0x191c7f18b6707a2 0xb84621412d8c8a 0x18c46ba8f1a8263 0x3bc4018f1a826b) (w 0x2bfc2f381378ed6 0xb84077413b85c2 0x32bc79b413d8322 0x51e15d8a42827f)) (q (w 0x4de0c881371d1d 0x361c49d84c10fd9 0x54e1e1850c829f 0x5a431a85eb0fd5) (w 0x566137826b02ca 0x177a0afc21f1f05 0x194426083390cce 0x53c6c3893b08a2))) (q (q (w 0xa4c7258894829f 0x136c083812b1616 0x2c8c1d78e6309aa 0x34c41f58049008a) (w 0x13040698d87001e 0x2acc1e183390cce 0x3c03383a1029e 0x199c26080d31b0e)) (q (w 0x19c1d28339029e 0x34c19c8d87001e 0x1160a784c10cce 0x3a024cc790749) (w 0x13040a780d31b0e 0x64441f412b8cce 0x22ac47788eb11ce 0x41c0328e4b117e)))) (q (q (q (w 0x16414a812d0cf6 0x181469880b506f6 0x136c26a8d7d0866 0x10841e183af0a06) (w 0x361c33380d30092 0xe841b5814f1566 0xce402284c100ce 0x70454f40458256)) (q (w 0x16630e87ac8093 0x191402c81c11a71 0x34c401080770092 0x10dc21083af08a2) (w 0xce41d0839b0786 0x35e47164049808a 0x227202ccd9b0672 0x187458f406580e2))) (q (q (w 0x8401683a50b26 0x37e45538df90672 0xee400a80b08043 0x3f441d280231fa2) (w 0x8426a850d02a6 0xce4038836900b2 0x4b43d640158092 0xce41bd80070dae)) (q (w 0x173436586208043 0xe541f9802119aa 0x540008f4706f2 0x143200ac3390092) (w 0x194403481290fde 0x3b46988da501fe 0x199c00a800901f6 0x25a00ac0450672))))) (q (q (q (q (w 0x11dc3288453190e 0xce4333801508ea 0x10841854015808a 0x3a40074021875e) (w 0x367a016c339002a 0x2da010c0210856 0xb2024c0d10ca2 0x5402483390042)) (q (w 0x18740518592805b 0x3c6cf86450cf6 0x114469880e90092 0x199c19c8015005a) (w 0x1240518a9e8093 0x5401684511a62 0x2740074015897e 0xdda016cdf9018a))) (q (q (w 0x19bc257804b1ee6 0x317c0fa8f1a8093 0x41d6804880b3 0x19e597808e8093) (w 0x126a034c5091429 0x18f4321864d0aa6 0x1c46db408f8d66 0x2762ec84ad0852)) (q (w 0x227a003c37b000d 0xbbc1408767089a 0x13ec45a40a384a6 0x28e73a80a3116e) (w 0x35c18a830d042d 0x1c44881a50146 0x17fc04e836b011a 0x174c2ec815d0002)))) (q (q (q (w 0x18c28484dd024a 0x1c45db86d50752 0x2882031c5b7095a 0x20d4447400b8016) (w 0x13407a870f129a 0x2361448e750746 0x3404680770745 0x3ba4099800b073a)) (q (w 0x107c25187252052 0x1b5403189d906c6 0x12b40388bb701e2 0x18ec189808e8017) (w 0x1b541b1852f0e4a 0x1372006c00b095a 0x344ec8509087a 0x2e36a84ad0016))) (q (q (w 0x3a1c6c7400da032 0x14fc2b740638972 0x141c36a80731baa 0x872039c4b90cc6) (w 0x217203bc37b0c0a 0x1d9c39e88351c76 0x2472046c16b089a 0x22d406a82ef098e)) (q (w 0x143c0ae808d121a 0x330c70b85a30176 0x1dc45180731066 0x2c5db80f10daa) (w 0x8e400684b90a0e 0x25a003c0071122 0x114c6ea8cc3059a 0x33d474386ab00c6)))))) (q (q (q (q (q (w 0x141c25c8239000e 0x1b545db80f1001a 0x385c1898b2a800f 0x2e28386d50976) (w 0x250442c8c750369 0x2b0400088890322 0x1c36a84af2052 0x221c1928968801b)) (q (w 0x40a44e68ac1001a 0x220400084af1112 0x1b5417d887f1d62 0xa4c0058253000e) (w 0x18e36488f0801b 0x226c14880031122 0x263a039c00b000e 0x6441298bdf18ea))) (q (q (w 0x1104786846480ef 0x34641f584e91e5a 0x12bc29781571dd2 0x24403b408d818e) (w 0x644257902904a6 0x219471581b480ef 0x2244560819100ee 0x12bc4a082912052)) (q (w 0x3c400580070daa 0x22d2039c073001a 0xa44448808d010a 0x1cc7a1890311ee) (w 0x3400580070daa 0x21404688b680e7 0x243c47c82911122 0x3400386d50002)))) (q (q (q (w 0x2c03981030006 0x1de148889080e7 0x8ec03b40859786 0x1cc44b80850206) (w 0x2e006800b000e 0x193434587d501bd 0x17346d68f150c96 0x226c7ed898d0246)) (q (w 0x36148800b000e 0x15ba039c00b075d 0x1cc28485d3087a 0x342578a451e9a) (w 0x3e4c440400d8daa 0x12ec64540739cea 0x21636a850717de 0xc4c25d8d8f035d))) (q (q (w 0x3400580070daa 0x225a006c0850756 0x252c06c408585ba 0xc741ff808510fe) (w 0x6c2b7850f1122 0x7405d82910626 0x1a2c35a8d6f0976 0x1b5444d800d075e)) (q (w 0x198c283800b000e 0x31f46c789f6801b 0x1c36a800d094e 0x19bc33d40078016) (w 0x2e25786d50cb2 0x1c005811d0eee 0xb1a005c2390526 0x12f2006c50706f6))))) (q (q (q (q (w 0x3480c401b82a2 0x179c24183e8801b 0x25fc7e08ade803b 0x1a7a042c2ed129a) (w 0x64c1ab408d932e 0x95412b816902b2 0x23e135826f0c6a 0x1aca048cad71149)) (q (w 0x173436585910c96 0x28e0598928813b 0x224203ec07d1345 0x339c61740a98152) (w 0x3c1451d8f508167 0x28ac17140b58bce 0x297474d87f10192 0x234c44b40b79d76))) (q (q (w 0x25640468d10818b 0x30445ed408d9426 0x140c6e0802081a3 0x35e40288c6e8043) (w 0x1d42028c36b089e 0xc0c18482db0446 0x21d2069ce1d1d6e 0x30a444e40d5a02e)) (q (w 0x1a6368806881af 0x12a03fc4b500fd 0x256c093404b895e 0x37e00a897481b3) (w 0x2aa074c5f317a9 0xb840db40ab815a 0x3b65888126815b 0x34202cc1f900b1)))) (q (q (q (w 0xaec27140d186a6 0x184c34a826481eb 0x22447e485731342 0x1f2c4018ba31b86) (w 0x1f1c49e8f71166e 0xc9409384431c86 0x47611f889081ff 0x2242091c2371121)) (q (w 0x69c05841259f92 0x4a60d3824c8163 0x2c2057c1a7015d 0x196c5b3859503da) (w 0x238a095ca5113de 0x11647488e1008a 0x9b2096cc5f048d 0x4e06180f90026))) (q (q (w 0x30e79d8eaf0dd5 0x23bc4728fcf11c1 0x23aa0a7c8a3043a 0x54e00088890526) (w 0x47608e812303a5 0x3b1a091c2bb1a21 0xfc099856d1a12 0x279c2878d5b0c76)) (q (w 0x35843208b551672 0x12bc36b866f0002 0x20e257808282b3 0x170412984d11055) (w 0x16842cf81fb07be 0x28ac2f38e93142e 0x57634b82b712fe 0x58602f822d0835)))))))) (q (q (q (q (w 0x33720b3ccad19b9 0x2d201ec36b007a 0x39c28784a1069a 0x2d6227866f1aba) (w 0xe2073c3450a79 0x1cbc0974039869a 0x2cc747412f893a 0x5a61dc80b08167)) (q (w 0xb620b6c337204d 0x113c0b34171845a 0x32406080ca82cf 0x58c04e40c19a6a) (w 0x9ac136891b0562 0x27632d82530246 0x9fa064c2b719d5 0x32e1118c7f1e26))) (q (q (w 0x5ce17285f313c5 0x2e6209dc1910275 0x4742c78af91322 0x27fc64882a50c96) (w 0x189a08ec6610b9a 0x4a6301840d0252 0x2232018c0310161 0x189a058c90916f6)) (q (w 0x3e420bac42f0bae 0x3adc1d341779c32 0x1a0c12c82a082f3 0x1d5c38d87490222) (w 0xcac72241118466 0xc74329806682f7 0x19e05285930b22 0x6a2052c2b718b1)))) (q (q (q (w 0x199c073417d8576 0x34e0698cd281cf 0x5fe2f7821f0e45 0x6061358ebf04d9) (w 0x60e1708b750605 0x26aa079c32d01e5 0x61e28e84010be2 0x201c42b8ca11825)) (q (w 0x2e7443a41898fce 0x63e4f788990317 0x2ae1d785790155 0x59c69e8d7919e2) (w 0x113c07180fb012e 0x30d468e89ef032b 0x19640c7844f0956 0x63e27480010cde))) (w 0x143c4f2808d109d 0x113c80184ab0cba 0x13a4048867f0576 0x63e0c788a5031e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,231),(1,16979255381),(2,37782141979270442767425561),(3,9335065928324133093429),(5,16980385985),(6,1139536065151549513),(8,463926290983329833),(9,11364455386441161318405),(10,132506520821961),(11,102),(12,109958679560256),(13,9335137992516583022745),(14,508963388580765761),(15,30528070408622418444886021),(16,5132046385739734322360229523792007),(19,9076798002144061153427),(20,14564384864),(22,8449577176790337634356),(23,327704),(24,887303695665373225),(25,4058747622507420229670),(26,42540407629094048736778520604417032393),(27,563003284097769497),(28,118211794952263),(29,563012082740928543),(30,74356907868130568133746823),(31,68723839246368),(32,69218973125758446107918388),(33,479164097896686301396210441315409404829714),(34,7084238830028674629696),(35,139104731537624),(36,123709756727496),(37,123709756727494),(39,563000535318700064),(40,76472749417889753648931015),(41,34156250018198482768502816),(42,114859316620756203868667949),(43,34155954870281758744944665),(44,1720571877149515823),(45,69219305198682468769243342),(48,14610384289870383587374),(49,7822320263809011974185),(50,118211795820640),(51,841870561786871402707760619572),(52,1139543211977056444),(53,1072093856089241525922761539609),(54,18858360897),(56,123709488275657),(57,116558433525781),(58,37783101291041914310328400),(59,1581096),(60,60479649521695),(61,348491185633614272746731769634189888553161),(62,33249039131141550169653268),(63,968387732828315801),(64,56494725369673081465992047972579450886),(65,1085491220020125903),(66,227057338851375),(67,1139543211641413805),(68,15938549880221713530900),(69,117108257234996),(70,8458368984751771350350179674325045),(71,59489200073338491438781840408640299028),(72,138552692973661),(75,684629066775560245),(77,1724185573087507589020513147699204),(78,762643910430043675602062843924),(79,12684795956),(80,117107988668468),(81,76473450452709699627556916),(82,1711436584052023349),(83,68726859243573),(84,125905154768936),(85,40878710347850788912330297575289823379),(86,436896996973314073),(87,105563317248041),(88,623990696393653794982947364905),(89,3800470670434718097449),(90,4381532852986820092239932847611945),(91,3800484189480675614761),(92,117107988676660),(95,8052369182946240596443565949919236),(96,170158299157394482922691229975581710024725),(97,122416283436329223074136068),(98,900782054794076247),(100,1387177408666705940),(101,14906365363179219132454),(102,105565801275445),(103,8264825944947502260245),(104,3800484190580187119647),(105,6490611261646817503285618397224992),(106,86871619674145),(107,123155503390753),(108,1878068120661958733),(109,34088887427092),(110,436899747228819481),(111,9298271528166757146825),(113,684630166488514613),(115,8449581681490282053765),(116,67077122334767),(117,1842040971433844782),(118,391859902127611969),(119,549499634591449126),(121,3726625137998069661701),(122,4612194960923569856532),(125,83572884037685),(127,463926292795531337),(129,14227914836),(130,34156250045217882449068076),(132,945823972488073720587438506014),(133,1589832797781737513),(134,886467830881747137868582928404),(135,34155954874767764374192136),(136,38091780371973020922820856912378559513319172096016),(137,225200873767337992),(138,563003284097769503),(139,1108011417515663553),(140,11363433067675876794373),(141,20737073190),(142,5192923329040936284947638702899240),(143,77380587534779240031101128),(144,132506252402740),(145,1387177409069359124),(146,426024),(147,8322211925),(148,2854839791215024343043939154267191047443578921),(149,1031448572636373124),(150,945823066383860684443074494480),(151,4665503919507254166315983365726358),(152,508963389520224297),(154,554003234218844198),(155,495452588020768809),(157,508963387104206889),(158,549499634591473705),(159,500955129575731389638615141310786748121161),(163,4611978786491584528416),(164,277332119812184743360990658604),(167,558507932217049152),(169,6845628440),(172,1720507563907932225),(173,869283245211238424),(174,1022576255551042173877554225205),(175,13577312601638340780073),(176,279805581411868421653436563481),(179,609136020532996767301737037958),(180,596756619734251518143509209129),(182,8892362086603686486152),(184,4169428067158266814496),(185,1720443784045010991),(186,77380144857960215316136109),(187,633893310419688775145080750239),(188,27203708975713965023076398),(189,13134590742771008184397),(190,15975443353524182097961),(191,13577312598339336134697),(192,762608543261669300194037317652),(193,35738154868768),(194,436896996973215769),(195,3800466171783631323168),(196,1945611670383091744),(197,684600475379048501),(199,7932536851990615334952),(201,31131979875570177766735876),(202,2821379146009293401259997542753166716442804277),(204,3800358069446904061959),(251,15681344921750932439087),(254,68725785403423),(259,3800484189479333339167),(270,12952928328),(277,292768063391211537),(284,1581108),(286,132503634845841),(332,4169401061502011777041),(342,391859901523542054),(357,139101174472756),(377,115154243088435036375621705),(463,77380144799410672321093833),(467,224306412503116),(475,8486457093106046279701),(483,1661854653530554376),(488,972894631594852500),(530,1085491219549905049),(560,3023159),(575,77380587570808037050065044),(578,4501501001627026997318),(596,76473007681313984837451977),(600,4612194980716792684617),(606,9335137992516583030937),(637,486445391383273513),(638,119302783664152),(650,3800322039550977507336),(702,562997787881906229),(713,129757741613220),(718,56631359103041),(722,2292184663154700393794776561139737),(736,37783101318059662709833774),(740,108202661339683947062591529),(762,15052980062794308763721),(777,13134568225872584286281),(826,40878142403238240929875604352962658329),(861,1387155418501259289),(866,29058670645),(868,56630687899689),(885,222652312633348),(888,15385147558008749203476),(892,4612100396326712680473),(895,419244493120719170118102331269154959671302),(897,463918595274326057),(905,1261048030589878297),(907,3514649),(908,3547417),(913,13577312605487772540976),(918,3318049),(919,126457260597391),(920,3252517),(927,4612100396326377136148),(928,4612077867333123825689),(929,217709812637772),(930,3547433),(935,222105241501740),(937,222657145061452),(954,29319919527918515348176916),(961,3547457),(976,14228095063),(982,140753998880969),(989,3481969),(992,1139534415213011077),(998,1612350795918647366),(1009,3514721),(1012,138542827675701),(1019,3481957),(1022,4058747622506614882345),(1024,1139534415213011092),(1025,3481959),(1031,37783433282871452972195881),(1032,3800466176181677858857),(1034,29319919527915765965029384),(1041,34156213124709237045723168),(1042,170428664815647),(1045,1860053722890649650),(1050,20804182047),(1052,1481734860644581396),(1056,11363577191111498047513),(1125,126449676263465),(1172,9335137994715539505340),(1173,3547447),(1175,210015110283326),(1178,114860497212371975625351241),(1180,210013029818430),(1182,3416421),(1184,132506520920279),(1190,3383607),(1192,18858098738),(1193,279252316102795284),(1195,210015110307871),(1196,3416445),(1201,1720442135448969278),(1209,1253440),(1215,3383679),(1217,5839167519),(1221,4612194984565821636688),(1225,141304223498304),(1226,1153060609405583580),(1228,977386677893398592),(1229,119302649348120),(1236,3137889),(1238,139104395919575),(1239,140753998979285),(1240,4501428928088258117663),(1242,1085491220154228896),(1244,2548021),(1246,3416405),(1247,77380144799408472895103136),(1252,15827743316089871400992),(1258,9076811512392851906713),(1261,563000535318757408),(1262,3800308524903200661512),(1263,29319845709414273399390228),(1264,9003024534998502449353),(1265,210015110414398),(1267,210015110283329),(1270,2629943),(1271,1253416),(1272,9445872502354264948909),(1273,175926222913568),(1278,34156213174254881468891184),(1281,3320765255823988736044),(1282,9445872513900344090685),(1284,4612190477665108926505),(1285,1391679912071176228),(1289,3416373),(1292,170427859460137),(1298,3514709),(1301,3383655),(1302,4612194981816908029993),(1311,77380550699847784177729733),(1312,73752518749803148616515732),(1314,139103322202327),(1316,1860047126156558406),(1317,9445872512251077558460),(1318,1720563080452825150),(1320,1253428),(1322,1535771458297954312),(1324,1391681012522254396),(1325,37783433282875301464145940),(1333,7933005262641651941521),(1335,208915598639164),(1340,4612100385331260833830),(1344,116553870114840),(1347,292768063861080096),(1349,170428664791078),(1351,169878908977190),(1357,972891882211819653),(1363,999917329071644804),(1368,1724930340168572998),(1372,2892105),(1375,549490835746865190),(1379,13208332683068834390057),(1382,609131789255712101701691908149),(1388,1139536614974398665),(1390,9445818456958974992544),(1392,13134545706772720951337),(1396,1711498158918287452),(1399,3514711),(1401,7969930299079092478085),(1404,1139543212245663908),(1405,3449113),(1407,170428664815654),(1410,563003283091013663),(1412,8412616123095850721344),(1413,140753999012056),(1414,309521886043794948979329105940),(1420,77380550699847784177729740),(1421,12987016787981905764384),(1423,17181630677),(1425,139103053717710),(1429,139103322153148),(1436,2007164),(1440,9445746396616224137249),(1443,77380144799411771631329440),(1445,77379554463065167451390111),(1448,12101424440460393521157),(1450,2007092),(1451,37783433323421443952320585),(1454,210013231210558),(1462,20804280358),(1464,2693517391279912386585),(1468,3481897),(1475,99136086609449551411879961),(1476,3547445),(1479,40878142403238241520247975905333608473),(1485,382841706011426841),(1486,436895897461628953),(1488,105559626096665),(1489,3481929),(1496,1400681613432176678),(1497,29319845686869884097691656),(1504,1035945576267300947),(1505,3726625148993387438105),(1509,1585320401323024457),(1511,20804182054),(1518,9445872510601272983675),(1519,8855391997672062066729),(1522,106390084249001693230407705),(1523,1080969473349263401),(1528,3136320334185749331972),(1532,126457259679785),(1533,1720437186572705854),(1536,1612349146651205673),(1538,13134644785966536564809),(1543,8412152194057900466201),(1546,4612122919274463871008),(1547,436899197338763296),(1549,1585320401255964704),(1550,20804255763),(1552,29319919527918514005606420),(1554,968361341193601156),(1556,83569393803297),(1560,767553956336838364962102591492),(1562,120960709206164),(1565,9335025395928628043977),(1567,122609976574111),(1581,1711436585461653596),(1586,210027525054511),(1588,33852284393686771224117264),(1591,981902929958609095),(1599,1819489987478298665),(1602,76473782561672966145056988),(1607,14094897806459651350560),(1608,9445872513900143747292),(1610,1914091971422060592),(1611,1607818055877165076),(1618,25636487227),(1619,8412670170693921841193),(1620,33853944789827131770781740),(1623,13208377720165357969481),(1624,250093207781356229803358027796),(1627,10920936402532599889945),(1640,604183655912936430039030988932),(1643,762659319474357767117593583620),(1645,14363033724),(1646,9076770979996407218326),(1651,2941239),(1652,222657614962764),(1656,1031445275377049801),(1660,67400824447229518799904788),(1661,9445818463006959935664),(1662,4501501006575768682537),(1663,1261048029516038151),(1665,12544240884268099248148),(1667,139103322218580),(1672,169328817643540),(1673,20804280373),(1674,1825632291588037695523162335420437),(1678,990910679573217413),(1689,3726683693039764185108),(1691,9335065929974743187604),(1694,9076770979996205965462),(1695,122060220833942),(1696,27716493365),(1700,1139534415078768788),(1702,237502900961340),(1703,292768064666484768),(1706,1878068121400131637),(1710,122060220833927),(1712,134156593668311),(1719,139103322153108),(1727,77380587521264590978752660),(1728,1441187618913247257),(1729,53332152950837),(1743,972891882211803271),(1747,131407076245681),(1756,40878142403238244434833543401881018393),(1757,508963389251969065),(1758,4612149942519683522601),(1764,120960709206212),(1770,123709689569481),(1771,9445872508951536083157),(1778,1720563080654151745),(1790,67077121941551),(1792,1108018014853988545),(1797,1387164214594281513),(1798,76171329727819428086292676),(1801,1139531116745236676),(1802,2941237),(1804,77379554476576516424859807),(1805,77380144799410671918325920),(1809,712735),(1810,77380144799411771630887057),(1811,981899631423725713),(1812,238051180060713),(1819,30528992813381748808515604),(1823,77380144799411771899814089),(1828,1139545961829933257),(1829,1157563653303771201),(1830,7464233777429770628539699872514124),(1831,35738154868784),(1834,4990042280206309504225031536951430),(1840,123709689569425),(1842,119311306506264),(1844,1157541660789178452),(1847,11363649242107862130708),(1848,1387164214124421140),(1850,116551789518869),(1856,13503521126143398363185),(1857,102762089251001896586608646),(1859,1031448024424554697),(1864,170431215026217),(1866,10330559527381406916633),(1868,24092983361),(1869,1337625720956297257),(1870,463926290513526825),(1877,693273625967052098187840192537),(1880,1139528367697231896),(1884,4612122914324849532953),(1891,1035942826683719814),(1892,60479649800257),(1895,563012082741026869),(1901,68725785681985),(1909,1720442134777831503),(1912,4169428083100581437471),(1915,12101424440460393652249),(1919,68725987008577),(1924,1657386792661942317),(1927,12986944723789791436832),(1932,63169768658624990138630152),(1937,1261030437329993735),(1948,210014909087809),(1951,88520954478622),(1964,114859759342613973703311405),(1969,30528587061584315375886356),(1972,1819489987679658030),(1980,255045874448395006292185522196),(1989,170431214952489),(1990,1720442135448633391),(1993,83568588398613),(1997,279807697917532493240246542368),(1999,120410952949913),(2003,3505273228957260824620),(2006,53332153114689),(2007,11474325221644538421268),(2011,27917795378),(2013,139103322169557),(2018,69219231389185426411004063),(2023,139104395911369),(2024,1085493418036633764),(2041,122060220833990),(2047,15090697706924220350489),(2048,1013431426824708302),(2049,122060556394709),(2060,16980295892)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2687362 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x66e0b58c9715c1 0x223c0cec5371f89 0x22840cd889f022a 0x372461a831d0176) (w 0x226400082bb2006 0x4560c784e909e6 0x63c0cdc13b1145 0x624069419f802e)) (q (w 0x51438b87190f02 0x2be4018858e81a7 0x652018cc910c96 0x113c2558c351a3a) (w 0x62632c866f0002 0x192c34689f103a5 0x240c4948c91019a 0x6563658fcf0312))) (q (q (w 0x5407d80e302cd 0x113c2558c351a3a 0x40ca89091242 0x12dc4d641958cde) (w 0x6747258b1e8343 0x242449090031b92 0x65617d81950342 0x30d418e80bb1a65)) (q (w 0x65444c85731b92 0x5c08a818f09d2 0x17340184115833e 0x3f2018c6cb0cb2) (w 0x21d402f814501a6 0x3f3c44b81a11f26 0x67c08a845d0122 0x122069c18f002e)))) (q (q (q (w 0x245207ec6d7073e 0x12cc58541159786 0x245c76788a4831f 0x117c09141958002) (w 0x215c4278b891aaa 0x33c419a80aa833b 0x38c04b81671a7a 0x30d468e865d01f6)) (q (w 0x42278dc90956 0x2ae44c80978cde 0x74c301823d02e9 0x321406681290d1a) (w 0xebc2e9842f00d2 0x1b3432c80010106 0xbec0574069948a 0x19bc02388a4819b))) (q (q (w 0x562071c89d095e 0x250444f8573033a 0x3ee33f80011142 0x3ec094cecf1145) (w 0x2ac44e80e31142 0x38e00080d309d2 0x143c09989b11e7d 0x10bc33f85650ade)) (q (w 0x1a41d788a50fd2 0x13a404186d701fa 0x66c44e84b705f6 0x38c4f780011142) (w 0x18bc4b1406981a6 0x2ae27480aa8107 0x45e180b71111 0x25a069c0ab113e))))) (q (q (q (q (w 0x13cc47740e389d2 0x45444240fb91ce 0x87403b80b109e6 0x2ac22e80fb1c02) (w 0x18143378069135a 0x12ac0188ca68157 0x1dc27480870966 0xc60558069112a)) (q (w 0xc4043c0911139 0x46a018c0ab0956 0x13a40c440918322 0x4dc17681808157) (w 0x262058c2530122 0x2c204cc72f1d8e 0x445188a10bce 0x2ac44c80c70d26))) (q (q (w 0x225403b80690062 0x63a018c87500d2 0xafc50140ab8cde 0x21a058cd110192) (w 0x240a018c03101c6 0x16a043c909145a 0x2c202dc52b0a5e 0x24ac50988571f1a)) (q (w 0x20d417785270ece 0x2d42058c67f03fa 0x1dc44a40e3864e 0x40c01d890681f7) (w 0x13dc05888a281fb 0x223c73a80fd09de 0x12bc2b481570163 0x229404b88750db6)))) (q (q (q (w 0x3f601884e90016 0x21d407e85310161 0x13a400588a5012e 0x15c44fe400b8062) (w 0x8c2c985950b6e 0xcf454d83a5069a 0x20741a68a488047 0x383430a804b0ae2)) (q (w 0xcf401183ff1baa 0x2252011c4af0cb6 0x872005c0690016 0x2504302807701a6) (w 0x1a444a80310016 0xc628f8ef08017 0x2c14980691129 0x25fc0c089388017))) (q (q (w 0x1f9c3ed80851712 0x94c3ba85470c5e 0x1a652c8d108097 0x1d0a030c2b700c1) (w 0x10240bc40978812 0x27cc2a78bcb03ea 0x1f9c57f8b5d0606 0x1c644a6897f0f02)) (q (w 0xb840a2870f0e2e 0xb840a28d4e8163 0x3f63888e9481a7 0x38e193883901c5) (w 0x1d3c23483270185 0x1d643b08085144a 0x1cb43994085818e 0x4c07b8cd70296)))))) (q (q (q (q (q (w 0x33fc0428253018e 0x18cc0ae4013818e 0x26f44ac84650d36 0x22433f87110e1e) (w 0x111c04d40898e32 0x284c4de811908ca 0x3a5412980c70e22 0x31c39f82bf056e)) (q (w 0x25fc04184648137 0x20e388870f137a 0x179c0c883c70e45 0x42e08585468187) (w 0x45650c846102fd 0x5a208cce151cdd 0x1be0b68fd100de 0x30e02e822f0185))) (q (q (w 0x46e77589a91795 0x256405289351405 0xadc2e040a5937a 0x2c345058e708297) (w 0x4fc444415d82d6 0x1194319844501ee 0x1c644de8a2b0f76 0x1f9c3ee87db0fc2)) (q (w 0x104c4ef854f063e 0x104c06381451962 0x153c36287e681ef 0x305c1d3413f828a) (w 0x51417080b11ffe 0x30744208c3082cf 0x5a6129892b1712 0x16478480a51c99)))) (q (q (q (w 0xc7c515897f0f76 0x1f8428e8513064a 0x277c41187dd0fb6 0x179c2098b1b00fa) (w 0x16403b8ba080b3 0x2c43a80011142 0x226403988a3112e 0x33fc04240598956)) (q (w 0x3da03ec0c719ae 0x1cc403040858df2 0xadc33f807d1bfa 0x12bc02c889c80c3) (w 0x87c0c683c680b3 0x60409b407d82be 0x179c03e82530122 0x104c00088a10123))) (q (q (w 0x4042869300be 0x3de2558899018e 0x57e000809b1249 0x17c20980c70122) (w 0x46c289814a8123 0x19fc03a898b0e7e 0x3dc0af807d0122 0x2264063805f010a)) (q (w 0x21d400084130956 0x11a203ac8a3112e 0x1d4014408594aa 0x2252014c00b00b2) (w 0x228c03b801700ae 0xe42a3405790ea 0x1c645d187e7170e 0x3c8a01cc4130e2a))))) (q (q (q (q (w 0x26f40c08e8312a2 0x12c07e851d1426 0x514482811504a6 0x12e209805f1766) (w 0x17c12981910225 0x1d6287810a80b3 0x1a4c00080590095 0x36e2025c899018e)) (q (w 0x12c209866f089e 0x1964337867b0d9e 0x2ae42a3404b9146 0x34fc1a6850f170e) (w 0x3de209866f19ba 0x3c0728f8b116d 0x1e8c287892b1aba 0xf4418e8ef7102a))) (q (q (w 0x3dc07c80bb01ce 0x401c86750272 0x113c209805f0cde 0x17c01c80f881cb) (w 0x4141a885a48073 0x111406480a50326 0x18dc1368165088e 0x31c50989bd08ca)) (q (w 0x5140af807d0122 0x38c0428bb3063e 0x17c44c80fd018e 0x216a025c4130096) (w 0x20542878ff30132 0xc74012802b0012 0x4cc0a183d119a2 0x39401c86750176)))) (q (q (q (w 0x104c025844f0cba 0x228c02f80010cde 0xa4005805710ea 0x3a643e64009912e) (w 0x113c3378acd069a 0x3eec44e40258bce 0xe633780468057 0x11a423284470dfd)) (q (w 0x350467f87590f72 0x94c17080cf0106 0x11c4c989171202 0x19bc000857b1616) (w 0x16dc5ee882a8097 0x5ec3098bf10562 0x1fdc67f86bb195e 0x1efc38c8b891456))) (q (q (w 0x11a407987c30f72 0x23a458480c70ae6 0x94c32c899311c6 0x24040678d0280af) (w 0x39d4681889880fb 0x15c6a087b9113e 0xac025801700ee 0xa4004800b10ea)) (q (w 0x2347db402b9146 0xaec129867f05c2 0x197422788950097 0xbcc4c5405780ee) (w 0x23ac2f385b918b6 0x15c452408391d2 0x1dc767887c80af 0xa402b40859112))))))) (q (q (q (q (q (q (w 0x12c448240578056 0x1be44824091923a 0x105c071409991d6 0xadc15f80610026) (w 0x238c063808900d2 0x26433f803b1d9e 0x242009c0010af6 0x1dc00980831d9e)) (q (w 0x2c04288a50002 0x2401588a50002 0x4e44b88a300ae 0x1f04283805b154d) (w 0x14bc800805a8057 0x5945c4808e80af 0x1a7c52d87ff1092 0x2ba02dc67f0de2))) (q (q (w 0x19ec44e80618db6 0x4c00480290cde 0x201c08640698cba 0x20e71481910f86) (w 0x246448085e7019e 0xe4042c001122e 0xa4004801300d2 0x26c48240398016)) (q (w 0x2f7c64a876a8113 0x2d2c1ff8e611f16 0x23e2f388af02ae 0x23c041c0c70105) (w 0x1b6c04485e70076 0x16a01dc0490002 0x26447182bb1cea 0x16c37c889480b7)))) (q (q (q (w 0x16201dc03b0002 0xec4918907018e 0x2c0428039114a 0x400980090052) (w 0x2644b887500d2 0x1d4097401393de 0xb5443180e1029a 0xc409b80c31156)) (q (w 0x23ac2f38413096e 0x5a014c2930002 0x227401480318276 0x14c40a8812e8053) (w 0xb5417788ab01c2 0x179c25b88eb026e 0xe6149800111d6 0xb8415d817d1a99))) (q (q (w 0x4c01880388077 0x2400980290012 0xec45240298016 0xa601488a28063) (w 0x2384000813b11f1 0x4c01488fb0526 0x1dc36e40098012 0xfb47f94013963e)) (q (w 0x384c59184a918de 0x113c61d833919e2 0x30fc45a40298966 0xa4566805100f2) (w 0x19bc22780251876 0x2444c85e70966 0x227407d80170316 0x222401b8924804b))))) (q (q (q (q (w 0x22345ce89088053 0x65400080291d9e 0x4e07d80250026 0x3b3c07a83b71111) (w 0x1c402388a505c2 0x19bc00080fb0026 0x4e45180090966 0x3002012c027001d)) (q (w 0x1b3c05740298232 0x12cc33786590cf6 0xa61298028806f 0x229201cc94d1f15) (w 0xde0098009006e 0x16fc5e78ce91761 0x20f4174869b0e9e 0xe409b880f1bfa))) (q (q (w 0x64412985e70cfe 0x2c45180011142 0x57201cc0370026 0x31c585891d0b72) (w 0x245c47589050db6 0x45c04340478002 0x2c2a028c90111c6 0x166259866f00c2)) (q (w 0x11c02885e70105 0x228c259866f00ca 0x16444340478d26 0x11c4448885145a) (w 0x400580370072 0xde00488a30026 0x8c5f3843515e5 0x4a011c4b3067a)))) (q (q (q (w 0x2f9a009c037019a 0x1340d883a5085a 0x58c403810f0e8a 0x17642b885930b42) (w 0xde19b85e715b2 0x8c4ea86510255 0xebc19b80370dba 0xbbc455807f1f3e)) (q (w 0x19bc5858191026e 0x228c14985e70966 0x22aa011c0f102a6 0x2f9c17780bb14d6) (w 0x179c3fe81370052 0x54c01188e91146 0x8e14989ef01e2 0x8c4f7819b002d))) (q (q (w 0x44a004c0090026 0x94c302821d00be 0x2c7c73a80170322 0x2407d88750db2) (w 0x12c4924013912a 0x51417089528047 0xde02588fc8053 0xe64d6804b1149)) (q (w 0x11e32d844f0956 0x60c49282b11251 0x34a025c001009e 0x3ffc2fa404d84a6) (w 0x2c409f8c17030e 0xaec0a2890905c2 0x12c02682b11252 0x60a025c047028a)))))) (q (q (q (q (q (w 0x3ae447e89290562 0x11c0a2804b11e2 0x18bc2f88f388097 0x289467f84651d06) (w 0x1d643b0897f0e2e 0x44a08917013a 0x12c47a8901019e 0x11e43a8941008e)) (q (w 0x3da42f981970065 0x7c05e80d30dd6 0x248412981990052 0x113c2558023028a) (w 0x51402780010cba 0x12ac32e89ad006e 0x25c6104023889e 0x7c06389df017e))) (q (q (w 0x51448e8905064a 0x59a00fc2e104a6 0x61c44c813f0812 0x41708145003e) (w 0x7c5cd88f0803f 0x7e0238023028a 0x113c255865d0071 0x7dc0b781688047)) (q (w 0x3cc71b892b1456 0xb843e187b90f7e 0x15cc19280cf04a6 0x23d448b890100fa) (w 0x44d684af122a 0xa600f8023008e 0x25fc37c81591201 0xce15d8a6f107a)))) (q (q (q (w 0x7c0118029114a 0x4c005800910ea 0xa669e8a40803f 0xde1bd821d1129) (w 0x13c01ccfcf1149 0x8c0194047828a 0x8e7e78047114a 0x4a019c21d015d)) (q (w 0x2400f800b0046 0x26b4477401390ea 0x23ac1298191160a 0x18b455f401f8002) (w 0x282449240238166 0x11c6de88a4808f 0x12dc3028001135a 0xa2025c97313de))) (q (q (w 0x1b5c56e8101020e 0x113c25b866f0092 0x23a2014c89d0cba 0x239c4718941016e) (w 0xa4c00088e111d6 0x13e0d08030809b 0x27bc0258029009a 0x201467489c88053)) (q (w 0x17243a78093012a 0x3a6c15b8c690366 0x23a40b580111d3a 0x3e7c1d783b100de) (w 0x37f440788ab00fe 0x12dc129801f0322 0x19fc00088eb13de 0x1204302814f0526))))) (q (q (q (q (w 0xc200fc02906f6 0x13c00f40319f9e 0x81c455401f93de 0x238c32088e913aa) (w 0x1c46b0894113de 0x19bc00088eb11ce 0xa400f80310526 0x2c004801313de)) (q (w 0x2f402a81108013 0x36c0fc8a1312b2 0xb8472780a70ece 0x19fc15d82531a26) (w 0xd4c0c880228017 0x339c7c5401384a6 0x314450401f8b92 0x30ec03d40239146))) (q (q (w 0x19643d686430c8e 0x223414988ee8053 0x220414988e28063 0x46dd88a08097) (w 0x2282026c89500ee 0x228c02680010b3a 0x13644e80091136 0x13e47682931115)) (q (w 0x14626280df1615 0x227a003c0072031 0x1b24516889700a2 0x1b6c00088a100ee) (w 0x28b47bc4051914a 0x14444c807300ee 0xa4c43a8007114a 0x445080091136)))) (q (q (q (w 0x228400e889a800f 0xa444b401d8002 0x341c36688a3003a 0x406425d889b024e) (w 0x1c44a8009114a 0x228200ec04d1146 0x7444a80010252 0x1e451804d000e)) (q (w 0x1c0a00ec0091135 0xa4c43b402984a6 0x504005404d9156 0x1d0476d803f0a42) (w 0x2a3c091400b8576 0x23ba01fc2530322 0x2272028c6cb0db2 0x2bbc49588571bca))) (q (q (w 0x3ec00e8d130eda 0x16600588a480ab 0x16e648864b15f1 0x1864d785071329) (w 0x17340308d070239 0xdec0038009001a 0x196046876680c3 0x1c302806100b1)) (q (w 0x18600e805501f6 0x386c71f813319f1 0x352408f82b10176 0x190c3238c910d6a) (w 0x7425d89af0a0e 0x1a659c88a5000e 0x26d40998e7512a5 0x2bbc42b8a4d0a1e)))))))) (q (q (q (q (q (q (q (w 0x344c170876d1256 0x3ec003806911e2 0x2c030801d00aa 0x7407d80070c0a) (w 0x742be81268017 0x162005c00b01f6 0x2c36580fb0c0a 0x72005c01d000e)) (q (w 0x7600580011196 0x38640bb8b47075d 0xca02ac4bb137e 0x3c40038605003a) (w 0x55402a400b8016 0x23d436b89ae803b 0x1b5c3d64059802a 0x16602c88f7122a))) (q (q (w 0x148c2f883590909 0xbe005802e80c3 0x25cc034c00b10e9 0x24408889a80df) (w 0x1c6037802f002e 0xce00386050065 0x13ec3218a050021 0x14401880450cf6)) (q (w 0x1c302821d02a6 0x226a018c00b1336 0x197401880091b06 0x146038802f0066) (w 0x44448dbd10f9 0xadc00f40738016 0x3a7400884fb03b2 0x1cc0058153008a)))) (q (q (q (w 0x7e0038605043a 0x1163028001008d 0x7c6de8047800e 0xbc03880510d26) (w 0x1b5c6eb401f9132 0x2294038c00d00a3 0x1ce004889d000e 0x2c44d802902a5)) (q (w 0x2d040a340298012 0xb8453c801309d2 0x11c0c882bb04a6 0x1b5c004889b0052) (w 0x1cc34984bb000e 0x4e00f889d005e 0x22dc70589b91049 0x16427d8001123a))) (q (q (w 0x35fc32385b70562 0x12f40838d3708fe 0x141c028801b0062 0x1c36b88a50066) (w 0xbc44e84bb0cba 0x226c711804c8037 0x192014c0090016 0x16433f8a8b0c8e)) (q (w 0x94c25d865d000e 0x11c0c882bb113a 0xaec008802f0d26 0xcc2128029008e) (w 0x1c017801b0d26 0x2264009801f113a 0x4400180448023 0x1a44f780091136))))) (q (q (q (q (w 0xea001c06f000e 0x27bc129803f0182 0x1bc221806100d2 0x226c00881270cfe) (w 0xe00180090016 0x1b64026815b00a9 0xe6c6cf8378800f 0x2e2168e268013)) (q (w 0x46479812711e1 0x21d4009c00314a1 0x7e00181248037 0xb41b5803d0741) (w 0xc33784ab0672 0xb605080e68053 0x30a417085e71f35 0x2002017c0011112))) (q (q (w 0xbc442802b8056 0xa443f89ad1116 0x12040098e6510fa 0x5c2017c01f114a) (w 0x23ec47c803185c2 0x26b4014800111c2 0x2e3c45140338956 0x113c3378ba10066)) (q (w 0x1452019c4ab135a 0x245c48c805f045a 0xac47a88e701ae 0x12ac01489ad0066) (w 0x2294009802f0002 0xae0018239003e 0x2caa017c59d1249 0xce0018d6f013e)))) (q (q (q (w 0xee47c859d11e9 0x146401ec06d0e25 0x1163648916807f 0x225406b803b007e) (w 0xcc00080150472 0x36ec451403f8006 0x2c14c886e808f 0x12fc19c80411c26)) (q (w 0x146402388f91246 0xcc44e80030002 0x41bd80228017 0x7c01f800b008a) (w 0x226c00d80010026 0x2e45280330056 0xb2011c5e70279 0x17c4ee402b8006))) (q (q (w 0x92016c2e1028a 0x255c28788771aba 0xa12012c66f125e 0x64401288571256) (w 0x4528888905c2 0x294443e40258006 0xce001866f1c02 0x13405a8c251ca9)) (q (w 0x19fc2f380ef05de 0x644337844f0002 0x2c019804f02a6 0xce00f80290056) (w 0x250452880251109 0xc00f802b0016 0x2224011888a804b 0x2c33f802514a2)))))) (q (q (q (q (q (w 0xc019801f0002 0x9622e84fd1136 0x225c44e802d1141 0xb600f80290002) (w 0x225c45081611145 0x3c01380d505c2 0x250402480571aba 0x19bc0788001005a)) (q (w 0x12ac015801f0052 0x2252007c0251136 0x3c012c0030472 0x9e3648896801f) (w 0x7c0008bf9001d 0x3a1c6ea4015802a 0xa600183390082 0x19fc00f80231145))) (q (q (w 0x445080150016 0x54023800e8017 0x239a00ac017003e 0x117447089990052) (w 0x7c00786c90472 0x2284001800b002a 0x3e44c800b8002 0x179c01181910269)) (q (w 0x6446478e80802b 0x31fc065829f194a 0x51417089f30606 0x5144f9822d1032) (w 0x153c2898ca8802f 0x3aaa011cc8f0a92 0x2ba403340299836 0xae00189bd12b2)))) (q (q (q (w 0x319409684110291 0x213c4f98be51e72 0xac3bd87670fba 0xaf460a8c170a3a) (w 0x276c17082b1056a 0xc33f80a9028a 0x215c011869a805b 0xaf403587e71092)) (q (w 0x8e0a2867f13b6 0x25344bf8781002d 0xa4674870f0e2e 0x5142a48bcb1e1e) (w 0xa60018a80802f 0x39a4055859d1135 0x874005810311c6 0xe444d403386f6))) (q (q (w 0x2dc2019c033024e 0x4944718ba10322 0x23c448489290596 0xe6001800b0206) (w 0x51402f89dd1249 0x1f8c00b403f85c2 0xac427483030f02 0x24a436580a300b6)) (q (w 0x2c00082e1007e 0xe40018897028a 0xc11c8895003e 0xb200bc01b0066) (w 0x8a016c00f09e6 0x15ec007802d09e6 0xc11c400f912a 0x8c00780168047))))) (q (q (q (q (w 0x40a007c8a30036 0x4940a2800b0062 0x2fec02140178006 0x25fc57d87e3183a) (w 0x1de43be8781129a 0x51417089f3182e 0xc0928017045a 0x3e012800f0036)) (q (w 0x2d5200bc003013d 0xc607402d8006 0xce00180b88063 0x48201cc0030115) (w 0x3c44e40038006 0x36044f68e90807f 0x32c180404185c2 0x42442b87831256))) (q (q (w 0x1d4c1d380eb0082 0xb840c885f30be2 0xaa020c4f709de 0x1a7c65b82b102c6) (w 0x1d9c3b5895916f2 0x10e4a0803e8057 0x202022c00b19b5 0x1d9c7d789bd01b2)) (q (w 0x11e156828506b6 0x18a40998219150d 0x278c28785e5136a 0xa14495885713ce) (w 0xb8408186d70322 0x64402340498866 0x226c221804780c2 0x22841bd867f05c2)))) (q (q (q (w 0x2c2bd80490002 0x6c01f8043008a 0x18c47f403f803e 0x1040158b6c8093) (w 0x19fc00788f3027a 0x2c00d80490322 0x110c3648046801f 0x2c2bd8049001e)) (q (w 0x228433f82e10036 0x11400f803f0002 0x2e45180250086 0x7c00580151141) (w 0x227c005c0250002 0x4c0188874801f 0xae44e801f0016 0x21f444381311111))) (q (q (w 0x23ba018c0130016 0x3eb444c402f805e 0x5c01086b4807f 0x222c3658e490c86) (w 0x2c01680390066 0x39241588a4a8043 0xbc05684e90d96 0x228c016800101ba)) (q (w 0x146401e803a805f 0x6c01781450056 0x2254000801f0056 0x6c77f802a8037) (w 0x2254015803f112a 0x14c764401b8046 0xac28c8145030a 0x6a017c2e10036))))))) (q (q (q (q (q (w 0xc600f80010062 0xc40178dbb11d5 0x400d802b003e 0xc00dc89d0046) (w 0x24ba001c8a31136 0x3522011c1271562 0x4f2010c4bb0042 0x229458c867f0bca)) (q (w 0x222432389e10042 0x421980130f5a 0x7c00d86d7005a 0x5cc7d340218016) (w 0x30147ac8a8b13ce 0x24f44ac88530cfe 0x200c45287831256 0xb8403888070ffe))) (q (q (w 0x22242b98ac70322 0x3c01088970026 0x6c00080030902 0x179451f4021803e) (w 0x19fc1d4813d0012 0x22247588127006a 0x131421980130052 0x1b5c00080030902)) (q (w 0xa6005801f0036 0x279a006c00b0019 0x3d645458c051f4e 0x24ac49e895910a6) (w 0x201c3ff88030f06 0x15cc563819101d2 0x3c33f80030206 0xd4c450402b85c2)))) (q (q (q (w 0x3c62011c0010046 0x15a42b6805d09d2 0x1324712815110de 0x143c3648889116e) (w 0x110c19289830046 0x400182e10056 0x6c01488970dae 0x34452800f003e)) (q (w 0x6c0108029112e 0x21f2010c0030902 0x8e1bd8013043a 0x4c068800710f9) (w 0x3c2a08023112e 0x54c0c8801b0006 0x3fc44b4007803e 0x54c003804b0046))) (q (q (w 0x1e001800f0042 0x352428380170d69 0x33f44504013805a 0x2c6433f85e505c2) (w 0x191c4f08013114a 0x3c21987ad0c86 0x7c36b802d0002 0x23e2009c00b0036)) (q (w 0x22da00bc001004e 0x8ac711886f003a 0x417080170d92 0xc009801b0dae) (w 0xa009c007003e 0x33ea00ec0130f42 0x241e58a3f1b4e 0x7434980350752))))) (q (q (w 0xc24084c50866 0x4c00d86d70002 0x3400840098016 0x5c00f400b914a) (w 0x2d5c68a400d8006 0x2f047b18521000a 0x1b2401580ed1db6 0x7c000800f001a)) (q (w 0x24005867f000e 0x6c00184810026 0x232a003c037000b 0xc00380190002) (w 0x544518005003e 0x94000801f1142 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h11 h14 h27 h28 h44 h52 h58 h59 h63 h64 h78 h92 h116 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u124 := (R (R (R Z3958 u14 14) u60 60) u78 78)
  have good : Claims4 f s2687362 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3787,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1143 21),Z2016,(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z333,Z3929,Z333,Z333⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2170,(R u57 Z3111 57)⟩,⟨⟨(R u92 Z597 92),Z4115,(R u92 Z597 92),(R u92 Z597 92)⟩,(R (R Z1628 u28 28) u64 64),Z2358,Z3357⟩,⟨Z929,Z1831,Z2560,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1191,Z2043,(R Z2906 u116 116)⟩,⟨⟨Z405,(R (R Z3954 u14 14) u78 78),Z405,Z405⟩,Z1470,Z2220,(R Z3183 u58 58)⟩,⟨⟨(R Z747 u11 11),Z4146,(R Z747 u11 11),(R Z747 u11 11)⟩,Z1724,(R u63 Z2394 63),Z3449⟩,⟨Z981,(R Z1868 u116 116),(R (R Z2616 u52 52) u59 59),Z3658⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1222,Z2064,(R u121 Z2933 121)⟩,⟨⟨Z469,Z4022,Z469,Z469⟩,(R Z1521 u14 14),Z2264,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z794,Z1756,Z2435,Z3512⟩,⟨(R u92 Z1029 92),(R u101 Z1932 101),Z2768,Z3713⟩⟩,⟨⟨⟨Z163,Z3901,Z163,Z163⟩,(R (R Z1282 u81 81) u91 91),Z2135,(R u121 Z2977 121)⟩,⟨⟨Z545,Z4067,Z545,Z545⟩,(R u63 (R u27 Z1560 27) 63),(R u101 Z2317 101),Z3318⟩,⟨(R Z829 u78 78),(R Z1791 u33 33),Z2479,Z3569⟩,⟨(R u85 Z1103 85),(R u37 Z1970 37),(R Z2803 u117 117),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1158 85),Z2022,Z2863⟩,⟨⟨Z344,Z3933,Z344,Z344⟩,(R u92 Z1431 92),(R (R (R Z2194 u11 11) u44 44) u59 59),(R u57 Z3124 57)⟩,⟨⟨(R u92 Z610 92),Z4122,(R u92 Z610 92),(R u92 Z610 92)⟩,(R (R Z1632 u28 28) u64 64),Z2369,Z3403⟩,⟨Z936,(R (R Z1843 u44 44) u52 52),(R Z2566 u58 58),Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3832,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1197,Z2048,(R Z2910 u116 116)⟩,⟨⟨(R u65 Z437 65),Z3964,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1487 85),Z2251,Z3192⟩,⟨Z771,Z1728,Z2404,Z3467⟩,⟨Z990,(R u101 Z1889 101),Z2639,Z3665⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1227,(R u57 Z2076 57),(R u121 Z2938 121)⟩,⟨⟨Z479,Z4026,Z479,Z479⟩,Z1533,(R u124 Z2268 124),(R u63 (R Z3237 u59 59) 63)⟩,⟨(R Z798 u14 14),(R Z1761 u97 97),(R (R Z2458 u44 44) u64 64),Z3519⟩,⟨(R u21 Z1050 21),(R u101 Z1936 101),(R Z2777 u53 53),Z3719⟩⟩,⟨⟨⟨Z177,Z3908,Z177,Z177⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2143 u44 44) u58 58),(R u121 Z2981 121)⟩,⟨⟨(R Z559 u91 91),Z4071,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u63 (R u27 Z1566 27) 63),Z2329,Z3323⟩,⟨Z897,Z1799,Z2484,Z3575⟩,⟨(R u85 Z1107 85),Z1983,Z2812,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3818,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1168 85),Z2026,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z353,(R (R Z3943 u14 14) u78 78),Z353,Z353⟩,(R u124 (R u92 Z1438 92) 124),Z2201,(R (R Z3155 u117 117) u127 127)⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z4129,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,(R u92 Z1643 92),Z2383,Z3433⟩,⟨(R u27 Z945 27),Z1848,(R Z2589 u116 116),Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3840,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1202,Z2052,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z446 65),Z3971,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1500,Z2256,Z3205⟩,⟨Z776,(R Z1735 u33 33),Z2415,Z3491⟩,⟨(R (R Z1011 u28 28) u52 52),Z1905,(R Z2644 u116 116),Z3680⟩⟩,⟨⟨⟨Z150,Z3883,Z150,Z150⟩,Z1235,(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨⟨Z495,Z4035,Z495,Z495⟩,(R Z1547 u78 78),(R u37 Z2287 37),Z3304⟩,⟨Z810,Z1771,Z2464,Z3525⟩,⟨(R u85 Z1066 85),(R u101 Z1940 101),Z2792,Z3742⟩⟩,⟨⟨⟨Z183,Z3914,Z183,Z183⟩,(R u92 Z1316 92),Z2154,(R u121 Z3039 121)⟩,⟨⟨Z565,Z4103,Z565,Z565⟩,Z1582,Z2340,Z3331⟩,⟨Z903,Z1810,Z2488,Z3589⟩,⟨(R u85 Z1112 85),(R u101 Z1995 101),(R u63 Z2823 63),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,Z2031,Z2887⟩,⟨⟨Z401,(R (R Z3950 u14 14) u78 78),Z401,Z401⟩,Z1447,Z2214,Z3178⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z4137,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,(R u92 Z1651 92),(R u63 Z2388 63),Z3439⟩,⟨(R u27 Z956 27),Z1855,(R Z2593 u116 116),Z3652⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1216,Z2057,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z455,Z3977,Z455,Z455⟩,Z1511,Z2260,Z3209⟩,⟨Z784,Z1752,(R Z2429 u127 127),Z3505⟩,⟨(R u92 Z1017 92),(R u37 Z1909 37),Z2764,Z3707⟩⟩,⟨⟨⟨Z158,Z3895,Z158,Z158⟩,(R u57 (R u27 Z1248 27) 57),(R u121 Z2109 121),(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R Z506 u78 78),Z4041,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1556,(R u101 Z2310 101),(R u124 Z3308 124)⟩,⟨Z821,Z1782,Z2472,Z3563⟩,⟨(R u21 Z1080 21),(R u37 Z1960 37),Z2796,Z3756⟩⟩,⟨⟨⟨Z191,Z3922,Z191,Z191⟩,(R u92 Z1328 92),Z2166,(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z4107,(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,(R (R Z1604 u91 91) u127 127),(R Z2351 u14 14),Z3337⟩,⟨Z922,(R Z1817 u97 97),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3614⟩,⟨(R u21 Z1133 21),(R u101 Z1999 101),Z2839,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1144 21),Z2017,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z335,Z3930,Z335,Z335⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2181,(R u57 Z3112 57)⟩,⟨⟨(R u92 Z599 92),Z4116,(R u92 Z599 92),(R u92 Z599 92)⟩,(R (R Z1629 u28 28) u64 64),Z2361,Z3384⟩,⟨(R Z930 u81 81),(R (R Z1839 u44 44) u52 52),(R (R Z2562 u52 52) u58 58),Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1193,Z2044,(R Z2907 u116 116)⟩,⟨⟨Z406,(R (R Z3957 u14 14) u78 78),Z406,Z406⟩,(R u85 Z1481 85),Z2221,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z749 u11 11),Z4150,(R Z749 u11 11),(R Z749 u11 11)⟩,Z1725,(R u63 Z2399 63),Z3460⟩,⟨(R (R Z983 u81 81) u91 91),(R Z1869 u116 116),(R (R Z2618 u52 52) u59 59),Z3660⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1223,(R u57 Z2067 57),(R u121 Z2935 121)⟩,⟨⟨Z473,Z4023,Z473,Z473⟩,(R Z1524 u14 14),(R u124 Z2265 124),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z795,Z1757,Z2437,Z3514⟩,⟨(R u92 Z1032 92),(R u101 Z1933 101),Z2770,Z3715⟩⟩,⟨⟨⟨Z172,Z3903,Z172,Z172⟩,Z1288,(R (R Z2138 u44 44) u58 58),(R u121 Z2978 121)⟩,⟨⟨Z547,Z4068,Z547,Z547⟩,Z1561,(R u101 Z2320 101),Z3319⟩,⟨Z883,Z1796,Z2481,Z3570⟩,⟨(R u85 Z1104 85),(R u37 Z1971 37),(R Z2804 u117 117),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1159 85),Z2023,Z2869⟩,⟨⟨Z346,Z3936,Z346,Z346⟩,(R u124 (R u92 Z1433 92) 124),(R (R (R Z2195 u11 11) u44 44) u59 59),(R u121 Z3137 121)⟩,⟨⟨(R u92 Z611 92),Z4124,(R u92 Z611 92),(R u92 Z611 92)⟩,(R u92 Z1637 92),Z2372,Z3412⟩,⟨(R u27 Z941 27),(R (R Z1844 u44 44) u52 52),(R (R Z2567 u52 52) u58 58),Z3637⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1199,Z2049,(R Z2911 u116 116)⟩,⟨⟨(R u65 Z440 65),Z3966,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1490 85),(R u124 Z2252 124),Z3193⟩,⟨Z772,Z1729,Z2409,Z3471⟩,⟨Z992,(R u101 Z1891 101),(R Z2641 u116 116),Z3666⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1228,(R u57 Z2080 57),(R u121 Z2939 121)⟩,⟨⟨(R Z481 u14 14),Z4027,(R Z481 u14 14),(R Z481 u14 14)⟩,Z1539,(R u124 Z2269 124),(R u124 Z3301 124)⟩,⟨(R Z801 u14 14),(R Z1763 u97 97),(R Z2459 u64 64),Z3521⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1937 101),(R Z2778 u53 53),Z3721⟩⟩,⟨⟨⟨Z178,Z3909,Z178,Z178⟩,(R (R Z1311 u28 28) u58 58),Z2148,(R u121 Z2982 121)⟩,⟨⟨(R Z561 u91 91),Z4072,(R Z561 u91 91),(R Z561 u91 91)⟩,(R u63 Z1569 63),Z2330,Z3325⟩,⟨Z898,Z1800,Z2485,Z3577⟩,⟨(R u85 Z1108 85),(R u101 Z1985 101),Z2813,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1170 85),Z2028,(R Z2883 u64 64)⟩,⟨⟨Z370,(R (R Z3944 u14 14) u78 78),Z370,Z370⟩,(R u124 (R u92 Z1439 92) 124),Z2205,Z3158⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z4131,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,(R u92 Z1644 92),(R u63 Z2385 63),Z3434⟩,⟨Z946,Z1849,(R Z2590 u116 116),Z3645⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,Z1205,Z2054,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z447 65),Z3972,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1501,(R u124 Z2257 124),Z3206⟩,⟨Z777,(R Z1737 u33 33),Z2417,Z3495⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1906 37),(R Z2645 u116 116),Z3690⟩⟩,⟨⟨⟨Z151,Z3884,Z151,Z151⟩,(R u57 (R u27 Z1239 27) 57),(R u121 Z2100 121),(R u121 Z2943 121)⟩,⟨⟨Z500,Z4038,Z500,Z500⟩,(R Z1550 u78 78),(R u37 Z2291 37),Z3305⟩,⟨Z811,Z1773,Z2465,Z3540⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1941 101),Z2793,Z3746⟩⟩,⟨⟨⟨Z185,Z3916,Z185,Z185⟩,(R u92 Z1317 92),Z2161,(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨Z576,Z4104,Z576,Z576⟩,Z1587,Z2341,Z3333⟩,⟨(R Z904 u17 17),Z1811,(R u57 Z2490 57),Z3591⟩,⟨Z1129,(R u101 Z1996 101),(R u63 Z2824 63),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1187,Z2034,Z2893⟩,⟨⟨Z402,(R (R Z3951 u14 14) u78 78),Z402,Z402⟩,(R u21 Z1449 21),Z2217,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4139,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,Z1656,Z2389,Z3443⟩,⟨(R Z959 u17 17),(R Z1865 u116 116),Z2594,Z3653⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1217,Z2058,(R u121 Z2930 121)⟩,⟨⟨Z459,Z3979,Z459,Z459⟩,Z1513,(R u124 Z2261 124),Z3210⟩,⟨Z785,Z1753,(R Z2432 u127 127),Z3508⟩,⟨(R u92 Z1020 92),(R u37 Z1910 37),Z2765,Z3708⟩⟩,⟨⟨⟨Z159,(R (R Z3896 u14 14) u78 78),Z159,Z159⟩,(R u57 (R u27 Z1251 27) 57),(R Z2112 u97 97),(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z539,Z4042,Z539,Z539⟩,(R u63 Z1557 63),(R u101 Z2311 101),(R u124 Z3309 124)⟩,⟨Z822,Z1785,Z2474,Z3564⟩,⟨(R u21 Z1081 21),(R u37 Z1961 37),Z2797,Z3758⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z3923,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1339,Z2167,(R u124 (R Z3099 u116 116) 124)⟩,⟨⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z4110,(R (R (R Z590 u11 11) u28 28) u44 44),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,Z1606,(R Z2353 u14 14),Z3339⟩,⟨Z924,Z1818,Z2541,Z3615⟩,⟨(R u21 Z1140 21),(R u101 Z2000 101),Z2842,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3791,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1154,Z2019,Z2859⟩,⟨⟨Z336,Z3931,Z336,Z336⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R (R Z2191 u44 44) u59 59),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u92 Z601 92),Z4117,(R u92 Z601 92),(R u92 Z601 92)⟩,(R Z1630 u64 64),Z2366,Z3388⟩,⟨(R Z931 u81 81),(R Z1840 u44 44),(R (R Z2563 u52 52) u58 58),Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1194,Z2045,(R Z2908 u116 116)⟩,⟨⟨(R Z429 u11 11),(R (R Z3959 u14 14) u78 78),(R Z429 u11 11),(R Z429 u11 11)⟩,(R u85 Z1482 85),Z2222,Z3186⟩,⟨⟨Z751,Z4152,Z751,Z751⟩,Z1726,(R u63 Z2401 63),Z3463⟩,⟨(R (R Z986 u81 81) u91 91),(R Z1870 u116 116),(R (R Z2619 u52 52) u59 59),Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1224,(R u57 Z2070 57),(R u121 Z2936 121)⟩,⟨⟨Z474,Z4024,Z474,Z474⟩,(R Z1525 u14 14),(R u124 Z2266 124),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z796,Z1758,Z2439,Z3515⟩,⟨(R Z1038 u116 116),(R u101 Z1934 101),Z2771,Z3716⟩⟩,⟨⟨⟨Z174,Z3906,Z174,Z174⟩,Z1296,(R (R Z2140 u44 44) u58 58),(R u121 Z2979 121)⟩,⟨⟨Z551,Z4069,Z551,Z551⟩,(R u63 Z1562 63),(R u101 Z2322 101),Z3321⟩,⟨Z894,Z1797,Z2482,Z3572⟩,⟨(R u85 Z1105 85),(R u37 Z1972 37),Z2806,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1166 85),Z2024,Z2875⟩,⟨⟨(R Z348 u69 69),Z3938,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u124 (R u92 Z1435 92) 124),(R (R Z2196 u11 11) u59 59),(R u121 Z3138 121)⟩,⟨⟨Z613,Z4125,Z613,Z613⟩,(R u92 Z1638 92),(R Z2379 u78 78),Z3417⟩,⟨Z943,Z1845,Z2586,Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1200,Z2050,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z441 65),Z3969,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1493 85),Z2254,Z3198⟩,⟨Z774,Z1732,Z2412,Z3473⟩,⟨Z995,(R u101 Z1895 101),(R Z2642 u116 116),Z3668⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,Z1229,(R u57 Z2083 57),(R u121 Z2940 121)⟩,⟨⟨(R Z484 u14 14),Z4030,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1541,Z2271,(R u124 Z3302 124)⟩,⟨Z808,Z1765,(R (R Z2460 u44 44) u64 64),Z3522⟩,⟨(R u85 Z1060 85),(R u101 Z1938 101),Z2790,Z3722⟩⟩,⟨⟨⟨Z180,Z3910,Z180,Z180⟩,(R (R Z1312 u28 28) u58 58),Z2150,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R Z562 u91 91),Z4075,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u63 (R u27 Z1571 27) 63),Z2332,Z3327⟩,⟨Z899,Z1801,Z2486,Z3578⟩,⟨(R u85 Z1109 85),(R u101 Z1986 101),(R u63 Z2814 63),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1171 85),Z2029,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z372,(R (R Z3946 u14 14) u78 78),Z372,Z372⟩,(R u124 (R u92 Z1440 92) 124),Z2207,Z3166⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z4133,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,(R u92 Z1649 92),Z2386,Z3436⟩,⟨(R u27 Z953 27),Z1851,(R Z2591 u116 116),Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1206,Z2055,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z449 65),Z3973,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1504,Z2258,Z3207⟩,⟨Z782,Z1749,Z2421,Z3500⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1907 37),Z2646,Z3694⟩⟩,⟨⟨⟨Z155,Z3885,Z155,Z155⟩,(R u57 Z1242 57),(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨⟨Z501,Z4039,Z501,Z501⟩,Z1553,(R u101 Z2304 101),Z3306⟩,⟨Z812,Z1774,Z2469,Z3545⟩,⟨(R u21 Z1077 21),Z1958,Z2794,Z3749⟩⟩,⟨⟨⟨Z186,(R (R Z3918 u14 14) u78 78),Z186,Z186⟩,(R u92 Z1325 92),Z2164,(R u124 (R u92 Z3088 92) 124)⟩,⟨⟨(R (R Z586 u11 11) u28 28),Z4105,(R (R Z586 u11 11) u28 28),(R (R Z586 u11 11) u28 28)⟩,(R (R Z1601 u91 91) u127 127),Z2343,Z3334⟩,⟨(R Z906 u17 17),(R Z1813 u97 97),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3598⟩,⟨(R u21 Z1130 21),(R u101 Z1997 101),(R Z2829 u53 53),Z3778⟩⟩⟩,⟨⟨⟨⟨Z61,Z3826,Z61,Z61⟩,Z1188,Z2035,Z2899⟩,⟨⟨Z403,(R (R Z3952 u14 14) u78 78),Z403,Z403⟩,(R u21 Z1452 21),Z2218,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z724,Z4141,Z724,Z724⟩,Z1712,(R u63 Z2390 63),Z3446⟩,⟨Z969,Z1866,Z2613,Z3654⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1218,Z2060,(R u121 Z2931 121)⟩,⟨⟨Z462,Z4017,Z462,Z462⟩,Z1515,Z2262,(R u63 Z3227 63)⟩,⟨Z786,Z1754,(R Z2433 u127 127),Z3509⟩,⟨(R u92 Z1023 92),(R u37 Z1911 37),Z2766,Z3710⟩⟩,⟨⟨⟨Z160,Z3897,Z160,Z160⟩,(R u121 Z1271 121),Z2117,(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨Z542,Z4043,Z542,Z542⟩,(R u27 Z1558 27),(R u101 Z2313 101),(R Z3314 u127 127)⟩,⟨Z823,(R Z1787 u33 33),Z2475,Z3566⟩,⟨(R u21 Z1083 21),(R u37 Z1962 37),Z2799,Z3759⟩⟩,⟨⟨⟨(R Z323 u5 5),Z3925,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u27 Z1352 27),Z2168,Z3105⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4112,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1609,(R Z2354 u14 14),Z3341⟩,⟨Z925,Z1819,Z2548,Z3616⟩,⟨(R u21 Z1141 21),Z2009,Z2851,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3792,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1156 85),Z2020,Z2862⟩,⟨⟨Z343,Z3932,Z343,Z343⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),(R (R (R Z2193 u11 11) u44 44) u59 59),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u92 Z603 92),Z4120,(R u92 Z603 92),(R u92 Z603 92)⟩,(R (R Z1631 u28 28) u64 64),Z2367,Z3401⟩,⟨(R Z932 u81 81),(R (R Z1842 u44 44) u52 52),(R (R Z2565 u52 52) u58 58),Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1195,Z2046,Z2909⟩,⟨⟨(R u65 Z434 65),Z3963,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1484 85),Z2250,Z3187⟩,⟨⟨Z755,Z4163,Z755,Z755⟩,Z1727,(R u63 Z2402 63),Z3465⟩,⟨Z989,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2636,Z3663⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1226,(R u57 Z2074 57),(R u121 Z2937 121)⟩,⟨⟨Z475,Z4025,Z475,Z475⟩,Z1530,Z2267,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z797,(R Z1760 u97 97),(R (R Z2456 u44 44) u64 64),Z3517⟩,⟨(R u21 Z1044 21),(R u101 Z1935 101),(R Z2776 u53 53),Z3718⟩⟩,⟨⟨⟨Z176,Z3907,Z176,Z176⟩,Z1305,(R (R Z2141 u44 44) u58 58),(R u121 Z2980 121)⟩,⟨⟨Z556,Z4070,Z556,Z556⟩,(R u63 Z1563 63),Z2325,Z3322⟩,⟨Z896,Z1798,Z2483,Z3574⟩,⟨(R u85 Z1106 85),(R u37 Z1974 37),(R u63 Z2811 63),Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3817,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1167 85),Z2025,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z349 u69 69),(R (R Z3940 u14 14) u78 78),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u124 (R u92 Z1436 92) 124),Z2198,(R u121 Z3150 121)⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,(R u92 Z1639 92),Z2382,Z3432⟩,⟨(R u27 Z944 27),Z1846,(R Z2588 u116 116),Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1201,Z2051,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z443 65),Z3970,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1496,(R u124 Z2255 124),Z3204⟩,⟨Z775,(R Z1734 u33 33),Z2413,Z3488⟩,⟨(R Z1010 u28 28),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2643 u116 116),Z3670⟩⟩,⟨⟨⟨Z149,Z3882,Z149,Z149⟩,Z1230,(R u121 Z2093 121),(R u121 Z2941 121)⟩,⟨⟨Z489,Z4032,Z489,Z489⟩,Z1544,(R u37 Z2278 37),(R u124 Z3303 124)⟩,⟨Z809,Z1770,(R (R Z2461 u44 44) u64 64),Z3524⟩,⟨(R u85 Z1062 85),(R u101 Z1939 101),Z2791,Z3724⟩⟩,⟨⟨⟨Z182,Z3911,Z182,Z182⟩,(R (R Z1314 u28 28) u58 58),Z2152,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R Z563 u91 91),Z4077,(R Z563 u91 91),(R Z563 u91 91)⟩,(R u63 (R u27 Z1572 27) 63),Z2335,Z3328⟩,⟨Z901,Z1808,Z2487,Z3579⟩,⟨(R u85 Z1111 85),(R u101 Z1987 101),(R u63 Z2815 63),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1180,Z2030,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z400,(R (R Z3949 u14 14) u78 78),Z400,Z400⟩,(R u92 (R Z1441 u91 91) 92),Z2211,Z3167⟩,⟨⟨Z657,Z4134,Z657,Z657⟩,(R u92 Z1650 92),Z2387,Z3437⟩,⟨(R u27 Z954 27),Z1853,Z2592,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1215,Z2056,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z450 65),Z3974,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1507,(R u124 Z2259 124),Z3208⟩,⟨Z783,Z1750,Z2426,Z3501⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1908 37),Z2753,Z3696⟩⟩,⟨⟨⟨Z156,Z3886,Z156,Z156⟩,(R u57 Z1245 57),(R u121 Z2106 121),(R u121 Z2945 121)⟩,⟨⟨Z505,Z4040,Z505,Z505⟩,(R u27 Z1554 27),(R u101 Z2307 101),(R u124 Z3307 124)⟩,⟨Z813,Z1775,Z2471,Z3546⟩,⟨(R u21 Z1078 21),(R u37 Z1959 37),Z2795,Z3752⟩⟩,⟨⟨⟨Z188,Z3919,Z188,Z188⟩,(R u92 Z1326 92),Z2165,(R u124 (R u92 Z3091 92) 124)⟩,⟨⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z4106,(R (R (R Z588 u11 11) u28 28) u44 44),(R (R (R Z588 u11 11) u28 28) u44 44)⟩,(R (R Z1602 u91 91) u127 127),Z2346,Z3335⟩,⟨(R Z908 u17 17),(R Z1814 u97 97),(R u121 Z2516 121),Z3613⟩,⟨(R u21 Z1131 21),(R u101 Z1998 101),Z2838,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3827,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1189,Z2042,Z2900⟩,⟨⟨Z404,(R (R Z3953 u14 14) u78 78),Z404,Z404⟩,(R u21 Z1456 21),Z2219,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z740,Z4144,Z740,Z740⟩,Z1723,(R u63 Z2392 63),Z3447⟩,⟨Z972,(R Z1867 u116 116),(R (R Z2615 u52 52) u59 59),Z3656⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1221,Z2061,(R u121 Z2932 121)⟩,⟨⟨Z463,Z4019,Z463,Z463⟩,Z1518,(R u124 Z2263 124),(R u63 Z3231 63)⟩,⟨Z787,Z1755,(R Z2434 u127 127),Z3510⟩,⟨(R u92 Z1026 92),(R u37 Z1913 37),Z2767,Z3712⟩⟩,⟨⟨⟨Z161,Z3900,Z161,Z161⟩,(R u121 Z1280 121),Z2124,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨Z543,Z4046,Z543,Z543⟩,(R u27 Z1559 27),(R u101 Z2316 101),Z3317⟩,⟨(R Z824 u78 78),(R Z1788 u33 33),Z2477,Z3568⟩,⟨(R u21 Z1085 21),(R u37 Z1969 37),(R Z2802 u117 117),Z3760⟩⟩,⟨⟨⟨Z331,Z3928,Z331,Z331⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2169,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u92 Z594 92),Z4114,(R u92 Z594 92),(R u92 Z594 92)⟩,Z1620,Z2356,Z3351⟩,⟨Z927,Z1822,Z2551,Z3617⟩,⟨(R u21 Z1142 21),Z2011,(R (R Z2853 u117 117) u127 127),Z3786⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
