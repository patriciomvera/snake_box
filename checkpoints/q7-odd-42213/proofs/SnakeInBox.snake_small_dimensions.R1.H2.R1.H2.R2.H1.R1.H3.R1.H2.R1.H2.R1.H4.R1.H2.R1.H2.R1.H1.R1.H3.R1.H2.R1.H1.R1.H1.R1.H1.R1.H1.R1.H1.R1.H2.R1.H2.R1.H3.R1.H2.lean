import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105565196386356) (lf 155653) (lf 155653)) (lf 1333091880732508168) (lf 5167980613) (lf 3211529)) (node (lf 9887797121270329483268) (lf 35737416622121) (lf 5436465169) (lf 3244349)) (node (lf 10256632915856673882118) (lf 101717107974313) (lf 196819963920422) (lf 3375473)) (node (lf 4362346525) (lf 69823350956091) (lf 3080313) (lf 86871887822876))) (node (node (node (lf 4630585349) (lf 16912924726) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 44535120453701) (lf 3522841)) (node (lf 44533509398543) (lf 106114751783057) (lf 136903761928345) (lf 3375433)) (node (lf 10404368998033204142098) (lf 136902151184553) (lf 1958123) (lf 3473785)) (node (lf 303139) (lf 140200686117051) (lf 17114833147) (lf 10940039198))) (node (node (node (lf 11208302727) (lf 125357748158536) (lf 11208302727) (lf 11208302727)) (lf 4094009357) (lf 1925325) (lf 3309863)) (node (lf 1220629) (lf 12148170899) (lf 6241755165) (lf 3424597)) (node (lf 103914386186381) (lf 9224227824150620029082) (lf 8523735087) (lf 85771570872336)) (node (lf 88255274378863047984037892) (lf 9371810785588751483038) (lf 210015244632126) (lf 12080930868))) (node (node (node (lf 92918464454791) (lf 17047576702) (lf 92918464454791) (lf 92918464454791)) (lf 4228243495) (lf 8707854109071898083468) (lf 3277107)) (node (lf 99516339626131) (lf 846777897163571348) (lf 1053967672365564066) (lf 3514795)) (node (lf 855771900802187406) (lf 139100906021021) (lf 1007667) (lf 85772107743256)) (node (lf 3691372583) (lf 106115557171377) (lf 141304291852480) (lf 2064419)))) (node (node (node (node (lf 1204357) (lf 12080472116) (lf 1204357) (lf 1204357)) (lf 12416524455) (lf 6778560517) (lf 3244303)) (node (lf 112711552966797) (lf 4362477615) (lf 663569) (lf 3162431)) (node (lf 2214797321) (lf 106115288719513) (lf 16711753897) (lf 3482023)) (node (lf 87045020344130017658339344) (lf 35738356146207) (lf 141303956299993) (lf 98966515908636))) (node (node (node (lf 9463472261) (lf 125357211287616) (lf 9463472261) (lf 9463472261)) (lf 1532079) (lf 1477224663142154248) (lf 3326235)) (node (lf 6493974569610265067656) (lf 106114751733905) (lf 1794139) (lf 3490121)) (node (lf 120407194837147) (lf 9150418326558640242840) (lf 7315693645) (lf 3219847)) (node (lf 1351843) (lf 106115691307167) (lf 17114816699) (lf 105563719991326))) (node (node (node (lf 1122313) (lf 16913072200) (lf 1122313) (lf 1122313)) (lf 12685025453) (lf 1053962173398220994) (lf 3424553)) (node (lf 3556941843) (lf 1482805) (lf 121510666272924) (lf 3359063)) (node (lf 121508719730829) (lf 35738221977645) (lf 131407344681134) (lf 92368640737296)) (node (lf 99517145063557) (lf 35738356260897) (lf 9445881521099734106334) (lf 12886237248))) (node (node (lf 84122371432581) (lf 11879702695) (lf 7449731143) (lf 3473717)) (node (lf 99516339626117) (lf 1499191) (lf 1603340847750594628) (lf 3457381)) (node (lf 999903581552459918) (lf 106115557073053) (lf 2023635) (lf 92369177608216)) (node (lf 100616656707719) (lf 141300197630113) (lf 3195139) (lf 98967321215016)))) (node (node (node (node (lf 1335431) (lf 139650057355316) (lf 1335431) (lf 1335431)) (lf 11879653513) (lf 1630279) (lf 3211543)) (node (lf 9961593105864873598982) (lf 35737416605713) (lf 119860928987282) (lf 3408193)) (node (lf 119309428007061) (lf 136901614297241) (lf 16644636840) (lf 3391859)) (node (lf 88521357598865) (lf 69823216705567) (lf 17249018041) (lf 109961632350236))) (node (node (node (lf 11074117765) (lf 16913006656) (lf 11074117765) (lf 11074117765)) (lf 1053944579064430754) (lf 14564270277) (lf 3408159)) (node (lf 7674638256168252850312) (lf 1466419) (lf 14967070875) (lf 3293515)) (node (lf 51129237069845) (lf 8254890043) (lf 139104127590573) (lf 3359103)) (node (lf 1351717) (lf 140200551866551) (lf 1153060609606779068) (lf 10604077086))) (node (node (node (lf 40134925950981) (lf 136354743648356) (lf 40134925950981) (lf 40134925950981)) (lf 15906218149) (lf 6241755205) (lf 3162411)) (node (lf 3556974613) (lf 33538661720085) (lf 122610177917086) (lf 3490135)) (node (lf 8117414157133615939724) (lf 11658630518499585654812) (lf 7315529777) (lf 13087408144)) (node (lf 6641602578041397330052) (lf 1441187619047702560) (lf 9445881518900173848766) (lf 15301640227))) (node (node (lf 92919001391241) (lf 12819226791) (lf 14966972615) (lf 3408183)) (node (lf 253977) (lf 1396149973036711974) (lf 15906676963) (lf 3408231)) (node (lf 35736342749209) (lf 139100905971885) (lf 1728691) (lf 13087473688)) (node (lf 1384489) (lf 9445602264933595480224) (lf 3293443) (lf 109962437656616)))) (node (node (node (node (lf 873787397950718084) (lf 125356540198966) (lf 873787397950718084) (lf 873787397950718084)) (lf 385059) (lf 647239) (lf 3375385)) (node (lf 113810124972175) (lf 3288670225) (lf 22817767444) (lf 3547567)) (node (lf 972878684850651272) (lf 101716973658265) (lf 909419) (lf 3375481)) (node (lf 106113677893785) (lf 96111964126363120197550110) (lf 8523833435) (lf 136349911810076))) (node (node (node (lf 73735) (lf 1925315) (lf 73735) (lf 73735)) (lf 7315267629) (lf 1486246157188972620) (lf 3293473)) (node (lf 417811) (lf 3959873587) (lf 6241869853) (lf 3440975)) (node (lf 85837127663781805736230924) (lf 12819341499) (lf 1040495) (lf 3473791)) (node (lf 55528894308389) (lf 140200551833759) (lf 69827243663423) (lf 139648580960286))) (node (node (node (lf 79791760533807327459983364) (lf 16644923512) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433647) (lf 15906513101) (lf 3309867)) (node (lf 3556941829) (lf 11363464594523139899412) (lf 23623073824) (lf 3408225)) (node (lf 10551816850933027127310) (lf 106115557187741) (lf 1657385143260282928) (lf 15771762704)) (node (lf 3154452519) (lf 106115691421881) (lf 141304358969537) (lf 1335403))) (node (node (lf 7379454313395251101828) (lf 16040583343) (lf 1712209) (lf 3522871)) (node (lf 450579) (lf 1107986675685277862) (lf 7449665575) (lf 3539303)) (node (lf 4362346527) (lf 9298023808194401632412) (lf 17114783927) (lf 15771828248)) (node (lf 10920688686960707141640) (lf 1630403) (lf 3514795) (lf 136350717116456))))) (node (node (node (node (node (lf 286739) (lf 13087703092) (lf 286739) (lf 286739)) (lf 1333091880732491784) (lf 6778593349) (lf 3326217)) (node (lf 86321394720901) (lf 26941189333009) (lf 663629) (lf 3277117)) (node (lf 1253401) (lf 101717107974297) (lf 16711983305) (lf 3408241)) (node (lf 2214797329) (lf 35738356211759) (lf 3080313) (lf 10469269532))) (node (node (node (lf 2483200005) (lf 139650191573046) (lf 2483200005) (lf 2483200005)) (lf 1417379) (lf 40136939708425) (lf 3195163)) (node (lf 82209907429028706310520840) (lf 106114751766697) (lf 16644776136) (lf 3408201)) (node (lf 10404369013426366930962) (lf 136902151184537) (lf 1925347) (lf 3506553)) (node (lf 319523) (lf 106115691372719) (lf 16980599003) (lf 92369580261406))) (node (node (node (lf 11208351879) (lf 13422649416) (lf 11208351879) (lf 11208351879)) (lf 7315365933) (lf 1794255) (lf 3326247)) (node (lf 1677893651) (lf 12550856883) (lf 6241755165) (lf 3473749)) (node (lf 88521223348365) (lf 1548349) (lf 8523735119) (lf 86871082516496)) (node (lf 88255274414894044026257412) (lf 9371806279240076607646) (lf 1720444884832075838) (lf 12214255651))) (node (node (node (lf 110510650499207) (lf 16913465464) (lf 110510650499207) (lf 110510650499207)) (lf 3154436111) (lf 1695823) (lf 3375413)) (node (lf 86321931657349) (lf 828761849185206420) (lf 1876069) (lf 3539297)) (node (lf 999887088878043278) (lf 106115557138605) (lf 811059) (lf 86871619387416)) (node (lf 88858040197222780681601030) (lf 141300197728433) (lf 141304157634752) (lf 2064547)))) (node (node (node (node (lf 1335429) (lf 15772057652) (lf 1335429) (lf 1335429)) (lf 11879653541) (lf 11953940561512800755716) (lf 3522833)) (node (lf 1171471) (lf 35737416605737) (lf 114912858284177) (lf 3326271)) (node (lf 18143619751945) (lf 136902151184567) (lf 16644866248) (lf 3506545)) (node (lf 88521357631641) (lf 69823350956079) (lf 141303956299961) (lf 100066027552796))) (node (node (node (lf 10000343173) (lf 12885778496) (lf 10000343173) (lf 10000343173)) (lf 1925295) (lf 1477224663142137864) (lf 3440925)) (node (lf 7674566190327676371080) (lf 864788446912544936) (lf 8255152219) (lf 3195211)) (node (lf 102815008776339) (lf 9150449853405433495704) (lf 7315693613) (lf 3309947)) (node (lf 1368227) (lf 140200686117039) (lf 139104127525053) (lf 13087522846))) (node (node (node (lf 22541666164743) (lf 139651399532616) (lf 22541666164743) (lf 22541666164743)) (lf 15906250925) (lf 5436448837) (lf 3457321)) (node (lf 29139004497941) (lf 33538661834789) (lf 140202699612319) (lf 3408215)) (node (lf 6936696433977169445004) (lf 35738221977629) (lf 7449976913) (lf 98965710602256)) (node (lf 125906229469349) (lf 35738356162593) (lf 9445881521099734106302) (lf 1597475))) (node (node (lf 110510650499205) (lf 12819243183) (lf 5302181903) (lf 3506485)) (node (lf 702645114753925252) (lf 4228309043) (lf 1603340847750594596) (lf 3506533)) (node (lf 1318945) (lf 139101174472877) (lf 2023603) (lf 98966247473176)) (node (lf 100617059360903) (lf 7121298999747529801888) (lf 3227907) (lf 100066832859176)))) (node (node (node (node (lf 1597575) (lf 105565330604086) (lf 1597575) (lf 1597575)) (lf 12416524425) (lf 5302198343) (lf 3227927)) (node (lf 87420906365063) (lf 4362477613) (lf 6241689621) (lf 3440961)) (node (lf 828750302635262088) (lf 106115288703145) (lf 136354744303784) (lf 3424627)) (node (lf 106113677910169) (lf 69823216672815) (lf 141303956054201) (lf 125354795368476))) (node (node (node (lf 11074183301) (lf 139650862661696) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 14564335817) (lf 3522847)) (node (lf 7674638256168252833928) (lf 3691421747) (lf 9224371956933029675162) (lf 3342667)) (node (lf 33537319477269) (lf 8254906427) (lf 139104127393965) (lf 3383707)) (node (lf 29140078370853) (lf 140200551866527) (lf 1139548160517701820) (lf 15771877406))) (node (node (node (lf 22541666230281) (lf 16913301604) (lf 22541666230281) (lf 22541666230281)) (lf 12684992653) (lf 7315497029) (lf 3195179)) (node (lf 29139004465157) (lf 1387141674136125476) (lf 6241787937) (lf 3539287)) (node (lf 8117414157133615890572) (lf 11658617006051033448476) (lf 202317522370640) (lf 109960827043856)) (node (lf 8412490009117514285188) (lf 11806208975238779502624) (lf 9408965512754617893054) (lf 15302156388))) (node (node (lf 110511187435657) (lf 11745419407) (lf 16040845519) (lf 3424567)) (node (lf 204807) (lf 855785096552530086) (lf 15906676901) (lf 3424615)) (node (lf 2214846489) (lf 139100905971869) (lf 1126035161941164210) (lf 109961363914776)) (node (lf 26940786663461) (lf 9445602264933327044768) (lf 3326211) (lf 125355600674856)))) (node (node (node (node (lf 1089541) (lf 12214689846) (lf 1089541) (lf 1089541)) (lf 483363) (lf 581639) (lf 3408153)) (node (lf 96217938911367) (lf 4362477585) (lf 22817570836) (lf 3178821)) (node (lf 972878685320454280) (lf 136901614280873) (lf 876643) (lf 3408249)) (node (lf 106113677893777) (lf 96114251527134608856825886) (lf 8523833403) (lf 16912711708))) (node (node (node (lf 122887) (lf 16644595832) (lf 122887) (lf 122887)) (lf 4094009381) (lf 1695949) (lf 3178789)) (node (lf 10403094675) (lf 92484965266054652776169490) (lf 6241869853) (lf 3457359)) (node (lf 121506840682651) (lf 12819325083) (lf 909391) (lf 3506559)) (node (lf 55528088969221) (lf 140200551768223) (lf 210015244730478) (lf 11274616867))) (node (node (node (lf 79791760605864921497911300) (lf 2064491) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719399) (lf 14832738501) (lf 3326251)) (node (lf 83417800140907063963435012) (lf 1387141674136010772) (lf 23622975520) (lf 3440993)) (node (lf 122608365609119) (lf 139101174472891) (lf 202317522141232) (lf 136349106503696)) (node (lf 30239321546759) (lf 106115691421873) (lf 141304224751809) (lf 1925283))) (node (node (lf 15944059559941) (lf 16040452239) (lf 5436465225) (lf 3359035)) (node (lf 253959) (lf 1107989974287311014) (lf 196819964149830) (lf 3178861)) (node (lf 35736342732825) (lf 1564735) (lf 2039929) (lf 136349643374616)) (node (lf 1333091880732508196) (lf 1728707) (lf 3547567) (lf 16912810024))))) (node (node (node (node (node (lf 1161947396767268868) (lf 109963242962996) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 11342766245) (lf 4899512325) (lf 3178765)) (node (lf 95118293082253) (lf 3288719401) (lf 663625) (lf 3309885)) (node (lf 2214797333) (lf 136901614297269) (lf 16711983273) (lf 3441009)) (node (lf 4362346521) (lf 35738356211743) (lf 3080313) (lf 10940022812))) (node (node (node (lf 4630683653) (lf 13087801408) (lf 4630683653) (lf 4630683653)) (lf 1532077) (lf 1477224663142154308) (lf 3244315)) (node (lf 82209907429036952849072136) (lf 97318390276241) (lf 14564262040) (lf 3424585)) (node (lf 87421711769747) (lf 136901614182553) (lf 2056427) (lf 3539321)) (node (lf 417827) (lf 106115691372703) (lf 16980598971) (lf 98966650126366))) (node (node (node (lf 13356032135) (lf 15772221512) (lf 13356032135) (lf 13356032135)) (lf 90673421238059478307602444) (lf 1925327) (lf 3375401)) (node (lf 29139004465171) (lf 12282388627) (lf 139103053766813) (lf 3490133)) (node (lf 121506840682645) (lf 35738222026805) (lf 8523735087) (lf 9663963152)) (node (lf 99517413531813) (lf 1581121) (lf 141304358756543) (lf 12215148598))) (node (node (node (lf 92919001325703) (lf 139654620758136) (lf 92919001325703) (lf 92919001325703)) (lf 7449468967) (lf 5436465223) (lf 3391797)) (node (lf 99516339658901) (lf 846776247694688404) (lf 55531981545509) (lf 3375461)) (node (lf 999903581619609754) (lf 106115557138589) (lf 203417839222834) (lf 10200834072)) (node (lf 100617059377319) (lf 141300197728417) (lf 3162371) (lf 17046683683)))) (node (node (node (node (lf 1597573) (lf 136351522422836) (lf 1597573) (lf 1597573)) (lf 11342749833) (lf 125907840344261) (lf 3178773)) (node (lf 25840603766799) (lf 26941055115281) (lf 114912724066449) (lf 3350935)) (node (lf 1261025489527668744) (lf 101717107875993) (lf 16644866216) (lf 3539313)) (node (lf 88521357631633) (lf 69823350956063) (lf 16712130745) (lf 105563585773596))) (node (node (node (lf 11074084997) (lf 15772155968) (lf 11074084997) (lf 11074084997)) (lf 1532067) (lf 119311039013063) (lf 3522845)) (node (lf 7674638247921714299016) (lf 797232803100295312) (lf 14967087323) (lf 3244363)) (node (lf 981886983818403986) (lf 9150449853405299277976) (lf 13429720636300764741676) (lf 3342715)) (node (lf 1466531) (lf 140200686117023) (lf 1153060609606910172) (lf 109961766567966))) (node (node (node (lf 40134925950983) (lf 15301697636) (lf 40134925950983) (lf 40134925950983)) (lf 12684992677) (lf 6241787981) (lf 3506473)) (node (lf 1946361877) (lf 33538661834773) (lf 140202699514015) (lf 3424599)) (node (lf 8117288054694580748428) (lf 35738221912093) (lf 7449976881) (lf 100065222246416)) (node (lf 125906229502117) (lf 35738221944865) (lf 9445881521099733975230) (lf 13422362659))) (node (node (lf 92919001325701) (lf 11879702671) (lf 12322920481182758518798) (lf 3522869)) (node (lf 810733704834072708) (lf 3691405351) (lf 1603336999258325028) (lf 3539301)) (node (lf 35736342749213) (lf 139101174472861) (lf 2056371) (lf 100065759117336)) (node (lf 783718705347707014) (lf 9445602264933595545776) (lf 3252619) (lf 105564391079976)))) (node (node (node (node (lf 1335443) (lf 13087719478) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 598087) (lf 3277079)) (node (lf 113809185431687) (lf 35737416572945) (lf 22817767492) (lf 3506497)) (node (lf 972865490711117960) (lf 106115288703129) (lf 1925227) (lf 3539315)) (node (lf 106113677910161) (lf 69823216672799) (lf 1153058410315055288) (lf 10469859356))) (node (node (node (lf 13221666949) (lf 13423370312) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 14564270217) (lf 3211553)) (node (lf 172051) (lf 3959857203) (lf 1810525) (lf 3391821)) (node (lf 51129505521685) (lf 8254873627) (lf 1067481769849749676) (lf 3408255)) (node (lf 55528357437477) (lf 105015642808479) (lf 1153060608667254972) (lf 136350046027806))) (node (node (node (lf 40134926016521) (lf 139653278580836) (lf 40134926016521) (lf 40134926016521)) (lf 15906349229) (lf 7315628109) (lf 3244331)) (node (lf 1946329093) (lf 1387141674136125460) (lf 23623073872) (lf 3318163)) (node (lf 1302559) (lf 11658630518499183001628) (lf 202317522370608) (lf 125353990062096)) (node (lf 1368103) (lf 1441187619047604256) (lf 141304359002361) (lf 876579))) (node (node (lf 110512261177481) (lf 16040452263) (lf 16040714383) (lf 3473719)) (node (lf 450585) (lf 9076653869361651925158) (lf 1062975421309026468) (lf 3457383)) (node (lf 35736342749201) (lf 139100905906333) (lf 17114800375) (lf 125354526933016)) (node (lf 22542605918217) (lf 9445602263833815416992) (lf 3350935) (lf 11275165736)))) (node (node (node (node (lf 1409359877) (lf 15772074038) (lf 1409359877) (lf 1409359877)) (lf 876603) (lf 113263121064130) (lf 3424537)) (node (lf 113811198828687) (lf 106114751783081) (lf 186923151294484) (lf 3227973)) (node (lf 7969822190145161560200) (lf 136901614280857) (lf 1007723) (lf 3424633)) (node (lf 106113677861009) (lf 106115691405495) (lf 8255135803) (lf 139648446742556))) (node (node (node (lf 319495) (lf 2064579) (lf 319495) (lf 319495)) (lf 3020201997) (lf 1679555) (lf 3309861)) (node (lf 14161191059) (lf 12282405043) (lf 761933) (lf 3375445)) (node (lf 86322065875085) (lf 16845889723) (lf 909359) (lf 3539327)) (node (lf 55528894341157) (lf 7084410014100092207262) (lf 1720444884832075838) (lf 11275624488))) (node (node (node (lf 79791760605869319544422404) (lf 2064619) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 4228259887) (lf 15906611405) (lf 3391789)) (node (lf 86321931657363) (lf 103915996881045) (lf 193520221159456) (lf 3473761)) (node (lf 122608365592731) (lf 103916399665309) (lf 202317387923504) (lf 16912613392)) (node (lf 3691323431) (lf 141300197744825) (lf 141304291885304) (lf 16643981347))) (node (node (lf 9887652997286160605188) (lf 8781505959783715618958) (lf 5436465225) (lf 3178813)) (node (lf 450591) (lf 1107989974220161190) (lf 196819964149798) (lf 3309933)) (node (lf 2214830105) (lf 35738356244535) (lf 3080313) (lf 16912678936)) (node (lf 10920688686960707141640) (lf 1859779) (lf 3383707) (lf 139649252048936))))) (node (node (node (node (node (lf 1106053) (lf 125356405981236) (lf 1106053) (lf 1106053)) (lf 11879653543) (lf 6778626117) (lf 3244301)) (node (lf 112710479126669) (lf 35737416622097) (lf 5436416017) (lf 3326269)) (node (lf 1677893641) (lf 106115288719529) (lf 15369576617) (lf 3457393)) (node (lf 4362346513) (lf 69823350956087) (lf 3080313) (lf 92369446043676))) (node (node (node (lf 4630814725) (lf 109964048269376) (lf 4630814725) (lf 4630814725)) (lf 1925293) (lf 1477220814650114056) (lf 3277083)) (node (lf 79724190736521) (lf 106114751766673) (lf 16644776088) (lf 3457353)) (node (lf 102815008792731) (lf 9150449853405433594024) (lf 1941613) (lf 3187075)) (node (lf 811043) (lf 140200686117047) (lf 17114816731) (lf 100066161770526))) (node (node (node (lf 891803995215036551) (lf 136352864600136) (lf 891803995215036551) (lf 891803995215036551)) (lf 11879686309) (lf 1925339) (lf 3408169)) (node (lf 1946329107) (lf 6863008549520194945170) (lf 139103053652125) (lf 3539285)) (node (lf 121508719763613) (lf 35738222026781) (lf 140203773255855) (lf 10939924496)) (node (lf 125905692598437) (lf 35738356260913) (lf 140203773386943) (lf 12885426211))) (node (node (node (lf 110511187370119) (lf 17047715966) (lf 110511187370119) (lf 110511187370119)) (lf 7449600047) (lf 7449747535) (lf 3424565)) (node (lf 99516071190661) (lf 846777897163456660) (lf 59930162274341) (lf 3391845)) (node (lf 999903581619609742) (lf 139101174472885) (lf 2056439) (lf 10939990040)) (node (lf 96218610196615) (lf 141300197695665) (lf 3187075) (lf 17046986878)))) (node (node (node (node (lf 1204359) (lf 16912908340) (lf 1204359) (lf 1204359)) (lf 12416589993) (lf 918844288368394372) (lf 3293461)) (node (lf 43432789811215) (lf 3288703017) (lf 114912791199944) (lf 3375425)) (node (lf 119307817394325) (lf 136901614297257) (lf 15302459560) (lf 3359091)) (node (lf 106113677910173) (lf 69823216705591) (lf 17249018073) (lf 13087506460))) (node (node (node (lf 13221568645) (lf 136352327729216) (lf 13221568645) (lf 13221568645)) (lf 1925307) (lf 14564270279) (lf 3359007)) (node (lf 7674638256168252850316) (lf 864788446912544912) (lf 14832853203) (lf 3260747)) (node (lf 1286173) (lf 4228358203) (lf 139104127590605) (lf 3416479)) (node (lf 1859747) (lf 105015911309471) (lf 1153060609606910140) (lf 125354929586206))) (node (node (node (lf 22541666164741) (lf 15772450916) (lf 22541666164741) (lf 22541666164741)) (lf 11611185293) (lf 5436448781) (lf 3522857)) (node (lf 1677893637) (lf 29140480991253) (lf 139652943790286) (lf 3473751)) (node (lf 8117414157133615939732) (lf 33538661785629) (lf 7449747505) (lf 105562780467216)) (node (lf 125906229436549) (lf 1441187619047702576) (lf 9445881521099197104318) (lf 13423108168))) (node (node (lf 110511187370117) (lf 16040468655) (lf 14966989007) (lf 3359031)) (node (lf 204819) (lf 4228309031) (lf 1603340847750348836) (lf 3359079)) (node (lf 2214846493) (lf 103915996946589) (lf 1859763) (lf 105563317338136)) (node (lf 819750800901554310) (lf 9445602264933595545760) (lf 3260675) (lf 13087604776)))) (node (node (node (node (lf 1597587) (lf 109963377180726) (lf 1597587) (lf 1597587)) (lf 368675) (lf 4899528711) (lf 3326231)) (node (lf 96217938927759) (lf 4362477609) (lf 186923151294484) (lf 3522881)) (node (lf 972878685320454292) (lf 136902151184565) (lf 893035) (lf 3252619)) (node (lf 88521223381137) (lf 69823216607263) (lf 2056315) (lf 15771861020))) (node (node (node (lf 1105927) (lf 15302418532) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 7969930299079227113608) (lf 3244321)) (node (lf 221203) (lf 3557187603) (lf 761947) (lf 3359055)) (node (lf 85837127663781805736280084) (lf 94905178124558541550665754) (lf 1957999) (lf 3441023)) (node (lf 29139809902597) (lf 140200551833775) (lf 2089087) (lf 16912728094))) (node (node (node (lf 40134926082057) (lf 16643981419) (lf 40134926082057) (lf 40134926082057)) (lf 15906218125) (lf 100344827939109294114897932) (lf 3260715)) (node (lf 3557007381) (lf 1387137825643986964) (lf 193520221159456) (lf 3375457)) (node (lf 4228128799) (lf 106115557187765) (lf 1657385143260282928) (lf 9664552976)) (node (lf 30239724216359) (lf 1441187618913386528) (lf 141304359002305) (lf 1925155))) (node (node (lf 110512261243017) (lf 12819226767) (lf 8781650092566125265038) (lf 3506487)) (node (lf 253971) (lf 1107989974287311026) (lf 6644359207) (lf 3506535)) (node (lf 2214846481) (lf 7084401006900703232156) (lf 16712130743) (lf 10201423896)) (node (lf 26940786663433) (lf 1614019) (lf 3416479) (lf 15771959336)))) (node (node (node (node (lf 2483101701) (lf 136351656640566) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318609442) (lf 1646665) (lf 3473689)) (node (lf 927837190414786694) (lf 97318524493969) (lf 2801734) (lf 3342661)) (node (lf 1269787) (lf 106115288604825) (lf 1941739) (lf 3449251)) (node (lf 1335331) (lf 106115691405471) (lf 13946306040904549089338) (lf 10603487262))) (node (node (node (lf 581639) (lf 17047249022) (lf 581639) (lf 581639)) (lf 7315234853) (lf 1794253) (lf 3227943)) (node (lf 12013756563) (lf 12550840499) (lf 761885) (lf 3391829)) (node (lf 103914386186389) (lf 12550824091) (lf 8523735119) (lf 83572547584016)) (node (lf 55528894275589) (lf 9371810785588751548590) (lf 210015244730430) (lf 12080021539))) (node (node (node (lf 84122371432583) (lf 17046683755) (lf 84122371432583) (lf 84122371432583)) (lf 7449485359) (lf 15906480269) (lf 3457325)) (node (lf 99516071190675) (lf 846777897163571364) (lf 827491) (lf 3490145)) (node (lf 122608365592719) (lf 139100906021045) (lf 1007715) (lf 139647641436176)) (node (lf 2751782919) (lf 141300197744817) (lf 141304291885248) (lf 16644333688))) (node (node (lf 9887797112474236461060) (lf 1450033) (lf 663631) (lf 3195197)) (node (lf 450567) (lf 106115288719541) (lf 196819158614054) (lf 3285391)) (node (lf 2214830097) (lf 35738356244511) (lf 3080313) (lf 139648178307096)) (node (lf 1333088032240467976) (lf 1613893) (lf 3178761) (lf 100067638165556))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x167a434c433091d 0x105424f459f8a3a 0x21b620c849e90d7 0xbce179856b05f5) (w 0x187417dc71f0db5 0x21c615e82f690df 0x21ce07481c905cd 0x21d607180e503a1)) (q (w 0xe861d083ab0461 0x1c0c373c72f0dcd 0xd9418a82e090ef 0x21ee39986c890f3) (w 0x1ccc337487d8d42 0xe4c0eb82f090ff 0x18ec32a81c1043e 0x17942f585e70bda))) (q (q (w 0x14e42de4881800a 0x22162d085ac9107 0x52a443c7330e61 0x1fb2444c12501c2) (w 0x2212445c82f064a 0x203440788110baa 0xc6418a87ec911b 0xe7c1d48230911f)) (q (w 0x22460c9811a8753 0x16c2449c4df09f5 0x1af244ac5a10bae 0x219a44bc6c90e66) (w 0x16542b385750b5e 0x226e44b849e9133 0x222a44ec72f0d21 0x1754418489f8646)))) (q (q (q (w 0x176c41948a18bb2 0x1fe2451c8a110ce 0x222e445889f063e 0x1b5a44fc3671129) (w 0x229e39888a58e66 0x1c3c2b248a989b6 0xc743fc470f8bfa 0x1c7c33348ab8632)) (q (w 0x21942eb882e8ccf 0x1b3a456c8a310c6 0xbca457c6f50e12 0xee417b48b18772) (w 0x1cbc35f48b38af2 0x125c45bc6d9116b 0x140c3bd449789ae 0x20a245cc7730eea))) (q (q (w 0x22ee3f688270a0e 0x204a45ec5070ee9 0x1faa45fc7ed061a 0x22fe45f8309063e) (w 0x1db43b483070edd 0x22cc3bf48c1917e 0x229645286c89187 0x229424f48c589ae)) (q (w 0x1b7e37086de918f 0x232e26d88c98d2a 0x227433248cd87a6 0x230e461876c919f) (w 0x234641988b31025 0x1da43b783210ef5 0x1c7c360488b9116 0x127609c849d0c56))))) (q (q (q (q (w 0x1dba315c8b709ad 0x1b0644787690626 0x22ac3f483251019 0x234e2d085ae9157) (w 0x1a3a46ac3870b7d 0x1ca431148d78e66 0x22440c5878c8c47 0x6643c048d98236)) (q (w 0x2376308810091b7 0xb8246fc18b02c1 0xa8c11848e18ad6 0x2014250880c91c7) (w 0x239e0c5816291cb 0xb5a474c66f05e1 0x14e42e048eb8566 0x23be399870091db))) (q (q (w 0x157c27648f18dde 0x23d62b685ae91e7 0x223c400831f0fd1 0x196436a86b091ef) (w 0x165247cc21f0872 0xb0417048fb8aee 0x11ae235849e91fb 0x16c247fc1c505cd)) (q (w 0xeb41f9490186ce 0xd0c2d849038326 0x17d432d4905896a 0x1cbc38d465b843e) (w 0x24262c089078cca 0x15e417b490b91d6 0x243e0f482f2921b 0xe841f64911874a)))) (q (q (q (w 0xbda489c367038a 0x7a40234915858a 0x24662b184ec922f 0x8c248dc3730b61) (w 0x1c5c309491d8b4a 0x247e0c587a28c27 0x136c490c8c907a9 0x1fa418687fe9247)) (q (w 0xc6418187ea924b 0x17d430b4925924a 0x249e12382308c2f 0x62494c72f0cc9) (w 0x206a41dc7df1076 0x207a495c7f5061a 0x19aa496c30d064a 0xb5c497c6c50dc2))) (q (q (w 0xacc499c49b1263 0x1ba438486c2926b 0x24e6276849b126f 0xbca49dc37305c1) (w 0xec4118493d83ca 0x235e46b87308763 0x1b1249fc8cf07ad 0x149c2da46c58dc2)) (q (w 0x1a4c38f871c9283 0x250e1ea871d8afe 0x126c4a2c8b50e35 0x1ccc37749478b02) (w 0x252e2cc85be9293 0x25362b4857105f1 0x87a4a7c57905f1 0x15d42ca46598cb2)))))) (q (q (q (q (q (w 0x23be477873092a3 0x254e2fe86ef09f5 0x1eae3d087ab0031 0xfd249dc2bd1275) (w 0xb6a4aac19906da 0x24fe0dc8297127e 0x4524abc8cf05a9 0xc143b6495980e6)) (q (w 0xc743ff495b8ed6 0xbc24adc95b0622 0x1cbc323495d870e 0x7ec332c66512bf) (w 0x25860dc829705a6 0x1a4a4b1c0e30239 0x133a4b2c6490e3e 0x58423884b18962))) (q (q (w 0x255c1eb447182ce 0x259e0bc876292af 0x25a62fc86d1093d 0x25ae1c382f10cee) (w 0x1cdc366c71f0d99 0x158446a896d893e 0xe341ea496b92d6 0x1c7c352496f82f2)) (q (w 0x10a44b8c6db0d4b 0x16842e4497389b6 0x1cdc38f867292eb 0x25de2df82f10ce7) (w 0x19544bcc7170bd5 0xdc4118497b800a 0x17f4364849e92fb 0x25fe38f86488d93)))) (q (q (q (w 0x1ab24bec35f12f9 0x25e621c800512f2 0x1ab24c0c2b305a5 0xaf417149838e2e) (w 0x1afc39786a2930b 0x262615982f0930f 0xd861b083750461 0xefa4c5c1b909d9)) (q (w 0x58e0b381630676 0x125219dc5f50be5 0x8c22f9c5f70d7e 0xb8c17083af049a) (w 0x1b422fac2bd10e2 0x38447e498d8dc2 0x263e070893a91fb 0x8c24c8c1b903f5))) (q (q (w 0x3a449d49938586 0x265e1c38988932b 0x266625f80d70931 0x1b442fc86771311) (w 0x23241e845f9893e 0x231c26c467789b2 0x20a420188268da3 0x267645b84d89337)) (q (w 0x233e16a88cf07a1 0x8c24cfc48509b9 0x1b8435445a98b52 0x10a4370c64d0d53) (w 0x268614b84850402 0xea2310c5fb0c41 0x63c1fa83f306d2 0x269624484da9347))))) (q (q (q (q (w 0x1e224d3c4030929 0x63c1f749a9819a 0x17b42f580049357 0x17b62fe88e88bd7) (w 0x1afa2fec89b0931 0x9a41f648e992be 0x1afc24c495f84e2 0x26be0938164935b)) (q (w 0x26c64028403100d 0x26ce40c8403102d 0x1d2a4dac2bd05bd 0xbec32449b7890e) (w 0x15ca324c4dd05f7 0x17ec32749b9867a 0x19e62fd86788c9f 0x121421449bb85e2))) (q (q (w 0x17ee2fd866c937b 0x26d2336c97b043d 0xc144c2497b839a 0x195632a821e937f) (w 0x8c2356c6ad0871 0xd7411849c186ae 0x1c24383435d86de 0x15744e1c6dd0e0f)) (q (w 0x25c421249c589ba 0x271e242840309ba 0x21524e4c4030849 0x12ca4e5c8530baa) (w 0x12ce2d384cb0252 0x26422d3c6e70d45 0xcc17049cd852e 0x274612682e0939f)))) (q (q (q (w 0x1a9a4e9c0d105ad 0x3444d449d58e12 0x2fe05f82c69353 0x1d4a163c9870935) (w 0xac417249878912 0x276618289b493af 0x126a4edc30510e1 0x5f43c649dd87fe)) (q (w 0x15842df49df830a 0x278e25e849493c3 0x17962f385e50009 0x17f22f3c5f71359) (w 0x12fc24c45f7897e 0x192a4f2c79b135b 0x187e30f864b8e12 0x172a4f3c4bf09b1))) (q (q (w 0x17ec4e949e9874e 0x16a629285a893d7 0x27b60d081a513a5 0x12624f7c3ff0929) (w 0x3440c289f1933a 0x187638f861c93e7 0x172a4fac2c30681 0x227435f49f78b42)) (q (w 0x26643ce489d87ae 0x27ee1dc85d293f3 0x27f604282a50165 0x136a452c8a509b5) (w 0x35c2fb49ff82d6 0x280625f879a8bef 0x1a9c38486cf093d 0x2aa501c4250d4f))))))) (q (q (q (q (q (q (w 0x1ccc3224a0580d2 0x1ea2337c66f140f 0x26943a64a0981fa 0x12fc31589989417) (w 0x283e0c8811a941b 0x30424c4a1180e6 0x285602481129427 0x27a502c0831409)) (q (w 0x1dc08e427384e6 0xf5a50bc4a1064a 0xd8c4e04a19852a 0x93612683789383) (w 0xde62dd88ef0aa9 0x1b9250dc64f03f5 0xe342df4a1d8e66 0x288618882f6943f))) (q (q (w 0x288e16b856309d5 0x170a512c0570401 0x2702513c4fb0abe 0x28a61f983ef0542) (w 0xb7a515c0cd0f15 0x15ac516c5af09e6 0xb7a517c5950ace 0x92c2d7856d048e)) (q (w 0x28ce04b80b09463 0x1cc251ac5390b75 0x23bc2ad4731943a 0x28de38f8736943b) (w 0x9ac1e082250555 0xe741d182309473 0x9bc12482ac9477 0x276251ec3f307de)))) (q (q (q (w 0x126a4e7c2bd139e 0x21744e04a3f8806 0xda41184a4186ce 0xffc27a4a4386b2) (w 0x234646887a8948b 0x2342523c97d1061 0x74c16f48d181e2 0x1bc2524c225057e)) (q (w 0x11417c4a4b8e5e 0x150c2a288f8808b 0x293e47884fa949b 0x1c12528c87d084d) (w 0x13f437985550e3e 0x21de43b855494a7 0xfcc1fa83a31485 0x295e49b84e894ab))) (q (q (w 0x1bca52cc5270b5d 0x1c2437a4a37946e 0x1afe52586be8deb 0x292e20f89b10935) (w 0x258a377ca070ddd 0x1c243744a0780de 0x46c01581168dd3 0xb8419c824c8057)) (q (w 0x394173424d85c6 0x297613483f294b7 0x297e1b189c10752 0xfbc1fa82a70751) (w 0xa8404b827c94c3 0xd8c4e08a5f0752 0x15b4170427d94c2 0x12d406085b114bf))))) (q (q (q (q (w 0x13ba531c4950936 0xb840d8856d14b2 0xe741184a5985ce 0x299e093834094cb) (w 0x29a62bc83a705e9 0x15f44a2c9450931 0x29b60e6885094d7 0x249a537c5af10b9)) (q (w 0xb9c15f892784d6 0xb7a538c3f505c2 0x15bc1714a738ade 0xcee19d80048adf) (w 0x29761d18a5d05e9 0xf0253ac0930161 0xedc1d84a778672 0x172c13a82f48763))) (q (q (w 0x29e62bc85a1076e 0xaf4438827105f1 0x235e46b85c084e3 0x8c253dc53907a6) (w 0x159c2d28a7d84e2 0x2a0626f84fc94ff 0x29de438827114ed 0x15f24e8c9d105c5)) (q (w 0xa5c53d4a838e36 0x29ee1c68a7a950b 0x754543c37b05e5 0x1a5a545c5c11513) (w 0x9a417946978d32 0x2a3e1d88870951b 0x2a4620a84df09fd 0x2a4e29385970b65)))) (q (q (q (w 0xb8413885f514ed 0x15e45474a77857a 0x2a5614c873e951f 0x2a5e1d3857910e1) (w 0x11da54cc503104d 0x29e44be44778132 0xa643ae4a9b857a 0x10402180a8953b)) (q (w 0x2a8605e8572953f 0x1702523c82d148d 0x1c7c3794a37946e 0xdac1ad82308de7) (w 0x2a8c13789f69547 0xe8c54683f2954b 0x2a9e1d282f2951b 0x250a319c6990c65))) (q (q (w 0x104421b4aa9871a 0x10e44c1869c9557 0xaf4459469d8816 0x1edc07e88209307) (w 0x8c41d985cc955b 0x147c2d74aaf8b52 0xfbc1708a710ada 0x159c2e84a7186ce)) (q (w 0x100c42945cf8b9e 0x93c0e945d19092 0x10c13940318062 0xc60d4803084e7) (w 0x10722a4c5210a91 0xff427043f987f2 0x12461fd8490883b 0x7ba1fbc3f7081d)))))) (q (q (q (q (q (w 0x6ac0f641ef8356 0x103e28f853483db 0x7420e9c1a903a5 0x15dc4ed41d18352) (w 0x2fe19f80be89c3 0x260a19fc2ff152d 0x6a449345358606 0x21e60728878924f)) (q (w 0x78a296c5170a59 0x69415d41e38346 0x21d60d488748577 0x70a0e0c1a10381) (w 0xc144e741c38342 0x276e2bb8a20939f 0x28c2502c1971409 0x3d44684a2186e2))) (q (q (w 0x8b61168a4891a3 0x2a92518c19514c1 0x14645264a4987c6 0x9f60ca827c949b) (w 0x17d2489c1a91225 0x68444045f584e2 0x17c62f880049103 0x122f4c5e90009)) (q (w 0x194410f40058bde 0x1946329821e8bdf 0x91210fc657043d 0x197c12246538cba) (w 0xaee33082ba848b 0x10e219bc67b066d 0x1abc21c46578d56 0x197e35884388cbb)))) (q (q (q (w 0x115a21cc6b30871 0x1adc23644578d6a 0x19ee35d846c8cc3 0x1592236c6b908d9) (w 0x1c4c2b246ab8e22 0x159638a85648d5f 0x167a358c72d0b3d 0x1ccc317459f8e56)) (q (w 0xcde39983368c5f 0x194a330c7330cc1 0x1cbc22b46538e5e 0x1aae39786aa88af) (w 0x19ea122c7090489 0x1c7c357467b8e12 0x18b634c862c8d5f 0x1a22305c6990c15))) (q (q (w 0x1c9c2f746898e4e 0x19fe394867e8bdf 0x19422f4c7290bd1 0x1ca432b46518e52) (w 0x18fe38b863e8caf 0x87a002c6ff0009 0x1bfc32e421f8dfe 0x183e36a860e8cbb)) (q (w 0x17c231cc6d50c71 0x1b5432f45f18daa 0x1a2e346868a8cbf 0x190a314c68d0c51) (w 0x1a3430146438d1a 0x1a1e34686868c07 0x62346c8390031 0x1f2c00c43fb87f6))))) (q (q (q (q (w 0xff61fe80188d33 0x6221ec43d0031 0x20dc00c46b38fde 0x1ade41a80188d6b) (w 0x6235cc8250031 0x20fc00c46bb907a 0x1bfe40a80188dab 0x62384c7710031)) (q (w 0x1d4400c47119006 0x663c780188e27 0x112200bc0170891 0x4c224400d801a) (w 0x11263ed868c8027 0x2fa20ec1af0839 0x67c34c40bf835a 0x6be0d783fc8d1b))) (q (q (w 0x1aca1fec3071221 0x1f4c35a46998f7a 0x1ad63e786b68d67 0x1aea35bc7c90d71) (w 0x1f9c36a46b98fc6 0x1b563e286fe8d77 0x1c4237fc7670e11 0x1d1c38947098f82)) (q (w 0x663c280188e23 0x244a389c3db1491 0x6e451147158626 0x1c7638e83d68e2f) (w 0xb4a38fc1b909dd 0x19b2393c1b91232 0x6dc394c2b7056a 0x74a395c2db05aa)))) (q (q (q (w 0xb617189d1005a 0x1c9e49486e70e4d 0x3400980171075 0x2a2c540472d90b2) (w 0x9542d8472f8a72 0x241c16a4733881e 0x1d4615987478afe 0x1c723b8c3b11219)) (q (w 0x114c47c478f8696 0x13ac27685170472 0x1fbe20a88048f97 0x200e42a84031095) (w 0x205615e81c905c5 0xfee4a681e907f5 0x1272399c7330b59 0xfca03dc40900f6))) (q (q (w 0x2a8c389849d8756 0xa841538a648e27 0xfca412c3f507de 0x1c4c1f748358746) (w 0x20de0c2899e8e27 0xafc41cc03305bd 0x9ac118822d845a 0x29c41fa83ef1442)) (q (w 0xb9c0188152907b 0x2446242842a907f 0x125e25f80cd092d 0x103a489c64f0405) (w 0xb7c48cc45d04a2 0x159c2b585af0b62 0x267e45a849a929b 0x16d42d8824b1239)))))))) (q (q (q (q (q (q (q (w 0x7640ef866c923b 0x29262d085cc9447 0x20f2530c5370aa9 0x9440e9483d86ce) (w 0x15b416f82e10066 0xb82019c5b50b62 0x8c2116c2bf045a 0x13f2532c2a70542)) (q (w 0x2a2e26f853903ba 0x2a5e23f84830871 0x16ca05bc0b70241 0x21c172840f0ada) (w 0xc60a98031010a 0x299a090c1dd1501 0x14642aa4aa5857e 0x6840fd4ab18a2e))) (q (q (w 0x29943ad4ab38346 0x299255ac7df10b2 0x2ade3a6881d0f8a 0x1bf632f86fd0a59) (w 0x12dc4a588a709b1 0x2aee1d282f69573 0x136255ec4b70929 0x12d44a04abf896e)) (q (w 0x208c1d687a69583 0xe941d387b89587 0x11742074ac39586 0x12d45094ac58b5e) (w 0x2b2604c80ae958f 0xd4e1a9821f0d05 0x2b2e54b84b909b1 0x2b363a7818d0f19)))) (q (q (q (w 0x16c2567c5391501 0x5c35b4ad188ba 0x1572569c00d0026 0x2a4c2dd4ad589ce) (w 0x2ca56bc5531527 0x12f447c4ad98106 0x16fc26a853f0b36 0x1aea56dc94b0b82)) (q (w 0x2b76430800d0026 0x2b7e041806b0165 0x29d2570c5d71491 0x12d424c4ae380c6) (w 0x1a2c2cd839895cb 0x137c29c84fa95cf 0x2bae17f83ea95d3 0x1ac006848b0165))) (q (q (w 0x214054406b8106 0xe945754aed8126 0x2bbe24184dc95d7 0x1f421c8c3910b7d) (w 0x2bc60d081a709d6 0x1aaa579c55109b9 0x2b8c41d4af58572 0x97c2de4ae395be)) (q (w 0x97c2e045bd84ba 0x175c4694af784ba 0xb9415e832a95f3 0x94277432b85ce) (w 0xae41c782f089df 0xaf417f82e095f7 0x2bfe1dc8a4895fb 0x13aa4ebc1b113ad))))) (q (q (q (q (w 0x158c27f4b018a36 0x68c0d081fe9607 0x2c1e01f84fe960b 0x97e12f825b1501) (w 0x2c2602780cf0219 0x160c27586e90e41 0xd943cd4b0b89be 0xd9c57e4b0d86ce)) (q (w 0x2c1e01e8b06961f 0x26d2277c1bb09dd 0x219a588c2ff06ce 0x202589cb11067e) (w 0x16ea040c139089e 0x16fa09cc51d0a32 0x2c561c0844f8b36 0x2c1a58bc45509d1))) (q (q (w 0x149c2d64b1989be 0x136c23385ba9637 0x2c0628b8b00963b 0x1aca58fc02303fd) (w 0x2c8600680170026 0x2c8e0dd804f0405 0x187e086861f0405 0x2c961b387e31481)) (q (w 0x2b4a593c37b0b7d 0xe241ea4ad3905a 0x145c28d84e89653 0x2cb637a87209657) (w 0x1962116c22d0461 0x10aa597c2810516 0x2b8a4b8c4db12e2 0x25941004ae3831a)))) (q (q (q (w 0x25f41164b3187aa 0x235e46b83d4845b 0x2cce26384c50e59 0x48259ac5a50b65) (w 0x8e42754b37946e 0x26d44e781d29673 0xdcc3cb4b3b860a 0x2cfe33c86f8967b)) (q (w 0x2d0625f80cd13e1 0x2b722f6c5ed0c89 0x136256ec861002e 0x175446948c99192) (w 0x16c425a85f29687 0x12d426c4b458b42 0x28a413c89c0968f 0x9f60ca8a3104fa))) (q (q (w 0x21824e0c48712e1 0xb7a514c5250b92 0x28a25a4c1ad0352 0x5140754a298a42) (w 0x43443784da828b 0x1e141b28b489697 0x1076291841c969b 0x3aa598c1dd1661)) (q (w 0x2d3e4df89b506e6 0x152241cc83905c1 0x2b445a1427984f2 0x2d4636f84d895a3) (w 0x12d425f891b0f15 0x136445385ba96a7 0xc1454d8b3a914f 0x16bc12889d896ab)))))) (q (q (q (q (q (w 0x17542d08a9b16aa 0xe3446b4b55860a 0xa1e1438b2896af 0x2ca637586c50929) (w 0x2d661c181e105e1 0x2d6e233846509f5 0x20c35b4b5d89b6 0x2d7e05880b30126)) (q (w 0x2ba5b0c141015d 0xbd2014c0b10052 0x22d45414b6383ca 0x2d9636f87229507) (w 0x4025b3c36705c1 0x279a30ac0050c2a 0x7541794b698302 0x2db607282e096d7))) (q (q (w 0x4725b7c5490b95 0x19c34c4b7180e6 0x281c08b811b01ba 0x1bc073811c96e7) (w 0x2dde2bc89f696eb 0x29aa5bcc4910ae5 0x1c4a5bdc5b3096a 0x1702389c3a70af2)) (q (w 0x3943c34b7d8e76 0x2e061b2878696ff 0x136a4a8c5d912a1 0x15f25c1c57d16ca) (w 0x175c3894b8596ca 0x2e1e2eb89f68e27 0x16525c1c4851705 0x12fc4f84b898bb6)))) (q (q (q (w 0x2e3643d886a9717 0x2dce5b981970e91 0x2e3e25f818113e1 0x2e4614d84891389) (w 0x283a5c9c2c10d31 0xe344764a0f80be 0x2e5e5c289e6972b 0x1a6e2f2869b0815)) (q (w 0x2ca5cccb0f0ff5 0x166c47c4b9b810a 0x17042df84690a82 0x2e7643d8887093e) (w 0x2c21b4c36907d5 0xfba5cfc09708f2 0x12d44f84ba1875a 0x2e960c08a0c9747))) (q (q (w 0x21ac29c898d16f9 0x2e9e0bc84da96fb 0x2ea607180690225 0x15225d5c0e10d31) (w 0x2e1c5248a7908e6 0x15225d6c579074e 0x29944d14baf84ea 0x3cc19d435986b2)) (q (w 0x19825d8c43901de 0x21ec29f841308d6 0x22be45784fa8cc3 0x2ece0cd8a6507e9) (w 0x14e451a88ef0aa5 0xd661ac8a3091df 0x24e2518c5751491 0xfaa5dac4df0806))))) (q (q (q (q (w 0x29f25dbc19514ca 0x16d42b385a504a2 0x249a53ec9b50b62 0x10a2493c9b5073a) (w 0x295c24d4bb98d42 0x25ee1b7897a9777 0x13aa5dec29b0ab5 0x3a45d54bbf89be)) (q (w 0x68c0d282f09757 0x258e03689629783 0xb525e1c6d716d1 0x2f1e4cc8bc5925e) (w 0x2f262e7827b02cd 0x16025e5c1771349 0x1b2438c4bcd8e32 0x72c1734bcf8b02))) (q (q (w 0x35c16a4bd18632 0x2f561b685b497a7 0x175c2d0836d0b61 0x72c18982e697af) (w 0x16841b585ae97b3 0x286c3764bdb8a62 0x2f7e2fd86ec97bb 0xb824acc19112b1)) (q (w 0xc5c1704be1863a 0x644038811297c7 0x28c62ea8a3097cb 0x45a5f3c6470405) (w 0xf525f4c3230332 0x1b243724beb82f2 0x172413c85cc97db 0x7744b542798aea)))) (q (q (q (w 0x1bdc4c6886a92d7 0x2fc625f84dc97df 0x13625f9c3a907d5 0xacc3554bf582d6) (w 0x45418a80ec97ef 0x2f1424d40ed8236 0x2fee1c383ce97f3 0x156a5fec6f515d1)) (q (w 0x1c1c2ac4bff852e 0xb603b802c8ab3 0x46a600c1d50401 0x14e446b4c0380ce) (w 0x301e2ea8594980b 0x2c6a5fecbfd0d9d 0x15f258dc4e9096a 0x37c1714b2d965a))) (q (q (w 0x1dc08d4c098396 0xb601681189817 0xbf24fdc57913f5 0xb82606c5790772) (w 0x72c4c24c0f8602 0x3d444549858602 0xecc5524c119026 0xdf405a866c954b)) (q (w 0xb7a609c2f116b2 0x238a60ac1cb057e 0x5bc4ce48e3853a 0x109a60bc4bf1332) (w 0x7d6548841503ea 0x11da60cc3730f19 0x6144b344778916 0x8c41b08b3492cf))))))) (q (q (q (q (q (q (w 0x32406c833a966b 0x4c00b86fe9837 0x2dda60ec779001a 0xce41184b778762) (w 0x1ca639482d48673 0x44c08b80730945 0xadc0138614983f 0x124c16a82db0566)) (q (w 0x196407f85f08c2b 0x9ec23a85489843 0x29762b68a5c88eb 0x308e4ae866f1565) (w 0x30963f285d50fc1 0x1284613c0f50ec9 0x13fc3778ab29853 0x69c0d18415052e))) (q (q (w 0xa740fc87ba9857 0x44c13f8a430092 0x68c19189a307de 0x62c0d087d7033e) (w 0x30be32f859e985b 0x135425e8c31896e 0x265c24f8413090a 0x1f5410d8c2d0f8e)) (q (w 0x1e0c06887650182 0x2f041bd81a301ae 0x30ce2ed87e0985b 0x10aa61acb8d0dad) (w 0x2f943dd8b050dc2 0x61c08987450092 0x136c3cf849302d6 0x121461a8ba709aa)))) (q (q (q (w 0x1f1c2c984a10f9a 0x27fa2c9c0c11866 0x12140608117186a 0x1f0c14b8c2293ff) (w 0x27fc19283110f76 0x27fe3e381a50346 0xf54024816b0229 0x21fc325868f03f2)) (q (w 0xa5c4ae83870cea 0xc9418887bb0f86 0x2c160d081a50346 0xe3414d89211349) (w 0x62c0cb879f0e8a 0xbec5b4492182d6 0x248414b878303f2 0x27fc3e680770f76))) (q (q (w 0x12408b81a10346 0x3043e38b050232 0x1d1403887ba83f3 0x7e2490c29b052e) (w 0x7e66128c330b26 0xa5c1ea89651565 0x48c05081588b27 0x189c3a28aa9071a)) (q (w 0x197c32e81970b3e 0x2afc232844d0f06 0x127c5d384d913ce 0x18cc355887b0dbe) (w 0x1c9438d87190e46 0x69c00181a50b02 0x16fa001c7d50436 0x16cc2cb86af0e6e))))) (q (q (q (q (w 0x263c1b98b4f04a2 0x12d43c187e1132a 0x1f1c0c289f11682 0x17d41d282310182) (w 0x9c43cf837b075e 0x67c0d280f109c2 0xc142bb81a70fae 0x15dc13840a18206)) (q (w 0x7145aa444d860a 0x11344be82df0762 0xc1415e819f0fae 0xcf619e8aa08c4f) (w 0x7a4118868d083a 0xaf43eb819f038a 0x2843b2465d8aee 0x1f9434680df0143))) (q (q (w 0x25f44e782e10c4e 0xaf40cf87d7089a 0x43c0a246af860a 0x176c5c483f514fa) (w 0x273c2bb87d7033e 0x259618282bd05c2 0x1f1c0608b8f0f05 0x91c357800f12ca)) (q (w 0x15dc17c865d045a 0x25f417089cf05be 0xaf40cf87d7089a 0x394050422d860a) (w 0xb8431387e5045a 0x67c3eb844d12fa 0x2d5a050c305057a 0x3943b281710a72)))) (q (q (q (w 0x1f941d7879f05c2 0xe743e382970762 0x72c3dd81cd0462 0x1f5c226897d05be) (w 0xc1405082bd033e 0x1e0c0b6859282e3 0xe743cf87c702e2 0x72c11887bb075e)) (q (w 0x25f416f80a1039a 0x1f5c0cf837b089a 0x2862708305057a 0x2b20b6c3a316c5) (w 0x13fa056c0b10286 0x50e0d381a3082a 0x1f820b8c37b13b5 0x14e427e40a18142))) (q (q (w 0x91e0d381a3045b 0xbd2226c9d1151d 0xb8c4e882050762 0x15e415e87d7033e) (w 0x252411645938602 0x68c313c57d0e32 0x29a432ec7e5034e 0xc043f08b11040a)) (q (w 0x1abe05087dd057a 0x20dc1b984bf0f05 0x141c0e587cd05be 0x24341bd894292cb) (w 0x2bc43f284fd0a9a 0x252436f8965048e 0x1c6c38c87230dce 0x69c0d181850b0e)))))) (q (q (q (q (q (w 0x1f1c18087e1057a 0x161e05087dd0d5e 0x39c34681e905f1 0xaf42bc859301be) (w 0x189c3f245938602 0x68c2c387650b26 0x161e05087dd034e 0x2eb22c9c2971565)) (q (w 0x2acc14b87c70bae 0xaf42c287250c9e 0x1f742c387bb0fc2 0x193c2c946af8142) (w 0x1f1c2c289658e4a 0x1eec35782ff13ff 0x197405087dd0b0e 0x2aca050c0a10fba))) (q (q (w 0x39c40a45878532 0x39c346465d8602 0x1044023468d81be 0x205629384ea8d5f) (w 0x30407289ad0f05 0x1f742c2871b116a 0x2a865a385b294fb 0x2722554c0530219)) (q (w 0x105424286f70d52 0x14143e687d11522 0x1bda582c1a30a12 0x10540a1896992d2) (w 0x28407a87c29683 0x64c07e879e969f 0x2843e1836707ea 0xa5c3e34bad84fe)))) (q (q (q (w 0x19d43258ab3175a 0x1d9418e8b050f76 0x30ac3e64bad969e 0x15d42ca8c291847) (w 0x6940d1895d0fca 0x30a60c983ee984b 0x1e7c61287c706ce 0x2eb45e080fd06f6)) (q (w 0x2843e18b050f76 0x2d3e5a78765063a 0xfd41f78a210751 0xd9c3eb819f0326) (w 0x28461387c2975b 0xc544ff87ba9857 0x2d3c3ee8c2b0632 0x6940d1895c93ff))) (q (q (w 0x2d3c2c087dc9857 0x1f1c1b383ec9867 0x27fc559859304fe 0x19e45e0837b0c9e) (w 0x2843e18c330e4a 0x1f1c5d6879e986f 0x2843e18c2b072a 0x2bcc38e439593fe)) (q (w 0x12d43e387830302 0x16b41a1836706e6 0x684275852711a6 0x1b7c38d86e7034e) (w 0xe543f285a10e46 0x19e405087c31782 0x2d3c3ee8c330e4a 0x79c3468be495e7))))) (q (q (q (q (w 0x248414d82150e8a 0x1e0c0c0871d04fe 0x67c1a1897d06e6 0x1f440e589ff0fae) (w 0x1e7c61b87bb15e6 0x1c9433c8bc1070a 0x1f0c5a787dd1866 0x2b1c2d8468d8142)) (q (w 0x1c6c45a868d17a2 0x1f942d08c370f76 0x2843e18bc1072a 0x1f4461987250cf2) (w 0x3054471439595e6 0xe543e3836707da 0x30dc3dd8af30fa2 0x1c9433c8bc106f6))) (q (q (w 0x1f0c3eb819f1866 0x1f0c61389ff0142 0x175453e43958142 0xd0c2d9468d872a) (w 0x1c7425a85270fa3 0x12240c384dd0aba 0x1a345f249218536 0x1e7c32785930f76)) (q (w 0x1c9433c8bc1070a 0x1c8438389210e8a 0x1f0c2be87230dbe 0x1f1c2ea87dd0142) (w 0x309c1ca85a10bae 0x309a346c0a10f86 0x164c3dd868d0632 0x1f742be87250c9e)))) (q (q (q (w 0x1f0c2eb85d50f8e 0x1f72346c3950142 0x69c0d185db0c4e 0x19d437a822c8c4f) (w 0x69c0d281a312ba 0x1352116c6270f8e 0x1f92313c5b3096a 0x2843e1868d045a)) (q (w 0x28dc27e40a1872a 0xe5618c8be4845b 0x3052346c19317e5 0x13521abc31306ae) (w 0x2843f047458842 0x257603281128143 0x1f924ffcb2d0285 0x27b251bc575048e))) (q (q (w 0x242605087bf1212 0x241e2c0890705ad 0x27fc3e680770225 0x44c03b84a293ff) (w 0x27fc3ee4a7d822e 0x68c02481fe93ff 0x1c9432781130342 0x1f744ff87bb0b02)) (q (w 0xc244b287c693ff 0x24243b289ff0b02 0x62426d49658fba 0xe6c2cc8a970b0e) (w 0x1a1434386890c72 0xf1407e83510cfa 0x25943e183271782 0x86c10c82170f76))))))))) (q (q (q (q (q (q (q (q (w 0x193c0d3870f0faa 0x17ec16987230dbe 0x27fc0d085810e4a 0x1d9405087bf1332) (w 0x69443f87dd1212 0x12f423f8c2e842f 0x86c26c84db0956 0x12f457742198faa)) (q (w 0x265c1e482188437 0xc7c3e187c71782 0x1b7c1698217061a 0x160439287230bf6) (w 0x21fc0d081a313fe 0x1d940d381a50e1e 0x2843df87dd1212 0x1f1c001879e842f))) (q (q (w 0xe0b581990316 0x1efc0d081a5120d 0xc10b80c10142 0x24243b289990f06) (w 0x2f343ee80a10f7e 0xd0c1f640038fba 0x1f745418002842f 0x19ac36289988007)) (q (w 0xdb43c180d705b2 0x1efc0d081a50686 0x1bc412342198142 0x165c2d086ab0fca) (w 0x269a16cc1a7034a 0x2f7c4f6439b926e 0x1284281876515e2 0x2843df8b410f9a)))) (q (q (q (w 0x1f8418585771712 0xb642d785270006 0xb5a10cc7e10432 0x263436f879f185a) (w 0x19e432785fb0d56 0x1be437886f701fa 0x69c0d081a50286 0x50e00180a10f7e)) (q (w 0xb4c1bd827f042d 0x193c2fd8bc11566 0x1efc0d081a50cf2 0xeac55142178142) (w 0x1f9429b85af13ee 0x91c27e8a370a4e 0x85c37686f915e2 0x1f3428485030f76))) (q (q (w 0x67c0d182d90286 0x1f8400181a70fae 0x1f0c07a87650646 0x265a0a1c0030432) (w 0x168435587e50ce2 0x69c0d281a30b2e 0x16c20cfc0a10f7e 0x2f041a183c9168e)) (q (w 0x24a443f86df05a6 0x164c32386450c9a 0x6840d283250f76 0x67c07a87650006) (w 0x2843df81430f8e 0x192c2c9419f8fc2 0x1f1c0018c250cea 0x1eea0cfc19f0286))))) (q (q (q (q (w 0xc0cf81a3960a 0x16542508c22833f 0x24a44f687650622 0x1eec14b8ab30c8e) (w 0x67c3e18577160a 0x2843df81430f8e 0x7e43b241438006 0x6840d289ed05ae)) (q (w 0x2aca050c0a10f7e 0xa5c05086690c96 0x1f842ed87c70346 0x30a2001c0030286) (w 0xa7c51940a1863e 0x67e2cc86aa8287 0x127a0d0c18509b1 0xb0c53341a388ca))) (q (q (w 0x69e4978498834b 0x2f6a0fcc3231711 0x15d460342178bae 0x91e18c8c088433) (w 0x2b4216cc30d12b9 0x5d414345878b42 0x164e2eb8714850f 0x2d5a31cc5170df9)) (q (w 0x35403d468782f2 0x125e0be849680f7 0x2d12344c18d16bd 0xb0412346fd8baa) (w 0x161e2ea8586848f 0x242a330c47d0cc1 0x71458847158372 0x1c00781448ecb)))) (q (q (q (w 0x12dc25e8438800f 0x1e0e26f898a828b 0xcbc05a8b070cd9 0x7ec16b82d304ba) (w 0x19e432785fb1312 0x19b600181dd0566 0x19b40fd823705a5 0x774159864f0bf6)) (q (w 0x99c2f681fa8cdb 0x17b609081dd04be 0x9458380b50be1 0x24a437382d709da) (w 0x6e426f82b30c8e 0x7416b479f8006 0x19b615985fb0cda 0x19b4376854d09d5))) (q (q (w 0x1e7c0ff81fb0cdb 0x17b426f81dd0cb2 0x48428c81b90566 0x146433645ed8006) (w 0x7740ff81fb0242 0x6fc16b466d89be 0x1a6e001869a8f3f 0xd0c24c892f05b5)) (q (w 0x1eee2d685af096a 0x1efe2d184c51235 0x13b23e1c6bf1521 0x25244ea86e903ea) (w 0x137c4d386bd0d86 0x1f1e18288fa83eb 0x13ea3e6c57915fd 0x1f5626f84fb882a)))))) (q (q (q (q (q (w 0x15ca3ebc84f1641 0x2f523eec5a10af2 0x158c16b47e18bae 0x241e18c8b6c8fcb) (w 0x24262be8b6509b9 0x127c077841912f1 0x62c09649658006 0x36a4bcc16702d2)) (q (w 0x183600185e50c1a 0x127a4c5c31914f9 0x8d40e149ed8826 0x27fe0f382148387) (w 0x4c00680170e21 0x17544ba4a338eb2 0x3e407f860c946f 0xc1c1794a6781ea))) (q (q (w 0x1b9c38b4a83874a 0x1c9438d8ab38bf6 0x18e2563c0d10b06 0x2b462a9855b0472) (w 0x303a577c8a91469 0x94c19c4af1857a 0x239c0a6814f04ee 0x28742e0433982ca)) (q (w 0x114c29588f8943b 0x2bce00184ed09d6 0x293257fc5990b75 0xc56d4a4d8006) (w 0x1cae001872a95b7 0x1f2a511c0031445 0xc2f247cb8006 0x1600180048bcb)))) (q (q (q (w 0xcea2f4c0030bd1 0xc2f5433b8006 0x17c600185f08bd7 0x196a32cc0030cb1) (w 0xc32a465b8006 0x17be00185ee8cab 0x87a328c0030ca1 0xc47c421f8006)) (q (w 0x2c160018b2e91f3 0x2e721a9c00306a5 0xc5d84b218006 0x2cbe0018c12965b) (w 0x1ca230ac0030c29 0xc60d47298006 0xe0018c209683 0x27c25a2c0dd1075))) (q (q (w 0x38c41d4b47828a 0x5e44674b4f81ba 0xcea5abc38d13c2 0x4c406281590076) (w 0xec0ac40c581a6 0x3140648b410246 0x86c23384390c52 0x18bc28c84d909b6)) (q (w 0x5e434a86df0d1e 0x16fc2cd894b0b82 0xe340bc83d1071a 0x17c432c403b96ae) (w 0x17c432081e2818b 0x23e2069c0b5160e 0x34446741318522 0x190603882148523))))) (q (q (q (q (w 0x233e42484870eb9 0x2d5e2838485108d 0x1dc10a81d5159d 0x1cf434b83d0959f) (w 0xee0bc838d0076 0x159c2b681e505f1 0x8c259ac5b3166a 0x15b42d282f903ca)) (q (w 0x14e41164b5f8ace 0x17942ff4b6589be 0x6e402dc05b16db 0x18f25cec2d70f3e) (w 0x46a5d6c1c10be2 0x2f060cb8bb180e2 0x12625e6c4850ab5 0x2f5645a86ab1862))) (q (q (w 0x46a5edc4b713e1 0x2f7e4b1883b00ca 0x11945f9c33b0871 0x9420380b5007e) (w 0x126424a849f09aa 0x1cec45a86cd0dbe 0x3072603c7350e6e 0x246c604c4c7098a)) (q (w 0xf5c1be8b04981f 0x104c2124c1387a2 0x11cc60e4c1588f6 0x175c5c38a49095a) (w 0xd9c57c889f08ba 0x120c242869c9837 0x21ec484849510da 0x354271816b116a)))) (q (q (q (w 0x103c1f8871b0e32 0x884137857d14d6 0x307425487770a92 0x12d41b38c0f0ec2) (w 0x66c1f84c0f88ba 0x1554360827f152a 0x1c84060870705c2 0xf14264857d14d6)) (q (w 0x158c27e419b896a 0x11741b3819a952b 0x303c221856b0a4e 0x2be42d085d70a6e) (w 0x15d43bd889f06ce 0x3f43b1419b9836 0x12b460e84cd181f 0x15e43b6819b0b9e))) (q (q (w 0x227c22e85d71836 0x1db20cdc36715f2 0xeb43b183a701fa 0x1df20cdc19b15f3) (w 0xb5a60dc4b50b66 0x15b42d64c218372 0x95c12a81529847 0x3096181827084ab)) (q (w 0xb4c16a80231759 0x23762f488dc975b 0x8a6110822906ed 0x18321bbc3011369) (w 0x7944c94c27816a 0x15dc17982f71327 0x264c3b84c29861e 0xd2c5e9499385e6))))))) (q (q (q (q (q (q (w 0x30ae2008bf297a7 0xfdc01780350239 0x147c2928a6e805f 0xf6e1ed83df023b) (w 0x30406881170ef1 0x12d42da885c985b 0x147c29285ae985f 0x30be28f8c2e9863)) (q (w 0x1c92619c0e50ef1 0x20e250dc5831436 0x7744c44c378ad6 0x30ee0688a6a9873) (w 0x289651285031089 0x80c21581b11489 0x1c94391864f0d52 0x10ae291851f0b06))) (q (q (w 0x202a1f0c3e10239 0x251c0608c2d05ce 0xffc2bd85110862 0x163c0178778948b) (w 0x291442c8a250a06 0x11040fd81b109ea 0xbe3fb85230a3e 0x2172512c5d710b9)) (q (w 0xbcc40e4a458bb6 0xbc0ea81dd185b 0x1fdc42783db04fe 0xbe1f483e707c6) (w 0x1c842c28a4510b1 0x16b2017c02f0c96 0x2174618836d0992 0x147c22384410a4a)))) (q (q (q (w 0x1104264402f805e 0x149428f85ad088e 0x15d42e543e986da 0x30f261fc861187b) (w 0x2c9416f4c3d8bb2 0x6c40dc880b062a 0x1de4115827f1436 0x15e440e81dd01ea)) (q (w 0x21643fb85cb0ad6 0x149429083db187a 0x802620ca25005e 0xf9c1f04c4383ba) (w 0xe3c12185ec87c3 0x24a41598c3905a6 0x13ac322894910fe 0x137c0dc86470dce))) (q (q (w 0x31162ed8c3087cf 0x7d25eecbdd09d5 0x2c946184c478806 0x3126522822b10ba) (w 0x17ac32a859b15e9 0x2a0427f85450836 0x6ec0da894901f2 0x160c50d871b0e32)) (q (w 0x2bd626f851503ba 0x30da625cb1110b9 0xbdc62581d3164a 0x9fc57a881d057a) (w 0x138c1ed822b044e 0x310443087f7005e 0x20720e9cc4910b2 0x2dac0fd4af581ea))))) (q (q (q (q (w 0x9fc2c187250c9e 0x1fdc01781b907b6 0x132261bc1d31016 0x31146118c4986da) (w 0x15dc17b8a4510ba 0x111c2208c3710b2 0x7ea522c3db0a3e 0x20740ee8c2387ce)) (q (w 0x74c40581b9148a 0x21843fb802f04fe 0x1e5a017c3e11882 0x1d42065c7470196) (w 0x74e1b6879701ae 0x15e42d7881d0686 0x216428f85d7170e 0x149429083db187a))) (q (q (w 0x175c61843db90ba 0xf86115885d164a 0x156a1edc3db1016 0x1c8438387478912) (w 0xaa4519827f0afe 0x14e42208447088a 0xbe1ed8861005e 0xf6e2ed83e91889)) (q (w 0xbe42e802f10b2 0xb6a1f4c4150849 0x2172519c69d004e 0x19941694a45988a) (w 0x6e415982030ccb 0x111c57a8c1c986f 0x2dea61ec441088a 0x30725bdc51f0a4a)))) (q (q (q (w 0x1104222844701ea 0x13d401a83f69883 0x148c28f844105ce 0x31160718112806b) (w 0x112248ac9150891 0x25e2625c0df01ce 0x4b2007c00f0086 0x16ca626c0e501be)) (q (w 0x1104292885d0992 0x1eca627c51f088e 0x472628c3d502f2 0x89c155411d8686) (w 0xbc2629c22b005e 0x1c6433c888713c2 0x30cc3cb4c558e4a 0x315e44388ec9867))) (q (q (w 0x20b262cc30d05e5 0x9fc1eb802f030a 0x2cba62dc02f105a 0x6f40df80ff05de) (w 0x14541e782d305aa 0xbc41682b304fe 0x9406485ea98bb 0x12d407f8a6b092a)) (q (w 0xd1432a885d0b66 0x149462e83430692 0x17ec34b851f0a2a 0xacc5ac871b116a) (w 0x1c9433c802f105a 0x251625b894498bb 0x317e2f580d90f3d 0x3e41598b590caa)))))) (q (q (q (q (q (w 0x145462c881d1632 0x317a58cc02f105a 0x2d6407f865501f2 0x2c641dc881d0566) (w 0x1de43d98c5710c2 0x6140bc8349068a 0x9fc28a83d5079e 0x1c942fd86790d2e)) (q (w 0x20b42c087191292 0x90c2754b19805e 0x6e46114c5f8476 0xadc5114c2383ba) (w 0x6dc1014c61856a 0xdec1dc8c5098c7 0x3146017882d04fe 0x13425b6cb6d00b1))) (q (q (w 0x2d0c42e4c658772 0x6141ea4c678686 0x89c0f882aa98d3 0x202a635c02f0456) (w 0x83c5f28b1901ca 0x31441de8227055e 0x6143bc822b045e 0x1a5c1ea81810f2e)) (q (w 0x141c427857f0e4a 0x9fc1bd8c6b0fee 0x30ca58cc02f105a 0x1c7462d8c338302) (w 0x202c16f82e30686 0x15ac2bc881d18ba 0x2c6439285cb0d2e 0x1494283884f0afe)))) (q (q (q (w 0x83c105827f0a42 0xbc4168c6b0fee 0x16145c687189633 0x2c6658c884518a3) (w 0x44c50280dd0891 0x6140c087790f2e 0x1ecc0af83f9008e 0x844416816b02f2)) (q (w 0x15d42e485cb041e 0xbc15785210a4a 0x110424782270456 0x1fdc58c88590a12) (w 0x23321fcc44518d6 0xdec24283f918ce 0x14242ba88450b96 0x31ac3fb8b1910b2))) (q (q (w 0x9fc28f85210a4a 0x21721fcc02f105a 0x250c42c45c98baa 0xfe4416827f0b92) (w 0x3745f24a05805e 0x5842e288e69633 0x24c0558113027a 0x11240718be498b7)) (q (w 0x46c4348b1918b6 0x1de43d987971633 0x5ac0c281790302 0x317641684450882) (w 0x83c22284411631 0xabc0cb82ab0422 0x89c115802f07f2 0x1ecc1c28c2c9633))))) (q (q (q (q (w 0x28141bd882d1632 0xaac108820f18ba 0xfe4113822b055e 0x2a1c5024385805e) (w 0xaac108820f18ba 0xfe4113822b055e 0xe143bc8af5005e 0x202c1a18034870b)) (q (w 0x2164285878f0e3a 0x3174105882d04fe 0xabc1558211041e 0xbc1fc82270456) (w 0xfe42e483850f2e 0xd0c36f8aa0806b 0x178c2bf871d0e46 0x317401a850910b2))) (q (q (w 0xabc1558211041e 0x8ac292822707f2 0xbc416827f0a3e 0x82e58182f0806b) (w 0x8464e4854b0fa9 0x13ec4a487011799 0x137c284884504fe 0x314c29c8505109e)) (q (w 0xb7a157c03510c2 0xd0c53743858ad6 0x142e51181fa87f3 0xaac1078a8718ad) (w 0x8ac113857f0e32 0x218401782af10b2 0x315c38c420f806a 0x218415788590b0a)))) (q (q (q (w 0x83c40e8387006a 0xbc416803510c2 0x89c10382aa806b 0xbe01a802f0456) (w 0x136201ac53d11f1 0x3044f8420f828a 0x15fe0c28c32855f 0x2a02502cb8d0d79)) (q (w 0x24fa537c9910dde 0x31942e54a8781a2 0xe1c61f4a299452 0x2c0e290852506f6) (w 0x157c58cc94909f5 0x121426d8aef0dae 0x26945ce4aef8a72 0x18842fd86df021a))) (q (q (w 0x1cbc2b086f90dee 0x10244b24b9d946a 0x30ce25e849b185b 0x1cdc60388b50d9a) (w 0x2bbc28a8b9d0e6a 0x34407780f317b6 0x1b8c2b089ea973b 0x217261fc4d9114e)) (q (w 0x10544e443db87b6 0x14244228505109e 0x121426a86db0d4a 0x16b425a8509108a) (w 0x1352629c5250a3e 0x314c42e4c57890a 0x23c647884fa98a7 0x317627485a70849)))))))) (q (q (q (q (q (q (q (w 0x314c2c7821910b9 0x2ec43ac4c658fee 0x5ac0c281870ef2 0x21141ed882d15de) (w 0x1fdc629858f0a12 0x30f25d8cc6510c2 0x86426884a10772 0x14842ba82790b96)) (q (w 0x314e2928447088a 0x614632c8c907ad 0x20745818b3698cf 0x1de425085950aee) (w 0x314c430853918ce 0x30c42d68343096a 0x2ec414b851f0a4a 0x140c42783db105a))) (q (q (w 0x1cc08d4b0390ba 0x314e0b581870eb2 0x202a2e4c5c91605 0x20741bd84e1173a) (w 0xa5c0c280f511ae 0x213c1ed882d1762 0x20725cec5390a06 0x25244438a8b0e5e)) (q (w 0x7b2633c4d90dae 0x1ecc40e82f3001e 0x2a1453d837b070e 0x319c25a85b30686) (w 0x133c5ce877918a6 0x163c2e488610bbe 0x8bc11585251606 0x7c428f8447088a)))) (q (q (q (w 0xf6c4168bb1052e 0x248a2e4c503109e 0x15d42ea89f706f6 0x2ec414b852110ba) (w 0x211424283db105a 0x52405749238b92 0x28dc46985ad02be 0x148429285d513ee)) (q (w 0x21742ba802f0a3e 0x6043ac87b30f2e 0x20b40b5818702f2 0x1114220848f07b6) (w 0x23e20afc9230b92 0x1c02491c52b0a52 0x14e45e68a7b971a 0x17244228bb1052e))) (q (q (w 0x57c43083db105a 0xf6e4a48a8a82bf 0x10542e4c96d1469 0x2a160c2867692db) (w 0x21842e583d91489 0x14940af85910b1a 0xdec54243d98a42 0x20b4290858d0b96)) (q (w 0x2184469834307b2 0x149428f85ad096a 0x291642e815f0b22 0xf3c347887f1871) (w 0x47614b811d150b 0xc7440e87f71016 0x29143bc8311064a 0x172c1bd83d9105a))))) (q (q (q (q (w 0x1644290852510c2 0x2cc21ecc15f0b1a 0xc2c57a458d870e 0xa42522c77902be) (w 0x202c1c382b3030a 0xf64187831b103a 0xd0c522882d0ef2 0xa460af85911862)) (q (w 0x20741828a871015 0xf5c34789491516 0xd0c3bc83d9030a 0xa5c0af85911862) (w 0x291441682910fee 0x20dc4e18bcc950f 0x213c28188450a72 0xa443fb8297150e))) (q (q (w 0x147c29285ad096a 0x1de41ec815f0b22 0xa4642e8a45105a 0x1fdc40583870239) (w 0xc9418e882d103a 0xf6414883230622 0x32a08ec15f0b22 0x47442c834306da)) (q (w 0x14942bc89e88197 0x13e4100415f8a42 0x6ec20484ec8523 0x20de25a85ac87b3) (w 0x145435680f30bd5 0xd2c3cb49e981de 0x2a1e57285ac948b 0x2a5a572c10b0405)))) (q (q (q (w 0xe041c589090cb6 0x2afc1a18243185e 0x61438e85e107aa 0x1a5c2db8515078a) (w 0x161439186df0e4a 0x242608e88590ef2 0x147c292854b0c4d 0x12642738ae49607)) (q (w 0x2c0c2ad84d3092a 0x1c6c45a87250c9e 0x1c8438387230dbe 0xdb408e88590b0a) (w 0x20b43bc817d0f2e 0x33c34e4ae59212 0x16ec2cc84950932 0x1214241847f0a96))) (q (q (w 0x12d43bc851509aa 0x1e5c1b68ae50b66 0x22d428f852502fa 0x1b7c38c88870e36) (w 0x21643bc85850e46 0x152e484882d023a 0x12d43cb836d0b65 0x149426c89e715cb)) (q (w 0x1c8c36f854b0a3e 0x47442c885d0b0a 0x189a2a5c909105a 0x1c8c36f851f0a4a) (w 0xdb408e88590b0a 0x20b43bc817d0f2e 0x161439186df09b6 0xa5c2a8811d10b2)))))) (q (q (q (q (q (w 0x152e42e87f70a96 0x47442c810516f5 0x20b40be879706da 0x27a2313c85d030a) (w 0x18843138abf1612 0x14fc39186df0e4a 0x1c1c2ae84830aaa 0x21643bc85850e42)) (q (w 0x166c47c4627823a 0x11fc2a785bb0b32 0x2b922a7c5150906 0x153c26d84d502fa) (w 0x1c64443851f0a4a 0x1de42c287230dbe 0xa1442e811d10b2 0x189c14b882d051e))) (q (q (w 0x1f422a5c7f70a96 0x61426c83d7096a 0x1c9434b851f0a4a 0x1de42c287230dbe) (w 0x2bd22a7c11d10b2 0x153c41685d702be 0x153e3bc854b10c2 0x2172313c10514d5)) (q (w 0xeb41f6454f8a9e 0xacc07e80cb0f66 0x202c0af881d0652 0xbc42e83e10bae) (w 0x4743bc854b10c2 0x3bc079833a8197 0xa5c065882c8a97 0x28d2065c7f70a9e)))) (q (q (q (w 0x16d22a7c8870b32 0x21c23e8c4b50686 0x2a5c26d48718602 0x20b432181851213) (w 0x7541308a8303c6 0x3c427e87b301e6 0x153c51a85390abe 0xba406581f10a2a)) (q (w 0x1b7c38c88871292 0x21643bc85850e46 0xffc4a3454f823a 0x17ac20880cf086e) (w 0x1ab424f80ef01e6 0x216428a84b7094e 0x1c6443d8779023a 0x11fc23c84d90436))) (q (q (w 0x32c244875900ea 0x61426d8485108a 0x1de42c287230dbe 0x20b4065c11d10b2) (w 0x153c4308579170e 0x30f442e837b0a42 0x57e2eb815e8a9f 0x32c41688ed10c2)) (q (w 0x153c42e8c41103a 0x21642c28719110e 0x149451440cb823a 0x15e422384450a42) (w 0x147c27a454f90c2 0x2cf42d947798a46 0x120c26e84b50982 0x1962260c51f0a4a))))) (q (q (q (q (w 0x7b24f4c38b0702 0x3c1398c4b072a 0x8bc11582f302ce 0x32c1818447088a) (w 0x44c032809e801f 0xc64222822b072a 0x58c0b28c4d0196 0x8bc1df80cb088e)) (q (w 0x11a421c409f8456 0x8be32181e282c7 0x9ce1d680fd0f65 0x147c29283f917f5) (w 0x3a1dfc7250d2e 0x250c3ac837b0322 0x47442c80cb134a 0x1e5c49d885c87f3))) (q (q (w 0xc0c1fc81810afe 0x25bc3d983bf103a 0x32c1e282970bc2 0x1c8c36f87250d2e) (w 0x47442c88610b0a 0xd9c43c8c4e877f 0xfe642e82bd0196 0xfac514c37b11d9)) (q (w 0x64c18a802f06ce 0x1c6444380fd0f66 0xfe440e885d0196 0x111426783bf105a) (w 0x21644308585088e 0x1d621dfc7f7023a 0xdec00789210322 0x2e5447687b310ba)))) (q (q (q (w 0x1c6444380cb0a4a 0x1c8438387230dbe 0x133c08e88590b0a 0x3e4308447088a) (w 0x86c4a181310eb1 0x127c0b5819108d2 0x17044a5809f04ca 0x3f41c387b318aa)) (q (w 0xf1458a800f103a 0x111426780cb0a2a 0x1c64443887b088e 0x21842c287230dbe) (w 0x3e1df811d10b2 0x66404fc0e51315 0x3c4168b25189e 0x474065822b077e))) (q (q (w 0x11e441b84d4801f 0x494049844915be 0x6040c387970eb2 0x4c6017851f0a4a) (w 0x147c26c87d10e39 0x21642c287230dbe 0x4c40b24265823a 0x120c56d413182ce)) (q (w 0xf3c2a083491642 0x221c28a85c11296 0x11240348ad8877f 0x4c40498125091e) (w 0x6040c387970eb2 0xbc222844104ca 0x161439186df0196 0x5940b3811d10b2))))))) (q (q (q (q (q (q (w 0x17841df837b10ba 0x111c22284cf052e 0x1c8c36f87250d2e 0x1c641e2800f1016) (w 0x218408e88590b0a 0x128c08a41318fee 0x99655f88f882cb 0x1e3a1dfc29712dd)) (q (w 0x6443cb8759052a 0x47442c816b0316 0x1ecc09882958196 0x1c9434b87f7077e) (w 0x47442c88610b0a 0x13f2098c00f1016 0xefe29c8a350abe 0x221c4a48c5903aa))) (q (q (w 0x1c644438a290196 0x170427c849e87f3 0x221c43d8997070e 0x11241fc881c8893) (w 0x1c6439286790262 0x47442c88610b0a 0x7b2098c00f1016 0xe940b382f30086)) (q (w 0x32c0c9822b0612 0x6cc06480028457 0x14543a882d30046 0x21642c287250bf6) (w 0xa224c2b3023a 0x4cc48580f9036e 0x14542f7867d06a2 0xe4c1c7811d10b2)))) (q (q (q (w 0xa3c17781fa891f 0x2b2c1a847d18366 0x17bc247867d09b6 0x193c28a87d10cb6) (w 0x161439186df0e4a 0x3c405811d10b2 0x21841c9838f0262 0xe4c1c78448891f)) (q (w 0x3c4058861091e 0x133c115881d1872 0x1c9433c8447088a 0x2164007880b0b0a) (w 0x1fdc098882d023a 0x1e5c0b789e68457 0xfac1f985dd06da 0x1d62224c11d005e))) (q (q (w 0x32c0b5819d134a 0x32c18487b30892 0x21642c287230dbe 0x1ecc07e881d023a) (w 0x11265148131105a 0x161438c88870456 0x8ae08e885910c2 0x47442c83f90b09)) (q (w 0xd0c0e985dc87f3 0x216401783eb07e6 0x28a4065831f023a 0x2074065819310c2) (w 0x4c4416822b07f2 0x1c64443800f1016 0x47442c88610b0a 0x161438c88870892))))) (q (q (q (q (w 0x3e430811d10b2 0x30443a89dd0ef1 0x1de2098c0cb044e 0x21a42188adf03a2) (w 0x1d640398131022a 0x1494113850d1242 0x32c01784450882 0x1c8c36f871b116a)) (q (w 0x21642c287210e0e 0x6043c741d1823a 0x7420e9c11d10b2 0xa5c0e98797052a) (w 0x14d40e8c80b0fee 0x15e41bd85d309a2 0x111422385210a4a 0x592113c00f0196))) (q (q (w 0x32c098842b0092 0x21143fb811d10b2 0x80c2118bce82cb 0x59442781b90e4e) (w 0x21142428b830792 0x178c0e98797044e 0x22d4392864f052e 0x1fdc14a85850e36)) (q (w 0x134429a880b105a 0x14942bc837b0ba6 0x32c22284470a42 0x216400785b70a9e) (w 0x291416a4227823a 0x1d645f280c101c6 0xac42f1822b9242 0xc340f488b3122a)))) (q (q (q (w 0x1b7c383822718b2 0x1c9439187210bf6 0x134429a880b0b0a 0x1484292837b0ba6) (w 0x21640658447088a 0x16dc2a78579023a 0xf52113c82d001e 0xfe63d98179052e)) (q (w 0x144a215c0cb0a6a 0x744422848502ca 0x22d414b81d30f2e 0x10ac40582950e36) (w 0x89c2c287250d2e 0x216400787f7105a 0x1a5c1fc885d023a 0x21643fb85850e4a))) (q (q (w 0x596113882d023a 0xfec4c78b970f2d 0x1f6c292865d0ae6 0x15e408e88590a46) (w 0xaf4065830d001e 0x14d43d9817910ba 0x594416800f0196 0xac4115891483a3)) (q (w 0xee462c88b303d2 0x59418685790a4a 0x1b7c39285fb0196 0x161439087070e46) (w 0x47442c81d11016 0x9920b2c00f105a 0x11fc11b8289068a 0x2e9c4a183d10436)))))) (q (q (q (q (w 0x14540b287b302f2 0x1b7c3928697044e 0x74440585850e46 0x2174416811d10b2) (w 0x7460368c4482cb 0x3c0b2815f10b9 0x12540128a6682bf 0xdcc2d984b514d6)) (q (w 0x147c29281810f2e 0x20742c2871b116a 0x202c08e885902be 0x1c741a18aa082cb) (w 0x1b7c28f852502ca 0x47442c85850e46 0x15fc1ca4165852e 0x12e459e42278196))) (q (q (w 0x11fc25a88f90b66 0x145429284db09b2 0xa4c1be84c10a3e 0x1a5c38e83d104ba) (w 0x161439186df0e4a 0x47442c815f103a 0x24c62583948457 0x12d426e84790162)) (q (w 0x89c11583430b66 0x1fdc3ac819100e2 0x147c29281651242 0x1b7c40580cb005e) (w 0x1ecc39087070e46 0x57c40e858501fa 0x20b442e811d10b2 0x596007880b07c2)))) (q (q (q (w 0x3040988715109d 0x4c63fb811d10b2 0x1d6408e8c1f0195 0x1c6c45a8131030e) (w 0x1ecc14a82c9064e 0x57c40e858301fa 0x1fdc14b81d30f2e 0x47442c882d02ca)) (q (w 0x74e23f81448263 0x196c28a84d909b6 0xf541a483450706 0x20b414b81310e3a) (w 0x1b7c39286970a2a 0x57c40e85830e46 0x47442c87f702ca 0xfc462488848263))) (q (q (w 0x147c22384410bae 0x3fc2f54227805e 0x89c42e422b81f2 0x32c09882730326) (w 0x57c40e80fd0f66 0x1a6c55e4131801e 0x15742418485152e 0xcec149823f037a)) (q (w 0x3e411580ff0caa 0x22d428a837d0706 0x8c39087070e36 0x1c942fd82d505a6) (w 0x57c40e82b30b06 0x89e08e885902ca 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,32038674289823494663454724),(2,220453289377796),(3,995384038536683655),(6,1053962173398220933),(7,2081003),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,7674638256168252850309),(21,972878685320454277),(22,564565947324812474809859645588),(23,1925297),(24,42041460300838040539006814173208412305),(25,633901773084911518939671339176),(26,33551602609416438540615724),(29,571992890830921759),(34,9076694401758298259591),(45,21762140573662811898560516),(53,4746623650774252489188737853563013),(61,30528771416412520993398789),(64,386605299826227137133964494015745254096900),(79,9150400305011962912921),(80,77378373754336013704224921),(86,62870636581021727692275848),(91,1270064574955225115),(95,100067639189659),(98,32038674249289996760563716),(101,1925272),(105,886394688803368382778893836292),(118,534848433545741433865466085508),(142,2040043),(144,1612349146516611113),(152,1925288),(156,25636626539),(161,62870599741582824055120008),(162,224307486367822),(175,1925303),(177,15053043121985788936263),(178,1925172),(182,74356059178275094828277929),(184,1121496924475826239),(205,9408978994412616089624),(207,1878070870179274802),(208,193520221036569),(209,22951895119),(210,75564874335441879613825181),(211,20737392660),(215,124804368744580),(224,10773348923201055662084),(225,10773348927599706152964),(232,6789163015433608175749),(233,224307486367825),(241,10846928735012546469894),(246,95668787273862),(247,100067236438150),(250,454914144798801961),(252,9335174032858675683481),(261,13209264911147591983142),(263,1837662169127829536),(264,13209345997383978786886),(267,1148557008569901229),(268,1148557009912266936),(269,23622950944),(271,1806001728584532012),(275,129196978855996),(276,864795044384989340),(277,26642669572),(278,572017632392757286),(279,15089679871965743341574),(290,128452353101016640017170444),(291,1031423831812808851),(294,623979815286658158755778363540),(298,8744747577974843482260),(303,196819359768623),(312,1107986675685302447),(313,1148547110549315639),(316,9445881521099935301838),(318,633896029395834130855070261393),(323,1441187618040832017),(328,10920972430230577029128),(343,9999974432),(349,14757656497436332810258),(355,22079373332),(364,6752269527285920596103),(377,104465954168998),(381,2892073),(405,614076294861681134167680811156),(411,124826092160020613624643610),(412,38884422116383384638206448489983058068),(413,224851335888900),(414,74357276694911356073320595),(415,140200686051509),(425,32038784983802034472189980),(427,1031430430090764457),(428,633896029395834120409508454545),(430,8633927506343123763357),(432,9335106447525364908189),(436,58337681387912967379746973),(443,846777347407683748),(444,572024230268207152),(450,1112492474403037348),(456,1720444884831658015),(461,196269604307017),(464,9408893426020367302818),(468,8633945526239057166495),(472,9408893424920318804130),(479,210030746918950),(492,1603336999258103813),(493,1860056471870824489),(499,10957937992465178337321),(500,180325276262468),(507,112163609419908),(509,63777626210742465494925444),(510,869295344739147911),(519,130307430383788),(526,1868003),(540,1837526928123871308),(542,923326993851793540),(550,631420148985217473379946479764),(551,210015244238907),(555,126034501605920164077404172),(565,22951878671),(566,15495760461860801396750),(568,9371842310234642309262),(570,1958031),(571,71939277553794800009076881),(584,14631461010),(587,43985028751385),(590,77380661164109754017374368),(600,139652943691931),(601,9408830389920510238877),(624,136901949841589),(631,13134568224769045602309),(637,196819964149833),(645,6003855703500418416130790153928708),(662,1639370194458083372),(666,1148518522441425049),(676,16040706222),(677,27447730180),(684,1914090322020401200),(690,237502699683890),(695,1022418282630906004),(707,1148557009912176828),(710,38385793097218429074800648),(713,631425893227580086235621040293),(719,1819523526945357882),(723,2924873),(724,1148555905367113890),(734,1720444884831576111),(740,8523825222),(743,1153061708313116862),(744,138553767559237),(754,213856219611140),(755,27985149972),(756,216055242866692),(757,218254266122244),(758,108202587359051218980012073),(759,1751958533056086060),(760,222652312633348),(761,27985150020),(762,609137228278080628430688477332),(763,4698054685),(764,315286062467817510),(765,3547445),(766,6174588948),(769,3350793),(773,3547409),(774,15717068780756244143063044),(775,3318037),(777,3252503),(778,762599174271021216754804391942),(779,3350807),(782,3449113),(783,14508622630536774728974344),(784,3547417),(785,3219739),(787,66526627766297),(788,3350811),(789,187472907206688),(790,3547421),(791,3383583),(793,3547423),(796,4021840617514677665836),(799,3252519),(800,55617081717386495296479377),(801,3350823),(804,163283651395616),(805,3481897),(807,3547433),(808,1769972931565568044),(809,126034501461787381667758092),(810,1783483730447679532),(811,1769972933713313868),(812,1819512527466643500),(813,1842030525603495980),(815,1824016129241759820),(816,227057674608713),(818,1337602078235050020),(819,3449141),(822,108209781782894749682049060),(823,2548009),(825,3137847),(827,414366904007229472),(828,3547447),(829,15680227902597896912910),(831,3219773),(835,572017630178050079),(836,4219216619733235869011128433573952),(837,3350847),(838,4746561748935957752424567479197849),(843,3547457),(844,756685010740740136),(845,30225949719762040749342724),(846,262473514794756239832910438404),(850,3449161),(851,2695238),(852,3514697),(853,229256362475570),(854,1783483732595425356),(855,747675612596985927),(856,1837537925454839866),(857,1026900988382969956),(858,900800198816596040),(859,864771401797632064),(860,138548264091780),(861,1143994578694602878),(863,2941269),(864,833265441161150488),(866,3514709),(868,3383366),(870,3449175),(872,6174588960),(874,819735405523927094),(879,3514721),(880,2695465),(883,3416421),(884,3481957),(887,2941225),(889,3449191),(890,3481959),(894,15385733114483678085188),(895,684627416702812184),(899,3481969),(900,810728206269186100),(903,227057339220018),(904,657604719426961424),(905,631425893227580087885358186656),(907,107605761626495690282967060),(910,544971293066657824),(911,13134568224770857803817),(915,15385039458423552778281),(916,6247244619348885847475056300572676),(917,6247244619348885847475057709973510),(918,1117012568181407864),(919,14094924862148047790181),(920,3137893),(921,9445872513899271258316),(930,1585317651268821061),(931,202317521879057),(936,544968543952085012),(946,9334921796642577686697),(952,77077654905422054654574754),(961,1603336997244936233),(975,11363649242107861958661),(981,711649014467035166),(989,77380587633867216986079252),(991,1153060607526084765),(993,187473511129126),(995,1153058408301519029),(997,7220787912409933663545093641322532),(998,9445881522747390484639),(1002,196819964174409),(1003,1026940575633997924),(1006,9408979012556504359090),(1008,9408979018054733668509),(1010,1387163114612752404),(1015,109963242954804),(1025,1144039663100477509),(1034,1603411766250586148),(1042,5192876272810820787439669213397137),(1050,77378373727311667630825632),(1052,846777897163571333),(1053,1116972980930379896),(1054,42540427894171886084087061399695802528),(1055,4624934140076169162931527503552660),(1077,2801737),(1078,2801743),(1079,2892057),(1080,1107989974220185769),(1081,6936804533563372576901),(1083,196270208417840),(1084,869294245831483545),(1085,3383639),(1086,2810185),(1087,3383607),(1088,3456788386828941752405645341575308781704757252),(1089,210015244730430),(1090,1153061709319864540),(1091,3383679),(1092,56826191963905616159858828),(1093,833231906056503320),(1094,8707854093673433071668),(1095,833265447134036008),(1096,7969862735736350122120),(1097,196819964174406),(1098,1148557007965921468),(1099,2810197),(1100,77380439996853246471110782),(1101,2793542),(1102,1535763211088166944),(1103,1148557007965921461),(1104,141304358969408),(1105,141303955308608),(1106,23018995744),(1107,572024230268076064),(1108,25703350304),(1109,833250051756556328),(1110,141295700869184),(1111,188573626941510),(1112,1148519072331514015),(1113,1148519072331612319),(1114,3416405),(1115,2892117),(1116,684613120769458200),(1117,864746108868886568),(1118,905316444035383320),(1119,833250047998476328),(1120,833201119059836952),(1121,55617155459319094728638488),(1122,188572418834464),(1123,2891846),(1124,21542699040),(1125,21542600736),(1126,2951771819858194726944),(1127,138551888052305),(1128,7084378484500895105049),(1129,1153061709319864508),(1130,1720444884831707191),(1131,4685968426419525910560),(1132,65288783377165563067891740),(1133,7121168378863580069916),(1134,1992383481144800231428),(1135,7010478906672380321934),(1136,1112492474403037332),(1137,8633945523490613698722),(1138,8006697660043565269044),(1139,8191070527389791625358),(1140,2793769),(1141,1387138925356941332),(1142,25636626494),(1143,69827176530000),(1144,202867278102601),(1145,1603349094087557156),(1146,1153060608666992819),(1147,833250047998459944),(1148,32039854985043497118449708),(1149,1153058408301527223),(1150,846777897163399315),(1151,6936804533563641110676),(1152,9445872513898734166197),(1153,77380661164109754017243289),(1154,1153060609605738557),(1155,6936791021115223023769),(1156,1837662169127927840),(1157,544965795038658580),(1158,1148522370933645490),(1159,855785096552456327),(1160,180324806459400),(1161,1950085029682249736),(1163,7305734904839054360711),(1164,130307430523045),(1165,9445872513898734067869),(1166,633901773306272447823716139170),(1167,6198831174628346757150),(1168,111234163051921928396218385),(1169,32947139749155317058322478),(1170,833250047327371304),(1171,579414276103857388564816240817),(1172,3416373),(1173,833250050884157480),(1174,833258850064728118),(1175,2793781),(1176,1535756613347213332),(1177,306273915075067924),(1178,306275014788022292),(1179,2924885),(1180,454917442997878804),(1181,9334881264245931221140),(1182,855785096552505513),(1183,30527775292244086355132436),(1184,1153060607593250925),(1186,25300787220),(1187,8120729620),(1188,3383655),(1189,210015244476478),(1190,77380587620352029118365877),(1191,1148519072331612326),(1192,1148554808674230456),(1193,227056533913670),(1194,77380587377133459179020441),(1195,19647258416744840497987604),(1196,7969898750789071044753),(1197,1121498015665127448),(1198,6789163015433339699335),(1199,9445602263833815408807),(1200,30527775292244086959185958),(1201,65288783422205409042309253),(1202,103367068692160170445291524),(1203,86871619674145),(1204,2940998),(1205,571995639945551913),(1206,8523825225),(1207,1441221704109391903),(1208,360328106927718408),(1209,360328107061936136),(1210,9445881522749001547998),(1211,4686022467965317169190),(1212,549711270910478344306996428942),(1213,8449437548707872874653),(1214,9335106447525834768546),(1215,3449129),(1216,1387141674270367780),(1217,1148519072331636895),(1218,1031424932129874068),(1219,109960827117640),(1220,1396149973036736550),(1221,9150400305011962880148),(1222,3514711),(1223,9334881264245931221139),(1224,10920927384338698674214),(1225,631420149206582906963197501602),(1226,9334881264245931221125),(1227,11437553318590417379366),(1228,22817447965),(1229,1026930679088717888),(1230,22884876320),(1231,27984953364),(1232,2693539922472390148104),(1233,633896029395834128106291191965),(1234,23622582289),(1235,186923755470921),(1236,98966515687445),(1237,77378373754336014710857885),(1238,22817251348),(1239,8191210155471317229725),(1240,1026930678283411508),(1241,1026930678417629238),(1242,846777897297813668),(1243,810727103200305204),(1244,9076816013242425368754),(1245,1950092727203282982),(1246,180324806475784),(1247,1121496924677243028),(1248,328800158341013512),(1249,3023201),(1250,486439342659993632),(1251,454914144798818336),(1252,1477236208484032582),(1253,1157562008733728868),(1254,10920927390936103985190),(1255,1121499673590669445),(1256,828761849185280148),(1257,1387137825643986969),(1258,3481929),(1259,846776245680496677),(1260,1121499673590669476),(1261,1121500773102272665),(1263,105563585519641),(1264,210015244238899),(1265,22817644612),(1266,186933889433620),(1267,23622582301),(1268,14905541226988472623148),(1269,1950087779065298969),(1270,22951878729),(1271,22818627676),(1272,6174277652),(1273,50581897388057),(1274,9224227824150620070042),(1275,9445881522749001547966),(1276,1531363521752711221),(1277,9408965508355497320607),(1278,62870525954606529082695816),(1279,55617081744409742328004743),(1280,16912711773),(1281,43985364631620),(1282,2793545),(1283,65289410679057909577621637),(1284,105563719991351),(1285,1585367134056661024),(1286,43984022143005),(1287,7969822189595405721735),(1288,7969898764533369086097),(1289,22818234460),(1290,828750302635261961),(1291,9187383865151929393300),(1292,11806208974137992675345),(1293,544961945942671396),(1294,572017631184797744),(1295,1720444884831707167),(1296,9445872477612233072813),(1297,32038674240281149647765508),(1298,141304358854849),(1299,14094924830807066984510),(1300,25637150847),(1301,819740897712480277),(1302,633901773896608790579537944754),(1303,633901773859715317825550090421),(1304,1148557009912316094),(1305,419245490346004150271289614525277229457428),(1306,25636626554),(1307,9408979025203304448222),(1308,9371810785588147454110),(1309,8633945526239795445922),(1310,633897540553135672388972970128),(1311,186923755315220),(1312,869298644079460514),(1313,8633945525139679756445),(1315,7084401004151521427520),(1316,9445881522749001416894),(1317,12544812889798481444884),(1318,4685972943763988234284),(1319,202867278102598),(1320,1544774809060671496),(1321,495455339215716390),(1322,5192876272810673208979631618916509),(1323,1535786853340037188),(1324,7221171720671603680784827072421956),(1325,6936804533563037032601),(1326,633901169285962898889598427296),(1327,1130506872912519316),(1328,202326179414064),(1329,102768140539723291307712580),(1330,8633945523490613641361),(1331,247726568686919684),(1332,9408708773487305965734),(1333,8120926228),(1334,9150400307211321409636),(1335,4058738588918745473062),(1336,633901771793477300343650123924),(1337,1022420481855627428),(1338,62870636594538024132477063),(1339,5152341176556097520720912282042516),(1340,77380661434325732129390767),(1341,3022921),(1342,9150413815810844991636),(1343,626473528607488226524638052514),(1344,196819964174374),(1345,869295344739205279),(1346,19647332235249081842532393),(1347,12544939030732102008852),(1348,101167351193639),(1349,1612358492365447209),(1350,9445602261634725044384),(1351,77077654905422054855901346),(1352,196819359965222),(1353,115461750816593663855804525),(1354,196819963764774),(1355,224307486343249),(1356,1121522214182125632),(1357,5192928284428055190603983178080418),(1358,138548129177641),(1359,6494006103054195196039),(1361,9335106449725394895010),(1362,77078245219249011094184093),(1363,869295895434543263),(1364,10330361346455935025169),(1365,7969930299079092404295),(1366,16912924830),(1367,5192928282312435154891671529078943),(1368,24696938544),(1369,130881605044285370578313236),(1370,9150454357554480742416),(1371,7121280982050014674960),(1372,69825095778336),(1373,9076667380160534036639),(1374,22817759300),(1375,23623065632),(1376,1153060605445120093),(1377,869299739899117598),(1378,77380587633862830215102636),(1379,4464598510126361813017),(1380,62871780364728738858016908),(1382,7084274891259944075280),(1383,7261600345620172452029020454772837),(1384,111225234138651546303971404),(1385,981897982156210240),(1386,13577258545797690425381),(1387,945897420524478472484675240016),(1390,1144034165945630846),(1392,9408979023552426025150),(1393,5030552625516973389041000359534712),(1395,1012673340068401136490722476062),(1396,196821105025094),(1397,58337607596435821894566047),(1398,435807185773826451725500874887),(1399,8523423776),(1400,846777347407683732),(1401,7220800292717316084018185115123748),(1403,210015244132399),(1404,1148524020670595096),(1405,1396185707433091110),(1406,869298094457921684),(1407,210015244632155),(1408,195720251220004),(1410,14905446628855839596585),(1411,24025776135),(1412,1261030437799796741),(1413,66527702065188),(1414,106115557138460),(1415,1139516820879220884),(1416,1139516820879220900),(1417,869295345544495230),(1418,210015244263483),(1419,13134536697925876686916),(1420,227056533913673),(1421,881490688558824548731148017732),(1422,14094897809210108141600),(1423,10920657160112907026437),(1424,124826276825636228139827244),(1425,10920927381589449711621),(1427,210019539738746),(1428,23958618180),(1429,195720251220036),(1430,3911115110478942248964),(1431,51509734933032306834079185529227755524),(1433,9335169515514481582200),(1434,344404972296493977741264959513837593444509),(1435,4685968446210735267881),(1436,13134536697922923634724),(1437,75264044833085625088704680),(1439,2941239),(1440,224853684822022),(1441,1148557009912430780),(1442,74959193782878819228614776),(1443,1837526927318188052),(1444,103366442524835),(1445,360305564053569544),(1446,869295895300300828),(1447,9150292209824074612856),(1448,28790456352),(1449,77380587633837538762530870),(1450,5172640921855320734684142732902562),(1451,1117018613011644497),(1452,1396151622304153647),(1453,196819158704207),(1454,1612482187222442016),(1455,626473528607488226524034048162),(1456,515040184581669561794747834510),(1457,74355948497810652570968233),(1458,69825766866982),(1459,9334921797192333541524),(1460,23622852637),(1461,104465954168871),(1462,21761550277852453192908804),(1463,77380661420849019651342510),(1464,65289410679057909309145233),(1465,534850852282878424056894652432),(1466,65289410679069454651039877),(1467,633902378470239620021729198242),(1468,9224480046622554079378),(1470,8523423806),(1471,6678478043542895001628),(1472,7121294492298536878108),(1474,2891897),(1475,9408979023553499766974),(1476,9335174032858675683512),(1477,2147721236),(1478,3383369),(1479,4362313748),(1480,486439341653229585),(1481,6678527591384127406120),(1482,210015244263455),(1484,7121267470700773539880),(1485,62870636653085369849487496),(1487,53199193144132843315724369),(1488,77380661164111953577377951),(1489,14831321108),(1490,43984827621405),(1491,193519415730207),(1492,6789122481387425898629),(1493,6678478045741919027240),(1494,6247229764068414440926157362839558),(1495,16040706215),(1497,5192876272810820796447418223927441),(1498,55530236444692),(1499,4746561749540568281227065086435473),(1500,1855527031841275912),(1501,486444291670442004),(1502,1657385141381111825),(1503,195720318328868),(1504,7969822195093232361617),(1505,27649384477),(1506,1535760461839351828),(1507,270245118056046612),(1508,77380661294717441678770335),(1509,23622574097),(1512,8449455562006065258644),(1513,1387144422915194909),(1514,8458076797652796615563954836881428),(1515,1148557007965921437),(1516,8449478083853298245780),(1517,6107168788),(1518,32644723813277031559643172),(1519,5030572427419408971849792916439160),(1520,9187325324955051303060),(1521,9187347846801680384148),(1522,6789163014883583885457),(1523,1873523836016951304),(1524,9187451432340278157460),(1525,1441187619047604255),(1526,2924614),(1527,2941001),(1528,193519415459869),(1529,32039854985043494433767428),(1530,23623639132),(1531,1878068121399910453),(1532,306277763567206420),(1534,188574767816774),(1535,1657385141381111849),(1536,1333157302144147464),(1537,7969898764533436194951),(1538,571992890965098528),(1539,1724936938177921114),(1540,9335047910074916995096),(1541,7969898764534040232089),(1542,1148518522240155807),(1543,86871619592216),(1544,7084382990299143077928),(1545,1000352269719158943043713048608),(1546,180325209153604),(1547,3557023773),(1548,9334917296341484306460),(1549,9224434989731129565208),(1550,981897982155882520),(1551,9150413810862572863633),(1552,11363649242107862130708),(1553,4685927888524717457449),(1554,1107986125795221657),(1555,1918587497650908610564),(1556,75264266203021708254060706),(1557,262470492037462823640892489732),(1558,846783027132067564345996025862),(1561,6937425915715846224551698850021382),(1562,2891849),(1563,30527590802285351592599560),(1564,1396149973036736553),(1565,66526627930137),(1567,38387453470820997590679577),(1569,1333095729492992008),(1571,55531511816233),(1576,991305),(1578,1697926882668240934),(1579,23623073865),(1580,855784545857093785),(1581,349852646556287192490701929761965796819079),(1582,32644723813294625893433412),(1583,1603336999258267693),(1584,32038489804367259345674244),(1585,10920711208807335788549),(1586,414366903872913440),(1588,1441187619047604249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a5c294840708ad 0x21b42ce86ad028a 0x196403e84df0d56 0xcec2f885eb0c0a) (w 0x3fc07c8bad0bca 0xa4c14d82890302 0x145411383cf07a2 0x1c6443d86970e36)) (q (w 0xb4c011813103e2 0x160c39285fb05aa 0x5940af881d0566 0x126203ec11d10b2) (w 0x19640a285f101b2 0x14545ac886d0cb6 0xd1407f80f90566 0x1c9433c807d0692))) (q (q (w 0x1c6443d871b116a 0x5940af881d0b06 0x173a03ec11d10b2 0x1114290890309a2) (w 0x2894065802f088e 0x1f44168273063e 0x57c40e800f0196 0x76c2f8400f8262)) (q (w 0x1f623c8436805f 0x309a065c1b50cb1 0x21ec24f811d807e 0x80a098c5830e32) (w 0xf3a0afc01d0376 0x2c5c24a41338266 0xaec3874165880e 0x29320edc51d043a)))) (q (q (q (w 0x87654081fb036a 0x21ec00281db12c9 0x8fe4368144844f 0x21ec2a582971562) (w 0x126439087070e32 0x1c6c45a849b0812 0x21b421c42658b06 0x1fd425b82738a96)) (q (w 0x126c228840904ca 0x21ec38d88b50932 0x76a132c5830e32 0x12dc35641db8a36) (w 0x127c10d84d908ca 0x140ed829589b6 0x21ec07982bb8bd6 0x1b7c38c8395830a))) (q (q (w 0x33c16485830e46 0x99607a82650186 0xe94179827f1801 0x1edc17f8b0d15d6) (w 0x160a1f0c8211062 0xd9c60c43f9928a 0x13b44eb870e8857 0x1b9c38c84930956)) (q (w 0x1e32218c0c10e36 0x11063ce878b067e 0x1b7c215843109b1 0xf82218c5830e46) (w 0x20c43db879b031e 0x33408281070862 0xf640b2822707f2 0x1c6413282c909be))))) (q (q (q (q (w 0x1b9c45a87250c9e 0x3cc07785830e36 0x152c0a243e181e2 0xf8607a83e087f3) (w 0x126424d840907f1 0x2bf2222c7f50863 0x111406080cd1702 0x9943f6849f0832)) (q (w 0x1c6443d871b116a 0x3d41f087eb0b06 0x1adc031868884cb 0x16ec57385c087c3) (w 0x30344198445828a 0x7fc0ea81d909f2 0x106434d8021004e 0x221c392864f082a))) (q (q (w 0x21ec24f80f301de 0x126424d84510e32 0x20ac2c1871b116a 0x3c43d480f51026) (w 0x111e07a8813057a 0x105434d81851611 0x3cc077887b093e 0x126424d844708a2)) (q (w 0x1c6c45a87250c42 0x135a223c5830e32 0x125434d84498896 0x33c08282ba88af) (w 0x1b7c13282c9088e 0x3cc07780f50e46 0xaee2c1871910f6 0x208a222c3c50889)))) (q (q (q (w 0x1112223c7b915d6 0x12d444f84470272 0x76427c827f06ce 0x2c240ff820302d6) (w 0x106434d8021004e 0x1c943278621082a 0x3cc07780f5110e 0x1c6443d849f01e2)) (q (w 0x22d424c849b08a2 0x1a6a222c5830e36 0x127c07980ef082a 0x2a9a223c45110f6) (w 0x75441087b705fe 0x111c010802703fe 0x193c24c849b088a 0x3d438d88b50e4a))) (q (q (w 0x11162c1871901e2 0x76c39186df041d 0x127c1648419000a 0x152c2c1871910f6) (w 0xaec22280cf020a 0x99407a80ef01e6 0x310c0e181fe800b 0x76e2f8863d03ba)) (q (w 0x83e410889f1045 0x70e0ff81c30401 0xaee40c8b0f10a5 0x111601084230d35) (w 0x1114223c1850219 0x99424f80ef01e6 0x1c6443d87250c42 0x22d424c849b08a2)))))) (q (q (q (q (q (w 0x432247c5830e36 0x49c0b044b98042 0x2eac13480430462 0xe9457582f312f6) (w 0x1fac3d182ff15fa 0xd943de80f501e2 0x3c43d1818f001e 0x10c25f87868087)) (q (w 0x1fcc24c848f0fda 0x160c38d88b504ca 0x17ac14a4043800a 0x21ec3fa80f3020a) (w 0x160c39186df0e32 0x1402180c3019e 0x10e51189cc800b 0x87e1a8821f0d05))) (q (q (w 0x202438c887b04e5 0x22d424c84bd096e 0x2b42132c5830e36 0x2b5a139c1ff09f2) (w 0x2254408827308d2 0x614269880106da 0x13c5848409004e 0x12fc407878904ca)) (q (w 0x126c25a84b7097a 0x1c9432786210932 0x1c1c443871b116a 0x1c6443d849f0e42) (w 0x119426d42658b06 0x4142a5843904e7 0x127c13280cf1012 0x1c6443d87230dbe)))) (q (q (q (w 0x101c4f1448f8b06 0x1c6c45a8abf091e 0x1c8c36f8265020a 0x51422b448f8b06) (w 0x152c24784150832 0x202413280cf020a 0x1c8c36f871b116a 0x21ec24f80f301de)) (q (w 0x2592132c5830e32 0x3cc2048ac70a2e 0x12dc24d871910f6 0x22d40688499097a) (w 0x154a22bc5830e36 0x1c8438385170a32 0x1a6c2098438891f 0x130607980ef0a96))) (q (q (w 0xad411b825b043d 0x274c16d81ff0406 0x134c24784c1004e 0x115c222810d030a) (w 0x126424d84b7097a 0x3cc132899901a2 0x193c310849f01de 0x1c6c45a87250bf6)) (q (w 0x142c1871910f6 0xd240de82da843f 0x1704255816284cb 0x58e2f889e90b7e) (w 0x30ca22bc3c913c1 0x126438c887b096e 0x3cc2c1871b116a 0x143fa87e901a2))))) (q (q (q (q (w 0x1a2c1cc448f843e 0x11a413384390a27 0x22543fe85bb13c2 0x1fb42b082b50686) (w 0x9c0c289d305b6 0x123c22284c1021a 0x3d407780f301e2 0x114425b849f0ff6)) (q (w 0x34424c849b096a 0x221c10f87e90fea 0x18842fd88b510f6 0x160c392871b0e32) (w 0x19c35c4005800a 0x3941b2883e843f 0xc0c49d4267862a 0xaf4226448f81ca))) (q (q (w 0x110440980e50606 0x3c40087c91066 0x1a6c01381fe889b 0x1306222841503ba) (w 0x1456202841317e5 0x2ac228fc28f1641 0xcec0b14521852e 0x12d42f0891a82c7)) (q (w 0x148e3be84bf0ec2 0x1496271857b0a19 0x20c43c6848f1025 0x136c1e585c08a9f) (w 0xa0447c846508d2 0x76447c4281962a 0xa2c14043cb8832 0x11942348bfe8503)))) (q (q (q (w 0x1e7424788228517 0x185c00081008aff 0x11a42eec1450d3a 0x148c2cb85bb11aa) (w 0x1dbc25b803f08a2 0xa044b785e38b6e 0x1dbc2bd84b708a2 0x10dc02482908cbb)) (q (w 0xa5c2ae855508f2 0x1dfc2d08c1b0a4e 0x1dbc1b987730cba 0x1dac253877d0ec2) (w 0x1b7c44386970af6 0xffc39087070e46 0x127c5c684bf0822 0x1c64392864f10f6))) (q (q (w 0x3e426042918b06 0x1772341c03f0cbb 0x21b42eec4b708a2 0x1a5c140896f0d13) (w 0x1a0c01f87230dbe 0x127c22884b7171a 0x193c38c888710f6 0x2002140c5830e4a)) (q (w 0x114434182810a9e 0x193c43d849f097e 0xa442c187190e4a 0xfc32e844c8503) (w 0x1c5614b8202889b 0x114434e8021004e 0x11341458759896e 0x14945c682910502))))))) (q (q (q (q (q (q (w 0x1c1c392864f000a 0x21ec24f84510e42 0xa0625f85830e32 0x293410e81b50f95) (w 0x87626f84f90a8a 0x2a042e081d90731 0x3dc387859b043a 0x1a2c19d84df0172)) (q (w 0xfc4438949028a 0x21ec24f886d096e 0xa3450d421d878a 0xe4c1778655036a) (w 0x136c2e08189071e 0x51431b846508d2 0x3f407c833b0bd6 0x1c943278005043a))) (q (q (w 0x1b7c443871b0dce 0x21ec24f803f0e46 0xf1425f85830e32 0x1df40cd877e843b) (w 0x664133419b8ed6 0xbda145c79b04cf 0x1e72148c309074e 0x99e133879b113e)) (q (w 0x2044226cbd70f11 0x66c1338525901e 0x142718409043a 0xa0425f8451096a) (w 0x1516436869c843b 0x7fc0ea8a3b05e5 0x25ec0d885450042 0x1d843b682ff1622)))) (q (q (q (w 0x1d9c3b587750efa 0x6643c54779801e 0x17023c7c3eb05e6 0x7543c7837b09f2) (w 0x9c10181ff04fe 0x2c3418a85450042 0x1e3e24f86830ef2 0x9fc1f5837b0a3d)) (q (w 0x151401080270406 0x1ffc0cc836d0612 0x1de43c7880f0f12 0x21ec24f88870d06) (w 0x83c15e88788a3f 0x193c32e83c50882 0xfc22884b50e4a 0x160c38c887b093e))) (q (q (w 0x147c0cd8525097e 0x14140821d171a 0x160c38c87250c9e 0x12fc25b8451096a) (w 0x2c0422281fe841f 0x206c17282ed0362 0x3941b982b10172 0x216c3ca870f091e)) (q (w 0x147428d87771012 0x114401f84bf041e 0x21ec24c849b093e 0x1c6432788b50dce) (w 0x142c187250e36 0xefc54488ec841f 0xa062a7876e843b 0x66a172c33b0289))))) (q (q (q (q (w 0x2082133c28104ce 0x29fa28fc867067e 0x2c9c17b4525801e 0x8c22a7c5670b2e) (w 0xbe41ce83a30356 0x2fca32ec00f05ee 0x130e06a84bb0986 0x80a341c01d163d)) (q (w 0x1c3a3bcc01d0046 0x1dfa3c7c51d0a36 0x2bf441047978afe 0x11a42a947b3961a) (w 0xa0c32a47cb88ca 0x1454177894a8507 0x193c20184010386 0x17c431e88870e4a))) (q (q (w 0x1c6443d849f007e 0xd2416d41c38b06 0xf1c4f0463d8366 0x9c16b82db0406) (w 0x18f422881630042 0x8dc16d41638936 0x166c1c843c78366 0xf1c57b86548723)) (q (w 0x11a42cc84388fa3 0x11123edc5c10b7e 0xb6c101856318be 0xe5c32a81b305ae) (w 0xe5e1c887d10fb6 0x220428a838f1295 0x23ac0dc81b30d36 0x17ec33c82b301f2)))) (q (q (q (w 0x127c01f88870e4a 0x126c228871910f6 0x160c38d88b50932 0x1fde2a882028fa3) (w 0x21ec24f84230385 0x1f420e1c5830e32 0xe5a211c8eb036e 0x1b9c39285fb0c9e)) (q (w 0x126424d8451110e 0xcec2f5871b116a 0x1c6443d849f007e 0x127c01f88dd0b06) (w 0xe5e2c1871910f6 0x113a3e8c3a507dd 0x6cc440444f871e 0xadc1cb480b8566))) (q (q (w 0x17ec0dc840905ae 0x1c6c45a849b0e4a 0x6e4405481d8b06 0xf2c25d83509017) (w 0x96c1e385ef0cfa 0xb6c0ff8203056a 0x193c0db802105ae 0x21ec24f87250bf6)) (q (w 0x126424d84510e32 0x20b62c1871b116a 0x160c39285fb0845 0x3540b788dc8847) (w 0x200241bc0b513ce 0x2c3c3b642818502 0x21b432b483f8ed6 0xf2c0ff46118c22)))))) (q (q (q (q (q (w 0x11940ab84da8caf 0xa3c32b48458fb6 0x12f430881010722 0x8c3bc8495157a) (w 0x20dc098801d004a 0x1c6c45a87250c9e 0x221c09c87230dbe 0x1c6443d849f007e)) (q (w 0x1a6a308c0b50afa 0x13540e1844b1516 0x22d461384bf092a 0x1c8c36f89490e36) (w 0x127c01f88870272 0x2d42be871910f6 0xa3c32d41c38c22 0x12f42df87db0b36))) (q (q (w 0x7fc24a8af705de 0x7401280230ef2 0x1410786110386 0x1c6c45a87250c9e) (w 0x221c09c887b093e 0x1a720e1c57d0e32 0x16fa308c86d10d6 0x184234ec59b065e)) (q (w 0x12dc24d887b036e 0x22d424c881d097a 0x1c6444381390e36 0x20b41cb481d8afa) (w 0x207416b82b702c6 0x1c942fd864f0932 0x221c09c871b116a 0x1c6443d849f007e)))) (q (q (q (w 0x21140a241638afa 0x1f6a1cbc139097a 0x135440ec1570896 0x23741cb849509b2) (w 0x58c06c80c91682 0x1c8c36f871b116a 0x127c01f88870272 0x58e2be871910f6)) (q (w 0xbbc1a8823703f5 0xb4c61c8397870e 0x17ac340844f1016 0xacc07c842301b2) (w 0x140e1899902c6 0x1c942fd864f0cf2 0x221c09c871b116a 0x1c6443d849f007e))) (q (q (w 0x1ecc40741638afa 0x108e2bc82908387 0x204a227c57905f9 0x1f223d9c78b06da) (w 0x15e44fb8b77074e 0x1f241d8482d801e 0x1952422c00f074e 0x14b2142c28f050a)) (q (w 0xa34141445588aa 0xd241a2850a8507 0x96c5b681fe851b 0x142e2f586550506) (w 0xdfe1bf83890ca9 0xcfc17983090ed5 0xb3438e452d908a 0x2db427b81750e1e))))) (q (q (q (q (w 0x5620bac20303f6 0x7ea131c26104c6 0x1c3a166ca230a16 0x195227bc6550b3a) (w 0x1a6a285c1fb03ae 0x1c7624c849b08a2 0x12ae25583310d61 0x1ac606c81b711d5)) (q (w 0xd241a28b050a15 0x1c3a285c2b305a6 0x1394199c2f10666 0x195458582b903e6) (w 0x97c14785190a9a 0x7ce2f589490242 0x1e544158bd710b5 0x21b43ac425f90be))) (q (q (w 0x1c6443d87250c9e 0x1c8438385210b06 0x318a147cc510b06 0x1842290c69b088a) (w 0x21ec00082b70f1e 0x206c1d3844e8003 0x75432b885f1056 0xb5c0ff82b1056a)) (q (w 0x14840db86b1078e 0xa3c000869b088a 0x1c942fd864f0926 0x1c6443d849f007e) (w 0x12f425b8c510b06 0xa3e17783ce8003 0x2db4285820105a2 0xa540bc818711ba)))) (q (q (q (w 0x1c942fd864f0d2e 0x17c42f587230dbe 0x127c01f80b501b2 0xf1e2c1871910f6) (w 0xacc167817511b9 0x193c1e3851d0f1e 0x21ec24f803f0e4a 0x36405a85830e32)) (q (w 0x424d8c51052e 0x5d62c1871b116a 0x2d040ba825f047d 0x266425a80010936) (w 0x127c01f871b116a 0x62c1871910f6 0x36434d844b09a9 0x424c8495016a))) (q (q (w 0x1c6c45a87230dbe 0x1c6443d849f007e 0x140b18c510b06 0x8c32787148003) (w 0x16040988725003a 0x410784bf000a 0x97e44f879682eb 0x1ffc40382170a59)) (q (w 0xa040e1825f1022 0x193c0ff81d503ba 0x4c4392801d0046 0x83c06080050b06) (w 0x12fc25a81750002 0x5bc224417582c6 0x2d420a88dd0d36 0x2db212fc03f004a)))))))) (q (q (q (q (q (q (q (w 0x112c0ed84d702fe 0x4c412f87450d36 0x125424f8025007e 0x193c45a887b0dbe) (w 0x1c6c38c8723016a 0x83c00285830e4a 0x1e22000c1750002 0x9408e41758882)) (q (w 0x22d443d8495093e 0x4762be871b0e32 0x1b7c24f803f106d 0x15f438c872310f6) (w 0xadc15a82cc83b7 0x1024201824304bf 0x126c38b82d705b6 0x23721e3c1b91602))) (q (q (w 0x124c3c1444182f2 0x21ec24f803f078e 0x193c2fd88b50e32 0x160c38d86e70e4a) (w 0x2db43fb8b0a8893 0x11244d384d50912 0x36439186df0372 0x22d437383c70192)) (q (w 0x1c9432785fb0e36 0x127c01f80050002 0xf1e2c1871910f6 0x99c0e187e11021) (w 0xcda0e1c1750502 0x19fc32880b706aa 0xbbc0c486350c46 0x154426d81c301fa)))) (q (q (q (w 0x157c29382970532 0x7fc12d82390ac6 0x8c0af83d909de 0x124c0988b2b003a) (w 0x1425a84b7097e 0x30400084e302c6 0x1c9432783c7041e 0x1c8c36f871b0dce)) (q (w 0x310a05bc5830e32 0x13640bf8b6d03e6 0x1254204813103b6 0x400280b7134e) (w 0x19e41e3820f016a 0x1c6c45a87250c9e 0x127c01f87230dbe 0x62c1871910f6))) (q (q (w 0x145205bc1db0239 0x7fa098c401082e 0x157201cc03d0072 0x57e54b843908a6) (w 0x58e2bc83a715c1 0xbd20e1c2cb0e1d 0x1ea20edc1ad0356 0xb6a0f9c8130f9a)) (q (w 0x1732107c1b3069e 0x109a11cc579074e 0x1402026c417009a 0xc24534426783ba) (w 0x20042d08238866f 0x130a11cc8110ffe 0x3c1d0434f818e 0x8c6007823086ab))))) (q (q (q (q (w 0x164a1d0c00f0751 0x3c2fa43a9801e 0x100600789a2878f 0xd721b0c00f06c1) (w 0x3c521435d801e 0x114e0078a548893 0x2a8a1d8c00f0761 0x3c4be44c3801e)) (q (w 0x142e0078aae89df 0x2a6a28ac00f14ed 0x3c5474521801e 0x164e00787708a5b) (w 0x20f2006c00f0019 0x3c41245f5801e 0x188e007891c8c23 0x4a31ac00f14c9))) (q (q (w 0x3c00b4013801e 0x1ae007806a802f 0x2d5213ec00f04f9 0x3c3894651801e) (w 0x19fe0078bb68caf 0x249a1acc00f06b1 0x3c5d946b1801e 0x1c560078b768e27)) (q (w 0xce23a2c00f11c5 0x3c3464339801e 0x1d660078c288d1b 0x264a3b8c00f1669) (w 0x3c5af47e1801e 0x7dc57d8282801f 0xcca141c5eb16da 0x1a0c06d42b98572)))) (q (q (q (w 0x2d446e40db81f2 0x1a0e00687088667 0x15723fbc0fb184d 0xe0c32c4825852e) (w 0xcde19b86d4906f 0x1ada41ecb490be9 0x954207484581be 0x213e0a985b308be)) (q (w 0x1b5242cc5a106e6 0x32a42ec00d002e 0x62c42c40cb8be2 0x7c4000485981ca) (w 0x400287688003 0x21a603a843690c3 0x2b340ca818f0e81 0x238e20d85ea90eb))) (q (q (w 0x1dba48ac0d1101d 0x1dfa48ec8011876 0x2d02493c8111876 0xd541f7494381fe) (w 0x245648a877c928b 0x1a0e00b80130d05 0xfbc1fa82a306a9 0x6b40d482e292df)) (q (w 0x440d5833692fb 0xcde00a81ad0016 0xee4459856d0b99 0x1ecc4d549938af2) (w 0x268e3c58ac30f4e 0x1d124d5c74507d5 0xb9c17083a9057e 0x1a621d4c3671692)))))) (q (q (q (q (q (w 0xfca4ebc00d002e 0xd6c1aa89dd8e8a 0x278e2eb896f06d6 0x29aa447c88f14e1) (w 0x64c46d4a1b8182 0xdb41d680a091b7 0x2c00880190f56 0x175c46d89e3002a)) (q (w 0x286c4c54a25863e 0x64c00087fd0af6 0xfbc1ce87449437 0x1d1441a4a3b87ea) (w 0x20d651d835b0986 0x290e3ff80d10ed9 0x2916181830110c1 0xf3a526c0710ea5))) (q (q (w 0x29561698bad046a 0x29961a283490cb1 0x59a534c4df09d9 0xecc2e78a7788ea) (w 0xeec5e44a7f8462 0x1d8406b876a9513 0x3443ba49a99352 0x26643c94a8f900e)) (q (w 0x29fe5448a7e9537 0x2a860c581910e81 0x2a843c081970e85 0x1f5635f87d49547) (w 0x2e00a800b0f55 0x2162553c0cf0a95 0x1fb43d4878d17a2 0x1e1a557c89f0856)))) (q (q (q (w 0x24843a1491f923e 0x1d0e2d0818b032e 0x227c3c680e5155d 0x260e4c187b6955f) (w 0xec421e81e905e9 0x2d240e281cb081e 0x263c4ca83770b66 0x16842bc82bd06e6)) (q (w 0x263e0378698887b 0xdbc1ae83b116c5 0xd7447f436f95e2 0x17aa47fc3b70762) (w 0xb5c24d802701f2 0x17ec07f82b31286 0x2af638d88b50e4a 0x2b1e46d818b0f51))) (q (q (w 0xadc16a834517a9 0x126c20484df0bd6 0x278c4104acb916a 0x28a566c7c51026) (w 0xdda11ac23d046a 0x71432e423d8396 0x8c256bc2e711c2 0x26aa1d7c3b5075e)) (q (w 0x260c41049ab824e 0x66e0cd876e9307 0xc4e52283131025 0xc4c3ff83071239) (w 0x2e1426c4ad990c2 0x3c44c14adb82d6 0xaf419f88d09307 0x203a570cacd15bf))))) (q (q (q (q (w 0x2b843e0891d13c6 0x2b6c4308ad90336 0xfc313844095b3 0x125424f84d9004a) (w 0x2d445a887b0dbe 0x29ac38d87190e46 0x1e32220cad90afa 0x260c44f8813087a)) (q (w 0x189e25f84b510c2 0x189c400844d101d 0x11040cd84bf096a 0x1ffc1838800889b) (w 0x218422683138626 0x1db421e8760889b 0x152c25c849a8c4f 0x291431344b9954e))) (q (q (w 0x21843b5876d0efa 0x136c23281448c4f 0x189c0c2889f8972 0x22d443d86df093e) (w 0x1c6c38c87230c42 0x12fc226857d0e4a 0xda2220c441096a 0xa8c3f0444d8546)) (q (w 0x1f82313c3a707da 0xe9c2eb862706d6 0x23043b687670efa 0x2184000891d1876) (w 0xdb4313491d8592 0x1dbc3be87610bae 0x2592313c76d0ece 0x5ac4c1c10d0042)))) (q (q (q (w 0xda43cd4aa781e6 0xb0c4f187e10e8a 0x15e4561890d03b6 0x274c013896486d3) (w 0x2b341b488d10562 0x3c4079849b154e 0x18842fd88b510f6 0x160c392871b0e32)) (q (w 0x12dc430862701a2 0x110448e84bd097e 0x1e2c5eb882086d3 0x12403e4627860e) (w 0x22ea03ec10d09b6 0x4c431388bb985a 0x22d443d849b093e 0x1c6c38c80f301de))) (q (q (w 0xda4460858301a2 0x12d425b84bf097a 0x11044308001123a 0x189e06c833286d3) (w 0x136406c81790665 0xfc39186df14d6 0x161438c887b093e 0x1dcc56588bc91a3)) (q (w 0x5145a089470842 0x127c26d829508ca 0x1ac3b9491d897a 0x1bfc2d9886b0a66) (w 0x7a41ba82a50966 0x22c43f08571058a 0xee42d087671186 0x2b543ba406b8eda))))))) (q (q (q (q (q (q (w 0xac460645718a0e 0x15c410482d71187 0x18541e684150ee6 0x1cfc0358627128e) (w 0x5e4269818712ce 0x234425a891d02d6 0x21843b6877d0ec2 0x1c8c36f87250bf6)) (q (w 0x22d44cc87210e0e 0x21ec24f803f0e36 0x11041b485850e32 0x61444f8c3a80d7) (w 0x21ec36f849f00d6 0x1c643918621116a 0xda42c287250e36 0x122426a406b8882))) (q (q (w 0xdb41f882a90e7e 0x63c430877d0bae 0x1dbc4cc87610ec6 0x12d45eb877c86d3) (w 0x2be44cc876106d2 0x1c8c45a86df01fa 0x1dbc0cd85830e36 0x60408e436981ea)) (q (w 0x11da08ec49909b2 0x1dcc220c4cd0a8e 0x4a44888231183a 0x95400e845f024e) (w 0x124c6138153029e 0x12d42d987670182 0x1dac3be83730b42 0x11de25f8761031a)))) (q (q (q (w 0x14ec204822b0d59 0x11e428385530eea 0x4c43b98075086e 0x1cfc23b894707fe) (w 0xdcc2d989210a4e 0x12f43be87610b42 0x47425a84b7097e 0x15ec25388610ed6)) (q (w 0x1c6c45a80ff01f2 0x1c1c39186df0d52 0x3d407e87630e42 0x1c6443d849f0822) (w 0x1d603583690b06 0x108439f88690ee5 0x13541ff818708f2 0x15ec253849509b2))) (q (q (w 0x250c11f44778822 0x1dca2c2c71910f6 0x251c1e684150ae2 0x134c2c288eb0ea2) (w 0x127c03a8477123a 0x22d443d86df0e0e 0x1c8c39080ff0bf6 0x160c392871b0e32)) (q (w 0x218403580f506d2 0x1fac19f87ec80d7 0x29aa03ac0010fd2 0x6640ba40b7816e) (w 0x203a0bac1030502 0x40c05b43698a3e 0x5d44f1836888ef 0x11dc25f8281066e))))) (q (q (q (q (w 0x40c00088c100ea 0x1044c784a280eb 0x1e1c0cc8113022e 0x22d424c89990182) (w 0xa4438d82f3058a 0x1fb42c18579074e 0x4460857b0fd6 0x5ac53e40418206)) (q (w 0x30436f84d902eb 0x15ec2be8a6b0e46 0x27dc23984d088ef 0xec43f0451f9492) (w 0x175e2628ad28ae3 0x446084770081 0x66432b40418206 0x1fac3f687fb0f0e))) (q (q (w 0x1f8608188c10f7a 0xe9c2b881990899 0x113619b88210f36 0x67426d84890e81) (w 0x11344f1816b0332 0xcdc2be87230dbe 0x43f081031182 0x1136244874e866f)) (q (w 0x21a60b5819709b6 0x16cc128824b0429 0x38c06e86b703d2 0x45a44fc3750226) (w 0x1adc251891d81ba 0x227c036806500ee 0x1c8c36f857110d2 0x16843e4857b0afa)))) (q (q (q (w 0xcdc41888130f1a 0x10425a84bf0fc2 0x40c00088c100ea 0x307c24487488083) (w 0x12240c440758326 0x1d447b8999066f 0x1fb43d184d909aa 0x942f586370182)) (q (w 0x15ec0818499092a 0x1fec5eb878680eb 0x1b7c03a84b5097e 0x3f407c80ff116a) (w 0x1fb42c1871b0e46 0x1d603580410002 0x1c3a3f0c31f08ed 0x139619d84e50956))) (q (q (w 0x126c44fc0270e3a 0x44c06088eb0ea2 0x17ec38c841f00ee 0x15f438d88b50e4a) (w 0x105442448eb8566 0x1e6c04f880f11d6 0x21ec51288db093e 0x1c6407e80f901fe)) (q (w 0x12fc18f857b0afa 0x1ac02080750fc2 0x17ac31b83368fc3 0x35c06c84d909aa) (w 0x3e407f88f70dbe 0x29ac23b872301fa 0xcde08180010afa 0x23ae3c68ac7013d)))))) (q (q (q (q (q (w 0x251e26584cd15a5 0x1024b3c87b10d9 0x1d603a806b066e 0xcde00080fd155d) (w 0x242a2c2c5850b05 0xacc3a8849b113e 0x160c38d88b50e32 0x105407c85850ea3)) (q (w 0x3fc38c887b093e 0x20c419b88010b06 0x1d402084b5097e 0x1392020c7e100d6) (w 0x126c16b82d50f3e 0x6f4149865280eb 0x167432a83490a56 0x2d6426f807f0e1e))) (q (q (w 0x1a6c21c82b30c0e 0x119421088d10bd6 0x2d40128b410896 0x125408e8181030e) (w 0x19e426c8a6b09aa 0x1b7c38d88b50e4a 0x21ec24f803f0e46 0x21c208ec57d0e32)) (q (w 0x203c2bc80e511fe 0x1fec3f188210f36 0x123c3f44337924a 0x282a272c7eb0f0e) (w 0x10f404f816b032e 0x12243a5443d8af6 0x16160b5819709b6 0x17ac2988409100d)))) (q (q (q (w 0x5e407b85b3052a 0x1c240f488b10f4a 0x30407180dd0936 0x15c41ba858514fa) (w 0x15ec21e87ff0f82 0x10f62d0849f007e 0xdc42c2c1c506ed 0x1e2c3c487850a5a)) (q (w 0x249419b84e5087a 0xdc60c5809e866f 0x1fec556879b101e 0x25e42668012887b) (w 0x1d2404180970d32 0x4a411889210776 0x14bc12a8127024a 0x21642d9814f02a6))) (q (q (w 0x1e8c48f837301ca 0x16843de87870fd2 0x15ec3a1809e8b3b 0x17ac43686ac8ca7) (w 0x201a3f0c4090e87 0x227e3f088718a0e 0x30424d8131100a 0x12dc24f803f14fa)) (q (w 0x1e940c580f9097a 0xba421e859d0ca6 0x3f439087070af6 0x47425a84bf066e) (w 0x21ec39186df0206 0x15f438d88b50e32 0x23fe03580410002 0x1714485c09711bd))))) (q (q (q (q (w 0x62c0a7833906c2 0x79c04d80468b8b 0x8c412a85b2931f 0x494384898f06c2) (w 0x242a12ac7c1024e 0x9540a783610776 0x201403b89210e96 0x183400e801b1222)) (q (w 0x104435480c10926 0x168407c849f007e 0x194c3d2818b0f82 0x15ec174843d0b3a) (w 0xcdc07e87210e0e 0x40c08e84b5097e 0x1c6443d87230dbe 0x42be871b116a))) (q (q (w 0x12f401f87428d53 0xcdc24f84b701f2 0x1c6c45a871910f6 0x40c08e84b5097e) (w 0x42be87230dbe 0x9542e2874a8e87 0x10443a1801b1242 0x1e940c587c10b42)) (q (w 0x126c098880500ee 0x127c25b80f90d52 0xba421e859d0ca6 0x21ec19b80fd0af6) (w 0x12fc38d88b50e32 0x1c1c081811d096a 0x15f439186df0e42 0x24c3a547438002)))) (q (q (q (w 0x82426d8047030e 0x37421b870908f2 0x44603b811101c6 0xeec0b0801b04a9) (w 0x16c43a58361012e 0x1d0c3f0871d1242 0x4c440280770222 0x23fc354849b07fe)) (q (w 0x194c3e087a50316 0x12dc24f803f0822 0x16742d080f9097a 0x3f42bd82e9087a) (w 0x22d438c887b066e 0x47425a84bf0e36 0x1b7c39087070206 0x1ac020857d0e46))) (q (q (w 0x141c3c941118002 0x21b40a2833b0812 0x30408d849b0946 0x2a843a0898b00e2) (w 0x1e243c083191242 0x10f42d0859d0222 0xcdc17480fd01f2 0x1c6c45a80010af6)) (q (w 0x1c8438387230dbe 0x1c6443d849f007e 0x47425f84b50afa 0x44603581030082) (w 0x264c2b684cd16dd 0x9562bc83b91166 0x4a19bc1871349 0x20c34c82310882))))))))) (q (q (q (q (q (q (q (q (w 0x4940948085010e 0x1ef40a78153024e 0x2ac24680128107 0x59c265813d099a) (w 0x37434c809311be 0x18541a1808301c6 0xee40c586270936 0x1fac25a810302aa)) (q (w 0x14f427e408380e6 0xd2447c812304c6 0xb5c3f282db056a 0x18a45a0849b004e) (w 0xa542328a970bd6 0x1e8c0bc8ba701ee 0x18cc19b87490106 0x1c6c45a87250bf6))) (q (q (w 0x104439186df1292 0x1c6443d849f007e 0x1e1c25e84b70afa 0x1fc4081811d097e) (w 0x61c14a40838002 0x36460f85eb0e92 0x1d44193891f0182 0x20c17480fd01f2)) (q (w 0x1b7c1e280010af6 0x105416484bf0e46 0x1c6443d849f007e 0x10408e81110afa) (w 0xa52041c06b0206 0x36431385eb02f2 0x4f624f803f016a 0x2cc0a9829f06c1)))) (q (q (q (w 0x2062131c48d010e 0xa5423285071596 0x177214fc49f09b6 0x156c23486ad1596) (w 0x5e42698615079a 0x126c25e84b7007e 0x27f42b843cd916a 0x141c3aa87d3032e)) (q (w 0x11e403b829f061a 0x136c23282951596 0xc345e0429f893e 0xa7c40b84a30ea6) (w 0x1c1c2bd813d079a 0x1c6c20a84bd0e42 0x127c01f87250bf6 0x474088871910f6))) (q (q (w 0xcdc041806b0206 0x1042be87230dbe 0x1d445a0823e853f 0x105414f843d81f2) (w 0x1c6443d849f007e 0x10408e81110afa 0x1e4a14fc06b0206 0xa5423285071596)) (q (w 0x1b7c09e83cd09b6 0x12f439087070e46 0x105425f829f0f22 0xfc39285fb0e36) (w 0x15f438c887b093e 0x40c020811d0222 0x105421e808300d6 0x127c01f811d0222))))) (q (q (q (q (w 0x1042be871910f6 0x1db2020c06b0206 0x49419c406b9456 0x6ac4a787c48107) (w 0x3a437f4111835a 0x1c4209ec76101c2 0x1c40368755048e 0x7a435c406d80ca)) (q (w 0xa7e013871c848f 0x126c24c82d700ea 0xd240de82d280eb 0xf3600989d68673) (w 0x8c221ec01310b9 0x814589439d873a 0x208c07887b91506 0x81600087fd01ea))) (q (q (w 0x63c103c20707d5 0x1ee456184419506 0x219c3ce836d01e2 0xc1c1028927097e) (w 0x1ff43bf80f51046 0x10441980010082 0x1e5c25f80b6840b 0x12fc3ce40b79022)) (q (w 0x1ee40c98a1b013e 0x15ec43380b701fa 0x43fe82050206 0x2de02088111066) (w 0x64c3ce8c170f71 0x2fca2cec8330332 0x1f8442a46158812 0x46c07b84a30a0e)))) (q (q (q (w 0xfc1fe80650f72 0x37424d849f0d76 0x1e7445a887b01c6 0x12fc25e871b0e32) (w 0x304535857d096e 0xc7c05b859d14fa 0x10441980010ffa 0x1d2314c57b040a)) (q (w 0x17ec45a887b10d6 0x3e4392871b0e32 0x208c159858301fe 0x167453e80c10c52) (w 0x1ff4102831f0af6 0x2dc02088330002 0x136425c814480eb 0x25c05540b7830a))) (q (q (w 0x33449d879c840b 0x149c3b844b98182 0x21540d881c51616 0x1f9c1b9823d05be) (w 0x12ec4c1459d857a 0x11442ce879d02f6 0x12e424d8499096a 0x1ff44088a4510ce)) (q (w 0x10407a88230002 0x22d4392862101e6 0x160c38c887b0e36 0x1f4425417b80ea) (w 0x15ec2538185082a 0xffc43d849f0822 0x5ec3bf80d10936 0x1c8c31088b50dbe)))))) (q (q (q (q (q (w 0x160c392871b0e32 0x1f603a80410efe 0x12fc089818b0f39 0x1ff44258077023a) (w 0x1ee403e81030002 0x5ee020807501fa 0x1d403e81030239 0x1e740c5898a8973)) (q (w 0x5ec20984b9069e 0x3f443d87b9093e 0x15ec2c1871901fe 0x43fe807d0632) (w 0x12e21a7c0410182 0x219c1a78797097e 0xd3e020807d0206 0x5ec25f80e50f39))) (q (q (w 0x43fe807d0632 0x1c6c45a84990082 0x127c20a834f0b06 0x5ee2c1871910f6) (w 0x12e425f857f10cd 0x5ee020807d02f6 0x2d04081823f0239 0x1c6443d849f007e)) (q (w 0x204403e80750b06 0x215203ec04102f6 0x10643568acb0a0e 0x212c24d8451007e) (w 0x1c6c45a8499096e 0x127c03e87250bf6 0x20442c1871910f6 0x43fe807502f6)))) (q (q (q (w 0x21ec24f84150082 0x1faa020c5830e32 0x1d600087e91732 0x1a641608b670ff5) (w 0x64c089806f00ce 0x1fa443080fd0f46 0x1d606080750002 0x21e403780671725)) (q (w 0x1e1c07281990226 0x22d424c8861097e 0x1d400085830e36 0x1e1a03ac0010fd2) (w 0x45c0b5819913ce 0x1b7c430857b0946 0x1f600085830e46 0x12fc5bf417b8182))) (q (q (w 0x1264430800100fa 0x1c6c45a807502f6 0x1fb43f4858311ee 0x1df203ac00110c2) (w 0x10e203ec76f107e 0x2afc10d854b08ca 0x41608280cf09b6 0xfac39f816b1349)) (q (w 0x26c0f3804700c2 0x1d1411886ff0742 0xafc16081c50392 0x1df41b382e105ce) (w 0x1b0403e80fd0ec6 0x4143b3876b0ede 0x1b7c03a80010182 0x21ec24f84110e46))))) (q (q (q (q (w 0xaea0bdc57d0e32 0x79e5868bd9185a 0x204c418893b0f19 0x206203ec07d03ce) (w 0x79e3b68507185a 0x1dc426f81b11029 0x1d843ba8b110eca 0x2c3411e87670efa)) (q (w 0xaee6168852847f 0x103c22c820d086d 0xaec58887650b66 0xaf411e854f047e) (w 0x1b9c0208b0d03ce 0x1c64443887b0e36 0x1dba0f3c3ff0afa 0x21ec00081e71176))) (q (q (w 0x1ad20f3c57d0e32 0x265407087ad07fa 0x1e44424881701e2 0x1f40f38773104e) (w 0xfc208857b094e 0x114438c887b093e 0x12fc25b84b50936 0x1c6c45a817b0932)) (q (w 0x1f603a83130afa 0x2cb43b7823f0ed9 0x1b9c03e89ed080a 0x126c228871910f6) (w 0x126425f84b7096a 0x15f438d88b502f6 0x110203ec0750626 0x3c41b687a5074a)))) (q (q (q (w 0x1dac40787890ffe 0x1d4189807d1002 0x22d40bd8499097e 0xefa03ec57d0e36) (w 0x221c03e88ed05de 0x1042be87191292 0x5ee1bd816680fb 0x79e1b38a5f1201)) (q (w 0xfd4106c2a30741 0x1b7c4d2423f8142 0x15f425f87230e82 0x6640ce816b08ee) (w 0xc4e1d1839c8577 0x1d21a7c765121e 0x1f400088f70576 0x11a454987ca8577))) (q (q (w 0x1e4c20485eb0d5a 0x1e2c25180f90a0e 0x64032834f01da 0x37c073803f0936) (w 0x127c3cd87850182 0x221c383809f14fa 0x1c8458688b510f6 0x12dc25f871b0e32)) (q (w 0x11dc2be84b5097a 0x23dc15d80410af6 0x27e03a807d0002 0x11dc25f80fd11d5) (w 0x3b657888130af6 0x10ac15dc4bf08ed 0xaec3c640ed81da 0x1d441880ed01ca))))))) (q (q (q (q (q (q (w 0x27c000807d11ee 0x66415d8788813f 0x3b6400800111ee 0x447b857b14f9) (w 0x1d403e809f01da 0xe76514890e869f 0xe743ff80f9113d 0xdc032811b0946)) (q (w 0x21ec44387090936 0x1c6407180dd116a 0x12f425b87890e36 0x15ec23b82bb0afa) (w 0x1f4076800111ee 0xd3c060804100ea 0x10146154075813e 0x170427c8c5480fb))) (q (q (w 0x1fec272809f870e 0x1c8c36f888716d2 0x21ec24f88610002 0x10403a857d0e32) (w 0x127c443809e81db 0x1042be871910f6 0x10e420388bc813f 0x9403e833b0ee6)) (q (w 0x20e00a80828577 0xeba1a7c3af18b1 0x243c0f482150492 0x1ae40e5823d00ca) (w 0xff618c87e310a6 0x243c1bb81c5075d 0xc643e986b309de 0x220a215c0e701be)))) (q (q (q (w 0x14e41bd84fb0abe 0x8f427781ab18b2 0x37c07383fd0856 0xff41da893c87fb) (w 0x9ac10a43fd8632 0x19448781e909de 0x1ebc3d581cb047a 0xc641fe87b70f42)) (q (w 0x1b21fec0e701be 0x4042438a1f11e6 0x5ac00e802312e2 0x309c24986170232) (w 0x4740a284a314fa 0x1b9c2bd80b516d2 0x1c8c36f88870e36 0xc64081849f007e))) (q (q (w 0x21ec4f6841f01da 0x10403a857d0e32 0x10840ba84da80db 0x22d42bd806d0936) (w 0x127c39186df0e36 0xc642be871910f6 0xff43c5406d81da 0x100c2108b69174e)) (q (w 0x1b406080e50936 0x221c4a4871b116a 0x21ec24f87230dbe 0x10403a857d0e32) (w 0x2e54080406d81da 0x29f40b582950c26 0x1c8c36f857b016a 0x21ec24f803f110e))))) (q (q (q (q (w 0x10403a857d0e32 0x47607683190206 0xe2c2dc81e31501 0x2e426f86ab11da) (w 0x18fc5ca81010bba 0x136c14a84650c26 0x29ac24d8a7d02d6 0x22d4000857b023a)) (q (w 0x1c8c36f89490e36 0x21ec24f803f110e 0x10403a857d0e32 0x1b407683190206) (w 0x1e2c1ce801880db 0x39406f80e716d2 0x1b7c443831900da 0x15f438c80ed0e46))) (q (q (w 0x592036c04100ea 0x2e637388b509be 0x1d843be8a451275 0x3045b481050eda) (w 0x1b7c38d88b50936 0x1c6443d849f0e46 0x40603680750afa 0x287c2cc84190575)) (q (w 0x15f438c888701e2 0x684199411d8082 0x2d40128493023a 0xfc07687230dbe) (w 0x15f438c887b093e 0x3b6080806d00ea 0x178a08ec39511b9 0x15ec0108409088e)))) (q (q (q (w 0x29142a74175878a 0x16dc3b682bd0a46 0x15f438c8887078a 0x5d408e41a18af6) (w 0x29ac0d080f101de 0x1b4628810101da 0x1b7c44387250c42 0x21ec24f803f0e46)) (q (w 0x10403a857d0e32 0x1cba036c075013e 0x1c644928949110e 0x1b400087ff0afa) (w 0x127c3f788710082 0x1fa42be871910f6 0x9ca076c06d0002 0x1dac24f80b7030a))) (q (q (w 0x22d4392862101da 0x1b7c38c887b0e36 0x1b403a857d0e46 0x26aa036c075013e) (w 0x16f41e740758892 0x3b62a08554816f 0x40620a8a51093d 0x440d58a830015)) (q (w 0x2524443821c8017 0x514130822e8023 0xfc20c88ed077e 0x21ec4a48887093e) (w 0x104000857d0e32 0x5d613081e2823b 0x221c46888c10439 0x42be87191292)))))) (q (q (q (q (q (w 0x1b408e8c3b0082 0x11dc46888be8343 0x30ec0d0876d0002 0x189a0d0c06d023a) (w 0x136426a8b41103a 0x10408e84950932 0x1c6c45a800500da 0xfc39186df110e)) (q (w 0x160c38c887b093e 0xe4c3ed40058342 0x8ec19d85eb0caa 0x1ab208ec69d004e) (w 0x51425e84b7157a 0x160c38c887b13da 0x4720d0c00500da 0x126c16b82d508a2))) (q (q (w 0x8dc051411d8566 0x8d416940a38482 0x136c32a81890146 0x11942358393071e) (w 0xacc25e81450fb6 0x17fc02e8637093e 0x3644a185eb0bca 0x3e40d0811d01ae)) (q (w 0x407a849f013e 0x22d430585fb01fe 0x1c64443887b0e36 0x1c9407e87230dbe) (w 0x1403680410b06 0x10e426f819e813f 0x1354232844b0816 0x250c34f849f082a)))) (q (q (q (w 0x27c24a849901b2 0x21ec38d88b50566 0x160c39186df0e32 0x16002806d0082) (w 0x15f438c88870b75 0x10600285190a3a 0x146c28c81d509f9 0x1c644a482f900db)) (q (w 0x291404fc0050afa 0x202440d8579057a 0x106002804110be 0x1aac4a482ed09f9) (w 0x14742be871b0e32 0x14020851b0a32 0x27c2bc885e8083 0x1c6444385190b76))) (q (q (w 0x1aac159881b0562 0x146c28e857d0e36 0x217a04fc0050082 0x3c43d885bb181a) (w 0x1b404f892b0eee 0x221c15882b31036 0x1c6c38c86ab1292 0x146c28c851d0afa)) (q (w 0x60208001000a 0x28ec229829d0891 0x1f7a020c199000b 0x1b60d487c1137e) (w 0x27e3cc80cd0ef5 0xaf4432857906dd 0x4764e1855a8147 0x218a0c4c0c10a29))))) (q (q (q (q (w 0x406081a19276 0xcec1c687da845f 0xfc05c88870666 0x12fc36c86d70da2) (w 0x31c4c5816b16d2 0x1e6404f80cd01aa 0xba40008851045e 0x1452117c0c1130a)) (q (w 0x304036822f0aee 0x8be2db83c50002 0x1240c387ef12e5 0x62c5f281130e96) (w 0x944884235900a 0x1b6c3fb86a5003a 0x121411a87a5174e 0x3040818509100a))) (q (q (w 0x8de0978001101a 0x263436f8105093d 0x1cec37b821c820b 0x8bc11b876b020a) (w 0x1b4428487ee846f 0x9063c484bf0302 0x4117880d046e 0xbd41db8866845f)) (q (w 0x15dc170835d03ca 0xaf4000893b0146 0x274429688648147 0x62211bc0c1057a) (w 0x8dc2bb89d10a5a 0xf140608001057a 0x2f944db82348313 0x271c4034235900a)))) (q (q (q (w 0x16c428284b50fde 0x203c2ea85a106ea 0x15c411a87a502f2 0x3040368509100a) (w 0x8d6000880d1022 0x14242528219101d 0x20344088235046f 0x304036822f0312)) (q (w 0x62440682410002 0x4060806d045e 0x8be58788628313 0x20c211ac0c1105e) (w 0xaf4170893b06ca 0x274432e85148483 0x8d42bb8261857a 0x8d62db80c100da))) (q (q (w 0x2bba14ac5090949 0x203c2ed883502d6 0x20344008509100a 0x8d6060806d046a) (w 0xaee432833f105d 0x2902176c52d1065 0x2744176816d82da 0xaf415d857705c2)) (q (w 0x66411b42bb8182 0x200440885d9000a 0x201c0b589c6800b 0x239428287ef07e6) (w 0xb0c4a885090e8a 0x1e244d484bf0522 0x15dc1d385d9000a 0xaec40688111002)))))))) (q (q (q (q (q (w 0x3040368189046a 0x40d040058002 0xebc1ae85848313 0x3c43da41a1876a) (w 0x7a417981a1046b 0x384074877b1076 0x43ef818901ca 0x8de5c787988313)) (q (w 0x62600281890002 0x1064047853b0cf5 0xa4628487ac811f 0xf041fd81af1371) (w 0x9840d080e101d2 0x9c417c81ab03d2 0xf1415e85b709c2 0x28a0d0c1890aee))) (q (q (w 0x212a051c00100da 0x71429641af8a12 0x7a41ae86bb13b2 0x3a413882f90356) (w 0xaf40d080a301c2 0x62051c1890aee 0x2e3c3cd4019971e 0x39c06f80188343)) (q (w 0xaee03e849a8033 0x107405e85250ae5 0x276411e80eb038a 0x640d084ef139e) (w 0xbe40d581e904c2 0xaf400285b704e2 0x6605181890aee 0x68617084ef0499)))) (q (q (q (w 0x1df4126c0f10f6d 0x37c176c8670772 0x91e12382f885eb 0xbd412380e705d9) (w 0xbe40d581a109de 0xf14270857704e2 0xcf435d4247857a 0x71420e85710462)) (q (w 0x91c4e789d9047a 0xbe40d581e90342 0x28c00c84e104e2 0xaf41e281890aee) (w 0x28e15e8ad68033 0xe140c4c1c50625 0x20ec0f482f905e6 0xd9443980a301c2))) (q (q (w 0xaf400087df105e 0x91e5a687c88147 0x7a44ec81890d6d 0x138413882f906ba) (w 0x90407080e9048e 0xaf409780a30aee 0xc4c49e40a38032 0x20ea070c3631482)) (q (w 0x8c40f483410176 0xc4c2b3893d05e6 0x20e41bb81c50cba 0x1f7c417822f01c2) (w 0x5b2070c2bd0002 0x26e411840e9857a 0x1adc0e2841d017a 0x291c4e789d9047a))))) (q (w 0x6ac13884e10342 0x3842bb82f903d2 0x7144ec40bd857a 0x6ac05e80e90cba) (w 0x28c070857705f2 0xcc2bd0032 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121),(1,32038674289823494663454724),(2,6789226070772770308117),(3,995384038536683655),(5,869295344739180574),(6,119860593524869),(7,76473819184913245789298850),(8,227061500665983),(9,119860593524871),(11,119860593524883),(12,6789226077374068375604),(20,7674638256168252850309),(21,972878685320454277),(22,564565947324812474809859645588),(23,14942110420226847948804),(24,42041460300838040539006814173208412305),(25,633901773084911518939671339176),(26,33551602609416438540615724),(28,162730472669191),(29,571992890830921759),(32,633883637574137177382560440473),(33,49183586029543409494782380415287181316),(34,9076694401758298259591),(38,1477220814515675143),(45,21762140573662811898560516),(53,819740904289386517),(54,824248351939559476),(58,32071479511750318217087240864049373339),(61,30528771416412520993398789),(62,32039854985041848588976134),(64,386605299826227137133964494015745254096900),(65,549711874266461908909560070291),(71,1914073827399426065),(79,1116978479696379925),(80,77378373754336013704224921),(86,62870636581021727692275848),(91,945882908765622169971961856047),(92,27985223757),(95,100067639189659),(98,32038674249289996760563716),(101,2150185499406134381288769466712068),(105,886394688803368382778893836292),(109,6004276602207228641153424965173269),(118,1657394489108856879),(128,4899504136),(130,235852357902357),(136,140200081907766),(142,194071184932912),(144,1612349146516611113),(152,3911115107729827995666),(153,96716463925149483609071637),(156,25636626539),(158,6678405983748827086872),(161,62870599741582824055120008),(162,224307486367822),(175,123324010881761469809598512),(177,1148557008100139191),(178,1603468391099416653),(184,1121496924475826239),(186,10846969271807239315462),(189,999887088877944895),(205,684616416888258584),(207,1878070870179274802),(208,3894695592613393962026910663016596),(209,22951895119),(210,75564874335441879613825181),(211,20737392660),(215,1144051205892194376),(224,10773348923201055662084),(225,15237560097918792671269),(232,6789163015433608175749),(233,224307486367825),(237,1107989974287311011),(241,10846928735012546469894),(243,77380587498735597457416340),(246,95668787273862),(247,100067236438150),(249,633902378470167539329960165406),(250,454914144798801961),(252,9335174032858675683481),(258,62870599701049876713406600),(259,58337681405931763667361952),(261,13209264911147591983142),(262,7121303497298836471967),(263,11363433064927097757716),(264,13209345997383978786886),(267,1148557008569901229),(268,1148557009912266936),(269,23622950944),(270,1720571882586431615),(271,9298064320797154025604),(275,68623383181389618456784274640118792196),(276,864795044384989340),(277,26642669572),(278,572017632392757286),(280,102266259734690),(282,136350046027801),(283,1116978477548445716),(284,633901772863370411977147334708),(287,5192774760216294470220711923540121),(290,128452353101016640017170444),(294,16912728089),(298,9445881484811622006943),(303,402911936165800019398463729708489636888580),(304,76775866172376166591381652),(305,344402313252265481938918461655029602459784),(306,11363649248705133256724),(307,1612349144436236329),(312,1107986675685302447),(313,193519348670496),(316,9445881521099935301838),(318,77378373727310567179542673),(320,7083837984370923372568),(321,3456788386828373837507289138230258900228161540),(322,1783483730447704105),(323,1441187618040832017),(325,623990696688986379089479933980),(326,49183585940410517555925425608540176388),(327,11806208974138932330535),(328,1121489226551590942),(330,136903761666200),(335,841829452516190867991543562246),(343,9999974432),(348,15238406774648604123174),(349,841831266569043628776705114118),(355,22079373332),(358,402911936165812396683125696196599705812996),(364,6752269527285920596103),(370,3911128621273931890692),(377,104465954168998),(381,2892073),(393,869299743725289634),(405,614076294861681134167680811156),(409,1992383481145001558020),(411,23622852625),(412,11363649248705133297709),(413,224851335888900),(415,140200686051509),(423,55314702688530248192221337),(425,32038784983802034472189980),(426,1148524020670759074),(427,1031430430090764457),(428,77378373727300121617735825),(430,851279847053607069),(432,1139514621251829917),(436,1135013217425604660),(440,9150400305011895804057),(444,572024230268207152),(447,14610298723676822274079),(450,1112492474403037348),(456,210015244214303),(459,52510509741202670685055403511607754780),(461,196269604307017),(464,869299742987010207),(468,77078355922229802220986516),(471,860288145685758111),(472,1148522920622260386),(479,210030746918950),(483,74355727132377067843477652),(485,262470491963666834101230706727),(486,981897982156013608),(492,1603336999258103813),(493,1860056471870824489),(496,34564005130160320369675027064963498048),(499,10957937992465178337321),(500,180325276262468),(507,112163609419908),(508,477432693026660356),(512,77378373727307818400473245),(519,130307430383788),(526,1868003),(529,1148524020133937305),(536,12544263407213568270356),(540,1837526928123871308),(542,981897982156128310),(546,30225949715258441121996806),(548,869298643609600157),(550,105562780606528),(551,1148522370866495654),(553,633883637574137181230851162269),(554,1639370194458222636),(555,14093884465204995448865),(566,15495760461860801396750),(568,9371842310234642309262),(570,1958031),(583,1139511323186667673),(584,14631461010),(587,43985028751385),(590,77380661164109754017374368),(597,1837537925454864445),(600,139652943691931),(601,9408830389920510238877),(608,6003840853660961842658400891191302),(609,1139516821281816738),(624,136901949841589),(626,76470756885714495001133084),(631,1139514621721690274),(635,1022658160017017101776014655532),(645,633902378211913112409670434975),(649,123615026522595933922115614),(650,628947895979257966596365500564),(655,77380661434359819338760350),(656,633902378470018916152197423266),(662,9408668240540769550498),(666,1148518522441425049),(674,846783027095174076198778609668),(676,16040706222),(677,27447730180),(679,14094442976987919564927),(684,1914090322020401200),(690,237502699683890),(695,1022418282630906004),(696,9408668240540165546146),(703,76776124413265903276703772),(707,1148557009912176828),(710,38385793097218429074800648),(713,9408668240540568223906),(719,1819523526945357882),(723,2924873),(724,1148555905367113890),(738,349852647469084756942318556027249721770129),(740,8523825222),(743,1153061708313116862),(744,138553767559237),(747,76472712479359561232523328),(750,17614299415390924500222979351278452742),(754,213856219611140),(755,27985149972),(756,216055242866692),(757,218254266122244),(758,108202587359051218980012073),(759,1751958533056086060),(760,222652312633348),(761,27985150020),(762,5192923325110599020957758645354656),(763,4698054685),(764,315286062467817510),(765,3547445),(766,6174588948),(769,3350793),(773,3547409),(774,15717068780756244143063044),(775,3318037),(776,633883637721715641268445642897),(778,262473817026211143490002370566),(782,3449113),(783,14508622630536774728974344),(784,3547417),(785,77380587498732848208527522),(787,1992487067235167412230),(789,187472907206688),(790,3547421),(791,3383583),(794,869296994543485073),(796,4021840617514677665836),(798,11363487112520941248532),(800,55617081717386495296479377),(801,3350823),(804,163283651395616),(805,3481897),(807,3547433),(808,631425893781140035533712720034),(810,1783483730447679532),(811,77078355922229802355146912),(812,1819512527466643500),(813,1842030525603495980),(814,9076667380160534036652),(815,1824016129241759820),(816,227057674608713),(818,1337602078235050020),(819,3449141),(822,108209781782894749682049060),(823,2548009),(825,3137847),(827,414366904007229472),(828,3547447),(831,477902286077402023408285507729),(833,981897982156111924),(835,572017630178050079),(836,56826647002839258682726710021049221126),(837,3350847),(838,477901681466873220910678270105),(843,3547457),(844,756685010740740136),(845,30225949719762040749342724),(851,2695238),(853,229256362475570),(854,1783483732595425356),(855,747675612596985927),(856,58337718299419912026103985),(857,1026900988382969956),(858,900800198816596040),(859,864771401797632064),(860,138548264091780),(861,1143994578694602878),(863,2941269),(866,3514709),(868,3383366),(870,3449175),(872,6174588960),(874,819735405523927094),(879,3514721),(880,2695465),(883,3416421),(884,3481957),(887,2941225),(889,3449191),(890,3481959),(894,15385733114483678085188),(899,3481969),(903,227057339220018),(905,633883637721724649017456173201),(906,77380661434355418943291554),(907,107605761626495690282967060),(910,102762384340328391255310340),(911,13134568224770857803817),(915,15385039458423552778281),(916,6247244619348885847475056300572676),(917,6247244619348885847475057709973510),(918,1117012568181407864),(920,3137893),(921,9445872513899271258316),(930,869296994543542434),(931,202317521879057),(940,9187334333253415149730),(956,1333091880732368901),(961,1603336997244936233),(967,27716837426),(971,76776124413251055037677592),(975,11363649242107861958661),(981,711649014467035166),(985,9334903781686459678748),(989,77380587633867216986079252),(991,1153060607526084765),(993,187473511129126),(995,1153058408301519029),(997,202317387915335),(998,9445881522747390484639),(1000,77378373745326616365760671),(1002,187474115338313),(1003,1026940575633997924),(1005,123324527485179921810645054),(1006,9408979012556504359090),(1015,109963242954804),(1025,1144039663100477509),(1029,421971238626475815890386589443662727397380),(1034,1603411766250586148),(1042,1657384041869484073),(1046,77380661434355418943291456),(1050,633901771793477301443631530144),(1051,122105418783589787358388268),(1052,846777897163571333),(1053,1116972980930379896),(1054,5192923325110599038973807294742688),(1058,58035117751989548841205824),(1063,626473226154834526316784754836),(1068,631425893006340754539904475289),(1076,12987372607541202853952),(1077,2801737),(1078,2801743),(1079,2892057),(1082,725166955476254736),(1083,196270208417840),(1084,869294245831483545),(1085,3383639),(1086,2810185),(1087,3383607),(1088,3456788386828941752405645341575308781704757252),(1090,1153061709319864540),(1091,3383679),(1092,56826191963905616159858828),(1093,833231906056503320),(1094,8707854093673433071668),(1095,42540427792646596840499172609609957416),(1096,7969862735736350122120),(1097,196819964174406),(1098,1148557007965921468),(1099,2810197),(1100,77380439996853246471110782),(1101,2793542),(1102,1535763211088166944),(1104,141304358969408),(1105,141303955308608),(1106,23018995744),(1107,572024230268076064),(1108,25703350304),(1109,833250051756556328),(1110,141295700869184),(1111,188573626941510),(1112,1148519072331514015),(1113,1148519072331612319),(1114,3416405),(1115,2892117),(1116,684613120769458200),(1121,1148518521434791987),(1122,188572418834464),(1123,2891846),(1124,21542699040),(1125,21542600736),(1126,2951771819858194726944),(1127,138551888052305),(1129,1153061709319864508),(1130,1720444884831707191),(1131,4685968426419525910560),(1132,65288783377165563067891740),(1133,869283249036443676),(1134,1992383481144800231428),(1135,7010478906672380321934),(1136,1112492474403037332),(1137,218257822990340),(1138,8006697660043565269044),(1139,8191070527389791625358),(1140,2793769),(1142,25636626494),(1143,69827176530000),(1144,202867278102601),(1146,1153060608666992819),(1148,32039854985043497118449708),(1149,1153058408301527223),(1150,846777897163399315),(1152,9445872513898734166197),(1153,77380661164109754017243289),(1154,1153060609605738557),(1155,6936791021115223023769),(1156,1837662169127927840),(1158,1148522370933645490),(1159,855785096552456327),(1160,180324806459400),(1161,1950085029682249736),(1162,138550545940501),(1163,7305734904839054360711),(1164,130307430523045),(1165,9445872513898734067869),(1166,7969822190145430036627),(1167,6198831172421740118044),(1169,32947139749155317058322478),(1172,3416373),(1174,833258850064728118),(1175,2793781),(1176,1535756613347213332),(1177,306273915075067924),(1178,306275014788022292),(1179,2924885),(1180,454917442997878804),(1181,9334881264245931221140),(1182,855785096552505513),(1183,30527775292244086355132436),(1184,1153060607593250925),(1186,633902376256405123706685505696),(1187,9408843892471847182400),(1188,3383655),(1189,210015244476478),(1190,77380587620352029118365877),(1192,1148554808674230456),(1193,227056533913670),(1194,77380587377133459179020441),(1195,19647258416744840497987604),(1196,7969898750789071044753),(1197,1121498015665127448),(1198,6789163015433339699335),(1199,9445602263833815408807),(1200,30527775292244086959185958),(1201,65288783422205409042309253),(1202,103367068692160170445291524),(1203,3383375),(1204,2940998),(1205,571995639945551913),(1206,8523825225),(1207,633902376256405123706484179104),(1208,360328106927718408),(1209,360328107061936136),(1210,9445881522749001547998),(1211,4686022467965317169190),(1212,549711270910478344306996428942),(1213,8449437548707872874653),(1214,101167217795220),(1215,3449129),(1216,1387141674270367780),(1219,109960827117640),(1220,1396149973036736550),(1221,9150400305011962880148),(1222,3514711),(1223,7305698876043176247431),(1224,10920927384338698674214),(1227,11437553318590417379366),(1228,22817447965),(1229,1026930679088717888),(1230,22884876320),(1231,27984953364),(1232,2693539922472390148104),(1233,42540427792647504272580475207966507036),(1234,23622582289),(1235,186923755470921),(1236,98966516727829),(1238,22817251348),(1239,8191210155471317229725),(1240,1026930678283411508),(1241,1026930678417629238),(1242,846777897297813668),(1245,1950092727203282982),(1246,180324806475784),(1248,328800158341013512),(1250,486439342659993632),(1252,1477236208484032582),(1253,1157562008733728868),(1254,10920927390936103985190),(1256,828761849185280148),(1257,1387137825643986969),(1258,3481929),(1260,1121499673590669476),(1261,1121500773102272665),(1262,633883637795511625312764182688),(1263,105563585519641),(1264,210015244238899),(1266,186933889433620),(1268,14905541226988472623148),(1269,1950087779065298969),(1271,22818627676),(1272,6174277652),(1273,50581897388057),(1274,9224227824150620070042),(1275,9445881522749001547966),(1276,1531363521752711221),(1277,9408965508355497320607),(1279,55617081744409742328004743),(1280,16912711773),(1281,43985364631620),(1282,2793545),(1283,65289410679057909577621637),(1284,105563719991351),(1286,43984022143005),(1287,7969822189595405721735),(1288,7969898764533369086097),(1289,22818234460),(1290,828750302635261961),(1291,9187383865151929393300),(1292,11806208974137992675345),(1294,572017631184797744),(1296,9445872477612233072813),(1297,32038674240281149647765508),(1299,14094924830807066984510),(1302,633901773896608790579537944754),(1303,633901773859715317825550090421),(1304,1148557009912316094),(1305,419245490346004150271289614525277229457428),(1306,25636626554),(1307,9408979025203304448222),(1308,9371810785588147454110),(1310,633897540553135672388972970128),(1311,186923755315220),(1312,869298644079460514),(1313,819754098428919829),(1316,9445881522749001416894),(1317,12544812889798481444884),(1318,7379458821942680289296),(1319,202867278102598),(1321,495455339215716390),(1322,435612606965040863805064487948814198652934),(1323,1535786853340037188),(1324,7221171720671603680784827072421956),(1325,6936804533563037032601),(1326,633901169285962898889598427296),(1328,202326179414064),(1329,102768140539723291307712580),(1330,14905446628856040955950),(1331,247726568686919684),(1332,195719848296484),(1334,9150400307211321409636),(1335,4058738588918745473062),(1336,633901771793477300343650123924),(1337,1022420481855627428),(1338,62870636594538024132477063),(1339,1076482369484226719),(1340,77380661434325732129390767),(1341,3022921),(1342,9150413815810844991636),(1343,77380661294707545201705119),(1344,196819964174374),(1345,869295344739205279),(1346,19647332235249081842532393),(1347,12544939030732102008852),(1348,9445881505701805949087),(1349,1612358492365447209),(1350,9445602261634725044384),(1351,1026919681288339477),(1352,196819359965222),(1354,196819963764774),(1355,224307486343249),(1356,1121522214182125632),(1357,1531349228101337141),(1358,138548129177641),(1359,6494006103054195196039),(1361,725163654659670032),(1362,77078245219249011094184093),(1364,10330361346455935025169),(1365,7969930299079092404295),(1366,16912924830),(1368,24696938544),(1369,130881605044285370578313236),(1370,9150454357554480742416),(1371,7121280982050014674960),(1372,69825095778336),(1373,9076667380160534036639),(1375,23623065632),(1376,1153060605445120093),(1377,869299739899117598),(1378,77380587633862830215102636),(1380,62871780364728738858016908),(1383,7261600345620172452029020454772837),(1384,111225234138651546303971404),(1385,981897982156210240),(1390,1144034165945630846),(1391,77075810226509981069869081),(1393,5030552625516973389041000359534712),(1396,196821105025094),(1397,58337607596435821894566047),(1398,435807185773826451725500874887),(1399,8523423776),(1401,7220800292717316084018185115123748),(1404,1148524020670595096),(1407,210015244632155),(1408,195720251220004),(1410,14905446628855839596585),(1411,24025776135),(1412,1261030437799796741),(1415,1139516820879220884),(1416,1139516820879220900),(1420,227056533913673),(1421,881490688558824548731148017732),(1422,14094897809210108141600),(1424,124826276825636228139827244),(1425,10920927381589449711621),(1428,23958618180),(1429,195720251220036),(1431,51509734933032306834079185529227755524),(1433,9335169515514481582200),(1435,4685968446210735267881),(1436,13134536697922923634724),(1437,75264044833085625088704680),(1439,2941239),(1440,224853684822022),(1441,1148557009912430780),(1442,74959193782878819228614776),(1443,1837526927318188052),(1444,103366442524835),(1445,360305564053569544),(1447,9150292209824074612856),(1448,28790456352),(1449,77380587633837538762530870),(1451,1117018613011644497),(1452,1396151622304153647),(1453,196819158704207),(1454,1612482187222442016),(1456,515040184581669561794747834510),(1458,69825766866982),(1460,23622852637),(1461,104465954168871),(1462,21761550277852453192908804),(1464,65289410679057909309145233),(1465,534850852282878424056894652432),(1466,65289410679069454651039877),(1468,9224480046622554079378),(1470,8523423806),(1475,9408979023553499766974),(1476,9335174032858675683512),(1477,2147721236),(1478,3383369),(1479,4362313748),(1480,486439341653229585),(1485,62870636653085369849487496),(1487,53199193144132843315724369),(1488,77380661164111953577377951),(1489,14831321108),(1490,43984827621405),(1491,193519415730207),(1492,6789122481387425898629),(1495,16040706215),(1498,55530236444692),(1500,1855527031841275912),(1501,486444291670442004),(1502,1657385141381111825),(1503,195720318328868),(1505,27649384477),(1506,1535760461839351828),(1507,270245118056046612),(1509,23622574097),(1513,1387144422915194909),(1515,1148557007965921437),(1517,6107168788),(1518,32644723813277031559643172),(1519,5030572427419408971849792916439160),(1520,9187325324955051303060),(1521,9187347846801680384148),(1522,6789163014883583885457),(1523,1873523836016951304),(1524,9187451432340278157460),(1525,1441187619047604255),(1526,2924614),(1527,2941001),(1528,193519415459869),(1529,32039854985043494433767428),(1530,23623639132),(1531,1878068121399910453),(1532,306277763567206420),(1534,188574767816774),(1535,1657385141381111849),(1537,7969898764533436194951),(1538,571992890965098528),(1539,1724936938177921114),(1540,9335047910074916995096),(1541,7969898764534040232089),(1542,1148518522240155807),(1543,86871619592216),(1544,7084382990299143077928),(1545,1000352269719158943043713048608),(1546,180325209153604),(1547,3557023773),(1550,981897982155882520),(1551,9150413810862572863633),(1552,11363649242107862130708),(1553,4685927888524717457449),(1554,1107986125795221657),(1555,1918587497650908610564),(1562,2891849),(1563,30527590802285351592599560),(1564,1396149973036736553),(1567,38387453470820997590679577),(1571,55531511816233),(1579,23623073865),(1581,349852646556287192490701929761965796819079),(1582,32644723813294625893433412),(1583,1603336999258267693),(1584,32038489804367259345674244),(1586,414366903872913440),(1588,1441187619047604249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x263437a873b077d 0x62c16c40a38d9e 0x2df42848804817b 0x400c880d06f6) (w 0x14c452540e185e6 0x12d445a888d101e 0x21ac0bc86d10d96 0x203428488050fde)) (q (w 0x15c445887a50002 0x1f0400280e11022 0x1f0c52540e18032 0x128460540e9900e) (w 0x201428280e882db 0x7542848001101a 0x64406800501c2 0x1afc57440e18002))) (q (q (w 0x20143ea849a8313 0x141428488071362 0x6ae000880d0a72 0x14244028b6b01d1) (w 0x6ac40883a70a0a 0x6440680e11002 0x2032002c001000a 0x4002830f0602)) (q (w 0x8c42d48aa4800b 0x2c404b8a408033 0x12243ad82a907d6 0x20ea070c7df08f2) (w 0x37c07382dd13fe 0x121431540e98226 0xa9405841ab934e 0x1cb211ec231045f)))) (q (q (q (w 0x5943ed42418996 0x157c19d88b50dce 0x1b442df80d50db2 0x2e3c5b48ab9180e) (w 0x91e0c084bf070e 0x59c0b084cb0259 0x29f407480df04da 0xdf446640e98776)) (q (w 0x1ec29585f10cb2 0x1d6c244829b1722 0xd7c12c80e90322 0x1dc3ef834309de) (w 0x12fc0c081ab108e 0x1ee00083710f32 0x12fc0c082af1315 0x3a600083710f32))) (q (q (w 0x8c441d8411131d 0x72415f82c10da2 0x30417382e1038a 0x137436c88b50932) (w 0x3a40c8875b0912 0x6ac423807700f6 0x3e407f824710ca 0xdc43cc84bf0302)) (q (w 0x1e6203dc0010fbe 0x3a625a84bf1236 0x1ec096c0f50ef5 0x1ee0008863103e) (w 0x1ed216cc29b0eb5 0x207c03d82ed81fa 0xf7c53a407b8002 0x5fc23c80e10eb6))))) (q (q (q (q (w 0x19436c84d909aa 0x12fc24c883b116a 0x1e6406080df01ce 0x64c1b8898b047e) (w 0x3f407a87b50ef6 0x218c03d882f06ce 0x1400087df103e 0x1860308aec80f7)) (q (w 0x38633084131771 0x27ba17ac37314b5 0x149c36c84f5116a 0x1d6c2448b9109ba) (w 0x60425f856f17ca 0xabc0e582f50f32 0xbd43cc84bf0302 0xfda157c0010396))) (q (q (w 0x141c2d984f508b6 0x1a34073856d0a62 0x1d141738a7305be 0xabc417836706ae) (w 0x3f407a87b50ef6 0x1ec42881cb10c6 0x1400087df103e 0x2861d080a080f7)) (q (w 0xcea0e5c0051041 0xabe436843901fe 0x126c276802314cd 0x109435188b50dce) (w 0x241a180c4df082a 0xc661ae8231057e 0x212409784850601 0x315a19ec4e30ba2)))) (q (q (q (w 0x269c45a86d9097e 0x212419e879b097e 0x141442941cb8396 0x1ec284807b0396) (w 0x204c0c08aee8397 0x6aa19ec8170f16 0x21aa0d5c4bf0302 0x23b21abc41517fa)) (q (w 0x6041c38ab9180e 0xd5c3c88827097e 0x6ac409433d867a 0x13a21abc8170f16) (w 0x17542d6852717da 0xd7e25a84bf0f3a 0x10541af889b134d 0x2ef21afc40309be))) (q (q (w 0x27dc3a985370912 0x1eb438383bb17ca 0x175426c80fd0dba 0x209c42584bf0302) (w 0xcf41ab835f0f22 0xd9c4be84ef05ea 0xb8c2b5856d05ce 0x10540c4849a85c7)) (q (w 0xd5e40b89b30313 0x43c15f874507e9 0x2e242ed8b4905be 0xbd419e836386ce) (w 0xe141b3833c86cb 0x126a1b2c2f506ca 0x209a1b7c403140a 0x3041b78791171e)))))) (q (q (q (q (q (w 0x212a1b8c2f506c6 0xdc42b3857506be 0xb8e17a82e306ca 0x6042428c3509b9) (w 0x20a41b2c4bf06bf 0x1e4c42082e706ce 0xd7c414437185ea 0xbd43c984bf06c6)) (q (w 0x1b440c0882886bf 0x10541af838506ce 0x21043c98371097e 0x2722171c2f505c6) (w 0x137c20a84ed0b4e 0x205c4d9835f890a 0x296449b8a6286c7 0xd7e201835e86e3))) (q (q (w 0x21b457943778362 0x1b9c366859b0b32 0xac439a87370d56 0xc6448385c104b2) (w 0xcf429c838706e6 0x137c0e281b10352 0x161c2078b428633 0xe1659484ec867b)) (q (w 0x174244829b0149 0x182430087530122 0x17ac2f4860b17ca 0x106c20c86e301f2) (w 0x3f43d686d109b2 0x12fc0c083850812 0xdcc277879104b2 0x209c18c884b067a)))) (q (q (q (w 0x7141b1810303e2 0x137c17181a90362 0x24607e87ac80bb 0xf142ed888f0326) (w 0xd8c0f8837700ba 0x72c17181a90362 0x315a02ec00500f6 0xc664d380a5916e)) (q (w 0x209c3d685db0141 0x2ed43c88b8f01fa 0x30407282dd06c6 0x7140d881a900ba) (w 0x1403d81cb05c6 0x2bbc0b5895c80bb 0xcf416088550d66 0x7240e28373120e))) (q (q (w 0x231c62b40a19082 0x12fc0e2c4150353 0x1e4c07280a08393 0xb8c02e88410392) (w 0x14140e5807b000a 0x2ff424f405d80f6 0x1ec284805c8143 0x72e320875280bb)) (q (w 0xc020c4c4030311 0x100c3be8485092e 0x1442988211092 0x42c1ab42dd80ba) (w 0x8644118aef0202 0x42e201876d094a 0x6a424281350601 0x100c3bf818915de))))) (q (q (q (q (w 0x129410c80f5082a 0x17403d80050216 0x3d43b9410b85ba 0x174002810b102e) (w 0x206407a87748217 0x141402e80050216 0x3fc123405d80f6 0x5ac4f8410b818e)) (q (w 0x21ec1574135896a 0x1ec284805c8313 0x14f40f084fc80bb 0x6a652b849480f7) (w 0x269c123cc150289 0x1b3c19d88b513aa 0x21ac080801f0d96 0x1a8460a410186be))) (q (q (w 0x3fc08042dd8cc2 0x201c00287ff01f2 0x142402e89b1100a 0x141402e8001101a) (w 0x17602e8001101a 0x1cb2080cb1b0929 0x12cc39642e38252 0xd5e010849a8603)) (q (w 0x207a1afc507108d 0x22ac002831b025a 0x4b60f8800100ba 0x4b43ff80f50ed5) (w 0x4002805d1156 0x1cec513400583e2 0x127c367898d0dea 0x1ed202ec4190a86)))) (q (q (q (w 0x211a096c0f11166 0x1334120431b882a 0xd8e25289508483 0xd9c1d4810f12dd) (w 0xfbc29883a086ef 0xb3c27643938b5e 0x22d437386ab0936 0xe560df8934859f)) (q (w 0x6fc394838b016d 0x1b1c2fd82db04ca 0x126c4cf86910e6a 0x4b6158812c816f) (w 0x3b21cec00110c5 0x70c35e40ed8512 0x20ea0e1c49b1272 0x17ec52a43a9824a))) (q (q (w 0x104c50143f78d2e 0x2d04249843908fa 0x199c38243fb800a 0x102e2fd856487fb) (w 0x2e42210c3af0eb1 0x1424424442b830e 0x111e06b8b8e8883 0x126c5838ba70c4d)) (q (w 0x275445a89490dba 0x10544e486a30d42 0x112e26f8403090a 0x214c00282e90882) (w 0x25ca22dc39d0206 0x1d740248413030e 0x2f940898145119e 0x107c00280c11682))))))) (q (q (q (q (q (q (w 0x26644978bd28827 0xcec12344698566 0x24d436181bf13aa 0x3fc0c584130936) (w 0x11a43cd8aad01f2 0xc6420180051042 0xc94429845b0882 0xdbc2204247873a)) (q (w 0x344429839d0827 0x91e123877d000a 0x742212c87d0849 0x30d45d3445b8316) (w 0xe74282824688d7 0x11de5c68662848f 0x283223ec2c51075 0x23640b58191089a))) (q (q (w 0x209c25080770236 0x121e1238830889b 0x125e0898a171499 0x1054435855f115d) (w 0x1104253c53912da 0x91c00088ad0967 0x122426e4247873a 0x1bd439d821c8973)) (q (w 0x267210ec6cf131a 0x5f64cc84bf02fa 0x9521d9c3b3135d 0x95618685710442) (w 0x179a186c17f1419 0x11244b744bb896a 0x66422483f489bb 0x13760cc84dc89d3)))) (q (q (q (w 0x13741d5829d07e5 0xeae0208792853b 0xeaa26ec5091081 0x21221d5c8190fa6) (w 0x12cc1ce44f5894e 0x14141b788528967 0xa72220c0d10882 0x35c209429d8332)) (q (w 0xc843f1829d0f36 0xa74220877c853b 0x12cc433850510a6 0xe741238005090e) (w 0x106c20c8bf2848f 0x104e0c389c0853b 0x2d12163c2c71221 0x258c08d8a7d00ca))) (q (q (w 0x3f43cc87b50316 0xa9410a444188d2 0x71e038834f038e 0xd3e20a821d093d) (w 0xf142f0448790ca 0xd3c42344b38b6e 0xb145ef44fb8002 0x1ed2291c18b1166)) (q (w 0x2e943cc852308d6 0x13ec43288ad090a 0x4423877b0946 0x220400f842689f7) (w 0xd241a2867913aa 0x126c5fc86c70d86 0x25b2213c2b3126a 0x3e4213807d0b32))))) (q (q (q (q (w 0xe1c20a805d01fe 0x4253884680fb 0x22b42518440884f 0x1427d881f084e) (w 0x81a213c0010ef6 0xe94541893d0986 0x81e00087df0326 0x24e424c840905c9)) (q (w 0x85439a81b1116a 0x7a41bd83df11da 0x3ec43680f7121e 0x37426f821d1076) (w 0x6640e88a7d0182 0x81c3da8c170f32 0x12cc4178077000a 0xaba103c001048e))) (q (q (w 0x1aac366879f0b32 0x1cd439b85fb0172 0x137c15988ed0e7a 0x1c043a3421581f2) (w 0x9fc15489490eb6 0xdec17783eb1502 0x141b68539042a 0xabe0608001048e)) (q (w 0x130c346824f159d 0x1d6c15480b30286 0x136426a817f08f2 0x1af445a89490db2) (w 0xabc3cc8999097e 0x91c002819314fa 0x93e00080770fbe 0x1e640cc82af14f9)))) (q (q (q (w 0x207c12787b5182e 0x4259882f040e 0x9c24d4207800a 0x24a445a82d70e3a) (w 0xaa62838850849f 0x167a103c001040e 0x1c3c32f8137066a 0x1af4241847f0c5a)) (q (w 0x12fc0c08bdb0d8e 0x35c1a58999174a 0x20ec26f845b0f32 0x22cc48782b1058a) (w 0x11b209bc8650772 0x10e424f853b0d9a 0x102419d829d152e 0xabe45a80b90936))) (q (q (w 0x12d40a880850eb5 0x2e9c26c811f0912 0xabc31886d902b2 0x47e0bc8bdb0002) (w 0x47c045842f122d 0xdc487837b01ee 0x29f406080dd1076 0x1e641ba80770236)) (q (w 0x1409b87b5182e 0x1f7c4328571048e 0x1a5c5f5408b8002 0x243208fcba70dc6) (w 0x47c1bd890f08fa 0x65c3ad84890536 0x305c3cc88650116 0x400281370f6a)))))) (q (q (q (q (q (w 0x196434b82868117 0x23345d383450dc6 0x1d6c1bf84890536 0x3dc0cb85eb0be2) (w 0x22c00d81d101f6 0x1ed460b81790f32 0x15c41198005026e 0x445688650fbe)) (q (w 0xa6c1ea411f840e 0x10b40234137830e 0x4dc3ad8c5b0126 0x62c08d898903aa) (w 0x12ac07c833a855f 0x1aac16a879f0932 0x141598929116a 0x102414e433589be))) (q (q (w 0x137c4918bbb080e 0x12641e48bc4885b 0xdf421684b717b6 0x21b43da80f9055e) (w 0x1b2c07e8b59093e 0xdc19a86910ce2 0x74406080dd1076 0x1e64159807714fa)) (q (w 0x219408f881f08d2 0x40028207115a 0x10b40c582ec885b 0x47c40f84690f32) (w 0x410388ad000a 0x1dec21380010552 0x104c3ad411f8002 0x81e08a804900e2)))) (q (q (q (w 0x3f43da818b0182 0x400284690f32 0x3e417244138806 0x1b6407f8c1509aa) (w 0x1b0c45a81bf13aa 0x100c209849b126a 0x452209c485000a 0x1ed40c580c10426)) (q (w 0x24b4234879901fa 0x127a109c001000a 0x126c35e887b0636 0xd240e0431b8002) (w 0x4c20e0c2d505ae 0x1b1424f8499096e 0x704331866b10f6 0x10140e0c5e50c76))) (q (q (w 0x84c07f80f90636 0x222c42384a30826 0x47c49682b303e2 0x84e00280010ef6) (w 0x1cd218dc4070c29 0x1744768439033e 0x10241ca405d89be 0x61c4658136833f)) (q (w 0x171413182e2826f 0x2ccc0c580770fbe 0x137c0f084f685c7 0x19e42fd82f10672) (w 0x78615986c70d7a 0x8f209bc489026d 0x122c04c83b30286 0x4dc3ad82e3099a))))) (q (q (q (q (w 0x1ed40c580770fbe 0x1ba45df423d81fa 0x6f429582e38cd2 0x3fc2f586550672) (w 0x178411e837d0706 0x84c159831f048e 0x1dec49684690f32 0x40f8811f1116)) (q (w 0x1406c80c90182 0xce600082130552 0xbc424f81d50d5d 0x24c19a86710d96) (w 0x1d6c06e80e31076 0x91c09b823d01fe 0x11a43cc821300ee 0x1415980fd0f6a))) (q (q (w 0xce40f8888b125a 0x47c18f85e10b6e 0x31211ec0010ef6 0x2fe449a8349037e) (w 0x61c1eb41bf8566 0x24a4122869100fe 0x6f429582930cd2 0x181432a834904ca)) (q (w 0x101c20485e50bd6 0x1423480f9037e 0xdf41c180ff00ff 0x24b40f8888b047a) (w 0x43bd811f0672 0x196c5ed8908823f 0xaa20dfc3490792 0x47e0008213023e)))) (q (q (q (w 0x158c2b081c3016d 0x27a205bc2b70636 0xa242ae41c38be2 0x1e7c1fc84d88427) (w 0x1b1c45a85fb0db2 0x8f60c280d10862 0x1962122c273093d 0x17c41a284e70426)) (q (w 0x1e7c16a89d30936 0x17ec45a870704ca 0x136c37186d90dba 0x614068823d08fe) (w 0x113a109c0f301de 0x84c15888b30412 0x178407887b50772 0x41e280f5103e))) (q (q (w 0x27d2104c11f000a 0xa8c3a28075001e 0xe940c783eb127a 0x207c3da8075860e) (w 0x20bc1b680f501e2 0x1e643ef82470412 0x4002811f02fa 0x8f65ab84da8413)) (q (w 0x2292132c8b50db2 0x11142a5849f152e 0x9ce07980ef0042 0x43431086e30479) (w 0x1264228885104e6 0x6145ed82650936 0x1d211ec85101a2 0x1ed411e882f06da)))))))) (q (q (q (q (q (q (q (w 0x82407a80f1103e 0x1408f817d0f32 0x1d600087df048e 0x48c347862f02b1) (w 0x1964312808d050e 0xd1455c85f10bd6 0xec1c680fb0692 0x65c0c5875b0f6a)) (q (w 0x2194223879902d6 0x1cd2046c0d90192 0x176476805d0172 0x17208fc4c704c5) (w 0xacc1c380ff1682 0x3040468a7d125a 0x236000800510ca 0x190c29380ed03c5))) (q (q (w 0x126425a81450b6a 0x1ce41b088b50e0e 0x23b45b282770e6a 0x10bc1bd886d008e) (w 0xba448781e9043a 0x1d43ef824703e2 0x19408d84a3006e 0x74453e80dd1076)) (q (w 0x1443284470f32 0xe1c10a40378002 0x219401b881f0247 0x24b201bc001000a) (w 0x443280050246 0x8841e04159811a 0x15b42d2800f05ee 0x207c25a85b10ace)))) (q (q (q (w 0xec07e834313e2 0xdc0b5818b0f6a 0x111c3cc808d02b2 0x1f7c123800510ca) (w 0x3e1e280750002 0x211c2518403040d 0x135437a8b5a806f 0x62443686d70d9e)) (q (w 0x22bc436408d8872 0x12dc0a2829d0a76 0xbbc0f04159897a 0x14a433c8189165e) (w 0x6a436386bd0a56 0x5642f582b3092a 0x36407f8b4109be 0x122c11741a98192))) (q (q (w 0x9043968a7f0132 0x20da0f1c7df023e 0x4dc295820786fa 0x12a40f1875b0856) (w 0x5640d48407011a 0x30403a824709be 0x3242f880d70f32 0x1407f8b4101b2)) (q (w 0x1dc00080fd0f6a 0x29f4496800f006e 0x4da01bc0010182 0x17ac2b8823306fe) (w 0x3f407d881f125a 0x65c0c5875b0f6a 0x35c06c8799006e 0x43ef80050192))))) (q (q (q (q (w 0x22c2514037801e 0x1e640e880dd17be 0x29f412a87b5182e 0x1f7c002881f125a) (w 0x1de2db80750002 0x2a5c03f837d03c1 0x1b6424c84d516b2 0x137c19a81590ce2)) (q (w 0x67c19d85eb0566 0x1dc07f80f9000a 0x1de01b800f0b6e 0x157425a85271109) (w 0x1b7445a87070932 0xa6c24484db0db2 0x305c3cc81970eb6 0x5ac3ef82550f6a))) (q (q (w 0x1ed40c5879880ff 0x1fc40f80fd08d2 0x4007803700ee 0x3e03a8247000a) (w 0xde45a86d90971 0x6744cc84bf0eb6 0x20d403bc79902d6 0x43ef881f0082)) (q (w 0xd6c1d089dc80ff 0x22e0c9823f06d6 0x1fc046c0fd0f6a 0x7c4007882f1116) (w 0x1d43ef8247000a 0x12007c0010ef6 0x151c180407d80fa 0xeec2e685cf0ad2)))) (q (q (q (w 0x16b42d8852f06c2 0x234a03fc5a10fbe 0xd8411881a98a62 0x211a0f0ca890766) (w 0x24b440f8507090e 0x1dec00788510b6e 0xdd42b841e38002 0xec428f42098fbe)) (q (w 0x234c2d88531098a 0x15e42d08209045f 0x1e62104c7df04aa 0x9543da8209182e) (w 0x207c49681e310ca 0x1d43ef8247000a 0x400788510ef6 0x82628384a283c7))) (q (q (w 0xfdc11fc73d11d9 0xacc00781f10686 0xe1c00280f901fe 0x122c0a1426383c6) (w 0x168c298872d0462 0x98c2d885b50b4a 0x30408a84a3023e 0x11a43cc818b0fbe)) (q (w 0x1d6c03880fd0f6a 0x1d40078851026e 0x78c1c38005048e 0xd7a08fc0010ef6) (w 0x3c428811f00fa 0x45203ec1e30002 0x1c40c580c10412 0x214409b875b0ef6)))))) (q (q (q (q (q (w 0x11a43cc8387001e 0x78c00280fd0f6a 0x120c590411f8002 0x1b641a4894b09aa) (w 0x1af445a83f7110e 0x12d408f84990d8e 0xe1c07f80f900fa 0x78c159800f03e2)) (q (w 0x14bc120407d800a 0x1fe2d0807f0b5a 0x1fc263824103c1 0x1ed40c5807d10ca) (w 0x78c23480fd0f32 0x1d43ef8247000a 0x400788510ef6 0x1b645ab84d680fb))) (q (q (w 0x5ac4cc84bf116a 0x1f7c02088350f32 0x47c046881e823f 0x214403e882f1116) (w 0x140f8877b001e 0x1d400087df048e 0x11fc45485ba801f 0x84c2b080b70a7e)) (q (w 0x3440c280f317b6 0x236007800500fb 0xac460681e50a91 0xee42e584cd0426) (w 0x21942d085790f9a 0x3c03a8247011a 0x236000881f000a 0x8d205bc17d0f31)))) (q (q (q (w 0x236000800f011a 0x22d44cf829f05b5 0xf5c348811f9252 0x4046823c8287) (w 0x3c07a8005001e 0x266425f8036811b 0x63c3ad879903c7 0xc1c41a816b032a)) (q (w 0x207a0f2c2350fbe 0x20bc0f2820981ea 0x403a800f011a 0x5b2007c247000a) (w 0x1eb203ac18b064a 0xa2434341e5894e 0xd142f886590a82 0x8f601d80fb0692))) (q (q (w 0xf4051c0a3093d 0x32411e8627007e 0x209a01ec00501b2 0x222c4098509069e) (w 0x7c4000803d047b 0xf6123800f0bb6 0x98e28484a70ee5 0x194132c58f0235)) (q (w 0xb140b88a1c80cb 0x125c35a84890536 0xc3c22d818b017a 0x37403286b4817b) (w 0x1e440c5845b017a 0x142238539069e 0x1960078509061e 0x196c204863901d9))))) (q (q (q (q (w 0x136c54b847f0676 0x1af436b87010936 0xd241a284bd1642 0x3ec07b8bdb13e2) (w 0x140bc803b071a 0x142403281e4817b 0x47419b4065801e 0x98a076c4890536)) (q (w 0x205a032c00f00ca 0x62c0b68171894e 0x1db43c587a7064a 0x1422380bd00ca) (w 0x411e803d001e 0x91c00785db03e2 0x71c54f86ba807b 0x108406e8085054a))) (q (q (w 0x1ee408981d10ebe 0x2e9c024816b030e 0x275436b842909b6 0x21ac4e586cf10f6) (w 0x2e943ce84150896 0xc94284884b090a 0x228c3f3877f1046 0x91c2ea8005007a)) (q (w 0x93c39a403d801e 0xe1c15988ed042a 0xd145ac865880cb 0x1cf41fb86790692) (w 0x2d042f888ed00ba 0x3fc15981f101b2 0xf41c3800501f2 0x2f42538064817b)))) (q (q (q (w 0xf407c80ff000a 0x1ea4253844c817b 0x3f405e888b0ede 0x176c00281f10002) (w 0x2f601e8247001e 0x1d7c024818712e1 0x62c1928be50226 0x1ee403a884b090a)) (q (w 0x11a43ce877f01fa 0x1754002803d1146 0x304123800f017a 0x212c24981c482db) (w 0x1dfc234879d00ea 0xf445180fd0f72 0x91c2ea80bd000a 0x13520b6c16d001e))) (q (q (w 0x1b6419d8c15028a 0x1b0c45a801f13aa 0x3fc24d8935058e 0x7020e3c48501f2) (w 0x3e40e384050806 0x1d4425816d01fe 0x11a407e879d0f72 0xacc05e88a30efe)) (q (w 0x175400281f1007a 0xaea01ec00f048e 0x1b6436b88b50cc2 0x1d65ed848509b6) (w 0x190c1df817511d9 0x221c36c84db152e 0x2f635e88b51292 0xd144f0838b037d))))))) (q (q (q (q (q (q (w 0x47c12788870dc6 0x43430d86190c42 0x2f424d871d0042 0x2f6c07a81f100fa) (w 0x61407780f300ea 0x1d6002803d01a2 0x6bc282836f1395 0x3c12385d500ea)) (q (w 0xf6002803d01a2 0x129c03ac509104d 0x91c2ed8001115a 0x125a01ec00f007a) (w 0x14e40768753032e 0xc9428484a70f22 0x1406b80c1001e 0x5b62848772817b))) (q (q (w 0x1406880bd04c5 0x142440b40bd801e 0x6be18788fa82eb 0x9dc04982c30781) (w 0x243c0f4891705f2 0x125c0e880dd0d6a 0x127c03881970822 0x14e4076821d0ea6)) (q (w 0x165428484a50f22 0x3c0ba830f0aee 0x129c2db83c5007a 0x192038c005088e) (w 0x1c425380ff01f2 0x402032c005017a 0x22d437382cf0b2e 0x224c29e80d280e3)))) (q (q (q (w 0x137c03886f11522 0x2f606c84150806 0x1c435186f10421 0x34e20184df1776) (w 0x137c03886cb10d5 0x11ac3d741018806 0x1f4c42a848504aa 0x165425281010a0a)) (q (w 0x70620f830f0aee 0x141440c80bd01a5 0x1420a81f10382 0x19401e8247001e) (w 0x86c55f829c817b 0x1b2c36c80d3893e 0x2efc16883d08383 0xdd41bd85af0a4e))) (q (q (w 0x12a42b886970a3e 0x1b4426c829d0dc6 0x1b9c05c80710926 0x1406480d90382) (w 0x168426f8577061e 0x14240d784a504aa 0x5e401e800f048e 0x10fc2688278838f)) (q (w 0x27c425a87330876 0x5e460b8791038e 0x1f3c2d082550f5a 0x137428484a51096) (w 0x140ba8505035e 0x19401e8247001e 0xa540d740bd817a 0x272403886a2838f))))) (q (q (q (q (w 0x2154401848509be 0x212c20a884b0a0a 0x3c01e80650a12 0xfea032c005048e) (w 0x71425e84b701fe 0x241416a41d1817a 0x281423b81d10932 0x1401e80bd0566)) (q (w 0x74612380650b42 0x92c128842b0395 0x16bc19e84b50a4e 0x16841b081ef0b62) (w 0xc9428487cf0a0a 0x49422d86b48397 0x16b4399845f029a 0x1ad20f2c18b12ba))) (q (q (w 0x7942638017001a 0xeec51884cb099a 0x14242d0895d0396 0x72e0c583250a0a) (w 0x92c030842b0ea5 0x16bc19e84b50a4e 0x237a030c5a10b62 0xd8409f83bb0136)) (q (w 0x38c06e86b500c2 0x1e443d6818b0396 0x18628485050f9e 0x26e05f812516f1) (w 0x1940e8806102d9 0x3c123846901fa 0x1405e82e9007a 0x6ba030c0bd01ea)))) (q (q (q (w 0x20a2032c76d094a 0x100c03840bd8756 0x141405e407189be 0x21ac2fb86cb00e2) (w 0x28144cc4071882a 0x107c0388064817b 0xf42bd81f11116 0xdc3a94065800a)) (q (w 0x5ac0ce84bf1332 0x1f3c02088350f22 0x6bc28484a5104e 0xf4002806502ea) (w 0xde2bd81f11116 0x1eba020c4c70bad 0x1f4c414808b01fa 0x1401e85050202))) (q (q (w 0xdc2bd81f11116 0x2544253877e80cb 0x107c032876f094a 0x1962bd81f11116) (w 0x209c3e7808b0121 0x222c032816d0a12 0xdc01e857b03e2 0x100410683ee806f)) (q (w 0x14243c84065831e 0x19400587c480e3 0x1c41b680f10522 0x129c07a807502fa) (w 0x8640d788228017 0x3d40058509094a 0xc84608400b8206 0x7c42bd81c70016)))))) (q (q (q (q (q (w 0xf401b800b8206 0x9b40b04005800a 0x19c34c80bb0986 0xac08b83ef07e6) (w 0x1ef410a837b0236 0xde07e87a30326 0x64c01b80c1022d 0x140c3f980fd0f46)) (q (w 0xde3f887690942 0x198c01ec9490cd9 0xacc0dc83e705ae 0x1b1425e849880cb) (w 0xb545fc866b0982 0x6dc40540718566 0xfb413f81fb00eb 0xdec1c780710686))) (q (q (w 0x191c3658c39093e 0x3e407f824f0ce2 0x22e03281dd0566 0x7fc3368b3f0505) (w 0x7740dc8c2307ce 0x128446d81168177 0x2fe06089a90f22 0x30e2080c57b1171)) (q (w 0x1241bd82010cde 0x664089827f07de 0x2fc1b6810112aa 0x30406b80d90176) (w 0x3e407e80ff0116 0x14164803703ba 0x24c424c4037894e 0x1d41cb82d28117)))) (q (q (q (w 0x193c2fd8c39071e 0xefa05fc2b30cf2 0x77405f86f90e7a 0x3642f2867d01ae) (w 0xd5a09fc0c901fe 0x7fc33582830d8a 0xe3c03a82d703f6 0x93c33886471872)) (q (w 0x5b603281dd0566 0x4fe09f817581f2 0x1b4c24f41af81fe 0x222c25381ae838f) (w 0x20a201bc57b006e 0x21ac41380bb0a06 0x19f406b80bf0da6 0x1fb407f80d90bca))) (q (q (w 0x6be00280370192 0x3fc07c84a702d9 0x1401b87ed035e 0x229c2cc829c806f) (w 0x1741c28157080e 0x106c3138b41028a 0x36410e849f10da 0x55e29c84df0192)) (q (w 0x1b9c5df852b0599 0x1cf439a841b0c9e 0x158415a8a350b92 0x107c45c81b902ae) (w 0x3643b6857b094a 0x15dc1858b890192 0xa742e441578eda 0x25020d7c561056e))))) (q (q (q (q (w 0x12d43b08bbf06da 0x1af437284991332 0x107c45c81b90022 0xc2c5c4857b094a) (w 0x6e45da41cb8aee 0x1db40ab81ca83a3 0x5dc5d141578ed2 0xe943a986230f5a)) (q (w 0x6641f7861104d6 0x5de3e7836d12aa 0x2fa2052c0a50931 0x72e3c588170942) (w 0x7e40f2c4a10a1d 0x72c0f7c57703d3 0x1c044c3855a8397 0x664008827f0c22))) (q (q (w 0x1e4429c836d12aa 0x72c28188170f9e 0x55c25381cb8646 0x35c0608005006e) (w 0x128460186d4841b 0x205c0cc80e301ba 0x7bc071c3230f16 0x166c1e542118396)) (q (w 0xefc57f85bb042b 0x13ac203852b0a72 0x137c3f581b90f06 0x252444386e903de) (w 0x26642fb86bd0d86 0x7be00284e30422 0x38c28181770f21 0x38e19181cb0422)))) (q (q (q (w 0x5de40b85031031 0x38c4cc86bd0022 0x129c191800503de 0x834002803702ae) (w 0x55e253882681c7 0xc442bb85950942 0xdc071876f1026 0x1b94327803c806f)) (q (w 0x137c0dc84eb0dda 0x149c185876d007b 0x26a4080836d11a6 0x5ac25c40e38592) (w 0x1c4c1fa86df0e7e 0x13ac112824b0dd6 0x6e407184df067a 0x149c3b3810109c6))) (q (q (w 0xdb444a84b511a6 0x303a071c2c91352 0x4062d085cb075a 0x17340e5c21706a9) (w 0x1db408084730a1e 0x107c25282190616 0xdb444a8c0901c6 0x1da43b382c91352)) (q (w 0x1d82071c5750b42 0x12644cc84b517ae 0xc12c85488203 0xcbc0d981b708e6) (w 0xb5c16a85cb1492 0x17ec57c8c3901f2 0x7be15985a10cf2 0x1ba45df85270f75))))))))) (q (q (q (q (q (q (q (q (w 0x22e408081b90d86 0x71a080c5a10af6 0xc2c3b681ef082a 0x107c1b181010aea) (w 0x1da43bf80e30202 0x2512071c037000a 0x1e4410b836d0332 0x7a425087cf1096)) (q (w 0x103a080c32303f2 0x16c41258503098e 0x12841b689551132 0x159c2ba884b0f3a) (w 0x17e2080c3230202 0x26f20e3c41503ba 0x1b3c0f4c05513aa 0x208c308849f0ebe))) (q (q (w 0xfbc1bd8415038e 0x1f9c3ce836d0332 0xc8c06b81010ffa 0x8361cd871e83df) (w 0xd5400a81ad16f1 0x16840cc84c507de 0x12b45244015912a 0x543c284c906aa)) (q (w 0x2254287821709e2 0x5619188d30b0e 0x27543c380551379 0x127c0ce86cf0e82) (w 0xd542e5826f07e6 0xdac1b687850986 0x7bc2d08415002a 0x35c080841f0646)))) (q (q (q (w 0x3f43dc41ad800a 0x92c1f783a103df 0xdb44aa81990b5e 0x15dc3f3879d1046) (w 0x35c0d685670aea 0x12b413c41ad8646 0x2254108c4c90886 0x5da10dc5a10b0e)) (q (w 0x106c07b807105e6 0x240c24f84e30f5a 0x172c13a826f0a1e 0xd0c1b584c306aa) (w 0x1af4327887b0436 0x212c4cc85a10d8e 0x7e425087f10f9e 0x8f6080812f0646))) (q (q (w 0x6e43dd85270079 0x208c281885504ab 0x15d42bb87fd1096 0x29211ec23d0ace) (w 0xfbc1358623096a 0x1e72052c9550332 0x1f9c05280bd817a 0x2941b680bc814b)) (q (w 0x52052c323047a 0x1d0200ac21b025e 0x21ac0ce86cf03d2 0xd542e5826f07e6) (w 0x168419187850986 0x17dc1b6836b082a 0x2f620f8015082a 0xdb405e85f70f0d))))) (q (q (q (q (w 0x107c0528415002a 0x29600281ad047a 0xd0c16a86c90cc5 0x3f43dc81930726) (w 0x10540e882b310aa 0x15dc3fe87e71046 0x8f405285670aea 0x140718323035a)) (q (w 0x21fc15c40a5806e 0x9643318655017b 0x234c1a1836105a6 0x3fc293852b0bd6) (w 0x77426f81b9007a 0x140c40988290566 0x1f2425082190622 0x20a44cd820c81c7))) (q (q (w 0x11cc52441ad904e 0x204a0f4c5a10b96 0x7a41bd83b1038e 0x12d402081ad0a62) (w 0x1f2446985b10a4e 0x38c41385750b42 0x36406480d70f1a 0x204a0d6c0050fda)) (q (w 0x155a0e3c7a901fa 0x1c1c4de850103ee 0x1b3c29389d50dea 0x10443585ad090a) (w 0x16842e581e90a6e 0xeec0e341f7882a 0xdd41b081f70762 0x1e340718827035a)))) (q (q (q (w 0x1fb406b80d90192 0x38e2ba87c9000a 0x140c40982551051 0x168425082190622) (w 0x16c425a85fc835b 0x11dc16a41c78b42 0xedc0fb420d8566 0x1e320fbc7c906c2)) (q (w 0x83440981f70bee 0x209c20a81c70686 0x20cc2ba80e3035a 0xdc052876f0fda) (w 0x140c48c4037800a 0xb9c5f1856d0b5e 0x1dcc18b836703ce 0x13cc48c40a58ed6))) (q (q (w 0xb9c5f1856d0b5e 0x7e4472836703ce 0xf0a071c3230af6 0x92c1fa83ed0326) (w 0x140c2078221044a 0x16c42d7880508ba 0xa720d6c32317c6 0x1ce40e3c49f15fe)) (q (w 0x1bdc37a80b9131a 0x14e44038a8b0de2 0x35428187e91022 0x1e243ff8805018e) (w 0x15dc0d6836d06ce 0x29407185670ad6 0x29601b80050182 0x140c2fa81350065)))))) (q (q (q (q (q (w 0xd9c18b87730ece 0x2440bb41358ed6 0x138c51086b10742 0xd9c2fa83ef07ea) (w 0x1284472810f0f9e 0xc8c2bd81f901c6 0x12641ed86bc81c7 0x253440387e90ffe)) (q (w 0x159c2d884b50aee 0x7de2508a2e83cf 0x28bc08783930121 0x140c40287cf102e) (w 0x15dc2b3832303ce 0x212c0fb894c8123 0xc8c0d680911022 0x38c2bb856b0ace))) (q (q (w 0x1bc445a89ac8123 0x201c26f853909fa 0x201440881dd0a06 0xd9c3c487e90ffe) (w 0x38c2bb809106da 0xdc00280a5026a 0x2962528b888123 0x1dac18b836711c2)) (q (w 0x4d6201837081c7 0xb9c5f084f311e9 0x204409a8855035b 0x201a09ac323094e) (w 0x129c40841e78632 0x4d4106c36703ef 0x292071c41f01c6 0x28ba052c317083e)))) (q (q (q (w 0xd9c052894d094a 0x29620f876b062e 0x1f040f384b50c45 0xfd41f7826b107a) (w 0x169415f8a2c826b 0x7dc5a48a210462 0xfbc1fa826b026a 0xc8c0fc810f041a)) (q (w 0x26c40fa87e8826b 0x79e20f894d100e 0xe4c25381ef1045 0x7dc5a48a2f021e) (w 0xc8c2d884b503ce 0x83409a85770ace 0x1404880e3014a 0xd9c10d4091806e))) (q (q (w 0x15ec08088e5025e 0x2962ba81f90b6e 0x15d40fc84a10029 0x21ac0b588c4802b) (w 0x172c13783f3090a 0x1e242618355097e 0xdac1b683670f82 0x66c19180a5002a)) (q (w 0x2442db85a10aea 0x71a048c037000a 0x1ce41ec853901f2 0x1bd437380b9131a) (w 0x484052c6f10dee 0x15dc26f85391026 0x8642ca88291066 0x143f684a10a06))))) (q (q (q (q (w 0x6b407282108173 0x168418e85870b62 0x14dc5f7826681c7 0x40620a85a10b96) (w 0x204c08083bb1411 0x143c07184ef0a42 0x1f243f681571066 0x20ca087c827063a)) (q (w 0x209c0878575094e 0x1dbc400831d0172 0xde00280370122 0x62c3a781e30f19) (w 0xda048c16b0322 0x17ac14240b98b22 0x308c06c80c9071e 0x14e40328b3701fe))) (q (q (w 0x281c48e86b680cb 0x26643c688691806 0x204c00886bd0dae 0x1284281882900ca) (w 0x142ed87ed0ede 0x19605c80371146 0x200403281571145 0x2a2a032c0370bb6)) (q (w 0x7b2052c4df014a 0xaf460182f904e2 0x12fc00886d717ea 0x20a405282811026) (w 0x129c41384a10a06 0x1dbc03282c9063a 0x228c00285db0fda 0x3040b64065806e)))) (q (q (q (w 0x24407f80f9022e 0x3f43d484a70ede 0x45c03388448123 0x269205ccb750236) (w 0x1d3c14c8489023a 0x200405c816b0322 0x3f441387a90122 0x162c40984a70a72)) (q (w 0x1fb403285770b12 0xdc2ed88a30ede 0x154426a4037800a 0x1ba436c82030e2e) (w 0x1b0c45a864f0bf6 0x30fc24c81090d8e 0x1cd2032c1b901a2 0x149c2dd873d1566))) (q (q (w 0x12d42d885b50b2e 0x188a048c0d100ca 0xa8415385a5158a 0x2aa205cc3f10c6a) (w 0x2694437810f8306 0x225c4b241358306 0x27c458484bd0e3a 0x2a5a0abc0d117b6)) (q (w 0x13540ec859b0a26 0xefc51a88ed15fe 0x22d44a488870db2 0x60e29c84990d7a) (w 0x14c455b83a107e1 0x12d42d885b50b4a 0x24440c81350306 0x63c3d987c50a72))))))) (q (q (q (q (q (q (w 0x3c43d3817d0f16 0x3d400287eb01a2 0x1e4a0cdc0370bb6 0x1f4c3aa87af06b2) (w 0x6e40d789d283cf 0x12f425b81e70812 0x198c35e84990936 0x3c40be81350022)) (q (w 0x63c3e841e781a2 0x79c3c387a306da 0x1294281817d01e2 0x140cd830b0b2a) (w 0x79e2ed80370206 0x71a0f7c0f50ffd 0x14e426f83d902ca 0x22d4373887b110e))) (q (q (w 0x3bc36c86d702ee 0x5ac25a84d901ea 0x107c281883d0066 0xc5c1b38595094a) (w 0x71e2ed810303de 0x71c0fac0f50fd5 0x2bfc14e8ae8838f 0x414061873b0dee)) (q (w 0x8840f682f883ef 0x17d459d8033000e 0xd9c5a482bd161e 0x2592003c30b0bb6) (w 0x126425b80f3043a 0x1b940b283d903ee 0x201c26f80110d7a 0x140c00387e90a72)))) (q (q (q (w 0x71c1858595094a 0xdc081800503ce 0x158c49c40338bb6 0xfcc1ad863482cb) (w 0x71e1d281950c22 0x66e01985770335 0x1e9c09a827d0e99 0x2f8c06080f101ea)) (q (w 0x7bc18b83671692 0xdc2bb856b0bb6 0x140fa819b0066 0xce0198577006e) (w 0x1b0c2fd86e90e2d 0x1ecc44a419b8d8e 0x66c4cc8499096a 0x16840dc87bb0a4e))) (q (q (w 0xbda0f3c8231032 0x7be2b680f11586 0x66c1f683a710a9 0x149c20784990496) (w 0x16c42d784b508ba 0xb6c29382e283ef 0xbca106c1b90f76 0x76c261821184ea)) (q (w 0x215441680f11586 0x7dc1a1836b041a 0x3d40f3830b03de 0xdc06880330bb6) (w 0x161c256843c83b7 0x1caa0f3c5a10b62 0x3cc36385fb041e 0x130c0f7c99904b2))))) (q (q (q (q (w 0x7a40f383430f66 0x1f1410b83551492 0x3d406885db1046 0x7de28184a483cf) (w 0x79c106c30b0b2a 0xcc2ed810303b6 0x8442a441db806e 0xc2c1d385cb03d2)) (q (w 0x1ff42d080f50fd6 0x176c01b800503b6 0x3d401b41db8066 0xc5c0fb8a2e83cf) (w 0x12b4341420f8bb6 0xd5452481e9047b 0x1f042c38895042e 0x83e2ed820f1022))) (q (q (w 0x12b428f818f0991 0x22541858657074e 0x1f043ff82390b0e 0x268a11cc5db1022) (w 0x208c10d80f1025e 0x40c11c8317000e 0x844416421b8bb6 0x130c1d8830b0473)) (q (w 0xd9c40887c10ffe 0x86e2ed821b06d6 0x83c1b3820d0ffd 0x40c00281e70436) (w 0x76c01985db006e 0x15dc07a882283b7 0xcc01b81db0aea 0x19642a080908067)))) (q (q (q (w 0xad462f83d90be2 0x1ba44e982db0ac6 0x6e436386c30bf6 0x76e06880ef01e6) (w 0x76c218853f0121 0x1064218409181a2 0x19ac43d86c5093e 0x2441a182db0cc6)) (q (w 0x34400287ed0372 0x2a62048c033006e 0x34425a85fd082a 0x209c01483e083b7) (w 0x172420a846f024a 0x1e3443a816702c2 0x2740be874f04d2 0x8c4569813505fa))) (q (q (w 0x16d4298852f075e 0x165c2d185a503b6 0x1ea43e487ed0ada 0x60a014c0d101e2) (w 0xa42d881db896a 0x3c40f388130fda 0x20a401b80d1000a 0x2d82014c0330122)) (q (w 0x58413484cf08de 0xed404b82fd02ce 0x1d3c3c6887506c2 0x15b42d1813502fa) (w 0x1ea42db87c90fda 0x135a106c0d101e2 0xd844ef878d0102 0x43c395860704b2)))))) (q (q (q (q (q (w 0x17ec31686d90bd6 0x3bc0d981b70c42 0x1eec36388b501e6 0x1f2425a85ab0932) (w 0x1c0a040c34301a2 0x14e42538555023e 0x2b4c23780af04fe 0x59c0b081410252)) (q (w 0xd8404b80f301de 0x5f43a7878d10ea 0x14c42978135075e 0x83404085ad0a4e) (w 0x24441480290686 0x79c40987c90fda 0x34400280f10f52 0x1a02014c033006e))) (q (q (w 0xad420483510bd6 0x274c24d87170486 0x17ec45a86e705b6 0x6e4068873d0e6a) (w 0x15b42c8854e8103 0x193c2a682028123 0x194363819b0212 0x6e4068849913e2)) (q (w 0x15844f5870c80cb 0x14fc23f85bb0aa6 0x6e4068819b0862 0x10c423184ce841b) (w 0x59c0b086c50252 0xb6c1da80970cd6 0x149c2d9834306c2 0x24403284b5041a)))) (q (q (q (w 0x6e407980ef0102 0x16dc0f388130f92 0x4d443a874f0f1a 0x3c43d4817d0fda) (w 0xcc01b80d1000a 0x12dc0988a9880cb 0x1b3424c849b093e 0x24439a8737116a)) (q (w 0x79c0ed87ec8103 0xcc068800501e2 0x4241394091806e 0x134c2b088ee8213) (w 0x18842fd810d13a6 0x96c1cc413181a2 0xefc47685550b36 0x5143458539146a))) (q (q (w 0x1c3439e849f0f96 0x512106c6d30df2 0x134c2a5869b01c2 0x1884098810d036e) (w 0x12f425b8109041a 0x34407884990936 0x60a070c0ef01e6 0x4c2106c0d101e2)) (q (w 0x5142a5804f036e 0x1c1c24f87cb041a 0x1b1c35e86c310f6 0x164417940e181c2) (w 0x133c23780af04d2 0x59c0b081410252 0x16cc1b083b5012e 0x20404880e10a4e))))) (q (q (q (q (w 0x21d4032882901de 0x5f43c681350e9e 0x16dc07887a90052 0xdc06887c90fda) (w 0xcc0f38813000a 0xd0c17182da8053 0x66c24c84b50b62 0x16840dc87bb0a4e)) (q (w 0x104114854880cb 0x172c2c3852f0b5a 0x7cc1dc84cd128e 0x19441480f10f52) (w 0xa445188330b42 0xcc3f681e71026 0x1401b80d10592 0x1062fd82da8053))) (q (q (w 0x26d412881db0b69 0x9c41d780c109de 0x1ea418284e1078e 0xdc07a80f11026) (w 0x20043e480050fda 0x142a002c0330052 0x29241dd84ef0352 0x204c1828ade80cb)) (q (w 0xdc002883301ea 0x1601980291002 0x27640e68b651051 0xdec1d784ef03aa) (w 0xaf4270827105f2 0x1ea407a8813060a 0x20043e4803701e2 0x1445180330052)))) (q (q (q (w 0x15dc07a8812800b 0x1601b8033000a 0x234c1f7824b06a9 0xa61b6819912aa) (w 0x20241b383770029 0x12842538842802b 0x4d43ab403383f2 0x1ec43fa830b038e)) (q (w 0x3c4068800b1036 0x1f64019877701ea 0x2e002882b0bb6 0x1ddc00380f51035) (w 0x210c28484a10a06 0x202418b8b89094e 0x1e002882b0016 0x1e544cc8b190d79))) (q (q (w 0x7e425080291086 0x146c28c87d90646 0x2e002882b0bb6 0x22c42e581e9175d) (w 0x206c3d88ac30616 0x16842ed80f501e2 0x2c00a402990be 0xa43bb832303f2)) (q (w 0x176c3ec800710be 0x170a003c0051056 0x1bc439a84fd05de 0xc5c50988e08017) (w 0x20241b38901096a 0x147400588b517ee 0x159c2ed851b0a32 0x15dc40d857510be)))))))) (q (q (q (w 0x16002882b000e 0x1e3b484a10fe1 0x2e06c81a70f3d 0xfd451083a105d9) (w 0x561b387df07de 0x3f4014c1930f69 0x5940054015802a 0x27c2005c0d90812)) (q (w 0x66403b403382fe 0xb04033883a806f 0xb9c1708113039e 0x20606e86ba80ef) (w 0x19d432586f50cd9 0xa41f740918372 0x30e41bd802981fa 0x4fc3fc40af8122))) (q (q (w 0x203407f8857001e 0x1dec184881f062a 0x252415c85ec81c3 0x26445ee86450a56) (w 0x1ed40c983f104fe 0x24461c837b01fa 0xc5440684df0372 0x4fe184881f03ba)) (q (w 0x1ed40c9824114fd 0x85c469852f01fa 0x384432813f10a2 0x1f7c3bd8309103e) (w 0x4fe42b800f0ff2 0xe4c1bd859712ed 0x3f43da819307de 0x50615987df0ef6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121),(1,32038674289823494663454724),(2,16980582464),(3,9187455922190305001496),(5,454914143456362501),(6,119860593524869),(7,16644382826),(8,227061500665983),(9,119860593524871),(10,5192923331155228119030903511908407),(11,119860593524883),(12,631406246227570903356657623197),(20,5192910935131994583078608888070199),(21,972878685320454277),(22,564565947324812474809859645588),(23,14942110420226847948804),(24,42041460300838040539006814173208412305),(25,50579481198609),(26,33551602609416438540615724),(27,9150454343808974782517),(28,162730472669191),(29,571992890830921759),(30,486444288784637993),(32,1950091627557322772),(33,49183586029543409494782380415287181316),(34,9076694401758298259591),(38,1477220814515675143),(45,21762140573662811898560516),(46,15053115179580564946994),(48,11342266433),(50,5192928284428498092626627888693407),(53,819740904289386517),(54,824248351939559476),(56,49183464260807873959682035858429591558),(58,51510160965145973619431956719197110278),(59,41210713038840350388006919498762453112),(61,196819158491183),(62,4685950431812427096089),(63,5192928284428571879601821738836088),(64,76772582512300762990674046),(65,549711874266461908909560070291),(69,414360306131959828),(70,136350784110657),(71,1914073827399426065),(72,1400675013140848681),(77,5071211535724598421478847825551515),(79,1116978479696379925),(80,8523653190),(81,8523399206),(82,572015433570770985),(86,62870636581021727692275848),(87,348490353709880893554332257281162380484649),(91,1116978477548347417),(92,5192923325110599047983204297605265),(93,172881056715482539533871642830889254174724),(94,1860040526133649446),(95,71950874827762134090859463396756176902),(98,32038674249289996760563716),(101,2150185499406134381288769466712068),(105,12988048117240348950532),(109,6004276602207228641153424965173269),(112,74960522092555218824265752),(113,633902378470289156869186822297),(116,77380587633873822646468701),(118,7382507537),(128,633902378470275624622109417513),(130,235852357902357),(132,32040223973968167575953417),(133,38387305937407402905411605),(135,1261030437329993745),(136,140200081907766),(142,194071184932912),(143,1032472218566098906725455380486),(144,1612349146516611113),(145,38387305937407402905608212),(150,77078171414256114628714521),(152,1072094461400827666365021364232),(153,96716463925149483609071637),(154,22541666254865),(155,4362584081),(156,25636626539),(158,6678405983748827086872),(159,5192923331155228137047498829660184),(160,23386847579160221867007235139168910916681260646424),(161,16616810441753252281532829818958266374),(162,224307486367822),(171,46525130035499813106066840815216508934),(172,15053020599589806424068),(175,123324010881761469809598512),(177,1148557008100139191),(178,454900949182611476),(182,21103644546783516902066868820629405702),(184,109963377631286),(186,2576128484714784778084334572830726),(187,1121496369484857398),(189,999887088877944895),(190,3557007385),(193,314468809907195547125782134804),(196,124825501990319840309690372),(205,12581165902558564524052),(207,454893802491117573),(208,3894695592613393962026910663016596),(209,22951895119),(210,75564874335441879613825181),(213,55530236682269),(214,5192923331458787757523917549543572),(215,38387305887873854184251396),(223,7139670643421085623090189223444500),(224,1873555721250029572),(225,314468808911066858046737137668),(226,753737),(228,598045),(229,9408979014204631015586),(232,454903698095939604),(233,224307486367825),(240,5192928284427870871769937614200989),(241,29139205857297),(242,1121521666104819865),(244,9445881522749001294014),(246,95668787273862),(247,433311052497950886055154753556),(250,100066832744473),(251,136904567365784),(258,62870599701049876713406600),(259,14905446628856175190060),(260,136351656640537),(261,13209264911147591983142),(264,1076464776895717551),(265,3911164642926474444825),(266,2576170584953281323422474242957351),(268,1148557009912266936),(270,188578593693823),(271,9298064320797154025604),(275,68623383181389618456784274640118792196),(276,864795044384989340),(277,26642669572),(278,572017632392757286),(279,348491518001475304880847076119080573583517),(280,102266259734690),(282,136350046027801),(283,1116978477548445716),(284,5192928284426431854606948307927104),(286,8228243265655498244148),(287,28992069694),(288,9408956492908697215096),(290,193536998367264),(291,16912818282),(294,16912728089),(295,1032472218566067379878796345350),(303,402911936165800019398463729708489636888580),(304,76775866172376166591381652),(306,9482747951359733211272),(312,1107986675685302447),(316,9445881521099935301838),(325,623990696688986379089479933980),(326,49183585940410517555925425608540176388),(327,11806208974138932330535),(343,131655933373596494660112370435430217140540174362372144958492041269),(348,15238406774648604123174),(364,1116971880478679089),(366,69824290562116),(370,3911128621273931890692),(374,136350046027831),(377,104465954168998),(378,9334881263145278742681),(381,2892073),(390,43984022118417),(393,869299743725289634),(405,614076294861681134167680811156),(409,1992383481145001558020),(413,224851335888900),(414,9408979025202096079020),(415,140200686051509),(425,32038784983802034472189980),(426,1148524020670759074),(428,77378373727300121617735825),(430,851279847053607069),(432,1139514621251829917),(434,4899479581),(436,1135013217425604660),(439,6778593300),(444,572024230268207152),(447,14610298723676822274079),(456,210015244214303),(462,2064632),(468,74959267587872811111186552),(471,860288145685758111),(472,1148522920622260386),(473,9408839379524223492253),(479,210030746918950),(485,262470491963666834101230706727),(486,981897982156013608),(492,1603336999258103813),(500,180325276262468),(510,3023157),(517,169882734575666),(519,130307430383788),(526,1868003),(529,1148524020133937305),(530,1544778657552711748),(533,59379802447889),(540,1837526928123871308),(542,981897982156128310),(546,30225949715258441121996806),(547,4362510365),(548,869298643609600157),(553,633883637574137181230851162269),(554,1639370194458222636),(555,14093884465204995448865),(568,9371842310234642309262),(570,1958031),(583,1139511323186667673),(584,14631461010),(590,77380661164109754017374368),(595,1040457),(600,139652943691931),(605,27986206740),(609,1139516821281816738),(624,136901949841589),(626,76470756885714495001133084),(628,633883637574105654933947916441),(631,1139514621721690274),(634,16913072255),(650,628947895979257966596365500564),(656,633902378470018916152197423266),(662,9408668240540769550498),(666,1148518522441425049),(674,846783027095174076198778609668),(676,16040706222),(677,27447730180),(684,1914090322020401200),(703,76776124413265903276703772),(707,1148557009912176828),(710,38385793097218429074800648),(713,9408668240540568223906),(740,8523825222),(750,17614299415390924500222979351278452742),(754,213856219611140),(755,27985149972),(756,216055242866692),(757,218254266122244),(759,1751958533056086060),(760,222652312633348),(761,27985150020),(765,3547445),(766,6174588948),(769,3350793),(774,15717068780756244143063044),(775,3318037),(776,633883637721715641268445642897),(782,3449113),(783,14508622630536774728974344),(784,3547417),(787,1992487067235167412230),(794,869296994543485073),(796,4021840617514677665836),(798,11363487112520941248532),(804,163283651395616),(805,3481897),(807,3547433),(808,631425893781140035533712720034),(810,1783483730447679532),(812,1819512527466643500),(813,1842030525603495980),(814,9076667380160534036652),(815,1824016129241759820),(818,1337602078235050020),(822,108209781782894749682049060),(823,2548009),(825,3137847),(827,414366904007229472),(828,3547447),(831,477902286077402023408285507729),(835,572017630178050079),(836,56826647002839258682726710021049221126),(843,3547457),(851,2695238),(854,1783483732595425356),(858,900800198816596040),(860,138548264091780),(866,3514709),(872,6174588960),(879,3514721),(880,2695465),(883,3416421),(884,3481957),(887,2941225),(889,3449191),(890,3481959),(894,15385733114483678085188),(899,3481969),(903,227057339220018),(906,77380661434355418943291554),(907,107605761626495690282967060),(910,102762384340328391255310340),(915,15385039458423552778281),(917,6247244619348885847475057709973510),(918,1117012568181407864),(920,3137893),(921,9445872513899271258316),(931,202317521879057),(956,1333091880732368901),(961,1603336997244936233),(967,27716837426),(971,76776124413251055037677592),(981,711649014467035166),(991,1153060607526084765),(995,1153058408301519029),(998,9445881522747390484639),(1003,1026940575633997924),(1006,9408979012556504359090),(1015,109963242954804),(1034,1603411766250586148),(1042,1657384041869484073),(1052,846777897163571333),(1053,1116972980930379896),(1063,626473226154834526316784754836),(1068,631425893006340754539904475289),(1077,2801737),(1078,2801743),(1083,196270208417840),(1084,869294245831483545),(1085,3383639),(1087,3383607),(1091,3383679),(1092,56826191963905616159858828),(1094,8707854093673433071668),(1096,7969862735736350122120),(1102,1535763211088166944),(1104,141304358969408),(1110,141295700869184),(1112,1148519072331514015),(1113,1148519072331612319),(1114,3416405),(1116,684613120769458200),(1121,1148518521434791987),(1124,21542699040),(1125,21542600736),(1129,1153061709319864508),(1130,1720444884831707191),(1131,4685968426419525910560),(1134,1992383481144800231428),(1135,7010478906672380321934),(1137,218257822990340),(1138,8006697660043565269044),(1139,8191070527389791625358),(1140,2793769),(1142,25636626494),(1144,202867278102601),(1148,32039854985043497118449708),(1150,846777897163399315),(1153,77380661164109754017243289),(1158,1148522370933645490),(1160,180324806459400),(1161,1950085029682249736),(1162,138550545940501),(1165,9445872513898734067869),(1167,6198831172421740118044),(1169,32947139749155317058322478),(1172,3416373),(1177,306273915075067924),(1178,306275014788022292),(1180,454917442997878804),(1181,9334881264245931221140),(1183,30527775292244086355132436),(1188,3383655),(1192,1148554808674230456),(1193,227056533913670),(1195,19647258416744840497987604),(1196,7969898750789071044753),(1197,1121498015665127448),(1199,9445602263833815408807),(1200,30527775292244086959185958),(1202,103367068692160170445291524),(1203,3383375),(1204,2940998),(1205,571995639945551913),(1210,9445881522749001547998),(1212,549711270910478344306996428942),(1213,8449437548707872874653),(1214,101167217795220),(1215,3449129),(1216,1387141674270367780),(1220,1396149973036736550),(1222,3514711),(1224,10920927384338698674214),(1227,11437553318590417379366),(1228,22817447965),(1231,27984953364),(1232,2693539922472390148104),(1236,98966516727829),(1238,22817251348),(1242,846777897297813668),(1245,1950092727203282982),(1246,180324806475784),(1250,486439342659993632),(1253,1157562008733728868),(1254,10920927390936103985190),(1256,828761849185280148),(1257,1387137825643986969),(1258,3481929),(1261,1121500773102272665),(1266,186933889433620),(1268,14905541226988472623148),(1272,6174277652),(1273,50581897388057),(1274,9224227824150620070042),(1275,9445881522749001547966),(1276,1531363521752711221),(1277,9408965508355497320607),(1280,16912711773),(1282,2793545),(1283,65289410679057909577621637),(1287,7969822189595405721735),(1288,7969898764533369086097),(1290,828750302635261961),(1292,11806208974137992675345),(1294,572017631184797744),(1297,32038674240281149647765508),(1304,1148557009912316094),(1305,419245490346004150271289614525277229457428),(1306,25636626554),(1307,9408979025203304448222),(1308,9371810785588147454110),(1310,633897540553135672388972970128),(1311,186923755315220),(1313,819754098428919829),(1319,202867278102598),(1321,495455339215716390),(1326,633901169285962898889598427296),(1328,202326179414064),(1330,14905446628856040955950),(1331,247726568686919684),(1332,195719848296484),(1334,9150400307211321409636),(1335,4058738588918745473062),(1336,633901771793477300343650123924),(1339,1076482369484226719),(1340,77380661434325732129390767),(1341,3022921),(1344,196819964174374),(1346,19647332235249081842532393),(1347,12544939030732102008852),(1350,9445602261634725044384),(1351,1026919681288339477),(1354,196819963764774),(1355,224307486343249),(1357,1531349228101337141),(1358,138548129177641),(1359,6494006103054195196039),(1361,725163654659670032),(1365,7969930299079092404295),(1366,16912924830),(1368,24696938544),(1370,9150454357554480742416),(1373,9076667380160534036639),(1375,23623065632),(1376,1153060605445120093),(1380,62871780364728738858016908),(1384,111225234138651546303971404),(1390,1144034165945630846),(1393,5030552625516973389041000359534712),(1397,58337607596435821894566047),(1401,7220800292717316084018185115123748),(1407,210015244632155),(1408,195720251220004),(1410,14905446628855839596585),(1411,24025776135),(1412,1261030437799796741),(1415,1139516820879220884),(1416,1139516820879220900),(1422,14094897809210108141600),(1424,124826276825636228139827244),(1425,10920927381589449711621),(1429,195720251220036),(1431,51509734933032306834079185529227755524),(1433,9335169515514481582200),(1436,13134536697922923634724),(1440,224853684822022),(1441,1148557009912430780),(1443,1837526927318188052),(1445,360305564053569544),(1447,9150292209824074612856),(1448,28790456352),(1449,77380587633837538762530870),(1452,1396151622304153647),(1454,1612482187222442016),(1458,69825766866982),(1460,23622852637),(1462,21761550277852453192908804),(1464,65289410679057909309145233),(1465,534850852282878424056894652432),(1475,9408979023553499766974),(1477,2147721236),(1478,3383369),(1479,4362313748),(1485,62870636653085369849487496),(1487,53199193144132843315724369),(1488,77380661164111953577377951),(1490,43984827621405),(1491,193519415730207),(1492,6789122481387425898629),(1495,16040706215),(1503,195720318328868),(1505,27649384477),(1507,270245118056046612),(1509,23622574097),(1517,6107168788),(1518,32644723813277031559643172),(1520,9187325324955051303060),(1523,1873523836016951304),(1524,9187451432340278157460),(1528,193519415459869),(1532,306277763567206420),(1535,1657385141381111849),(1537,7969898764533436194951),(1538,571992890965098528),(1542,1148518522240155807),(1545,1000352269719158943043713048608),(1547,3557023773),(1550,981897982155882520),(1551,9150413810862572863633),(1552,11363649242107862130708),(1554,1107986125795221657),(1555,1918587497650908610564),(1562,2891849),(1563,30527590802285351592599560),(1564,1396149973036736553),(1571,55531511816233),(1582,32644723813294625893433412),(1584,32038489804367259345674244),(1586,414366903872913440),(1588,1441187619047604249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50443281cb0051 0x1dec0ee80af10a2 0x215c00787f90fbe 0x1d1c3ad4029827e) (w 0xfd4308870104fe 0x14e43ef80370022 0xa440f877b027e 0x2e1c1378548815f)) (q (w 0xe9c2bc83ed03d2 0xa440f80af10ca 0x543bd4029827e 0x56014880d027e) (w 0xbcc0ce895f0559 0x73418983ed07de 0x2be3ef8b110a1a 0x20340578015103d))) (q (q (w 0x215c007813f0052 0x44a00ac0050ef6 0x5b40608117086a 0x211c3bd80ff01f2) (w 0xa642b800f0ff2 0x2be42b800f0a19 0x189c24c85dd0935 0x874436849f0836)) (q (w 0x207c00886bd10ae 0x9fc0ea81fc827f 0xc4a0a0c3eb05e6 0x6dc0a083df1736) (w 0x126c38e84bd088a 0x127c06084330932 0x3dc10e8c1f0236 0x2f2c3ad807301f6)))) (q (q (q (w 0x1e6405784e3027e 0x191435e86d71332 0xdc014881f0022 0x1fe442387df0ef6) (w 0xa60708857001e 0xde4a48887077d 0x12fc01b86bd0931 0x1dc06080e50f32)) (q (w 0x2943da88510326 0x3c3fc81dd01fa 0x1af44d6407790ae 0x123c00880c10f32) (w 0x203403b881f161e 0x211c3bd80e10052 0x40028015115a 0xa61598bc6802b))) (q (q (w 0x35c3bd8309103e 0x2be07f817480ef 0x1ed2070c1931519 0x2bc40f80e1182e) (w 0x1fe403b80d70ef6 0xa2070c857001e 0x8e440f402981ae 0x38443283550052)) (q (w 0x130c1b5834300ee 0x20341b687990fbe 0xa6002801506ce 0x1d6c26a8073173d) (w 0x27c445a817f0db2 0x305c25f89990f6a 0x35c01483e307ca 0x211c3cc880d0986))))) (q (q (q (q (w 0xdb4002877b0fbe 0x56000801506ce 0xa60f8841f0a21 0xa403bc00f0ff1) (w 0x40028857002a 0xa60c78234802b 0x2ad409385a513e9 0x38607881350f6a)) (q (w 0x1b9c24c8ac10e2d 0x2da07bc929116a 0x38405b40fb8052 0x1b1c310810e816f) (w 0x1ed40ca89990eb6 0x344014879901e2 0x207c1d282348053 0x4fe01483ef01ea))) (q (q (w 0x29c440f818f05d9 0x1f7c060809f161e 0x5b607a80148283 0xdb43cc817d1019) (w 0x3841f5417586ce 0x1e643da8209074a 0x3440be80fb01e2 0x3860028015101a)) (q (w 0x3ee0608b0f0411 0x65455a8aeb0411 0x4ac075417d8eb6 0xd0441c82e1024e) (w 0x5f42d2839f057e 0x40c07881350f6a 0xfc207dc0fb01d7 0x3c43da83a5016e)))) (q (q (q (w 0x7c4194880d01a2 0x203409f80290206 0x2e2014c005002a 0x186c087875b032a) (w 0x3443ef885101ee 0x14bc46940b7874e 0x3c43da8241016e 0x50407540b782c6)) (q (w 0xbfc00280150206 0xa4002816d103e 0x2e619f82088053 0x1442b802900ed) (w 0x102419d81588053 0x3ae26f81b91272 0x1cdc12786f31529 0xbf42dd81d50e6a))) (q (q (w 0x43e2b3856d0b2e 0x1c0c0ab84d30aa5 0x4ae06880eb0c36 0x4242dd81310e79) (w 0x93c24d82cb0ac2 0x149c09588b5023e 0x3bc075810f0b66 0x12d425e84b701e6)) (q (w 0x38440f818307ba 0x22b429c885701ea 0x5440680d101e2 0x215c03b80050052) (w 0xbfc07d4029800a 0xa403b80f5103e 0x5d40028857002a 0x1ad2014c015000a)))))) (q (q (q (q (q (w 0x3600b800d0026 0xa2009c4af0921 0x1e6200bc4a70002 0xd0c1b684c303de) (w 0x215c07a881f016e 0x1dc40680d10fbe 0x22b443280b910ae 0x400b8015000a)) (q (w 0x54000882e802b 0x2243964005800a 0x2ccc0a781530252 0x5e0d28230802b) (w 0xe1c014c0911871 0x1b3c37a8b5c80ef 0x89c4b286ad0dae 0x102449c40898bd6))) (q (q (w 0x3bc25e80890376 0x137c5ed89f101e6 0xfc4b48b068113 0x61c02c40b78666) (w 0x198c25b81888173 0x24d416b808b080e 0xa070c2b3033e 0x30e45ac80f906fa)) (q (w 0x1b1c0d981b70cf2 0x3ee15984990116 0x43e2d184c50b65 0x208a08fc41512d5) (w 0x1caa095c1b90cda 0x4fe2fd81318c7a 0x1af4443845713e1 0xb6c04581418932)))) (q (q (q (w 0x10e42f804282b3 0x158c02188151685 0x6e416d808b068a 0x18f436186e90c9e) (w 0x10e24c86c70bf6 0x20643d784cd0f99 0x3bc02187d710aa 0x3d40c280f11612)) (q (w 0x12643638621000a 0xadc005804282c7 0x1652021c1b90116 0x128440c816d8622) (w 0x21543ba80fb0aea 0x58c0218841109a 0x17ec0ac4163800a 0x8520acc4990d8e))) (q (q (w 0x120c51a803715fe 0x17f409c84d50a72 0x1b6435e888702c6 0x1b1c2fd863d116a) (w 0x1caa0b1c0050932 0xd8427f82590836 0xad442687d31446 0x6dc0dc8563056e)) (q (w 0x58c1a182db05aa 0x1af42fd89490c7a 0x58e00284990d8e 0x5e43af89590f71) (w 0x13fa0bac6d1030e 0x5b20bec9910dde 0x14ac597416d8aee 0x2440ee803d02ff))))) (q (q (q (q (w 0x106c0b688230566 0x217c3bf84a102ea 0x34406c80c11096 0x77c5b689128307) (w 0x2efc5ee842b0dda 0xa5c0c18b430a4e 0x32406c800509be 0x2da0c4c1b901a2)) (q (w 0x1dc14b85390d0e 0x1de06880d909be 0x52a05bc0050312 0xcf45a1809b04ae) (w 0x8fa0a5c5a10aea 0x52c42a8387017e 0x1ebc2f8818b0d0a 0x5b440c80fd01fe))) (q (q (w 0x21044268a8f0942 0x10740978005016e 0x2de06480d90182 0xdec1d880291485) (w 0x34460e876703d2 0x2fe0f2816c8053 0x1e9c34a817916a1 0xd841bd83bb079e)) (q (w 0x2fc21e87c503d2 0x25820c4c5750686 0xa40c482b303ba 0x140c18575052e) (w 0x58c05b83750686 0xa625a84c5098e 0x7a407e83bb0f5d 0xd8414b85750312)))) (q (q (q (w 0x1f4c3eb8a8f10aa 0x131c0b180b70052 0xa600284b5098a 0x1cc0c4c48b0155) (w 0x3b43d78755013a 0x2a3c1b085390076 0x1dc42087d30fae 0xd0c0a381490052)) (q (w 0x13142638163016e 0x2982014c005096a 0x134c41240b78e06 0x16842d68527127e) (w 0x22d4584871c828f 0x52639e87350c42 0x10c36383430081 0x3aa020c1b90932))) (q (q (w 0x1b940ef870f056e 0xa5c26f8bbf17ba 0x149c2cb85a110be 0x6e400285b50b62) (w 0x2fc0c2877e8087 0x198c4a4812b127e 0x6e416d86690c96 0x19a43838041028e)) (q (w 0x10c1a181b905b6 0x127a021c0050082 0x21ec31e872b007e 0x155438687010bf6) (w 0x13441dd89f70a6e 0x10ec21f825904f2 0x1ccc1a183610a4e 0x16842ba85b10b5a))))))) (q (q (q (q (q (q (w 0x21343e98855052e 0x28d2095c0050086 0x16c42cb80f70e6a 0x156c29f892281ef) (w 0x134c1c0838b104a 0x4e414b893f079e 0x1c1c3318887096e 0x126449486910cd2)) (q (w 0x6e416d866b0d8a 0x3de00280f70686 0x16c4293859706f1 0x17ec39541478b6a) (w 0x17f436381b3007e 0x15120b1c49902b2 0x267c43d8203004e 0x1c0c38080490c9e))) (q (q (w 0x11642aa80ab0e1a 0x16b4399852708be 0x3b43aa8297109a 0x4fa013c0050a72) (w 0x16ec2e4873d0836 0x12f425b80270b2e 0xd8412c809702c6 0x1d540c681470686)) (q (w 0x14e434380ed0f5e 0x3dc42687d3052e 0x9e01480050256 0x13440ae815b0299) (w 0x208a095c9f7146e 0x16843bf803d017e 0x2fe2da85b10a4e 0x2efc09586e7016d)))) (q (q (q (w 0x149c21d843f08be 0x16842ba85ad0e66 0xa5c0dc80c10306 0x61c5b640b7800a) (w 0x191c1eb80390406 0x2dc24987270d22 0xa5c1a181b90192 0x2fc06880d9000a)) (q (w 0x2de014802701a2 0x171c23a809b11bd 0x3f413c812b0f5e 0x206421d843f08be) (w 0x15d40b685ad0e66 0x2a3c42a84a10b42 0x107406080b71082 0x51a014c029004e))) (q (q (w 0x1dc00240b78a72 0x1ebc4ac875480ef 0x128429c868701da 0x1dc4208a8f052e) (w 0x9c060802900ef 0x149c0cd4027800a 0xd0c1a5879d1686 0x1b1c2fd81b905b6)) (q (w 0xd2c0c083d68053 0x1a5c0148793052e 0x12d402140298d8e 0x1401484991536) (w 0x56425a80f68087 0x10e00280430372 0x1402184470f25 0x3fc0bf4043804e))))) (q (q (q (q (w 0xacc04881dd007a 0x1e54250816d0f16 0x3644d487910f26 0x14013804301ae) (w 0xf643b8bbe804f 0x152410982751185 0x1f341dc84cd13ee 0x1fd40fa80f10f46)) (q (w 0x10e3fe8575000a 0xb5419880f90189 0x19e42fd870f16b2 0x22c36386bd037a) (w 0x137c3fa84b50932 0x1415980ff033e 0x27dc23a88de8123 0xd8421f83bb0136))) (q (q (w 0x1e8c04885b10e66 0x1c0b687eb01fa 0x16842ba80430ed2 0x1fcc20e87bd0ffa) (w 0x24609187ea8087 0x1f43b4800702da 0x143f987f50086 0x10c5c787868087)) (q (w 0xeec0f44043800a 0x131c0a583cd06c2 0x2fe2ba87bd098a 0x117c21f809b0299) (w 0x15d405f85ad0e66 0xe1c02e409b8b42 0x1e8c48f809b0ffa 0x1e1c3fa800501fa)))) (q (q (q (w 0x2d043f987eb0566 0x5b43f5841d01fe 0x34406b8769000e 0x9e01380430182) (w 0x2a4094809915b9 0x103c042824b02a2 0x9b41554043831a 0x21c29980b30156)) (q (w 0x10e0c68043091a 0x274a02ec0f10f71 0x137c07582b70816 0x17402185b30b2e) (w 0x14c3af89f3096a 0x187c1a180490096 0x212c1e28185127e 0x6e4002829710be))) (q (q (w 0x300c04081168087 0x1284188804b940e 0x3e4070405d8316 0x23c36e40818372) (w 0x12241c48ba711f2 0x12c0cb875f026e 0x5e449f8349068a 0x208c188805d0f72)) (q (w 0x10425e84b70102 0x217c021877f0942 0x175400289cb1096 0x4e43988b008083) (w 0x23e0dc807d0087 0x28d430d8561049d 0x23c426814902ae 0x140c280ef01e6)))))) (q (q (q (q (q (w 0x21b41c08af2811f 0x19a443d8b210dd2 0x14ac0d782d70cc6 0x29bc01e840903b2) (w 0xa5c26f85391272 0x56425b84bd0086 0x10e002803d8372 0x206204dc3110235)) (q (w 0x2a8c039809b015e 0x14e434380ed0eaa 0x210442687750942 0x1404782970086) (w 0x23a424d4043825e 0xb5a047c4091646 0x2a6322866304be 0x27e2020c0430081))) (q (q (w 0xf43c940298052 0x1040148005088e 0xa601385d5000a 0x75c4e6866f1311) (w 0x1a4414740418706 0x299416989611252 0x6e414b80ff0be2 0x32406c80410566)) (q (w 0x238c1bf4043800a 0x124c295813702ea 0x1b9c27684eb0ebe 0x5e40e084df032e) (w 0x17418887b90096 0x6e425080431046 0x1e74425885f0efe 0x3042ea80051396)))) (q (q (q (w 0x34406480d901ae 0x17606886268097 0x12a01cc6470071 0x1401480c100ee) (w 0x1fd403e4029804e 0x12e3fe80050fe6 0xc4429c80ed16e5 0x1fc40258769000e)) (q (w 0x1ff400284470f0e 0x1fcc3fa80050122 0x65c5b8404b8ffa 0x14e4076874900ef) (w 0x25643a4407d8622 0x3f41c387a3026e 0x1da4003807d0fd6 0x1e1c02580c101a2))) (q (q (w 0xa43f887fd088e 0x9e00280270baa 0x8c4231825911f1 0x168c2d2853115ba) (w 0xd241a285b10b6a 0x1f9c42f81430686 0xd0c0a1402989c6 0x3bc01485a10b62)) (q (w 0x14bc271800501e6 0x140c42585a10b5a 0x2f6c4f984b5097a 0x1414b8005030a) (w 0x13345d789f68053 0xc443e683b91162 0x3ec40b404b8aea 0x27c40bc87ad0096))))) (q (q (q (q (w 0xb5203ec843000a 0x14dc158855507fa 0x246188871514f2 0x192c24f80f900e1) (w 0xb54331866910f6 0x24440b82b301fe 0xd0c1ba83610a4e 0x12fc2d885ad0f22)) (q (w 0x1dcc2d0807d096a 0x138c28187cf1096 0x9c0148005052e 0x3cc07781428053) (w 0x14c41d7801680e3 0xe0c0df40178b66 0xd1434886d907aa 0x1f407c824e80fb))) (q (q (w 0x1f615989570566 0x1754048c5031095 0xa60138029015f 0x1c52059c5a1045d) (w 0xd841ba83b70422 0x205c188804b0166 0x140c3e787730f22 0x131c2d6404b8aea)) (q (w 0x133400640b38a5e 0x62c05981e10996 0x1f3c3b987910f5a 0x34402580fd0a06) (w 0x9c04885a101ae 0x3601380af0052 0x34014c5030fe1 0x1d446e400d804e)))) (q (q (q (w 0xfc0bc86790f1e 0x50436386bd036e 0x12640ac85fd13e2 0xd0c1a285b1096a) (w 0xd0c05b404b800a 0x6144f98071096a 0x1d6002829709c6 0xf3c46a85970095)) (q (w 0x3e412786910e6a 0x14159838701fe 0x12dc23f86388097 0x12645ff8555097a) (w 0x198c35e87010c7a 0x205c18885390022 0xa5c03a87730096 0x138c00285030fe2))) (q (q (w 0xf5458481c28097 0x1d63108697052e 0x2460ef841b0145 0x12e006804b004d) (w 0x244051c68700b9 0xec02e40af8a72 0x2fe1c38a84816f 0x2be14b82e9015d)) (q (w 0x75c2e08673132d 0x3fc2f88a650a82 0x3640578817070e 0x205a062c8430192) (w 0xa5c06280af017e 0x2be01480050a06 0x2fe61c867311d9 0x3401380af0095)))))))) (q (q (q (q (q (q (q (w 0x4240db861e8097 0x1d4363849b0e3a 0x3bc1a481490272 0x3cc5ed8071097a) (w 0x1c614b818513e6 0x2a5c36e84550ab1 0x6fc5ed89f10df6 0xe2c1e485ef0cb6)) (q (w 0x2be00283450692 0x235c39a84d30bcd 0xa5c29c88ed143a 0x196c29f8b46818b) (w 0x12057c0af0792 0xd2405740e1818a 0x2be002838b0702 0x21ec24f803f0d11))) (q (q (w 0x2fe416a81630cc6 0xe2c4ed82b1015e 0xba4070837b071a 0x1c43b982971086) (w 0x2fa038c00509c6 0x1c405fc817070e 0x1c600285030fe2 0x17c453285410145)) (q (w 0x244051c0c901b2 0xcca070c843052e 0x1a3c43d849f007e 0x344070803b079e) (w 0x45a01dc29701b2 0xe343d6818b0b1e 0x1e443b983110076 0x30400282e90a06)))) (q (q (q (w 0x2fa01dc0d701a2 0xa4002803b0a06 0x9c006804b00e2 0x9e472816c801b) (w 0xba440388090111 0x9c3b58005030a 0xd4c33c82b8804f 0x14f436386bd0302)) (q (w 0x12d4529849913e2 0xcf42d885270466 0xa62d083431686 0x3fc24c83d905c9) (w 0x22d437380f910da 0xf3c347869110f6 0x22d4543403b89be 0x48452986f10a4e))) (q (q (w 0xec1bd89f70a6e 0x202426f81dd0052 0x142ba85a1052e 0x204401387ff100e) (w 0x136c2a581d2804f 0x1b7c584802989b2 0xee34986950c3a 0x7a42c3823d0b61)) (q (w 0xf5c1bd83431462 0x6142ba85a118d2 0x201428180268097 0x7ea013c00d0fd2) (w 0x3fc03d83d90196 0x1b9c4bf807181f2 0x1a4c43f89490572 0xa5c1e7868f0d22))))) (q (q (q (q (w 0xa203dc1dd09be 0x12c06786950dbe 0xa60028809030a 0x3f43a589590f49) (w 0x16c429384b50856 0x5b43ff85a11686 0x193c30780da8097 0x14ac37c812f0cb2)) (q (w 0x15245298a810452 0xdf40f489f70a6e 0xd0c03d837b0706 0x1ffc26f81dd0096) (w 0xa43b588e502da 0xa5c4048805078a 0xa600280c10aea 0x20140148503100d))) (q (q (w 0x9c00688110fd2 0x51c29f8144804f 0x27c404784b50a96 0x61401d83d70686) (w 0x51a014c005052e 0xd0c29c89f1096a 0x20240c2803b07ae 0x312025c005052e)) (q (w 0x23e3ff807b870e 0x12c3b588e502da 0x8ec101404b800a 0xf541eb85f113d2) (w 0x1a5432680f3020e 0x61408280c3019e 0x1d2a05fc005052e 0x1a1c3d280ed12b2)))) (q (q (q (w 0x2fc3b588e50a72 0x201402580c38182 0x9c00282971012 0x2592013c00d0fd2) (w 0x187c380804f10f6 0xd4c121823b0aaa 0x12fc25e84b70097 0xe041c5853913e2)) (q (w 0x3cc01d83d507ae 0x1414b8809030a 0x23a027c5d51022 0x1d2c03981910136) (w 0x14e434387a501da 0x2014027876b11ca 0x17544088005052e 0xa5c40488050186))) (q (q (w 0x9c2ea8811000a 0x2d2a006c00d0fd2 0x143a013c18500ae 0x17ec31e404f883e) (w 0x12f425b86d30c72 0x7440e2886b0a76 0x29ec2ae855b000a 0x23e0028485052e)) (q (w 0x105443584930849 0x23c04dc485038a 0x14ec15a88f88187 0x154c16a82590526) (w 0x149c1a183610aba 0x16b42d885fb0e0e 0x12f425b86d30d9e 0x714435809b096a)))))) (q (q (q (q (q (w 0x1e1c2d087bd0fea 0x1ff40028485174a 0x121401340cb8186 0x36e2938824819f) (w 0x2ac2065c4a70195 0x38628c851b11e2 0x2d0420b86a70099 0x12f425b82dd0872)) (q (w 0xa5c07081c50926 0xb0c4ed404d800a 0x1ff2070c3af0462 0x30c06585d5094e) (w 0x1c1c06d888c8187 0x127c0e286cf096a 0x1420f87ef090a 0x30e00680c30fd2))) (q (q (w 0x32e3bc86e11221 0x30a06dc64f0ef1 0x2272061c00d094e 0x3ae4cc834b0302) (w 0x3d440f812d0425 0xf14081832d10ae 0xe446e40f7901a 0x2c04588b5056e)) (q (w 0x812005c1b90932 0x1d6c039848d010e 0xf541c481be8117 0xd629d8034820b) (w 0x77c1e589530151 0xd241a2803514de 0x102414b8bdb127e 0x6e426f8939080e)))) (q (q (q (w 0x2ffc1e58a4e8153 0xd241a2803514de 0x2ffa083c4df052e 0x1c1c24f89cd09f2) (w 0x198c334887b0c96 0x12dc269810705b6 0x24e420380810016 0x27ea005c1b909be)) (q (w 0x2c054408194ee 0x1fe442b815501ee 0x3c4054400b901a 0x215c00587b502f2) (w 0x1c02005c80d0ff2 0x9642aa88f912ce 0x16cc00b80350a4e 0x2a61a18349068a))) (q (q (w 0x24a44cf886d1465 0xf5c347869110f6 0x3fc03e40f797b6 0x12f407b80a9103e) (w 0x1f7c42b89f1096a 0x2f6c42880eb0f32 0xee4040407d800a 0x1fe414b807c8103)) (q (w 0x30c2d0800b101a 0x21c230407d800a 0x14bc20684c7091a 0x24c0bd82ae8153) (w 0x93c5a786910ce2 0x12d403f80f90226 0xc9c15980fb01fe 0x2a41208081103e))))) (q (q (q (q (w 0x61c3bd875b00e6 0xf1403e816b030a 0x3ac3cc884710ae 0x214440687f9052e) (w 0x30c00285a10016 0x1a5c36f810480fb 0x149c2aa870d0e16 0xd241a285b3006a)) (q (w 0x12d425e80f70686 0x1ed40bc89f117b6 0x203442b800b00fa 0x30c3fc8005052e) (w 0x2e06188650b42 0x1f659985a1109d 0x1c9c36f849309b1 0x1fe1eb86910d2a))) (q (q (w 0xd8403f81870115 0x1334120807d0686 0xa5c3ef818b0102 0x3443bd80c10b42) (w 0x1f627180d70f32 0x124c4e682fb09b1 0xd241a287831446 0x5e40e0807f0dce)) (q (w 0x10c40f807d0f6a 0x364432829710ae 0xf5a021c0050192 0xd0c24481871196) (w 0x14bc05485b30eb6 0x168426682411666 0x7ec3378b2e80fb 0x77415982d10692)))) (q (q (q (w 0x2cbc0d982d280ff 0x1a3c348887f1252 0x1992045c1dd0566 0x16432a82010366) (w 0xf3c0c3837d0706 0x17fc03f808b07ae 0x77407f85eb0bca 0x1f404040598566)) (q (w 0x34a03fc5a10316 0x1934040c87b0dbe 0xb44146408b8c8a 0x1a3c04086948127) (w 0x5e4045809307ae 0x16440f807f0f6a 0xa5c42b804310a2 0x219442387f9000a))) (q (q (w 0x3443bd80c901b2 0x203400580d70f32 0x21b4568400b8186 0x3dc43d870709a6) (w 0x12f425b86630cd2 0xe2c05781630262 0x14e401e8091018a 0x1fe4002829710ae)) (q (w 0xf6061800b101a 0x16404880a3016d 0x2c3fc829710ae 0x32406c80d1000a) (w 0x2e061880d007a 0x2c406808f0ff1 0x26c005403d8186 0xd7400c4043807a))))))) (q (q (q (q (q (q (w 0xd628c80348033 0x68202cc97d0a29 0x6e4336407f92fa 0x22e3bc80928103) (w 0x20a047c37311f9 0xd8400b408381ba 0x246558815e802f 0x222049cb8f0f21)) (q (w 0x217c17482c9030a 0x2e3c3cb40a3800a 0x1ff417488550146 0x28e4258503000a) (w 0x2d0a057c2e90221 0x194429083b10a62 0xc142ea82f7015e 0x1dfa057c2bd0aee))) (q (q (w 0x7242bf40b7819e 0x2bc3fe80a3016e 0x28e061800505d2 0x149c32384bb0b65) (w 0x6c42b68bdd03f6 0xdcc07282f517c2 0x2e3c3ce40b7863a 0x3d43bf8297016e)) (q (w 0x140ee885509be 0x44a05bc84b0a06 0x31618e80e5032e 0x1d7c06289ad0f39) (w 0x2684502804900aa 0x3d43bf841503ba 0x1ff441180b7000a 0x6145a989f0816f)))) (q (q (q (w 0x3162ea85a1000a 0xeec60e84ef0b0d 0x27dc069c4cd0996 0x4843b1853712ea) (w 0x15d435e894901fa 0x1d82075c7670baa 0x3de25a84bf1236 0x175407b80eb0931)) (q (w 0x1ba403840eb8b42 0x1b0c3278949017a 0x137c0ee86c70d7a 0x2f6062876c80e3) (w 0x2f407a80eb1171 0x1fac07a8768817b 0x28c05b80bd018b 0x246c3c840bd8186))) (q (q (w 0x319207dc4b5097e 0xdcc14b87910302 0x3ec28780e30686 0xc7410c84a1000e) (w 0x168400280bd0206 0x30c05180b70baa 0x16845a981c4817b 0x41e07a81058baa)) (q (w 0x192084c6df17e1 0x1d9c3b1877501a6 0x34e2ea857501d6 0x1e143c083bb09dd) (w 0x38c1b981c5097e 0x40407e80d30a1e 0x41c20f85d50aea 0x1e1a069c0b7020a))))) (q (q (q (q (w 0x1fcc07183730392 0x1fac07a876906de 0x2dc2ea80bd01a6 0x3012051c0c30146) (w 0x614270837b052e 0x163c21b40b7800a 0xffc0318045028e 0x1cfc23c813d096a)) (q (w 0xdcc49d84990936 0x1af438080ed17fe 0x4414b85390ec2 0x15dc1828773171e) (w 0x282022c005057a 0x1cc1ff84791556 0x1c043a0849b17fe 0x14e400880ed0d7a))) (q (q (w 0x445e140a1971e 0x12840508793017b 0xc14022848f0126 0x28e40564045800a) (w 0x13840318095075e 0x2a4087813d183a 0x11e41b9893b12f6 0x15545ff87610a4e)) (q (w 0x1b5c380873f16d2 0xa5c29c801101da 0x16dc1e287730ece 0x1e42031c305000a) (w 0x18c281848f017a 0xc1400280b7008a 0x12a022c0a30186 0x12f425b83810716)))) (q (q (q (w 0xec4f888d707ae 0x3cc09782970a72 0xb2440d8005030a 0x12c5c5878a8097) (w 0x1d32025c005030a 0x39429c80ed00ee 0x12840028b8f0f16 0xb24025876d12b6)) (q (w 0x18e07a804b902e 0x1de3bb80a50ee9 0x1bc033818b0f55 0x23c07e8119022e) (w 0x1dc18e84a101ca 0x1e4c3ca80a480cf 0x19e0028067171e 0x8b439e85631375))) (q (q (w 0x19a03bc53911da 0x114031804b0a06 0x1ad2033c0c30146 0x1d4c089806900be) (w 0x4dc072808f0316 0x1eb418e83870126 0x18c3b9800501fa 0x30c05180450096)) (q (w 0x2d943f9404580ce 0xdec1d789b5039a 0xbe427084ef03aa 0xc142bb82bd04e2) (w 0x3c43d181f50f7a 0x18e5c784e48097 0x1e8c09b8a110e91 0xc74031838701fa)))))) (q (q (q (q (q (w 0x1fc40258769000e 0x30c1648005008a 0x11605184a70146 0x12e284884300c1) (w 0x12c0224063800a 0x2cac030404b800a 0x23e426806080cf 0x28fc36186e900cd)) (q (w 0x12c02280050806 0x12c282808e8097 0x202022c045000a 0x198c33489490c96) (w 0x151c396404b85ae 0x4a42d980170a5e 0x1f7c0b381690276 0x19e2d089fb0772))) (q (q (w 0x11400288570119 0xbf201ec03d0103 0xb62047c5670ada 0x1f6120807d0152) (w 0x2da41a680750dc5 0x3a44f84075830a 0x2b8c1188269011e 0x2640b08125024e)) (q (w 0x1f7c054872d0916 0x211a047c7bf031a 0xd4c119808f019e 0xcbc1c580750f32) (w 0xf5c3ad885106f6 0x4d401d802907aa 0x1ed407785e1052e 0x1dec0c280f101e6)))) (q (q (q (w 0xf416483c510ae 0x140228865103e 0xf424782368053 0x1fe201dc005008a) (w 0x215c01d8029011a 0xa6022881f000a 0xa4432807b0009 0x23402287f9008a)) (q (w 0xa6022800510ae 0x1dec16488570111 0x27ea01dc81f0a6a 0x1e6400b807d04ea) (w 0x16843ef84b5097e 0x303401d885113e2 0x14d43bd8185057a 0x114014881f007a))) (q (q (w 0x5e02287f9000a 0x16cc20e80130fb9 0x37c16f81cd04a2 0x14b4486807f09de) (w 0x1dec181848f184a 0x15e400b87b501e2 0x1143ef881f057a 0x168401e8005078a)) (q (w 0x1c424c40138052 0x1414b804510ae 0x12fc42c8798802f 0xf40228017096a) (w 0x2db200bc4e30052 0x77410081fb003e 0x27c436381870c9e 0x25e201dc2970932))))) (q (q (q (q (w 0x1cb400c809d0776 0x20c22f81290a62 0x54c0a785b30766 0x3941b9818b00fa) (w 0x1f7c25a84bf0f32 0x7c00140718b42 0x8040fd837d069a 0x193c1ea83d716b2)) (q (w 0x136437186970cf2 0xea001c1dd0302 0xf400b885100e2 0x1ed407f80f90ff2) (w 0x4c07a877b01fa 0x140228029108e 0x29b44da40138102 0x14b43cc84ef0356))) (q (q (w 0x1f7c181848f184a 0x9c3bd40178af2 0x140228485002e 0x5e0098029007a) (w 0x7e2428c3509b5 0x21c053824111cd 0x1a441d8889024a 0xdcc072811500be)) (q (w 0x6040c387990eb6 0x107c251801f02d6 0x1dec07e87b5000a 0x5c40f802781ea) (w 0x4c014803d008a 0x215c04680450ff2 0x982009c005008a 0x3040368577060a)))) (q (q (q (w 0x107c00682c90026 0x206c05f87ea802f 0x36c30640299046 0x235c2e081810e7a) (w 0xe1c14b82c90a72 0x1db43bf80ff016a 0xa607a80288077 0x14014803b0ed1)) (q (w 0x4c20f800d002e 0x15dc1828058801b 0xee00283c50182 0x1da43bf811f0ed9) (w 0xec00280290ee6 0x36009800d0186 0x1e7432684890211 0x5ac0c582010ebe))) (q (q (w 0x45c3dc804900e6 0xa5c0ee80fd0232 0x128406087fd1046 0x462014c31d000a) (w 0x14e4076874d00e6 0x5ac14b858c8077 0x128408c81170092 0x64408b403d863a)) (q (w 0x3f409b87a30e92 0xa401d8387007a 0x1418e84a10182 0x5c00680130186) (w 0x27340178a64802f 0xf1402c40298082 0xc440608577000a 0xbe00680130186))))))))) (q (q (q (q (q (q (q (w 0x14420a81dd1341 0xb24081812f184e 0x1e7201dc82301fe 0x143fe803b06ca) (w 0xdcc018403b9096 0xe1c0ee80768063 0x1fc201ec00502e2 0xee01d803d094e)) (q (w 0xea01ec13307a9 0x3400b80c3005e 0x2fc3bd400d8026 0x5e3fc88570026) (w 0x4c406804d0015 0x2c141e9400b8ff2 0x23742f8838d0722 0x1b4434b8887007e))) (q (q (w 0x12fc1a186e30dae 0x3540638b690302 0x123c15e879905c2 0x4c06082e90606) (w 0xbe081800510ae 0x1de425a85f30c8d 0x1e6461380310812 0x4dc3ad810b0322)) (q (w 0x4c0608851052e 0x3fc164810310ae 0x207c07e87b5070e 0x219400b800b005e) (w 0xc600680050ff2 0x1a5c1a38b050079 0x12fc2f886e30cee 0xee06a8b690302)))) (q (q (q (w 0x11c40b080470751 0x214155826b04d2 0x26424580ab0162 0x62c03980a90e5a) (w 0xfc0658846807f 0xa5c09b87bf0eb6 0x6c012801d0bc2 0xc401d8799184e)) (q (w 0x3f405a80ff0f6a 0xb24017881f070e 0xf1400b81030016 0x215c3fc8865000a) (w 0x1e12005c013001a 0x2b22006c767019a 0x11e43a683bd031a 0xa5c4e2842b03d2))) (q (q (w 0x19443b6843d030a 0x88c112824b04ae 0xcf425a85270442 0x1efc48d88d30b0e) (w 0x15d41e285a106e6 0x3432840178baa 0x2f9a00bc01700d6 0x8c00e82970dfa)) (q (w 0xdcc0028a67004a 0x1400b82c9025e 0x27142548a96803b 0x161c2d885270992) (w 0x8e2ea85a111a6 0x172c4a485370241 0x13bc60983bb0d1e 0x17c419d80230686))))) (q (q (q (q (w 0x1d8c06a8181052e 0x1ddc07b87750ec2 0x2d407a80fd01fe 0x17542ba80050b42) (w 0x1400b801d001a 0xdec46483d4801b 0x15d421e829703d2 0x246c25a80b30f7e)) (q (w 0x1db40c285d50b42 0x14009806b015e 0x133403240178086 0x1d9c60e80fd0ec6) (w 0x16843df80b301ea 0x22e200ec5d50aea 0x3d43b08181003e 0x138c0578017003a))) (q (q (w 0x10c0028013001a 0x79410c400d8016 0x7140bb4017863a 0xbac33b401d96a6) (w 0x1e4414b81810006 0x31c002884301f6 0x148400e809b0f22 0x138c0d6834306e6)) (q (w 0x8644be84a1002e 0x4c060800d063a 0x2c2ea80430b42 0x10c05780c48007) (w 0x1a006c0030016 0x40c18e82190136 0x10c0098003001a 0x1e28680038016)))) (q (q (q (w 0x642e9827b00cd 0x15e41b985a100fa 0x2682006c7df0762 0x211c0ea8057082a) (w 0x3c43da800d181a 0x7341048005057a 0x27c1b9832b000e 0xf1400980c10ef6)) (q (w 0x1fe40058043000a 0x2744296400d8006 0xf200bc303057a 0x1b8c1a68697040e) (w 0x6042f884d918ca 0x12fc06380d501fe 0x5a00ec799052e 0x36c37140178fbe))) (q (q (w 0x4bc16484d914ce 0x62200fc7f9052e 0x5600a80850132 0x641dd809702cd) (w 0x61c3ad8073002a 0xdcc3ef807d003e 0x207c07e87b50316 0x4c0608043002e)) (q (w 0x9c4238071000a 0x5c40f80fd0f6a 0x1c00980c1001a 0xc002800b0086) (w 0x3400b881f003a 0x10c00188570ff2 0x2c00980c1000a 0x19e437a820a8007)))))) (q (q (q (q (q (w 0xa003c6d30d9e 0x100c62e400b80c6 0x146c4268485082a 0x2c28280610a2e) (w 0xa002c0050006 0x40028857001e 0xe0bc84d88003 0x2c2002c11d09b5)) (q (w 0x2e04c816708de 0x2c0b084b102cd 0xc2c4a8400b812e 0x3e1858aba801b) (w 0x4e0fd8c6105a5 0x286200ac9e911ad 0xa842244017830e 0x76000880e8033))) (q (q (w 0x2ffa00fca3d0b95 0x12742744023890a 0x6430840258332 0x21ec0d1401988a6) (w 0x164c02c402789b6 0x2122017c2bd13a2 0x3a011c7fb0046 0x25f4130400f8aee)) (q (w 0xbe4be802e8063 0x1d7201dc1850171 0x1eda01ec79b03c6 0x1c435403f801e) (w 0x24ca003c1dd082a 0x3c401f404382ca 0x62c18e8a14807f 0x3d420a877d1342)))) (q (q (q (w 0x1b8c013404583ba 0x912023c6190c42 0x203a026c6d30dc6 0x1c7402d84e11842) (w 0x126c2c0802110c6 0x2c742e0856106f6 0x1c6424f898d0e76 0x119c240847b0d7a)) (q (w 0x17ec26d802708ca 0x259c36b4027809a 0x3d41b44027804e 0x11c013810c809b) (w 0x2e82013c0f301de 0x11e41888ad0646 0x15ec42d83430052 0x12461b402990ce))) (q (q (w 0xc8c012811304fe 0xa3c4e640258bb2 0x1a440128831052e 0x1f8c01489811252) (w 0x2992012c18b10ce 0xb4c1a180470082 0x62c01286471252 0x35c06c879b0be2)) (q (w 0xacc2bd885b0182 0x216c06c80bb10ce 0x3d4556804b0efa 0x1fec174839d01f2) (w 0x1c72012c2b301fe 0x1b1407c81ff0042 0xb5c334866b0c96 0xacc07f81dd1266))))) (q (q (q (q (w 0x122432481fa8043 0x1d7454e8831030e 0x1fec556895917d2 0x2db2014c39d0942) (w 0x1060ff81fb0532 0x21ec43681450051 0x2d043cd80410c8a 0x34406b80d90192)) (q (w 0x9401080c1122a 0x774174885b1092 0x8640780ff0ff6 0x240a012cb8d0c89) (w 0xa5c41888ad0646 0x940fd802984fe 0x129c3be8867155a 0xe742bd802101ea))) (q (q (w 0x863fd81dd05d2 0xa6433857b0051 0x3043cd8343178d 0xeb4089835907de) (w 0x6443f185d90646 0x20c410380068083 0x12402a875d0082 0x17c401280290402)) (q (w 0x1df443380f9155a 0xe7442d80f5094e 0x3fc3fd81dd05d2 0x140c42940258566) (w 0x94424839d0372 0x843fd81b70366 0x12fc1454021901e 0x140c1ce4025896a)))) (q (q (q (w 0x1060da8b388053 0xe3c0c988ad07e5 0x10410386551062 0xdec42d827f04ba) (w 0x311c25088488083 0x81c41880251122 0x8040fd8049036a 0x7742bd885b0082)) (q (w 0x3d43be831d0ff6 0x214c26f8021073a 0x2792012c6e50c8a 0x87a020c0c101ca) (w 0xb408c82c100de 0x1c42484a1005b 0x2ab411585f1004a 0xe7418e82e901f2))) (q (q (w 0x137c3fd86e507b2 0x1df442986bd0082 0x1d72003c02101ea 0x1e6c35c8a0f0066) (w 0x30407280e701be 0x39450084a1063a 0x2ab442484a1005a 0xc741748007171a)) (q (w 0x841ce80f50efa 0x712003c02901fe 0x961ce80451402 0x64c08980491379) (w 0x1af402080251062 0x212420a8b8d0d42 0x1fec1748aad000e 0xe7407a877d063a))))))) (q (q (q (q (q (w 0x67401e40078042 0xab2010c16b0332 0xfbc124801f14ba 0x108a00fc3a707e6) (w 0xfcc00f86350586 0x1f8c19f880f0042 0xe9c1ce830b0aee 0xfa012c0071042)) (q (w 0xfcc00f86350586 0xe7418585770fc6 0x1df40038821074e 0x654126401f804a) (w 0x1343be40298efa 0x340fb8852805b 0xb4068861f0372 0xa43ae8a9d00a6))) (q (q (w 0x943be801f02d6 0x20c43fd85b71142 0x360038821073a 0xe7400e82bd007d) (w 0xb5401b8662803f 0xb0c0ea867f0686 0xe9401f82f30562 0xc2c3f181730f6e)) (q (w 0x34409a875d073a 0x1fec0038821003e 0x6c0f586b8804b 0x19fc2a582f30892) (w 0xb141618145074a 0xfc3cd80270f6e 0x944f884bf01e2 0x7c06881350eba)))) (q (q (q (w 0xc2c3fd87e310b6 0x1c410839d1062 0x1ae200dc00d10ce 0x2e0f5800b00d2) (w 0x94c00fca9f03d9 0xbcc33f800b01c2 0xb141ce830b074a 0x1c41082c30c6a)) (q (w 0x17c132400b8fc6 0x1e6c00c8ba90d72 0xb1400587b7182e 0x20841ce830b0fc6) (w 0x21400f400b800e 0xe8c1538c170f36 0xbdc32e82f90f6e 0xc2c2bb800b001e))) (q (q (w 0x2e0038821073a 0x2fa408984a100f1 0x13d2004c00901ba 0xe74185802b0942) (w 0x2600486b8801f 0xc2c27a84a11805 0x660038821073a 0xe74185800f0011)) (q (w 0x1e6a004c0071042 0x122400c8009061a 0x26433800b0eba 0x102005c3a513b5) (w 0x136436c8031116a 0x12fc00587b702de 0x7415e88790f36 0x2e1ce830b0aee))))) (q (q (q (q (w 0x1df400580210011 0x1c410800d0036 0x5c5b640099062 0xe4101800b8116) (w 0x1bb437386970c9e 0x29a406880d90192 0x2a006c1b90086 0x2f6a005c0d10192)) (q (w 0x17a404886010076 0xec49f400f8676 0x51432f860314ca 0x19ac3628499096e) (w 0x2c00782b705ae 0x2644101886d03b2 0x1a4432386cb0e06 0x3420484070372))) (q (q (w 0xd4537400b852e 0x126415a8c61096e 0x14ac45a89291842 0x3e0dc86e7177e) (w 0x172009c08b0025 0x4c32686df0006 0x14ac00780c90926 0x2c49486e7177e)) (q (w 0x3420484070372 0x106c0be4003852e 0x13c26f800303be 0xa5c003885b10a6) (w 0x18e2001c7fb0012 0x2094249853b0c7a 0x275438383e90046 0x1b3c25b84bd0bf6)))) (q (q (q (w 0x121443581c50da6 0xc27185031092 0x2e00487fb073a 0xc1443388b30f6d) (w 0x36410801d057a 0x3040728a0113e1 0x15dc078802f0efa 0x208400e8305078a)) (q (w 0x240bc839d000e 0x1c1ce800b001a 0x2afc32f80148017 0x614002848308fe) (w 0x1554429877d0a56 0x1b5c38085030942 0x129c29c80111092 0x216c00e83050f8e))) (q (q (w 0xa5c0038821073a 0x2c2db85df0ff6 0x13d2002c009078a 0x2c00280030a06) (w 0x442d8247073a 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h28 h33 h42 h43 h47 h48 h51 h56 h58 h59 h62 h64 h112 h116 h122
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u44 := (R u48 (R u43 (R u42 Z2224 42) 43) 48)
  have u115 := (R u51 Z2594 51)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4035,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1014 u28 28) u52 52),(R u42 Z1723 42),Z3352⟩,⟨(R Z270 u5 5),Z1187,(R u48 Z2020 48),Z3601⟩,⟨(R u11 Z533 11),Z1422,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3826⟩,⟨(R u48 Z793 48),Z1557,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3940⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4063 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),Z1819,Z3439⟩,⟨Z363,Z1216,Z2269,Z3652⟩,⟨(R Z640 u5 5),Z1438,(R u101 (R u85 Z2742 85) 101),Z3862⟩,⟨(R u21 (R u1 Z836 1) 21),Z1583,(R u121 Z3132 121),Z3962⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4106,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1084 21),(R u101 Z1892 101),Z3505⟩,⟨Z459,(R u121 Z1271 121),(R u48 Z2344 48),Z3710⟩,⟨Z705,Z1496,(R u56 Z2815 56),Z3896⟩,⟨Z906,Z1603,(R (R (R Z3236 u47 47) u59 59) u64 64),Z3984⟩⟩,⟨⟨⟨Z173,Z4161,Z173,Z173⟩,(R u21 Z1140 21),Z1957,Z3559⟩,⟨Z491,(R Z1337 u122 122),(R Z2537 u115 115),Z3763⟩,⟨(R Z771 u75 75),Z1536,(R u57 Z2925 57),Z3918⟩,⟨(R u51 Z954 51),Z1643,(R (R Z3315 u112 112) u120 120),(R Z4013 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4044,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u116 Z1024 116),(R u42 Z1732 42),Z3385⟩,⟨Z293,(R u56 Z1191 56),(R u56 (R u48 Z2031 48) 56),Z3606⟩,⟨(R u11 Z570 11),Z1426,(R u116 Z2693 116),Z3830⟩,⟨Z798,Z1561,Z3084,Z3944⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4071,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1066 85),(R (R Z1843 u44 44) u52 52),Z3449⟩,⟨Z400,Z1225,Z2276,Z3658⟩,⟨Z648,Z1444,(R u56 Z2765 56),Z3868⟩,⟨(R u85 (R u65 Z862 65) 85),Z1587,(R u121 Z3144 121),Z3966⟩⟩,⟨⟨⟨Z141,(R Z4112 u62 62),Z141,Z141⟩,(R u85 Z1104 85),(R u101 (R Z1904 u69 69) 101),Z3510⟩,⟨(R u42 Z469 42),Z1288,(R (R Z2377 u106 106) u112 112),Z3716⟩,⟨Z717,Z1511,(R (R Z2855 u115 115) u120 120),Z3900⟩,⟨Z923,Z1609,Z3258,Z3988⟩⟩,⟨⟨Z178,(R u85 Z1156 85),(R u37 Z1970 37),Z3568⟩,⟨Z502,Z1341,(R (R Z2562 u52 52) u58 58),Z3780⟩,⟨(R Z776 u75 75),Z1540,(R u121 Z2937 121),Z3922⟩,⟨Z970,Z1652,Z3319,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4049,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u116 Z1034 116),Z1765,Z3424⟩,⟨(R Z326 u5 5),Z1196,(R (R Z2112 u106 106) u107 107),Z3615⟩,⟨Z607,Z1430,(R (R u116 (R Z2698 u115 115) 116) u120 120),Z3835⟩,⟨Z808,Z1569,(R u116 Z3096 116),Z3949⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4077 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u116 Z1858 116),Z3462⟩,⟨Z404,Z1235,(R u101 Z2317 101),Z3668⟩,⟨Z678,(R u21 Z1456 21),Z2797,Z3880⟩,⟨Z883,Z1592,(R Z3207 u122 122),Z3975⟩⟩,⟨⟨⟨Z157,Z4145,Z157,Z157⟩,(R u85 Z1109 85),(R u37 Z1910 37),Z3517⟩,⟨(R u42 Z475 42),Z1305,(R (R Z2430 u107 107) u112 112),Z3722⟩,⟨Z721,(R Z1524 u62 62),(R u56 Z2875 56),Z3905⟩,⟨Z930,(R (R Z1629 u28 28) u64 64),Z3262,Z4001⟩⟩,⟨⟨Z184,(R u85 Z1166 85),(R u101 Z1995 101),Z3574⟩,⟨(R u43 (R u11 Z519 11) 43),(R (R Z1363 u28 28) u59 59),(R u116 Z2568 116),Z3786⟩,⟨Z783,Z1544,(R u121 Z2944 121),Z3927⟩,⟨Z989,Z1656,Z3325,Z4022⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4057,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1049 21),(R u51 (R u43 Z1782 43) 51),Z3432⟩,⟨Z335,(R u56 Z1201 56),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3620⟩,⟨(R Z615 u75 75),Z1434,(R u37 (R u21 Z2716 21) 37),Z3858⟩,⟨Z815,Z1574,(R u57 Z3117 57),Z3958⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z4094,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u21 Z1080 21),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3473⟩,⟨(R u11 (R u1 Z420 1) 11),(R u57 Z1248 57),(R u48 Z2333 48),Z3683⟩,⟨Z697,(R u85 Z1475 85),(R u56 (R u51 Z2811 51) 56),Z3884⟩,⟨Z898,Z1598,Z3226,Z3980⟩⟩,⟨⟨⟨Z163,Z4157,Z163,Z163⟩,Z1129,(R u101 Z1934 101),Z3524⟩,⟨(R u42 Z479 42),(R Z1313 u58 58),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3759⟩,⟨(R Z748 u47 47),Z1529,(R (R u56 Z2883 56) u64 64),Z3913⟩,⟨(R u51 Z943 51),Z1633,Z3297,Z4007⟩⟩,⟨⟨Z190,(R u85 Z1170 85),Z2011,Z3579⟩,⟨(R u43 (R u11 Z528 11) 43),(R Z1391 u75 75),(R u51 Z2613 51),Z3792⟩,⟨(R u48 Z787 48),Z1550,(R u121 Z3038 121),Z3935⟩,⟨(R Z1010 u28 28),(R u101 (R u65 Z1698 65) 101),Z3337,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4037,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1015 u28 28) u52 52),(R u42 Z1726 42),Z3359⟩,⟨Z284,Z1188,(R u56 (R u48 Z2025 48) 56),Z3602⟩,⟨Z565,Z1423,(R u116 Z2687 116),Z3827⟩,⟨(R u48 Z795 48),Z1558,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3941⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4064,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1061 85),Z1822,Z3443⟩,⟨Z376,Z1219,(R (R (R Z2270 u106 106) u107 107) u112 112),Z3653⟩,⟨(R Z643 u5 5),Z1439,(R u101 (R u85 Z2745 85) 101),Z3863⟩,⟨(R u21 (R u1 Z842 1) 21),Z1584,(R u121 Z3137 121),Z3963⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4108,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1085 21),(R u101 Z1895 101),Z3506⟩,⟨(R u42 Z463 42),(R u121 Z1274 121),(R u42 Z2347 42),Z3712⟩,⟨Z708,Z1500,(R u51 Z2823 51),Z3897⟩,⟨Z908,Z1605,(R (R Z3237 u47 47) u59 59),Z3985⟩⟩,⟨⟨⟨Z174,(R Z4165 u62 62),Z174,Z174⟩,(R u21 Z1141 21),Z1958,Z3563⟩,⟨Z496,(R Z1338 u122 122),Z2541,Z3764⟩,⟨(R Z772 u75 75),Z1537,(R u57 Z2927 57),Z3919⟩,⟨Z957,Z1647,(R (R Z3316 u112 112) u120 120),(R Z4014 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4045,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u116 Z1028 116),(R Z1735 u33 33),Z3399⟩,⟨Z300,Z1193,Z2044,Z3612⟩,⟨Z576,Z1427,(R (R u116 (R Z2694 u115 115) 116) u120 120),Z3831⟩,⟨Z804,Z1562,Z3085,Z3945⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4073,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1068 85),(R (R Z1844 u44 44) u52 52),Z3454⟩,⟨Z401,(R Z1230 u120 120),(R u37 Z2284 37),Z3663⟩,⟨Z656,Z1445,(R u56 Z2766 56),Z3871⟩,⟨(R u85 (R u65 Z868 65) 85),Z1588,Z3204,Z3968⟩⟩,⟨⟨⟨Z149,Z4113,Z149,Z149⟩,(R u85 Z1106 85),(R u37 Z1906 37),Z3512⟩,⟨Z471,Z1293,Z2424,Z3718⟩,⟨Z718,Z1512,(R u56 Z2862 56),Z3901⟩,⟨Z924,Z1614,Z3259,Z3990⟩⟩,⟨⟨Z180,(R u85 Z1157 85),(R u37 Z1971 37),Z3569⟩,⟨(R Z507 u106 106),(R u11 Z1353 11),(R (R Z2563 u52 52) u58 58),Z3782⟩,⟨Z777,Z1541,(R u121 Z2938 121),Z3923⟩,⟨Z979,Z1653,Z3321,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4050,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u116 Z1035 116),(R u43 Z1770 43),Z3425⟩,⟨Z331,(R u56 Z1197 56),(R u42 Z2135 42),Z3616⟩,⟨(R Z612 u75 75),Z1431,(R (R u116 Z2699 116) u120 120),Z3837⟩,⟨Z809,Z1571,Z3097,Z3953⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4078,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R u116 Z1861 116),Z3467⟩,⟨Z405,(R u57 Z1239 57),Z2325,Z3670⟩,⟨Z683,(R u21 Z1462 21),Z2799,Z3881⟩,⟨Z894,Z1595,(R Z3209 u122 122),Z3976⟩⟩,⟨⟨⟨Z158,(R Z4146 u62 62),Z158,Z158⟩,(R u85 Z1110 85),(R u37 Z1911 37),Z3519⟩,⟨Z476,(R (R Z1310 u28 28) u58 58),(R u48 Z2450 48),Z3724⟩,⟨Z723,(R Z1525 u62 62),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3906⟩,⟨Z932,(R Z1630 u64 64),Z3263,Z4002⟩⟩,⟨⟨Z185,(R u85 Z1167 85),(R u101 Z1998 101),Z3575⟩,⟨(R u43 (R u11 Z521 11) 43),(R Z1388 u75 75),(R u116 Z2580 116),Z3787⟩,⟨(R u48 Z784 48),Z1545,(R (R u121 Z2945 121) u122 122),Z3928⟩,⟨Z990,Z1657,Z3327,Z4026⟩⟩⟩,⟨⟨⟨⟨Z35,Z4059,Z35,Z35⟩,(R u21 Z1053 21),(R u51 (R u43 Z1785 43) 51),Z3433⟩,⟨Z343,(R u56 Z1202 56),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3632⟩,⟨(R Z616 u75 75),Z1435,(R u37 (R u21 Z2719 21) 37),Z3859⟩,⟨Z817,Z1577,(R u57 Z3118 57),(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z4098,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,(R u21 Z1081 21),(R u101 Z1889 101),Z3488⟩,⟨(R u65 Z437 65),Z1256,(R u42 Z2336 42),Z3684⟩,⟨Z701,(R u85 Z1487 85),(R u56 (R u51 Z2812 51) 56),Z3885⟩,⟨Z899,Z1599,(R (R (R Z3232 u47 47) u59 59) u64 64),Z3981⟩⟩,⟨⟨⟨Z164,(R Z4158 u62 62),Z164,Z164⟩,(R u21 Z1130 21),(R u101 Z1936 101),Z3525⟩,⟨Z480,(R (R Z1314 u28 28) u58 58),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3760⟩,⟨Z760,Z1530,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3915⟩,⟨Z944,Z1634,Z3303,Z4008⟩⟩,⟨⟨Z258,(R u85 Z1171 85),(R u48 Z2016 48),Z3589⟩,⟨(R u43 (R u11 Z530 11) 43),(R Z1392 u75 75),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3810⟩,⟨Z789,Z1553,Z3052,Z3937⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 (R u65 Z1703 65) 101),Z3339,(R Z4032 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4038,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u116 Z1019 116),(R u42 Z1727 42),Z3372⟩,⟨Z287,(R u56 Z1189 56),(R u56 (R u48 Z2028 48) 56),Z3603⟩,⟨(R u11 Z566 11),Z1424,(R u116 Z2688 116),Z3828⟩,⟨(R u48 Z796 48),Z1559,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3942⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4066,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1062 85),(R (R Z1839 u44 44) u52 52),Z3445⟩,⟨Z378,Z1220,(R (R (R Z2271 u106 106) u107 107) u112 112),Z3654⟩,⟨Z645,Z1440,(R u101 (R u85 Z2746 85) 101),Z3864⟩,⟨(R u21 (R u1 Z847 1) 21),Z1585,(R u121 Z3138 121),Z3964⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4109,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1102,(R u101 Z1896 101),Z3508⟩,⟨Z465,(R u121 Z1277 121),Z2365,Z3713⟩,⟨Z710,Z1501,(R u51 Z2824 51),Z3898⟩,⟨Z920,Z1606,Z3247,Z3986⟩⟩,⟨⟨⟨Z175,Z4166,Z175,Z175⟩,(R u21 Z1142 21),(R u37 Z1959 37),Z3564⟩,⟨Z497,(R Z1339 u122 122),Z2551,Z3775⟩,⟨(R Z773 u75 75),Z1538,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3920⟩,⟨Z967,Z1648,Z3317,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4047,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u116 Z1031 116),Z1750,Z3412⟩,⟨Z308,Z1194,Z2050,Z3613⟩,⟨(R (R Z591 u28 28) u44 44),Z1428,(R (R u116 (R Z2695 u115 115) 116) u120 120),Z3832⟩,⟨Z805,Z1563,(R u116 Z3087 116),Z3946⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4074,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1069 85),Z1849,Z3458⟩,⟨Z402,(R Z1231 u120 120),(R u101 Z2304 101),Z3665⟩,⟨(R Z669 u69 69),Z1446,(R Z2778 u62 62),Z3872⟩,⟨(R u85 (R u65 Z873 65) 85),Z1589,(R Z3205 u122 122),Z3969⟩⟩,⟨⟨⟨Z151,Z4142,Z151,Z151⟩,(R u85 Z1107 85),(R u37 Z1907 37),Z3514⟩,⟨(R u42 Z472 42),Z1294,Z2428,Z3719⟩,⟨Z719,Z1514,(R u56 Z2863 56),Z3902⟩,⟨Z927,Z1620,Z3260,Z3993⟩⟩,⟨⟨Z181,(R u85 Z1158 85),(R Z1983 u47 47),Z3570⟩,⟨(R Z510 u106 106),(R u11 Z1355 11),(R (R Z2565 u52 52) u58 58),Z3783⟩,⟨Z780,Z1542,(R u121 Z2941 121),Z3924⟩,⟨(R Z985 u115 115),Z1654,Z3322,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4052,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1036,(R u51 (R u43 Z1773 43) 51),Z3427⟩,⟨Z333,Z1199,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3618⟩,⟨(R Z613 u75 75),Z1432,Z2700,Z3841⟩,⟨Z811,Z1572,(R Z3101 u122 122),Z3955⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4080,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),(R u116 Z1864 116),Z3470⟩,⟨(R u11 (R u1 Z408 1) 11),(R u57 Z1242 57),Z2329,Z3672⟩,⟨Z684,(R u21 Z1467 21),(R Z2802 u120 120),Z3882⟩,⟨Z896,Z1596,(R Z3210 u122 122),Z3978⟩⟩,⟨⟨⟨Z160,Z4147,Z160,Z160⟩,(R u85 Z1111 85),(R u37 Z1913 37),Z3521⟩,⟨(R u42 Z477 42),(R (R Z1311 u28 28) u58 58),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3756⟩,⟨Z724,(R Z1526 u62 62),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3910⟩,⟨Z936,(R (R Z1631 u28 28) u64 64),Z3291,Z4005⟩⟩,⟨⟨Z186,(R u85 Z1168 85),(R u101 Z2000 101),Z3577⟩,⟨(R u43 (R u11 Z522 11) 43),Z1389,(R Z2592 u122 122),Z3789⟩,⟨Z785,Z1546,(R u121 Z3026 121),Z3932⟩,⟨Z992,Z1658,Z3328,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4060,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1057 21),(R (R Z1812 u107 107) u115 115),Z3434⟩,⟨Z346,Z1213,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3635⟩,⟨Z617,Z1436,(R u37 (R u21 Z2720 21) 37),Z3860⟩,⟨Z820,Z1580,(R u57 Z3124 57),Z3960⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),(R Z4100 u62 62),(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u21 Z1082 21),(R u101 Z1890 101),Z3495⟩,⟨(R u65 Z441 65),(R u121 Z1265 121),(R u48 (R u42 Z2340 42) 48),Z3707⟩,⟨Z702,(R u85 Z1488 85),(R u56 (R u51 Z2813 51) 56),Z3886⟩,⟨Z901,Z1600,(R (R Z3233 u59 59) u64 64),Z3982⟩⟩,⟨⟨⟨Z165,(R Z4159 u62 62),Z165,Z165⟩,(R u21 Z1131 21),(R u101 Z1939 101),Z3528⟩,⟨Z486,Z1331,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3761⟩,⟨Z766,Z1532,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z3916 u62 62)⟩,⟨(R u51 Z945 51),Z1639,(R (R Z3311 u112 112) u120 120),Z4011⟩⟩,⟨⟨(R Z268 u5 5),Z1180,(R u56 Z2017 56),Z3598⟩,⟨(R u43 (R u11 Z531 11) 43),(R Z1393 u75 75),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3816⟩,⟨(R u48 Z790 48),Z1554,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3938 u62 62)⟩,⟨(R Z1012 u52 52),(R u101 (R u65 Z1704 65) 101),Z3341,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4042,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u116 Z1022 116),(R u42 Z1729 42),Z3375⟩,⟨Z288,Z1190,(R u48 Z2029 48),Z3604⟩,⟨(R u11 Z567 11),Z1425,(R u116 Z2689 116),Z3829⟩,⟨(R u48 Z797 48),Z1560,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3943⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4067,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1064 85),(R (R Z1842 u44 44) u52 52),Z3446⟩,⟨Z380,Z1222,(R (R (R Z2272 u106 106) u107 107) u112 112),Z3656⟩,⟨Z647,Z1442,Z2753,Z3866⟩,⟨(R u21 (R u1 Z849 1) 21),Z1586,(R u121 Z3143 121),Z3965⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4111,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1103 85),(R u101 Z1901 101),Z3509⟩,⟨(R u42 Z466 42),Z1282,Z2375,Z3715⟩,⟨Z713,Z1503,Z2852,Z3899⟩,⟨Z922,Z1608,Z3257,Z3987⟩⟩,⟨⟨⟨Z176,(R Z4167 u62 62),Z176,Z176⟩,(R u21 Z1144 21),(R u37 Z1961 37),Z3566⟩,⟨Z499,(R Z1340 u122 122),Z2560,Z3776⟩,⟨(R Z775 u75 75),Z1539,(R u121 Z2935 121),Z3921⟩,⟨Z968,Z1650,Z3318,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4048 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u116 Z1033 116),(R Z1760 u106 106),Z3418⟩,⟨Z309,(R u56 Z1195 56),(R (R Z2058 u112 112) u120 120),Z3614⟩,⟨Z604,Z1429,(R (R u116 (R Z2696 u115 115) 116) u120 120),Z3833⟩,⟨Z806,Z1566,(R u116 Z3095 116),Z3948⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4076,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1073 85),(R u116 Z1852 116),Z3460⟩,⟨Z403,(R Z1232 u120 120),(R u101 Z2307 101),Z3666⟩,⟨Z671,(R u21 Z1449 21),Z2796,Z3875⟩,⟨(R u85 (R u65 Z875 65) 85),Z1591,(R Z3206 u122 122),Z3973⟩⟩,⟨⟨⟨Z155,Z4143,Z155,Z155⟩,(R u85 Z1108 85),(R u37 Z1909 37),Z3515⟩,⟨(R u42 Z474 42),Z1296,(R (R Z2429 u107 107) u112 112),Z3721⟩,⟨Z720,Z1517,(R u56 Z2869 56),Z3903⟩,⟨Z929,(R (R Z1628 u28 28) u64 64),Z3261,Z3994⟩⟩,⟨⟨Z182,(R u85 Z1159 85),(R u101 Z1986 101),Z3572⟩,⟨(R u43 (R u11 Z516 11) 43),(R u11 Z1358 11),(R (R Z2567 u52 52) u58 58),Z3784⟩,⟨(R u48 Z781 48),Z1543,(R u121 Z2943 121),Z3925⟩,⟨(R Z988 u115 115),Z1655,Z3323,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4053,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1045 21),(R u43 Z1774 43),Z3430⟩,⟨Z334,(R u56 Z1200 56),(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3619⟩,⟨(R Z614 u75 75),Z1433,(R u37 (R u21 Z2710 21) 37),Z3854⟩,⟨Z814,Z1573,Z3105,Z3956⟩⟩,⟨⟨⟨Z88,Z4088,Z88,Z88⟩,(R u21 Z1078 21),Z1866,Z3471⟩,⟨(R u11 (R u1 Z417 1) 11),(R u57 Z1245 57),(R u48 (R u42 Z2330 42) 48),Z3680⟩,⟨Z694,Z1470,Z2806,Z3883⟩,⟨Z897,Z1597,Z3211,(R Z3979 u62 62)⟩⟩,⟨⟨⟨Z161,Z4156,Z161,Z161⟩,(R u85 Z1112 85),Z1931,Z3522⟩,⟨(R u42 Z478 42),(R (R Z1312 u28 28) u58 58),(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3758⟩,⟨(R u11 Z730 11),Z1527,(R u56 (R Z2882 u52 52) 56),Z3912⟩,⟨Z941,(R (R Z1632 u28 28) u64 64),Z3294,Z4006⟩⟩,⟨⟨Z187,(R u85 Z1169 85),Z2009,Z3578⟩,⟨(R u43 (R u11 Z525 11) 43),(R Z1390 u75 75),(R u51 Z2610 51),Z3791⟩,⟨(R u48 Z786 48),Z1547,(R u121 Z3029 121),Z3934⟩,⟨Z995,(R u101 (R u65 Z1692 65) 101),Z3331,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4062,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1818,Z3436⟩,⟨(R Z349 u69 69),Z1214,(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u47 47) u59 59),Z3641⟩,⟨Z618,Z1437,(R u101 (R u85 Z2736 85) 101),Z3861⟩,⟨Z830,Z1582,(R Z3129 u62 62),Z3961⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4102,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u21 Z1083 21),(R u101 Z1891 101),Z3501⟩,⟨(R u65 Z449 65),(R u121 Z1268 121),(R u48 (R u42 Z2342 42) 48),Z3708⟩,⟨Z703,(R u85 Z1490 85),(R u56 Z2814 56),Z3895⟩,⟨Z903,Z1601,(R (R (R Z3234 u47 47) u59 59) u64 64),Z3983⟩⟩,⟨⟨⟨Z172,Z4160,Z172,Z172⟩,(R u21 Z1133 21),(R u101 Z1941 101),Z3531⟩,⟨Z488,(R Z1336 u122 122),(R u57 (R u51 Z2490 51) 57),Z3762⟩,⟨Z770,Z1533,(R u57 Z2923 57),Z3917⟩,⟨(R u51 Z946 51),Z1641,(R (R Z3314 u112 112) u120 120),Z4012⟩⟩,⟨⟨(R Z269 u5 5),Z1182,(R u56 (R u48 Z2019 48) 56),Z3599⟩,⟨(R u43 (R u11 Z532 11) 43),Z1421,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3823⟩,⟨(R u48 Z792 48),Z1556,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3939⟩,⟨(R (R Z1013 u28 28) u52 52),Z1712,Z3351,Z4034⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
