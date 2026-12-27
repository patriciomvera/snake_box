import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 11216124826914795126800) (lf 122609976533143) (lf 138555311210682)) (node (lf 927837190414786694) (lf 12819325083) (lf 70925010329693) (lf 3309867)) (node (lf 981886983818403986) (lf 1630279) (lf 136904835916005) (lf 3457383)) (node (lf 1035927981531652230) (lf 16040714439) (lf 141303419347121) (lf 136350717116456))) (node (node (lf 13221601413) (lf 3959857203) (lf 1810525) (lf 9445872513899808129212)) (node (lf 46732801122323) (lf 12685058221) (lf 13134568226422340206660) (lf 3350935)) (node (lf 999903581552427150) (lf 963883583378350214) (lf 136905372803241) (lf 3449251)) (node (lf 128104447385737) (lf 132506252353743) (lf 2007267) (lf 138550679928886))) (node (node (lf 13355901063) (lf 11363464596172608667668) (lf 139103053766869) (lf 17248952545)) (node (lf 7822230220957683957892) (lf 12819226783) (lf 13208364209916567371846) (lf 3375445)) (node (lf 99517145063557) (lf 8560226109437932765320) (lf 132507057823949) (lf 117657408552976)) (node (lf 11879686309) (lf 5704933395) (lf 16712114389) (lf 138552693194836))) (node (node (lf 11342585993) (lf 105015642742935) (lf 9298154428528259072156) (lf 3375389)) (node (lf 118208171532423) (lf 46734143692805) (lf 62129454243913) (lf 3440993)) (node (lf 56628540153895) (lf 14832738501) (lf 132507192058031) (lf 1277980)) (node (lf 91277957943850287122137102) (lf 121510330785941) (lf 70376865202232) (lf 138553766936676)))) (node (node (node (lf 9798992004) (lf 16174686383) (lf 1108003719927611542) (lf 68727732019293)) (node (lf 936828446616682632) (lf 9224227824150620029082) (lf 106390194929471084095471648) (lf 3375413)) (node (lf 85837127663781805736230924) (lf 47833655336967) (lf 132506789404873) (lf 3211631)) (node (lf 31338833174537) (lf 16040714383) (lf 9445818464107209818288) (lf 125356405981236))) (node (node (lf 7231862348606289805445) (lf 12550840499) (lf 51133398294557) (lf 70926889590881)) (node (lf 10537312403) (lf 16980091053) (lf 130307766132933) (lf 3293509)) (node (lf 53328528777233) (lf 40136939708425) (lf 8855486620552901755048) (lf 3391869)) (node (lf 1044928033423917192) (lf 132505178579145) (lf 2023651) (lf 123158724870216))) (node (node (lf 40134925950983) (lf 846776247694688404) (lf 139103322218709) (lf 3227907)) (node (lf 47832446984199) (lf 17248542909) (lf 9076870068535266394310) (lf 3490133)) (node (lf 125906229502117) (lf 181425459019852) (lf 139104127590605) (lf 1179664)) (node (lf 12684992677) (lf 14430150867) (lf 16980549813) (lf 131955757547606))) (node (node (lf 24740957921293) (lf 1107989974220161174) (lf 53332690001999) (lf 3522845)) (node (lf 10067542152) (lf 11953868503918762827780) (lf 57731273269289) (lf 3539297)) (node (lf 10846928735012546469894) (lf 14832738445) (lf 1974385) (lf 117658348077086)) (node (lf 16040468655) (lf 990909030104334484) (lf 141303956300009) (lf 136355548954736)))) (node (node (node (lf 4630585349) (lf 16174686381) (lf 104576584825608357357961242) (lf 14020102025499227553852)) (node (lf 1543675923) (lf 68723570810925) (lf 140752589668572) (lf 3506485)) (node (lf 990895282651824268) (lf 127007486189767) (lf 128108608430249) (lf 3441009)) (node (lf 89464347826477860678582308) (lf 53331750395977) (lf 1007699) (lf 1474612))) (node (node (lf 2617434119) (lf 1482805) (lf 68725987057741) (lf 141304224751841)) (node (lf 10537312389) (lf 9298010295745849426076) (lf 9003074085041039229124) (lf 3457353)) (node (lf 55528894308389) (lf 12101532526851584983048) (lf 68727060930661) (lf 3506557)) (node (lf 1433773) (lf 123709085524113) (lf 2056403) (lf 136352864600136))) (node (node (lf 110510650499207) (lf 9002857884217955877012) (lf 139103322218653) (lf 3350935)) (node (lf 10671546503) (lf 140750240579760) (lf 9076870068535266164902) (lf 3473751)) (node (lf 1026919682631073957) (lf 14631420108) (lf 1135039063399170220) (lf 109961632350236)) (node (lf 15906349229) (lf 14430134419) (lf 16712130791) (lf 125359358771296))) (node (node (lf 918828891648401540) (lf 66524279136309) (lf 123710025195735) (lf 3375401)) (node (lf 1228936) (lf 125908377215173) (lf 66527500738633) (lf 3391845)) (node (lf 100616656707719) (lf 6376005711) (lf 70926084186161) (lf 1294366)) (node (lf 12819226767) (lf 1098999269653250196) (lf 140754200477928) (lf 2064508)))) (node (node (node (lf 10000343173) (lf 16174686353) (lf 14967070875) (lf 139104127525053)) (node (lf 14161207443) (lf 12685107357) (lf 194620404039779) (lf 3473719)) (node (lf 105014031999119) (lf 127007083520135) (lf 136904835899593) (lf 3359091)) (node (lf 89464347826477860678565896) (lf 62128917192721) (lf 679987) (lf 123157516910646))) (node (node (lf 11208302727) (lf 11363464596172608782372) (lf 68725718556701) (lf 17249050849)) (node (lf 14295408773) (lf 12819325111) (lf 9003074083391570215076) (lf 3195211)) (node (lf 10773132750418941878276) (lf 128106595147913) (lf 68726792429645) (lf 86871082516496)) (node (lf 1417261) (lf 8855446076609906966672) (lf 1728691) (lf 125358553464916))) (node (node (lf 9731907717) (lf 11437260579666835947542) (lf 139103053652125) (lf 3514795)) (node (lf 14429642887) (lf 1613893) (lf 66527500755045) (lf 3211615)) (node (lf 1368103) (lf 5167947789) (lf 62129856897071) (lf 125354795368476)) (node (lf 4228259887) (lf 1531270608053633044) (lf 16577781943) (lf 1835104))) (node (node (lf 113809185431687) (lf 4228358203) (lf 123710025097375) (lf 3522857)) (node (lf 87421711769747) (lf 125908377182341) (lf 66528037642281) (lf 3539301)) (node (lf 127005875364007) (lf 14966989007) (lf 111225898279995991730552880) (lf 123156577386536)) (node (lf 1450033) (lf 1540282755446358038) (lf 8389615675) (lf 1450033))))) (node (node (node (node (lf 1106053) (lf 11879702697) (lf 1108007568553951430) (lf 2072701)) (node (lf 927837191354310790) (lf 16845889723) (lf 12987084341976450695248) (lf 3326251)) (node (lf 981886983952621714) (lf 47834058006599) (lf 128108608659657) (lf 3506535)) (node (lf 1384489) (lf 13893165199) (lf 9445818464107210014928) (lf 1376296))) (node (node (lf 11074183301) (lf 3959873587) (lf 53332555817045) (lf 9445872510601273245884)) (node (lf 46732801187861) (lf 12685058205) (lf 13134568226422340206628) (lf 3547567)) (node (lf 18144022470673) (lf 1035941177416278150) (lf 132506789159081) (lf 3187075)) (node (lf 128104984289417) (lf 123709085573265) (lf 2007251) (lf 1490998))) (node (node (lf 13356032135) (lf 103915996995749) (lf 121510733455517) (lf 1157563659344281824)) (node (lf 1237015) (lf 105015642808479) (lf 13208364209916567371814) (lf 3391829)) (node (lf 125906229469349) (lf 1044945627757707400) (lf 132507057823917) (lf 123154966773776)) (node (lf 12685025453) (lf 6107619411) (lf 16712114357) (lf 1736788))) (node (node (lf 13490069641) (lf 135801968320663) (lf 9298167940976408625308) (lf 3391773)) (node (lf 118209782145159) (lf 55530236715013) (lf 62129454243881) (lf 3473761)) (node (lf 56627600613383) (lf 15906480325) (lf 132507191861423) (lf 100066161770526)) (node (lf 11879702695) (lf 134705007206597) (lf 8590925880) (lf 1867876)))) (node (node (node (lf 1089541) (lf 11879686313) (lf 1108007568553853078) (lf 68727732019261)) (node (lf 936845489248256140) (lf 1548349) (lf 12987084341976450596896) (lf 3391797)) (node (lf 121508719730837) (lf 56630687948871) (lf 132506789404841) (lf 3285391)) (node (lf 31339370061861) (lf 1712209) (lf 9445818464106941382832) (lf 126455917625396))) (node (node (lf 1105927) (lf 12148170899) (lf 53332555767885) (lf 70926889525345)) (node (lf 12147925139) (lf 16980091037) (lf 130307766132901) (lf 3375433)) (node (lf 1351717) (lf 57729796874309) (lf 9150634525732254580904) (lf 3416479)) (node (lf 1044931881915957384) (lf 132506252353741) (lf 2023635) (lf 125357748158536))) (node (node (lf 40134925950981) (lf 1098981675319574692) (lf 123709890928797) (lf 3252619)) (node (lf 10671546515) (lf 17248542897) (lf 9076870068535266394278) (lf 3539285)) (node (lf 125905692565637) (lf 1695949) (lf 139104127590573) (lf 86871887822876)) (node (lf 11611185293) (lf 14698586323) (lf 16443547861) (lf 136353804124246))) (node (node (lf 42333143965709) (lf 1107986125593821334) (lf 53332690001951) (lf 3326245)) (node (lf 10067542152) (lf 117111747322053) (lf 66528037642341) (lf 3309923)) (node (lf 100617059377319) (lf 15906480269) (lf 70926084202605) (lf 123155906297886)) (node (lf 12819226791) (lf 1098999269653364884) (lf 1153058410315284712) (lf 138554572243056)))) (node (node (node (lf 2483200005) (lf 11879653521) (lf 14967087323) (lf 14020102025499227422780)) (node (lf 10134659219) (lf 68723570810909) (lf 140752589668560) (lf 3522869)) (node (lf 1302559) (lf 113812943986823) (lf 136905372803301) (lf 3457393)) (node (lf 89464347790445215167578120) (lf 62128917192777) (lf 1007667) (lf 109963377180726))) (node (node (lf 4764917767) (lf 31339638579237) (lf 68725987057693) (lf 17249050873)) (node (lf 12147990677) (lf 1564735) (lf 9003074085041039229092) (lf 3490121)) (node (lf 55528088969221) (lf 12101532530700077023240) (lf 62129722662989) (lf 3539325)) (node (lf 1532077) (lf 132506252353681) (lf 2056371) (lf 138551887888456))) (node (node (lf 11342520455) (lf 1098981675319459988) (lf 139103053717709) (lf 3416479)) (node (lf 12282224791) (lf 17181425852) (lf 9076870067985174806694) (lf 3490135)) (node (lf 1026915284316102788) (lf 1679437) (lf 1135037413527748780) (lf 116558702215196)) (node (lf 15906218125) (lf 1744981) (lf 16712130775) (lf 126458870415456))) (node (node (lf 918828892453707908) (lf 66524279136297) (lf 123710025195679) (lf 3408169)) (node (lf 1212552) (lf 117111478853765) (lf 66527500738601) (lf 3424613)) (node (lf 127005875314855) (lf 6375989319) (lf 62129722499121) (lf 98967321215016)) (node (lf 16040583343) (lf 1761367) (lf 140754200461544) (lf 16040583343)))) (node (node (node (lf 11074084997) (lf 8855234388183685070992) (lf 14698569883) (lf 9445872513900345131228)) (node (lf 14161240211) (lf 16980091067) (lf 15504023779) (lf 3506487)) (node (lf 855771350710796430) (lf 127008023109831) (lf 136904835899561) (lf 3391859)) (node (lf 92919941079177) (lf 123709085573321) (lf 1666398938913718322) (lf 125356540198966))) (node (node (lf 13355786375) (lf 11363464596172608782356) (lf 123709890978005) (lf 141303956250849)) (node (lf 14295670933) (lf 12819325087) (lf 9003074085041038983332) (lf 3244363)) (node (lf 99517413531813) (lf 128106595131529) (lf 68726792429613) (lf 100065222246416)) (node (lf 4094042157) (lf 1728595) (lf 9224480056518695862450) (lf 126458065109076))) (node (node (lf 11342520453) (lf 11437233557518980268054) (lf 9298167940976811344076) (lf 3547567)) (node (lf 14429905047) (lf 46734412161093) (lf 57731273498697) (lf 3318163)) (node (lf 30239724216359) (lf 14027432133) (lf 1648379043718479918) (lf 131951865233436)) (node (lf 7449485359) (lf 12544200348022960848916) (lf 16577650871) (lf 126459138850916))) (node (node (lf 96217938927759) (lf 12819341499) (lf 1008928926708908190) (lf 3162411)) (node (lf 837756402579759250) (lf 954875284611965060) (lf 62129453998121) (lf 3359079)) (node (lf 127005875298439) (lf 16040730831) (lf 111225898279994892218925104) (lf 125355600674856)) (node (lf 62125695688745) (lf 1540278906820018198) (lf 8255135803) (lf 62125695688745))))) (node (node (node (node (lf 1204357) (lf 132503030849705) (lf 999917328870719638) (lf 70926889607277)) (node (lf 1187857) (lf 12550824091) (lf 12986944728738600452128) (lf 3440943)) (node (lf 1286173) (lf 56630151028807) (lf 128108608659625) (lf 3539303)) (node (lf 22542605918217) (lf 16040845519) (lf 9445818464107210014896) (lf 109963242962996))) (node (node (lf 13221666949) (lf 3691405331) (lf 68725987057755) (lf 2105473)) (node (lf 46732801122309) (lf 16980091061) (lf 13134550210374361710628) (lf 3178821)) (node (lf 53328528793629) (lf 1035945575865442438) (lf 136904835670185) (lf 3219847)) (node (lf 792726454291169416) (lf 132505178595473) (lf 2007219) (lf 116561655005256))) (node (node (lf 7305658333200028598407) (lf 103915996881045) (lf 139103053766813) (lf 3162371)) (node (lf 47832446984211) (lf 860289795624386718) (lf 13208337187768711561254) (lf 3424597)) (node (lf 125905424130181) (lf 1044949476249747592) (lf 139104396091565) (lf 125353990062096)) (node (lf 11879686285) (lf 5839151123) (lf 16980549861) (lf 125358687682646))) (node (node (lf 13490266249) (lf 855784546461073558) (lf 1826911) (lf 3440925)) (node (lf 7896026205551422750854) (lf 55531042086981) (lf 66527500755017) (lf 3490145)) (node (lf 56628540203047) (lf 13758931085) (lf 131957436039342) (lf 109961766567966)) (node (lf 12819243183) (lf 121510330671253) (lf 8121024568) (lf 131956831289446)))) (node (node (node (lf 1409359877) (lf 132503030833321) (lf 9076798001593970114710) (lf 68726792364093)) (node (lf 936845489248256136) (lf 68723570860085) (lf 12987084341976316379168) (lf 3424565)) (node (lf 846763051944411276) (lf 56630687883271) (lf 136904835915977) (lf 3342703)) (node (lf 31339370061833) (lf 53331750412361) (lf 9445818463007429755056) (lf 131953475846196))) (node (node (lf 2617319431) (lf 12550856883) (lf 68725987057749) (lf 70926621089889)) (node (lf 14295408787) (lf 139100905971885) (lf 128108474179749) (lf 3408201)) (node (lf 29140078370853) (lf 12101532530700077023300) (lf 9150666052578913616040) (lf 3441021)) (node (lf 1044931881915941000) (lf 123709085556881) (lf 2023603) (lf 126457259802696))) (node (node (lf 40134926016521) (lf 1098981675319574676) (lf 139103322218701) (lf 3293443)) (node (lf 12282159251) (lf 17248526513) (lf 8781695141208057757862) (lf 3359063)) (node (lf 125906229436549) (lf 1794253) (lf 1135039063399366828) (lf 92369446043676)) (node (lf 15906218149) (lf 14295916691) (lf 16443547829) (lf 138552827412566))) (node (node (lf 86321394720901) (lf 1107989974220062870) (lf 52232909938719) (lf 3227943)) (node (lf 1228948) (lf 125907840344261) (lf 62129454227529) (lf 3342691)) (node (lf 96218610196615) (lf 8707854109071898083468) (lf 62129856946257) (lf 125354929586206)) (node (lf 11745419407) (lf 1098995421161226388) (lf 140754200477940) (lf 1966192)))) (node (node (node (lf 4630683653) (lf 16174686377) (lf 14832853147) (lf 14020088513050138345532)) (node (lf 14161191059) (lf 68723570745373) (lf 140752589652176) (lf 3359031)) (node (lf 52231030448159) (lf 127008023060679) (lf 132506789388489) (lf 3482023)) (node (lf 89464347826474012186542088) (lf 53331750363153) (lf 811091) (lf 116560447045686))) (node (node (lf 9597689991) (lf 29140480991253) (lf 68725718556749) (lf 141304224686305)) (node (lf 14295474325) (lf 34638307647519) (lf 8707908163813707907236) (lf 3539273)) (node (lf 55528894341157) (lf 12101532530700077006856) (lf 68727060930637) (lf 3383707)) (node (lf 1532079) (lf 8855446076609906966728) (lf 1859795) (lf 1638472))) (node (node (lf 13490004103) (lf 1499191) (lf 121510330736797) (lf 3449251)) (node (lf 14429708439) (lf 17181425840) (lf 1908841) (lf 3539287)) (node (lf 1026919682362613892) (lf 6241755205) (lf 1957999) (lf 117658213859356)) (node (lf 1433647) (lf 1531274456545771588) (lf 16712130743) (lf 131956428636256))) (node (node (lf 25840603766799) (lf 66524279119913) (lf 123710025162959) (lf 3457321)) (node (lf 32437673631771) (lf 125907571875973) (lf 57731139051561) (lf 3457381)) (node (lf 127004935774343) (lf 7449731143) (lf 111225898279995991999184976) (lf 109962437656616)) (node (lf 16040452239) (lf 52232641372183) (lf 2056315) (lf 16040452239)))) (node (node (node (lf 13221568645) (lf 1466419) (lf 16846119067) (lf 9445872513900345131196)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 1876069) (lf 3522871)) (node (lf 999886538786652302) (lf 118211393151111) (lf 128108474212521) (lf 3539315)) (node (lf 97318121808009) (lf 132505178595529) (lf 2023669) (lf 126456051843126))) (node (node (lf 11208351879) (lf 11363446580124630417428) (lf 139103322218715) (lf 17249018097)) (node (lf 99516339626117) (lf 12819292335) (lf 1892455) (lf 3293515)) (node (lf 95119098552453) (lf 1044949476249747652) (lf 13429788193594314162220) (lf 109960827043856)) (node (lf 7315267629) (lf 5839167571) (lf 16980582645) (lf 131955623329876))) (node (node (lf 13490004101) (lf 11437260579666835849238) (lf 9298167940976811344028) (lf 3383707)) (node (lf 118209782145171) (lf 55530505183301) (lf 57731273498665) (lf 3375457)) (node (lf 56628003282983) (lf 14832771277) (lf 1648378493358686254) (lf 136349911810076)) (node (lf 7449468967) (lf 1531274456545656852) (lf 2039929) (lf 131956697071716))) (node (node (lf 113811198713999) (lf 12685107355) (lf 1004422578034032798) (lf 3244331)) (node (lf 981871590655615122) (lf 1026932878649892996) (lf 66527500509225) (lf 3408231)) (node (lf 819750800968704134) (lf 14027448463) (lf 132507191877809) (lf 126455112319016)) (node (lf 62125695672361) (lf 1540282755446259734) (lf 16980599003) (lf 62125695672361))))) (node (node (node (node (lf 1204359) (lf 11879702673) (lf 1108007568553951382) (lf 70926889607229)) (node (lf 792713258540826760) (lf 16845856923) (lf 12987084341976450695200) (lf 3178801)) (node (lf 85837127663781805736280084) (lf 56630687899719) (lf 136905372803303) (lf 3178861)) (node (lf 31339370061863) (lf 14966972559) (lf 8892402629997261095088) (lf 116560312827956))) (node (node (lf 13221798021) (lf 12282405043) (lf 68725718605909) (lf 70926889590897)) (node (lf 10182836931262867980292) (lf 12684992669) (lf 13134568226422339960868) (lf 3227973)) (node (lf 53328528793617) (lf 1646665) (lf 9150666052579048063144) (lf 3375485)) (node (lf 1044931881915957412) (lf 123709085556937) (lf 2056439) (lf 117661166649416))) (node (node (lf 1122313) (lf 134702859460757) (lf 123709890928845) (lf 3187075)) (node (lf 47832447049751) (lf 12819341489) (lf 128108608413863) (lf 3473749)) (node (lf 99517413499013) (lf 1044949476249731208) (lf 132507057627309) (lf 136349106503696)) (node (lf 15906250925) (lf 6107586579) (lf 16980549845) (lf 126458199326806))) (node (node (lf 7379454313395251101828) (lf 1107989974220161190) (lf 53332690034775) (lf 3473693)) (node (lf 10134659209) (lf 55531042021381) (lf 66527500754985) (lf 3514795)) (node (lf 56628540137479) (lf 15906611405) (lf 131407076245678) (lf 116558836432926)) (node (lf 11879702671) (lf 1098999269653364932) (lf 70376865202232) (lf 1884262)))) (node (node (node (lf 2483101701) (lf 11879686289) (lf 6376104027) (lf 14020102025499227553884)) (node (lf 936845489248239752) (lf 68723570860061) (lf 1153045214564942032) (lf 3473717)) (node (lf 990895282651873428) (lf 118211393167559) (lf 136904835915945) (lf 3408241)) (node (lf 57728186064937) (lf 62128917192783) (lf 1007715) (lf 138550545711156))) (node (node (lf 4764803079) (lf 12282388627) (lf 53332555767837) (lf 141304224751857)) (node (lf 117110136283283) (lf 139100905906333) (lf 130307497435301) (lf 3424585)) (node (lf 55528357437477) (lf 99135754491495030974873608) (lf 1941613) (lf 3473789)) (node (lf 163831125229612) (lf 132506252353737) (lf 2056419) (lf 131954818023496))) (node (node (lf 9731907719) (lf 1098977826827436180) (lf 123709890863261) (lf 3326211)) (node (lf 14429642899) (lf 12752224432) (lf 9076843046387410583718) (lf 3408215)) (node (lf 810742502202318980) (lf 1794255) (lf 1080994217999302828) (lf 100066027552796)) (node (lf 12684992653) (lf 14698602707) (lf 16443416757) (lf 1753174))) (node (node (lf 95117487743109) (lf 31339772813353) (lf 12913148743045081579550) (lf 3309863)) (node (lf 10067542152) (lf 112713432342661) (lf 62129454227497) (lf 3375461)) (node (lf 127005338443943) (lf 1695823) (lf 62129856946225) (lf 131951999451166)) (node (lf 16040452263) (lf 9003002017000365523092) (lf 136905708437736) (lf 2031736)))) (node (node (node (lf 9463472261) (lf 132503030800529) (lf 14967070931) (lf 14020102025498287898684)) (node (lf 10403111059) (lf 12685107381) (lf 6913040483) (lf 3408183)) (node (lf 52231030431771) (lf 118210990497927) (lf 132506789388457) (lf 3539313)) (node (lf 89464347826477860678582280) (lf 62127843385361) (lf 811059) (lf 117659958689846))) (node (node (lf 10134560903) (lf 33538930286613) (lf 51132995575837) (lf 17249050865)) (node (lf 12147925125) (lf 1432179320012783646) (lf 9003056068993060733092) (lf 3162443)) (node (lf 55528894275589) (lf 128107132035271) (lf 68727060930605) (lf 85771570872336)) (node (lf 12483674284) (lf 8855378520966094717072) (lf 1859763) (lf 117661971955796))) (node (node (lf 110512261111943) (lf 11437260579666835947558) (lf 139103053717661) (lf 3482023)) (node (lf 12282159239) (lf 17181409456) (lf 62129454243941) (lf 3359067)) (node (lf 1026919682631049348) (lf 7315497029) (lf 62129856897103) (lf 123155772080156)) (node (lf 3288719399) (lf 1531274456545771540) (lf 16577781975) (lf 138553498501216))) (node (node (lf 96216999387271) (lf 1531963) (lf 123710025162911) (lf 3506473)) (node (lf 50029859676187) (lf 125908377247941) (lf 66528037642313) (lf 3506533)) (node (lf 100617059360903) (lf 14027448519) (lf 111225344864161882050265136) (lf 116559507521576)) (node (lf 8781505959783715618958) (lf 1540282755446358086) (lf 8389615707) (lf 8781505959783715618958)))) (node (node (node (lf 11074117765) (lf 3691421747) (lf 9224371956933029675162) (lf 9445872513900345000124)) (node (lf 1220629) (lf 139100906021021) (lf 59930162520101) (lf 3277119)) (node (lf 999903581552459926) (lf 127008023044231) (lf 136905372803273) (lf 3252619)) (node (lf 128104984289445) (lf 114912858284177) (lf 2056437) (lf 131953610063926))) (node (node (lf 11208417415) (lf 11363464594523139899412) (lf 123709890977949) (lf 17249018081)) (node (lf 117110136283269) (lf 12819292319) (lf 57731273252903) (lf 3342667)) (node (lf 125905692598437) (lf 936859236700815496) (lf 139104396091621) (lf 116557896908816)) (node (lf 7315234853) (lf 6107603027) (lf 16712114405) (lf 136353669906516))) (node (node (lf 110512261111941) (lf 11437260579116744491030) (lf 9298167940976811278492) (lf 3178773)) (node (lf 100615985488007) (lf 55531042054213) (lf 66528037642343) (lf 3408225)) (node (lf 30239321546759) (lf 15906513101) (lf 132507192058063) (lf 138548935098396)) (node (lf 7449600047) (lf 121510330785989) (lf 8590925928) (lf 136354743648356))) (node (node (lf 96217938911367) (lf 16845873339) (lf 1843297) (lf 3260715)) (node (lf 981886983952629915) (lf 1026937276964839556) (lf 132506789404901) (lf 3424615)) (node (lf 1035923583082487942) (lf 14966972615) (lf 132507057856689) (lf 131952670539816)) (node (lf 62125695639569) (lf 12617996332616565440534) (lf 16980598971) (lf 62125695639569))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfda3f9c30707ed 0x1e7a3fac30b08d2 0x223fbc79d09be 0x1fee02787f980b2) (w 0x99613285ad04d9 0x92612485a504a5 0xfe2136c22704d1 0x16441ea47fd877a)) (q (w 0x1cb436387ff8c1e 0x1bcc37a86550cae 0x14c416f84ed094e 0x200e28883409003) (w 0x201602a805d0011 0x1882403c72b0de1 0x932310c6230b3e 0x1cd436646238546))) (q (q (w 0x13142cb825a9013 0x195c32c87010d36 0x5841fe86d10da6 0x1a5232bc30709d2) (w 0x1cac394480b8e6a 0x183c407c6df101b 0x12d42d084ba9023 0x2060fa8080896b)) (q (w 0xfac29f802505f9 0x171c2fe861b07ce 0x16641fc41f58796 0xfc42d183e88977) (w 0x31c10f825887d3 0x204e1de83d687e3 0x205605580b70011 0x205e06580d10011)))) (q (q (q (w 0x20661de80c707f5 0x101620285ab0815 0xfb2205c475061e 0x1c3a40dc0bf05e6) (w 0x14fc3c4481d901a 0x186a40fc78d0f1e 0xb040db48218b4e 0x125c26048238576)) (q (w 0x198e3958662904b 0x1b02413c0bb07d5 0x1fc2414c6cd0e6a 0x20ae2f685a70c3a) (w 0x20b63da851f0fd9 0x18cc3f8482f8be6 0x17cc2ce85f09063 0x20ce39286b88be7))) (q (q (w 0x166a41ac7350db9 0x1fba41bc65d0e32 0x202c34448399062 0x14942f9483b84ae) (w 0x20fe2ca84a4907b 0x1b7c420c72b0d85 0x211636e84849087 0x12c2423c2f10685)) (q (w 0x20d436648498a3a 0x8f2425c485106b 0xc54267484d84e2 0x1b9637386e4909f) (w 0x17b2428c3150811 0x1c8436248538b7a 0x215e17583e690ab 0x1012413c5cf104d))))) (q (q (q (q (w 0x147c2f94859862e 0x217610581b690b7 0xb5a42fc2eb07d1 0x1a5412b4861842a) (w 0x218e1d784948d2b 0x1f3a426c21f1099 0x14fc31048658ba6 0x16f42e387be90cf)) (q (w 0x1e4405d87c290d3 0x1a0436d86bc90d7 0x17b2436c1af0692 0x17542f6486f8ba6) (w 0x21ce29285ee90e3 0x8fa43ac21505a1 0x194434148778b26 0x20ec4264683835e))) (q (q (w 0xf241f5483b84e2 0x20ee10f883a90f3 0xafc43dc17104c9 0x21fe2ff81b690fb) (w 0x22061a1835b0689 0x1a2a441c1c1036d 0x1b9c34848858e56 0xf6411e88878d92)) (q (w 0x1bd438a86c69113 0x223625283d91117 0x992447c22f0011 0x16641ed489182d6) (w 0x1b9c3644893847e 0x225e10a81ac912b 0xd4242cc47110b1 0x226e22388998876)))) (q (q (q (w 0x1bea44ec4770809 0x2286377889f8e6a 0x228e2d585b904d5 0x9aa452c8a10989) (w 0x1a040d748a7843a 0x9ec0f582c49153 0x14440ba81aa9157 0x22be1c08566915b)) (q (w 0x176418c888f04d5 0xd841a848b182e6 0x124c24a837f0826 0x82c09d81ac9167) (w 0x22de10a82d4916b 0x22e606c80cf0011 0x9aa45dc0b301e5 0x33400448bd8bb6))) (q (q (w 0x6aa460c0d7117f 0x1e8a461c523042a 0xaac16b48c59182 0x2326390872c918f) (w 0x2e4465c0ad0011 0x233e02380f2919b 0x17ba468c06301e1 0x78c16748d38b82)) (q (w 0x2a400448d583d6 0x1cac33948d78162 0x2c4079468b8d16 0x334460880511b3) (w 0x3b4054880491b7 0x154246dc8db01e2 0xbc425b48dd86c6 0x238639086ae91bf)))))) (q (q (q (q (q (w 0x122c19988e38dc2 0x239e38f864891cb 0x1542474c0010cfa 0x23ae25884b7039a) (w 0x15440e381cd0359 0xa7415681b691db 0x447386ba853b 0x204424148e78692)) (q (w 0x23be40786129023 0x87c11c48f1891a 0x23d6113824e91e7 0x23de361872b0d59) (w 0x152425848f9865a 0x23f610f825691f7 0xabe14f82af036d 0x2372327c6510c9d))) (q (q (w 0x6b425b81c70b02 0x12822c0c1430966 0x1b0c37883d50b2a 0x1b9c36946518ca6) (w 0x64247fc69b11bb 0x8b40db49018262 0x10bc05183d69207 0x203e407848c920b)) (q (w 0x241e09884f50949 0x121a484c2b905a5 0xef41fb490b9086 0x23be4778486921b) (w 0x1aca487c8ff04b5 0x244633b86b38dce 0x208a489c1970666 0x245616b82d5054e)))) (q (q (q (w 0xf5248bc3990915 0x170c2f5491985be 0x215642a872c9237 0x1b24309859107ad) (w 0x1a4432a86590e5a 0x192400046558d1a 0x197434a46498c96 0x19662df84b08c97)) (q (w 0x19760f581e305a1 0x16142c5835f0aa5 0x1a561ab860e8d1b 0x24760bc890304d1) (w 0x19e248fc2270495 0x24860cb86798cb6 0x6da34ec65b0d39 0x14c43bf492382de))) (q (q (w 0xcca492c77b0c7a 0x1a4a493c39309f6 0x23a40d7465b8cb6 0x23a60a4891e8d27) (w 0xf72494c6550475 0x13b41c982df11f2 0x24ae3da87ed0fc6 0x19f40d7492d8c7a)) (q (w 0x24be42a83d68cfb 0x164430749318c1e 0x24ce360872707ae 0x24d62c985991261) (w 0x1f7249bc58f0941 0x1aec1a4493989ea 0x24ee14b81b68d77 0x1ca41ea85910c25))))) (q (q (q (q (w 0x1c4a329c6530d86 0x238c19647138e2a 0xe4c16f84ed091a 0xb7c276832c8e53) (w 0x24f640386ac91c7 0x93249fc8070ce5 0x72412649418046 0x1ac638a86b09287)) (q (w 0x12ca4a2c8f707b1 0x10ac1ea49478a96 0x191c32280009293 0x191e38a86748c8b) (w 0x22487c90f07f5 0xbe425b494b803a 0x253e0138008929b 0x6524a8c5a504d1))) (q (q (w 0x122a4a9c13109ea 0xfa24aac3fd106a 0x20c42f542f985f2 0x17aa4abc4c70ba2) (w 0x16f43f849598c66 0x257639a867092b7 0x255a4afc45707d5 0x1943da495792b6)) (q (w 0xb7c30b892512b7 0x1b041eb83d5046e 0x3b2492c6250e4e 0x18f4032892b013e) (w 0x1b341fd80c30f06 0x10b42df89250e6a 0x3c2492c26f077a 0x24ae1de83fb0186)))) (q (q (q (w 0x14c44b0c63d0fd9 0x1b041eb82370c2e 0x24ac36687350e4e 0xef42168625124a) (w 0x24ae46b80ec924b 0x24a614980a31251 0x30c494892b0ec1 0x10c1808159121e)) (q (w 0x258e1de842d043e 0xc044b189250fc5 0x255c3e785bf0c4a 0xcca492c5c10f86) (w 0x17043e14963808e 0x1d84051892c92cb 0x10c18080d51256 0x24ae4b2842d0b7e))) (q (q (w 0x3cc3a480610f05 0x1ca440081270262 0x24b431e809f0fda 0x18943f187710f6a) (w 0xc04394c42d0b7e 0x249418a89651256 0x2542492c7a312ae 0x24ae2e880d3057e)) (q (w 0x24d41498655047d 0x236c298809f0ec2 0x1ca431e87ed01da 0x16fc3f186250602) (w 0x4c42e087c3085a 0x1ed2394c5bf0fc6 0xf543b082df11b6 0x1b3439a86c1120a))))))) (q (q (q (q (q (q (w 0x1f3c1de846b07fa 0x10b439480c301b6 0x1f8c3e187710f06 0x1ca62e085bf0602) (w 0x1ca2496c5310c1d 0x255c49281731256 0xa1c14285ba8e53 0xa1e41a8482850b)) (q (w 0x17ba492c04701d1 0x1ca626385d10e52 0x11bc1a488330db1 0x1b6603280f288df) (w 0xfea07cc0f90239 0x23fc1fd411d8d9e 0x170c2f7483384be 0x131c2e8879111ff))) (q (q (w 0x1cc449647298e52 0x24d6150893a9257 0x17c626385d10be1 0x18fc3ec47298e52) (w 0x17c62f887291277 0xb7c30b885507a9 0x255e33c819092a3 0x24a24b2c3c907d9)) (q (w 0x1cd437749298872 0x25a6069826892cf 0x8f44b5c5970945 0x25be0e0815292db) (w 0x93412582d7017a 0x70416b40bd8546 0x25c6126802302a6 0x24d24b9c5950981)))) (q (q (q (w 0x25d616a82d3040e 0x92a4bbc4391025 0x169c2d6861d0956 0x25e62e185f30bda) (w 0x18742d981c10495 0x524411497b838e 0x25f612582d312e2 0x21b24bfc43907ad)) (q (w 0x17b207ac0f501ee 0x260e31f89818b82 0x1744283863b0bd5 0x140424d84ce930b) (w 0xaf40db49878ba2 0xcd24c5c2b91313 0x18fc437498d91ee 0x1bca4c8c5c3131f))) (q (q (w 0x11d420148c99192 0x89c4a0891e9327 0xf3c23884029283 0x265e1e88408932b) (w 0x224ccc5db01ba 0x20a41eb499b879a 0xa9c0db499d8ffa 0x10fc081499f8532)) (q (w 0xb5c0e2810d0222 0x24be49786129343 0x6cc11481530495 0x25c64b8824a9347) (w 0x9aa4d2c72b0df9 0x20024d3c0410086 0xe042b249a98872 0x26b62ca84c49357))))) (q (q (q (q (w 0x1c424d7c50d0bdd 0x7ac0bf47118e42 0x26ce01c80f09363 0x9ac13489a71361) (w 0x5fa4d8c0db0812 0x9ac13481eb1366 0x204c41483fa936b 0x18524dbc3bd060e)) (q (w 0x1c54396868f10ee 0x6c12748778e42 0x205c4dcc0b701e6 0x208c10482d49377) (w 0x26f64be82a1126a 0x165c37387030989 0x62426246d38da6 0x1cac35686fd0662))) (q (q (w 0x17ca0c4c9070de2 0xb7c0c447038c7e 0x10e44494189892e 0x267a449c0a30526) (w 0x26fe16a82d7057a 0x8240db899f1211 0x26da484c9bf0422 0x1b4c41949c18186)) (q (w 0xa844be46d387f6 0x11cc08048339046 0x2ac0f381210236 0xe9c24a49c385aa) (w 0x10424e3c44d138b 0x215430a441181ee 0x1bca4e5c3db1393 0x232425149cd8e42)))) (q (q (q (w 0x232629d812f0c2a 0x273e152897912e1 0x88c11282e70d25 0x1c64362859b07b6) (w 0x1c9c39687350e42 0x21b2111c8c90c2a 0xf6c25182e5025e 0x6ba097c6c50de6)) (q (w 0x48c340810900d2 0xec435e87490db6 0xb64172833f0692 0x222c25042258602) (w 0x199411283db05cb 0x17dc2fc812f0e42 0x3c44dd87710446 0x21ac40283bd0872))) (q (q (w 0x14c4127809f0156 0x1d843f8815303aa 0xa2c15282a1126a 0x1f8c4b880bd092e) (w 0x26e43da882f0a32 0x1e441858307061a 0x18fc0c1826f0f9e 0x16b42ce870309aa)) (q (w 0x14bc30e412f8ba6 0x175409787a2844b 0x1b5c39a8660825f 0xf0c07b8411020e) (w 0xe2c232849281ef 0x1ab4367833307ee 0x1b0c078872b008e 0x28c4db88130186)))))) (q (q (q (q (q (w 0x17543d14411877a 0x1e444e787f08ccb 0x84441146818c7e 0x1c02362c2d305ae) (w 0x167434046d78e2a 0x10e44db46818b5a 0x20bc3b0886b018e 0x93c38cc09f0f9e)) (q (w 0x25c405e82a102a6 0x174c31f81830a26 0x1fb42ce85ad1372 0xa5c4e18934905f) (w 0x25f441980ed0546 0x1dbe3b788339376 0x204c26289a50d85 0x1d9c3b68439092e))) (q (q (w 0x2ec4de87690e96 0xa840a9824f013e 0x1dbc2898971017a 0x135431f8183105e) (w 0x16b44dc81610ba6 0x20643e140bd8b3a 0x12b438a83ed0da2 0x7240c981530cea)) (q (w 0x93c12680470256 0x26e426a818301e6 0x45408b81068ceb 0x1a64368825f07fe) (w 0x164c39a87150cc2 0x131411186fb0e02 0x24d424b853103aa 0x14644b887e30516)))) (q (q (q (w 0x10e401589b70f6a 0x21ac40a8761077a 0x31c33a809f0166 0x2f43e788330ee2) (w 0x167426a863f0306 0x5842e985ad0b56 0x199413786810f22 0xae3818183025e)) (q (w 0x1e4205ec4770925 0x45e2f681158b86 0xc1c0c4412f8c7e 0x1d3c4d887548313) (w 0xe8423a84928447 0x1e5a1ffc35104bf 0x113c24a46619212 0x10fc24846658756))) (q (q (w 0xffc33ac471087f 0x62411186610cca 0x1c54363868f1126 0xb7c09889070dea) (w 0x13543f1826f0306 0x88e0c183270a52 0x1f844d881890f99 0x62613781830f42)) (q (w 0x5fc0db82b904cd 0x10421ffc2090422 0xffc4df87590872 0x26d43e280d7060e) (w 0x88c24b879b1362 0x1354097826f0312 0x14a42de85a50b46 0x18fc2f685bf064e))))) (q (q (q (q (w 0x257437d412f8306 0x1c0c09787c28313 0x18fc01585ed0b82 0xcfc20083248447) (w 0x3041a582ef0006 0x104c049810b08c2 0x124c24a80f101e6 0x2362085c3b100c6)) (q (w 0x9bc3c843ff80ba 0x17b42e184118f46 0x28c43b46618c7e 0x1bcc37a82930872) (w 0x4c446d84a30ec2 0x1f8c24b85310f22 0x16fc2de86610fe2 0x1f0c31f85ed0b86))) (q (q (w 0x88c41685690a52 0xac2f685bf0b82 0x18fc0c1870309aa 0x88e29886108057) (w 0x134a015c02b0fcd 0xcbc0ac85550602 0x1341cb81930aee 0xcbe2e886608327)) (q (w 0x10e438a86c71025 0x3cc3b086f5013e 0x14c43fd899f094e 0x1f8c3e7813105be) (w 0x1fc43e187b50fda 0x33406d821b022a 0x99c13481c302f2 0x13540c182d505a6)))) (q (q (q (w 0x16f428685010a0e 0x17b42d2832f0b82 0x15de2e8863f0be6 0x1d243b0820f137d) (w 0x1b1c34781931126 0x1c5433986ad0e1e 0x129c37886f50e56 0x4c416f8531036e)) (q (w 0x1fb43e187b50fc6 0x1b1c34788928327 0x1024263826a8cc3 0x64033468181b6) (w 0x3c4076826b0072 0xaf415c81928de3 0x140428384d50fe2 0x17042de85a10a1a))) (q (q (w 0x17cc2f6832f0aee 0x170c3c885d10c7e 0x64e2e8863f0bda 0x3b2197c7150de9) (w 0x17ba2bbc0f10032 0x174428086f38b7e 0x1c0628385f28df7 0x2ac3fd47358c76)) (q (w 0xaa3b3c0f101da 0x1c44357402b8326 0x1341cb83350af6 0x1abe0f182d48327) (w 0x1c4615089351046 0xb4c16b820f1045 0x81c03d81f68ed3 0xa8449a87111046)))))))) (q (q (q (q (q (q (q (w 0x8440db407b8ed2 0xb4c16b82b9057a 0x165c348823e83ef 0x1bd436489070dce) (w 0x10e4051871507aa 0x1bd609882df0cc2 0x253a388c17904cd 0x1c561f583e90132)) (q (w 0x223b7c2b9036d 0x6c124482f934e 0x35c3b348338032 0x20523b3c21b02fe) (w 0x9340e0876702f6 0x1d9e0c18227123e 0x1fbc43bc2730f45 0xb3c16986410ece))) (q (q (w 0x5dc49a476791aa 0x1fbc13987a3102a 0x139c3d641778ece 0x26e4460476789fa) (w 0x18942ef488b844e 0x222e44580ec9127 0x16e4115894b07d9 0x9cc44587a29193)) (q (w 0x5f20bbc1770fde 0x93407482270072 0x235601f817c9117 0x1872130c1eb04c2) (w 0x220c16b494b8a7e 0x1fb24aec935123e 0xc1c3d749719352 0x26cc40a497d8f92)))) (q (q (q (w 0xae44ae82c91116 0x9843f782730f46 0x5de0c1817703d6 0x1b32130c6390fe1) (w 0xb7c1fd84a512ce 0x220a164c497060e 0xec26746cd83ca 0x94c11486cc9107)) (q (w 0x482129c2d7049a 0x224c16b488b88ca 0x6dc48f81c112bb 0x17643f384e7126a) (w 0xaf415c822704d6 0x259e11389b91182 0x9924d2c0bb07d9 0x89c4dc8967118a))) (q (q (w 0x20742bd496784e6 0xb14167481d8c1e 0x26ee01587ee9353 0x16dc12549bd90ee) (w 0x16dc12749c38b42 0xf244d249cf8b42 0xd9c2a949d18b9e 0x19a4e9c589092a)) (q (w 0x7cc4e983b3075e 0x12524e9c20905aa 0xebc2c549d586be 0xdac03949d78a2a) (w 0x19c1d9808b0b12 0xb540f881f313ae 0x193c000436b8412 0x42403480f48767))))) (q (q (q (q (w 0x101207ac123020e 0x7cc2c4410788e2 0x133a327c20905aa 0x275e24d84ff0bae) (w 0xb4a4ecc04d0669 0x24d24edc28b0566 0x1abc13349dd8412 0x98c4b349df857a)) (q (w 0x1b32131c9bd0b3a 0xb5c12489e18572 0x98c4ef893505a6 0x98e4de822701da) (w 0x26f4015817712cd 0x3c440286f082ef 0xae40db820f1182 0x2dc05582d305ae))) (q (q (w 0x277c0c18263126a 0x89c4dd81770b3a 0xb7c0c94263937a 0x1fec29887b50e92) (w 0x1bc63f187ed100a 0x259e27c84f30fb9 0x3344b386250de1 0x1bc607680f30f86)) (q (w 0x3c413580391029 0x277e11380b71182 0x173c13186410de2 0x26f40bb859d0b9a) (w 0x5ec13541779376 0x5dc13082628de3 0xa5c150898882ef 0x1d22130c2d705aa)))) (q (q (q (w 0x164131c7ed03fe 0x277c07680f31182 0x7fc3a049898b3a 0x1fee3fd82629377) (w 0x230407680f10156 0x190411389891372 0x26260bb81f904c2 0x1fba4dec5c30fdd)) (q (w 0xdac4e949df90de 0x24d441180e5000a 0xdc15082a3054a 0x3cc16b82d513be) (w 0x7fc3a3436b937a 0x21bc00487e900b2 0x1b4a4e9c037019e 0x1ed41de86d3860e))) (q (q (w 0x277e3d187c30f9e 0x93c3f381530a32 0x17b42d685d11372 0x30c15987ef0be6) (w 0xb5c15089bd13a6 0x61c4c4836b05aa 0x3cc0c181f9031e 0xe8c04549d382ee)) (q (w 0x111c21d807306a2 0x26e412787470e2a 0x24d446481ff03e2 0xa8415182d50fd2) (w 0x3cc01b81f905ae 0x232625681528e2b 0x16b41f689b9049e 0x1c542f985ed0b56)))))) (q (q (q (q (q (w 0x7e416b82a10306 0x60c1b589bd13a6 0xdae0bb81f91312 0xb54159851f13bd) (w 0x147e2f980c303f2 0x98c4ef83b10119 0x24d43f381f10a3e 0x1fbc43785ed0ba2)) (q (w 0xdac05d80e7048e 0x26240c3818f0186 0x7e416a82b305ae 0x1c643b8418782ee) (w 0xb5411888230f46 0x21bc2b482a10546 0x1f9c0fc82d7048e 0x91c4c487ef130a))) (q (q (w 0x7e416b818701da 0x3c405587fb02ee 0x1fc40bb818701da 0x5dc0fc82d7054a) (w 0x5dc31f87ee82ef 0x184a0bbc98910ee 0x53412741878872 0x7bc133418f8b9a)) (q (w 0x9b40f5826a848f 0x17fc0db836b844e 0x125c261451f8b4e 0x1c462ec87108e2b) (w 0x93a38cc5d904d9 0xc07247fb9286 0x25141984877800a 0x9940f681209287)))) (q (q (q (w 0x78c13241ed8586 0xc1c24b84c48587 0xfb41788152930b 0x18fc4384989849e) (w 0x7fc3de49bd8b86 0x14241a249d38e7e 0x208c16a49df875e 0x279601f826693c7)) (q (w 0xfaa37fc7210dfd 0x9d43c847218892 0x5dc3c849e782ee 0x27ae01c800893d3) (w 0x27b6154829b036d 0xac24f7c0a312fd 0x1fba4f8c1b1036a 0xb0c16a49e793ce))) (q (q (w 0xef44ce42c3857a 0x27ce00e83ec933b 0x16ac2ce80b901e6 0x1f9c097882c93eb) (w 0x98a097c5690e6a 0x16f40bb850d0216 0xb5c2f985ed0b82 0x129a085c02b03f2)) (q (w 0x1ab437b83350ae6 0x1b0c364872b0dce 0xb7c3af80a307b2 0x1f843f587b3137e) (w 0x1f8a2b9c3bd03f2 0x26fc3b046c38dea 0x42c2b987b50d86 0x16fc2de83bd025e))))) (q (q (q (q (w 0x17cc26a85d50bda 0xb5c145818b031a 0x27a44f3802b03f2 0x17542f685c10f86) (w 0xae4f3863f13ce 0x168c2d286811361 0x1f3c2ea886f0be6 0x60c4f3802b0c7e)) (q (w 0x42e0f889ec8057 0xae0bb802b0821 0x186a097c26f0f45 0xc644ef41778952) (w 0x13f427c87ae8ae7 0x9844ee81f68d87 0xa8410882d684c3 0x186c2d784b88d93))) (q (q (w 0xa9412982d28dcf 0x1bd631387f084a7 0x1f86113822b01c9 0x20b600f81cb02a5) (w 0x247a040c3890101 0x175413643898b86 0x23d62e188f493bf 0x216a4f3c5d311a5)) (q (w 0x2cc31149e98c76 0x37e06f887c8c47 0x237a43ec0571159 0x17144a348ad8b96) (w 0x251e2ea896891bf 0x26924a6c5cb1299 0x136c4c249698b9e 0x1b9e2e286e6930b)))) (q (q (q (w 0x2472156c2ad12f5 0x175c340491d8bb2 0x64e0ff81928d03 0x160207bc46d01ed) (w 0x6cc4d0446d8b86 0x632680008b03 0x6ba326c67b035d 0x1a140f041af8cfe)) (q (w 0x19ee35b834883c3 0xd2233fc6b90691 0x1afc1a446858d7a 0x1ade37684988693) (w 0x166a24cc6eb0931 0x1c742cd46b98e36 0x1ae639586b88b37 0x1932334c6a30cd1))) (q (q (w 0x1c8c33d464d8e46 0x19fe392867e8cf7 0x1a9a336c71f0cd9 0x1c2c0d746a38e3e) (w 0x1a9e36d86a8835f 0x1a12000c6db0001 0x1a8433546858db6 0x1a862e189408cd7)) (q (w 0x992156c5c90559 0xd340fa46a9923a 0x64e27d819283eb 0x1602236c51b08d9) (w 0x176c4d842a7854e 0xb2626d82c88b03 0x129a35ec13112d9 0x1542b946bf8262))))))) (q (q (q (q (q (q (w 0x1b6e17980088ae7 0x1bae27e84f30f55 0x93c3fd801b02a5 0xebc17a83468ddb) (w 0x25ac11c470b8a2a 0x1ccc396865b139a 0x4c427785310c22 0x1c762ec84ce8e37)) (q (w 0x1a7412c471f82e6 0x153c0e8861e84b3 0x6a40e081568e47 0x1c960ba851110fa) (w 0x93a395c2710bc1 0xd12396c1430456 0x21b248ec3af0a46 0x128c25281bd06ae))) (q (q (w 0x1f8c16f87b49283 0x89c0a0824e92d7 0x1e34275878892db 0x1f8c27587ec92f7) (w 0x1e6c275879e9343 0x1ed427887e2934b 0x13ac27b87aa9363 0x1e6c2788792939b)) (q (w 0x136427587e493ef 0x228c0b8800893f3 0x1c8e391861a93f7 0x1c8a413c99b104d) (w 0x1e224fec3e706c6 0x128a3c4c78509e2 0x163c34789ff865e 0x4c4277871b0472)))) (q (q (q (w 0x83c3b74a018a62 0x1dbe16b82d3040e 0x81c501c2bd05a9 0x2802502c76f13da) (w 0x21a38dc71b0b26 0x92a500c1e503e2 0x268c1148a078046 0xab40f281b71347)) (q (w 0x282612982d705a6 0x442352c6a505d1 0x183a505c249105a 0x201c40684a30b1e) (w 0xf041df88e6941b 0x28461c98334941f 0x1654124812b0949 0xf761ee83d5013e))) (q (q (w 0xf72509c1cd0a9d 0x284a1eec841100e 0x187430f824b06ce 0x21fa509c5a70b5a) (w 0x21fe310861f038e 0x282250ac5d31301 0x932504c2a50b92 0x6da4d1c2291346)) (q (w 0x1c52107c20f040e 0x13bc3ef4a1782c2 0xafc3b84a1989f2 0xd940394a1b8f46) (w 0x287e189833e943b 0xfaa510c45310ad 0x1b40474a23817e 0x289629884a080db))))) (q (q (q (q (w 0x289e298842d1419 0x9e415b81af0d3d 0xa3c2fc8612835f 0xade2e7881a851f) (w 0x19ee33d87070a79 0x806100864d0d0d 0x1a1e2eb83150805 0x93229ec1bd0a79)) (q (w 0x76412b469f844e 0xce01984c484af 0x76e0ed81d70e29 0x206e2e482a50d3d) (w 0x1282018c0310065 0xa9448f4033892e 0x18dc3f64a298b92 0xc542644a2b8fe2))) (q (q (w 0x28be297861a945b 0x54a518c38d0665 0x4c0ca4a338a8a 0x28d61e488508027) (w 0x1fb251bc5db04d9 0xb4251cc7490432 0x1fec4c44a3b857e 0xadc2e7822b015e)) (q (w 0xc5c07184089313 0xefc1ea4a3d8bb6 0x129449f8194947f 0x1312520c49702c2) (w 0x125c26e8a1706ea 0xf24343437582c2 0x290e18a83448d0f 0x29161ce83a906a1)))) (q (q (q (w 0xfac1f6836105f9 0x292600280af148f 0x1872525c5ff0c39 0x29360db829d0a8a) (w 0x19c2527c69d0e09 0x13ec49c464b8c96 0x294622983509273 0x1ec4ba81f31269)) (q (w 0x8240db407b8ed2 0xa2c3294a538422 0x14c432843dd87ba 0xa8c1244651885a) (w 0x295e187835094ab 0x183a52cc2ef068d 0xbfc1a14a5b8bee 0x7bc0be4a5d9102))) (q (q (w 0xee252fc4cf0992 0xcf2530c3451102 0xcf2531c345003a 0x210c1eb4a6585fe) (w 0x281c1264a67890e 0x29a601b833e940f 0x1012112c28b0449 0x22535c31701c6)) (q (w 0xf941284a6d87a2 0x281c519824a94df 0x29c62d385ad0c3a 0x2002539c37b0ac9) (w 0x14e42504a75885a 0xd8c17e4a7785ba 0x1bdc44a83d494f3 0x156e384855a94f7)))))) (q (q (q (q (q (w 0x132a384c16b04cd 0xd3422e45f18be2 0x5c039445d88c6 0x124a00bc08b011a) (w 0x10f41a8408b8736 0x214e318885288c7 0xfb253ec37f0649 0x21dc0604a7f8b82)) (q (w 0x2a0e02a80089503 0x2a1602e80b701e5 0x18e4129c5c904a5 0x2a262ea8852950f) (w 0x19a545c53f0c35 0x3b407880c1000e 0x294c5014a8d8aee 0x2a3e0fb829b13da))) (q (q (w 0x272a378c5d90de1 0x18524e5c58f0b2a 0x225439783db0b22 0x2a4625086f7065e) (w 0x1bdc549c89507b5 0x272c30a84a10b22 0x2a5e06d80ec952b 0x11d454cc03b0645)) (q (w 0xd4254dc4070812 0xe44414a9d8756 0x239618388e49107 0xfe6243883507f1) (w 0x101a243c6330bd9 0x13ac3bf4a9f81b6 0x5ec0044aa18ef6 0x2a962c888ee9547)))) (q (q (q (w 0x2a3a553c4f70bbd 0x1640794a8f8c6e 0x121a058c0b11553 0xc0c35d44878b7a) (w 0x36c45184089557 0x289e3158a26955b 0x2552557c5190de5 0xdfc1914ab1860e)) (q (w 0x174c1e88409080e 0x2ad606880f09567 0x2ac0044ab7809e 0x13c06c80f09573) (w 0x1dd4272877c9577 0x29c65388a12957b 0x3ca464c0271191 0x3ca55fc0ed006e))) (q (q (w 0x16441fc4ac1803a 0x273c25b48ef91de 0x203e40786169587 0x93c562c7fb02a5) (w 0x2b262e7824c958f 0x1dfa4d6c9ad0fe5 0x17442f54acb89ee 0x174428385ea959b)) (q (w 0x132439484ca959f 0x1fcc414891895a3 0x2b5624d84b295a7 0x131256bc5130bd5) (w 0x184c241858f0656 0x203432986d70dba 0x1fcc36786d11012 0xcae183842d077a))))) (q (q (q (q (w 0x2b66280849b0cb1 0x7cc1234adb8a5e 0x2b761e48408848f 0x89c2ea89e513bd) (w 0x2b5e3178ad693cb 0x5fa56fc38b0b11 0x83c48a4ae1807e 0x126c56842998532)) (q (w 0x17aa571c5d10a02 0xb42572c5d10a02 0x125c5124ae78afe 0x2ba61e483e6944b) (w 0x232214cc2990ed1 0xb7c4464aeb8ff6 0x2bbe17883e695db 0x16324f0c9e1123d))) (q (q (w 0xb941ec4af1875e 0x2bd640483fa95e7 0x128a57bc0e315b9 0x124a57cc49709ae) (w 0xa043664afb875e 0xfaa140c2d705a6 0x170457ec3e7004a 0x2c0602d88d895ff)) (q (w 0x924126822b129d 0x2c16443823a9607 0xfe248bc127122d 0x31c583c46b024a) (w 0x101c2ce83ea9613 0x2c3618884c89617 0x28b2587c1430491 0x17343964a2d8bae)))) (q (q (q (w 0x9f415181008e5b 0x2c462eb840884fb 0x231a589c1cd029d 0x1940774b15842a) (w 0x21462eb8850962f 0x92258cc2ab0c3d 0xbc41f642818502 0x29965318a649637)) (q (w 0x1c8212cc2590da9 0x255c37c46d58b8e 0x255e1d184928e43 0x102258ec65b0df1) (w 0x101a58fc40706fe 0x1840744b218ba6 0xfac1b083ec9647 0x2c9e2e1824c964b))) (q (q (w 0x101a594c2b305a9 0xf24595c4030082 0xf3c1a84b2d8ba6 0x2204204840506f2) (w 0xe401f85d3068a 0x2cbe01f84089103 0x2c6a598c0530355 0x171c5104b1b8b96)) (q (w 0x171c05a895e9443 0x2cce41182ce92bf 0xd0a59ac4fd0bc9 0x17145454b378632) (w 0x2ce64ea86209517 0x8ea59dc6390921 0xbb419f4b3d843e 0xbc41f44b3f874e))))))))) (q (q (q (q (q (q (q (q (w 0xf4404e4b418176 0x2d0e06780ab0456 0x2166205885906a1 0x2d1613984f30bc9) (w 0x2d1e0d381eb05a9 0x1c2a525c53f1495 0x2cfc42c470b80ba 0x2cfe02a80d9062e)) (q (w 0x2d26078803f0351 0x12da5a5c3cd1635 0x84c16b4b4d8936 0x252e2e2894a969f) (w 0x186a5a8c0650689 0xd6c1af83e70b62 0x17419f4b538b8e 0x175c18a84d096ab))) (q (q (w 0x2d6628785ee96af 0x133a5adc3d110a1 0xc542e98a5f1102 0xdec2c248818a1a) (w 0xbc419e4b5d8b1a 0x2d7e187839d0a2a 0xcfa5b0c5630b09 0x364202805506f2)) (q (w 0x43e059810e96c7 0x21e25b2c1750351 0xbc45744b678176 0x2b5e2df8ad695d3) (w 0x12c25b4c3cf080d 0x168c2da84b71626 0x2db61d7834696d7 0x3c25a5c0ad1695)))) (q (q (q (w 0x2dc606b8b6f80aa 0x28ba5b9c63510cd 0x1ae2517c4a10842 0x171c1f34b75846a) (w 0x5cc1354b778892 0x2ec2e7824e96f3 0x7401280ee96f7 0xe401d8aac96fb)) (q (w 0xd3423d4b7f8bb6 0x2e0e2ea88d29703 0x2aba5c2c0bb1035 0x17341274b878baa) (w 0x2ac1274b89844e 0x3c25c5c5cd0286 0x72c0a74b8d80ca 0x2e260a18b88971f))) (q (q (w 0x29b225dc4bb04b5 0x175c2028407063e 0x2e460f4856494db 0x2e4e0a182290495) (w 0x6aa42ec20310b9 0x99a5cac16f040a 0x16f42f74b978bb2 0xf9417f4b998ba2)) (q (w 0x4944854b9b804a 0xcc2485c42f120a 0x6164c28307030a 0x53a51ac5d71469) (w 0x7740b44b9d804e 0x1c7a5cfc4c1098a 0x2941d94ba18936 0x10b432943b38142))))) (q (q (q (q (w 0xe6c1d383508ca7 0x139427b87e49747 0x8c00c81a4974b 0x2ba62e58ae8974f) (w 0xfb25d4c0d101d5 0x2eae2d5859d015a 0x2eb61ca81270915 0x215a5d0c5051741)) (q (w 0x6fc30b4857888e 0x203444282910472 0xb261de82c8837f 0x128a5d7c2bd0e11) (w 0x1a042c04bb18a62 0x2ece16f84a48d03 0x93a5dacb7f01e1 0x153c30e4bb78b72))) (q (q (w 0x52446f4bb9889a 0x2ef61e48b1a9777 0x21ba5dfc13b034d 0xd8c17d4bc18b86) (w 0x29d63158a749787 0x177a409c42d1025 0x2ec36c4bc589e2 0x26261e68988978f)) (q (w 0x12cc25b836311d9 0x173414b8b929793 0x2f361c083209797 0x6b25e7c71f0996) (w 0x13e42f04bd1827a 0x18a42f14bd38c4e 0x2f5e13885e497ab 0x1c125ecc5d50bdd)))) (q (q (q (w 0xde424a4bdb8cb6 0x168c2d2858097bb 0x2f8602d80f297bf 0xbea5adc0cf16b5) (w 0x113459c4be3804e 0x2e6e1b08b9a9673 0x2c8243cc5c110f1 0x173c5b34b218792)) (q (w 0x2b462e88ad096cf 0x2bba4d7c5d1135d 0xd745a94aef8b96 0x292e2e28a4a96a7) (w 0x2bda5f2c5c3140d 0x173c5114af78bb6 0x2e562858b949447 0x2e62087c2a3021d))) (q (q (w 0x17345c94b998a1a 0x7d622081f49727 0x2ab2524c5cf1491 0x1c5594aad8bb6) (w 0x1c9600187249567 0x29c2509c59d1425 0x945604a718b3a 0x2d1e1018b469583)) (q (w 0x2932502c6391409 0x13745204a4d8b92 0x2f9e31485de9483 0x133626685a909a1) (w 0x285a268c22b1715 0xf345244a1789ba 0x1c9602b87249493 0x2e2e1a1802514b9)))))) (q (q (q (q (q (w 0x2fa627384f30fb5 0x10224cbc093132d 0x26664cc85db13f6 0x108e211842b0691) (w 0x10ae24b81310949 0xf624fdc7671579 0xc43494abd96ea 0x8e40ec82790122)) (q (w 0x23f412d8191047a 0x87c34e86790cb6 0x6ec11c41d982c2 0x19e432d81d90322) (w 0x6420ddc161043e 0x13740ed81df0c96 0x20ecca1702c2 0x96c00a80310122))) (q (q (w 0x201c405823d094a 0x87c3398671110a 0x58426e8131092e 0x6ec006823c83b7) (w 0x166a0ddc21f0cb6 0x417485f70782 0xca41ab856f0a7a 0x129425189410022)) (q (w 0x64401781bb0df2 0x1a9c38381db032a 0x13141ba88a90c9a 0x76424b816109ba) (w 0x4650b8131043e 0x7662fd83c70b35 0x17e41748a0f0b35 0xd5c35d867b0d46)))) (q (q (q (w 0x19141df86a483b7 0x76c2fd81d90b36 0xd5c2b781bd0022 0x1be425284a30652) (w 0x64450b83750376 0x13742628195005e 0x1e42017c49702c2 0x6ee2d687610c46)) (q (w 0xb7c0dec98d07a9 0x17542f541d9877a 0x77e443824083b7 0x1874210828b07ae) (w 0x61425242798c36 0x1b1c44f86b1065e 0x125c1de89190d82 0xba61b18620830b))) (q (q (w 0x16b44b48aeb16f5 0xca605d85ed0b56 0xd5e40588090975 0x108a1bac36117c5) (w 0xefe48c83d90766 0xf0611e8b1d0949 0x1664309885512fd 0x12b417e43c78b26)) (q (w 0x22211cb25004e 0xc1c26044bb80a6 0x1fb22b7c4970a7b 0xb40b445fb8dea) (w 0x14c0b881a8805b 0x192e42e82d682e3 0x302326c4f30f05 0xfea003c0070006))))) (q (q (q (q (w 0x293c12d467b860e 0x197c0534693930a 0x2dc55440a78c8a 0x33c05580ec8c8b) (w 0x173c5628b7a8cbf 0x2ec5f046a38176 0x1dc423587ce8d4b 0x1f7427887ae8d4f)) (q (w 0x2cc40044707939a 0x192e114864a910f 0x6924a0c44114a1 0x32c004498d82da) (w 0xfb436c82fc941f 0x2c3c12685b9164a 0x3ca50bc0bb0b9e 0x2b1605d8aa98342))) (q (q (w 0x3ca443c6a5110d 0x1945244aeb833a 0x2bac0a181ab110e 0x66c07948878176) (w 0x221e05d8ac5110e 0x14c42e898d036d 0x221c127822b0012 0x173c50b82a1052e)) (q (w 0x22352c6a50176 0x18b43f54887957e 0x18a43f8498d8c52 0x1ce4094874a942f) (w 0x49409387368e73 0x2f7424847398e72 0x120c41a87fc8e97 0x7742bc4835885a)))) (q (q (q (w 0x201c35e41d783ae 0x2bc3968a48958b 0xdc01d8404815f 0x175c18a89949493) (w 0xac5c68782932b 0xeb41d1835095d7 0x1c8c2a5861a96eb 0x16842da83ee97bb)) (q (w 0x2fae1c5858c97c7 0x1f6a5f6c51b17b1 0x2f625f7c50f0a36 0x19bc0b44bd98a4a) (w 0x24604880310002 0x143c292897d0fc9 0x141426541698a42 0x6b2337c49b02e6))) (q (q (w 0x1e8a4bec52500ca 0x14c0784bf183b6 0x2bb624b8aec97e7 0xcb25fac5d10fcd) (w 0x272a1c6c38d0606 0x20dc24fc23f093e 0xf6c36586c10cb6 0x127e2cb849e9397)) (q (w 0x2a9a5fbc2751669 0x165c2614aa78c4e 0x2fe634e889f04b6 0x8f2174c36105d1) (w 0x6c0d34bfb8262 0x14442654bfd8356 0x13325ffc5b70b5a 0x106c0804c019246))))))) (q (q (q (q (q (q (w 0xc8c202409b8136 0x1bc043441b94da 0x12d2037c059041e 0xc7c2674c038296) (w 0x1aea602c5d702ea 0x63a603c46908ce 0xb6c473418f816e 0x302e56082fa9813)) (q (w 0xfa25bcc5d916f1 0xcfa606c2f30172 0x303e17983e90032 0x19ba608c13114e9) (w 0xec1904c138bb2 0x2c0c2dc8968982b 0x173c05d8abf049a 0x306606d826a982f))) (q (q (w 0x306e078809301e5 0xa4c21c85311521 0x30760b088fc9523 0x21b260fc5d3155d) (w 0x2b841344c218a6e 0x1c842514ae184ce 0x308e05c80f28e43 0x8e2612c3070659)) (q (w 0x87c345c1990d16 0x2e742584c278262 0xac3c14c298966 0x26ce01f89b29857) (w 0x1a8a616c0db01e1 0x10dc35d46a3844e 0x29e32480a70852 0x11242e383c915f9)))) (q (q (q (w 0x10de02083248853 0x99a617c22704cd 0xc1c4d64c318b4a 0x30ce06d8264935b) (w 0x30d62ce85ad0495 0x26b2597c043165d 0x21b24d6c809113e 0x13a40c24c378ab2)) (q (w 0x24040c48714830b 0x2be445080108e2b 0x1c6c148828d0262 0x202433d40118a62) (w 0x240609581ac9143 0xcb261cc32f0941 0x3b249ec4a1127a 0x4ac0cc4c3b816a))) (q (q (w 0x215642a8918987b 0x15dc536460f8c1e 0x13c0784a6d81aa 0x31060988238987f) (w 0x2ec624b81311761 0x2402621c023029d 0xcd619a84a5008e 0x28fa110c2210471)) (q (w 0x1292480c2df084e 0x1922099c13305ce 0x184251fc67d02be 0xb52308c5f9051a) (w 0xe2c0de4c45857e 0x311e2c784c2837b 0x1922624c0630119 0xb7c41f4c4b8192))))) (q (q (q (q (w 0x31360528648907f 0x1e8a594c6251651 0xebc19e4c4f9036 0xa8c5054c518a12) (w 0x314e3b08a0b8166 0x3156152863905ad 0x576185815d10d9 0x1d843d182270c45)) (q (w 0x316650487f098af 0x315a62dc17b099d 0x10bc2108c530b9a 0x179401582730fb2) (w 0x315e4c5826898a7 0x252a629cc530f21 0x247c0a487ed0a3e 0x31643d182a50b92))) (q (q (w 0x18b406187910fe2 0x177c4ce86250c52 0xac13987d918a6 0x34009451f8bca) (w 0x314e13a85e48027 0xc0c18386850931 0x10d421386ba8933 0x8861468220884f)) (q (w 0x1794342c02b0fb1 0x171430c84b898b3 0x10f4226835098bb 0x318613985e498bf) (w 0x1e82627cc4f0f21 0x313c3f5878f04c2 0x177c314862d1456 0x313c3f8478f813e)))) (q (q (q (w 0x1794139878e8f43 0x147e62c8c530a3e 0x1d843d189090fd9 0x111422c83508f1f) (w 0xf601e817e8fd7 0x1f625c7c01f171d 0x2cec3ec4c4f8c72 0x3196312878e98c7)) (q (w 0xb4a633c6270f1d 0x189450d8791054a 0x316423587f10bbe 0x12c228fcc530a3e) (w 0x13fc2584c538b5e 0x2f9c28f4c598936 0x147e0c185e504e6 0x315a634cbe70fe1))) (q (q (w 0x63c3fd8c6b9182 0x31b611385cd0bb2 0x15d42ae81fb0af5 0x147e28f86848abb) (w 0x1792130c64104c1 0x1734311451f8a3e 0x1a1606980ec8c47 0x177a637c2a310c1)) (q (w 0xdc41964c718c4e 0x1b244f1437186e6 0x177a1b9c641042a 0x147c3c183730bf6) (w 0x2a9c5eb8c6498e7 0x28c36c87b50bbe 0x31d628f8783013e 0x8545eb8c450f45)))))) (q (q (q (q (q (w 0x1e442ef86250bf6 0x1dc45f387d918e6 0x311628f87830fe2 0x272a639c8290cf5) (w 0x127c30284a50466 0x142c3f34233952a 0x7cc404867b0d1a 0x1e8c49a86c1018e)) (q (w 0x2184364891905aa 0x1ed4320821504c2 0xef463886d90fda 0x147c3c187f1093a) (w 0x9140f581a48c0b 0x85443082d5126a 0x2431285fb00a6 0x181405580b70bbe))) (q (q (w 0x8ca122c51f0f06 0x179416b896b0516 0xcbc398821515f6 0x225431285fb0cb6) (w 0xf5c2ef86cb0d8e 0x1f64122879118ea 0x147c1de87830fe2 0x3114235849d08ca)) (q (w 0x1942918b6c8467 0x145c2e68ac28c0b 0x147c3c1468d8286 0x1a3616c868c9397) (w 0x12d2561c0530301 0x311628b813f0a86 0x31d60a18b471269 0x163416c80470379)))) (q (q (q (w 0x4fc2a18c45035a 0x2f5c3d189090562 0x1ed463a827b0f22 0x1f6457d82d705aa) (w 0x17ec5f38517042a 0x177c31287f10fc6 0x8cc23283bd1396 0xbec02d81ac837b)) (q (w 0x272e43087ec8467 0xa942ef86250c5a 0x1e8a63bc51f0f06 0x18b43f68bd7151e) (w 0x31de63b87910bbe 0x21fc5e585ff1771 0x218410182ad10ba 0x17fe2e482a518aa))) (q (q (w 0xb5c16982b910b9 0x27b442e8a029773 0x31e65dc8a038536 0x1e445eb8c7b8f46) (w 0x31dc62787d90bfe 0x6f60de851f0f06 0x2e7a63bc4970945 0x164c11c40318062)) (q (w 0x2d362828b4c973f 0x24725cfcb9f0c25 0xc241fd491d80ca 0x14c42534c7d8192) (w 0x17340a18b4c98ff 0x21ee06b887a9903 0x320e102820d036d 0x2c0403288c501e1))))) (q (q (q (q (w 0x2a9c6324c858f6a 0x147c3c18c850bbe 0x31960de84390ec2 0x43c15188930501) (w 0x2e343da48938166 0x224c5eb8790990b 0x6f421c87610842 0x12042ef489398ca)) (q (w 0x313c2ff4481837a 0x12046314c658fb2 0x6f421088930fe2 0x2a407641bd88ca) (w 0xebc291858a8153 0x224e1178b788903 0x1fc43f682a510c1 0x177c31286290c5a))) (q (q (w 0x1e443ec851f0f06 0xf5434687e298c7 0x25dc21c8245013e 0xdcc42087610ee2) (w 0x18942fd86cf18de 0x1e0c1de85df0ffa 0x1fb2122c7f10a3e 0x986130868d954e)) (q (w 0x31c3b883730d19 0x30c64282610f46 0x11fc63287f1048a 0x1e0c0de879118c6) (w 0x18b42ef42458a3e 0x1fc454787ed04c3 0x1e8a1b9c7d917ce 0x9141b98aa797ae)))) (q (q (q (w 0x18944f78c6686e7 0x318c50187f098c7 0x1b3c3d18bb91082 0x177c3fe82710c4a) (w 0x147c3c183bd0bca 0x1c7c285868c9407 0xc1c3f38b790b6e 0x1a3628f87830602)) (q (w 0x1b3c4208c630bbd 0xef43d1868d07ee 0x280c0618c8517ae 0x147c3c181bd048a) (w 0x2ee416189ec8d1b 0x1a343f88c4f154e 0xdcc23f8a030186 0x147c3c181bd048a))) (q (q (w 0x9162ac8578837b 0x14445bc85b70e3d 0x147e049800886e7 0x6b22bcc6390bfd) (w 0x50c5e5851d10ba 0x1a360298ba88bff 0xb5c501c20b1045 0x21744f14ba985a6)) (q (w 0x2ea65d482a90536 0x14c0d24c638c72 0x319642e816d82da 0x6940d5851702ad) (w 0x30261708c0898cf 0x19ba637c05b0011 0x19be2ec8ba11356 0x242223cc47906a1)))))))) (q (q (q (q (q (q (q (w 0x19242134c858c82 0xf641ea80a1014a 0x22c64588372884f 0x1ebc3a886371629) (w 0x19b435d47b38f66 0x321e1ce8566962b 0x26fc644c203133d 0xa4c4e44c8b9772)) (q (w 0x132a4e4c9ef0872 0x7cc4d54c8d9356 0x2de45ff8265191f 0xcfa1b9c17306e6) (w 0x24d25ffc3a705de 0x6f43f74c91975e 0x24d44c587089927 0x17541138b270ff6))) (q (q (w 0x89c64847098b86 0x1fec35080088ff7 0x1754384809301ae 0x4ec1c447099926) (w 0x175438487fb18ae 0x6aa1c4c2271926 0x17545ac4709982a 0xe261c487909923)) (q (w 0x2b3264ac5250e05 0x4fc46f4acd8a1e 0x32662b084ca992f 0xcc264dc3ad06a1) (w 0x11ac3fe4c9d808e 0x31cc48c4c9f818e 0x18d45454c73877a 0x14fc28b84b29943)))) (q (q (q (w 0x237e46f81b69947 0x329628883191715 0xa745c989c311bd 0x237e0d481ad03c6) (w 0x184a5c9c0c51811 0x2cc52a485590aa 0x329e0298ab494ab 0x30d4654c52111fd)) (q (w 0x2154496828b0fda 0x32ae48c88950e62 0x32b6290863b0be5 0x32ac363858f1871) (w 0x1fb421c85311232 0x32b41de82df0ec2 0x295652a87f10f6a 0x3cc0d081bb0bdd))) (q (q (w 0x30e62e181050166 0x32b43da89710ec1 0x29540958c390fe2 0x24dc49649719926) (w 0x295625d81ac926f 0x2c007833102d2 0x19ac0db81390386 0x1294436834903aa)) (q (w 0x17e4298853b0a72 0x21544a8858f0bee 0x93c14582290456 0x170c0c183f30492) (w 0x2464363832f1926 0xf74356838d077a 0x2952005c2df085a 0x2d924a8c5211906))))) (q (q (q (q (w 0x243f280530a1e 0x8a441b849712a2 0x24b4145824b043a 0x1cc436085c310aa) (w 0x23fa10ec919112a 0xcc4183816917ea 0x14ec3358139001e 0x29dc25283490a62)) (q (w 0x8742c785f70942 0xfcc00580ab016e 0x1b1c1978c930306 0x1ab41c683bd1232) (w 0x2e16f842d07ba 0x1fb4290863d0bd5 0x2004252849717ea 0x1b1c197800b0256))) (q (q (w 0xb7c3ec842d1232 0x1ed464985c3077a 0x16c25d400b92e2 0x2e00587f0801f) (w 0x154209cc1430fc5 0x7441b185eb0c7a 0x93c25b84b30b5a 0x146c2e18b0f139e)) (q (w 0x12ca0b4c7e30286 0x16a425b821d9786 0xf4c3f1851b11fe 0x2c0b480b70b86) (w 0x2e00581391926 0x60209cc2ff068d 0x93c0f18b8b0086 0x194292897d0352)))) (q (q (q (w 0x170c43985d10b5a 0xd2c1bb813882d3 0x104078413994ba 0x297409c83dd864a) (w 0x11b409cc1690282 0x1942d485d10be6 0xf4c005852510e6 0x324c2e1838907e6)) (q (w 0x1c8c4ea861a8017 0x18cc325824a82d3 0x2e4a236c5c3054a 0x1fd433d832d08ce) (w 0xef463e83070fe6 0x19ae28789588c97 0x24641b8800d014d 0x1acc44a890d0662))) (q (q (w 0x32437786f71012 0x2bb416484a5018a 0xb7c1de8497060e 0x29e53d84a4801b) (w 0x324c005863304a5 0x2bb433587e68663 0x19ae2e187b5077a 0x1ed41de8aed17e9)) (q (w 0x4ac198809f0cd6 0x1f8c649800b08da 0x19ae0a188de8663 0xcc428d84d1001e) (w 0x4e2007c00b1926 0x14940328b990cd6 0xfcc1e9800b001e 0x24f2005cc930712)))))) (q (q (q (q (q (w 0x17ca007c3930a62 0x2d6209cc5210c5e 0x945e143318ba2 0x93c012c4b70966) (w 0x200a1c4c5a90b5a 0x2e44539834b05fe 0x21f418c84cd03d2 0x130a0f4c05702ea)) (q (w 0x3082335c55902ca 0x143c38148018a6a 0x2e00587909007 0xf5242ac1c905ad) (w 0x163c49542e585ca 0x14c41ea82e5112a 0x237e51783d490fb 0xffc495cc1b0011))) (q (q (w 0x24644148c7c927b 0xbec4754829877a 0x50c1c4891a92a3 0x1fec5dc43898a36) (w 0x1e8c3128c930baa 0x21dc5be47fb8016 0x150417684b49237 0x2c3c4e1802492b3)) (q (w 0xe262e1838892e3 0x18944bec5210be5 0x6ec21c82e49387 0x25ac2f68531092e) (w 0x6ee3f887e70fc6 0x6ea172c2df05c9 0x149428d85c3159a 0x18941de87ed0be6)))) (q (q (q (w 0x6ee0058c931386 0x1ed4006812b08d9 0x1fec2e18acd0fce 0x18940dd8c93107a) (w 0x20f41c487e30016 0x2c649862507a6 0xc4c1a8400b8f22 0xb4c2a58822801b)) (q (w 0x210455e41bb8c3a 0xef433d82c90d9e 0x1292164c49705be 0x201c35c83d9046a) (w 0xddc19242359082 0x22fa1c4c343068e 0x2c04236c0ed157e 0x152e04f80a30eb2))) (q (q (w 0x1ae664885a516f1 0x12d23fdc0410011 0x270e28e814505ea 0x12da445c88b07ed) (w 0xbd44e7c59d0b52 0x1ae43f349d5828a 0x28be35688e28d73 0x60252ac3bd15a5)) (q (w 0x6060d681a903c6 0x27c358896301d1 0xef433d89b70da2 0x1ac43254963860e) (w 0x192e36086c71012 0x2f2253dc93b1925 0x146c3794abd8936 0x2b4e16f887c8de7))))) (q (q (q (q (w 0x16fc0a28abd0301 0xe4c14387f2957b 0x302447c8426850f 0xef4234846707ea) (w 0x16c109806c87eb 0x1b643a880090e7a 0xe4c1cc80d7019a 0x20d404f80a30716)) (q (w 0x30c06986a7133a 0x22036c42d07e6 0x9a411784278aee 0x11ac3538a1b01be) (w 0x37e2ea825507e6 0x18941de82870d71 0x1b643da4269885a 0x2d4247cc09f0d73))) (q (q (w 0xc041c587b50a4a 0x202436f83f70906 0x23e41eb86c11082 0x324c31283bd04d2) (w 0x1b406f8a7b085a 0x324c312800b12c2 0x146c55e406d94f6 0xc0457a893281bf)) (q (w 0x149436c8b8b013e 0x1f8c298887d12d6 0x32c004805b01be 0xfcc1e986a701a2) (w 0x32e061842d077a 0x20d404f83930d71 0x30c21680cb133a 0x18f403687ed0197)))) (q (q (q (w 0x37e3128a7b1926 0x16c04080f90011 0x3a4591868d0ec2 0x8fa040c09f0146) (w 0x126409588370c16 0x15d429785350966 0x196c404871307f6 0xf5c36586c10d8e)) (q (w 0x2b8c24d85550102 0x1f8c3f38bef0b7e 0xef41c98ad312c6 0x20621686250016) (w 0x31407cc0c907e9 0x2e343da83930102 0x119c35387a3043e 0x20600583f308ca))) (q (q (w 0xf542ba82d915b5 0x2b8c42087130aaa 0x1f8c3f386df0dc6 0xe4c56982870906) (w 0xef40408b8d0f6a 0x29ec2168c930c4a 0x18f403687ed01be 0x1b60de88391926)) (q (w 0xb2463986090941 0x1b3c403849705be 0x1812040c3bd0cf6 0x37e1d7891d1166) (w 0x9a61eb88430905 0x16321fac3ab0929 0x16fc0ed43fb8752 0x33413541db8a36))))))) (q (q (q (q (q (q (w 0xc453b8b148933 0x17aa250c46908ce 0x15d628d85558b7e 0x31460381370c91) (w 0x20452a8a77014e 0xcbc41482df092e 0xef421689190d8e 0x4de41e87b4814f)) (q (w 0x1f9c302c8030fb1 0x27c02389428c13 0xb7c1de80ed01e2 0x182404080c3060e) (w 0x324c03681368c13 0x1826649800b0c12 0x1a36216862b15a5 0x1ae6290850f0fc9))) (q (q (w 0x2faa414c99f05ad 0x127c54a83350a5e 0x20a43b080a30526 0x16843f38ad10ac2) (w 0xb7c10a8bf50bd6 0xcbc35886cb0cb6 0x246444a87310d8e 0xef434686b9085a)) (q (w 0x324c036800b0fda 0xcd61de86090d1a 0x295224fc66d180d 0x29c18380810942) (w 0x227c0058183092e 0x2464363832f0d82 0x182419a842d077a 0x206649806d026e)))) (q (q (q (w 0x324a053c7030fb1 0x17ca19ac06d12fa 0x146c3f144a18a36 0x18260408c93014e) (w 0x258a040c0810fc5 0x192c1eb80a101f2 0x18ac1c980cb050e 0x17ac5f88bf50fda)) (q (w 0x20428d85bf03b6 0x324c036800b077a 0x4dc304842d066a 0x1b63f88c9300da) (w 0x20e2040c9451421 0x6f403680cb8c06 0x3e612c87fc80db 0x59e0b3830d121d))) (q (q (w 0x231c155820310fd 0xabc6418b6084b3 0x320c5ae429f853e 0x145c29f829f1496) (w 0xabe28e89d4853f 0x15241768c530c35 0xc24196430d8b8a 0x1e64656879e866b)) (q (w 0x19b62de88708c13 0x2b343ce8a890fa5 0xcd41df468d8b7a 0x1b3c36888410d62) (w 0x1e4a19ac2df077a 0x1ae643883bf907a 0x237a304c66d0c11 0x1b3c2fa8841100e))))) (q (q (q (q (w 0xb7c1de867b0592 0x17d446f42c9892e 0x8d64208807046a 0x261441285590121) (w 0x125c16482350dfa 0x29418383bd05be 0x1e8c0ed854a8123 0x1a342de81830122)) (q (w 0x15b441240918c12 0x8d435686fd11c6 0x152e16f849715e6 0x152c3d181db0fc5) (w 0x1a3418386090122 0x1f62048c5bd077a 0x28c3b041db90a6 0x5a42a584510adb))) (q (q (w 0x1ed428d83070fc6 0x20f43f685a70be6 0xef43ec81db195a 0x327407441db8b7a) (w 0xb2411a80c30d5a 0xc1c1de849705be 0x2a2c14f87ea8a97 0x16f404886b8853f)) (q (w 0x125c16f82348123 0xc41c8849e846b 0x1b3c37e832d0fe6 0xb2416f82350d5a) (w 0x2c0c183bd092e 0x1f9c3f1830700da 0x16f45668bf10a36 0xc6005806d0122)))) (q (q (q (w 0x1b40188c79077d 0x24609384848063 0x84c21083930e92 0xa7c46382590fda) (w 0x210436e89050ec2 0x1a9c40c86cf1012 0x15d42d38ba90ee2 0x8d62de83bd07e6)) (q (w 0xb240638ba90ee1 0xc1c11a87e30b7a 0x1f9c018800b00da 0x4dc2de806d159a) (w 0x76c3f3403180da 0x2c2de8acd0062 0x280c169403180da 0x227c0174137922a))) (q (q (w 0x59e064816683b7 0x222211ac1e510fd 0xfda14fc13105be 0xc2448742c991ba) (w 0x4c4576415f82be 0xe461ca89d88613 0x1be4377867903b5 0x87c24b81310946)) (q (w 0x146422c854e83b7 0x17cc30f857f038e 0x1d8415588c71056 0x180c24385a70f6a) (w 0x301c3fe43bf8b7a 0x3a432485330186 0xcbc0238049094e 0xe4c36381d9066a)))))) (q (q (q (q (q (w 0x25ac3f689190262 0xef428085070fc6 0x301c16440e9864e 0xf54324869b05b6) (w 0x9bc325816711fa 0xc1c1de821f02c2 0x134358892682cf 0x1dbc1fb87490da2)) (q (w 0x59c50d87a308d6 0x1f8c56b87ed0726 0x3a43f383070a96 0x111422c835106de) (w 0xacc0f2887f0842 0x1f6415588c705a6 0x27c1de87830ec2 0x28c1df80a1014a))) (q (q (w 0x3a642985bd0bd6 0x3a20b3c04d124d 0x31c3b840e98062 0x71c169890f1046) (w 0x231c10f81610c3a 0x1e8c20883070556 0x17545fa87830ec2 0x28c1df80e90b4e)) (q (w 0x8c401885bd077a 0xb9c29781da81d3 0x125c098888d04f2 0x10442f985190fc6) (w 0x2fd43c187b50f46 0xef424385a70baa 0x1dba0ecc2310b7a 0xa7c11f84110516)))) (q (q (q (w 0x1342cb865b0e92 0xf64040888d0d96 0x1f8c4b587ed0262 0xc9c11885010a0e) (w 0x286c23587f28103 0xf5c360864b1012 0xb4c0f2887f0842 0x1d2213cc3bd118e)) (q (w 0x1fcc0b386a70ed2 0x1b0436388090d62 0xfcc13c8761120a 0x9e61c98307077a) (w 0x26dc3d180c30585 0x1d84482842f0c96 0xe4c13c82ab13da 0xc243f18ad70fda))) (q (q (w 0x1e0c3ec80810fce 0x16f42f581d9077a 0x20601880e910a6 0xb5440481e71115) (w 0x27b411d88230d12 0x1dc40dd828b0552 0x1f8c48780c3018e 0xc1c184821f02c2)) (q (w 0x2fd43c187a30822 0x76404085a70baa 0xc42de83bd01d2 0xa943c840818462) (w 0x76628c85f281d3 0x121c3c8897914e1 0xc6040803101d2 0xc2040cbcd14bd))))) (q (q (q (q (w 0xcbc35e40318c66 0x79e36586c70cb6 0x9e6133865d15c1 0x208a14fc55f0999) (w 0xb2630e82d10a8a 0x18cc01884d50be5 0xc262af858a8063 0x2219ac0311925)) (q (w 0xc43f743bf8632 0xbec15482e88063 0x12c42598027173a 0x126c2e2853f09fe) (w 0x9662288258888b 0x2222cc03f099d 0xbea0f4c0ab03d2 0x129e0a6849f85d2))) (q (q (w 0xbb41a8839d0b19 0x14ce25885fd14a6 0x15163ba84450dd5 0x2a822a5c2750f05) (w 0x1b0c3ba457592ce 0x17d642e81aa8bd7 0x252c52585af0a65 0x1f8a299c53f0b8a)) (q (w 0x192629986098c9a 0x1fb22a2c4d50a8a 0x1514325c78309f2 0x161429f87e28a8b) (w 0x27b43c1856109e6 0x193614d84d514a6 0x1f422a2c5450c96 0x3e2336c7d509d6)))) (q (q (q (w 0xacc138821f018e 0x1d8464582d30f46 0xfcc3b886a71216 0x2ea43f6862d077a) (w 0x306c5dc8a8081f3 0x1f6436c8b8d04b2 0x3e43da80651752 0xfcc1e989a10b8a)) (q (w 0x6aa07cc8610462 0x217412cc92312b6 0x151407c82a90536 0x1f9c11884d507a6) (w 0x69a07cc031066a 0x50c64b885d1246 0x1ed2346c49b1796 0x192c324c4d50c92))) (q (q (w 0x15163f38545054a 0x21843c8868d1341 0x1940d5469b89aa 0xa9442e89230f0a) (w 0x1f9c34d82a90536 0x13541e980f90a8a 0x129a07cc031066a 0x111425984b1054a)) (q (w 0x1dec2e2849b0a7e 0x129e26a89fb0efe 0x14fc0a2849f0961 0x26c42e2849b1946) (w 0x127e1e987ed09aa 0x129c24f88611749 0xc9c27e84f709e2 0xddc384449f87a6)))))))))) (q (q (q (w 0x27b42b0858b1802 0xa6c1548923042a 0x262c06686a88a8b 0xfcc2a287ec8d37) (w 0x13c4253849f0fce 0x3e419384fd09ee 0xc419a84d507a6 0x127e31b864a81f3)) (q (w 0x129e3be84f90fc9 0x3e4018849f0669 0xbd40a28b4c893f 0x1af613885e28d73) (w 0x9c43d188c506e5 0x26842e286b90bc6 0x18dc31287b50f22 0x281c0f4824c86e7))) (q (w 0x17d20f4c70709aa 0x22d40f482291246 0x1724346870700ca 0x18dc01883d306e6) (w 0xcd426a849f01f2 0x3d3 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222652312633348),(3,954862087519248519),(5,761165517469425716),(6,981896882443313287),(7,2535581006341135292624876180389956),(8,2596457948433190047620783680167977),(9,89464347826474012186419205),(11,62871669684270893469147278),(18,604184865318429938479321612437),(21,15099961385),(22,10846928735012546469897),(23,487333532955966191557898434356806246760452),(24,139096274690133),(25,13134568226422474448964),(30,1035923583082487951),(54,1157518019946799189),(55,837764648178663557),(61,140749636362385),(64,40878608940755437874414784485063458950),(69,1153045214564835529),(72,106389051217826614903824401),(77,116010960257179),(83,16712007776),(84,10537320595),(87,959376683940782227),(88,10537279621),(94,1153045214095081631),(101,17249050744),(111,1153054010859135145),(116,16980090932),(122,47189460025189667374672626098035130385),(123,2474681780119004701627357191184404),(124,1153060599673577557),(131,1013430327111630998),(133,139101040255119),(135,120958427046042),(138,16712114228),(139,140754200477748),(142,1873545279245434902),(151,100059383767081),(153,107598235323386772274356229),(155,1153024870042558621),(156,139104932995241),(174,2089311044680134223620899460161575),(175,1764772679749100620277202274140167),(179,99136086609449551411879953),(180,633901773896676373164203974876),(182,792729753027379335),(184,1044935730206638215),(187,633901773896676369315980345541),(192,70126183859670450447646854),(194,255046176864326375480163336233),(195,114852675792889670577651741),(196,2941225),(199,125906229543045),(201,38689795678257688443428881),(215,283760314716356638),(221,77380587633871626844995743),(222,66527433515093),(223,1032480683002335197782448947245),(235,111225898279992691584786471),(236,140754200338633),(237,2190757759856118114494891994456068),(239,12580949705037439074324),(240,126941269622481847775969294),(243,844307751627136604152753627156),(244,76473081333120159990849608),(246,999899734335545494),(250,9445872508950864896200),(251,140753663131831),(256,4132331908230449299472),(263,12483698833),(270,4949482416688578056022604863799428),(272,11363757331797856657444),(273,114852675792889672457035836),(274,9445872513900344090685),(281,574468258824028433212132106404),(282,77380587606836832391102641),(290,911162558709700142109169156143),(291,1108016912255041711),(292,103366241058964),(297,140754468380820),(299,93693817303195487094300710),(300,70126220771176845204070472),(303,1153054010859249871),(304,66528037634145),(305,131951059410985),(306,104465886920854),(308,316941969976585268889523978260),(310,1107989974220185750),(316,633899657538379061644565561512),(318,981888634763567250),(320,1153024870847832212),(322,9076897086833086128283),(323,2596428234849711257023324615229513),(327,14020102025497213886493),(332,140748159950993),(334,139100905971886),(335,8892375605649039999142),(339,77379554269379043970416786),(342,1153060604975915181),(343,1112515015532159109),(347,959382182841196677),(353,140749770711190),(356,633901773896676373711275032735),(370,267426484283635825972804730953),(372,1153060606586691772),(380,1031445275242299525),(388,77380144830941916288377008),(390,77380587552798586611278025),(404,77380440032891391016607912),(405,21270183488804078437557643516723036198),(407,3481957),(408,136905574113449),(410,139095200948309),(420,224306412503116),(427,124825059254940277282226198),(437,1107986125795221654),(440,12101532538946816909380),(442,995412079304810661),(452,70126184003803232857030790),(454,99135754568063921825587268),(456,99135754568056224505733137),(473,1842018980395655174),(479,1040442028197036164),(480,2109620692288900960889202582781972),(483,316950432383504056055540981780),(494,1035945575865442440),(500,120960574849172),(504,93694961032856553415680031),(506,1153054010859290829),(508,316941969976585269989035212822),(509,77380144848956864352297136),(511,13490167941),(514,122060220711062),(517,1013428127551529110),(520,100067638190121),(525,67103316016415098771914884),(529,604185166959516967586600624276),(531,10067525766),(532,1139534415213011077),(533,107598235332395619655786537),(539,1035945575865442455),(543,1153045214564933789),(546,5192923329041010089933933198606504),(556,74357498236005667501695111),(558,1135030266232471708),(561,1139534415615606988),(566,12282134660),(567,3505286745255513260062),(572,1013432526336262303),(576,77380144857960215047700649),(579,16980582646),(588,1107986125593821331),(591,1139503071547285589),(592,140754200338601),(595,8855473075661977755750),(602,1062977070777794724),(605,92918531563652),(614,1071984270166769830),(616,125906229469331),(655,83023128215684),(665,77380587593332633129001148),(670,108202919607636519910301769),(674,5192923329041046992430379384152233),(677,92367097372725),(682,1153058410315186405),(685,1765472634030112814),(686,61151911484967872861376903478199828521),(694,85767611654165),(695,108202919607636520111628361),(697,1085494518890438791),(698,1080989266169765993),(699,1228933),(700,139103321890985),(704,8486470663287281696936),(717,1945622115810689074),(757,8855337967673156640840),(760,75264709141079201391853767),(761,17181909224),(762,1044937379474096264),(765,138554572284025),(767,1031434827734524040),(770,136904701190240),(772,125355600846953),(775,2596457951153457609214229641576521),(776,14020102025498287628341),(784,1153060608667254972),(785,125906229543069),(802,12147892357),(803,3481897),(804,633901773564382738668699066440),(805,131952670613609),(806,633901773564576405000702337129),(807,1153054011597389999),(808,1032479775865302696979031826500),(809,126035239624311246548402236),(810,93394242494713510052200468),(811,255044061059611542803102113814),(812,9187541525778134745284),(813,3547445),(814,140750106255527),(815,14429888659),(816,128150748948012475185659933),(817,3416349),(818,1153054010859167901),(820,3547421),(821,108203030288100962167349295),(822,8855464099249048592480),(823,8855477612800871088297),(826,1153045214363574429),(828,3547433),(829,12618036865013211799574),(830,217707194990636),(831,216060075294796),(832,8597151127729539006632),(833,224854020571180),(834,12282224788),(835,1040453574143418569),(837,2109519168511405024406496086360072),(841,2089338279360887753966861708214294),(842,114852675792889671047553093),(845,127005875339411),(846,3547447),(847,1098981675453816980),(848,1121499673590669445),(849,8412674664949647474820),(850,14295670953),(851,117658348167263),(852,1040435979809554582),(855,140750240473255),(856,3481929),(857,3514697),(859,224307217989731),(861,217709342736460),(862,70376864800821),(863,107598382910851808959569961),(865,1080973869852729385),(866,140753663131807),(868,140753663074477),(870,105015844151461),(873,2109625640725028683870277619466262),(874,1139534415078768788),(875,3481959),(876,13490266260),(877,959377234770149510),(882,3514721),(883,77380587570812985120686244),(885,1026930674324283433),(886,73752887527039391577047177),(888,1040432131183132807),(889,136905708314793),(890,138547123134577),(893,16711999717),(895,3449191),(896,140754200436967),(897,16712007905),(899,1080989268317249641),(901,1085493419378811013),(904,1040435979809603759),(905,3481969),(906,2231322579063421455341686649856038),(908,1040435979809628310),(909,316950433158339364745715818537),(910,8560329705973257527462),(911,8560329705973257527465),(912,2190757759251544524219286053765156),(913,633901773896676373164203933900),(914,8523422693281852891271),(916,1121523314164293729),(917,576527279736676405),(918,1031423831812767891),(922,136905372786913),(924,711654512695975969),(933,140752589652175),(947,1035937873579024425),(951,140750106321041),(964,8412616116501197168692),(967,140745004990492),(976,81372182396980),(985,7379458805998083964956),(1008,7896021713497137275014),(1017,12618036868861838114889),(1018,12618036870511105556559),(1019,8855473083358559150134),(1020,80274080735366),(1021,109411541598340),(1023,940937193274485744606053572676),(1024,37783101318059662709833774),(1025,136904701649065),(1026,13490077833),(1027,3416421),(1028,3383639),(1029,3383607),(1030,3416445),(1031,316950432973853927203907534880),(1032,316950433490412303613394911312),(1033,12544348973408069525524),(1034,12147925126),(1035,10671546500),(1036,12617964806318856790047),(1037,139100503318676),(1038,2596457951153642108186761668198448),(1039,8744567407048492089396),(1040,9445872512251077689564),(1041,12819202207),(1042,13208364209916567396422),(1043,990909028157669508),(1044,140749300940957),(1046,125355601207437),(1047,9076694401208206639236),(1048,17249017980),(1049,103366240837765),(1051,1860053722890649650),(1052,17247993976),(1053,36572293687334791633207316),(1054,140754200109225),(1055,107598235323379625314820132),(1056,3416405),(1058,15200554017583746646048),(1059,8560320691627378655368),(1060,73753182891143743537709225),(1061,12654903335411828523040),(1062,11363739315200122454036),(1063,74357498236005668642955430),(1064,1040449725517078678),(1065,139104933036257),(1066,140749300932773),(1067,9003024534998502449353),(1068,8302003219252859027591),(1069,140754200436937),(1070,12483698857),(1071,990909029768831124),(1072,140753663131817),(1073,1153054010859290825),(1074,16712130646),(1075,9445872508951536042172),(1076,139104663568468),(1077,9999908916),(1078,3320765255823988736044),(1079,140754200461527),(1080,140754200461495),(1081,1121531563521679529),(1082,1153054008510218409),(1083,963870386419851397),(1084,1121517267924459668),(1085,104465886945415),(1088,75264155684704446714396840),(1089,9076843046387410083975),(1090,3416373),(1091,9933308036),(1092,210474592166826171374978236436),(1094,257522057164249056065618214932),(1095,100617327526020),(1096,855784546259771542),(1097,1040432130579153043),(1098,3514709),(1099,1085495064887853192),(1100,1013431426489106636),(1101,123709890928846),(1102,1013428126947205270),(1103,3383655),(1104,15237474523479968129046),(1105,116010759012502),(1106,13171443699621292458022),(1107,1107986124788383795),(1108,222105241501740),(1109,860291444891771038),(1110,8560320698775009566884),(1111,131407076188334),(1112,8523301086195570884740),(1113,1153045213625245893),(1114,1044934630963486856),(1115,140753663148201),(1116,14429642884),(1117,12147990664),(1118,968374537145335958),(1119,100615448477828),(1120,12282159236),(1121,1085478022457639048),(1122,10134519862),(1123,140754468339869),(1124,1049447026616762533),(1125,117107988676740),(1126,14295408774),(1127,1212425),(1128,13490110609),(1129,136905708339413),(1130,819750800968704151),(1131,10537312390),(1132,10537205893),(1133,13490380957),(1136,3449161),(1138,21269757558202401752478737875666731016),(1139,3320765255821304053764),(1140,9003042535651304448173),(1141,623995533130310267332200071364),(1142,76171182140357687318487176),(1143,2596457943597154687253586328682518),(1144,316950433490362761267774980128),(1145,11363464596172743024676),(1146,1121496924677243028),(1147,2793801),(1149,76473561146694288360972484),(1151,136905708339381),(1152,12544348975607361216585),(1153,100617327853740),(1154,12544222866021097578525),(1155,107598124629397786098835497),(1156,140753663090845),(1158,1540282755446382662),(1159,215426352397754669868924583958),(1160,2695465),(1161,2109568691251538389299769932824584),(1162,140749300818077),(1163,106390195001530327534657553),(1164,12544240884268099321929),(1165,963878634367729797),(1167,1098981675453816996),(1168,130870057148278909912268808),(1169,1040433780048076967),(1170,10067542025),(1171,99136086609449551411879944),(1172,38690238296523319187750941),(1173,9127903364),(1174,114852675792889672457035868),(1175,316950433490340239421481648148),(1176,316950433490412300864011780116),(1178,12685058222),(1179,63145550654552837115972674720157630532),(1180,1080989261941514281),(1181,17249017952),(1182,110511455797382),(1183,2924841),(1184,139103053717710),(1187,1121500773102272671),(1188,12544222866021097775172),(1189,9445872513900143747260),(1190,8560320698775009263749),(1191,108312969494662),(1192,41875631369449486008200261808541991044),(1193,732891031327367257607480066056),(1194,316941969976562748141802356758),(1195,1153045214564835473),(1196,8892375604549394178212),(1198,103365905162344),(1199,139102516822173),(1200,17249017968),(1202,1098996520874180756),(1204,117112082825397),(1205,125357748035653),(1206,9002835366219214913669),(1207,1026918033095172228),(1208,4949482416688061493138747324440740),(1209,13208364209916567248966),(1210,140750240522385),(1211,12544348967910376710164),(1212,9445872513349582291125),(1213,8855464075059792781364),(1215,12544348966810663755796),(1216,140754200477909),(1217,136905708282069),(1218,13208332683068834390054),(1219,1121523316177813670),(1220,959377233696587923),(1221,12819292332),(1222,1135039056150732897),(1223,136905574064343),(1224,136904298913973),(1225,9076811512392852299974),(1226,1040455223679312073),(1227,1108003719121903763),(1228,7932991765037983121540),(1229,117112149426308),(1230,3468402264857574031380),(1231,12685000861),(1232,131956697145449),(1233,9003038032051945513128),(1234,8855464076159304409142),(1235,1107994922022486151),(1236,6936813541312853033118),(1237,131957435981998),(1238,124825428261900238379884582),(1239,136905574113481),(1240,125357748330601),(1241,1368199),(1242,9076834012796655304854),(1243,31133234447846165530722324),(1244,134152566751365),(1245,7895855044022208176169),(1246,136904298651829),(1247,140749770719389),(1248,45640750134110435691536404),(1249,1062975419631083653),(1250,1153045214430601417),(1251,1153060607928934601),(1252,37783433354946641343717405),(1253,140750106206320),(1254,1026930674324349033),(1255,1112516666678870180),(1256,118211795779765),(1257,8855391997672062066729),(1259,8892371100950437871782),(1261,17180385341),(1262,132503836205233),(1263,1121500773102297238),(1264,9002871398865464369329),(1265,140749300924575),(1266,1121500773102297223),(1267,136904768676053),(1268,136905372737737),(1269,91819019935876),(1270,16980091054),(1271,12544348966810663952413),(1272,1135011022027219100),(1273,9002970490149545255045),(1274,16577634437),(1275,8412616117600708796470),(1276,1080990362527146085),(1277,1035937876733272169),(1278,42540427933790804778730348264128422098),(1279,15680218908594258329636),(1280,860283745827127432),(1282,139103321907345),(1283,1098981675319574661),(1284,1153060608130064552),(1285,1026941673467609245),(1286,1032480683002407281767987511332),(1287,87421308944516),(1288,99136086640987943144554504),(1289,77380587620358628872519861),(1290,140754200223957),(1291,138547123134561),(1292,1117018059497611305),(1293,12818235422),(1294,887303695062114436),(1295,7674777890300112208007),(1296,1139527817807634633),(1297,990909030104211589),(1298,107599010140684363347304516),(1299,1032479775865302696979031826468),(1300,139100503318692),(1301,17247993968),(1302,8781695141208057897161),(1303,125732454658992389506015302),(1304,99135754568059523376398344),(1305,76473450488747290592059524),(1306,1040449725718405270),(1307,968378385771700374),(1308,11879186448),(1309,1153024870982221983),(1310,968389382095954055),(1311,143617668984422448746939432964),(1312,255046175978743031858834210824),(1313,8560329699926614810760),(1314,132505782591689),(1315,73752887671172173986431108),(1316,122060220211335),(1317,9445872508951535780027),(1318,77380587633869974691815598),(1319,2941239),(1320,1139532216391082190),(1321,16174760113),(1322,31133566520768538924982345),(1323,981902929958609095),(1324,8560226111637156855941),(1325,14020102025498287898715),(1326,70126110207819738898301060),(1327,609136625549358428175966994566),(1328,594281344819589377503037358216),(1329,1044949476249747589),(1330,70126110207823587592184006),(1331,316941969976585268889523585044),(1332,7674750867053080666247),(1333,999917328266616967),(1334,127008492937375),(1335,604181540181999570305777287332),(1337,131957436063918),(1338,37783101282034714451451940),(1339,107599010100150317097787465),(1340,1067478469435760772),(1342,1035950524204638342),(1343,1121513419298078868),(1345,110510717608068),(1346,13490364549),(1347,139103321890964),(1348,139104932864183),(1349,9445872513900143747292),(1350,64080447947945132453707920),(1351,16980517047),(1352,20771479603946580317128939724305834004),(1353,15827720793143261036564),(1355,14429905044),(1356,1035941177416278153),(1357,609136020865038158979241525385),(1358,1085491219885859022),(1359,1108007568553951415),(1361,1040432130444902532),(1362,316950432568012046783616614432),(1363,100063679152181),(1364,128104447385748),(1365,14610226678178284904519),(1366,118210789040294),(1367,136905708314825),(1368,2596403474235426107999645212082198),(1369,9187514494832574906515),(1370,10671423623),(1371,10671497351),(1372,99515802632324),(1373,14429593735),(1375,1212551),(1376,1613957),(1377,8486322024707429556361),(1378,8458527408431780868292013197697044),(1379,73752887527039391577047172),(1380,959370086871089300),(1381,8855193826645483528232),(1382,1153058410180960425),(1383,1153058410181042407),(1386,9003074085041173471396),(1388,1121526065091354820),(1390,1108003720128938134),(1391,9445818464107209556049),(1392,74357424264358147099312296),(1394,1153058410180960485),(1395,9445818463557252530364),(1396,1031445275377049801),(1397,123708548235321),(1399,1031445275242807497),(1400,77380144848956865694474416),(1403,968391031162069127),(1404,13134590746619634556964),(1405,1153054010859307209),(1406,1098999269653364869),(1407,1121517267790217349),(1408,11342684293),(1409,9002898420463094104198),(1410,12580949705037439189012),(1411,316941969902775772943858507798),(1412,316941969902775772945469136925),(1413,67103500524395383366008980),(1414,74357719601440902302261449),(1415,1031427680908943508),(1416,1040449725517054102),(1417,1067452079008948356),(1418,162184005533772),(1419,110512261218452),(1420,9445872513900345000093),(1421,1031441426750709908),(1422,2924853),(1423,1108003719927685270),(1424,1121518367436087446),(1426,1098995421161300116),(1427,1121499673456427156),(1428,11812216895),(1429,1108007568553951367),(1430,1121518367436087431),(1431,1108003719927357575),(1432,1044931881915957383),(1433,103365905580191),(1434,66525352886313),(1435,8560329692229227577479),(1436,1153060607928934588),(1437,139103322226908),(1438,11363464596172743024660),(1439,1031448024156020871),(1440,1031445275242733749),(1441,118209647952019),(1442,66527231926313),(1443,1153049059701104804),(1444,1044928033289470087),(1445,125908377215123),(1447,140750106206353),(1448,1044949476249747625),(1449,1153060607123661005),(1450,936859236700815493),(1451,8781695141207319584934),(1453,127008023060627),(1455,8892362086054467592393),(1457,7933032307332180639879),(1459,120960709206197),(1460,1108007568822427798),(1461,70126147096801536703266948),(1462,8892375602350102446216),(1463,13490110599),(1464,13490380935),(1465,9335137994716412084412),(1466,123709689569425),(1467,1139534415078768836),(1469,117110136520868),(1471,118209782030471),(1472,1008928925903593630),(1473,136904768659639),(1474,139102516601013),(1475,136904567234743),(1476,1031424932129874068),(1477,70126110207819738898407560),(1478,13490266262),(1479,98967322140813),(1480,131957436039345),(1482,1085494515534733448),(1483,1040435979809603750),(1484,139104932913353),(1485,125359158239381),(1487,7708078259142072883400009153159204),(1488,1040457421293019305),(1489,123709689569481),(1490,1080990362527146057),(1491,792726454291046533),(1492,140754468282527),(1493,135803981824147),(1494,106390194929471082820001809),(1495,1107986125593895081),(1496,881451091072486304541118472233),(1497,107598235323386772274618404),(1498,118209782136967),(1499,1098994319703179412),(1501,9335097462319832539309),(1502,1031442526463664276),(1503,8560104498502420471974),(1504,140754200223925),(1506,70376865177673),(1507,117111478722729),(1509,125906632220841),(1511,40878466961410820634091620507504132230),(1512,8560081978854747472005),(1513,563016481458552873),(1514,68727597703224),(1515,66527433252917),(1516,1121530461124223145),(1517,2941237),(1518,633901773896676373163666931885),(1519,1103508366972870824),(1520,11342610565),(1521,1022438075987951764),(1522,1121499673456427141),(1523,68727597760609),(1524,1035953266741813289),(1526,1121530463003271337),(1529,11342626951),(1530,16712130662),(1531,66525352861737),(1532,8783305930102920443747412010647574),(1533,93091014604860055328464916),(1534,1044931881915957381),(1535,8301958181607116439685),(1536,71939646596761015184359593),(1537,8707908163811694452869),(1538,8560329705974398263431),(1539,1783478785128718412),(1541,116561924391109),(1542,120960574890117),(1543,8117526773515532419205),(1544,309519165702428380786294431785),(1545,1071983720276615337),(1546,963883583378350217),(1547,14295728309),(1548,1108003718115508390),(1549,1204360),(1550,93695551328666912121331753),(1551,136904567349449),(1553,14295302277),(1554,99135754595085519656919108),(1555,2109620680803662948188856632287240),(1556,604186074354943536044875022504),(1557,15100870713),(1558,14429905032),(1559,1107989974220185766),(1560,1108020211259728038),(1561,118210252169382),(1562,135802303979684),(1563,279808000370424894123485380652),(1565,14295474326),(1566,89466598545432033873960968),(1567,10067517575),(1568,93091014622876103306788905),(1569,810742502202318997),(1570,1085493417432424617),(1571,13208422760010325221414),(1572,936859235224002702),(1573,14647106637931078631428),(1574,14647097629632178044934),(1575,17249050720),(1576,8892371098750475092164),(1578,139103321890992),(1579,1107986125593870486),(1580,9003096605238333579460),(1581,74357498236005667501957255),(1582,76473007717346079250292900),(1583,139103322218702),(1584,66527433252905),(1585,139103321792671),(1586,837765749301084295),(1587,596741507091464576815783280772),(1588,138546586124385),(1589,1107986125593870468),(1590,1040457420286369940),(1591,92918531563654),(1592,68727597834344),(1594,9445777926759606821033),(1595,13134568226422474448932),(1596,140754468397225),(1597,140754468282422),(1599,107599010140684363212816420),(1600,1040457421158785193),(1602,132506252140701),(1603,8892407130296810021038),(1604,103915728478365),(1605,140749770662045),(1606,609139043437913678974176051366),(1607,131957435982015),(1608,1121530463137489065),(1609,136346421878869),(1610,136904298799273),(1612,74357830281905344559308966),(1613,1013429776953229457),(1615,12618009843415648755743),(1616,9335178533710396661980),(1618,571997214743888524563037880455),(1619,11342700679),(1620,1121531563320189097),(1622,136905372737705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa4166829b04b1 0x135424f87e703d2 0x120a0f4c0f9066a 0x13dc51542598dbe) (w 0xcd401880f903d2 0x4cc01740f98c06 0x1a6440386470dae 0x87c09884970d2e)) (q (w 0x1dfc299877a8267 0x6f426a89cb0eea 0x139c26f84d91456 0x3e43018031037a) (w 0xcd606982c283d3 0xdce2fa81ef0b09 0x217403289ed0a7e 0x1d343ad87b30eb2))) (q (q (w 0x127e155829b0c06 0x12042c2853f0fa1 0x1a3603285f503de 0x1614426853f0f35) (w 0x6b40f7816b0256 0x1ac07a46b98bea 0x1cf43b2806b8212 0x1ae403080650e72)) (q (w 0x196c33488090fea 0x10bc48286cb0d82 0x6f426c84d5077a 0x1ed207ac1d50146) (w 0x1e0c5d480f50d1a 0x136427384d514a6 0xa2c4f687ed037a 0x6f426f82ab0536)))) (q (q (q (w 0x139c26a81e9093e 0xc40de84d909be 0x21741b940f581f2 0x1e3440f806513da) (w 0x180c07a87850ee6 0x13540f482a50536 0x6f426c84df09ce 0x137c51580f90062)) (q (w 0x3e43018031037a 0xc427281bc81eb 0x133a018c0f901ea 0x145429940f5991a) (w 0x7a63f187b501f3 0xdce3ee84df0fb5 0x127e2c2856113d9 0x25c2299ca4b14a5))) (q (q (w 0xc4414f468d8286 0x1ae617688fa853f 0x3292184c39d0611 0x157c1a8405780ae) (w 0x1cf62af8b0c8e13 0x30723b4c1e30b09 0x137463b47b38266 0x1da60f787688fbb)) (q (w 0x252c61481c90965 0x14fc2e285a70b52 0x2b523f5c5130c5e 0x231405447fd89fe) (w 0x1e8c1ff8b710012 0x20ae06980f0903f 0x2afc41aca0f01d9 0x3c2426c3ff1087))))) (q (q (q (q (w 0xd7c391487d9182 0x72425c487f8c36 0x23764888a109117 0x8e246fc557186d) (w 0x1240cb412d825a 0x326064815e8093 0x214a0afc0211439 0x89c0c748e38ba6)) (q (w 0x23e628a8958831f 0x2b9214fc509053d 0x137421548fb8b7e 0x1cf6284873c8857) (w 0xca247ec2c713c1 0x135c5d843298b82 0xf1e21c83c69217 0x29b2008c26f0021))) (q (q (w 0x9bc099491188ee 0x1a362e6868c8267 0x1c5248ec0a31521 0x13740ed471589ba) (w 0xbe098802e83b7 0x153a0ddc5c50375 0xbf430f81d110b6 0xd8c2f984a915fe)) (q (w 0x112430d85ab07ce 0x18c42de89810b4e 0x15be26d856e8953 0x612318c26f1839) (w 0x1374099418585be 0xbe137802e8267 0xf62499c4eb18e1 0x12c47343d985be)))) (q (q (q (w 0x13ec27487e491cf 0x1ed428c87e29287 0x17f421e8168928b 0x227c323802e82d3) (w 0x256602a8344805f 0xba42c185610539 0x12c40a682fb0756 0x172427f849b0ffa)) (q (w 0x131214ec53f0c6a 0x78c0be42e9949e 0x78e284829f0612 0xa7e0798b9b067d) (w 0x3ca0ccc8dd0331 0x13a436943098dda 0x15b43c844b182c2 0x237637587748da7))) (q (q (w 0x2fa43bd84d90ef9 0x137c273877e92b7 0x2374278877a92c7 0x139c3f3477b8dd6) (w 0x2b2c2f548dd8f06 0x13643f345eb8d86 0x13643d649678fc6 0x13943ed44d989e2)) (q (w 0x300226cc4d90f56 0x6d42b08b95182a 0xdce4fc837292e3 0x1d6e3ac84eb0eb5) (w 0x1eb2337c1f30cdd 0x2b124bec7af09be 0x17f439149cb910a 0x275601183e88e47)))))) (q (q (q (q (q (w 0x12e24ecc179036d 0x27862e3854905ee 0x8d6169823505ad 0x69c5fe81cd02ad) (w 0x280e0f281b693f3 0x2f3a508c3a7068d 0x2b3250ec1730bb2 0x5144a64a4f8c66)) (q (w 0x19bc609494d8936 0x29b61ad82fc8cdf 0xd42538c50d11a5 0x13bc3d54a7b85ee) (w 0x224a3d5c9390f5e 0x1dc0434893819a 0x24e631c823480ef 0x12543a581f51539))) (q (q (w 0x18d4540c44910c6 0x1aa64c586a89523 0x121a54ac2fd16ed 0x17143fe4a9d8ba2) (w 0xb5c0f589ec9543 0x201c3ee4abd85aa 0xca42f9452f8a5e 0x1c542b587208653)) (q (w 0xf9a2b5c4970262 0x171c22087158796 0x1fbc31687ec958b 0x2b360b083569597) (w 0xd5c1fe84bf17ad 0xd5e13886891012 0x108430c8adf0909 0x12fe03288c2890b)))) (q (q (q (w 0x402461c0ad0975 0x1fc090811b0832 0x2bf41f580ad0012 0x161426a8bd68833) (w 0x114c30c83510ac6 0x246c00445638882 0x158c1f583e9079a 0x8e404f812b02da)) (q (w 0x9c406383570476 0x1a9c2e38255043e 0x31ec145877107e6 0x5b6430821513da) (w 0x17921abc0c71599 0x5b42b1c54b11ba 0x2b36312816d8fce 0x248c2c2853f13f1))) (q (q (w 0x19342f249f98a16 0x15844fc854b0c9b 0xaa414d89ed14a6 0x2b3656682310c4a) (w 0x152c2f284fd0c91 0x2b3443086498f06 0x2ea42b148618c4a 0x152c326862510c2)) (q (w 0x158e31288611752 0x21842b18ba90c91 0x158e56587ef0c4a 0xff41ab83070ee9) (w 0x1a221abc809018e 0x87c0b08c41135a 0x195c0f4464989b6 0x7a60638273168a))))) (q (q (q (q (w 0xa940f486a50f05 0x2eec2b081b683d3 0x13fc2998a4b0b0a 0x2d143f1853f0936) (w 0x7a43f386a50f06 0x1e8a0f4c791054a 0x1a9c3b881e9170a 0x18941f987911596)) (q (w 0x2d143c141e98ac6 0x1e44152887509ff 0x4ee09d824a8c9b 0xb0452685b309fe) (w 0x171c32688230576 0x12e215dc791054a 0xb44411814914de 0x252c29985af0b66))) (q (q (w 0xaec3f1853f10ce 0xaee3c882a50b8e 0xb2441185b30275 0x4ee152821510ea) (w 0x2fc156853302a5 0x1e8c3d08a291476 0x2b2c152813b0576 0x171c31286030f22)) (q (w 0xb1209dc1e90ac6 0x1fba0f4c1b10366 0x2ec129413b8276 0xaee137878284a7) (w 0x186c57f8a7907cd 0xd5c3b242c18b8e 0x87c62086490d12 0x2b9c30e42c98576)))) (q (q (q (w 0x1e0c16487e286af 0xb261f986a717ea 0xd5c14d8a5305a9 0x14bc34b43578b4e) (w 0xa2c31881310c3a 0x2fd416487830fc6 0x19a403542c98b4e 0x29fc39d86e9013e)) (q (w 0x7cc17e83a5090a 0x27b44fa864f03aa 0x10841458619058e 0x114c0fa835106de) (w 0x49442d85a70582 0x257c2e388710e9e 0xb5a1d2c4870b56 0xe94242c61d0afe))) (q (q (w 0xd5c15982c90ec6 0x171c43883f30d4e 0x216c24385a70be6 0xd5e52989e28593) (w 0x208c4f6807f0235 0xa6c08088170012 0xbf45d584850552 0xb0422982c913ea)) (q (w 0x16ac3f581f512be 0x121c42d85f30b4e 0x4c5fd407f8b8e 0x1f7437c86790cb6) (w 0x87c26e813103b6 0x1fc3c8401382c2 0x31020edc13b0c4a 0x89610f8013044a))))))) (q (q (q (q (q (q (w 0x6264c2818912a5 0xb262e384571631 0x76e09d813903b5 0x58400985710ad5) (w 0x96c2ca82e8874b 0xf9462e42e9921e 0x27b40a788230832 0x3b44fa82a90536)) (q (w 0x30c06387710376 0x1f8c4a2830705d2 0xb240b0821f074a 0x2fd43d1841109aa) (w 0x17cc2d385a90b56 0x171c312848710e2 0x1e0c0ed87ed0276 0x1084092884a874b))) (q (q (w 0x31c160876107fa 0x146c1648393060e 0x169c2d587b50f46 0x1a9c3b888710be6) (w 0xfcc5d48487107a 0xb062e38a4f0fce 0x1fb21fec6a707f9 0xe9409d86250582)) (q (w 0x4ea0edc1db0f22 0x1a9431281db0652 0x2a043ec413b83b6 0x1afa0edc13b0c4a) (w 0x2c7412042c185b2 0x12e462183ee874b 0x10660b0898487df 0x2a5209dc13b0fb1)))) (q (q (q (w 0x115e22485c715fa 0x12540b48b5306a1 0x18940b4c4490b8e 0x1da242c13b03b6) (w 0x83c03bc009009e 0xa6c4f683b7015a 0x2bbc57e83eb02be 0x2b1430f82c917ba)) (q (w 0x171c1a885fd0796 0x1894224849516a6 0x57e09d81db090a 0x4ec22486250e95) (w 0x11243a5413b82be 0x76e5d2897c82bf 0x5a2164c39b091d 0x115a0b4c4490e96))) (q (q (w 0x159c2c444578b62 0x21fc5a98456890b 0x2b1222bc4490b8e 0x5de2e385fd02ee) (w 0x250c3d784e30f59 0x1dd4270877c891f 0x1f0a247c48f0efe 0x89209dc0310276)) (q (w 0x6aa27fc7050cb6 0xa742224217842e 0x11162a585e2853b 0x4ec2f3452f8276) (w 0xaa41528c288ac7 0x14fc54588670b5e 0x5e03e80168ad7 0x1e8203ec13b0bbd))))) (q (q (q (q (w 0x94c3c8457190d6 0x81c16a42538a5e 0x5ec5cb452f9316 0x155c18588248aff) (w 0x36006833e8bcf 0x1e0c2b184f91455 0x266a129c2530c06 0x180c2b8456380b2)) (q (w 0x94c3c182730a96 0x18dc0b642538062 0x5b631b82531752 0x15c63b081250ee1) (w 0x23416b810b05a9 0x205a085c21300c2 0xd1a324c0f10172 0x193617880650a3a))) (q (q (w 0x312a327c6a50f21 0x7742ad46bf818a 0x7762b789850cfe 0x22b22adc5b50d71) (w 0x5b43f6456f8a3a 0x1f426f84bd0f22 0x1e4435e87a282db 0xefc1a1467f8276)) (q (w 0x25340328b4b05e2 0x1d3e27b87b4877f 0x1dd63cf84f70f25 0x19fc3bec6a504a5) (w 0x18dc55e84be8cff 0x5b43f3477f842a 0x26c403e416d8efa 0xb5a3bec2530efe)))) (q (q (q (w 0xefc10a86370a8a 0x1f426a83f30efa 0x28822a2c16d04a6 0xd0c1bb83510ab6) (w 0x171c032864d158a 0x15144d0455b85e2 0x1d3c3f6477d80fa 0x1f9c27287b48e9f)) (q (w 0x1e2c27287848eff 0xc84337887a8f17 0x304c5d08381077e 0x19fc2a2816d0efa) (w 0xfcc129807d09aa 0x5b644583ee80fb 0x5a21dfc0b916d5 0x1f43ec41698c72))) (q (q (w 0xfbc0b48a9107df 0x15dc46180f087df 0x2d1c257861a8a8b 0x27b42fe8177158a) (w 0x1d2c59d893908fa 0x313c3ec844918c6 0xfbc03e85c707e6 0x2a440b4407d84a6)) (q (w 0x5cc2ec8c2e82d3 0x1e0403f877284a7 0x10621f7c07d0ef2 0x1f43f744af89fe) (w 0x32c2f987ee89ff 0x4c3f1466f80fa 0x18bc03f467f8fce 0x1fe33785290a56)))))) (q (q (q (q (q (w 0x1f4425785a7090d 0x18bc1f7807f0fa6 0x171c337852b0a52 0x1e8a03fc7910f6a) (w 0xfbe31785c710e2 0xfbc03f82bb0f21 0x5a4337852b0a52 0x1fc19484fe80ff)) (q (w 0x13fa03fc07d0196 0x194203fc07f153a 0x116a065c4ed05be 0x36c4284169882a) (w 0xc5428884ce87df 0xf042cc888c88b7 0x12be09884f505be 0x100a27fc3c90805))) (q (q (w 0x170c438462f8b46 0x19be16f891c8ca3 0x28fa3b9c50d0991 0xefc1f3477d82b6) (w 0x10c0be43bf87d2 0x27ba3d0c4cb0992 0x1aba3d6c0a3160a 0x7d41db41eb83d6)) (q (w 0x21fa0fac34d069e 0x17f40fa83af15de 0x1efc43483cb087a 0x11c421e8b3a83eb) (w 0x1ebe2ce8c308d5f 0x1f763e5803110d1 0x27b23f5c6af0f9d 0x21c424a81f50a5e)))) (q (q (q (w 0xc4434861f0552 0x17f421e86390fd6 0x7d403e87c283eb 0xb4a0fac7eb0062) (w 0x28a415281491316 0x1fae18784028a5f 0x1882164c4750591 0x15261a88c5f0a92)) (q (w 0x1faa019c2df0065 0x291424a462188ea 0x286427a87e90f62 0xd423f5c6390fbe) (w 0x13ec3d8830d0592 0x1fac2e2856b0fd2 0xc3626a87810c72 0x1fae24d89d909a5))) (q (q (w 0x18e42f5829d13f5 0x22e23a808a853b 0xc43e7482586a2 0x2094430c7c31097) (w 0x18e422481f5138e 0x21ee3a5835090eb 0x7d431c89c710ea 0xb0c06d847c90eb)) (q (w 0xedc59c89ed066a 0x18e4248874b092a 0x2814547887503ea 0x31e42978a0883eb) (w 0x112443042c38c72 0x36c546452f83ea 0x31e450282c30a5e 0x21d40fa844908a2))))) (q (q (q (q (w 0x7ac46a41f58c72 0x100c2da84d28587 0x17943f7452f8bae 0x16d4201448f891e) (w 0x21d62e284b7139e 0xdec161852f091d 0x97c23a849306ee 0x18e44718a8d06a2)) (q (w 0x11442268c2b03ea 0x36400442c3887a 0x123e1bb835088a3 0x1a2a297c47518bd) (w 0x309c3dc86e70256 0xa2c3de89d309f6 0xd7c1ad804d043e 0x1e1c3ca8b390756))) (q (q (w 0x1e941a887770e7e 0x1d2c24a8c2b03ea 0x1a2e31c849108e2 0xa765eb829d0ef5) (w 0x11c426a87030619 0x21ba186c6390922 0x191c61e473f8b7a 0x8ec3ef868f0dce)) (q (w 0x1d740ff80a3184e 0x13414582ab0fd2 0x2ce41d5835f06b6 0x1e041a887470f62) (w 0x30ac10f829d061a 0x11c43a584950e7e 0x1e8c34586390922 0xa76161879103ea)))) (q (q (q (w 0x1d2c24a8351075a 0xf4c31c849108e2 0xc361d18c5e8587 0xa721adc52f0925) (w 0xd6c16183d3061a 0xa72161c6390586 0x112462f847512ae 0x2d4c1db429d8c72)) (q (w 0x11c464d868b1522 0xa7424a84910e96 0x11214ec6390586 0x26cc0278079063a) (w 0x86c2a4800901b2 0x2a1c0f2843d016e 0xab429982d3046a 0x315450482a50cbe))) (q (q (w 0x11631c829d0b92 0x28041d68ba700e5 0xaa44f6810b157a 0xb5c16a88c701e6) (w 0x13e31c821300c2 0x39c191810706a1 0x2a4463389f9000e 0x7ac0da81b10af2)) (q (w 0x80c16a81f3118e 0x1252073c0450c72 0x13c07383b708c6 0x2082027c639008a) (w 0x2f5c3f740e78b3a 0x13543d18791020f 0x15e40fa85af0996 0x80c16a81f303d6)))))))) (q (q (q (q (q (q (q (w 0x15e43c8410b8c72 0x132c26a87a3020e 0x2a6c085861b0b42 0x33c60d83d101ce) (w 0x12545a9835f0182 0x1cfc0fa804f089a 0x7cc46381eb0af2 0x11431c820305aa)) (q (w 0x39e45c80ec809f 0x2e9c5f0404f809e 0x18e410181eb009e 0x27b459c404f808a) (w 0x1abc02783510c72 0x135443a8706809f 0x16743174107954e 0x1e4408387ee8217))) (q (q (w 0x302c2bc873f03ea 0xd2c022874b0892 0x11d4249837704be 0x2f840118639009e) (w 0x33c06c80450012 0x18e42498377080a 0x2092022c04f08ea 0x18e43578045138e)) (q (w 0x102420b847a808b 0x1384612404f880a 0x38c06e8008820f 0x9ac116885c81c7) (w 0x126c28084c883cb 0x6d410d42358ba2 0xa44096429d8366 0x16b42dc8402825b)))) (q (q (q (w 0xb0e28084b6855b 0x294a186c63d1211 0x2b8416a831d845a 0x21c42d289b486b7) (w 0xeb62ea863b195a 0x184c20bc5f71001 0x105a21ec433051e 0x27ac13244178bf2)) (q (w 0x18f4438444d8aee 0x6a40b88c6e88c7 0x196223dc89302e6 0x144c2df84b71626) (w 0x152628985548a5f 0x1556183839312a9 0x3132317c53f1541 0x111c4e246598142))) (q (q (w 0x1abe31e885a8d17 0xe4c21680cb04b1 0xb6c29a87fe84b3 0x1d1e2a5871a8dcf) (w 0x27fa3aec42514b5 0xbc347477b8b1e 0xfa2017c21f0d12 0x32344c347878896)) (q (w 0x12423cac5d10a02 0x35444e47df8876 0x1b9e21a86e68fff 0x133c26481ef0ac9) (w 0xb4c36682d683df 0x208621684829003 0xf5c498877b0d8d 0xc0c1b8890c8ef7))))) (q (q (q (q (w 0xe4c0658a2e86e3 0x209628788d28197 0x134c26481730a59 0x216e23a8b2a8a5b) (w 0x1fa243ac4711655 0x23dc08347e989f6 0xb92083c3bd07aa 0xfb2172c5910b1e)) (q (w 0x2ec564487f8172 0x130c37f81e09117 0x14341888a6483c3 0x164c2cc892e8dff) (w 0xf022ccc655047e 0x2e7a32ac7a3043e 0x1eb2442c885101a 0xef43f887ad8526))) (q (q (w 0x10b43f848938062 0x20fc1ea489d8062 0xc2241fc841100e 0xc2660b82430b82) (w 0x26b2456c3cd110d 0x3b435588170d4e 0xc1c3ec8393065a 0x219427487030fda)) (q (w 0x195a355c1610bde 0x195e06188170d4e 0x2e0c3d1863d0d55 0xb6446487b513ce) (w 0x1f9c45689691636 0x170418486fb029a 0x305c0e483290f06 0x2c945e382fc8613)))) (q (q (q (w 0x17042f785ab12d2 0xc240a181411552 0xc263c887c310d6 0x1c82355c5d114e1) (w 0xfb2390c161092e 0xc243f744238846 0x9c25681548613 0x235601389d49193)) (q (w 0x21a471c2f116d5 0x1522043c08f06fa 0x23de2ea85498c7a 0x1872484c207133d) (w 0x5540a784ab0392 0x17cc46483ed0172 0x121c31985a70b56 0x70442a44ab8b82))) (q (q (w 0x108c05c8855829e 0x26042f981d90b56 0x1f3a464c2310b82 0x5840ae87a3155a) (w 0x1304261830102b2 0x163c2fb853511be 0x1ccc3098617051e 0x221412086fd0cb6)) (q (w 0x1d840dc84330526 0x27c05c80b5029e 0x1e0c27182310256 0x2ef421189e682bb) (w 0x6520dcc5c10792 0x58432b8679124a 0x2e0c19687a30d6a 0x108c16c83070726)))))) (q (q (q (q (q (w 0x4ac58d83ed0f6a 0x1bec3f384e30b82 0x1e0c45681b90f9e 0x6e600d80f2832b) (w 0x18f43f6815d032a 0x1bec3f388c90c4a 0x57611884ab0fe2 0x18fc4c089f510a9)) (q (w 0x1f3c35388e4832b 0x11c004812516fe 0x3c405682bf1436 0x30ec3b080ed059e) (w 0x25143f68393118a 0x2e0c231862509aa 0x1f9c15d841110e2 0x1bec0ae81c10392))) (q (q (w 0x17040aa814f093a 0x8c40ca87d90f06 0x65605c81b882bb 0x238c58d415d82ba) (w 0x58418382e88847 0x5760ae87ee85d3 0xb5c4fa81c902ad 0x18fc28d819f1302)) (q (w 0x230c076449d8e06 0x6560ca881701e2 0x155224ec2310939 0x2e45f044ab88d6) (w 0x130612a80f1118a 0x6c40d981c91351 0x3cc05c81570987 0x1556260851b033e)))) (q (q (q (w 0x1043da834f14c1 0x2d400484ab01fa 0x1d240798c1b024e 0x84c16682cb0512) (w 0x1dc43ec81ab0bea 0x24aa07ec0c30fda 0x219443b80fd007e 0x234c4f385a70b5a)) (q (w 0xcc43f385550be6 0x8c407884c10b82 0xfe3f7815d093a 0x26043f8813b10c9) (w 0x1fb401f86250c56 0x1fbc0ae849d0fb2 0x148431e85f2807f 0x5743f7803f01fb))) (q (q (w 0xe540638ab0807f 0x1e8c43286a7024e 0x279c3a487b50c4a 0x1942f98b8311a6) (w 0x1dc401f81a100c2 0x1f642e083310fce 0xfe3f7815d093a 0xfa0d0c64901e5)) (q (w 0x4da01fc15d032a 0x88a09bc9151912 0x196c39782390b26 0x14c457c86f9065e) (w 0x88e1e48a7e82bb 0xfe3e1803f0611 0x178211cc90318ad 0x30143c1428989aa))))) (q (q (q (q (w 0x13543bf84fd0936 0x51400442cb8f6a 0x1ed427e82cb0f06 0xc262f1803e8597) (w 0x294224eca3d0f45 0x2b2c3f88b5f158a 0x2ba417885dd0c52 0xd4445c840a8983)) (q (w 0x15561e488570876 0x21ac00482710939 0x1f0c5de83c91696 0x15543ec84c10612) (w 0xfc5de8ae90046 0x3c2184c7c30b96 0x2a9c57b849d8076 0x22e443582cb0012))) (q (q (w 0xfc3e18023015a 0x9c07342cb8612 0x172c16583c907da 0xe1420140e78f86) (w 0x297a165c5d70992 0x21c1a8430988b2 0x1782043c4550886 0x171c3f884438c52)) (q (w 0x22e4013802307da 0x1e8a22ac6090792 0x264a22cc27301b6 0x2352260c5d70636) (w 0x130445c84c99136 0x11641e484550fb2 0x17ec3a344558f06 0x7040e685870fda)))) (q (q (q (w 0xa4c1bb83810a56 0x42c310879102a2 0x11d42ce85cf0ec2 0x13241f687f10896) (w 0x9c011842911aa 0x1f8c1e485dd1172 0x110a0a8c4550f06 0x171c1f6442988b2)) (q (w 0x1e0c1e484290fe2 0x9c0a887d90c12 0x29020a8c8b90046 0x214413987e7124a) (w 0x1a8c52382d90f46 0x8c42e7886b13a2 0x1f8c1e4812b02aa 0xfc07381510f06))) (q (q (w 0x6c07541558f86 0x39c0a881550046 0xd42075c7c3007e 0x10ec58541518816) (w 0x3fa0aac3c908e2 0x276004809d0222 0x72c04e803b01dd 0x55c23b81b30392)) (q (w 0x173c1f18409080e 0xf24013859d0b4a 0x544523409d82aa 0xf240aa809d164a) (w 0x171c634409d804e 0x1f6458b89b1148e 0x22e401383c9013a 0xc7c465409d804e))))))) (q (q (q (q (q (q (w 0x5461e485d70812 0x56443588a70781 0x176c2048301098a 0x3ac04e809f0792) (w 0x1294377889f0f86 0xb6409587e7092e 0x55601f80e70fc6 0x39c075886b0139)) (q (w 0x19520e5c7c3007e 0x4ac3f38155092e 0x27404f82d90fc6 0x1f0c01f80e701d6) (w 0x9c0a889670396 0xfc07380eb013a 0x127400441518f86 0x9c43d18999015a))) (q (q (w 0x3ac04e80270396 0x5443e1803f01ce 0x54624b83c0813b 0x27601388b90139) (w 0x116c209809317c5 0xdc0cd83510012 0xd0c1ce83a90036 0x28d418a8687067a)) (q (w 0x26c44d089670bae 0x22e4204403789aa 0x66e22383f482ab 0x3ac04e80370bc9) (w 0xde3e1803f01ce 0x9c4073c9d10f21 0xcf62a280ec8397 0xdc0e587a301b6)))) (q (q (q (w 0xfc3e180eb013a 0x27624d871c806f 0x185a075c4150205 0x3162081c2950a6e) (w 0x13f432587b505e2 0x18240c185cb11ba 0x8c5f041cb8f06 0x9c419e88c5052b)) (q (w 0xcf21d4c6a50f22 0xea43e1433d918a 0x2ca42f143a9807e 0x23cc344880b07e2) (w 0xfac22587610526 0x1e4426181570b96 0x67407283cd015e 0x4ac07986d9157e))) (q (q (w 0x1dc43e7807d0fe2 0xa5419e8255032a 0x2cc42fd82888783 0x211c3a7428998ce) (w 0x67c10a85fb0bc2 0x67e14a813f0512 0x3b2144c1c10985 0x67c0ab43c18782)) (q (w 0x26cc07880410176 0xf04056800900a6 0xa5419e82550512 0x1f3c3e1807d032a) (w 0x6561d4803f006e 0x67e03e8bd50fe1 0xea40ca87d90f9e 0x65601f87c3006e))))) (q (q (q (q (w 0x1fc4435827517a9 0x1f0c01b87cf00fa 0xa260ca8783007e 0x1f3c01f819f0f85) (w 0x177a0cfc7d9006e 0x1e8c462818f0c12 0x67c2a582730f22 0x18a40ca878301da)) (q (w 0xfc3e1807d0fe2 0x1f6414480370f9e 0x2dd41038016806f 0x111c21d806706a2) (w 0x2441381531696 0x72449a82a30036 0x21ac60b80f3157e 0xdc3e181950f22))) (q (q (w 0x231412a82c4802f 0x72407682cf102e 0x53c0d881b30382 0x17920cfc1b90462) (w 0x8c0a781cd0396 0x30ac00b8231033e 0x1f0c01f8195006e 0x18ec28985f2802f)) (q (w 0xfe0988150806f 0xb0a0a8c47116d1 0x31420cac5bf0936 0x2cbc0c0419f862a) (w 0xbcc43f41b98352 0x81e05a87608397 0x125c21581611149 0xb8c017428989ba)))) (q (q (q (w 0xa2610f8c410512 0x23b2161c0b50f0d 0xbd44e18347074e 0xcf663a868c85c7) (w 0x126c5fa85f10469 0xea623b841a846b 0x266a1e0c4a90fe1 0x2afc07983eb003a)) (q (w 0xfea161c44b0586 0x33c20443cd8a8e 0xd2c1a7845e87c7 0xde61bc83b887e3) (w 0x7bc1a5837b0dfd 0xe8444c437b8ee6 0xfee13d82c487eb 0x6da203c5c10e29))) (q (q (w 0x16342c581d103e6 0x8242b3441b84f6 0x325461544298b06 0xb940c5881c8897) (w 0xe4c27d842d14ea 0x301a0c5c5310c56 0x2fe439344558d7e 0xc7416844598e66)) (q (w 0x116e172860e863b 0x1c02214c4290b19 0x8244cf44778c7a 0x15ea24ec9150d8a) (w 0x1dba0fec4fb03fa 0x17ca252c9bf1212 0x107430044a98a1a 0x14ca142c2850b76)))))) (q (q (q (q (q (w 0x316220ec20913da 0xc7c0aa44c38a82 0x1e320aac5d70012 0x2a7a262c78509ee) (w 0x18dc20e44c98bb6 0x14ae4a78342883b 0x2522299c34b1701 0x73c039454585b6)) (q (w 0x13362b284cc8aab 0x9aa2c1c31f1621 0x3762ed822f01ba 0x220c02081e50355) (w 0x7962ec849b1742 0x23a2c3c0b913e5 0x147c59045f18432 0x267c167451f965a))) (q (q (w 0x2bfc28f88788c03 0x7c4041451f8792 0x7c60f985648107 0x7ce010836505f5) (w 0xd963c280b30ea1 0x19418a851114b9 0x2d6c18a852a8c1f 0x192606a80f08a57)) (q (w 0x70e13d81c31405 0x2c7c20483391531 0x85e03082168673 0xc662ec831918b5) (w 0x1c62204c27b0d3d 0x173404a84090132 0x1a7c0498718812b 0x2542dd827f0506)))) (q (q (q (w 0x1734113849b0bb2 0x12cc0e8891e812b 0x126c0bc81b70292 0x9aa04cc0950b9a) (w 0x176404c82270126 0x12cc0e8825082f3 0x6da128c5cd0292 0x132c0bc8251048e)) (q (w 0x126c2ec80950132 0x13f43da4095844e 0x5ec4d3871c8133 0x24113849b0bb2) (w 0x5a04ac18f012a 0xc7c62d417987a6 0x37400442518bb2 0x63c24c882e84ff))) (q (q (w 0x176404a84c7044e 0xa0e1b38350812b 0x23a21b3c2470fd5 0x10262e6898b126a) (w 0x2424cc0d70de1 0x15fc1238408898f 0x17640bd84d3044e 0x1022123c0950936)) (q (w 0x15fe2ec871906d6 0xa5c49a82a106cd 0x15fc0498009140e 0x89c2ec8c6d048e) (w 0xf1a049c0950b9a 0x1ec204ac9290146 0x91e2f587810fd2 0xd9e3df80310f95))))) (q (q (q (q (w 0x1b321e3cb8f06d9 0xdd4317457f845a 0x23ea1bac53f18b2 0x140411a45bb8c76) (w 0x17ae2de87dc846b 0x293a253c963094d 0x170443845bd8b7a 0x1956319873e8c97)) (q (w 0x8d232bc5d311fd 0xaf44484235897a 0x1be0d9806e8d0f 0x4a34fc5c50d71) (w 0x190406f401384de 0x1a8e1e7887481bf 0x85a1f1c3d107c5 0xaf420442178a42))) (q (q (w 0x3e631b80f88813 0x9620bbc44102ed 0x13ac13042598c56 0xb2e18d82ca84c3) (w 0x2ed20e1c1c30835 0xa4c04a441b81ae 0x19fe137867e812b 0x1e522b5c6370ad5)) (q (w 0x9bc14446a58936 0x1ad616f883e8513 0x25c201fc4dd007d 0x172c1df46b98362) (w 0x14b62ec852c877f 0xba2377c4dd0e41 0x9bc11242e989d2 0x5b62e5816c844b)))) (q (q (q (w 0x1aa171c05f05c5 0x18ac21e406b8246 0xdee2e8837a887b 0x22274c2ed068d) (w 0x63c268814302e2 0x262c42e8bbe82e3 0xae60b982530572 0x135415c840912cd)) (q (w 0x11ec13889a489a3 0x24542829512f6 0x1b641b98c1b00ae 0x30ac26a80df00ca) (w 0x9c423d89f680af 0x24d40db87890392 0x70c13d83a10d72 0x190410a82d505ae))) (q (q (w 0x135402b84d90e0e 0x8cc62240579856 0x13943ce4233827e 0x1e2c138898b0f26) (w 0xeac11981b70d72 0xb5c0e1827b0742 0x1354320821505aa 0x287214ac0571856)) (q (w 0x9c43ba817303ca 0xa540ed849b098a 0x79602b8c2b09aa 0x19040d3816f03b5) (w 0x1a3419e885d126a 0x13540f281431796 0x13320f2c0571856 0x2d443fb81b50736))))))))) (q (q (q (q (q (q (q (q (w 0x26cc02082710bea 0x306c46080090f22 0x19457582e30bfe 0x30ac02b81e501be) (w 0x135401883d307e6 0x17ec2f14057837a 0x37c0dac0570062 0x15041e388f883cb)) (q (w 0xb8e3208afa852b 0x78a19ec2ed0985 0xd442f186250ae6 0x78e0f281b500ae) (w 0x1e443b0821f0f59 0xa5422787f10f46 0x78c176833d0b9a 0xebc02b83bd0062))) (q (q (w 0x77a0f1c1e5036a 0x1b4c3b083d70526 0x108422787f10f22 0xbb447c82950256) (w 0x24c2ec873d06a2 0x15c1de803103c6 0x79424d81b5075e 0xb8c209886283bf)) (q (w 0x6d40ef81e38c82 0x6f40f288dc83bf 0xc43f841df83be 0x6f406f860883cb) (w 0x87206fc1df036a 0x126c2e68c810286 0x77e3a781bc836b 0x37c10ec9b10379)))) (q (q (q (w 0x1ae411981b6852b 0x70c13d83a10756 0x1e0c10a82d705aa 0x135431287b509fa) (w 0x37c0ef82950bc6 0x6f402b83f307a6 0x15e0de80df0efe 0x1f9c3c1842b0fc5)) (q (w 0x174c2e1887281bf 0x17dc207861283bf 0x99e4c582668467 0x213a0c8c2570321) (w 0x95e2eb849b0a06 0xeb214ac0b70491 0xec1d442ed8e6a 0x3543ff857701e2))) (q (q (w 0x18c05d80f2867b 0xe8623987de8737 0xea6248835d0925 0x10da1d6c3bd07b1) (w 0x3c414f840106fe 0xec40318493092a 0x2a4a0ecc4a903b2 0xc840f7437f8b2a)) (q (w 0xf1e4598b6c8763 0xf6644485971119 0x103e1e5843b15dd 0x50c5e5885d034d) (w 0x10de11789468857 0x6b2239c05f17a1 0x27c432e447b828a 0xd2c0018950898b))))) (q (q (q (q (w 0x7be24d81ef14be 0xc92173c2e7005d 0x16e44dc44cd8a12 0x20ba272c5cf0b0e) (w 0x15ce11380b70156 0x298c0d6857d1459 0x6022bec5230302 0x15f6291857d062a)) (q (w 0x2dba2cbc5a3176d 0x89c45e45f581b2 0x1bc600d80088d73 0x10d437ec5951231) (w 0x145414f443594ee 0xe64093848c853f 0x1c562fa893c8dff 0x17dc29a88df0a79))) (q (q (w 0x14d630986170b1e 0x3c41ff8c1b0ff5 0xc0e1818a308a7b 0x2fb2309c05f14b1) (w 0x8c0ab47198b7e 0x1ca40d581a90382 0x1ff2011c5251716 0x17c23d41c18b96)) (q (w 0x7f629b81fc88f7 0x1c7611580ab164d 0x18f416989dd05a9 0x10744d18a528e43) (w 0xa9462a85790e6b 0x172439a45798b92 0x123a39ac215054a 0x1474424834306be)))) (q (q (q (w 0x1a7433c81908e7b 0x24d43c8415b82b6 0x1cfe5e587908323 0x124a1aac3550d29) (w 0xfd60cd849107ea 0xd4234ac07d0fe1 0x1f02351c6a310b6 0x160c0044747885e)) (q (w 0x1dce1138b7a8edf 0xa4c482859111e1 0x10b424686df1082 0x1fb435787b48eeb) (w 0x1aac01180f28f03 0x1e1602a8ab48047 0x25e45094787941e 0x1e2624382a50c66))) (q (q (w 0xb5a3c5cab9158d 0xfa152c2a50e6a 0xfe10f8bfb05ce 0x166a173c42d07ad) (w 0x31040d7860b02b6 0x29412d802f018e 0xfc09987b30a76 0x58424b84dd0026)) (q (w 0xbe10f83bd0262 0x16121ebc5a11101 0xba26ec58d190e 0xb041f4402f8576) (w 0x217a160c4210c1a 0x17d40044585888e 0x25922c6ca850cbe 0x2c5a2cdc5cf1606)))))) (q (q (q (q (q (w 0x17fa305c0ab019e 0xf442c0460d80ca 0x15dc004822f16b6 0x160606d85f5171a) (w 0x13542ba82b906e5 0x1e3625381bc8aeb 0x47e08f83870235 0xe60218039067d)) (q (w 0x11ec30984730aa5 0x7d410a852315e2 0x8e21c3c3af0c82 0x176c51b8265098a) (w 0xc7413c42399316 0x142418a8a6284f3 0xb2427f8460863b 0x22bc1a5834f08ea))) (q (q (w 0x19040fb42c98ace 0x744164858883ef 0x7d44c582bd058e 0x7462ed83af0c82) (w 0xb52104c20906b5 0x19040e882090c82 0x176c13c8c850bb6 0x19041c383af063a)) (q (w 0x8240e881f68413 0x7461d7831d190a 0x1745b684cd17fd 0x744177834b0006) (w 0x642848b6c83ef 0x10ec60783e9064a 0xbcc00183af06a2 0x9e61888c508413)))) (q (q (q (w 0x9e40018a7d05c5 0xbcc5aa82f30412 0x104c24a4209875e 0x321423042798926) (w 0xebc32081e3092a 0x15c3e141e383ea 0x78a164c7cf058f 0x1fb40e881f70412)) (q (w 0x2dc4466846c83a3 0x78e0e887ed03c6 0x12120fbc15106a1 0x8441e685470a12) (w 0x7d464282390362 0x38c1a583af0c82 0x1a1c2b384808413 0xd2c32082151162))) (q (q (w 0xd2c23e82e28473 0x1a6c0bf42e3869a 0xb5413280090422 0x8e43208b71066a) (w 0x82446082e3057e 0x1ed43f681d103c6 0x5fe5ad817e83a3 0x78e40a8009162e)) (q (w 0x29ac01c853305fd 0x36c135836b03c6 0xa5201cc2270bb6 0xe740274147828e) (w 0xdac0f18039062e 0x89c2ed80db04d6 0x10b421987528073 0x5fe0bf8008809f))))) (q (q (q (q (w 0x1c440b588dd18d1 0x1f6411389351316 0x49455241e38542 0x34c3538771160e) (w 0x9942ed80c30f9e 0x262c13386290866 0xa840f187f10ec2 0x1f64113828b0546)) (q (w 0x1024268860883c7 0x8460de80168413 0xafc113888b0071 0xe64c581470812) (w 0x1f0c00b85cf123d 0x259c0b888dc8473 0x24c304417189aa 0x24e104817104a6))) (q (q (w 0x176c01c80db04d9 0x8e404981bd0f9e 0x1fb40e887b503c6 0x18dc15240398f22) (w 0xe63f687910072 0x1fb2049c13b0f9d 0x640044171951e 0x78e31e85648033)) (q (w 0x65425982f70aa1 0x826280849b0b7e 0x29cc0be895903dd 0x17443d086a51356) (w 0x18ec280849b0b7e 0x1544614417d91f6 0xd2c00183b083df 0x65447581cd029e)))) (q (q (q (w 0x126c2df85d115b2 0xd8c0f7414f8a02 0x323c26541cd9852 0x17442d087af0e3e) (w 0x1e8c64881730a1e 0x14c4276845a83df 0x11941dd84028473 0x27c16042538602)) (q (w 0x4c44038a0d1396 0x666026819884cf 0x130420285b50611 0x8e2136c31b08ea) (w 0x12a211cc62b085a 0xf5c4d742c18c7e 0xbbe4c8879085c7 0x96406582530471))) (q (q (w 0x38607085828197 0x131a129c5d11305 0x96611380b70156 0x1ed41d681e70f05) (w 0x14c4615870309aa 0x26fc153821a83cf 0x1cdc16f81928437 0x1c420c9c7510e9a)) (q (w 0x17b410d898b0b4a 0x86e2e8863f054e 0x33400480590326 0x1a140798abf01da) (w 0x1e440f3809f0146 0x64e3e18531137a 0x1641ec821b0da5 0x3cc06688c50262))))))) (q (q (q (q (q (q (w 0x1a14076878312d6 0x7bc61587a30df6 0xf620f3c791077a 0x27c3c1896b0262) (w 0x17cc3c884d503ce 0x1bec0c986250ca2 0x1f0c1de81ef1856 0x64e16087a304a6)) (q (w 0x168c2d286810f9d 0x64c31f85ed0be6 0x1f8c0f787a30ba2 0x2a243f841938df6) (w 0x64e3f687a30326 0x2eca0f3c2bd0e21 0x1a3c197842d0dfa 0x1dba10dc691112a))) (q (q (w 0xc541bd40e381c6 0xa9e4d785a10a1a 0x17441f1872901b9 0x240bd88a285ff) (w 0x1e8c17f857701c6 0x1fc2071c7a301b6 0x24d20bdc7b50196 0x79e11386a103ce)) (q (w 0xbfe018807f0f85 0x3cc55f80cd0ff1 0x1d02184c0b501da 0x231c25281f90332) (w 0x12bc2ca83d88333 0x6643aa80a30623 0xb7c3f880310c66 0x15ea0ccc1311822)))) (q (q (q (w 0x1d5438783091376 0x14c438d829304ce 0x192c24386250f9a 0xc243b0431d8f86) (w 0x99c36f8bad0e92 0x18ac38d82930a62 0x66418e846b0f86 0x192a18ec5d10726)) (q (w 0x1f0c2ee831d1072 0x2a8c13241998332 0xc7606984370aee 0x1eac0cc8771057e) (w 0xbfc3f841998f6a 0x21b215fc6fb03de 0x15ec0fd818d0606 0x1d74308843103fa))) (q (q (w 0x203450688e10e26 0xe4c36f86e10dc6 0x636298862b0262 0x15ec3b0830904c5) (w 0x63424184330a62 0xfa217fc62b0726 0x201c63f82d9040e 0x108421982ff0e1e)) (q (w 0x18ac09883930906 0x286c18e418d831a 0x1eac0c6846b0d4e 0x66415f818b0f86) (w 0x1bec3f680e30f6a 0x1f8c07187cf0f46 0x2e643f8418b8df6 0x38e07187ce831b))))) (q (q (q (q (w 0x28c0ccc81f0ec1 0x13bc1de842d0ef6 0x14c431580e30262 0x1bec3f6818b0fc6) (w 0x6340c586ab0f86 0x38e0f787830316 0x170c24c81e70f15 0x18ac3f8418b844e)) (q (w 0x38c0c58790831b 0x38e3d181ef0df6 0x38e07181930fb1 0xcbc348837f120d) (w 0xa4c05186610482 0xf1a0c5c4390262 0x1c040714193875e 0x13d4098831083cf))) (q (q (w 0x18f40f341ef85be 0x8e44b040e381c6 0x1fc437d85f30fc6 0x1ed428783bd0062) (w 0x1bec01141e78c0a 0x79c40187d900ca 0x174428788ff0f9e 0x1ed411c893a8047)) (q (w 0x1f8c283850d0fda 0x174437d85ef0bda 0x1f3c1de80310fe2 0x1c2411a41e78b86) (w 0x81e16c896b0986 0x2fec11cc6fb0fc5 0x1fc2120c0e3043e 0x29c15fc0311026)))) (q (q (q (w 0x14341208691112a 0x79c20887910f9e 0x38c12a80230f06 0x6c40e6814e814f) (w 0x38c12a817d0b76 0x5f6280849b0b7e 0xd8c08881690219 0x654259802503e6)) (q (w 0x8f411d812b0516 0x1f6417386cb0cb6 0x16fc24d850102fa 0x224c0f787610fc6) (w 0xef41e980a70f6a 0x10443e780310fe2 0x87c12a80230f06 0x9607181e70f22))) (q (q (w 0x29e17d852f12a1 0x1b2c096815b0cf9 0x4c448c821b0442 0x2aaa088c21f09ea) (w 0x202441b890d0bee 0x5a601887f1077a 0xf5416c8207029d 0xd3460381690d82)) (q (w 0xecc25e86b706a6 0x196408887e30b7e 0x1ed4012821f0192 0x1e4412a8411113a) (w 0xef4011878303ce 0x38c3e780310fe2 0x20400180a6829f 0x8d42df814f0a02)))))) (q (q (q (q (q (w 0x196408887e30936 0xf4c2e887b50192 0x10441de80310fe2 0x87c12a80230f06) (w 0x9407181e70f22 0x2aba040c7cf113a 0xc0408e40a78ba2 0xdec2778a270186)) (q (w 0x1fc423b87ed01da 0x1f8c098850d077a 0x9404f8081014e 0x1e0c1e987cf0062) (w 0x29e0f387910046 0x29c04085a1135d 0x1be463f87ec8103 0x88433e815b08ee))) (q (q (w 0x4c4071821f025a 0x24041b886ba814f 0x1ac41978895086a 0x1a2434786911012) (w 0x25ac32c84f5014e 0x1ed40be80c90fc6 0x9404087d90582 0x79c3c88411043e)) (q (w 0x1fc41de80230f06 0x38c12a87cf0062 0x19941a8402387a6 0x141c31d826d0cea) (w 0xcbc3ec8c7f0fda 0x9542e8868f0436 0x9601182df01c6 0x11c63f893f12a5)))) (q (q (q (w 0x1df423b80f30fda 0x88404f80a1014a 0x1d840128bfb025a 0x13d416f81310316) (w 0x9bc0c1821f0f6a 0x1fc2012c23901c6 0x8c01280818caa 0x17440bd8238804b)) (q (w 0x16f440187d90046 0x1fb2012c0250f06 0xcc2012c02508ee 0x264401140a18b86) (w 0x20c2052c0250f22 0x141c3f187ed0196 0x17445e086570df6 0x1f6401287910046))) (q (q (w 0x15f2012c7b5014a 0x1c9415385a10a56 0x95419880650c1e 0x28428683d301c6) (w 0x9541718023004a 0x2abc011802501c6 0x1f0a011c5d1004a 0xfaa012c0230d56)) (q (w 0x1f0a050c5c10b2e 0x1572052c02304a6 0x56c1c686830e1a 0xa3437c86ad0e1e) (w 0x1c6c63f82670522 0xe4c27d81310a62 0x63411c826f043e 0x1f0c07184bd0fe2))))) (q (q (q (q (w 0x121c01287b50046 0x29e05287d90ba2 0x29c3c8886b0141 0x1fb401180170f86) (w 0x20943c140a185b2 0x8c3e185d10142 0x28428388d28143 0x28601187c30ba2)) (q (w 0x1f0a053c63d159d 0x78a064c023142a 0x8d410482cb0362 0xf2400b849b0a02) (w 0x8c3e185c1014e 0x38446540a78c66 0x18fc05382fd0a66 0x21e428f8aff0192))) (q (q (w 0x1f0c05087cf0792 0x24da050c0250046 0x29e2988807101a 0x21c1f883b5011d) (w 0x1c3c2bd81f904c6 0x1f6405385310726 0x18cc31f88390f06 0x13b400e80210662)) (q (w 0x17042ee87e3148e 0x108416c80250f6a 0x8c3e183e507be 0x11dc3f680a106c2) (w 0x17442f686fb0c4a 0x8601187c30b82 0x8c3e185d11301 0x2b405c8154810f)))) (q (q (q (w 0x1f0c01082230792 0x158c079408f8046 0x2d41318a7f157e 0xa4c38787610af6) (w 0x1e0c15d871b04ce 0x2863f887ed0a62 0x1e44435859712d1 0x18f43f683930142)) (q (w 0x13d431280170f86 0x1f64198807f0f06 0x1f0c2e080e3014a 0x6543f180250f6a) (w 0x21c01180170042 0x185a010c08f0f9e 0xb944e440238526 0x9627685310872))) (q (q (w 0x21e22484570929 0x1e42047cabb0011 0x1ad435640a18b36 0xd408d40a58722) (w 0x192432f827d0012 0x221a053c0d50aee 0x2cc151865f1066 0x2c9c3c840c99176)) (q (w 0x2adc322883481c3 0xc403f87b881c7 0x4765d18a628223 0x288c05f88d5176d) (w 0x2240e28072817f 0x17dc4084073811a 0x1272044c467084a 0x32543da408d8c7a)))))))) (q (q (q (q (q (q (q (w 0x53e21d8406825b 0x5561de842d07a9 0x17cc2f685bf0a51 0xc21141698042) (w 0x16ac40288ff0712 0xbc428c802114fe 0x25dc3f8417b9696 0x71c601417d8062)) (q (w 0x63615187908317 0x92a0cac34d0e45 0x1e420a4c1490542 0x135c51241c58652) (w 0x6562208194838f 0x7361c784690905 0x2d5a0f1c0d501d9 0xc3c5b141e78a12))) (q (q (w 0x7ce1ba856a83df 0x1e42103c2f1077d 0x277c3c840b38166 0x86e11587908413) (w 0x165c2f784ad158d 0x16e42d583e9017e 0x115205fc5c107d6 0x204c2a2867b002a)) (q (w 0x1b74420880902aa 0x1e42110c3bd0dbe 0x9343c84223849e 0x8d614b87908457) (w 0x1e4211cc2a10f21 0x9243c840bb8176 0x30611880c08477 0x1e42055c0ab0f21)))) (q (q (q (w 0x17243c840b7816e 0x9062e78790847b 0x1e42124c5cd0f21 0x89c3c841418282) (w 0x92e11882b0844f 0x1e42121c2430f21 0x50c3c842298452 0x5360a687908287)) (q (w 0x1e420abc23102ad 0x23d43c8424d916a 0x94e3648790849f 0x1e42133c8330f21) (w 0x26e43c8426d92d2 0xa464ba879084fb 0x1e4214bc23113e1 0x1f843c842a19346))) (q (q (w 0xa9e39687908547 0x1e42158c6ed0f21 0x206c3c842c1946e 0xb8e4c487908597) (w 0x1e4215bc2b70f21 0x27943c8407b80f6 0xb9e542879085cb 0x1e4217fcb410f21)) (q (w 0x2f943c84301961e 0xc3e58187908607 0x1e42140c2810f21 0x2d0c3c8431191fa) (w 0xc965e08790863b 0x1e42194c8150f21 0x43c3c8433196f6 0xcd65c48790821f))))) (q (q (q (q (w 0x1e421a6cb670f21 0x19143c8434f8cbe 0x2be057879086a7 0x1e42003c231000d) (w 0x63c3c8435b986a 0xd8e5058790831f 0x1e421b5c6230f21 0x2a1c3c843718bfe)) (q (w 0xdfe346879086f7 0x5b21c3c88b0f21 0x195c3c8416d8462 0xe3656387908713) (w 0x1e421c7c4090f21 0xae43c843919952 0x6d60da87908573 0x1e420efc1df0f21))) (q (q (w 0xe6c3c843ad937a 0xec635c87908737 0x1e421d9c42b0f21 0x25b43c84295852a) (w 0xefe2b98790876b 0x1e421e3c4e50f21 0x9643c843cd8ee6 0xf562c6879084b3)) (q (w 0x1e42152c2a50f21 0x1c843c843d78af2 0xf7e2ba879087b3 0x1e420a3c1470f21) (w 0x1c743c843e38e6a 0x101e30587908807 0x1e42204c60d0f21 0x29c3c844118f12)))) (q (q (q (w 0x3260648790814f 0x1e42071c0e30f21 0x8c410341498292 0x2fe05f8790840f) (w 0x8c63df80210f75 0xd12041c1190105 0xebc3208863053e 0x1e0038abe8233)) (q (w 0xa7e31c8b3910f5 0x207fc41501fd 0xbe2000c77d0092 0x29a456e40498172) (w 0x303446542f9862e 0x215c2ce82f90b0a 0xbae1d382eb0792 0x2b400480d910b1))) (q (q (w 0xfa217cc2eb181a 0xfac2ce86a30db6 0xd1617583c905f2 0x11c45b48097083d) (w 0x167c310834506a2 0xbac17c83eb0b3a 0x33c20540978792 0x25c223843b06a2)) (q (w 0xcfc524801885d7 0xbcc228401987ca 0x11d4085801907da 0xd445d18a570816) (w 0x25c223843b0792 0x2f6c112401985d6 0x1e9408885a70832 0x18d44f48853006e)))))) (q (q (q (q (q (w 0x1efc4348cad0eee 0x25c02287b6812f 0xca4076409787ae 0x42e17387850f0e) (w 0x504004831714b9 0x16742d682228223 0x61e149818685d7 0xbce0d68ac3034d)) (q (w 0xcf43ff83770179 0xbae1758116817b 0xbe627084970cdd 0x16fc28d89cf0bdd) (w 0x6c28c80668653 0x3cc55f82eb0562 0x45c2d685f3022a 0x7b401e8120822f))) (q (q (w 0x6b201ec0d304ca 0x86c115412189aa 0xd2c1d1807283db 0xac605a8b1a80e7) (w 0x52c25c81d30051 0x154400b84b88053 0x172c2da802907a6 0x1fbc03e87ce8053)) (q (w 0x241e480290297 0xd2c19f8313119a 0x20141a385190a2a 0x140c1ee82f11696) (w 0xf241788347067e 0x1fba014cb4b100a 0xd7422f41d38a32 0xcf40e98206867b)))) (q (q (q (w 0xd161e580291746 0x4fc522835f0aa1 0xbc42e5856f1092 0xd7e01483cb0b6a) (w 0xd1405a817b0fdd 0x3ca1a2c35f0792 0xd7e5a583e1100a 0x152c3bc8bd30fa9)) (q (w 0x7ee0fd82448747 0x1fc42a584430745 0xd7c10384d50a2a 0xd141e580291746) (w 0xbc42e5873c840f 0x2d2c40283cb0b6a 0x1a7c24742458052 0x52a1a2c5b50686))) (q (q (w 0xbc410383450a32 0xf2c01488050792 0xcf20a5c2451696 0x1fbc3e7807d06d6) (w 0x52c17f80bb02f6 0xf240148ba3048a 0x1f5a014c5b90796 0x152c2f0414b8746)) (q (w 0x111c5d1800c82f7 0x15457782f1081e 0xa40e58b4b0012 0xe7c50f400d8b96) (w 0x9162818b36840f 0xcfc4a084130679 0x36418b81ef080a 0x26340a541ef80aa))))) (q (q (q (q (w 0x129c0bd87cf00fa 0x23441dc414b83de 0xfc41ae817b8082 0x14742ad864d0686) (w 0x154122826d0296 0x72c5a58009001a 0xa41588aef0b96 0xddc0bd414b85e2)) (q (w 0x72c5a58009001a 0xa4577835d0b96 0x340e98342801b 0x2d2c004814b00aa) (w 0xbc401485cb0396 0x340e98346801b 0x2d2c00480550296 0xa42e581cb05e2))) (q (q (w 0x52e5418346801b 0x5ee3f786af0019 0x14541a18043097d 0x10e1788055001a) (w 0x10c3ec8a170889 0x2bbc1ae83510882 0x14540a5839d075e 0x345a585cb0396)) (q (w 0xbc4014826d02f6 0x2d2c01481cb0012 0x285c3ec400d8b96 0x10e1e583508053) (w 0xfda028c051040d 0xc2c404889f12e6 0x20820a5c4690aae 0xdb452b417b8726)))) (q (q (q (w 0x6541a841d3866e 0x171c006874b1522 0x271c01887c30892 0x7be31c80450f9e) (w 0x57a103c1e905a1 0x114164415f8c72 0x9b60228860848b 0x25c118415f82be)) (q (w 0x29ec0b640978062 0x32842d785b10bfa 0x25c03f853f16e6 0x57c0f787cf18be) (w 0x32b45488366812f 0x2a441228045012e 0x187c2fe829e812f 0x317c3e186390b8e))) (q (q (w 0x5b60af80451096 0x83c36a80ad00ed 0x2d4c1db85550086 0x9b404384950092) (w 0x5b414d82ab13da 0x18e40af809718be 0x21ac1bd404383de 0x10e02180451096)) (q (w 0x1264a58a330c39 0x22a203bc1410475 0x1e403940018002 0x10b4235826880e7) (w 0x248c1d94079877a 0x1d7a043c5050e7e 0x123204bc04f0e8e 0x1e5a0afc3990252))))))) (q (q (q (q (q (w 0xc720b6c04303ea 0x240c6823501fe 0x39c1a68241061e 0x2afa07fc0bb03c6) (w 0x6b43c141ef8176 0xbbc59a87ee835b 0xb9c3da87831856 0x1f3c05b87d917c2)) (q (w 0x8c61a78008841f 0x91611e80e90455 0x83e3e7820f0461 0x1d9a118c2ef0fdd) (w 0x26cc2f286eb13ae 0x14c61587830076 0x8c42fa80d901e2 0xec12385e48077))) (q (q (w 0x3c40298c2b0462 0x3643ec82ef0bea 0x1f0a01dc7cf041e 0x63411d420f885a) (w 0x110c01d42318166 0xbea134c78304e6 0x12dc2a0801d01fe 0x126c2eb88830ffa)) (q (w 0x135437587670492 0x2200ec4f90fda 0x86c111426d96b6 0x256c00482490156) (w 0x7402e805504da 0x9b446e401d8f06 0x88e00e801b00aa 0x86c1e882850639)))) (q (q (q (w 0x126c2eb88830012 0x88c37587670492 0x9a426a801d0036 0x7630187830f9e) (w 0x13e427e80390f25 0x5fa111c78317ce 0x36c1d882c1057a 0x88c02e80550f46)) (q (w 0x7601d87cf003a 0xefc12c852714b9 0xe3c2b480b70176 0x36c160803901de) (w 0x1f3c19385dd0bb6 0x51e11c814680bb 0x1e8c0bfc27317a9 0x1e0c01d805d0447))) (q (q (w 0x2645f3401d803a 0x7601d801d0f06 0x36c160831112b9 0x1fc4074823d0f9e) (w 0x31843d1405d803a 0xa9202ec78300ba 0x53414a40998c6e 0x2ec0f780a0829b)) (q (w 0x1b0c0f987668143 0xf5402e84d50dd6 0x3a4050823d0f06 0x763e7801d0fe2) (w 0x177c26a837f0e0d 0x76c043870680bb 0x17602e82390bbe 0x148c44b83710221))))) (q (q (q (w 0x1f8a050c40700ca 0x4463da8629178a 0x1f3c05088970a2e 0x7ce01d801d0c9e) (w 0x2840f981430221 0xec00e87cf0c9e 0x7cc04c87f083e7 0x193c050811083e7)) (q (w 0x14c00480ab054e 0x1f3c00e81f300b6 0x26604c87f10076 0x1d42050c20f0fe1) (w 0x172088c7a5085e 0xf5432785dd1596 0xec3e7801d0132 0x1760ef87ee803b))) (q (q (w 0x174c3e180cb0fc5 0x1743da87ef0c9e 0x1fb43e7803b003a 0x2662e986f280bb) (w 0x1f3c00e805d0fde 0x1fc432a87ee80bb 0x1763e7801d00ba 0x1743f785d30721)) (w 0x2ec01d0f9e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3300651858977553315308365106397390274931343364),(3,116558702633013),(5,761165517469425716),(6,15369674953),(7,2535581006341135292624876180389956),(8,316950433158348394484891820073),(9,3984960646211910934569),(11,1351764),(12,123709488275657),(14,8120877108),(16,2040039),(17,114852675792881974465962013),(18,309519165702374335941498544157),(20,138553498542201),(21,15099961385),(22,10846928735012546469897),(23,3407754329556868465531354092052521),(24,16979255381),(25,107598382910852910686052425),(27,136905372770529),(28,824225259779063860),(29,6443155508),(30,8486502177489556930719),(31,255046176605932330365764313108),(33,16980385847),(34,16980386007),(36,5192923331761572853442764531343492),(39,954848891298914397),(40,932355636938809479),(43,123703179010133),(46,11342102580),(53,5760432131980570209328342092644369),(54,1157518019946799189),(55,95117487751301),(57,68009715008010672422314116),(59,846769648611401780),(60,316950432567980517737732759572),(61,140748159852596),(62,139102516093015),(63,9335079439123485098071),(64,16711868540),(65,927846536733384838),(67,1040457419548074036),(68,38690238400128653156081744),(69,1153045214095073481),(70,136905372197021),(71,118207299068036),(72,106389051217826614903824401),(73,16980295809),(74,4722929479556069236765),(75,1135023664799686749),(76,136904567349417),(77,116010960257179),(78,8560329707622524969126),(80,138552692973661),(82,17282012708762051217952512947041632273),(83,8043748794523538677812),(84,10537320595),(85,10000425012),(87,959376683135295540),(88,10537279621),(89,10537312308),(91,10000310324),(93,14295408692),(94,1153045214095016095),(95,9187469457734642073652),(96,7822122130718134927413),(100,14429691956),(101,609131483703406362285637804105),(110,118209782268051),(111,13135117733751096377397),(112,1121499673254854708),(113,87421107707956),(115,118211795779636),(116,16980090932),(117,995397782834733202),(122,74357793388417197140197542),(123,2474681780119004701627357191184404),(124,1139543212245459132),(126,16712081577),(127,968391026866683956),(129,114852675792884723244965917),(131,279805582112943788293202976836),(133,13490184244),(135,120956816408628),(136,7822320292946741272648),(138,16712114228),(139,9445854454415415705652),(140,1085491218744918152),(142,8560302679977648242821),(143,932349587141902486),(144,792726454156722281),(150,136904298537032),(151,100059383767081),(153,93997782959226897801060393),(155,140748831056029),(156,139104932995241),(157,16979599447),(160,92919806599220),(161,125905424130100),(163,11610923060),(164,1099004215106576436),(165,124825760307802113252712527),(166,125906698936372),(167,1121520016971964612),(168,1108009218089869462),(170,12544348973408069525572),(171,1026915284114505781),(173,1072087508158732360147104243748),(174,2596457948433190047622982770532388),(175,106390195001530327400423441),(179,99136086609449551411879953),(180,9445854497302543663272),(182,139103322161238),(184,16980041840),(187,9445872504553489522901),(188,1745061),(189,871548477895330360180477698121),(190,1531271707766267924),(191,563016480384802857),(192,70126183859670450447646854),(194,31133566511758590756855849),(195,114852675792889670577594397),(196,2089338279360887753965761592606728),(197,8560320682279919001733),(198,12684861492),(199,125906363392052),(200,12685000756),(201,77380144830938617283666056),(202,77380587606847829990662357),(204,13489324060),(205,1153054010859233485),(207,8892371098751414640836),(208,14295490696),(214,1044931881580167208),(215,283760314716356638),(218,574474002144062851230515363892),(220,4990047236197707014387438311473288),(221,9445872513899338104991),(222,66527433515093),(223,1032480683002335197782448947245),(224,8892393620049025999012),(225,9445818460806795747517),(226,1153058408100069428),(227,13134644792563942072388),(229,1098995421161267333),(230,106390195001530327400898639),(232,123707339964488),(233,4787225613019065034864830428250252),(235,111225898279992691584786471),(236,1153058408905646225),(237,1080990367828877417),(238,7261379967809664439706084396597321),(240,2231322579063310801896093310566414),(241,14429708436),(242,8322211925),(243,8892402627247341117606),(244,105015575683230),(245,17181302951),(246,1098981673104728116),(247,14295294004),(248,131957436039359),(250,16980385975),(251,9076811512392583839894),(253,911162558709700142109169147945),(254,911162559152462519629991223337),(256,4132331908230449299472),(259,9445579742536606785694),(260,1121500773102043188),(264,90717830316119),(267,1121528809709158545),(269,12013690932),(270,1026930674324136021),(272,7160000106232279956038904447574071),(273,819723859779133481),(274,51180470761051022679028470000407453737),(275,12282388532),(276,12550823988),(277,1098981675118002228),(280,11007139892),(281,14020102025497415475260),(282,12685107252),(284,12684992564),(285,103365100077108),(286,16980549684),(288,16443416628),(289,103915862663220),(290,139100167503924),(291,1117024662406365289),(292,16443547700),(293,9298010295745312423989),(294,1044930232648269876),(295,1121496923536261172),(296,8560329705974398378119),(297,140753663008820),(299,1040457422434017446),(303,1153054010859249871),(304,66528037609569),(305,131951059410985),(306,104465886920854),(307,103363288014900),(310,1040449724912550020),(316,140752589643984),(318,134152365056052),(319,968374536339767428),(320,1153024869102944308),(321,130306960736462),(323,2596428234849711257023324615229513),(324,255046176163273525740431646761),(327,14020102025497213886493),(328,140750240227380),(330,103365099954228),(331,1135011021691519029),(332,140748159950993),(334,1080966726785761424),(336,9003038032051945406516),(337,7896012694752540540980),(342,122060220711091),(343,1112515015532159109),(347,959382182840803380),(348,1044962119425269812),(349,92362802389045),(351,1531277205459083284),(353,1099002018432000148),(355,123709286195287),(356,123709421158521),(357,139100503048244),(369,959377232824000564),(370,1121500773101920308),(371,13489971252),(372,255041944922841821394422276118),(373,1153058404811571252),(374,1121528813467394198),(377,70126183859674299409703076),(380,309519165776233371479642120221),(384,1031427680103465012),(385,1121499673254731828),(388,117110270566545),(390,136905372393629),(396,8560329705973458854023),(402,140754200223796),(404,1121522214451355812),(405,21270183488804078437557643516723036198),(407,3481957),(408,117109935079476),(410,1031424931324395572),(412,74357535124984168784773257),(420,224306412503116),(423,14429610036),(425,9731874868),(426,14020102025499227299909),(427,1153054008241651871),(429,135802303840308),(433,1026941672595103796),(434,900801843922632732),(437,125906028044340),(441,1080990369707925609),(442,626471413245770012429454573768),(444,8855446084306689687696),(451,117110606282804),(452,136904768675892),(454,73752887513523093794488372),(461,117111478427700),(464,1153045214363558047),(466,13171245515396144726036),(468,140752589668557),(470,136904298651700),(474,9002835359620735737908),(480,136904298897532),(483,117107183362100),(486,117110270623796),(490,14430052404),(492,136905372450868),(495,8855464076709060223028),(497,139104395599924),(503,1040449725517078711),(506,1153054010859307221),(508,316941969976585269989035212822),(509,860291444891828382),(510,103371053495136415402999830),(511,13490167941),(513,136901815328820),(516,125907571646516),(517,1013428127551529110),(520,139104932986932),(523,4612240023311276949550),(524,108202661339699891323461673),(525,14429905031),(526,139104396026033),(531,10067525766),(532,77380144848956866030076110),(539,1121500773102117011),(542,7707625168553632337382071972773917),(543,1153045214564933789),(549,136904298799161),(550,855784544581861513),(556,943343559232885840658659852310),(558,1135030266232471708),(561,136905574195383),(567,3505286745255513260062),(572,1013432526336262303),(579,16980582646),(590,140753662894237),(591,633901773564598946642567602352),(592,140754200338601),(597,2596428234849711225487678171766806),(600,255041945254959779763485745174),(602,1062977070777794724),(605,92918531563652),(607,132504641413286),(612,122060220809399),(620,1035953272043544681),(622,633898146602654646517913485486),(628,8560320688878868045960),(662,5030631864864080937448332884230327),(665,123160269267102),(666,34714655894244824632004290148389011606706175033388),(670,110514274541704),(676,136905708413157),(694,85767611654165),(696,86871888371745),(699,1228933),(703,860288146155643045),(704,14430052535),(707,1098995421160743045),(716,316950432383504056055675256852),(755,108203030288100962368938063),(757,139104664338552),(760,1085481869137510536),(761,17181909224),(765,138554572284025),(768,104465417224349),(791,1139543212379906212),(792,11437445230550093045801),(803,3481897),(805,140754200207543),(807,14295572532),(809,126035239624311246548402236),(810,16980582615),(813,3547445),(814,140750106255527),(817,3416349),(820,3547421),(821,108203030288100962167349295),(822,8855464099249048592480),(828,3547433),(830,217707194990636),(831,8486529153998753538089),(833,224854020571180),(835,100617059377302),(837,1153045213960839369),(841,2089338279360887753966861708214294),(842,117106310848599),(846,3547447),(851,117658348167263),(852,127005875339414),(855,16712081609),(856,3481929),(857,3514697),(861,217709342736460),(862,70376864800821),(863,1787976884513071108),(866,140753663131807),(870,105015844151461),(875,3481959),(876,13490266260),(882,3514721),(883,940937193274485747354362814537),(887,267426182051991750787713015844),(888,90719508308102),(889,136905708314793),(890,138547123134577),(895,106390195001530327400439825),(897,16712007905),(899,1080989268317249641),(901,1085493419378811013),(904,1040435979809603759),(905,3481969),(906,118210990153864),(908,136904567087273),(917,576527279736676405),(924,711654512695975969),(935,131954818097257),(941,8855464061865653248028),(948,9445818463007429484711),(954,316950432567971507787887018013),(959,126457259958377),(960,16711024712),(962,13490184327),(963,110511590137988),(966,8855473075661977608277),(967,140745004990492),(982,37782068178775651660480541),(1017,12618036868861838114889),(1018,12618036870511105556559),(1024,140750106345637),(1027,3416421),(1028,3383639),(1029,3383607),(1030,3416445),(1031,316950432973853927203907534880),(1035,10671546500),(1036,12617964806318856790047),(1039,13490167862),(1041,12819202207),(1044,140749300940957),(1045,12282224776),(1046,125355601207437),(1053,36572293687334791633207316),(1054,140754200109225),(1056,3416405),(1057,10671521924),(1058,15200554017583746646048),(1062,110511590187156),(1070,12483698857),(1072,16980295892),(1074,16712130646),(1075,9445872508951536042172),(1077,9999908916),(1078,3320765255823988736044),(1079,140754200461527),(1080,140754200461495),(1081,1121531563521679529),(1086,12282036356),(1091,9933308036),(1095,100617327526020),(1098,3514709),(1099,1085495064887853192),(1102,53332555784277),(1103,3383655),(1104,15237474523479968129046),(1105,116010759012502),(1109,860291444891771038),(1115,140753663148201),(1116,14429642884),(1119,100615448477828),(1120,12282159236),(1123,140754468339869),(1126,14295408774),(1127,1212425),(1129,136905708339413),(1131,10537312390),(1132,10537205893),(1133,13490380957),(1135,34156250045217882449068076),(1139,222852783929084819268595425286),(1143,2596457943597154687253586328682518),(1144,316950433490362761267774980128),(1147,136905372770487),(1154,12544222866021097578525),(1157,107599010140683813456879657),(1160,127008694263967),(1161,2109568691251538389299769932824584),(1162,140749300818077),(1163,106390195001530327534657553),(1165,963878634367729797),(1168,130870057148278909912268808),(1171,99136086609449551411879944),(1173,9127903364),(1174,114852675792889672457035868),(1177,68727597834341),(1181,17249017952),(1186,136904834842696),(1199,139102516822173),(1200,17249017968),(1203,126459139006569),(1205,125357748035653),(1207,1026918033095172228),(1215,12544348966810663755796),(1216,140754200477909),(1218,13208332683068834390054),(1221,12819292332),(1223,136905574064343),(1226,1040455223679312073),(1227,1108003719121903763),(1230,3468402264857574031380),(1232,131956697145449),(1234,8855464076159304409142),(1238,124825428261900238379884582),(1240,125357748330601),(1241,1368199),(1243,31133234447846165530722324),(1248,45640750134110435691536404),(1254,1026930674324349033),(1261,17180385341),(1264,9335083949870810767524),(1265,140749300924575),(1267,136904768676053),(1270,16980091054),(1274,16577634437),(1278,42540427933790804778730348264128422098),(1288,8560302672830822645896),(1293,12818235422),(1296,1139527817807634633),(1308,11879186448),(1312,255046175978743031858834210824),(1313,8560329699926614810760),(1315,73752887671172173986431108),(1316,122060220211335),(1322,31133566520768538924982345),(1326,70126110207819738898301060),(1331,316941969976585268889523585044),(1334,1026935627428962436),(1339,107599010100150317097787465),(1355,14429905044),(1363,100063679152181),(1364,128104447385748),(1369,9187514494832574906515),(1374,140754468339879),(1375,1212551),(1376,1613957),(1400,77380144848956865694474416),(1404,13134590746619634556964),(1408,11342684293),(1412,316941969902775772945469136925),(1418,162184005533772),(1432,1044931881915957383),(1433,103365905580191),(1434,66525352886313),(1438,11363464596172743024660),(1439,1031448024156020871),(1442,66527231926313),(1443,1153049059701104804),(1444,1044928033289470087),(1447,140750106206353),(1462,8892375602350102446216),(1464,13490380935),(1473,136904768659639),(1475,136904567234743),(1478,13490266262),(1480,131957436039345),(1483,1040435979809603750),(1485,125359158239381),(1489,123709689569481),(1492,140754468282527),(1493,135803981824147),(1495,1107986125593895081),(1515,66527433252917),(1516,1121530461124223145),(1519,1103508366972870824),(1523,68727597760609),(1529,11342626951),(1531,66525352861737),(1539,1783478785128718412),(1546,963883583378350217),(1548,1108003718115508390),(1549,1204360),(1551,136904567349449),(1553,14295302277),(1557,15100870713),(1558,14429905032),(1561,118210252169382),(1565,14295474326),(1567,10067517575),(1571,13208422760010325221414),(1572,936859235224002702),(1586,837765749301084295),(1589,1107986125593870468),(1602,132506252140701),(1605,140749770662045),(1609,136346421878869),(1612,74357830281905344559308966),(1615,12618009843415648755743),(1619,11342700679),(1622,136905372737705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1b3200ec01d0fdd 0x77e16b82d30452 0x7b20f9c23106d6 0x7bc07f41ed8156) (w 0x13d416f80a481ff 0xd3c1a9808e814b 0x1ce453387c2811f 0xa7404d41ef812e)) (q (w 0x208c053811b1666 0xf3c232814903de 0xce452485b90776 0x2afc078809f006a) (w 0xd3c294800901b2 0xd607f80c907aa 0x38407785b90671 0x26e1c485d30042))) (q (q (w 0xe2432a85d30069 0x18f43128021022a 0xcfa01ac08f064a 0x29e200853306f2) (w 0x29c156841f03a5 0x14a42a6882d01f6 0x26c2d985b90452 0xc0c0a6829504ce)) (q (w 0x1404780210712 0x117405b81e3028e 0x32432a8ac101ce 0xab2047c3250c7a) (w 0x15441a585330646 0x14a42db82430972 0x78c04783d504fa 0xc05b81471582)))) (q (q (q (w 0xe2408a863d006a 0x740108655064a 0xec23f87cf00ba 0x760de87c28007) (w 0xd6421826701e5 0xee2cf85b30455 0x1763dc89330f79 0x2c243f689330ed9)) (q (w 0x19b43ad89a5012e 0x1741de81bd07be 0x434075836280bb 0xc0f28016811f) (w 0x18ac58440978476 0x1d8444e809b877a 0x1e8c00b87d90ee2 0x25c11d80030fda))) (q (q (w 0x89c07087ee814f 0xa8440040a7814e 0x8ec02e82410c9e 0x29c2ee86430052) (w 0x17600180970c06 0xc043c184f90421 0xc05387ed00ba 0x2d3c038405d8476)) (q (w 0x43400f882d06d2 0x200414081b3021e 0x221a00fc23b03e6 0x23a038c40300ee) (w 0x221a047c23b105a 0x8a4038808f029a 0x7c32180e10806 0xc400b401f80ba))))) (q (q (q (q (w 0x7e11d8003003e 0xc02ec2c70fdd 0x54c0f482ce80e3 0x8ac066824912de) (w 0x3b400d82a30012 0xc1f98abf01e6 0xe1c038408f8476 0x14c079409781c2)) (q (w 0x1dc04b821b0012 0x7e01a801f011e 0x1de55f86f101e5 0x9243f7821d002d) (w 0xc55f800903da 0x77a00dc23b0036 0x3ca047c0e10c7a 0x7c11d808f0036))) (q (q (w 0x23e25887e68037 0x5c3b880c7077a 0xe0c04140a78f46 0xb3c1a08c490082) (w 0xb641c580ed00c6 0x55424187491472 0xfe442086dd024e 0xef426a86cf1012)) (q (w 0xa40de80c7193e 0x1e8c00b8771113a 0xfcc3ec86a70fde 0xd400185690476) (w 0x180c00f801b0d5e 0x32601c87ee8083 0x1abc19385690082 0x1f0a020c01f0036)))) (q (q (q (w 0x197425f8049056e 0xb442dc8229058a 0x18dc1f182cb048a 0x1043f881e5047a) (w 0xec001801b006a 0x25a00dc01f0476 0x6c32088010452 0x1c200dc23b003e)) (q (w 0x2afc173800905c6 0x18fc08b401f8db2 0x1b640798063003e 0xacc01080a6803f) (w 0xbac08b807b0522 0x7c00187b50c7e 0xcc43e140358f06 0x15c3f7403b802e))) (q (q (w 0xfcc151803b0083 0x3b455f80350006 0x104001404981c6 0xf1c55f80668083) (w 0xd402e406781e6 0x7c02480670006 0x2bc1e384ba806b 0xc31f805d01e6)) (q (w 0xbaa024c035003e 0x1f0a02ec7031552 0x6744f180e5015e 0x642038c23907e6) (w 0xa8c01d4097968e 0xb54411800307e6 0x3b403880970346 0x8e40018abf01e6)))))) (q (q (q (q (q (w 0xd4024805d0082 0x211200fc01b003e 0x1d0a01ac809072a 0x1ce43b587570246) (w 0x185c0e6843c8077 0x13e42ef40418866 0x3a43f887ef0c56 0x1f0c32781c50f06)) (q (w 0x13e40de40498fb2 0x1c600f87d880bb 0x19f423486bf07f1 0x105c29b82bf002a) (w 0x203c42086530bf2 0xe6409486df11e2 0x1e8c3b0874902be 0xef4038842d0c56))) (q (q (w 0x63414580030092 0x75400f80e90fe2 0x1dc200ac01b0322 0x1263d187611612) (w 0x1f641de842d0c56 0x29e0e287c2812f 0xe6c1238be70fdd 0x3a43f880a70f86)) (q (w 0x193c3e140a78ad2 0x1ec04b87d9014e 0x1fc40c68003002a 0x5600f801b01d2) (w 0x1fba030c06101e5 0x71404bc7a302fe 0x1f6403087830f86 0x7c00d80e90fe2)))) (q (q (q (w 0x840478780814f 0x31c58486290fde 0x1f643b08771085a 0x1843c183bd0f46) (w 0x1fb410c82d50566 0x6c07487f1031a 0xc0538015003e 0xd5c3f6406180f6)) (q (w 0x5400d82350472 0x10cc06388ee80f7 0x1a9c3d187610ee2 0x634145800307e6) (w 0x1f6407480290fe2 0x7c030807b0076 0x23e3f7801b031a 0x327a053c64f0389))) (q (q (w 0x1f0c3a48771006a 0xfcc353804f0f46 0x23c3c080a70fb2 0x54030807b0076) (w 0x3a43f8818d0006 0xcc200ac01f0036 0x2afc07682a3002e 0xd600183f307a6)) (q (w 0x13c3e183bd0091 0x3a43f8818d006a 0x1c400d80150c4a 0x2fc02740358006) (w 0x38c033403b8842 0x482024c0350216 0x205c005805b0282 0xc32780ed0f86))))) (q (q (q (q (w 0xd400d8015059a 0x1fc404b878280c3 0x19e030801b01d2 0x1c607682e70f0d) (w 0x301c39386bf1141 0x88416d82e10082 0x1ed41c9832b020e 0x5841de81d500e2)) (q (w 0x1d843e187ed0322 0xec02487e70f46 0x1e0c03380210c7a 0x634145800300c2) (w 0x5431280e90fe2 0x7c3ec80350036 0x5403b824e802b 0x31aa002c0050fde))) (q (q (w 0x8e4002838d0b3a 0x1600a82270036 0x1fbc10482e5117d 0x8e44c58005031e) (w 0x2302002c0150036 0x2ebc343859d076a 0x89c00d8191000a 0xc9c01c4005802a)) (q (w 0xf7c15c856909b2 0xc19a801d09aa 0x13f401c401b802a 0x1e0c3e181bd00ba) (w 0x5400180050036 0x140bc83cc800b 0x15c4354005802a 0x1aa00ac0050006)))) (q (q (q (w 0x15642ab825d13b6 0x1ccc22c869d0cd2 0xd6403488de8037 0x1b5c08483db188e) (w 0x1a5c34c86631082 0x17dc2fc860704b6 0x1b2a00ec4390b26 0x7e0be804d1242)) (q (w 0xa2c30b801d0c29 0x30c091835b0036 0x1bbc07887710256 0x251402a87850a62) (w 0x27c0ff801f0f6a 0x2dc0558009077a 0x10e431f81150bda 0x30ac0f280b30ec2))) (q (q (w 0x1354005878302c2 0xeb43d180030e06 0x1400a886b0fde 0x30fc4e087b48037) (w 0x10e400d874903b2 0x243f787610c7e 0x2ac05980b7013e 0x1400a886b03ca)) (q (w 0x6143f1401b8006 0xdc3c084390f06 0x1fbc3b087ed195a 0x5443581e50166) (w 0x5600d8003000a 0x1e8c3b8804f0135 0x1e143ec87c30ec2 0xc20887f116e2))))))) (q (q (q (q (q (q (w 0x15a400a80bb0166 0x1405b80ab0012 0x1fbc3c687c28037 0x1405d85690036) (w 0x32200dc003097a 0x1e043f7401d8f02 0x139c0de401f864e 0x6c3c18003003e)) (q (w 0x6e00280bb0f86 0x2a01ac86b0009 0xc01a801f12ce 0x7e00d8409097a) (w 0xa01bc4df0379 0x135c3f140398016 0x7c00d84090072 0x6e00280bb0f86))) (q (q (w 0x59c17282910e75 0x2c35f87831436 0x119c16d82e10d76 0x26dc03c814b0d62) (w 0x1b043638287020e 0xef415f804f0726 0x1f64270830703ca 0xd405d80b3013e)) (q (w 0x2ac00480150006 0x57a005c005016e 0x2c3da401f8dbe 0x18ac3ec400b8036) (w 0xc01a81e50016 0xa3c341400b802a 0xd243c181fd03f6 0x1b4389873105b6)))) (q (q (q (w 0x2254083846708d2 0xe4c14384e10d8e 0x1d8444e87b5057e 0x7941de86250fb2) (w 0x14059809f0016 0xc01a801b002a 0xf6412988228017 0x5600a87d88073)) (q (w 0x11ac3b880390fd9 0xafc36088090fe6 0xef4002809f002a 0x2c3c08003006a) (w 0x6f2005c00b12c2 0x12f400ac7ef0efe 0x2c001801b006a 0x50c0ba87da8017))) (q (q (w 0x2c10a88970356 0x6d4383401b80a6 0x243c1801b03b6 0x2dc19384f109fa) (w 0x135400280ab0176 0x210400f87448037 0x2cc4217897f0426 0x21c0ba87590fa2)) (q (w 0xef400280b3013e 0x9340f2862700ae 0xc02e878300a6 0x76c20487da803f) (w 0x1742758783003e 0x2ac05b80090fda 0xc26a800b000a 0xd600587e6803f))))) (q (q (q (q (w 0x79201cc175097d 0x178a01dc7830446 0xec3cc82730052 0x7401880390f06) (w 0xd400180570ad2 0x1e0a018c01b003e 0x3c4139803580a6 0x2c243b280d10bc6)) (q (w 0x1ea408887930c52 0x2ec059803106ca 0x740f283bd000a 0x15c00d801f0ad2) (w 0x2ac05b80090006 0xc64987ef000a 0xe00280bb0f86 0x2c00180210fcd))) (q (q (w 0x1e0c15d82e88007 0x322c0b44005843e 0x1d843d1830d0baa 0x286c01e400b8332) (w 0x119423586a700da 0x207c3da828709c2 0xef41f987e70f46 0x1d84010800b0c4a)) (q (w 0x2c31e87ed085a 0x2e005863f0fb2 0x1e0c48581310749 0xbe43da812d0896) (w 0x18fc43885bf0fc6 0x843ec87e70f46 0xc00580a30526 0x26dc06182ec8037)))) (q (q (q (w 0x1f643f387ed0f46 0x28c00d87810042 0x6e00584390006 0x136c0ee85390065) (w 0x1fcc47b84670fc6 0xcbc44f87810fda 0x1f9c3fa87a30d8e 0x241436088090042)) (q (w 0x6c1de80030016 0x1ed42708534803b 0xa3c29887e3170e 0x7431581030c2e) (w 0x227c39887e70f46 0x6c48286c1112a 0x8400582930872 0x15b2005c3bd0006))) (q (q (w 0x144db806d026e 0xb6c17086bb0d7e 0x119c23486a7020e 0xc14384e10726) (w 0x15b200dc3bd07e6 0x2a200ec09f109a 0x7e1ff8009102e 0x61c020858f0cd5)) (q (w 0x1cc400f87610526 0x210444a889f0dbe 0x1e1400e82bf0d82 0x1d2200ec0030c56) (w 0x27c09380f300c6 0x1dc4063899d07f2 0x7e1de83f30d4e 0x2e3437982af102d)))))) (q (q (q (q (q (w 0x138c26b87830fc6 0x6c3da801f003a 0x1f9c315842d0016 0xe2c048401b8042) (w 0xb5c10b81c30e92 0x15b441481eb116e 0x26dc36e8513042a 0x31c40487e3000a)) (q (w 0x1a9c3b887f314aa 0x1f9c1de83f30006 0xbca00ec63d0042 0x148410a823f0256) (w 0x1eb436582bb0cb6 0x15b41458297120a 0x7404686c50ec2 0x6c3c087ed0c7a))) (q (q (w 0xef43018021085a 0xc005821f04aa 0x1fb401287e28037 0xaec3da8cad0942) (w 0x87c1de87ad0896 0x1f6431f80030016 0xbc3c1401d8036 0x843f3812d128a)) (q (w 0x1340b08912803f 0x1d243c182bb072e 0xa6409b87ed03f2 0xca012c49d122a) (w 0x201c3f687e30a62 0x143678cad0942 0x943b880c71032 0x7c183801d0ec2)))) (q (q (q (w 0x1f9c381863f09aa 0x2c01080030fb2 0x14f41a1400b8036 0x8dc1ed876105b2) (w 0x24b430b85910526 0x1bdc19788950e5e 0x10b4298812b15f2 0x168c3ec87e30372)) (q (w 0x19443986250fce 0xc0108525107a 0x2c3e780990ba6 0xc15d812d0f6a) (w 0x1d8200dc2550f02 0x4ac0ae82930e2a 0x1f9c2d187e30372 0x20f403288730c4a))) (q (q (w 0xc04c87b50a4a 0x2c3e785d30042 0x6e00d82550f02 0x1f9c3f1862b0021) (w 0x840018c1f0fb2 0x1e043da800b0f9e 0x306a008c01b0f06 0x19fa00dc0cf0672)) (q (w 0x16fc3c189450a62 0x444c78703025a 0x2c3e780030042 0x16043d140118f02) (w 0x2c3e780110f6a 0x106c55984268023 0x8cc237401d81b6 0x1bfc0fd81af060a))))) (q (q (q (q (w 0x1b9c318816702f6 0x202c35986e50e2e 0x19e4420880d037e 0x65c33986710cee) (w 0x1e8c097821f02c2 0x13841c9862b085a 0x8400e401f809a 0x1e0c131801e803b)) (q (w 0x32c2b487e30132 0x1d243f387cf0ba6 0x1f3c0108003003a 0x7600883270016) (w 0x1e0c3f181310149 0xc3f680fd0a92 0x4400587cf0ba6 0x763a4801d085a))) (q (q (w 0x1f8c15981330c61 0x152416a878f0f06 0x1fb451c863d01fa 0x174c01080030fce) (w 0x7e042800b0f9e 0x2acc2bb8c3f0011 0x2c445c40258042 0x2c3e78761004a)) (q (w 0xbe00e8011064e 0x1d8c3b680990575 0xe4c3ba8095024a 0x3542e980cb0c56) (w 0xc9c01287ed01b6 0x1f3c00e802f0022 0x20a012c0030016 0x16403785f106fa)))) (q (q (q (w 0x6dc0e780090aee 0xa5c13d80318036 0x17cc16b82d50b46 0x9431e821910de) (w 0x740178105000e 0x180c1e980210006 0x7600587cf0ba6 0xa5c13d80070061)) (q (w 0xb5c16a81050b46 0x86400f886f0be6 0x8400185690c7a 0x1f3c2e9860307a6) (w 0x22e45f940078016 0x6c3b08b010012 0x1f9c3f687e305f2 0x168c2f980210006))) (q (q (w 0x174c0b4886f0b7e 0x2c3e7801d1276 0x290200dc011064e 0x1d243d18131009a) (w 0x1f9c3f1896b025e 0x3f4003878317be 0x24ec43785bf0036 0x1f3c0018021003a)) (q (w 0x1e00883270016 0x1c0f280810f9d 0x208c080811e800f 0x3b4154829b015a) (w 0x30c06387710376 0x1ed44f08351000a 0x169c0038003002e 0x121c2d5895f0b52)))))))) (q (q (q (q (q (q (q (w 0x2043e7807f02ee 0x1f9c3f886330be6 0x27f430d400b8042 0x6e48d82fc8023) (w 0x18642a7820b040d 0x27b40ab8c64803b 0x7430e82a90536 0x6c1f680b9119a)) (q (w 0x2ea4250801108a6 0x17742f580030272 0x169c319864b0102 0x6e3f884870b56) (w 0x192c00d800b0f45 0x1e8a005c7f10c66 0x6e3f886330c96 0x1ba432d82251289))) (q (q (w 0xcfc39c838b0912 0x1e1418980510d4e 0xc5d5800900aa 0x17cc4af87cf0276) (w 0x28841a883270396 0x340088421032a 0x121c2d385ab0d5e 0x6c04085dd0bd6)) (q (w 0x18cc005883d0f06 0x201c06f401d8fe2 0x3bc061825b0d2e 0x7416c8b9b0676) (w 0x3400885f30042 0x121c2d385ab0d5e 0x87c04085dd0bd6 0x6c0b080030576)))) (q (q (q (w 0x18cc005883d0f06 0x1f9c1e087d90fe2 0x1c3e1400b8042 0x2005c00b0023) (w 0xa3433c815b0402 0x1c14062804b009a 0x106434981890512 0x58426d821f060e)) (q (w 0x6009853b0262 0x1e4a009c09f1679 0xb0a00dc79b001a 0x43f1401d816a) (w 0x1e8c3c182bb0a26 0x18f423180fd0be6 0x2c00187810fda 0x442e080210fce))) (q (q (w 0xa4c00980ec8003 0x96c0618c3b0ec2 0xc10f82bb02c2 0x4401087e70016) (w 0x4e3c1868f0d32 0x34c41584370899 0x7e3d187711436 0x122c3a483090ae1)) (q (w 0x7c089846b122e 0x192c312893b0726 0x9600080110f46 0x15440d8820b05e5) (w 0xca42d482f70966 0x954009851b0de6 0x8400687b5004a 0x170400b800b0c06))))) (q (q (q (q (w 0x42b480070022 0x8c3b0402f8dc6 0xfb41f380b50842 0x18942d5800f05b2) (w 0x1c0c2f988d30fb2 0x14c424b872f0006 0xbc3f184d70016 0x843f383070002)) (q (w 0x782011c0110b82 0x15640b282b500ea 0x1cc0fc874900d6 0xd443b881a506de) (w 0x53c2238ca71366 0x14c30b862b0fb2 0x10843b080090526 0xf9c04f80b50172))) (q (q (w 0x5c0018bab07da 0x125c333872f000e 0x1f8c26b800b0a62 0x170401087e7005e) (w 0xc62d580010022 0x291c53683e50929 0x16ac00885c113ea 0xcc00787d88067)) (q (w 0x2c2f4803105b2 0xbc3f184d7092e 0x1f9c18383270002 0x185a007c0230042) (w 0xff2011c2930866 0x30ec58080c3102e 0x189449d80230ec2 0xc183800f1302)))) (q (q (q (w 0x1cbc1f980210fce 0xbc3f185310da2 0x3e00580010022 0x14940328b490301) (w 0x95400780318f6a 0x3e00380170042 0x1e8c0128bd90f69 0x1b8c00885c1001e)) (q (w 0x236c0118760801f 0x192c3da86251276 0x3c00987a3004a 0x1b8c01787e30a62) (w 0x4400580030e5e 0xd54473400f8002 0x16441e283c302c6 0x26b4196814b124e))) (q (q (w 0x203440483930fe6 0x1b74312893b0d4e 0x9432581130dbe 0x1ac41f987a3003e) (w 0x343da830709c6 0xc005890b0fc6 0x1f9c000800f065e 0x98a009c0110042)) (q (w 0x2b40cb8009187e 0x3c42bb80ed008e 0x138c00786470ad2 0x58400182bb0002) (w 0x4401087e70026 0x30c002401f8f06 0x1f8c00687b5003e 0x2c01087e71216)))))) (q (q (q (q (q (w 0x4007832f0006 0x163c180130022 0x48c43685f701ed 0x84c42e874904ee) (w 0x241498053034a 0x2d405c84210ec2 0x2eac1f683e7013e 0x128c16c8159026a)) (q (w 0x26142f38a770cd6 0x1f8c24b8531038e 0x2c4c084a10b56 0xcbc00380170006) (w 0x1384002800f0dae 0x170401087e70002 0x2d446740138022 0x12ac1c985710666))) (q (q (w 0x138400986251276 0x401087e7060e 0x1dc4063800f0d62 0x8412a80310022) (w 0x1e0028007002e 0x2240eb8b150059 0x179c16e83070666 0xe4c29881c7130a)) (q (w 0x189449d87e30f6a 0x192c38c8bd909aa 0x1f9c00587a31706 0x400885c10042) (w 0x1c4c36b832f0d62 0x60028183001e 0x3b2005c1a10021 0x2440b800f815a)))) (q (q (q (w 0x1c005805300b6 0x600880050002 0xf2419c85871171 0x1e45c80f0800b) (w 0x21944f380051845 0x442e080010f9e 0x279c00280070042 0x170400087cf10ca)) (q (w 0x63f780210022 0x1e0a002c1a90f05 0x17141ba40078a46 0x46137803e8017) (w 0x1e0a009c0210a59 0x8343c1401f8416 0x8e09e87828043 0x1e0a012c2030f05))) (q (q (w 0x14143c1402d842a 0xc628e8782805f 0x1e0a019c50b0f05 0x8143c140398a22) (w 0xf603287828077 0x1e0a01fc05b0f05 0x5bc3c1404182d6 0x1260ba8782808f)) (q (w 0x1e0a025c1730f05 0x5143c1404d827e 0x14602f8782809f 0x1e0a029c1a70f05) (w 0x6ac3c14055834a 0x133a02dc02d00b3 0xf41a1405d8096 0x1864c5860080bf))))) (q (q (q (q (w 0x172031c27b0495 0xfc13f405d8bb2 0x19e01e800480cb 0x262a034c3af1485) (w 0x1ae0028b970046 0x6da036c5db1831 0x308a010c0210076 0x334007403b807e)) (q (w 0x21f401a8008801f 0x1c6027805280df 0x1caa039c03d0359 0x8b403540758c4e) (w 0x7c0128157036e 0xe40258059000a 0xfbc02588a280d7 0x8b4010407781b6))) (q (q (w 0x192010c06d00b2 0x15fc02c40658096 0x16203cc26504d6 0x27203dc04b0066) (w 0x1203fc04b005e 0xb4463407980f2 0x20e0e481568103 0x1ca042c2a905ad)) (q (w 0x2f5c41d89b10256 0x14c01f815680e7 0x1ce039815900b2 0x127c43380f90015) (w 0x26c42f2400b8a7e 0x27b42b0804703ce 0x2c03982b305a2 0xcc04083d30ada)))) (q (q (q (w 0x21400187a304e2 0x2af40294073805a 0x206019802d002e 0x1cc03d803500c9) (w 0x2f5a039c02d0102 0x1da426e407b8efe 0x1645eb89670a7e 0xc03d8007007a)) (q (w 0x1cc0b887a3005a 0x18bc006807a80e7 0x5c3e18b450fc6 0xa040c0030f46) (w 0x10740054085954e 0x139c27987e70fc6 0x2041e9808509aa 0x18b4014809300e6))) (q (q (w 0x18b40b886250fb2 0x3262005c0290fb2 0x1fb2014c033008e 0x2e3ec862d0016) (w 0x2c02181f50f45 0x2a023c5fb0087 0x10fc12540818592 0x2f413d835103d2)) (q (w 0x189416b825f0752 0xb404080430016 0x1ec3d14085808e 0x265c060407b8006) (w 0x97c54b85770646 0x176c31280db0836 0x2c0238c850102 0xec037408780f6))))))) (q (q (q (q (q (q (w 0x1ed45fb800f801e 0x1be001808700f6 0x11c41e784c90109 0xb540e183ab06a2) (w 0x1894019802d05ae 0x20403780470016 0x2161d0847880f7 0x97c03d802b1669)) (q (w 0x1ed402386250102 0x22ac16a402b8016 0xb416b800f00a6 0xfd40cd80850066) (w 0xf4c00b8bf700a7 0x11c00586250056 0x702015c06f0f6a 0xa023c04d0a86))) (q (q (w 0x10ec5d1402b8056 0x1252037c4930922 0x1ee04582790506 0x1bc13c838506a1) (w 0x2bc403d80810d16 0x1894003802d0b16 0x2c02185fb075e 0x443f3406f8056)) (q (w 0x10a428a856d0fc6 0xd442278361033e 0x22c03d8279092a 0xebc31280810f86) (w 0x1bd40e887a30bf6 0xac193800b0086 0x2d143f1401180de 0x1e8c0378011001a)))) (q (q (q (w 0x10c00586f503a2 0x2e001802b064e 0x4601a803f0011 0x2c2ef402b845e) (w 0xf40c98118807f 0x19403c4007800e 0x126c128804b01b6 0xbd41364043805e)) (q (w 0x12418a803900be 0x2c35e404984ae 0xc402781ac80bf 0xe14269405180a2) (w 0x1b445185b7081a 0xc6c2eb80db0096 0x8406e801080df 0x1ca010c0330096))) (q (q (w 0x1340d640738c6e 0x26c42eb8042809b 0x17c01f877f0f46 0x245c88070807f) (w 0x94406e84cb0636 0x176c24d804b00ba 0xd446b405d805e 0x1c620581f6806b)) (q (w 0x14425a818b0aa1 0xc4026407b8062 0x3c401a80ec809b 0x22e400888d8806b) (w 0x223a01ac035019e 0xaf4012871100a2 0xe424d831901ea 0x132a012c5d90096))))) (q (q (q (q (w 0xbe24d804b005e 0x12c135802b00f1 0x1ea015c5d90066 0xc417a804f1422) (w 0x1e32080068063 0xb22017c5d9005d 0x1f3a027c3f30d2a 0x2e8c52140518042)) (q (w 0x13c43e2407b932a 0x438380210f4e 0x23040138b6c8043 0x19c03c87d90f92) (w 0x12c010803d00ee 0x1f92010c4d50bb2 0x843e984d9000e 0x1c2c19040078002))) (q (q (w 0x1f2401588c101ae 0x1fc02183810fb2 0x1c3f385d9005e 0xdcc03b87c4800f) (w 0x42758569139a 0xf45c880588043 0x1fc02183810f4e 0x9e2ec804b005e)) (q (w 0x5440388ba309d1 0x76c06d85db007a 0x8401387d30f8e 0x4003856909ee) (w 0x1a43ec400789aa 0x8601e84d50f9e 0x265400c811d14b9 0x843e487d5062a)))) (q (q (q (w 0x44d884d5007a 0x18c16b40198fce 0xb4320801d05aa 0xb2400ec5cb008e) (w 0x43ec87c902da 0xfec16b40218032 0x2444016864105aa 0x1fb42eb849b0052)) (q (w 0x1c01080190fb2 0xf403d40078fce 0x13544e6866d0f8a 0x6600084eb0ad2) (w 0x1f643d3800d0591 0x1c00c800109ee 0x84024874e8043 0x400385690032))) (q (q (w 0x114018892a8033 0x1f6c0ed803d167e 0x13ac00c87d30f8e 0x1e00080070ad2) (w 0xec16b808300a5 0x30b200cc02d0c82 0x1e8a010c41b00ca 0x2c3f380210e56)) (q (w 0x1e00087cf000e 0x15418f80230011 0x7c4008801f0026 0x30cc06e86a90b6e) (w 0x36c03b806f00da 0x4400240098096 0x12c0158017019a 0x1f0a002c7a30066)))))) (q (q (q (q (w 0x1f640008057001e 0x1f0a008c7a3000e 0x4e00080570032 0x13a00cc9a10001) (w 0x400c87ed00ea 0x1f6400880130fb2 0x1d3c2ef4011800e 0x2c03e800d003a)) (q (w 0x4400080070fb2 0x1c3ec80570f86 0x2003c7e70002 0x5c0d6401180be) (w 0x1d3c5f34013805a 0x1c00883d3000a 0x6a002c001097a 0x1ac009879f04c2))) (q (q (w 0xc9c006803d0072 0x1c00883d3000a 0x1f43f88001097a 0x17400440058002) (w 0x143d180510f9e 0x157c60a40058022 0x1d3c03f802f00b6 0x1e26a804b1362)) (q (w 0xf4035805b0049 0x6f402584d5000e 0x143e187cf0f46 0x1e8a002c0110002) (w 0x44002803f00ee 0x443d140058002 0x1f0a004c00f000f 0xa4c2cc400f802a)))) (q (q (q (w 0x184095856d0ec2 0xb4020804d035a 0x259c3f680a100b6 0xdc3ec803d09aa) (w 0x1f9c00781bd03ca 0x17743e188610592 0x400280090016 0xd4003c7cf000e)) (q (w 0x3e5eb80008013 0x1cc3b080950fe1 0x343f687c30012 0x3c4b3877f09be) (w 0x1c002800b0fce 0x163d1800104e2 0x1c002803d1859 0x160008007007e))) (w 0x1413a800b0bc5 0x30002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h32 h44 h58 h59 h63 h80 h92 h108 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u76 := (R (R (R Z3939 u12 12) u63 63) u127 127)
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u96 := (R (R (R Z4078 u32 32) u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1206 u32 32),Z2214,(R (R Z3155 u117 117) u127 127)⟩,⟨(R Z349 u69 69),(R u85 Z1487 85),Z2438,Z3524⟩,⟨(R Z669 u69 69),Z1765,Z2675,Z3789⟩,⟨(R Z988 u81 81),(R u101 Z1996 101),Z2900,Z4031⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1242 57),Z2329,Z3208⟩,⟨Z469,(R u96 Z1537 96),(R Z2562 u58 58),Z3613⟩,⟨(R Z775 u80 80),(R Z1813 u97 97),Z2691,Z3861⟩,⟨Z1031,Z2045,(R u121 Z2932 121),Z4063⟩⟩,⟨⟨(R u65 Z129 65),(R Z1314 u58 58),Z2361,(R u96 Z3310 96)⟩,⟨Z510,(R u96 Z1587 96),(R Z2615 u59 59),Z3707⟩,⟨Z923,Z1867,Z2791,Z3908⟩,⟨(R u85 Z1103 85),(R u57 Z2074 57),(R u121 Z2975 121),Z4122⟩⟩,⟨⟨(R u76 Z184 76),Z1384,Z2380,Z3451⟩,⟨Z556,Z1727,Z2653,Z3760⟩,⟨Z945,(R u101 Z1936 101),Z2839,(R (R Z3960 u63 63) u127 127)⟩,⟨Z1154,Z2150,(R (R (R Z3074 u58 58) u59 59) u188 188),Z4146⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u96 Z1217 96),(R Z2220 u108 108),Z3166⟩,⟨(R Z401 u80 80),Z1496,Z2459,Z3563⟩,⟨Z697,Z1774,Z2679,Z3820⟩,⟨Z997,(R u101 Z2000 101),Z2909,Z4042⟩⟩,⟨⟨Z87,(R u121 Z1268 121),Z2336,Z3276⟩,⟨(R u76 Z486 76),(R u96 Z1541 96),Z2579,Z3639⟩,⟨Z792,Z1822,Z2696,Z3874⟩,⟨(R Z1039 u92 92),Z2049,(R u121 Z2936 121),Z4105⟩⟩,⟨⟨Z151,(R Z1335 u92 92),Z2367,Z3321⟩,⟨Z532,(R u96 Z1636 96),Z2641,Z3713⟩,⟨Z927,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2796,(R (R Z3917 u63 63) u127 127)⟩,⟨(R u85 Z1107 85),(R u121 Z2093 121),(R u121 Z2979 121),Z4129⟩⟩,⟨⟨Z261,(R Z1390 u92 92),Z2387,Z3458⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R Z1734 u33 33),Z2657,Z3764⟩,⟨(R Z957 u17 17),(R u101 Z1940 101),Z2859,Z3971⟩,⟨(R u85 Z1159 85),(R Z2165 u108 108),Z3083,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1223 96),Z2299,(R Z3180 u58 58)⟩,⟨(R u1 Z408 1),Z1518,(R (R Z2484 u80 80) u108 108),Z3569⟩,⟨(R Z723 u80 80),Z1797,Z2683,Z3828⟩,⟨Z1011,Z2022,(R u57 Z2924 57),(R (R Z4049 u63 63) u127 127)⟩⟩,⟨⟨(R u1 Z102 1),Z1288,Z2343,Z3302⟩,⟨(R u76 Z496 76),Z1551,Z2588,Z3656⟩,⟨Z898,(R Z1842 u44 44),Z2764,Z3878⟩,⟨(R u85 Z1060 85),Z2055,(R u121 Z2940 121),Z4111⟩⟩,⟨⟨Z174,Z1339,Z2371,Z3328⟩,⟨(R u76 Z543 76),(R u96 (R Z1654 u92 92) 96),Z2645,Z3721⟩,⟨(R Z931 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2803 u117 117),Z3949⟩,⟨(R u85 Z1111 85),(R u121 Z2106 121),(R u121 Z3027 121),Z4133⟩⟩,⟨⟨(R Z296 u69 69),Z1398,Z2409,Z3508⟩,⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z1752,Z2661,Z3776⟩,⟨Z970,(R u37 Z1960 37),Z2874,(R (R Z3980 u63 63) u127 127)⟩,⟨(R u85 Z1169 85),(R Z2169 u108 108),(R (R Z3103 u92 92) u108 108),(R (R Z4167 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u96 Z1228 96),(R u101 Z2317 101),Z3204⟩,⟨(R u65 Z447 65),(R u96 Z1529 96),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3577⟩,⟨Z767,Z1801,Z2687,Z3833⟩,⟨Z1015,Z2031,(R u57 Z2928 57),Z4056⟩⟩,⟨⟨(R u65 Z117 65),(R Z1310 u58 58),Z2348,(R u96 Z3306 96)⟩,⟨(R u76 Z500 76),(R u96 Z1580 96),Z2592,Z3663⟩,⟨(R Z904 u17 17),Z1854,Z2770,Z3897⟩,⟨Z1076,Z2061,(R u121 Z2944 121),Z4116⟩⟩,⟨⟨(R u76 Z178 76),(R Z1364 u59 59),Z2375,Z3337⟩,⟨(R u76 Z547 76),Z1712,Z2649,Z3752⟩,⟨Z936,(R u37 Z1912 37),Z2813,Z3953⟩,⟨(R u21 Z1131 21),(R (R Z2141 u44 44) u58 58),(R u121 Z3040 121),(R (R Z4140 u63 63) u127 127)⟩⟩,⟨⟨Z333,(R u21 Z1449 21),Z2417,Z3515⟩,⟨Z645,Z1758,Z2665,Z3783⟩,⟨Z980,(R u101 Z1986 101),Z2884,Z4025⟩,⟨Z1182,(R (R Z2193 u44 44) u59 59),(R u57 Z3112 57),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1213 96),(R Z2217 u108 108),Z3158⟩,⟨(R Z352 u69 69),(R u85 Z1488 85),(R Z2456 u44 44),Z3525⟩,⟨(R Z670 u69 69),Z1770,Z2676,Z3791⟩,⟨Z989,(R u101 Z1997 101),Z2906,(R (R Z4033 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1248 57),Z2330,Z3210⟩,⟨Z478,(R u96 Z1538 96),(R Z2563 u58 58),Z3620⟩,⟨Z779,(R Z1814 u97 97),Z2692,Z3866⟩,⟨Z1034,Z2046,(R u121 Z2933 121),(R (R Z4064 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z130 65),Z1319,Z2362,(R Z3311 u127 127)⟩,⟨Z512,Z1596,(R Z2616 u59 59),Z3708⟩,⟨Z924,(R Z1868 u108 108),Z2792,Z3909⟩,⟨(R u85 Z1104 85),(R u57 Z2076 57),(R u121 Z2976 121),(R (R Z4123 u63 63) u127 127)⟩⟩,⟨⟨(R u76 Z185 76),Z1387,Z2381,Z3452⟩,⟨Z558,Z1728,Z2654,Z3761⟩,⟨Z946,(R u101 Z1937 101),Z2842,Z3965⟩,⟨(R u85 Z1156 85),Z2160,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u188 188),(R (R Z4147 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1219 96),(R Z2221 u108 108),Z3167⟩,⟨(R Z403 u80 80),Z1500,(R Z2460 u44 44),Z3564⟩,⟨Z716,Z1782,Z2680,Z3823⟩,⟨Z1000,Z2011,Z2910,Z4043⟩⟩,⟨⟨Z88,(R u121 Z1271 121),Z2340,Z3278⟩,⟨(R u76 Z488 76),(R u96 Z1542 96),Z2580,Z3652⟩,⟨Z883,Z1830,Z2697,Z3875⟩,⟨(R Z1040 u92 92),Z2051,(R u121 Z2937 121),Z4106⟩⟩,⟨⟨Z157,(R Z1336 u92 92),Z2368,Z3322⟩,⟨(R u76 Z539 76),(R u96 Z1641 96),Z2642,Z3715⟩,⟨Z928,(R u101 Z1889 101),Z2797,Z3940⟩,⟨(R u85 Z1108 85),(R u121 Z2096 121),(R u121 Z2980 121),Z4130⟩⟩,⟨⟨Z262,(R Z1391 u92 92),Z2389,Z3496⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z1749,Z2658,Z3773⟩,⟨Z967,(R u101 Z1941 101),Z2861,Z3972⟩,⟨(R u85 Z1166 85),(R Z2166 u108 108),(R Z3100 u92 92),Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 Z1225 96),(R u101 Z2304 101),(R Z3181 u58 58)⟩,⟨(R u65 Z434 65),Z1519,(R (R Z2486 u80 80) u108 108),Z3570⟩,⟨Z724,Z1798,Z2684,Z3829⟩,⟨Z1012,Z2028,(R u57 Z2925 57),Z4053⟩⟩,⟨⟨(R u1 Z103 1),Z1290,Z2345,(R u96 Z3303 96)⟩,⟨(R u76 Z497 76),Z1553,Z2589,Z3658⟩,⟨Z899,(R Z1843 u44 44),Z2765,Z3879⟩,⟨(R u85 Z1062 85),Z2057,(R u121 Z2941 121),Z4112⟩⟩,⟨⟨(R u76 Z175 76),(R Z1340 u92 92),Z2372,Z3331⟩,⟨(R u76 Z544 76),(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2646,Z3722⟩,⟨(R Z932 u81 81),Z1905,(R Z2804 u117 117),Z3950⟩,⟨(R u85 Z1112 85),Z2117,(R u121 Z3028 121),Z4134⟩⟩,⟨⟨(R Z298 u69 69),Z1403,Z2412,Z3509⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z1753,Z2662,Z3778⟩,⟨Z971,(R u37 Z1969 37),Z2875,Z4017⟩,⟨(R u85 Z1170 85),Z2170,(R (R Z3104 u92 92) u108 108),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1231,(R u101 Z2320 101),Z3205⟩,⟨(R u65 Z450 65),(R u96 Z1530 96),(R u121 Z2516 121),Z3578⟩,⟨(R Z771 u80 80),Z1808,Z2688,Z3835⟩,⟨Z1018,Z2042,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4057⟩⟩,⟨⟨(R u65 Z118 65),(R Z1311 u58 58),Z2356,Z3307⟩,⟨(R u76 Z501 76),(R u96 Z1582 96),Z2593,Z3665⟩,⟨Z920,Z1860,Z2771,Z3902⟩,⟨(R u21 Z1078 21),Z2064,(R u121 Z2945 121),Z4117⟩⟩,⟨⟨(R u76 Z181 76),(R Z1365 u59 59),Z2376,Z3339⟩,⟨(R u76 Z548 76),Z1723,Z2650,Z3756⟩,⟨Z941,(R u101 Z1932 101),(R (R Z2830 u53 53) u63 63),Z3957⟩,⟨(R u21 Z1133 21),(R Z2142 u58 58),(R u121 Z3041 121),Z4141⟩⟩,⟨⟨Z334,(R u85 Z1475 85),(R Z2432 u127 127),Z3517⟩,⟨(R Z665 u69 69),(R Z1760 u97 97),Z2666,Z3784⟩,⟨Z982,(R u101 Z1987 101),Z2885,Z4026⟩,⟨Z1189,(R (R Z2194 u44 44) u59 59),(R u57 Z3124 57),Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1215,(R Z2218 u108 108),Z3160⟩,⟨Z353,(R u85 Z1490 85),(R Z2457 u44 44),Z3539⟩,⟨Z671,Z1771,Z2677,Z3792⟩,⟨Z992,(R u101 Z1998 101),Z2907,Z4038⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1251 57),Z2332,Z3264⟩,⟨Z479,(R u96 Z1539 96),(R Z2565 u58 58),Z3632⟩,⟨Z781,(R Z1817 u97 97),Z2693,Z3868⟩,⟨(R Z1036 u92 92),Z2047,(R u121 Z2934 121),Z4103⟩⟩,⟨⟨Z139,Z1331,Z2365,Z3317⟩,⟨Z528,(R Z1605 u127 127),(R Z2618 u59 59),Z3710⟩,⟨Z925,(R Z1869 u108 108),Z2794,Z3910⟩,⟨(R u85 Z1105 85),(R u57 Z2080 57),(R u121 Z2977 121),Z4125⟩⟩,⟨⟨(R u76 Z187 76),(R Z1388 u92 92),Z2382,Z3454⟩,⟨Z564,Z1729,Z2655,Z3762⟩,⟨Z954,(R u101 Z1938 101),(R (R Z2856 u117 117) u127 127),Z3969⟩,⟨(R u85 Z1157 85),Z2161,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1221,Z2222,Z3178⟩,⟨(R Z404 u80 80),Z1507,(R Z2461 u44 44),Z3566⟩,⟨(R Z718 u80 80),Z1785,Z2681,Z3825⟩,⟨Z1006,Z2016,Z2911,Z4046⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1274 121),Z2341,Z3281⟩,⟨(R u76 Z489 76),Z1544,Z2583,Z3653⟩,⟨Z894,(R Z1839 u44 44),Z2699,Z3876⟩,⟨(R Z1041 u92 92),Z2052,(R u121 Z2938 121),Z4107⟩⟩,⟨⟨Z160,(R Z1337 u92 92),Z2369,Z3325⟩,⟨(R u76 Z541 76),(R u96 Z1647 96),Z2643,Z3716⟩,⟨Z929,(R u101 Z1891 101),(R Z2801 u117 117),Z3943⟩,⟨(R u85 Z1109 85),(R u121 Z2100 121),(R u121 Z2981 121),Z4131⟩⟩,⟨⟨Z284,(R Z1392 u92 92),Z2395,Z3501⟩,⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z1750,Z2659,Z3774⟩,⟨Z968,Z1957,Z2862,Z3973⟩,⟨(R u85 Z1167 85),(R Z2167 u108 108),(R (R Z3101 u92 92) u108 108),(R (R Z4164 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u96 Z1226 96),(R u101 Z2311 101),(R Z3183 u58 58)⟩,⟨(R u65 Z441 65),Z1520,(R (R Z2487 u80 80) u108 108),Z3572⟩,⟨Z734,Z1799,Z2685,Z3830⟩,⟨Z1013,Z2029,(R u57 Z2926 57),Z4054⟩⟩,⟨⟨(R u65 Z115 65),Z1296,Z2346,Z3304⟩,⟨(R u76 Z498 76),Z1570,Z2590,Z3660⟩,⟨Z901,(R Z1844 u44 44),Z2767,Z3881⟩,⟨(R u85 Z1066 85),Z2058,(R u121 Z2942 121),(R (R Z4113 u63 63) u127 127)⟩⟩,⟨⟨(R u76 Z176 76),Z1341,Z2373,Z3333⟩,⟨(R u76 Z545 76),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2647,Z3724⟩,⟨(R Z933 u81 81),(R u37 Z1910 37),Z2806,Z3951⟩,⟨Z1129,(R (R Z2138 u44 44) u58 58),(R u121 Z3029 121),Z4137⟩⟩,⟨⟨Z308,Z1409,Z2413,Z3512⟩,⟨Z621,Z1754,Z2663,Z3780⟩,⟨Z972,(R u37 Z1970 37),Z2880,Z4022⟩,⟨(R u85 Z1171 85),Z2188,Z3105,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1235,(R u101 Z2322 101),Z3206⟩,⟨Z455,Z1533,Z2541,Z3579⟩,⟨(R Z772 u80 80),Z1809,Z2689,Z3841⟩,⟨Z1027,Z2043,(R u121 Z2930 121),Z4058⟩⟩,⟨⟨(R u65 Z126 65),(R Z1312 u58 58),Z2358,(R u96 Z3308 96)⟩,⟨Z502,(R u96 Z1584 96),Z2594,Z3668⟩,⟨Z921,(R Z1865 u108 108),(R Z2777 u53 53),Z3906⟩,⟨(R u21 Z1080 21),(R u57 Z2067 57),(R u121 Z2973 121),Z4120⟩⟩,⟨⟨(R u76 Z182 76),(R Z1366 u59 59),Z2378,Z3341⟩,⟨Z554,Z1724,Z2651,Z3758⟩,⟨Z943,(R u101 Z1933 101),(R (R Z2832 u53 53) u63 63),Z3958⟩,⟨(R u21 Z1142 21),(R (R Z2143 u44 44) u58 58),Z3052,Z4144⟩⟩,⟨⟨Z336,(R u85 Z1481 85),(R Z2434 u127 127),Z3521⟩,⟨(R Z666 u69 69),(R Z1761 u97 97),Z2667,Z3786⟩,⟨(R Z983 u81 81),(R u101 Z1988 101),Z2895,Z4027⟩,⟨Z1195,(R (R Z2195 u44 44) u59 59),(R u121 Z3137 121),Z1195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1216 96),(R Z2219 u108 108),Z3162⟩,⟨(R Z400 u80 80),(R u85 Z1493 85),(R Z2458 u44 44),Z3545⟩,⟨Z694,Z1773,Z2678,Z3810⟩,⟨Z994,(R u101 Z1999 101),Z2908,Z4039⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1265 121),Z2335,Z3275⟩,⟨(R Z480 u12 12),(R u96 Z1540 96),(R Z2567 u58 58),Z3635⟩,⟨Z786,Z1818,Z2695,Z3873⟩,⟨(R Z1037 u92 92),Z2048,(R u121 Z2935 121),Z4104⟩⟩,⟨⟨Z141,Z1333,Z2366,Z3318⟩,⟨Z531,(R u96 Z1634 96),Z2630,Z3712⟩,⟨Z926,(R Z1870 u108 108),Z2795,Z3915⟩,⟨(R u85 Z1106 85),(R u57 Z2083 57),(R u121 Z2978 121),Z4126⟩⟩,⟨⟨Z190,(R Z1389 u92 92),Z2383,Z3455⟩,⟨(R u76 Z593 76),Z1732,Z2656,Z3763⟩,⟨Z956,(R u101 Z1939 101),(R (R Z2858 u117 117) u127 127),Z3970⟩,⟨(R u85 Z1158 85),(R Z2164 u108 108),(R (R (R Z3078 u44 44) u58 58) u188 188),(R (R Z4153 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 Z1222 96),(R u37 Z2278 37),(R Z3179 u58 58)⟩,⟨(R Z405 u80 80),Z1510,(R Z2482 u108 108),Z3568⟩,⟨(R Z720 u80 80),Z1796,Z2682,Z3827⟩,⟨Z1007,Z2019,(R u57 Z2923 57),Z4048⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1277 121),Z2342,Z3301⟩,⟨Z495,Z1546,Z2586,Z3654⟩,⟨Z896,Z1841,Z2753,Z3877⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2054,(R u121 Z2939 121),Z4110⟩⟩,⟨⟨(R u76 Z172 76),(R Z1338 u92 92),Z2370,Z3327⟩,⟨(R u76 Z542 76),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2644,Z3718⟩,⟨(R Z930 u81 81),(R u101 Z1895 101),(R Z2802 u117 117),Z3945⟩,⟨(R u85 Z1110 85),(R u121 Z2102 121),(R u121 Z2982 121),(R (R Z4132 u63 63) u127 127)⟩⟩,⟨⟨Z285,Z1396,(R Z2408 u63 63),Z3505⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1751,Z2660,Z3775⟩,⟨Z969,Z1958,Z2863,Z3977⟩,⟨(R u85 Z1168 85),Z2168,(R (R Z3102 u92 92) u108 108),(R (R Z4166 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1227,(R u101 Z2313 101),(R Z3184 u58 58)⟩,⟨(R u65 Z443 65),(R u96 Z1527 96),(R u57 Z2490 57),Z3574⟩,⟨Z740,Z1800,Z2686,Z3832⟩,⟨Z1014,Z2030,(R u57 Z2927 57),Z4055⟩⟩,⟨⟨(R u65 Z116 65),Z1300,Z2347,(R u96 Z3305 96)⟩,⟨(R u76 Z499 76),(R (R Z1577 u32 32) u63 63),Z2591,Z3661⟩,⟨Z903,Z1850,Z2768,Z3896⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2060,(R u121 Z2943 121),Z4114⟩⟩,⟨⟨Z177,(R Z1363 u59 59),Z2374,Z3335⟩,⟨(R u76 Z546 76),(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2648,Z3733⟩,⟨(R Z934 u81 81),(R u37 Z1911 37),Z2812,Z3952⟩,⟨(R u21 Z1130 21),(R (R Z2140 u44 44) u58 58),(R u121 Z3039 121),Z4139⟩⟩,⟨⟨Z332,Z1447,Z2415,Z3514⟩,⟨Z622,Z1755,Z2664,Z3782⟩,⟨Z979,(R u101 Z1985 101),Z2882,Z4023⟩,⟨Z1180,(R (R Z2191 u44 44) u59 59),(R u57 Z3111 57),Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z1239 57),Z2325,Z3207⟩,⟨Z459,Z1536,Z2548,Z3610⟩,⟨(R Z773 u80 80),Z1811,Z2690,Z3854⟩,⟨Z1028,Z2044,(R u121 Z2931 121),Z4061⟩⟩,⟨⟨(R u65 Z128 65),(R Z1313 u58 58),Z2359,(R u96 Z3309 96)⟩,⟨Z505,(R u96 Z1585 96),Z2604,Z3670⟩,⟨Z922,(R Z1866 u108 108),Z2790,Z3907⟩,⟨(R u21 Z1083 21),(R u57 Z2070 57),(R u121 Z2974 121),Z4121⟩⟩,⟨⟨Z183,(R Z1367 u59 59),Z2379,Z3412⟩,⟨Z555,Z1726,Z2652,Z3759⟩,⟨Z944,(R u101 Z1934 101),Z2838,Z3959⟩,⟨(R u21 Z1144 21),Z2148,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u188 188),Z4145⟩⟩,⟨⟨Z343,(R u85 Z1482 85),Z2435,Z3522⟩,⟨(R Z668 u69 69),(R Z1763 u97 97),Z2674,Z3787⟩,⟨(R Z985 u81 81),(R u101 Z1995 101),Z2898,Z4030⟩,⟨Z1201,(R Z2196 u59 59),(R u121 Z3138 121),Z1201⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
