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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445872510601273245884) (lf 57349) (lf 57349)) (node (lf 55528894341157) (lf 2064508) (lf 55528894341157) (lf 55528894341157)) (lf 17181425852) (lf 53332690034775)) (node (node (lf 110512261111943) (lf 3309861) (lf 110512261111943) (lf 110512261111943)) (lf 792726454291169416) (lf 128106595147913) (lf 56631493189671)) (node (node (lf 29139004465171) (lf 3342687) (lf 29139004465171) (lf 29139004465171)) (lf 132503030849705) (lf 62128917192781) (lf 68727060930605)) (node (node (lf 10404369013426501156891) (lf 123156577386536) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524279136309) (lf 51682885550102) (lf 2007219))) (node (node (node (lf 4630814725) (lf 17248952545) (lf 4630814725) (lf 4630814725)) (lf 1026915284316102788) (lf 117111747322053) (lf 1008928926708973774)) (node (node (lf 95118293049477) (lf 3260721) (lf 95118293049477) (lf 95118293049477)) (lf 7315267629) (lf 1679437) (lf 57731273498697)) (node (node (lf 10537312389) (lf 3252619) (lf 10537312389) (lf 10537312389)) (lf 3691421747) (lf 123709085556937) (lf 1135039063399366828)) (node (node (lf 33537319477269) (lf 109963377180726) (lf 33537319477269) (lf 33537319477269)) (lf 12550824091) (lf 14967087323) (lf 16980549861))) (node (node (node (lf 4764803079) (lf 3244301) (lf 4764803079) (lf 4764803079)) (lf 96218610196615) (lf 56630687899719) (lf 123710025212113)) (node (node (lf 927828394321764486) (lf 3326271) (lf 927828394321764486) (lf 927828394321764486)) (lf 1433647) (lf 15906611405) (lf 62129453998121)) (node (node (lf 47830836371463) (lf 126453501706256) (lf 47830836371463) (lf 47830836371463)) (lf 29140480991253) (lf 5704933395) (lf 131407076245678)) (node (node (lf 34636831121435) (lf 1638472) (lf 34636831121435) (lf 34636831121435)) (lf 139100906021045) (lf 53332555767837) (lf 140754200477928))) (node (node (node (lf 7305658333200028598407) (lf 3326231) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 57727112224777) (lf 127008023044231) (lf 486445941139456068)) (node (node (lf 1204243) (lf 3244363) (lf 1204243) (lf 1204243)) (lf 11745419407) (lf 16040730831) (lf 136904835899561)) (node (node (lf 100615985488007) (lf 136349911810076) (lf 100615985488007) (lf 100615985488007)) (lf 34638307680279) (lf 121510330785941) (lf 9445818464107210014896)) (node (node (lf 999903581552459918) (lf 126458870415456) (lf 999903581552459918) (lf 999903581552459918)) (lf 1432179320012783646) (lf 139103322218709) (lf 70926889361469)))) (node (node (node (node (lf 1106053) (lf 70926889525345) (lf 1106053) (lf 1106053)) (lf 99517413531813) (lf 1613893) (lf 53332689936415)) (node (node (lf 110512261111941) (lf 3260711) (lf 110512261111941) (lf 110512261111941)) (lf 1044931881915941000) (lf 8560226109437932765320) (lf 468430992672604198)) (node (node (lf 46731190509573) (lf 3309923) (lf 46731190509573) (lf 46731190509573)) (lf 11879686313) (lf 62127843385361) (lf 13429734148748914294828)) (node (node (lf 102815008792731) (lf 136350717116456) (lf 102815008792731) (lf 102815008792731)) (lf 4228358203) (lf 999917328870719638) (lf 2023603))) (node (node (node (lf 11074084997) (lf 3195139) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 117111478853765) (lf 53332690051153)) (node (node (lf 1171471) (lf 3277107) (lf 1171471) (lf 1171471)) (lf 7315365933) (lf 6241755205) (lf 62129454243881)) (node (node (lf 14295408773) (lf 3277179) (lf 14295408773) (lf 14295408773)) (lf 3691405331) (lf 123709085556881) (lf 1957999)) (node (node (lf 51131384569877) (lf 125356540198966) (lf 51131384569877) (lf 51131384569877)) (lf 33539064504349) (lf 14698569883) (lf 16443547829))) (node (node (node (lf 4764917767) (lf 3162383) (lf 4764917767) (lf 4764917767)) (lf 127004935774343) (lf 56630151012359) (lf 140752589668560)) (node (node (lf 44533509398543) (lf 3227973) (lf 44533509398543) (lf 44533509398543)) (lf 7449485359) (lf 1695823) (lf 128108608659657)) (node (node (lf 10256777031044682629126) (lf 1179664) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 252230719546621972) (lf 14698586323) (lf 62129722499121)) (node (node (lf 52229017165847) (lf 131955623329876) (lf 52229017165847) (lf 52229017165847)) (lf 16980091061) (lf 68725718556749) (lf 8389615675))) (node (node (node (lf 40134925950983) (lf 3277083) (lf 40134925950983) (lf 40134925950983)) (lf 3837174991453258285064) (lf 1646665) (lf 130307766132933)) (node (node (lf 5570207763) (lf 3178833) (lf 5570207763) (lf 5570207763)) (lf 16040452239) (lf 13893165199) (lf 132506789159081)) (node (node (lf 7896026205551422750854) (lf 100066161770526) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 279253966913945622) (lf 990909030104334484) (lf 9445818463007429755056)) (node (node (lf 53328528793617) (lf 1835104) (lf 53328528793617) (lf 53328528793617)) (lf 12819292335) (lf 139103322218653) (lf 576529479968194620)))) (node (node (node (node (lf 1089541) (lf 141304224751841) (lf 1089541) (lf 1089541)) (lf 125906229469349) (lf 55531042054213) (lf 12913148743045081579550)) (node (node (lf 7379454313395251101828) (lf 3195179) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 163831125229612) (lf 647245) (lf 9076870068535266394278)) (node (node (lf 10182981046450943836164) (lf 3260781) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 16174686381) (lf 101553901283135817486237712) (lf 132507057823949)) (node (node (lf 981871590655615122) (lf 116560312827956) (lf 981871590655615122) (lf 981871590655615122)) (lf 8254906427) (lf 9076798001593970114710) (lf 1859795))) (node (node (node (lf 13221601413) (lf 3293443) (lf 13221601413) (lf 13221601413)) (lf 56628540153895) (lf 125908377182341) (lf 53332689952801)) (node (node (lf 87420906365063) (lf 3244349) (lf 87420906365063) (lf 87420906365063)) (lf 15906250925) (lf 6241755149) (lf 66528037642341)) (node (node (lf 117110136348821) (lf 85771570872336) (lf 117110136348821) (lf 117110136348821)) (lf 12550840499) (lf 132505178546321) (lf 1648379043718676558)) (node (node (lf 121506572181645) (lf 138550679928886) (lf 121506572181645) (lf 121506572181645)) (lf 68723570810925) (lf 53332555817045) (lf 16712130743))) (node (node (node (lf 11208302727) (lf 3326223) (lf 11208302727) (lf 11208302727)) (lf 819750800968704134) (lf 118211393167559) (lf 194620404039779)) (node (node (lf 2951623176328392572936) (lf 3162439) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 4228243471) (lf 6375989319) (lf 132506789404841)) (node (node (lf 10671546503) (lf 100066027552796) (lf 10671546503) (lf 10671546503)) (lf 134702859460757) (lf 1744981) (lf 4722875450107657584688)) (node (node (lf 52231030431767) (lf 123159664394326) (lf 52231030431767) (lf 52231030431767)) (lf 139100905971885) (lf 105181121517887267174711324) (lf 16980598971))) (node (node (node (lf 9740061023700435124228) (lf 3244321) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 92919941079177) (lf 44535120437257) (lf 9003074085041039229124)) (node (node (lf 10134659219) (lf 3342673) (lf 10134659219) (lf 10134659219)) (lf 62125695688745) (lf 8781650092566125265038) (lf 9150634525732254580904)) (node (node (lf 1228948) (lf 126454441230366) (lf 1228948) (lf 1228948)) (lf 135801968320663) (lf 1098999269653250196) (lf 811091)) (node (node (lf 1297089471455658000) (lf 1867876) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 105015642808479) (lf 139103053652125) (lf 141304224768189)))) (node (node (node (node (lf 1409392645) (lf 17249050849) (lf 1409392645) (lf 1409392645)) (lf 125905692565637) (lf 55531042021381) (lf 123710025162911)) (node (node (lf 95117487743109) (lf 3326251) (lf 95117487743109) (lf 95117487743109)) (lf 12483674284) (lf 1695949) (lf 9076870067985174806694)) (node (node (lf 14295408787) (lf 3244399) (lf 14295408787) (lf 14295408787)) (lf 132503030800529) (lf 114912858284177) (lf 132507057627309)) (node (node (lf 1286173) (lf 131953475846196) (lf 1286173) (lf 1286173)) (lf 12685107355) (lf 6376087635) (lf 16980582645))) (node (node (node (lf 7231862348606289805445) (lf 3211529) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10846928735012546469894) (lf 1630279) (lf 576514084926357536)) (node (node (lf 113810124972175) (lf 3211583) (lf 113810124972175) (lf 113810124972175)) (lf 12684992653) (lf 14027432077) (lf 66527500738601)) (node (node (lf 30238650327059) (lf 109960827043856) (lf 30238650327059) (lf 30238650327059)) (lf 12550824083) (lf 8855446076609906966672) (lf 132507192058031)) (node (node (lf 990895282651873428) (lf 126457259802696) (lf 990895282651873428) (lf 990895282651873428)) (lf 11658900734477227884572) (lf 51133398294557) (lf 2039929))) (node (node (node (lf 13355835527) (lf 3293461) (lf 13355835527) (lf 13355835527)) (lf 26940786663461) (lf 118210990497927) (lf 59930162520101)) (node (node (lf 936828446616682632) (lf 3293511) (lf 936828446616682632) (lf 936828446616682632)) (lf 11879702695) (lf 6375989263) (lf 136905372803301)) (node (node (lf 14429642887) (lf 123155772080156) (lf 14429642887) (lf 14429642887)) (lf 1098977826827436180) (lf 50583239802948) (lf 132507057856689)) (node (node (lf 105014031999119) (lf 136353804124246) (lf 105014031999119) (lf 105014031999119)) (lf 1564735) (lf 139103053766869) (lf 70926889607229))) (node (node (node (lf 92918464454791) (lf 3178789) (lf 92918464454791) (lf 92918464454791)) (lf 97318121808009) (lf 468418346611146760) (lf 9003074083391570215076)) (node (node (lf 14161207443) (lf 3211615) (lf 14161207443) (lf 14161207443)) (lf 62125695639569) (lf 62128917192783) (lf 68727060930661)) (node (node (lf 17044376608787) (lf 98967321215016) (lf 17044376608787) (lf 17044376608787)) (lf 1107986125593821334) (lf 52232641372183) (lf 2023669)) (node (node (lf 29139809902597) (lf 136355548954736) (lf 29139809902597) (lf 29139809902597)) (lf 17248542897) (lf 9298167940976811278492) (lf 9445872513900345131196))))) (node (node (node (node (node (lf 155653) (lf 2105473) (lf 155653) (lf 155653)) (lf 55528894275589) (lf 140750240579760) (lf 53332690034719)) (node (node (lf 9731907717) (lf 3326245) (lf 9731907717) (lf 9731907717)) (lf 1044931881915957412) (lf 128106595131529) (lf 61029808136231)) (node (node (lf 46731190509587) (lf 3162467) (lf 46731190509587) (lf 46731190509587)) (lf 11879702673) (lf 53331750395921) (lf 68726792429645)) (node (node (lf 10404369013426366930962) (lf 125355600674856) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 66524279136297) (lf 135804653068487) (lf 2056439))) (node (node (node (lf 2508919334607006007301) (lf 1157563659344281824) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1026919682362613892) (lf 125907840344261) (lf 1008928926708908190)) (node (node (lf 112711552966797) (lf 3309873) (lf 112711552966797) (lf 112711552966797)) (lf 4094009381) (lf 5436448837) (lf 57731273498665)) (node (node (lf 12147990677) (lf 3162491) (lf 12147990677) (lf 12147990677)) (lf 3959857203) (lf 132505178579145) (lf 1080994217999302828)) (node (node (lf 51129505521685) (lf 116560447045686) (lf 51129505521685) (lf 51129505521685)) (lf 16845856923) (lf 14832853147) (lf 16980549845))) (node (node (node (lf 2617368583) (lf 3260685) (lf 2617368583) (lf 2617368583)) (lf 127005338443943) (lf 47833655336967) (lf 1153045214564942032)) (node (node (lf 927837190414786694) (lf 3350935) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288719399) (lf 14832738445) (lf 66527500509225)) (node (node (lf 47832447049751) (lf 131951059927056) (lf 47832447049751) (lf 47832447049751)) (lf 33538661720085) (lf 6107619411) (lf 1974385)) (node (node (lf 52229017165851) (lf 117661971955796) (lf 52229017165851) (lf 52229017165851)) (lf 139100906021021) (lf 68725987057741) (lf 140754200461544))) (node (node (node (lf 1122313) (lf 3162395) (lf 1122313) (lf 1122313)) (lf 2066251531580122365960) (lf 963883583378350214) (lf 486445941139456036)) (node (node (lf 1543675923) (lf 3260747) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 14027448463) (lf 128108474212521)) (node (node (lf 118208171532423) (lf 138548935098396) (lf 118208171532423) (lf 118208171532423)) (lf 30239992635415) (lf 134705007206597) (lf 8892402629997261095088)) (node (node (lf 999903581552427150) (lf 131956428636256) (lf 999903581552427150) (lf 999903581552427150)) (lf 1432179319744348190) (lf 123709890928797) (lf 68726792364093)))) (node (node (node (node (lf 1204357) (lf 70926621089889) (lf 1204357) (lf 1204357)) (lf 95119098552453) (lf 46734412161093) (lf 52232909938719)) (node (node (lf 11342585993) (lf 3309863) (lf 11342585993) (lf 11342585993)) (lf 385069) (lf 1044945627757707400) (lf 495453140528185382)) (node (node (lf 46732801187861) (lf 3342691) (lf 46732801187861) (lf 46732801187861)) (lf 97318390276241) (lf 62128917192721) (lf 13429788193594314162220)) (node (node (lf 120407194837147) (lf 1376296) (lf 120407194837147) (lf 120407194837147)) (lf 4094124083) (lf 1108007568553951382) (lf 2056419))) (node (node (node (lf 13221568645) (lf 3227907) (lf 13221568645) (lf 13221568645)) (lf 25841275035655) (lf 125907571875973) (lf 70925010329693)) (node (node (lf 25840603750407) (lf 3309875) (lf 25840603750407) (lf 25840603750407)) (lf 11879686309) (lf 7315497029) (lf 66527500755017)) (node (node (lf 14295670933) (lf 3309947) (lf 14295670933) (lf 14295670933)) (lf 3959840787) (lf 132505178579089) (lf 62129856897103)) (node (node (lf 3394471143134332141580) (lf 126456051843126) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 68723570860085) (lf 16846119067) (lf 16443416757))) (node (node (node (lf 4765048839) (lf 3211535) (lf 4765048839) (lf 4765048839)) (lf 100617059360903) (lf 56630687883271) (lf 140752589652176)) (node (node (lf 26940249612297) (lf 3260741) (lf 26940249612297) (lf 26940249612297)) (lf 4228243495) (lf 5436465223) (lf 128108608659625)) (node (node (lf 10671546515) (lf 86871887822876) (lf 10671546515) (lf 10671546515)) (lf 270245118056103956) (lf 14295916691) (lf 4722875450107926216784)) (node (node (lf 52231030448159) (lf 136353669906516) (lf 52231030448159) (lf 52231030448159)) (lf 12684992669) (lf 68725718556701) (lf 8255135803))) (node (node (node (lf 40133315338245) (lf 3326235) (lf 40133315338245) (lf 40133315338245)) (lf 3837174995301750325256) (lf 44535120453701) (lf 130307766132901)) (node (node (lf 1812127763) (lf 3211601) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715618958) (lf 16040845519) (lf 136904835670185)) (node (node (lf 10134659209) (lf 109961766567966) (lf 10134659209) (lf 10134659209)) (lf 252231819058266134) (lf 1098999269653364884) (lf 1007715)) (node (node (lf 53328528777233) (lf 126459138850916) (lf 53328528777233) (lf 53328528777233)) (lf 12819292319) (lf 139103053717709) (lf 563017030879117372)))) (node (node (node (node (lf 1409359877) (lf 17249050873) (lf 1409359877) (lf 1409359877)) (lf 125905424130181) (lf 46734143692805) (lf 123710025195735)) (node (node (lf 1155085) (lf 3244331) (lf 1155085) (lf 1155085)) (lf 1433773) (lf 745549) (lf 8781695141208057757862)) (node (node (lf 10182981059645083369476) (lf 3309933) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 132503030833297) (lf 101553901350691461298487312) (lf 132507057823917)) (node (node (lf 981886983952629915) (lf 123157382692916) (lf 981886983952629915) (lf 981886983952629915)) (lf 8254873627) (lf 1794139) (lf 1859763))) (node (node (node (lf 11074183301) (lf 3326211) (lf 11074183301) (lf 11074183301)) (lf 56627600613383) (lf 954875284611965060) (lf 70925010313249)) (node (node (lf 96216999387271) (lf 3277117) (lf 96216999387271) (lf 96216999387271)) (lf 12684992677) (lf 14027432133) (lf 62129454227529)) (node (node (lf 117110136283269) (lf 86871082516496) (lf 117110136283269) (lf 117110136283269)) (lf 12148170899) (lf 132506252353681) (lf 1648379043718479918)) (node (node (lf 121508719730837) (lf 1490998) (lf 121508719730837) (lf 121508719730837)) (lf 68723570810909) (lf 68725987057755) (lf 16577781975))) (node (node (node (lf 13355786375) (lf 3178773) (lf 13355786375) (lf 13355786375)) (lf 1035923583082487942) (lf 127007486189767) (lf 15504023779)) (node (node (lf 2951695233922430500872) (lf 3211591) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 7449600047) (lf 7449731143) (lf 136904835915977)) (node (node (lf 12282224791) (lf 109961632350236) (lf 12282224791) (lf 12282224791)) (lf 846776247694688404) (lf 51132995625029) (lf 4722875449008145956912)) (node (node (lf 2287540397372235497486) (lf 125358687682646) (lf 2287540397372235497486) (lf 2287540397372235497486)) (lf 139100905971869) (lf 123709890978005) (lf 138555311210682))) (node (node (node (lf 9740205138888510980100) (lf 3277089) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 128104447402149) (lf 468418346611163204) (lf 9003074085041039229092)) (node (node (lf 10403094675) (lf 3178845) (lf 10403094675) (lf 10403094675)) (lf 62125695688721) (lf 1712209) (lf 9150666052579047833768)) (node (node (lf 10067542152) (lf 131951999451166) (lf 10067542152) (lf 10067542152)) (lf 855784546461073558) (lf 1761367) (lf 811059)) (node (node (lf 1351717) (lf 131956831289446) (lf 1351717) (lf 1351717)) (lf 860289795624386718) (lf 9298167940976811344076) (lf 141304224653533)))) (node (node (node (node (lf 4630618117) (lf 141303956250849) (lf 4630618117) (lf 4630618117)) (lf 125906229436549) (lf 11953868503918762827780) (lf 123710025097375)) (node (node (lf 95118293082253) (lf 3178801) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 1794253) (lf 1908841)) (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (lf 16174686353) (lf 132506252353743) (lf 139104127590605)) (node (node (lf 33537319477275) (lf 136351522422836) (lf 33537319477275) (lf 33537319477275)) (lf 16845873339) (lf 8255168603) (lf 16712114405))) (node (node (node (lf 1105927) (lf 3227913) (lf 1105927) (lf 1105927)) (lf 10847144907794660253702) (lf 47834058006599) (lf 4722803383716721328160)) (node (node (lf 113811198713999) (lf 3244351) (lf 113811198713999) (lf 113811198713999)) (lf 15906349229) (lf 14832738501) (lf 57731139051561)) (node (node (lf 47830836371475) (lf 116557896908816) (lf 47830836371475) (lf 47830836371475)) (lf 1482805) (lf 1728595) (lf 132507191861423)) (node (node (lf 990895282651873420) (lf 131954818023496) (lf 990895282651873420) (lf 990895282651873420)) (lf 12685107381) (lf 68725718605853) (lf 1153058410315284712))) (node (node (node (lf 11208417415) (lf 3326229) (lf 11208417415) (lf 11208417415)) (lf 22542605918217) (lf 127007083520135) (lf 55531981545509)) (node (node (lf 936845489248256140) (lf 3342663) (lf 936845489248256140) (lf 936845489248256140)) (lf 12819243183) (lf 4058707078566841466894) (lf 132506789388489)) (node (node (lf 14429905047) (lf 125354795368476) (lf 14429905047) (lf 14429905047)) (lf 9002857884217955877012) (lf 50583239802900) (lf 141303419347121)) (node (node (lf 855771350710796430) (lf 138552827412566) (lf 855771350710796430) (lf 855771350710796430)) (lf 34638576148511) (lf 121510733455517) (lf 68727732019293))) (node (node (node (lf 110510650499207) (lf 3195173) (lf 110510650499207) (lf 110510650499207)) (lf 128104984289445) (lf 128106595147973) (lf 9003074085041038983332)) (node (node (lf 14161240211) (lf 3277151) (lf 14161240211) (lf 14161240211)) (lf 11216124826914795126800) (lf 53331750412305) (lf 62129722662989)) (node (node (lf 50029859676187) (lf 100066832859176) (lf 50029859676187) (lf 50029859676187)) (lf 1107989974220062870) (lf 51682885648454) (lf 2056437)) (node (node (lf 55528894308389) (lf 138554572243056) (lf 55528894308389) (lf 55528894308389)) (lf 17248526513) (lf 9298154428528259072156) (lf 9445872513900345000124))))) (node (node (node (node (node (lf 155655) (lf 70926889590897) (lf 155655) (lf 155655)) (lf 10773348923201055662084) (lf 17181425840) (lf 53332690001999)) (node (node (lf 11342520453) (lf 3211559) (lf 11342520453) (lf 11342520453)) (lf 1044928033423917192) (lf 1044949476249747652) (lf 495453140528414790)) (node (node (lf 46732801122323) (lf 3195235) (lf 46732801122323) (lf 46732801122323)) (lf 16174686383) (lf 62128917192777) (lf 68726792429613)) (node (node (lf 10404369013426501148690) (lf 126455112319016) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 66524279119913) (lf 122609976533143) (lf 2023651))) (node (node (node (lf 9463472261) (lf 3162371) (lf 9463472261) (lf 9463472261)) (lf 1026919682631049348) (lf 112713432342661) (lf 1004422578034032798)) (node (node (lf 918828891648401540) (lf 3326257) (lf 918828891648401540) (lf 918828891648401540)) (lf 7315234853) (lf 6241787981) (lf 66528037642343)) (node (node (lf 14295474325) (lf 3187075) (lf 14295474325) (lf 14295474325)) (lf 3557187603) (lf 114912724066449) (lf 1135039063399170220)) (node (node (lf 51131384602653) (lf 117659958689846) (lf 51131384602653) (lf 51131384602653)) (lf 9224227824150620029082) (lf 14967070931) (lf 16980549813))) (node (node (node (lf 4764852231) (lf 3293453) (lf 4764852231) (lf 4764852231)) (lf 100616656707719) (lf 56629748359175) (lf 123709958095056)) (node (node (lf 927837191354310790) (lf 3178821) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228259887) (lf 15906480269) (lf 132506789404901)) (node (node (lf 47832446984199) (lf 136349106503696) (lf 47832446984199) (lf 47832446984199)) (lf 270246767524986916) (lf 5839151123) (lf 62129856946281)) (node (node (lf 18144022421519) (lf 125358553464916) (lf 18144022421519) (lf 18144022421519)) (lf 12685058221) (lf 53332555702301) (lf 2056315))) (node (node (node (lf 22541129293831) (lf 3195163) (lf 22541129293831) (lf 22541129293831)) (lf 3837174995301750325284) (lf 1035941177416278150) (lf 468429893160960036)) (node (node (lf 1812111379) (lf 3293515) (lf 1812111379) (lf 1812111379)) (lf 12819226767) (lf 14966972615) (lf 136905372803273)) (node (node (lf 118209782210711) (lf 1277980) (lf 118209782210711) (lf 118209782210711)) (lf 34638307581975) (lf 121510330671253) (lf 9445818464107209818288)) (node (node (lf 18144022470673) (lf 136354475212896) (lf 18144022470673) (lf 18144022470673)) (lf 12819325111) (lf 139103322218701) (lf 576529479968325724)))) (node (node (node (node (lf 1204359) (lf 1729453183732678752) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 55530505183301) (lf 52232641437727)) (node (node (lf 13490069641) (lf 3326247) (lf 13490069641) (lf 13490069641)) (lf 483373) (lf 1044949476249747592) (lf 128108608413863)) (node (node (lf 46732801122309) (lf 3178861) (lf 46732801122309) (lf 46732801122309)) (lf 132503030833321) (lf 101553901350691461298487368) (lf 13429788191944442740780)) (node (node (lf 102814874558611) (lf 100067638165556) (lf 102814874558611) (lf 102814874558611)) (lf 8254890043) (lf 1108003719927611542) (lf 2056403))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (lf 56628003282983) (lf 125908377247941) (lf 53332690051105)) (node (node (lf 9961593105863934074886) (lf 3178813) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12685025453) (lf 5167947789) (lf 66527500754985)) (node (node (lf 99516339626117) (lf 3342715) (lf 99516339626117) (lf 99516339626117)) (lf 11289668611578937106450) (lf 132506252353737) (lf 62129856897071)) (node (node (lf 3394471141484863324172) (lf 131953610063926) (lf 3394471141484863324172) (lf 3394471141484863324172)) (lf 68723570860061) (lf 9224371956933029675162) (lf 16712130791))) (node (node (node (lf 9597689991) (lf 3244303) (lf 9597689991) (lf 9597689991)) (lf 127005875364007) (lf 12027736546106405347334) (lf 1859683)) (node (node (lf 44533509529617) (lf 3293509) (lf 44533509529617) (lf 44533509529617)) (lf 3154436111) (lf 6376005711) (lf 136905372803303)) (node (node (lf 12282159251) (lf 92369446043676) (lf 12282159251) (lf 12282159251)) (lf 270246767524872212) (lf 14698602707) (lf 4722875450107926216752)) (node (node (lf 52231030431771) (lf 138552693194836) (lf 52231030431771) (lf 52231030431771)) (lf 16980091053) (lf 68725718491165) (lf 1702428837122097210))) (node (node (node (lf 40134925950981) (lf 3178785) (lf 40134925950981) (lf 40134925950981)) (lf 3837174995301750308872) (lf 40136939708425) (lf 128108474179749)) (node (node (lf 3422740499) (lf 3244369) (lf 3422740499) (lf 3422740499)) (lf 1450033) (lf 14966972559) (lf 9150666052579048063176)) (node (node (lf 10067542152) (lf 123155906297886) (lf 10067542152) (lf 10067542152)) (lf 279253966913847318) (lf 1098995421161226388) (lf 1007699)) (node (node (lf 1297054836638056464) (lf 131956697071716) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 12819226783) (lf 121510330736797) (lf 576529479028670524)))) (node (node (node (node (lf 2483101701) (lf 141304224686305) (lf 2483101701) (lf 2483101701)) (lf 99517413499013) (lf 55530236715013) (lf 123710025195679)) (node (node (lf 9887797121271134789636) (lf 3260715) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1532077) (lf 745551) (lf 9076843046387410583718)) (node (node (lf 10537312403) (lf 3342701) (lf 10537312403) (lf 10537312403)) (lf 11879653521) (lf 123709085573321) (lf 139104396091597)) (node (node (lf 981886983818403986) (lf 125356405981236) (lf 981886983818403986) (lf 981886983818403986)) (lf 4501284810151336230938) (lf 6376104027) (lf 1728691))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 1026932878649892996) (lf 576514084926357584)) (node (node (lf 113809185431687) (lf 3309885) (lf 113809185431687) (lf 113809185431687)) (lf 11611185293) (lf 14832771277) (lf 62129454227497)) (node (node (lf 7822230220957683957892) (lf 98965710602256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550856883) (lf 8855446076609906966728) (lf 1648378493358686254)) (node (node (lf 846763051944411276) (lf 116561655005256) (lf 846763051944411276) (lf 846763051944411276)) (lf 68723570745373) (lf 53332555816989) (lf 16577781943))) (node (node (node (lf 10134610055) (lf 3227925) (lf 10134610055) (lf 10134610055)) (lf 1035927981531652230) (lf 113812943986823) (lf 1876069)) (node (node (lf 2951695242168969052172) (lf 3227975) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 7449468943) (lf 5302181903) (lf 136904835915945)) (node (node (lf 14429708439) (lf 116558702215196) (lf 14429708439) (lf 14429708439)) (lf 1098981675319574692) (lf 51132995624981) (lf 141303419363537)) (node (node (lf 3468267126628559306766) (lf 126458199326806) (lf 3468267126628559306766) (lf 3468267126628559306766)) (lf 139100905906333) (lf 139103322218715) (lf 2072701))) (node (node (node (lf 9740205152082650513412) (lf 3293473) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 97318121824393) (lf 468414498119122952) (lf 8707908163813707907236)) (node (node (lf 14161191059) (lf 3277149) (lf 14161191059) (lf 14161191059)) (lf 26941055115281) (lf 53331750412361) (lf 9150666052578913616040)) (node (node (lf 1228936) (lf 138549069316126) (lf 1228936) (lf 1228936)) (lf 1107989974220161190) (lf 52232641470535) (lf 679987)) (node (node (lf 29140078370853) (lf 138553901154406) (lf 29140078370853) (lf 29140078370853)) (lf 12819341489) (lf 8265136760400524181660) (lf 139104127525053)))) (node (node (node (node (lf 2483200005) (lf 17249018097) (lf 2483200005) (lf 2483200005)) (lf 810742502202318980) (lf 11953940561512800755716) (lf 122610245099679)) (node (node (lf 112710479126669) (lf 3211569) (lf 112710479126669) (lf 112710479126669)) (lf 3288703013) (lf 1794255) (lf 62129454243941)) (node (node (lf 117108525670547) (lf 3309935) (lf 117108525670547) (lf 117108525670547)) (lf 8855234388183685070992) (lf 123709085573265) (lf 139104127590573)) (node (node (lf 33537051025429) (lf 138550545711156) (lf 33537051025429) (lf 33537051025429)) (lf 12819325083) (lf 8255135771) (lf 16712114389))) (node (node (node (lf 1543577607) (lf 3326217) (lf 1543577607) (lf 1543577607)) (lf 10847144912193109417990) (lf 56630151028807) (lf 576514084926259232)) (node (node (lf 96217938911367) (lf 3277119) (lf 96217938911367) (lf 96217938911367)) (lf 15906218125) (lf 15906480325) (lf 66528037642313)) (node (node (lf 47832446984211) (lf 123154966773776) (lf 47832446984211) (lf 47832446984211)) (lf 33538661834789) (lf 5839167571) (lf 131957436235982)) (node (node (lf 990895282651824268) (lf 136352864600136) (lf 990895282651824268) (lf 990895282651824268)) (lf 12685107357) (lf 53332555767885) (lf 140754200477940))) (node (node (node (lf 13355901063) (lf 3211543) (lf 13355901063) (lf 13355901063)) (lf 26940786663433) (lf 127008023109831) (lf 59930430971941)) (node (node (lf 936845489248256136) (lf 3162443) (lf 936845489248256136) (lf 936845489248256136)) (lf 16040468655) (lf 14027448519) (lf 132506789388457)) (node (node (lf 100615985488019) (lf 126454307012636) (lf 100615985488019) (lf 100615985488019)) (lf 1098981675319459988) (lf 46734747664404) (lf 141303419314385)) (node (node (lf 999886538786652302) (lf 1753174) (lf 999886538786652302) (lf 999886538786652302)) (lf 34638307647519) (lf 139103053766813) (lf 68727732019261))) (node (node (node (lf 11342520455) (lf 3227941) (lf 11342520455) (lf 11342520455)) (lf 128104447385737) (lf 110514274869385) (lf 1892455)) (node (node (lf 7748434236364146507923) (lf 3293535) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702697) (lf 53331750395977) (lf 62129722662957)) (node (node (lf 32437539397651) (lf 109962437656616) (lf 32437539397651) (lf 32437539397651)) (lf 9076653868811560468630) (lf 51682885648406) (lf 2007267)) (node (node (lf 55528088969221) (lf 1966192) (lf 55528088969221) (lf 55528088969221)) (lf 12752224432) (lf 9298167940976408625308) (lf 9445872513899808129212))))) (node (node (node (node (node (lf 141838207991812) (lf 70926889590881) (lf 141838207991812) (lf 141838207991812)) (lf 10773348927599370608644) (lf 17181409456) (lf 53332690001951)) (node (node (lf 13490004101) (lf 3227943) (lf 13490004101) (lf 13490004101)) (lf 1044931881915957384) (lf 936859236700815496) (lf 495453140528414758)) (node (node (lf 29139004465157) (lf 3228003) (lf 29139004465157) (lf 29139004465157)) (lf 132503030849681) (lf 53331750363153) (lf 68726792233005)) (node (node (lf 87421711769747) (lf 131952670539816) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 1108007568553951430) (lf 2023635))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 125908377215173) (lf 1843297)) (node (node (lf 918828892453707908) (lf 3162419) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094009357) (lf 7315529805) (lf 62129454243913)) (node (node (lf 12147925125) (lf 3219847) (lf 12147925125) (lf 12147925125)) (lf 3959873587) (lf 132506252353741) (lf 1135037413527748780)) (node (node (lf 33537050976269) (lf 123157516910646) (lf 33537050976269) (lf 33537050976269)) (lf 1548349) (lf 14967070875) (lf 16443547861))) (node (node (node (lf 2617434119) (lf 3326221) (lf 2617434119) (lf 2617434119)) (lf 127005875314855) (lf 56630687948871) (lf 140752589668572)) (node (node (lf 1187857) (lf 3195205) (lf 1187857) (lf 1187857)) (lf 3288719375) (lf 8707854109071898083468) (lf 136904835916005)) (node (node (lf 10256632915856606773254) (lf 138548129792016) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 270246767524986900) (lf 14430150867) (lf 70926084186161)) (node (node (lf 34636831121431) (lf 126458065109076) (lf 34636831121431) (lf 34636831121431)) (lf 12685058205) (lf 68725987057693) (lf 8389615707))) (node (node (node (lf 40133315338247) (lf 3244315) (lf 40133315338247) (lf 40133315338247)) (lf 3837138962656239321096) (lf 1035945575865442438) (lf 486445941139210276)) (node (node (lf 3422724115) (lf 3342667) (lf 3422724115) (lf 3422724115)) (lf 16040583343) (lf 16040714439) (lf 136905372803241)) (node (node (lf 118209782145159) (lf 98966650126366) (lf 118209782145159) (lf 118209782145159)) (lf 279253966913945638) (lf 1098999269653364932) (lf 9445818464106941382832)) (node (node (lf 53328528793629) (lf 138553498501216) (lf 53328528793629) (lf 53328528793629)) (lf 12819325087) (lf 123709890863261) (lf 576529479968325692)))) (node (node (node (node (lf 9798992004) (lf 141304224751857) (lf 9798992004) (lf 9798992004)) (lf 99517145063557) (lf 42336097181701) (lf 12913153249393756454942)) (node (node (lf 13490266249) (lf 3162411) (lf 13490266249) (lf 13490266249)) (lf 483375) (lf 1044949476249731208) (lf 9076870068535266394310)) (node (node (lf 10182836931262867980292) (lf 3244397) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11879686289) (lf 101553310987325458780586000) (lf 139104396091621)) (node (node (lf 837756402579759250) (lf 109963242962996) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228341787) (lf 1108007568553853078) (lf 2056371))) (node (node (node (lf 11074117765) (lf 3260675) (lf 11074117765) (lf 11074117765)) (lf 30239321546759) (lf 117111747289221) (lf 70925010329681)) (node (node (lf 9961593105864873598982) (lf 3195197) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879686285) (lf 7315628109) (lf 57731273269289)) (node (node (lf 117108525670533) (lf 3342721) (lf 117108525670533) (lf 117108525670533)) (lf 12282405043) (lf 123709085524113) (lf 62129856700463)) (node (node (lf 103914386186381) (lf 136351656640566) (lf 103914386186381) (lf 103914386186381)) (lf 33538661785629) (lf 1810525) (lf 16712130775))) (node (node (node (lf 10134560903) (lf 3293455) (lf 10134560903) (lf 10134560903)) (lf 127005875298439) (lf 12027736550504854511622) (lf 6913040483)) (node (node (lf 1771031555610981269512) (lf 3342661) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 7449468967) (lf 7449747535) (lf 132506789404873)) (node (node (lf 14429642899) (lf 98966515908636) (lf 14429642899) (lf 14429642899)) (lf 103915996995749) (lf 14430134419) (lf 4169459615997977296944)) (node (node (lf 52228882882575) (lf 1736788) (lf 52228882882575) (lf 52228882882575)) (lf 16980091037) (lf 105181121531399715726917660) (lf 16980599003))) (node (node (node (lf 40134926016521) (lf 3211553) (lf 40134926016521) (lf 40134926016521)) (lf 97318121824421) (lf 44535120453641) (lf 130307497435301)) (node (node (lf 3025491222364862709779) (lf 3293521) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 26941189333009) (lf 16040714383) (lf 8855486620552901755048)) (node (node (lf 10067542152) (lf 125354929586206) (lf 10067542152) (lf 10067542152)) (lf 105015642742935) (lf 9003002017000365523092) (lf 1007667)) (node (node (lf 1297089471455674396) (lf 138553766936676) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 105015911309471) (lf 139103053717661) (lf 141304224768221)))) (node (node (node (node (lf 4630585349) (lf 17249050865) (lf 4630585349) (lf 4630585349)) (lf 125906229502117) (lf 55531042086981) (lf 123710025162959)) (node (node (lf 86321394720901) (lf 3309867) (lf 86321394720901) (lf 86321394720901)) (lf 1532079) (lf 181425459019852) (lf 9076870068535266164902)) (node (node (lf 12147925139) (lf 3211631) (lf 12147925139) (lf 12147925139)) (lf 16174686377) (lf 132505178595529) (lf 139104396091565)) (node (node (lf 981886983952621714) (lf 126455917625396) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819341499) (lf 8255152219) (lf 9224480056518695862450))) (node (node (node (lf 13221798021) (lf 3178761) (lf 13221798021) (lf 13221798021)) (lf 56628540137479) (lf 1026937276964839556) (lf 436900847076114464)) (node (node (lf 96217938927759) (lf 3326269) (lf 96217938927759) (lf 96217938927759)) (lf 15906218149) (lf 15906513101) (lf 66527500738633)) (node (node (lf 1237015) (lf 100065222246416) (lf 1237015) (lf 1237015)) (lf 12282388627) (lf 8855378520966094717072) (lf 132507192058063)) (node (node (lf 990878240020267148) (lf 125357748158536) (lf 990878240020267148) (lf 990878240020267148)) (lf 11658617006051033448476) (lf 68725718605909) (lf 16577650871))) (node (node (node (lf 11208351879) (lf 3277077) (lf 11208351879) (lf 11208351879)) (lf 1384489) (lf 127008023060679) (lf 59930162520133)) (node (node (lf 792713258540826760) (lf 3260743) (lf 792713258540826760) (lf 792713258540826760)) (lf 4058562945784431820814) (lf 7449862223) (lf 128108608430249)) (node (node (lf 12282159239) (lf 117658213859356) (lf 12282159239) (lf 12282159239)) (lf 1098981675319574676) (lf 51132995510293) (lf 132507191877809)) (node (node (lf 105014032031895) (lf 131955757547606) (lf 105014032031895) (lf 105014032031895)) (lf 9298010295745849426076) (lf 123709890977949) (lf 70926889607261))) (node (node (node (lf 9731907719) (lf 3326241) (lf 9731907719) (lf 9731907719)) (lf 128104984289447) (lf 468418346611163144) (lf 9003056068993060733092)) (node (node (lf 10403111059) (lf 3342685) (lf 10403111059) (lf 10403111059)) (lf 62125695672361) (lf 62127843434569) (lf 1941613)) (node (node (lf 1212552) (lf 1294366) (lf 1212552) (lf 1212552)) (lf 1107989974220161174) (lf 47834326425623) (lf 67076786634802)) (node (node (lf 55528357437477) (lf 1884262) (lf 55528357437477) (lf 55528357437477)) (lf 17248542909) (lf 9298167940976811344028) (lf 9445872513900345131228)))) (node (node (node (node (lf 4630683653) (lf 17249018081) (lf 4630683653) (lf 4630683653)) (lf 1026919682631073957) (lf 11953940565911115702276) (lf 122609976598687)) (node (node (lf 112711552868493) (lf 3244337) (lf 112711552868493) (lf 112711552868493)) (lf 4094042157) (lf 14631420108) (lf 66527500755045)) (node (node (lf 117110136283283) (lf 3342703) (lf 117110136283283) (lf 117110136283283)) (lf 1466419) (lf 132505178595473) (lf 139104127393965)) (node (node (lf 51131384569883) (lf 1474612) (lf 51131384569883) (lf 51131384569883)) (lf 16845889723) (lf 4501428942933745877018) (lf 16712114357))) (node (node (node (lf 2617319431) (lf 3178765) (lf 2617319431) (lf 2617319431)) (lf 100617059377319) (lf 43435608825863) (lf 576514084792041504)) (node (node (lf 113810124955783) (lf 3309887) (lf 113810124955783) (lf 113810124955783)) (lf 8707709976289488437388) (lf 13758931085) (lf 66528037642281)) (node (node (lf 30238650327047) (lf 125353990062096) (lf 30238650327047) (lf 30238650327047)) (lf 33538661834773) (lf 6107603027) (lf 131957436039342)) (node (node (lf 1302559) (lf 138551887888456) (lf 1302559) (lf 1302559)) (lf 16980091067) (lf 68725987057749) (lf 136905708437736))) (node (node (node (lf 13356032135) (lf 3277079) (lf 13356032135) (lf 13356032135)) (lf 26940786647049) (lf 118211393151111) (lf 59930162274341)) (node (node (lf 936845489248239752) (lf 3195211) (lf 936845489248239752) (lf 936845489248239752)) (lf 12819226791) (lf 14966989007) (lf 136904835899593)) (node (node (lf 118209782145171) (lf 131951865233436) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 50583239688212) (lf 9445818464107210014928)) (node (node (lf 999903581552459926) (lf 125359358771296) (lf 999903581552459926) (lf 999903581552459926)) (lf 1432179320012849182) (lf 123709890928845) (lf 68727731888189))) (node (node (node (lf 13490004103) (lf 3260709) (lf 13490004103) (lf 13490004103)) (lf 128104984289417) (lf 128107132035271) (lf 61029808365639)) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (lf 97318524493969) (lf 62127843418185) (lf 68727060930637)) (node (node (lf 10404368998033204142098) (lf 116559507521576) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813353) (lf 47834259308566) (lf 2007251)) (node (node (lf 29140078338053) (lf 2031736) (lf 29140078338053) (lf 29140078338053)) (lf 140750240579760) (lf 1826911) (lf 9335178535360133824700))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15ea501c4410af5 0x26b2502c4470c0a 0x3a503c9ab0d4a 0x282e03b8a098106) (w 0xdce1b9878906f5 0xd4e1a9878106b9 0xd4a1bdc32f06ed 0x15f2096c12d041e)) (q (w 0xad40da4a0d8a7a 0x1db42ac4a0f8566 0x1acc3334a118fca 0x1222509c6f90822) (w 0x21c0074a158dae 0x29250cc07f142f 0x1dec3fe4a1b897e 0xf1c1ab47fd9002))) (q (q (w 0x287622085809003 0x19d633a877d0cf5 0x30a33dc27507f9 0x1e4c34842e985d2) (w 0xd421a4a1f8f12 0x1fdc2b3856b0e1e 0x28862a487a30f9e 0x15a2511c7750af9)) (q (w 0x15aa2b4c5710efe 0x15c63d187f70f1a 0x28960a1832106d1 0x3a513c53d0ab5) (w 0x3a514c117024e 0x28b60a58a2b82a2 0x28be29e81430afd 0x16262c487870b1d)))) (q (q (q (w 0xd5a2c7c61708a2 0x10a42b64a318ef2 0x246c4444a338266 0x267438789949113) (w 0xfb414c499d9332 0x193c3424a3587ce 0x28e6095856a946f 0x1ef43c187f91401)) (q (w 0x270437289fc9477 0x28fe4098a00947b 0x1f0e3e187790f81 0x212c520c92711bd) (w 0x290e00080af092e 0x27fa488c91b1221 0x1bac3e14a45947e 0x29263b88664948f))) (q (q (w 0xd22525c6e30ce1 0x115c34a4a4d8702 0x16741c98184949f 0x16763db8376830b) (w 0x1ef2528c4570b19 0x10842b34a538f32 0x28e63d58a3894ab 0x219252bc4590b11)) (q (w 0x1b943e14865924e 0x253c095895494b3 0x2976184829894b7 0x297e16882cd06cd) (w 0x101a530c4210ad1 0x13143ff4a63862e 0x299e296864a94cb 0x2772526c3211499))))) (q (q (q (q (w 0x1c3c3fe4a698f5e 0x1e643d189ca94d7 0x267c09589ce94db 0x225c47f88e494df) (w 0x1ef2538c291092e 0x9141bc4a738f5e 0x29de3d887bc94eb 0x1efa53cc33306ad)) (q (w 0xc5c1ff4a7b8dd6 0x29fe22c800e94fb 0x1fea540c20906a5 0x2a163d28a838792) (w 0x226614888351131 0xdca543c5470ad5 0x2a2e1f58a89848a 0x1fea546c7730cc9))) (q (q (w 0xa62547c3d30f4a 0x4944c84a918fa2 0x123252dca5b0246 0x2182549c48b0966) (w 0xaac14c4861906a 0x17c438a87fc952b 0x2a5e19b800e8e2b 0xdca54cc3d306ad)) (q (w 0xc5c1444a9b847e 0x2a7e37b87fc953b 0x295a550c53d0ab9 0x174c24f4a578c26) (w 0x1622552c5df1547 0x1e541bc4aa78c32 0x3cc0ed4aa98f0e 0x2aae3ba855c81e7)))) (q (q (q (w 0xfca44bc8970521 0xa1a556c39705be 0x1d02557c6d70492 0x2a5c1bc4ab189ce) (w 0x2ace12387b508b6 0x13942d084bb093d 0xa2255ac6490c96 0x101255bc3090412)) (q (w 0x53c0074ab9862e 0x48c0bb4abb82b2 0x2afe3db8378957b 0x2a6619787a51531) (w 0x55c560c14d001d 0x1ba418b82869587 0x2b1e56189b2958b 0x2982564c3cf080d))) (q (q (w 0x4640074acb8bda 0x5ba567c129159b 0x18c0bb4ad1811a 0x2b56046817495a7) (w 0x1e5a56bc79d0f7d 0xb641fe47ef8fde 0x4540074ad985be 0x5da56ec12115b7)) (q (w 0x2b0c50c8adf8242 0x45450c4ae1829a 0x2b8e570817502e2 0x1882572c4bd0e49) (w 0x109c33b4ae78b4e 0x2bae3ba834695d3 0x224c576c9211055 0xadc3924aef800e)))))) (q (q (q (q (q (w 0xa22578c6710cee 0x2bce39282b1056e 0x2bd61e083d10531 0x125c0038aed11c1) (w 0x2bde190834495db 0x198a57cc92111c1 0xcbc1ac4afb8ed6 0x62c2ee85ac95fb)) (q (w 0x2c0638d867095ff 0xa62581c32106cd 0x20ca1e1c3c307aa 0x1d6c57243d5906a) (w 0x19cc14486770562 0x1dc4330475b8422 0x29e241ac5591067 0x7ec132411b8236))) (q (q (w 0xa62572c6b514f3 0x42c2ad4b05866a 0x1aec3324b078b82 0xf942004b0983f6) (w 0x26a437c89ac9617 0x2c3e29e857a961b 0x1014588c3cb1469 0x142c31e4b13880e)) (q (w 0x2c5e2088558962b 0x20ae416882b000d 0xffa416c79b0ce1 0x156a58cc2df05b2) (w 0x1d9a58dc3490eea 0x6240ef4b1d89e6 0x26dc37c89ba963f 0x263c20889949643)))) (q (q (q (w 0x2c9625587e49647 0x2c9e1268b0506ed 0xa62594c32f06a9 0x1b0423b4b2b8486) (w 0x2bbc1484b2d8a0a 0x2cbe10b8b2895df 0x27c4598c4110abd 0x14142394b339382)) (q (w 0x224e4498290966b 0x1f9259bc77306cd 0x1f9259cc55b0eda 0x1dac3304b3b8ede) (w 0x2cfe35d89ec967b 0xa62470c8e1092d 0x1db43f44b418776 0x18fa5a2c5591687))) (q (q (w 0x1acc2394b478a0a 0x2aac1a44b498822 0x2d3601983569697 0x24e25a7c2b306ad) (w 0x6f25a8c5050a16 0x1c743394b53812e 0x209c412800696ab 0x209e2e08638904b)) (q (w 0x25425abc5ff0c71 0xc841b54b598b82 0x2d76015800e96b7 0x3a5afc4310ced) (w 0x1e041bb4b61806e 0x7ec35d826896c7 0x2d9e0c381b896cb 0xd1c5b4c76f0fd1))))) (q (q (q (q (w 0x218e492886296d7 0x36a5b6c5051381 0x10c42b44b6f8626 0x4740c380fc96e3) (w 0x1eb451f87ba96e7 0x204c3dd4b758d1a 0x2de63cc8a0096ef 0x3725bdc08301b1)) (q (w 0x17bc2b54b7d8116 0x2e060c581b896ff 0x27025bacb7916e9 0x3fc0b84b79811e) (w 0x262c0478b331707 0x16fc3cd857f026e 0x5d25c2c37f0a7a 0x14f42bf8b87826e))) (q (q (w 0x2e2e40e89fc9713 0x5c25c2cb851711 0x42c1a34b8995ba 0x25925c7c3b3171b) (w 0x15fc09b8b8f1712 0x14f4190805f0872 0x2dd44ee8439170a 0x273a5c2c79d139e)) (q (w 0x42c5994b8f8f3a 0x17c0aa8b8912ca 0x2e265c785bf0f36 0x25245c8c08b1315) (w 0x7a40fd8b9382ee 0x3fc4fe8b471426 0x25dc4e08b33103a 0x16fc3cd880313e2)))) (q (q (q (w 0x115c5c78b89168f 0x2e164d98b75170a 0x1eb40a983eb16c5 0x2cec1d9834a96c7) (w 0x2b8c37c80ff12ca 0x2d1c40e89fd02e2 0x16fc3cd89f11006 0x27c40fd879d139e)) (q (w 0x181c2c04ae38f36 0x2b8c09b815b13ba 0x2b8e21c89771316 0x2b8a5a3c6f90fc9) (w 0x2dd45c2824716c6 0x2d8e2a3858a95c7 0xe861d183a10f2d 0xe8e38083b10fcd))) (q (q (w 0x1efa5bac06302d9 0x2b8e34687ad15c6 0x184424b8a4111f1 0x2dee04b8b7a9483) (w 0x5da061c2e10185 0x61c0ee4b85811e 0x2e3e3b6857a9713 0x267c5cac79f0f7d)) (q (w 0x2b8e571868d0f5a 0x2df25a0c3c51681 0x1eb43e04b7d8632 0x2b8e57187c18d1a) (w 0x27a25cbc4090ad1 0x1f045718b99903e 0x2e6e2a3856c8f83 0x198a5cec15306ed))))))) (q (q (q (q (q (q (w 0x2e861a48b9f8ee6 0x8825d1c2e10189 0xaac2034ba58556 0x2e9e1ab80330442) (w 0x101420083031681 0x2eae2e58a269753 0x1e243fc866b06a9 0x1e7c3e187bd0f06)) (q (w 0x1e3c1558354975b 0x3725d7c2b10ff2 0x172c2ad4bb1816e 0x2ed63ce87bc9767) (w 0x194c34a4bb7903e 0xa625dcc7ad0d8e 0x2ef61f28bbb87d2 0x2efe3cf881f14e5))) (q (q (w 0x2ca25e0c6170b0d 0x161a5a6c32f169a 0x16325e1c54d0c26 0x1edc0af8bc58a9e) (w 0x2f262a5800e978f 0x2f2e1de83cb0531 0x65a5e6c4090cf1 0xabc0da81bd0bae)) (q (w 0x249c4634bcf880e 0xcc41108354918f 0x2e9c1aa4bd1852a 0x17402f8378974f) (w 0x2f56273873e97a7 0x1a225ebc2b50379 0x1b4c3df4bd98ee2 0x2f7616f825297b7)))) (q (q (q (w 0x2f725efc05102e9 0x16341bc837717a6 0x2f7c1294bdd82b6 0x2f861bc837705be) (w 0x49c0bb802906b1 0x2f9640f87c297c7 0x193c584c4111611 0x101c1f48bca97cf)) (q (w 0x2f2c5854be9880a 0x2fa418883050532 0x2fae290864a9617 0x5ec2cf4bed8bca) (w 0xf245d68ba682f7 0x2fbe2378750974f 0x289a0bdc54302f5 0x1ec44d94bf18216))) (q (q (w 0x267c5d38a0097e7 0xc4451a4ba7903e 0x2e9a5fac401080e 0x29ba5d3c7890ef2) (w 0x27745fbc9651756 0x7cc1334bf981fe 0x1a6c0bb835900c6 0x2ff6327868897f7)) (q (w 0x2fda5ffcbab12c9 0x27745fd80ff0246 0x8c43d787890ef2 0x2fee28d864897ef) (w 0xdfc5d38bf7133d 0x2e9e5f2825717e6 0x267a5f9c6190c91 0x30063de8bf78f3e))))) (q (q (q (q (w 0x185c3244c03903e 0x301e24f8c058a36 0x302629385e70c95 0x184c605c5d70c8d) (w 0x27c2603cc09180e 0x2f9c4f74c099612 0xa641f2837497cf 0x3036182831104a6)) (q (w 0x2fa44ad85cb17e1 0x2f844e98157181a 0x302432789a917ba 0x1dfc601837f17ce) (w 0x11a437787990f02 0x95c40f87bd0f36 0x1e745f289cf13a7 0x2f8640f8ba70f7a))) (q (q (w 0x24243858508cd 0x17ec09a8499084a 0x5dc2d080f10366 0x234324864b02ea) (w 0x21c56f41b38a5e 0x26cc1bf899e97cf 0x30260fd86629807 0x27c432786f9133e)) (q (w 0x1e7c3cd87991402 0x2f8451e881f0f7a 0x2e9e5f2869b174e 0x27da5f0c6f90fcd) (w 0x1be43334ba7974e 0x27c40fd8411181b 0x28044e789c113fa 0x1b1c366869b17ee)))) (q (q (q (w 0x1ef43ce87990da6 0x303e3d6881f0f86 0x56c2c6868d06f1 0x14401380909823) (w 0x304e0ba817106f2 0x30560ba802702e1 0x1b1c60bc79b0f7d 0x1b343e14c198f5a)) (q (w 0xd4a60ec81b1837 0x45c5054c1f8246 0x2e9a610c17502e2 0x142423c4ba7981e) (w 0x1012611c06f181f 0x2d0451a8c2585b2 0xc3c51a4c27878a 0xbaa614c401080e))) (q (q (w 0x309c51a8303016e 0xbae61483c51682 0xa62613c78f06ad 0x101c1f283e90622) (w 0x172c2ac4c2b8802 0x9341ba4c2d8822 0x30c65ec857e985f 0x15ac2b480f916c1)) (q (w 0x30d61f282989867 0x199261bcbd3001d 0xa41a94c398812 0x6240dc4c3b804e) (w 0x94c0ab8c20987b 0x93c5144c21863a 0x2ca41ab82ab1842 0x26ca610c257065e)))))) (q (q (q (q (q (w 0x30844ff8c3f8706 0x2b641fe84011042 0x28a41258b4095b3 0x2b644ff83831366) (w 0x1b0c35689b88497 0xcbc5f18ac295b3 0x2d742b64c2182e2 0x26ca5aec7950666)) (q (w 0x92c4ff83831842 0xcbc02882508497 0x942610c35702da 0xb7c1b78c4180b6) (w 0x310e38787f886df 0x2d045948a95080d 0x284e50989fc988b 0x311e4eb84411375))) (q (q (w 0x31264e7853d13b9 0xfdc6108bdf1451 0xe0c4d983e5188a 0x92c16f836f13fe) (w 0x11042bf424b84ae 0xfde16d8a9486df 0xfda54ac0530d29 0x101c1ab835d0662)) (q (w 0xde43db89dc86bb 0x3112610c32f1586 0x31161f483e51032 0x31245008bb312c9) (w 0x3fc091812b139e 0x2f8c610857302e2 0x2f8c5618c45065e 0x4ac2b64c21865e)))) (q (q (q (w 0x30845638372988b 0x30861c1832f17c6 0xff2624c6990de5 0xfec5d84c4b87e6) (w 0x313e5d389fe989b 0x1e4c1aa4c51987e 0x102423c4c538efa 0x1df43c9835898ab)) (q (w 0x1eac2a38c4498af 0x316e260872698b3 0x24262ec7650c96 0xb9c62e85330a5a) (w 0x192a62ec305080a 0x14b43b34c5f896e 0x13140534c618db6 0x24429980db0eca))) (q (q (w 0x101417282e718c2 0xf540034533860a 0x1014173876487ab 0x1a52630c711060a) (w 0x318e32986c50f66 0x11e2632c2b10cf1 0xf642004c6780de 0xc145a04c69874e)) (q (w 0xfa4612837498d7 0x1de41b88c2098db 0xf941fb437198a2 0x2d04200840706a6) (w 0xcbc0b8837118da 0x92c610437198a2 0x304a125cc51174e 0xc3c56181751432))))) (q (q (q (q (w 0x100420383e50532 0xdc45a08127022e 0x92c3bc8c6d04ae 0xdc6628832f189e) (w 0x27044a484111845 0x27c44fe8a191416 0x1afc35c89ec9827 0x273c0a68c131843)) (q (w 0x28a2609c17102ee 0x2b0c0ba837900a2 0x304c636c32f024e 0x1ea43d583711042) (w 0x313c628824b0ef2 0xdc612783788497 0x10141dd83c51775 0xbe44a44bbb880e))) (q (q (w 0x2b0c0418c1393fa 0x1de4636817102ee 0x45c5058c12989f 0x2f8c561817102ea) (w 0x2eec410832f189e 0x2592627c24b05da 0x1e7c4ff4c518b96 0x31be53989fe98db)) (q (w 0x5a4005853318b9 0xf1c1e48b41146a 0x1014637804f078a 0x14ce6368177080e) (w 0x27e404182f91289 0x13c0a78a73001e 0x31be29e836e98bb 0x31c64e789dd1382)))) (q (q (q (w 0xd644fb82210dbe 0x1ef43c487ad17c6 0x317409b89ff0f86 0x14cc20383c518da) (w 0x5dc12b82ed189e 0x147406d4c5d8496 0x177c2e980a7093e 0x2f8c1ac89451866)) (q (w 0x2d045ae82f905ca 0xf141e3840513f2 0x5dc02782ed080e 0x2d763368220928b) (w 0x1e242b68be306b2 0x25143e187bd0f0e 0xbb420383c504ae 0x95c2998c6d18ba))) (q (q (w 0x14ce12582ed189e 0x1f0c09b86e518e1 0x31c429780dc8dcb 0x27dc17286e51826) (w 0x29cc3de87ad1682 0x4ac0b5835113fe 0x101420381370a66 0x2fe2297c24b05da)) (q (w 0xd4453983c70676 0x5c44ff82ed080e 0xf24500824b0a5e 0x92e12582ed080e) (w 0x92c1a8c81f13fd 0x14be05b81e28497 0x92e6278c3f0495 0x14ce3d4821b06b1)))))))) (q (q (q (q (q (q (q (w 0xde2372c2e306e9 0x2516197837b05be 0x30ba5fcc64f0d0d 0x1ed41bd4c2f8f6a) (w 0x30fe22d848c9867 0x5a25a7cb4f06b1 0x78a627c00b0012 0x31761f8837305c2)) (q (w 0x2ff2636c2d906e5 0x109c1104c718882 0x29da639c3590ada 0x27ea63ac79f103e) (w 0x272263bc94705f2 0x123263cc93b05f2 0x35a63dc52d0d9e 0x24e263ec05100ae))) (q (q (w 0x24fa63fc9bb05f2 0x1012640c9ed05f2 0x16c1ba4c83946a 0x321e2f0856a990b) (w 0x32261258385133d 0x3a645c24b133d 0xefc14c4c8d80a2 0x42c5d94c8f879a)) (q (w 0xa4c14b83d69923 0x322664489fe9927 0x31b61f48c6d0809 0x5dc64ac02b0ad9) (w 0x1e1c3bc8129192f 0x326e1f583729933 0x30744fb89d31479 0x6cc60949d38e86)))) (q (q (q (w 0x1e743cc824b0da6 0xbb420387c30f7a 0x42c2ae41b3974e 0x26fc5f4841112c6) (w 0x28f629e82ed13de 0x259260ecc2d13e1 0x28f44e08c1d17d2 0x1e6429e89d30366)) (q (w 0x1f0c3d887bd0f36 0x322c6448ba705da 0x1ec43de879d139e 0x6ce644881f1912) (w 0x1dfc3c08c1117b9 0x27743d88a730f86 0x95c64481b3103e 0x266c1c1898c8367))) (q (q (w 0xe141bf89ae9337 0xb94647499b9336 0x92c0d98c02935f 0x92e1bf89b28367) (w 0x31ea4e9c6690fed 0x2be44644a3d88b6 0x1bfc57cc41d092e 0x1afc4dd4ba78df2)) (q (w 0x31ac6154c1d8d86 0xc442034bbb9776 0x1e2c33c4c6b878a 0x1002644c7f718f7) (w 0x28021aec3c906ba 0x2a443fd4c8b900a 0x26fc20889ee993b 0xcbc1998168993f))))) (q (q (q (q (w 0xbc15a82209943 0xba627782e89947 0x2e8a277c0311435 0x15c0614a1b80ae) (w 0x2e8e3cf8b288187 0x2bf2652c7b106f5 0x1ebc56b4afd8f3e 0x32a640d8a58994f)) (q (w 0x28c2400c1231001 0x5845454a318f12 0x2a2e0408aae82c3 0x2d52557c7a715d1) (w 0x1ec45ce4ae98f42 0x2d7e3d38b5e96ab 0x31c25cec7ab1889 0x1e846444c458d42))) (q (q (w 0x2ebe1e88bae98e3 0x3042593c7b5164d 0x182c0bd4c118f66 0x1d6e3cf875a82f7) (w 0x1a5e7c295179d 0x20a400348319062 0x1e41780069053 0xa42417c88f0521)) (q (w 0x2254148488f9122 0x2246454832c8523 0xcb244ac8ab0659 0x237424b432d914e) (w 0x22a646f8496914f 0x125a455c8e3092d 0x239c24b48dd91ca 0x237e4838650892f)))) (q (q (q (w 0x1942471c90b0ca1 0x242432848e5920a 0x1946481865091cf 0x1f32481c9290f99) (w 0x24ac3e64905925a 0x1f3649187cc920f 0x2342424c9251091 0x249441748d1924a)) (q (w 0xcb6492832c905f 0x1942453c925114d 0x24943e64651924a 0x21ee493887a8f9b) (w 0x20a2457c927115d 0x249c4474829924e 0x22a649388a8911f 0x20ea472c92711c9))) (q (q (w 0x248442a483b9242 0x21f6490887c90ab 0x2322443c921110d 0x248446a48c99242) (w 0x237e49088de91ab 0x232a43fc91b10fd 0x246c42148cb9236 0x228648d88a09087)) (q (w 0x1a46bc91b11ad 0x246c14840079236 0x22ae48d88aa8523 0x213a422c8ff1089) (w 0x23fc42c484f91fe 0x21d647f887490b3 0x2362466c8ff1199 0x23fc47748d991fe)))))) (q (q (q (q (q (w 0x23f647f88fc91df 0x2372418c8ff1061 0x230c46048dd91fe 0x214646188509183) (w 0x21aa441c8c31105 0x230c446486b9186 0x20f6461883c911b 0x22da42dc8c310b5)) (q (w 0x230c42348b79186 0x21de4618876908f 0x2d32452c8c31149 0x1e945d748c38f3e) (w 0x2426593837291ff 0x308a485c49b1441 0x1b843ad491b8d82 0x24861e58bce8eb7))) (q (q (w 0x2e82491c7b717b9 0x1bdc33c492583f6 0x16bc3c889278fda 0x24a63d385690ada) (w 0xd12495c1fb0ccd 0x28f2496c1fb151a 0x10a40074a2180fe 0x1b0c35c89b6947b)) (q (w 0xc941918aee964f 0xd341a381f9169b 0x2d3c0148220975f 0x50c1b44bcf86b2) (w 0x308e3da869497bb 0xaec3fd4c89848e 0x12f43c68cab8e46 0x15c43d1856b0ad2)))) (q (q (q (w 0xaac1124cad8bc2 0x92436b8a8b050a 0x32c61908346995f 0xccc1ac4cb38702) (w 0x1ba42464cb58422 0x110c4154cb78a5a 0x32e62be85810a8a 0x32ee306860b11b9)) (q (w 0x32f64f884111381 0xd6265fc157001d 0x1e94660c32f041e 0x266435889949987) (w 0x27c435889fc998b 0x26a435889ac998f 0x270435b89f09993 0x1ac435e89b69997))) (q (q (w 0x26a435b89a0999b 0x27bc35889fa999f 0x1a7c35889f299a3 0x32ae65587f699a7) (w 0x32aa51ccbc91471 0x265266ac567097a 0x1d4a66bc98f0d6e 0xd1266cc6bd0a12)) (q (w 0xc3c61a4cdb83f6 0x337620384010606 0xc0c66fc3e90809 0x15ba670ccdd191e) (w 0x1dbc66d4ce38812 0x31f41bc4ce597c2 0x35a673c7b702ce 0xd52674c2db05ca))))) (q (q (q (q (w 0x2f441988ceb8066 0x23fc16d829917a3 0x33b61ae84070802 0x33be1a98ca30379) (w 0x33c6331876b0fc9 0x33ce2a0853f15d9 0x199267ac50508f1 0x3fc3b8835303e6)) (q (w 0x1c8a67bc55f0ab2 0x1fec1aa84c1056e 0x33e63c187890ff2 0x2a42555caab068d) (w 0x2a463fe87fb0562 0x33ee116823315dd 0x33b61e487a519d9 0xd5c01982b70441))) (q (q (w 0x1ff43fd878f06aa 0xcc45e8835699fb 0xc3c181829897a3 0x13e4280849699ff) (w 0x3ae075817e9a03 0x18e2681c78d0b19 0x153457f4d058c06 0x1c3257fc7cf0c3a)) (q (w 0x157a683c8dd1226 0xca41b44d098956 0x34362d885589a17 0x2a7a687c23d04c9) (w 0xa3c1f14d118b5e 0xfac4bb43df87be 0x16c468243e39366 0x1fe426087229a27)))) (q (q (q (w 0x345e32b87769a2b 0x34660f9806304d9 0x1a2268dc4bf014d 0x11542434d1d8462) (w 0x34862f58a549a3f 0x18fa691c22f06d5 0x1be43304d258a02 0x20bc45683b69a4f)) (q (w 0x101a695c38d1a53 0x16fc6784d2d9046 0xa4445e4d2f8df2 0x34ce1c48d3187c2) (w 0x1f9269ac0ff0ad5 0x10d2695c7ed1a56 0x162269bc4bf0062 0x1f243f44d398c3e))) (q (q (w 0x28ca69ec3ad1a77 0x32f42ac4a338f56 0x350651a84029a7f 0x350e17d882f1135) (w 0x23a26a2c01f0ccd 0x35262888d47914e 0x352e3d984570b0d 0x233a6a6c2a10e15)) (q (w 0x353e00f841b07aa 0xdb26a8c32f06ad 0xd9a6a9c2c50586 0xa7c3f64d55858a) (w 0x1c0c20b88349aaf 0x356e02486889ab3 0x357616482c317f1 0x198a6afc3c906b5))))))) (q (q (q (q (q (q (w 0x135c3424d618c9e 0xf241e389629ac7 0x1e941e48d509acb 0x356e0238d5a9acf) (w 0x35326b4c4a30835 0x35044bb4d4d894e 0x35ae1c883e09a83 0x35126b6c64f0cc1)) (q (w 0xf245944d4583fa 0x205c4d64d6f8f4a 0x12bc3334d719362 0x226448a4d738952) (w 0x35de40b89fc9aeb 0x28026bcc5571a9d 0x115c3474d7b9aee 0x35fe37b87f69afb))) (q (q (w 0x1f9a6c0c7050ccd 0x1dda6c1c705053e 0x1f9a6c2c7db0cb2 0x193c3bb4d87967a) (w 0xb1416381d29b13 0x1c1457d8d829b17 0x363638b82209b07 0x355a6c7c01d04d1)) (q (w 0x151c5284d578542 0x364e3db837a9b23 0x36564a4831b13f9 0x365e25184a71421) (w 0x366646e89130e11 0x1a426cdc7c70fd1 0xffa6cec739049a 0xfac1ff4d9f87d2)))) (q (q (q (w 0x47c5a78c729b43 0x31ce51987ab0666 0x1edc22c81670b19 0x369611382689b47) (w 0x19926d3c53f0ab1 0x151c6a54da98c9e 0x36b622b848c9b57 0x148c24f4daf8d9e)) (q (w 0x12ec21a4db18a2e 0x47c6d9c56b0ada 0x1f443fc4db58016 0x2bd438b87f89b6f) (w 0x14fc6864db98532 0x2cfe3608b3e9a1b 0x1d4a6ddc7350e99 0x17ac24f4dbd8df2))) (q (q (w 0x2ea41738b409b7f 0x18fa175cc2905d6 0xc1414c45038a06 0x16fc4d84ba98622) (w 0x33dc1d38b449b83 0x16fc37c88349b87 0x37161e38352906b 0x123a6e3c451093d)) (q (w 0x1f1c3f24dc9884a 0x2a4c21b848a9b97 0x1a3c17182509b9b 0x2a4c29c4dcf8d2a) (w 0xac2424dd1891a 0x10dc2424dd3891a 0x375e08f856c9bab 0x1ffa675cceb06ad))))) (q (q (q (q (w 0x13c2434dd9856e 0x11640b385889bb7 0x377e2a7800e9bbb 0xd526f0c56506b5) (w 0x1e243fc8ceb1b1a 0x138439f4d8d8f06 0x11cc268863c9bc7 0x10f46b14de589ea)) (q (w 0x103438186609ac7 0x37a625e84349bcf 0x1c2420e88cd1225 0x1c0c20b8a109bd7) (w 0x37be11b836a9bdb 0x37c626784cb0d09 0xdd26f9c6090c79 0x1f043484df5847e))) (q (q (w 0x37de07b81968f83 0x17de2fe849b0bed 0x17f6003885f028d 0x36c06e8025014d) (w 0x37e628a8648804b 0x29a529c81114a5 0xabc01684c30362 0x119a016c0d901ba)) (q (w 0x1e742b641b189ca 0x37ee6278134855f 0x45c6fec07f001d 0x5da6ffc17102ea) (w 0x37fc700c087024e 0xd763d2835c9bff 0x17842b44e039032 0x381e38787f69c0b)))) (q (q (q (w 0x5d409a800d0121 0x337a704cc1502e2 0x30ac1df8c8f1752 0xdc63da83709c17) (w 0x11d2706c15b02e1 0x14c2324e0f8822 0x162c2c686171c23 0x3856293849e9c27)) (q (w 0x1ef254ac0511529 0x56c2c54e179026 0x386e2e386389c33 0x38764c186b1130d) (w 0x382a70fc24f001d 0x141431e4e0b902e 0x388e04181769c43 0x2dc0ed4e258242))) (q (q (w 0x385e3cc8e169c4f 0x1632714c43b11c1 0x34ba715c15b1552 0x142c3a94d2f9012) (w 0x38be36f8c169c5b 0x162c718c4e508c9 0x38ce3d7854f0b1a 0x1dc71ac15102e9)) (q (w 0x1cac21e86849c6f 0x38ee08b800e9c73 0x1dc71ec15902e9 0x39060a18a0c9c7f) (w 0x390e4be86ab1309 0x2d7267ccd8d19f1 0x13c0bb4b5d806e 0xac0bb4d8d82e2)))))) (q (q (q (q (q (w 0x391e62b86769c8b 0x392641288c50839 0xd64725cb4f0441 0x393e38e87fe9c9b) (w 0x280a728c7ab06ad 0x85c3394bd997b2 0x1af44c34e538e26 0x395e3d687ba9cab)) (q (w 0x39663478ae30d21 0x5b272dc6530ce5 0x20b272ec1210106 0x1b9272fc6c70ca6) (w 0x151c2c646e585ce 0x1ec46428ca49cc3 0x13cc3b24c85865e 0x399602d82529cc7))) (q (q (w 0xef61de8cff1625 0x1eb436386531cb1 0x1eb436387ba9cb3 0x39a63ac83fe9ccf) (w 0x30a2735c64f1a4d 0x2d3c5ae43bd877a 0x39be20886649cdb 0x159a738ccff07f9)) (q (w 0x14b43b44e73884e 0x39de54884069ceb 0x198a73cc1671cc1 0x192273dc64f0d3a) (w 0x16642ad4e7d8a5a 0xe741fb45998b2a 0x15aa73fc4070802 0x1e74740c567006a)))) (q (q (q (w 0x3a160428ade9d07 0xd4c1ab833316c1 0x2c560f48b149d0f 0x181c744c1e70c71) (w 0x4bc21485689d17 0x162c3bc856a9d1b 0x3a46229868e9d1f 0x35f2749c21106a5)) (q (w 0x1ea465a4e958f66 0xe641e38194996b 0x3a5e3d9858c8733 0x24a274cc2b70439) (w 0xc5c5644e9b884e 0x3a7e04781729d3b 0x1fea528c7b314a1 0x39fc1a94ea1879e))) (q (q (w 0x3a8e213856c9cff 0x3a963d185ef0ffd 0x321a6eacdd31ba9 0x14743244c878f46) (w 0x162c272858c9d4f 0x3aa6045816c89cb 0x3aae2b584bb0ad9 0x15a2756c79f06ad)) (q (w 0x1742c54eaf8bbe 0x153424f4eb18b0e 0x2a4c2c6858909be 0x14402d87af091a) (w 0x3ad602d858c9d67 0xd1c0f980ff1251 0x1f41434929868a 0x3a8e3d38ea29d6f))))) (q (q (q (q (w 0x2dfa690c7a31a41 0x151c5bfc7a3024a 0x3aee51a83fc9d73 0x122a75ec3171d6d) (w 0x1e847034ebf88b6 0x3b0662f87fc9c0f 0x1dda761c8190c8d 0x14843224ec58642)) (q (w 0x3b1e18b87688c8b 0x4ac764c4270ad1 0xccc2a780fc9d97 0x127a766c14f022e) (w 0x15aa52bc58f14ae 0xb7c2024ecf8a96 0x1c3c6db4ed18506 0x5d402d82849b6f))) (q (q (w 0x3b562a58ea29da7 0x2a0a76bc6530ced 0xc542034a839032 0x310e3d08c429db3) (w 0x1fda76dc08f0919 0x12cc25b85670f1a 0x21c2434edd8f46 0x3b8636a87be9dbf)) (q (w 0x1a52771c54f14a1 0x115c3d78dcf1d66 0x48c0b84eb38da6 0x14ac04e80de9dcb) (w 0x3b9e42a88b08a57 0x121a774c73b0ec1 0x5642c4807f09be 0x3bb609181b89dd7)))) (q (q (q (w 0xdaa777c2490509 0x4ac5434ef1826e 0x3bce113826a950f 0x19c277ac54d0b15) (w 0x1dfc3c886771d32 0x3be6296848e9def 0x5d276ac1191da9 0x3bf60ab8efb80fe)) (q (w 0x35fa77fc81514d5 0x159a6bfc6610b5e 0xde2780c5e10f46 0x1eac1ac4f03848e) (w 0xd40b94f058256 0x14c7154f078056 0x188a715c7b700a2 0x1ec456b4f098936))) (q (q (w 0x3c363db8b629e17 0x1ffa787c12b1acd 0x1ea41ac4f118b5e 0x45c1ac4f13865e) (w 0x5d278ac7a90422 0xad410e4f17811e 0x3c6e1088f129e33 0x377a78eca2306d5)) (q (w 0x1ecc2c4858b08c2 0x3c7e16e873e9bbf 0x3c86108833106a9 0xa1a52ec2fd14b9) (w 0xdd2791c2430602 0x1e643df4f258f6a 0x14f42bf4f278f5a 0xd42b284369e53))))))))) (q (q (q (q (q (q (q (q (w 0x1a4c3d984629e57 0x165424b4f2d8d22 0x1ecc6c84f2f895e 0x3cc601b821c9b23) (w 0x38e2799c6531911 0x4341ea4e398d4e 0x16fc5a24f35820a 0x3cde1ce8194968b)) (q (w 0x3ce628a8521093d 0x3cee35586bd13e5 0xa6279eca2306d1 0x54c0604f3f872e) (w 0x306061837300aa 0x3d0601980270501 0x5ba5a6cb4d068d 0x3cdc0ee4f4382a2))) (q (q (w 0x1de408c856c9e6f 0xec43f44f458f0e 0x3d260f4863c9e8f 0x842fe4f4b8a0e) (w 0xd1c1a68321064a 0x1b2c7994f4d8aae 0x29562ef8a549e67 0x21f40a28d230409)) (q (w 0x3d3e44b88931062 0xec41a282a50fd9 0xdac025857e9ea3 0x132c2264f53828a) (w 0x3d5e1f48df49eab 0x29d2608cc111245 0x49c6614a7582ce 0x3d6671581749987)))) (q (q (q (w 0x1fe27adc79506b1 0x2ba27aec5e50e46 0x151c7514f5f842e 0x3d8e41e80729ec3) (w 0x35f27b2c8611a01 0x8241414d7d8ca6 0x3da63cf8a729ecf 0x289a7b5c4bd0865)) (q (w 0x1adc6e14f6d8b7e 0x1be46784dc38822 0x3dc60958b849edf 0x2bca639c54b18e5) (w 0x3dce3398677097a 0x3cb634984dd1e59 0x3dd63d483bb1e41 0x118a7bbc46b0c69))) (q (q (w 0x3dee3488f7989ce 0x32227bec07d02d9 0x82c1444f7b9ef6 0x3e063d887be9eff) (w 0x1c8a54fc3a7153d 0x34927c1c4c5057a 0x3fc5cb4d258b7a 0xbfe17f8bb0972f)) (q (w 0x1c8a7c2c4df0c95 0x2140bb4f878562 0x34461d38d109f13 0x1d02771c14f1dc5) (w 0x3e2e3b0876909c2 0x3b027c6c0370865 0xf3c38a4ec18bca 0x15a43d38d368e2b))))) (q (q (q (q (w 0x11e269bc56b037a 0x12ec7954f8f80c6 0x35363a48d4c9e57 0x1c52543c7ab150d) (w 0x1a7c5fe4715902e 0x2f6e3d68bda97fb 0x3b72739c7a71ce5 0x1e846db4edd896a)) (q (w 0x3e463cf8cea9b6f 0x2a0a73cc7b71cf1 0x1edc53a4a838f4a 0x3c8e3688f2294eb) (w 0x3c9a776c3c71dd9 0x1ea47904f278da6 0x242e2ec890a9e43 0x36d26b0c69f1ac1))) (q (q (w 0x17246f64db58f56 0x38ce0068e329bdb 0x3852657c009195d 0x1de467c4f938a36) (w 0x33f63d28cfc99f3 0x3b427cac0351c89 0x20646704ed185fa 0x36e63d28db899c3)) (q (w 0x360a7cbc6a31b51 0x201c70d4d83853a 0x1a4c3c286969f33 0x1a5e1998f148d27) (w 0x32ba6dac54b1b69 0x17246ac4caf8102 0x365e2e48d969ab3 0x18e278ac80b1c41)))) (q (q (q (w 0xd46e64f9b900e 0x1ae44f54f9d8916 0x3c45e24f9f8d5a 0x3e860fd8a4c978b) (w 0x125a7d1c2091add 0x19927d2c5b10b7a 0x2a3a7d3c64f03f6 0x17bc09883d3184e)) (q (w 0x2b647214a8f8f46 0x2c5c688892a984f 0x344635b8385125a 0x1ff4721cf830379) (w 0x38c6ad8aee9f07 0xd241a282c50712 0xc84581836b04ca 0xa7c1a24fa98462))) (q (q (w 0x8c41908fa904ca 0x3ea400983489f53 0x1a8c7d4c2690642 0xd227d5c64f0462) (w 0x1ec43dd4fad8406 0x3ec62d7855a9f5f 0x12f43fe4fb38fee 0x2e747368f049f6b)) (q (w 0x4ac3de87870f12 0x3e3625d8f8c9cdb 0x3ede1c4838b06cd 0xb241628b370d0d) (w 0xdc3368434966f 0x1f40074fb99d56 0x3ef622086849f77 0x15ec239853b19c5)))))) (q (q (q (q (q (w 0x3f0664589fc9f7f 0xf4638b83d10ff9 0x8e27e1c7710ab5 0x178c3254239807e) (w 0x27f27e2c8210a5a 0x3f1e401880b1c0e 0x3f2603e82450509 0x262a7e5ca5d080d)) (q (w 0x2409a4fcd8d72 0x23e43074fcf801a 0x15627e9c8a91fa3 0x39247eac4970b6e) (w 0xca41b54fd787aa 0x2c942ac4fd9827a 0xb3c39a4fdb8b92 0x2094429810e9fbb))) (q (q (w 0x2c3c26684769fbf 0xa741034fe18876 0xbdc17a85129fc7 0x388e0938e229fcb) (w 0x3f9e0a7811702e1 0x4ac3d58e4b1e09 0x3fa60958f889c97 0x141c7f5c1eb0c7d)) (q (w 0x181c4ee4fed8b8e 0x1adc4dd4fef92ee 0x3a666cccd13da 0xcc47e54eb79d6e) (w 0x36fe2ec8dbe9f97 0x2f827f8c2410501 0x52c0074afb95f6 0x3fce516816c97c3)))) (q (q (q (w 0x3aac2b68b850869 0x1eac74983570f2a 0x9f40bb4ff58256 0x3ada7fcc12b1fef) (w 0x9e40bb4eb79fd2 0x3adc0478db49ff7 0x4ac7fd8211050e 0x3adc13881769d6f)) (q (w 0xa6275bc12b1ff2 0x3c03e8a5d1fe2 0xeec75b83590666 0x4ac3d58ff5078a) (w 0x36340074eb79fd2 0x201c40589fa9fd3 0x3fd64038a009fe3 0x24ce49981eb1295))) (q (q (w 0x24cc0f381e91261 0x142c28389ba9267 0x3e167c286469ff3 0x3f7a7fdc5bf0c69) (w 0x1d427fec13d028a 0x341a7ffc2c3059e 0x40063a587510542 0x6e417282b91e7d)) (q (w 0x3cfe0ef81dd036e 0xda41b380470291 0x47c65a8db4a007 0x13c0298588823f) (w 0x12ac37e8a709b6b 0x2f0a802c6650cc6 0x11325e1c7b308ae 0x3c5c4c5500791b6))))) (q (q (q (q (w 0x147424f50098366 0x1c743fb500b8a52 0x1e442b7500d9956 0x129431c500f8efa) (w 0x13d453850118c7a 0x40563708f80a027 0x405e03e8245050d 0x4066418888b0475)) (q (w 0x188a80dc8ab11e9 0x1b246be501d8b42 0x3e063758f809afb 0x194c12386cb0d21) (w 0x1bac0478288a03f 0x26fc2838946a043 0xadc1558762a047 0x409e4128836a04b))) (q (q (w 0x40a610288311101 0x1d427d7cfaf1365 0x240c3bb502b8a0a 0x40be03e8174a05b) (w 0x27da818c64f1cdd 0x10ec23950338f5a 0x141457c503589ea 0x3ed625d8fb4a06f)) (q (w 0x1fe43fe87cf0be9 0x40e60fd83488beb 0x40ee14380290505 0x40f615e82bb0379) (w 0x65281fcb2b0d25 0xdda07dc0fb0b52 0x16a63ca878702b6 0x1622786c15b1e19)))) (q (q (q (w 0x40a2820cddf08ca 0x410e1a28347003a 0x20c67f809901ad 0x411610c86748133) (w 0x1fa43b78347133d 0x15741a18666a08f 0x238a824c4110d6e 0x412e22084431e6a)) (q (w 0x2382826c0e31fbd 0x2daa827c6050c02 0x14ca828c5cb0216 0x102c5765053824e) (w 0x415e7ca8432a0ab 0x15a2781c7b51e05 0x121a82cc4290252 0x416e2148569004e))) (q (q (w 0x407a82ec2510d31 0x14c231505f8f6a 0x418e0fd826ca0c3 0x2e72832c6cb0ce5) (w 0x36341ab8e870f2a 0x1132833c7ab0256 0x992834c8e111aa 0x56c1bc506b8706)) (q (w 0x5d40788176a0db 0x41c61188b02a0df 0x38ba5e6c1f31799 0x1c0453850738f5e) (w 0x41de118826aa0eb 0x39941bb50798706 0x28cc7254e6586ea 0x41ee09481769c97))))))) (q (q (q (q (q (q (w 0x418a83ec3d5200d 0x3cc4338507f80de 0x3fc65950818ce6 0x4216090816ca107) (w 0x78a843c13d0af9 0x78a844c05d00b2 0x262a845c05b00ae 0x16c5ef508d8366)) (q (w 0x53c08c817297bf 0x42460ad8174a11f 0xdca849c5471e01 0x30e42b7509582a6) (w 0x425e19783749873 0x198a84cc57906d9 0x5b284dc2a30552 0x1e041ba509d82aa))) (q (q (w 0xc8c1928cfaa13f 0x428e2088fa6a143 0x2f62852c1f904d9 0x409c0394bd98882) (w 0x112c0a28c30a04f 0x429e43e88929863 0x42a63e385b70fc9 0x94a855c15b06e5)) (q (w 0x3ad213ac05104ea 0x226448f4eb580be 0x1192857c733215b 0x7ec73d50b180be) (w 0x7cc1a650b38df2 0x42de0928170a16b 0x42e60aa8c151bbd 0x119285dc07702e9)))) (q (q (q (w 0xcc10e50bd80b2 0x43062df8dc2a17f 0x369a861c3230689 0x144a862c4110b6e) (w 0x5745b94d479a8e 0x19920aec54b066e 0x2ff25b9c1fd0832 0x18fa863c2330896)) (q (w 0x432627e84790952 0x20aa865c3cf0ffd 0x1f92866c893045e 0x1f9a867c7c70b2a) (w 0x118a868c7c90756 0xa843a550d380ba 0x102455050d58ea2 0x435e257874a9543))) (q (q (w 0xe520bfc17f0729 0x16f431f50d98646 0x6061c78180a1b7 0x437611d888f1109) (w 0x420a7edc53d1fb5 0xac2b450df874e 0x438e03b8f42a1c3 0x3f62872c4111259)) (q (w 0x1bc23b50e78462 0x43ae0429084a1d3 0x1d42281c5c30a05 0x51441550ed85a6) (w 0x43c611b8c30a1df 0xd12879c12902e5 0x217a87acb0304b2 0x1d4a87bd003000e))))) (q (q (q (q (w 0x193c7d450f98552 0x10445244fa983f6 0x43ee02985909493 0x20aa87ec05903b9) (w 0x134c3a850ff821a 0x104025826aa203 0x13343a85103889a 0x124826510589ae)) (q (w 0x4c0fe826ca20f 0x440c7aa9100a213 0x15ec02483d511b6 0x15fa880c53d141a) (w 0x5141ea510b89a2 0x443e7248558a21b 0x44466cb86ff0ea5 0x125c20e85951b4d))) (q (q (w 0xf47944da7919e 0x3ca6119844b04d6 0x3f56467841d1fa9 0x173a889c5970eed) (w 0x173a88ac8ab11ea 0x3d542bd5117892a 0x446e2db8d9aa233 0x236c24b90c50899)) (q (w 0x447620b8558a18b 0x447e1188fd915d9 0xf8c4fb8c331365 0x9b4161823ca243) (w 0xf1c518512384d2 0x229a892c37512ca 0x4dc890512789a2 0x44a6268860d0afe)))) (q (q (q (w 0x12c134512b8a7a 0xf2440c8cfca25b 0x81c146889499fb 0x44c63e487e6a25f) (w 0x81c135828b0479 0x26ca899d1231fc6 0xe2c3bb51359ace 0x29ac1e98964a26f)) (q (w 0x241e4838776a273 0x20c444288812265 0x3f8c134513b9052 0x41f4440823120f2) (w 0x3f8c135513d9062 0x355c695513f84d2 0x34ae402875305e2 0x450600b846d1c91))) (q (q (w 0xa461dc82911165 0x448a8a1c8311129 0x223c26b88850d0a 0x9a413682c314e2) (w 0x2a4458c837ca28b 0x20643fd84030f06 0x14b4242437d8f42 0x3b944b251478d9e)) (q (w 0x27dc8a389fca293 0x452e32a8409197a 0x27a467e8dff193d 0x267c32a8a0d026e) (w 0x48c1e38cee993f 0x25626ffc96519df 0x37fc4cf514d99de 0x16bc64f8bab229f)))))) (q (q (q (q (q (w 0x14f42ae86550ab6 0x21e44439132993f 0x2a628a8c8a711c2 0xd8c89f4a998246) (w 0x223489951538eee 0x455632888e310f2 0x111c57c85b92291 0x165c8a851578952)) (q (w 0x44ec07691550eee 0x22042cb9152a2a3 0x2364473515391c6 0x12542cb844d0eee) (w 0x3924010826891b3 0x45668a084410462 0x456e209843b15d9 0x454a8aec2f90a1d))) (q (q (w 0x104c8ad83d51062 0x4f48ac91410a7a 0x2a0a8a9c4a90092 0xde44f48a010f06) (w 0x2a0e4cf89b3065e 0x10744cf84412241 0x220441288cd0276 0x9a40108fe310f2)) (q (w 0x457e024813704d6 0x4ec4cf91572241 0x457c00b846d2282 0x16bc09b8a83044e) (w 0x101a890c0490952 0x28048abc3c91032 0x9b4176899f13d2 0x454c8a08e490042)))) (q (q (q (w 0x1242549121027a 0x4486506853d0af6 0xf1c3d48d511365 0x267c4b289f10246) (w 0x45868a4899ea2bf 0x44845d58a0d026e 0x327c29e855b0aba 0x111c1168a70993f)) (q (w 0x259454c89b2a243 0x458e1c687769533 0x2be44308003028d 0x454c8a848619f4a) (w 0x280c209843b08da 0x454602484a90a7a 0x21862d884a910c1 0x23429886c90911))) (q (q (w 0x27044a489f713fa 0x19548a7515393e2 0x20028b2c5c10b5e 0x459e4b289b3065e) (w 0x21ca8b4c803080d 0x1d2c0f6870d1222 0x101c6bd82f905ee 0x9b417691690c7a)) (q (w 0x41a401084cb09a6 0x4f48ac91411c92 0x37fc3d491671c82 0x12425485af1aca) (w 0x16c4506853d0af6 0x45444cf85c10b7e 0x14f42bd8a0d22ca 0x14f42ad855d193e))))) (q (q (q (q (w 0x24462e0914e90e7 0x459a64fc24f0d29 0x17042d78dff0f52 0x21cc0d9838313d2) (w 0x35965de837690e7 0x21ce5138873133d 0x9b26c7c0131b1d 0x1d2a6ffc013003a)) (q (w 0x1bdc8a7c4cb09a6 0x45962058496a2a3 0xd328b3c2ef1125 0x9b28b4c1f5053e) (w 0xaa41dc42a18542 0x1a628b5c667125a 0x3534136516d8e72 0x7c208913aa2df))) (q (q (w 0x45ce09b8170a2e3 0x45de506917581fe 0xaa4385517990e6 0x45ee0fd8925069a) (w 0x448a8bec3eb0801 0x409a8bfc46d0882 0x460e136918181aa 0x5d28c2c29f054e)) (q (w 0xbb4113826b00c6 0x25d41f583fd06e6 0x16e41dc51879362 0x4240f385fca313) (w 0x448a8c5c0e3104e 0x9a44499121110e 0x28145018af8a31b 0x464614f8264a31f)))) (q (q (q (w 0x27c4638870f13f9 0xb3c3a751938812 0x20348cac2f104d6 0x1ddc3868323112e) (w 0x11ac47385970b6e 0x4504724844122b6 0xe1429e81fb03ea 0x24bc48a88310952)) (q (w 0x67c0ea519787aa 0xee416682cb034a 0x426c3a38ae5112e 0x1f84724892522f6) (w 0xd348bf87730646 0x22c444291970692 0x20ac4148831122a 0x157425485fd07aa))) (q (q (w 0x14f42bd80490ab6 0xdf28cbc385141a 0x1e3c4f489b307c6 0x200c4f887a10ff6) (w 0x7ec1d387e11402 0xc9409d8349068e 0xdf62d78137070a 0x20bc8c688ad2311)) (q (w 0xc8c3f091690586 0xd241a6826904da 0x12a48cb81f9002e 0x15742bd837d0092) (w 0xe14506853d0ab6 0x35ec8c98a0086fb 0x1c341918893232a 0x239c2cb85b70eee)))))))) (q (q (q (q (q (q (q (w 0x2454220915b08d6 0x20ac41891411c92 0x7e40fd81f507aa 0x12a42d7853d03e6) (w 0x99489091008fc3 0x224c1dc82f10b72 0x249484d87e30e16 0x22c4442917f1c92)) (q (w 0xf544158829122a 0x1242ad855d0952 0xd34506853d0af6 0xe141a483230ee6) (w 0x16e42db83b8a203 0xb0c417918d115a 0x5c134826d22d2 0xd241a683232202))) (q (q (w 0x156c2ae84a90fc2 0x283429e857b0092 0x10723f0c37d070a 0x23d445388cb0876) (w 0x23d625485cf11e6 0x194446584410839 0x1ddc1dc88ad1166 0x12a429e85970b6e)) (q (w 0x232e46e88e69167 0x1942880c43b0882 0x107457c88c5088e 0x23d43ef87772202) (w 0xbec13551898952 0x1cd411e80d10e96 0x25405781ef0e1a 0x227c4878919111a)))) (q (q (q (w 0x238c422884f10ea 0x11b423588e711be 0x143406a48458882 0x213e135874d00e6) (w 0x27a44bb88191905 0x27c43d086790e3a 0x1c3442782ed230e 0x23b4057809503de)) (q (w 0x20f442388771226 0x233c46688c91092 0x107433f8681118a 0xa3c326884511b2) (w 0x165c2db88b30eee 0x102429e9189092a 0x241a41ec3a70952 0x211621d910111ba))) (q (q (w 0x111c3e688e70eed 0x107457c88c5119a 0x32442dc83a9108a 0x7cc0fd81f5107a) (w 0xc9409d8349068e 0x12a409b87e10006 0x15ec024855b0aba 0xdf41c28a0d0a7a)) (q (w 0x97c3a7437d90e6 0x129414784790e6a 0x20342e78905095e 0x412c3bb87d70b2e) (w 0x42c29e843b0882 0x155c497891f11ee 0x111c47345b98682 0x17243eb8fd50eee))))) (q (q (q (q (w 0xf3c4a847cd8a7a 0xbdc17888928faf 0x20f6257870c8fc3 0x21262e485b711c1) (w 0x19d217ac2f522cd 0x224a439c70f0db6 0x1f2c406870d232a 0x102c47087770f8e)) (q (w 0x10ec236846b2096 0x22ce1a081f50a7a 0x1f84449872d0e9d 0xb0c813826891b3) (w 0x23b6415889305ea 0x8f2483c3ab2185 0x3626147838d1b12 0x27b2861d0272245))) (q (q (w 0x26a64ca89a91776 0x2eee220846d22e1 0x459e3e483ad0fd5 0xdf28b8c2271505) (w 0x6cc4f4437da2ee 0x445e2489116a2ef 0x461e16582cd03a9 0x99416382c503a9)) (q (w 0x34417d42c7a30e 0x1d2a8c9c50d230f 0x9aa8c9d19322ba 0x23b41325181a302) (w 0x1a04132519799f6 0xee4482829f0eee 0x20ac45891970762 0x41f43f191168d03)))) (q (q (q (w 0x155c4958fa7125a 0x3cd447b810d0216 0x466e3a582faa333 0x97c32c919d81a2) (w 0x125c446823c8cb3 0x444a8cfc43b0882 0x7ec254915b11ce 0xc84526855b0aba)) (q (w 0x11e2889c4410a7a 0x468e58191a184b6 0x9948d2c2291125 0x15742548e48a34f) (w 0x445c88751a98ab6 0x46ae83e910f8922 0x24122dcc1fb0b71 0x46be2cb91ad871a))) (q (q (w 0x1ddc8258d111401 0x21242dc8345235e 0x14f41c183210aae 0x224a2dcc43b1006) (w 0x1ddc114829f071a 0x239c134826d068a 0x156458b846d1166 0xc8422091130b72)) (q (w 0x20c4415853d0706 0x16e61ea892f122a 0x22ce52681fb2351 0x25928d8cb7520f1) (w 0x100c50091b3879e 0xf648d891b585da 0x1f3488b907d20e2 0x23dc41888030642)))))) (q (q (q (q (q (w 0x22cc08580ff07aa 0x7ec29e83830b72 0x1e843fa86788f9b 0x2bc8da9180a363) (w 0x200c40688d9051e 0x7bc42683d5125e 0x23661ec882b10e2 0x1f2434382d31e9d)) (q (w 0x41c446c87eb0ed6 0x12ac256907d0462 0x156472484910946 0x7ec0fa83430f9a) (w 0x42c1908143026e 0x5141c185b91166 0x9923e6c53d027a 0x46aa46ccfb70fc2))) (q (q (w 0x20ac40688d90462 0x46ae1ea892f11ee 0xec43bb919711cd 0xc848d587d90756) (w 0x3e0c4b247d99062 0x17a44b251ab9402 0x1d0c8d589e91402 0x19541d38803101a)) (q (w 0x46d61148264a357 0x46ac1d588ed234d 0x41f47aa84d5230a 0x1f341a287d91f56) (w 0x22cc07f810b03de 0x236c49788710b72 0x50c09e83d51056 0x14f41c18321028a)))) (q (q (q (w 0x4340fc8a4c8b73 0x3e8488991a88f9b 0x1f663e688310a7a 0x241425283912345) (w 0x23dc2ab85970b9e 0xb1413548b38216 0x1f2c7a782291606 0x1564236840b092e)) (q (w 0xc8429e81f51166 0x11b413647cb8876 0x46bc1dc8559053e 0x14f43e58345071a) (w 0x15623e5c10b0642 0x1f2c42487c722ca 0x14f4190904b0eee 0x9b23e5c43b1162))) (q (q (w 0x353423c48b397de 0x3edc39a88b304ba 0xaa48b5870b051e 0x439449588491ae6) (w 0x1f2c0fd8411162e 0x245429e843b0882 0x20ac45883d5123e 0x5143ec810b0f9a)) (q (w 0x443a459c383027a 0x213a5f7c3d511ee 0x12948c0484f812a 0xb4c4278d4d8962) (w 0x21041ea88f114be 0x439641488391056 0x35343bb867f109d 0x43947a780af0722))))) (q (q (q (q (w 0x213442083d511e2 0x8c441488391056 0x2548c9484fa0fa 0x12c4252919c9a9b) (w 0xe443bb867f1a9a 0x2cdc12f8f4f015e 0x2454478883d109e 0x227c426884107aa)) (q (w 0x21c40f7907d0462 0xb4405744b19056 0x1ddc33f874a909f 0x3d3c068839105f6) (w 0x12b48c08b3704be 0x156472484a30956 0xc840fa81ef0962 0x213c118889f10e2))) (q (q (w 0x42c5f7907d20e2 0x12c6415884d0a7a 0x19fe14f8fb711d9 0x8c42588265068a) (w 0x14f41908bef20fa 0x9748c344b18216 0x195c3a5884da306 0xa3c7db838d0eee)) (q (w 0x13548c280950772 0x3d540f7841709a6 0x3eac1a2855920fa 0xc8425881fb2332) (w 0x21041ea88db0a7a 0x20ac458889f10e2 0x46948c044b18216 0x13543bb80950f92)))) (q (q (q (w 0x41f47aa88e70922 0x21041ea88db1062 0x12ac3f650e59056 0x21247eb8559221f) (w 0xb1444951659056 0x9643e48b0322d7 0x111c47390e50eee 0xc840fa834322ca)) (q (w 0x42c418882b0a7a 0x23b48cb90e4a327 0x464c1a283ab0762 0x21c429e832103de) (w 0x460a872c10b1056 0xeac0f784d511da 0x3d4483e8f55012a 0x46647d58ded068a))) (q (q (w 0x22cc25890e503f6 0x210443887d90216 0xf5441585b911b6 0x50c09e83210f9a) (w 0x224a258c383028a 0xc9c1b0836305ae 0x16e609b816c86c3 0x1f662ea85e5093d)) (q (w 0xd9c459c3910eed 0x15ec2589178a1cb 0xdf61be8a0d0a7a 0x197c11491671125) (w 0x2dd4136826b03ee 0xd9c1c781aa8963 0x32c17a83271f6e 0x41f489e8231204e))))))) (q (q (q (q (q (q (w 0x155c7248491095a 0x156289ec82b0706 0x458c1a34f779eee 0x44048ad8325108a) (w 0x3cd42ae91938a7a 0x14f42d885bd1f4a 0x45d42ad51998876 0x15ec024919922eb)) (q (w 0x466629e8385141a 0x46642df88071eed 0x42927bbc53d0af6 0x239a852ce492282) (w 0xee41c68777231e 0x233c46681f5116e 0xc9420e83470692 0xb0c8c6518f8006))) (q (q (w 0x45a41a482690646 0x450485281f90f9a 0x2c1c2ab918f1c92 0x283429e857b0092) (w 0x16f42d88f77070a 0x994163823ca14b 0xb1e19183410306 0x24141c9839103a9)) (q (w 0x40b2163c2c70eee 0x9b411e8341051e 0xb1c0f4902704d6 0x20ac43380070bfa) (w 0xb1e0718829110a 0x18f45008fc713e1 0x25412d80d303da 0xe4414683451606)))) (q (q (q (w 0x1ddc3e28905235e 0x239c16383210286 0xe1450284cb09aa 0x21c442088310b5e) (w 0x15ec02480e31056 0xd0417a90c2858f 0x20a4442882b0646 0x18cc0f4919a90cf)) (q (w 0xa3414781d5107a 0x1ddc48283930722 0x227c48a85fd10ce 0x38c41888e71056) (w 0x46bc1c890f483ab 0x7541908777120a 0x134c26a82c711ce 0x20c47d28a050996))) (q (q (w 0x1574071810d1e6a 0x2c1c2d885bd214a 0x283429e857b0092 0x254a0eacf77070a) (w 0x27f44398c43079e 0x14f48ba8a0c858f 0x7561be81d50727 0x3cd426584a31fa9)) (q (w 0x156c2ac8635021a 0x3ddc0ea85bf100e 0x14f4506857b0092 0x2a644cf41d586fa) (w 0x18ce1ae899e89ab 0x267a0eac1d522f1 0x7c883483da26a 0x14f450685590af6))))) (q (q (q (q (w 0x20f641e8a0090cf 0x28342bd80492315 0x22c41dc48738a7a 0xaa419283231056) (w 0xd241a685bf0832 0xe142ad855d124a 0x448a7bbc1fb160e 0xbe481381ed0286)) (q (w 0x1c2c405863d0ea2 0x132c269843b0552 0x3e944958fa7125a 0x245458385bd0aae) (w 0x221441588711e6a 0x3ddc08681051052 0x14f42bd8a0d0092 0x27f2385c1fb070a))) (q (q (w 0x3f1e4b289b31616 0x17c424f4fd59af6 0x257c7c1902d8bba 0x127c2ee8b809f07) (w 0x3e0c4b289770e2a 0x41f41d384c91402 0xc840a18fab068a 0x2c1c32a8d7b1faa)) (q (w 0x3ddc086810501fe 0x7ec2bd8a0d0092 0xe141be870b162e 0x358238ac1d50a7a) (w 0x142c7aa902722de 0x2c5c38a880b0c6a 0x41408681fb0e16 0x3ddc79a891511b6)))) (q (q (q (w 0x15ec024837d03aa 0x1c2e1c28a0d0a7a 0x465c24b83ab2235 0x18d438284cb1eaa) (w 0x201c6f68cf1162e 0x41446d870b0b7e 0x1247bb810d1e6a 0xe140fd8a0d0af6)) (q (w 0x7560ea837d0a7a 0x267c1becb4106a5 0x7560ea91788e17 0x20f238ac87310cd) (w 0x110c8c9486781fe 0x37b602b825290e7 0x29ac1d390b518e1 0x110c8ad4f558e1e))) (q (q (w 0x50479a4f778816 0x102c7bb84970afe 0x183430581050a7a 0x4296020912c9f07) (w 0x125c79a81410afe 0x42d629e860d0c16 0x15fc023803d04d1 0x3d544f850a5a14a)) (q (w 0x16bc20489fd1402 0x35ec29e855b0aba 0x3d540858fc69eab 0x3040f14f559af6) (w 0x45ec415890ea187 0xd246b98419064a 0x43d60fd855b0aba 0x429487a810b1fa9)))))) (q (q (q (q (q (w 0x14f41c28f5503f6 0x3f5625587529eab 0x125a78cc02f1e31 0x15fa7eacd011faa) (w 0x2be41ea88730282 0xd341a381f9064a 0x39da87ac4970a7a 0xb0450089f10f42)) (q (w 0xe9c1d483af14e2 0x16bc306911521ea 0x33848614e778952 0x25dc7e981530992) (w 0x17fc4f483e31366 0x39de2548e771402 0x2804861c81913d1 0x156c2ae85991cee))) (q (q (w 0x17a43234e778a7a 0x42c2ff89e912ca 0x441e76189e8a1eb 0x39dc50090c321e9) (w 0x1d4c0fa8d069cef 0xff411382ed04ca 0xf8c0a983cf06e6 0x28044d98fef12ca)) (q (w 0x9aa87ac5bd0c52 0xbb4896c22700c6 0xf3c1fe837302da 0x3fbc4b283e302a6) (w 0x156c07f8a011366 0x1804583880b21ea 0x15cc73b86070c0a 0x3d541c281d50a7a)))) (q (q (q (w 0x43d603484769cef 0x44d60fa83af0699 0x1064797832507a9 0x156c2ae89250692) (w 0x17f42bf4f2f83f6 0xc9426891698c1a 0x15741a48f2f0832 0x465a797c1fb0a7a)) (q (w 0x1ddc37e916f8646 0x125c3278d610b36 0x17f42bf84d120fa 0x4342088417216a) (w 0x42947978f35020a 0x45d629e838503f6 0x35cc2ca904f0b9d 0x20ac47b91750ab2))) (q (q (w 0x42c08681051e6a 0x39dc0fd90a51e5e 0xe140ea853d1eaa 0x15fc09e88249cef) (w 0x12a42e788f511e6 0x23d609e80ee91e7 0x1ddc26b868b11cd 0x240c88984970452)) (q (w 0x20c48d483d51e9e 0xea40cf88f5000e 0xd1c2cc8f530f9a 0x156c2ae84a90642) (w 0xe1452681f50a7a 0x240e09e857e833f 0x413c57c882b10e6 0x12a40cf88f30c0a))))) (q (q (q (q (w 0x1f342ad855d0b32 0xe1429e83211ea6 0x21ce118907c833f 0x3e0c2bf88f386d6) (w 0xc8429e81430c1a 0xb4c3994f55820a 0x239c11890710d16 0x166c6d387772096)) (q (w 0x14f419084950926 0xe444825113923e 0x2c0c34588e30eee 0x46b43bb51758642) (w 0x8c412d88e3068a 0x135c5f7847722ea 0xc8430784d1099a 0x1e8433b4bef9202))) (q (q (w 0xd140f98a0113e2 0x1a2c39683e11f6e 0x19f411890710de6 0x11a4825864d11ce) (w 0x444c6d387770e86 0x2fbc24a84930b36 0x22f44188f350216 0x3d542048105000e)) (q (w 0x21ca8bac53d0642 0x50c2bf836b0f96 0x42c190853d17de 0x445c082882b1e6a) (w 0x1ee48ba85590b2a 0x67c79a88f70216 0xc847a987cd03aa 0x1f2e73b83850a7a)))) (q (q (q (w 0x27c2439c57911e5 0x1d3c6bd8a01058e 0xd1458181f304b2 0xa3c1c683910e6a) (w 0x238c3bb87c5120a 0x7b2163c91f0642 0x202c692875305f2 0x41c434582d30e66)) (q (w 0x12ac43982c70462 0x1564204840b0946 0x1814300904f1f4a 0x247c43687cb0c0e) (w 0x41479a88251056 0x1f340ea819f0216 0xe1429e83211ea6 0x9746a6419f9cee))) (q (q (w 0x14348c280952306 0x209444d883f101a 0xe468d5874a858f 0x143c17c8b7504d9) (w 0x3f7405782c70722 0x212c0fd8fab0452 0x7bc20884171052 0xb1e09b882510da)) (q (w 0x143e0fd867f14f1 0x15fc3bb8657058d 0x23c424b88730b36 0x143c20b892f123e) (w 0xb1e29e83210822 0x34432b839105f5 0x460c1c6825d0eee 0x135c8c280950772)))))))))) (q (q (q (q (q (w 0x8a416384cd09b2 0x105c7aa81ef0a1e 0x7ec29e83210822 0x3cd4497810b01fe) (w 0x22b444d886d107e 0x173a163c105104a 0x15621c8cd730b2a 0x7ec29e8391058e)) (q (w 0xb1e79a88f70216 0x18148278fa52239 0x41479a882b058e 0x67c0fd8a4d068a) (w 0x39dc19087cd1ea6 0x67e1c281d50a7a 0x125a163d1050e11 0x39241ea915b22d2))) (q (q (w 0x183a1c8c53d064a 0x22a41ea88f90276 0x96c23b450f892e 0x233c471841d0d16) (w 0x97c12d82d68b9f 0x1944116868a8cff 0x19fc23b841d118a 0x173c460889907be)) (q (w 0x133426c84d70c1a 0x46243bb857f0a1e 0xd1c0fa83ab0fbe 0x16fc64883910692) (w 0x15742cc855b0b92 0x144a1c8c53d070a 0x11dc13582f105de 0x110c03488eb0456)))) (q (q (q (w 0x144e57c88a914e2 0x1f9c33fc8031f8d 0x232448987e10e12 0x11dc135841d119a) (w 0x13342bf803d008e 0xc8c19e851309a2 0xe1485281f50ede 0x107446688e68e9f)) (q (w 0xf402384770d16 0x1ddc2bf84cd09ae 0xeac3ef91890a26 0x42940fa874f068e) (w 0x17242df8c910722 0xe142ae85990ab6 0x46348a243918a7a 0x1dcc19183b10586))) (q (q (w 0xd241a6826904da 0xe4400081f9002e 0x156c2ae85990b92 0x15fa1c8c53d070a) (w 0x42d472485fd22fe 0x1dbc2ab87eb0956 0x42944148885067e 0x414086853d0682)) (q (w 0x21242fe910a8a27 0x14f4852882b216a 0x1d3e2e48105021a 0xe141a085130ab2) (w 0x1dda289c3910a7a 0x15fc7bb904b0b36 0x4140868f830bfa 0x20147e347cb8a7a))))) (q (q (q (w 0x21ce3f6880d9006 0x72406a489b8686 0x994039857f059a 0x465c4769123089a) (w 0xd141d583b1112e 0x20c41c2860f1136 0x20a44428825106e 0xeac340907c9137)) (q (w 0x17f48b2857f0686 0x12b444d8607100e 0x124424984a30956 0x236c48087cb083a) (w 0x4346488f35119e 0x14f41c28513020a 0x446a340c3910aae 0x3e0c7e847cb901a))) (w 0x226e0868af91152 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(18,62871669684270893469147278),(22,8154397711225463095432),(76,837764648178663557),(96,927845989125062799),(97,113260906021007),(117,10404368998033204142103),(121,7010478902823754031246),(125,116010960257179),(141,1098981675319402643),(143,959376683940782227),(150,846776247090651269),(174,959367336615452819),(176,100616656642183),(189,4501419935184466468893),(191,46857761528237877659098425386554589202),(192,10404369016175280226331),(194,1270082716897075218),(207,415985334364876313903940149289),(216,1035950524204638342),(217,15099961385),(234,50779349004306307181355049),(284,10846928735012546469897),(293,100059383767081),(314,1035925232752582793),(328,4575067281746162974748),(336,32947065759492297493610504),(343,1121513419298078868),(355,60482470226545303956237066919792214060),(372,131401304367238),(373,140749636362385),(378,1783457341564592145),(383,7674633757517367353480),(406,14351828127814722674706),(424,17248821368),(425,103366241058964),(430,140754468380820),(432,980481758603432138102689423374),(439,463918595878494230),(440,1040432131183132807),(441,104465886920854),(445,1107989974220185750),(446,99517480599700),(456,170161290143523694087094106095091863330836),(457,51683221233749),(460,981888634763567250),(464,9076897086833086128283),(465,4722929499900859555885),(478,140748159950993),(481,139100905914525),(488,9445872508950931742893),(490,224851335888900),(495,174826577117214),(497,12818235422),(507,105015844151461),(587,224306412503116),(600,36173838281297669536527214944979467905026557812765),(618,139091845218332),(626,1108003719927685270),(631,108313439240333),(641,4722929486154548117521),(647,1947346557762065609071702770237444),(649,170161290143523694087094106095091863412777),(661,8892253978219175354504),(663,8191210148874180280465),(665,1031423832416747653),(692,120960574849172),(696,9445872506202152935572),(708,122060220711062),(711,1013428127551529110),(716,52232909922324),(718,968378385771675798),(724,118211661512887),(732,9933226007),(743,4549501762023684765097791026357398361197551620),(762,5192923329947888899567644306800796),(763,1135030266232471708),(766,1992383480595044417540),(793,140754468110388),(802,1013431976714674377),(808,213861857525859),(812,1863610368713208502708205591978743837263537330878572249100),(826,1062977070777794724),(829,855787294636171401),(831,70926016626716),(832,1393961288855746101961474917198547089378058246),(841,1071984270166769830),(843,125906229469331),(882,1108016912255041711),(901,95668518682676),(906,2596388618048186531751827207520277),(935,1393938148159271986213057327560888622466236437),(941,636377351706831180215142916232),(992,75264709141079201391853767),(993,17181909224),(997,37783396384897298782928924),(998,4464494902046164852741),(1003,1139514621787815964),(1004,139103322218702),(1008,1783487578738401321),(1015,636377653827673173427274530994),(1022,1153060608667254972),(1024,134152566751389),(1030,581033079528144924),(1042,213856219611140),(1043,4722803383716251172893),(1044,216055242866692),(1045,218254266122244),(1046,9187541525778134745284),(1047,213858904293420),(1048,222652312633348),(1049,486445941139333188),(1050,37783101295547713162223684),(1053,3252489),(1054,81372182396980),(1057,3285261),(1058,20605062398482065430604813622852403250),(1059,3350797),(1060,1783494178157273166),(1062,125063971277144580354398745076172907142476449029113608215610834948),(1063,9961593115210722435078),(1064,3350799),(1066,3252501),(1068,3318037),(1069,3350805),(1072,136129065544298844013302790117086602649606),(1073,3186971),(1074,3219739),(1075,68173345226773),(1077,3350811),(1081,37783396461462340738924572),(1082,3318049),(1083,3350817),(1085,3219749),(1086,3252517),(1087,3285285),(1089,3350821),(1091,3252519),(1092,3285287),(1094,3350823),(1095,216057927548972),(1096,14757656497436332810258),(1097,217707194990636),(1098,14905230450026009223186),(1099,222105241501740),(1100,224854020571180),(1101,136128899431376572227077621815173544583189),(1104,3285297),(1106,3350833),(1107,213861052039244),(1108,216060075294796),(1109,220458121805900),(1111,3219773),(1113,441397847687389234),(1115,3350845),(1120,3350847),(1121,1121499673590669445),(1123,3219781),(1124,3252549),(1125,3763586205431351590988),(1126,3318085),(1128,3187015),(1130,3252551),(1131,3285319),(1132,8032114008929262048814408273281060),(1134,222657145061452),(1135,218259904036963),(1136,217709342736460),(1137,224307217989731),(1138,216060880781411),(1139,222108194734179),(1142,141569428867590886150781606559958345760772),(1143,3318097),(1146,26297162090371741957390355),(1150,3318111),(1151,1153060604975915181),(1153,391858252256043027),(1154,1837536825943212090),(1155,562982392772861988),(1156,1040435979809554582),(1157,9445872508950864896200),(1160,68916889042084365114974260),(1165,508946894631018513),(1168,77379554269379043970416786),(1169,8486470663287281696936),(1170,32644834507256671550906388),(1171,4949474988140540958173191650115644),(1172,4645199220935056189663669305909298),(1173,3984965149812410720297),(1174,31435797858561011640344617),(1177,711654512695975969),(1186,1107986125795221654),(1229,1116992775226073129),(1230,8744567407048492089396),(1236,9445759848033693384756),(1239,139101040255119),(1257,633901773896676369315980345541),(1281,463922444504809545),(1282,463924093772251215),(1283,8855473083358559150134),(1284,80274080735366),(1285,9799082121),(1286,51682885672982),(1287,779213455781740692),(1288,4722929492202869137476),(1289,8855000160865048141860),(1290,69823140833611887920095368),(1291,110510717608070),(1292,13490077833),(1293,113260906135695),(1294,463922444504735766),(1295,1071984270166614182),(1296,1085494518890438791),(1297,51682885394454),(1298,3210012722792375951391),(1299,50583374045204),(1300,12147925126),(1301,87421309042820),(1302,10671546500),(1303,391859901523484703),(1304,135802303979668),(1305,959382182841196677),(1306,12819202207),(1307,495453140528439366),(1308,990909028157669508),(1309,9445854496202763501692),(1310,959377234770149510),(1311,17249017980),(1312,3505286745255513260062),(1313,27203708975703517581926405),(1314,17247993976),(1315,140754200109225),(1316,3837377677628765970468),(1317,73753182891143743537709225),(1318,544965795038658580),(1319,74357498236005668642955430),(1320,1040449725517078678),(1321,139104933036257),(1322,9003024534998502449353),(1323,8302003219252859027591),(1324,140754200436937),(1325,81919253839900),(1326,12483698857),(1327,252231819058339855),(1328,990909029768831124),(1329,140753663131817),(1330,76473782561661419192287373),(1331,1153054010859290825),(1332,16712130646),(1333,9445872508951536042172),(1334,139104663568468),(1335,9999908916),(1336,3320765255823988736044),(1337,140754200461527),(1338,968374537145360519),(1339,140754200461495),(1340,31435797804513967284232230),(1341,1121531563521679529),(1342,1153054008510218409),(1343,968384434159108228),(1344,846776247359185044),(1345,66497045073445196449366068),(1346,1153060609606779061),(1347,120960709206197),(1348,855784545856962695),(1349,1040442026653720711),(1350,468429891147554852),(1351,1153060607123431581),(1352,77380587606836832189685934),(1353,1044947826982305928),(1354,9076843046387410083975),(1355,100617327526020),(1356,139100368060444),(1357,855784546259771542),(1358,1085495064887853192),(1359,1153060607592603709),(1360,108307734503444),(1361,1013431426489106636),(1362,123709890928846),(1363,1013428126947205270),(1364,116010759012502),(1365,3136252770294392332308),(1366,860291444891771038),(1367,8560320698775009566884),(1368,131407076188334),(1369,69822882570179408582328452),(1370,1153045213625245893),(1371,1044934630963486856),(1372,140753663148201),(1373,14429642884),(1374,12147990664),(1375,968374537145335958),(1376,100615448477828),(1377,12282159236),(1378,1085478022457639048),(1379,10134519862),(1380,140754468339869),(1381,959379434061930644),(1382,117107988676740),(1383,14295408774),(1384,110510986133649),(1385,1212425),(1386,13490110609),(1387,136905708339413),(1388,1035937873579024425),(1389,86321663099012),(1390,10537312390),(1391,10537205893),(1392,110513200799895),(1393,1121523314164293729),(1394,34155880898646882927321126),(1395,1008928926440472731),(1396,9335097462319832473764),(1397,373831758179115028),(1398,3320765255821304053764),(1399,2140029502323630850052),(1400,623995533130310267332200071364),(1401,76171182140357687318487176),(1402,139100905971886),(1403,270246767659229220),(1404,30226466255621554296102916),(1405,316950433158370914135383179300),(1406,1121496924677243028),(1407,1139531116677685405),(1408,76473561146694288360972484),(1409,279253966913970214),(1410,100617327853740),(1411,436895898602479645),(1412,3726683702386955296809),(1413,140753663090845),(1414,8855464076159572877366),(1415,51682885673030),(1416,105016045330589),(1417,140749300818077),(1418,4722875442960160514065),(1419,454914145604223049),(1420,140750106255527),(1421,3394583746320766631956),(1422,9445818464106941120593),(1423,8191210155471250104470),(1424,8855464086055177527368),(1425,8412616116498780954676),(1426,4722929499899450466373),(1427,1026930674324283433),(1428,1098981675453816996),(1429,1040433780048076967),(1430,4169401049959085973512),(1431,9003042535651304448173),(1432,454914145604149268),(1433,1026930672377962516),(1434,4169432588350818664516),(1435,31435871591491361701224486),(1436,4722929492202869137428),(1437,576529479028670515),(1438,554002134774620228),(1439,1080989261941514281),(1440,12685058222),(1441,576529477954854972),(1442,4722929486155085283388),(1443,4722929499900859949148),(1444,4169419070955336572998),(1445,3136252768095167610900),(1446,148569731631282299383010344964),(1447,1098977826827509908),(1448,900799097895395409),(1449,8117414155483744444549),(1450,1121500773102272671),(1451,1004373092158111776),(1452,6715317457704702353462),(1453,252231819259592726),(1454,1049447026616762533),(1455,8560320698775009263749),(1456,108312969494662),(1457,1108007568553975958),(1458,30528070422134867198525448),(1459,8117414156583860076691),(1460,576529477954666547),(1461,38690238328050715803951124),(1462,109958746873937),(1463,8892267487367984693388),(1464,1031445275242299525),(1465,3837377684775725506565),(1466,10067542025),(1467,1139547611433173224),(1468,11342520392),(1469,936835043887792261),(1470,1085481870748164238),(1471,139102516822173),(1472,8117553784115361456276),(1473,1228821),(1474,13490266260),(1475,1114135),(1476,8191070527389523140750),(1477,17249017968),(1478,3136216739298148761629),(1479,67626274054214),(1480,9731907624),(1481,9932439568),(1482,136905708339381),(1483,120960573808661),(1484,17249017952),(1485,1098996520874180756),(1486,117112082825397),(1487,486445941139071012),(1488,32644834507256671550865428),(1489,1121499673590669476),(1490,1026918033095172228),(1491,309519165997544756919897989124),(1492,16174760113),(1493,562997787881611284),(1494,9445872513349582291125),(1495,148569731631282299384419745798),(1496,7674638264415529607304),(1497,562996688168656916),(1498,140754200477909),(1499,136905708282069),(1500,1121523316177813670),(1501,9500730840775140449233157662932253350397340696582),(1502,12819292332),(1503,136904298913973),(1504,9076811512392852299974),(1505,1040455223679312073),(1506,1108003719121903763),(1507,118210789040275),(1508,117112149426308),(1509,12685000861),(1510,9003074083391569174565),(1511,73752887527039391577047177),(1512,9003038032051945513128),(1513,1107994922022486151),(1514,131957435981998),(1515,8117414164280978415764),(1516,3837386689776091471910),(1517,136905574113481),(1518,3210012722792375926815),(1519,1368199),(1520,87421308944516),(1521,134152566751365),(1522,16712007905),(1523,13490167941),(1524,140749770719389),(1525,1153045214430601417),(1526,1153060607928934601),(1528,414379000178581533),(1529,1153045214095081631),(1530,140753663131807),(1531,16712114228),(1532,495453140528439334),(1533,1153054010859307215),(1534,544992186539229222),(1535,702630267185700884),(1536,140754200477748),(1537,100067638190121),(1538,1153054010859249871),(1539,1153054010859249821),(1540,3984965149814423986217),(1541,1153045214564933789),(1542,4612194982366663966756),(1543,4169432575156343152648),(1544,8597151127729539006632),(1545,131951059410985),(1546,1228933),(1547,136905708339429),(1548,16711999717),(1549,140754200436967),(1550,1080973869852729385),(1551,103366241058973),(1552,1080989263015518249),(1553,8560329705973257527462),(1554,140750240473255),(1555,1035937876733272169),(1556,140750106124433),(1557,140753663131831),(1558,4612140928724500029469),(1559,1040435979809603759),(1560,3837386685925653004295),(1561,1040435979809628310),(1562,105015642800300),(1563,9076694401208206639236),(1564,4949452701291341344343972727504932),(1565,103366240837765),(1566,8117414171977157157012),(1567,8560329696077853819015),(1568,819750800968704151),(1569,9445872513900143747260),(1570,463926292795432998),(1571,8855401035659521876039),(1572,41211057936378048911392574108870181030),(1573,6936813541312853033118),(1574,77681158607051135160295560),(1575,963870386419851397),(1576,85770296336469),(1577,124807187701924),(1578,887266306565939208),(1579,124806717800596),(1580,118211795779765),(1581,1135037413527888044),(1582,999899734335545494),(1583,1153051811836035277),(1584,9445818459157528420527),(1585,8892371100950437871782),(1586,73752924623199418436657316),(1587,3837283095438514528273),(1588,17180385341),(1589,140753663074477),(1590,140749770711190),(1591,463918596079820822),(1592,77380587570812985120686244),(1593,959377233696587923),(1594,136904298651829),(1595,9298239956233342033961),(1596,8855391997672062066729),(1597,9261364533069014925476),(1598,792725353370058887),(1599,8855337954475728314409),(1600,8855464055267173736489),(1601,140749300924575),(1602,1121500773102297223),(1603,1139534415078768788),(1604,8560329705973257527465),(1605,138547123134577),(1606,91819019935876),(1607,16980091054),(1608,562996688168853533),(1609,1135011022027219100),(1610,9002970490149545255045),(1611,1098995421160833157),(1612,16577634437),(1613,100616455315606),(1614,77380587606836832189661356),(1615,74357498236005667501957255),(1616,7896021713497137275014),(1617,125355601207437),(1618,1121500773102297238),(1619,136904768676053),(1620,136905372737737),(1621,633901773896676373164203933900),(1622,77380587588826834210037908),(1623,8523422693281852891271),(1624,270246767659229204),(1625,544968543952085012),(1626,1031423831812767891),(1627,8892344063958369771656),(1628,14647138180724011745284),(1629,1824010081726464031),(1630,125357748035653),(1631,100615448576132),(1632,9002835366219214913669),(1633,1139511323186765957),(1634,8855464075059792781364),(1635,131956697145449),(1636,8855464076159304409142),(1637,125357748330601),(1638,1080989268317249641),(1639,8412616117600708796470),(1640,9298240002412830990441),(1641,1080990362527146085),(1642,42540427933790804778730348264128422098),(1643,8412616116501197168692),(1644,38690090848700107722194961),(1645,3726512549656854413353),(1646,140750106321041),(1647,140749770719407),(1648,139103321907345),(1649,9003002017000365129797),(1650,316950433158339364745715818537),(1651,64986515114354796263473287),(1652,860283745827127432),(1653,1098981675319574661),(1654,1153060608130064552),(1655,1026941673467609245),(1656,38690238400132502117908516),(1657,3136320334185749331972),(1658,4169432588350818648072),(1659,56826191711672146827321412),(1660,77380587620352029118341288),(1661,31131979875570177766735876),(1662,9335079445721897148584),(1663,12483698833),(1664,1837530776884428881),(1665,1130538760830238870),(1666,4722803382617142198303),(1667,37480722248671019093557292),(1668,490942942623146004),(1669,279253966913716243),(1670,53332421550148),(1671,48851238468251133071095738901568192518),(1672,42540427614359049825862208332602187817),(1673,4722803382066983731231),(1674,5192923331761572848961158693486764),(1675,4501496501875354673202),(1676,6088042594651464925225),(1677,887303695062114436),(1678,3837386691973973729321),(1679,7674777890300112208007),(1680,1139527817807634633),(1681,2066283061725517496327),(1682,4722875442959556911136),(1683,4612194982366664212548),(1684,2250764014361342476316),(1685,20771641885508446079205962530465062940),(1686,9298276037813631156400),(1687,37783101295547713162223652),(1688,283758665448914974),(1689,283760314716356638),(1690,1098999269653364757),(1691,66498779337645890406162580),(1692,968387732626989206),(1693,576529477954666555),(1694,576529477954658333),(1695,1026930672377962578),(1696,1153024870512427038),(1697,4132331908230449299472),(1698,3984965149810598518789),(1699,33853465129440271045066768),(1700,33853243727977340482420752),(1701,1040453574143393993),(1703,25390246441303524251942918),(1704,1098981675453816980),(1705,252231818991230998),(1706,2066283061726054572070),(1707,576529477954576429),(1708,563007134804648013),(1709,468430992672219143),(1710,468430992873758767),(1711,9335151479123860553876),(1712,544994935452770340),(1713,3837386691975651647561),(1714,1107986125593870486),(1715,139100503318676),(1716,11953868506667541897220),(1717,1432212305697161246),(1718,486445941273698372),(1719,139100503318692),(1720,1157525168114761782),(1721,468429892825489444),(1722,200664764760108),(1723,17249050736),(1724,28110329535436439895031814),(1725,17247993968),(1726,9076870067985376272585),(1727,5192923331761572236401782127566916),(1728,4612154448318535409700),(1729,4722929490004449566765),(1730,37782953708079925550268453),(1731,38690238400132502117711932),(1732,5963278512146756822074980332527622),(1733,1807992606000289103894),(1734,1212551),(1735,3837174991453258162181),(1736,1040449725718405270),(1737,968378385771700374),(1738,11879186448),(1739,576529477485076557),(1740,33853944789827131569438764),(1741,576529477954920508),(1742,74357830281905344559374511),(1743,1153024870982221999),(1744,1153024870982221983),(1745,968389382095954055),(1746,6161680925769314107400),(1747,1010189298707624892906248667140),(1748,468430992873914404),(1749,1040453574143418569),(1750,8560329699926614810760),(1751,8892371093253386739848),(1752,132505782591689),(1753,73752887671172173986431108),(1754,122060220211335),(1755,9445872508951535780027),(1756,77380587633869974691815598),(1757,7423678861742707801778705169514542),(1758,38690238422650500254662704),(1759,139103053717710),(1760,9297978721614351212598),(1761,448172984459766337160885215305),(1762,99516809453716),(1763,981902929958609095),(1764,8560226111637156855941),(1765,576529479028670555),(1766,70126110207819738898301060),(1767,609136625549358428175966994566),(1768,594281344819589377503037358216),(1769,1044949476249747589),(1770,70126110207823587592184006),(1771,9002970490152766840979),(1772,76473782561661418051313829),(1773,7674750867053080666247),(1774,999917328266616967),(1775,1040453574142902404),(1776,604181540181999570305777287332),(1777,131957436063918),(1778,38689463587328064641073184),(1779,4612154448320548937801),(1780,1067478469435760772),(1781,277331515718200808123054522372),(1782,1035923583082487951),(1783,3800281511003225767943),(1784,468430992672694351),(1785,4722803376019267125279),(1786,9076653868811560542377),(1787,981886983952621719),(1788,1153045214564835529),(1789,4340960596770880803947945057755282),(1790,110510717608068),(1791,3837174995301750185989),(1792,13490364549),(1793,139103321890964),(1794,1139534415078654100),(1795,9445872513900143747292),(1796,64080447947945132453707920),(1797,16980517047),(1798,14429905044),(1799,3837377677628094857224),(1800,1035941177416278153),(1801,609136020865038158979241525385),(1802,1085491219885859022),(1803,16980582646),(1804,1108007568553951415),(1805,4722929486155688968221),(1806,8855464068462723014696),(1807,1040432130444902532),(1808,4722875442960160858144),(1809,12147892357),(1810,10537279621),(1811,7010550965365929853073),(1812,14610226678178284904519),(1813,118209782030471),(1814,38689795678274732819873809),(1815,136905708314825),(1816,1035950523265114246),(1817,9187514494832574906515),(1818,10671423623),(1819,10671497351),(1820,508963389319012425),(1821,99515802632324),(1822,14429520007),(1823,14429593735),(1824,423386199433338911),(1825,72544293960510362747117716),(1826,13221658757),(1827,73753035317174659844440212),(1828,30225949719762040749342724),(1829,68916630976875698041798824),(1830,73752887527039391577047172),(1831,76473782561666368001245357),(1832,959370086871089300),(1833,73753367372096930460377261),(1834,8855193826645483528232),(1835,1153058410180968679),(1836,1121527164602982497),(1837,9003074085041173471396),(1838,86321730297989),(1839,1121526065091354820),(1840,1108003720128938134),(1841,9445818464107209556049),(1842,74357424264358147099312296),(1843,1153058410180960485),(1844,9445818463557252530364),(1845,4612194982366798454852),(1846,77380440032891391016607912),(1847,3837377684775725768740),(1848,104466222629009),(1849,1031445275242807497),(1850,77380144848956865694474416),(1852,968391031162069127),(1853,508966138433806372),(1854,1153054010859307209),(1855,1153024870847832212),(1856,1098999269653364869),(1857,1121517267790217349),(1858,11342684293),(1859,9002898420463094104198),(1860,4722803383716720926749),(1861,4722803382616873754653),(1862,990909029500035205),(1863,67103500524395383366008980),(1864,74357719601440902302261449),(1865,1031427680908943508),(1866,8781695141208057897161),(1867,1040449725517054102),(1868,1067452079008948356),(1869,567040920708928434249931923516),(1870,1153060609002381469),(1871,110512261218452),(1872,9445872513900345000093),(1873,1031441426750709908),(1874,9335178530960543547549),(1875,1153045214564835473),(1876,92918800089233),(1877,1098995421161300116),(1878,1121499673456427156),(1879,1013427027905642644),(1880,1108007568553951367),(1881,75264155684704446714396840),(1882,1108003719927357575),(1883,14295670953),(1884,139102651064477),(1885,103365905580191),(1886,1085495064887869575),(1887,8560329692229227577479),(1888,1153060607928934588),(1889,139103322226908),(1890,549493036112338997),(1891,9445818463007429755049),(1892,1031445275242733716),(1893,1031445275242733749),(1894,118209647952019),(1895,1098999269652856979),(1896,1153049059701104804),(1897,1044928033289470087),(1898,125908377215123),(1899,9003056070092773687460),(1900,140750106206353),(1901,1044949476249747625),(1902,1153060607123661005),(1903,936859236700815493),(1904,1121531563521925289),(1905,127008023060627),(1906,12147990678),(1907,2597141),(1908,77380144848956864486310063),(1909,7933032307332180639879),(1910,120958427046042),(1911,8560329674634894049415),(1912,680074333749919782),(1913,6161680925769783910408),(1914,1108007568822427798),(1915,70126147096801536703266948),(1916,8892375602350102446216),(1917,13490110599),(1918,13490380935),(1919,9335137994716412084412),(1920,1139534415078768836),(1921,1040432131183288470),(1922,117110136520868),(1923,13221675141),(1924,1008928925903593630),(1925,136904768659639),(1926,122060220833975),(1927,139102516601013),(1928,9335178535360133562461),(1929,1031424932129833108),(1930,4464621025928227135520),(1931,13490266262),(1932,98967322140813),(1933,1031424932129874068),(1934,3468379729814993813526),(1935,131957436039345),(1936,1031427681311695017),(1937,1085494515534733448),(1938,1040435979809603750),(1939,139104932913353),(1940,257522661221330479463602135047),(1941,125359158239381),(1942,589329584920792349826102902918),(1943,141574248069601524969143539069218055159814),(1944,887308094182588581),(1945,1040457421293019305),(1946,1842018980395655174),(1947,549711270947250233615007760526),(1948,123709689569481),(1949,1080990362527146057),(1950,3468379733113595944982),(1951,67103500272163014149587092),(1952,792726454291046533),(1953,87421107634311),(1954,135803981824147),(1955,4722929499899450269741),(1956,4722803383715915620369),(1957,4722803383715445858321),(1958,1886474563802468113945743834931206),(1959,136127403299347969266239420352513815232516),(1960,38690238328048516579344429),(1961,3210102794784923336711),(1962,1059403829318340165951524072698214184317403140),(1963,1107986125593895081),(1964,118209782136967),(1965,1098994319703179412),(1966,42540427933790804778689814218281549996),(1967,9335097462319832539309),(1968,1031442526463664276),(1969,15089760920264280948740),(1970,1256566424953634897),(1971,8560104498502420471974),(1972,140754200223925),(1973,1067469673342738564),(1974,563003285574426644),(1975,38690238422650500254760996),(1976,117111478722729),(1977,5111771407403501709985380635541640),(1978,125906632220841),(1979,27204041057644087159070738),(1980,1076477972109123718),(1981,40878466961410820634091620507504132230),(1982,92918800089223),(1983,8560081978854747472005),(1984,1121530461124223145),(1985,235234904737074163655513464853),(1986,140752589652175),(1987,1080994217999302833),(1988,11342610565),(1989,77380144848956866029813934),(1990,995412079304810661),(1991,617050328923709508),(1992,1121499673456427141),(1993,132506252427473),(1994,1613957),(1995,463926291520102436),(1996,4612231007314922176541),(1997,4612231007314922668064),(1998,70126110207819738898407560),(1999,1035953266741813289),(2000,4464566959640202780692),(2001,1139511323186798761),(2002,1837521980522930254),(2003,3837386693623106936873),(2004,257522661737708708588855566374),(2005,31133566349611409837727780),(2006,3726494533608875917317),(2007,1153058410180968502),(2008,121501739794452),(2009,633901773896676370955582980116),(2010,1153060606586691772),(2011,274752016621166630),(2012,604185166959516967586600624276),(2013,92918531563652),(2014,4058752127208774099017),(2015,40545916528959928319303275651009159238),(2016,138554572284025),(2017,54432000286740),(2018,1085491219550249117),(2019,140745004990492),(2020,1044935730206638215),(2021,1153024870848028841),(2022,92367097765989),(2023,954862087519248519),(2025,3542202753600092471326),(2026,8275540065095930354100105585926192),(2027,20771215885574268217015515326938398724),(2028,391843957598109715),(2029,4722929499899114987597),(2030,1648378493358686247),(2031,1918587496001439842308),(2032,3837314627233714348040),(2033,10773348927599706152964),(2034,831924723608170158329017245737),(2035,14429888659),(2036,9933308036),(2037,4722803382616403976209),(2038,4722929486154279657489),(2039,117658348167263),(2040,1135039056150732897),(2041,87421107634308),(2042,138547123134561),(2043,128104447385748),(2044,1080973868241920017),(2045,4722929486155689402448),(2046,26296165952668867930267652),(2047,4722875446807511818279),(2048,21270163231157204949502003630867857484),(2049,688320656035441644330211852306),(2050,2292169807269803029477903456124964),(2051,15053002574194771812358),(2052,123708548235321),(2053,123709689569425),(2054,633901773896676373163666931885),(2055,1022438075987951764),(2056,576514084926234656),(2057,240187571441019956135555612716),(2058,1121530463003271337),(2059,1044935730676441223),(2060,30829305680793252013326340),(2061,191870819483724),(2062,1008928926910234782),(2063,9076870067985376010409),(2064,1121506819946389668),(2065,9298059812248247607377),(2066,8892402627796626940069),(2067,2656412220204165152772),(2068,30224768984008543076139012),(2069,38689795687281932074819632),(2070,139103053660317),(2071,11342626951),(2072,3837386693624247951396),(2073,16712130662),(2074,3837359664329499680836),(2075,2292159902540267738383500297412612),(2076,3726494533608876089364),(2077,1044931881915957381),(2078,1067474069576982676),(2079,71939646596761015184359593),(2080,67103316016415098771914884),(2081,2028389530096798342708507990704134),(2082,8707908163811694452869),(2083,54406384812141717490171924),(2084,299614134230816775455837233205),(2085,247617931981227831982626873365),(2086,1918587497101152796676),(2087,1783478785128718412),(2088,38690238296525518412357661),(2089,125906229543045),(2090,222854899623056136557652131844),(2091,116561924391109),(2092,120960574890117),(2093,8117526773515532419205),(2094,4990062091780815668180820811907206),(2095,1071983720276615337),(2096,963883583378350217),(2097,31435797804513967284232200),(2098,73753182900152593737392292),(2099,14295728309),(2100,30830929165428868883472390),(2101,36573843213834234657816612),(2102,1108003718115508390),(2103,1204360),(2104,3800308533151081603113),(2105,136904567349449),(2106,309519165997544756920166334510),(2107,31435871591491361634066440),(2108,36573843430010865532084232),(2109,14295302277),(2110,30830486416546749686530052),(2111,257522056241781232046686150673),(2112,604186074354943536044875022504),(2113,671102868958666805),(2114,86321730224261),(2115,423386199232012307),(2116,999908531435200647),(2117,999903582089371783),(2118,15100870713),(2119,118211795378312),(2120,14429905032),(2121,1139534415213011140),(2122,104465886920863),(2123,1107989974220185766),(2124,28715198269105930523566118),(2125,468429893160902701),(2126,118208171507848),(2127,1108020211259728038),(2128,31131795439656287464644612),(2129,31435871794169839217975337),(2130,31435281412775142526058503),(2131,161082346160172),(2132,576529479028662357),(2133,118210252169382),(2134,201764276387884),(2135,4132570614954423861292),(2136,1035941177416278183),(2137,4612194981816908029993),(2138,141573250986340454972785257658132562436117),(2139,14295474326),(2140,127008492937375),(2141,10067517575),(2142,1035941177416278159),(2143,810742502202318997),(2144,448172984459766337161220759625),(2145,17249050720),(2146,8275532634131037903363990971015174),(2147,4464575992130506661895),(2148,38689463587326965129150472),(2149,9335178535360133824669),(2150,143617668984422448746939432964),(2151,576529479028695131),(2152,576529479028400181),(2153,963883583378350231),(2154,4722875450107657584685),(2155,38689795687281931806441549),(2156,4501284810151336255514),(2157,4722803378768113672224),(2158,30829748429675369062522886),(2159,851262251309916213),(2160,990909025943101573),(2161,87421107708039),(2162,29621708112329671178600486),(2163,3800421123141765767187),(2164,3837283095438648746001),(2165,92919269867653),(2166,38689795660247137889157167),(2167,14647106637931078631428),(2168,468430991934283783),(2169,117108055801989),(2170,3837283095438648745991),(2171,1744440747405905885262942849515524),(2172,38689795660247137754939437),(2173,74357129229057799958372487),(2174,8191250672474398048391),(2175,14647097629632178044934),(2176,30226798351064124178899015),(2177,6612323053149102333850735174090793),(2178,4722875446808518713392),(2179,139103120883808),(2180,31435797804511218035236869),(2181,427889798859579414),(2182,15089828495700107870212),(2183,4722929483405769351228),(2184,38690238422650499180896304),(2185,2501335041615480475643024160678768423958181192953302786052),(2186,37480242601799905253621788),(2188,807167736690847856388574085126),(2189,576529477887762492),(2191,17115636078020264207270655277385433092),(2192,2089311044680134223620899460161575),(2193,5963285945831437142463892603076614),(2194,57430728755275263724650524),(2195,1751952487889862727),(2196,54707656901242805763563574),(2197,54707656901242805964890166),(2198,6161829570946303131689),(2199,8194816467083355486296141260275716),(2200,576529479028408379),(2201,3278607011270598256519489436786753319976615940),(2202,2066274051777483743252),(2203,549493036112388155),(2204,77380587593330983257415708),(2205,141574414324436284450127576055788496535556),(2206,6076872072835956050872149872825040682739602931604088611192836),(2207,5922721126019670882801484392628228),(2208,30225949715258441121996806),(2209,17531416866987303042596868),(2211,8892371098750475092164),(2212,12147933212),(2213,68009382768435320196866117),(2214,68917036850270319936274460),(2215,4722875449008145948743),(2216,8744333213820017827911),(2217,59849059699060278362177552),(2218,141574414324542747898042865095279531573252),(2219,139103321890992),(2220,1159778963275878535142117317719323794070454278),(2222,6815169430293048153002001983479849),(2223,54979205693468),(2224,10066755612),(2225,441397847553171506),(2227,563009333223710749),(2229,1783460090947706924),(2230,74357830277398994273820838),(2231,1159778958622951738245911202142522800273932292),(2232,66496454660525851450703911),(2233,1212439),(2235,6442917929),(2238,140750106321055),(2240,9500652770469437436107568274426499716190048403460),(2242,9500652770470268365874115103216712745535425003524),(2243,50512935667787629481681904332055871496),(2244,1115167943809529880737083957033292312701272068),(2248,31434322064983672003805220),(2250,279807093712908623206175547400),(2255,1825632288867770111421064421892102),(2256,31435023117832311015792677),(2264,76473007717346079250292900),(2265,16980090908),(2266,31434137593040984951037988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1344456d1730afd 0x14f407f889b11d7 0x226c25588729137 0x42941a18c910f96) (w 0xe4429e85570d02 0x1f2e0ea8385033e 0x1a44898b2d0e11 0x12ac57c88dd0886)) (q (w 0x181430088070fda 0x42940fa83430f96 0xe4408685570d02 0x14f41c281d5033e) (w 0x18340a3857e8d03 0x1c24b885f09a2 0x414086853d1e6a 0x110c03484748f97))) (q (q (w 0xb140f881d290e7 0x1f24538818305de 0x11413588df0eee 0x15fc020804b0896) (w 0x125c43b886b0282 0x212445488f90c1e 0x17242ca85bf0a7a 0x5fe1ef817e8307)) (q (w 0x7d43e588eb0305 0x15642ca85c90e9e 0x3fc08285130d02 0x67c64881d50722) (w 0x45ba0c1c53d070a 0x193c6b087770e0a 0x12542cd857f20fa 0x1d3c3e585fd162e)))) (q (q (q (w 0x3cbc0868105216a 0x60c0fd8d59214a 0x67c1c281d50a7a 0x135c1ea85ce8307) (w 0x15fc287813d099a 0x17243ef91890eee 0x29342cc83470b7e 0x1f34648855b0aba)) (q (w 0xe1429e83211ea6 0x1256118868a8723 0x8a458182c52301 0xc840fa80951e9e) (w 0xd12287c825107e 0x1ddc3e4850f0fbe 0x11cc0f7849511c6 0x133426c84d70c1a))) (q (q (w 0x155c2e4884909a2 0x20ac79a8c910b7e 0xe44082882510da 0x1f3429e83211ea6) (w 0xd0c46c450f870a 0x2014471911b0462 0x20c42cd91130eee 0x3cd43e681051056)) (q (w 0x14f41908f530722 0x46d444b4513870a 0x7b41a183ab05ea 0x201c31f8f510fda) (w 0x125c30784a30956 0x173e4808321070a 0x25946ca8bcb0805 0x1fb2340c803100a))))) (q (q (q (q (w 0xb041ec8681058e 0x97c12d8f4f05ae 0xc841c2834503ea 0xb1e26b84d90922) (w 0x8a458182c504c9 0xb1c1a183b1112e 0x1bc47187770f92 0x135c20e8477092a)) (q (w 0x173c24884d1099a 0x143c2ac8f550a26 0x20ac467891510da 0x41479a88251062) (w 0x67c64881d50722 0x14f41908f530f9a 0x2c0a163c183070a 0x225c1148a79058a))) (q (q (w 0x4141d583b11062 0xb1c0fd8a4d068a 0x60c19087cd1ea6 0x60e29e8385033e) (w 0x15fc1b7846d2265 0x10741ea80ed033f 0xe465638a82858f 0x143e13482270b5e)) (q (w 0x344341900105f5 0x18b43158a430afe 0x143c30388610c52 0x9b4891828d051e) (w 0x5c00d889504d2 0x4400180210826 0x222c45188c5058e 0x237445384971102)))) (q (q (q (w 0x156c2ae84a90b32 0x2224891401b8a7a 0x17f442f8021002e 0x15fc34280ed028e) (w 0x6c26884d70c1a 0x6e29e855d0ee6 0x43d2163c881225d 0x237420e84d1099a)) (q (w 0x485282c7119a 0x1664254801b000a 0x6e29e855b0aba 0x60c2e084d51401) (w 0x156c0d989e909ab 0x60c0ea801b0a7a 0x5e409d80ee8037 0x1074466888082f3))) (q (q (w 0xf40238477227e 0x426884cd0afe 0x44fc023857e8a1f 0x2be4440844300d2) (w 0x144e000850f11ba 0x5c13482270721 0x5e41ea80110042 0x125c88a88f90c1e)) (q (w 0x12a428985af1152 0x6c2ae85990ab6 0x6e29e81d50306 0x4dc89491710d15) (w 0x134426b857f133e 0x14f42ad85af0036 0x6e8bb818303aa 0x6e00d84d5144d)))))) (q (q (q (q (q (w 0x182c306851315d9 0x2204445819e82f3 0x144c57c819f81c6 0x183400f81791976) (w 0x2eec2bf43918c16 0x135600f853d0bfa 0x34640b645cf9c92 0x26cc4bb81531e26)) (q (w 0x23740cf84d48d03 0x14f400f840b0a26 0x1a0e00f8af9033f 0x1d3e4af8e7d12a5) (w 0x6a41fc78b0ce1 0x19c200dc18310ce 0x4f468548618d8a 0x22562ff91069113))) (q (q (w 0xf54010801704d1 0x16bc44a489b9fb2 0x2256500853d0ab6 0x228e00f8f7720f9) (w 0x23664cf90c306b9 0x280444ac89501fe 0x23ce020913e91e3 0x23cc2bf48f7845e)) (q (w 0x21ec4148145045e 0x24be38e821c91e7 0x226c46882310899 0x107444188c511ee) (w 0x2182468c4931b4e 0xa746a148618ca6 0xc9c43e8d5305ea 0x3d4c85288f72206)))) (q (q (q (w 0x23cc46988a31eee 0x1f82521c01f0a7a 0x23dc881832710fa 0x228c7bb88d31ea6) (w 0x23de00f853d11e6 0x7540c187d51129 0xc9c3bb489584ae 0x9940f98d5e9507)) (q (w 0x2eee3d2831f06c6 0x43925f7ce7d1331 0x2eec3bb4d0b864e 0x409c685890505ea) (w 0x20ac1ea87d5227e 0x9b25ddc82510f2 0x6ac0f5902705f6 0x614146838d040e))) (q (q (w 0x8a41b18777120a 0x21a41ea87d51776 0x6164128879000e 0x1d2c3a982c90e69) (w 0x12ac25681851016 0x125c2bf84a30816 0x3f7c1ea88a311c6 0x225430086050c0e)) (q (w 0x22742ab80ff03aa 0xe0c00f88f3122e 0x95c0c187d50036 0x23dc52141858a7a) (w 0x14f40c281450afe 0x1f5400d83830306 0x75444a86010c0a 0x35ac3bb418584ae))))) (q (q (q (q (w 0x236c47288c10357 0x22cc42242c991a6 0xb24226840b2202 0x3f64444857f0452) (w 0x614002813d01ce 0xe0c0c1853d133e 0x181430387d50036 0x95c0ea88950c02)) (q (w 0x1dcc1698366830b 0x8c424a86890e66 0xdb442791808593 0x202c1648579227a) (w 0x12b481381eb0c7e 0x181c24b84a30816 0x75444a86010c0a 0x226c48f8fdf0aae))) (q (q (w 0x44fc29e88f31096 0x3f64618882510f2 0xe0c00f82310306 0x61412b87d50036) (w 0x35ec89c89fc830b 0xb263ea900113e2 0xe367ec8d8f021d 0x8c47ee82c9133d)) (q (w 0x2474429838d0593 0x16f431588dd114e 0x15642d785c10c52 0xe0c0c1853d030a) (w 0x180430287d50036 0x61612b81d5112a 0x3e9448e82c91135 0x16f431588dd0a26)))) (q (q (q (w 0x15742d785c10c52 0x60c29e81850ab6 0x18143ea801b0706 0x95c0ea88950c02) (w 0xb261939162830b 0x8a407381ab1111 0x230400f889b07aa 0x413c46f85130357)) (q (w 0x18043028607092e 0x6ac803857e892b 0x1dac0d08f531ffa 0x3f6c3f6863f0ede) (w 0x102c2558a01100e 0x6140c1853d0946 0x95c0ea86050c0e 0x14f424a801f0aae))) (q (q (w 0x125612b818303aa 0xa2c6ab82a31a1d 0x236c457888d076e 0x41342bf844d11a6) (w 0x215c43f82068c57 0x14852810f0546 0x18fc3e481a10c56 0x128c2558fdb0fda)) (q (w 0x6c0cf8683100e 0x181c0c1853d092a 0x95c0ea86010c0a 0x5b20cfc01f0aae) (w 0x12564d98fef02a6 0x8f4422c26700c6 0xedc1458d570546 0x234c46d88af111a))))))) (q (q (q (q (q (q (w 0x15cc826857f089a 0x34a44ac60501fe 0xa8c03282670086 0x21c41db81ed1aae) (w 0x43c42c8855116a 0x1f240d08895000a 0x12b47ed863f0fda 0x14f4251840b0956)) (q (w 0x95c0ea86070306 0x201c1c1801f0aae 0xa9c05780d28087 0x2be1db828b1aae) (w 0x1c22153c2a5040d 0x1c2244ac2f91aae 0x99c11e828b1ffe 0x2bc3f682a7112a))) (q (q (w 0x11b43e4863f03da 0x39c2bf877708d6 0x14f41ea80e30206 0x7c57c86070306) (w 0x22dc446888310a2 0x413c46f849710ee 0x201c02188dd1226 0x155c0cf83830036)) (q (w 0x95c0ea86050c02 0x2bc22188ac815f 0xe0c00d804315f2 0x3fc29e801f033e) (w 0x95c0ea86010c0a 0x2be2df85588087 0x61429e80431402 0x67e5618d648087)))) (q (q (q (w 0x1ea43da9053169e 0x264c4f0823d865e 0x22560d989a713be 0x19443bb838b1121) (w 0x446c153887910fe 0x6c341859b219e 0x143c8528005003e 0x14f412b81d50306)) (q (w 0x1c248b38890854f 0x216448a8777021e 0x220c43f829d0ca2 0x44fc13588791102) (w 0x110c034857f008e 0x1dda448d0a5000a 0x23144668651058e 0x1400f8891083a))) (q (q (w 0x166c34142c7a14a 0x143c1538805058e 0x6c0c181d50a7a 0x4552153c55704ae) (w 0x39c2bf877708da 0x60c29e84d501c6 0x1dda163c01f04ae 0x107407388c50ca2)) (q (w 0x1a0c2cd82c71fae 0x6c0c181d50a7a 0xb1e153801f04ae 0x442c236c0e30bf9) (w 0x7c0ea82a7058e 0x44fa153c53d04ae 0x15fc02382c7807a 0x13568528fe32206))))) (q (q (q (q (w 0x11b4328c44d0afd 0x23ec43d88d709aa 0x124c205860f11f2 0x75429e82a70922) (w 0xa9e00f82570306 0x6760ce81a103a5 0xdf44c98bef131d 0xb140ce87ed1006)) (q (w 0x459c41787e10582 0x21f414e8859021e 0x44fc13588791102 0x15fc02080450096) (w 0x14852814103e6 0x352022c0ff112a 0x20ac8b3902705ea 0x7240e7904d2276))) (q (q (w 0x18ac3f641cf81c6 0x23943bb87c90cfe 0x40c07388d31a56 0x73c2bf88a3089a) (w 0x102c25584ad008a 0x183430583910946 0x14f42ab801f054e 0x225400d81d50bfe)) (q (w 0x95c0c180ff0086 0x1cd41788752808b 0x172c8af41cf8e96 0x14f400d80450ab2) (w 0x2342022c2570306 0x514289857f0886 0x95c0c181d50a7a 0x2dd489f42a78706)))) (q (q (q (w 0xe0c0c1813706c6 0xa9415042f584ae 0x8a444b83b50fd6 0xbd42bf9141227e) (w 0x21e42cd8777064e 0x209441888e3092e 0xe0c0ea82a707aa 0xa8629e82570306)) (q (w 0x392409b8b751fc1 0xa84268850f0afe 0x7540c1853d0206 0x1141c180ff04ae) (w 0x1c22150c01f0aae 0xe243f487eb100a 0x230448783e1051a 0x166c3bb88e311be))) (q (q (w 0x3f6444482291fa6 0x13441538fdf01ce 0x14f41508ffd0afe 0x10c12b818303aa) (w 0x7c2ab80450706 0x6aa150c1851402 0x21ec47288d709aa 0x183c47c88fb1202)) (q (w 0x1244249840b003e 0x60c0ea853d0542 0x1141c1804304ae 0xa9e17b87508543) (w 0x27f41e388210801 0xa9a17ac9e912ca 0xbd44cf42a7900a 0xf641ed8897054e)))))) (q (q (q (q (q (w 0x22242358fdd0452 0x2be448e81031fb2 0x183400f8cbb02f2 0x60c02188f10c16) (w 0x50c2bf825703aa 0x14f402283830542 0x22241ec82f482f3 0x18345218103054f)) (q (w 0x50c2bf81d50c16 0x14f402283830542 0xbd612b81830086 0x1834695810311ed) (w 0x128c0a1857f0c16 0xa8447881790956 0xe0c2ab81d50086 0x14f412b8183008a))) (q (q (w 0x5e417a899e82f3 0x28020bcc2570306 0x7542ca8fd30b92 0x1564021818504ae) (w 0x4582150c53d02f2 0x5e42ac81830b96 0xa84268857f026e 0x280429e825703aa)) (q (w 0x3f943a642a1830a 0xf6c3ed8897039e 0x247407388890eee 0xd8e3e48a8285eb) (w 0x4c6ff8fe508f1 0xe0c40282f486fb 0xbd4153899e85eb 0xd8c44b837d021e)))) (q (q (q (w 0x3f74117822920d2 0x237c48e88e9071a 0x212465d88a710aa 0x23c42bf85cb0b92) (w 0x60c15081430c1a 0x5e42ac85950086 0x75429e80450706 0xed4384404384ae)) (q (w 0x2cb43b587e50fd2 0x1104034890d1ab6 0x2be445383d506de 0x6843f64045892e) (w 0x11425184ab0c7e 0x75430086050206 0x2bc00f85bf04ae 0x43a022c8070a7a))) (q (q (w 0x2be442d836f01c6 0x457a0bcc01f092e 0x60c1c1801b008a 0x3f8a00dc2570086) (w 0x215c8528f2910fe 0x60c29e810f1fbe 0xbb413242a184ae 0xa9e1a983fd03e6)) (q (w 0x26cc113832f2249 0x439c4cf83e3054e 0x12ac3f683a70542 0x2bc00f804502f2) (w 0x60c29e85bf100e 0x1814303804301fe 0x6c12b81d50c02 0x45dc00dc1851402))))) (q (q (q (q (w 0x10141768680808b 0xe9c88d88031352 0xf8c12b8183054e 0x5e411985ce82f3) (w 0x95c0c181d51fa6 0x1564084810301fe 0x15fa0bcc53d0b96 0x20a42258233058e)) (q (w 0x124c0bc42a190f6 0xa8447c81d50c1e 0x95c0c181030212 0x33ec15341798a7a) (w 0x446c69e8701074e 0x183c0bc8805219e 0x23e42e580ff03aa 0x60c08181090542))) (q (q (w 0x5e612b83e30a7a 0x1344287846d0afd 0x5e402142a18922 0x172c2ac82a10036) (w 0x7540c180450212 0x60c4cf853d04ae 0x3804563417984ae 0x267c150c1711382)) (q (w 0x60c0bc83910816 0x156407f825703aa 0x5e629e80450b96 0x26cc4b283c71aa1) (w 0x267c4f887a9054f 0x3fc12b818302f2 0x21e4569913e82f3 0x3f646188d8f104a)))) (q (q (q (w 0x95c0c181790462 0x23c4022804301fe 0x95c0c181d50036 0x60c5d5915e8037) (w 0x4522021c01b04ae 0x3f4c268857f026e 0x3db42e481d50b32 0x2eac12b853d0ab6)) (q (w 0x73444440458036 0x41a20bcc32911ea 0x14f42898f7722b2 0xe0c12b818303aa) (w 0x50c306857f02f2 0x7542cc855d008a 0xe0c2ad85c904ae 0x267c00d853d0086))) (q (q (w 0x61450082570306 0x10e3d488008037 0x3522022c1412099 0x5c20bcc2f105de) (w 0x26344b3818582a6 0x10413381f306a6 0x8ac0bc91730afe 0xed40d08a710c7e)) (q (w 0xff20bcc0ff074e 0xbb44cf83e31682 0x45cc2bf804104ce 0x1c1453882c10456) (w 0x3fc0bc87ed0cbe 0x1804827882b1a7a 0x440a0bcc6070c0a 0x5040ce857f058a)))))))) (q (q (q (q (q (q (q (w 0x235441580ab218e 0x2ae4708fd314e2 0x195c85291430eed 0x6762cd90cf0cbe) (w 0x7dc32f80ab0fd9 0x34f4470882b214a 0x5e48bb819d11d6 0x3fc12b81d50306)) (q (w 0x2c5c6ac81090206 0x34f429e85590036 0x6765f78b2282f3 0x67458b80ff0541) (w 0x20144f4853d0ab2 0x19540bc8803100e 0x60c0ea85ff0036 0x426c1db417984ae))) (q (q (w 0x29c46ae8844839b 0x1fb432f87052242 0x193c3bb87c9039a 0x38c073857f20d2) (w 0x215445b810f000a 0x104420b904f092e 0x180440380af0832 0x60c29e85730c0a)) (q (w 0x3fc00d825703aa 0x3574132422b82f2 0x41a453882a1a242 0x4294826857f09a2) (w 0x1fb43e4865f0e0a 0x60c0ea911b0fd2 0x106458b8d5904ae 0xb1e00d853d0ab2)))) (q (q (q (w 0x1ddc177c7c90399 0x1407390690c9e 0x215445b857f021e 0x3f4c4708497008a) (w 0x1ddc0738fde85eb 0x433c32f8657214a 0xbbc3f2437d8b36 0x216432d865f116a)) (q (w 0x38c236810f214a 0xbd4268860d0afe 0x60c8bb82c706fa 0x8ac0bc825703aa) (w 0x156420c8b171ab2 0x5e4406801b0a7a 0x264a0bcc53d0ab6 0xb2c0e9422ba29a))) (q (q (w 0xb1e6c58265059a 0x7c416382fb1a1d 0x193c891906900de 0x39c07287771b0a) (w 0x22942bf810f000a 0x11442a888710ee 0x16547e988e1092e 0x19542d7822b211a)) (q (w 0x1be438287db04ae 0x7bc1479186808b 0x2284438832d012a 0x215c42a8d851086) (w 0x43c852826b10a6 0x38c2368047007a 0x133426c860d0afe 0x8ac846804509a2))))) (q (q (q (q (w 0x1c1412b86550b5e 0x22ec0bf40458df2 0x221c432888f1976 0xb0c89188851116) (w 0x2dcc6c787730c9e 0x4009801d2212 0x1f6c38280450006 0x7542ca853d1b0e)) (q (w 0x172c115908d0b92 0x6c32a85af0b7e 0x5e42ab82570306 0x7c405681d28003) (w 0x32406681d28007 0xc633806f04d6 0xedc14783891b12 0x214444688b710ee))) (q (q (w 0x134486290691fa6 0x1407180e50afe 0x17240ea85950a7a 0x7dc330864f0ee6) (w 0x42342ab87e30cce 0x16bc2df85cb0456 0x95c0c1865502f2 0xf413540038036)) (q (w 0x15fc1478659008e 0x183404a83b703de 0x134426684d909ae 0x210c45088b510e2) (w 0x215c42c8855114e 0xc0878fdf10a6 0x3514330866703ee 0x165429e80010fc6)))) (q (q (q (w 0x8ac84685c903aa 0x19542d785bf0b96 0x155c12b81830036 0x5e42e5880d02f2) (w 0xcac15088968003 0x198c3ed87050eee 0x70c06a40038c9e 0xb543b7850d01de)) (q (w 0x2fe43f380730e5a 0x357411681cd04d6 0x1163278005051e 0x29c43e491372261) (w 0x7dc32f8095008a 0x15fc834864f0006 0x20ec45b884711d2 0x125c46e88a70276))) (q (q (w 0x42342ca8fd311c2 0x95c32a85af0456 0x1f6c68b4003800a 0x2b6410819c808b) (w 0x20841f183c70801 0x1143a589fd015a 0x18342bf80ed12ca 0xc26884cd09ae)) (q (w 0x10642e481d50bfe 0x14f4000855d0822 0x16bc2df85cb0456 0x95c0c1865502f2) (w 0x452c11540038036 0x45740e740ad8caa 0x15fc21c9103015a 0x431c85281410cbe)))))) (q (q (q (q (q (w 0x2354415891d11d2 0x3f4c47088dd114e 0x8ac84681d50a7a 0x106412b81830caa) (w 0x267a056c01b0822 0x15fc2fe90c72256 0xc05684d10c1a 0x17240ea8595101a)) (q (w 0x14f4000855d0832 0x5e42d785bf0b96 0x600d82570306 0xf8432b83890fd5) (w 0x182c2cd88c10356 0x8a41189069218a 0xe0c0028fd91112 0x156458b855b1ab2))) (q (q (w 0x134429e801b0002 0x9aa001c25703aa 0xc9c1b681f722d6 0x3d4c11790a50082) (w 0xc0878fdf10aa 0x156420c8ffd0afe 0x95c0c1853d0ab6 0xe00d80010706)) (q (w 0x2b653883db1fa5 0x104405681f71b01 0x8a411884d120d2 0x4f47ec88890afe) (w 0x35641c1853d000a 0x16542df801b0002 0xd82064c25703aa 0x1c14022836311da)))) (q (q (q (w 0x3eda022c82b0cae 0xedc04a828f109a 0x21043a587e7230a 0x35641588b1113e) (w 0x3960ce8cef0e9d 0x1dac06a8803100a 0x15fc0f780450cc6 0x133426c84d70c1a)) (q (w 0x20ac438884909a2 0x7542ff853d214a 0x8ac0008d590706 0x60c32a85bf0b5e) (w 0x106400180c904ae 0x392022c01b0822 0xd9c3b787e71006 0x7bc8c087e1058a))) (q (q (w 0x133426c860d0452 0x21244498095039a 0x20ac42088711162 0x35641c181d50bfe) (w 0x19542df85af0456 0xc06482570306 0x197c0fb84110832 0x6c022865b06c6)) (q (w 0x3f4a04ac53d0002 0xdb426880ad07ba 0x2540a2822f0afe 0xe0c29e804503ee) (w 0x16fc00d80011ab2 0x95c0ea80030b2a 0x2b45ee8fd2808b 0x35641c1825703aa))))) (q (q (q (q (w 0x34204ac01b0002 0x350c43a80d183de 0x34417d40d5912e 0x21a443188a110da) (w 0xd9406a839501d6 0x133426c860d0afe 0x363c114809509a2 0x3f7c00980192212)) (q (w 0x1c1437c87e30ee6 0x199c33290a50fb6 0x16542df83830306 0xc064825703aa) (w 0x429e80450aba 0x449c42940198036 0x747fe810f0afe 0x324022855d0032))) (q (q (w 0x75429e80030b2a 0x46ac82570306 0x8a483540038036 0xd8c00cc8ed1126) (w 0x20ac1c186570e0a 0x20ac1c18018808b 0x1dac1da87ea8033 0x1148b386630032)) (q (w 0x67200cc383214a 0xe9c4f4804586a6 0x433c3f58803100a 0x17fc0c188e10b36) (w 0x197c0f980ff0caa 0x20ac0ea8d59209e 0x2ecc08181090032 0xc2e58b170ab2)))) (q (q (q (w 0x400d853d04ae 0xd9c16284b0812b 0x172c1c187eb0ede 0x200c02240c98452) (w 0x27a41b3876f0fca 0x69c8c087e1058a 0x4dc06483a70342 0x134426684d90afe)) (q (w 0x413c4498229012a 0x7542ff81831056 0x3fc6ac83830caa 0x196c1b181f703e6) (w 0x40c08480190cbe 0x156412b8b171766 0x400185cb0a7a 0x182c69940458036))) (q (q (w 0x9ac4038d530156 0x134402087eb0fca 0x8bc2bf836d0ede 0xd8c02281451ea6) (w 0x640fb865b0cbe 0x2c5c2ac81030212 0x14f400185cb1766 0x35641c1825703aa)) (q (w 0x289a000c01b0002 0x412b818310ce 0x4f488f86508007 0xb1444b4019800a) (w 0xc9c1b681f72206 0x8bc85290c70afe 0x6441581451ea6 0x180482788dd11aa))))))) (q (q (q (q (q (q (w 0x33b200cc3830c0a 0x95c4cf8a012186 0x105c20c80190caa 0x6c29e8b170ab2) (w 0x7540c180010006 0x60c488400384ae 0x95c00185af0caa 0x33f450040198036)) (q (w 0x644f4801b0caa 0x95c00080030b5e 0x612b8183133e 0x3d4a001c6d70909) (w 0x11ca00cc3210702 0x3cd200dc4d1099a 0x31ac64140458032 0x270204ac821062e))) (q (q (w 0x3fc5c280ab962e 0x326000898b0a7a 0x289a068c53d0ab6 0x1ba477c40d581fe) (w 0x349481b40e5811e 0x1ea472340e78c7e 0x11da075c2110dba 0x3ddc0f6806780ce)) (q (w 0x3f5457c88771e6a 0x414085801f2222 0x5e6000898a81df 0x19d20bfc2f303d9) (w 0x60e36e820d0e26 0x84c1c08ac702e1 0x12ac53886751ea2 0xb043b787c90dee)))) (q (q (q (w 0xe9c5e587e90fda 0x42c4b281831d76 0x2bc20480eb133e 0x18143008fef100e) (w 0xc5c07f853d0ae6 0x2d02075c9f10dba 0x25da0cec2111da2 0x3f1c5898381144a)) (q (w 0x6744cf810b12ca 0x2084202840707b2 0xc5c36e80eb13d2 0x1012075c9f113fa) (w 0x3a4c5a08a5d07da 0xbb458941ab9eea 0x267c08580ef12ca 0x208c07386310356))) (q (q (w 0x181c30286011fde 0x3fc3dc85730c4e 0x156400f874313e2 0x5e450080eb1916) (w 0x249a073c53d01a2 0x1ea47498c57074e 0x8d44fb40ef8422 0xeac14188930d96)) (q (w 0x2c0c4159043044e 0x8341c083210032 0x3aec1ec83e30536 0x6ae4bb89f107fa) (w 0x6d42f38e850149 0xc2452e81890372 0x6ae4bb81ab062a 0x13342bf803d08ed))))) (q (q (q (q (w 0x224c7e98f771056 0xb042cd87c90e02 0xe9c5e587e90fda 0x4147c189650356) (w 0x102c077899f0216 0x39c4f48b851382 0x322c2ac8409003e 0x3fc50089f101d6)) (q (w 0x5e406880010a7a 0x224a068c53d0ab6 0xa22073c87102fe 0xff2075c433010a) (w 0x5e651a80ef94ba 0xccc0a8820f001d 0x5fe1ab817106a6 0x5fa0d5ca6313f9))) (q (q (w 0x262c3d283c901aa 0x6441540d58002 0x105c047904f092a 0x15cc58b85591382) (w 0x41408680ff0a7a 0x125433d9094839b 0x74e7f789b307c6 0x75675d820d0511)) (q (w 0xda44a4884f01a5 0x128c09b82ed062a 0x23c371816d03aa 0x102c25680751382) (w 0x20a424b88371096 0xc8400c8f35104a 0x27c42ac81d30702 0x4144b283cf039a)))) (q (q (q (w 0x14f407f810b021a 0x181430380011316 0x3fbc06a899f0c02 0x382c4d940758ae6) (w 0x14f403a855a81a7 0x6e41ce8a5c80eb 0xf3c2f48ac90802 0x3fc46c810b12ca)) (q (w 0x3d720e6c9e92186 0x29745488f750fa2 0x455c53182fd11fe 0x29720e9c7a50792) (w 0x7be203840107ca 0xefc6478a5d19bd 0x8ae4d981f183de 0x262c03a81cd0ab5))) (q (q (w 0x1d606880010a7a 0x54405f8f3703c5 0x11629e8044817f 0x3b5a068c76f0689) (w 0x3443f4428f8d96 0xb1e0478cb68543 0x1c8a166c4430afd 0x6f43ff809b013a)) (q (w 0xa64050800e813b 0x6f40dc8189030e 0xf741d880ac8143 0xe040228a251966) (w 0x55c54440ad892e 0xc04186829885ab 0x22240c088f485df 0xd242ae80211056)))))) (q (q (q (q (q (w 0xe0400c8321008a 0x282022c86b0a7a 0x62414c40a18786 0xf0c0de81b90136) (w 0xbce6ae8a708303 0x12a44808f350ab9 0xbd62ca8fd30c1e 0xbd217dc8790409)) (q (w 0x6c23c84730082 0xcae0a082cc85eb 0x293441283b105f5 0x155c20884131e9a) (w 0x3f4c266838105ea 0x2b217ac5c90b2a 0x2b62e485950c1a 0xd4c51882091ac9))) (q (q (w 0xf1c0968123158e 0x172c4b280011316 0x26cc4cf832f00ea 0xfc41f7829885f7) (w 0x6245e58e70865b 0x78c0ef823f0182 0xf8c0a990950992 0x26cc2ff89771fa6)) (q (w 0xd96563817486c3 0xdf64e08e85011e 0x10e41c6cf3313ed 0x20ac09d857f06de) (w 0xcac2348413197a 0x1f2c2ae43918a7a 0x21241be83910656 0x165429e83610c1a)))) (q (q (q (w 0x16fc2e480011316 0x26cc03a85cb12ca 0x30344fe42fb85f6 0x27c465e81f30657) (w 0x39fc74983531042 0x48c77683c7170a 0xdf678b89c086c3 0x15fc09b813d05ea)) (q (w 0x640568fd309a2 0x16bc29e8361133e 0x1724000898b0b2a 0x172c4b285bf13d2) (w 0x3ba056c2fb00ea 0x25940ef83cf0312 0x3fbc2e083e302a6 0x26cc2ff85730c0e))) (q (q (w 0x3bc86181f081df 0x44c580751366 0x272077c0ad1402 0xd5c1a9878f0422) (w 0x5fa04ec7a507a6 0x267c3d283d30246 0x3e944b2904f008a 0x18147f785c10b7a)) (q (w 0x1d42ca85730c0e 0x2b450080011316 0x430c0e9404581de 0x11488340ef93d2) (w 0x1d42d780ad1402 0x1c5451340458bfe 0x2b608a817080eb 0x1d9a0bfc1871e7d))))) (q (q (q (q (w 0x26c217ac52d0dd2 0x1f1c3bb42fb997e 0xcdc7814361a096 0x3ddc42485588723) (w 0x30d21cac53d0876 0xc5c1cec3ff1b3e 0x28044fe8fa30792 0xfbe40188071016)) (q (w 0x9be13b826f0ced 0xe4a13bc0451419 0x170403a43938b7e 0x262c4d98a9907de) (w 0x259203ac99f0002 0x35477283ef8b82 0x280403a814312ee 0x27a413b81370726))) (q (q (w 0x27da03ac99f008a 0x3561978f031406 0x11e400786971979 0x18c042807d0a12) (w 0x11a4754816d1292 0x3fc0918bfe84ef 0x25dc04a89fd04ee 0xdf406a89b30286)) (q (w 0x3bc5008a0d026e 0x14f44cf80750c4e 0x1d6000898b008a 0x48408a902f001d) (w 0x3fc51385c112ca 0x27a4506813702e2 0x256000898b008a 0x3f0437c90491b0d)))) (q (q (q (w 0x1e4c64486d113fa 0x3ccc78189f1197a 0x14f421c844113ee 0x1f5423480011316) (w 0x35629e89b30af6 0x21241ca80c906c1 0x64190810d1056 0x3542bd843b027a)) (q (w 0x283409b837d0a7a 0x44c5804500ea 0x156c2db8f768193 0x4f42bd80c90aba) (w 0x4dc1be853d01aa 0x262c0228075141a 0x31b464740c98002 0x104481440d583de))) (q (q (w 0xd1c2ae80210546 0xc8400c813d149a 0x73406a89b30702 0xdf40648a012186) (w 0x2543138a0d026e 0x262c022853d00ea 0x1cb43a840018002 0xf0c61e8298808b)) (q (w 0x3c0c3c98c8880eb 0x8ea064c6d7012b 0x3567ec88890596 0x824052878f14c9) (w 0xd4c0de8357013a 0x77a04ec12d0f4a 0x5e202ac1e100aa 0x28d402a40ef8312))))))))) (q (q (q (q (q (q (q (q (w 0x3bc0dc405581de 0x7361fe830902f3 0xff426183150149 0x3bc51a8179036a) (w 0x74e40c81d282f3 0x3dd43718a5d0511 0x1f47a142778422 0x5fe0a5817e86c3)) (q (w 0x5b411f824704e9 0xfac0a9909507fa 0xdf61848a3484eb 0x320a1c9c401080e) (w 0xe4c1e683bf14ba 0xa021cac8190727 0x2974120c24100fa 0xfc620990548787))) (q (q (w 0x11d220bc085001d 0x1066221857f007a 0x1ed47998bd5203d 0x12c630d849e8927) (w 0x2c2a26ac2a50689 0x2c7c14c450d9042 0xc5c589450f865a 0x20ac42445139042)) (q (w 0x15742ac8105021a 0x25636880948b37 0x1b7438787a1107d 0x2acc06445cf9c0e) (w 0x254c40b8e9c8193 0x18f2307c9bf1376 0x221c470462b89e6 0x129625284728ca3)))) (q (q (q (w 0x2f2a32bcba90805 0x7bc5f4865985fa 0x19865ea86908cb7 0x19ee009801f19e9) (w 0x121a33fc2e717a9 0x2d02340c521084a 0x193434a46839eae 0x1c5600089fe8c9b)) (q (w 0x2d3c5a08bbd1be9 0x1e7c3d8832f1d5a 0x1a0e19786828e9f 0x55c34188c3001d) (w 0x1c543d8874f01e2 0x35941048ba28e9f 0x1c543d8874f0d06 0x41841434683865e))) (q (q (w 0x1f2e3d88ee08e9f 0x2f92341c683133d 0x1b5472b47db8dd6 0x20fe1068ae8901b) (w 0xf1c0968a8102f1 0x210639c8690825b 0x2832421c529093d 0x1d92422c1430c0e)) (q (w 0xf4c60f48478e76 0x213640a8e069097 0x213e38786dd0ce5 0x3bba428cae90531) (w 0x116c7ce48578dae 0x314c42848598dae 0xa2416c8af51e42 0x48c6e24851850a))))) (q (q (q (q (w 0x218e3738b9490b7 0x2196373881b0f85 0x270429e8c2d12c9 0x270242dc85b1402) (w 0x7cc50088651426 0x2d1a42dc71510b6 0x16fc58b4867967a 0x270429e89e910d3)) (q (w 0x2147dd485b90b6 0x216e42d8a0090d7 0x1c9243bc21113e1 0xaec25e87bb103a) (w 0xd6433b86730f12 0x1b843cf8e9318ae 0x19ca43dc9f10422 0x2e543c286771ed6))) (q (q (w 0x1e7c2a889f10dc2 0x1c5442d887b024e 0x413a42dc85b10ee 0x10dc24748779056) (w 0x3e7402f825490f7 0x4084142835905b2 0x1eb43c4808f0dd6 0x21ea43fc79f14f6)) (q (w 0x21ee6e6849909ba 0x2216233805d02e9 0x21fc1078dcd10f6 0x1eb43e1875b10f7) (w 0x1bac53d808f0f0a 0x1a0c2b9855110b6 0x1fda3adc7150f3e 0xd5242dccab18be)))) (q (q (q (w 0x1e7c1e488131f96 0x27dc36a8b7690ff 0x222e3cf89c12062 0x222c4e090312065) (w 0x1c543ad887f03e6 0x844428487f93e2 0x1b8434b886b10a3 0x21ae3ad871510fe)) (q (w 0x23c793885110f5 0x15443ad886b0dd6 0x1a0e38a86830ae6 0x1d6e373880f0f85) (w 0x3daa428c7ad1dc1 0xd633b8673006a 0x378c24c84371429 0x116c34982dd1e3e))) (q (q (w 0xb7604082491516 0x21ae39682350d0d 0x2f9243dc6ff20e9 0x1a0c4cf487f8daa) (w 0x222e15984068d07 0x253a448cd7f0ab1 0x41bc0074895879e 0x227e02e90fc913b)) (q (w 0x2bc2450cfff2031 0x313c78348a38866 0x1c442118674914b 0x3a4c6298034915b) (w 0xa645958840915f 0x22d622a849e9167 0x1fe4200871d1469 0x15741a086649183)))))) (q (q (q (q (q (w 0xbbc3a743418eee 0x25419a8a1f09ce 0x15ea04ac2471e06 0x137423348d18872) (w 0x2b0246bc48b091e 0x3c0a46cc1711b1a 0x19d246dc7cb0f02 0x23a637182130856)) (q (w 0x2aaa475c44315d9 0x1e1433b48ed8042 0x236c4fb48f18ef2 0x95616c825491b7) (w 0x1c52479c289050a 0x75c0dc48f79732 0xfec02a41cd839a 0x194c7b940558612))) (q (q (w 0xfec07781ba83af 0x16dc53848f98612 0x1b8460b48fb8b92 0x24161658d329203) (w 0x35d4384490f86d6 0x84c0eb88f29223 0xfc42cd41d78f36 0x166e29e86050c02)) (q (w 0x4dc0a98fef1419 0x305400749278ae6 0x5841bb83371353 0x15cc3038fef07c6) (w 0x236a509c7b106be 0x270246dc53d1406 0x236c2ad80ff170a 0x23dc2df87150a7a)))) (q (q (q (w 0x23dc38a89271426 0x75e37081d691b7 0x2e147ce84390afd 0x75c2ac8cbd0dd6) (w 0x5440a5800f010a 0x14f42b985511fde 0x4dc50681370b7e 0x7b443a889683af)) (q (w 0x207446d81d6924f 0x3a0ebc8f70e2a 0x259404282e91712 0x42c0b68ea906c2) (w 0x27dc72c855b01fe 0x14f458b8c6f13e2 0x166a174c5bf0d06 0xba409e859b828a))) (q (q (w 0x3fbc4d98f171382 0xba634185730bfe 0x3c5c4e085050c69 0x16fc38a880305d2) (w 0x236c4fe81d711ee 0x45228715103a 0xb1c55a80e483af 0x446431a40e58a5a)) (q (w 0xba6293864a858f 0xde246dc5230ed1 0x62c0db48f7829a 0x28563cd87ba9427) (w 0x27a2521ca471381 0x2a064fb8a6590fe 0x10440ba806308e9 0x2a0463781370882))))) (q (q (q (q (w 0x1c540eb8a429503 0x21a2540c7151502 0x75c5218a810a7a 0x2f944f448698e2a) (w 0x2a0e37087c29503 0x1c5454086e113e1 0x21a44f84a8190d2 0x4142cd8c6e90d3)) (q (w 0x3ebc8198a030ab6 0x21a4370879b0f76 0x1c540eb86830a7a 0x75c5218a810b7e) (w 0x2bb20ebca010e2a 0x2bba2cdc44b088e 0x1f545224237846e 0x75e00081d710d3))) (q (q (w 0x2a0616a83f9202d 0x126c2ee80a511f1 0x3bc0ed84ed0c42 0xc2418a83f900aa) (w 0x15687583cf03aa 0x2a4247cd0a70409 0x2a2656483cf05fa 0xe7254cc2a30521)) (q (w 0x44521cec3170e2e 0x291c4d04aab89fe 0xd043e288909567 0xd0629e84110c9e) (w 0x2592448c4110ab9 0xd043414ad38216 0x1b844fb89f103ae 0x75c3cc880d1f5e)))) (q (q (q (w 0xd040f88ab28683 0x28bc4bb434183ae 0x2ace1c98976945f 0xd040eb8c6f0286) (w 0x1e640eb880d13ee 0x10021a0c1d71486 0x2a421becb1306fa 0x1bdc4954a4385b6)) (q (w 0x141c6334ae98ffa 0x2c7e3278c0895df 0xac436f85f10e45 0x28ec3e187fb0eb2) (w 0x27044b283cf1592 0x1e643ea8e170f06 0x1b1c58b89f08be3 0xdfc5814a3b8a7a))) (q (q (w 0x181c2bd4b3d8462 0x27dc2208b3d07c6 0xb6c54885af1476 0xf3c564840107b2) (w 0x14f44c5896513d2 0x1e643dd810b0be2 0x1bc59647bb94a6 0x1eee1a087ba9477)) (q (w 0x15fc51a814312ed 0x2b243fc82b10802 0x25944d98441079e 0x1eec3c187b12066) (w 0x1e6429e810b0be2 0x3ecc37b8b1e8563 0x27043e186df13e2 0x385c3c190331316))))))) (q (q (q (q (q (q (w 0x2a422f8c7990a7a 0x2b2420082db1f62 0x30a44a447bb8a7a 0x2d3e5838964968f) (w 0x2d3a3ddc53d0f76 0x14f44f487bb079e 0x1eee1588a530f32 0x25dc46083a7068d)) (q (w 0xc844f8857f0286 0x26cc60184412146 0x1e0c3d890331316 0x14f415885f10f76) (w 0xac619d83410f32 0x1f0a2f8c3c9133d 0x2eb467c47bb8dbe 0xd042f88e17133e))) (q (q (w 0x28c44cf42b18562 0x2dd67bc8dce8683 0x2a42158c8130561 0xc0c18787d11a2a) (w 0x24225bbc40319fe 0x2c647324b89879a 0x44d45d74ba386ea 0xd3454f8924975b)) (q (w 0x2ece39b8692953f 0x1fe41ff87171469 0xac434d87c29777 0x1cdc3b342b19026) (w 0x2fbe158871497bb 0x27fa5fcc45b001d 0xf347da42b18562 0x19cc01b8f310866)))) (q (q (q (w 0x1e8438786c50ce2 0x4dc2be4bff8ca6 0x19c449786769813 0x17a4544492f8f42) (w 0x45c16e800e982f 0x307e7da843285bb 0x145c3b44c2d8436 0x1f3c5d48423093e)) (q (w 0x2ffc5934c318ce2 0xe144c54c3592fa 0x30866108e1c987b 0xa1a62fcc1d12f9) (w 0x1e2c6184c6b94ba 0x1c3c3d08c431b6e 0x31be7e689f09863 0x1a6c61a8cb79862))) (q (q (w 0x262c35f89fc986b 0x27c261acc351977 0x1ce435c87610e1e 0x1a6c5d48c8f1316) (w 0x30d465d8cbf877e 0x196c72089b2986b 0x25dc7f78b0712ca 0x337e1c9853d0ae6)) (q (w 0x305c83781ef1bf5 0xe4c4f48b851e2e 0x1e8466f89c1011e 0xcec2b98551198e) (w 0x2de414341ef94c6 0xefc52e8b799656 0x154461a81ef079a 0x2fbc4fb833b0d36))))) (q (q (q (q (w 0x2cac14141ef8562 0x3dd4108883f14ba 0x32dc4e04c178ca6 0xf2465d8cb78d36) (w 0x331a61ac9f7186a 0x1a6c531899f182e 0x263c047828699bf 0xefc1e48a5d1656)) (q (w 0x30d44fb8cdf079a 0x2fbc34d855103de 0xf2461641ef8562 0x1c3c5ff86730ce2) (w 0x261c4c187a10ca6 0x19c25ffc69b184e 0x213c3878213183e 0x1a6c66587a10ca6))) (q (q (w 0x3cea427c55113fa 0x1adc5ff884f14c6 0x154423486c30d7a 0x40fc26e874e909f) (w 0xc5c64787390ece 0x1d3e1df83cd1656 0x307e5de814d1211 0x27dc2b9874f13f9)) (q (w 0x1af435b8bff109e 0x15440f784690d86 0x7be1588bef0d36 0x27ca427c8171975) (w 0x2fba5ffc9850d7e 0x213e0f782b1109e 0xa3e2158213051d 0x18e202ac15100a9)))) (q (q (q (w 0x12240f4866f1e22 0x25a46f18783126e 0x1a4c34a831505fa 0x116c1248a8b00aa) (w 0x205c401857310ae 0x23c32987a11032 0x5c409b8a0c90af 0x3fbc7204a0d822a)) (q (w 0x2b6a545c57312ee 0x15640c817900aa 0x3c5408a8b10ad 0x15cc02a8fef141a) (w 0x20fc3d0828f011e 0x267c6638b4f0ca6 0x1a6c29e90c31382 0xb741ab4055902e))) (q (q (w 0xa3e666869b19d6 0xa3c1988b2b18d5 0x305c666808f156e 0xac42a880550f4a) (w 0x1a6c42781ef102e 0xefc5bc405597de 0x27dc02a83cd07f6 0x7bc5f7869b109e)) (q (w 0x15435e8d7a80ab 0x1f545f782b103de 0x261c618898280ab 0x434d81ab12fa) (w 0x1ab4352869f1af6 0x1543ea82b10002 0x7be0a98c6c8357 0xa3e63582e30ec1)))))) (q (q (q (q (q (w 0x29740478c8f0e1e 0x25344af860f12b6 0xb761e783bf0faa 0xbd43b0870f13bd) (w 0x183e0478c6b05c6 0x2702427c53d160d 0x2ea44c5884f0c1e 0x434f86ad0d36)) (q (w 0x1a941df8c8f13fa 0x1a6c0d582dd0002 0x434f86a50d5a 0xa3a16ec0550562) (w 0x26740478c8f14ba 0xb744c789791332 0x6ac1e483bf0faa 0x1a7c35286ad0d36))) (q (q (w 0x35ec02a82b10002 0x1f5415880010d4a 0x1aac00041ab80aa 0x15602a81ab0562) (w 0x30c20d5c6610d29 0x28d432b428f8db6 0x27c414789c08563 0x27b435289ea85bb)) (q (w 0x195e1608bac8c1f 0x213e3b08739191d 0x22ba42bcdb71751 0x114c5d948af8422) (w 0x26762118b0092fb 0x2162506c51717b9 0x1cdc24f48598102 0x2c0638b82989503)))) (q (q (q (w 0x3a42183c3071761 0xacc3394b798e6e 0x1e0c3c28c432102 0x1b64407870f0f42) (w 0x1f3c2ee87fe975b 0x2d961138b648bbb 0x7ec4d98fab13ed 0x2ece3628e5a9763)) (q (w 0x3bf40078ac70159 0x2422056c9b317ce 0x13ec31e4bdd865a 0x305e0a9817497df) (w 0x5c2613cad1127d 0x30b66c68be197c2 0x2b0c0ba4c3197ce 0x337e1918a70986b))) (q (q (w 0x33e63fb84b71955 0x2cb267ec2b30cf1 0x7d41a24d0b80d2 0x2d4e0908b529a1f) (w 0x10ac0b780330ced 0x1a41354d15810e 0xb360a282cc9a2f 0x294a68cc0311a35)) (q (w 0x1ecc6be4a538f5e 0x34ae19790529a37 0x25f2456c6db1159 0x1e6c733497d8d9e) (w 0x35362548d789a93 0x36726aec6a31f4d 0x1b3c5bc4d5f8f6a 0x35863ce8e6c96f3))))) (q (q (q (q (w 0x23d26b5c6ad20f1 0x186485c48f58652 0x2fe00680be9aeb 0x22ba1cec8170739) (w 0x8d459b48af8f52 0x35e63518a78966f 0x2726bec8072181 0x1406a409d87a6)) (q (w 0x3563518b1e800b 0x467a04ac6d10129 0x1e844604b1f8886 0x1e941e9811a9183) (w 0xd5c3ca856a8237 0xf4c09887a50bde 0xaec52c87228263 0x19a474184350ff6))) (q (q (w 0x1e1c2b384bd0f86 0x2ed43c185e10fee 0x23d2334c8110f32 0xecc82848118a8a) (w 0x2fe24e80be91eb 0x34420bfc11502fd 0x48c5184d118822 0x1b45764a3187a6)) (q (w 0x1f445804aed89fe 0x27c2580c7fb0ffa 0x2cf26bfc9c10dbe 0x175442d4d8187b2) (w 0x3e1c203485b8f9e 0x139c8694d858ff2 0x362682f8f33012a 0x1d326c5c07f0919)))) (q (q (q (w 0x14bc2874d9d8552 0x2bb423a450f865a 0x1cd2297c6c108e6 0x62c0ef4aeda15a) (w 0x283416c82509b4f 0x121a16cc6cf12fa 0x257a506c1771e56 0xf045e84dc58a0a)) (q (w 0x2f3c0bb43c18f4a 0x37ee569899e9beb 0x26564ca810b12b5 0x2612277c4ef0379) (w 0x260e7cf89830d3e 0x261635286ad130d 0x262c4c3c6ad13ed 0x307472a8c5e9c3b))) (q (q (w 0x1e143c9837698bf 0x2ecc15990809c8f 0x1a7c4fb4e558ca6 0x54c7234e5793e2) (w 0xd7c6618ac69cb3 0x1e9457a8c9c9987 0x1adc34f89b895eb 0x26dc35589ea993b)) (q (w 0x418481f49eb993a 0x327614b87391e46 0x1fea307ccd30c1d 0x257a669c78b0efa) (w 0x124a72dc95b0d62 0x23c4dd449385ce 0x26ec35289b89ccf 0x2a7e0fd8a9e9373)))))))) (q (q (q (q (q (q (w 0x15a2655c7cf1955 0xc0c5484e6d8066 0x195c6474a918806 0xa6232bc3a70fae) (w 0x42942fe4e77849a 0x3a7635c89249d23 0x3b5e04b812f0379 0x2aba770c0b903c5)) (q (w 0x372772c6530d92 0x3bbe05c81e309be 0x1e8c38d842d0cf1 0x100452184069e07) (w 0x40ec15b82249487 0xb6c14c4f078506 0x3c4e32990649e23 0x3c8612387b51ef5))) (q (q (w 0x2d7a406c8131019 0x417a791c6530426 0xebc44b44938926 0x10545464f298752) (w 0xd1a101c2031f5a 0x4745b34a8d8646 0x3cbe3698ad696cf 0x1602798cfff05ad)) (q (w 0x3cde0a2836b0096 0x127a79fd0d72001 0x10b434a869109ce 0x1f443e7856f1656) (w 0x194c3d187830f1a 0x10b424f4f438d96 0x11dc20688ea9e9b 0x7d47a748eb88f2)))) (q (q (q (w 0x1ad44db4f5583f6 0x3d5259fcb3f1376 0x14240334f558642 0x3d762a1857c80cf) (w 0x3dae41288530221 0x50641581411971 0x3dce7b5801d0689 0x421a7bbc0131ed5)) (q (w 0x15142be4f798a8a 0xe427bdcf6b08da 0x323c5214391829a 0x3c0ab881918da) (w 0x1e8c2f081190252 0x3e1e2ff8ec29f07 0x5c4722ce451585 0x3e0e4f48f831c0a))) (q (q (w 0x26ca06cc0b101b1 0x2cc06b4fa3944a 0x3eae40c8a429f4f 0x290a32bc97b0cae) (w 0x195c65983a72186 0x3c01d817500fa 0x3fc2f08f830f46 0x195e4ff81290232)) (q (w 0x20646568f851e99 0x321c2a48e050bc2 0x3eaa32bc99f0cae 0x3e1c5118347074e) (w 0x4dc2f087a301fe 0x14ec7c3857c92f7 0x4dc2f0897b190e 0x348a32bc99f0cae))))) (q (q (q (q (w 0x195c4f4497b828a 0x1b2c3378ed08caf 0x152442d87f71e02 0x3b74647849f0f9e) (w 0x20643258fab1f0a 0x262c3d18cad8bc2 0xe044d34d239336 0x264a4f2cd2313ca)) (q (w 0x266c4c589e5195a 0x195e3d18f830cae 0x192c7c2890b1c29 0x20544c9c5e114ce) (w 0x336a32bc657102b 0x338a4cdc1fb173e 0x2a7c49689e581fe 0x3fc2b44b9f8f46))) (q (q (w 0x24b45cb834c995b 0x338e5de8908972f 0x1ff43e887170561 0x41c41842b18ff6) (w 0x195c4f44d238202 0x381621a8f008caf 0x195c70ac7ad1c2d 0x348e6918f288caf)) (q (w 0x273a780c7a11765 0x336a32bc0550cae 0xb7c6474f838642 0x8827c3c405080e) (w 0x1e546dc8a330526 0xd4c1ab83c10f1e 0x1e8c75b83c9051e 0x1e1c3c48e4a9f5f)))) (q (q (q (w 0x35866b087c29c97 0x166c7d6c1071f59 0xd341928d4e9f63 0x17642a485669f67) (w 0x202c4fe4fcb8f46 0xebc6994fcd93fe 0x3f4e1188f1c9fa3 0x18da7eac3dd21b9)) (q (w 0x398e2d787f51cc6 0x3eea562c08f1589 0x169c0ca4fd78232 0x3c05e81e303b6) (w 0x169e740856b0232 0x395638786c51ca9 0x105421d85b511d5 0x141c57784770c6e))) (q (q (w 0xac27edc6bb00de 0x41727efc7a30bde 0x1e2c26f84dd017e 0x1c5c3fc87650f06) (w 0x382c2018a3507da 0x1cec7314fe18e6e 0x3f8e2ec85eb093e 0x15a42a588a5001d)) (q (w 0x7cc1208fe30ad6 0xe041a3834501fe 0x3fbc3d1835f0642 0x79c11583a70ae6) (w 0x25dc1e78c8f12ca 0x1aac16e422b862e 0xe0451242418d3e 0x2a262f78a889fcb)))))) (q (q (q (w 0x3f4a115c22b14c5 0x14ec69a4fd38286 0x34d6511857d068e 0x262c61e8fd301a5) (w 0x25dc115c9f70456 0x8aa7fec5731fde 0x25dc2b98fef1006 0x1d843878f068457)) (q (w 0x32b2783c6d11656 0x24b41a684091fc6 0x32fc72a89f103f6 0x79c783898b187a) (w 0x323c4b28ba90e72 0xe9c1e783cd077e 0x3fbc19d87a31006 0x32b611589770ae6))) (q (q (w 0x17ac31b8a811639 0x32da58ec5af0bb2 0x1dc42bd4cb78d86 0x24ac331846b197f) (w 0x1bdc4e089f103f6 0x2c743b286cf0d8a 0x17ac2ec8a811006 0x11ae2d7863709e6)) (q (w 0x270453c822712f9 0x365442b850713e2 0x18dc24f846b05da 0x200c2d785d90bd6) (w 0x46b8e86 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,8523332621290513662121),(2,88859811269310238687559699),(3,220453289377796),(12,4464503924088960884743),(13,468426593351049284),(18,62871669684270893469147278),(22,8154397711225463095432),(26,604184865318429938479321612437),(33,125906229543069),(34,38689795660259783413727279),(42,16979255381),(51,4169432575156477370375),(58,76472675441738631336927380),(74,72846303991423745291264150),(76,837764648178663557),(78,76473413518672111051448468),(80,76472675441731484377055366),(85,900775456986013778),(86,13490167862),(87,563003285440184388),(95,999912927401312391),(96,927845989125062799),(97,113260906021007),(100,8523301086195570884740),(104,553975743273934884),(105,16980516918),(106,486445391383273513),(108,7674561686727914750087),(114,1153054010859135145),(115,980482665408468304117811626012),(117,574468258824028433212132106404),(119,6936750483770103275675),(121,7010478902823754031246),(125,116010960257179),(141,139100368904339),(143,959376683940782227),(150,815244451958202516),(152,139102516584605),(160,119989355976491104821460996),(174,959367336615452819),(176,100616656642183),(188,56825859963044686034272388),(189,4501419935184466468893),(191,999920074226901139),(192,76472675441731484377055377),(193,1085493417432424617),(194,12282224788),(206,9445777926759606821033),(207,1107986125593870468),(213,74357793388417197140197542),(216,1035950524204638342),(217,15099961385),(230,66497856815772078137598100),(231,7423678861742707801778705303978025),(233,139103321890985),(234,70126146993207749419196552),(235,1157518019946799189),(247,140749770711199),(248,140754468397225),(257,31435797881076810552344581),(277,42041723996929243734076633197188931637),(283,255033179546521786635035754500),(284,10846928735012546469897),(286,1040457420286369940),(288,77380587593308436624646247),(293,100059383767081),(298,1035927981732978822),(311,73752924623199418436624551),(314,846777346602295444),(315,1031434827734524040),(327,9445872508951535886524),(328,4575067281746162974748),(336,38690238328050715803951140),(339,1098977824813269020),(343,1121513419298078868),(344,77380587606848379209351327),(355,54168637229233677168389898648869732358),(356,441397847553171511),(358,391858252457369607),(362,104465886945415),(364,633898146418074599845939970182),(366,9445872508948783595592),(372,1153054010859290829),(373,140749636362385),(375,132503634845865),(377,2109625644956564222952354003427372),(378,77380144857960215047700649),(381,9297839136966555172918),(383,7674633757517367353480),(387,8892267488468435869832),(405,8855000162515389284388),(406,105015642783903),(416,135802303709236),(424,17248821368),(425,103366241058964),(430,140754468380820),(432,92919404068999),(433,563003834994483255),(434,9127886902),(439,463918595878494230),(440,1040432131183132807),(441,104465886920854),(445,1107989974220185750),(446,1153024870042558621),(454,1031433178601300070),(456,127005875314835),(457,140754468282527),(458,139103321792671),(460,981888634763567250),(462,9335137999111975264425),(464,9076897086833086128283),(465,4722929499900859555885),(478,140748159950993),(480,1139536062601142440),(481,837765749301084295),(488,9445872508950931742893),(490,224851335888900),(495,174826577117214),(497,12818235422),(503,85768417288277),(504,27203967239142594794635270),(507,105015844151461),(523,92918531563654),(524,3837314625584044212231),(565,1551065846069207470692694787206707003591743285436969459744),(566,1992383480595245744132),(585,8855477612801408032937),(586,7895873071065839951926),(587,224306412503116),(594,3837341644433029382212),(600,1013432526336262303),(618,4021660454836207239213),(626,1108003719927685270),(631,66498188942740944655122576),(641,4722929486154548117521),(646,132506252140701),(647,67102135271649454511538321),(649,1085491216597115037),(661,8892253978219175354504),(663,2292135137996457148764911801876486),(665,1031423832416747653),(692,120960574849172),(696,9445872506202152935572),(708,122060220711062),(711,1013428127551529110),(716,52232909922324),(717,31133160660864922755940356),(718,968378385771675798),(723,40545916528978669842761662630791970966),(724,118211661512887),(732,9933226007),(743,77380587593330983257538729),(750,9335151509363181977757),(760,16980090932),(762,5192923329947888899567644306800796),(763,1135030266232471708),(766,1992383480595044417540),(775,1080990369707925609),(789,941322697374941216),(793,140754468110388),(802,1013431976714674377),(806,9076843046385531273315),(808,162184005533772),(811,1139537711398125655),(812,103915728478365),(813,140749770662045),(816,609139043437913678974176051366),(820,139104932864213),(826,1062977070777794724),(829,4169432588350818263045),(831,131957435982015),(832,8301958181607116439685),(833,761165517469425716),(841,1071984270166769830),(843,125906229469331),(882,1108016912255041711),(901,95668518682676),(906,136346421878869),(935,5192923329041046992430379384152233),(941,139104932995241),(989,140754200338633),(992,75264709141079201391853767),(993,17181909224),(997,1121530463137489065),(998,4464494902046164852741),(1003,1139514621787815964),(1004,139103322218702),(1005,136904298799273),(1008,1783487578738401321),(1015,636377653827673173427274530994),(1022,1153060608667254972),(1024,134152566751389),(1030,1139547611298848937),(1032,391843405895991315),(1034,139104395993301),(1042,213856219611140),(1043,4722803383716251172893),(1044,216055242866692),(1045,218254266122244),(1046,9187541525778134745284),(1047,213858904293420),(1048,222652312633348),(1049,486445941139333188),(1050,37783101295547713162223684),(1053,3252489),(1054,81372182396980),(1055,9335097462319832473769),(1056,74357830281905344559308966),(1057,1013429776953229457),(1058,436896998315450399),(1059,77380144848943670346776751),(1060,1783494178157273166),(1061,139100368961693),(1062,9335178533710396661980),(1063,633901773564598946642567602352),(1064,136905574113449),(1066,3252501),(1067,9445872508951535780017),(1068,69823878752916079658573959),(1069,77380587606847829990711515),(1072,9003096605238333579460),(1073,1121531563320189097),(1074,136905372737705),(1075,316950433158370914135383441476),(1076,17249050744),(1077,4169432591651031146543),(1081,3837314620635906121735),(1082,3318049),(1083,29319956398883712532529156),(1085,37783101318059662709833774),(1086,3252517),(1087,136904701649065),(1089,3350821),(1090,1035945575865442440),(1091,3252519),(1092,391847256200241171),(1093,140749300932773),(1094,3350823),(1095,216057927548972),(1096,454910297112125460),(1097,217707194990636),(1098,1139514621653581852),(1099,222105241501740),(1100,224854020571180),(1101,8295763045718387042023779716087814),(1102,9127903364),(1103,999908529354784903),(1104,21269940102366225336637306447161507844),(1105,41875631369449486008200261808541991044),(1106,963878634367729797),(1107,213861052039244),(1108,216060075294796),(1109,220458121805900),(1110,1085493418036633764),(1111,70126147101307335890870441),(1113,609139345669368582630597296297),(1114,981896882443313287),(1115,3350845),(1120,9445872513899338104991),(1121,1121499673590669445),(1123,3219781),(1124,3252549),(1125,3763586205431351590988),(1126,3318085),(1128,109407715909714),(1130,3252551),(1131,70126184003803232857030790),(1132,12282134660),(1133,77380144848956864352297136),(1134,222657145061452),(1135,218259904036963),(1136,217709342736460),(1137,224307217989731),(1138,216060880781411),(1139,222108194734179),(1140,1062975419631083653),(1141,17282012691429379326237750820262182916),(1142,25691887528330433782775813),(1143,3318097),(1144,1112516666678870180),(1145,70126183859670450447646854),(1146,4722929479556069236765),(1147,1107986125593821331),(1148,30225285519868054475153412),(1149,37782363340203724858834988),(1150,3318111),(1151,1153060604975915181),(1152,136905708314793),(1153,391858252256043027),(1154,283760314582097950),(1155,562982392772861988),(1156,1040435979809554582),(1157,9445872508950864896200),(1159,155998883134990099457922809878),(1160,33853944789819433645621292),(1165,508946894631018513),(1168,77379554269379043970416786),(1169,8486470663287281696936),(1170,32644834507256671550906388),(1171,17531121683043431871643664),(1172,4645199220935056189663669305909298),(1173,3984965149812410720297),(1174,31435797858561011640344617),(1175,626467786025566774630070681732),(1177,711654512695975969),(1186,1107986125795221654),(1213,3209985700644520271879),(1214,1085494517682479270),(1217,1035953269896061033),(1218,1080956277666685031),(1219,126451958226985),(1225,1153060609002840277),(1226,8412526031313100775445),(1229,32644834507258870775586857),(1230,76473561146694288360972489),(1236,10067525766),(1239,139101040255119),(1244,8855473093254163800136),(1257,633901773896676369315980345541),(1266,9003002017000364482581),(1269,1035953272043544681),(1281,463922444504809545),(1282,463924093772251215),(1283,8855473083358559150134),(1284,80274080735366),(1285,9799082121),(1286,8412710707491904209032),(1287,779213455781740692),(1288,4722929492202869137476),(1289,8117553768172308562060),(1290,1153058410315186405),(1291,110510717608070),(1292,13490077833),(1293,113260906135695),(1294,463922444504735766),(1295,1071984270166614182),(1296,1085494518890438791),(1297,51682885394454),(1298,3210012722792375951391),(1299,50583374045204),(1300,12147925126),(1301,87421309042820),(1302,10671546500),(1303,711616575585173559),(1304,139104798285981),(1305,959382182841196677),(1306,12819202207),(1307,495453140528439366),(1308,990909028157669508),(1309,4169401049959085973521),(1310,959377234770149510),(1311,17249017980),(1312,3505286745255513260062),(1313,1153060609204125884),(1314,17247993976),(1315,140754200109225),(1316,3837377677628765970468),(1317,73753182891143743537709225),(1318,544965795038658580),(1319,74357498236005668642955430),(1320,1040449725517078678),(1321,139104932864215),(1322,9003024534998502449353),(1323,8302003219252859027591),(1324,140754200436937),(1325,81919253839900),(1326,12483698857),(1327,252231819058339855),(1328,990909029768831124),(1329,140753663131817),(1330,136904701190240),(1331,1153054010859290825),(1332,16712130646),(1333,9445872508951536042172),(1334,139104663568468),(1335,9999908916),(1336,3320765255823988736044),(1337,140754200461527),(1338,968374537145360519),(1339,140754200461495),(1340,31435797804513967284232230),(1341,1121531563521679529),(1342,1153054008510218409),(1343,968384434159108228),(1344,1085498917339742412),(1345,140754200338601),(1346,1153060609606779061),(1347,120960709206197),(1348,9445872510599729324189),(1349,711622073277653047),(1350,270248416993779732),(1351,1153060607123431581),(1352,77380587606836832323993745),(1353,1044947826982305928),(1354,9076843046387410083975),(1355,100617327526020),(1356,4575067281746162917404),(1357,855784546259771542),(1358,1085495064887853192),(1359,5192923322689463487415883728756756),(1360,108307734503444),(1361,1013431426489106636),(1362,123709890928846),(1363,1013428126947205270),(1364,116010759012502),(1365,2515298594319336799028898450448412),(1366,860291444891771038),(1367,8560320698775009566884),(1368,131407076188334),(1369,140754468282398),(1370,1153045213625245893),(1371,1044934630963486856),(1372,140753663148201),(1373,14429642884),(1374,12147990664),(1375,968374537145335958),(1376,100615448477828),(1377,12282159236),(1378,132504641413286),(1379,10134519862),(1380,140754468339869),(1381,959379434061930644),(1382,117107988676740),(1383,14295408774),(1384,110510986133649),(1385,85767611654165),(1386,13490110609),(1387,136905708339413),(1388,1035937873579024425),(1389,86321663099012),(1390,10537312390),(1391,10537205893),(1392,110513200799895),(1393,1121523314164293729),(1394,34155880898646882927321126),(1395,1008928926440472731),(1396,5192923322692562553955805833895977),(1397,373831758179115028),(1398,4095636594410358423596),(1399,3837359656632179826705),(1400,623995533130310267332200071364),(1401,76171182140357687318487176),(1402,9445872497403442348204),(1403,270246767659229220),(1404,30226466255621554296102916),(1405,316950433158370914135383179300),(1406,1121496924677243028),(1407,1139531116677685405),(1408,77380587606848379209351342),(1409,279253966913970214),(1410,100617327853740),(1411,436895898602479645),(1412,3726683702386955296809),(1413,140753663090845),(1414,8855464076159572877366),(1415,51682885673030),(1416,105016045330589),(1417,140749300818077),(1418,4722875442960160514065),(1419,454914145604223049),(1420,140750106255527),(1421,3394583746320766631956),(1423,222855504012178968679329153063),(1424,8855464086055177527368),(1425,8412616116498780954676),(1426,4722929499899450466373),(1427,1026930674324283433),(1428,1098981675453816996),(1429,1040433780048076967),(1430,4169401049959085973512),(1431,9003042535651304448173),(1432,454914145604149268),(1433,1026930672377962516),(1434,4169432588350818664516),(1435,3837386668883222863919),(1436,4722929492202869137428),(1437,576529479028670515),(1438,463904850171043881),(1439,1080989268317118505),(1440,12685058222),(1441,576529477954854972),(1442,4722929486155085283388),(1443,140750106124304),(1444,4169419070955336572998),(1445,3136252768095167610900),(1446,148569731631282299383010344964),(1447,702614873888669749),(1448,900799097895395409),(1449,990895282651799685),(1450,1121500773102272671),(1451,1004373092158111776),(1452,6715317457704702353462),(1453,252231819259592726),(1454,1049447026616762533),(1455,8560320698775009263749),(1456,108312969494662),(1457,1108007568553975958),(1458,50476379540007220054138888),(1459,8117526762517597233299),(1460,576529477954666547),(1461,38690238328050715803951124),(1462,109958746873937),(1463,8892267487367984693388),(1464,1031445275242299525),(1465,3837377684775725506565),(1466,40878608940755437874414784485063458950),(1467,633901773675297423281559666833),(1468,9076883578784056991945),(1469,936835043887792261),(1470,1085481870748164238),(1471,139102516822173),(1472,8117553784115361456276),(1473,1228821),(1474,13490266260),(1475,1114135),(1476,9335092937277245415574),(1477,17249017968),(1478,3136216739298148761629),(1479,67626274054214),(1480,9731907624),(1481,9932439568),(1482,136905708339381),(1483,4462657506695900887795517706543140),(1484,17249017952),(1485,1098996520874180756),(1486,117112082825397),(1487,348491185025065223283522153605829054865449),(1488,32644834507256671550865428),(1489,633899657538379061644565561512),(1490,1026918033095172228),(1491,309519165997544756919897989124),(1492,16174760113),(1493,562997787881611284),(1494,76473745681695617137934504),(1495,148569731631282299384419745798),(1496,8486321984567670906921),(1497,9003096605238333579428),(1498,140754200477909),(1499,136905708282069),(1500,1121523316177813670),(1501,633901773896676373711275032735),(1502,12819292332),(1503,136904298913973),(1504,9076811512392852299974),(1505,1040455223679312073),(1506,1108003719121903763),(1507,118210789040275),(1508,117112149426308),(1509,12685000861),(1510,9003074083391569174565),(1511,73752887527039391577047177),(1512,9003038032051945513128),(1513,1107994922022486151),(1514,131957435981998),(1515,8117414164280978415764),(1516,3837386689776091471910),(1517,136905574113481),(1518,1040432130780553366),(1519,1368199),(1520,87421107617924),(1521,134152566751365),(1522,16712007905),(1523,13490167941),(1524,140749770719389),(1525,1153045214430601417),(1526,1153060607928934601),(1527,4722803383715848519697),(1528,414379000178581533),(1529,1153045214095081631),(1530,140753663131807),(1531,16712114228),(1532,1040442028197036164),(1533,1153054010859307215),(1534,544992186539229222),(1535,8855473075661977755750),(1536,140754200477748),(1537,100067638190121),(1538,1153054010859249871),(1539,1153054010859249821),(1540,83019436843090),(1541,1153045214564933789),(1542,4612194982366663966756),(1543,4169432575156343152648),(1544,8597151127729539006632),(1545,131951059410985),(1546,1228933),(1547,12282224776),(1548,16711999717),(1549,140754200436967),(1550,1080973869852729385),(1551,127005875339411),(1552,1080989266169765993),(1553,8560329705973257527462),(1554,140750240473255),(1555,8412620603609962020880),(1556,140750106124433),(1557,140753663131831),(1558,10671521924),(1559,1040435979809603759),(1560,110511590187156),(1561,1040435979809628310),(1562,12282036356),(1563,9076694401208206639236),(1564,4949452701291341344343972727504932),(1565,103366240837765),(1566,92367097372725),(1567,8560329696077853819015),(1568,819750800968704151),(1569,9445872513900143747260),(1570,463926292795432998),(1571,8855401035659521876039),(1572,41211057936378048911392574108870181030),(1573,6936813541312853033118),(1574,77681158607051135160295560),(1575,963870386419851397),(1576,85770296336469),(1577,124807187701924),(1578,887266306565939208),(1579,124806717800596),(1580,118211795779765),(1581,1135037413527888044),(1582,999899734335545494),(1583,1080973873006977129),(1584,9445818459157528420527),(1585,8892371100950437871782),(1586,73752924623199418436657316),(1587,3837283095438514528273),(1588,17180385341),(1589,1044937379474096264),(1590,140749770711190),(1591,125355600846953),(1592,77380587570812985120686244),(1593,959377233696587923),(1594,136904298651829),(1595,9298239956233342033961),(1596,8855391997672062066729),(1597,9261364533069014925476),(1598,792725353370058887),(1599,8855337954475728314409),(1600,8855464055267173736489),(1601,140749300924575),(1602,1121500773102297223),(1603,1139534415078768788),(1604,8560329705973257527465),(1605,138547123134577),(1606,91819019935876),(1607,16980091054),(1608,562996688168853533),(1609,1135011022027219100),(1610,9002970490149545255045),(1611,1098995421160833157),(1612,16577634437),(1613,100616455315606),(1614,4888635188481643205678709427503273),(1615,74357498236005667501957255),(1616,7896021713497137275014),(1617,125355601207437),(1618,1121500773102297238),(1619,136904768676053),(1620,136905372737737),(1621,633901773675297423283573186764),(1622,42041723954832028843456016075570470965),(1623,8523422693281852891271),(1624,270246767659229204),(1625,544968543952085012),(1626,1031423831812767891),(1627,633901773564382738668699066409),(1628,14647138180724011745284),(1629,131952670613609),(1630,125357748035653),(1631,54432134520902),(1632,9002835366219214913669),(1633,1139511323186765975),(1634,8855464075059792781364),(1635,131956697145449),(1636,8855464076159304409142),(1637,125357748330601),(1638,1080989268317249641),(1639,8412616117600708796470),(1640,9298240002412830990441),(1641,1153060608063275196),(1642,42540427933790804778730348264128422098),(1643,8412616116501197168692),(1644,38690090848700107722194961),(1645,3726512549656854413353),(1646,140750106321041),(1647,27203708975707367282163756),(1648,139103321907345),(1649,127005875339414),(1650,316950433158339364745715818537),(1651,64986515114354796263473287),(1652,860283745827127432),(1653,1098981675319574661),(1654,1153060608130064552),(1655,1026941673467609245),(1656,38690238400132502117908516),(1657,3136320334185749331972),(1658,4169432588350818648072),(1659,56826191711672146827321412),(1660,633901773896676373164203933905),(1661,31131979875570177766735876),(1662,73753182891143743202107565),(1663,12483698833),(1664,1837530776884428881),(1665,1130538760830238870),(1666,4722803382617142198303),(1667,37480722248671019093557292),(1668,490942942623146004),(1669,4169401049959085973511),(1670,53332421550148),(1671,2213861519564692889641),(1672,5192923292768438699446070352977961),(1673,4722803382066983731231),(1674,73753035317191153860919429),(1675,31434764786843090300485639),(1676,108313439338637),(1677,1071983720276877513),(1678,3837386691973973729321),(1679,7674777890300112208007),(1680,1139527817807634633),(1681,2250741493063529701382),(1682,4722875442959556911136),(1683,4612194982366664212548),(1684,2250764014361342476316),(1685,125906363785349),(1686,9298276037813631156400),(1687,37783101295547713162223652),(1688,283758665448914974),(1689,283760314716356638),(1690,4949452701287061424975102565851158),(1691,66498779337645890406162580),(1692,968387732626989206),(1693,576529477954666555),(1694,576529477954658333),(1695,1026930672377962578),(1696,1153024870512427038),(1697,4132331908230449299472),(1698,3984965149810598518789),(1699,33853465129440271045066768),(1700,140754200355045),(1701,1040453574143393993),(1702,3431418694817707868166),(1703,25390246441303524251942918),(1704,1098981675453816980),(1705,252231818991230998),(1706,2066283061726054572070),(1707,576529477954576429),(1708,563007134804648013),(1709,468430992672219143),(1710,463926291520200745),(1711,8892375605650314944687),(1712,1153058408100176040),(1713,3837386691975651647561),(1714,1107986125593870486),(1715,139100503318676),(1716,11953868506667541897220),(1717,4464575966839121977352),(1718,486445941273698372),(1719,139100503318692),(1720,1157525168114761782),(1721,468429892825489444),(1722,127008694263967),(1723,17249050736),(1724,31133566349610309990555686),(1725,17247993968),(1726,54708505568571484302647369),(1727,136904834842696),(1728,860244157368016937),(1729,4722929490004449566765),(1730,633901773896676373164203802812),(1731,38690238400132502117711932),(1732,72846304058985437424181417),(1733,1044949476249747591),(1734,1212551),(1735,3837174991453258162181),(1736,1040449725718405270),(1737,968378385771700374),(1738,11879186448),(1739,576529477485076557),(1740,33853944789827131569438764),(1741,576529477954920508),(1742,38689795687281929658695725),(1743,1153024870982221999),(1744,1153024870982221983),(1745,968389382095954055),(1746,6161680925769314107400),(1747,8191340761509711290518),(1748,468430992873914404),(1749,1040453574143418569),(1750,8560329699926614810760),(1751,8892371093253386739848),(1752,132505782591689),(1753,73752887671172173986431108),(1754,122060220211335),(1755,9445872508951535780027),(1756,77380587633869974691815598),(1757,7423678861742707801778705169514542),(1758,38690238422650500254662704),(1759,139103053717710),(1760,9297978721614351212598),(1761,448172984459766337160885215305),(1762,8855139770254204936220),(1763,981902929958609095),(1764,8560226111637156855941),(1765,576529479028670555),(1766,70126110207819738898301060),(1767,609136625549358428175966994566),(1768,594281344819589377503037358216),(1769,1044949476249747589),(1770,70126110207823587592184006),(1771,9002970490152766840979),(1772,76473782561661418051313829),(1773,7674750867053080666247),(1774,999917328266616967),(1775,1040453574142902404),(1776,604181540181999570305777287332),(1777,131957436063918),(1778,38689463587328064641073184),(1779,4612154448320548937801),(1780,1067478469435760772),(1781,277331515718200808123054522372),(1782,1035923583082487951),(1783,3800281511003225767943),(1784,468430992672694351),(1785,4722803376019267125279),(1786,9003038028203050729620),(1787,981886983952621719),(1788,1153045214564835529),(1789,98966516178965),(1790,110510717608068),(1791,3837174995301750185989),(1792,13490364549),(1793,139103321890964),(1794,626466576952114668314256015492),(1795,9445872513900143747292),(1796,64080447947945132453707920),(1797,16980517047),(1798,14429905044),(1799,3837377677628094857224),(1800,1035941177416278153),(1801,609136020865038158979241525385),(1802,16980582631),(1803,16980582646),(1804,1108007568553951415),(1805,4722929486155688968221),(1806,126455112474729),(1807,1040432130444902532),(1808,4722875442960160858144),(1809,12147892357),(1810,10537279621),(1811,7010550965365929853073),(1812,14610226678178284904519),(1813,118209782030471),(1814,38689795678274732819873809),(1815,136905708314825),(1816,1035950523265114246),(1817,9187514494832574906515),(1818,10671423623),(1819,10671497351),(1820,508963389319012425),(1821,99515802632324),(1822,14429520007),(1823,14429593735),(1824,423386199433338911),(1825,72544293960510362747117716),(1826,108314177495188),(1827,124807321936022),(1828,30225949719762040749342724),(1829,9113718510239037694120),(1830,73752887527039391577047172),(1831,76473782561666368001245357),(1832,959370086871089300),(1833,73753367372096930460377261),(1834,626471413245770012427306827944),(1835,126459139006569),(1836,124807321936031),(1837,8855464061865653248028),(1838,86321730297989),(1839,1121526065091354820),(1840,1108003720128938134),(1841,42540427911506069981671605193547694112),(1842,74357424264358147099312296),(1843,1080956828496298056),(1844,9445818463557252530364),(1845,4612194982366798454852),(1846,990909029164556421),(1847,3837377684775725768740),(1848,104466222629009),(1849,1031445275242807497),(1850,77380144848956865694474416),(1851,1040433780786299047),(1852,968391031162069127),(1853,508966138433806372),(1854,1153054010859307209),(1855,1153024870847832212),(1856,1098999269653364869),(1857,1121517267790217349),(1858,11342684293),(1859,9002898420463094104198),(1860,4722803383716720926749),(1861,4722803382616873754653),(1862,990909029500035205),(1863,67103500524395383366008980),(1864,141571921656860814866729962905478277251076),(1865,1031427680908943508),(1866,8781695141208057897161),(1867,1040449725517054102),(1868,1067452079008948356),(1869,567040920708928434249931923516),(1870,36573990994956806045114388),(1871,110512261218452),(1872,9445872513900345000093),(1873,1031441426750709908),(1874,9335178530960543547549),(1875,1153045214564835473),(1876,92918800089233),(1877,1098995421161300116),(1878,1121499673456427156),(1879,1013427027905642644),(1880,1108007568553951367),(1881,75264155684704446714396840),(1882,1108003719927357575),(1883,14295670953),(1884,139102651064477),(1885,103365905580191),(1886,1085495064887869575),(1887,8560329692229227577479),(1888,1153060607928934588),(1889,139103322226908),(1890,549493036112338997),(1891,9445818463007429755049),(1892,1031445275242733716),(1893,1031445275242733749),(1894,118209647952019),(1895,1098999269652856979),(1896,1153049059701104804),(1897,1044928033289470087),(1898,125908377215123),(1899,8117526762517462917253),(1900,140750106206353),(1901,1044949476249747625),(1902,1153060607123661005),(1903,936859236700815493),(1904,8191286718314182787217),(1905,127008023060627),(1906,1040457422299799716),(1907,2597141),(1908,77380144848956864486310063),(1909,7933032307332180639879),(1910,120958427046042),(1911,62568921720526025079791752),(1912,680074333749919782),(1913,6161680925769783910408),(1914,1108007568822427798),(1915,70126147096801536703266948),(1916,8892375602350102446216),(1917,13490110599),(1918,13490380935),(1919,9335137994716412084412),(1920,9335137998565105508516),(1921,9335083949870810767524),(1922,117110136520868),(1924,1008928925903593630),(1925,136904768659639),(1926,122060220833975),(1927,139102516601013),(1928,105015844151468),(1929,9003074084491282948260),(1930,4464621025928227135520),(1931,13490266262),(1932,98967322140813),(1933,1031424932129874068),(1934,3468379729814993813526),(1935,131957436039345),(1936,574474002033391393988452622470),(1937,8560329707623531487365),(1938,1040435979809603750),(1939,139104932913353),(1940,1819487788119474205),(1941,125359158239381),(1942,589329584920792349826102902918),(1943,1121531562649362633),(1944,2596428236965589632699067529551886),(1945,1040457421293019305),(1946,1842018980395655174),(1947,3468379729814993911815),(1948,123709689569481),(1949,1080990362527146057),(1950,3468379733113595944982),(1951,21270163231157204949502005280806404174),(1952,792726454291046533),(1953,5132071145447509560596275303620756),(1954,135803981824147),(1955,4722929499899450269741),(1956,4722803383715915620369),(1957,4722803383715445858321),(1958,1031444175731146949),(1959,136127403299347969266239420352513815232516),(1960,38690238328048516579344429),(1961,3210102794784923336711),(1962,14456530972583881000257842599520518148),(1963,1107986125593895081),(1964,118209782136967),(1965,1098994319703179412),(1966,51683154124822),(1967,9335097462319832539309),(1968,1031442526463664276),(1969,15089760920264280948740),(1970,1256566424953634897),(1971,8560104498502420471974),(1972,140754200223925),(1973,3099179116718851145732),(1974,563003285574426644),(1975,38690238422650500254760996),(1976,117111478722729),(1977,1703870976438371615916554602037254),(1978,125906632220841),(1979,3099179116718851170310),(1980,51682885427219),(1981,1906761929699527271409430762143748),(1982,92918800089223),(1983,8560081978854747472005),(1984,1121530461124223145),(1985,3726512549656988655657),(1986,140752589652175),(1987,140754468339879),(1988,11342610565),(1989,77380144848956866029813934),(1990,995412079304810661),(1991,617050328923709508),(1992,1121499673456427141),(1993,132506252427473),(1994,1613957),(1995,463926291520102436),(1996,4612231007314922176541),(1997,4612231007314922668064),(1998,70126110207819738898407560),(1999,1035953266741813289),(2000,4464566959640202780692),(2001,6715006690086477013023),(2002,1837521980522930254),(2003,6494042123604541374599),(2004,257522661737708708588855566374),(2005,1139544861244620988),(2006,3726494533608875991045),(2007,77380587593322185889325204),(2008,140213118500505720377502005716250228138002),(2009,13958435597155716033786825627538849798),(2010,1153060606586691772),(2011,274752016621166630),(2012,604185166959516967586600624276),(2013,92918531563652),(2014,4058752127208774099017),(2015,40545916528959928319303275651009159238),(2016,138554572284025),(2017,54432000286740),(2018,1085491219550249117),(2019,140745004990492),(2020,1044935730206638215),(2021,139102919499972),(2022,136355549028449),(2023,954862087519248519),(2024,2324564502004818493469),(2025,31133308234806516242522143),(2026,2068961777548874065597864459100166),(2027,959359639362805892),(2028,391843957598109715),(2029,16783471073275141323079096825448382481),(2030,1648378493358686247),(2031,77380587593322185016729757),(2032,348491185511912384764023199208891544232092),(2033,348491185451015632910666447629818945847328),(2034,4464503913093844607007),(2035,14429888659),(2036,9933308036),(2037,4722803382616403976209),(2038,4722929486154279657489),(2039,117658348167263),(2040,1135039056150732897),(2041,87421107634308),(2042,138547123134561),(2043,128104447385748),(2044,1080973868241920017),(2045,4722929486155689402448),(2046,42540427911503651834744828930827149365),(2047,4722875446807511818279),(2048,21270163231157204949502003630867857484),(2049,688320656035441644330211852306),(2050,2292169807269803029477903456124964),(2052,123708548235321),(2053,123709689569425),(2054,633901773896676373163666931885),(2055,1022438075987951764),(2056,576514084926234656),(2057,240187571441019956135555612716),(2058,1121530463003271337),(2060,30829305680793252013326340),(2061,191870819483724),(2062,1008928926910234782),(2065,9298059812248247607377),(2066,8892402627796626940069),(2067,2656412220204165152772),(2069,38689795687281932074819632),(2070,139103053660317),(2073,16712130662),(2074,3837359664329499680836),(2076,3726494533608876089364),(2078,1067474069576982676),(2080,67103316016415098771914884),(2081,2028389530096798342708507990704134),(2082,8707908163811694452869),(2083,54406384812141717490171924),(2087,1783478785128718412),(2091,116561924391109),(2092,120960574890117),(2093,8117526773515532419205),(2095,1071983720276615337),(2096,963883583378350217),(2097,31435797804513967284232200),(2099,14295728309),(2100,30830929165428868883472390),(2102,1108003718115508390),(2103,1204360),(2104,3800308533151081603113),(2105,136904567349449),(2107,31435871591491361634066440),(2109,14295302277),(2111,257522056241781232046686150673),(2112,604186074354943536044875022504),(2113,671102868958666805),(2114,86321730224261),(2116,999908531435200647),(2117,999903582089371783),(2118,15100870713),(2119,118211795378312),(2120,14429905032),(2121,1139534415213011140),(2122,104465886920863),(2123,1107989974220185766),(2124,28715198269105930523566118),(2126,118208171507848),(2127,1108020211259728038),(2128,31131795439656287464644612),(2130,31435281412775142526058503),(2132,576529479028662357),(2133,118210252169382),(2135,4132570614954423861292),(2136,1035941177416278183),(2137,4612194981816908029993),(2139,14295474326),(2141,10067517575),(2142,1035941177416278159),(2143,810742502202318997),(2145,17249050720),(2148,38689463587326965129150472),(2149,9335178535360133824669),(2150,143617668984422448746939432964),(2151,576529479028695131),(2152,576529479028400181),(2154,4722875450107657584685),(2156,4501284810151336255514),(2157,4722803378768113672224),(2159,851262251309916213),(2160,990909025943101573),(2161,87421107708039),(2164,3837283095438648746001),(2165,92919269867653),(2166,38689795660247137889157167),(2167,14647106637931078631428),(2168,468430991934283783),(2169,117108055801989),(2171,1744440747405905885262942849515524),(2172,38689795660247137754939437),(2173,74357129229057799958372487),(2175,14647097629632178044934),(2176,30226798351064124178899015),(2178,4722875446808518713392),(2182,15089828495700107870212),(2183,4722929483405769351228),(2189,576529477887762492),(2198,6161829570946303131689),(2202,2066274051777483743252),(2211,8892371098750475092164),(2215,4722875449008145948743),(2216,8744333213820017827911),(2217,59849059699060278362177552),(2219,139103321890992),(2230,74357830277398994273820838),(2238,140750106321055),(2248,31434322064983672003805220),(2250,279807093712908623206175547400),(2256,31435023117832311015792677),(2264,76473007717346079250292900),(2265,16980090908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c42b580ff153d 0x200c3fd8a6b0f1a 0x79c4b246378f46 0x32dc31b85ef08d6) (w 0x32b4531898b187a 0x15cc7f789770456 0x336c4f8422b9006 0x26cc3c683211c0e)) (q (w 0x34d409b8e0b0b4e 0xe4c61e898b0f46 0xf3c1df83a71006 0x323c11583cd146a) (w 0x252428f876494c7 0x3f8c24f81eb0e76 0x298c2ec85eb0fea 0xf3c4b28c8f1006))) (q (q (w 0x43a2531c3bf1752 0x145c4a489c10882 0x127c39d87650a3e 0x1cee2ec85eb0fea) (w 0x3fc4f8870f0ae1 0x26cc1908cb319b6 0x298c317873b1c16 0x30f44c589f71c3a)) (q (w 0xe9c401822b0726 0x15c664783bf1752 0x7ec1a2832101a5 0xe9c2b88e5513e2) (w 0x30f44c5833b0f46 0x15c6401822b0726 0xb7420182ed14f1 0x8c459e8bd907b2)))) (q (q (q (w 0x27dc70e8e0b1366 0x3f8216ecc3d1316 0x11ac24f81eb1b2a 0x32dc31b85d90bd6) (w 0x262c3a187a305ba 0x3f7c4b28393187a 0xb76401822b0ae2 0x100c5fe885713e1)) (q (w 0x2cf41b583d90af2 0x382c4d983210462 0x11ae61e898b13ee 0xb644f8907f1381) (w 0x2fc1768d9510ae 0x17ac24f8e0b1fc2 0x11ac65b86370bb2 0x15c47ef82dd0bfe))) (q (q (w 0x8ac1c9898b187a 0x1d0c3d1880313fe 0x50c2c0422b9f9a 0x15c64f2892a85bb) (w 0x18be29d87711871 0x3bbc0ed8ae703c5 0xe0c7e94637816e 0x2bd43c1916c8e77)) (q (w 0xf2454283d119a6 0x1cec75b898a87a3 0x3f6c6ca84028e77 0x17ac24f897d1382) (w 0xda41e883d90bb2 0x288c7bc82270872 0xf241c18f1d0b02 0xf464cf8a8f12ca))))) (q (q (q (q (w 0x1d847af87390531 0x194c36288571b6e 0x262c1e889f10e1e 0x50c39d89f71d6e) (w 0x2a3c4b281e70792 0x3c3c4d943d1933e 0x3fbc4bb83d10e77 0x200c2b9899f1f9a)) (q (w 0x3eba4f2c80b0456 0x298e4e0899f14de 0x29f44c58231188a 0x2a164cf83c900aa) (w 0x298a547c20906a9 0xf24120805517b2 0x2ff484c8231133e 0x2a3c4c583830462))) (q (q (w 0xf9c1f68db90f1e 0x1e8c54283d9146a 0x19e2120c99f0792 0xffc51a82171bc2) (w 0x310c42b878b0f1e 0x9044f8870f14d6 0x9064cf83c90f46 0x2eec51a878f151d)) (q (w 0xf9e1e4831714fa 0x2a02531c65519d9 0x215c3b085d90bd6 0x27c438786c514d6) (w 0xf2412089f714c6 0x9063d1899f07ce 0x4cc47f88570441 0x26cc41e8d6f1b42)))) (q (q (q (w 0x3f341e483e70482 0x1e8c40187d5133e 0xfca099c9e50456 0x27fa115c293052a) (w 0x4ac1ae41338266 0xf9e1bf898a86bb 0x1fdc7418de90acd 0x39a43fc49e58f46)) (q (w 0x29f65d4840494c7 0x298e3c18a63077e 0x2a168198b3d1315 0xfd464782e71cc5) (w 0x79c52c878313ca 0x2dfc3d18a7712a2 0x101a547ce170f0e 0x2a3c3acc7f90eb2))) (q (q (w 0x298c1ec8a8512d2 0x1e8c53b85731fde 0x298e70b87830f86 0x76a542cba91905) (w 0x3c51a8c8f017a 0xf341df8195145a 0x326421a8f450eb2 0x2dfc4f285eb14c6)) (q (w 0x1e0c3c38bad1216 0x1e8c70b8a590f86 0x1d661618d42817b 0x4cc40180bd133d) (w 0x1e8c2f78ea093cb 0x173c3e78f4c94c7 0x1d6c4f245cf9c0e 0x1d1c6bc49e58266)))))) (q (q (q (q (q (w 0x46c23a3c23101aa 0x87451a85a70aca 0x32641e683bf191e 0x50c4bb88c102e2) (w 0x1d1c4f8836b026e 0x300c53182310642 0x1e143c390331366 0x200c70b8a770f06)) (q (w 0x27944fe81330f46 0x110416e45a79316 0x29dc4e089b30e8f 0xe4c5238fef12ee) (w 0x1e8c40689f70ae6 0x267c2d381331006 0x169c6b081328b4f 0x4ce2d38eb71006))) (q (q (w 0x4cc401899313d1 0x264e204892a8b4f 0x279633c90bf0add 0xefc6478ba9108d) (w 0x2a3e1188c44908f 0x2c02573c12b06ad 0x4cc4f44af5991e 0x173e6df85ce8267)) (q (w 0x20fc1778ee90531 0x1b74387878b0fa2 0xc5c7748c8e85df 0xbbe2e782ef1886) (w 0x38122e7c44113ed 0x2c062f087a31d02 0x192c42d8edd093d 0x200c42dc5e10f46)))) (q (q (q (w 0x3e9a58ec1330b4e 0x33fc5d6c00f00ee 0xefc64785370232 0x39cc740856b1a32) (w 0x3f2c3fd8a63201a 0x1e8c24f87cf0a92 0x298e2f0864b1dba 0x4cc2d38b1d1006)) (q (w 0x17844018f848b4f 0x3e12099c5a70266 0x3cec4dc45a78bc2 0x190e28a86429373) (w 0x216e2f08f8510b5 0x1d92580c78d1601 0x3b745804b1d8e82 0x2c062f087a319f2))) (q (q (w 0x1e8c3e789d31f95 0x15409989ce93a7 0x2eee1188fa88267 0x262a5fec305191d) (w 0x30e661e869f1776 0x348c31785ef12c9 0x3f940a183dd0afa 0x25dc317c0ff0f46)) (q (w 0x1ae40fd8fa119b6 0x15cc7f78f371316 0x3f7a656c321187a 0x13f48274cb7879e) (w 0x68431f882b0c72 0x25942d78101020e 0x4cc4e08fdf0562 0x336c4bd83a70f46))))) (q (q (q (q (w 0x30f4656898b1f42 0x195c4f04cad8642 0x34c19d8c39195a 0xf444bb465793e2) (w 0x1d0c2b982411fde 0xf464cf873b0483 0x18fa32bc9e90cae 0x30e627e873b8b8a)) (q (w 0x15ac0b7854b1bf9 0x353c2d78ae8995b 0x4cc02a90110c72 0x259465b897695d3) (w 0x3de457481a10c5e 0x3e840fd86b908d2 0x2fc16c462f874e 0xac42ec85eb093e))) (q (q (w 0x17fc4fb8fef196e 0x336c4bd83a70c5e 0x15cc1af83211776 0x34c35c8c3d0f46) (w 0xb6632b898b07a2 0x28b41e8d0591959 0xb644f8462fa0b2 0x49431742d993d2)) (q (w 0x110427984728caf 0x109c7a689c1108e 0x27944fb8e1d0812 0x1f3c1e683c91caa) (w 0x381c535878b0f1a 0x11aa574c70f0f46 0x211c42b87690d8a 0x17ac2ec870f093e)))) (q (q (q (w 0x18fc279899f15d2 0x2ba42d781330c72 0x100c6c089f688d7 0x34c4238a81195b) (w 0x25246ca851f0eca 0x1d0c4b2849f03d6 0x17ac2ec85ef0e1e 0x34e4cf846b15d2)) (q (w 0x35bc6cf82170531 0xf244d98db710ae 0x34e069833b0482 0x11ae06d82b90049) (w 0x1e2c1e683c92101 0x2ba63878e0714d6 0x27a416c80d31315 0xe9c4cd89f081a7))) (q (q (w 0x262c4cf86f71842 0x262c5cf899e85b3 0xb643fb878d13e2 0xf2461083a70f46) (w 0x2ec01242d981a6 0xc8c1609004804b 0x7ec66d8c8f0ee6 0xe9c4f8899f13fa)) (q (w 0x3a4205dc6050c02 0xc841928a23020e 0x336c0f3834d0eea 0x27c44cf896503f6) (w 0x4cc05d8639074e 0x16bc2f7898b0792 0x2ee0698c2105b2 0x2ee05d8c3d0be1))))))) (q (q (q (q (q (q (w 0x1e8c61e8571153d 0xb64573899e85b3 0x27c437b878d0f1e 0xb663d187fd0ff6) (w 0x79c4a48c2912ed 0x27f44b2850b0647 0x37122b8c6390c6a 0x23241ea8d690202)) (q (w 0x1dc48278497214a 0x24ac3318d450946 0x180430281fb1d3a 0x3fbc2858b46953f) (w 0x336a5a3c57313fa 0xf8c1908fa10342 0x267c0f5894916ee 0x2d1c31f89f112ca))) (q (q (w 0x267a5a3c6070266 0x4cc2b88b47187a 0xb642f785af0f46 0xb666768c211316) (w 0x68431c8a9f0c7d 0x15c661e899b1d3a 0x2ee06980bb05b1 0x23429d88d1090d)) (q (w 0x34c4fe42d99a42 0x25ec08383d491a3 0x34047bc83211966 0x2d1e77e800e953f) (w 0x26cc5bbced520b2 0x25944cf85b5153e 0x38844e083cf0792 0x4cc1d386390c7a)))) (q (q (q (w 0x11ae67f846a953f 0xf544e08c39092d 0x3fc08381010c5e 0x18be1908cb312f6) (w 0x267c31781ef1365 0x15cc7f783c9191e 0x18141d387a30266 0xf2444a4b9f8c02)) (q (w 0x2a7c5cf91b2912b 0x20f6537883c953f 0x1f5454f8c3d0706 0x2ec4c588d100aa) (w 0xefc05c846a953f 0x142c7f7849f1292 0x15cc31c863f09e6 0x17bc2ec85eb0266))) (q (q (w 0x11ae4688a9f0b5e 0x320a468cf791ed5 0x79c4a4897719fe 0xefc1e6896503d6) (w 0x159a235c46b079e 0x16bc21387fb0f1a 0x181c71086391382 0x252254fc7a30266)) (q (w 0x2e7e4fe8c131c5a 0x1bdc38e8a351522 0x8cc4154c298ffa 0x443b885450d12) (w 0x1154007857f13ee 0x1ca4278843908a6 0x1f443fc86f70e9a 0xbb467f813701ee))))) (q (q (q (q (w 0x28d46a081e303c2 0x25dc4a480b90266 0x1e2c15a867883c3 0x1c7418787f901b6) (w 0x252421380b903c2 0x142c2ff904f1382 0x127c27985010a0a 0x17642f5863f0c72)) (q (w 0x2a7c4bb8c290b5e 0x27f465d87a30266 0x8ce1ae899e83c3 0x3e8a0f0c1e11315) (w 0x2e7c54883d9177a 0x30a437b871d12ee 0xc8a1aec1330ffa 0xd742f7896503d6))) (q (q (w 0x7841198c3d0f46 0x34c235898b1976 0x2ddc4b540bb8176 0xc0c20241e192d2) (w 0x79c0f789728467 0xf3c4af89ad191e 0x8ce5de82328647 0x6fc0f389330fae)) (q (w 0xd7664783cd079e 0x3022235c1531935 0x93c79247d18a76 0x45f42f789328faf) (w 0x2a463d18a4319ba 0x2dfa05dc0bb13d1 0x4947218ea50f1a 0x1cea54fc3cf0bde)))) (q (q (q (w 0x4ec0a0473b8a02 0x41c6b4413b9972 0x174680d85d08283 0x2dde31388170175) (w 0x7ec49681410699 0x29bc6c68a388283 0x3e841b24c09933e 0x232460481410352)) (q (w 0x25244709059011a 0xf420a0c5af1382 0x5020d4c56b0fa2 0x142c4f88c2100aa) (w 0x2ec6bb8e2109f2 0x16d4808898b0c4e 0x4cc5bb863d0c72 0x189c6bb80ba8283))) (q (q (w 0x6940d1834c87a3 0x336c7d9892c9813 0x167c7b24c2983f6 0x1dd41928a23028e) (w 0x66c81c8fa10ede 0x9b401f8c290342 0x1404282874914f2 0x7ec60486350ae2)) (q (w 0x419a0cdc1e70332 0x66c604c99f0792 0x30844c5813300aa 0x5061e8814116ee) (w 0x27c20cdc2951ce1 0x1bf466f41418282 0x323c4cd8cdb0582 0xbb457243d1874e)))))) (q (q (q (q (q (w 0x54c1b983fd044e 0x20aa4cdc9b307c6 0xc84080810712f6 0xf444cd4ae59f42) (w 0x15cc4708ae51fde 0x35ec30386010c0a 0x1cec60483d18faa 0x266e3ea8d7b0266)) (q (w 0x1541e886fb0ae1 0x1f546bd81990266 0x189c05d899b0c5a 0x3c03b816c87a3) (w 0x28d41b48215026e 0xc7c1998e7107b2 0xf2457383c106a6 0x29bc4cf883d1292))) (q (q (w 0x1542b987d51fde 0x266c0f583d10f46 0x5045bb8c211316 0x5064f886270176) (w 0x2ddc1e8ca9f12c9 0x3de488641418282 0x15c45118f368ae3 0x18d22b8cf7907aa)) (q (w 0x28da2e2c5010b8a 0x15fa37dc72b088e 0x4164497499b8a8a 0x121a497c4271d96) (w 0x3f2c00788b5916a 0x416476a808d05b2 0xb664e08949084e 0x13cc6bb8e210a16)))) (q (q (q (w 0x4cc31c863d0b5e 0x11cc036841e95cb 0x341a5bbc505165a 0x32de0e787350516) (w 0x231448b8b770882 0x141480088a71152 0x3c77e89b2914f 0x3ca482c8ed50c5e)) (q (w 0x15cc6048fef1382 0x180430281330f46 0x18fc80085af0e5a 0x4cc32a8d7b114e) (w 0x180446e87d500aa 0x3a317cae50c0a 0x23471b8b77a0f6 0x3fbc4e089491daa))) (q (q (w 0x18bc669c50b1813 0x19546bd88a70ae6 0x18043ea80550266 0x4002317cae50c0a) (w 0x245c3178cd3196e 0x35ec45385731152 0x195457286050c02 0x18be3ea80550266)) (q (w 0x189c05d8ae50281 0x1744669863e95cb 0x181409980550ae6 0x229c3ea8d7b0c02) (w 0x2b9430286011af6 0x2ec02a87d50c5e 0x262c0a086550c4e 0xf3c73845d18266))))) (q (q (q (q (w 0x3f644b28b9f07c6 0x245c4478829070e 0x1b412e8441039e 0x1244864847310e6) (w 0x12a439d87430c0e 0x12bc3a982f705e2 0x40446bd85010c7e 0x2702317c1330faa)) (q (w 0x195e4b28fef0cae 0x195a439c1250ad1 0x16bc31787a30ae6 0x35ec280873b0c7e) (w 0x4cc3ea85d12022 0x14064c586270176 0x194c33887f3125d 0x1e8c62f8bff084e))) (q (q (w 0x1afc6bd45d18d36 0x2ec3ea898b0a02 0x66c48445018c4e 0xd1c537419b87d6) (w 0x10ec2bd8fbf0eea 0x16d40d281a3114e 0x141431a85af0b8a 0x1b465c89188c5f)) (q (w 0x10242578cf5039e 0x150c2bb856f114e 0x3efc220843b0a76 0x15be28286350b5e) (w 0x7b43bb88e510dd 0x26ca32bc1430642 0x31c04d865719c6 0x195e09b89f712ca)))) (q (q (q (w 0x319c37b8bcd04d9 0x304c4a48b9f00de 0x4ec2b8846c8e77 0x246412f806d0692) (w 0x73c3a98cf5123e 0x1ffc45386f70952 0x195c3b787c50b2e 0x194c2b7857d0e76)) (q (w 0x10ec221844113ee 0x4c40de8fbf133e 0x18bc4b283cf024a 0x19543d180550faa) (w 0x4cc28286350b5e 0x19d432986f28263 0x102437b81f30cf2 0x1bc633875304da))) (q (q (w 0x35da09dc46905f2 0x262c28081410262 0x4c631380bb102e 0x245c12e8689039d) (w 0x1a425588290ea6 0x15d4596847300da 0x15be30287710a8a 0x267c3c483c915cd)) (q (w 0x204411381010d32 0x223c414889b02fa 0xbdc3948917123e 0x1d4c3a581cf232a) (w 0x4cc67a84ab081e 0xd120bec9f70f46 0xdac114825b1fa2 0x39c2207c32106d2)))))))) (q (q (q (q (q (q (q (w 0xc7c198836907b2 0x103c4cf83c915ce 0x66a0bec7a302fa 0x26cc1f181531712) (w 0x10e4221865302fa 0x5f61b7857f13ee 0xe3c1a281130359 0x1f841938fb706ce)) (q (w 0x4f4412882b10a6 0x3b41a441138ea6 0x44c41e846d0bfa 0x12ac3a9825f04ba) (w 0x11cc0368069095a 0x181c0be8579165a 0x229c2b785731fde 0x15432a86050c02))) (q (q (w 0x182076c1330faa 0x1dc0a890892116 0x60400783ed016e 0xf3c0928ed702fe) (w 0x252407689650bde 0x18b47f78d7b0276 0x205c09885ff0c62 0x1ee43d185730faa)) (q (w 0x14040a086270176 0x6a2076c98b0266 0x146424f4113824a 0x16e20bec5250263) (w 0x10e400785810252 0x3f2c0be84871c6e 0x25dc2138ed5011a 0x50407689c11292)))) (q (q (q (w 0x5fe28081e703d6 0x5fa0becfcb02f9 0x5042b981eb1812 0x21ca0bfc0ed0a02) (w 0x27044b284270bde 0x3b40a0817f0353 0x205c4c285d081db 0x50407686270176)) (q (w 0x50603b800e81db 0xe0c61e87d51079 0x3b602a80ed1316 0x5fe3b3873915e9) (w 0x5fa0d6c1eb1291 0x18f431c84f30b5e 0x205c7fe417f902e 0x97640b80ed0726))) (q (q (w 0x25da120c8170481 0xe4c0bf825f83ce 0xe3e12e86d112ca 0x2b243d181330482) (w 0xfb60768817062e 0x2592207ce2113f9 0x11b61c9825f84be 0xb72207c133081d)) (q (w 0x27dc4bb85b51f62 0x3de41c989f112ca 0x2a7c23686392022 0xc8409980ed07da) (w 0x132c2da9068895b 0x25dc33e82dd12ca 0x40441908f37095a 0x18f420783930c72))))) (q (q (q (q (w 0xfb40998a9f08da 0x3b475b899f01da 0x6940d18cb288db 0x38842828635095b) (w 0x18e42da8d008a03 0x4a451545258c7a 0x5d483789770adf 0x15c429281e7170a)) (q (w 0x14044e0808f1f5a 0xf444f8899f0642 0x4cc3ea846d1af6 0x11b60768eb707da) (w 0xe3a101c1070405 0xc5c56487a30266 0x26321c7c0ed102e 0x3b475b838f1c16))) (q (q (w 0x41641b2438f88da 0x103c1b2c9c1011e 0x3b409986390b5e 0x15c664783fc8a4b) (w 0x252484a8315047e 0x79c0f583e312ee 0x3b429283d11366 0x101c4d784048a4b)) (q (w 0x15d618a808b01ba 0xc8e4d683231521 0xd741c981f112d1 0xd7476c893286bb) (w 0x18dc2b8435d8726 0xfac2b8c3150116 0x25cc4a1859782a6 0x257c6b881e703d6)))) (q (q (q (w 0x51a2dcc6270faa 0x288c42f857b0092 0xd1c4558775064a 0x79c0d281a30b6a) (w 0x4a451640498b8a 0x2e144b4814782ea 0x25444d081e7011e 0x11b41c785248b8b)) (q (w 0x11b600e8f6a871f 0x3aa2292cf731965 0x25244cf8a6f1986 0x44c4a545d19366) (w 0x1f440b9411392d6 0x24e22fec08f0ad6 0x54c754462f9d52 0x17f44d0893912d6))) (q (q (w 0x18de33d8f6a8bfb 0x1c3c32bc8171d8d 0x2e43a0467b8dba 0x1d8c0458b7d05fe) (w 0x4cc28089fc85ff 0xa1c1218c8e8a03 0x14044cf473b83aa 0x14061f680ed1d6e)) (q (w 0x1f544af8d7b1511 0x3cfc31a47c58f46 0x247c39a87c50a0a 0x110421d823b111a) (w 0xda402582cb0a86 0x3c742be8a230b02 0x95c09987d50286 0x43ac007423b8caa)))))) (q (q (q (q (q (w 0x7341b087d196ce 0x1fce09283cf0fc3 0x257c408c9730bde 0x259409287e0907b) (w 0x32cc2d783a712ee 0x20f428286370c6a 0xfb411d8f7900aa 0x3cdc076838f0a02)) (q (w 0x1f4231bc1330642 0x259c1b085ef039a 0x296c44a8e93129e 0xfb411d80550c6e) (w 0x8ee076838f0a02 0x4cc31e84f30cad 0xd721f6c70f0dba 0x3b41f68501902e))) (q (q (w 0x18de0cc823b071e 0x1221aec5b906b9 0xd1c3ba857b0876 0x141431a81a50346) (w 0x3b402a85d08093 0x103c0f5835d0092 0x3b42b981990c6e 0x27da024c23b0266)) (q (w 0x140204ac9b3012a 0x68e40b83171592 0x3b41c7823b07da 0x1243e280ec834b) (w 0xe344d941a5834a 0xe3607b816886bb 0x9d44b843ed8492 0x11041ae42759e66)))) (q (q (q (w 0x4947df835d8872 0x18d42d78965081f 0xe3c3d181a50a0a 0x4cc076823b0092) (w 0x696371848e8093 0x8ee73389bb084e 0x13cc31c85af05b1 0x1241c781330c7a)) (q (w 0x109c04781a485b3 0x8ec28582d8834b 0x18f427980490cf6 0x8ee076838f0266) (w 0x3b5482c8e37001d 0x12b44c78967126a 0x6944e042d98b5e 0x3adc16c863509e6))) (q (q (w 0x3b411d81e703d6 0xb66024838f0266 0x23c82c8a2b02e9 0x44c3f989531daa) (w 0x13cc0d241138f46 0x16bc2f7863512a6 0x109c0be81a4895b 0x6a20bec9531262)) (q (w 0x6a6024838f05b2 0x7842fe8161159d 0x165c49c41618f46 0x18d427981a512d6) (w 0x7ac2e281610b5e 0x4cc2b9819903ce 0x25c56141618c4e 0x18bc0de89a11272))))) (q (q (q (q (w 0x5f409283cf1d92 0x584256811303d2 0x1240d4823b0266 0x2662024c0ed071e) (w 0xe040768eb70482 0x24da089cf150092 0x13cc40b8e0b0aea 0x35ec2ba41618a0e)) (q (w 0x13cc3ea81611286 0x3c5431e80ed0a0e 0x267a089c1130266 0x3b41c081619d6e) (w 0x68c0d4c04902fb 0xf420f0c11301da 0x8ee08981e103ce 0x2502120c5b90645))) (q (q (w 0x89c123857117b2 0x15cc1f58153212a 0xb664d989770c4e 0x7ac11d80ed0352) (w 0x8ee0f083d10226 0x1c3c36e881705dd 0xc6417f42ef81da 0x22c18a873a85ff)) (q (w 0x79c3e243238d96 0x7860f080ed0226 0x14144b285ef081d 0x3b43d181e703c2) (w 0x12411d811302fa 0x68c408824083c3 0x9060f582d88347 0x3bc1b082930141)))) (q (q (q (w 0x10e4220827512d2 0x4941e78fbf0372 0x18d42d7824112ca 0x4cc2b981a30a0a) (w 0x44c0be80ed0f46 0x2860f080490476 0x3b2077ceb7131d 0x16bc0d480a106ca)) (q (w 0x259a089c1330c72 0x296c00781e702a2 0x5d4837812b0252 0xe04077808f170a) (w 0x4945a385c481df 0x23c5c2906f0252 0x28408980ef1382 0x12607680550092))) (q (q (w 0x20aa050c13d21dd 0x32cc08088eb007e 0xdac1b482cb1fa2 0x181461c904f0142) (w 0x80c19086070c02 0x3b440b8ab281df 0x5f62b98fee8227 0x68e3ea8d7b0725)) (q (w 0x4cc1c080ef13e1 0x5f40d1850507a2 0x3b402486070226 0xbbc077c0ed02c2) (w 0x11cc00b841e8227 0x3f741b5417d88ee 0x40040be85790882 0x413c45488c9122e))))))) (q (q (q (q (q (q (w 0x68e28286010c0a 0x4941e781cd02d9 0x18fc03189650b5e 0x68c28290c91872) (w 0x15cc3ea8fef13fa 0x44c32a813300aa 0x12407683210702 0x3be076816101de)) (q (w 0x89c1238c4513ed 0x26cc4f883e3212a 0x181c07685731fde 0x6a607781138092) (w 0x12a40be88c9209d 0x25220e6c63f08e6 0x734279850705fe 0x1c3c6c480950882))) (q (q (w 0x11a409980550dba 0x3fbc4d981530caa 0x14144fe40958ae6 0x4cc02a8095039a) (w 0x3bc0d4835d0caa 0x266a04ac04901da 0x1034827882b0142 0x11048788473082a)) (q (w 0x20a42a2890281df 0x11dc00b80711072 0x6a622090f108e6 0x40647e881011965) (w 0x110c1b583690596 0x7361c083210af2 0x284038803f06d5 0x11dc206904f1076)))) (q (q (q (w 0x7ac10181cd08e6 0x95c1c9881707a2 0x15cc7f7860701da 0x27c407783810642) (w 0xfe02480950c62 0x11dc06584ab19b1 0x1c622081a908e6 0x259409283cf02f1)) (q (w 0x20fc791894903d6 0x27dc32986cb0646 0xe4c6bd81a300e2 0x95c09980550faa) (w 0x3fbc04a863101da 0xe0419080490ae6 0x3b40b0803f0caa 0xff4204826e807f))) (q (q (w 0x326c64784731cb2 0x1e8c089835d07c6 0x54c62e86310c0e 0x26cc2b98fef0bfe) (w 0x254076803f0092 0x1c63c8899c807f 0x5d4837856f1709 0x3fbc4e08095811e)) (q (w 0xfc02480ed0ae6 0x1261908524807f 0x2aba077c0b1001d 0x9744fe41138dc6) (w 0xfc352867d133e 0x3fbc0bf89f682f3 0x15cc18b88170726 0xfc34d87a30266))))) (q (q (q (q (w 0x5e44fe817f81da 0x270431581a48347 0x2fe424541a9998e 0x3c8c0478ed5084e) (w 0x68c35e81a8839b 0x5fc01f80ed0266 0x1af44e041a382f2 0x3fbc4fe80950353)) (q (w 0x3b42b9817f0346 0x268204ac179007e 0x3b20bfc9ad0d7a 0x25604a81a39d6e) (w 0xc5c40b8f871589 0x68c0bc89f683c3 0x784665803e82f3 0x1d3c20341a381da))) (q (q (w 0x68c0e68317102e 0x3b401f869b0ae6 0x1c469041a382f2 0x3f2c24584dd093e) (w 0x109c3d1808f034a 0xfc0d18cc680e3 0x6a60d489fc83c3 0x80e4a1832312e5)) (q (w 0x1af449c832312d5 0x80e0f381eb0406 0x8ee4a986bd12bd 0x5b40ea83ed050d) (w 0x1c6c052808b062a 0x3d0c0de81b91d4a 0x8ec2f78125079e 0x3c8c41f81cd0406)))) (q (q (q (w 0x15cc0bc81e10ca6 0x25401f869b01da 0x1aac4e040958346 0x1aac4c741d593ee) (w 0x124c16a4203932e 0x3ccc27381cd08c6 0x68c0bc81e120be 0x3b401f869b012a)) (q (w 0x2054069403f8ae6 0x33f44f24095902e 0xfc86180ba81a7 0x3b60948ef68177) (w 0x2ec0bcc81910b5 0x169c53141a3812a 0x25405d81a31032 0x2ee01f89e8812b))) (q (q (w 0x2ee05d8179102a 0x68e60a8fd702e9 0x3f2c768866f0fed 0x189464787cf13a6) (w 0xe547c28ec31f56 0x15cc86189e90bc2 0x25405d803f0f46 0x2563b58fbc807f)) (q (w 0x425a05dc81502f1 0x3daa0bcc2470f6a 0x2f44bc41cd81c6 0x78601f89811312) (w 0x336a11dc03f13fd 0x27fa120d0391a46 0x97601f88690f86 0x1bbc378880f0179)))))) (q (q (q (q (q (w 0x2a3c4ef40bd84ba 0x203c0f080bd13c2 0x270412e86f10dde 0x29dc4d940bd933e) (w 0x1bbc05e880f0f46 0x2ee05d825d0de2 0x21a405d8d610475 0x385411d40bb807e)) (q (w 0x104441a40bb8176 0x168c2f940bd8d66 0x8ee0ad8a5083c3 0x97622b86d70d29) (w 0x1a12137c5470b0d 0x153c70942758d5a 0xb663bf858685ab 0x1642177c4111a4d))) (q (q (w 0x2bac2ad42ff8a76 0xd76369868e8647 0x126429187412049 0x8a486643618526) (w 0x21242dd8f6a86cb 0xd121c7c82b11c2 0x159a1cac3211eaa 0x40aa076c56901da)) (q (w 0x12ac38443d18d82 0x37c42668cbe87db 0x1be435a874c881f 0x1a3c02f82508927) (w 0xb7c61244ad8d22 0x1274485853689cf 0x39cc67c45018936 0x17543e785010a5a)))) (q (q (q (w 0x14064e58a6d0a92 0x149630985d51d85 0x29b22b7c779213d 0x27722b8c9d900aa) (w 0x8cc64745758a4a 0xf3453b864b0a02 0x15d402a8a6d0ff6 0x8ce3e785d51032)) (q (w 0x154119803f139d 0x2ef420042338aea 0x14066b783c9042e 0x190a2bac4510b0d) (w 0x1c6c3fe45978c2e 0x35b22dcc49f0fb2 0x185c2ba45bb8822 0x10e43948c488aeb))) (q (q (w 0x17466e9800e8b8b 0x17ce3298e770d31 0x127c2fec6171bf1 0x18be02a89dc8c57) (w 0x2fb43158637939e 0x190e40c85e10466 0x190c32bcf85093d 0x190e119881917da)) (q (w 0x7bc636815b0c49 0x192c29b8ec1191e 0x8cc40c86471f0a 0x8ce6708e0b0c86) (w 0x20640f8850119d9 0x8cc2f086368a03 0x19bc0ad8e088cdf 0x17a40f88ce10a02))))) (q (q (q (q (w 0x206432182330bc2 0x4d4048817683e3 0x14062738c408467 0x1ecc2c387910d31) (w 0x19be29d855a8c87 0x157c3ba83471645 0x23c46c283a70ab6 0x19bc2c387790f06)) (q (w 0xcc4e7866f8de6 0x37ec337467b81fe 0x19ec0bb8029139e 0x137427085010c86) (w 0x127c60286170c92 0x38240ac814f0466 0x7c440c8a5320ae 0x17a42f285af211a))) (q (q (w 0x56400742338baa 0x179626e849e8a03 0x9b22f4c6170fb1 0x418c4e28c7103e6) (w 0x1bc4e48c790d82 0x264429384b70966 0x26d424f897f1276 0x184c7c2864b211a)) (q (w 0x2652321c8190c8e 0x336c25b84b318e2 0x42c0f9894d093e 0xf3c1908cb3068a) (w 0x3b0424f44b3874e 0x20647c2908d0966 0x19be3cc8a728967 0xe9c1e78b8d12c1)))) (q (q (q (w 0xc84259849f1d82 0x3e14325866f211a 0x190c40c86470c26 0x8cc4cf81f11366) (w 0x192c24f85290467 0x206432386131f0a 0x14743ec44b38aa2 0x14a62f486488a3b)) (q (w 0x12cc2a8851d0465 0x12ce40c84b30a52 0x1f6430b8ea70465 0x14da119c8190bc2) (w 0x210c32188151dba 0x192c3238f850c26 0x8ce40c84b30466 0x1dc05a845f00c1))) (q (q (w 0x16e4007815917be 0xb6c2ea8127063a 0x215c2008a431c06 0x33b41e48fe711fe) (w 0x206411987a522ae 0x2d665989fe80c3 0x26cc05a81d3133d 0xe9c33781f101fe)) (q (w 0x18440c82fd080e 0x8ce55d8170816b 0x3d047c440b5816a 0x206417e84e7016a) (w 0x323c76040b580c2 0x149405a849f1032 0xc841c08368816b 0x162409b89b305b7))))))))) (q (q (q (q (q (q (q (q (w 0x1de416c445f87b2 0x267c22f89fe85b3 0x10040e9866f03e2 0x185c32484dd00c2) (w 0x74e6478819016a 0xcc17e84e70501 0x3c0e980851f12 0x13742c48159029e)) (q (w 0x18405a86170c92 0x2fb431540619032 0x18640c852500c2 0x188a05ac7831a05) (w 0x74e2c4858d0b4a 0x117e21386e30ce9 0x2f145b185a11b8d 0x59c0af800e8967))) (q (q (w 0xde419a8a5c89cf 0x194c363868e8a3b 0xfac2ce45258f5a 0xa5414b831c8a53) (w 0x16961d88d0e8b3b 0x3dea2dcc1eb1f31 0x1bdc3f645d591a2 0x1e243ca85868bd3)) (q (w 0x18ae284813a8b0f 0x2c2a321c6c70ced 0xcd45d4467b903a 0x1ca673284050de3) (w 0x1fa439dc7c710f5 0x1cea3a7c5c71a7a 0x32341b9473b8f92 0x2f2c20047c5982a)))) (q (q (q (w 0x1f8640e8a768fa3 0x91c1428fc9082d 0x3a6441643918722 0x105e36c879b0cee) (w 0x3c023f9c6d91429 0x16542bd47fd8e1e 0x12a4252480f8a86 0x15a42d787ec894b)) (q (w 0x3c34718858c9023 0x20b62a387b702b6 0x2046204865f1021 0x43da322c5e70c89) (w 0x20d61908105021a 0x156a41cc10521fd 0x72c31f483b8a82 0x177c5f5483d8c6a))) (q (q (w 0x210e40e8a58907f 0x18d2424cb430ab5 0x1bfc50848538c12 0x16cc6e5485b8816) (w 0x21be2f1856890d3 0x1eb436386611771 0x22362e986468cc3 0x55455348958c26)) (q (w 0x216e2e4885a9137 0x1a5434782e30e7d 0x10041fb8406914f 0xec410080d09157) (w 0xacc5eb40d18746 0x361a1d1d03d0cf2 0x104444886670686 0x23961558c648ccf))))) (q (q (q (q (w 0x1bd2475c6d515ad 0x23c634c868f048e 0x23fe2a190cf0af5 0x3ac2481c6010c69) (w 0x184c75849098c2e 0x24d63b6857e925f 0x156249dc6c113f1 0x4a42b649418a7a)) (q (w 0x25860958e50929f 0x259e36984531ba9 0x336a1a5cb690695 0x3244500497196d2) (w 0x26ca4bcc0550a7a 0x413c4158019030a 0x1fa43b6863f094e 0x411c08081070fda))) (q (q (w 0x171c19d88070766 0x19f43a28730931b 0x94c03182d704d6 0x125411380a91316) (w 0x54c1b981e31d52 0x644d983df07c6 0x245c160882b0076 0x22a4538904f1172)) (q (w 0x18142ff81bf0ae6 0x112c22090268033 0x387467d868904d6 0xa22054c9f71316) (w 0x2ecc054808b0dba 0x27c44fe8d950f4e 0x34f400c87030dfe 0x1fa43e3876d0ed6)))) (q (q (q (w 0x1bdc15082a503e6 0x411c08081070fda 0x171c19d88070766 0x664c681eb1292) (w 0x27040ea8d5b06dd 0x95c32a845f2086 0x1c0c17940a993ee 0x281405489f11cae)) (q (w 0x23d44e78d3d13ee 0x1f1c3b6876b0ede 0xa8415281f30fd2 0x411c08087ed0dee) (w 0x171c19d88070766 0x18d420c887685e7 0x32ec28284090dfe 0x2ecc4e0867913fa))) (q (q (w 0x1bdc4038ee50ca6 0x3a6c4e044198f4e 0x387467d86890882 0x7ec4f8841913ee) (w 0x1fa43b6876b1316 0x201c3f682a503e6 0x15ec00c8fee8833 0xbcc4f887030b36)) (q (w 0x1dbc2b989f70152 0x1fa43e3876d0ed6 0x1fb437b82a503e6 0x3fc08381010832) (w 0x273c150833b208e 0xecc4038d3d11ea 0x40d416340198b8e 0x20a4470904f11a6)))))) (q (q (q (q (q (w 0xe444d98f531056 0x197c38189fd0da2 0x19f40f9865d0df2 0x27c43d38f128153) (w 0x40420c80190152 0x7cc37b80ff020e 0x411c3b7876d0f8e 0x1fa44e782a10fda)) (q (w 0x171c47a83b31a7a 0x280200cc8070676 0xd5a054c0550b7e 0xb1e3d2878f0fe2) (w 0x37d2179ca490ab1 0x1066833834f0f3a 0x27a2225c54b1fd1 0x2f944fe8441166a))) (q (q (w 0x20743df8a690d5e 0x3a8c2048b5d1382 0x86c4fb844b173a 0x262c3ce84191832) (w 0x106683382b31ac2 0x2e747558f710869 0x3fdc3ce87bf0f0e 0x29bc20c8211041e)) (q (w 0x3cba20cc99f139e 0x10ec46e445f8f5a 0x13f42e1863e892b 0xaac15b8f8a8b37) (w 0x3ee42b6465d8526 0x106620c89fe8d5f 0x19b601b866d0445 0x39b2398c23116b5)))) (q (q (q (w 0x109c77b4745806e 0x37c27180d68fe3 0x1974540876090ef 0x1fca32ec2b70556) (w 0xc0c5e54761903a 0x19ac15987f88fe7 0x15b40948223043a 0x1e0c3c387c30cda)) (q (w 0x19ae3ce8e171026 0x19b610e82ab1115 0x1eec3c386af0252 0xcec3ce8bb50f86) (w 0x171c1d982a08f77 0x222e0f9812512ca 0x151c7b086af194d 0x110459a46af8f3a))) (q (q (w 0x3a8c2b689c10812 0x30644fb86a90f3a 0x262c22586af13ba 0x1abe01481768897) (w 0x20744fe888b0896 0x19ac50087bb1006 0x3264336444b8676 0x18f2335c81f176a)) (q (w 0x3c0f38e2b1fde 0x5d408c83eb07c6 0x42dc4b2817107fa 0x35fc4fe8505158e) (w 0x29dc78587e11006 0xaac15983e71806 0x88c10e86550896 0x19ac4f4898b0f3a))))) (q (q (q (q (w 0x4a4357444b8676 0x3a8a225c44b0cd7 0x464077466d8fe2 0x3bd2077c16f01ae) (w 0x8c41b547bb8c3a 0x112e22589fe8fe3 0x101c64c82b30449 0x207c370827b176a)) (q (w 0x3f5c0b8488b97ca 0x19ac469ca2d02ea 0x222e19d888a8cd7 0x3e224c6c6071439) (w 0xd7c0ba8ac70252 0xa541598c4a9323 0x4a411289958526 0x2644370827b02ee))) (q (q (w 0x270424e8dd084f7 0x3c4c6819100ba 0xe940bb906f024a 0x31ac18a83fb07f2) (w 0x4dc4bb89e9050e 0x64402d889c8323 0x1e0c3c48a69189e 0x9ec3e18ad7194e)) (q (w 0x26443ce885113ee 0x112c445833b02ea 0x20743e1405b93fe 0x27fc02d81918dce) (w 0x3fbc3a3405b8896 0x329c4e089b314d2 0x9f40478f0b15ae 0x21444fb897700b6)))) (q (q (q (w 0x112c44589e90f3a 0x51c0bb405b93fe 0x112c335805a828f 0x2c4c32c837c80b7) (w 0xdf637c8e7a84f7 0x106a1d2c547055d 0x16c20c444b9192 0x2c146b2405b939e)) (q (w 0x197413983788833 0x1fe42f585d90f1e 0xfa43d1839d15ea 0xecc1ff8a01177a) (w 0x2802139c317074e 0x12cc4b285eb0766 0x368c00780f1023a 0xd3452689b30f6e))) (q (q (w 0x5d21cec0ff0a8e 0x26ca259ce7900a6 0x29bc00784b3149a 0x3fc01981191576) (w 0x12ce02d81f3139e 0x151c2b680370465 0x12ce4e787a70966 0x127a32ccb3d13ed)) (q (w 0x19762f685db10ee 0x1b862f685db093d 0x25942ed8df70369 0x280440382a10766) (w 0x87c3d182950566 0x16bc62c856d133e 0x2aec3a280370066 0x328c2a381f302aa))))))) (q (q (q (q (q (q (w 0xe0c0ad89b2843f 0x1ecc22e8bc08dcf 0x2aec55287448e8f 0x151c10f89e90e8e) (w 0x2ec210fc98b0dce 0x27c44cf86e702b6 0xdc62c821f1316 0x3e5c4fb421f9576)) (q (w 0x31646d9840914a2 0x88c19d87ab14de 0x262c4f8854703e6 0x273c02d84b3043e) (w 0xcc014816e8dcf 0x16c259821f0dce 0x163c24f421f939e 0x184c2e98e8e8dcf))) (q (q (w 0x6f40c9488b8a8e 0x5ca44ec00f01fa 0xacc15a889d00a6 0x162c1128619052a) (w 0x1e043d585630b1a 0x222c2a380370ef2 0x3aac3738db2856b 0xdc2a3888b056a)) (q (w 0x252404580ee856b 0xacc0de89650b72 0x28042ff86230556 0x126c25f858b044a) (w 0x1eac3d185630932 0x3a7c6d984350ef2 0xdc2a382b513d2 0x2b32077c0371576)))) (q (q (q (w 0x151c3d9858d08c2 0x7cc6d489f6856b 0x395c25989f10812 0x87c0778037056a) (w 0x2aec4e7805b0966 0x3c48074037806e 0x127c007825d0b42 0x148c014804f04e2)) (q (w 0x36ac242848b0a2e 0x395c3d98d9108ae 0x3be34d8ccb198e 0xa1a12ec7ab1bad) (w 0x3c12e82250556 0x3ca44b2425d844e 0x16bc2ed88cd0542 0x83c3a2841b133e))) (q (q (w 0x12ac167825d0022 0x19943318689146e 0x193c7e58a01100e 0x148c4f489f7093e) (w 0x10e4228845708b2 0x23c245848f1df2 0x27c42a381f30dd2 0x12cc10f803701de)) (q (w 0x97623489cf00b6 0x9c65008fc11edd 0xad62b685af0f46 0x151c0f980330e8a) (w 0x2f142b6441b93fa 0x204453800f0efa 0x1b5c001848b09be 0x151c3d984571b56))))) (q (q (q (q (w 0x27f415a85688007 0x27f41be8a008103 0x159c1ce8a6e856b 0x27dc04082b50f46) (w 0x7cc12e841b0006 0xdc07789f10a8e 0x273c02d84b3043e 0x79c46989768007)) (q (w 0x3f3428289650c7e 0x159c4f485af0bde 0xad401987a32126 0x1ee40f989f70102) (w 0x163212ec9fd0a8e 0x127c22e82b59576 0x1ecc2a38fcb0bd6 0xcc2d789fd04e2))) (q (q (w 0x151c0f9856d0ace 0x3fc5d0425d84ba 0x267c50086f90102 0x27f412e87ab0f46) (w 0x3a040c54703e6 0xc7c4b2811d14ea 0x29341a483b31366 0xcc53780ff069a)) (q (w 0x16c4e7821f03e6 0x13ac7fb876284bb 0xb3c857427189be 0x27dc3278689146e) (w 0xdf6264843908ba 0x127c1be827105b1 0x25942f685db062e 0x1c1415083b30756)))) (q (q (q (w 0x1eac678899f0dee 0x9742b4856d0b5e 0x2043a1854703e6 0xdc07780031382) (w 0x16c25989f1043e 0x177c174425d939e 0x9c444a849e84e3 0x201c4f482e9980a)) (q (w 0x2704040825d1006 0x87c01b80ef0006 0x273c02d84b313e2 0x1edc273827284bb) (w 0x29bc1a68a4d1366 0xcc07f81f3102e 0x25944e7805b043e 0x1e8c2b685670bde))) (q (q (w 0x2042a3825d1402 0xdc07780031382 0x16c25989f1043e 0x31644cf4003939e) (w 0x127a077c3810103 0x68c0b8425d84e2 0x3bc4d9815b0347 0x273c10f80370006)) (q (w 0x3fbc7cd400380b6 0x3be3298c22806f 0xd9210fc5a3032d 0x109c43042738756) (w 0x38743618cbb1382 0x262c63782570f4e 0x18e4266851086fb 0xd34537439d8c7e)))))) (q (q (q (q (q (w 0x3e2220dc1f301fe 0x68c56384858066 0x12ce75b899f0702 0x273a0d1cac70345) (w 0x2bda259c05b0966 0x15ac2f189650766 0x267c4ca82250f4e 0x9e40b4854b023e)) (q (w 0x7cc0bb8b851b1a 0x19ac4ee803f1402 0x5c424281a306be 0x3fc5268a6e8a23) (w 0x7cc24281a30a22 0x12cc02d8003139e 0x14467a589488347 0x28b404589771fde))) (q (q (w 0x270485b8e8502ee 0xda22a5c125170a 0x152c4b24563921e 0x201c75b899f0032) (w 0x27a44ee803f1402 0x273c00184b30346 0x14146a141a380b6 0x3b541d581e91382)) (q (w 0xb0c15086390c6a 0x9b413485af032e 0x283c1be81bd0b46 0xa5414d82b70566) (w 0x3c64111821d12ca 0x262c0f9833b0032 0xfc5008977100e 0x25942e38e888447)))) (q (q (q (w 0xb0e4038fec8537 0x4941c2801912c9 0x277401f8a0114de 0x262c02d89cf0006) (w 0x25ec7bb437d8346 0x293419082231ef2 0x7cc5168ac71fde 0x641be81a31316)) (q (w 0xc4ee803f1402 0xdf4357805b139e 0xcc45d488228033 0xf1c40083fd0802) (w 0x288c1b483d90536 0x28b456389771fde 0x644cf87ab0d5e 0xfc50088070f72))) (q (q (w 0xc4ee805b139e 0x27a41be8171026e 0x25dc2e38e8a8033 0x26cc3d58153054e) (w 0x6461e8383133e 0x201c0d1898b02e2 0x16c4e7803f1402 0x27a41be800313ba)) (q (w 0x402c18180248033 0x177c2e98091093e 0x3c51c82211daa 0xacc5a083c70052) (w 0x29bc83381771b1a 0x644e781a3133e 0x2b1c1af83f2804b 0xacc0b883fd145a))))) (q (q (q (q (w 0x87414982950556 0x106a111c6af0676 0x88c09289650766 0x68c00c908d004a) (w 0xc4ee803f1402 0x366a001c9cf00b6 0x5ba00cc8e1071e 0x18c12d80259de2)) (q (w 0x68e251841e80b7 0x88e40d86d90f85 0x3bd214dc4f71555 0x194c32142a78c26) (w 0x18747a6437d8f36 0x107e18b82828837 0x23ca259c457228d 0x253a2a5c2851d6a))) (q (q (w 0x4944b245b98852 0x17be092886e8bdb 0x23a4247852115e5 0x67445746238856) (w 0x40cc3e08524833b 0x186482045258ca6 0x19963348a008c87 0x5dc2b5802b1791)) (q (w 0x19a62f185ef1b1a 0x19ae2df8d970c7d 0x1632357c71911b5 0x12742fc46e7829e) (w 0x137c29c47458932 0x126427089668f83 0x3aba1aec35d114e 0x146c551442d885a)))) (q (q (q (w 0x21be1cb83f29003 0x1d9c15d82e70531 0x1d02445c3970ed2 0xd923afc75f060a) (w 0x1bc41ff4327864e 0x1d7e3af87688de3 0x2f2a3b4c81d1835 0x22765898bf5060a)) (q (w 0x234e36082f70ea5 0x1fce5f487f319b9 0x1f4a46dc6d30f85 0xe861d087970b56) (w 0x16ae1828c8f10ad 0x17bc2f1812509dd 0xce407e44ef9796 0xce6388886081fb))) (q (q (w 0x1ecc00784610569 0x263c35e8998856b 0x215e3d384348fa7 0xdaa474c7b71c31) (w 0x243e3ba854106ca 0x7724a7c7b304dd 0x102c2af41dd8162 0x215c2b5496781fe)) (q (w 0x356c6f7498f8ad2 0x16ae40b85aa9323 0x194c36482e30d29 0x1cf439f87b308ae) (w 0x1cf603f848685c7 0x3c224cacb610915 0x742ae49978932 0x3624ccc2070826)))))))) (q (q (q (q (q (q (w 0x10422740d980ee 0x29a227c47308f2 0x1cfc349499b8572 0x26ee2308e96935f) (w 0x1edc19b815f06f1 0x17428e82869393 0x1ed43298f33152a 0x277e0948c948a3b)) (q (w 0x29c24f2c12921c1 0xc6c06f49f98c06 0x2856092816e941f 0x127a2c5c7b30b15) (w 0x20841384a1d8bbe 0x284e2ed8a129457 0x37ca51bcbcb07f9 0xb940624a3989ea))) (q (q (w 0xb96173873e818b 0x1cfe01884bf0865 0x104437c88331121 0x115c36b8dcc9067) (w 0x115c4ca4a43811e 0x5540ba49959dc6 0x103e265840e94a7 0xab61cb82ad1e21)) (q (w 0x13942c684811c21 0x1ed422d8c9e8903 0x16361cb8d5088b7 0x3d42c680f91865) (w 0x3c461940f58f52 0x1e5c1cd839f1aa2 0xcbc32987b501ea 0xaec59440f58f52)))) (q (q (q (w 0x93414c82170ce6 0x3e607a87a90ca6 0x3e419780f106f1 0xaec1ad439b8f6a) (w 0xd6e3d482170ce6 0xe6c1ad86e50531 0x1ed407a80f90d22 0x270207ac32f0ca6)) (q (w 0xd6e4c580f98d86 0x1ed41278bd31845 0x3d4007832f0ca6 0x1ea472940f59a56) (w 0xe7e2a880028737 0x16363da8461193d 0x30da3cbc9c9001d 0x1a341978d2b11ee))) (q (q (w 0x127a07ac7b501ea 0x1b942f944c18982 0x2ef45a08b2e8be7 0x55c1b8468d8f52) (w 0x1f5c372868c86e3 0x1ed41278699065e 0x1a32372c0f50ca6 0x1f5e3da8c33128a)) (q (w 0xeec5a083c50be5 0x1f5c078800f19d6 0xcbc3da823d0dca 0x19e2078c0f50f52) (w 0x24ec4de40f58e7e 0x276211ecc5f1312 0x131a2f9c9cb00aa 0xcd41fb46e59e32))))) (q (q (q (q (w 0x148e291848e8faf 0x1c3c4308f8d0ff9 0x23de40d8d4890c3 0x404a292c6c70a49) (w 0x404431c863d0b66 0x15c17082509277 0x1a3c34984f10f6a 0xb863cc857080af)) (q (w 0x2032278c98517fd 0x1e7453b45718f32 0x19be409866e8d1f 0x1492349c7af1729) (w 0xfa454d45258cfa 0x26614a80988f33 0x392406c7a11339 0x59429440e59042))) (q (q (w 0x24be2a6892e8a53 0x1a32373c54f0dcd 0x205c147468d87d2 0x26162ec89d2851f) (w 0x222a35bc6b71c1d 0x55c7ac488b855a 0x211e40b884682af 0x66a4c4c81715d1)) (q (w 0x194c330419b82a6 0xbce20882f28cc3 0x3b24cec2931939 0x1ed447840ed8f4e) (w 0x34e3d380d291e3 0x188a4dec6a31775 0x201c33546238112 0x274e1bf8f548cd7)))) (q (q (q (w 0xd723a7c8090e9d 0xdfc1ca435d8f5a 0x18ae12b862a872b 0x3a09dc6c10275) (w 0x34ac34b82111f92 0x2ef452e8f668d2f 0x2766123817907ca 0x1a6c4ec868d1cad)) (q (w 0xe441c08cc894b3 0x3c7008485198a 0x2e14307906f10b2 0x423434d80e5011e) (w 0xe041c88cce890b 0x2d0414c8cd70566 0x222c1cb851b133a 0x208418b8405080e))) (q (q (w 0x1a6c24289eb199a 0x3ac0c14391a11a 0x1aac4d540eb841a 0x80c1c08bbd1342) (w 0x149c0758299133a 0x101c44583970a36 0x1a6c4108317080a 0x3c820c1c391211a)) (q (w 0xe040bf82470a3a 0x60c4dc86530fa6 0x5fe1c8908d0d36 0x208414182431371) (w 0x22bc0ce8a5d1682 0x1a6c0bf82111eea 0x26ba0bfc391211a 0x3b6c50382970a2a)))))) (q (q (q (q (w 0x2f7c02e838118d6 0x41bc561800f133e 0x23c804862304ee 0x42341c8817f01ca) (w 0x1a6c02a85510ae6 0x2a84245417f8002 0x434d800f00ba 0x324472d418381fe)) (q (w 0x188c0908cd1198a 0x5d483781770306 0x1a6c29e8055011e 0x60e0008cbb0002) (w 0x3a0ceccbb0001 0x9dc837860f10b2 0x38040ce808f170a 0x60e00085510306))) (q (q (w 0x8447ba8b2b083d 0x60a0cec6530736 0x1b94456420381ca 0x208473e42978e22) (w 0x186c22980568723 0xce21cdc52d0e6e 0x39044bb43398846 0x15c1cd89b30bfe)) (q (w 0x1a6c540849f08a6 0x194c0c1852d0002 0x32444b240578406 0xa5c2f38a01133e) (w 0x15c21183390f52 0x60c296853d00aa 0x37ec2ad40578406 0xa5c2d785e70673)))) (q (q (q (w 0x1ed45bc849f0846 0x14b429e805701e2 0x15e10186530306 0x20841c885a114cd) (w 0x15e0c18057052f 0x15c00082031c39 0x80e02a8a0080af 0x60c00080e518dd)) (q (w 0x232c3bb405780ae 0x60e0d4800081cb 0x60c000869b1d79 0x41ad824900ae) (w 0x332c000435b80ae 0xa6220fc0570737 0x146c293899d01d6 0x101c202888b072e))) (q (q (w 0x2704361898b062e 0x25da075c69b1006 0x23d451289650a26 0xc5c202899f07b2) (w 0x3c844d98821033a 0x194c1ad869b1316 0x15c0c1841f01d6 0x1b0c0bf85730aa2)) (w 0x280402b89c10002 0x402b81d500aa 0xaf 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,1351764),(2,88859811269310238687559699),(3,220453289377796),(12,65799382249291189801555595453303668740),(13,468426593351049284),(18,5460848766157366640678),(22,8154397711225463095432),(26,604184865318429938479321612437),(27,64683361083526433450197024),(31,139102516093015),(33,125906229543069),(34,38689795660259783413727279),(36,2454379554104405642466611991560198),(42,16979255381),(43,123703179010133),(45,44732321608803004981747721),(48,16980386007),(51,4169432575156477370375),(56,9335097462318960287913),(58,76472675441738631336927380),(64,118211795779636),(74,4538394495273078022217),(76,95117487751301),(78,76473413518672111051448468),(80,1787976884513071108),(84,53332555784277),(85,900775456986013778),(86,13490167862),(87,563003285440184388),(90,138003139313814),(93,9335079439123485098071),(94,4612194980717128228937),(95,999912927401312391),(96,927845989125062799),(97,113260906021007),(98,927846537203146886),(100,8523301086195570884740),(104,38690238422648847967100973),(105,39216871107069651019518920144669016232),(106,486445391383273513),(108,936836143399403655),(114,302088200883787143912926838834),(115,980482665408468304117811626012),(118,70126147137343280272277672),(119,8560329707622524969126),(120,127008962437301),(121,7010478902823754031246),(122,604186074244249553108496318605),(124,109959283810345),(125,116010960257179),(126,7748474768760792842387),(137,8449626716386238996644),(141,139100368904339),(143,959376683940782227),(150,815244451958202516),(152,981899631423725713),(153,16979599447),(157,2765624560089397066824024734506475225648275473),(160,80274080735364),(163,14295490696),(171,14429905031),(174,959367336615452819),(176,14295572532),(188,1040435979809628329),(189,4501419935184466468893),(190,802216581217963559589350285382),(192,76472675441731484377055377),(194,12282224788),(200,16712081577),(205,1040434880297820305),(207,1107986125593870468),(209,11953940565911451246596),(210,1031441426616492201),(212,131954818097257),(213,74357793388417197140197542),(214,79171347030045),(216,1035950524204638342),(217,15099961385),(230,3099179117818564100100),(231,7423678861742707801778705303978025),(233,74357203016031898994720918),(234,126457259958377),(235,1157518019946799189),(238,8191070525740255682695),(240,9298167940976408625307),(247,140749770711199),(248,16980385975),(257,8322211925),(271,995397782834733202),(273,136905372770529),(277,105015575683230),(281,14429618308),(283,255033179546521786635035754500),(284,10846928735012546469897),(285,1040449725517078711),(286,1117024662406365289),(288,250080814852701497424169115654),(293,100059383767081),(298,1035927981732978822),(302,9445818456959176319182),(303,86871888371745),(311,1108007568553976006),(312,1153054010859233485),(313,2535452245765937192140834678652932),(314,4464607518428148318249),(315,1031434827734524040),(317,140748831056029),(327,1139543212245459132),(328,4575067281746162974748),(331,132506252435657),(333,307043285439372167850207289372),(336,38690238328050715803951140),(339,1108009218089869462),(342,12819341489),(343,1121513419298078868),(344,77380587606848379209351327),(346,1040449725516628100),(353,4612231007313512865809),(355,1157564209300938900),(356,441397847553171511),(358,391858252457369607),(362,609136020865038153478327918729),(364,134705074331846),(365,544969643463712790),(366,423386198426705951),(368,139104664338552),(369,8855513641600037798089),(370,131957436039359),(372,1153054010859249877),(373,140749636362385),(375,37783101295547713229332553),(377,3837377681477190885412),(378,77380144857960215047700649),(381,9297839136966555172918),(383,9076798001593164415059),(387,8892267488468435869832),(401,3394583748519991353364),(403,16624611785777595736539140),(405,8855000162515389284388),(406,105015642783903),(412,810733701008367698),(416,135802303709236),(421,38690238328050715602485268),(424,17248821368),(425,103366241058964),(430,5050914272654343878450337178788038),(432,72846340956972236735357093),(433,563003834994483255),(434,17531453724441157293981700),(439,463918595878494230),(440,127005875388551),(441,104465886920854),(445,1107989974220185750),(446,1121523316177797284),(454,7896026205551691227270),(455,309513120224685469469543284740),(456,132506252460233),(457,140754468282527),(458,1764718205853863337492701610393604),(460,981888634763567250),(461,1026930674324136021),(462,6815206573330520351729519144730640),(463,1745061),(464,76171403532808471092543643),(465,604183958513357732669514031252),(466,1121514519011033236),(478,140748159950993),(480,1139536062601142440),(481,837765749301084295),(488,38689795687278082173304873),(490,224851335888900),(495,174826577117214),(497,12818235422),(499,92362802389045),(502,13429734148748914237484),(503,85768417288277),(504,27203967239142594794635270),(507,105015844151461),(519,468430991934496847),(523,616566985794377865346520776836),(524,1107986125325435030),(525,69219231389185426411004063),(534,1031448024021835924),(549,14647093138680357363716),(551,807168341448901064183173947460),(557,8560329705973458854023),(559,136904701550793),(565,12282282143),(566,3099219652963989602310),(576,74357535124984168784773257),(585,38690238422653798789283881),(586,14942268071505056833607),(587,224306412503116),(594,468425493705203782),(598,609138438975003871658447847592),(600,1013432526336262303),(601,8892371098751414640836),(608,130306960736462),(618,4021660454836207239213),(626,1108003719927685270),(627,118209782145156),(631,8301994195558983770256),(632,1080990365681393769),(640,118207634620548),(641,4722929486154548117521),(646,132506252140701),(647,67102135271649454511538321),(648,5313238807313277067295),(657,8892375591354986168456),(658,136905171460325),(660,118209782366367),(661,8892253978219175354504),(663,2292135137996457148764911801876486),(665,1031423832416747653),(677,4990047236197707014387438311473288),(689,18438185032184820633157654),(692,120960574849172),(695,134702926586022),(696,139104932913321),(698,9076811512392852299977),(707,122060220711091),(708,122060220711062),(709,1040453574143393942),(710,8560329705974398378119),(711,1013428127551529110),(715,9445746396616157946057),(716,52232909922324),(717,4722929486154548453408),(718,1080966726785761424),(722,4611938249146934599721),(723,1153060607929000143),(724,118211661512887),(725,139104396026033),(732,1098995421161267333),(733,3984965150914137202761),(738,41211057936376537495746527605822447687),(743,126449676263495),(744,8560226109437932355718),(746,232759024621416237632183123972),(750,9335151509363181977757),(754,119860794851527),(756,1067423488820346940),(758,14295408668),(759,123709353918621),(760,16980090932),(761,1139547059529613432),(762,5192923329947888899567644306800796),(763,1135030266232471708),(766,1153045214095073481),(775,1080990369707925609),(789,337600654307787715793980442844185852452881),(791,16980295765),(793,140754468110388),(795,16980295892),(801,557138005042184775737797558404),(802,1013431975708008605),(806,9076843046385531273315),(808,162184005533772),(811,1153045214430707916),(812,1035862002847096873),(813,140749770662045),(814,66801010639403517983424648),(816,9187559539626887987366),(818,136904298897532),(819,2596457946922069666606589361594421),(820,1099002018432000148),(821,4612231007314318565408),(822,574473397090807682966138028164),(823,16980582615),(826,1062977070777794724),(829,136905372393629),(831,131957435982015),(832,8301958181607116439685),(833,761165517469425716),(838,125906900672693),(839,140754200207543),(841,136904768676021),(843,1044961019913740457),(855,77380144830927622167199917),(859,4464566976134219612168),(880,121510330744989),(883,135254360244371),(888,9445818437715709321395),(893,4169432591651232735311),(901,95668518682676),(906,136346421878869),(916,633899657944387576350782111912),(920,3800281511003427250198),(925,4612240023311276949550),(926,936859236700815495),(927,116561655931021),(930,1135030266232430748),(931,1040455223410835663),(935,309519165997576282116484087837),(940,4132331908230315040784),(941,139104932995241),(943,77380144848956866030076110),(944,136905708413157),(948,16712081639),(971,968374536339767428),(972,100617059377302),(989,1108005919286091926),(992,8855446084306689687696),(993,17181909224),(994,855784544581861513),(997,1121530463137489065),(998,4464494902046164852741),(1000,140750240465053),(1003,860288146155643045),(1004,139103322218702),(1005,136904298799273),(1008,136905574195383),(1015,636377653827673173427274530994),(1016,3800281511003225923606),(1017,140749770563729),(1022,1139543212379906212),(1024,8892344074954493010124),(1030,9335097462319832735945),(1031,51133398310982),(1032,527407191713827226739525779493),(1034,139104395993301),(1042,213856219611140),(1043,4722803383716251172893),(1044,216055242866692),(1045,218254266122244),(1046,8486470664937690030214),(1047,213858904293420),(1048,222652312633348),(1049,37783101295547712356818964),(1050,1744497694461138658196322716393478),(1052,1787975784867209222),(1053,50583239294995),(1054,4722803382616404254751),(1055,1153045213960839369),(1056,74357830281905344559308966),(1057,16712081609),(1058,436896998315450399),(1059,9335137998563561824445),(1060,4722929483406306148372),(1061,139100368961693),(1062,9335178533710396661980),(1063,633901773564598946642567602352),(1064,136905574113449),(1065,4722803382616404385823),(1066,3252501),(1067,9039863975001919627396),(1069,4722929494951178379337),(1072,626471413245770012429454573768),(1073,1121531563320189097),(1074,136905372737705),(1075,316950433158370914135383441476),(1076,576529479028711515),(1077,4169432591651031146543),(1079,860291444891828382),(1081,120960574849181),(1082,3318049),(1083,932341889620869256),(1085,37783101318059662709833774),(1086,3252517),(1087,136904701649065),(1089,3350821),(1090,1035945575865442440),(1091,3252519),(1092,391847256200241171),(1093,9445818460806795747517),(1094,1153045214564933845),(1095,216057927548972),(1096,454910297112125460),(1097,217707194990636),(1098,1153045214363574485),(1099,222105241501740),(1100,224854020571180),(1101,123709488152735),(1102,140753662894237),(1103,999908529354784903),(1104,21269940102366225336637306447161507844),(1105,41875631369449486008200261808541991044),(1106,963878634367729797),(1107,74357793388417197140459718),(1108,216060075294796),(1109,140750106345637),(1110,1085493418036633764),(1113,609139345669368582630597296297),(1114,65894131933376791251583111),(1115,3350845),(1120,9445872513899338104991),(1121,1121499673590669445),(1123,3219781),(1124,3252549),(1126,3318085),(1128,232759024621528827622867386372),(1129,38689795678261537069703209),(1130,3252551),(1131,70126184003803232857030790),(1132,12282134660),(1133,140754200355017),(1134,222657145061452),(1135,218259904036963),(1136,217709342736460),(1137,224307217989731),(1138,9003042556542897758381),(1139,222108194734179),(1140,122060220809399),(1141,1121531562649362601),(1142,25691887528330433782775813),(1143,3318097),(1144,5030631864864080937448332884230327),(1145,70126183859670450447646854),(1146,4722929479556069236765),(1147,1121528813870424289),(1148,30225285519868054475153412),(1149,37782363340203724858834988),(1150,3318111),(1151,4722929492202802044998),(1152,136905708314793),(1153,4722803382617142648912),(1154,283760314582097950),(1155,562982392772861988),(1156,9076811512392852299911),(1157,9445872508950864896200),(1159,1724210331888404026631699629785092),(1160,33853944789819433645621292),(1165,508946894631018513),(1168,77379554269379043970416786),(1169,8486470663287281696936),(1170,32644834507256671550906388),(1171,17531121683043431871643664),(1172,4645199220935056189663669305909298),(1173,3984965149812410720297),(1174,31435797858561011640344617),(1175,1108009218089869447),(1177,711654512695975969),(1178,67625804152854),(1181,2596457943597154601669249550614560),(1184,50583374045252),(1186,1107986125795221654),(1191,1040453574143418566),(1200,117110606307506),(1203,671086927717965897),(1208,316950432715576974580040245289),(1212,47834460495901),(1213,3209985700644520271879),(1214,1085494517682479270),(1217,1035953269896061033),(1218,9445872504553489522901),(1219,126451958226985),(1220,76473561187228334476198056),(1222,3800466176181677580310),(1223,66498779337648090234650756),(1224,31435871780643096209276935),(1225,7268503610982702424105),(1226,70126220901794977823129734),(1227,123160269267102),(1228,722987209224468274106188791845),(1229,918838238302544004),(1236,10067525766),(1245,1040449725516660871),(1246,3800484173536549052457),(1252,118209782268051),(1257,1764713253186938012756388855562244),(1260,1044962119425368233),(1263,1098995421160743045),(1266,120960574365829),(1269,1035953272043544681),(1276,240189082487614001732624154655),(1281,463922444504809545),(1282,463924093772251215),(1284,80274080735366),(1285,9799082121),(1286,8412710707491904209032),(1287,1085481869137510536),(1288,4722929492202869137476),(1289,8080633258427125235852),(1290,117108525678728),(1291,110510717608070),(1292,13490077833),(1293,113260906135695),(1294,1013431426824708302),(1295,1071984270166614182),(1296,1085494518890438791),(1297,51682885394454),(1298,3210012722792375951391),(1299,50583374045204),(1300,12147925126),(1301,132506252386509),(1302,10671546500),(1303,711616575585173559),(1304,139104798285981),(1305,959382182841196677),(1306,12819202207),(1307,104465417224349),(1308,4722803375469108658207),(1309,4169401049959085973521),(1310,959377234770149510),(1311,17249017980),(1312,3505286745255513260062),(1313,69823878766432928002285700),(1314,17247993976),(1315,140754200109225),(1316,3837377677628765970468),(1317,73753182891143743537709225),(1318,544965795038658580),(1319,74357498236005668642955430),(1320,1040449725517078678),(1321,14429708424),(1322,9003024534998502449353),(1323,8302003219252859027591),(1324,7047480494406002221161),(1326,12483698857),(1327,252231819058339855),(1328,990909029768831124),(1330,136904701190240),(1331,1153054010859290825),(1332,16712130646),(1333,9445872508951536042172),(1335,9999908916),(1336,3320765255823988736044),(1337,140754200461527),(1340,31435797804513967284232230),(1341,1121531563521679529),(1342,140753663148218),(1343,968384434159108228),(1344,1085498917339742412),(1345,140754200338601),(1346,1153054008241651871),(1347,120960709206197),(1349,711622073277653047),(1350,270248416993779732),(1351,3800484190580187258921),(1353,1044947826982305928),(1354,9076843046387410083975),(1355,100617327526020),(1356,4575067281746162917404),(1358,1085495064887853192),(1364,116010759012502),(1366,860291444891771038),(1368,131407076188334),(1370,1153045213625245893),(1371,1044934630963486856),(1372,140753663148201),(1373,14429642884),(1374,12147990664),(1375,968374537145335958),(1376,100615448477828),(1377,12282159236),(1380,140754468339869),(1381,959379434061930644),(1382,117107988676740),(1383,14295408774),(1384,110510986133649),(1385,85767611654165),(1386,13490110609),(1387,136905708339413),(1388,1035937873579024425),(1389,86321663099012),(1390,10537312390),(1391,10537205893),(1392,110513200799895),(1393,1121523314164293729),(1398,4095636594410358423596),(1399,3837359656632179826705),(1400,623995533130310267332200071364),(1403,270246767659229220),(1404,30226466255621554296102916),(1405,316950433158370914135383179300),(1406,1121496924677243028),(1407,1139531116677685405),(1408,633901773527669425848631042248),(1409,279253966913970214),(1411,436895898602479645),(1412,3726683702386955296809),(1413,140753663090845),(1414,8855464076159572877366),(1415,51682885673030),(1416,105016045330589),(1417,140749300818077),(1418,4722875442960160514065),(1419,454914145604223049),(1420,140750106255527),(1421,3394583746320766631956),(1422,633898146602645627224366383278),(1423,222855504012178968679329153063),(1424,8855464086055177527368),(1426,4722929499899450466373),(1427,1026930674324283433),(1428,1098981675453816996),(1430,4169401049959085973512),(1432,454914145604149268),(1433,1026930672377962516),(1434,4169432588350818664516),(1435,3837386668883222863919),(1436,4722929492202869137428),(1437,576529479028670515),(1438,463904850171043881),(1439,1080989268317118505),(1440,12685058222),(1441,576529477954854972),(1442,4722929486155085283388),(1444,4169419070955336572998),(1445,3136252768095167610900),(1446,148569731631282299383010344964),(1447,702614873888669749),(1448,900799097895395409),(1449,990895282651799685),(1450,1121500773102272671),(1451,1004373092158111776),(1452,6715317457704702353462),(1455,8560320698775009263749),(1458,50476379540007220054138888),(1459,8117526762517597233299),(1461,38690238328050715803951124),(1462,109958746873937),(1463,8892267487367984693388),(1464,1031445275242299525),(1465,3837377684775725506565),(1466,40878608940755437874414784485063458950),(1467,117107787366534),(1469,936835043887792261),(1471,139102516822173),(1472,8117553784115361456276),(1473,1228821),(1474,13490266260),(1475,1114135),(1477,17249017968),(1478,3136216739298148761629),(1479,67626274054214),(1480,9731907624),(1481,9932439568),(1482,136905708339381),(1483,4462657506695900887795517706543140),(1484,17249017952),(1485,1098996520874180756),(1486,117112082825397),(1489,633899657538379061644565561512),(1490,1026918033095172228),(1491,309519165997544756919897989124),(1492,16174760113),(1493,562997787881611284),(1494,6494042124154632765572),(1495,148569731631282299384419745798),(1497,9003096605238333579428),(1498,140754200477909),(1499,136905708282069),(1502,12819292332),(1503,136904298913973),(1505,1040455223679312073),(1506,1108003719121903763),(1507,118210789040275),(1509,12685000861),(1511,73752887527039391577047177),(1512,9003038032051945513128),(1514,131957435981998),(1517,136905574113481),(1518,1040432130780553366),(1519,1368199),(1520,87421107617924),(1521,134152566751365),(1522,16712007905),(1523,13490167941),(1524,140749770719389),(1526,1153060607928934601),(1527,4722803383715848519697),(1528,414379000178581533),(1529,1153045214095081631),(1531,16712114228),(1533,1153054010859307215),(1534,139104395698353),(1536,140754200477748),(1537,100067638190121),(1538,1153054010859249871),(1539,1153054010859249821),(1541,1153045214564933789),(1542,4612194982366663966756),(1543,4169432575156343152648),(1544,8597151127729539006632),(1545,131951059410985),(1546,1228933),(1547,12282224776),(1548,16711999717),(1549,140754200436967),(1550,1080973869852729385),(1551,127005875339411),(1552,1080989266169765993),(1555,8412620603609962020880),(1556,17282012676570774013580267975096999942),(1557,140753663131831),(1558,10671521924),(1559,1040435979809603759),(1560,110511590187156),(1562,12282036356),(1563,9076694401208206639236),(1565,103366240837765),(1566,92367097372725),(1567,8560329696077853819015),(1569,9445872513900143747260),(1570,463926292795432998),(1571,8855401035659521876039),(1574,77681158607051135160295560),(1576,85770296336469),(1577,124807187701924),(1578,887266306565939208),(1579,124806717800596),(1581,1135037413527888044),(1582,999899734335545494),(1584,9445818459157528420527),(1585,8892371100950437871782),(1588,17180385341),(1590,140749770711190),(1591,125355600846953),(1593,959377233696587923),(1594,136904298651829),(1595,9298239956233342033961),(1597,9261364533069014925476),(1598,792725353370058887),(1599,8855337954475728314409),(1600,8855464055267173736489),(1601,140749300924575),(1602,1121500773102297223),(1603,1139534415078768788),(1604,8560329705973257527465),(1605,138547123134577),(1607,16980091054),(1609,1135011022027219100),(1611,1098995421160833157),(1616,7896021713497137275014),(1617,125355601207437),(1618,1121500773102297238),(1619,136904768676053),(1620,136905372737737),(1621,633901773675297423283573186764),(1622,77379738804383664235257897),(1623,8523422693281852891271),(1624,270246767659229204),(1625,544968543952085012),(1626,1031423831812767891),(1628,14647138180724011745284),(1630,125357748035653),(1632,9002835366219214913669),(1635,131956697145449),(1637,125357748330601),(1642,42540427933790804778730348264128422098),(1644,38690090848700107722194961),(1645,3726512549656854413353),(1649,127005875339414),(1650,316950433158339364745715818537),(1651,64986515114354796263473287),(1652,860283745827127432),(1653,1098981675319574661),(1655,1026941673467609245),(1656,38690238400132502117908516),(1657,3136320334185749331972),(1658,4169432588350818648072),(1659,56826191711672146827321412),(1663,12483698833),(1664,1837530776884428881),(1666,4722803382617142198303),(1667,37480722248671019093557292),(1668,490942942623146004),(1669,4169401049959085973511),(1670,53332421550148),(1672,5192923292768438699446070352977961),(1673,4722803382066983731231),(1674,73753035317191153860919429),(1675,31434764786843090300485639),(1677,1071983720276877513),(1678,3837386691973973729321),(1679,7674777890300112208007),(1680,1139527817807634633),(1681,2250741493063529701382),(1682,4722875442959556911136),(1684,2250764014361342476316),(1685,125906363785349),(1686,9298276037813631156400),(1687,37783101295547713162223652),(1688,283758665448914974),(1689,283760314716356638),(1691,66498779337645890406162580),(1692,968387732626989206),(1693,576529477954666555),(1694,576529477954658333),(1695,1026930672377962578),(1697,4132331908230449299472),(1698,3984965149810598518789),(1699,33853465129440271045066768),(1700,140754200355045),(1701,1040453574143393993),(1702,3431418694817707868166),(1705,252231818991230998),(1706,2066283061726054572070),(1707,576529477954576429),(1708,563007134804648013),(1710,463926291520200745),(1711,8892375605650314944687),(1712,1153058408100176040),(1713,3837386691975651647561),(1714,1107986125593870486),(1715,139100503318676),(1717,4464575966839121977352),(1721,468429892825489444),(1722,127008694263967),(1725,17247993968),(1726,54708505568571484302647369),(1727,136904834842696),(1729,4722929490004449566765),(1731,38690238400132502117711932),(1733,1044949476249747591),(1734,1212551),(1735,3837174991453258162181),(1736,1040449725718405270),(1737,968378385771700374),(1738,11879186448),(1739,576529477485076557),(1740,33853944789827131569438764),(1741,576529477954920508),(1742,38689795687281929658695725),(1746,6161680925769314107400),(1747,8191340761509711290518),(1749,1040453574143418569),(1750,8560329699926614810760),(1751,8892371093253386739848),(1752,132505782591689),(1753,73752887671172173986431108),(1754,122060220211335),(1757,7423678861742707801778705169514542),(1758,38690238422650500254662704),(1759,139103053717710),(1760,9297978721614351212598),(1761,448172984459766337160885215305),(1763,981902929958609095),(1764,8560226111637156855941),(1766,70126110207819738898301060),(1767,609136625549358428175966994566),(1769,1044949476249747589),(1772,76473782561661418051313829),(1773,7674750867053080666247),(1774,999917328266616967),(1775,1040453574142902404),(1777,131957436063918),(1778,38689463587328064641073184),(1779,4612154448320548937801),(1781,277331515718200808123054522372),(1782,1035923583082487951),(1790,110510717608068),(1791,3837174995301750185989),(1792,13490364549),(1793,139103321890964),(1797,16980517047),(1798,14429905044),(1803,16980582646),(1805,4722929486155688968221),(1806,126455112474729),(1807,1040432130444902532),(1809,12147892357),(1810,10537279621),(1811,7010550965365929853073),(1812,14610226678178284904519),(1813,118209782030471),(1814,38689795678274732819873809),(1815,136905708314825),(1817,9187514494832574906515),(1818,10671423623),(1819,10671497351),(1820,508963389319012425),(1821,99515802632324),(1822,14429520007),(1823,14429593735),(1826,108314177495188),(1827,124807321936022),(1828,30225949719762040749342724),(1829,9113718510239037694120),(1830,73752887527039391577047172),(1831,76473782561666368001245357),(1835,126459139006569),(1838,86321730297989),(1839,1121526065091354820),(1840,1108003720128938134),(1845,4612194982366798454852),(1847,3837377684775725768740),(1849,1031445275242807497),(1850,77380144848956865694474416),(1853,508966138433806372),(1855,1153024870847832212),(1859,9002898420463094104198),(1861,4722803382616873754653),(1862,990909029500035205),(1866,8781695141208057897161),(1871,110512261218452),(1873,1031441426750709908),(1877,1098995421161300116),(1878,1121499673456427156),(1881,75264155684704446714396840),(1884,139102651064477),(1885,103365905580191),(1887,8560329692229227577479),(1888,1153060607928934588),(1890,549493036112338997),(1892,1031445275242733716),(1893,1031445275242733749),(1894,118209647952019),(1895,1098999269652856979),(1896,1153049059701104804),(1897,1044928033289470087),(1898,125908377215123),(1900,140750106206353),(1902,1153060607123661005),(1903,936859236700815493),(1904,8191286718314182787217),(1905,127008023060627),(1907,2597141),(1909,7933032307332180639879),(1910,120958427046042),(1913,6161680925769783910408),(1914,1108007568822427798),(1916,8892375602350102446216),(1917,13490110599),(1918,13490380935),(1919,9335137994716412084412),(1921,9335083949870810767524),(1922,117110136520868),(1925,136904768659639),(1926,122060220833975),(1930,4464621025928227135520),(1931,13490266262),(1933,1031424932129874068),(1934,3468379729814993813526),(1935,131957436039345),(1938,1040435979809603750),(1939,139104932913353),(1941,125359158239381),(1942,589329584920792349826102902918),(1944,2596428236965589632699067529551886),(1946,1842018980395655174),(1947,3468379729814993911815),(1948,123709689569481),(1950,3468379733113595944982),(1954,135803981824147),(1955,4722929499899450269741),(1956,4722803383715915620369),(1958,1031444175731146949),(1959,136127403299347969266239420352513815232516),(1960,38690238328048516579344429),(1961,3210102794784923336711),(1963,1107986125593895081),(1965,1098994319703179412),(1966,51683154124822),(1969,15089760920264280948740),(1972,140754200223925),(1973,3099179116718851145732),(1974,563003285574426644),(1976,117111478722729),(1978,125906632220841),(1980,51682885427219),(1982,92918800089223),(1983,8560081978854747472005),(1984,1121530461124223145),(1985,3726512549656988655657),(1986,140752589652175),(1987,140754468339879),(1988,11342610565),(1991,617050328923709508),(1992,1121499673456427141),(1993,132506252427473),(1994,1613957),(1996,4612231007314922176541),(1997,4612231007314922668064),(1998,70126110207819738898407560),(1999,1035953266741813289),(2000,4464566959640202780692),(2002,1837521980522930254),(2006,3726494533608875991045),(2008,140213118500505720377502005716250228138002),(2010,1153060606586691772),(2011,274752016621166630),(2013,92918531563652),(2014,4058752127208774099017),(2016,138554572284025),(2017,54432000286740),(2018,1085491219550249117),(2019,140745004990492),(2022,136355549028449),(2023,954862087519248519),(2024,2324564502004818493469),(2026,2068961777548874065597864459100166),(2028,391843957598109715),(2034,4464503913093844607007),(2035,14429888659),(2036,9933308036),(2037,4722803382616403976209),(2039,117658348167263),(2040,1135039056150732897),(2041,87421107634308),(2042,138547123134561),(2043,128104447385748),(2044,1080973868241920017),(2045,4722929486155689402448),(2047,4722875446807511818279),(2049,688320656035441644330211852306),(2053,123709689569425),(2055,1022438075987951764),(2056,576514084926234656),(2058,1121530463003271337),(2060,30829305680793252013326340),(2062,1008928926910234782),(2065,9298059812248247607377),(2067,2656412220204165152772),(2069,38689795687281932074819632),(2070,139103053660317),(2076,3726494533608876089364),(2081,2028389530096798342708507990704134),(2082,8707908163811694452869),(2087,1783478785128718412),(2092,120960574890117),(2093,8117526773515532419205),(2096,963883583378350217),(2097,31435797804513967284232200),(2099,14295728309),(2102,1108003718115508390),(2103,1204360),(2104,3800308533151081603113),(2105,136904567349449),(2107,31435871591491361634066440),(2109,14295302277),(2112,604186074354943536044875022504),(2113,671102868958666805),(2114,86321730224261),(2118,15100870713),(2119,118211795378312),(2120,14429905032),(2126,118208171507848),(2128,31131795439656287464644612),(2130,31435281412775142526058503),(2132,576529479028662357),(2133,118210252169382),(2136,1035941177416278183),(2137,4612194981816908029993),(2139,14295474326),(2141,10067517575),(2142,1035941177416278159),(2149,9335178535360133824669),(2152,576529479028400181),(2154,4722875450107657584685),(2156,4501284810151336255514),(2157,4722803378768113672224),(2159,851262251309916213),(2161,87421107708039),(2166,38689795660247137889157167),(2168,468430991934283783),(2169,117108055801989),(2172,38689795660247137754939437),(2173,74357129229057799958372487),(2176,30226798351064124178899015),(2178,4722875446808518713392),(2183,4722929483405769351228),(2189,576529477887762492),(2198,6161829570946303131689),(2202,2066274051777483743252),(2211,8892371098750475092164),(2215,4722875449008145948743),(2216,8744333213820017827911),(2217,59849059699060278362177552),(2248,31434322064983672003805220),(2256,31435023117832311015792677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29ea075c5bf0fd1 0x436a0bfc7af0f3e 0x2ef41ba418389fa 0xd6e6aa8264833b) (w 0xdd61c5838906d1 0x1ecc32986c9149d 0x107e09383528717 0x205c3878c7b1885)) (q (w 0x47476744858f42 0x5d402986428a27 0x14560aa889b182a 0x142c0f486070c79) (w 0xb2c169868a8a37 0x11dc0d184748a3b 0xda463483468c37 0x185444646238642))) (q (q (w 0x191c25a86488c87 0x1b9629e88908d17 0x42123e9c6bb20c5 0x118c4534859810e) (w 0x223655a8ef888c7 0x16b2322c6451b8d 0x39ca2ebc18b0bae 0x2d52457c5490ba6)) (q (w 0x2247bf48cb866e 0x26ae1098288933b 0x228a4d7cc931631 0x229c6e784990012) (w 0x2f9c17d48a78ca6 0x26e6367846685f7 0x281e4ef879517c5 0xe0457b8d231499)))) (q (q (q (w 0x281e3d58a06949f 0xcbc0938117186d 0xa243ab8e9494b7 0x1d5e37488f31ba6) (w 0x1ba43ab845711e5 0x298e3bf8f5a8eaf 0x156c29f854107e1 0x56477d4a6d8abe)) (q (w 0x29de1978abe94eb 0x18e2544c029001d 0x12bc6794a919fde 0x2a6e208855f1122) (w 0x351a54fcb7319e5 0x2a7a2dbc5b70b92 0x172635d87711bce 0x5da506c6db1419))) (q (q (w 0x7a431f4a9f824a 0x2a8e8378b769543 0x1cb6396822d0d0d 0x3722217c42f0ad1) (w 0x18245384aa58112 0x2aae3cd9014954f 0xa1415580330449 0x1bac7ce8ae3050e)) (q (w 0xaae3d38bb28067 0x393a557c09b16dd 0x13d431e4ab38f42 0x2afe2078496956b) (w 0x1f922e6c5cd0fd9 0x2b162e18635094e 0x9b24d5c0891355 0x234a563c0170042))))) (q (q (q (q (w 0x10e417f48d38e02 0x42f217fcb491122 0x31345a044e989d2 0x14d426f80be9123) (w 0x1dc06e80d70972 0x45c75640bf8162 0x12e405345358666 0xa4c1818ce901ba)) (q (w 0x16ac5e88ba8814f 0xc0e18b83c90f4a 0x292c24584b70bc9 0x8a41ad44b98dc6) (w 0x211e42387f886b7 0x32ca55ccab92119 0x2b9e0858ae58766 0x267a574cb41133d))) (q (q (w 0x12a45924aeb9eea 0x191c40086488953 0xfc500480184e2 0x24bc484849e95e7) (w 0x24be2e089cc9213 0x2f2a2edc5db1701 0x3a0d7c1af1c4e 0x1be449549cd9376)) (q (w 0x2c162ef842e95eb 0xc9a58cc1591375 0xcbc78243278652 0x2c962df863e9647) (w 0x2cae4fe88431381 0xce22f803302ed 0x3932597c07f1c69 0xc0c2034b479c76)))) (q (q (q (w 0xc8481c43038792 0x2d562df855a8793 0x34ca5adc3ed0abd 0xdac0a18cdb06b6) (w 0x1a8c06a90710e0a 0x35619081fb0462 0x352351c77d1d65 0x18542eb40d587ce)) (q (w 0x18561d58d3a8baf 0xda41ba82cb1531 0x12ac6f54b5d86d6 0xa843f6865f16c3) (w 0x1db408685591ea2 0xe042df80eb16d6 0x264c2b44b638642 0x39224c9c5af0fc6))) (q (q (w 0x12ac010865f0076 0x2ce42af800f0a82 0x4540908a4d16aa 0x37aa08ac5bf01fe) (w 0x2ce42af80210cbe 0x1cf40074121949a 0x8da39ecee308ae 0xe0416d836b0596)) (q (w 0x177c53042378642 0x3f9c53a800e94c3 0x3a1c5cd4b699c02 0x19ac1ce4b6f8f56) (w 0x45c0a78e9e96e7 0x3b8c2a7892296f3 0x3c5c60a800f066e 0x183a491c15b14ea)))))) (q (q (q (q (q (w 0x183e34d8c2113b2 0x13b60ef84ed03b5 0x17e02f8051090d 0x26ac552899d0e4d) (w 0x7c418b86e91cea 0x10624cec52d1042 0x1edc6c98373135e 0x1bc45d14419977a)) (q (w 0x1b3c22b8dd28de3 0x165c13785fa9357 0x2ac424c849d0c2e 0x2084615426f8e82) (w 0xaec13787648b2f 0x7c45de83e907ea 0x9be3db852d1042 0x10121fac3050e51))) (q (q (w 0x208413783f51042 0x1edc378850d0f6e 0x20844ce852d1356 0xfd4137859687eb) (w 0x9be29689ab0a1a 0x21c77c89b90d01 0x9bc21284990012 0x9c3678ef887eb)) (q (w 0x174c82d856908ce 0x10a4004852d093e 0x165e2299146884b 0x165c00481b10721) (w 0x10a476f8429084a 0x168432541b18a5a 0x14342fd44258c92 0x14b441082970c96)))) (q (q (q (w 0x15c4e7429783e2 0xa5a2fdc9dd0b2f 0x27f413783f50362 0x14402783728363) (w 0x3bf456788d8809f 0x9be0d889fd052e 0x1abc38c86cf1639 0x143420c82930622)) (q (w 0x1264296882103e2 0x1d0417a429789ce 0x208418b80c90f32 0x18941c840c98932) (w 0x94a17ac49b0932 0xdcc0078311183e 0x208477e81ef080a 0x2b0c17a83eb0192))) (q (q (w 0x27f40d8826f052e 0xecc42440c99382 0x2f7418883fc8363 0x94a0f7c3eb02a6) (w 0x3c74f826f9dc6 0x265c21b42979452 0x251414b8ddd00be 0xcbc3db815b06f2)) (q (w 0x85610a841e80bf 0x17c22c851703a5 0x56c1bc8945052e 0x255202fc32f0f6e) (w 0x3a14bc5bf0b8e 0x1c1c447426f84de 0x134c39989171152 0x1dac3e386870d12))))) (q (q (q (q (w 0x171c3f687e91a7a 0x28044b289f7100e 0xb04617823f1c3a 0xcbc1138b41177a) (w 0xf141e383a713d2 0xfd6745897685eb 0xdcc3db89dd02a6 0x2ef40ce88070b8e)) (q (w 0xf1417a8a0112ca 0x6764f4832f078e 0xbd63468a5918dd 0xfac197896100bd) (w 0x17e5de82150d1a 0x273c00187ab1651 0x395c34b8e1c8833 0x3c463746258d36))) (q (q (w 0x3c617a862502f2 0x1edc02f815b06f5 0x1064078800113ba 0x27f406489c1033a) (w 0x205c181405f933e 0x17e4fe899f00be 0x27f2078c13313b9 0x9c00741799c16)) (q (w 0x9446c588a6804f 0x12b43308bd51bc6 0x1b1c329879b0f5a 0x42020cecd491036) (w 0x2423142518e4a 0x2bc415b821d0932 0x1e6c3d68e5f06fa 0x94217ac6c70ca6)))) (q (q (q (w 0x1a42128d081097a 0x1df42b78c890cfe 0x1f2c12386d50f5a 0x3fc4c9437b9366) (w 0x10660fd8cf1124a 0x236a231c6010c71 0x1a8c5ed44ad903e 0x18965df899e8adf)) (q (w 0x2eda0b1c1631375 0x1b944e046618f5a 0x2fa4490831c8cff 0x24c4208891a863b) (w 0x30ba340c953129a 0x1ef418e8bbd0f02 0x1a043d6881f1242 0x5c40a6800f0106))) (q (q (w 0x42c0c281771b1a 0x31d44cf867f01fe 0x26cc330837b139e 0x1bc3e94185895a) (w 0x1e0460889dc863b 0x207c3de87c30efe 0xdec4d987ad030a 0x2e5a0c2cc1913e2)) (q (w 0x16bc4b8466183f6 0x6144fe467f8cc2 0x1a061f48c2e830b 0xd72273c4e71399) (w 0x2f6c3be86d308ae 0x1b9c57189c886bb 0x93c55446878f5a 0x1a1c60a84e7001e))))))) (q (q (q (q (q (q (w 0x93e4d9815b1366 0x139e4e080bd1401 0xcbc46186811681 0x15405d89ce8d0f) (w 0x36340a68a088d1b 0x49434bc17102ee 0x2c243b8855c8d47 0x1b3e20c8ce48d5f)) (q (w 0x387c1b946e58df2 0x1b9e0a988cb182a 0x30641bd868d1401 0x25943518c128d1b) (w 0x18d42e386f90ea6 0x1b9a378c8090a0a 0x1bc43038fef07c6 0x1a3405e89cf167e))) (q (q (w 0x30644fe824f1382 0x27c412789dd1366 0x3c9c500468d9832 0x93e12789dc8dcf) (w 0x42c378c0ad12c9 0x93c29e85bf0ab6 0x1a3422f89cf0d1a 0xdec4c5868d0dce)) (q (w 0xdc43438b46849f 0x93c4cf832f0f3e 0x93e4d9837b1832 0x27a21bdc6f915f5) (w 0x22320c2c24f030a 0x306c0c2424f8a5a 0x1a3620886ae8d0f 0x6160c2881d0d0d)))) (q (q (q (w 0x1f0c4f880bd1715 0x1b5402a8a011832 0xca343ca651382 0x21fc4f4808f1832) (w 0x1b545ca89dd0d0e 0x2f45cc40338f5a 0x1b3436989fd1382 0x30643df87bd13e2)) (q (w 0x277402a8a010f5a 0x30644f846878f3e 0x61419090390d5f 0x1547b68a008dab) (w 0x300c36a899e8dcf 0xd7c019898b0d0e 0x94417a46d5830a 0xd7c0ce88f70526))) (q (q (w 0x1b1c329879b030a 0x7860f081b4833b 0x94621984171145 0x1ddc58787c71c51) (w 0x413c02a8a010a7a 0x3cd433e88e30942 0xc841668839162e 0x267c05489c10daa)) (q (w 0x6144ee853d0d0e 0x2dd400482508527 0x14943cd82930d8e 0x270458b89f10ca6) (w 0x14f402a85510f5a 0x614343835f0066 0x38ba128c9dd0152 0x1ad469742938f5a))))) (q (q (q (q (w 0x7ec500876913fa 0x154128829313e2 0x267c019898b13ba 0xd6c44942518d0e) (w 0x61419085a5120e 0x27c441c86bb03f6 0x12b44e0819d059a 0x300c36a825113d2)) (q (w 0xcc4c58687133e 0x277402a8a010a7a 0xce2a8818506be 0x10440fd87690655) (w 0x67635789c10d76 0x674128c66f1401 0x139c357419d8066 0x262c2b8887f13d2))) (q (q (w 0x1da44fe419d833a 0x1e7c428419d833a 0x267c5df80328527 0x2f451f42cd833a) (w 0x306436689f113fa 0x267c0198f690d26 0x270416689e9033a 0x1df44ca8756833b)) (q (w 0x23c5218caf06ba 0x15440c2835f10a2 0xcc0ce82930da6 0x6740c2835f0ade) (w 0x1eb40ce8e2f0066 0xcc22f89ce8067 0x1e74531856a833b 0xb363008f5c8527)))) (q (q (q (w 0x280435786c115e9 0x1eb470b819d1382 0x267c537829285eb 0xcc00189cf05ea) (w 0x262a149c40913fa 0x273c3d6829311d6 0x1b3456b42938066 0xcc4e787ad0526)) (q (w 0xbd637c88668527 0x1ee44f886b3148a 0x16bc204819d1382 0x200c3b489fd0526) (w 0x1e743d687bd1832 0x2ed2149c033139e 0xcae01989cf0f5a 0x151c08c81290569))) (q (q (w 0xcc4e78293074a 0x262c1f386ce856b 0xd7650089fd0df2 0x267c5378a631739) (w 0xc4e7881d06ba 0x2ec4c586bb1006 0x273c3ce818510a2 0xdf44f8819d1382)) (q (w 0xcac01980030526 0x10ba019c2b513ba 0x16020c2c49f0dc2 0x4420cec1450886) (w 0x16cc31a4293800a 0xd9c0238834856b 0x199a195c32106d2 0x1be417a88330aaa)))))) (q (q (q (q (q (w 0xc9c1b642f58d66 0x2c04325432786d2 0x38fc007435d8bc2 0xdf62808dde86db) (w 0xc841ad897b0481 0x2dbc4cf424183f6 0x9ce1d88272874b 0xdf61be814f1bbd)) (q (w 0xe64007804d03b5 0x55460a8a531fce 0x105e0aa8d388733 0x58c60a8acd02e1) (w 0x3fa20b1c54702aa 0x48c1e38fe71876 0x20441bd442f957a 0x30fa1bdc6f91b0e))) (q (q (w 0x3ab44cf445f952a 0x38dc7118be0895b 0x15405d89c489cf 0x15be79c8dd28a4b) (w 0xad22b8cff91285 0x16d431c42b58c02 0x207444e45b58c02 0xec426a87e68ccf)) (q (w 0x1a1e3ed89c089ab 0x2ba289c5e30a25 0x1e6c37740af8a7a 0x1abe01987c30f7a) (w 0x2e5446b80090cd9 0xcc15787871432 0xabe76a84270dbe 0x19b602a8bab1401)))) (q (q (q (w 0x159a1e3c3c7133d 0x227c23346b39e9a 0x1ad624d8caa88cf 0x1b0610b83c506a9) (w 0x39aa363cd61133d 0x176435a469d8d3a 0x1b3671c8a6c8d6b 0x20ac821870311c1)) (q (w 0x1f1c08081071ea6 0x1fa465987ed0eda 0x1b3e19083b31ea2 0x13e627c86050c69) (w 0x171c0f386071f35 0x1fa42658b8e8da7 0x5c236ac3b30d9e 0x2644679470782aa))) (q (q (w 0x1ca62838aa08e33 0x2b2a26dc43d09b5 0x72416d4741824a 0x354c8764757907a) (w 0x1e7e675899e8ed3 0x10023d6c451082d 0x157a3dec40517fa 0xf2c05247bf8cbe)) (q (w 0x126e24d85db1426 0x15ba228c4511dd5 0x21844c4456f9786 0x3b621380ec8bb7) (w 0x267a3e5c6051569 0x32944cf41238246 0xcce199899e8fa7 0x2c123edc77b18f5))))) (q (q (q (q (w 0x13fc23c47e78252 0x419c4cf44a98952 0x5646c844ff8766 0x206e52f82d69023) (w 0x267a104c209133d 0xd644cf435586aa 0xd5e1ab899e86b3 0x267a1ddc3bb133d)) (q (w 0x4ac4cf43c5878a 0xd4e1a9899e8257 0x267a09ac33b0269 0x49c4cf4117822e) (w 0x1e963d2899e824f 0x267a3d5c7ab133d 0x83c4cf47a98f52 0xcbe197899e841f))) (q (q (w 0x267a1ebc33b07ad 0xcc44cf434f869e 0x846108899e8663 0x267a10bc217133d) (w 0xcec10e421b8436 0x89619d8224843b 0x267a1e9c3d3133d 0x2adc4cf4833957a)) (q (w 0x2146594899e906b 0x267a433cafd133d 0x2e744cf487f9876 0x223e5f1899e911b) (w 0x267a299c533133d 0x315c4cf489d98a6 0x228e19d8c92913f 0x267a453ccf7133d)))) (q (q (q (w 0x32d44cf48a99942 0x235e5e7899e9187 0x267a46ccd93133d 0x31cc4cf48db9ace) (w 0x23de519899e91d7 0x267a175c2eb133d 0x38044cf4917990a 0x2486765899e9237)) (q (w 0x267a4a2cf91133d 0x39fc4cf49559d0e 0x264e766899e9313 0x267a4cacf69133d) (w 0x3c144cf499d9452 0x26e6776899e935f 0x267a4e6cf1b133d 0x3f9c4cf4a09950e))) (q (q (w 0x28ce711899e9453 0x267a51fcdc3133d 0xcec7e7411f823e 0x29167b8899e9487) (w 0x267a52ccd2b133d 0x33bc4cf4a659afa 0x10e021899e950f 0x267a13bc277133d)) (q (w 0x2744cf4aa19c06 0x4b6096899e813b 0x267a425c84b133d 0x46c4cf4a319462) (w 0xf061e0899e8237 0x267a4b0c961133d 0xcec0694aa59c96 0x1a4e349899e81a7)))))))) (q (q (q (q (q (q (q (w 0x267a558ce4d133d 0xcec19c42c7858e 0x218e431899e8673 0x267a4ecc9d9133d) (w 0x29dc4cf417f82fe 0x298e531899e94ef 0x267a20fc41f133d 0x296c4cf4ab59982)) (q (w 0x281e503899e94b7 0x267a55bcb23133d 0xc0c4cf4abd96d2 0x183e307899e8607) (w 0x267a448c891133d 0x2d1c4cf4215842a 0x14d629a899e9597 0x267a56bcb79133d))) (q (q (w 0x10bc4cf43998732 0x139e273899e885f 0x3b2360c6c1133d 0xcc4e340ed8676) (w 0xecc1a2433b9396 0x19c433a87a903e6 0x3160ec80c4933f 0x9b20ecc3211719)) (q (w 0x12324e3c6bf05f2 0x14b44108a67141a 0x28365218d8c891b 0x20c20d8c5cb0361) (w 0x1d2444b8477087e 0x1fa43f687c90e76 0xf6c1ee88968e93 0x1c418885f0292)))) (q (q (q (w 0x299e63687d09487 0x23b608688ed0699 0xff41bb878111c9 0x194c3da8ce30796) (w 0x89c2e286748797 0x1bdc3a884770efa 0x18ac135840903e6 0x303c4e38cd90a12)) (q (w 0x1d0c3dc82f900de 0x142612b86bd08d2 0x195a2e2c5cb1091 0x1b3a32bc8191d82) (w 0x1b3e2e388070702 0x1b3c30286d50c69 0x1b3e1c088070b8e 0x1aca0c9c5a30325))) (q (q (w 0x1cf236ac5470f4e 0x20c239ec4571dbe 0x2dc2472c3651a2e 0x376c7304ae38252) (w 0x41645664afb88b2 0x29543bc8afb14c2 0x108629084210a8e 0x464007815914ad)) (q (w 0x15a2290c42120b2 0x15ac3bc8909147a 0x242621085470a42 0x184c77a80f70b59) (w 0x1dec2ba8909093e 0x1084290856b0ef2 0x53c2c740f78a8e 0x3dc2ef85d3093e))))) (q (q (q (q (w 0x121c6da80268843 0x10a428040278aca 0x185c16c80270ada 0x127c79c8dc70b1e) (w 0x3dc2ef85d30a8e 0x2a3c29240278842 0x25fc6548223136a 0x270a07bc9cb10ca)) (q (w 0x373207bc0f700c2 0x88e107800f08b2 0xb661d983850541 0x1086190838106d5) (w 0x14063bc878906b1 0x48659c8d090241 0x290a281c1eb0a05 0x15041b583671322))) (q (q (w 0x4fc1b545218eea 0x13745f94525845e 0x5ba28ac5151136 0x15d603f856582b2) (w 0x6022c7c8170f79 0x1c2205bc0b7205a 0x14046004181895e 0x1a9c32782ee895f)) (q (w 0xf4c091835685df 0xa436f809087a7 0x5dc6c684af11ae 0x30043c487c317ee) (w 0x14863b885208a03 0xdcc62e8ded03c5 0x1a6c144477b82a6 0xb3c1698b028f13)))) (q (q (q (w 0xbc43a882d38702 0xccc1ab47bd8d7e 0x43440fd818091af 0x1fa20c0c28d120e) (w 0x49475149098b8e 0x19e415e803892ff 0xc33c40398432 0x1e4401c85510e4a)) (q (w 0xfc4ee40398f4e 0xe415ec9ff0433 0x1154567800f0a8e 0x1b7c36d8499090e) (w 0x109c76a8a19091e 0x123c24386c9110a 0x3b5450c8547084e 0x221636f89fe8073))) (q (q (w 0x3b22fcc4b50bf1 0xe479c85f9110a 0x12dc39249918a92 0x44c525820d1b62) (w 0x15243c884270f4e 0xabc4ff41138072 0x44c2a38991024a 0x158450c81768227)) (q (w 0x1dcc39645619daa 0xecc89a8347175e 0x26044f089e312b2 0x1cb45a64981987a) (w 0xd1c0fa81f90ee6 0xbc4022472d869a 0x1f8c481887a808b 0x24c425081308ee7)))))) (q (q (q (q (q (w 0x1d4c15a82f914e2 0x255c50280450ee6 0x1cb41d983ab0762 0x4c640384f30a76) (w 0x1cb61d985c716d5 0x25744a6813112bd 0x30f44c088070e5a 0x1b6c364803b1402)) (q (w 0x21cc00780ff0d36 0x158482c8ec901da 0xe479c8547084e 0x3b60898ed50a92) (w 0x1e4421387a70971 0xe476a8a190a92 0x122c40685e48227 0x1b7c15e41318f22))) (q (q (w 0x151c21380ed0262 0x3b542a480391432 0x10c2fc40ed8226 0xabc4ff89dd007e) (w 0x44c07689210256 0x15242a380391e72 0x8643a240398f2a 0x276a076c4b50a72)) (q (w 0x44e4e889570e5a 0xbe402287730ea5 0x257c49884f90a16 0x1cb41d5895d129a) (w 0x142c7f5413196d6 0x27ec4a38963055f 0x279a098cc3d0262 0x44c09882bd9302)))) (q (q (q (w 0x3b424384551b7e 0x3b661e803b0b5e 0x22bc2ef8f391169 0x3c03f8e73084e) (w 0x1e9c01c85b91daa 0xbe628c8d1e8263 0xb624380590059 0x25344af8045124d)) (q (w 0x1cb41d583b112ba 0x5440ee405996d6 0x168c303805912ea 0x17e431f86350b42) (w 0x44c15e802d09e6 0x3b406382f91b7e 0x1fc01d85af01fe 0x1b2475f402d987a))) (q (q (w 0x36fc2d085f880b3 0x11642288589090e 0xaf2076c07f02b2 0xb44ee803f1fe2) (w 0x3b401d80ff09e2 0x17456a8538805b 0x122c3a284b500bb 0xb43718071034a)) (q (w 0x1fc02c8ea3111a 0x16e476a800f0262 0xe44bf8e730f4e 0x137402e402d884e) (w 0x16e476a800f0262 0xe473984b50f4e 0x174442848a80bb 0x3b54007802d00fe))))) (q (q (q (q (w 0x109c01c87a70b72 0x174442848e80bb 0x3b54007807f005a 0xe43d385b9084e) (w 0x1766fe848e805b 0x1c64ff88430059 0x18fa076c4671265 0x11644f480ed1fea)) (q (w 0x122c2d085a30bb2 0x25fc03f849f00b2 0x39cc25a84f30b5e 0x17428b85310a5a) (w 0x3b543d385b90db6 0x109c01c8071005a 0x3b5401c85b9001e 0x3fd44f4402d8f4e))) (q (q (w 0x1662a4849e8073 0x13fa02ec07b05f1 0x1041ea4071874e 0x29c447d8d9a8083) (w 0x3b62828ffa80f7 0x371a089c0770ac9 0x29b2098c47f098e 0x57c2c841a58076)) (q (w 0xb6a0eec7b70a9e 0x3d4215ecb03008e 0x12ec0f042f98ede 0x29b20f0c5f70e7e) (w 0x141414d44279072 0x11e426586b68537 0x11fe3618d1688cf 0x3e1440a86b5093d)))) (q (q (q (w 0x273c2f087a3005a 0x1844ee8bed00aa 0x8ac1ff448f9032 0x131e40c85a68973) (w 0x18da265c0610bf5 0x131e26384dd80c2 0x3de02a80f70675 0x1e343e78f4d01a5)) (q (w 0x1c3c77f884d0f16 0x27743ec80f70176 0x17ca069c4c7091e 0x1840698865102a) (w 0x195a069c8150996 0x20643d187fb0f9e 0x18431787d9139e 0x4645d640f7898e))) (q (q (w 0x266c02c8cff190e 0x192c5718edd0a6e 0xf3c64784dd06ba 0x34c3ec80f7077e) (w 0x1662478819098e 0x1843178a6f1541 0x83c1a9405980b2 0x3de2a2836e81a7)) (q (w 0x65a19dc3db1449 0x35e0dd80d70162 0x1ee409d87790a11 0x28e44fc413b84ae) (w 0x1a842dd41979276 0x11cc00980408377 0x16fc59c404188f2 0x123e6e089a286bb))))))) (q (q (q (q (q (q (w 0x131e14b892f12c5 0x6f2265cb591345 0x30c0ed41e183c2 0x116473040c389da) (w 0x23ac47b800f1576 0x151c522802d154a 0x1eac64b8db288b3 0x277422c85470256)) (q (w 0xeec0c9899288b3 0x1eac4aa800f078e 0x4ac38380811412 0x13760958d8c8327) (w 0x13740c9843108b1 0x33c222cc9dd0102 0x262a278c6f9100a 0x29f47e042898512))) (q (q (w 0xda43f683d91006 0xda63f5876f1366 0xc7c3ba85331a7d 0x156423385c889ff) (w 0x119e3618cbd13e2 0x149423387a90cf1 0x25dc1b486f709fe 0xda6628889f1366)) (q (w 0x4234550862513fe 0xe9c01580631316 0xa443f83bb078e 0x1c1c09b89cf1382) (w 0x38340b881771402 0x27a47c48aa11236 0x13fe22c89dd024e 0x18ca28bca29001d)))) (q (q (q (w 0x17c41ab4519902e 0x13fc28b45338f4a 0x12dc24344ff93ba 0x1e4c1ab44b7897a) (w 0x7cc1aa44bd8efa 0xe0c136877f0f2a 0x18c03e898b1376 0x3e4c630453782b2)) (q (w 0x17144018fc108ce 0x273c4c580630b96 0x27fc07f89c112ca 0x119e31283a715d2) (w 0x27da29cc62513fd 0x262c0318d6b0a6e 0x318c56c453780fa 0x14dc4d94549964e))) (q (q (w 0x208420382ed0a92 0x119c4c5805317be 0x36d43098617093e 0x5d40ab812300fa) (w 0x29d45008d8d02b2 0x152629c803b00c2 0x8f44d98c130a6d 0x127c23385390a92)) (q (w 0x1f430b86131316 0x55c6da812300ee 0x29d45008d8d02ea 0x5644f4862500c2) (w 0x277422c84ff0076 0x18d40668948847b 0x363409182971f36 0x116640384dd00ee))))) (q (q (q (q (w 0x33400780831291 0x3364038f9b0c6a 0x334233c5bf139d 0x13fe5038192819b) (w 0x3365148459019a 0x4dc4e783691381 0x1c1c1d383c70776 0xa443f802b182a)) (q (w 0x36d427f800f024e 0x1f5451480cd0bfe 0x3361c1835f00c6 0x27044a482c312c9) (w 0x21fc04183c706d3 0x350c084874888b3 0x2ba469e85c50582 0x10c1ab8965074e))) (q (q (w 0x29946ab89f10f52 0x270407083330b7e 0x13fe403800f139e 0x145a066c0cd1315) (w 0x2774066808700fe 0x3b8c4fb40cd847a 0x145e043807f001e 0x37fc0fe88491389)) (q (w 0x1fb43e482a506ca 0xf1c3d482970fd2 0x64c1a98359074e 0x2c07081170666) (w 0x3c0f988070706 0x48c1e3835283fb 0x7f229cc3690a6f 0x145c22c853900ee)))) (q (q (q (w 0x9b41358d6b03e6 0x18c11e89dd019a 0x10ca066c98b0706 0x19dc388802b0326) (w 0x194c3d98a951766 0x1a6c5938ad90f52 0x3a015c6bf13fa 0xccc1ac41fd9dc6)) (q (w 0x260c00787a9022e 0xac043807f03fa 0x7f470e402b9316 0xd66015802900fe) (w 0xccc2a783a11325 0x194c3d98a95001e 0xd645938ad90f52 0x33434d802b0052))) (q (q (w 0xae3ea898b13ba 0x1afc361805f1341 0x7cc27f8266819b 0x3a133c0cd0e16) (w 0x2440638267022e 0x89c1e2887f12c2 0x29dc46c8bbd07d2 0x262c4d9832f02b6)) (q (w 0x29dc4d9426780c6 0x146133815900a2 0x29dc46c83e904dd 0x21c03f89b302b6) (w 0x8f44ee802b00a2 0x1461e282148057 0x8564ee891b1575 0x29fc2c485ff1f35)))))) (q (q (q (q (q (w 0x49c0958117052e 0x85456a81731266 0x8f44ee883314a6 0x13d46cc42158056) (w 0x2704133c0ed1662 0x129c154855b0a7e 0x21242ff86351672 0x99a137c0ff100e)) (q (w 0x29ba133c635094e 0x4ac14b821504de 0x2d52137c23d0246 0x1edc52d85910a76) (w 0x3cc21acc15901fe 0x135c1f683df05e2 0x22f444b81e709b2 0x1f9431f8635121a))) (q (q (w 0x13d441280071062 0x29b4209876d0a82 0xeb42af855b1662 0x25444038849076a) (w 0x3fc4ee803b06b2 0x8f4091812b052e 0x3344ce83591342 0x243a066c23d13ba)) (q (w 0x182442f814906ea 0x104c1338a6d000e 0x14fc2af803b1382 0x3c154855b0a82) (w 0x2ce42ad876d0fd2 0x33411e88070706 0xa5c08b812701fe 0x29bc11e81230256)))) (q (q (q (w 0x1e10a898b04de 0x5b2066cb510ae1 0x1c0bb414982b6 0x170449840078056) (w 0x270420888a715de 0x28042f8898b13e2 0x3faa015c23d000e 0x8564a989390b82)) (q (w 0x187c43f90fb0121 0x6d410f8155213a 0x2a1c3ca8ca3205a 0x46c1e9884b1462) (w 0x27741e0802b0246 0x1c50085f10f4a 0x6f438d80a48057 0x17fc31a85af0ffe))) (q (q (w 0x5640b680530b22 0x85c40180cd001e 0x146416387950436 0xf4c4258a310c66) (w 0x17c43d281230236 0x24c4284895e8237 0x18d426585c10706 0x5b402985910bfe)) (q (w 0xccc10d800f02b2 0xd4c1a082150f2a 0x15442f888db0a66 0x3343dc8fcd0236) (w 0x99e5de88d880a7 0x25440378383138d 0x18fa137c93112be 0x85413785c1035a))))) (q (q (q (q (w 0x3f340f9821704ce 0x1bca0d6c0cd0f72 0xd5401a87951376 0x3c0ac81ad113a) (w 0x1e944c58127022e 0xac08d85510be2 0x1ee44ee80071402 0xac4c58053047a)) (q (w 0x277411e80071402 0xd640b83028057 0xae0038a010056 0x18fa029cb6d1af5) (w 0x14ca029c05304be 0x107a08dc1170666 0x17c41b681ad8436 0x27740038a010236))) (q (q (w 0x339c56542158056 0xcbc428879f1946 0xfcc05980a6842f 0x29e0048077017e) (w 0xbc059cce90531 0x3c43f8051083e 0x33fc1fe8217014e 0x189c4ee82150782)) (q (w 0x46c2f887a5047a 0x1c500802b006a 0xbc05983fc814f 0x3c67f887f00a2) (w 0xf4c42581130662 0x277401580a70246 0x280408d85f10f4a 0x13741d2402b800e)))) (q (q (q (w 0x17c44e780a78256 0x2ce0038a0113ba 0x2c9c60e85db15b1 0x2cc55e802b0d36) (w 0x17c405387a51316 0x1e4ee80071402 0x88a015c0cd0c7d 0x23c3748a9d04ee)) (q (w 0x2ac4e740a795ae 0xa5c055cb4313e2 0x2a7429b83a70dba 0x584093820f01a6) (w 0x28fc4f840b3900e 0xa5c403812b939e 0x2a7436e82159382 0x1c0b089dd014e))) (q (q (w 0x84410a4217847a 0x27740b080a7042e 0x5b210bc23d000e 0x2cc10b81231576) (w 0x1c11e8161014e 0xd450040b393ba 0x29c10a40b38166 0x85608b88c302c2)) (q (w 0x316c39384c50379 0xb9c31f84f30ec6 0xff4104827d0532 0x8541e38537031a) (w 0x3c08b89931186 0x2cc042807d062e 0x189c01c89dd000e 0x4b210bca01047a))))))))) (q (q (q (q (q (q (q (q (w 0x854007412d8246 0x4b6042807d025a 0xbcc4a481e912dd 0x22cc4f589c1139e) (w 0x12f40f9820904fa 0xf1c29b818d0682 0x24cc08b89931186 0x280410b812d001e)) (q (w 0x21403e8161014e 0x8f400380b30116 0x2802053c03513ba 0x29c01a80b388ce) (w 0xd611e800702c2 0x48c1e389891371 0x16bc3138823098e 0x276091809c814f))) (q (q (w 0x34c00781591ef9 0x273a096c11b0be2 0x924376421587de 0x3aec10488350502) (w 0x27410a421780fa 0x1ee40b080a70b5e 0x1ee47e6802a813b 0x101a015c1231266)) (q (w 0x3f34015831500a6 0x48c2f887d50f72 0x227407a82be8057 0x3aec10b82090e3a) (w 0x273a029c5f10f4a 0x14c52e8aeb1666 0x3fc093800f0056 0x58408d8abd025a)))) (q (q (q (w 0x4aa015c09d0f72 0x2bac4e087b91f9a 0xac500809d14ba 0xe9c203405382c2) (w 0x5843dc8fcd0156 0x25dc12f8196814f 0x1bfc38082eb1382 0x1fb44fe83690f92)) (q (w 0x189c4118fcd0fd2 0xe9c57482c10f72 0x29c1088537080e 0x189c411809d00a6) (w 0x2af40158a010f72 0x8f44ee8007006a 0xae0bf89fe800f 0x5844e780bd13e1))) (q (q (w 0x8f4003802b1382 0x2402015c9fd13ba 0xac4ff80358f5e 0x27fa015c9dd000e) (w 0x1c0158a010cde 0x1ebc431402b93ba 0x1c4ee802b13fe 0x1e00389fe8057)) (q (w 0x101c200833107ed 0x10e29b804300a7 0x64a04ec11711ad 0x104457740a789ba) (w 0x28cc1b640ab8d76 0x24cc31c40f59452 0x167407d4117898e 0x28d41cc81db1d76))))) (q (q (q (q (w 0x15342ff86c1022e 0x1342408db50f2a 0x1bbc007815902ea 0x29c2178abd1452) (w 0x5cc3ca8480809b 0x1a4c3d78033095a 0x19bc3d7804c814f 0x200c0198bf70d26)) (q (w 0x13607a8995103a 0x16144cb87c1090d 0x161c2d6813081f7 0x1c84651818f01f6) (w 0x1e3c3ca83310dde 0x6b420f887f014e 0x3d40198693128a 0x49c38380510016))) (q (q (w 0x19bc7ca80810bee 0x2064ca881d085e 0x12644cb84650b0d 0x1e4c1a786790e4a) (w 0x20455e888f0dde 0x49c0288f950e0e 0x2fdc40e804d0012 0xcc33789950d26)) (q (w 0x189c4ee802b000e 0x741314007847a 0x60c52086388057 0x1460578202809b) (w 0x5da040c001139d 0x2a1a053cc2d10fe 0xa057c1b5043e 0x3d61a980070406)))) (q (q (q (w 0x259405488091d15 0xc054c9e912ee 0x3d41a9800713fa 0x130c76c80a481eb) (w 0x26e40da802f1946 0x10c4558989052a 0x34c7f4404386a6 0x328c05740a58a6a)) (q (w 0x6b47f440af86a6 0x14d419880a5015e 0x3d40218823095a 0x10c02a80028087) (w 0x27fa021c353000e 0x29600380558b2e 0x2e94110822b07f9 0x3c1ab814d0f52))) (q (q (w 0x5dc0b880291152 0xd4c00385731b1a 0x12b44b080a4815f 0x3c03e817681eb) (w 0x2bc06980f50666 0x5da021c0a70086 0xa057cd8d1512 0x2743d489ff0736)) (q (w 0xa40038d8d001e 0x2074029402986a6 0xa40bb4053895a 0xa6021835300a6) (w 0x14f4029c36f13ed 0x26cc00189770286 0x26cc5458002813b 0x29c003835313d2)))))) (q (q (q (q (q (w 0x29c02f89fe814f 0xa442184690e86 0xcc407a40298086 0x10c01488211156) (w 0x23ac052402986a6 0x2e146c6891b001e 0x10c40f85008087 0x10e5c28177011a)) (q (w 0x140417580330139 0x1c4e0881f095e 0x26bc4e7408d8086 0x15c4ff409d8006) (w 0x15cc454809d014b 0x5c46c6808d000e 0x29400340a789ce 0x281c6c68090814b))) (q (q (w 0x23402a40d382ee 0x10c05380d3000e 0x47c5038fba811b 0x1c40f805502ee) (w 0x12ba053c08d0086 0x273a069cbe51fee 0x9e46418169023e 0x2ba207ac3c50ae6)) (q (w 0x22a404e40fb9da2 0x101451a80070ae6 0x5c407a80fb04fe 0xf140038d8d02ee) (w 0x23405380d3014a 0x24f2021c0290086 0x24cc4b6895903ca 0x1fb427c874e811b)))) (q (q (q (w 0x202431f409d8b8e 0x28042e3850b03d6 0xf1c4b289490be2 0x1afc00040a593d2) (w 0x34e02189e8814f 0x29601480430149 0x273a07ac3f512c9 0x3e644ff40fb8d8e)) (q (w 0x3ee07d896504be 0x3fbc2f88a01078e 0x45e003857305d6 0x27a408b8161139d) (w 0x1c05282eb0152 0xa42f88a01078e 0x22c0bb40a58086 0xbac4f48fef01f6))) (q (q (w 0x28041e380070ae6 0x22e02180290be2 0x27fc01980531655 0x16fc0a18e8b100e) (w 0x26cc4f4896512ee 0x17c450083c70a7a 0x22c05280430052 0x27f2029c2eb000e)) (q (w 0xa41dd83c5150a 0xb44e0408b814a 0x3fbc70d8964814b 0x28041e380070ae6) (w 0x2344f485f10072 0xf1c02180530116 0x1b1a029c9ff0052 0x2a2c4e7408d82c2))))) (q (q (q (q (w 0x14c04689e91366 0x14e02180070116 0x5c44548003135d 0x1c2b985511b1a) (w 0x22c14b80f48117 0x200c2f88a01078e 0x1c069802900a6 0x21410787888117)) (q (w 0x5c44e78a2d0d06 0x14c1fd800702c2 0x267a046c08b0052 0x194c3b784090bd2) (w 0xe0c70e80eb0ab2 0x26cc4b289ff18de 0x14f44c583c7074e 0x1a6c00385f11402))) (q (q (w 0x23401480531006 0x280414b80070e2a 0x273c01483c70be2 0x1d743aa8f2c8153) (w 0x8c41b4889113ee 0xdac47b8a07044e 0xf1c09b8151145a 0x154400189af063e)) (q (w 0x5c42f88a010706 0x26cc046898b0116 0x17c402980431046 0xc44f8a630052) (w 0x22e4ff80a90aa2 0x27f457482c10139 0x1c045881d12ca 0x17c450083c7074e)))) (q (q (q (w 0x27a401480531006 0x2bc43340438086 0x2e00589ff0086 0x2c5588779033d) (w 0x10c1978029078a 0x1f4c48b8ac08017 0x2ef40058a5913fe 0x2e0218029078a)) (q (w 0x1e643bc8ab51585 0xa4574800b1eae 0x17a005c043065e 0x27643a189eb08d2) (w 0x2734040869b0c1e 0x17a014c043000e 0x273c00080a70d86 0x1c00580291316))) (q (q (w 0xe7c55b400b8086 0x19b2005c0430016 0x1c091896501fe 0x2003c00b14de) (w 0x754000400b8d4a 0x1f44c5402993fe 0x262c1f387f08087 0x196c35740538642)) (q (w 0x25944d9867b0f62 0xf8c3bd405f8de2 0x17fc3038fef03ae 0x2b44e08a030d4e) (w 0x14f42b989f71366 0x27f44b2803300be 0x207c4f4805f103a 0x2fc4003405f80be))))))) (q (q (q (q (q (q (w 0x17e02f808b8b96 0x289c0eb827b15a5 0x104c47080a100a6 0x18147f789410816) (w 0x1c50186a70c02 0x2b4a046c53d0ae6 0x1c37380ff1862 0x17c04689c11516)) (q (w 0x23601989f70b7e 0x14f42b98fef1405 0x2d3a053c03313ee 0x2cac4fe80a70cce) (w 0x236003853d011a 0x1a1c6bf80d51315 0x41da053c03313ee 0x25244c583e700de))) (q (q (w 0x2c4c1de827b05da 0x11040458965145e 0x2f9440f869b014e 0xcc00389e913ee) (w 0x39ea02fc08d00be 0x27c42a586f903e6 0x23c53d89f70efe 0xd43d780330dd6)) (q (w 0x2cac4e0805f13ba 0x42cc4f8408b86be 0xcc003907313ee 0x2cac4e0805f13ba) (w 0x41ba045c08b1316 0x26ca046c14f0902 0x277404589c11246 0x38cc4d4408b80be)))) (q (q (q (w 0x41da053c15b02ae 0x1bc35389b30496 0x29e01980a68153 0xd44c58c130151) (w 0x277405e874313e2 0x1c053894913ee 0x11a402f89dd0066 0x2ac4f840a78116)) (q (w 0x27f40c887611316 0x22c02f89dd0f5e 0x2ae1d981d88153 0x29e4a480a70151) (w 0x38cc60a90bb001d 0x389455d40a98066 0x17c4ee89650152 0x2b6053808b08d2))) (q (q (w 0x25a44b7803507cd 0x141459288f503ce 0x56c0aa80bd1012 0x22c23480a913fa) (w 0x17c4ee80a7015a 0x138c0624035800e 0x30540418099141e 0x23414c82b9001e)) (q (w 0x10143bf88a3072e 0xc6c53987c3080e 0x6645068035103a 0xcc00380a7015a) (w 0x27743d787d50aa2 0xbbc4f8403580be 0x1e6c01989f713fa 0x277401a8b9914e6))))) (q (q (q (q (w 0x3572041c08b00be 0x2364fb89f1197a 0x1e6c04181911316 0xcc01a8b9914e6) (w 0x11a402f89dd000e 0x9444ee40358116 0x13b201ac0350406 0xefc08c8a35032a)) (q (w 0x25dc4608171079a 0x127c02981370286 0xd400380031e06 0x1e1c5bf87850f06) (w 0x277405d89851c2e 0x280440987c304a2 0x1fda02fc03313ee 0x229421a408399aa))) (q (q (w 0x1c8c18484b88117 0x8941e140998fea 0x1fe41e683bf191e 0x15b40948acf0132) (w 0x2a0c04185eb0116 0xb84003875b0726 0x204c34782510f72 0x280470b87870f06)) (q (w 0x22c02f89b28117 0x17e50088130d1e 0x2804409868f1365 0x24cc279863a8117) (w 0x115402e8fef090e 0x3d14007807f165e 0x16e45bf89dd0266 0x16bc35a8d21093e)))) (q (q (q (w 0x1e1c421802d0106 0x1ee41708e170f06 0x2804409805f04a2 0x3cac241802480bb) (w 0xb404187c300ba 0x385c3c187871086 0xc8412887b905c2 0x22c118800707ce)) (q (w 0x204c02f8a471316 0x27dc33289e91402 0xd44e740258066 0x20b2012c02500bb) (w 0x494334405f82ae 0x20e3b88d1c80ff 0x262c36c8a8f13e1 0x1f840c887c31366))) (q (q (w 0x27dc59589fd103a 0x22e02e879d0066 0x1f12027c04f001d 0xf8c0a98c171196) (w 0x97a04cc9b312ee 0x2c5431e89490d46 0x141404c81bf0c0e 0x26cc34788031732)) (q (w 0x1fb204cc08b00ba 0x23ca053c3b30b8e 0x2704375808f1da6 0xb404c89c08153) (w 0x1c01290b313e2 0x17401989f70116 0x3c85d8c128133 0x5c4031811904d6)))))) (q (q (q (q (q (w 0x1aa43a18175182a 0x8c400383e70116 0x17401989f70132 0x4dc02940ad9316) (w 0x1c01989f7015a 0x5ea029c98b0132 0x29741c38a710f8e 0x2594007807d0502)) (q (w 0x159c09281290b5e 0x89c1008f450ada 0x379c43586630812 0x1be434e8c450df6) (w 0x2a0c3c389f10c9e 0xc0038025176a 0x22c3538053006a 0x1743ce803313ee))) (q (q (w 0x2644c68b988133 0x25dc0a1803313ee 0xc019835f0152 0x8e201ac053006a) (w 0x11dc15a8fff0ca2 0x311437d840d0882 0x27c44e085050d3a 0x3e0434d88031732)) (q (w 0x26cc785868f1556 0x1e7401989f7004a 0x14c12b808b00ba 0x22e0a3805c804b) (w 0x28b404cc11902e1 0x22c03e8085001e 0x1740298025006a 0x12044ef8aba804b)))) (q (q (q (w 0x2aec0ba40358a8e 0x329c01a907a80a7 0x1e7401289dd14d2 0xd4029803300ba) (w 0x944ee8a69194e 0x96019805d0f3a 0xd68478e3d001d 0x262a012c02513fd)) (q (w 0x15dc2974053850a 0x231421084f70346 0x274c41282730f7a 0xc844bd81f903f6) (w 0x150c2a288050702 0x125423a405d8756 0x225c036801f0952 0x174526835b1ed6))) (q (q (w 0x15142a180490756 0x16944bd86c30eda 0x12640283810642 0x9643bb873b1b75) (w 0x22647ec88df123e 0x7e419089d31126 0x1654880405d83f6 0x32cc3f485d50dfe)) (q (w 0x1f2419d90d106c6 0xe04190897b0756 0x11bc135407d900a 0x1743de822905e2) (w 0x1694361844100fa 0x12440283810642 0x3c7202ec1fb03f2 0xc4415f407d8286))))) (q (q (q (q (w 0x2a600e81cc8117 0x1ffa056c0b103b5 0xaf453640af8fb6 0x2a6c0dd40b18656) (w 0x2f6374898a8177 0x2ae2062c12f0309 0xdfc7c140d39042 0x3d63d0886081ab)) (q (w 0x11207dc37f0791 0xcc47840458d52 0x3ae40380ea8067 0x6ba08bc80b0a35) (w 0xdfc4de411b9622 0x49e2df85b6823f 0x118a095c80716c5 0x205c423412d8b66))) (q (q (w 0x4ce0f38826825f 0x13c2098c47b0261 0x7e44e941478d62 0x45608a812282a3) (w 0x262a091c4190cfd 0xc2c4c541618612 0x5ee186898a82d3 0x262a0bfc20b1315)) (q (w 0xc544c5418585fa 0x64618b898a831f 0x262a0c9c6dd1315 0x1b8c4c541958d96) (w 0x68e368898a833f 0x262a0d6c6d71315 0xc044c541af8632 0x23e047898a836b)))) (q (q (q (w 0x262a042c0851315 0x8fc4c5407980f2 0x736121898a8377 0x262a0ebc2491315) (w 0x8344c541db848e 0x826109898a83cb 0x262a044c0891315 0xa0c4c5420b848a)) (q (w 0x83e140898a841b 0x94a108c2871315 0x95c10e421384ae 0x86e12b86f4842f) (w 0x24210ec2570de5 0x3406b409184ae 0x35e3a1862a801b 0x341209dc7430275))) (q (q (w 0xadc10b421f8b66 0x842110c6770ce2 0x76c34a42238322 0x8f6047848a8473) (w 0x11da11fcbbd146d 0xe5c1eb42438a0e 0xf601e8a42848b 0xbcc5a283431661)) (q (w 0x8e2123c4110b7e 0x201c1ae42398f6a 0x9a46c187588493 0x6ec5e5424b84da) (w 0x5941f5837307fa 0x30a43ba90a484a3 0x21a45204253868a 0xbdc3864257900e)))))))) (q (q (q (q (q (q (q (w 0x99e2698751229e 0x2ef2137c0850f2d 0x9de0298f2502fe 0x2ea13cc7b720d9) (w 0x6d414c40bb887a 0x20246de417b82f6 0xbe0178216836b 0x2e4a13dc381000d)) (q (w 0x3d3c14e870119b2 0x2bdc1ca805506f6 0x41c08083db07ba 0xecc6598fe501fe) (w 0x27f450089c112ee 0xc8440f89dd0352 0x208440c827b000e 0x1fa02ac80306a2))) (q (q (w 0x27f41bd89f10f4e 0x49440c8a011042 0x1dfc03f427b9006 0x49413d83a71a6e) (w 0x6a42fd89650bc6 0x15602a83511042 0x10d43bb865511bd 0x224c25f80310a76)) (q (w 0xe9c1d581bd1a6e 0x8c0318a1484f7 0xcfc19e8093026e 0xe9c13d81bd1446) (w 0x17bc20481250bc6 0x15602a89b28047 0x262049c08520f5 0x13c61a4099829a)))) (q (q (q (w 0x49472290b6809f 0x10c007427b8bde 0x824106427d986a 0x30540ab8ada84ff) (w 0xd2140c15b1c1a 0x59c1b942838086 0x117c2e841678416 0x1b2432982e309c2)) (q (w 0xa1622b87b31a36 0x6e2143c6e11d19 0x201437241b9874e 0x3f214ac6b9070a) (w 0x21487940fd831a 0x32cc07f837a831b 0x8245af4297900a 0x2e6a14ec1950ca6))) (q (q (w 0x38ac01a42b98862 0x279442b42c78012 0x265c80e856b0ad2 0x162427481e285c3) (w 0xa0e004828285c7 0x9da173c361042d 0x6141128299066a 0x76c108805302c2)) (q (w 0x76c5544277835a 0x5ea11dc15b0476 0x5ee13c8211066a 0xbae21186db0a45) (w 0x30d2142cee30509 0x76c13742efa0f6 0xddc16f821284df 0xb7e19b815f1392))))) (q (q (q (q (w 0x956144825500a5 0xdcc1bc87d70421 0x76c0d1821085ef 0x124c1678a7885fb) (w 0x7c52642cf85e2 0x434469843018042 0x542068c6f901a2 0xc0e5268cb10756)) (q (w 0x15f2184c3ab1519 0x3ba185c57f09a2 0x14a077c1db032a 0x80433142f785ee) (w 0x64456442018e0a 0x9a40328d42861b 0x293c080836514f2 0x40e41ad83af0752))) (q (q (w 0xc847d680d503f6 0x7e46c78a4c84d3 0x2cf42d283159486 0x4fc1c083210462) (w 0xe1419143178272 0x42c2e08b1a8633 0x892197c1fb070a 0xe0457b42b38566)) (q (w 0xcce1e684068663 0x89219ec3811605 0x89c108820d010a 0xa3c07a4225867a) (w 0x1c3c42780f594d6 0xffc1d38322851f 0x1704147822507b2 0xc344b2855115a6)))) (q (q (q (w 0x1c4d983810346 0x832112c1910666 0x68c0c880031f0e 0xbf4021826e8667) (w 0x8960c88333044a 0xe9c4f884090909 0x7cc1918b310abe 0xbf61c089c1149a)) (q (w 0x23c14481f31499 0x2b4c2e082fd017a 0xc344b28191000e 0x23c2dc803485fb) (w 0x4dc21040358a8e 0x83c0078227031a 0x31545cd418da11e 0x3c4a481190a0e))) (q (q (w 0x63403180851722 0xa0c01a81d51382 0xbf400189cf0f46 0x64411281791366) (w 0x1ae4134418d800e 0xf642c74225870a 0x1ff44fb82311606 0x3ae44b2822513e2)) (q (w 0x26cc1c28003139e 0x7644b242fd800e 0x32b2199c3a7079e 0xccc2a885ab01ea) (w 0x344207ac007070a 0x3a19ec1fb1492 0x2704771857517ce 0x25944fb80ff067a)))))) (q (q (q (q (q (w 0x27c4197811f2072 0x26cc190838501ea 0x3c40c682fd000e 0x200c4f4880b0072) (w 0x27c42d5828e823f 0x1a6c35686b913ee 0x63417e8551023e 0x27a4405803901e2)) (q (w 0x3ed424240f19006 0x2c6c1d381f30bea 0x27c438787a10632 0x154419785c10216) (w 0x5e4078411f870a 0xe601c89e91016 0x3c60d181cd1081 0x27a4405803913f9))) (q (q (w 0x1640f889b28073 0x3f040bcc03900b3 0x273c0558964839b 0x2ae0bc8a011366) (w 0x34e01c81cd01a6 0x34a0f8c5fb0071 0x3014345849f1816 0x7340f880391006)) (q (w 0x200c0c8840481a7 0xc5c398428f839a 0x28044d989f712ee 0x186414781b305fb) (w 0x7540bc803901a6 0xf5a069c1f10ae6 0xe5c24f822b1816 0x101c602868b0a2a)))) (q (q (q (w 0x7c40bc80391006 0x34c18bc1cd0322 0x127c60580aa8633 0x7344018c050d16) (w 0xe418c81b303e2 0xe5c2f383d68157 0x200c0c884070c96 0x34c30c822b02f2)) (q (w 0x185c309849f0a4e 0x73401c81f10156 0x2ac32c89b28157 0x972055c0d307b2) (w 0x5c2069c6170c26 0xe0479e81372106 0xe440188008457 0x280a12ec0ab039a))) (q (q (w 0x27044fb84410106 0x34c4ee408383aa 0xe4401828f0106 0x17fc05589b3039a) (w 0xe9c115428f84ba 0x27740418191080e 0x17fc14783d901a6 0xe440180ab04ba)) (q (w 0x20e00389b3039a 0x30542328bc50269 0x56c0ab8c051c1a 0x14340f887b71006) (w 0x2ae0418039039a 0x34e04c809304f9 0xd1a09ac1791401 0x16043ba81371706))))) (q (q (q (q (w 0x6cc4ee84411406 0x1c4069805f0bfe 0xe44018fc71002 0xd7c4e081cd0e86) (w 0x4d44fb80ab0106 0x23a418b405f800e 0x149c24f86130a9a 0x64420384051116)) (q (w 0x73401c88030346 0x12c2038c1f100be 0x3bcc79240838c86 0x2ea483d833500c6) (w 0x6cc202804f05da 0x172c19140ab8132 0x301c4b28ad30766 0x273c60280710366))) (q (q (w 0xe40e6880303e2 0x2ab42024071826a 0x64420380d3041a 0x200413880830346) (w 0x293c01189648457 0x5441b2876d0662 0x3de42d2857d07ba 0x3f9403e833b033a)) (q (w 0x8e0d983210286 0x174c3208a810ec9 0xaec15589f10cc2 0xecc6158bbd055a) (w 0x8c4d98fc70156 0x25dc11581b30d86 0xc2ff89dd0106 0x154440082e904e2)))) (q (q (q (w 0xe4401813500e2 0x19f44e081cd0e86 0x1c4c155402380be 0x89c210405f83ca) (w 0x8e011800680e3 0x192432385d31e71 0x1094260864a826b 0x13ac24f41b38bfa)) (q (w 0x7c441f8135084a 0x6443b38e750366 0x3f042968803017a 0x4d6011803902f2) (w 0x2b4c0e6c0fb13e1 0x12ec259875f0db6 0x1094325849f0bce 0x7c44e785fd0366))) (q (q (w 0x26cc7e0852d1006 0xe40bc8c8b0192 0x7c609a802308d2 0xb44b2822513e1) (w 0x26cc09a81f11f8a 0xe47e08c8b0192 0x1c011846902f2 0x26c0b482be8047)) (q (w 0x214007403983ca 0x32619b80858086 0x1e61058079041d 0x10608285570081) (w 0xf541f8801519e9 0x2d7409f8139026b 0x3e940208cb3149a 0x18fc6898a390b82))))))) (q (q (q (w 0x141419083810046 0x43543958496827f 0x8dc2d885bd0082 0x8c0e383db107a) (w 0x4141c088ed0a0a 0x1cac26d41699966 0x3cd431a8fa502f3 0xb6c15e81c50392)) (q (w 0xe040118cb302d2 0xa7c87c41698a0a 0xf6c1ee829083e3 0x16c409a8fa4844b) (w 0x4d40208b4a826b 0x16c40bc8fa507e2 0x7140e481390c6a 0x7c411282db057a))) (q (w 0x8c09f81e702d2 0x18fa09ac5050702 0x11e20b4c0230eae 0x157400a853f0536) (w 0x4341808a4d0abe 0x2f3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,1351764),(2,88859811269310238687559699),(3,52),(5,544997684231725141),(6,36558191914900458884883237088433078407),(12,65799382249291189801555595453303668740),(13,468426593351049284),(17,1056889),(18,120),(19,123709488275657),(20,1117019164847562837),(21,16926732546704361415311365),(22,15369674953),(23,774709855079800873),(25,594283158466672309414565298359),(26,1098996520874221608),(27,64683361083526433450197024),(28,71335072812820728521039912),(30,212944729368084356829397721092),(31,139102516093015),(32,1012666387638228292889693560853),(33,9195020328),(34,4722875446257756004393),(36,170161290326033190754244088088004068188188),(38,21269615554098379411166165117952065566),(39,104465886756996),(40,53332153114692),(41,1044926384022028328),(42,9482639881464035328158),(43,123703179010133),(44,2072801),(45,44732321608803004981747721),(46,11419330890554277057800244530499336064894746533916),(47,8892371100950303449128),(48,16980386007),(51,4169432575156477370375),(56,752167661915774998),(58,76472675441738631336927380),(60,6752301054681798467624),(61,2596457939969786860526902519906348),(62,3468379729814993813535),(63,134155519828125),(64,116556353568855),(65,9445746398265291145375),(66,9799016488),(68,110510113595432),(69,8892393596405767504012),(70,8486529204578301681705),(71,13490004008),(72,7379346223155702169641),(73,14295277608),(74,4538394495273078022217),(76,14295687315),(78,316950433158321365190881689629),(80,1787976884513071108),(82,15369674824),(83,4722929492203204419613),(84,3099219652964123844614),(85,5192893615457531258772188360933417),(86,7010478905022844379271),(87,626471413061293559543624073380),(88,164711953456183442146280861258362915299358),(89,138552692973661),(90,138003139313814),(91,76472158865342325983420559),(93,255046176606008900353307754500),(94,132506789158952),(95,594278926082371301625245606023),(96,927845989125062799),(97,7010514936568910889104),(98,981901830580838533),(100,100617327550504),(102,1080973871396167761),(104,2596457948433116089507702867607582),(105,14295687208),(106,454896551404675113),(107,41211017344290910855965871190932004881),(108,936836143399403655),(114,302088200883787143912926838834),(115,980482665408468304117811626012),(117,4612235524108890841148),(118,38690238422646651494244425),(119,1040457421293019176),(120,9076883578784056729640),(121,7010478902823754031246),(122,633901773564567360412481675305),(123,463918595274096659),(124,109959283810345),(125,454893802491289620),(126,7748474770410060284051),(137,118207433285767),(138,3184707252595257758557086300045367),(139,4464621025927757029393),(141,6973585418524692717709),(143,348491185451023043321200117375126563266589),(144,174245343505403521022844089387991953670164),(145,4320470196010779685758112014704681),(147,37783064352511172675223568),(149,2535600815799467865425403315675189),(150,4722929486155488092192),(151,76473782561672966144917711),(152,584378126589241337263773245580),(153,4722803383716251164701),(154,168800160858391532604640498644267280277535),(157,4644988748460464952265591736311825),(159,168800160858391530790808993311463221493791),(160,80274080735364),(163,4612231016111485452324),(164,118209782120584),(168,215419098289421144135301373970),(171,14429905031),(174,959367336615452819),(176,11879686184),(177,127008023158943),(179,968378385771323432),(180,299610809463483430437764112415),(188,20605488386034121968211515081043968005),(189,72846340889406145347780648),(190,802216581217963559589350285382),(191,95118829854760),(192,7383114046162329444164050990047273),(193,4722803378767912312864),(194,11879702568),(198,633901773564504310019510771752),(199,11879456808),(200,16174686248),(201,132506789388328),(202,128108608659496),(203,21270183473942450330686226487348297759),(205,1040434880297820305),(206,423386198628032519),(207,128108474212392),(209,132506789404712),(210,4981035277801776291860),(212,131954818097257),(213,74357793388417197140197542),(214,128108608430120),(215,132503030603816),(216,4722929479555867713556),(217,9445800442560465469641),(218,37783101295547713162182704),(220,990878240020267069),(221,100617059360808),(230,1026850955167342612),(231,7423678861742707801778705303978025),(233,74357203016031898994720918),(234,126457259958377),(235,127004801294376),(236,3136216739298283003933),(237,127005875298344),(238,999917328065290387),(240,5111721881338268821715183434104972),(242,125905692565544),(247,1085494516407263391),(248,4722875446807511932973),(254,1040449724912550020),(256,4612154448320548741165),(257,8322211925),(260,125905155432488),(261,100616522227752),(262,1044931881714614312),(263,792724804889280552),(264,1044931881714384936),(265,1035923583015108649),(266,116558702321757),(267,774709854475821097),(268,139102583955577),(269,9150666052578913615913),(270,9150666052579047833641),(271,4722929486155487641631),(272,604184865318429929678664278057),(273,1085495064686297128),(277,77380144826435018461315112),(281,14429618308),(283,2454426595221398674609448692105220),(284,8560329705973257527336),(285,1040449724912951336),(286,1044945627757707304),(287,824255500510396573),(288,257522056758290067210400768029),(289,3837359656632313847816),(290,9298019304593834606645),(291,316950432826297991761855324213),(292,4612231013362437890068),(293,174245343322842030268437387375711873007624),(295,77380144830938617283666056),(296,7932924207194610835496),(297,141574247907334817780201692096681549832228),(298,70126183859667699789512744),(299,2535600814590542090854468204199966),(303,86871888371745),(307,495472396400117558194086536971711815409705),(308,2454448892046449850994261940838429),(311,8523364136588206456872),(312,1153054010859233485),(313,309503447969474753250602401796),(314,4464607518428148318249),(315,69823878703366585937469480),(316,118209782366374),(317,123709353812125),(319,8560320671284064198696),(320,14429905053),(321,118211795279912),(322,1080990919531618505),(323,959379983817744517),(324,1044931881580167208),(328,4575067281746162974748),(329,400217923933899419159358254057230923112452),(330,64379912125495115038236713),(331,4320462767161802621302570809221173),(334,1040457422299242536),(336,38690238328050715803951140),(339,1108009218089869462),(341,8892393620049025999012),(343,4722875442960026279953),(344,77380587606848379209351327),(345,1026924629963341877),(346,4722929486155488092240),(348,9003042550496724418693),(350,4464391319804625461255),(353,4612231007313512865809),(355,118211795673223),(356,441397847553171511),(358,53332421566486),(359,2596457948433226941108930965004329),(361,544996581498593327),(362,609136020865038153478327918729),(364,316950433453446733679124840477),(365,544969643463712790),(366,423386198426705951),(367,74357424376948135702872105),(368,4543811936858543909408235867766921),(369,69521425950593788385943702),(370,131957436039359),(371,4888635188179079686844482884902953),(373,1085493418036633736),(375,14295687304),(377,3837377681477190885412),(378,316950433158339378490752139317),(379,74357498019799896817729576),(380,38690238467679896438480941),(381,76169742933987433670213686),(382,41875347272091621215001115664025296937),(383,40878264097677729542994321149417562132),(384,544973491754409989),(385,20771641821119846192754619754999873554),(387,8892267488468435869832),(388,562982392772861972),(389,47834259382294),(390,1153060609002283048),(394,11053765888132879938539491277372594100159241142278),(398,30528070422134867668312081),(401,3394583748519991353364),(403,18740416487085179190558724),(405,212951378718400715111855800341),(406,105015642783903),(407,36573732722541318520512541),(408,544968543952085028),(409,9334903728359608868917),(412,702612125109600309),(413,3209999211993493839903),(414,5192923292768549451969755915657257),(421,38690238328050715602485268),(429,31434137593042084462665764),(433,563003834994483255),(434,17531453724441157293981700),(436,7379400270198917242977),(440,127005875388551),(441,104465886920854),(442,274752016621166614),(446,127008492937348),(453,1040457422434017446),(454,7896026205551691227270),(455,309513120224685469469543284740),(456,132506252460233),(462,6815206573330520351729519144730640),(465,604183958513357732669514031252),(485,69823915574340586665386134),(488,38689795687278082173304873),(490,224851335888900),(491,9298010295745312423989),(497,12818235422),(502,13429734148748914237484),(519,468430991934496847),(523,118211393142943),(525,69219231389185426411004063),(528,544965795038674966),(531,119989282180510362326441990),(534,1031448024021835924),(549,14647093138680357363716),(551,807168341448901064183173947460),(552,968387732828618887),(557,8560329705973458854023),(563,116556621946973),(565,12282282143),(566,3099219652963989602310),(575,36572699520205264292986887),(582,1085491218744918152),(583,9298113876332685008950),(587,224306412503116),(589,66196547653035009932132484),(594,468425493705203782),(603,1067465825119158408),(618,38690238463156505400459309),(626,1108003719927685270),(630,932349587141902486),(631,8301994195558983770256),(636,4722875442960026755151),(641,4722929486154548092945),(644,4990039777726394477137792743055377),(647,67102135271649454511538321),(648,5313238807313277067295),(649,1099002018432000147),(654,468430990793498671),(656,17282053246344461962967124557579993092),(658,2066283061725517570055),(660,118209782366367),(661,8892253978219175354504),(689,18438185032184820633157654),(695,70126220946838673094656133),(708,122060220711062),(709,1040453574143393942),(710,8560329705974398378119),(716,52232909922324),(717,4722929486154548453408),(722,4611938249146934599721),(724,118211661512887),(730,4722803382067117948957),(742,4722929492201862299677),(743,126449676263495),(746,232759024621416237632183123972),(747,9224385467181551575197),(750,9335151509363181977757),(754,119860794851527),(758,14295408668),(759,123709353918621),(765,123709421158521),(778,576529477954658357),(781,802216581217963555740656402436),(785,9444985197558549889044),(795,16980295892),(801,1153045214363558047),(802,68010268689594547875405981),(806,9076843046385531273315),(814,66801010639403517983424648),(821,4612231007314318565408),(826,1062977070777794724),(831,4320470196010632098272183467810857),(832,127005875388591),(838,3726625148993387438100),(843,12282134673),(857,73752924596189917716562126),(870,279805582334327235175384252422),(871,309521583406448604964677025821),(873,4612231007314452406301),(874,8449599697538193727694),(880,121510330744989),(882,4320470196010964153198849110220841),(883,53332153114644),(899,14429708436),(908,141574580437442747645258480784495924887556),(916,4722803382615934230545),(918,38690238350566514716024852),(920,3800281511003427250198),(925,4612240023311276949550),(926,1040449725382860996),(927,116561655931021),(928,117111747322013),(931,1040455223410835663),(935,309519165997576282116484087837),(943,77380144848956866030076110),(948,2596428235151315382997093978595350),(982,118211393167519),(989,1108005919286091926),(990,316949224232425171775385886761),(991,4021845122214286106644),(997,4722803379867558158368),(998,4464494902046164852741),(1000,140750240465053),(1011,123709353992325),(1015,636377653827673173427274530994),(1017,140749770563729),(1024,1153054010859307221),(1030,9335097462319832735945),(1031,51133398310982),(1032,1040449725718405255),(1037,272365549059270748956002738214),(1042,213856219611140),(1043,4722803383716251172893),(1044,216055242866692),(1045,218254266122244),(1046,8486470664937690030214),(1047,213858904293420),(1048,222652312633348),(1052,1787975784867209222),(1053,50583239294995),(1054,4722803382616404254751),(1058,436896998315450399),(1060,4722929483406306148372),(1065,4722803382616404385823),(1066,3252501),(1068,110511455912069),(1069,4722929494951178379337),(1079,860291444891828382),(1082,3318049),(1083,932341889620869256),(1085,37783101318059662709833774),(1086,3252517),(1089,3350821),(1091,3252519),(1092,391847256200241171),(1097,217707194990636),(1098,1153045214363574485),(1099,222105241501740),(1100,224854020571180),(1101,123709488152735),(1104,21269940102366225336637306447161507844),(1105,1135011021691519029),(1110,1085493418036633764),(1115,3350845),(1123,3219781),(1124,3252549),(1126,3318085),(1128,232759024621528827622867386372),(1129,38690238422637304235794473),(1130,3252551),(1134,222657145061452),(1135,218259904036963),(1136,217709342736460),(1137,224307217989731),(1138,551274715856625033755134491241176407097348),(1139,222108194734179),(1143,3318097),(1146,4722929479556069236765),(1148,30225285519868054475153412),(1150,3318111),(1151,4722929492202802044998),(1154,283760314582097950),(1155,562982392772861988),(1156,4722929499899785871389),(1157,9445872508950864896200),(1159,1724210331888404026631699629785092),(1160,33853944789819433645621292),(1169,14430052535),(1170,32644834507256671550906388),(1172,4645199220935056189663669305909298),(1173,3984965149812410720297),(1174,31435797858561011640344617),(1177,711654512695975969),(1178,67625804152854),(1191,1040453574143418566),(1203,671086927717965897),(1208,316950432715576974580040245289),(1212,47834460495901),(1213,3209985700644520271879),(1214,1085494517682479270),(1219,126451958226985),(1223,66498779337648090234650756),(1227,123160269267102),(1228,722987209224468274106188791845),(1237,8892371093253386739845),(1246,3800484173536549052457),(1251,36574175259727312430702600),(1252,118209782268051),(1266,120960574365829),(1281,463922444504809545),(1285,9799082121),(1287,1085481869137510536),(1288,4722929492202869137476),(1289,8080633258427125235852),(1291,110510717608070),(1292,13490077833),(1293,113260906135695),(1294,1013431426824708302),(1295,1071984270166614182),(1296,1085494518890438791),(1298,3210012722792375951391),(1301,132506252386509),(1302,10671546500),(1306,12819202207),(1308,4722803375469108658207),(1309,4169401049959085973521),(1312,3505286745255513260062),(1318,544965795038658580),(1319,36572035423906712019771398),(1320,1040449725517078678),(1321,14429708424),(1327,252231819058339855),(1331,1153025970493694102),(1333,9445872508951536042172),(1336,3320765255823988736044),(1349,711622073277653047),(1352,7895918102664067121184),(1353,1044947826982305928),(1355,100617327526020),(1356,4575067281746162917404),(1359,14295474312),(1361,14295302278),(1363,240189082930335859501653393439),(1364,116010759012502),(1367,8892267487368790024334),(1369,9335178527112722612397),(1373,14429642884),(1375,123314270987379752888311884),(1378,4722929499899786149965),(1379,3837233546495422439429),(1382,117107988676740),(1383,14295408774),(1384,110510986133649),(1385,85767611654165),(1386,13490110609),(1390,10537312390),(1391,10537205893),(1392,110513200799895),(1394,4612230984222426505236),(1395,4612231000715235336221),(1398,4095636594410358423596),(1399,3837359656632179826705),(1400,623995533130310267332200071364),(1401,117106310848599),(1402,37783101295547711215804457),(1403,270246767659229220),(1404,30226466255621554296102916),(1407,1139531116677685405),(1409,279253966913970214),(1411,436895898602479645),(1413,140753663090845),(1414,8855464076159572877366),(1417,140749300818077),(1420,127008023134343),(1421,3394583746320766631956),(1423,222855504012178968679329153063),(1424,8855464086055177527368),(1430,4169401049959085973512),(1431,13490184327),(1434,4169432588350818664516),(1435,3837386668883222863919),(1437,576529479028670515),(1438,463904850171043881),(1441,576529477954854972),(1442,4722929486155085283388),(1444,4169419070955336572998),(1446,148569731631282299383010344964),(1449,990895282651799685),(1450,563003285440184340),(1451,1004373092158111776),(1453,901254202544546668358113001492),(1454,307027567927806492995146186774),(1456,33853944789817235360546820),(1458,50476379540007220054138888),(1459,8117526762517597233299),(1465,457360771325274669348209830259009299677200),(1467,117107787366534),(1469,936835043887792261),(1475,1114135),(1480,9731907624),(1485,1098996520874180756),(1491,309519165997544756919897989124),(1492,16174760113),(1502,12819292332),(1505,1040455223679312073),(1507,118210789040275),(1509,12685000861),(1524,140749770719389),(1527,4722803383715848519697),(1533,1153054010859307215),(1539,1153054010859249821),(1542,4612194982366663966756),(1543,4169432575156343152648),(1546,1228933),(1555,8412620603609962020880),(1559,1040435979809603759),(1570,463926292795432998),(1571,8855401035659521876039),(1595,9298239956233342033961),(1598,792725353370058887),(1599,8855337954475728314409),(1600,8855464055267173736489),(1607,16980091054),(1625,544968543952085012),(1628,14647138180724011745284),(1630,125357748035653),(1635,131956697145449),(1637,125357748330601),(1645,3726512549656854413353),(1649,127005875339414),(1650,316950433158339364745715818537),(1656,38690238400132502117908516),(1657,3136320334185749331972),(1658,4169432588350818648072),(1664,1837530776884428881),(1667,37480722248671019093557292),(1669,4169401049959085973511),(1670,53332421550148),(1673,4722803382066983731231),(1674,73753035317191153860919429),(1677,1071983720276877513),(1682,4722875442959556911136),(1684,2250764014361342476316),(1686,9298276037813631156400),(1688,283758665448914974),(1689,283760314716356638),(1694,576529477954658333),(1697,4132331908230449299472),(1698,3984965149810598518789),(1701,1040453574143393993),(1702,3431418694817707868166),(1707,576529477954576429),(1708,563007134804648013),(1710,463926291520200745),(1711,8892375605650314944687),(1713,3837386691975651647561),(1714,1107986125593870486),(1717,4464575966839121977352),(1721,468429892825489444),(1722,127008694263967),(1725,17247993968),(1734,1212551),(1736,1040449725718405270),(1738,11879186448),(1739,576529477485076557),(1740,33853944789827131569438764),(1742,38689795687281929658695725),(1746,6161680925769314107400),(1747,8191340761509711290518),(1749,1040453574143418569),(1750,8560329699926614810760),(1751,8892371093253386739848),(1752,132505782591689),(1759,139103053717710),(1772,76473782561661418051313829),(1775,1040453574142902404),(1778,38689463587328064641073184),(1791,3837174995301750185989),(1797,16980517047),(1814,38689795678274732819873809),(1827,124807321936022),(1828,30225949719762040749342724),(1835,126459139006569),(1838,86321730297989),(1847,3837377684775725768740),(1877,1098995421161300116),(1884,139102651064477),(1885,103365905580191),(1890,549493036112338997),(1904,8191286718314182787217),(1905,127008023060627),(1907,2597141),(1918,13490380935),(1926,122060220833975),(1930,4464621025928227135520),(1935,131957436039345),(1946,1842018980395655174),(1947,3468379729814993911815),(1948,123709689569481),(1955,4722929499899450269741),(1956,4722803383715915620369),(1958,1031444175731146949),(1960,38690238328048516579344429),(1969,15089760920264280948740),(1973,3099179116718851145732),(1980,51682885427219),(1991,617050328923709508),(1997,4612231007314922668064),(1998,70126110207819738898407560),(1999,1035953266741813289),(2000,4464566959640202780692),(2002,1837521980522930254),(2008,140213118500505720377502005716250228138002),(2011,274752016621166630),(2014,4058752127208774099017),(2017,54432000286740),(2019,140745004990492),(2024,2324564502004818493469),(2026,2068961777548874065597864459100166),(2028,391843957598109715),(2034,4464503913093844607007),(2039,117658348167263),(2041,87421107634308),(2047,4722875446807511818279),(2049,688320656035441644330211852306),(2053,123709689569425),(2055,1022438075987951764),(2056,576514084926234656),(2060,30829305680793252013326340),(2062,1008928926910234782),(2065,9298059812248247607377),(2067,2656412220204165152772),(2069,38689795687281932074819632),(2070,139103053660317),(2082,8707908163811694452869),(2087,1783478785128718412),(2092,120960574890117),(2096,963883583378350217),(2119,118211795378312),(2120,14429905032),(2126,118208171507848),(2128,31131795439656287464644612),(2130,31435281412775142526058503),(2132,576529479028662357),(2133,118210252169382),(2136,1035941177416278183),(2139,14295474326),(2149,9335178535360133824669),(2152,576529479028400181),(2154,4722875450107657584685),(2156,4501284810151336255514),(2159,851262251309916213),(2161,87421107708039),(2168,468430991934283783),(2178,4722875446808518713392),(2183,4722929483405769351228),(2189,576529477887762492),(2198,6161829570946303131689),(2202,2066274051777483743252),(2215,4722875449008145948743),(2216,8744333213820017827911),(2217,59849059699060278362177552),(2248,31434322064983672003805220),(2256,31435023117832311015792677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7820e2cb910511 0x2d142af83a701fe 0x7262df84090e7e 0x18d20f0c4f510a5) (w 0x1124342422582d2 0x836113820c84bb 0x6c6011810b0361 0x3f0c27a8d630c69)) (q (w 0x540098a4c84fb 0x48200ac30119ea 0x8c19083811ea2 0xa3e2a08ec48243) (w 0x2d5201cc71d0071 0x89214dc5bf1686 0x1cac12e42258046 0x1bfc5d3876b1c92))) (q (q (w 0x2d1488d87ed0fd2 0x63c1fe425d8b7e 0x10140c287d0855b 0xc241d888f88577) (w 0xba61c08cb3149a 0x123218bc6f9014d 0x93e05e808f049e 0x76c0ad826f05ed)) (q (w 0xc660ca86530b1a 0x6b411e842b03f9 0xcd61c581d708ae 0x8c00a85051141) (w 0x2c0c0e3813e867f 0xd06190838106d6 0x3e6a17ac41105e9 0x2121a7c1c703a2)))) (q (q (q (w 0x40620a5c1770296 0x1f41ee819d1ef2 0x19a03eca250c0e 0x413c78a40678886) (w 0x6d20cec0230b36 0x2204151820501ce 0x20c45268cb30612 0x1b3c1c08f790baa)) (q (w 0x1da406882e88613 0x28400282db0222 0x8c1c08855110e 0x4462228d0a800b) (w 0x784301842711c1 0x16fc076885b0222 0x416082883a85d3 0x21ec39d83ab21b1))) (q (q (w 0x2cb4025826b05e2 0x247421381cf00d2 0x180c0e188dd11c2 0x3b442d81e1107a) (w 0x1afc1c285050c7e 0xbc4132404b8046 0x12a0e1c9051a66 0x20e45a6404b8b7e)) (q (w 0x1a421f8476839f 0x155c8d0406989ee 0xc841c28cb3068a 0x7e42828e4886a3) (w 0x157c08282251a4a 0x17040f3832f149a 0xe1401185250216 0x3f44581432f8642))))) (q (q (q (q (w 0x8c28283650f7a 0x3aa1a9c3a9070a 0xd8a075c3ab0f92 0x3cd42aa889311c6) (w 0x20aa0e7ccb3039e 0x1f7c44988df051e 0x206a0e7c1cf0756 0x8a416982f107ba)) (q (w 0x224a147c321070a 0x8c082882b0c2a 0x7ec2ab8c0c86ab 0xa3c1aa81cf1f42) (w 0x1afc2d287cd0a4a 0x11ca0e7c321070a 0x239c13382c90aa6 0x39bc21c864c84cf))) (q (q (w 0x19540fd8b490436 0x20c448688e104ce 0xdd409c88251056 0xd442d881f10522) (w 0x14141a08225044e 0x1f3433e87b908d2 0xe1401186bf0a4a 0x86e147832f0642)) (q (w 0x290439584d104e9 0x2d542cc86ff0ee2 0xbb469642678492 0xf6c1ee889284eb) (w 0x166c0cb42c9864e 0xc841ad8a4e832f 0x4e418a43278706 0x149459e87310462)))) (q (q (q (w 0x13a18ac3210706 0xad458f404f982a 0x453a15ac5051ffe 0xcc422682250fc6) (w 0x54402488d51a02 0x3de42be88931132 0x1b4c166873105ba 0x50c303828f0676)) (q (w 0x8c2d2897b0d7e 0xc0a1a8c321070a 0xe14190897b1ed6 0xd660fc902686af) (w 0xc0a1aed02704d5 0xe9c19843619bfe 0xf64210840304b2 0xd8e1768fe50286))) (q (q (w 0x182c576887b0e99 0x60c51c88dc86db 0xfb43f6436f9a26 0xf21bbc5bf168a) (w 0xc842d281050f9a 0xd0c090437b8706 0x9ac13186c30256 0x16941b2842106f6)) (q (w 0x1f3419080eb020a 0xd6a090c3830b7e 0x2d8441788831332 0x1dbc3e4890d122a) (w 0xddc3f68b431bfe 0x16fc42487e9168a 0x10721bbc0230706 0x23140f3855906de)))))) (q (q (q (q (q (w 0x225c694890f1b2e 0xf741a7883d105e 0xe2401183830b7e 0x16fc5ad824886df) (w 0x19ac032839c86f7 0x40c0d0882511ca 0x245445883b706f6 0x2204441887d11de)) (q (w 0x994135820710f2 0xe0c2df836f120a 0x1961bb83890046 0xdbe5638dff0abd) (w 0x20f441b84fb00e5 0x34c4417807b045e 0x197c1ad826504da 0x1fb43b787c90822))) (q (q (w 0x16fc1b787e9168a 0x1ce01183831ab2 0x79c10f8aa7104d 0xe2401183dd1a52) (w 0x16fc3df824880f7 0xca4071836a843f 0xedc773810e81c7 0x290432f8d0c821f)) (q (w 0x209c31f84cd04ae 0x87c071810f0342 0xe2403d890504ca 0x8c0328d5900e6) (w 0xe0c2df836f0242 0x233c27d8f6280cb 0x20f4238841d15f2 0x18fa039c0230b7e)))) (q (q (q (w 0x1ee238806f03da 0x20a443a841d0206 0xf8445c88bf118e 0x994136822f00e6) (w 0x446c3f684ab054a 0xdbc0118849168a 0xa2c14683830b7e 0x20f46cb80728207)) (q (w 0x18d2039c5bf0046 0x10742488d970c22 0x231c43a88fd00f6 0x1cc1f088b9117e) (w 0x9b48548a11045e 0xa8c1da82a904ca 0x16fc1b780230206 0x1ce145828d0706))) (q (q (w 0x1cc0fb870519e1 0x1962df802300ca 0x2d143f6801f16c1 0x107200fc5bf0536) (w 0x23240f385590cd6 0xd3c1648d29121e 0xe241c185bf07ba 0x6840678b7280e7)) (q (w 0x22c41bd83b7034e 0x220c43e88ef122a 0x8c13082071102 0x33e35c86c30b7e) (w 0x16fc1248b610abd 0x15645b08b3a8207 0x38c01e890f06d6 0xb4406782630206))))) (q (q (q (q (w 0x16fc03989051a62 0x1ae400f83890242 0x8c1c180650d86 0x2434084837a807b) (w 0x98a039c82f1a52 0xaa00bc021002e 0x8a400b855f0026 0x7c1c4803d00e6)) (q (w 0x48401183830b7e 0x5e03286b90d86 0x2c0c075810506c9 0x169200fc5bf0706) (w 0xd3c69840218642 0x7c1b282c50842 0x355c3e680eb020a 0x34ca015c0230b7e))) (q (q (w 0x2c0c21082c5069e 0x1960fd8252807b 0xa22039c8cd02f9 0x226044819f0412) (w 0x33e01183b31211 0x38e1468d9921a1 0x20c2075c7a70571 0x1d3c080889700d2)) (q (w 0x171c39680a71a7a 0x423c5bb40698766 0x2ef2081c9331722 0xbfc85589f11566) (w 0x3e942c880412162 0x26cc51c87b702b6 0x153424e89cf12ee 0x1f3c282863f0b5e)))) (q (q (q (w 0x28042ff83cf15fe 0x4264fe80231e2a 0x273c4fb813512ed 0x43c57f8a00821f) (w 0x18fa084c10913fa 0x8c282812188ce 0x42608481a193fa 0x1e040428dd9041d)) (q (w 0x338c13c89c902c2 0x4fc4d9815b03b6 0x40b41e78aff12ee 0x127450089cf0f9e) (w 0x482084c10913fa 0x68408441218046 0x141410a863e8213 0x4240d0c9fd0046))) (q (q (w 0x11dc21c81dc8213 0x26ca0d3c063010a 0x16f452081350502 0x15cc4e789f70b7e) (w 0x3c5431f85950992 0x26ca0eec5050046 0x113c09f8cbd0632 0x16f44708a4111aa)) (q (w 0x8c78a863f0b2a 0x1ecc33e85050ae6 0x1644275869883ef 0x76c13c8aa90f26) (w 0x81e22e87b302b6 0x14144e7812103ed 0x6844fe84c903ba 0x4264e08109093e))))))) (q (q (q (q (q (q (w 0x82c3ff878f04f1 0x27c456e87a10e36 0x56c0d382ff02da 0x1041e789b30f6e) (w 0x16bc51c8fa5027e 0x8c31f85bf1402 0x9444d941218a0a 0x24544418205149a)) (q (w 0x155c3a590d50e1a 0x135c17684130822 0x25dc52091051bca 0x17fc25085730242) (w 0x8c31f85bf0b62 0x4244e78f150a0a 0x4861f581668213 0x6844e0810913f9))) (q (q (w 0x35ec18641099382 0x18fc2df8a01027f 0x2120b3c7430046 0x68c0ed817b1392) (w 0xec56e816c82f7 0x68630188e1084e 0x13405c8593093d 0x25c55d81a112ee)) (q (w 0x6bc29580df01ba 0x13d431489491722 0x15cc0b384f30a0e 0x4fa026c0230306) (w 0x49c06eca010e86 0x18f431c850709ea 0x1d0c01189cf009a 0x2a64659404d8212)))) (q (q (q (w 0x1344e040df949a 0x49e40b818c809b 0x25940d8813f9402 0x273c02681090e86) (w 0x5244b381a0809b 0x5a44d9815b034e 0x48456e41098bfe 0x2b720b3c1a70292)) (q (w 0x42740b4c0ff034a 0xf640ef8187010a 0x59c4d983810162 0x15cc084897702aa) (w 0xe475d40b18bfe 0x32c4118949079e 0x25dc23b8cbd1626 0x784268801b05da))) (q (q (w 0x1ee44fe80b1220a 0x18c431686270046 0xe0407f8b1a8037 0xa244d9909d03e6) (w 0x11dc0c9816700c6 0x78426889f112ee 0x3740c880b1048e 0x17fc31686310036)) (q (w 0x1e042ee401b8046 0x26c15b8279001a 0x2ef41f2820b00f2 0xf3c156818f1722) (w 0xb6c09c833e801b 0x344d98341026a 0xf640b68add0076 0x2e445a982ad1576))))) (q (q (q (q (w 0x16bc4fe81e91292 0x362df8a01079e 0x5840c28add00e9 0x113a01cc2510242) (w 0x10445a480470176 0xee45ae82051f6e 0x1046598a4d03e2 0x238444188b711aa)) (q (w 0x16f42d885051f4a 0x16fc0bc83210702 0x1c7c15f403b8046 0x11e1e78ebb0146) (w 0xa6439783870521 0xbb40b081852056 0x29340f881f3008e 0x14140cc80231966))) (q (q (w 0x155c7c7909c808f 0x132424f804701fe 0x2bfc01c89b30076 0x16fc500800d12ee) (w 0x14140cc85730b5e 0x27f4282863513fa 0x25c55d400d8046 0x5a45c88a0f02da)) (q (w 0x13cc28384f51292 0x3406e85bf0c6a 0x3602680230036 0x21742af83011051) (w 0xe0415e90030656 0x270200dc1050642 0x794144400d801a 0x3600689ce8073)))) (q (q (q (w 0x42ac1fe81bb191d 0x28044a483e3031e 0x26cc0d881e703d6 0xee026800d12ca) (w 0x25241d383d90559 0x79c0f581d90036 0xe042b98965042a 0x273c01d800d009a)) (q (w 0x332c3d98318801b 0xee00681d51366 0x5a4042854f01f9 0x6fc0f0821107e6) (w 0xd9c00d8137044e 0x2f2c1fe83d905b6 0x64432985bf01e2 0x6a466587b301ba))) (q (q (w 0x1a6c2b989c103aa 0x8c190838106be 0x11e0c480c28037 0x6e01d801b0019) (w 0x6a435e88f5027d 0xe0400689c112ca 0x273c00d80230076 0x1564020855c801b)) (q (w 0x10f40368cf3092e 0x343423984790942 0x84a00dc4090866 0xfa41fc809b18fa) (w 0x1e4c7238d6506f2 0x1fcc72e801b0442 0x1ee410e87b702b6 0x25244fb81110a0a)))))) (q (q (q (q (q (w 0x1edc1c289fd0a12 0x344d980231382 0xd5408682668037 0x16fc17480ed11a6) (w 0x11400d87a11402 0x27f44fb85050222 0x15cc011800d1382 0x1b3200dc00d011a)) (q (w 0x27f44fb8fc30222 0x6c4e0821515a6 0xdc456e401b801a 0xd242d7831f037a) (w 0x26c15f81f31636 0xf3c671830f0e3a 0x1e8406b894902b6 0x8c3dc89c113fa))) (q (q (w 0xcdc3f7403b870a 0x26c00781bd0a9e 0x338c3f98e5d0226 0x56c01d80ff079e) (w 0x35c4a486530f66 0x1ee44e089fd0f42 0xee4d983850046 0x25dc0b283e314cd)) (q (w 0x1ee450088230096 0x6c33e800d0c4e 0x1164e089fd1366 0x33d407f80630291) (w 0xec4f88cbd0d1a 0x27044d989fd008a 0x66a01dc01b001a 0xc8c4a4825f074e)))) (q (q (q (w 0x2b4c4d982af0c7e 0x14140118965042a 0xec00d800d070a 0x16a200dc9c113fa) (w 0x17fc0f4859107c6 0x90c31a863f0872 0x1edc011806f0a0e 0x3a01dc9b302b6)) (q (w 0x5a2022c7b705be 0x11408980ff04fa 0x27dc01d89491cba 0x16fc4d9815b0046) (w 0x27240318da48077 0x7cc56e800f02da 0x1c4c82286750b1a 0xec67186530d8a))) (q (q (w 0x35ec12381c913e2 0x189c0ad8fc71c16 0x6c4d981990e86 0xee0068023070a) (w 0x1cfc1d1802f015d 0x1e843ff81bd0f16 0x1160fd82f2805f 0x47a01dc03b1381)) (q (w 0x25940d88a011af6 0xec025c7430c4e 0x86a00dc00d0036 0x6c0df810f0f66) (w 0x341a01dc9fd001a 0x2cb41e8875309a6 0x7c47db825b04b2 0x1ef46598a4d01be))))) (q (q (q (q (w 0x13601183850a0a 0xbc59a91511f49 0x13407f85570082 0x16c42d7819913e2) (w 0x8c19985050b7a 0xbe2df8a01070a 0x35419586fd0385 0x7ec2088fa11256)) (q (w 0x27f401d802f070a 0x16f42df801b0ae6 0x29ac4f8402f801a 0x28046bd833d0666) (w 0x16fc0178743070a 0xbe00d800d0b5e 0x157c2cc840b0099 0x8c2828635008a))) (q (q (w 0x78c77080b68077 0x3fc19583d902aa 0x6642b98a010076 0x1144f8813b1292) (w 0x18d42ff822512ee 0x8c1c289fd0a0a 0x84698801e8077 0x8943de803b0c2a)) (q (w 0x8c1c289fd0a0a 0x35ec07a403b8f9a 0x7a020c7431402 0x104010802b002e) (w 0x15cc4f8803b0e86 0xbc1c280450f9a 0x13b200bc01b001a 0x5c4e0401f8312)))) (q (q (q (w 0xd4a015c215002f 0x44d40ec89fd065e 0xe144b28ad30096 0x6c01581050f9a) (w 0x5e4e08017001a 0x106a00dc1950ce5 0x1e0c2eb402b8c3e 0x6da017c54d054e)) (q (w 0x4740c38b670236 0x184c30b86d48077 0x3c78f827e8083 0x16344e4869108ba) (w 0x1edc32981db0472 0x5845de4045832a 0x10c56e404b97d2 0xa0c0498acc8087))) (q (q (w 0x1b64108c06809b 0x1d61d583b11125 0x22a03cc7bb093d 0x115c2b7408b8e26) (w 0x1eec6df86b2811b 0x159a058c54709ca 0x105c2c48dbf0056 0x21205bc1550a8e)) (q (w 0x5d438380bb8232 0x4a407540c382aa 0xe60cf80388197 0xbac456808705cd) (w 0x26ac00740dd8db6 0x10c0b840df9442 0x21456f404382ea 0x3ae021814f1576)))))))) (q (q (q (q (q (q (q (w 0x1b140f78d5f1795 0x287402040ed8ca6 0x22454b40418c2e 0x6ac1f48185185e) (w 0x76c0d6865308b6 0x114c24440898f6a 0x194c3d3801a81e3 0x76c0ca86908037)) (q (w 0x287c34040f58ca6 0x3f65e58739049a 0xa42084c7131779 0x12c200410d83e2) (w 0x2ef41fe404b9046 0x2ea2087c31b0136 0xdcc1fe831b008e 0xbda023c3eb02a6))) (q (q (w 0x68c0ed83790192 0x208412740c98f6a 0x304079804e8223 0x3060a983eb02e2) (w 0x2b3a079c02d13dd 0x52c021407780ee 0x127a089c0ff0087 0x9c4321808317f6)) (q (w 0x270401689f08107 0x10e09280428233 0xc841a3846d15ed 0x47607989be8237) (w 0x3d208fc29f1b39 0x5c4e740f58f6a 0x39c3a94121804a 0x413c30a8f510dfe)))) (q (q (q (w 0x7b403383090c5a 0x1b3c03e800510e2 0x8c2828321002a 0x17457b4067804a) (w 0x4f4185857f0ac6 0x1ef403483570092 0xe141908351002a 0x94011850511a6)) (q (w 0x15cc57985fa8093 0x27a400b89dc80bb 0x277200bc025139e 0x2cdc698406982f6) (w 0x39e0128b3d1ad6 0x9465982a31499 0x57c19b8d648253 0x135c50141358f6e))) (q (q (w 0x1dac3b6838f1f7a 0x3d4426a81ff094a 0x43c40948331027a 0x1aac22083210702) (w 0x4e61d880250046 0x13f42e1910f08e5 0x4e449a84d48277 0x9401184410642)) (q (w 0x5f447f8abe8273 0x9401180011222 0x4fe44c88cf0882 0x18d41d9860700f5) (w 0x170c09d847308ee 0x225c43a813f09fa 0x110401280230d86 0x244c207807280f7))))) (q (q (q (q (w 0x129440781811b32 0x41c2861521a2 0x110401280230d86 0x1fa4399809480e7) (w 0x226424884a5123e 0x8c3618073027e 0x4282039c441004a 0x35746228cdb082a)) (q (w 0x1ce012838500e6 0x166500805913d1 0x273a04acf391b59 0x4fe4e089e9004e) (w 0x9401182f91e8d 0x4fe09f89dc8293 0x268a017c02f0c89 0x192013c9a5004e))) (q (q (w 0x7ec01189711ae6 0x24a2032c0250d72 0x101a0a5c0250046 0x208403f8405048a) (w 0x17e3d3805f0322 0x2084202886f080d 0x10203fcd750322 0x53e14e837d0c26)) (q (w 0x24c20382b30455 0x17ec0afc1911042 0x944f489d513ae 0x1fc451840682cb) (w 0x5ec03681911042 0x59e03089b080ff 0x25203fc06100fd 0x424204ac08f035a)))) (q (q (q (w 0x27f20b4c15704de 0x27a44fb816500fe 0x2565e1809480ff 0x13602680930465) (w 0x16402682f5139d 0x27dc4f880951382 0x944ee807f0046 0x11840bf800e80ff)) (q (w 0x2140b08033041e 0x2724671879305ca 0x8ec10382792156 0x27a2019c1db02b6) (w 0x3ac4b2407f80fe 0x273c1c0805911ea 0x27dc0b4814f1366 0x1fc012802313ba))) (q (q (w 0x2084041407f93d2 0x53404280528107 0x68c0ed80c90006 0x34c4e740959366) (w 0x1fc4f4802500ae 0x57c4e740c99366 0x920a6c02500ae 0xe340dc414f998e)) (q (w 0x178c02190b71b1a 0xa5c1d989650bda 0x15cc4f889fd00ba 0x15c4e7814f06be) (w 0x534021c9e9004a 0x17603f89e90192 0x2ee0b880bb02e9 0x5ac0eb800300a5)))))) (q (q (q (q (q (w 0x303c4a44053959e 0x10244e081a913fa 0x5dc57880631722 0x17c05d8053085a) (w 0x15c01f802d0f4e 0x654012807f13d2 0x15c4e7805d0ca6 0x27dc012807f13d2)) (q (w 0x8f421481fc80a7 0x15e0d684571022 0x1761a280a9068d 0x277202fc5470b15) (w 0xc443b407f82c6 0x252455d8b91031e 0x16bc6df872909ca 0x1ecc5678b9b0ad6))) (q (q (w 0x25dc4ee85470506 0x19f402987a300fe 0xda2018c0250046 0x27f40d18191038a) (w 0x7cc00d89f10df2 0xecc05382a10dee 0x14c1c081990b8e 0xc450080230cfa)) (q (w 0x277200dc0251382 0x15c4ee403181d6 0x6e01889650036 0x5b4107813700e1) (w 0x15e0128b91031e 0x1c60128af30035 0x141403380050339 0xe0403e86cf0d7a)))) (q (q (q (w 0xa4a002c02500a6 0x172033c855110e 0xc840128381028a 0x7479b88d080fb) (w 0xe041908347068a 0x170c30a407f804a 0x1fc303904f07c2 0x1f416d84210596)) (q (w 0xd1c00e80671176 0x8c1908381068a 0x19e02980250d9e 0x14c00286bd0029) (w 0x1ac23c4005804a 0x3f5421040158a0e 0x941c08143144a 0xc106836680d7))) (q (q (w 0x68c0c883fd07b2 0x181c79b806a8153 0x9402983210702 0x27f400289c080d7) (w 0xe9c19083810152 0x154400d802500ce 0xa22002c0710cfa 0x158a038c1910006)) (q (w 0xe04035c06b170e 0xec41d580250642 0x19e047855100ce 0xe041d783a900d5) (w 0x5da035c0250642 0x258c035834701fe 0x140478067153e 0xe04190801b007e))))) (q (q (q (q (w 0x26ca002c67d004a 0x189c3dc80950096 0x19f402980050aa2 0x2fa200dc025007e) (w 0x2f2c0c289b31046 0x189c3dc80950036 0x142a8867d00a6 0x3fca00dc025007e)) (q (w 0x2fc5868acf053a 0x2e440c78969014e 0xb0c31f893703ce 0x8c4d089ad0a0a) (w 0x14c2e380250c4e 0x97c01b404b8cfa 0x25402581db08d6 0x154400d89650b8e))) (q (q (w 0x19f40298573000a 0x2c34053401b804a 0x9dc54f807112a2 0x6c016808f035a) (w 0x14c00285510046 0xfc50080250cfa 0x114019401b804a 0x6c4d9806913ba)) (q (w 0x2cbc5514005800a 0x259408989768037 0x27744bc88450dce 0x1433e8053139e) (w 0x115c7ce81768067 0x3419a808f035a 0x1433e80530066 0x1cdc8304033804a)))) (q (q (q (w 0x6a407780f50446 0xde34d81db1996 0x23c13b82230111 0x40ed869b006e) (w 0x144e789dd1366 0x1e201bc033004a 0x26ca022c1550f5a 0xcc01b800d0476)) (q (w 0x9433e8053000a 0xb4c28e82d6800b 0xe0411a8a5f166e 0x27da019c0250642) (w 0x3dc08d4037800a 0x1aac878838100fa 0x181c16e404b804a 0x15c00a894880d3))) (q (q (w 0x28400185ed0602 0x12c03a80690ac6 0x1aac22080330272 0x154401b83210702) (w 0x28044e080250d9e 0x2702019c025007e 0x38400e82370272 0xf5c0428af7070e)) (q (w 0x10040bb8161074e 0xf6407f82bb080a 0xfc1c082db0c46 0x280405d8137004a) (w 0x24c05d8a2d00aa 0xfc019805313d2 0x764ee802506be 0xfc002806713e9))))))) (q (q (q (q (q (q (w 0x2b145384033804a 0xf6c22382010eda 0x1a41ee857d059a 0x193c30381431fca) (w 0x1b3c4ad894b0d3e 0x10a01bc0250046 0x7401689e90222 0x16d48088fb08087)) (q (w 0x181c03481e71ef2 0xdc079897512c6 0x6c54f80330086 0x941c08023007e) (w 0x74047802d0642 0x9401183168037 0x26cc00d89dc803b 0xa44e7401b81a6))) (q (q (w 0x1400d87b90053 0x3aec5454033804a 0x4ac0c883a70072 0x2c4f48e5713fa) (w 0x27dc4d980010406 0x1400d89cf0bf6 0xcc0478469004a 0x25941d9834a8067)) (q (w 0xa2411f81f315a6 0x88c0c881bb0072 0x1a6c72b89fd0166 0x80c00589e9011e) (w 0x17ec4fb80290002 0x8c3dc89cf0c6e 0xcc01280050036 0x1e8c01a400b93ba)))) (q (q (q (w 0x3ac005401b8016 0xc0425187188053 0x18fc304855f0ee2 0x854099810b160e) (w 0xe044fb8321139e 0x944b28023000a 0x2f400e89fc8067 0xc12a89f11402)) (q (w 0x1544141802d0036 0x259412f89770066 0x2c047802914a6 0x49c4fe401b800a) (w 0x15ac2d7863f0a0a 0x942a380230f46 0x760058283159e 0x74500805706d1))) (q (q (w 0x30c0018acf0206 0x27042a882830062 0x2c2b9801b001a 0x23d4500401b804a) (w 0x273c014812712ca 0x754352802d13fa 0x8c4fb801b1cae 0x941c0800b000a)) (q (w 0x273c47a89648037 0x6c02c804d0052 0x9400580230702 0xb54042401b9366) (w 0x6c0ad87b7000a 0x23c848401d8016 0x34141882c8053 0x4244047801c801b))))) (q (q (q (q (w 0x6a00ec01b0016 0x27a4006800b0052 0x940058005003a 0x137c80e40058036) (w 0x36ac2149059090e 0x21c0fe400b88ae 0x6e04681fc801b 0x8c4bb8f491291)) (q (w 0x7d48c88af6803b 0x25dc4d983150462 0x9400283850ae6 0x346c21b402993ee) (w 0x74c4cb84eb08a2 0x240ac88111bbe 0x352a004c4570f66 0x36c400e854d0bfe))) (q (q (w 0x766d784f30a62 0x43408f84cf0e69 0x246409b83750592 0x35407d883910b2) (w 0xcbc0e789f112ca 0x744fe8285051e 0x25dc4d983210a4a 0x4400589cf13d2)) (q (w 0x3b8c004800d001e 0x141c280290cfa 0xbf2005c0250046 0x9400283850ae6) (w 0x37a00ec00b00c2 0xa65e18f391dc6 0x1cf44f8840915e9 0x16401489fd050a)))) (q (q (q (w 0x189c00e8bc31e72 0x2e49180050016 0x760128005130e 0x34245842b13e1) (w 0x3b8c22b8009001e 0x2c35c869b003a 0x6a004c025000a 0x185c0d9875f1442)) (q (w 0x241c888210a5a 0x2c34d86bf13fa 0x126a004c025000a 0xa1c092849f15a2) (w 0x26f44f7400b8e82 0x94002838513ea 0x88423e8a52801b 0x1e1430e8d150b12))) (q (q (w 0x1b6c022849f0ef2 0x1eb40aa800501ba 0x28c098401b8012 0x1e2c05a8217101a) (w 0x1c6c21187ff015e 0x216457f902d093e 0x1eb40aa8005079e 0x156a00ec7a10012)) (q (w 0x2b4c10a81290a42 0x1f3411883850ae6 0xa60128005139e 0x454073805b0385) (w 0x4140a4861504ba 0xa400e80b31402 0x6c4e789fd0f9a 0x26f419089f1005a)))))) (q (q (q (q (q (w 0x27a44fb89b3167a 0xe1400481bf08d2 0x760128023000a 0x5bc07f81cd0009) (w 0x55450c8a930d92 0x1ecc02284571dc6 0x432c24740298012 0x2c1c2ad89510b5e)) (q (w 0x3fc01489a71346 0x14ec50c816f096e 0x364402280b50efe 0x1ecc771845714a2) (w 0x760048155003a 0x2592014c619005d 0x15cc02c813f15ce 0x9a017c02508d2))) (q (q (w 0xbc4a8816711ea 0x74313889b0052 0x15cc00283850046 0x76012800902aa) (w 0x1afc4fe801b1f3d 0x2a4a00dc025000a 0x3b8c22b80451432 0x2434d801b0f66)) (q (w 0x7456a80c08037 0x240aa87ad0036 0x18d406c90228013 0x16bc26184b5159e) (w 0x279c24f85671736 0x186430f861d0056 0x1e9c1ec82e30bfe 0x8c4fa800d167a)))) (q (q (q (w 0x5540048005004a 0x437c158400d8a8e 0x1e8c40b80250ad6 0x28d438b812e8037) (w 0x13942f282e30f06 0x17ac6df84170c3e 0x205c3d1890b0036 0x5540048547001a)) (q (w 0xf740fa8a4e801b 0x344bb8525062a 0x48459e8eb912ca 0x15cc02c89f71402) (w 0x9400283850012 0xecc2f6400d8642 0x3d343d3814b1736 0x186430f861d002e))) (q (q (w 0x15cc002838505c6 0x27c400bc009004a 0x26f44bb813707b2 0x27dc18a8731167a) (w 0xe142b9800d0042 0x361908025000a 0x71c0108f1500b1 0x15cc1c2831503a2)) (q (w 0x2cf400480251382 0x160c058401b800a 0x4843d080b705c6 0x5c00480591402) (w 0xf644f8801b12ee 0x1cc459e89bd026e 0xc8400689f713fa 0x26cc0128005070a))))) (q (q (q (q (w 0x17c170816e801b 0x2c6456787b309ca 0x97c5ab40178a8e 0x36fc22e8417129e) (w 0x3ae43d1856b0b5e 0x2b3c01280231402 0x6e00685471632 0x1c0c2cf81e114e1)) (q (w 0x70407487dd0fc6 0x35407d81230396 0xf6c1b289f1032e 0x108400880cb07ba) (w 0x5c09b8abb05b6 0x3400489c112ee 0xe1400d80210c4e 0x460128023000a))) (q (q (w 0x1b84007803b0121 0xecc06a4017818a 0x1e9c00b896513e2 0x13940b7849f1d56) (w 0x6c00881550f76 0x2b3c3d980050012 0x4600685471632 0xa544fe401780b2)) (q (w 0x10424f89f11456 0x94002805f054e 0x6e2a387470f66 0xa5444a882113f9) (w 0x32c3f389f1093e 0x27a43a3801b1576 0x340128005002e 0x482008c0110a8e)))) (q (q (q (w 0x16400bc0110012 0x27f403689648037 0x141c289cf11ea 0x5c00d89e90046) (w 0x273a00ec0250022 0x73c4bb40118022 0x94002801d0022 0x4600d800d0cfa)) (q (w 0x446ba801713d1 0x5ca006c9b3001a 0x4074567898f13ca 0x3c3416384e5132e) (w 0x4840ad87b70a8e 0x4600680090c4e 0xfac2948337009d 0x4600889e8802f))) (q (q (w 0x286c24f809f01b5 0x4d44e4845d061e 0x3c8058bc705be 0x30540ba81570122) (w 0x240028011054e 0x5c006815b0f6e 0x2407c800d02b6 0x2802004c025000a)) (q (w 0x3601280090432 0xc9420a90a51ed5 0x336c496834d0eea 0x94002838503f6) (w 0x5e00489dc8023 0xe1416d82bd00b9 0x6e1908025000a 0x350c53881e917dd))))))))) (q (q (q (q (q (q (q (w 0x1db41818dff158a 0xb342be8f7906ca 0x181c1a883dd0842 0x8451281430676) (w 0x940118005070a 0x27dc4be800a803b 0x89c4bb89c112ca 0x158c69981371606)) (q (w 0x7ec4de80d506b6 0xe1401083210232 0x5c00e8025000a 0x140c1ae400b8aa2) (w 0x24545818709058a 0x18540a883d506ca 0x29c1938101020e 0x2c1208ae50b8e))) (q (q (w 0x5c4bd802113fa 0x8c00283850642 0x546a1400b804a 0x28418183011bfe) (w 0xeac03a8563027a 0x141c280210642 0x170c0714015804a 0xb3469886050c2a)) (q (w 0x5403e801b00fe 0x8c00283850042 0x125a013c01d004a 0x7b42cd87cb025a) (w 0xb14436826b00de 0x2c0c0fc83d5104a 0x9c114835b1fb2 0x141c2832112f6)))) (q (q (q (w 0x9e00e80250046 0x7ec06a835b0029 0xc840128005070a 0x4ec2bc8634802b) (w 0x24542108709094e 0x41c30a83d506ca 0x171c1d980a70202 0x2c00a802715ca)) (q (w 0xe14190897b0042 0x740128023000a 0x25ba005c551002e 0x309a00ac96b005a) (w 0x4c4e389c1005a 0x4f40fc830301fe 0x1d42b180a1026e 0x1241c280210642))) (q (q (w 0x7401280050016 0x392009c551002e 0x18143e486150b86 0x1cc41668d310a8a) (w 0x1f400d811b00fe 0xc844bd80210026 0x940118005070a 0x4e2a88017003a)) (q (w 0x9ac2858fd906b1 0xbc43de822906b6 0x141c2832112f6 0x27200dc0250046) (w 0x9e01280230766 0x51c06888891a99 0x4c0fd80fb181a 0x2c024801b004e))))) (q (q (q (q (w 0xe14190897b003a 0x5c0128023000a 0xd8465c400b8aa2 0xcec44981431ef2) (w 0xe140108a2507ba 0x27f2009c025000a 0xd8c00985ff1002 0x2c4f4846900aa)) (q (w 0x140068017037e 0x259200dc009004a 0xc6c188830509de 0x35413483a70806) (w 0x6c4fe81191042 0x141c28a2507b2 0x3400b800b13d2 0x20c4bb401b804a))) (q (q (w 0x2c4f4801b13fa 0x18341b6401b801a 0x11a402a83630026 0xcec1ee87310232) (w 0x840df8a250286 0xe1400d86e5002e 0x2c4f480050046 0x4e0068009004a)) (q (w 0x252421890e3001d 0x1e9c06b85ef0a26 0x27c44b285ed12ee 0x141c280230f72) (w 0x6200ec119004a 0x6641580250046 0x10ec00c86ff0b99 0x16c1ea88cf0c36)))) (q (q (q (w 0xc9c07f8101020e 0x46400e8ae50766 0x5c4bd85510026 0xe1400d86e50642) (w 0x2c4f480050046 0x2e4d9800d004a 0x5a009c6371401 0x2e012800b0102)) (q (w 0x6e0928ae102e1 0xa6200ec8230fe5 0x147c557832d003e 0x2b4007401f8172) (w 0x284c04d8097065a 0xe8a007c15d0316 0x18847a6850f201e 0x3e00787a70dc2))) (q (q (w 0x2e41838b7b0281 0x574007851f003e 0x494004897702a6 0x27ec6bd8b0a801f) (w 0x9400b803f0016 0x8c3038510803f 0x11da010c025002e 0x141c03780ed0b9e)) (q (w 0x14005894912ee 0xf2c4f94029802e 0x1bc23b8409188e 0x3341f1815315de) (w 0x2401489731286 0x84002800b06be 0xa64f4802d014a 0xff4087808b1779)))))) (q (q (q (q (q (w 0x280c3ba85a48057 0x141c2801700e6 0x1b1407e402f804a 0x2f2c160802f13ee) (w 0xc6ca802b074e 0x9400b80010016 0x27f2015c9fd018e 0x2940158607001e)) (q (w 0x5c005801f0052 0x35c4a3400f93d2 0x141c287b9023a 0x9400b803f0046) (w 0x5b200fc7a70caa 0x540a9846b225a 0x2c49c8c7f022e 0x940028385002e))) (q (q (w 0x252200ac743024a 0x19543dc801501ae 0x8c00283850f4e 0x7200ac02d004a) (w 0xfc00ec00b0f72 0x543a18025002e 0xbea007c9e9001e 0xd7c4df81710132)) (q (w 0x6c4e04015824a 0xe9c00840298016 0x44bb89f1008e 0xae0058025002e) (w 0x25cc0378b6508d5 0x8401589ed1286 0x941c2800b0052 0x19740de4021800a)))) (q (q (q (w 0x1fca015c09b0626 0xb600580211af6 0xff4031802b1779 0x4448383a70496) (w 0x418d89f103f6 0x8c1c28017024a 0x2c0638005004a 0x84014802d13fa)) (q (w 0x112a008c00f13d2 0x24946a280750b86 0x33941678c0d028e 0x6c4db8b2103f6) (w 0xfc000800b002a 0x940118385002e 0x27ba00ac743000a 0xe1463b8947063a))) (q (q (w 0x9aa00dc025000a 0x28ec03786ff056a 0xd7c49f8c811c5a 0x8c00b87430016) (w 0x860128005070a 0x33940da83a704e9 0xe143dc801b0042 0x1d0c0128023000a)) (q (w 0x92010c9e90a0a 0x1d0c00a8021003a 0x27a401f800f0022 0x285a007c025002e) (w 0x4604c82ef1dfa 0x2a007c00f12c9 0x3e4b2800f04f6 0xfc0058011137d))))) (q (q (q (q (w 0x462008c025002e 0x400883b300ca 0x5c0078005070a 0x8b43444011804a) (w 0x6200ac44100f6 0x1bfc7ff82f108fe 0x66282802709f2 0x5a00dc01f0035)) (q (w 0x27da00ac005002a 0x1bdc00ec9f10556 0x5416c81f3014e 0x52430a80cf0ed6) (w 0x3c1d985c712e2 0x940118005070a 0x27f44f48011001a 0x29c08381010032))) (q (q (w 0x341d985c70e5a 0x141c289e90022 0x3c01280170046 0x1dd4204814a802b) (w 0xe142208a0308ea 0x5c0128011000a 0x2aa00cc00f0766 0x644fb801d0212)) (q (w 0xbbc40080630bfe 0x400580031042 0x341d980150cfe 0x141c28017001e) (w 0x19fc4f880250046 0xe14007800d0766 0x27f40128023000a 0x264505801a8007)))) (q (q (q (w 0x4401f800b05de 0xc3a18017004a 0x1a5c03b82ee801b 0x1ee43d380d71292) (w 0x8c00283850016 0x27c400180250022 0x3c00683b30cfe 0x940118005070a)) (q (w 0x9400b8001139e 0x1ae436181188003 0xe00280250002 0x2005c0090026) (w 0x360128005130e 0x78c24f84e301e1 0x18d403185ff1b4e 0x12846cb83d904c6))) (q (q (w 0xd0c09b8b03007a 0x158c13984091c92 0x414190897b12ee 0x1443738ad30292) (w 0x26cc422812b0f9a 0x3400b89cf0166 0x1b0c34d83850046 0x1400086b90d7e)) (q (w 0x2c3ea80250006 0x3e2fd89e8801b 0x940018009001a 0x1407c8000801b) (w 0x273a006c00d004a 0x10e48a940118006 0x3fbc54881e90af6 0x27dc19c80ed12ee))))))) (q (w 0x16fc02889fd0812 0x8c00b80110a7a 0x1ab435c86bf0d86 0x2401280050002) (w 0xc007800b001a 0x1ae44f88009004a 0x1c01280050002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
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
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3210,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z901,(R (R Z4167 u63 63) u127 127),Z901,Z901⟩,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2383⟩,⟨⟨Z177,Z3495,Z177,Z177⟩,(R Z1036 u92 92),Z1854,Z2610⟩,⟨⟨Z465,Z3757,Z465,Z465⟩,Z1215,Z2025,Z2768⟩,⟨⟨(R Z642 u5 5),Z4025,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1398,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 Z3310 96),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z932 u81 81),Z1749,(R Z2429 u127 127)⟩,⟨⟨Z290,Z3548,Z290,Z290⟩,(R u21 Z1080 21),Z1905,Z2650⟩,⟨⟨(R u76 Z496 76),Z3854,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u57 Z1239 57),Z2048,(R Z2801 u117 117)⟩,⟨⟨Z683,Z4053,Z683,Z683⟩,(R u85 Z1490 85),(R u101 Z2304 101),(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3375,(R u1 Z92 1),(R u1 Z92 1)⟩,Z968,Z1773,Z2463⟩,⟨⟨(R Z348 u69 69),Z3612,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1129,(R u101 Z1939 101),Z2666⟩,⟨⟨Z530,Z3911,Z530,Z530⟩,Z1296,(R u57 Z2074 57),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z727,(R (R Z4113 u63 63) u127 127),Z727,Z727⟩,Z1533,Z2342,(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨⟨Z139,Z3430,Z139,Z139⟩,Z1005,Z1811,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z406,Z3665,Z406,Z406⟩,(R u85 Z1167 85),(R u101 Z1987 101),Z2688⟩,⟨⟨Z555,Z3958,Z555,Z555⟩,Z1353,Z2150,Z2907⟩,⟨⟨(R Z774 u80 80),Z4134,(R Z774 u80 80),(R Z774 u80 80)⟩,(R (R Z1577 u32 32) u63 63),Z2367,Z3174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3278,(R u65 Z19 65),(R u65 Z19 65)⟩,Z920,Z1712,Z2391⟩,⟨⟨Z183,Z3503,Z183,Z183⟩,(R Z1041 u92 92),Z1867,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z477,Z3773,Z477,Z477⟩,(R u96 Z1219 96),Z2030,(R Z2776 u53 53)⟩,⟨⟨Z647,Z4031,Z647,Z647⟩,(R u21 Z1449 21),(R Z2218 u108 108),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3319,(R u65 Z64 65),(R u65 Z64 65)⟩,Z941,Z1753,Z2437⟩,⟨⟨Z300,Z3559,Z300,Z300⟩,(R u21 Z1085 21),(R u37 Z1910 37),Z2654⟩,⟨⟨(R u76 Z500 76),Z3870,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u57 Z1251 57),Z2052,Z2806⟩,⟨⟨Z690,Z4057,Z690,Z690⟩,Z1506,(R u101 Z2320 101),(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3382,(R u1 Z103 1),(R u1 Z103 1)⟩,Z972,Z1784,(R (R Z2486 u80 80) u108 108)⟩,⟨⟨Z363,Z3635,Z363,Z363⟩,(R u21 Z1133 21),Z1958,Z2676⟩,⟨⟨(R Z534 u12 12),(R (R Z3917 u63 63) u127 127),(R Z534 u12 12),(R Z534 u12 12)⟩,(R (R Z1312 u58 58) u154 154),(R u121 Z2096 121),Z2875⟩,⟨⟨Z731,Z4120,Z731,Z731⟩,(R u96 Z1539 96),Z2346,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z151,Z3446,Z151,Z151⟩,(R Z1013 u148 148),Z1818,Z2579⟩,⟨⟨(R u1 Z415 1),Z3689,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1171 85),(R u101 Z1997 101),Z2692⟩,⟨⟨Z564,Z3965,Z564,Z564⟩,(R (R Z1364 u59 59) u155 155),(R Z2165 u108 108),Z2911⟩,⟨⟨Z786,(R (R Z4140 u63 63) u127 127),Z786,Z786⟩,(R u96 Z1584 96),Z2371,(R (R Z3181 u58 58) u190 190)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3302,Z35,Z35⟩,Z924,Z1726,(R Z2408 u63 63)⟩,⟨⟨Z190,Z3519,Z190,Z190⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1873 37),Z2642⟩,⟨⟨(R Z481 u12 12),Z3814,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u96 Z1223 96),Z2034,Z2791⟩,⟨⟨(R Z666 u69 69),Z4039,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u21 Z1462 21),Z2222,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3325,(R u65 Z68 65),(R u65 Z68 65)⟩,Z945,Z1758,Z2444⟩,⟨⟨Z331,Z3601,Z331,Z331⟩,(R u85 Z1106 85),(R u37 Z1914 37),Z2658⟩,⟨⟨Z504,Z3896,Z504,Z504⟩,(R u121 Z1268 121),Z2056,(R (R Z2827 u53 53) u63 63)⟩,⟨⟨Z715,Z4063,Z715,Z715⟩,Z1518,Z2330,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3390,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z983 u81 81),Z1796,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R Z375 u136 136),Z3642,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1143 21),(R u37 Z1969 37),Z2680⟩,⟨⟨(R u76 Z543 76),Z3945,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1333,Z2117,(R Z2884 u184 184)⟩,⟨⟨Z743,Z4124,Z743,Z743⟩,Z1544,Z2354,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3471,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1018,Z1831,Z2588⟩,⟨⟨(R u65 Z434 65),Z3696,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1189,Z2009,Z2697⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z3974,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,Z1387,(R Z2169 u108 108),(R u57 Z2926 57)⟩,⟨⟨(R (R Z803 u12 12) u32 32),(R (R Z4147 u63 63) u127 127),(R (R Z803 u12 12) u32 32),(R (R Z803 u12 12) u32 32)⟩,Z1596,Z2375,Z3188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u96 Z3306 96),(R u1 Z40 1),(R u1 Z40 1)⟩,Z928,Z1732,Z2415⟩,⟨⟨Z285,Z3525,Z285,Z285⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1889 101),Z2646⟩,⟨⟨(R u76 Z489 76),Z3821,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1227,Z2044,Z2795⟩,⟨⟨Z671,Z4046,Z671,Z671⟩,(R u85 Z1481 85),(R u37 Z2287 37),(R u121 Z2973 121)⟩⟩,⟨⟨⟨Z87,Z3352,Z87,Z87⟩,(R Z957 u17 17),Z1765,(R (R Z2458 u44 44) u176 176)⟩,⟨⟨Z335,Z3608,Z335,Z335⟩,(R u85 Z1110 85),(R u101 Z1935 101),Z2662⟩,⟨⟨Z524,Z3906,Z524,Z524⟩,(R u121 Z1280 121),Z2061,Z2839⟩,⟨⟨(R Z720 u80 80),Z4107,(R Z720 u80 80),(R Z720 u80 80)⟩,(R Z1524 u32 32),Z2336,Z3052⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3418,(R u65 Z127 65),(R u65 Z127 65)⟩,Z990,Z1800,Z2548⟩,⟨⟨(R Z401 u80 80),Z3649,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u85 Z1156 85),(R u37 Z1973 37),Z2684⟩,⟨⟨(R u76 Z547 76),Z3952,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1338 u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2898⟩,⟨⟨Z767,Z4130,Z767,Z767⟩,Z1553,Z2361,Z3162⟩⟩,⟨⟨⟨Z173,Z3488,Z173,Z173⟩,Z1027,(R (R Z1844 u44 44) u164 164),Z2592⟩,⟨⟨(R u65 Z447 65),Z3752,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1201,Z2019,Z2764⟩,⟨⟨Z619,Z4017,Z619,Z619⟩,(R Z1391 u92 92),Z2188,(R u121 Z2930 121)⟩,⟨⟨Z897,Z4162,Z897,Z897⟩,(R u96 Z1641 96),Z2379,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3264,(R u1 Z5 1),(R u1 Z5 1)⟩,Z903,(R u96 (R Z1656 u80 80) 96),Z2386⟩,⟨⟨(R u76 Z178 76),Z3496,(R u76 Z178 76),(R u76 Z178 76)⟩,(R Z1037 u92 92),Z1860,Z2613⟩,⟨⟨Z466,Z3765,Z466,Z466⟩,(R u96 Z1216 96),Z2026,Z2770⟩,⟨⟨(R Z643 u5 5),Z4026,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1403,Z2213,(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z3311 u127 127),(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z933 u81 81),Z1750,(R Z2432 u127 127)⟩,⟨⟨Z293,Z3550,Z293,Z293⟩,(R u21 Z1081 21),(R u37 Z1906 37),Z2651⟩,⟨⟨(R u76 Z497 76),Z3865,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u57 Z1242 57),Z2049,(R Z2802 u117 117)⟩,⟨⟨Z684,Z4054,Z684,Z684⟩,(R u85 Z1493 85),(R u101 Z2311 101),(R u121 Z2978 121)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3376,(R u1 Z100 1),(R u1 Z100 1)⟩,Z969,Z1774,(R Z2482 u108 108)⟩,⟨⟨(R Z349 u69 69),Z3613,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1130 21),(R u101 Z1940 101),Z2667⟩,⟨⟨Z531,Z3914,Z531,Z531⟩,Z1305,(R u57 Z2076 57),Z2859⟩,⟨⟨Z728,Z4114,Z728,Z728⟩,Z1536,Z2343,(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨⟨Z141,Z3441,Z141,Z141⟩,(R Z1010 u148 148),(R Z1813 u97 97),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u1 Z408 1),Z3666,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1168 85),(R u101 Z1988 101),Z2689⟩,⟨⟨Z556,Z3959,Z556,Z556⟩,Z1355,Z2160,Z2908⟩,⟨⟨(R Z775 u80 80),Z4137,(R Z775 u80 80),(R Z775 u80 80)⟩,(R (R Z1578 u32 32) u63 63),Z2368,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3281,(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,Z1723,Z2395⟩,⟨⟨(R u76 Z184 76),Z3505,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1044 21),(R Z1868 u108 108),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z478,Z3774,Z478,Z478⟩,Z1220,Z2031,(R Z2777 u53 53)⟩,⟨⟨Z648,(R (R Z4033 u63 63) u127 127),Z648,Z648⟩,(R u21 Z1452 21),(R Z2219 u108 108),(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3321,(R u65 Z65 65),(R u65 Z65 65)⟩,Z942,Z1754,Z2438⟩,⟨⟨Z317,Z3560,Z317,Z317⟩,(R u85 Z1103 85),(R u37 Z1911 37),Z2655⟩,⟨⟨(R u76 Z501 76),Z3871,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u57 Z1254 57),Z2053,Z2812⟩,⟨⟨(R Z695 u142 142),Z4058,(R Z695 u142 142),(R Z695 u142 142)⟩,Z1507,(R u101 Z2322 101),(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3384,(R u1 Z104 1),(R u1 Z104 1)⟩,Z979,Z1785,(R (R Z2487 u80 80) u108 108)⟩,⟨⟨Z370,Z3637,Z370,Z370⟩,(R u21 Z1140 21),(R u37 Z1959 37),Z2677⟩,⟨⟨(R u76 Z539 76),Z3940,(R u76 Z539 76),(R u76 Z539 76)⟩,(R (R Z1313 u58 58) u154 154),(R u121 Z2100 121),(R Z2880 u184 184)⟩,⟨⟨Z734,Z4121,Z734,Z734⟩,(R u96 Z1540 96),Z2348,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z154,Z3449,Z154,Z154⟩,(R Z1014 u148 148),Z1819,Z2580⟩,⟨⟨(R u1 Z417 1),Z3690,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1180,(R u101 Z1998 101),Z2693⟩,⟨⟨(R u76 Z593 76),Z3969,(R u76 Z593 76),(R u76 Z593 76)⟩,(R (R Z1365 u59 59) u155 155),(R Z2166 u108 108),(R u57 Z2923 57)⟩,⟨⟨Z792,Z4141,Z792,Z792⟩,(R u96 Z1585 96),Z2372,(R (R Z3183 u58 58) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u96 Z3303 96),(R u1 Z37 1),(R u1 Z37 1)⟩,Z925,Z1727,Z2409⟩,⟨⟨Z247,Z3521,Z247,Z247⟩,(R u85 Z1060 85),(R u37 Z1875 37),Z2643⟩,⟨⟨(R Z483 u12 12),Z3816,(R Z483 u12 12),(R Z483 u12 12)⟩,Z1224,Z2035,Z2792⟩,⟨⟨(R Z668 u69 69),Z4041,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u21 Z1467 21),Z2276,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3327,(R u65 Z69 65),(R u65 Z69 65)⟩,Z946,(R Z1760 u97 97),Z2451⟩,⟨⟨Z332,Z3602,Z332,Z332⟩,(R u85 Z1107 85),(R u101 Z1932 101),Z2659⟩,⟨⟨Z505,Z3897,Z505,Z505⟩,(R u121 Z1271 121),Z2057,(R (R Z2830 u53 53) u63 63)⟩,⟨⟨Z716,(R (R Z4064 u63 63) u127 127),Z716,Z716⟩,Z1519,Z2332,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3412,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z985 u81 81),Z1797,(R u121 Z2516 121)⟩,⟨⟨(R Z376 u136 136),Z3644,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1144 21),(R u37 Z1970 37),Z2681⟩,⟨⟨(R u76 Z544 76),Z3949,(R u76 Z544 76),(R u76 Z544 76)⟩,(R Z1335 u92 92),Z2122,(R Z2885 u184 184)⟩,⟨⟨(R Z745 u143 143),Z4125,(R Z745 u143 143),(R Z745 u143 143)⟩,Z1545,Z2356,(R (R Z3155 u117 117) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3472,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1019,(R (R Z1839 u44 44) u164 164),Z2589⟩,⟨⟨(R u65 Z437 65),Z3742,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1192,Z2011,Z2698⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z3977,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R Z1388 u92 92),Z2170,(R u57 Z2927 57)⟩,⟨⟨Z883,Z4150,Z883,Z883⟩,(R Z1605 u127 127),Z2376,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3307,(R u1 Z42 1),(R u1 Z42 1)⟩,Z929,(R Z1734 u33 33),Z2417⟩,⟨⟨Z287,Z3545,Z287,Z287⟩,Z1076,(R u101 Z1891 101),Z2647⟩,⟨⟨Z491,Z3823,Z491,Z491⟩,(R u96 Z1228 96),Z2045,Z2796⟩,⟨⟨Z674,Z4047,Z674,Z674⟩,(R u85 Z1482 85),(R u37 Z2290 37),(R u121 Z2974 121)⟩⟩,⟨⟨⟨Z88,Z3353,Z88,Z88⟩,(R Z959 u17 17),Z1770,(R Z2459 u176 176)⟩,⟨⟨Z336,Z3609,Z336,Z336⟩,(R u85 Z1111 85),(R u101 Z1936 101),Z2663⟩,⟨⟨Z525,Z3907,Z525,Z525⟩,Z1288,Z2064,Z2842⟩,⟨⟨(R Z721 u80 80),Z4110,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u96 Z1527 96),Z2339,(R Z3100 u92 92)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3420,(R u65 Z128 65),(R u65 Z128 65)⟩,Z992,Z1801,Z2551⟩,⟨⟨(R Z403 u80 80),Z3651,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u85 Z1157 85),(R Z1983 u167 167),Z2685⟩,⟨⟨(R u76 Z548 76),Z3953,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1339,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2900⟩,⟨⟨(R Z771 u80 80),Z4131,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1565,Z2362,Z3166⟩⟩,⟨⟨⟨Z174,Z3489,Z174,Z174⟩,Z1028,Z1847,Z2593⟩,⟨⟨(R u65 Z450 65),Z3754,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1206 u32 32),Z2020,Z2765⟩,⟨⟨Z622,Z4018,Z622,Z622⟩,(R Z1392 u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2931 121)⟩,⟨⟨Z898,Z4163,Z898,Z898⟩,(R u96 Z1647 96),Z2380,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3275,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z906 u17 17),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2387⟩,⟨⟨(R u76 Z181 76),Z3500,(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1039 u92 92),(R Z1865 u108 108),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z469,Z3767,Z469,Z469⟩,(R u96 Z1217 96),Z2028,Z2771⟩,⟨⟨(R Z644 u5 5),Z4027,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1409,Z2214,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3317,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z934 u81 81),Z1751,(R Z2434 u127 127)⟩,⟨⟨(R Z296 u69 69),Z3551,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1083 21),(R u37 Z1907 37),Z2652⟩,⟨⟨(R u76 Z498 76),Z3866,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u57 Z1245 57),Z2050,(R Z2803 u117 117)⟩,⟨⟨Z687,Z4055,Z687,Z687⟩,Z1496,(R u101 Z2313 101),(R u121 Z2979 121)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3378,(R u1 Z101 1),(R u1 Z101 1)⟩,Z970,Z1775,(R (R Z2483 u80 80) u108 108)⟩,⟨⟨(R Z352 u69 69),Z3632,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1131 21),(R u101 Z1941 101),Z2674⟩,⟨⟨Z532,Z3915,Z532,Z532⟩,(R (R Z1310 u58 58) u154 154),(R u57 Z2080 57),Z2860⟩,⟨⟨Z729,Z4116,Z729,Z729⟩,(R u96 Z1537 96),Z2344,Z3105⟩⟩,⟨⟨⟨Z147,Z3443,Z147,Z147⟩,(R Z1011 u148 148),(R Z1814 u97 97),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u1 Z411 1),Z3668,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1169 85),(R u101 Z1995 101),Z2690⟩,⟨⟨Z557,(R (R Z3960 u63 63) u127 127),Z557,Z557⟩,Z1358,Z2161,Z2909⟩,⟨⟨Z779,Z4138,Z779,Z779⟩,(R u96 Z1580 96),Z2369,(R (R Z3179 u58 58) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3288 u32 32) u63 63),(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,Z1724,Z2400⟩,⟨⟨(R u76 Z185 76),Z3506,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u21 Z1046 21),(R Z1869 u108 108),Z2630⟩,⟨⟨Z479,Z3810,Z479,Z479⟩,Z1221,Z2032,(R Z2778 u53 53)⟩,⟨⟨Z650,Z4034,Z650,Z650⟩,(R u21 Z1456 21),(R Z2220 u108 108),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3322,(R u65 Z66 65),(R u65 Z66 65)⟩,Z943,Z1755,Z2439⟩,⟨⟨(R Z323 u5 5),Z3598,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1104 85),(R u37 Z1912 37),Z2656⟩,⟨⟨Z502,Z3872,Z502,Z502⟩,(R Z1256 u17 17),Z2054,Z2813⟩,⟨⟨(R Z696 u142 142),Z4061,(R Z696 u142 142),(R Z696 u142 142)⟩,Z1510,Z2325,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3385,(R u65 Z115 65),(R u65 Z115 65)⟩,Z980,(R Z1788 u33 33),Z2488⟩,⟨⟨Z373,Z3639,Z373,Z373⟩,(R u21 Z1141 21),(R u37 Z1960 37),Z2678⟩,⟨⟨(R u76 Z541 76),Z3943,(R u76 Z541 76),(R u76 Z541 76)⟩,(R (R Z1314 u58 58) u154 154),(R u121 Z2102 121),(R Z2881 u184 184)⟩,⟨⟨Z740,Z4122,Z740,Z740⟩,(R u96 Z1541 96),Z2349,(R (R Z3129 u53 53) u63 63)⟩⟩,⟨⟨⟨Z157,Z3469,Z157,Z157⟩,(R Z1015 u148 148),Z1822,Z2583⟩,⟨⟨(R u1 Z420 1),Z3691,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1182,(R u101 Z1999 101),Z2694⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z3972,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R (R Z1366 u59 59) u155 155),(R Z2167 u108 108),(R u57 Z2924 57)⟩,⟨⟨(R (R Z798 u12 12) u32 32),Z4144,(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,(R u96 Z1587 96),Z2373,(R (R Z3184 u58 58) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3304,(R u1 Z38 1),(R u1 Z38 1)⟩,Z926,Z1728,Z2412⟩,⟨⟨(R Z272 u5 5),Z3522,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1062 85),(R u37 Z1879 37),Z2644⟩,⟨⟨(R u76 Z486 76),Z3817,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u96 Z1225 96),Z2042,Z2793⟩,⟨⟨(R Z669 u69 69),Z4042,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1470 u157 157),(R u37 Z2278 37),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3328,(R u65 Z70 65),(R u65 Z70 65)⟩,Z954,(R Z1761 u97 97),(R (R Z2456 u44 44) u176 176)⟩,⟨⟨Z333,Z3603,Z333,Z333⟩,(R u85 Z1108 85),(R u101 Z1933 101),Z2660⟩,⟨⟨Z510,Z3901,Z510,Z510⟩,(R u121 Z1274 121),Z2058,(R (R Z2832 u53 53) u63 63)⟩,⟨⟨(R Z718 u80 80),Z4103,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1520,Z2333,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3415,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z988 u81 81),Z1798,Z2541⟩,⟨⟨(R Z377 u136 136),Z3645,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u21 Z1145 21),(R u37 Z1971 37),Z2682⟩,⟨⟨(R u76 Z545 76),Z3950,(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1336 u92 92),Z2124,Z2893⟩,⟨⟨(R Z748 u143 143),Z4126,(R Z748 u143 143),(R Z748 u143 143)⟩,Z1546,Z2358,Z3158⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3473,(R Z165 u12 12),(R Z165 u12 12)⟩,Z1021,(R (R Z1842 u44 44) u164 164),Z2590⟩,⟨⟨(R u65 Z441 65),Z3746,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1194,Z2016,Z2699⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z3979,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,(R Z1389 u92 92),Z2181,(R u57 Z2928 57)⟩,⟨⟨Z894,Z4152,Z894,Z894⟩,(R u96 Z1634 96),Z2377,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u96 Z3308 96),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z930 u81 81),(R Z1735 u33 33),Z2421⟩,⟨⟨Z288,Z3546,Z288,Z288⟩,(R u21 Z1077 21),(R u101 Z1895 101),Z2648⟩,⟨⟨Z492,Z3824,Z492,Z492⟩,Z1231,Z2046,Z2797⟩,⟨⟨Z677,Z4048,Z677,Z677⟩,(R u85 Z1487 85),(R u37 Z2296 37),(R u121 Z2975 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3359,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z962 u17 17),Z1771,(R (R Z2460 u44 44) u176 176)⟩,⟨⟨Z343,Z3610,Z343,Z343⟩,(R u85 Z1112 85),(R u101 Z1937 101),Z2664⟩,⟨⟨Z528,Z3909,Z528,Z528⟩,Z1293,(R u57 Z2067 57),(R (R Z2853 u117 117) u127 127)⟩,⟨⟨(R Z723 u80 80),Z4111,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u96 Z1529 96),Z2340,(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3424,(R u65 Z129 65),(R u65 Z129 65)⟩,Z995,Z1808,Z2554⟩,⟨⟨(R Z404 u80 80),Z3661,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u85 Z1159 85),(R u101 Z1985 101),Z2686⟩,⟨⟨Z550,Z3954,Z550,Z550⟩,(R Z1340 u92 92),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2902⟩,⟨⟨(R Z772 u80 80),(R (R Z4132 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1570,Z2365,Z3167⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3491,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1031,Z1848,Z2594⟩,⟨⟨Z455,Z3755,Z455,Z455⟩,(R u96 Z1213 96),Z2022,Z2766⟩,⟨⟨Z624,Z4022,Z624,Z624⟩,Z1393,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2932 121)⟩,⟨⟨Z899,(R (R Z4164 u63 63) u127 127),Z899,Z899⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2381,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3276,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z908 u17 17),(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2389⟩,⟨⟨(R u76 Z182 76),Z3501,(R u76 Z182 76),(R u76 Z182 76)⟩,(R Z1040 u92 92),(R Z1866 u108 108),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z476,Z3769,Z476,Z476⟩,Z1218,Z2029,Z2773⟩,⟨⟨Z645,Z4030,Z645,Z645⟩,Z1447,(R Z2217 u108 108),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3318,(R u65 Z63 65),(R u65 Z63 65)⟩,Z936,Z1752,Z2435⟩,⟨⟨(R Z298 u69 69),Z3553,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1084 21),(R u37 Z1908 37),Z2653⟩,⟨⟨(R u76 Z499 76),Z3868,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u57 Z1248 57),Z2051,(R Z2804 u117 117)⟩,⟨⟨Z688,Z4056,Z688,Z688⟩,Z1500,(R u101 Z2317 101),(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3380,(R u1 Z102 1),(R u1 Z102 1)⟩,Z971,Z1782,(R (R Z2484 u80 80) u108 108)⟩,⟨⟨Z353,Z3633,Z353,Z353⟩,(R u21 Z1132 21),Z1957,Z2675⟩,⟨⟨(R Z533 u12 12),Z3916,(R Z533 u12 12),(R Z533 u12 12)⟩,(R (R Z1311 u58 58) u154 154),(R u121 Z2093 121),Z2874⟩,⟨⟨Z730,Z4117,Z730,Z730⟩,(R u96 Z1538 96),Z2345,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z148,Z3445,Z148,Z148⟩,(R Z1012 u148 148),(R Z1817 u97 97),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u1 Z414 1),Z3670,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1170 85),(R u101 Z1996 101),Z2691⟩,⟨⟨Z558,Z3964,Z558,Z558⟩,(R (R Z1363 u59 59) u155 155),(R Z2164 u108 108),Z2910⟩,⟨⟨Z781,Z4139,Z781,Z781⟩,(R u96 Z1582 96),Z2370,(R (R Z3180 u58 58) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3301,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z923,Z1725,(R Z2406 u63 63)⟩,⟨⟨(R u76 Z187 76),Z3517,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u21 Z1050 21),(R Z1870 u108 108),Z2641⟩,⟨⟨(R Z480 u12 12),Z3813,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u96 Z1222 96),Z2033,Z2790⟩,⟨⟨(R Z665 u69 69),Z4038,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u21 Z1461 21),(R Z2221 u108 108),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3323,(R u65 Z67 65),(R u65 Z67 65)⟩,Z944,Z1756,Z2443⟩,⟨⟨(R Z326 u5 5),Z3599,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1105 85),(R u37 Z1913 37),Z2657⟩,⟨⟨Z503,Z3892,Z503,Z503⟩,(R u121 Z1265 121),Z2055,Z2816⟩,⟨⟨Z705,Z4062,Z705,Z705⟩,Z1517,Z2329,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3388,(R u65 Z116 65),(R u65 Z116 65)⟩,Z982,(R Z1791 u33 33),(R u57 Z2490 57)⟩,⟨⟨(R Z374 u136 136),Z3641,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u21 Z1142 21),(R u37 Z1961 37),Z2679⟩,⟨⟨(R u76 Z542 76),Z3944,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1319,(R u121 Z2106 121),(R Z2882 u184 184)⟩,⟨⟨Z742,(R (R Z4123 u63 63) u127 127),Z742,Z742⟩,(R u96 Z1542 96),Z2353,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z160,Z3470,Z160,Z160⟩,Z1016,Z1825,Z2586⟩,⟨⟨(R Z429 u137 137),Z3694,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1188,(R u101 Z2000 101),Z2696⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z3973,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,Z1384,Z2168,(R u57 Z2925 57)⟩,⟨⟨(R (R Z800 u12 12) u32 32),Z4146,(R (R Z800 u12 12) u32 32),(R (R Z800 u12 12) u32 32)⟩,Z1591,Z2374,Z3187⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u96 Z3305 96),(R u1 Z39 1),(R u1 Z39 1)⟩,Z927,Z1729,Z2413⟩,⟨⟨Z284,Z3524,Z284,Z284⟩,(R u85 Z1066 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2645⟩,⟨⟨(R u76 Z488 76),Z3820,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u96 Z1226 96),Z2043,Z2794⟩,⟨⟨(R Z670 u69 69),Z4043,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1475 85),(R u37 Z2284 37),(R u121 Z2945 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3351,(R u65 Z71 65),(R u65 Z71 65)⟩,Z956,(R Z1763 u97 97),(R (R Z2457 u44 44) u176 176)⟩,⟨⟨Z334,Z3604,Z334,Z334⟩,(R u85 Z1109 85),(R u101 Z1934 101),Z2661⟩,⟨⟨Z512,Z3902,Z512,Z512⟩,(R u121 Z1277 121),Z2060,Z2838⟩,⟨⟨(R Z719 u80 80),Z4106,(R Z719 u80 80),(R Z719 u80 80)⟩,(R Z1521 u32 32),Z2335,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3417,(R u65 Z126 65),(R u65 Z126 65)⟩,Z989,Z1799,Z2547⟩,⟨⟨(R Z400 u80 80),Z3647,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1154 u151 151),(R u37 Z1972 37),Z2683⟩,⟨⟨(R u76 Z546 76),Z3951,(R u76 Z546 76),(R u76 Z546 76)⟩,(R Z1337 u92 92),Z2135,Z2895⟩,⟨⟨Z762,Z4129,Z762,Z762⟩,Z1551,Z2359,Z3161⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3475,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1022,(R (R Z1843 u44 44) u164 164),Z2591⟩,⟨⟨(R u65 Z443 65),Z3749,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1195,Z2017,Z2753⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R Z3980 u63 63) u127 127),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,(R Z1390 u92 92),Z2185,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z896,(R (R Z4153 u63 63) u127 127),Z896,Z896⟩,(R u96 Z1636 96),Z2378,Z3205⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u96 Z3309 96),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z931 u81 81),(R Z1737 u33 33),Z2426⟩,⟨⟨Z289,Z3547,Z289,Z289⟩,(R u21 Z1078 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2649⟩,⟨⟨Z495,Z3825,Z495,Z495⟩,Z1235,Z2047,Z2799⟩,⟨⟨Z681,(R (R Z4049 u63 63) u127 127),Z681,Z681⟩,(R u85 Z1488 85),(R Z2299 u173 173),(R u121 Z2976 121)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3372,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,Z1772,(R (R Z2461 u44 44) u176 176)⟩,⟨⟨Z344,Z3611,Z344,Z344⟩,Z1128,(R u101 Z1938 101),Z2665⟩,⟨⟨Z529,Z3910,Z529,Z529⟩,Z1294,(R u57 Z2070 57),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z724,Z4112,Z724,Z724⟩,(R u96 Z1530 96),Z2341,(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3427,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1001,Z1809,Z2560⟩,⟨⟨(R Z405 u80 80),Z3663,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u85 Z1166 85),(R u101 Z1986 101),Z2687⟩,⟨⟨Z554,Z3957,Z554,Z554⟩,Z1341,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2906⟩,⟨⟨(R Z773 u80 80),Z4133,(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R Z1576 u32 32) u63 63),Z2366,Z3168⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3493,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1034,Z1850,Z2606⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,Z1214,Z2023,Z2767⟩,⟨⟨(R Z640 u5 5),Z4023,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1396,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2933 121)⟩,⟨⟨Z900,(R (R Z4166 u63 63) u127 127),Z900,Z900⟩,(R u96 (R Z1654 u92 92) 96),Z2382,Z3209⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
