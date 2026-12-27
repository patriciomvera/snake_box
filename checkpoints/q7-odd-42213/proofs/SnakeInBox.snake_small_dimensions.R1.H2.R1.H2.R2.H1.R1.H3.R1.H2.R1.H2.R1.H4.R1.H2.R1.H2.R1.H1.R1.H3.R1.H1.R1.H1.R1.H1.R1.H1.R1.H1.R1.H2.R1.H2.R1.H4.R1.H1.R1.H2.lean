import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2728058 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17046683678) (lf 286725) (lf 286725)) (lf 8560118009301034107016) (lf 127008023044231) (lf 1941613)) (node (node (lf 112710479093893) (lf 126456051843126) (lf 112710479093893) (lf 112710479093893)) (lf 11879686289) (lf 1712335) (lf 16712130791)) (node (node (lf 100065692762246) (lf 17047576702) (lf 100065692762246) (lf 100065692762246)) (lf 1116994424628740264) (lf 68725718605853) (lf 141304359002361)) (node (lf 29140078370853) (lf 69823216607263) (lf 15504023779) (lf 9663873040))) (node (node (node (lf 2483101701) (lf 15033720928) (lf 2483101701) (lf 2483101701)) (lf 4094042157) (lf 12175328519692063703106) (lf 69826438291535)) (node (node (lf 114910844559501) (lf 139650862661696) (lf 114910844559501) (lf 114910844559501)) (lf 12550856883) (lf 6107586579) (lf 136905708339384)) (node (lf 88521223397525) (lf 35738222026781) (lf 123709890863261) (lf 17249018081)) (node (lf 8412526037914533249156) (lf 35738154827808) (lf 1062977070777794724) (lf 12080021528))) (node (node (node (lf 2617434119) (lf 100066832859176) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 3984911095072614285324) (lf 16040960209)) (node (node (lf 14161207443) (lf 17046683715) (lf 14161207443) (lf 14161207443)) (lf 846776247694688404) (lf 52232641372183) (lf 68727732019261)) (node (lf 1318945) (lf 106115557187741) (lf 69825364451359) (lf 3195179)) (node (lf 127005875314855) (lf 9445602264933327044768) (lf 1908841) (lf 10940022812))) (node (node (node (lf 13745036271621) (lf 13087703092) (lf 13745036271621) (lf 13745036271621)) (lf 1450033) (lf 6375989319) (lf 1007667)) (node (node (lf 12147990677) (lf 139653010145376) (lf 12147990677) (lf 12147990677)) (lf 9076653869361651925142) (lf 8120967193) (lf 2089087)) (node (lf 106113677893777) (lf 9298023808194401632412) (lf 53332690051105) (lf 3342663)) (node (lf 97318121824421) (lf 1876165) (lf 15638241449) (lf 286750)))) (node (node (node (node (lf 1106053) (lf 12080930868) (lf 1106053) (lf 1106053)) (lf 1433773) (lf 14027382921) (lf 13429788191944845393964)) (node (node (lf 1171471) (lf 138550679928886) (lf 1171471) (lf 1171471)) (lf 12953460881) (lf 14027448465) (lf 17114783959)) (node (lf 144128933447761928) (lf 4094124083) (lf 68725718491165) (lf 17249067257)) (node (lf 55528894275589) (lf 106115691372719) (lf 486445941139456068) (lf 105562780467216))) (node (node (node (lf 11074084997) (lf 15436374118) (lf 11074084997) (lf 11074084997)) (lf 7315365933) (lf 1925325) (lf 17114718439)) (node (node (lf 7674638247921714299016) (lf 15033983072) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32988906012708) (lf 14698602707) (lf 8389615707)) (node (lf 121506840682645) (lf 68723570860061) (lf 16980353181) (lf 3195139)) (node (lf 56628003282983) (lf 106115691389089) (lf 468430992672604198) (lf 1597464))) (node (node (node (lf 10134560903) (lf 117659019165736) (lf 10134560903) (lf 10134560903)) (lf 7449468967) (lf 14027432077) (lf 16040730801)) (node (node (lf 15944596496403) (lf 126458199326806) (lf 15944596496403) (lf 15944596496403)) (lf 34088551858198) (lf 135804653068487) (lf 68727664771132)) (node (lf 35736342749209) (lf 139100906021021) (lf 105784551419033653416149022) (lf 3178801)) (node (lf 127005875298439) (lf 581699) (lf 66527500738601) (lf 105563585773596))) (node (node (node (lf 9731907719) (lf 126455917625396) (lf 9731907719) (lf 9731907719)) (lf 26941055115281) (lf 14027448519) (lf 2056439)) (node (node (lf 30238247673875) (lf 138553766936676) (lf 30238247673875) (lf 30238247673875)) (lf 106115288719541) (lf 14967087323) (lf 69826371108926)) (node (lf 105563922071696) (lf 69823350956091) (lf 123710025212065) (lf 3178845)) (node (lf 128104984289447) (lf 13758931077) (lf 2040041) (lf 12214255646)))) (node (node (node (node (lf 1204359) (lf 12886237248) (lf 1204359) (lf 1204359)) (lf 1433763) (lf 15637979273) (lf 16980484301)) (node (node (lf 113811198713999) (lf 117660629778496) (lf 113811198713999) (lf 113811198713999)) (lf 3959857203) (lf 15101206733) (lf 16577650871)) (node (lf 50029859659795) (lf 16845873339) (lf 123709890977949) (lf 17249067201)) (node (lf 99517145063557) (lf 140200551833775) (lf 486445941139210276) (lf 136349106503696))) (node (node (node (lf 13221601413) (lf 1925283) (lf 13221601413) (lf 13221601413)) (lf 12684992677) (lf 1794243) (lf 17114718383)) (node (node (lf 1204243) (lf 15436636262) (lf 1204243) (lf 1204243)) (lf 101716973740197) (lf 14832787605) (lf 17114833147)) (node (lf 8117288054694580748428) (lf 35738221912093) (lf 69825498701915) (lf 3318163)) (node (lf 56628540203047) (lf 106115557105825) (lf 127008828350631) (lf 15435874328))) (node (node (node (lf 11208351879) (lf 11275165736) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 15906611405) (lf 17248690353)) (node (node (lf 29139004497941) (lf 138552827412566) (lf 29139004497941) (lf 29139004497941)) (lf 101717107957911) (lf 999917328870719638) (lf 141304224653533)) (node (lf 53330676293663) (lf 106115557073053) (lf 140202833862871) (lf 3211583)) (node (lf 8486322024707295297670) (lf 1630403) (lf 16712016103) (lf 123155772080156))) (node (node (node (lf 11342520453) (lf 138550545711156) (lf 11342520453) (lf 11342520453)) (lf 11215908654132681342992) (lf 16040714439) (lf 2056419)) (node (node (lf 47830433718279) (lf 136354877866086) (lf 47830433718279) (lf 47830433718279)) (lf 136902151184567) (lf 16846151899) (lf 141304358953199)) (node (lf 319523) (lf 69823350956079) (lf 141302345474209) (lf 3178861)) (node (lf 101716168319113) (lf 12027664488512300269574) (lf 893035) (lf 14362001438)))) (node (node (node (node (lf 1597587) (lf 1597603) (lf 1597587) (lf 1597587)) (lf 1925307) (lf 127556637982856) (lf 139104127590573)) (node (node (lf 113261375774854) (lf 12885778496) (lf 113261375774854) (lf 113261375774854)) (lf 92484965266054652776169490) (lf 1712273) (lf 141303956185273)) (node (lf 119857237680274) (lf 16845856923) (lf 15101305037) (lf 141304224751809)) (node (lf 125906229502117) (lf 292768064666468384) (lf 1062977070778040516) (lf 245784))) (node (node (node (lf 1105927) (lf 16912769148) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 6241787981) (lf 140203773255855)) (node (node (lf 12013707411) (lf 16643981379) (lf 12013707411) (lf 12013707411)) (lf 103915996881045) (lf 14094467220) (lf 17114816699)) (node (lf 52229017165847) (lf 68723570810925) (lf 69825498701903) (lf 3293463)) (node (lf 100617059377319) (lf 7121298999747529801888) (lf 8781695141208057757862) (lf 16912449560))) (node (node (node (lf 1122313) (lf 139649252048936) (lf 1122313) (lf 1122313)) (lf 12819226767) (lf 1695823) (lf 1153052362329948336)) (node (node (lf 10537312403) (lf 15033262176) (lf 10537312403) (lf 10537312403)) (lf 105015642742935) (lf 9076798001593970114710) (lf 1153060609606910140)) (node (lf 53330676293661) (lf 139100905971885) (lf 1008928926708973774) (lf 3162439)) (node (lf 468400752277372964) (lf 1459208065340948484) (lf 136904835915945) (lf 15771861020))) (node (node (node (lf 9887797121271134789636) (lf 13087719478) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879702673) (lf 8781650092566125265038) (lf 1859763)) (node (node (lf 47832447049751) (lf 16644923512) (lf 47832447049751) (lf 47832447049751)) (lf 136901614280873) (lf 9224371956933029675162) (lf 9445881521099733975230)) (node (lf 1368227) (lf 69823216705567) (lf 9445746397716005126304) (lf 3342703)) (node (lf 8560118009301034123428) (lf 15503909063) (lf 1941739) (lf 876574))))) (node (node (node (node (node (lf 286727) (lf 11274616867) (lf 286727) (lf 286727)) (lf 368675) (lf 8486466157489704943750) (lf 68726792429645)) (node (node (lf 112711552966797) (lf 12214689846) (lf 112711552966797) (lf 112711552966797)) (lf 106114751733905) (lf 14027448465) (lf 16712130775)) (node (node (lf 117657878806662) (lf 138555109113976) (lf 117657878806662) (lf 117657878806662)) (lf 1116998273120780456) (lf 68725987057741) (lf 17249067261)) (node (lf 55528894308389) (lf 96111964126363120197550110) (lf 8634112179769926238370) (lf 9663922192))) (node (node (node (lf 4630585349) (lf 15301640227) (lf 4630585349) (lf 4630585349)) (lf 7315267629) (lf 1695949) (lf 69826438291503)) (node (node (lf 97317584773257) (lf 14362001475) (lf 97317584773257) (lf 97317584773257)) (lf 12282388627) (lf 1761491) (lf 140754200363192)) (node (lf 103914654638235) (lf 68723839311931) (lf 139103322218653) (lf 17249018049)) (node (lf 8412526040113556504708) (lf 106115691421873) (lf 1892455) (lf 12214255640))) (node (node (node (lf 4764917767) (lf 105564391079976) (lf 4764917767) (lf 4764917767)) (lf 4228259887) (lf 14027432133) (lf 17248936169)) (node (node (lf 14161240211) (lf 17047249022) (lf 14161240211) (lf 14161240211)) (lf 846777897163456660) (lf 423386199232135190) (lf 68726792364093)) (node (lf 18144022470681) (lf 139101174472891) (lf 69825364418639) (lf 3244331)) (node (lf 127004935774343) (lf 9445602263833815416992) (lf 66527500755045) (lf 92369446043676))) (node (node (node (lf 22541666164741) (lf 117659824472116) (lf 22541666164741) (lf 22541666164741)) (lf 35737416622121) (lf 7449731143) (lf 811059)) (node (node (lf 12147925125) (lf 126459138850916) (lf 12147925125) (lf 12147925125)) (lf 9076626847213796245654) (lf 1794139) (lf 69827176546398)) (node (lf 123705863938193) (lf 9298010295745849426076) (lf 6510321697) (lf 3162443)) (node (lf 101716168335525) (lf 1613957) (lf 16712016101) (lf 1335326)))) (node (node (node (node (lf 1204357) (lf 12214255651) (lf 1204357) (lf 1204357)) (lf 1417379) (lf 15637995657) (lf 16980484325)) (node (node (lf 17043571204103) (lf 139650191573046) (lf 17043571204103) (lf 17043571204103)) (lf 7084346957107568115856) (lf 15101206733) (lf 17114783927)) (node (lf 1269787) (lf 12819341499) (lf 12839366271999406604316) (lf 141304358969569)) (node (lf 99517413531813) (lf 140200686117047) (lf 486445941139456036) (lf 117657408552976))) (node (node (node (lf 13221568645) (lf 876579) (lf 13221568645) (lf 13221568645)) (lf 11879686309) (lf 1695939) (lf 16040911055)) (node (node (lf 7674638256168252850316) (lf 15301640259) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32988906012692) (lf 14430134419) (lf 8389615675)) (node (lf 121508719763613) (lf 35738221977645) (lf 139103053652125) (lf 3227907)) (node (lf 30239321546759) (lf 106115691323553) (lf 495453140528185382) (lf 14362001432))) (node (node (node (lf 11208302727) (lf 123156577386536) (lf 11208302727) (lf 11208302727)) (lf 7449600047) (lf 14832738501) (lf 17248919761)) (node (node (lf 29138736029715) (lf 14362173526) (lf 29138736029715) (lf 29138736029715)) (lf 30239925518358) (lf 122609976533143) (lf 563017030879117372)) (node (lf 53328528793625) (lf 106115557138605) (lf 123710025195735) (lf 3211569)) (node (lf 6715398561535624495238) (lf 680003) (lf 15638257893) (lf 10469531676))) (node (node (node (lf 11342520455) (lf 12080472116) (lf 11342520455) (lf 11342520455)) (lf 35737416572945) (lf 14966989007) (lf 2023651)) (node (node (lf 30238650343447) (lf 139653278580836) (lf 30238650343447) (lf 30238650343447)) (lf 101717107974313) (lf 16846135515) (lf 572024230268092478)) (node (lf 123156108116112) (lf 35738356211743) (lf 141302345490641) (lf 3211615)) (node (lf 101716168335497) (lf 15369543813) (lf 16712016041) (lf 12885426206)))) (node (node (node (node (lf 1335431) (lf 548899) (lf 1335431) (lf 1335431)) (lf 1532079) (lf 127557309087940) (lf 16980484269)) (node (node (lf 113811198697607) (lf 123158187999296) (lf 113811198697607) (lf 113811198697607)) (lf 3557187603) (lf 123709085556881) (lf 9372063017957162926262)) (node (lf 120407060603027) (lf 12819325083) (lf 16980353243) (lf 141304358772929)) (node (lf 125906229469349) (lf 1144019871287689390) (lf 130307766132901) (lf 138548129792016))) (node (node (node (lf 11074183301) (lf 16643981347) (lf 11074183301) (lf 11074183301)) (lf 11611185293) (lf 1925339) (lf 16040714415)) (node (node (lf 1543675923) (lf 1925187) (lf 1543675923) (lf 1543675923)) (lf 101716973740181) (lf 14832672917) (lf 16980599003)) (node (lf 8117414157133615939724) (lf 68723839311917) (lf 53332690034719) (lf 3326211)) (node (lf 56628540137479) (lf 141300197728433) (lf 131407143297191) (lf 876568))) (node (node (node (lf 11208417415) (lf 15771959336) (lf 11208417415) (lf 11208417415)) (lf 12819226791) (lf 14832738445) (lf 1153052362330144976)) (node (node (lf 29138736029701) (lf 139652339056726) (lf 29138736029701) (lf 29138736029701)) (lf 105015777091751) (lf 1108007568553951382) (lf 141304224522429)) (node (lf 18143888220177) (lf 139101174472877) (lf 140202833862863) (lf 3178821)) (node (lf 1384489) (lf 1728707) (lf 1908967) (lf 125354795368476))) (node (node (node (lf 11342585993) (lf 139650057355316) (lf 11342585993) (lf 11342585993)) (lf 106114751783081) (lf 16040845519) (lf 2056403)) (node (node (lf 47832447000599) (lf 138553901154406) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297257) (lf 14967070875) (lf 140203773386943)) (node (lf 417827) (lf 69823350956063) (lf 1153045214564942032) (lf 3342701)) (node (lf 128105521160357) (lf 14430101703) (lf 909419) (lf 15033171998)))) (node (node (node (node (lf 873787397950718084) (lf 14362001443) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064430754) (lf 127557309087880) (lf 139104127393965)) (node (node (lf 1187857) (lf 15772155968) (lf 1187857) (lf 1187857)) (lf 12282405043) (lf 15101206673) (lf 140754200477928)) (node (lf 981886983818403986) (lf 9224227824150620029082) (lf 16980386013) (lf 17249050849)) (node (lf 125906229436549) (lf 35738289143856) (lf 1062977070778040484) (lf 286744))) (node (node (node (lf 1543577607) (lf 17046683683) (lf 1543577607) (lf 1543577607)) (lf 15906218125) (lf 6241755205) (lf 9372022478413690945710)) (node (node (lf 14161191059) (lf 16644595832) (lf 14161191059) (lf 14161191059)) (lf 846777897163571364) (lf 120960373522580) (lf 16846119099)) (node (lf 2287540397372235497486) (lf 68723570810909) (lf 53332689936415) (lf 3211559)) (node (lf 96218610196615) (lf 9445602264933595545776) (lf 9076843046387410583718) (lf 17046683672))) (node (node (node (lf 13745036271623) (lf 100067638165556) (lf 13745036271623) (lf 13745036271623)) (lf 16040583343) (lf 5436465223) (lf 1153052362061512880)) (node (node (lf 12147925139) (lf 15772418144) (lf 12147925139) (lf 12147925139)) (lf 135802505322663) (lf 8120967255) (lf 1153060609606779068)) (node (lf 35736342700049) (lf 139100905971869) (lf 1144037465621479630) (lf 3211591)) (node (lf 468396903785332744) (lf 1679557) (lf 15638257833) (lf 136349911810076))) (node (node (node (lf 86321394720901) (lf 117659958689846) (lf 86321394720901) (lf 86321394720901)) (lf 97318390276241) (lf 1712209) (lf 1728691)) (node (node (lf 84023517546408279781031942) (lf 16912449643) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 136902151184553) (lf 1810525) (lf 9445881521099197104318)) (node (lf 1466531) (lf 34638307647519) (lf 1153045214564843680) (lf 3252619)) (node (lf 8560081976655523119240) (lf 14430036103) (lf 1958123) (lf 1925150))))) (node (node (node (node (node (lf 548883) (lf 11275624488) (lf 548883) (lf 548883)) (lf 385059) (lf 15637995717) (lf 68726792429613)) (node (node (lf 918820095555379332) (lf 15772074038) (lf 918820095555379332) (lf 918820095555379332)) (lf 12953460905) (lf 15101206735) (lf 16712130743)) (node (node (lf 117659959222418) (lf 139654620758136) (lf 117659959222418) (lf 117659959222418)) (lf 1116998273120764072) (lf 53332555702301) (lf 141304359002337)) (node (lf 55528088969221) (lf 106115691405495) (lf 1876069) (lf 9663963152))) (node (node (node (lf 4630683653) (lf 15302156388) (lf 4630683653) (lf 4630683653)) (lf 4094009381) (lf 1679555) (lf 13503516619794991923246)) (node (node (lf 6493974569610265067656) (lf 14362894422) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 6863008549520194945170) (lf 1794259) (lf 2056315)) (node (lf 121506840682651) (lf 33539064504349) (lf 16980353229) (lf 141303956119745)) (node (lf 1368103) (lf 106115691421857) (lf 495453140528414790) (lf 12885426200))) (node (node (node (lf 4765048839) (lf 11274838056) (lf 4765048839) (lf 4765048839)) (lf 7449485359) (lf 14832771277) (lf 16040927441)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499191) (lf 122609976631447) (lf 68727664902236)) (node (lf 35736342749213) (lf 103916399665309) (lf 69825364418591) (lf 3309867)) (node (lf 100617059360903) (lf 1597507) (lf 57731273498665) (lf 98966515908636))) (node (node (node (lf 22541666230281) (lf 123157382692916) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622097) (lf 5302181903) (lf 679987)) (node (node (lf 810733704834072708) (lf 15772450916) (lf 810733704834072708) (lf 810733704834072708)) (lf 9076653869361651826838) (lf 6376104027) (lf 69827176546366)) (node (lf 123708011454621) (lf 1564735) (lf 436900847076114464) (lf 3195211)) (node (lf 92919941079177) (lf 15369543813) (lf 136904835899561) (lf 11274616862)))) (node (node (node (node (lf 1335429) (lf 12215148598) (lf 1335429) (lf 1335429)) (lf 1532077) (lf 15638077637) (lf 15906676941)) (node (node (lf 96216999387271) (lf 12885450816) (lf 96216999387271) (lf 96216999387271)) (lf 1466419) (lf 1712333) (lf 16577781975)) (node (lf 32437673631771) (lf 12685107379) (lf 15101305051) (lf 141304358969537)) (node (lf 95119098552453) (lf 140200686117039) (lf 468429893160960036) (lf 123154966773776))) (node (node (node (lf 10000375941) (lf 1925155) (lf 10000375941) (lf 10000375941)) (lf 12685025453) (lf 1794255) (lf 16040911023)) (node (node (lf 7674638256168252850312) (lf 15302418532) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 29140413874196) (lf 14698569875) (lf 8523833435)) (node (lf 121508719730829) (lf 35738221977629) (lf 9298167940976811278492) (lf 3252619)) (node (lf 56628540153895) (lf 141300197744817) (lf 128108608413863) (lf 15033171992))) (node (node (node (lf 13355786375) (lf 125355600674856) (lf 13355786375) (lf 13355786375)) (lf 11879702695) (lf 15906480325) (lf 17248919729)) (node (node (lf 29139004465171) (lf 15772336214) (lf 29139004465171) (lf 29139004465171)) (lf 34088551759894) (lf 135804653068439) (lf 68726725247036)) (node (lf 35736342749201) (lf 106115557138589) (lf 140202833862875) (lf 3309873)) (node (lf 8486322024707362447522) (lf 811075) (lf 136904835916005) (lf 13087506460))) (node (node (node (lf 92918464454789) (lf 15772057652) (lf 92918464454789) (lf 92918464454789)) (lf 11215908654132681343016) (lf 16040730831) (lf 2023635)) (node (node (lf 47830836387863) (lf 15435915366) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297269) (lf 14832853147) (lf 141304358985967)) (node (lf 1335331) (lf 69823350956087) (lf 141302345490593) (lf 3244383)) (node (lf 97318121808009) (lf 1630279) (lf 1908905) (lf 548894)))) (node (node (node (node (lf 1597575) (lf 1597475) (lf 1597575) (lf 1597575)) (lf 1925295) (lf 114362498449544) (lf 15906480301)) (node (node (lf 95667176464518) (lf 125357211287616) (lf 95667176464518) (lf 95667176464518)) (lf 3959873587) (lf 1843409) (lf 2039929)) (node (lf 120409073885339) (lf 16845889723) (lf 14832853149) (lf 17249050873)) (node (lf 125905424130181) (lf 1144019321196298414) (lf 128108474179749) (lf 139647641436176))) (node (node (node (lf 13221666949) (lf 16644333688) (lf 13221666949) (lf 13221666949)) (lf 15906218149) (lf 1053962173398220994) (lf 140203773452495)) (node (node (lf 10134659219) (lf 1597547) (lf 10134659219) (lf 10134659219)) (lf 103916265447573) (lf 14765670596) (lf 16980598971)) (node (lf 8117414155484147122316) (lf 68723839311901) (lf 69825498701911) (lf 3350935)) (node (lf 88858040197222780681601030) (lf 106115288670369) (lf 9076870068535266394310) (lf 1925144))) (node (node (node (lf 13355901063) (lf 136350717116456) (lf 13355901063) (lf 13355901063)) (lf 11745419407) (lf 15906480269) (lf 1153052362330144944)) (node (node (lf 29139004465157) (lf 125359358771296) (lf 29139004465157) (lf 29139004465157)) (lf 105015777091735) (lf 1108003719927611542) (lf 139104127525053)) (node (lf 35736342732825) (lf 139101174472861) (lf 140202699612375) (lf 3195205)) (node (lf 26940786663461) (lf 1859779) (lf 15638257833) (lf 126454307012636))) (node (node (node (lf 756683911430455428) (lf 105565330604086) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702697) (lf 14966972559) (lf 2056371)) (node (node (lf 30238650327059) (lf 139653412798566) (lf 30238650327059) (lf 30238650327059)) (lf 106115288703145) (lf 14698569883) (lf 9445881521099734106334)) (node (lf 811043) (lf 34638576148511) (lf 1013431976714698912) (lf 3162479)) (node (lf 101716705222793) (lf 15503843527) (lf 876643) (lf 15301640222)))) (node (node (node (node (lf 1089541) (lf 14362632278) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 127557309071496) (lf 9298226494919463764140)) (node (node (lf 2951695233922430500872) (lf 136352327729216) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 12550840499) (lf 1728595) (lf 1153058410315186360)) (node (lf 119859250946194) (lf 1548349) (lf 15101304989) (lf 17249050817)) (node (lf 6641602578041397330052) (lf 35738289143840) (lf 1044961022799544484) (lf 1335320))) (node (node (node (lf 2617319431) (lf 17046986878) (lf 2617319431) (lf 2617319431)) (lf 8707709976289488437388) (lf 7315497029) (lf 16040960233)) (node (node (lf 10403111059) (lf 16912449603) (lf 10403111059) (lf 10403111059)) (lf 846777897163571348) (lf 14765555860) (lf 9372081034554964132026)) (node (lf 3468132018089646800910) (lf 68723570745373) (lf 69825498701855) (lf 3227943)) (node (lf 127005338443943) (lf 9445602264933595545760) (lf 9076870068535266164902) (lf 10469228572))) (node (node (node (lf 22541129293831) (lf 105565196386356) (lf 22541129293831) (lf 22541129293831)) (lf 16040452239) (lf 6376005711) (lf 1153051262549885104)) (node (node (lf 99516339626117) (lf 136354475212896) (lf 99516339626117) (lf 99516339626117)) (lf 7010591510958326464662) (lf 6510272537) (lf 1139548160517701820)) (node (lf 53330676293657) (lf 139100905906333) (lf 1144036915530088654) (lf 3227975)) (node (lf 468400752277372936) (lf 15369609413) (lf 16712016101) (lf 138548935098396))) (node (node (node (lf 95118293082253) (lf 123157516910646) (lf 95118293082253) (lf 95118293082253)) (lf 11879686313) (lf 53331750395921) (lf 1126035161941164210)) (node (node (lf 118209782145171) (lf 16913358972) (lf 118209782145171) (lf 118209782145171)) (lf 864792845495992488) (lf 68725987057755) (lf 9445881518900173848766)) (node (lf 1859747) (lf 69823216672815) (lf 1153045214430625952) (lf 3187075)) (node (lf 8560118005452542083208) (lf 15503777927) (lf 1925347) (lf 16643981342))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080021539) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736881380318609442) (lf 13356277897) (lf 68726792233005)) (node (node (lf 918828892453707908) (lf 136351656640566) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879653521) (lf 123709085573265) (lf 17114783975)) (node (node (lf 117659959222406) (lf 139654889193596) (lf 117659959222406) (lf 117659959222406)) (lf 4228358203) (lf 68725987057693) (lf 141304359002305)) (node (lf 55528894341157) (lf 140200686117051) (lf 59930162274341) (lf 100065222246416))) (node (node (node (lf 10000343173) (lf 15435874339) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 1794253) (lf 13503584176538449985582)) (node (node (lf 7674566190327676371080) (lf 15033172035) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1482805) (lf 1728659) (lf 8523849851)) (node (lf 103914654638229) (lf 68723570860085) (lf 14832738461) (lf 17248821441)) (node (lf 30239724216359) (lf 106115691389105) (lf 495453140528414758) (lf 548888))) (node (node (node (lf 9597689991) (lf 13087604776) (lf 9597689991) (lf 9597689991)) (lf 4228243495) (lf 15906513101) (lf 17248936145)) (node (node (lf 1220629) (lf 125358687682646) (lf 1220629) (lf 1220629)) (lf 34088551858214) (lf 118211661586583) (lf 68727664902204)) (node (lf 18144022437905) (lf 139100906021045) (lf 69825364353055) (lf 3326251)) (node (lf 127005875364007) (lf 565315) (lf 66527500754985) (lf 100066027552796))) (node (node (node (lf 92918464454791) (lf 125356405981236) (lf 92918464454791) (lf 92918464454791)) (lf 35737416605737) (lf 7449862223) (lf 67076786634802)) (node (node (lf 1237015) (lf 136354743648356) (lf 1237015) (lf 1237015)) (lf 9076653868811560468630) (lf 4501428942933745877018) (lf 69827176415294)) (node (lf 123708011454609) (lf 35738356244511) (lf 141302345490653) (lf 3293515)) (node (lf 101716705222823) (lf 15369609413) (lf 15638241449) (lf 12080021534)))) (node (node (node (node (lf 1597573) (lf 12885426211) (lf 1597573) (lf 1597573)) (lf 1925293) (lf 14027366537) (lf 15906676909)) (node (node (lf 113809185431687) (lf 13087801408) (lf 113809185431687) (lf 113809185431687)) (lf 3691421747) (lf 14027432081) (lf 16577781943)) (node (lf 50029859676187) (lf 12685107355) (lf 139103322218715) (lf 17249067233)) (node (lf 125905692598437) (lf 140200551866551) (lf 486444291670442020) (lf 15771762704))) (node (node (node (lf 11074117765) (lf 1335403) (lf 11074117765) (lf 11074117765)) (lf 15906250925) (lf 1925327) (lf 17114718415)) (node (node (lf 7674638256168252833928) (lf 15435874371) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32988905898004) (lf 14832787653) (lf 8523833403)) (node (lf 6936696433977169445004) (lf 68723839311925) (lf 1826911) (lf 3293443)) (node (lf 56627600613383) (lf 106115557171361) (lf 131407143526599) (lf 15301640216))) (node (node (node (lf 10134610055) (lf 126455112319016) (lf 10134610055) (lf 10134610055)) (lf 12819243183) (lf 13758931085) (lf 17248886961)) (node (node (lf 15944596496389) (lf 136353804124246) (lf 15944596496389) (lf 15944596496389)) (lf 101717107957927) (lf 1108007568553951430) (lf 139105067180253)) (node (lf 53328528793617) (lf 139101174472885) (lf 123710025162959) (lf 3227955)) (node (lf 8486285992611741450374) (lf 1614019) (lf 15638257893) (lf 117658213859356))) (node (node (node (lf 9731907717) (lf 136351522422836) (lf 9731907717) (lf 9731907717)) (lf 11215841098488869093392) (lf 14966972615) (lf 2023603)) (node (node (lf 30238247673863) (lf 15772467302) (lf 30238247673863) (lf 30238247673863)) (lf 106115288719529) (lf 14967070931) (lf 141304358985919)) (node (lf 303139) (lf 35738356146207) (lf 123709890896033) (lf 3318163)) (node (lf 128104984289445) (lf 56630687948871) (lf 16712016041) (lf 1597470)))) (node (node (node (node (lf 1335443) (lf 1335363) (lf 1335443) (lf 1335443)) (lf 1532067) (lf 1044949476048404616) (lf 139104127590605)) (node (node (lf 113259362508934) (lf 126456722931776) (lf 113259362508934) (lf 113259362508934)) (lf 3691405331) (lf 15101206673) (lf 141303956299961)) (node (lf 102265051635858) (lf 12550824091) (lf 139103053766813) (lf 141304224751841)) (node (lf 99517413499013) (lf 1581121) (lf 130307497435301) (lf 10469212184))) (node (node (node (lf 13221798021) (lf 16912449571) (lf 13221798021) (lf 13221798021)) (lf 12684992653) (lf 1679437) (lf 140203773452463)) (node (node (lf 10403094675) (lf 1925315) (lf 10403094675) (lf 10403094675)) (lf 101716973625493) (lf 14765670548) (lf 17114816731)) (node (lf 8117414157133615890572) (lf 33538661785629) (lf 53332690001951) (lf 3244301)) (node (lf 88859811120685952352403462) (lf 141300197695649) (lf 9076870068535266394278) (lf 16643981336))) (node (node (node (lf 13356032135) (lf 138549740404776) (lf 13356032135) (lf 13356032135)) (lf 16040452263) (lf 8707854109071898083468) (lf 1071986469257216176)) (node (node (lf 99516339626131) (lf 126458870415456) (lf 99516339626131) (lf 99516339626131)) (lf 101717107859607) (lf 1108007568553853078) (lf 1153060609606910172)) (node (lf 53328528777241) (lf 103915996946589) (lf 140202699579599) (lf 3342661)) (node (lf 26940786663433) (lf 1613893) (lf 16712016103) (lf 10469859356))) (node (node (node (lf 42333143965709) (lf 12214362166) (lf 42333143965709) (lf 42333143965709)) (lf 12953460911) (lf 16040714383) (lf 1859795)) (node (node (lf 30238650327047) (lf 16643981419) (lf 30238650327047) (lf 30238650327047)) (lf 136902151184565) (lf 16846119067) (lf 9445881521099734106302)) (node (lf 1351843) (lf 69823216705591) (lf 1153045214564941984) (lf 3211631)) (node (lf 6789194545579406164104) (lf 13893165191) (lf 1007723) (lf 15435874334)))) (node (node (node (node (lf 1409359877) (lf 15033172003) (lf 1409359877) (lf 1409359877)) (lf 3288703013) (lf 647245) (lf 1957999)) (node (node (lf 2951695242168969052168) (lf 138551351017536) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 12148170899) (lf 6107619411) (lf 140754200477880)) (node (lf 1286173) (lf 35738222026805) (lf 139103322218701) (lf 141304224555201)) (node (lf 8412490009117514285188) (lf 35738289045536) (lf 1062975421309026468) (lf 11274616856))) (node (node (node (lf 4764803079) (lf 98967321215016) (lf 4764803079) (lf 4764803079)) (lf 1433647) (lf 7315628109) (lf 17248936173)) (node (node (lf 12013723795) (lf 16913031292) (lf 12013723795) (lf 12013723795)) (lf 828761849185206420) (lf 1761367) (lf 2072701)) (node (lf 3468267126628559306774) (lf 106115557187765) (lf 69825364451415) (lf 3162411)) (node (lf 100616656707719) (lf 9445602264933595480224) (lf 9076870067985174806694) (lf 10469269532))) (node (node (node (lf 22541666164743) (lf 12080144436) (lf 22541666164743) (lf 22541666164743)) (lf 8781505959783715618958) (lf 7449747535) (lf 1007715)) (node (node (lf 10537312389) (lf 138553498501216) (lf 10537312389) (lf 10537312389)) (lf 9076653869361651925158) (lf 8120885273) (lf 1153060608667254972)) (node (lf 53330676293649) (lf 7084401006900703232156) (lf 1843297) (lf 3293511)) (node (lf 468400752277356552) (lf 13758931077) (lf 1908965) (lf 139648446742556))) (node (node (node (lf 112710479126669) (lf 125356540198966) (lf 112710479126669) (lf 112710479126669)) (lf 12953460909) (lf 15101206735) (lf 17114800375)) (node (node (lf 118209782145159) (lf 17046683755) (lf 118209782145159) (lf 118209782145159)) (lf 1116998273120780468) (lf 53332555816989) (lf 9408965512754617893054)) (node (lf 1351717) (lf 69823216672799) (lf 6913040483) (lf 3219847)) (node (lf 8560118009301034123400) (lf 127008023109831) (lf 2056427) (lf 16912449566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x514484c36b0739 0xb7433782e49217 0x65c1ab82c285bb 0xa6c170419781ba) (w 0x3740c882c285cb 0x243e35386e6921b 0x8cc097491186fe 0xe3410d49138462)) (q (w 0x1c4c2be4387870e 0x1a242ab84ce922b 0x246629e8910922f 0x10d4043808f0151) (w 0x19b433986f4811f 0x4dc187811c9237 0x1984164491d8262 0x36400d491f8dce))) (q (q (w 0x248625a84b7006a 0x1b5c491c673096d 0x249e14782c8924b 0x1ac436b492981f2) (w 0x24b634484d29257 0xaf2497c6a70d91 0x135a498c2c103e2 0xfcc268c4d10cda)) (q (w 0xf8c25c44d78a9e 0xaaa49ac0e31267 0x199449bc32d01a2 0x1c6438b88929273) (w 0x237c392889e9277 0x15fc2d2493b9276 0x1ac438386da927b 0x25062f486a2927f)))) (q (q (q (w 0x1c063868701113d 0x1c0448387191141 0x250e3bf87648e03 0x1b6a4a2c4950ae5) (w 0xd3c49f49478d62 0x1e943dc87bb1293 0x253634086a09297 0x1c1c44e494f8bae)) (q (w 0x1c063808903120a 0x16624a8c5ef0d45 0x25561f089538c16 0x1e924abc5e70b31) (w 0x25663d1879f05de 0x1eda4adc3f909a9 0x25763cf87a505f6 0x257e3cf82f50f49))) (q (q (w 0x1b624b0c3db0969 0x239410d49638d62 0x25960bb818b0326 0x1b9a4b3c3fb09a1) (w 0xbe44a8496986da 0x25b62a8896692d7 0x23524a3c705128d 0x19bc15e496f8b86)) (q (w 0x25ce1ed84bc92e3 0x15f24bac2850785 0xa3c1564977892a 0x25ee30086dc92f3) (w 0x25f633f868311a5 0x17bc4bfc6850d41 0x260e30586de9303 0x1d9a398c7310e71))))) (q (q (q (q (w 0x81c21087450ede 0x2616341869e8e73 0x1a7a4c3c1bf05c5 0xa7c15e49898d0a) (w 0x36c00d498b81b6 0x263e14283ba931b 0xb0a4c8c3fb0035 0xd3c36d49938316)) (q (w 0x265e18e86da932b 0x1d1e10387350e8d 0xb824ccc4a3096d 0x198c2c6499b8d16) (w 0x267e1ad86da933b 0x12da4d0c6b50435 0x149c21a49a38a52 0x110c20d49a58a2a))) (q (q (w 0x22ec00d49a78832 0x184436f48bb906a 0x36425e49a98a56 0xb724d5c3db0a4e) (w 0xe3c10d49ad8372 0x26461e88990935f 0x1b7a2b6c56d0db5 0x152c4b349b18c02)) (q (w 0x26ce35686e692cf 0x81a4dac6b309f1 0x19fc34f47458e8a 0x26e628d8946936f) (w 0x18ea4ddc523133d 0x1c9c32d49bd88e2 0x27062268652937f 0x270e274844b0869)))) (q (q (q (w 0x27162bd857d08de 0x271e256811309f1 0x1fbe3f187ef0035 0x7fa4e4c69105c5) (w 0x27362f689cb850a 0x141c4e7c33b0d91 0x24864d2892093a3 0x234a4c6c0e31319)) (q (w 0x26961ce836d0e12 0x21ec4e9c28f0555 0x141c36449d58382 0x27660c182ae93af) (w 0x22424eac9d51092 0xcec19688d10e32 0x1294228843493b7 0x67401984b9097a))) (q (q (w 0x16642ce81e3046a 0x276c4ea88c707c2 0x23340bc886301a2 0x2756340869b0d42) (w 0xd8420e80290581 0xf6c25e8525088a 0x129425384350036 0x13ac33e49db8cf6)) (q (w 0x6c21a829f13bb 0x12e425b83e307b6 0x84c4c6c98d13b6 0xbe417681cb0412) (w 0x5e408f89d505ee 0x275634086a1119a 0xf6c4edc0df0979 0x129c21a801b0a4e)))))) (q (q (q (q (q (w 0x1f3c4efc921094a 0xfd41fc88cd13aa 0x16b402b817907a2 0x149c4b949d58b62) (w 0x278e252843513c3 0x27561fc89d50f55 0x12da4f2c4fb0d91 0xb1a4e1c4b91386)) (q (w 0xbb43d149e786da 0x279c3dd49e98f42 0x6943d1828f0e12 0x13742d686810d36) (w 0xf842ce49eb93aa 0x5fc0c187af13db 0x6c22689da93df 0x129425386dd086a))) (q (q (w 0x1e5c35a89210a52 0xc74197832d0f72 0x149c4ed49f18f6a 0x1c543dc89d70f2e) (w 0x275e1ed84a70036 0x12e44edc0c7055d 0x27bc34d83db13ae 0x1aec33e49d793e2)) (q (w 0x19844eb8435094a 0x86c4f789f10552 0xbcc0e382cf0f3e 0x15c0bc83d113d6) (w 0x16b434086a10b62 0x275426e83f50f6a 0x13ac4ed84b693af 0x27ae4f784a50cfa)))) (q (q (q (w 0x12f24edc9ef13b5 0x1c543dc89db13ca 0xf6c4f782a90cc2 0x72c16789eb086a) (w 0x1a8434d817903a6 0x1072167c2090f6a 0x27ae1ed89db891a 0x1bfc15280b91385)) (q (w 0x279c3dd86b70cfa 0xa3c4f58435094a 0x1e7c0f581c10f46 0x1a840d28179059e) (w 0x83415387b50d02 0x1b7430d8434859f 0x24842948673094a 0xcbc19687b90f2e))) (q (q (w 0xf444eb82cf063a 0x16cc2d6805702f2 0x13741fa87b50b62 0xa3c16342cf93aa) (w 0xd9416987a30b67 0x1a0435081a5059e 0xb3e4ea84dd0b5a 0x263449080e113c5)) (q (w 0xbe40e582090426 0xb3c4f487a1058a 0x15c0bc83d1072e 0x16b434086a10b62) (w 0x275426e83f50f6a 0xb4e19d82a8859f 0xa3c16989df0f2d 0x1e843d187b913de))))) (q (q (q (q (w 0x1e9417b82f10e32 0x1ed41fa82cf12ba 0x275426e86a10d36 0x5e434083d10d2a) (w 0xb3e2d885ad00ae 0xb1a2d8c6610d91 0x2d400d461b86ca 0x12d425b84d3006a)) (q (w 0x248625184eb09e2 0x1dda4c6c1510f31 0x18944e1c4211286 0x275e0bf81d893ab) (w 0xe7a4efc66112d1 0x27be0a889e386e6 0x1caa4f8c6b10de9 0x27ce00387430ef6))) (q (q (w 0xd1e1a383590435 0xaa24fac3350d91 0x197c2c549f7851e 0x27ee14d82be93f3) (w 0x86a4fec07f014d 0x1cca1a4c34906ba 0xa7c06247338e6a 0x27fe037841c8e6b)) (q (w 0x86a500c18303b1 0xdb42d94a038542 0x281e1bf86e6940b 0x194a504c3850779) (w 0x1874505c65b045e 0x79c0e54a0d8ca6 0x1ae410d4a0f849a 0x284e19783a09423)))) (q (q (q (w 0x16b450ac6810d35 0x1cb439580068b5b 0x94c12683ba8e57 0x196c223861c8e5b) (w 0xc743644a178caa 0x286e21e86c49433 0x5e40e38a0305c1 0x287614d82ba9407)) (q (w 0x81a0dec1bd0435 0x180436249f393e6 0x288617689fa943f 0x1bfa3a1c743040d) (w 0xcfc10d4a2386ca 0xd5c1a2821a944b 0x1c2438a8906944f 0x28ae11882bc9453))) (q (q (w 0x166a516c2ed1439 0x3ac1664a2f8c32 0x5740ab87c89463 0x28d633086e69467) (w 0x284251bc37f1461 0x1943c54a118bfe 0x28ee150831a9473 0x283a51ec6b10ded)) (q (w 0xbc443d4a0f82f2 0x3b43f44a3f9122 0x290e11c835e9483 0x12da522c28f0595) (w 0x29260638a4789f6 0x1672525c6bf1451 0xbb43504a4d87d6 0x288e3528a22949f))))))) (q (q (q (q (q (q (w 0xaaa528c07d0155 0x1a9c4e84a538b62 0x29561f584bc93a3 0x295e25382a30cf9) (w 0xaaa52cc70910e5 0x1c5432d4a5b8cc2 0x297e38a869a94bb 0x19f2530c4a309a5)) (q (w 0x1b9a18bc319062e 0x250c3b5431986e6 0xd2c512476b8842 0xb3c39088e09287) (w 0xf5c25e4a258b5a 0x299628e87de94c7 0x2892533c4a30971 0xc622d6c5ad0e12))) (q (q (w 0x198c2c543198a8a 0x111c32a4a25855a 0x4c0814a698cb6 0x125c20a4a6b802e) (w 0x434087873894db 0x43e24a8414821b 0x29be13f863d0479 0x29c6104820d0725)) (q (w 0x1a042e685810b75 0x2c004810294e7 0x29de31b821a94eb 0x133a53cc54f099d) (w 0x135253dc4a90a96 0x1a4407e8a7d8956 0x2a0607e88ba94ff 0x154437c4a8380a6)))) (q (q (q (w 0x250a542c6910716 0x86a543c34f11fa 0x1d521a0c34106a2 0x67c15d47558efe) (w 0xf0a544c20d053a 0x15c1714a8b82ca 0x188c39c4a8d80aa 0x16042db4a8f8c42)) (q (w 0x2a4e2a289109523 0xf0254ac6650985 0xe241a04a9784ee 0x282254cc3c10786) (w 0x9fc13b821b0682 0x122c2be4a099532 0x2a7630286ca9537 0x2a7254fc6010db1))) (q (q (w 0x153c2bd4a9d867a 0x14442bb4aa1890a 0x13ec25e4aa38a96 0x1a042e686a0954b) (w 0x2aa62e886a2954f 0x9fc10d4aab8e42 0xef41e183850712 0x2abe0e382de955b)) (q (w 0xb7a558c3850435 0xb0a559c68b0716 0x2a1255ac0270052 0x14c0e54a858e26) (w 0x1b6255bc25305b2 0x1342dd4ab98c16 0x2af633886f69577 0x196a55fc6870b7e))))) (q (q (q (q (w 0x21a560c5df092a 0x1ccc0034ac388aa 0x2b160d688f08e67 0x1342563c6870b6d) (w 0x15442684ac98a96 0x172c34685ba9597 0x9dc4a14acd8b02 0x2b460e482e2959f)) (q (w 0xf0c1e083891285 0x2b56185839295a7 0xd824d7c391135d 0x95c16f4ad78426) (w 0xb9412982e295b3 0x15fc2d34adb8536 0x2abe3478aae95bb 0x2b5256fc68f05c9))) (q (q (w 0xafa56ac2e515b6 0x15444964a2b9456 0x2b8e4d782e495c3 0xaf2572c57f0b51) (w 0x2b8a56ac29b15aa 0x1a2c1724ae38d16 0x284437b4ae78716 0x12e41f0819e95d3)) (q (w 0x174c20d4aeb857e 0x1440524aed892a 0x4408240a58096 0x146c25b4105820e) (w 0x18341ee8598820f 0xd4c1a1821a95df 0x824109836295e3 0x2bd633a86f695e7)))) (q (q (q (w 0x2bb257bc6a70dc9 0x1a9c18c4af987fa 0x1be43188a1095f7 0xcd43ea4afd8dfa) (w 0xd9437c4aff91e6 0x2c0633086a50592 0x2b3e5698acf1559 0x2b4e1a5827f0785)) (q (w 0x1bee37d86690df9 0x67a37ec545121d 0x2ada581c02f0466 0x5dc5814ab782f2) (w 0x7360bc81cc9607 0x1af2152c17b0549 0x17ec31d46bd8bfe 0x100e1e884028c77))) (q (q (w 0x72a2c1c3d50b05 0x5e40e841cb82f2 0x73e0bc81ce83a3 0x67a30ec5f90c39) (w 0x5dc0ce419f82ee 0x6860bb81a0833b 0x26f20d1c1770345 0x1a0c34d49bd8bf6)) (q (w 0x2c1e34186a0960b 0x2502573c2e915cd 0x17c43044b098e42 0x6d60b881b48c13) (w 0xa620dbc171036d 0xf241f8429982e6 0x189e2f9862687e3 0x18921ecc3c707b1)))))) (q (q (q (q (q (w 0xbcc4c046258be6 0x27161e789c49303 0x2a22501c68f1405 0x10c44904a89842e) (w 0x2a3e2f98a8e9243 0x1a047c015011d 0x1ca4003472f8e5e 0x1ca639f8206800f)) (q (w 0xa62103c741040d 0x1d8c21042998e9e 0x1d063b284208e7f 0x1d62210c7670841) (w 0x1df43ba474f8efa 0x1ca63be87288eb3 0x1a39fc77d0e7d 0x1dfc10340078efe))) (q (q (w 0x1d063bf8740840f 0x1d7239ec77b0e79 0x1dec14c475d8ef6 0x1d7e3b7875e8533) (w 0x1082397c76f0e5d 0x22dc00d44218ede 0x10ae215801a8ec7 0x6a1e9c3d30035)) (q (w 0x205400d43cf879e 0x1d9e45a801a8ecb 0x6a1e2c3c50035 0xf5400d43d187a2) (w 0x1096212801a87ab 0x6a218c4310035 0x22b400d476f908e 0x1dee447801a8eeb)))) (q (q (q (w 0x6a3bec8bf0035 0x229400d477f9186 0x211e43c801a902b 0x6a43cc8b10035) (w 0x22a400d47a98f52 0x2186430801a911f 0x10d200dc7cd0035 0x206421a40198032)) (q (w 0x3e00784348f9b 0x1f3200ac0150869 0x20c43b144359062 0x160e0be85828ec7) (w 0x1d9a3b2c16d0ec9 0x205c1e24767905e 0xf560be83d4878b 0x1dd23b7c8050edd))) (q (q (w 0x20443bd4775904a 0x1df641c877c8ef7 0x20523bfc83d0efd 0x203442347cd903a) (w 0x20664148878902b 0x223a3d4c79d0f51 0x202443048259042 0x6e3e0801a908f)) (q (w 0x2482430ca0305b9 0x2404748798cd2 0x223e0c18a24811f 0x229600a800f07a5) (w 0x22a6253891b0c5e 0x1642456c36b1251 0x267415445918306 0x154c45248b18306))))) (q (q (q (q (w 0x12942fc86111152 0x146c25b8925094e 0x129c1f183d2914b 0x22a628d84b7097a) (w 0x22d6196832f0fb9 0x22de149829113e5 0x12542ef83e10839 0x28ac014819e917f)) (q (w 0x6445d48c3857e 0x248647c800f002a 0x177c24a83e50839 0xdac07c82c8924b) (w 0x280e34785ba933b 0x28962a685530029 0xaf2585c37f1251 0x19d435c8a2b06c2))) (q (q (w 0x2c3e14f82be961b 0xe724cdc9af1335 0xcb41d04b1186e6 0x12542f6841a9627) (w 0x2c5e1968b10962b 0x2c662ea86290ca9 0x2c6e1b9836b1115 0x1f1258ec191057d)) (q (w 0x15ca58fc32f066a 0x2c8e2a98b21890a 0x16da592c3351215 0xf02593c6290382) (w 0xf5c25d4b298712 0x2cb605282e29657 0xaea597c61f0dc9 0x2a2414e8b318066)))) (q (q (q (w 0x6143a983d89513 0x197c3624b338e7e 0x8bc4d04b358b16 0x27ca4d0c6df0db6) (w 0x1be259bc1a9035e 0x8d40cf4b398d62 0x19d415d82bd0066 0xaf259dc6df0db6)) (q (w 0x1b92544c29d1512 0x14c44d949f993f2 0x2cf633984d49367 0x247a59fc1ad15b9) (w 0x7625a0c37f01d6 0x2ce25a1c17102de 0xba450e4b458d12 0x2d262aa8920968f))) (q (q (w 0x1a2451e8b4508e6 0x31c0bf82c0968b 0x2d3635a86da9697 0x21a5a7c22b033d) (w 0x38425b4b51889e 0x16a25aac52916a7 0x2d662bf8b57835a 0x2d6e06d80e30789)) (q (w 0x24825aec3f70829 0x114436d4b5f8896 0x1ac44b18b4516c3 0x2d8e1f98916968b) (w 0x12da5b2c52512c1 0x3243974b6781c6 0x5400c877a8193 0x543bf4b69801e)))))))) (q (q (q (q (q (q (q (w 0x2ba5b5c901001e 0xb825b6c07b00de 0xde43734b6f85d2 0x5d42c5882296e3) (w 0x3fc3bf4b7382de 0x2dde07582c896eb 0x23ea5bcc53d0ff9 0x2dee2f885f70d8e)) (q (w 0xca4355c6ab0d91 0x2df634486fe8653 0x2a025bfcb791209 0x9143724a8181fe) (w 0x1c1c4b14b818486 0x2cbe3528b2e9707 0xc0a5c2c61f0cb1 0x2e1e16182c10536))) (q (q (w 0x2e2613887290e91 0x2cbe36c8b2f0cb1 0x2e2e34683f9099d 0x1d5a304c2230c11) (w 0xf1c01283d90e66 0xa6c17482bc971b 0x2e463488a60971f 0x2bf25c9c70313e1)) (q (w 0xba41c583bb0696 0x198c2d44b958e22 0x3fc07e877c972f 0x2e6e12182c69733) (w 0x2e760b8816f03b5 0x16a2355c3230d55 0x90456e40438086 0x15fc2c54b9f848a)))) (q (q (q (w 0x2e8e3ab83d89743 0x10a5d2c34f171d 0x18a432d40418082 0x2e9e2bf85888087) (w 0x2ea6174834f1439 0x22325d5c74b04e1 0x1dca5d6c8bd0e3a 0x1dce2f886090e8e)) (q (w 0x2ebe2fb85f30dc5 0x16d25d8c6290df5 0x15fc0204bb387f2 0x2ede25184ba976b) (w 0xe725dcc31d0739 0x128c5a94bbb86d2 0x2dbe14d8b6e977b 0xf3a5dfc05709a1))) (q (q (w 0x2ef43de4bc1806e 0xc8c1b3839c9787 0x2f1e309819e978b 0x3c00c80150ee9) (w 0x61403181de9793 0x2f2e5de87c6830b 0x243a5e6cbbd0fbd 0x1a445b74bcf8a7a)) (q (w 0xd3c41c8a8697a3 0x1a2431485bc950f 0x2f56297890e97a7 0x2da25e0c1771781) (w 0x14e43734b699136 0x2f6635786e497af 0x14b25edc0eb0595 0x27c25eec4b90896))))) (q (q (q (q (w 0x184c4b14bdf8c5e 0x52c3f54be186b2 0x2a2410d4be382ba 0x2f9e00c83d097cb) (w 0x1bda3bcc7790c49 0x18c41a34be9870e 0x2eee1918bba97d7 0x2fb613182670e89)) (q (w 0x2fbe31681c70b6d 0x2bf25f8c70317c1 0x1a2c1c58b9504fe 0x543e64b958e22) (w 0x2fce4668019001e 0xeea5fac67b096d 0x16d25fbc2e90712 0xfe431484d90cee))) (q (q (w 0x180c3624bf98ba6 0x98c133873917f7 0x1a9c29c8531073e 0x98e4b486ab06da) (w 0x16d455b86710dfd 0x1a343148bd317f2 0x2a04269453187f2 0x28ac57545398d22)) (q (w 0x1aae49a829f01b6 0xfec267868916fd 0x14e418186ab1176 0x128c49a88350a5e) (w 0xfec07f84d4956f 0xfcc5af4aeb8d22 0x29fc25b84b909e6 0x22ec07e80db018a)))) (q (q (q (w 0x24d414d853915d6 0xf6c20a4b5f8946 0x15540248921091a 0x1a245b184cf09aa) (w 0x25a25bfc3fb0946 0x2dfc4828bd38d4e 0x221c18186ab1176 0x128c49a8ab716be)) (q (w 0x2274467883503a6 0x2fac5a24ab789c2 0x1c0c5f089af147a 0x1a4448188f9106a) (w 0x2f961a38be4968b 0x184432c84450dad 0x15542ab824f1242 0x2f9431889f10dee))) (q (q (w 0x1a24358870317c2 0xc0c48188f9106a 0x2d7c4434b45968a 0x2fae51b87fc97cb) (w 0x106c5f585d31589 0x9ac3c8849900d2 0x277c1644ac5913a 0xfec562839e93bf)) (q (w 0xc0c1b686ab1176 0x128c5af8935110e 0x227455b8b45120a 0x1384467883503a6) (w 0x1c441c38afc956f 0x9dc1c38ae8958b 0x1632574c71104fe 0x14f44824b458afe)))))) (q (q (q (q (q (w 0x20d444387fd172a 0x174c2984b5f8a5e 0x1adc21b89208a63 0x1bec37c87390c5e) (w 0x20cc1b2837506f6 0x14ec16688b911ee 0x1c443fe80eb0a66 0x23e43448ac5043a)) (q (w 0x14c447881ad106a 0x2d7c0e9852f120a 0x2adc2708b79119e 0x105401388c286eb) (w 0x2a0c49083df091a 0x2acc2aa85570996 0xa6c1748b9515ce 0x118c2d44533906a))) (q (q (w 0x6b42bf85c5167e 0xa5c1bd89f28a77 0x3ac5ed82cd052a 0x23dc419806300be) (w 0x2b140d6821d1172 0x2d2a10ec83511f2 0x2f6c08481db051a 0x2b141a5821d01d6)) (q (w 0x171441a88f90d12 0x74c29888f1035a 0x18a4534421d8ffa 0x444273437b8ba6) (w 0x240c25086a909fa 0x1d6c30880070e82 0x14ec30f83f10cb2 0x23dc4198b3f0b52)))) (q (q (q (w 0x6b42bf84371172 0xa241bd88f10b8a 0x18c02f80650f22 0xdea031c48d0e22) (w 0x446388862915d2 0x128c1bdc3db0971 0x3ac0318109018e 0x15542ab87fd1242)) (q (w 0x24142998887043a 0x138446788e703a6 0x2e2a031c375156e 0x6b451b421d8946) (w 0x1ff410e88f106eb 0x18c27088cf17ca 0x16d412b821a886f 0x184c33886b50b76))) (q (q (w 0xeea250c6df0db6 0xfe420d453186ca 0x187c37545338ba6 0x120424689208dd7) (w 0x23c40d68bea9187 0x196c14480749507 0x156c29984730092 0x1c7425085131186)) (q (w 0x1ff448c8903069e 0x1a342e983f909aa 0x1b8447c88350abe 0x2f9454184a3126a) (w 0x74c55b8063086e 0x1ff2031c4e1119e 0x18e27080630296 0x1b6221bc6b50db1))))) (q (q (q (q (w 0x545e044a18c26 0x27d628389f49507 0x2ade31583f50b79 0x2d2e480801916d5) (w 0x27d25afc7091609 0x187c3744b6b8d4e 0x2d662e28b5896f3 0x2f9613f82770435)) (q (w 0x2fae0bd81770575 0x16ea5f0cbe1070d 0x6a5fcc4d90cee 0x98a5fec0e101c6) (w 0xfec5f342638d4e 0x8d430e4be787e6 0x4ac05186570582 0x133c29789688257))) (q (q (w 0x12e4225851517ce 0x128c49a80e11786 0x1a9c3de87e30ff6 0x1c5438487ff1002) (w 0x2dac4004bff8d06 0x2ffc38a87090ffe 0x2ffe17687eb0fd2 0x30061608b03025d)) (q (w 0x289c09682790155 0xa7c05e812b1802 0x11d4034877f0257 0x133c26a841b08e6) (w 0x112c28a8b4b17ce 0x24d40708bcd0972 0x240441e87df0946 0x1a0c0e987950932)))) (q (q (q (w 0x18c38487150d32 0x1a40958814825b 0x106c2ad847308ea 0x149c5f384cf09aa) (w 0x2f2c40680e10a2a 0x128c49a87c7110a 0x4ac3be4c038932 0x156c239847500d2)) (q (w 0x2f9c26784d50836 0x145448c883911fa 0x38425c899907b6 0x24d434181d30abe) (w 0x1f72095c4990946 0x4ac23ac53d1222 0x1a0c0e9855f1806 0x1e1c48c87928257))) (q (q (w 0x1c54384812d0256 0x18c5ff869905da 0x6400a83ce8257 0x38428a85270972) (w 0x1f1c4428bcb101a 0xcd41ce412d8946 0x222c514836b0f0f 0x22223c9c7091142)) (q (w 0x277a601c87516d6 0x30161bf80eb0a7a 0x300c6028919113d 0xf423c9c7150f26) (w 0xbb43c94c0781b6 0x4ae031812b17fe 0x10723c9c4a31269 0x1c240314bff87be))))))) (q (q (q (q (q (q (w 0x2ff606d8bfc9813 0x6c1e885150869 0x277e1b689de9817 0x1dec3bf8b6b0ef9) (w 0x1264037841a981b 0x16d412b81ca981f 0x126420d4c118b76 0x12403a4c1380d2)) (q (w 0xfcc24084d50836 0x128c34181d3025a 0x1c54601412d8f26 0xbb4604888b025a) (w 0x4ac04d80630d32 0x13a4240855a825b 0x62601c4cf0836 0x30263ea88ef0a2a))) (q (q (w 0x2d644758a370fe9 0xfcc6058c09035a 0xf6c60183ed07f2 0x2ff403a84b91332) (w 0x26c34181d30abe 0x11d2604c7930946 0x26645e18bcd01c2 0xfec26a80491806)) (q (w 0x128c341855f1812 0x2f0e2c1867c88eb 0x14b41fc843310f2 0x12e44cc83db1806) (w 0x303400b829f01b6 0x128c341855f00ea 0x2f0a43cc11f0f26 0x16f4159843309e2)))) (q (q (q (w 0x120432389990ab6 0x124029841b1806 0x21e41fd84cf09aa 0x74c2af871508ea) (w 0x1c24251809b0d06 0x17f42c1409b8d32 0x106c015841288eb 0x18c04d812c8d33)) (q (w 0xdb41cf409b8256 0x4b606d84b88257 0x26c43cc5e90d41 0x21e204dc0630d06) (w 0x2cc415e4bc38d06 0x2f360d681d89663 0xfec202812d07a1 0x1052202c7930946))) (q (q (w 0x17a434d4c038092 0x18c341809b1813 0x302e27586bc8137 0x30361fd80ff09a1) (w 0x1a7a60ac6a70dc5 0x306617b8c178e46 0x26e03186830136 0x1a0c04d8c1917c5)) (q (w 0x18bc506409b80c6 0x1844292892a97c7 0x38451382bc9257 0x21ec176897e9833) (w 0x18c2f4809b00c6 0x19fc384869a9837 0x2fca60fc063183b 0x129c25283d307ee))))) (q (q (q (q (w 0xfd44644c21903a 0x2adc5ac88c89847 0x106c3ad804b07e2 0xe422c84810e82) (w 0xf8c3e68bf31842 0x19b425384a507b6 0x140c27e84b7097a 0x98c46588a309f6)) (q (w 0x232c451881b01c2 0x231c35389f50f9e 0x26c4488c1b02ba 0x26c4688c1f11a6) (w 0x12da131c0630bd2 0x19a433686db056a 0xb025acc69b0d46 0x11c40cf84130966))) (q (q (w 0x197452e86130daa 0x19b449a866f16b2 0x297624087150d36 0x2fcc52e8261073d) (w 0x2d641b68b650a26 0x307434d88d30cda 0x26c448815d03a6 0x18c13187151836)) (q (w 0x1a8a131c0630bd2 0x2976031826305ee 0x29725acc0eb0fe1 0x18c13187230bd2) (w 0x2cc45e382ba80c7 0x98e334866f0db2 0xb2252ecb9f073d 0xfc25cfc0eb06d6)))) (q (q (q (w 0x116c2d24bc7808a 0x6e416f445b88be 0x307e2aa84ce9837 0x169a593c5d5164d) (w 0x16b42db4c218c3e 0x16b633f86e10b6a 0xf42612c32f0d8d 0x146428680b5001e)) (q (w 0x309e02a84b50972 0x1af2614c0bd0239 0x67a377c6ef062a 0x1c8c3514c2b87c2) (w 0x1592617c5e9185b 0x1c5c34f447d88fa 0x26de38589b69863 0x28f2619c46f0805))) (q (q (w 0x15a42b64c358d16 0x30de38d86d68adb 0x1b5a61cc51b0979 0x2f945944c3b8c16) (w 0x30f6556834315e2 0x2ba2568c68f15a1 0x2792574c6870c52 0x12c55d4c3f863a)) (q (w 0x3106306865c9577 0x28f2621c0291499 0x1c7461e4c458e0e 0x311e38c869e987b) (w 0x1a8a624c7150d3d 0xe1c1de4c4b8e12 0x16540cf4c4d95a6 0xf8c6154595806e)))))) (q (q (q (q (q (w 0xafc515819e9857 0x183c0cc859a989f 0x314e340869c98a3 0x31562da82cf0b6d) (w 0x315e2e685810b31 0x135256cc25b15b1 0x30ac25e4c598946 0x38c06d876e98b7)) (q (w 0x317e02981ce98bb 0x31861aa8529127d 0x12d2631c3f90825 0xf8425a4c658946) (w 0x316e62d82be98cf 0xb74634c24d039d 0x31b628d86de98d7 0x3162637c4950cb9))) (q (q (w 0xedc2ba4c7181fe 0xede2a7847f0ae6 0xb1a639c4950af5 0x2ac263ac17102e6) (w 0x19f2558c3bb17ee 0xf8c25a4c778b02 0xaf414f8bc098f3 0x2dc1e24c7b8586)) (q (w 0x13b427a8c79096e 0x31fe19d89d298fb 0x320606f83e30979 0x1a2458080eb0fd9) (w 0x2512580c6a71182 0x13b42798c838e36 0x321e24d8578990b 0x2304644c6a70ccd)))) (q (q (q (w 0xf341e585730e1e 0xfd42da4c8b851e 0x1a1c31486f4991b 0x3246197890a991f) (w 0xf341e5828f0ccd 0x206040891c9927 0x130a5d9c68d1765 0x16da64ac3cb0792)) (q (w 0x154c37d41e183c2 0xf1264cc62f192f 0x121464dc019001e 0x327e19a892e993b) (w 0x12e2650c1831689 0x8d40ce4ca387c2 0x329e1aa86de994b 0x2d5a4adc68d12b5))) (q (q (w 0x1b6a654c3cd0792 0x124464e4cab86aa 0xa7c0c883c4993b 0x229a656c2bd0586) (w 0x1e4c4514caf89c2 0x32ce1e28cb189be 0xa1417a85ed03f1 0x12dc28c8018996b)) (q (w 0x229c4518cb789ae 0x30c05e84e109be 0x228a659c8b31966 0x32e626f8ca30946) (w 0x2d6c63e8cb30f4d 0x32ee1fc84189967 0x1b6c65ec51b195d 0x32fe1cb86bf175a))))) (q (q (q (q (w 0x22bc4ad80bd0201 0x22f2660c4a30b86 0x274c18e833b197e 0xa3c33386a501a2) (w 0x1b7265fc3cd0796 0x15446574cc38a52 0x1a9c46087111602 0x137c4518cc3117a)) (q (w 0xf1c2c486010d4a 0xf2c1e686671156 0x1c443448be8878f 0x22f435388c10c62) (w 0xf1c1aa83510682 0x199c3528cbf0f96 0x205c26f88a31982 0x1e9c1e683cb1166))) (q (q (w 0x32cc42f8877051e 0x1a9433343519156 0x16261e683cb078f 0xa3c2c48cbd1875) (w 0x162635f8397175a 0x2c0605b80df0789 0xcec1554bad9972 0x2eb43e58cbd81a2)) (q (w 0xa3c1a88589117a 0x21dc3d38cb310be 0xa3c5cf87ec86a3 0x1e9c1a8888d10be) (w 0x1e9c658835190ee 0x228c4598cb68b13 0x32bc05e80c309be 0x1e9c63e8589078a)))) (q (q (q (w 0x26ea1a8c35116b6 0x137c45145898d62 0x128c28d8c789377 0x24de1478936973f) (w 0x128c25c80df0231 0xf1426e88a307c6 0x46c58088a8975b 0x31e433986db061e)) (q (w 0xf1440b87170a36 0x3e429b8c949963 0x229c5d687a69967 0xd4445c8c7d1962) (w 0x32c635a811c975b 0x134a65bc3f309a9 0x32dc00c4cbf8d06 0x1a0c05e80c31166))) (q (q (w 0x149405b89989983 0xcb41ce4cc19982 0x331e2f48c1c998b 0x2dda664c0f30985) (w 0x14a44cc4ccb851e 0x333e2eb8a14999b 0x13744534cd1915e 0x3304451810719a7)) (q (w 0x2eb43d380c3016e 0x2eb61a888b918fa 0x2662660c28f1979 0x12da66ac4a317ba) (w 0x13744514bdd97ba 0x330442f8b5b19aa 0x1e9c45e87cb114e 0x228c65987ec99ab))))))))) (q (q (q (q (q (q (q (q (w 0x2c0449988770946 0x32a442243c5878a 0xf1466a4cd7915e 0x229c43b8c7d175a) (w 0x228c2ab8cbe878b 0x6448c8cb31182 0x30c05e87ed06f6 0x22cc66a8b01078a)) (q (w 0xd4445c8c7d10ee 0x30e4538bad117a 0x269a1e2c26b073d 0x1692580c3f90bae) (w 0x22cc64e4cb38c3e 0x324e3538c92993b 0x130a66ac7210d45 0x33663f688a301f2))) (q (q (w 0x14bc1e583c90aa2 0x33765e988c099b7 0xbec446852f19b6 0x17a43518ca9108a) (w 0x33463908cd10e42 0xbdc66fcc9f1119 0x13ec3e58cc110be 0x1c842bd8573024a)) (q (w 0x32746688b0919c3 0x338e2e68a1499a3 0xd4445c8c7d19a1 0x22f443b87a70186) (w 0xf246644cd1975a 0xdfc6654cc98796 0x228a673c7ed19cb 0x1c84664869b0d06)))) (q (q (q (w 0x3382674c5c10a5e 0x170466a8ce9193a 0x31f45d688bd19a2 0x22e443b80c30f4e) (w 0x19fc34d4bad86a2 0x2eb44608c7d8e16 0x17a41a888b90186 0x134a061c3511172)) (q (w 0x4721a8c4cf00aa 0x178c2eb8583062e 0x1a0c1a884f30022 0x160e06188b30946) (w 0x2eb600885230231 0x33461b58151073d 0x338634184a306a1 0x5252fc68314bd))) (q (q (w 0x1354268846b0952 0x14c341841b134e 0x1c8434d4ce98096 0x1fb2676c68319d7) (w 0x1c5446088bd1232 0x229c341869b183a 0x33a42dd4cef99da 0x21dc2c18cee99e3)) (q (w 0x33be02984d48b07 0x307264ac0f91929 0xad40834cf38ba2 0x1a8c334866d0db6) (w 0x5267ac51b0d36 0x14bc64a4cf78922 0x228c45389450fda 0x15ec29784c2992b))))) (q (q (q (q (w 0x1484092801508fe 0xf2464a84ed0232 0x229c00883cb1166 0x49645187ed01f2) (w 0x230445e8afb1119 0x49438587170e4a 0x30c45388a30fda 0x1662092c8770b06)) (q (w 0x6b45024c9587c2 0x228c26e87a699f3 0x2f4a092c1250b06 0xcb415545838a6a) (w 0x22e267ec28f19f7 0x33fe3d3812509c2 0x46a680c4a316c9 0x462681c6b509ee))) (q (q (w 0x120420e4d0589e6 0x13d427684b69a0f 0x13dc0088cb09a13 0xc3c642811a9963) (w 0x1c6c28d8d030db6 0x137c3d3411b8022 0x342e09288b9190b 0x148c1aa8cb10db5)) (q (w 0xc3c36d4cb18e3e 0x44681871f022e 0xc3c2768bac861f 0x1c6c453430f9962) (w 0x19a43398350975b 0x15dc09186da9963 0x46c6588bad0a46 0x33fc4538d0b1146)))) (q (q (q (w 0xdac09f411b8186 0x14bc3f680eb0292 0x1e9c187888d0236 0x229c43b80c30216) (w 0x2bec3f6411b99fe 0x5541ce4123917a 0x15d409087ca827f 0x5245888495066a)) (q (w 0x1a244608d090fda 0x1e9c26f88a306a2 0x22f427a84f309da 0x332c42f430f9172) (w 0x4641b5851d177a 0x137c45180110fda 0x46c18788b90f4e 0x30c0928cff114e))) (q (q (w 0x122c512411b90ee 0xc3e38989150aee 0x341427687271289 0x46c44680110232) (w 0x13d60618cff114e 0x217a291c9671375 0x546738521177a 0x228c4b684d71182)) (q (w 0x1e9c459852309be 0x245624585748a47 0xc3c42f8ce71181 0x594459851d177a) (w 0x13d429187a7020a 0x33fc453811b111a 0x30c43b81251172 0x4160a4839c8187)))))) (q (q (q (q (q (w 0x128c633411b86d6 0x223466e88bc824b 0x13d600a8c9c861f 0x52291c3e10979) (w 0x335a4b3c4d712ce 0x106c5768b150b82 0xf6c1fd89670092 0x128c25b84b516b6)) (q (w 0x1e9c26f88a3092a 0x12da4b3c8771166 0x128c4ad496d894e 0x326e00a8c9a9377) (w 0x13d221bc60b086d 0x13d622284851166 0x1b2428e83350f95 0x1c3c45e88c10d4e))) (q (q (w 0x24bc4604c9d8e36 0xf245508cd89963 0x326a1e4c52f0796 0xf242bd4c9b9166) (w 0xf2628684f51936 0x1c9c43b89670a32 0x87465488ae89eb 0x15a43d384df1146)) (q (w 0x21dc4b384f51953 0x93c32c44f58b92 0x21142e48ca899af 0x32741e44ca99156) (w 0x223428c84fb1952 0x259c43b884509ea 0x337c46043c99156 0x128c5508b630e4e)))) (q (q (q (w 0x22ae64288a289eb 0x22f464d87cb09ea 0x146c286851d0a32 0xcd465844f589f6) (w 0x283464d87cb0c5e 0x143428e8519117a 0x1f2e27d88b30a36 0x104c03584b31959)) (q (w 0x11c417a8943162a 0x283464d888d0c66 0x146c28685190f96 0x15bc45988170bda) (w 0x259c1e484f50ae2 0x2d6c65c87a68793 0x22fc1f08413009a 0xf261e485df092a))) (q (q (w 0x265227ac4a71945 0x153c64d45718e3e 0x1adc27c47cb8a96 0xd441e848178a9a) (w 0xf341e58c8892cf 0xd9407382c896b7 0x128c2a786fb15c2 0x2304387862f1156)) (q (w 0x146445e8c9b16b6 0x22ae147851b0a1a 0x23045ad8bad1179 0x137c45184a316c6) (w 0xa3c2af85730f4e 0x2b8642f88ab090a 0x1fb44608b0b1145 0x217c57085530a9e))))) (q (q (q (q (w 0x2c2c66d88c095c3 0x21dc1e4885f0fda 0x244468088bc975b 0x152c3f688c11936) (w 0x14bc5d688a30aa2 0x2eb643b83c915c2 0x12d4644c6730dad 0x26d264ec443088e)) (q (w 0x13e24dacc9b094a 0xf341e584a5078e 0x326c2488c8a878f 0x22ac5708bad078e) (w 0x21dc1e4885f051e 0x340445143c78186 0xf1c45e89b5190a 0x22ac0618ae1175a))) (q (q (w 0x30e43b83c910be 0x1e9a1e3c67f1811 0x1a0c60443c99992 0x14bc1e488a30797) (w 0x1c5c392830e879b 0xc3e29783cd0e16 0xf3606187211171 0xc3c1e685190ae5)) (q (w 0xc3e06188b910ee 0xf36147836d0591 0x14bc3e583c91145 0x228c67a81228793) (w 0x17a460e8ced1182 0x2302091c2f7111a 0x307445e87cb9926 0x217c06188b90a36)))) (q (q (q (w 0x15cc09185e910ee 0x30c45c830f0792 0x30c45c8b0910ee 0x125406188b90e42) (w 0x48e2ec86a08187 0x3042187c32f0551 0x26c2c08a7319d2 0x229c45982f9108a)) (q (w 0x228c1fc86830186 0x33c4608409b8bae 0xf262eb83f90d06 0x28dc3f6488d8b02) (w 0x230442288af035a 0x30743d382f90136 0x12fc2f488770d42 0x1c243e5409b8d06))) (q (q (w 0x217c5828715117a 0x26e2f488770136 0x26c45180c319a5 0x30c657409b8f4e) (w 0x196a04dc09b1172 0x11b432a40c38902 0x31c4e947cb8cba 0x22ae29484b490ef)) (q (w 0x177c457c3e10825 0x19524dac3f30902 0x5641ce4ae18c66 0x32162358414975b) (w 0x2d8a04dc09b0f4d 0xff42da4c8b8946 0x326e1b282e69927 0x1662654c4a909a5))))))) (q (q (q (q (q (q (w 0x32942cc4cad8cee 0x32be33b8ca58b3a 0x25ca658c4950839 0x1a441734cb98a32) (w 0x334e34288789993 0xb8266cc7150d39 0x146c25a4cdb8cf6 0x337e0e082e299bb)) (q (w 0x305a673c4270ab5 0x51458b4c178d0a 0x2f7e2a98bde962f 0x44e25681130189) (w 0x1052674c32f0739 0x12145f14cf180de 0x4c25f1c70f0846 0xaea67fc52100fe))) (q (q (w 0xb7a681c193053a 0x1a0466c4d058d1e 0x11c4026840299b3 0x16d2684c413083a) (w 0xdc0ce4d0b8d0e 0x16a412481b49a1b 0xbcc4a84d0f8b4a 0x26360ae898c9a23)) (q (w 0x3c00a80190f51 0x11fc67b4d138f6a 0x30d64d78c3499ef 0x1b5c11c830b0435) (w 0xacc1524d158db6 0x22dc15542b38172 0x1a242548c1e916f 0x19c41aa86d8983f)))) (q (q (q (w 0x346628c89609a2f 0xce415482270d99 0x347607982ca9a37 0xc3a68fc9e71075) (w 0x201c187c16f02e6 0x348e1768cd29a43 0x24ba60dc3891835 0x127c1f84d2589f6)) (q (w 0x169c2d486210e7e 0x1d4c2e9874f104e 0x2dcc2c6860307b2 0x5c42ef86671046) (w 0x5bc001800102e6 0x1704415881302ea 0x38c58e4d278d4e 0x261e07f8986963b))) (q (q (w 0x34a619a81450739 0xfbc3a987590c4d 0x180c5728add07b2 0x208c5b988270b1a) (w 0x40b885df0ba6 0x1704102817502de 0x10162028a7e87df 0x128c2028aeb0ec9)) (q (w 0x349c0b683ef1036 0x206c69383ee880b 0x2ac21f7c4050f26 0x2ea40c581ef0e3a) (w 0x20dc416816d069e 0x1e6a202c2eb07de 0x2ac6419875989c2 0x146c59d4d2b9a46))))) (q (q (q (q (w 0xd3c38f84050bbe 0x207c1f7883705d2 0x308432c44059a56 0x162c2e98601104e) (w 0x5bc0b885df1046 0x1e1424d85c102ea 0x1c6c5a1826104d6 0x207c1f788370b82)) (q (w 0xfbe202880f1a56 0xfbe1f785ed1005 0x36c202cb1d0ec9 0xbac14d82e3037e) (w 0x64401381fc9843 0x34b626f881a9a57 0xb64695876501fe 0xbac1f78d231066))) (q (q (w 0x1012695c0b50f36 0x2d469582df00a6 0x3086175829b1842 0x1e6c61086911a59) (w 0x20ca610cd231066 0x34ae3cd8d2309be 0x93c3b2819103f1 0x6e456d82df01fa)) (q (w 0x1a44175898707de 0x3f42024adb8536 0xa6c34882eb130e 0x2c72202cd2b1036) (w 0x86a58ec2eb0536 0x12ac06283131456 0x10141728b1d0eca 0x206c348898715b6)))) (q (q (q (w 0xa6c416816d1a56 0x2a42189cc2105d6 0x18042c54405838e 0x208c1fc8acc9523) (w 0x128c6514acd8b92 0x166427d8a1e95b7 0x20cc26f879a9843 0x29fc34c87649a5b)) (q (w 0x206c56683f90392 0x209c1f784951a56 0x200c69188330b8e 0x1d6440f4d2b8626) (w 0x1d6669188331a56 0xf5c1f0858d1045 0x12640ba816f083a 0x1943c2805907de))) (q (q (w 0x5bc0b881db0f36 0xc4e18988030eb2 0x209a1f7c4970839 0x5c41f683f915ca) (w 0x1940ed47598836 0x34ae00787649a47 0xafa697c7171281 0x643b24d318cf6)) (q (w 0x33d2699c00f002a 0x5c468e4cf58e36 0x247a69ac79b02e6 0x3ac29e891f86fe) (w 0x5c45ed87e09a6f 0x1e6c189880b02e6 0x34e633b89ec8627 0x28f631486871479)))))) (q (q (q (q (q (w 0x302269dc5c7104d 0x34fe3418d3d8e42 0x1b8a695c0151a55 0x25a2371c6a70a6a) (w 0xbdc6174d418a6a 0x351663a880a9a87 0x340a355c4a70d55 0x2a5a681c2f5067e)) (q (w 0x31345698943070e 0x162c30183d8952f 0x5d40b780010b1a 0x31361898d208003) (w 0x200c1dd82611685 0x20ec1c585ed0e22 0x313440785c11a4e 0xc4c40382a9063a))) (q (q (w 0x208a690c17302de 0x1d540008d479946 0x31c0ba8667093a 0x201c0b78173055a) (w 0x127465147558626 0x352e00a87649a93 0x20b429385151a65 0x1cfc22c84bd1a9b)) (q (w 0x180c00083d70ea6 0x35244118b730b1a 0x199c24f882b1026 0x3443df80c702ea) (w 0x201c0b78173055a 0x2ada409c79b0626 0x172441388030382 0x1b8c41d482b8b86)))) (q (q (q (w 0x197432b87110c3e 0x209c2e38803050a 0x208c1f085990b02 0x120436286011056) (w 0x13ec28e8d4d103e 0x199c24e8813096e 0x31c626880f02ea 0x5cc15680d10f7e)) (q (w 0x3484189880702de 0x20ae3cd8cd31066 0x30826a4c3e10975 0x170c41184b707c2) (w 0x1a3c4138d211026 0xab4063882b0cd6 0x12740b78cd31066 0x5d418988070cce))) (q (q (w 0x1604610481382e6 0x209c41183e11a92 0x20ae2e085c70b92 0x81410187551755) (w 0x20ac0ed80651686 0xbc441982ad018e 0xc4c4038667093a 0x5bc0b8817302ea)) (q (w 0x203c40982ef1006 0x202a101c79b189a 0x5c43cd82031a3a 0x3534531420382e6) (w 0x196c30084810b1e 0x170c41386291632 0x5d40b78ca31046 0x20ec14287110b82))))) (q (q (q (q (w 0xaa419d87bf0d4e 0xc4c403816f02e6 0x30a102cc4d101e 0x6546a540c38c5e) (w 0x170c41189ed0c1a 0x196c32e8629104e 0x129c2528677105a 0x34aa3aac5c10186)) (q (w 0x1c440618755091a 0x12942e0882d050a 0x31c1564755894e 0x31344078755040a) (w 0xc4c403816f02e6 0x203a102c6a71076 0x19fc35082fb189a 0x1a9c41d82051066))) (q (q (w 0x1c3434d42058b82 0x1c445f447558cfe 0xf842c085990c1e 0x209c41186870c52) (w 0x1d5441985c70b92 0x8144018c4d101e 0x20ec352882d02da 0x2dca102c5c10d4e)) (q (w 0x5cc15486c10bc6 0x814189880702de 0x20ec626880f0eaa 0x80e1018d2d0d4e) (w 0x16b2102c18d0401 0xa8416f46c18c52 0x1a1417986a09027 0x26c618e89b09757)))) (q (q (q (w 0x2fa60b781730559 0x202a610c313100e 0x1c6435182f11a6a 0x202a669c203106e) (w 0x5c4342867f1a3e 0x1a6c669880f02e6 0x298e0638a6299a7 0x80c41b871519a5)) (q (w 0xc7415442038bd2 0x1b6a68ec3bf19a7 0x11ac2be4d1f8a52 0x34ae17788029a43) (w 0x34d628d871f12ed 0x1012101c2031a59 0x174436044058d1e 0x1c5418788368d83))) (q (q (w 0x206c1e58313100e 0x1c8c1e5430f8406 0x206c187880f1a5b 0x20b4699430f8406) (w 0x3526236863a9a67 0x34ca6a5c6550cba 0x195432e86330886 0x166401b819d04ea)) (q (w 0x1acc1ae83490b36 0x182c61d89830ce2 0x14a4189882d02da 0x5bc0b98cd286bb) (w 0x163a669c313100e 0x31c25184bb07ae 0x206c0ba816f1842 0x334c36f86010406)))))))) (q (q (q (q (q (q (q (w 0xd76294835d1046 0xd743df80d117d1 0xd763cd8313100e 0x1dc4231874f07e1) (w 0x10f430485a90b4e 0x2dcc41381d90b1a 0x177c2e988031046 0x5bc00181710bda)) (q (w 0xd742e0820302ea 0xd544d4435d906e 0x1dc6626835c8c13 0x26a60b2851d12ed) (w 0xcec3df8771101e 0xd740b9816f0552 0x35125b9c313100e 0xefc1e1836505de))) (q (q (w 0x2fa63b8880f050a 0x206c65187591045 0x1e1469384990406 0x20ac5ce805900ca) (w 0x20cc0ba8667093a 0x12760b986a7061e 0x202c48782ef0a61 0xa143f08a370a7a)) (q (w 0x203c0b8849d1006 0x5bc154831d0ee2 0xc4c4038b73103e 0x31c3cd817306ba) (w 0x34ec5a1449d9842 0x2fa41308ae91006 0xaa41b2831d077e 0x20b40b6817318ea)))) (q (q (q (w 0x201c187883302de 0x20ec3b8880f0626 0x2f9468e4531893a 0x20b40b681730d72) (w 0xe2c189880702de 0x1dc440785311016 0x34aa333c49d1076 0x1efc2d38a090b8e)) (q (w 0x18a44138c2101a2 0xe2c33386f70c3e 0x5b40b885311016 0x1dc44078175105a) (w 0x206c24e883b0d12 0xc3c419879b0406 0x351a298c313100e 0x31c2d384a30b86))) (q (q (w 0x187c31488271842 0x1a240ba81710dee 0x80c40d849d1076 0x202a333c30f1066) (w 0x5c41c587e117b6 0x20ac691475982e6 0xc741dd82ef1006 0x2f6c063880b0552)) (q (w 0x5bc0b981711842 0x201c187883306ba 0x5843f087850626 0x1ae45f282d30f7e) (w 0x1d6433386730d4a 0x127441d879b0a62 0x5bc416816d02e6 0x203c1ae8313100e))))) (q (q (q (q (w 0x313441b416d8ee2 0x1d3c3a942d3901e 0x2b94000846307e2 0xc0b885c315ba) (w 0x618788330406 0x3f44e680710ec9 0x441389bb0382 0xbbc6518aeb1046)) (q (w 0x31c101881b0946 0x1efc4d188371842 0x128c61080c701a2 0x206c18988070f36) (w 0x5bc4bc40038406 0xc4c40380031016 0x208c000882686bb 0x206c2518ca31376))) (q (q (w 0x39c38e88370406 0x5b40b981710596 0xd7406380031016 0x31344d188368003) (w 0x1e6c06887bf0946 0x203c101881b018e 0x618988070002 0xf8c6268cdd106d)) (q (w 0x128c57580fd0eca 0xab2001c2031036 0x201c0b781730002 0x1c4c16940018626) (w 0x72a169c16d0e0a 0x203c025862d0006 0x16045668aed0b6a 0x1a341fc895b0e4e)))) (q (q (q (w 0x171c2e488271046 0x20cc101881b0b82 0x4401816d061e 0x58c24b8b6c8007) (w 0x3f43c287bf0eca 0x202c03280d101fe 0x206c07382cb0f36 0x5cc1568b9d0406)) (q (w 0x201c0b881d904c2 0x5bc00088030626 0x16a41fc88268003 0x5d40b884d507da) (w 0xc00082031036 0x279c393880e8003 0x20ec00086911016 0x206c0b9817105a6))) (q (q (w 0x206c251816d0406 0xc3c55840018406 0x32fa000c001103e 0x1c0c51e40038946) (w 0x5be38e860882db 0x2b920b8c70f1645 0x170c56e41738b86 0x80e3408c5482eb)) (q (w 0x3272169c687164d 0x1a0463b430f888a 0xd763488c708627 0x33fa24ec691130d) (w 0x175c66c453182c6 0x199e3588b0c8c13 0x2f8a355c0170d55 0xba4567474f885e)))))) (q (q (q (q (q (w 0x1d6638788a48ea7 0x2fea088c6870221 0x1c4454b44398872 0x1dc63888be08ecb) (w 0x2cfa3c2c15b0789 0x17145a2479b8b8a 0x1f865158c5a8f7f 0x16e62dc866b0b79)) (q (w 0x238a088c4290221 0x22ea2dec5c70b92 0x29f2401c85500d6 0x60c4bc4807816a) (w 0x112c22781329017 0x113e0c58ba88267 0x32600080cf0191 0x267a067c0191505))) (q (q (w 0x203e29480e11246 0x27ca40dc5c31941 0x90c18380b30082 0xb2c0ec82ad0552) (w 0x40d6828f0b66 0x76411082a88167 0x2ce0d6828f0166 0xa3c059801f0559)) (q (w 0x7e0ed82c50136 0x60c2bf81ad0b8a 0x90e0c482ac8167 0x17e0d7805f03b5) (w 0x1a7240fc70f190d 0x1972411c68505e6 0xb2a413c6130502 0x113436f482b835a)))) (q (q (q (w 0x20ce1768988905b 0x33d441bc4dd1125 0x17a43d28b051122 0x125c2be483b8e2a) (w 0xc1c18482c6892f 0x22964728bc88613 0x261e30983590dbd 0x301a4c4c7271351)) (q (w 0x26a625b899f81c6 0x27ce29e853711a5 0x27cc3f885351001 0x1bc4376867c93e7) (w 0x16fc2fd8a768ddb 0x34842bb46f18d0e 0x29de0298bbe947b 0x29f6024804d09a1))) (q (q (w 0x29ee34683f914f5 0x2a0e1bf80f90599 0x1ce254bc3e319e1 0x2ac6000853f0a86) (w 0x2a3a086c0010219 0x459b4a8f8002 0x1e0008006959b 0x1caa399c0010e65)) (q (w 0x4397472b8002 0x1d1600087448e5f 0x1d0a3a3c0010e8d 0x439447438002) (w 0x81e00082068e53 0x2fb239cc0010e71 0x45c44acf8002 0x2b960008b8c95bb))))) (q (q (q (q (w 0x22da3b9c0010ee5 0xdcc08240018002 0x22de5828848820b 0x3442576c5e51755) (w 0xf8c20c4b0d8e2a 0x21fc2e188809647 0xdcc0a8839c964f 0x2cfe274855a966f)) (q (w 0x27b25a1c4d508de 0xf844634b6d8bbe 0x2e26397874496e7 0x26ec1fc82d70b71) (w 0x4d25c6c5d7129e 0x2c019802f023a 0x8d41158656805f 0x1d0c39e81b4826b))) (q (q (w 0x19fc34088f4836b 0x3c00a88248e7b 0x2a2a5cec8db0032 0x146c3d64a8b8682) (w 0x2efe34487ab09b6 0x311427484731a25 0x2e0c4a48451158a 0x1ed43ce8771069e)) (q (w 0x2efc3db4b8397e2 0x2e0e4a48b830cfe 0x169a5dfc161077d 0x344a5e4c2cb0cc6) (w 0x24a43cc4bdb8aa6 0x2f861b2838b0f46 0x12ac34880fd09a5 0x112e225882c97c7)))) (q (q (q (w 0x1ce2416c1830559 0xa40fc4be98c06 0x5e40de4bed83fe 0x1cfc3b4850a837b) (w 0x8e411783be8a17 0x1cfe1758a1c845f 0x1bfa312c2450c49 0x1a3c66f4769935e)) (q (w 0x2fee013841497e3 0xb22603c3e3097a 0x2aa2610c28f01e6 0x214a554c3ad074e) (w 0x12543294c4d850a 0x1b6262ac5f90bf6 0x243a62dc5f90bfe 0xd941c5890113e6))) (q (q (w 0x24a43fd49f3897e 0x24a61b289f3110a 0x26ea4f9c2890f1d 0x31c614782c901ce) (w 0x10bc1c5855b0439 0x31c44424c758866 0xd944948bf318ea 0x10cc214842f173a)) (q (w 0xeb41d18c5b11fa 0x24a42e98c549253 0x7bc0f04929875a 0x324a0f0c5fd0bf6) (w 0x12e45e081e10b2a 0xaf4337867b053e 0x17f42fd820f0586 0x17f42fd8c9283df))))))) (q (q (q (q (q (q (w 0xd940d282c68b2b 0x19bc14683fd0b7e 0x67a638c5fd0bf6 0x83c0f085950b9e) (w 0x1a3426f88cc83c3 0x23e463882bb03c2 0x10bc2198d131552 0x36c07187630852)) (q (w 0x21b41d383a303de 0x2a342df41e19252 0x221414d868f0392 0x38c06d876303c2) (w 0xe9c2fe85fb03de 0x786494886d0746 0xb1a0f7c66f1661 0x28c22cac28f035a))) (q (q (w 0x1944f94929835a 0xe8c1d68c5a9463 0x22144948c4c9553 0x344c1b2838b0ff6) (w 0x23bc214842f0866 0x31cc46d41e183c2 0x243c29787fb0a7a 0xeac1b281e11202)) (q (w 0x78655488fd075a 0xeb62fe85f91929 0x2a3a554c1ad03b9 0x3136372890f0a82) (w 0x22121d6c5df0759 0x316e0d281ad05be 0x1bda1d6c3ad11c9 0x1ed2638c70d0cfe)))) (q (q (q (w 0x1a244668c7589be 0x78463888f90dee 0x31c638885ff0bf6 0x2b92643c37f0599) (w 0x28c44294c938196 0x1a4414d8c5a993b 0x316c554888498b7 0x77c0ee818310da)) (q (w 0x32743da4c5b8b8a 0x214c0f0826118b6 0x10a4217843317e6 0xba44364c5b875a) (w 0x2aa40ef88850306 0x214c2e28261193a 0x280262dcc5b075a 0x316c3da4c9d835a))) (q (q (w 0xb7c62f82e098b7 0x28c65188d12997f 0x6b42e2806503b9 0x2dbc62f82de83bb) (w 0x2a0c3fd4c5f8536 0x316c6388901035a 0x31e2669c853110a 0xc74543892f09f6)) (q (w 0x7be336821503de 0x13ec283897711b5 0xec41a6892f0fb2 0xaec47e831d0766) (w 0x317c0f7819f1752 0x8541078cd30536 0xeb42c285a303c2 0x316a0f0cc711202))))) (q (q (q (q (w 0x305c47c41ef98ea 0x2f3444241ef83de 0x784436818303de 0x214c1d685c504c2) (w 0x60c51881de83c3 0x10cc217842904c2 0x7be1d688530b8a 0x344c44281dd13e5)) (q (w 0x7840f7886d05d2 0x10a41308853075a 0x19f20eec433085e 0x17f42ff84a30d22) (w 0xa140ee41e18536 0x2e742e8820283bb 0x10bc21485fb0e4a 0x1d8a0f7c5fd0866))) (q (q (w 0x14c60381cb01fa 0x16fc2b3856b0bb6 0xfe4346821d1766 0x13845f988db1376) (w 0x17ec0f788f909be 0x10cc2178429042a 0x174c5d941ef8bfa 0x10a42fd84df17e6)) (q (w 0xeb62fe8433085e 0x23e40ee8ccf11dd 0x77447781ef075a 0x7be34386f683bb) (w 0x10bc21981dd1a25 0x1a9c36241dd8852 0x23f466187d8875b 0x10be1018b9c8853)))) (q (q (q (w 0x10ce2cd8d0d0b31 0x159e2fe85f9041e 0x72a2b5c6871889 0x2bec3fd46c580a6) (w 0x1c6c38788fd1202 0x226c26d88db18aa 0xfe446649f383ba 0x17ec2e985b513e6)) (q (w 0x174c4f94a318bfa 0x23e4518868d119a 0x79c55588da93e7 0x17ec2ec85b70406) (w 0x79e4f986810bfa 0x236c390849b0ca5 0x79c14585d10406 0x8542fd820f13e6))) (q (q (w 0x79e0ee85fd0bf2 0x1f624f9c3730ff5 0x5443fd4a318a3a 0x5440954a87873e) (w 0x2dc1e84aab8ff6 0x5740954bb3806a 0x27be4f787fa8257 0x166a5e6c14913c5)) (q (w 0x86410a88e512ca 0xb1a4b2c5fd0bf2 0xd9454342c7946a 0x31162518cdc982f) (w 0x1ed262ac2870f1d 0x226c130839f02b6 0x1fea62acc5503ba 0x317e4428c5b86d6)))))) (q (q (q (q (q (w 0xcbc2144c718d16 0x17e42ff831d065a 0xb7a63ac39b0853 0x8a42c54cd38536) (w 0x1cc3c74225844a 0xaea66cc7b502b6 0x1c418e8763053e 0x7b466c83a100d6)) (q (w 0x77444d826103ea 0x12e41fd899e99b3 0x317a66fc4a30832 0xe841cf831d0e7e) (w 0x1cfe0ee889b04c2 0x1f6462fc51d1779 0x16340bf873f02aa 0x233446d8cdf07ae))) (q (q (w 0x226c41884df09c2 0x170c66c857f03ba 0x16364b281e711de 0x5243fd473f8f6a) (w 0xe844b2c7b50fb3 0x1cfc43682610852 0x23e239fc1dd1136 0x21b266cc73f183a)) (q (w 0x22141b6826118ea 0x236a63ac1dd1136 0x4ae0958cdf8e42 0x221463a82f90d46) (w 0x240444d82611756 0x77439f88f919b2 0x2aac46d473f8f6a 0x226c13086a30e42)))) (q (q (q (w 0x126c46d4aab83ba 0x1a5c466865309ba 0x31d62fc85fb0d06 0x1a6a66cc4a31199) (w 0x2aac3da8c750256 0x854107828b04c2 0x3272095c1dd1136 0xa4c5664aab8b8a)) (q (w 0x5745094c758522 0x1c8438a88db11fa 0x21b40ee889b04c2 0xbb43da869b1427) (w 0x1a8409588850d0a 0x1cfc09588850d0a 0x327624c86528257 0x2e5e0d68b9713cd))) (q (q (w 0x118c1f887330ec1 0xec01082970982 0x2e5c0ec82cd0dca 0xdb45e98aa913ce) (w 0x862e386a7035a 0x303c53f8c13079d 0xe4c173403b8826 0x86410a80fd0546)) (q (w 0xf8c3b142978d22 0xa5c3b189ff07f6 0x1b84418803b07f6 0x1c6c47e8021110a) (w 0x17e4145849b0ca6 0x236c10a820f0bf6 0x1cfc429812b11f2 0x77444d81e711de))))) (q (q (q (w 0x1fea010c8b304c2 0x1a9c01088cd0632 0x126c329871b11fa 0xa2c2fc85fb11b6) (w 0x226c39f8215041e 0x9844f7402183ba 0x8601081dd1136 0x77444d8261182d)) (q (w 0x126c38786528077 0x2a1a095c5f90bf6 0x77444d826118b6 0x236c27087b4852f) (w 0xa2c01089010256 0x77410a820f0e7e 0x23e43848c9c8257 0xa2c01089010256))) (q (q (w 0x8542fd820f0e7e 0x2212010c1dd0bf2 0x1bda095c68b052e 0x17ec2ff812b0076) (w 0x8201dc0210c9e 0x31c437b40218c9e 0x4ae2fd85ff06ca 0x5040aa8a3112ed)) (q (w 0x226c0958261073e 0x236c01087b503ba 0x19bc15d40218076 0x4ae29782c68077) (w 0xe7a107c1ad0599 0x77444d826112ca 0x24040ee889b13e6 0x218042)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2150098844208105591415719610859524),(1,136904097587350),(3,1769950938648330244),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(15,2150192940648704088677855290245156),(16,15772033190),(23,66498963705999737574629509),(29,1112492474403037348),(32,468430992672219143),(33,9445881511203122577584),(47,3837386660635610390535),(49,8412530502476195242009),(64,544759511306622050728527675525),(71,38884340957047103400135936313234882695),(77,1491011),(82,6494006103054195196039),(89,3911173669917072728105),(97,1153061707910340784),(100,14942159953224739758086),(103,8634058124478226407589),(130,571992890830741529),(131,139103322128532),(134,2150128559605231334346751075393563),(135,123708347285640),(136,1148544912331382946),(137,8080475631340185878675),(141,292766964819157017),(145,1121531562649125033),(146,15369732311),(149,1004372540053184550),(150,115461875736723),(153,7564052382712339865754),(154,1071984268623061157),(159,292768064666312729),(182,140204712976574),(183,139101979811997),(184,140202833838287),(185,544992186539229222),(186,544996034964398118),(194,3837377657284981891077),(203,828761848849604741),(206,810742502202318980),(207,1026915284316102788),(208,1026919682362613892),(209,1026919682631049348),(218,262460819745340580137078677510),(219,10847144912193109417990),(222,8634116660276118233255),(229,819750800968704134),(230,1035927981531660455),(231,1035923583082487942),(232,1035927981531652230),(238,15772164273),(240,129207046168757),(243,15772475569),(247,9445881521099197178046),(257,9187550532977523703905),(258,70124486732196270763475077),(259,1769972931565568044),(263,463904850170945558),(270,15503966423),(274,468429893160902701),(279,9445800424966601416864),(289,454892702778163205),(305,633901773785923822537653264552),(332,14646976032994075500562),(338,837769598330101906),(345,837771247731761301),(355,572008833883758630),(359,1121523314164293729),(361,1148544913740587177),(366,855785096552431766),(370,9076653869361651949718),(388,33539064520742),(391,140754468610253),(393,9224493560170953719986),(395,1108009767241474203),(396,572024228724351007),(404,68725651234845),(416,8633945525139679756445),(419,9335106447525834768546),(420,9335106447525364908189),(424,1108007568553951367),(430,118210789040263),(442,4685936895723166752793),(445,14094540948),(451,9408893426020367302818),(470,69827377856604),(475,8302025743298712838329),(482,292768063391268881),(483,17181958393),(484,75264266387692935362035880),(485,17181909207),(486,571992890495377430),(487,887298196832829572),(488,896305396087570564),(489,950348591616016516),(490,124804368744580),(492,178125984538628),(503,1044958821762605192),(504,1468220762757849094),(513,1035945575865442438),(514,8781695141208258961583),(528,14942340130748496445506),(530,923326993851793540),(532,129196978839605),(533,932334193106534532),(535,5050909320894186727920939218616524),(536,986377388634980484),(537,71335183677961894102401192),(538,119860593524899),(539,1153060608197230779),(540,563017030409265229),(549,1153060606586691772),(551,9334921796642577686697),(557,468430992672694351),(570,15436906723),(574,3579091739247328362513),(587,1153045214430232721),(590,7932928714643804070023),(592,1153060609606516909),(616,122060220711062),(619,123709488226454),(634,15369142419),(645,262472305979671133941301526556),(657,15369732244),(664,8301958157414907936913),(665,127008023117960),(668,74961592138865116760277112),(669,463926292258414633),(691,1058473471150293160),(693,9408979019154983493822),(694,9335178524913900683425),(696,9335178524913699397813),(705,4686035998007800373303),(708,9445881522747591794845),(710,71032952006858515921444889),(712,3984965149812410720297),(714,463904850171043881),(726,9408961004756541432034),(728,68725651243059),(729,34088551882790),(732,1071984270166769830),(734,1035953266741813289),(772,139104932913336),(781,105007051849766),(782,1135037413527748780),(786,1648378493358686257),(787,1648386740299874350),(797,1144045712428351662),(819,77078282130749907755303060),(844,127557309087877),(853,101167217836179),(862,1144052860663316666),(864,140204444541154),(866,819750800968704151),(881,572025879535558743),(885,1076430138117963838),(886,9482775003198496850098),(887,1157563659545428159),(888,631419243840446821342454792354),(893,1153061708313116862),(894,572025877991768095),(896,1157494381789249600),(916,1751958533056086060),(917,1787965337157812228),(918,9445602263833815408807),(919,1823994134176776196),(920,3318039),(921,1842008532686258180),(922,7748447747163028619411),(924,262470492037476332793191841836),(926,136905774579814),(928,14499618272979467206722),(929,1783483730447679532),(930,1819512527466643500),(931,1842030525603495980),(935,9408974512256620175567),(937,77379886400858108795830432),(938,140204444549313),(940,1148557008301211796),(942,3252551),(943,3318087),(946,77077654945955001257967776),(947,80273342496875),(948,5172633493308538258687149508755618),(949,12950091770787864870978),(951,756685010740740136),(952,77078356106882335416688802),(953,37480722140567033904218156),(954,1026900988382969956),(956,1837529677708247086),(957,864771401797632064),(958,1134987379439861884),(959,1143994578694602878),(962,292768063391211537),(963,562985691710226461),(969,14429888645),(973,495452590638030889),(980,80273342496792),(991,463926291520102436),(997,1153051262549876912),(998,963850593599782998),(1004,129196978610201),(1008,8117396154281387950228),(1015,80273342496798),(1025,9150242661430939549736),(1027,1108003719121903763),(1029,454893802491289620),(1031,140754468380829),(1033,9076653871010986516646),(1034,819735405523927094),(1035,9408852908469007302810),(1036,1035908187637710950),(1037,4464575992129231691817),(1039,9408852909568585629841),(1041,1153058409375260841),(1042,1008886589873487968),(1043,9445872504002324045969),(1045,463901001544704022),(1046,454892702778335252),(1049,140754199961781),(1051,1008911875486253081),(1053,1139547607808778304),(1059,810728206269186100),(1072,70730683699002957085638806),(1083,81917643251765),(1084,16712122552),(1094,75264266387694584629477544),(1095,3984965149811403989012),(1106,1026940575633997924),(1108,1139534411655708806),(1109,139102315380893),(1110,391848905400557599),(1111,127558718456006),(1112,3837377668281373466665),(1114,1134992872366907445),(1115,9445854489601129496616),(1117,1116972980930379896),(1119,15369773192),(1121,136354073288824),(1156,292766964819165215),(1157,292766964819157021),(1158,6936804533563372576901),(1159,69827377741886),(1160,572025878461472799),(1161,6383316631413488566420),(1162,1013431976714674336),(1163,1148536116574019782),(1164,572025878662799391),(1165,1153061708313116883),(1166,66498963579883003948712076),(1167,572008833413799958),(1168,1117012568181407864),(1169,16846127252),(1170,125909181988997),(1171,34088551882774),(1172,3800308532600386084889),(1173,140754603188429),(1174,1148539965200285846),(1175,69827377725500),(1176,6936791021115222950025),(1177,14094073989),(1178,14094344325),(1179,292764215905853465),(1180,373834506756661273),(1181,1157562001754161216),(1182,495453140528439366),(1183,1148557007965921468),(1184,17181909176),(1185,8633945525140149616802),(1186,140752589668572),(1187,1148557008301686972),(1188,1148557007965921461),(1189,8117382613242311344152),(1190,136904768807096),(1191,16711999672),(1192,140754199969961),(1193,1139538264443338948),(1194,139103792046306),(1195,1062975421309026473),(1196,833201119059836952),(1197,127008023134358),(1198,833231906056503320),(1199,833265441161150488),(1200,14765670605),(1201,1153061709319864508),(1203,609133602644441524198700105860),(1204,572024229194113079),(1205,140754199945385),(1206,14765162643),(1207,8412724170455587283040),(1208,1112492474403037332),(1209,14765629588),(1210,9445602263833815359648),(1211,140752589652128),(1212,30240126828564),(1213,1139548159443697773),(1214,136905774579798),(1215,136904768422071),(1216,16711606441),(1217,1153060608197492924),(1218,140754200223928),(1219,1153060607593193645),(1220,15101075613),(1221,103366442524819),(1222,6510092321),(1223,9445602264933595545769),(1224,968383332164452484),(1225,6936804533563641110676),(1226,9445872513898734166197),(1227,1153060609606778941),(1228,14765711508),(1229,631420148985217471730276384918),(1230,391848905400533023),(1231,896315842521899142),(1232,633901773306272447823716139170),(1233,139102315061396),(1234,636376443720550280818072150048),(1235,127557107761288),(1236,8117513257767505510534),(1237,13758603411),(1238,7010591510958125162646),(1239,9408893424920318804130),(1240,1153060607592603709),(1241,69825498669118),(1242,15369691343),(1243,140204444491960),(1244,140204712927420),(1245,15503909014),(1246,1144045712428294318),(1247,8781695137908314874032),(1248,9445804950007913750725),(1249,13540387581146570522690),(1250,77379886544987041975279776),(1251,9224371956933029240979),(1252,7932928714643804045462),(1253,8560158546095726968968),(1254,869295894495019144),(1255,563017029805056029),(1256,572025878662783005),(1257,32989040254996),(1258,274854729019115366590001463342),(1259,743151116342337574),(1260,454896551270359060),(1261,127557107744904),(1262,9076816019291618558130),(1263,572008834085085206),(1264,13758603412),(1265,571992890025443359),(1266,121504424476732),(1268,1121498015665127448),(1269,15570935944),(1270,127558718603428),(1272,9445881522749001547998),(1273,129201139621951),(1274,563017030140698653),(1275,32989040255012),(1276,38387453542906633537437732),(1277,828762948898160788),(1278,62871706505693199774892168),(1280,3837377660034230853670),(1281,8560329705973257527462),(1282,571992890495377446),(1283,572024229194031135),(1284,633896029395834131954581897373),(1285,1153052362061512877),(1286,633901471222454571343560704204),(1287,833265998501306502),(1288,1148555905367113890),(1289,9482747979398622093337),(1290,140754200363239),(1291,633901471222454571343560442028),(1292,103912238432348),(1293,563017029805252677),(1294,846777897297813668),(1295,130300517498972),(1296,1121496924677243028),(1297,9408947493956987347007),(1298,9408893443614701092999),(1299,8633927506343123763357),(1300,141303955308668),(1301,828761849185280148),(1302,1121499673590669476),(1303,9335097462319832473764),(1305,864776896871931929),(1306,69825297104947),(1307,571987391796207641),(1308,7895855029175781105673),(1309,9224227824150620070042),(1310,1153045214430617760),(1311,9187442420738211446838),(1312,819702964561322007),(1313,8744621485983115149468),(1314,30240126844950),(1315,14094073949),(1316,14093623317),(1317,141304224751742),(1318,1044961022799282309),(1319,1121531562716225717),(1320,62870636653085369849487502),(1321,563000534983155732),(1322,125908846542981),(1323,1126035161940942995),(1324,1157562005512503348),(1325,67623992074260),(1326,31435871794158843363450912),(1327,139104932921559),(1328,135254830145686),(1329,14764515349),(1330,1144038015242321948),(1331,14430011540),(1332,1153052362061488304),(1333,14362632343),(1334,1013418780964036744),(1335,72241914774010535626440844),(1336,139650863194285),(1337,1121523316177813670),(1338,14362534021),(1339,122060220457095),(1340,9076811512392852299974),(1341,127008694296791),(1342,122060220211335),(1343,118210789040275),(1344,9150553435095270719608),(1345,572004985123160095),(1346,9408965501208202059959),(1348,8412562077158187901096),(1349,5192876282482411811793592221188253),(1350,9076694401758298259591),(1351,314470321470415540720478142508),(1352,1067410293070250020),(1353,572025877991710751),(1354,423386198426673174),(1355,114362498031749),(1356,5192876272810673208979631618916509),(1357,1153045214430601376),(1358,4612235513113438691357),(1359,1153060609606516845),(1360,1153045214095073440),(1361,9445746396066401747101),(1362,13154549853),(1363,136904701681848),(1364,3837386668332997222408),(1365,3800484172986658979881),(1366,633896029395852146904256495776),(1367,8523251547150365376687),(1368,2576128491667288936085707345477676),(1369,9408708773487305965734),(1370,846777897163235461),(1371,1108013067185807526),(1372,1153060609606852796),(1373,9076843046387410083975),(1374,9445881518900173889726),(1375,77380661366797577248817318),(1376,1153052361860325552),(1377,1067447680156934276),(1378,77078097852481246535712930),(1379,9408911461862038323366),(1380,1013430327111630998),(1381,1148541614467629206),(1382,2150190453584585897409895756611588),(1383,14905446628855839596585),(1384,8523224525002509566087),(1385,9445602261634590810272),(1386,628947895979257966596365402260),(1387,9298023808193663434908),(1388,9076874545743393079471),(1389,15369691284),(1390,32038895664264827462058000),(1391,8523251547150365401238),(1392,9445795942808591663279),(1393,631420148985217473379543826582),(1394,342311506240749574),(1395,1148524020133961878),(1396,9408893446911222489250),(1397,118211594346631),(1398,136904567087273),(1399,127558718603469),(1400,9335106449725394895010),(1401,1135011022027219100),(1402,9445881518900173586611),(1403,69827377872958),(1404,127008693616775),(1405,572025877991792671),(1406,77380661402821425928437922),(1407,9298194926832661831741),(1408,1121523315238346888),(1409,125355601207437),(1410,140754200363223),(1411,136904768676024),(1412,16711950520),(1413,572004985123282975),(1414,139104932520105),(1415,828761848245551251),(1416,571992890830749727),(1417,292763116058705949),(1418,123708347064456),(1419,571992890360979485),(1420,9445881513402145570985),(1421,1144014365272825887),(1422,100617462030469),(1423,810733703222796349),(1424,1153045214564942031),(1425,127556637491333),(1426,562985691240456221),(1427,8486529194685113376822),(1428,77378373727311667630825632),(1429,120960373129285),(1430,40877493286893093070546677368456577159),(1431,633901773380005380922958405694),(1432,846777897163571333),(1433,2150185509078721687470102641188901),(1434,4612172464368527310884),(1435,572010483352567839),(1436,9445881522749001416894),(1437,633901773084911518939671339176),(1438,1130538760830238870),(1439,1144037465621504206),(1440,572008833413799961),(1441,628947897160025248592247275670),(1442,468430992873914404),(1443,869298094457921700),(1444,77078171589914098054824056),(1445,1144034165945630846),(1446,1153060607593251003),(1447,1026918033095172228),(1448,887303695062114436),(1449,120960373399709),(1450,139102315258013),(1451,3837386691973973729321),(1452,963817602948472855),(1453,69827377520690),(1454,936862535100989575),(1455,140204444549335),(1456,9445872513899875115196),(1457,140202162667727),(1458,16980263117),(1459,120960373399685),(1460,981897982156210240),(1461,572025878662881309),(1462,15369781412),(1463,9076667383459068944534),(1464,572024229194063903),(1465,117660965437526),(1466,76774722469722402436710526),(1467,279253416822431769),(1468,131400163115070),(1469,16912310332),(1470,9408965508355497582782),(1471,1148554258850832504),(1472,69827176046639),(1473,1148557006153883672),(1474,1153051260939010159),(1475,74960485212607560323203220),(1476,262463237744553761983627837444),(1477,127008492937426),(1478,1121527164602867895),(1479,869298094457921684),(1480,122060220588182),(1481,1148557009711120606),(1482,9408839382824302059682),(1483,38387232159441056772317225),(1484,9298127387684947132540),(1485,247725470584791078),(1486,1008926177124515936),(1487,139103322169477),(1488,486445941273698340),(1489,224305472905220),(1490,1139516820879220884),(1491,486445941273698372),(1492,1139516820879220900),(1493,136904768413865),(1494,436884902144081949),(1495,8523702366),(1496,1153061707843354814),(1497,7342691439533838475398),(1498,468430992873545735),(1499,120960709066900),(1500,103908211408928),(1501,572025876515348512),(1502,120960708944029),(1503,77378373754336014173970577),(1504,108312969494662),(1505,16711868600),(1506,562985691508899871),(1507,1468220762757849127),(1508,4058752127205888016406),(1509,8117535766419792642076),(1510,571992890025435161),(1511,572025878662856735),(1512,7932969250889076744342),(1513,572025878461554743),(1514,122604070346814),(1515,572024229395554366),(1516,69826370846779),(1517,9408852910118207586328),(1518,9298167939327006572692),(1519,9445881522749001441487),(1520,9408708777329153187864),(1521,122060220588179),(1522,1053948428160475298),(1523,70730204196258027511496836),(1524,20771398479259925572409333558976823340),(1525,103366442524835),(1526,8560118009301034123397),(1527,9076843046387410460847),(1528,8523224525002509721750),(1529,981902380337037398),(1530,14765416596),(1531,77378373745326066475860143),(1532,609136625549340423124380074134),(1533,936857587298771077),(1534,99515802632220),(1535,1044949476517675141),(1536,4624854909797813294788254985568404),(1537,936857587298787463),(1538,4685909879623900192793),(1539,120960239321221),(1540,17181909238),(1541,1144052860663341242),(1542,122060220588167),(1544,609136625549358428175966994566),(1545,127556637565063),(1546,69827377872990),(1548,70728949664524332602507421),(1549,74356059178275094828277929),(1550,17114800360),(1551,140202431144134),(1552,391847256133115929),(1553,963884133066260566),(1554,563017030878896181),(1555,579423948211471653439678988439),(1556,119859250946199),(1557,108313439436965),(1558,136904768495800),(1559,16711688376),(1560,1139547611433017528),(1561,1035950524204638342),(1562,633902378470239620021729198242),(1563,1139548160517742812),(1564,139103322013844),(1565,1153060609606852828),(1566,76473192036147686804832416),(1567,121508719468666),(1568,9445777926760882086064),(1569,1044961022799061125),(1570,139103322169540),(1571,1139547611432755384),(1572,139104933036216),(1573,140204444549304),(1574,21104030036374498170841165133007650847),(1575,68915560935102388437680260),(1576,1044961022799421613),(1577,1153058409375654072),(1578,129204495917118),(1579,1121526065091354820),(1580,135254360244374),(1582,815243901531111464),(1583,123709488013469),(1584,140204712665245),(1585,1044962121573073092),(1586,14765711556),(1587,15369732306),(1588,1035925232349929606),(1589,569509848836932696514374058118),(1590,1153060608667295932),(1591,1153051262550024368),(1593,140752589668512),(1594,2150190453584401461496005454520324),(1595,9224480049372071608498),(1596,14765670533),(1597,7268863942938726662278),(1598,140204444549345),(1599,562980193548083220),(1600,14765236357),(1601,139103322226908),(1602,1004416529646256264),(1603,571987391796207638),(1604,1153060608667254995),(1605,17114521807),(1606,9076870068535266394319),(1607,1153061709118496990),(1608,4611978782643293773853),(1609,2804215876716876439558),(1610,129757943210210),(1611,9445881514501254799550),(1612,1153061707440578750),(1613,9076622340864584368191),(1615,572025878327336989),(1616,3837386693623106936873),(1617,15369650324),(1618,70126147164355531113824388),(1619,9445872506202152771741),(1620,1108007568822427798),(1621,9445872513898734166173),(1622,1062977070777917636),(1623,70126147096801536703266948),(1624,127558449922184),(1625,1076417492459208774),(1626,869294245227577508),(1627,1108003719927685270),(1628,15101173908),(1629,1044962121572974728),(1630,562979093835128857),(1631,609136019573626447386241253544),(1632,562980193548083225),(1633,1139548160517439645),(1634,292768064196575261),(1635,2089209),(1636,7932955736241568268438),(1637,279253417023758361),(1638,139102650605716),(1639,17181909223),(1640,436884901674221599),(1641,9076653869361651949734),(1642,136904768757944),(1643,9445804952206936891567),(1644,15772311638),(1645,9076748448252428738710),(1646,139103322128580),(1647,141303956201568),(1648,136904097587335),(1649,140754200355045),(1650,571987392802840601),(1651,1144037465621381325),(1652,562985691710398496),(1653,136905708339425),(1654,136904768757975),(1655,9076766473646993891463),(1657,17114800359),(1659,1053966022494265479),(1660,4685936901221664596009),(1661,292763116192899092),(1662,292764215905853460),(1664,16980304077),(1665,1031430430090764457),(1666,8523251547150365376678),(1667,127557241962632),(1668,8818588628804915822788),(1669,9408911461862038323398),(1671,727940178971584252433408524294),(1673,119860593524760),(1674,633901773896631326170330546338),(1675,9445872506202622533789),(1676,15101214925),(1677,563000534513369133),(1679,1153060609606516893),(1682,121504558719036),(1684,562985691710218269),(1686,16711868609),(1687,139104932864184),(1688,950360688592978068),(1690,139103321989280),(1691,572010482681241625),(1692,127558718480548),(1694,16712122593),(1695,16711950551),(1696,4686022487208918261815),(1697,16711688373),(1700,1144045712428376238),(1701,77380624464302782478155950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728058,get4 s2728058 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728058 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b40ad84290741 0x7a4143858d0f1e 0x77444d802104c2 0x73c57581cc8517) (w 0x137c46684a30516 0x1ed401081e7042a 0xa5e02b8cee8517 0x79c10a8bab03a1)) (q (w 0x840f4828b11f2 0xdb460e89008853 0x22140ee889b18aa 0x840f48429037e) (w 0x25fa0eec28b11f2 0x8410a81cd0c9e 0x77414588f903ce 0x7a41768a1283d3))) (q (q (w 0x73414588f90f6a 0x79c010821503ba 0x734342869a83d3 0x79c010821503ba) (w 0x17a40f4828b11f2 0x166a010c28b11f2 0x1b1a0e6c5fd0bf2 0x17ec32a41dd8d4e)) (q (w 0x1c8c0f3c0210bf2 0x14d41b686e883d3 0xa2e38a81e6842b 0x22144668d4119bd) (w 0x1a9c35086850d06 0x226c0f38c1d1202 0x10a614588fd03d2 0x22144298d4100c5)))) (q (q (q (w 0x7a444d82ed05f2 0x23f435384290f6a 0x130660e89010516 0x24ba2c6c4dd0f69) (w 0x86610c82b3148e 0xaa2159c4fd151d 0xbcc429873f8306 0x128c33e828d0432)) (q (w 0x21b4197858d119a 0x1a5c2ff85850982 0x17f444d88fd0852 0x79c60e828b1202) (w 0x350466c421983d2 0xbb415888850cfa 0x1a5c0f4889b0bfe 0x23f435381e70852))) (q (q (w 0x17f460e89010516 0xac610c88e5039a 0xcbc17989f71109 0x5fc158886d0ace) (w 0x226c10c88e5039a 0x10a414588fd03d2 0xaba0e6c1e719be 0x17a40e641e782fe)) (q (w 0x73427088f8839b 0x7a424a88da83d3 0x3ac3fd42198cb2 0xac60f488da8517) (w 0x862214c0330339 0x130601085f90bf6 0x1c9c15845678f6a 0xa4415442b19136))))) (q (q (q (q (w 0x1ed415885668b1b 0x159e27088da8563 0x17ec2f68657092a 0x73447c80210bf2) (w 0xcbc4f9839c8bfb 0xb320f0c1e110da 0x22140d6836d0516 0x137c46687d903c2)) (q (w 0x195c48085d311de 0x7a446d84950e1e 0x17e42fd85fd10a6 0x23e415887b50042) (w 0x7863da84c1039a 0x78447e871b0acd 0x8643da81cd11f2 0x1ed401085f90bf6))) (q (q (w 0x1d0c0d5872a8043 0x73617582e48357 0x7861b883690e89 0x16820f4c0df14a9) (w 0xb3210cc40b080e 0xc409b428b834a 0xda632f85a68563 0x92e123824b0b4d)) (q (w 0xe6c2d981d50551 0x60c2bf801e83ab 0x102e0af83c4803f 0x13060b984630c4d) (w 0x1b1a2b3c70f0df5 0x1c7c59d45f98c0a 0x1a2c47a45fb869e 0xaba2fec2e30d1e)))) (q (q (q (w 0xaba2ffc183065a 0x17e234bc32b030e 0x1c142c445f98666 0x1eb43dd87970f72) (w 0x125420945898f42 0x174c20947638ba6 0x1ed62a68d128f1f 0x1eea3eccb790b71)) (q (w 0x1fee3d087b91706 0x86a418c1c90b75 0xb8c1c2838902f2 0x23ea429c02105c2) (w 0x2dc2436c5f1075a 0x88c0ef46af8d5e 0x226e34582e6910b 0x22ce30585df0b41))) (q (q (w 0x224a2c6c3270b19 0xb7a466c71b0e3a 0x224a46dc17b02f2 0x7ba383c7070e0a) (w 0xe2c37c41ef8c52 0x6b42d548e58d16 0x23be38d88648b57 0x1662113c22703bd)) (q (w 0x172c2cc48f98ce2 0x186630c819c91fb 0xe1a47ec58111f9 0x8410d43878042) (w 0x23e010808e8437 0x2182480c0211389 0x8450b48618042 0xd26010834892cb)))))) (q (q (q (q (q (w 0x250a4e2c021144d 0x841a049438042 0x279e0108a0c8683 0x1d4a4f7c0211531) (w 0x844d747538042 0x27ce0108aac935f 0xd1a4ffc02115e1 0x8457143478042)) (q (w 0x266e010899a941b 0x2682007c021001d 0x8400a49a18042 0x660108018802b) (w 0x2b12509c0211449 0x8460c4a178042 0x289e0108be4944b 0x1d92518c021184d))) (q (q (w 0x843b847658042 0x291e0108ae88ee3 0x282252ac0211879 0x845f34a098042) (w 0x2a660108d14950f 0x30d21e4c0210791 0x844464aad8042 0x2b160108cf6911b)) (q (w 0x2a2a067c021019d 0x843b44a8b8042 0x8601081bc8ed3 0x1d4a0dec2e90f45) (w 0x3c4234ae38e4e 0x3c00c881495d3 0x2dc600c877c95e3 0x2de6245847f1695)))) (q (q (q (w 0x3c00c80151031 0x2eae2ed84129707 0x2ba600c801515d1 0x63c5f2c60f0b35) (w 0x643b74be78bc2 0xa145944c0f801e 0x1b32594c97513fe 0x19841544c17865e)) (q (w 0x3c00a8b709833 0x309e19a87c296e3 0xafa60ccc190d91 0x31ba61ac17b02ee) (w 0x29ac1714c3d8bda 0x27144c94c5582f2 0x1e024c9c391135e 0x9f410d4c5b829a))) (q (q (w 0x15fc6874c7184ea 0x1fee3fd87a4993b 0x100c23784710de9 0x337e30f893c99b3) (w 0x3c00c80150035 0x35c06e87a899df 0x1aa42734cf18f2e 0x12542f6865a99eb)) (q (w 0x18a413e865499ef 0x546074cff8baa 0x2bc600a8af0981f 0x2fc2686c3850435) (w 0x342467b4bf18536 0x20e2688c2850bda 0x343268ac1771752 0x18941cd4d0d8712))))) (q (q (q (q (w 0x12142bc46258dca 0x28263938a088af3 0x3476393871b113d 0x30ec2f0860b11f1) (w 0x2fb40d181f891f3 0x348e51383be9a43 0x25d44f782730681 0x122c1ef841484e7)) (q (w 0x28ac4298ad492eb 0x306c4a149ef8536 0xb7c1b286fc9837 0x306e14d8c1a9a4f) (w 0x28ba629c5d918a5 0x18b42db4a2f831e 0x34ce31986589a57 0x166a69dc71b1875))) (q (q (w 0x15726a0c60b0bc2 0x5841dc4d45884e 0xee62f58cd482c3 0x17ac66ac7150d45) (w 0x48e34081229a8f 0x9ca6a6c6610dc9 0xf742d0427382ca 0x154c4904d4f8c1a)) (q (w 0x846954d518a9a 0x11a420140218436 0x16826a9c419083a 0x35562f3819507ca) (w 0xf426abc66b0b39 0x123432e4d59951a 0x9ce17782729ab7 0x7e22f2c5e50d39)))) (q (q (q (w 0x2e226aec17702f2 0x9941cf4d5f8366 0x34ae695821a84cb 0xeea29bc5370ff9) (w 0xbbc14286131a1a 0x358e1a486da9ac3 0x35026b2c8ad0f31 0x93c4d04d4182ee)) (q (w 0x15fc0c1858a9acf 0x1bdc2398b389ad3 0xc741574b398d62 0xb7c3968cbe9ad7) (w 0xbdc178885a9adb 0xabc4d8888e9adf 0x35ce2f1869a9ae3 0x1b6a6bac62b0b71))) (q (q (w 0x2c244324d778d66 0x20ee41d885c9af3 0x16726bdc62b0cb5 0x167230cc5990c32) (w 0x33a1f2c3e50336 0x1acc51383dd0f96 0x10dc338859b0b32 0x15aa3e5c60b1572)) (q (w 0x17243d7456b8c6e 0xd4c1c3856a9afb 0x177c3e5456b93fe 0x113e2278d0c8f97) (w 0x3482520c0f31481 0x289a690c2ef0372 0xfd46ba4437886e 0x33fe3098cfe9aeb))))))) (q (q (q (q (q (q (w 0x1b6a6bdc4811af5 0x184c10d4d7f8a2e 0x1ad45f786df1b03 0x32326c1c6db0ce2) (w 0x93432a4c8d8c56 0x361e2408ae89b0b 0x2e82556c6311559 0x18cc3294ba18b8a)) (q (w 0x361612b8d849b13 0x166a6c5c36d0739 0x19ac55c84330462 0x177438a860b0cd2) (w 0x1acc28b86dc9b1b 0x1ad45f7821a8a2f 0x14ac36b4d8f8ce2 0x58c056452b8c2e))) (q (q (w 0xd7e185835e9b23 0x167a4cbc6a5132d 0xc45a842318462 0x2d461758bf08063) (w 0x35d25f8c5df1a9d 0x1c145ef4d4f8ba6 0x32862e28ca097bf 0x31ca6a0c17d1a81)) (q (w 0x1a3c5f74d758e42 0x32362e98c8c97df 0x2aa23b9c2230ee5 0x1a2c3b44aa98b8e) (w 0x2fe63468bf88ed3 0x306a62ac17b18a9 0x5945044c1b85ea 0x2ca61778b289413)))) (q (q (q (w 0x35824c9c2eb1325 0x17146b44d618e3a 0x14a45fa82bc9ad3 0x333a5fac35b01c2) (w 0x1ad46c04d938e2e 0xd246c0c6db0dbe 0x1204319865a9b2b 0x366617987a29b2f)) (q (w 0x23aa304c60910d1 0x34243294d9b8bc6 0x1a141788c309b3b 0x19a433a82e69863) (w 0x254e2ef89529b3f 0x3686245847f001d 0x1e5a4b1cb6112c5 0x1e6a5b0c15902ba))) (q (q (w 0x1c546674da38c3e 0x369e2e487f49b4b 0x16f442685c3109d 0x35f66be879e9b53) (w 0x36ae42c85c711e9 0x1c0c0b68cff135d 0x5b40be82d282db 0x23ac2e188f482db)) (q (w 0x219c2e1886885a7 0x25be4b788d699ff 0x36b63d785c30f61 0x2d361a38b4d0435) (w 0x2b1a6d7c0190fdd 0x5e40be883d0c52 0x2f6e2a68bda958f 0x5400c800f07a9))))) (q (q (q (q (w 0x36ce33886da9b63 0x36d64828a290d35 0x36de0c18d6b1b05 0x1a6a6dcc31f0ee5) (w 0x60c6b84dbb8e36 0x36f614982ac9ae3 0x1a5c15781890001 0x239c6dd88d48003)) (q (w 0xf601e81b69b7f 0x20d43478db71b7d 0x221c46e851b0e36 0x6de26e85d31b4a) (w 0x36de42a8d931095 0x6dc4378d9310c9 0x1eda0dbc4dd1b6e 0x24820dbc1b71b4a))) (q (q (w 0x173c4aa4d93894a 0xcc61c49558b02 0x173c1f089ed0c32 0x121c2ba46198b02) (w 0x6de4aa81b69b6f 0x268a4aac3db16d1 0x311a6dfc0d9094e 0x30c44324c4785e2)) (q (w 0x329a6e0c85b10ba 0x15ac49f4ca78a52 0x370e316865a8ad7 0x29346e2c0330979) (w 0xec46e14a4d87d6 0x25dc2e98d8313fe 0x1c7c28d868f092a 0x125a6e4c8351b8f)))) (q (q (q (w 0x1943c88dcb82ce 0x21543fe80ed0212 0x227446e871f0a36 0x323430884349b9b) (w 0x36cc34785d31b06 0x373e36d86b30dbe 0xb8a3e0c5290f81 0x1e5a6e8c17b02f2)) (q (w 0x14946894d1f9a3e 0x136c0db4dd38a26 0x375e2e4888e9bab 0x376603d80df026d) (w 0x376e2c085cf13d9 0x31e46eec0e5096d 0x377e35984a514ae 0x359e1de8d670785))) (q (q (w 0x1eba0dbc4df036d 0x186615781830c32 0x1eb26e7c51b1b9d 0x1e7c3d08dd50c32) (w 0x1c6c6e74619836e 0x1eb43d18619063a 0x208a0dbc1b71baa 0x8d40d146198bb2)) (q (w 0x24826e7c1f917da 0x86a6eac5130a4a 0x2c3446e424f849e 0x28526f0c1b709ba) (w 0x378444387150bb2 0x1c5c30c4a15836e 0x1acc5b289209bc3 0xc745884de38ce6)))))) (q (q (q (q (q (w 0x1afc6c1816d1b6a 0x378428d88350d1e 0x22743fe81490bb6 0x36ea6dac71b1bc2) (w 0x36d444386810bb2 0x186250ac1b7142a 0x358432e46198e32 0x137446e4d61850a)) (q (w 0x37226f0c6191b6b 0x314a30ccde10c32 0x221c629c2fb0e32 0x18660db8a150c32) (w 0x50438d851b12ed 0xc9419b8744942b 0x2d943398c369b93 0x137c30c4b658c22))) (q (q (w 0xe741b987988c33 0x1c6c2ea8d83063a 0x146c3d1868f0f3a 0x28560db8619142a) (w 0x6dc50a816d0f75 0x5b630c87a50f46 0xaaa50ac2a105cd 0x136c3d64d838522)) (q (w 0x5b630c816d1bc3 0x1e7426d8dc70f59 0x5b630c87a302da 0x1e8c0b68b0d0f6d) (w 0x3920b6c1b70c32 0x12f433984a71956 0xf8438f851b18ce 0x186606c8846836f)))) (q (q (q (w 0x22ea6e3c6811b75 0x3cc1e64de581b2 0x17546e387fc9bcf 0xabc10f83a09b8f) (w 0xdac610421f8656 0x5b444e88dd1b8e 0xcae6d284dd09be 0x24146e3c37f1841)) (q (w 0x37a628d856b0ffa 0xcac629883511ba 0xcae26f816d09ba 0x36ec629c4dd10c9) (w 0xcac43786810bb2 0x26743fe432b89be 0xbf44a7889d051e 0xcac26f816d058a))) (q (q (w 0x36d441a8de88bb3 0x26762ec816d09be 0x26746f4c719199d 0xbf430445d98bb2) (w 0x137c43782c50b46 0x37a40b6832b0bb2 0xcae26f85d910de 0x1e840b68d650f49)) (q (w 0x2c2c3cc45d98656 0x5b60b6832b0f42 0x2f842b58b391ba5 0x1e740b687bb0d0e) (w 0x1c7419587a10bb2 0xcb468f416d8bb2 0x14a46b1432b863a 0x182628d89448bb3))))) (q (q (q (q (w 0x319a4cec4231a89 0x137c3ed4b0b8ce6 0x5400c83ce9673 0xf9e1f583e7086a) (w 0x174c33b8bef1b29 0x137c4d18887106a 0x344063851b1672 0x137c46e43eb82da)) (q (w 0xe721f5c3eb1673 0x13741f54be182ba 0xfac38d8b3887d7 0x19cc4d143eb89ba) (w 0x2ce61aa85290db6 0x1f6a68fc1651acd 0x137c4374b399672 0x22721f5c3eb1a8b))) (q (q (w 0x351407984df079a 0x1c7c68f43eb87d6 0x137c59c4d1f86aa 0x5b406380d10e3a) (w 0xfae6d28d4507d6 0x20d4482875911b9 0xfac06384df09ba 0x15621f5cda502da)) (q (w 0x344a2acc423084e 0x19dc25283db191a 0x1eb40838c390cda 0x5b406387b709b6) (w 0x69c2d9416d87d6 0x36940b645b386fa 0x1416282873882db 0x1b6c36b82a11485)))) (q (q (q (w 0x277a521cd9f05ce 0x5259cc54501f2 0x2caa221c44308da 0x11b66b888b1018e) (w 0x60c4588a63055d 0x1de63a3877894c7 0x1cba430cd0d10c1 0x2cae6e480cd01aa)) (q (w 0x328a61cc28f0e7d 0x182c1f085df195a 0x90e06a8242995b 0x358e157829315c9) (w 0x144c6b2c4a50969 0x3726147882a9b3f 0x2b1a6e9c31d10ed 0xb5c12f4ac78ba6))) (q (q (w 0x37ae06389a29bd3 0xeea6f6c0f31b91 0xe526f7c28505ea 0x19f26f8c209041a) (w 0x5ec0be8435094a 0x179617d85e49be7 0x3e607c80f30f31 0x541e980e50975)) (q (w 0xf9c21a8019001e 0xbc44a04df58c2e 0x37e6068882c9bef 0x32aa5c4c1871711) (w 0x1acc1f34cab8a52 0x344a47ccc3b11f2 0x177460e4dfb8a26 0x37fe1d789769bfb)))))))) (q (q (q (q (q (q (q (w 0x1642700c01901c9 0x180425d859187ae 0x2a4461b4e038ce6 0x11b439f86730cc6) (w 0x1b6a236c1830a36 0x11b418e8c6d1c06 0x11b628d8d71018e 0x37fa548c00f1c01)) (q (w 0x19cc25a4dff8a36 0x215426f879e9c03 0x38162e4846c9c07 0x3814703c4df0f5d) (w 0x35ae0688d6a9c0b 0x35ac6b381411b99 0x347c0c187db01a2 0x381441a88e70f6e))) (q (q (w 0x359e28d83971c06 0x12ea6b5c4730cb1 0x34ca214c59f0852 0xd0e1a189ff144e) (w 0x323a25dc54d1289 0x146c0b84e038a9a 0xba4598819e9c0b 0x38261a7829b1752)) (q (w 0x17ec1cb84df12bd 0x6b4541879892bf 0x18cc32d85d30f62 0x344c5a68a27090a) (w 0x1ad42fd879d037a 0x18444af89950d66 0x146c4c3834f18da 0x381425d8d1292bf)))) (q (q (q (w 0x12ee28d87bb1256 0x1e8c556caad1699 0x146c4c387bb0f3a 0x2f7c6f98aac9c0b) (w 0x1ac428d89870d16 0x2340544aad9256 0x37ce13c8069011b 0x1eb26c0c9ff1b01)) (q (w 0x383646e8e0b89be 0x2e72707c4810835 0x86a708c5130a4a 0x1ad45178c7115c2) (w 0x28be2f0860b0ce2 0x325a570c4df0f75 0xa1467b4c71871a 0x4405c88a8992f))) (q (q (w 0x1acc252867d054a 0x157431684750d26 0x12fc162894519ee 0x146c6c08213050a) (w 0x137c3d142a58dc2 0xa142f68d208d27 0xa943494e138412 0xa9628d8d811c26)) (q (w 0x1ed270ac5ed1ab9 0x146c4a287bb1256 0x15340938a908f6b 0x146c49589470eb2) (w 0x26841a481688eb3 0x20f467b8275050e 0x25dc4a2817108e6 0x28bc47c43498a36))))) (q (q (q (q (w 0x18e631c8c7091f3 0x364a4a3c0b501c9 0x15ca4d0cc671642 0xba42fd4a2f8916) (w 0x31c631d86589523 0xf9c6fa8c8919b9 0x10d41e94c898a36 0x19cc29580151b27)) (q (w 0x322466e8dbf03d2 0x2d32295c51b07ce 0x6b400f4b4d930e 0x311e3428c46803f) (w 0x35ea644c0ed0fe9 0x5143f94d7b8ba6 0x136c7054df58fa2 0x38661ed8b9c9c2f))) (q (q (w 0x10ca519ca330f49 0x260c3388353069e 0x86a61dc60b1876 0xf40ec4e1b84f2) (w 0x380436d403d83be 0x2fae5f588089c03 0x22c270ec55f1c2d 0x358e0c1873f1ac6)) (q (w 0x12d25d7cbaf11fd 0xf8420b4e1f995e 0x1c746f744178bce 0x27b2710c34f089e) (w 0x5b43d845e78bce 0x38962e187f49c47 0x389e44b85c31129 0x370e5a682751b85)))) (q (q (q (w 0x38a625380db096d 0x179a715c00f07a5 0x1e822f3c17702fa 0x23343cf87af08da) (w 0x235400f88649c5b 0x236446b884b10fa 0x1e7c23687ae803f 0x137c716446d8e36)) (q (w 0x38be70e8e171c5b 0x9dc3598d970ab9 0x1e82718c9951292 0x7c236c4df08da) (w 0x1fea00fcda91c3a 0x1c6c35f87a512be 0x36a471784df054e 0x362c25d47fb9c2e))) (q (q (w 0xc7434984df0e36 0x25dc0a083031676 0x1fec00f83970a36 0x7e70b871b0d2a) (w 0x385c28d8b0b186d 0x7e00f86938c16 0x38b2118c2310851 0x10a670b8e1d1b52)) (q (w 0x182c1f085df1b39 0x382426f87a48ff7 0x146c00f8429130e 0x385c38d84950ff6) (w 0x146c5b24429897e 0x265e4cb831892bf 0x146c70287991622 0x11b426f8b0b8e36)))))) (q (q (q (q (q (w 0x5043fd8da90852 0x146c38d849512ee 0x12fc00f82c51c2e 0x10740268412803f) (w 0x1d641528ae08853 0x25dc4a28e311b2e 0x1e946c082850bda 0x1a5425f88cd0f3a)) (q (w 0x378428d801f1c3a 0xd243da42a589be 0x38c3d443498e36 0xa1c2ec816888db) (w 0x187c3528cf704ea 0x25dc1cb86e90632 0x1c6c28d89450a5e 0xd243ce879906e6))) (q (q (w 0x37841528397003e 0x1204246800e854b 0xa9626f82a48633 0x350428d88f91a75) (w 0x7c6f0871b0693 0x7c420e401f854a 0x7e26f801e854b 0x1d66440890b0fed)) (q (w 0x7a3dac3851475 0x137c25d47fb82da 0x281a25dce170e36 0x1a940de88f98a8a) (w 0x1e942b885fb0f32 0x1fec26f86bf1296 0x12ea2b8ce170a36 0x1fec58587991672)))) (q (q (q (w 0x146c4bb81410ae2 0x12ee26f8e170e36 0x176c38d84951b85 0xbac3478cd28ae3) (w 0x1e742b8494b8382 0x1fec25d84df0a36 0x7e3498e17003e 0x12ee38a871d1139)) (q (w 0x15c613787290e91 0x1a4e42c836d1081 0x16ea3fdc551099d 0x302251dc3f90bb6) (w 0x138447b8ae18e12 0x1692585c8cb0d22 0x2c2c3d94b398b8e 0x28c2585c8ff1106))) (q (q (w 0xfcc518c76707c6 0x128c53087fb181a 0x15445f18691105e 0x220c4658b0b11b2) (w 0x643b34b0b91fe 0x133a5b2c015001e 0x336c2694c378946 0x336e29786e899a7)) (q (w 0x232c34883f3186d 0x33845184d419106 0x20bc2518a61186e 0x28c63928df6905f) (w 0x20be3488be3105d 0x214459c83f911d9 0x17cc1b9889905de 0x1b922fac3ed0bea))))) (q (q (q (q (w 0x1fe42fa85f30bee 0x20bc47b8691186e 0x59415884bc8beb 0x21ac19d87d701be) (w 0xdcc44c831d16ce 0x3fc26387f90ece 0x1b941b28cd309f6 0x17dc2f886c710da)) (q (w 0x2f8c47d86910be6 0x2c2c3488c370bea 0xac66a088831196 0x3fc07e8b9f0ecd) (w 0xac444188cb1722 0x131e6808b648563 0x17d60a4837319d1 0x17cc2638c1511f5))) (q (q (w 0xac4297854f0a96 0x1fe2158c8cb1616 0x23643708baf0a7a 0x16d2158cb0b0562) (w 0xbc461644c78bae 0x10c45f184028ecf 0x134013842d09d2 0x12d4209841d0a5a)) (q (w 0x5f433b864b1946 0x376c4f68bf10b42 0x183429647d787c2 0x12f433b84a50b32) (w 0x4d2417c3e11946 0x824211848d0c76 0x73c53882e690db 0x2d4104860f18ae)))) (q (q (q (w 0x3940ce80110546 0x1a8417e87d70066 0x1f5e41783e10e12 0x1664019860f0339) (w 0xf843eb866b1aae 0xc4c20147d7905e 0x10b427484eb0006 0x2d405c84b50a5a)) (q (w 0x1c402683d1094e 0x192c3068413083a 0x179c390882f07c2 0x100c27484d28627) (w 0x1074234848d0032 0x7c400880b50832 0x64c35084b501ca 0x16642d0866b0cee))) (q (q (w 0xf841898d5518ae 0x1f5a0c9c721105e 0x168433586a1056e 0x20bc1f087230b32) (w 0x6aa0c9c1930e42 0x180461241ab834e 0x179e39088de8627 0x16dc2da80570395)) (q (w 0x45e10b81168faf 0x19f2417c50f1289 0x222a441c17b02fa 0x23b645088011212) (w 0x1e0e0ad81490f05 0x1e0c3f581470f11 0x45e00b81168f13 0x20ba585c05705cd))))))) (q (q (q (q (q (q (w 0x2e4638f8b658a96 0x2ebe30983530dbd 0x7fc0fb85930345 0x27fc69d8e128b27) (w 0x1acc28789950db6 0x1ac0814c2d8e3e 0xb7c53a82a30b26 0xec44ff81b9135a)) (q (w 0x1b6c36b8353074a 0x39c0844593932a 0x377a430c86118af 0x13bc669cc6708ea) (w 0x3440328861105e 0x1f3c3c587ab1092 0x59c0a0899510c6 0x1b6c1a98b910b26))) (q (q (w 0x13be359850f0e3e 0x13bc0b684a519a5 0x1c7c359850f132a 0x21bc6338d6689df) (w 0x1c7c4ca855f003e 0xf5c5d388c68b27 0x23242e38cdd18ce 0x18042c988cf1092)) (q (w 0x19b43478c2d0dae 0x1acc2878c3109de 0x2392277cb910e3e 0x7c40e45938a9a) (w 0x30c4277883510c3 0xebc36d44ef9722 0x1c7c359850f09de 0x1c7c287897689df)))) (q (q (q (w 0x1c7c3598cab09de 0x370400f886e89df 0x7c61888349723 0x38847098d80985b) (w 0x3802669c51b0e3e 0x2ea41a78c6d0b2e 0x301a2cbc51b0e3e 0x26840db847f08de)) (q (w 0x14ac211851b0e3e 0x30c4277871f0b2e 0x334c6e649a1803e 0x1f6c1628b9101a2) (w 0x157c1cb89a102ca 0x30b469a81410f6e 0x263a5c8cc31003e 0xba4548834f089e))) (q (q (w 0x1c7c28d89a11722 0x146c2fd444f985a 0x73a2cbc2e90b2e 0x214c171820912b6) (w 0x4434884ab01fa 0x3446b845fb8546 0x268646787cf0b92 0x231c28d8c311a3e)) (q (w 0x17ec43187ab1092 0x17ee2cb844f0e3e 0x41a548c3f3099d 0x128c5cf8b9181ca) (w 0x21244d088c6985b 0x347c61688630f56 0x1c7c2fd851b1862 0x10d22fdc597089e))))) (q (q (q (q (w 0xd540b2844b147a 0x20746228c2d0a36 0xf3a4d0c71f002e 0x34045758a8714fe) (w 0x13bc2518c45173e 0x41c0638d70947b 0x1724431851b0e3e 0x129c46382f1119e)) (q (w 0x19cc1f18b909863 0x26246ff86db1c02 0x146c51e88491862 0x165c4d085fb0e3e) (w 0x2c822fdc4ef089e 0x2f8c4b34a3d8a9e 0x2e7c295854f186e 0x2c824b3c6910946))) (q (q (w 0x301c0db4b918a36 0x2e44237846b0a36 0x19cc11841b78e3e 0x185c36b8c6d0ce2) (w 0x259c0db83e717e6 0x165c4d085fb0a36 0x6de22784ef0e3e 0x8c60db871f0691)) (q (w 0x113c0db881d19a5 0x345471042318462 0x112c00c43498d7e 0x2f8c170854f074a) (w 0x2ca461682a301fa 0x31141a489a104e6 0x13bc38f82310d22 0x6de0db82ef089e)))) (q (q (q (w 0xbbc1d289ad13fd 0x9ce1b486e48463 0x2a42225c4710cb1 0x1a641e9444f8a9e) (w 0xfcc2278c0d17c6 0x13be2a7869108fe 0x2e0c1e78a870ec5 0x165e00a8019001e)) (q (w 0x212446785c9118d 0x185e34487fa8bf7 0x342a3fdc6691679 0xf3a4b3c63507fe) (w 0x16d24d0c0ff01fa 0x26b634085810b9a 0x312548c67b06f5 0x31625582a301fa))) (q (q (w 0x2cf6337867b099d 0x2e461e883d3099d 0x2cda5cfc32d166d 0xa845134c0d865e) (w 0x30c665f83c1185b 0x37da669c0b50205 0xc4c2d04d0b8e46 0xabc155817f0cc2)) (q (w 0x18c4244d15865e 0x5e40be85ba9a3f 0x207434683f91a6b 0x155c2aa8ae89a77) (w 0x355600f88629a83 0x32926b3c721199d 0xa146ae4ca58bba 0xfc43ae87429abb)))))) (q (q (q (q (q (w 0x37061b686e49b3b 0x24ba6e1c4a31105 0x1ac46e14dcd963e 0x1dae3b585489b87) (w 0x370a69dc5d31a75 0x1c0c55c4dc38d12 0x182c2cf4ab98d62 0x1daa2cfc17d02ee)) (q (w 0x148448a476b8c42 0x37fe2308738922b 0x2db60be817716d9 0x25da54dc5191535) (w 0x2faa702c5190e4e 0xb02704c809069e 0x1692709c80917fa 0x25425e3c5a7178e))) (q (q (w 0x38763928e1785f6 0x2fac15f80e106c1 0x85c0bb817b0416 0xcd470943619012) (w 0x4c0bd831d065e 0x5243f7417b82ee 0x28ee3468a3a97d7 0x5c1b28beb0739)) (q (w 0x10d25f5c013001a 0xb22709c5190a1a 0x2612710c28f06fe 0x175c608470d8e1a) (w 0x38be28e84b49c5b 0xd42716c6811c59 0x152c1a84e318a9e 0xbac0df81f69c67)))) (q (q (q (w 0x20be382882e9c6b 0x1b1a6e5c7271b95 0x89e19e8269044e 0xba457380531565) (w 0x32c00342698536 0x15fc1258a5c800f 0x38de2d8873e94bb 0x238271cc0630f75)) (q (w 0x1a844be83b909ba 0x1eec43982f90bd6 0x2b6c0314e3b920a 0x21643dd84dd11a6) (w 0x352a71ec873056e 0x38fe104822b046a 0x18c58385851b35 0x21643dd84dd11a6))) (q (q (w 0x24144398e3b1c7a 0xf5c3df88ea9b37 0x19b439e84b91946 0x5fc15b8ceb10b2) (w 0x366c47085e91612 0x366e48288731c76 0x12f429180370341 0x178c1f08e1e8a47)) (q (w 0x148e29180330342 0x387e068833b055d 0xb2c079897d1811 0x222c47a828f035a) (w 0x1c8c42c8df7199e 0x79a6fbc8a10f76 0x1f7c71dc0d1065a 0xcbc60c4e3d8f76))))) (q (q (q (q (w 0x37dc71e8529120e 0x37de48284fb02fe 0x32ba6e2c0371b89 0x37dc2914e3d87c2) (w 0x328a6fbc905054e 0xcbc4fb4e3d9c7a 0x390e18c841c9c83 0x1a6a720ce411115)) (q (w 0xcc25c4e458bd6 0x39262518e47806e 0x7ce4c281f31609 0x261636d86690d35) (w 0x208c4458b1b1841 0x292c0f988d30bd6 0xbc0d141f38f76 0x1ad435982350bca))) (q (q (w 0x32ac1aa8ca70cd2 0x14a40f988a10e02 0x37dc15389050d7e 0x1c8c70b402f9002) (w 0x5fc4c08e4083e7 0xbc48381f31142 0x2282017cdf7120a 0x1f7c3dd8e3b03e6)) (q (w 0x24146cd8df7005e 0x214c150821a805f 0x1a4402481008543 0x135c2278415016a) (w 0x14345438b4b16f2 0x1796251883d1a32 0x1794380c4e111c1 0x4941f0802f0f76)))) (q (q (q (w 0x2dd2411cadb0066 0x1454007485381fa 0x13843dd4a4b8a4e 0x1a341ff8a7896eb) (w 0x2de6286800e94f3 0x2d2a610c4a31a31 0x238453c8c2114f6 0x1efa653c4a316ea)) (q (w 0x128c25a8d9b87ae 0x12cc2f24df791d6 0x17946cd84b88bcb 0x23ac251817f1bee) (w 0x391c65388f510b2 0x12fc71c45e58946 0x392471c81a0994f 0x216425f85e511c2))) (q (q (w 0x306619d8c188bcb 0x179641185e5005d 0xb4e47a82d31689 0x23ac251817f12b6) (w 0x8741694d9b87ae 0xb4a6fbc8eb09d2 0x16e2169c8eb02fe 0x11ac239841b03ca)) (q (w 0x33c169821d0bb6 0xf6c25b8df7150e 0xf5c251817f107a 0x208c6cd40cf806e) (w 0x2c5447041e5805e 0x1dfc02a804909c2 0x33c0f280b50f76 0x1794411802f006e))))))))) (q (q (q (q (q (q (q (q (w 0x104c24a8700819f 0x8244de813483cb 0xb4c09681a285a7 0x1dfc0f283f90812) (w 0x128c014806b0f76 0x2dd447041e58bda 0x33c2f681e51962 0x33e01788230bca)) (q (w 0x234a0f2c365124d 0xbc06782d389be 0x2d405e812e805f 0x476276811c819f) (w 0x4b22edc43d15c9 0xb14476412d894e 0x8cc01845e5872e 0xbe01787ba8063))) (q (q (w 0x7e2119c54b1951 0x1d8a380c2f5050a 0x13743dd482387f2 0x17a4350897d15cb) (w 0x2dd65ba89049b37 0x192c34d4d9b9b36 0x13840138905083a 0x133c4cf87bb128e)) (q (w 0x13a428a84d306a2 0x2fc441e89b51696 0x12d42d084b90cd6 0xbc2ef89ed0cee) (w 0x2b944694df787c2 0x145425b4df79bee 0x38ee1eb8ca09c73 0xb141808d2d05f9)))) (q (q (q (w 0xa9c57288d31b36 0x268465b430183a6 0xdec28a83e31696 0x31c3ef84b91332) (w 0x128c41e82af1c3e 0x241c450832f0d22 0x24142f48a5f1a16 0x60c57288d309c2)) (q (w 0xc044458df711d6 0xcbc47643018f76 0x22842f68a5f120e 0x22840ae898105f6) (w 0x1eec270890505f6 0x234c6cd830110b2 0xbe45ba430195ca 0x20f46538858907b))) (q (q (w 0x2b94469830110e6 0x1672180cd9b1bee 0xf842f18ca30cee 0x23b62f48a5e907b) (w 0x2b9601980b907a1 0xf125bac3351b15 0x1c3c0214ca7829a 0x37de30a8d5a9b37)) (q (w 0x3906211842d0a59 0x3a725c5e3115d 0x2ba2543ca8707e6 0x3936274846b088a) (w 0x1214727c50d15d1 0x109c29080809ca3 0x394e12e80988103 0x21c272ac66d1811))))) (q (q (q (q (w 0x96c10d4e5791da 0x396e54384d49cb3 0x1a1472ec7151811 0x398643882fd1cbf) (w 0x6b4731ca370fcd 0x35bc66787a110d2 0x21cc4388e610e32 0x250238cc83f198e)) (q (w 0x21c438c8e618e2a 0x1c5c28d89848e33 0x13740828865063a 0x17bc17d87a110ba) (w 0x395c43188710e32 0x1f9c6a38cc710e6 0x39238cc8710e32 0x124457449858012))) (q (q (w 0x1a1434e4e57890a 0x1e8234ec85b1ade 0x6b4392869d1cc6 0x20fc39285e90d3a) (w 0x279a34ece1d10d2 0x39626b7cd191b46 0xc2c32e865b0472 0x194c13b863a9cb3)) (q (w 0x146c51e8ae89cc7 0x399e200835c9ccb 0x2af633f8abd0405 0x422616cc2d0775) (w 0x331c4374e69818e 0x39b626e87a09cd7 0x218a6b9c7231ae5 0x39b64378e6d1a5a)))) (q (q (q (w 0x333a731ce630cb9 0x39b4432869d0e4a 0x1a76735887310de 0x2852620c48d1881) (w 0x10da50ac691070a 0x2ba221bc27713fe 0x29e44118a7b07b6 0x346472748238946)) (q (w 0x208c67f8125136a 0x13c433e48238946 0x2d405c84d319ff 0x23f630688fc9c9f) (w 0x8741fc8e4d0825 0x39be27087a09cdb 0x208e737882310c9 0x394223bc4771ca5))) (q (q (w 0x1c446474e51888a 0x39467288864991f 0x191434d4e539cde 0x394c437867f0dea) (w 0x2c7a322c4eb1c9a 0x39c627d892f0a2a 0x21bc38c864510e6 0x1916729869d10ba)) (q (w 0x361a739c683186d 0x3942322c4450c8a 0x39ca6c3c7a109ba 0x39c438c4e5188d2) (w 0x3944574864514b2 0x21746c38863088a 0x3934729886f0d3a 0x296632586dc8c8b)))))) (q (q (q (q (q (w 0x1f2a6c3cb410f41 0x2d92726c71d13fe 0x21bc6aa886511de 0x10da728c6bf0e32) (w 0x34046aa44378e3a 0x394e35f871910de 0x2e4a673c42319cd 0x39bc4374b938d12)) (q (w 0x39c635f87191cdf 0x2a3a73accdf0cb5 0x394c7324e778d5e 0x355443288ef1ca2) (w 0x39c435f871910de 0x2efe1448bbe91df 0x2e4a6aacd370f41 0x15ca5c9c62f0aae))) (q (q (w 0x8dc0434e519cae 0x394e4778870846f 0xb8a72bc689142d 0x399634882a301fa) (w 0x105a6c0c71d1b01 0x1f9a20bc06b07ee 0x128c575885b1aaa 0x243c1bf87e69aab)) (q (w 0x1344344852f10e6 0xfec477887109aa 0x39c62518aeb10b6 0x219458a8929107d) (w 0x21cc434837f1aaa 0x216c1fd86890d1a 0x1243d084a315d6 0x216a41fce710fce)))) (q (q (q (w 0x14bc3f38aeb1b0e 0x3556251883f06a2 0xf6c20a86450969 0xd446aa88731a82) (w 0xfec7388049107e 0xdcc487483f8946 0x186606f86189aab 0x21742978d550fcd)) (q (w 0x355638c86950d3a 0x128c1bd8809150d 0xf8c05f88469b0f 0x12dc6c384eb0cfa) (w 0x11d434184a30972 0x35540018ce11ce6 0x19142f4841c817f 0x251c63c8035004e))) (q (q (w 0x338400180bf0c32 0x32a205fc4a31aaa 0x9c296894709d2 0x19140c9841d08a2) (w 0x4941f0883f0c32 0x1c6435f868315b6 0xf420c9c5dd0e42 0x39cc6708003016a)) (q (w 0xf2c0c980be8c8b 0x18644a389ba817f 0x2fc2518c79107e 0x64c2598e6c8327) (w 0x216a0c9c0bf0ba2 0x16e40d282d7146e 0x2ba465b846f0c56 0x12dc10e84e90fce))))) (q (q (q (q (w 0x1744350819306f6 0x1e842518683017e 0x64e28c8ae8817f 0x1e841e5c4e110c9) (w 0x2fa2423c0bf10de 0xca42a086230452 0x243c57b8ba70d92 0x216c1eb87e706fe)) (q (w 0x2b6c34888670972 0x116453c8869089e 0x147428687c515d2 0x208c435885f09f6) (w 0x21c435380bf10de 0x12dc2518847020e 0x217e4b982298946 0x8a442f85190795))) (q (q (w 0x8a605f886f0f42 0xf2e3e2883f0c31 0x211e2518d19108d 0x13e242fc0111309) (w 0x39ba435c4b51766 0x153c57440bf817e 0xd45fd49738a96 0x2a1c26b847f128e)) (q (w 0x2194114880915d2 0xd608f8847017e 0x217419a8b110fcd 0x15d42b981410e4e) (w 0xd4286884712e6 0x23bc43880bf10ca 0xf2c05f8865092a 0x141c72940358452)))) (q (q (q (w 0x1c4c4a240bf8f8a 0x8a601a88730aa2 0x128c41f8619096d 0x1f9e3888bb08797) (w 0x20fc1ed86190979 0x21941e580be8c33 0x2fa41fc4fb0452 0x21946a084fb0c32)) (q (w 0x2fe01a88730aa2 0x27c2423c7031255 0x1ac437c8a9904b6 0x31e432289989257) (w 0x1c3c72849738946 0x2fc27d803510e6 0x141c30c87c4930b 0x13ec213898510ca))) (q (q (w 0x1c0c49546199ca6 0x261627d83ca9257 0xe741b28cdf0dfd 0x21a443386b7163e) (w 0x8740928a8710e2 0x55461b83ed11de 0x208c30c89850f8a 0x217405f897310de)) (q (w 0x1e8440484fb107e 0x2fe01a88730d12 0x1b241ce861f1445 0xf2c4338b1f127a) (w 0xd44398689024a 0x21a44778871017e 0x64a05fc823043a 0x55405f41938a1a))))))) (q (q (q (q (q (q (w 0xf2c11487c510ba 0x1e8427088650326 0x2d8c34484cf07da 0x2fe01a88730946) (w 0x64e01a8cc710e5 0x26ea05fc0bf10de 0x1a114c3e31342 0x8b4127400781a6)) (q (w 0x3443e7422d8616 0xc2e431824f8f56 0x125a011c02307b1 0x22f21e5c1630a3a) (w 0xff44184619803e 0x12b44ee47c58d1e 0xaf416b87349047 0x96c17347358536))) (q (q (w 0x101634781c7080a 0x20fe2388aef0031 0x166c2268c8d0031 0x20fc2db444d8b3a) (w 0x129c33e86bb1406 0x167634785810536 0x2d456f82b70899 0x1aec18a859d0e6a)) (q (w 0x129c33e83170622 0xc5614d85810d1e 0x16040e38c510435 0x2f9218bc315002e) (w 0x1014171821b056e 0xc5400b829b016a 0x10163478581062e 0x6642cd82390581)))) (q (q (q (w 0xc5418b84051a56 0xa6c2c0868f002e 0x7241f283d08333 0x1a3c2db85b502f2) (w 0x104a18ac1990b02 0xf841e885990c82 0x2db418a87c507ca 0x20c20ccc1990b02)) (q (w 0x364218ac68f0802 0x173c0cc43178926 0x100635c86f08333 0x2b42202c1490f79) (w 0x266c56a444d81fe 0x16622cec29b1456 0x149c42f43e787ce 0x173e33d8a91096a))) (q (q (w 0x12e425a851510bd 0x13944ea46f1894a 0x1b9c372824508ce 0x10fc35f8b7b0736) (w 0xcbc49786a7184a 0x143428c8c0e8dcf 0x80c33b84b88e6b 0x12643238075004e)) (q (w 0x20c62e984130832 0x1062236c0db08d9 0x20fe1e883cf0ba6 0x1b1c312843f1385) (w 0x1b2427286a7125e 0x2bdc48784670d4e 0x202465a88048c4b 0x5e40bb89271252))))) (q (q (q (q (w 0x1b84563882901d6 0x20343f183650f3a 0x384a1c3c38b070e 0x1c3c251857316c6) (w 0x2f82404c551092a 0x20e4404882102f6 0x2fac40848099b86 0x7c41c817b0f3a)) (q (w 0x20441b28809103a 0x177c2cd48098f3a 0x219e0be81770c16 0x1bfa40fc163103d) (w 0x21a6352865f1966 0xccc1cd82230d8d 0x143428c8920917b 0x261628d8e1091df))) (q (q (w 0x20ba31cc7130c71 0x5dc572482f8a9a 0x266e28c8a2e82ef 0x131a2c9c6b70b25) (w 0x12a471944c78d02 0x27562ef8c409387 0x2ab23e5c71d0f95 0x2c04049dd8e06)) (q (w 0x288e1168e588103 0x1de2200c6710801 0x19a46c747798be6 0x2a661048d20945f) (w 0x30ea1a1c71d0685 0x10d42cb4aad8e3a 0x167661a859c8b2f 0x3582563c0cb1b79)))) (q (q (q (w 0x38943fb4ad18e3a 0x23cc2e188e895ab 0x2b9624a8d9a95bf 0x2ba614282ef03f1) (w 0x380a47ec3dd11f9 0x44a577c70f0d6e 0x26bc57e41138546 0x204e4d7881295fb)) (q (w 0x279a57ec68b15f9 0x291c6cd49c19382 0x284412685b6963f 0x11e25bdc6870ce2) (w 0x82456b4bb1890a 0x235465088d695af 0x2f8639084969767 0x20c5f2c61508ad))) (q (q (w 0xba468682de97d3 0x2e6e5cd81d897d7 0x25b25fdc71b18d9 0x1774676496d81b2) (w 0xd3439283bc984b 0xbe409143bd85ee 0x117c22e8c148e4b 0x117e07f8cc888bb)) (q (w 0x1ffa61ac01f10ad 0x7ac20d4c3b99ca 0x1874104863a9883 0x7d44f38c3d08e6) (w 0x12546678b151c96 0x17ac34d866d1a32 0x1ee461d887098a3 0x30ee1dc885690e3)))))) (q (q (q (q (q (w 0xbe463e8871120d 0x17ac61d82f31112 0xdb4107487190ae 0x333c48388f31877) (w 0x157c07985e7198e 0x2342636c8710f72 0x1a7a636cc6d1a7e 0x291434fc71905ee)) (q (w 0x157c636893b113e 0x1ffa522c871035a 0x234443881ad1506 0x291433f89071a7e) (w 0x19fc07587fe8cff 0x24ec667467f8f72 0x19fc479855f18da 0x157c2f38c088cff))) (q (q (w 0x19fe33f88890d0a 0x319a438c51d1901 0x1ee249dc4a50a1a 0x2a0e46f8a4589c2) (w 0x802102c0710409 0x2bcc3964195832a 0x97612e80a88e5b 0x2af638486291579)) (q (w 0x2cae4fb8b2b12f1 0xb32021c7110085 0x2e5c1f684d101ce 0x31b618c8414972f) (w 0x97a4e4c29b1391 0x170c5d34cb3838a 0x337e1bf8b76996b 0x18724e5c1c11395)))) (q (q (q (w 0x77222ac23b08aa 0x2512112c605044a 0x175c6314ce18e1e 0xfa61f484bc98c7) (w 0xb2256ccad9197d 0x14bc62883ed152a 0x14746e64a958e42 0xdb454a894509f6)) (q (w 0x21cc42d82fd01e6 0x302473586851af2 0x1a7442e87190d7e 0x1c843d0855f0d2a) (w 0x1c661408e1a8d3b 0x218a42dc47113cd 0x107234ec69d1a7e 0x1c45ff485d80e2))) (q (q (w 0x12d42918d38952b 0x19dc6218cae8a47 0x218c34e8c5297ff 0x2eb20c9c7a10326) (w 0x64c6a2469d86da 0x2eb401a8862975b 0x21940c98e6e806b 0x218c2a880be90cb)) (q (w 0x1c7469140bf89be 0x2ae03f80aa90c7 0x2b0a0cac0710329 0x1754021423b8476) (w 0x171c5cb4ac3850a 0x7425cbc36d035a 0x63c0fc82010096 0x21ba0e8c27d0bc2))))) (q (q (q (q (w 0x21cc4328193017e 0x2f9c0104035806a 0x1e82010c5810d76 0x10d45434035806a) (w 0x10dc5448a26817f 0x2cea0c9c285069e 0x11a45f944379306 0x2e6a3d0c4470d77)) (q (w 0x2ddc3f841a7834e 0x154c2bc486586ca 0xd9449487f08af3 0x16042e587d690df) (w 0x2aa22e5c6870c52 0x1f5e13082891472 0x2322439c9430069 0x17042e1865b0c56))) (q (q (w 0x28e623085a49307 0x2a2624a85d3163d 0x3442554cd030069 0x147c5f94b1f892a) (w 0xd3c01a450f8a1e 0x10ee21d8a1a8a3f 0xd0401a830b13a5 0x286e18e881d1286)) (q (w 0x2cee2a6855317e5 0x525cdc4df11a1 0x2d225d6c9c31c62 0x14641f44b498aae) (w 0x199e333803497cf 0x12dc25e84a512a9 0xd3c0c983c292ab 0x314e6a180349887)))) (q (q (q (w 0x24ca681c06515b9 0x37b442c493381be 0x344644588d311ea 0x328c4f680331949) (w 0x3722652c5e907c2 0x333c43f88e31912 0x3024335866d194a 0x340a690c2a70e46)) (q (w 0x17c411185b30612 0x35a45558c3903b6 0x88e0d681830b8a 0x195432e825b1a91) (w 0x17a43aa425b874e 0x1a6c34188c88613 0x88c18045b3999e 0x22dc2d983970612))) (q (q (w 0xc2639184dd0bd2 0x19ac3368ca5118d 0x17a43918c09160a 0xc245828a3e916f) (w 0x17a40f98c2f116e 0x314c153839709ba 0x96c1df48b78e46 0x30e43008261063a)) (q (w 0x1d543d88d691556 0x7cc3cf8723199e 0x17a43b387a3185e 0x19ac3368ca484b7) (w 0xa9c3d787679ae6 0x96c45b81f318a6 0x1eba45bcc53116e 0x96c335866d194a)))))))) (q (q (q (q (q (q (q (w 0x387439182a71812 0x134658425b8f5a 0x240624a89011866 0x333c3aa8b051a21) (w 0x1c8c16285e903e6 0x2aae62988b704b6 0x25043aa82f11115 0x2aae55587230bd2)) (q (w 0x279a681c5190af9 0x11cc237851b1c96 0x15f42748d0315e2 0x1c8c43e84951aea) (w 0x340e45b8d0b0bd2 0x303c45282231705 0x104c72589c108e6 0x17a4667851b1202))) (q (q (w 0x35d424a857d09d2 0x14640f98723072e 0x229639184950afa 0x22920a3c1470211) (w 0x22962f48723160a 0x24060798dc91095 0x23144808ccf11ad 0x2294480c7231a5a)) (q (w 0x22dc12d81f31a06 0x1f5212dcaab18a6 0x22961478d691bf2 0x60c4528ba11101) (w 0x348446348a5988e 0x311c4768ccf114a 0x1c8c60486691956 0x2104184884c914b)))) (q (q (q (w 0x180428d88a51096 0xebc33486d90db6 0x311c39189411812 0x1f2c1d78c488613) (w 0xa9c18488671b1a 0x1d9e15387668613 0x60c0b28e1f0f8d 0x22de480887c914b)) (q (w 0x1f0c3e382230fa9 0x88c2d949018fa6 0x137443d8849118e 0xcec4808165116e) (w 0x333c3aa8d11072e 0x1c8c4a082f1160a 0x88c44445b38bd2 0x2aae42b88e911e6))) (q (q (w 0x231c644882b11c5 0x2c14667828f1872 0x16ce2d985e90e46 0x28fc45284dd116d) (w 0x2c141cb85b310fe 0x17a4391894105e2 0x13740b288b68b67 0x1d5468883971202)) (q (w 0x17a45828849199e 0x1c8c4a082f10b66 0x16cc420828f197a 0x2c141788d111556) (w 0x1d9c4a08ccf0eaa 0x1c8c12d83970612 0xc263918e170bd2 0x16ce2f487550f75))))) (q (q (q (q (w 0x8fc5588a070f31 0x180c61c8d4b064e 0x1ebc6b486010c0a 0x1ec4335866d194a) (w 0x1c8c3538ccf1812 0x17a43d987a7054e 0x1e8c2d986e10f3e 0x7cc61783b505e2)) (q (w 0x35a22d9c25b0612 0x30243d78669153e 0x16cc3dc8e230f96 0x1e7c3ce82a70e46) (w 0x96c0f98c2f075e 0x2c143d541f38612 0x1c8c18485e903e6 0x271c4c841f398a6))) (q (q (w 0x15da12dc6b70aaa 0x12f2184c1650a3a 0x15de27d86c30b22 0x249c16582471abd) (w 0x155465442cb851e 0xfdc20945918d12 0xcec28385b08b67 0x127c27345b1997a)) (q (w 0x139e1748034893f 0x15e02b804b0829 0x65454a82050c39 0xbbc14285ed18de) (w 0x65624a8727036e 0x2f4416e872d0541 0x32fa102cd0d0d22 0xc365798363061a)))) (q (q (q (w 0x2f9a1b1cc2d1ad9 0x132c0078975004e 0x2824102854f0a96 0x8160db8727001a) (w 0xc32396c4510c39 0x19642e98ad90536 0x1c9c0db83b118de 0xfe434c4755892a)) (q (w 0x18ec32d47678ba6 0x30da415c49509de 0x18ec4de88a58a9e 0xfcc2a78478916f) (w 0x152c286857288f3 0x196430a8479001e 0xe2c1c48095116e 0xd8c0b383ab1a1a))) (q (q (w 0x1c9c348800913e6 0x65424a8767001a 0x25d645b86589203 0x34341c483a30472) (w 0xe8e34884950e4e 0x26f613b83b11861 0x19643aa8209116d 0x1c9c1e08691092a)) (q (w 0x1cb410289448eab 0x8160db87270472 0x1c9c1d189bd0ea9 0x2b623aaca090d22) (w 0x154454286fb0cea 0x27ea45bc6910716 0xc340cd8925004e 0xd8c3aa8239040a)))))) (q (q (q (q (q (w 0x345048691036e 0x65424a8767116e 0xe8c48042058e4e 0x3439388b7040a) (w 0x81624a8767032a 0x18ec00784510cb1 0xea426b82330afa 0x1c9c16a8389074e)) (q (w 0xc3624a87670d22 0x59c04a847916f1 0x6dc3968451045e 0xcec3cb422f8012) (w 0xe9e19d81dc8747 0x86c50a84c518f1 0xedc2a5800f0c2a 0x3431e822f128a))) (q (q (w 0x73c102830d0e4e 0x1d9c2ef81950012 0x1c9c4158975092a 0x12543b38691001a) (w 0x15f4290800e845f 0x1c9c0b28aa31542 0x15a44cd8b78876f 0x223c47544c58e4e)) (q (w 0x223a3aacda910b2 0x2f9c01684570c02 0x215c3ee88e901a2 0x20ae6d483df0f72) (w 0xe9c3e1888f0fa5 0x2f9a3aacda90eaa 0xb45f348b7818e 0x22dc3aa860108ae)))) (q (q (q (w 0x1d9c4ea83df1056 0x25142a5800f092a 0xefc01a8195098a 0x8bc24a83b715e6) (w 0xc3439382e9036e 0xfcc452422f840a 0x152c28c800e861b 0x8bc1da857b0afa)) (q (w 0x1a4424a830d040a 0x266c00742058e4e 0xc3410285510b26 0x37da102c7270d22) (w 0x444201422f84fe 0x266c28c8c070aba 0x12543938423084e 0xede1028009001a))) (q (q (w 0xe2c2c98c99001d 0x174c65844578e4e 0x301c25e8403004e 0x2424a800f0a1a) (w 0xfd43b144c587c6 0xeac1da8c6a8eab 0x23441d688d28ec7 0x1ee41d687ba9057)) (q (w 0x1964300882b09be 0x251427d8a750ec6 0x1c9c61984710af6 0x6dc22b8009092a) (w 0xf8c2628755032a 0x1ce4086849e8ec7 0x2a741bc83810c06 0x1514353890f075a))))) (q (q (q (q (w 0x1e5c3d787990f76 0x1e9c3dc87b30f56 0xd41748ab4893f 0x234c497831d0676) (w 0x127a415c8d10f9e 0x13ec0db882b09be 0x1a6460384150bbe 0xf8c26284590ec6)) (q (w 0x115e22b849510e2 0x127e2bd84e90af9 0x81610283b708ad 0x32641dbc4df1a25) (w 0x115e393838b0b26 0x36a2262c7530069 0x1eba3b1c9e70c56 0x1ce432986050bbe))) (q (q (w 0x305428485010c3e 0x18041c083790d92 0x1ecc3d381dd121e 0x19a43da482b8d4e) (w 0x4642d18a2706c6 0xba435587790776 0xcf419d8035182a 0xd941c08307063a)) (q (w 0x1e5c2a2890f1056 0x6dc3cc879d0f72 0x11644c484950e4e 0x17044578762860f) (w 0xc1e18387ba867b 0xf5c1f08cb50f5d 0x35ec68486010f62 0xa142f68cf7187a)))) (q (q (q (w 0x1c9c1db84df060e 0x2ba2183c457092a 0x82411a863b0382 0x17b467b8c3d0c3a) (w 0xede39381b7050a 0x1d40088b471bb9 0x295c21847638836 0x8e43b183fd0b5e)) (q (w 0x262430e820b046a 0x1a3c4a284f1094a 0x24ec1db81b713ce 0x1c9c2868dcb085a) (w 0x315451345af892a 0x31bc1d883b50f6a 0x127c22b868f0b5e 0x251427984f1092a))) (q (q (w 0x18722d7c7270a1a 0x18ec73187638412 0x1c9c0db89e70b5e 0x24ec2168457092a) (w 0x10e403b84408b5f 0x2a3c284843b0c06 0xde41128c1500ef 0x1ec4353890f0afe)) (q (w 0x1eec3cb87af0f02 0x137c3d387990f72 0x14bc2d785c10ba6 0x143449d89451b96) (w 0x6dc22b830709c6 0x2322183c9890e4e 0x187c4f385d300ee 0x243c1bc8227182a))))))) (q (q (q (q (q (q (w 0x1e2c42485fb00ca 0xedc353852f0fe2 0x234c4a28dcb118e 0x164c286893b0f56) (w 0x1254393842d09c6 0x23444c487cf1146 0x14045994077836e 0xeb45d08ba70a12)) (q (w 0xede30f8af6844f 0x98416e865906ca 0x19420a81df0092 0x1f343c583f700ae) (w 0xba457186ab02ce 0xf5c2c38e1f006a 0x6dc46884950e4e 0x21244c487cf103a))) (q (q (w 0x24c65941df8c02 0xe944a183b10c66 0x2b8c3558a1d0f9a 0x2d1401a817f05d2) (w 0x24e424881d1942 0x1d4c27d89cf0069 0x1f3c40e872712ee 0x234446986a71312)) (q (w 0x2dcc68443a5836e 0xa1467b8d7b1306 0x308a21cc4950e4e 0x10e4424833d0b8e) (w 0x279a19ec4950e4e 0xfdc2388075117e 0x24c4644439892a 0x1d402588c71a9e)))) (q (q (q (w 0x104c20d83d707c2 0x125439381b70872 0x251427d83ac8873 0x33dc61e84730c02) (w 0x1c9c19e8439050a 0x59c46981b711a2 0x77c113433d874a 0x212446388c90126)) (q (w 0x17042f685df0ba6 0xb1415888d3067a 0x23444c487cf1146 0x24e3d58459036e) (w 0x2fcc049838b1931 0x1c9c0f9830700ee 0xf442094077840a 0x24e07f80fd1342))) (q (q (w 0x5400c83cf0825 0x13bc0498233150e 0x8cc54340938d22 0x77e34880fd14fe) (w 0x3fc4e184d70029 0xc7471b42278d22 0x1d4c27d83bf006a 0x59c144849706ca)) (q (w 0x43c3bf8075121e 0xf443b7852f0aa2 0x177c5c8877d0eea 0x24c0ef83cf0bda) (w 0x1a4424a8727036e 0x152c4a24093844e 0x128c22784351c26 0x1dc3488093021f))))) (q (q (q (q (w 0x31c203bc2050e4e 0x34341c48a270c2a 0x1092113c423070a 0x9a4081430781fa) (w 0x32e405a89470aba 0x108c39389891336 0x2e5401a433d884e 0x3942538d18874b)) (q (w 0x266c65c855d15ce 0x109c610833d1312 0x1c9c10280770846 0x8163538a1880ef) (w 0x10da19ec6011bad 0x1c741748349069e 0x10e6177898e886f 0x1ea423680fd13dd))) (q (q (w 0x1a44251879315d6 0xd417484db0f56 0x2a92220c4e10dc2 0xc7436483e301c6) (w 0xa6c1748b310d4e 0xaf460d86aa88af 0xba422b8825016a 0x2fac02988210536)) (q (w 0xaf222bc29b1042 0x125e14d82e9016a 0x3fc0298d271189 0xa6c17487f3104a) (w 0x115c1a584971662 0x231222bc29b05d2 0x115c24bc69109be 0x231222bc7ad006a)))) (q (q (q (w 0x243c297854514c2 0x125c5b783650fe6 0x110446f87ad08ae 0x31a2220c03500ee) (w 0x115e1dd8def148e 0x156403780fd1049 0x177c22a861d0152 0x5ac24c865b0cb2)) (q (w 0x250c1d8863104aa 0x2acc22b834d0696 0x1d945ca8ae704d2 0x2084470838b0e22) (w 0xc1a24bc29b05d2 0x1874054855900de 0x196c32c85df08aa 0x2e54573816b0932))) (q (q (w 0xd3417487110eca 0x71419f8a270696 0x5e44a1825704aa 0x1d043038206860f) (w 0x16a423186270eee 0xca432f86a90b4e 0x23d428386cd0d92 0x23046d589070fbe)) (q (w 0x2abc0dc830711fe 0x5e44a18d0d047e 0x125c14d82e9034a 0x5e61a5834d063a) (w 0xba40bc8ab30601 0x2d1a0bcc4970536 0xc1e03b8179005e 0x9a455988db08ad)))))) (q (q (w 0xc1c345838b0e22 0xba403b844102f2 0x89a0bcc0350536 0xe2c2468df70ba6) (w 0x1a4215863a844f 0x196441384150ba6 0x262c0b58d590932 0x98c0cf838b0c26)) (q (w 0xeec5fb81290966 0x64c21b8b310f96 0xd3c5d48ba51886 0x5e4704871d0692) (w 0x1dc01a82e90536 0x253 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2150185501824687082370019671310342),(1,136904097587350),(3,14499438108649850052614),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,16979533911),(16,621520257219496905317538930850),(17,178125984538633),(23,17047003262),(24,108312969576589),(26,1474612),(29,1112492474403037348),(30,727940178934492593807220351012),(32,468430992672219143),(33,9408884439712974512304),(43,114362363994247),(47,3837386660635610390535),(49,8412530502476195242009),(59,123708011634809),(64,8301958159064376705157),(70,62870636662084321626095751),(71,4422080338314117699579800034803847),(73,68010010372115025322328196),(77,1491011),(82,6494006103054195196039),(85,62871706577752443885592718),(89,3911173669917072728105),(95,981902930092851399),(97,1153061707910340784),(98,968374535534575763),(100,14942159953224739758086),(103,6936696433976968110220),(124,5838921751),(130,571992890830741529),(131,139103322128532),(134,2150128559605231334346751075393563),(135,9445840974957111771299),(136,1148544912331382946),(137,8080498149338322731155),(139,10940022939),(141,292766964819157017),(142,121508518387858),(145,136904701313193),(146,15369732311),(148,106115153993780),(149,1004372540053184550),(150,13154820243),(153,7564052382712339865754),(154,1071984268623061157),(159,292768064666312729),(163,1143810734656646684680),(176,58337681405931764137042065),(182,139103724535895),(183,139101979811997),(184,140202833838287),(185,544992186539229222),(186,544996034964398118),(187,896314743211597958),(189,89618586804285),(194,3837377657284981891077),(201,9334921797192333533346),(202,1013416031312748677),(203,828761848849604741),(204,127008962437301),(206,810742502202318980),(207,1026915284316102788),(208,1026919682362613892),(209,1026919682631049348),(211,3837170492802037260324),(213,2150098843603716459575852614696964),(218,262460819745340580137078677510),(219,139103321989303),(222,869296445055221784),(229,819750800968704134),(230,9076653868811761819798),(231,1035923583082487942),(232,69521684065389335192903849),(234,19647332235249081842548777),(238,69827377856572),(239,8302003219251651166355),(240,14905541226988472623148),(242,105007051874326),(243,90713736257556),(244,125908846616709),(247,1153061709118496958),(249,2040001),(257,9187550532977523703905),(258,103912372674652),(259,1769972931565568044),(263,463904850170945558),(266,4685968444013389815863),(268,1062975419496824969),(269,102266259734690),(270,15503966423),(271,292763115857379348),(273,314467903544872230031234244633),(274,4686036001857030864941),(275,633887264683673451091396501666),(276,1040449724644516002),(278,105016045478050),(279,1153049061714567341),(280,626455997522892336470261244054),(281,1108009218089869462),(283,918838238302544004),(285,130302598029444),(289,454892702778236933),(293,468430992672546863),(295,963856087936049173),(301,631415919036265032420110344324),(302,72240992360238507778736264),(306,292768063793922065),(308,1148524020133961863),(313,4685968447862754230310),(325,91813382119446),(331,1108003719927357575),(332,14646976032994075500562),(336,609124836788429574634028155030),(338,8560226106688281059493),(344,7181353014),(345,21104030009139818081447655068085469228),(355,572008833883758630),(357,17614360195764928077464281604348329988),(359,1121523314164293729),(361,1144031961552986137),(366,855785096552431766),(370,9076653869361651949718),(384,17046683745),(388,1153045214564720797),(389,963869286773473301),(390,135255031472335),(391,140754468610253),(393,1067421839351357493),(394,8560329705974398378119),(395,68009641311112967805321352),(396,14631444613),(404,68725651234845),(405,77380587633773209278914584),(414,8744301682022133604372),(416,869298643609600157),(417,76473265890690621108625570),(419,1139514621721690274),(424,1108007568553951367),(430,118210789040263),(431,7084410015749225414812),(432,1135012671562997812),(433,42540285907390561996526975170991423650),(436,554003234286264358),(442,4685936895723166752793),(445,14094540948),(451,140200686117036),(465,702630265440608280),(466,9408839382824301903924),(467,572025879400980509),(470,69827377856604),(475,131400163369022),(476,136904298660009),(478,75263934175143029258846365),(482,292768063391268881),(483,17181958393),(484,9187519004480523124904),(485,140752589136017),(486,571992890495377430),(487,887298196832829572),(488,896305396087570564),(489,950348591616016516),(490,124804368744580),(492,178125984538628),(498,1044961022799421573),(499,8707908163813708087502),(500,120960037585029),(501,1139537711398051865),(503,1044958821762605192),(504,1468220762757849094),(512,77078282306397989200248994),(513,1035945575865442438),(514,702597278212522009),(517,436884902143926289),(523,1031438677770051719),(528,14942340130748496445506),(530,923326993851793540),(532,127557309071495),(533,932334193106534532),(535,5050909320894186727920939218616524),(536,986377388634980484),(537,71335183677961894102401192),(538,119860593524899),(540,9445602264933595537577),(541,68727664648261),(545,1076480171736342663),(549,9445795929614452318384),(550,8523364137141049639047),(551,1108009217821393103),(554,138554371768461),(557,468430992672694351),(558,69827377635407),(559,7932955736241568268423),(566,99515802632216),(570,15436906723),(571,16040190086),(572,8781663607213365256334),(574,3579091739247328362513),(590,7932928714643804070023),(591,1153045214363517088),(592,1153060609606516909),(605,141304223694912),(608,906210194384828244073138995238),(610,9445602261083559821364),(611,1121527164602958022),(616,122060220711062),(619,123709488226454),(627,106115288719412),(634,15369142419),(642,17614238568165740544017971682778382365),(645,262472305979671133941301526556),(647,9335065932723589333078),(651,1139540462795194525),(655,139101174472756),(657,75264192591706141459120296),(661,77380587539285588571701428),(664,8301958157414907936913),(665,127008023117960),(667,1116958684795887703),(668,74961592138865116760277112),(669,463926292258414633),(691,1148548761964495038),(693,9408979015305954599074),(694,9335178524913900683425),(696,32038674262801896899411984),(699,366468034397713200557186261033),(700,9445881507354093674656),(705,4686035998007800373303),(708,4649138005708648972312),(710,68723436593188),(712,140202431144086),(714,463904850171043881),(715,8302016736099391078502),(718,74356022284786947610296468),(719,139103590449315),(725,4058752127206894788649),(726,9408961004756541432034),(728,563003283292266521),(729,1044949476652384391),(732,1071984270166769830),(734,1035953266741813289),(741,9408879935012090527912),(743,923345687831535751),(748,9445872513895646904477),(749,490930293943975942),(754,9371513478735655788576),(755,1157563659410440288),(762,4686035980413332348953),(764,563017030409134125),(765,9150611998933997396054),(766,55617340012335922936791142),(767,3726535066004918345748),(772,140754468741342),(779,1148541614467727558),(780,68177841807427),(781,105007051849766),(782,1135037413527748780),(786,314474552821518694062750154812),(796,1148541613930717359),(797,1144045712428351662),(802,9187478466033005797508),(819,77078282130749906077515828),(831,138555177050236),(841,9371765736939972976680),(843,454899300049461268),(844,127557309087877),(846,4685909879624235933725),(847,9445854497299388923956),(853,101167217836179),(855,69825297080351),(861,8043744301370278731862),(862,1144052860663316666),(864,140204444541154),(866,819750800968704151),(881,572025879535558743),(883,38388006918186353922916405),(885,1076430138117963838),(886,9482775003198496850098),(887,1157563659545428159),(888,120409678053511),(893,1153061708313116862),(894,572025877991768095),(896,8560158544446459527332),(899,1157565308946088000),(902,1148554808607121592),(908,102266460979345),(914,136904701288617),(916,1751958533056086060),(917,1787965337157812228),(918,1135037413527888044),(919,1823994134176776196),(920,3318039),(921,1842008532686258180),(922,1013431426019033128),(924,262470492037476332793191841836),(926,136905774579814),(927,454896551270432809),(929,1783483730447679532),(930,1819512527466643500),(931,1842030525603495980),(935,9408974512256620175567),(938,127008694198468),(940,8486321985118030757917),(942,3252551),(943,3318087),(945,1135037413527748783),(946,9408708773487171616928),(947,127008023117957),(948,77078245444448234050519202),(949,172881887584468717800025651669693069017118),(951,756685010740740136),(952,9408978994413287415970),(953,4575283464424686755886),(954,1026900988382969956),(956,4095636594410358423596),(957,864771401797632064),(958,1134987379439861884),(959,1143994578694602878),(961,79169199546393),(962,292768063391211537),(963,562985691710226461),(964,105562780213273),(967,127007553274052),(969,14429888645),(973,495452590638030889),(976,8744738593318865789014),(980,80273342496792),(986,9224241334949502181530),(991,463926291520102436),(992,139103053307932),(994,1044962122311065735),(997,1139536612759666850),(998,963850593599782998),(1003,4340913553536053721442045839876121),(1004,70126220825214540153864254),(1008,8117396154281387950228),(1011,1148544913472233662),(1015,80273342496798),(1021,138003139313814),(1025,9150242661430939549736),(1027,1108003719121903763),(1028,1148523470914871417),(1029,454893802491289620),(1031,140754468380829),(1033,631423775873361286408464285858),(1034,819735405523927094),(1035,9408852908469007302810),(1036,1035908187637710950),(1037,4464575992129231691817),(1039,9408852909568585605265),(1041,9076816019291618295955),(1042,1008886589873487968),(1046,454892702778335252),(1047,140204712927451),(1048,636376444348244054507722424417),(1049,140754199961781),(1051,1008911875486253081),(1053,1139547607807819828),(1054,136904566931604),(1055,8523125425466923597956),(1059,17114833101),(1065,9371914363979785339006),(1069,633901471001066607665733009607),(1070,1044949475913965701),(1071,98966516703367),(1072,139102583545977),(1073,76471679389625042964070560),(1074,7896066698359207247897),(1075,16980418723),(1076,631423777164660360175984369734),(1077,5071152112789361013403091452731526),(1078,9371990951015598104741),(1079,64684578469536862205976601),(1080,15100780677),(1081,869298643609600052),(1083,81917643251765),(1084,16712122552),(1089,137455463973027),(1090,4021858607171692167176),(1094,9187519006129790566568),(1095,3984965149811403989012),(1101,9408695262138332397718),(1108,1139534411655708806),(1109,139102315380893),(1110,391848905400557599),(1112,3837377668281373466665),(1113,139103590449316),(1114,1134992872366907445),(1117,1116972980930379896),(1118,563017027993190445),(1119,15369773192),(1121,136354073288824),(1126,141304223498304),(1133,1107989974287311011),(1138,9445881521098123124919),(1142,16980582615),(1143,1117016417478754424),(1148,572024228724269087),(1150,15504023757),(1156,292766964819165215),(1157,292766964819157021),(1158,6936804533563372576901),(1159,69827377741886),(1160,572025878461472799),(1161,6383316631413488566420),(1162,1013431975707672733),(1163,1148536116574019782),(1164,572025878662799391),(1165,1153061708313116883),(1166,66498963579883003948712076),(1167,572008833413799958),(1168,1117012568181407864),(1169,16846127252),(1171,34088551882774),(1172,3800308532600386084889),(1173,9408979023552426246306),(1174,1148539965200285846),(1175,69827377725500),(1176,6936791021115222950025),(1177,14094147717),(1178,14094344325),(1179,292764215905853465),(1180,373834506756661273),(1181,15369773275),(1182,495453140528439366),(1183,1148557007965921468),(1184,17181909176),(1186,140752589668572),(1187,810733704968315012),(1188,1148557007965921461),(1189,1040435979809628329),(1190,136904768807096),(1191,16711999672),(1192,140754199969961),(1193,139103590695108),(1194,990905180605284416),(1195,1062975421309026473),(1196,833201119059836952),(1197,127008023134358),(1198,833231906056503320),(1199,16980385997),(1200,14765670605),(1201,9445881522749269713084),(1202,77380550686333686760472748),(1203,9408884439714182652111),(1204,572024229194113079),(1205,140754199945385),(1206,14765236371),(1207,8486529217774857560160),(1208,1112492474403037332),(1209,1121518367771648162),(1211,140752589652128),(1212,30240126828564),(1213,1139548159443697773),(1214,136905774579798),(1215,136904768422071),(1216,16711606441),(1218,139103053660256),(1219,1153060607593193645),(1220,15101075613),(1221,103366442524819),(1222,6510092321),(1224,968383332164452484),(1225,631407152995754114171500994708),(1226,9445872513898734166197),(1227,633901772789344723461648916511),(1228,14765711508),(1229,140752589668557),(1230,139652943757517),(1231,896315842521899142),(1232,7932987261437885997188),(1233,139102315061396),(1234,636376443720550280818072150048),(1235,127557107761288),(1236,8117513257767505510534),(1237,13758603411),(1238,1121527164602982598),(1239,1148522920622260386),(1240,1153060607592603709),(1241,69825498669118),(1242,15369691343),(1243,140204444491960),(1244,140204712927420),(1245,15503909014),(1247,8781695137908314874032),(1248,77380550686333686760734917),(1250,851279847053607069),(1252,7932928714644005372054),(1253,70126220802706441380372616),(1254,869295894495019144),(1256,572025878662783005),(1257,32989040254996),(1258,140752857964720),(1259,743151116342337574),(1260,454896551270359060),(1261,127557107744904),(1262,1148557008301383861),(1263,572008834085085206),(1264,13758603412),(1265,571992890025443359),(1266,121504424476732),(1267,77380550686333686760734924),(1268,1121498015665127448),(1269,15570935944),(1270,127558718603428),(1272,9445881522749001547998),(1274,563017030140698653),(1275,32989040255012),(1276,38387453542906633537437732),(1278,62871706505693199774892168),(1279,1139516821281816738),(1280,3837377660034230853670),(1281,8560329705973257527462),(1282,571992890495377446),(1285,1153052362061512877),(1286,77075810226509984157679766),(1287,833265998501306502),(1288,1148555905367113890),(1289,1148541615004549255),(1291,9408947485158948569250),(1292,103912238432348),(1293,7896075762191297069111),(1294,846777897297813668),(1295,130300517498972),(1296,1121496924677243028),(1297,9445777915214869012642),(1298,6789217068525882196125),(1299,106115355779234),(1300,141303955308668),(1301,828761849185280148),(1302,1121499673590669476),(1303,76473819401112416920371362),(1304,136904298733751),(1305,864776896872185889),(1306,69825297104947),(1307,571987391796207641),(1308,4058752127208774164559),(1309,1040455773166313638),(1310,1153045214430683343),(1312,100061396803607),(1313,348491185552425198702022601028300457607318),(1314,138546787590241),(1315,1148544911525945506),(1316,14093623317),(1317,121509860581509),(1318,1044961022799741061),(1319,1121531562716225717),(1320,62870636653085369849487502),(1321,563000534983155732),(1322,9334921797192467628192),(1323,1126035161940942995),(1324,9482766002046153400508),(1325,67623992074260),(1326,3837386693622905561120),(1327,139104932921559),(1328,135254830145686),(1329,8117035822322813411369),(1330,1144038015242321948),(1331,14430011540),(1332,1153052362061488304),(1333,14362632343),(1334,1013418780964036744),(1335,72241914774010535626440844),(1336,139650863194285),(1337,1121523316177813670),(1338,14362534021),(1339,122060220457095),(1340,1040455223410835663),(1341,127008694296791),(1342,122060220211335),(1343,118210789040275),(1344,9150553435095270719608),(1345,138553498501241),(1347,981902929958592674),(1348,1148544913673560226),(1349,633893309312739995191453434013),(1350,9076694401758298259591),(1351,314470321470415540720478142508),(1352,13758783636),(1353,572025877991710751),(1355,114362498031749),(1356,574473094121401951567706710185),(1357,140752589529248),(1358,4612235513113438691357),(1360,1153045214095073440),(1363,136904701681848),(1364,1031430430090666036),(1366,9335097462319429984424),(1367,8523251547150365376687),(1370,846777897163235461),(1371,1108013067185807526),(1372,140204712960188),(1373,9076843046387410083975),(1374,9408961001457939103841),(1375,77380661366797577248817318),(1376,1153052361860325552),(1377,1148544912532709545),(1378,123709689569415),(1379,29139474259987),(1380,1013430327111630998),(1381,1148541614467629206),(1382,2150190453584585897409895756611588),(1383,14905446628855839596585),(1384,626467785250654900348721111202),(1385,9445602261634590810272),(1386,1035953266741813278),(1387,1135012671898640540),(1389,15369691284),(1390,32038895664264827462058000),(1391,9298194966416557285481),(1392,17114800374),(1394,1148545463832289456),(1395,1148524020133961878),(1397,118211594346631),(1398,136904567087273),(1399,140203236532443),(1400,981897982156128310),(1401,1135011022027219100),(1402,9445881518900173586611),(1403,69827377872958),(1404,127008693616775),(1405,572025877991792671),(1406,9445881505702342918306),(1407,9298194926832661831741),(1408,1121523315238346888),(1409,125355601207437),(1410,140754200363223),(1411,136904768676024),(1412,16711950520),(1413,74356280566225577106915463),(1414,139104932520105),(1415,828761848245551251),(1416,571992890830749727),(1417,292763116058705949),(1418,123708347064456),(1419,571992890360979485),(1420,9445881513402145570985),(1421,1144014365272825887),(1422,100617462030469),(1423,77379738971037750632390825),(1424,1153045214564942031),(1425,127556637491333),(1426,562985691240456221),(1427,8486529194685113376822),(1428,77380587377132908953485472),(1429,262463237633904823839481896966),(1430,40877493286893093070546677368456577159),(1431,633901773380005380922958405694),(1432,846777897163571333),(1434,4612172464368527310884),(1435,572010483352567839),(1436,4464607518428148318249),(1437,9408852910117939150934),(1438,122060220711091),(1439,1144037465621504206),(1440,572008833413799961),(1441,628947897160025248592247275670),(1442,468430992873914404),(1444,9408956492909435781240),(1445,1144034165945630846),(1446,9445872497403442348194),(1447,1026918033095172228),(1448,1040432131384615062),(1449,120960373399709),(1450,139102315258013),(1451,3837386691973973729321),(1452,963817602948472855),(1453,69827377520690),(1454,936862535100989575),(1455,140204444549335),(1456,85768417058849),(1457,140202162667727),(1458,1153060607929049303),(1459,120960373399685),(1460,981897982156210240),(1461,572025878662881309),(1462,1876131),(1464,1135026966690889852),(1466,4686035980413466574877),(1467,279253416822431769),(1469,631425288912419899384035377314),(1470,9408965508355497582782),(1471,1148554258850832504),(1472,69827176046639),(1474,1153051260939010159),(1475,74960485212607560323203220),(1476,17614319630945720700304928369056727044),(1477,127008492937426),(1478,1121527164602867895),(1479,869298094457921684),(1480,74357129229031411410845828),(1481,140204712845519),(1483,549710361891531115279700910121),(1484,9298127387684947132540),(1485,1135024762164027417),(1486,1008926177124515936),(1487,4685909879623765975069),(1488,486445391383175204),(1489,224305472905220),(1493,1040445876421034153),(1494,9076811512392852275335),(1495,1153060607593291949),(1496,8781663611061588770958),(1497,69521647351997886754103337),(1498,468430992873545735),(1499,120960709066900),(1500,103908211408928),(1501,572025876515348512),(1502,120960708944029),(1503,9445602264933595324561),(1504,108312969494662),(1505,16711868600),(1506,562985691508899871),(1507,98531513050719486512644174),(1508,4058752127205888016406),(1509,8117535766419792642076),(1510,571992890025435161),(1511,572025878662856735),(1513,572025878461554743),(1514,122604070346814),(1515,572024229395554366),(1516,69826370846779),(1517,1148541615004549144),(1518,9298167939327006572692),(1519,1148557009711014095),(1520,1121520017038639249),(1521,122060220588179),(1522,8117504253867792375948),(1524,8117504253867792375965),(1525,609124836751527081486377599138),(1526,8560118009301034123397),(1527,1044962122311065775),(1528,15369609380),(1529,981902380337037398),(1530,139100570427549),(1532,70126220933327874010955926),(1533,139104060448956),(1534,99515802632220),(1535,70126147096801536703266953),(1536,4624854909797813294788254985568404),(1537,936857587298787463),(1538,4685909879623900192793),(1539,120960239321221),(1540,17181909238),(1541,1144052860663341242),(1542,4686035998006323879967),(1543,981897982156013608),(1544,609136625549358428175966994566),(1545,127556637565063),(1546,69827377872990),(1547,563009333223759925),(1548,563000534513254429),(1550,17114800360),(1551,140202431144134),(1552,15101255885),(1554,136904567431383),(1555,6198808639032118452264),(1556,119859250946199),(1557,108313439436965),(1561,1035950524204638342),(1562,756672915240050728),(1564,454896551404675113),(1565,4685936901221664497686),(1566,1153051262079860905),(1567,121508719468666),(1568,8560226107787792687271),(1569,77380587377133459514605728),(1570,139103322169540),(1571,139104932602039),(1573,140204444549304),(1574,21104030036374498170841165133007650847),(1575,68915560935102388437680260),(1576,5192925808246298729413015441449129),(1579,680061137596874760),(1580,135254360244374),(1581,648554082684100632),(1582,815243901531111464),(1583,123709488013469),(1584,140204712665245),(1585,1121523315238371524),(1586,14765711556),(1587,15369732306),(1588,1035925232349929606),(1590,981893583572369541),(1591,1153051262550024368),(1593,140752589668512),(1594,2150190453584401461496005454520324),(1595,9224480049372071608498),(1596,14765670533),(1597,7268863942938726662278),(1598,140204444549345),(1599,562980193548083220),(1600,14765236357),(1601,139103322226908),(1602,1004416529646256264),(1603,571987391796207638),(1605,17114521807),(1606,135255434215631),(1607,1148555359436914881),(1608,4611978782643293773853),(1609,2804215876716876439558),(1610,129757943210210),(1611,1153052361591627945),(1612,1153061707440578750),(1613,9076622340864584368191),(1614,727940178971597763232290635782),(1615,572025878327336989),(1616,463926291520200745),(1617,15369650324),(1619,292768063391260689),(1620,1108007568822427798),(1622,16980418708),(1623,70126147096801536703266948),(1624,127558449922184),(1626,544994935452770372),(1627,1108003719927685270),(1628,15101173908),(1629,1044962121572974728),(1630,562979093835128857),(1632,562980193548083225),(1633,1139548160517439645),(1634,292768064196575261),(1635,2089209),(1636,7932955736241568268438),(1637,279253417023758361),(1638,139102650605716),(1639,17181909223),(1640,436884901674221599),(1641,117657878831238),(1642,139104932921528),(1643,9445804952206936891567),(1644,633902378359595182179548192902),(1645,122604070223934),(1646,139103322128580),(1647,571987392601514009),(1648,140202833854684),(1649,140754200355045),(1650,571987392802840601),(1651,139653010940109),(1652,562985691710398496),(1653,136905708339425),(1654,136904768757975),(1655,981897982155915292),(1656,815233455163146264),(1657,17114800359),(1658,4612109407376003186714),(1659,1153052361591488681),(1660,4685936901221664596009),(1661,292763116192899092),(1662,292764215905853460),(1663,9076816020391130185906),(1664,16980304077),(1666,8523251547150365376678),(1667,127557241962632),(1668,8818588628804915822788),(1670,869299743725289634),(1671,727940178971584252433408524294),(1673,119860593524760),(1674,70126147029208501911461908),(1675,9445872506202622533789),(1676,15101214925),(1677,563000534513369133),(1678,141302344679488),(1679,68916667739741308687400985),(1682,121504558719036),(1684,562985691710218269),(1687,139104932864184),(1688,950360688592978068),(1689,9445795929614452129967),(1690,1108013067185733795),(1691,572010482681241625),(1693,15503482966),(1694,16712122593),(1695,16711950551),(1699,139104932528297),(1701,77380624464302782478155950),(1702,69826370846771),(1703,15503843494),(1704,9408956494009484279928),(1705,8560325195776425787526),(1707,1112516666678870180),(1708,609126650177158998776142250116),(1709,1153051262549860528),(1710,1044941228771451043),(1713,31435797894589808457883654),(1714,14765744324),(1715,16711999713),(1716,486445391383273513),(1717,9445795937860856701104),(1719,348491019114991808151419662332848987627561),(1720,633901772789241148365995319316),(1722,136904298971296),(1723,1153060607593504956),(1725,140752992198832),(1726,1026913082138239000),(1727,9445872513898667016349),(1728,1139531664957227170),(1729,32989308690452),(1730,1153051262549614759),(1732,9445795942808659026095),(1733,571992890830938144),(1737,65894242622850078675615876),(1738,9445872497402972487837),(1739,1153049061848645807),(1740,1121498023382663192),(1742,262469283111634195767028449286),(1743,16980336836),(1744,123709689569413),(1745,1076416942568824873),(1746,16980582631),(1747,1026887242540720158),(1748,1035953269896061033),(1750,1035953266741813272),(1751,8043708269819782529054),(1752,124809201172684),(1753,1153060608063275196),(1754,1117015860943970329),(1755,8302034753246746378385),(1756,307042075775556673538286297134),(1757,1139547611433074913),(1759,16979828883),(1760,572024230267854903),(1762,14765301893),(1763,4685864838129934131225),(1764,463901001746030614),(1766,6641530497904686104641),(1767,586853704731351957705168593062),(1768,1107986675685154966),(1769,103913848496181),(1770,1139547059999326328),(1771,4464598510126361813012),(1772,8117414157133615865989),(1773,15504023716),(1775,626472017155227952436745765020),(1776,123153423196184),(1777,1139548711078707320),(1778,9150292207624044707960),(1779,4685864843627626668057),(1780,589316889502392268510893105294),(1781,139102315061269),(1782,3800421122591875735577),(1784,139650796011693),(1785,936844939492425863),(1786,1008892084880941089),(1787,1153049061714428077),(1789,1139532215585701912),(1790,17114800357),(1791,2150170653798176453410861072367660),(1792,1153060607593316540),(1794,123708817023136),(1795,125352446558295),(1796,1139516820946182196),(1797,123153423269975),(1798,136354475016279),(1799,127557241979016),(1801,123709890871459),(1802,101166882300067),(1804,1008926177124458592),(1806,136904298733737),(1807,562979092895604761),(1808,571987392802840598),(1811,8486529200182671515712),(1812,14765432979),(1813,65894242622850079749456006),(1814,75264155684695099590377606),(1815,123709152592029),(1818,55315034761450421757214855),(1819,4612140932571314167849),(1820,120410617389204),(1821,887265758219247657),(1822,8560320673483221794948),(1823,9445877007603427811493),(1824,1135030266232430748),(1825,1044954973471834245),(1826,140754200477865),(1827,14094213253),(1828,14429757573),(1829,136904567292102),(1830,1139536612759552162),(1831,74357276821027540949966995),(1834,17181909203),(1835,9408839394919600980130),(1837,74356981655105213906043030),(1838,16980582646),(1839,16980582583),(1840,16980582584),(1842,968375087236694163),(1843,127008022913159),(1844,671053938342150152),(1849,136904097587398),(1850,633895425486290574619592925254),(1851,2576140873485791746590639498035231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728058 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e20bcce470341 0x1eaa016c3e3005a 0x98e46281a189c2 0xba60e7842b1cca) (w 0x98a183c0ff04c5 0x11cc174830714c2 0x21424c86590c76 0x174c0bc823d005a)) (q (w 0x289c68682270712 0xb63398669070a 0x1974042c49902d5 0xe247268a55005a) (w 0x7c36c8385144e 0x343430986df0a52 0x396c131402d8e3a 0x89c00f802d05aa))) (q (q (w 0x19cc3348385144e 0x343430986d90d66 0x4a415380770e3a 0x280c68b816a805b) (w 0x12644e581c10812 0x17b45948ad11a96 0x289c309802d05de 0xe1438e80771a1a)) (q (w 0x13843ce402d8712 0xb2113c82102f3 0x1dc1c4822713fe 0x1e7c6b487ae805b) (w 0xc1e27d8d8085d3 0x53c1df82890f01 0x9c21542898282 0x344c20a8a7f0693)))) (q (q (q (w 0x12e46cf8aeb150e 0x159423d84a31a02 0x328429e83d70512 0x13843cf87990f5e) (w 0xb421c8129060e 0x1962144c7cb0e3a 0x11cc35a86cf144e 0xfcc16884cf0cfa)) (q (w 0x36044c28481196e 0xb46348871d0946 0xb4414484e10f61 0x1f2c23a869106c6) (w 0xc0438e802d0872 0x11d4348836305a2 0x1f2c38e802d0872 0xb4618088e08513))) (q (q (w 0x682183c01f1191 0x7c462434f803e 0xa241a7c34f06c7 0x10f4649428980ee) (w 0x14a405e8118870b 0xcf208cc4ed1376 0x231c29486d90616 0x1ed46c081191092)) (q (w 0x5b438e84390f96 0x128410d4119854e 0x1ea208cc71d0232 0x3c00c8b9d09c2) (w 0x28bc3e28c8d045e 0x1a3c08c86710d66 0x4a403b82890ba6 0x25a08cc71d005a))))) (q (q (q (q (w 0x196c173804f0932 0x71c6bd867904be 0x174c3478bef0c5a 0x231c1858dd6812f) (w 0x32da12fc2a71092 0x261404886331bd2 0xa2634884e10946 0xa24174c2e90f61)) (q (w 0x7c13b802d04be 0x34046fd425f8252 0x13844c242898f56 0x180432c86330512) (w 0x12645df801f04be 0x10e413b80970776 0x5aa12fc71d005a 0x218c03b825f0a52))) (q (q (w 0x1f2c01681190426 0x2a1c403882484bf 0x377c4cc8c7915d6 0x7c46286910946) (w 0x4a4153807709c2 0x46413b809708ea 0x1b7c30887cb005a 0x2092144c71d04be)) (q (w 0x128c63c8dbf15d6 0xba4144834f09c2 0x25c12f86df0c02 0x10e43e5811904ee) (w 0xb438e812900ee 0x97e27088d48233 0x1f440c180d1055d 0xc7412f84e11096)))) (q (q (q (w 0x1c7404b425f86aa 0x27fc174809784ee 0x1dcc0d781d88513 0x1cfc21e82911ac6) (w 0x1ebc3d881831162 0x231a0eccda90f3e 0x76414442af803e 0x1afc03b825f012e)) (q (w 0x27fc11f831d005a 0x3a04bc1290232 0x117c07e83d50a26 0x19ac33c82e7069e) (w 0x365c55684331b0a 0x25c2ef860b13aa 0x1c7409482a700ee 0x27fc13b8353005a))) (q (q (w 0x251c656402d8232 0x8c40dc8a9917da 0xb417785ed1652 0x4641aa89ff04ee) (w 0x89c38e8129054e 0x13ec640402d80ee 0x46628182b2812f 0x76610387510705)) (q (w 0x129433e828d0551 0x166c1f3817f0042 0xcbc101863f0c56 0x1c54390888910fa) (w 0xbe417d803510ea 0x20342e685810d02 0x222a010caa719c6 0x80c30f87090dc6)))))) (q (q (q (q (q (w 0x338c2e6858110fa 0x338c390888910f6 0x338c38a8021111a 0x338c31f8c948043) (w 0x89e2e685810406 0x2a9a118c2d709a9 0x19fc46f423f85e2 0x1604189843284bf)) (q (w 0xa260cc80351126 0x1a9c144860f1929 0x97c2c086c111c2 0x359c11f85cd1b4a) (w 0x8457682270042 0x223c06385768043 0x1e92113c183166a 0x13ec71b423f85e2))) (q (q (w 0xe44557428994c6 0xace03180348553 0x256a174c11d025d 0x191c63142f18cee) (w 0x17445828229171a 0x1fca185c87d1042 0x30742f388e115f6 0x17443408c091cba)) (q (w 0x224a185c30b118a 0xc2e185831383e6 0xcf62908511001d 0xc2a1a7c9c5026d) (w 0xc2e2e8868119d6 0x2bc21a9c0630f45 0xbf21c1c481091a 0x353c0f5884106a6)))) (q (q (q (w 0x318c29983db15e2 0x7cc18580210706 0x21ec34085d10d42 0x27d45e580348043) (w 0x8427487e9181a 0x7cc43a830b043a 0x21ec679888b0d4e 0x8426e87a28043)) (q (w 0x191c2dc40218616 0xbf403581c30836 0x1d8c32b435387fa 0x846d288888707) (w 0x1a0416782308043 0x16e2118c0210616 0x318a167c62b07fe 0x2da4323877b07be))) (q (q (w 0x12a41018315191a 0xc2c2e886810cee 0xfe453f8ccf0e46 0x8c42dc43898042) (w 0x1dec34c8647129a 0xfe453f838915d6 0x333c39180210ba2 0xe2626e88908463)) (q (w 0x333c391830b0462 0x8c411f894e8463 0x1a0452742318042 0x20c211fc0210ba2) (w 0xfe47338d3b0452 0xbcc667830b097e 0x8434085d10d42 0x234460687f08043))))) (q (q (q (q (w 0x8c466787150616 0x86010823f006a 0x8601084dd0615 0x1ee41efcc0d0f31) (w 0xc2c11f80350042 0x861188ccf0e2a 0x333c38483010615 0x60c70f40218042)) (q (w 0x8fe323841a8463 0xb145398e2d0096 0x2eaa185c5810042 0xbf2219c3db088a) (w 0x8e430e443783e6 0x110626e80628873 0x115e14f80db0581 0x117e25e80e305f9))) (q (q (w 0x333a168cd6705a1 0xbec09144638e46 0x125e67982d088f7 0xfa60078a4b07d1) (w 0x106a250c32f13a5 0x10642dc84ed8886 0x33cc2c182d089df 0x144659b87988a07)) (q (w 0x25741978cf305a2 0xbe401a81d30d2a 0x15de6d287b88ab3 0x359c3d645598ab2) (w 0x15664a785590b03 0x187c1b68cdb099d 0x8434083f90b72 0x39c0d28bf88b0f)))) (q (q (q (w 0x7522c9c3cd140a 0x1faa0eac32f051e 0x369444f85811232 0x7cc0108cf305a2) (w 0x17362528e388b5f 0x842d785030b01 0xdb40ea45038f56 0xdb455e82d08bcf)) (q (w 0x16bc2c0802106ca 0x54467446078ba2 0x39c145462786d6 0xf22145c4d50b72) (w 0xbc601082c505e2 0xa5c50783830d89 0x18ac1678489196e 0x3841bd85cd1a26))) (q (q (w 0x27d420587970f02 0x1a8425182d10d4e 0xb14340879f19e6 0x160435f80210ab2) (w 0x181c2e885030b5e 0x7543f242cf8b0a 0xcbc2c0839d02a2 0x16bc30382cf006a)) (q (w 0x1eba0eac0210ab2 0x842ac82c5111a 0x1f3a0eac1d50a06 0x7542bb42cf8a52) (w 0x175c18589ac83ab 0xe0e6d086988617 0x38aa1e4c0f316b1 0x102e245847f158a))))))) (q (q (q (q (q (q (w 0x122e12f84dd11a1 0x140e1fe8abb0831 0x175c2468647085d 0x15660078d92885f) (w 0xb0418e892f0915 0x122e0ea82d10052 0x1df43bd85830f99 0x122e16880210916)) (q (w 0x97c4498c9f0fa1 0x1564293848b0aef 0x1c24168842f083a 0x140c71683f51b4a) (w 0x128c25384b1095e 0xb1433d8677094a 0xbdc66787250042 0x13ec34085d70d42))) (q (q (w 0x209426e87cc885f 0x752257c12d0917 0x1c9468f84b189ba 0x24bc24b458183aa) (w 0x16be3e883350b0b 0x14542c0825f1126 0xf8424580190a26 0xfe41fe84af07b6)) (q (w 0x1a8417b81d507ea 0x24d427d86810bae 0x16bc12f44af885e 0x160627d85130a2a) (w 0x160400c8e5d1c81 0x175c35082f71126 0x16be09683db0d02 0x18ac22b81351855)))) (q (q (q (w 0x125c497831d0902 0x4b412f87250bae 0x6427d85af0a52 0x1a8417b88930b02) (w 0x4b41ed86810bae 0xdac239828a8b5f 0x87427487e50032 0x8403188431092)) (q (w 0x1a8417b872503aa 0xf841ed86810bae 0x309c42b428b825a 0x16bc26e828a8ba3) (w 0xa2e257842f03aa 0x13a42dc84ed1975 0xbc410e82970092 0xc2c03188490ede))) (q (q (w 0x24d4667872503aa 0x10bc25885d70d02 0xd46b3828b095e 0x13b624080148617) (w 0x353c00a45af888a 0x106c1ed804b0c0f 0x16042eb85af0826 0xa2c1858893104a)) (q (w 0xbdc2178935095e 0xd434085d70d42 0xdb43c2428b9ace 0x843c6870905a2) (w 0x212c2eb8c1303aa 0x359449a83cf07fa 0x20847148ccf094a 0x175c35082f71126))))) (q (q (q (q (w 0x13ba185c7250d02 0x181a217c04900a6 0x16ec33b84b507b6 0x12be2eb830b0d02) (w 0x12c20d89a709d9 0xc2e18585d7095e 0x38b441286771269 0x1c9401082c50616)) (q (w 0xf8c22f430b9c52 0x12be2e6801488bf 0x38a441283fd0615 0x175c35082f708be) (w 0x8416287250d02 0xadc6ed84408617 0x754421848112aa 0x175c35082f70e4a))) (q (q (w 0x110c2da44418d02 0x12dc25e8677094a 0x75425880628887 0x14bc4ef82d089db) (w 0xbc410e8cf301ce 0x376c27684b11092 0x842208443056e 0x175c34086a10e4a)) (q (w 0x85610a84968883 0x18a221c0211092 0x7540108443042a 0x16e41c4861f0e4a) (w 0x106c024804b05e2 0x1c940ea84411c96 0x1a042eb86a105ee 0xf5471640638616)))) (q (q (q (w 0xbdc22f8e2900c6 0x1c9434085d70d42 0x122a031c021058a 0x117c03183f907fa) (w 0xbdc6b3828b1c52 0xb1434085d70d42 0xd439281d50042 0x38c6e28d3080c7)) (q (w 0x1744421428b96ce 0x224419a87ce85e3 0x110627e86c88617 0x2242221c0150ab1) (w 0x234422fc7cf16d6 0x15dc276c4dd0963 0x173425b84fb09df 0xb442318da503aa))) (q (q (w 0x5545ba44fd99e6 0x97c2acc8930fa2 0xfe427e80d909da 0x12b46d281d50042) (w 0x12b667982d108c6 0x131c2dd81eb047d 0xb1423182fd095a 0x333c03182a70042)) (q (w 0x8fe2eb86810d42 0x62256c0d90b99 0x15dc168423f847e 0x13ec32385ad0406) (w 0x107425284b51266 0x122c038800f07c6 0x333c6d283f907fa 0xb1423182fd047e)))))) (q (q (q (q (q (w 0x1a8403182a70042 0xff60ea85d70d02 0x70c0f58b23107d 0xbf41fe8d350b76) (w 0x84162823f08c6 0x1a043508063054e 0x8fe3408c8d0bae 0x16e420d81eb086d)) (q (w 0xa9c162847308d6 0x175c350802100c6 0xff634083f9099e 0xa5c2c381f30fd5) (w 0x31e467280b5079e 0x13a4168899918ca 0x133c1fe8db1183e 0x18c34083f912b6))) (q (q (w 0x5f42eb81d50042 0x7cc1a942978cee 0x1a043508021058a 0x18c1538ccf0bae) (w 0x13e405b83ce86a7 0x13ba05bc4b518f2 0x36940ea84fb0a2a 0x2f4c1c4857687fb)) (q (w 0xe266d281d50042 0x141c25885830f91 0x14bc25683890ab2 0x12d463c80b7079e) (w 0x75401084fd07fa 0xd4c0f984971b4a 0x19dc0be86711b62 0x310205bc23f052e)))) (q (q (q (w 0xbf41fa8d4f0902 0xa9c01082c503e6 0x175c34086a100c6 0xf3424b40b7816e) (w 0x3cc0f9889f02fb 0x8fc14b80b711a2 0x369403181d50042 0xfe42768496816f)) (q (w 0x8fe25a84330a4e 0xf6c6d2825f03aa 0x187c10a4297816e 0x19dc251820311a2) (w 0x97c2eb8021052e 0x1a8210acda5113e 0x1a0410a829785fa 0x18c1538021058a))) (q (q (w 0x2c0210ac1f30bae 0xb421a9ca3b03d6 0x36405c84ed0dda 0x1c424584a706f6) (w 0x80c6678da503aa 0x253c1a983db0a06 0x1a042eb80b703e6 0x2dc2eb83db13b6)) (q (w 0x7541ed823e8173 0x19dc0f980b71b4a 0x5f401040b98172 0x2314079889300c6) (w 0x118c01081d50172 0x5f41a9812282fb 0x13ec2c24123816e 0x224c19783db096a))))) (q (q (q (q (w 0x2e4091867708f6 0x2de0318215016e 0x841628681052d 0x2dc2eb8063054e) (w 0x1b1a010cd6703e6 0x17bc63e40638676 0x2e617c8034816f 0x30cc58a807302d1)) (q (w 0x1b6c4bb812710be 0x19a4336851b096e 0x17ac0108a5f0d36 0x31ba091c72112d6) (w 0x49e12882090c3a 0x196c4e081f51961 0x49c31d417d892a 0x346403588bf02fa))) (q (q (w 0x31443368c3308de 0x2c24091869b160a 0x1c842f580b70042 0x2dd43cb412383e6) (w 0x15cc28d851d0cfe 0xee424a81411b32 0x48c3d287211aea 0x49e05b87bb1c3a)) (q (w 0x2d2a0bec5ef1961 0x2514286851b10b6 0x17bc3908495162a 0x48c0be83db07c2) (w 0x36c587417d816e 0x14744b641d585f2 0x3cc00188d283eb 0x1f7c068810901ce)))) (q (q (q (w 0xbc0ea803503ea 0x1ac3ca877f02b6 0x5f402c807100e6 0x387445081270246) (w 0xbcc1dc417d816e 0x2de05b817d1116 0x102a0bec36d19d1 0x24ec633841d094e)) (q (w 0x33043e441d587c2 0x147401a8dcd10ea 0x1c844a2896b09f6 0x260405b81271c3a) (w 0x1c5c30440b78246 0x48c2af80b704be 0x48e0a78564816f 0x12341ee82a517e1))) (q (q (w 0x80e0b18be0824f 0x303a10ac5291901 0x21ac25b423f8a96 0xd214bc6b30a26) (w 0xbdc01a42a5869a 0xbde244834285a3 0x301a17cc3110d79 0x1a0c186431199b2)) (q (w 0x245c23889f08687 0x1e7a1a6c6890aae 0x79437c435389c2 0x7cc1a9885483cb) (w 0x19643528a1e8713 0x2cc401a43b98dea 0xff633984b8879b 0x1a244a2830d0e69)))))))) (q (q (q (q (q (q (q (w 0x137c424430d8aa2 0x1c4c3cf830d0817 0x215442c83891096 0x2a4c3f2430d83e6) (w 0x21041868849186a 0x10ce0f9885500ee 0x257c4cd8bd510ad 0x1dc420830d06fe)) (q (w 0x1c9c3f281f310aa 0x10dc11f8944886f 0x8fe21987270e6a 0x11e408680890275) (w 0x187c31186030c0a 0x213c42b8af7075a 0x26d410e851b109a 0x1f941bf8851108a))) (q (q (w 0x1dc420830d092a 0x153c22c81f310aa 0x39c51e84fb0282 0x2a840b287c309ae) (w 0x2262198727047e 0x22604483891095 0x142a09dc3531095 0x174c572423f8a86)) (q (w 0xe2622c83f086a7 0x3843e182f1027d 0xdfc35f817d006a 0x1e7a09fc79f072e) (w 0xd209fc13f0292 0x22442143ad98be 0x1c2c1e3413f827e 0x10ce09f83c790b2)))) (q (q (q (w 0x1a242a8835118b9 0x33a442480350946 0x524219885509be 0xc34421836b10b2) (w 0xd2219c79f027e 0xbc4197843781c2 0x5441ce88430d7e 0x210c1b584331096)) (q (w 0x1bda09fc13f061a 0x2b820a8c63119ae 0xdcc5e742f18d06 0x215c17888590fca) (w 0x294a178c1f31086 0xa7c01a430d8a0e 0x10ce197892e853f 0xbc442484dd0f3d))) (q (q (w 0x386070834e88c7 0xd3e1968a5b13e9 0x2eba237c01f11f5 0x34410f447b8e3a) (w 0xcd45b4421f82aa 0xd2245ccef16e2 0x62c01a435786ae 0xaee15d80348317)) (q (w 0xd215fc2bf0069 0xb9401a4197832e 0xaf615e803485cb 0xd2176c2ed0069) (w 0xd2c01a433f867e 0xb0616080348697 0xd2161c2c30069 0xa9c0724497921a))))) (q (q (q (q (w 0x37606e803481cb 0xd206bc0d70069 0xad401a40db81b6 0x38e0718034856b) (w 0xd215bc2b70069 0x64401a42f585ea 0x12b649880348323 0xd2175c2eb0069)) (q (w 0xa7401a429b8536 0xd161a28034853b 0xc120cdc19b0069 0xa9c17e4305854e) (w 0xbfe15382fe85fb 0x68a0cec2a70339 0xae401a41a3854e 0xd6e1ad80348573))) (q (q (w 0xd21acc3590069 0x28b401a44b1943a 0x13b64e28034898f 0xd2277ca210069) (w 0x2b9c01a44fd95a6 0x150e55a80348a07 0xd22acca2b0069 0x283401a4347868e)) (q (w 0x15de1538af28acb 0xd22c0cb550069 0x2e3c01a4585970e 0x16b635580348b0f) (w 0xd22d7c9350069 0x289401a45b59292 0x16ee5fe80348b73 0xd22e8cc010069)))) (q (q (q (w 0x1dc401a45d78eca 0x181e5de80348bdf 0xd2304c7e10069 0x265401a462b98f6) (w 0x18fe1538cae8c67 0xd2340c7930069 0x26a401a46a9930e 0x1b0640780348d57)) (q (w 0xd2363c99f0069 0xec01a46cd963a 0x7360e680348077 0xd20dec1bd0069) (w 0x2d4401a46cf99e2 0x1b8e4c980348db3 0xd2376c9710069 0xf9401a470b97ea))) (q (q (w 0x1c5e4ee803487cb 0x290a1f5c2a707d5 0xa9c1af4725854e 0x1cfe1538dce86bf) (w 0x14aa3a0c94b0069 0x2d3401a452b854e 0x1d4e41980348ea3 0x251a0b6c2a702d9)) (q (w 0x38a401a4763854e 0x1dbe62780348ecb 0xd2380c7010069 0x4b401a47719c6a) (w 0x1dce4c58034825b 0x173a134c2690069 0x167401a45cf854e 0x1bc615386f08b3b)))))) (q (q (q (q (q (w 0x217a236c46d0069 0x66401a4785854e 0xef61de80348333 0xd23c9cbeb0069) (w 0xa9c29147959392 0x1ed61538bfe8a47 0xd23e1ca4f0069 0x115c01a47c59886)) (q (w 0x64e0c9803488af 0xd2153c2a71c79 0x2d4c01a428b8516 0xd607080348fc3) (w 0xaaa070c5cb1191 0x2a6c59d45cb849e 0xc26389830902ca 0x1c4e00a800f1b5d))) (q (q (w 0x1b2c0bf831d0581 0x1d0637187408d97 0x2172407cc811bc9 0x33943d7482787c6) (w 0x1544670482b8fea 0x320406c84249063 0x20fe25189609067 0x1f6a422c0771205)) (q (w 0x2bac03b88bb10e2 0x2112426ca310946 0x298a422c1b71462 0x65465888550b82) (w 0x1a0419d812511ce 0x12f40138845109a 0x2bac03b88bb07c6 0x77a0caca310946)))) (q (q (q (w 0x6560ca8017107e 0x24143fe81050f6d 0x5c61081de907f 0x21362518c78908b) (w 0x2c44297817b1721 0x5ee0a48373121e 0x1c6c622810f079d 0x1dfc3d4817b0efa)) (q (w 0x21343f7877b1062 0x6542518aeb0d22 0x3162087cc21108a 0x33943dc417b9806) (w 0x5c4358018832b 0x1d8c07284d709a2 0x3084251866918f2 0x8dc01882ba9063))) (q (q (w 0x13c181864f0152 0x19bc2688b151826 0x12545d683fb14fa 0xdfc57b40318e4e) (w 0x8cc05f84d4846f 0x2fe2278bad0202 0x45c21a854b09f1 0x19a408083cf09ae)) (q (w 0x2b2400a4117817e 0x5a2119c3fb09ae 0x25142ba87270062 0x31e4610810f092a) (w 0x8cc26684a3096a 0x31e425a80e5022e 0x43c25180bf0d06 0x20c465440319842))))) (q (q (q (q (w 0x2d426b80190a96 0xc461080110eca 0x13e45d880148063 0x15d420d81210c86) (w 0x1240278495128a 0x128c1fd8233099a 0x45e33480311842 0x2f3440282611c29)) (q (w 0xbfc3bd882d0fde 0xf3c3bf8989051e 0x45c3d48775102a 0x128c3418689096a) (w 0x3204063810f024a 0x2fc01880d9075a 0x43c251803101b2 0xc625184b71842))) (q (q (w 0x32d419385f10595 0xab40c3818913a6 0x33943de40bf851e 0x2fe05f80d10fbe) (w 0x2fc3cc8e210f75 0x1ffc0ca8906817f 0x20ac47540bf817e 0xcec52940bf817e)) (q (w 0x222408bc0d1021f 0x26c05f87c70f46 0x48667287fc817f 0x2fc3db8887120a) (w 0x6561f88b56817f 0x3132119c6cb0b1d 0x33d217fc2950d4e 0x6c408687390a82)))) (q (q (q (w 0xb2451b8665052a 0x26c11986050c06 0xf5c05f8b3d08b2 0x153c25180e70972) (w 0x23dc27d80b1150e 0x15fc28e87db0f6e 0x1a9c05a8adb11ce 0x1ff41bf851b1206)) (q (w 0x221c645890509ae 0x77c28680190686 0x43600b80310a32 0x8ce39382851879) (w 0x1faa266c92f0f71 0x1e246c58d1d046e 0x242c45044cd899a 0x187c26688010fbe))) (q (q (w 0x2b5c2bd809508f2 0xc7421c823302d2 0x4458a8073095a 0x12e41eb80bf167a) (w 0x11fc2a784a301ce 0x2c454383431916 0x2d456d84fb0a3a 0x77c286801909ae)) (q (w 0xc428d8519002e 0x321c3df87f4812b 0xebc22b817f005e 0x22439381ad0af6) (w 0x2fc04a85ad0606 0x128c07384b907ae 0xd0c645847f0a9e 0x1474058801703be))))))) (q (q (q (q (q (q (w 0x135c05a8adb09f6 0x146c28c850d0032 0x5fc5a240898062 0x12b61eb8457012b) (w 0x15ec1d782330edd 0x286425644cd8e4e 0x21fc59388890d4e 0x2fc08680891116)) (q (w 0x2c428e851b09f6 0x29e4645834303be 0x12e41eb8adb01ce 0x6426b80b5002e) (w 0x128c01885190a1a 0x2fe10288f28113 0x4364798aff125d 0x2d3c57b82351709))) (q (q (w 0x225c39382f5033e 0x2fc3158457021a 0x1fdc3d8837f1996 0x22447988f51102) (w 0x2c28e851b09f6 0x11fc64581df0022 0x5c25c8adb14f2 0x143400c84d7016a)) (q (w 0x22625180310a32 0x12cc20a8a7d0691 0x23a411b87f4817f 0x11e41bf83b6821b) (w 0xf8c40c804f0fee 0x220441480bf0972 0xc428d88f311ea 0x135c64584950112)))) (q (q (q (w 0x1a441f9854f14f2 0x1f920efc4a3089e 0x81657b837f0f36 0x434102879b10ad) (w 0xe046ce8b38821b 0x1a9c57b8a9d06f2 0x1fa444488410afe 0x434158887f0f8e)) (q (w 0xb042668302821b 0xbc42c8dc90ede 0x215211bc4951116 0x43444387fd06ea) (w 0x8143dc410d846e 0x4343d787a30f76 0x2c5420d84790c7a 0xe4024804f017e))) (q (q (w 0x12fc08080130012 0xc428e851b09f6 0x116469f84950112 0x135c07389b51916) (w 0x1a4433783f30a9e 0x2fe0ef84a3089e 0x187c5d8804f0201 0x153c26b8089017e)) (q (w 0x128c227869107e6 0x6b451b8712817f 0x122c0498af11a26 0x17b435387350d92) (w 0xf3c30b84131696 0x384c0078b7107a2 0x125405f8597002a 0x143428c851d0112))))) (q (q (q (q (w 0x128c01884fb0a36 0x243c280876a8063 0x24ba044c92f15ee 0x22619a80890a12) (w 0x1a2435b85550de9 0x2fe10c84ce8127 0x1faa080c31d1a49 0xc443d410d836e)) (q (w 0x1ffc3f9810d03bf 0x227c03b88de821b 0xdf4086801f1112 0x4da086c3710702) (w 0x604442420585d2 0x18342ef85988303 0x2cdc3f8421987ba 0x67211bccc711a6))) (q (q (w 0x166425c8033046a 0xba6335866d1aae 0xcbc19682cf11a1 0x1b4452988d0859f) (w 0x13ec1f085e30b42 0x1a6c06381e7059e 0xf8429182cf05d2 0xa46a941e78bc6)) (q (w 0x79c153883d0012 0x79e1f085e30042 0x5424083f71c95 0x66c2cc87cd08a2) (w 0x20f425e8677094a 0xf8409685e31946 0x2344185892e8337 0x166425a86d109f6)))) (q (q (q (w 0x1a8c335866d12fa 0xf842f183970d42 0x26921a1c19b086e 0x12d436888d10616) (w 0x355c2d086770d36 0xbb415b887b13da 0x1f3c3d581550686 0x178c1cb819b086e)) (q (w 0x305c448419b87c2 0x13ec36888d103e6 0x19dc34d8601096a 0x178c4f68d570b42) (w 0x111435d434387c2 0x354c20e84190de2 0x79c350802103e2 0xd0c1f081f31122))) (q (q (w 0x10643d0859883cf 0x12d40f88677083a 0xd0c0f385231aca 0x22440cd83e10d42) (w 0xcbc14441e783e6 0x1c4413b83ba8687 0xede2ef8e428693 0x233a1eec1f31121)) (q (w 0x3842fd43f783e6 0x38642486950b8e 0x1c041dd818b070d 0xa1438882f510e6) (w 0x25e41c28b44889f 0xe162bf85c30b16 0x27c04e815300f1 0x2f1c20f845b08ca)))))) (q (q (q (q (q (w 0x1d3439b876104da 0x2c4397872b0e66 0x1cc035878b0f9a 0x6240fd805900e2) (w 0x113c1c2817f030e 0x6940d881b30bda 0x170c2bf8175127a 0x1eac43d88a3103a)) (q (w 0x187c448828503a6 0x1e631488c90c62 0x1f3c0b284e11189 0xefc55c88d1197a) (w 0x1eac38888651436 0x86a04ec87b051e 0x27417a8aa903a2 0x18a43188079118e))) (q (q (w 0x1e64488285103a 0x1eac2708cf71189 0x2244388828500f2 0x1640a18e6880f3) (w 0x10543f883c91972 0x5cc37d83ed1676 0x32d43e783d710de 0x231c4648309035a)) (q (w 0x13842ef85d3118a 0x1c4432d86590c02 0x27642487ab10f6 0x1eac27084951189) (w 0x291c3eb88c8813f 0x2c6424887b103a 0x1eac058809f0139 0x6b41e48bc8813b)))) (q (q (q (w 0x18a431888c901c2 0x1e4424809d0c3e 0x1e63d5889110f6 0x1e4448807704c5) (w 0x1fc203cc89107ee 0x2c6462809d9a6e 0x38643d8ce50fe1 0xc320a9c4450a59)) (q (w 0x13fc28241738676 0x7462418b5c8313 0x221a136c1731205 0x182c1f3430993a6) (w 0x1eaa186c52d1b62 0x136c3e788d10b62 0xe1470588c4870b 0xefe26e88ce870b))) (q (q (w 0xe141f3c7b711ba 0x27b432581f112a2 0xf8424a85df12ae 0x331c497830087ef) (w 0x1ee43db87970676 0x79c467430189ba 0x107e49788e083cf 0x237c3e88cc70676)) (q (w 0x177c0f3830111ba 0xfdc3358385092a 0x9c03a876309a2 0x129427485131946) (w 0x125424c8481061a 0xf8420c8413088a 0x1f1a180c4fb0bbe 0x1a3c4bc888902e6))))) (q (q (q (q (w 0x328c063817718ee 0x5fc29684a509d6 0x39042018ddb11fa 0x157c18084bf003e) (w 0xe16270879682ef 0xc320b9c0c702e5 0x177c1f08d011b3e 0x5cc52283f7936a)) (q (w 0x6842af8adb070a 0x146c1b1417382ee 0x6860bf8e1e82ef 0x1eb472084031bb6) (w 0x5dc18088df0fa2 0x1c9c58f438582e6 0x1f3c08788d0889f 0x9c03a410f849e))) (q (q (w 0x15ec3da81671946 0x177c1f08c33089e 0x93e39388bf092a 0x28e2bd80a30cb5) (w 0x5dc27d84df021d 0x1ed4651410f82e6 0x113e1f08071004e 0x1d541278d150f49)) (q (w 0x13d400c87b9018e 0x146422783d1021e 0x5dc1c288bf1276 0xc042ef83e116da) (w 0x1804031410f82e6 0x19ac47085990d4e 0x128c1f08a61125a 0x7b40ce40638062)))) (q (q (q (w 0x14b40d08bf083db 0x1d8c03181a189d2 0x237c56d85df089e 0xc43d687d107ee) (w 0x18a127c173021e 0x2382031cadb016a 0x19043258093074e 0x10c401985a10c02)) (q (w 0x10740a984e900c6 0xfdc46f87d1049e 0x5cc0878adb0062 0x18e2ef83e116da) (w 0x23743ed89d11209 0x2c14049810f9206 0x10742d086410c96 0xf840138033076e))) (q (q (w 0x5ce0188adb0bbe 0x1d8c322892d021d 0xc456d8b6d02e6 0xfdc0d0410f8946) (w 0x49c0ce41738062 0x177c66386a110da 0x5cc3ed412797e2 0xa409387b71206)) (q (w 0x14b40a98bf1083a 0xfdc08784e90992 0x177c1f0803107f2 0x1eda087c0630602) (w 0x240c0bf87db1c3e 0x7b432b412780c6 0xcc2388d53026a 0x182c6ea83eb1186))))))))) (q (q (q (q (q (q (q (q (w 0xf840938d9f195a 0x233c3db83010bbe 0x294a093c10f00c6 0x240c19d80d109f6) (w 0x1edc3ed81271166 0x3022031c06307c2 0xf8405b872105d2 0x1c5432941278bbe)) (q (w 0x11c40938e410c16 0x846a984030812 0xf84180810f00c6 0x22fc29640638bbe) (w 0xa9c33b806b0432 0x1e143788ca3195a 0x177c1f080630012 0x129c52680e480c7))) (q (q (w 0x18c25a84bd0cee 0x52031c5df07c2 0xf4c10c806b1a0e 0x25b433b84a50c7e) (w 0xf845b684b503d2 0x105a087c0630bbe 0x110c31f83d30902 0x177c1f08b6d094e)) (q (w 0x5424085b2824f 0x5ce27088ba826b 0x192c03a81f11282 0x104c4f685990932) (w 0x1ea41ea88250832 0x49c65180d907a2 0x145409a851d16da 0x177c031810f0a4e)))) (q (q (q (w 0x113c1db412787c2 0x18c0878515024e 0x10aa031c5df07c2 0x19dc221813507ca) (w 0x10dc4f08ca30b9a 0x18c09685df16da 0x1254186410f87c2 0x10ac1e98413096a)) (q (w 0x177c5b683d1084a 0x43c1f08063025a 0x4d42468428821f 0xf9433b85ae824f) (w 0xf84093810e826b 0x43e2ef8063026a 0x27a0cecde10f55 0x6760ce809f89be))) (q (q (w 0x6860f38db50f6d 0x79e52083c910f5 0x10a449d819d0341 0x4d4218866b06a2) (w 0x13a40968b6d0bbe 0x12941f08063096a 0xadc2d041a1821e 0x68434d86a10c96)) (q (w 0x4d421884290cd6 0x1294651812d16da 0xf842ef8063021e 0xfec53e84188343) (w 0x7a40ce83e683d3 0x166415b864b1282 0x13a421481a113da 0x12942188ca3096a))))) (q (q (q (q (w 0x4b409a810f1276 0x177c1f08b6d00c6 0x129c252844280c7 0x4d602a8b0a821f) (w 0xd1a0cec9af0ded 0x7420d0c6d31b12 0x3cc08441d180d2 0x1e7c018840a83db)) (q (w 0x93e3878c988433 0x4ea153c53d0d5d 0x23b442a413b8432 0xc442542198276) (w 0x4ec42a821905e2 0x215439089448433 0x1a1460442e98276 0x215c57d83c685e3))) (q (q (w 0x210c3f282e90a36 0x212409d885503e6 0x137442442e98432 0x212c3cf82198432) (w 0xad408342e985d2 0x19a433683018db6 0x34bc28d8e5d05fa 0x1c540f982191096)) (q (w 0x1a143cf813b10aa 0x86609d88551cba 0x14bc42c8693121d 0x21540f9884305d2) (w 0xc3610c88570276 0x1f94607813f1971 0x210418685530a9a 0x118c425885705d2)))) (q (q (q (w 0xbc409d88550432 0x212c390813b10aa 0x4ec42a821908c6 0x4fe34287c28277) (w 0x360a022c0450369 0x37409b41b5863e 0x1d6c5e3421980f6 0x2f6437282070cbe)) (q (w 0x2e04120836885d3 0xc365e0859a8483 0x234c00f81f31209 0xc441e9431f8062) (w 0x34643c2866d094e 0x18e4490830f1972 0x16d42b589ff105e 0x20d428d89b918c2))) (q (q (w 0xc3e0f986b10e3e 0xc3c00f839700f1 0x1eda187c031063e 0xc43d5801f03e6) (w 0x233c47c87fc8623 0x1a7c3528031061e 0x1c7c31986bf0cd2 0x247c3f843698a36)) (q (w 0x2fcc590852f03ce 0xc3c1628369003e 0x18cc35980310622 0x146c28f8e0107b6) (w 0x11cc64b43698e3e 0xe1628d871f1642 0x1cfa1d3c93b0a55 0x5c1d789ff04ae)))))) (q (q (q (q (q (w 0x1acc25b80e50db6 0x325c2ae810f104e 0x257c2f68233050a 0x251424a898912ee) (w 0x1b8438f8385074e 0xda428d8031061e 0xfac6e488f0870b 0x7cc07081e7003e)) (q (w 0xc4188830f058a 0x3861c2813b06d2 0x1ea20f3c7331745 0xb7a187c49d01fa) (w 0xc4614d868b0dc6 0x1e941b4cafb0f31 0x7c3dd87b9070b 0xebe0318dac874f))) (q (q (w 0xbac36c86cd061d 0xebc0cc8d7d061f 0xa6c18743af8536 0xede0138a66861f) (w 0xe2c0168c470f6d 0xf265e787ac878f 0xf463dc86fd0f75 0xf443d580310791)) (q (w 0x1e641e387b906ca 0x29821e3c38b0f76 0xaf4348852f05aa 0xe9c21b87ab121e) (w 0xcd419787970536 0x1e941b286c9063a 0xf2635386e1078e 0x4643d583ad0f59)))) (q (q (q (w 0xcbc1918797074e 0x1b843d287a7066a 0x5141d380888233 0x77421f85610a16) (w 0xf242728119073a 0x243c57b88bd0c42 0x1e941b287b30f4e 0x22635386e1078e)) (q (w 0xc3c2c289d70275 0x1eac21b8b810492 0xccc1d387970ef2 0x1b9c18e83350646) (w 0x243c57b862508ce 0x1e9434a87b30f4e 0x4663d886a70dc2 0x1b9c1d383af0f55))) (q (q (w 0xd943d380890232 0x22637083c70f4a 0xee208cca490d91 0x15e4187c55309f6) (w 0x2bc023809908ee 0x126c387807d14a2 0x53413087ad0f02 0xe741cd8141131a)) (q (w 0xe6e3cc8d290f2e 0x26423b830f026d 0x294405780470d9e 0x1f424d81630e1e) (w 0x173454340478f2e 0xb5462c843713c2 0x1eb426d85b90f56 0x34a43cb8781008e))))) (q (q (q (q (w 0xcbc14d831d0f32 0xe443ce89af0736 0xd9404487bb0d16 0x16e2023c3c70f4a) (w 0x1e5c1c8879d05d6 0x1c6402340af8536 0x2bc09d8ca70f02 0xd94694839b065e)) (q (w 0xe4434583c70f4a 0x1e643ce89af071e 0x185a023c0890f76 0xad436d408987f2) (w 0x19a433681070a36 0x23242ca8b090d36 0xdb42f487150042 0x36ea057c0e11122))) (q (q (w 0x2be2f480af12fa 0x2bc09bc0b70275 0x21ec3428dba815f 0xbf2057c5e9015e) (w 0x58e34d86a30d0a 0x1c541cb81d30bd2 0x1eac0cd82b2861f 0x66e18780af118a)) (q (w 0x2e414782cf0b95 0x14a4586887b1a8e 0x8da167c19b0276 0x1c5433486db063a) (w 0x391416780af118a 0xf740cd813b0e2a 0x3840db887a815f 0x211c59d8ce08337)))) (q (q (q (w 0xdb45dc42378a36 0xc1a167c19b1122 0xf5c5f98cb5191a 0x380430086690d66) (w 0xb3c5fd8db30db6 0x231c4bb895f0282 0x8dc469871b0a36 0x234a11bc06310f6)) (q (w 0x80409d407980f2 0x1c9c13b83c28403 0xc3e38e87c4859f 0xaf218dc29d0635) (w 0x4644e9439b8cea 0x144c25981268233 0x7f60fe813a824f 0x521d7cc7f11bd))) (q (q (w 0x4ea1dcc5250a26 0x19c464743c3939a 0x2e741e4c55712ce 0x2c6456185d5088e) (w 0x1c440498821148e 0x1b142df43d18c52 0xe341c5867109b2 0xffc3f38c8f1236)) (q (w 0x1c4434386290aae 0xf940888b9c87cb 0x1c4431483d10126 0x8470643d19042) (w 0x23521e8c3d1118a 0x18c4b743e580c6 0x15fc29d819487cf 0x340414b8a86832b))))))) (q (q (q (q (q (q (w 0x1b6a14bc3fb0946 0x1de21f5cdd51bc6 0x28d46e083f788ce 0x6e427643ff8cc2) (w 0xbac14d88db05be 0x105e17689b68817 0x344c055c4930155 0x9542b3854d0aa6)) (q (w 0xb9c63481cf04ae 0xb8a212c68b0536 0x11c0e787b705da 0x1a2c14d84250722) (w 0x8ac59644258f2e 0x1f43db84c705da 0xa6c4d7804706ae 0xa04052422b8d16))) (q (q (w 0x27f400a40a580fa 0xc6c08a824f0936 0x13b40528a110436 0xb9c0258051038a) (w 0xa6c212822b0097 0x1463cb879d0d16 0xc5c0568487095d 0x94427b8768814b)) (q (w 0x4c448e8a130412 0x440508493006a 0x207a050c4370a3a 0x284053807f1426) (w 0x12428e8437014a 0x1e5c3ce804f809e 0x16240a6878100a2 0x1eb43cc81450dc2)))) (q (q (q (w 0x81203fc141131a 0x8341ab807d019e 0x29624d80a68143 0x1ec053c1f50f51) (w 0x29c3d640a5814a 0x2963d680a500de 0x1adc50880911a25 0x2042a887690123)) (q (w 0x2f6c3b4408194ea 0x1ea405e85310122 0x28405284770102 0x504028807f0d9e) (w 0x1b842c487ad0f3a 0x1e040a28797131a 0xc6a028c799029a 0xe6c10d87a9017a))) (q (q (w 0x102c0dc80a1092e 0x1b3c371831105ca 0x1fe17587970d16 0x26bc13d818b0ee1) (w 0x1fc0df806705be 0x5343c0805105d6 0x50414d8799028a 0x1012028c79d0d16)) (q (w 0x1c4a03fc05102aa 0x159c2a685530156 0x31a41c8825504ae 0x148401a4081839e) (w 0x5042a685530e26 0x1f8c4d7807d0722 0x207a048c7830292 0x20444d80910a3a))))) (q (q (q (q (w 0xa6c03f87830282 0xd2040c0510292 0x26bc1c8807d0a3a 0x1f8c040804b0fc6) (w 0x1a2c0a0829b0f06 0xd603f80510292 0x6fc0cb80d70fdd 0x374417185650dc6)) (q (w 0x1fc01a82eb039a 0x1440a4868b0536 0x1440a4815d0fe6 0x1c4c2a98db6806b) (w 0x2f40608531102e 0x13c53a87ef19a6 0x1e0c1d6851d0fc6 0x5740a480350fe6))) (q (q (w 0x5543de814100a2 0x2f9201ac0510292 0x4cc29080830922 0x1bd41ab8c291426) (w 0x2afc33889af071e 0x40c02980550b7e 0x18a4577870f14d6 0x12e01a868b0282)) (q (w 0x26bc27689130585 0xb0a027c2d50722 0xaa427680cf1606 0x2d43a081990536) (w 0x245400c4051802e 0x1bfc35b840107ea 0x316c3cc4055802e 0x154c00c85310f12)))) (q (q (q (w 0x13b431b80550a9a 0x14416b85d106ae 0x2d405e8741009e 0xe5c14d804b002e) (w 0xd40cc868b0282 0x5540a287988097 0x13c2028796809f 0x1bfa025c04b00a3)) (q (w 0xcf408e86350d72 0x15603d8219025e 0x15427686370acd 0x1b3c3c0804700ab) (w 0x1e743db87a90b12 0x1b840a08149029a 0x157c01a80210d16 0x13c07f80fd0aa2))) (q (q (w 0x152027c04b00a2 0x1e0c06e80a1135e 0x13c3cc87e30fde 0x154407e80ff00a2) (w 0xd434581410096 0x1fcc0a487ac8097 0x12e025804f931a 0xf2a02acb611be9)) (q (w 0x29a03dc7830e1e 0x71c276851d1bb2 0x11c3c082e70392 0x1edc3cc8589029a) (w 0xa6c2af807b0f3a 0x8434586e10282 0x14408f80350096 0xeb43d54035809e)))))) (q (q (q (q (q (w 0x13c1cb8035074e 0x1ffa03dc1490097 0x102c304407f8e16 0x10dc14d82bd0a3a) (w 0x243c29f823e8103 0x77421f808106ca 0xaf43f8831d125e 0x47c14d8437075a)) (q (w 0x1fc3f687f90abe 0xd603d80351002 0x19b403dc51d0fc1 0x5743c64035806a) (w 0x57c3d6407f8f02 0xd4027408182b6 0x1ff40a487b6806b 0xd40278b090107))) (q (q (w 0x1f6c0aa87b6806b 0xd601a80508123 0x286301843b1969 0xbb4041804b00a1) (w 0x137c3f8404b806a 0x524028804f075a 0xd417680830096 0x12e01887f0806b)) (q (w 0x84446d88090725 0x128c14b84ce8107 0x29e01888e0814b 0x2cfc6bb40ab89c2) (w 0x1ac44b140ad8ab6 0x3a407785da8183 0x35a46e4881b12f2 0x2092067c2b30306)))) (q (q (q (w 0x12fc40c80cf0062 0x23b445d87750f52 0xfe460840cf8276 0xb1406785d30d1a) (w 0xc344a940cf87aa 0xf54067860b0bbe 0x35e65082b2819f 0xb3206ec4df0f99)) (q (w 0x6b4663877f06da 0x840f988191022 0x1f3407980dd106a 0x2052074c3cf0276) (w 0x1e72077c1b701c2 0x22ec03b881501d2 0xf8430e823303e6 0xc41e7820b01de))) (q (q (w 0x2bec3f140e987b6 0x47639082f0822b 0x204401881150f99 0x22ea08ac3cf01d2) (w 0x384c663824f1012 0x10d2097c0e9079e 0x4bc67081710a9a 0xc02097c3db079e)) (q (w 0x2dc334866d02c6 0x20d472e8b090bd2 0x20e438d801f0a36 0x1f34097877f022a) (w 0x3a61e780e90062 0x45607484e11049 0x20441978877096d 0x307439180b91816))))) (q (q (q (q (w 0x17ac40a8b05160e 0x128c44182171302 0x4be35f83cf0d06 0xf5c09780d70275) (w 0x20643ba80e9104a 0x1f3408a88350042 0x23b441c40d7879e 0xf3c08a883501ae)) (q (w 0x35e1e7879d0f9a 0x35c26e879d079d 0x357206bc0e9104a 0xf8406b40e985f6) (w 0x4563488c9a81af 0x22ec18286910105 0xacc06788ed101a 0x85c25f8c45104a))) (q (q (w 0x35c2cf813b0f3a 0x33e26e88248107 0x20d472e866d19ba 0x1e7406b87cd10c2) (w 0x10d2041c77d0106 0x2d9420983f31a02 0x1384412871b092a 0x35c2f688ed1176)) (q (w 0x4be041879d0efa 0x20d426e80b71049 0x20c09787cd10c2 0x3a2041c77d0f3a) (w 0x5e445d40b78bd6 0x20c0778825016e 0x39453340b78efa 0x167c00f88610566)))) (q (q (q (w 0x4ec077882501ae 0x7cc41a40e9823e 0xd5470040e981d2 0x1ea4074801b0f82) (w 0x1df405b871d01ae 0xacc09d40838106 0x12d426e8984816f 0x1df43d483d301ae)) (q (w 0x392074c0830856 0x2dc25c84b50a52 0x1c5458285dd0bd6 0x20c1e987a902e6) (w 0x1df406b8c45104a 0x4ea041c0e90f9a 0x154459d40b78bda 0x1fe040807e81d3))) (q (q (w 0xef2040c8670f95 0x37c1f440ef82ca 0x4ce7048192825f 0x1e4a0a2c38d0691) (w 0x3744150415b8536 0x58e345819c82bf 0x75205dc0bb1c9d 0x914120417396da)) (q (w 0x28e24d80a282f3 0xa220c9c6d50341 0x17ac09d4197844e 0x67613e813a8333) (w 0x4ea0c6c18d0275 0xa0c09d418b8316 0x716142813a8343 0x4ea0e3c5e10275)))))))) (q (q (q (q (q (q (w 0xbcc09d41c98baa 0x75617d813a839b 0x4ea102c2ef0275 0xa1c09d420b85ea) (w 0x85e13a813a8423 0x4ea039c0730275 0x19c09d406d80da 0x1ae035813a80cf)) (q (w 0x4ea0c8c1910275 0x6e409d421985d6 0x6ee0dd813a8373 0x4ea0e1c1c30275) (w 0x63c09d41c18382 0x1c6038813a831f 0x4ea0f5c1eb0275 0x7c409d41e383c6))) (q (q (w 0x6fe0df813a83e3 0x4ea05cc0b90275 0x7dc09d41f983f2 0x7fe0ff813a83ef) (w 0x72a09dc1fb0275 0x74c0e741cb83a6 0x67e0e9819e839f 0x1d20fdc1d30605)) (q (w 0x74c182407583a6 0x74e0e982fc844f 0x2502115c1c503fd 0x2052119c8bb03c6) (w 0x1dec3bf858312fe 0x1c843918709104a 0x78c58387cd0466 0x78e45d81990106)))) (q (q (q (w 0x8ce3458af505bd 0x1dfc11fc92f0105 0x1dec38484fb065e 0x7cc3418c0918ca) (w 0xc441284e11176 0x90604187a901ae 0x1c8c3bd832f047d 0x20c5af8b050efe)) (q (w 0x17a406b8c6509f6 0x9160dc8340847f 0x22ec3d4824101b9 0xcbc529425183e6) (w 0x6c25e80d109f6 0x1ea406b808301ca 0x38ba00dc2510ef6 0x35c00d87211caa))) (q (q (w 0x6c26f88ba8037 0x6e12087cd0f52 0xa22128c2050781 0x6c06742558b8a) (w 0x6e12087cd0f52 0x104c03a8c330145 0x125405c841d1a12 0x6c06b85e91612)) (q (w 0x1dfa051c7210042 0x7cc3bd8cc70b06 0x28c41240cf8106 0x1d4a051c4bf019e) (w 0x33e05188150036 0x84c26381cf03c5 0x1bbc35e82f905be 0xd841e984310cfa))))) (q (q (q (q (w 0xbb406787230e12 0x28c40a829b0d0a 0x8404186bf07aa 0x2c1a041c01b1176) (w 0x1f3400d81990172 0x2092051c8bb0106 0x28c03182b31a7e 0x1ea445d80830f9a)) (q (w 0x2e042b840838036 0xa5412483fe8147 0x20a067c2c9059a 0xc441287a909c2) (w 0x37042fc80ce81af 0x372067c6a706da 0x3763d4808301ae 0x78e0e280b70401))) (q (q (w 0x8440e081c90275 0x7c473280d68427 0x81411540298052 0x227c476889081af) (w 0xd546bf422b83e6 0x82c1dd42418d66 0x67410b821a84af 0x240c197883e84eb)) (q (w 0x268c575880e84f7 0x1ee213ec4a30a52 0x36406e4283803e 0x6360c681f6850b) (w 0xa1e28685191a25 0x76c63a8c931059 0x10f420a80590302 0x17c5d98ba107ae)))) (q (q (q (w 0x25bc46b88d9114e 0x1a6405b88d50306 0x3fc06e801d0ece 0x33943f9418194fe) (w 0x60443e82978f5a 0x33e411142a18f5a 0x238423582a08447 0x2a1c65b8c8b099e)) (q (w 0x128c25a8d9f130a 0xd8c34888211a02 0x6140f342a190fa 0xa1425e41858b92) (w 0x12f20f3c4a315d6 0x2e7441284e9016a 0x1234240806b00e2 0x2e72142c4130832))) (q (q (w 0x238464582a9983e 0x268443e87f31222 0x26ec41083e307b6 0x128c5c5852f07f2) (w 0x9c27484bc85ab 0x12640248075173a 0x1064142848d0902 0x2e2c1fc82d50826)) (q (w 0x1d625185d31376 0xcec20c8289016d 0x12f446f87d1004e 0x23542748d9f1902) (w 0x237a013c68100c6 0x34043e880710462 0x23545ce812f18da 0xeba16ac68100c6)))))) (q (q (q (q (q (w 0x12e443e87d1018e 0x9c26786911266 0x128c34082d51b3e 0x9e27084df118a) (w 0x7a43f98375016d 0x238443e80b501ba 0x235c34486910972 0x128c10e84d1099e)) (q (w 0x7a627084df118a 0x3743af80390329 0xdf454e812d0e8a 0x243c35383af06ee) (w 0x1a2434888e110fa 0x65646f88c511b2 0x3164403804901b9 0x104c3e880b7032a))) (q (q (w 0x2e742228527082a 0x12e427d84e9018e 0x235446284a3096a 0x1f420cac52f00c6) (w 0x4b406c81831832 0x105216ac4fb11be 0x31640ca80490902 0x208416a899101ba)) (q (w 0x12d403188d5118a 0x237c03a88d70946 0xb5627084df118a 0x2312128c38b04a1) (w 0xb5e27084df18ca 0xb96340812d1049 0x2bac16b84fb022e 0x138446284a310fa)))) (q (q (q (w 0x33fc543411789be 0x209462c84750546 0xf6c4d0822909a6 0x2bac348882107c6) (w 0x120420942d78946 0x34046cf8a87173a 0x45c46f42eb9042 0x18c43e82d705d6)) (q (w 0x138426f88c5016e 0xbbe66082e4822f 0x138426f88c507f6 0x106403582ee85e7) (w 0x137c462811705e6 0x3202177c4e1016e 0x2dc4d342f39496 0x26440358c1f173a))) (q (q (w 0x322c1798821104a 0xbd627084df118a 0x10dc4f085cd1739 0x23542e482d485f7) (w 0x20cc09282f506a2 0xf6c4f085271356 0xbcc34484a31042 0x1afc26f88c51916)) (q (w 0x307c28a825a85ab 0x237a12dcc8b05e6 0x96c5ce82d51a02 0x208426f88c51916) (w 0xbd62e4834285ab 0x24a16ac2d50f59 0x134217ec6510c92 0x20845438b9d0aae))))) (w 0x3018b22 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2150185501824687082370019671310342),(1,136904097587350),(3,14499438108649850052614),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496821),(15,16979533911),(16,2040039),(17,178125984538633),(19,554659404585353948398896349209),(20,64986515060305552884154408),(22,1144053406526529657),(23,17047003262),(24,1843415),(26,100609676443681),(29,1112492474402897972),(30,727940178934492593807220351012),(32,468430992672219143),(33,9408884439712974512304),(34,262464748901864310168371920935),(35,860288142531305496),(37,15100198942),(39,15032918049),(40,10469515297),(42,123155771826209),(43,114362363994247),(47,3837386660635610390535),(49,229),(51,79723788034088),(53,9195020328),(54,79723788017704),(56,9195003944),(57,9731907624),(58,1040454673654325344),(59,123708011634809),(60,117656200593472),(61,123709152272436),(63,123154966519841),(64,139103590424764),(65,80273342496888),(66,123159329382556),(68,1148544913673740498),(70,62870636662084321626095751),(71,4422080338314117699579800034803847),(72,1116978477548445729),(73,1153061708313092311),(74,743151120033816644),(75,10537181277),(77,1491011),(78,7895778474032449904665),(79,117661770915865),(80,4612235524109293625421),(81,314473646126955815360006520848),(82,1139545960554881186),(83,139652406165600),(85,1144032511308800025),(86,77380624540859577627427004),(87,139104932773974),(88,8265105185166896586777),(89,3911173669917072728105),(91,1908776),(92,136901613223976),(93,9076816018191837995155),(95,609137834401373061459521863817),(96,1153061709319610556),(97,1153061707910340784),(98,968374535534575763),(100,14942159953224739758086),(103,38388006918205595376345110),(107,8560158545545769582632),(109,10000425012),(110,9798992004),(112,139103321989175),(113,10000310324),(114,702643465285042229),(116,1148541615004549206),(119,9187491964739139117108),(124,5838921751),(128,121508719485053),(130,571992890830741529),(131,139103322128532),(134,4686031507602916499503),(135,14161658060),(136,1148544912331382946),(137,8080498149338322731155),(138,7932924208294592167999),(139,8264686310266289496089),(140,7748195527985669267509),(141,292766964819157017),(142,16711950519),(144,9150157083687002742809),(145,3579091739247529680913),(146,15369732311),(147,1139538263905837191),(148,106115153993780),(149,1004372540053184550),(150,13154541620),(151,119860593139845),(153,1139516820946296884),(154,9076694405056833142919),(155,16711950376),(157,8560081975006121230376),(159,136904768413748),(162,1148524020469530799),(163,1143810734656646684680),(168,77380661420849021664755887),(169,9298167940976811319452),(173,74356059173765447081541684),(175,74356059178275094559817878),(176,58337681405931764137042065),(177,77380661420844620061180066),(182,139103723774005),(183,139101979811997),(184,140202833838287),(185,1044961022732632200),(186,544996034964398118),(187,1139532216121892960),(188,572014334193311791),(189,9076766472547482501255),(190,4686035980413466746912),(192,310374741377010964013071067283669993824281),(194,20106622147804563773335467650491498502),(196,2150175606465101724096830399414301),(197,95118829191208),(198,55617081735400891926749224),(199,125905692565544),(200,90718635196456),(201,626467785730337810705343070260),(202,343041848763675381575090781235776305496150),(203,4612172464368526991401),(204,16712015912),(205,1139534415145738326),(206,11879686184),(207,1026915284114505769),(208,106114751537192),(209,1026915284114505781),(211,3837170492802037260324),(213,2150098843603716459575852614696964),(218,35738087759892),(219,139103321989303),(220,100617059360808),(221,96218475716648),(222,869296436532379672),(223,100616522227752),(224,127005875298344),(225,127004801294376),(226,12953460776),(227,15638241320),(228,15638257704),(229,819750800901324841),(230,136901614297128),(231,1035923583015108649),(232,113812608000135),(233,864792845494951977),(234,136902151184424),(236,262462633466165444101101944862),(238,69827377856572),(239,123707272642614),(240,14905541226988472623148),(241,869295894159228968),(242,633902378359595177770830176278),(243,8117535774116509098116),(244,67708037144608448042704921),(245,101716033871912),(246,3209981184398831288328),(247,1153061709118496958),(248,101715899654184),(249,2040001),(250,15100780691),(251,6789194543930004275240),(252,8560118009300832780328),(253,1116998273120780329),(254,8560118003803140194344),(255,8560118009300832550952),(256,8560118009300698333224),(257,1121520017038614673),(258,106115288719400),(259,1769972931565568044),(261,106115287646248),(263,463904850170945558),(264,11879456808),(265,8523220010955307024424),(266,16979828869),(267,11879702568),(268,101717106917416),(269,102266259734690),(270,15503966423),(271,292763115857354777),(273,38387195256937462955843609),(274,4686036001857030864941),(275,1116998273119723561),(276,1040449724644516002),(277,136897519861824),(278,105016045478050),(279,1153049061714567341),(280,4612140911129562161177),(281,77380661366775036320866470),(283,9335065928873150455894),(285,130302598029444),(287,9187446902900583858229),(288,1153060607526183069),(289,454892702778236933),(290,58337644489916271792726056),(293,468430992672546863),(295,140202833731774),(296,77380661164109204261437480),(298,4612149944718371233833),(299,77378373754336014173110312),(301,1148538315932450973),(302,72240992360238507778736264),(303,138555176222816),(305,123159664599126),(306,292768063793922065),(308,1148524020133584948),(310,76171476761267483099504660),(313,4685968447862754230310),(314,102266460979240),(317,9372081032898045026357),(318,9335169512214403195000),(321,68177841807384),(322,574471886302454544149930311720),(323,123709890871320),(324,4612154448317998604329),(325,120958628175924),(331,1008876141962256437),(332,14646976032994075500562),(333,12282388532),(334,12550823988),(335,12013690932),(336,626466576915144570037655224373),(338,106115556941876),(339,69825498406943),(340,77077286110164815040790624),(343,1139536064412590180),(344,7181353014),(345,8412152194057900466201),(346,103916265185332),(347,101715899752500),(348,103914923008052),(349,846777896962129972),(350,846777896961998900),(351,828760198978109492),(352,846774597487591476),(353,846777896022474804),(355,572008833883758630),(357,17614360195764928077464281604348329988),(359,8301904131263823208608),(360,136902151184436),(361,1144031961552986137),(362,1148541060818870368),(363,8412724222138808459360),(366,855785096552431766),(370,8265109726702896676916),(372,21103725760616665366321801553984733228),(373,9335097459570315395168),(374,136901614297140),(375,67707077585112604487163929),(376,17181909175),(377,13825712261),(378,4612231009511999447081),(379,76473265886179324631203985),(380,1144052860663316669),(381,1008919576765530164),(382,1148538315932836017),(383,21104029989324616059761416218450690079),(384,9408848402119593738336),(387,1139537163924217958),(388,9150404781666843664404),(389,7896071240446439505981),(391,9334921797191058325556),(393,136904230830144),(394,8560329705974398378119),(396,14631444613),(399,1144053408674095230),(404,68725651234845),(405,77380587633773209278914584),(415,106115557187636),(416,869298643609600157),(418,103916399468596),(419,1139514621251829812),(421,106115557072948),(422,9445881522746920943823),(423,4612122903328927752212),(424,1108007568553951367),(425,140203236532400),(428,139100905906228),(429,139100905775156),(430,118210789040263),(431,7084410015748688412725),(433,1139533865389334624),(436,572025877991792664),(442,4685936895723166752793),(445,14094540948),(449,1044958823239434373),(450,864760955832819736),(451,140200686117036),(452,1468287283748200454),(465,702630265440608280),(466,9408839382824301903924),(475,118210654445701),(476,139103053660295),(479,1117010363385913369),(481,869295894293446696),(482,292768063391268881),(483,106115691372568),(484,9408884439713444389057),(486,846777896961876020),(488,1148544913606451296),(489,950348591616016516),(492,178125984538628),(494,136903559659584),(495,4686035998006323879960),(498,15033204832),(499,1035951067718557792),(501,9445872512798282973304),(503,1044958821762605192),(504,1468220762757849094),(507,4095636603756207259692),(510,16845930644),(513,1035945575865442438),(523,1148554809278128180),(527,9371954864486903152700),(528,14942340130748496445506),(532,127557309071495),(535,8560329701575210754183),(537,572025878327337013),(539,10537312308),(540,1135037413527748797),(544,563017030140911676),(549,9445795929614452318384),(550,8523364137141049639047),(554,138554371768461),(558,69827377635407),(559,64684615601738334562164822),(566,81922609283096),(567,68177841971287),(570,15436906723),(573,139102986444973),(574,3579091739247328362513),(591,1153045214363517088),(592,562985691240636436),(600,846777897297674292),(605,141304223694912),(608,906210194384828244073138995238),(610,9445602261083559821364),(616,122060220711062),(627,106115288719412),(631,1121496923536261172),(638,9445602261634053832756),(641,1148524020133707828),(647,9335065932723589333078),(648,572010483352567832),(651,1139540462795194525),(655,139101174472756),(665,127008023117960),(667,1116958684795887703),(668,74961592138865116760277112),(673,846777894210412596),(684,828760199582089268),(694,9335178524913900683425),(699,1135011021691519029),(704,139102315061300),(705,4686035998007800373303),(707,869298094457651252),(710,68723436593188),(713,4706091023448653364388929567383605),(718,74356022284786945529905204),(725,4058752127206894788649),(727,14093951028),(728,563003283292266521),(732,6789203555527171481652),(733,81922609283100),(734,1035953266741813289),(742,14698127508),(743,923345687764066357),(747,9408708773485896532020),(748,9445872513895646904477),(754,9371513478735655788576),(755,4686035980413466746921),(759,9408978994413287260212),(762,4686035980413332348953),(764,563017030409134125),(766,55617340012335922936791142),(767,3726535066004918345748),(771,120960708747316),(780,68177841807427),(781,105007051849766),(782,1135037413527748780),(786,314474552821518694062750154812),(787,4612122903329062166559),(789,7268863942936511954996),(793,9445872513898734166068),(797,1144045712428351662),(802,9187478466033005797508),(819,77078282130749906077515828),(831,138555177050236),(832,14429495348),(843,454899300049461268),(846,4685909879624235933725),(852,1153060607593127988),(853,8117513257766230212660),(862,1144052860663316666),(864,140754468184116),(867,896305396288897076),(885,1076430138117963838),(886,1112492474402766900),(893,1153061708313116862),(899,1157565308946088000),(901,139100570230836),(902,1148554808607121592),(907,1148557008301383732),(908,102266460979345),(914,348491185552425198702022601020603205074997),(916,1751958533056086060),(917,1787965337157812228),(918,1135037413527888044),(919,1823994134176776196),(920,3318039),(924,262470492037476332793191841836),(926,136905774579814),(929,1783483730447679532),(930,1819512527466643500),(931,1842030525603495980),(935,9408974512256620175567),(936,9445872497402972487732),(940,8486321985118030757917),(942,3252551),(943,3318087),(945,702644564997996597),(946,14765154356),(953,103366442246196),(956,4095636594410358423596),(963,562985691710226461),(967,127007553274052),(970,7932928714642998607924),(1004,70126220825214540153864254),(1008,120960373202996),(1021,138003139313814),(1025,9150242661430939549736),(1029,454893802491289620),(1031,9150575938799622209656),(1033,631423775873361286408464285858),(1041,9076816019291618295955),(1042,1008886589873487968),(1046,454892702778335252),(1051,1008911875486253081),(1053,1139547607807819828),(1059,17114833101),(1065,9371914363979785339006),(1076,631423777164660360175984369734),(1080,15100780677),(1081,869298643609600052),(1083,81917643251765),(1084,16712122552),(1101,9408695262138332397718),(1108,1139534411655708806),(1109,139102315380893),(1110,391848905400557599),(1114,1134992872366907445),(1121,136354073288824),(1126,141304223498304),(1138,9445881521098123124919),(1142,16980582615),(1143,1117016417478754424),(1156,292766964819165215),(1157,292766964819157021),(1159,69827377741886),(1160,572025878461472799),(1164,572025878662799391),(1167,572008833413799958),(1168,1117012568181407864),(1169,16846127252),(1171,34088551882774),(1172,3800308532600386084889),(1173,9408979023552426246306),(1175,69827377725500),(1177,14094147717),(1179,292764215905853465),(1180,373834506756661273),(1182,495453140528439366),(1183,1148557007965921468),(1184,17181909176),(1186,140752589668572),(1196,833201119059836952),(1197,127008023134358),(1198,833231906056503320),(1199,16980385997),(1202,77380550686333686760472748),(1204,572024229194113079),(1206,14765236371),(1207,8486529217774857560160),(1209,1121518367771648162),(1211,140752589652128),(1212,30240126828564),(1213,1139548159443697773),(1218,139103053660256),(1220,15101075613),(1224,968383332164452484),(1227,633901772789344723461648916511),(1228,14765711508),(1230,139652943757517),(1233,139102315061396),(1237,13758603411),(1239,1148522920622260386),(1240,1153060607592603709),(1241,69825498669118),(1244,140204712927420),(1245,15503909014),(1247,8781695137908314874032),(1256,572025878662783005),(1257,32989040254996),(1258,140752857964720),(1260,454896551270359060),(1263,572008834085085206),(1264,13758603412),(1265,571992890025443359),(1266,121504424476732),(1267,77380550686333686760734924),(1268,1121498015665127448),(1269,15570935944),(1275,32989040255012),(1276,38387453542906633537437732),(1279,1139516821281816738),(1280,3837377660034230853670),(1282,571992890495377446),(1285,1153052362061512877),(1289,1148541615004549255),(1291,9408947485158948569250),(1297,9445777915214869012642),(1299,106115355779234),(1300,141303955308668),(1303,76473819401112416920371362),(1305,864776896872185889),(1306,69825297104947),(1307,571987391796207641),(1308,4058752127208774164559),(1321,563000534983155732),(1322,9334921797192467628192),(1323,1126035161940942995),(1324,9482766002046153400508),(1326,3837386693622905561120),(1328,135254830145686),(1330,1144038015242321948),(1331,14430011540),(1332,1153052362061488304),(1334,1013418780964036744),(1335,72241914774010535626440844),(1336,139650863194285),(1338,14362534021),(1339,122060220457095),(1341,127008694296791),(1342,122060220211335),(1343,118210789040275),(1344,9150553435095270719608),(1345,138553498501241),(1347,981902929958592674),(1348,1148544913673560226),(1349,633893309312739995191453434013),(1350,9076694401758298259591),(1351,314470321470415540720478142508),(1352,13758783636),(1353,572025877991710751),(1355,114362498031749),(1357,140752589529248),(1371,1108013067185807526),(1376,1153052361860325552),(1379,29139474259987),(1381,1148541614467629206),(1382,2150190453584585897409895756611588),(1383,14905446628855839596585),(1386,1035953266741813278),(1390,32038895664264827462058000),(1391,9298194966416557285481),(1397,118211594346631),(1399,140203236532443),(1403,69827377872958),(1404,127008693616775),(1405,572025877991792671),(1406,9445881505702342918306),(1410,140754200363223),(1411,136904768676024),(1412,16711950520),(1416,571992890830749727),(1417,292763116058705949),(1419,571992890360979485),(1421,1144014365272825887),(1426,562985691240456221),(1427,8486529194685113376822),(1429,262463237633904823839481896966),(1431,633901773380005380922958405694),(1435,572010483352567839),(1439,1144037465621504206),(1440,572008833413799961),(1441,628947897160025248592247275670),(1442,468430992873914404),(1444,9408956492909435781240),(1451,3837386691973973729321),(1453,69827377520690),(1454,936862535100989575),(1455,140204444549335),(1456,85768417058849),(1457,140202162667727),(1461,572025878662881309),(1466,4686035980413466574877),(1467,279253416822431769),(1469,631425288912419899384035377314),(1470,9408965508355497582782),(1471,1148554258850832504),(1472,69827176046639),(1476,17614319630945720700304928369056727044),(1477,127008492937426),(1481,140204712845519),(1483,549710361891531115279700910121),(1484,9298127387684947132540),(1485,1135024762164027417),(1486,1008926177124515936),(1487,4685909879623765975069),(1488,486445391383175204),(1498,468430992873545735),(1499,120960709066900),(1501,572025876515348512),(1504,108312969494662),(1505,16711868600),(1506,562985691508899871),(1507,98531513050719486512644174),(1508,4058752127205888016406),(1510,571992890025435161),(1513,572025878461554743),(1515,572024229395554366),(1518,9298167939327006572692),(1519,1148557009711014095),(1521,122060220588179),(1524,8117504253867792375965),(1537,936857587298787463),(1538,4685909879623900192793),(1540,17181909238),(1542,4686035998006323879967),(1546,69827377872990),(1550,17114800360),(1551,140202431144134),(1554,136904567431383),(1564,454896551404675113),(1565,4685936901221664497686),(1567,121508719468666),(1573,140204444549304),(1579,680061137596874760),(1580,135254360244374),(1586,14765711556),(1590,981893583572369541),(1591,1153051262550024368),(1593,140752589668512),(1594,2150190453584401461496005454520324),(1596,14765670533),(1598,140204444549345),(1600,14765236357),(1601,139103322226908),(1602,1004416529646256264),(1605,17114521807),(1606,135255434215631),(1608,4611978782643293773853),(1614,727940178971597763232290635782),(1616,463926291520200745),(1619,292768063391260689),(1624,127558449922184),(1626,544994935452770372),(1627,1108003719927685270),(1628,15101173908),(1630,562979093835128857),(1632,562980193548083225),(1633,1139548160517439645),(1634,292768064196575261),(1635,2089209),(1636,7932955736241568268438),(1637,279253417023758361),(1638,139102650605716),(1640,436884901674221599),(1641,117657878831238),(1642,139104932921528),(1647,571987392601514009),(1648,140202833854684),(1650,571987392802840601),(1651,139653010940109),(1652,562985691710398496),(1654,136904768757975),(1660,4685936901221664596009),(1661,292763116192899092),(1662,292764215905853460),(1664,16980304077),(1666,8523251547150365376678),(1668,8818588628804915822788),(1670,869299743725289634),(1671,727940178971584252433408524294),(1676,15101214925),(1677,563000534513369133),(1682,121504558719036),(1684,562985691710218269),(1689,9445795929614452129967),(1691,572010482681241625),(1694,16712122593),(1695,16711950551),(1702,69826370846771),(1703,15503843494),(1704,9408956494009484279928),(1708,609126650177158998776142250116),(1709,1153051262549860528),(1713,31435797894589808457883654),(1716,486445391383273513),(1717,9445795937860856701104),(1719,348491019114991808151419662332848987627561),(1720,633901772789241148365995319316),(1725,140752992198832),(1728,1139531664957227170),(1733,571992890830938144),(1738,9445872497402972487837),(1739,1153049061848645807),(1743,16980336836),(1745,1076416942568824873),(1747,1026887242540720158),(1750,1035953266741813272),(1754,1117015860943970329),(1756,307042075775556673538286297134),(1757,1139547611433074913),(1759,16979828883),(1760,572024230267854903),(1763,4685864838129934131225),(1764,463901001746030614),(1769,103913848496181),(1770,1139547059999326328),(1779,4685864843627626668057),(1781,139102315061269),(1782,3800421122591875735577),(1784,139650796011693),(1785,936844939492425863),(1787,1153049061714428077),(1790,17114800357),(1791,2150170653798176453410861072367660),(1794,123708817023136),(1795,125352446558295),(1799,127557241979016),(1804,1008926177124458592),(1807,562979092895604761),(1811,8486529200182671515712),(1819,4612140932571314167849),(1821,887265758219247657),(1823,9445877007603427811493),(1824,1135030266232430748),(1828,14429757573),(1835,9408839394919600980130),(1838,16980582646),(1839,16980582583),(1840,16980582584),(1842,968375087236694163),(1849,136904097587398),(1850,633895425486290574619592925254),(1851,2576140873485791746590639498035231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728058 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2372181c1d50e19 0xb5616a8305998e 0x1c1c49f834d1309 0xcec19688df1126) (w 0x2352186c4a3063a 0x186c5be431185ea 0x16ac5ab861f0cc6 0x54c20a4317835a)) (q (w 0x2e7468083db096a 0xc6e64584a3183e 0x2f741fc84751045 0x1b1c0318985053e) (w 0xc6c1fd86ab1322 0x128c34488210b5e 0x332c3f9431b9916 0x239437c887d06ca))) (q (q (w 0x27ac5ce85550d6e 0x1eb418d8711016e 0xcf664588930d12 0x2dc1f684091ce9) (w 0xa121a1c06311aa 0x307c62c84cf1c32 0x2dc64584a30d12 0x18c46b896f0686)) (q (w 0x237438883d1038a 0x101c15442858606 0xcf2154cc8b07b6 0xa1644982d5050a) (w 0xc3403189d911a9 0x12462c430381a2 0xcf6172830d87f6 0xd0e34482a90606)))) (q (q (q (w 0x1f441a183030635 0xa163d682d5050a 0x1f4403182d705dd 0x274c43e87ad05aa) (w 0xa1419687ad01a2 0x331c46e82d50fa2 0xc0e63c876285df 0x34044c283011332)) (q (w 0xb5417788df0603 0xb92177cc8b0946 0xbbc18d806b0552 0xaa419e42ef85aa) (w 0x2372154c6890636 0xc465af80630622 0xc442f482f511b9 0x322c25183008623))) (q (q (w 0xc4446f43018552 0xaa403188d50602 0xa1616a828505de 0xa1446284df0609) (w 0x2e435042858f5a 0x7440b542a98332 0x1bb431983b90966 0x1dcc06e870b0cd2)) (q (w 0x23a0e8c6810a3e 0x37c421682d58902 0x29418680ad02d6 0x1dcc1dd80dd03a2) (w 0x147c18781331a02 0x1a0414288210e16 0x14bc48887f2814b 0xa1447083510267))))) (q (q (q (q (w 0x208c17c867c83a3 0x20943b2829f0ee6 0x1a04251828503a2 0x25415f41d191be) (w 0x209417280db07ae 0x30fc15e40958d02 0x368c05b42ef896e 0x80217cc65d0cb2)) (q (w 0x103420786551b46 0x180427d84b505f2 0xae40ee86c9144e 0xae6353831d067e) (w 0x12d4720819503d1 0x5fc5a283d7032b 0xbbc21b82b90076 0x744337809507f6))) (q (q (w 0x208405288df0d4e 0x1a04251828511c2 0x25bc23a84df118a 0x2354094887d0b46) (w 0x128c0ca403b80c6 0x25bc26f88c50d02 0x7da0cac5a300c6 0x29f453b87f306ea)) (q (w 0x5fc15d83b30266 0x10dc0ca83d7168a 0x19bc04a82ef07f6 0x233446f81d10d4e) (w 0x128c14288e10076 0x25bc23a84df118a 0x224c094887d0b46 0xc4c46e806311aa)))) (q (q (q (w 0x238451b87f28077 0x82c04ac1ad050a 0x224c094887d0076 0x2dda01dc31311ba) (w 0xb920cac37f1a9a 0x9340e541d185ae 0x10b46a78d7b085e 0x147c05280ad0416)) (q (w 0x8741fc8285119a 0x224c4dd81290ba6 0x8446e84df118a 0x237a052c03b11ae) (w 0x23843f980a51222 0x21f410e852f050a 0x137c46288930252 0xec46b802111ba))) (q (q (w 0x1fcc672887c8077 0xb403a88de814b 0x237414288e1014a 0x1d601d889303e6) (w 0x16a408b8c751979 0x9c17983ed0fa2 0x25bc46c88a7003a 0x18c46a88d70afe)) (q (w 0x1fcc73b8c14804f 0x9c4128be30a5e 0xb14453842d09c6 0x89416b84a315d6) (w 0x235c4b780a10afe 0x238403188d50d4e 0x60465b40a5850a 0x20845ce8a870902)))))) (q (q (q (q (q (w 0x339c5f141178d22 0x45c2118027104a 0xb5c46f8225014a 0x128c1628aeb005a) (w 0x23744b7828511c2 0x235446b857f03e6 0xa5c470402780c6 0x9c43e80a5850a)) (q (w 0x9e01d889300ea 0x231426f81f311b9 0x9e3d68893004e 0x20845ce8a871c1d) (w 0x6b40958b968077 0x35641ae808280eb 0x38c72484ee8257 0x72e2f4813e8303))) (q (q (w 0x23820f4c04f004d 0x3cc01382851876 0x1eb40e5887d049b 0xa5e01088d7118a) (w 0x10dc3f081010dd9 0x19b446f8b750fa2 0x2e44a086a10e2a 0x23842f481e9052e)) (q (w 0x9c0e5887d050a 0x1a8410780b883d3 0x72c43e836d0bd2 0x1a0c013828511c2) (w 0x7a601088d703d2 0x1fca14bc1990d41 0x72c43e81e901d6 0x23b446f41e98f5a)))) (q (q (q (w 0x1acc4bd8cb48573 0xbac01d83d70a26 0xe7418e8095016e 0x23841b6806311aa) (w 0x34040138055050a 0x7a446e84df118a 0x18c0e840958f5a 0x2b20e8c4a315d6)) (q (w 0x120428986b314b2 0x174c299831d0076 0x235c5c587f31622 0xa144708d01012a) (w 0x23140e8887d0946 0x1eb40f488dd09be 0x237a04ac02700aa 0x1f4402a80950f0e))) (q (q (w 0x23140e8887d06da 0x1eb40f488dd09be 0x256013828511c2 0x128c5c5846b0a65) (w 0x25417d84df118a 0x2b63d681e911ba 0x4cc5cb80b70075 0x160446f80ad11ae)) (q (w 0x25421b85cd13c2 0x231425181d110fa 0x23840f488dd09be 0xee3d68027050a) (w 0x349425a4095814a 0xa14470806305ae 0xcbc04a887d0946 0x2b646f803b004e))))) (q (q (q (q (w 0x18c08b82d71b3d 0x23b446e84a31a02 0x25443e803b0f5a 0x45e0e68296812b) (w 0x95204ac0950159 0x237c46a80ad865e 0x9c01d8e5d00c6 0x1a1408b802111ae)) (q (w 0x25446284df11ba 0x379c43e41338f5a 0x238404a88c50266 0x1eb4013803b050a) (w 0x36fc06f80828077 0xac1db4095999a 0x191405a8b428057 0x1a0c2518a6718ca))) (q (q (w 0x1a0c2038c58816b 0x1f4404a88de81bf 0xdcc34a8cc519d2 0x9c02788e10fe6) (w 0xec341830d050a 0x13c49482a8809f 0x37c07e87ad10fa 0x20943f98373016a)) (q (w 0x1a0c46b802b061a 0xa1447088210042 0x7c2027c03b004e 0x25631582c103f6) (w 0x24bc46f81931309 0x13ec14288e11042 0x36c14f8095063a 0x2094208840f0eca)))) (q (q (q (w 0x9c1cb868105ca 0x13c05282c50076 0x237c45587d0812b 0x296013832f065a) (w 0xb5c17a82a111bd 0x21f40e8802711aa 0xb840f58cc8816b 0x3f4151839d06ca)) (q (w 0x1c4039882500fe 0x18c16b80b5014a 0x25443e869103a2 0x2374251803b004e) (w 0x1fc1e2404f809e 0xdb403580690f1a 0x13c026835d10fa 0xec013828511c2))) (q (q (w 0xb8412981ce809b 0x13e15180fd1cca 0x231426f8e5f11b9 0x21f204ac8df009a) (w 0xa14470809519f2 0x237401088d7004e 0x25602688c509be 0x21f41b680f3041d)) (q (w 0xa1447080950396 0x237401088d7004e 0x25602688c509be 0x2374010824d11ad) (w 0x29602688c509be 0xcbc010825511ad 0x2374052887d0396 0x25402688c509be))))))) (q (q (q (q (q (q (w 0x2563d683e5004e 0x29604a80730075 0x2094376810112d9 0xaa405c87d10b76) (w 0x5f45ba806b00e2 0x1eb403f84df11ba 0x25402688c50076 0x9c14288e1014a)) (q (w 0x1d9436986a2816b 0x1f4466280b90ee6 0x1c40cc88251b7e 0x7c46e807f00d6) (w 0x9c1b680b511be 0x238402688c50076 0x9e0528095050a 0x237401dc685022d))) (q (q (w 0x13446287ad09be 0x9e013887d012a 0x280203fc19d0401 0x1a2c40940958b92) (w 0x2d60cc8c4a814b 0x37e16f822d03f1 0x24f460a824b1bfd 0x1a9c2bf8a8f0dca)) (q (w 0x18140c3858a822f 0x61e234844a8267 0x61c2448d6b09b1 0x76c02e8adc830f) (w 0x2cac06681ab1402 0x20b40d38337064a 0xa3c1218c390306 0x64e016887c80bb)))) (q (q (q (w 0x2940af8053039d 0x5140e28a2704fe 0x56a052c38b0776 0x56e1a588730372) (w 0x1b5c1a3844502a1 0x30635886110182 0x1072052c2050149 0x35a0a8c0b700e2)) (q (w 0x57e03580b7037e 0x7e20d3c06311d1 0x6e411941ab8316 0x18c56f41cb8c62) (w 0x5162bb8144839f 0x185411e84490cb1 0x7c605b8d5a83d3 0x1f52119ca0b16f5))) (q (q (w 0x8f647987b11982 0x6400a800f01b9 0x10c5348485001f 0x18a457781c9038a) (w 0x124430a8658802b 0xa8c0728a908033 0x154c2a6800e8087 0x3a125ca9b18e6)) (q (w 0x1be453786b708a6 0x19cc37b424d8df6 0x15340078d190cda 0x1572129c24f0df6) (w 0x15ec24f89e708e6 0x62c258427f9c0a 0xaa60c882be8543 0x8640df80ff0f29))))) (q (q (q (q (w 0x8641ac82a085af 0xb96060800e8543 0xe2c05281cb0681 0x1fe0c5807e814b) (w 0x72e16c822d03ed 0x7fa0b0c1a102c1 0x6840398161048a 0x2fc10041a1840a)) (q (w 0x12a472b818f0c1e 0x30c4ea800f0aaa 0x1a2438880b7038a 0x2a422a865c817f) (w 0x2640b5849900e6 0x2dc0e280c3017e 0x2b0404240998e22 0x21cc31889650cb6))) (q (q (w 0xa9428f87110bae 0x10bc1e940858696 0x22456583830956 0x62044ca7b07f2) (w 0x1bd40b180e9033a 0x1a1c0e085b70ce2 0x6638781c90c52 0x1c4404983c9001d)) (q (w 0x72404440bf8c52 0x304049800e8113 0xaea060cb930e06 0x29a405f40c3853a) (w 0x71438886290392 0x1c3c5ef82e4817f 0x26bc13a81aa82c7 0x8640e08d05071e)))) (q (q (q (w 0xc5a0c7c1c90536 0x134c268867307da 0x6766e480e70d12 0x7bc1a985d30465) (w 0x6ae24a870f0c52 0x24ac0f7c513001d 0x8b634488471726 0x372119cc910fa1)) (q (w 0x3600b800d0026 0x4e43e85b10f8d 0x2df435289e518f1 0x128c3dc8047065e) (w 0x23cc49e88e8802f 0x136270804c848b 0x96c4c889ab150d 0x9d60068c8b05e6))) (q (q (w 0x1ffc3ee88b51215 0x242215dc889113e 0x1f1c3de832f16c2 0x21a43ac42e58f92) (w 0x2d841ce83650d92 0xb2a175c5070676 0x3540668d1b0652 0x226444b828f13a6)) (q (w 0xcec28382eb10ea 0x1fca165c09b05ca 0xb2c43e88930466 0x39c1f682750576) (w 0x128c3448a61099e 0x1e8a119c00d045a 0x91449380138026 0x24c37c861f06ca)))))) (q (q (q (q (q (w 0x2a1c1f682750d6e 0x29846fb84cf01ce 0x1c4450b80b700c6 0x128c3448233038a) (w 0x24e10e800d045a 0x1aac14f882317b9 0x11d44c886c704ea 0x18c3408351099e)) (q (w 0x8b425186890467 0x8740498245801a 0x2b543138b268127 0x8b40e780631c4e) (w 0x73e006809307ce 0x39c54386b703c9 0x298411784cf164e 0x73c3888a1700c6))) (q (q (w 0x24c2e084a30d12 0x24e10e8245001a 0x11c00b86470df1 0xd4400d822d09c2) (w 0x345f184a30d12 0x73e3888250802f 0x5c3d285b10f91 0x1adc54181cf050a)) (q (w 0x126418c82fd02d6 0x9d41f18071083a 0xd442678be30036 0x8b42518689016e) (w 0x136200bc00d0126 0x34251859d0d8e 0x37407182a883cb 0x86416b81e501fa)))) (q (q (q (w 0x24c00b83a50536 0x22200bc00d0d12 0xc400b4089801a 0x24e0ce823c802f) (w 0x676444819d11e5 0x8b40ce80930025 0x16f413a800d002e 0x1a2410e8063099e)) (q (w 0x1f22049c0170946 0x1eba0cec7d305ea 0x16c43d281e585ea 0xc74529419d833a) (w 0xcc27d89eb049a 0x31e40158a87018e 0xe2c47286b707fa 0x2a0c0ce8711142e))) (q (q (w 0x2f8c00d827507c6 0x322c0318351099e 0x5c25186890126 0x5e013800d045a) (w 0x128c344821d0465 0x34116401b801a 0x5e01880170036 0x1e8a00dcd010f71)) (q (w 0x7ac170402b93a6 0x4c1b280431136 0x9d43cb8c911a52 0x5444f584130996) (w 0x1e9405b83db091a 0x1544344801b0f32 0x5c2ab8555001e 0x155400d800e8027))))) (q (q (q (q (w 0xaa021c0170aae 0x1e5c06381cf0676 0x1cc13a84bd02d6 0x7c44f584130e5a) (w 0xf6c246822f00c6 0x1afc38881c5016e 0x3c2a880130086 0x4e00b85570aaa)) (q (w 0x792015c3f90f1d 0x1554007801b00c6 0x4c3d280170aae 0x149c09781e68087) (w 0xa243d1833b0f2e 0x18c3d887af0166 0x1ecc02180130222 0x155400783db0036))) (q (q (w 0x24e00680170aae 0x24c2e381110f61 0x155400780130086 0x4e00680170aae) (w 0x5ea021cb611465 0x10dc236899102a6 0xf6c1bd812d096a 0x1a2400986811a02)) (q (w 0x155400785510946 0x13400680170aae 0x3a009c0170aa2 0x370415840178912) (w 0x1e62049c5f70be6 0xf1c0b08781029e 0x4463d289590f46 0x28d2096c1b913fd)))) (q (q (q (w 0x3ea08ac28d022a 0x211c5a440418082 0x3ee00686891256 0x120428b864b07d5) (w 0x274c20d831d1186 0x31c4018991110e 0x85405b827d12da 0x13ec097c00d1332)) (q (w 0x1c540cc869a829f 0x53e0a781518d06 0x54e4828b9f0ff9 0x53c27d87db01f6) (w 0x11d405d414f91da 0x340409280bb801e 0x128c3b180e5196e 0x203c4f0892082c3))) (q (q (w 0x128c5bf8b6304b6 0x13ec482817b801a 0x53c48185070fb6 0x5f60ae817c833b) (w 0x6740f2cc0d0ff9 0xc220cec14f1206 0x31644f08a81018e 0x2d8c13a825b1242)) (q (w 0x128c59b89050d12 0x73435141e7801a 0x734250888a83d7 0x26645838b5f018e) (w 0x7c60ce84fb0332 0xec29789690fd1 0x303400686a712e6 0x7c60ce84fb03e2)))))))) (q (q (q (q (q (q (q (w 0x3164117c0e713bd 0x33f43ee80d91322 0x14bc0638a291112 0x266463c8b050076) (w 0x66434184a312e6 0x6740f884fb001a 0x79c3fe414f829e 0x67619787db1902)) (q (w 0x222c06c8aeb01b9 0xcbc60689d30fbe 0x1fd20f3c0c70946 0x331c0f387f71942) (w 0x266463c812507ae 0x67401084a318ca 0x67627d814f0a0e 0x239c063880b110d))) (q (q (w 0x1f6c031899904fa 0x674481814f09f6 0x266418189ba83cf 0x12d208fc11f0946) (w 0x23c403188e71c76 0x13ec25181e7023e 0x23b4479411f829e 0x79e08f8021033a)) (q (w 0x53c0f38e3b18c9 0x23b40d3414f89f6 0x47e0a7819d023e 0x1eb40a7c1050fe5) (w 0x4143d7419d865e 0xcbc0ce8c250fea 0x23846fe88d4833b 0x30942a888ea834f)))) (q (q (q (w 0x235a0cec19d034e 0xf5c0ce8ca11a7e 0x34010897318ca 0x23845e9887c833b) (w 0x2d7c2978ced039a 0x340cc8973160e 0x13ec476825f033a 0x44027419d823e)) (q (w 0x2ea027c6830042 0x39465b812507b6 0x31944cc8c790ec6 0x2ee34180210946) (w 0x67408f803111b9 0x47e538835e81cb 0x8fa092c303096d 0x31e405d896d15d6))) (q (q (w 0x1faa05dc4a309f6 0x69e43a819d99ca 0x39405d81f30f4a 0x35a44d88c388177) (w 0x7c61ed800e83cf 0x25cc63285550aae 0x7cc00684fb1142 0x58205dc0bb01ca)) (q (w 0x266425a8c790452 0x39600686910946 0x58613e8121110d 0x58409080e5110d) (w 0x48605d84fb0f6e 0x13ec09080fb1209 0x25c3ed41218176 0x298204bc9030a0e))))) (q (q (q (q (w 0x221c34880971502 0x23743db87fd19ca 0x2a1a04bc0bb0242 0x2bac40789910226) (w 0x339c6408a8109aa 0x33944438691012e 0x141c3ed84fb0ffa 0x48448186e10946)) (q (w 0x3405d88dd0f6e 0x42e085813c812f 0x240c283817b0fb5 0x241427d88dd0242) (w 0x221a04bc0bb012e 0x25a05dc0e1036e 0x13cc49040978062 0x8b2070ccb709a6))) (q (q (w 0x1ff467289051692 0x240a089c00d1a02 0x1f6c1478113197a 0xb7409683ba8227) (w 0x3752090c00d040a 0x343423d8613030e 0x12ec34881c50242 0x48600684a3072e)) (q (w 0x2edc6ea86d505ed 0x6e40fb8033006e 0x1b410281c513fe 0xce00681211502) (w 0xeec68682d90319 0x484540806d0066 0xe5c25d8205038a 0x81452a816b001a)))) (q (q (q (w 0x51404c4033801a 0x57c4e88905039e 0x221c10280331206 0x1f6c46e81c50226) (w 0x3a019c00d0f6e 0x3a01bc5270a2a 0x5ec645825b0a4e 0x3394482806d801a)) (q (w 0x26601987b70ffa 0x1a4438880bf0149 0x14e2052c00d040a 0x128c2118ce705e6) (w 0x10b41f98c6c817f 0x44e179807107c6 0x20c07080d90189 0x128c05f81131502))) (q (q (w 0x221c34880a502be 0x3ea019c0330132 0x240a04ccb931baa 0x54c46e40a5869e) (w 0x29207dc033113a 0x227406880fb0132 0x2963db88dd0066 0x240a07dc529025d)) (q (w 0x1b448280fb0866 0x227404b80a50fb6 0x32dc6ea40338066 0x3ac443869101ca) (w 0x29625187b701ce 0x2a1c65b8a971501 0x1a4407285131baa 0x14cc4788dc9110e)))))) (q (q (q (q (q (w 0x16403287910932 0xcc3fe80a50212 0x34446e81570946 0x343ed8d010f6e) (w 0x1edc3ed80d104da 0x35ec47840a591ba 0x36540f383eb04ee 0x14a425d8355110e)) (q (w 0x18c473889d04fa 0x31404140e5801a 0x38459f82f3101e 0x2fc3488a61196e) (w 0x422041c4a315d6 0xfcc240841500b2 0x39c54082f307c6 0x52c67288870106))) (q (q (w 0x1edc03689050ffa 0x76a05fc0a511ba 0x15fc099858d159a 0xac2e0805911e2) (w 0xfcc240841318da 0x2a0417983e3085a 0x1ff467288870106 0x239c48289030306)) (q (w 0x23dc031806d01ca 0xae06580d31172 0x268c48281e51205 0x2fc063802b00da) (w 0x23743db84a3014a 0x3410d402b8066 0x16600688728067 0x26ba036c00d0989)))) (q (q (q (w 0x341a34083801a 0x2fe00688a8814b 0x289a065c00d0b71 0x342f740d3801a) (w 0x3960068a8681c3 0x28ba075c00d1515 0x346c040fb801a 0x4b600685d88243)) (q (w 0x288a097c00d0ea1 0x3457e413d801a 0x52e0068718828b 0x2a220a9c00d061d) (w 0x344c84157801a 0x5ee00681a082c3 0x212095c00d0255 0x340e54085801a))) (q (q (w 0x56e006815a830f 0x6206fc00d01bd 0x340604019801a 0x58e00681628183) (w 0x6aa0c6c00d031d 0x1940a3400d801a 0xae018802a828f 0x1c41008bc11961)) (q (w 0x1ff20c7c0b701ba 0x3d439541a19232 0x146400740f581ee 0x6ae196869c81ef) (w 0x3920dbc07307dd 0x22820e5c2a31046 0x6760ea895d033a 0x33b4470843304bd))))) (q (q (q (q (w 0x21d20a8c19902a2 0x1a0c01d8297033a 0x72a0cec02b03e6 0x37453f896d1356) (w 0x2bac70f87c91266 0x11d444a81d30306 0x8403184a30d42 0x8ac0f985e90d06)) (q (w 0x676015819d097e 0x1ffc4448b1b1995 0x17920e5c03b11da 0x1fa20e7c32f0866) (w 0x72c0e7888b181a 0x5460a8815d0076 0x25b415188230ab5 0x2e6406e8003196e))) (q (q (w 0x1ffc5cf87dd1266 0x2bac2af8683120e 0x38dc47540038946 0x74c001832f0866) (w 0x8403186a108ea 0x7cc2f488ed0d06 0xc420f400382a2 0xc476825f065e)) (q (w 0xe0158097033a 0x1e9447684330f71 0x1eb20a8c7bb03e6 0xc0a8415d8062) (w 0x17a45af802b012e 0x179c47940038056 0x15143fe402b9102 0x18c125827e812f)))) (q (q (q (w 0xefa0a8c727092a 0x221a0cec7b70006 0x1af452b41cb9982 0xe2c16d863b085a) (w 0x57c1dd81f9031e 0x83411a81cb040a 0xf6c30e84390412 0x2ec4818d0908ea)) (q (w 0x31bc4c487db00c6 0x1c9c24a81c50cb6 0x2dc44e819d11ba 0x7e20c7c7b70006) (w 0x371c44382050382 0x1574213861d046a 0x35ec48288ef128a 0x714637818f02ae))) (q (q (w 0x18c39387fd016e 0x2ec3db8003119e 0x8c444e819d11ba 0x18c4c488e70fb6) (w 0x67446e80bb1206 0x320a0c7c7b7113a 0x25c46741cb8a36 0x14dc46e40978006)) (q (w 0x14bc00188cf0396 0x756068834e839f 0x239c0f2c5ff016d 0x15cc47780630e9e) (w 0x75446e84950e1e 0x25c48281cf1206 0x1edc0c787db01a2 0x14dc46741cf8a5e))))))) (q (q (q (q (q (q (w 0x147467041d58006 0x24140ea88dd03cf 0x25e29781cf012e 0x354448281050ff9) (w 0x63c19681cb12be 0x67446e87b70fb6 0x42401f84c2839f 0xdc449c800101e2)) (q (w 0x23dc45c8905073a 0x63c1968091012e 0x18c47387db01a2 0x63db8003119e) (w 0x1d3a01fc0b7036d 0x1f6c068818f03ca 0x1edc03188e7039e 0x2460ce88dd0002))) (q (q (w 0x5a41ed85ff007d 0x24447789451aa2 0x239c000870f0496 0x3440ce88dd00c6) (w 0x1edc0c783970fb6 0x1d0c0f082648003 0xfe030872b0e5e 0x24143fe89970209)) (q (w 0x72c38d895f1aa2 0x240c294819d11ba 0x1edc0c78003119e 0x9ec0c740618002) (w 0xb7a030c0610d7e 0x15c34580b7044e 0x221c04184290b9e 0x32e44568be9101e)))) (q (q (q (w 0x79c6a887fd07b6 0x237424a80610a3a 0xe5c00188cf033a 0xfa000c001031e) (w 0x2bec3fe403f80b6 0x240a02dc90300af 0x2ec44e406195f6 0x2bc46840919206)) (q (w 0x1c403580dc812f 0x400183dc80e3 0x5f401d887a81e3 0xc0788001012e) (w 0x1a1408c887a82fb 0x2314390869b0cda 0xcbc0cc86a702fa 0xc0788001012e))) (q (q (w 0x5f460e88d282fb 0x5f600080030332 0x9540018063118d 0xcbc0be80211192) (w 0x3c40018001012e 0xc0f988368007 0x7cc00040f18002 0x1a140d388a082fb)) (q (w 0x1c840be869b18fa 0x3c6000819901e2 0x4ea0bec4dd004d 0x82410b81bb0346) (w 0x36fc096807101ba 0xa096c063042a 0x299425b413b82fa 0x1b6a0c7c0c701a2))))) (q (q (q (q (w 0x19a428d81071ba6 0x66433f8dbb0cda 0x12820cec13b0002 0x30743368de7031e) (w 0x407881990d36 0x63e0ce80030276 0x1b6c18e81050fd1 0x1a6c33480f10a36)) (q (w 0x40cc8c1d1116 0x69e57d87e8833b 0xc2af819d04be 0x66460e888b01e2) (w 0x7ac09d818f0002 0x5f2078c0010332 0x4078813b8e42 0x37b443a40f18006))) (q (q (w 0x401081f3112e 0xaa0c7c0f10006 0xae00080211cc2 0xf920cec4dd0005) (w 0xac584887d0446 0x63c1cb81d3033a 0x21e2015c00101e2 0x7cc0e9802b0e7a)) (q (w 0x312a0c7c0f10002 0xc6f6888b0bd2 0x40f981d30056 0x3022015c18f01e2) (w 0x401586850276 0x34f447040038006 0x7cc00187a48057 0x18c3d740f18002)))) (q (q (q (w 0x19a409687968277 0x1c543dd869b0356 0x63e00180010332 0x74a01dc03b0f45) (w 0x1c5472e86a30d0a 0x7cc00187b90bd2 0x21dc083419d8002 0x439080030656)) (q (w 0xcbc35381188357 0x19a433681ab04be 0x6643d287bb0d36 0x7cc00187ad0e42) (w 0x158c1ce41198002 0xdb43dc832f125e 0x3c4013803b031e 0x63e00180010f76))) (q (q (w 0x7343d1855f0231 0x6640c787210d46 0x4ea08cc0030002 0x3c408c819d015a) (w 0xc00080210f62 0x104c21484028007 0x46638002815b 0xe18388f28003)) (q (w 0x169a078c19b1121 0xb7a022c5a5008a 0x3c446841198372 0x21ec009888a81e3) (w 0xc5433c844c831f 0x81406b81f90052 0xa60e081c9038a 0x35e47a80131191)))))) (q (q (q (q (q (w 0x66e483801311a1 0x67619c860503b9 0x6ae3f880131001 0x6de45080131121) (w 0x72e462801311c1 0x736465801311fd 0x73e45180131181 0x2bda099c57f0265)) (q (w 0x2e0404a8249048e 0x7ba04ac6a70002 0xc9415541d38a4a 0x3c446241d58522) (w 0x4c18f88e081e3 0x231a0f2c19b01e2 0x3c20f3c8eb0026 0x427080270062))) (q (q (w 0x7be018800283d7 0x234a0fbc03111a1 0xc401340ab8156 0x80600084e103f3) (w 0x4b408f81250e49 0x43c00786b30ada 0x15cc0e0868f156e 0x257c0bb823712ee)) (q (w 0x80404f80b70e36 0x427080270dc2 0x6411b409f872e 0x7dc04f80ab0026) (w 0x138401381eb03de 0x14bc3ec409f8002 0xdb45028593034a 0x426f809e823f)))) (q (q (q (w 0x5e2478016813f 0x32e433b8c8d021d 0x8da096c0c7020e 0x35c20f5c001058a) (w 0x18c38d88c70b92 0x1a3c096851b0002 0x138401381eb10f6 0x804001816d013e)) (q (w 0x41008b9b0002 0x4b62708000813f 0xaba0f5c46f1195 0x33940c941ef80c6) (w 0x401888930fe6 0x7c07841938dc2 0x64e000819303ef 0x188c0d4810d04e5))) (q (q (w 0x7940db410d8b8e 0x40fb84bf0326 0xfc02081088327 0xa4c0f080a30e62) (w 0x2c4c1ce86610cc6 0x87c67d8b1703aa 0x3441968155126e 0x197c51c403f8126)) (q (w 0x24c6e082e90dd2 0x18841f8404186da 0x1d143af80451a1e 0x1db2022c2070e76) (w 0x11845e385490eba 0x2f3432f86ad0b4a 0x5e41b886e50dd2 0x1a5c02240938c46))))) (q (q (q (q (w 0xb146f382368147 0x71c0b941098002 0x15fc0da80a282ab 0x43c1c48c9c8147) (w 0x41c4f0873b0eb6 0x231c05180c7000e 0x1c406e803902aa 0x1f3c28d8dbf10e2)) (q (w 0xd8c08481eb007e 0x400f81930002 0x1c00f8092800f 0x4b410080010326) (w 0xc41f34007813e 0x4003812d0b46 0x1c2e181ef013e 0x228a003c09f0002))) (q (q (w 0x430c88a70062 0x40fc81ee8073 0x358c6dc8184807f 0x17c5638ba1087a) (w 0x64c01f81831942 0x42e3810d0072 0x27c0968039000e 0xe600980a6800f)) (q (w 0x12542b9884701d1 0x7c0bb88d30e0a 0x1c000803906c6 0x137c0004007825a) (w 0x237c01888d1007f 0x1f3a003c007025a 0x9a02fc7df0026 0x426f812d0096)))) (q (q (q (w 0x27e0e289be8127 0x77a051c0311121 0x9c67280a300ee 0x24e049812d0002) (w 0x4049803900f1 0x15340f84093825a 0x137c04940a3815a 0x3a467040938002)) (q (w 0xe428e88d31972 0x17d402540a780be 0x12e0038093007e 0xfc0968001014e) (w 0x1fca053c0d1018e 0x405381cb0bea 0xfc049812d000e 0x34628680f6814f))) (q (q (w 0xcbc096804b029d 0x342025c0070126 0x2dc0318ce10e9e 0x2b41ed80e881a3) (w 0x18c3a780d10032 0x63c01880b7092a 0x1afc01888d313a6 0x12c0e58001065e)) (q (w 0x4b4049803f014e 0x9a00cc0070002 0x2f5c210409389c2 0x7643a286031366) (w 0x60c04a81970b1a 0x46d386a70fea 0x79c2e48288814f 0x1e4197800100c6))))))))) (q (q (q (q (q (q (q (q (w 0x12c00c80070072 0x4049855f0002 0xf7c3dd4007807e 0xc43d680010026) (w 0x24643d14019800e 0x400987bb0052 0xa600387990f5a 0x180c1bc8441022d)) (q (w 0x36b409981dd121e 0x1ecc3d380290f62 0x1eb43cc853d0d4e 0x4ec00080130f76) (w 0x1e94018800700c6 0x31200cc0070032 0x2ed404580d90216 0x5ec02280dd0f02))) (q (q (w 0x4441b2838102be 0x15fc488890f0f46 0x1ecc01487b11b5a 0x18c09d87a5016e) (w 0x1eb43cc853d0226 0x43d580130f76 0xc9c19c831d000e 0x1c19d8797065e)) (q (w 0x1c3d580310032 0x4c28887ba8033 0x1eac01887ad0002 0x74c0924029800e) (w 0xe625189bb1af6 0x6cc4fb82a71711 0xb1c06a80cd0362 0x4ec01c87b113a6)))) (q (q (q (w 0x14f43d987a70f2e 0x400987bb06fe 0x365c007403f800e 0x1c7429482410242) (w 0x1e6401f804582de 0x714016871d0f46 0x400980290f4a 0xc43d687b9016e)) (q (w 0xa600387ab0032 0x249c12180f50e85 0xe43d882c70362 0xa3c3cc853d06fe) (w 0x1c7404087a30f5e 0xcdc3d281c5005a 0x1e9c3cb8325065a 0x400987bb0f66))) (q (q (w 0x6401887ad0f72 0xa418e80070f56 0x145c325832a8073 0x106c240800f0d66) (w 0x44c6df807102c2 0x1c3dc80b70036 0x714022401b863a 0xa401c801b0f4a)) (q (w 0x1eac05b80190f72 0xf8c06e4019800e 0x2dc0388cb115f2 0x1cc0d182128037) (w 0x144098878100fa 0x334c05e8141029a 0xdcc197839d050e 0xa8c3d28d4f05ce))))) (q (q (q (q (w 0x1dc34781c1008e 0x443cc8a930f46 0x1eb4031801b0016 0x5b43dc8001097e) (w 0x426d80070032 0x26ac0b4400b8032 0x1d3c007824b0422 0x1c3c0ab83530036)) (q (w 0x4603180b715de 0x1eb400084db0031 0x5b400587bb0022 0xe12005c0070032) (w 0x4003828300ee 0x1e8c54987988037 0x1c3d682830036 0x1d3c051401b8002))) (q (q (w 0x18c00d87bb01a2 0x43d68495003e 0x2c05b8019097e 0x400c84db000e) (w 0x66003815c8017 0x1e944c483a30511 0x2c09d85c905ea 0x400c87ab0506)) (q (w 0x9c200cc0070f5a 0x1de401e845d0246 0x81c39d87290e92 0x60c2c6819d012a) (w 0x14f460a80070f66 0x400585c90032 0x69407e81148037 0x940ed80dd105a)))) (q (q (q (w 0x32841ec8023003a 0x180c361853d0036 0xa240cb8aeb014e 0x643d384a305ea) (w 0x1ecc04a87470eae 0x17240ce81830b1a 0x4c3dd800b0f5e 0x6e1628001000e)) (q (w 0x1e8c00ec9190f31 0x4c3dd80190036 0x6e00080070f56 0x28d43cb8deb0559) (w 0x1e641b9853d173e 0x1eec00c802d0f4a 0x128c00380010026 0x47c02e87968047))) (q (q (w 0x31c1fc85d31346 0x1e8c05989790f62 0x1ecc3d384a30046 0x1eec00585c90306) (w 0x1ee400080070026 0x1c3d587af0036 0x136c00c400780c6 0x330a000c001000e)) (q (w 0xb02003c00106b6 0x10dc1ad85810cf6 0x248c003400b8002 0x1e00084370a52) (w 0x414f80db057d 0x401881d08033 0x8e000807a8037 0x30a012c36d00e9)))))) (q (q (q (q (q (w 0x372014c001068a 0xafa016c06900de 0x415e40398002 0xfe00082d0807b) (w 0xd2a022c00109cd 0x4160404b8002 0x17600082c280a3 0x36a037c001086d)) (q (w 0x415a40738002 0x1ee00080e280eb 0xa7a03ec001056d 0x414d40818002) (w 0x256000829c8117 0x12c2051c0010a3d 0x44f440a78002 0x16600080588167))) (q (q (w 0x140a05ec00109f9 0x42a140c38002 0x1b6000806c818b 0x292066c0010ab1) (w 0x42c040a58002 0x366000866681ab 0x161a06dc0010531 0x42d740e38002)) (q (w 0x3d600082b281d3 0xf32065c0010195 0x407040f78002 0x426000860681c3) (w 0x1a02085c0010c65 0x4354410d8002 0x44e00086c08223 0x6f208ac0011075)))) (q (q (q (w 0x437641178002 0x48e0008716823f 0x1d92092c001025d 0x43b9412d8002) (w 0x4c60008268825f 0x11b2099c0010b39 0x4077414d8002 0x4fe000813e81df)) (q (w 0x4a20a7c00102a5 0x43f041298002 0x556000870a82a7 0xa2a0aec00105d9) (w 0x4152416d8002 0x2e600080b882df 0x6420b9c0010415 0x401a41778002))) (q (q (w 0x5e60008416806b 0x62a0bdc0010431 0x412b41838002 0x2160008084830b) (w 0x1fa0c5c0010541 0x416b407f8002 0x56e000815a8323 0x58a0c0c0010301)) (q (w 0x406041638002 0x6000818c8183 0x2bdc191833307ed 0x240a0c6c625121e) (w 0x36c5ad419384be 0x5c0544005800a 0x268c25187aa802f 0x11f413740a980de))))) (q (q (q (q (w 0x1884210874b0312 0x1043a282071366 0xb1c11083210362 0xdb44f1853d1216) (w 0x1ecc3cc81fb0f2e 0x26c3d187b71b5a 0x18c2d180a90086 0x36e03881fe8083)) (q (w 0xc7405b81a5025e 0x242c1308025058e 0x1e5c1b689e30a7a 0x1043d187b70f32) (w 0x963d280a90086 0x943d8822f12b5 0x1e9429e87a30946 0x24643dc40258f32))) (q (q (w 0x1eac3d18799004a 0x14a408440258f5a 0x221c60287fc8083 0x21d469b87ea8087) (w 0x10e02680428153 0x2a4021809d10f5 0x2f8a012c027004a 0x37425b80fd1686)) (q (w 0x1a440868aeb029a 0x372021c4a30dc2 0x10a026c12f01ee 0x3dc0cf40438126) (w 0x1cc03d80dc813b 0x1ec0bb80388153 0x374039813281ef 0x5ec0c880f71502)))) (q (q (q (w 0x1a4402187b701ea 0x10e03180250116 0x10e0218263119d 0x37403980fd0265) (w 0x22c0bd819101ee 0x6c46240738d22 0x372012c0250086 0x2740144043821a)) (q (w 0x42a014c063012a 0x32140e9409d8e3a 0x1fec08f809d0966 0x5840388c5909a2) (w 0x4340b980a3025e 0x4ce0b983c2813b 0x1c406e809d00a6 0x5cc051812f021a))) (q (q (w 0x71438e818480a7 0x5dc02e409d8146 0x14e02987b882c3 0x1a440c8815b0099) (w 0x14a026c1730116 0x7602687a3003a 0x14e06e807b02c1 0x7601280930039)) (q (w 0x9a029c12f00a5 0x26ec3d8401d803a 0x247c16380e7035a 0x3d43cc853d06fe) (w 0x3f4021407b80c6 0x1a441e382e101fe 0x1ec3d181170116 0x18c00e802501ea))))))) (q (q (q (q (q (q (w 0x14bc10e88d68087 0x1fcc1bf8b411252 0x7600e80430f5a 0x10c00e801b10f9) (w 0x1ac0e181328037 0x6c05887aa803b 0x10c094887a8087 0x240a00dc0250036)) (q (w 0x237402688870342 0x3d400d88cf004a 0x18c00d87b711ba 0x6c02088ce8087) (w 0x144c16a40418086 0x5a03dc1d30a4a 0x1b7c12c86b30476 0x19c03d81210216))) (q (q (w 0x1340298df10012 0x1c740e281730146 0x1b840a7816b013a 0x9402188cf02e6) (w 0x1edc07a801b0082 0x5e031801b11ba 0x6e0cc80b9160d 0x4040a94025802e)) (q (w 0x1bc350866d023e 0x5c0cc80970172 0x117c04b4041804a 0x9600b8041004a) (w 0x9400b801b1189 0x1ee200dc01703e6 0x3d43d280b317a6 0x39cc2978bc300c6)))) (q (q (q (w 0x173406a801b01ca 0x5c251806f06f6 0x1ee45b58796804b 0x6c03180f50f4a) (w 0x7cc01286831cba 0x6040954025802e 0x1a0c34a808b0083 0x57402780408087)) (q (w 0x39c61d887d0116 0x128c0a98037196e 0x9446b86830d2a 0x224c00d80170042) (w 0x2dd415c4041804a 0x10402a87d1002e 0x10a020c0251126 0x10443e815d009e))) (q (q (w 0x7cc00b80250036 0x3d43d54017802e 0x18c00b801b118a 0x1ee400f87b6802f) (w 0x962c180168037 0x10600b84db0f6d 0x1b74035864d03fd 0x2dc052812500a6)) (q (w 0x6fc05280528087 0x10a026c17b0372 0x1c2019c0330d6a 0xcc10b81ff025a) (w 0x5f40204033816e 0x66466a4041802e 0x137402087b90172 0x943d24043802e))))) (q (q (q (q (w 0x9600b817d0086 0x10400b817d0075 0x184c0cf4025804a 0x18c10a80070016) (w 0x2e0be8016800f 0x67a01dc0cd033d 0x3a418e80511c7e 0x3974336866f1b16)) (q (w 0x8437087150bd2 0x1c3cb815900c6 0x1d409386da8087 0x17a472e8e610cd2) (w 0x3982027c0a90e2a 0x1ee402780430166 0x5c26e8041004a 0x9408a889e804b))) (q (q (w 0x4fc3d140258082 0x5c29a8bd30bd2 0x2e00580250082 0x5c00584dd0f49) (w 0x2c0f980408017 0x5e018800b804e 0x381c012c063118e 0x664351402780c6)) (q (w 0x2c390820f0172 0x3cc1b6802111c6 0x9c47380630276 0x21fa012c063004a) (w 0x2c390802505e2 0x96031802711ce 0x239c01281f31129 0x8da012c063004e)))) (q (q (q (w 0xc43d540278062 0x1c6c59740418016 0x28439c40438016 0x119c2a0818d009f) (w 0x278c57b890f1702 0x1a9c2fc8bbb06e6 0x28417f4055804a 0x15409c80cf0592)) (q (w 0x2f4c1b686a70bf2 0x37c40c24067804a 0x1dc3d1407b8096 0x2e040028742812f) (w 0x5245e68bc500aa 0x1601286a70bf2 0xa54112804f0ef1 0x151c2a082490cc6))) (q (q (w 0x244451b8cdf0be6 0x94162809b032a 0xb3c075404f8d4e 0x5cc393816502de) (w 0x8dc4684055838a 0x26e16280170016 0x232c45180670fe1 0x19e00b809b1122)) (q (w 0x18b400e805900a5 0x172404f88c902e6 0x1fc402785c10b86 0x3c40208025092a) (w 0x2c2af8067072e 0x5fc4fc401d802e 0x196c05386010c3e 0x414130831d18de)))))) (q (q (q (q (q (w 0x125438d8373179a 0x13e0bd80b70016 0x1fc2033c0a9017d 0x1c6c089404f809e) (w 0x13c4047409b8016 0x184c4a286db00d2 0x10c28d895f00ce 0x329c130831d0f16)) (q (w 0x1c6c1b98bcd020a 0x234404d800b092a 0x234443d804f0fe2 0x4f428786da8087) (w 0x70407d8d05156e 0xc0c5817b0d1e 0x10c2e085c30b92 0x1c6c43d808b092a))) (q (q (w 0x94020800b11a2 0x1fc2001c017003a 0x744658041000a 0x1dc00b88910006) (w 0x2c00b801d10f6 0x1608a889c8007 0x64c00b80af119d 0x76001800b0abe)) (q (w 0x10e1bf81430f0d 0xc00b8137119d 0x1474101404f8016 0x13c1cf826b0f16) (w 0x233c020800b0292 0x13e1bf8003002e 0xb3c05e80290729 0x5940b7805501de)))) (q (q (q (w 0x21ec0278891007e 0xc46787210dc2 0x47400b87f10016 0x2c00b8003119e) (w 0x1fc402183dc8053 0x233c08e887b003a 0x1f3c00580410006 0xa0a001c0170052)) (q (w 0x25a00bc00306d2 0xa0c3d287991526 0x5e001800b002e 0x137c001401d8f6e) (w 0x97201fc01d0053 0x2403581690476 0x19c4bb8c6f0cb6 0x44c10b8495016e))) (q (q (w 0x5cc38d851b024a 0x10e02b80028083 0x227400580411206 0xca027c03f02e6) (w 0x44409280670376 0x64c019c51b0e36 0x10c02ac00b0abe 0x2512021c03f009e)) (q (w 0x1974396861d133a 0x2c3708495016e 0xb1403d805780c6 0x15435f84bf0dc2) (w 0x1de00581c50e4e 0x57c02b804b00a5 0x221c0e2800b0e4e 0x1afc021889d00ee))))) (q (q (q (q (w 0x12fc01f804f00aa 0xa400b403f8006 0x5a40438df2802f 0x257c033897702da) (w 0x4940888113092a 0x16c014c71b0a36 0xc1cb803f03f6 0x23c2021c0170016)) (q (w 0x13e2e9804b9252 0xc05d84bf02a2 0x10c44e888706fe 0x2c00e8017007e) (w 0x13e027865a80ab 0x25401e80c703d9 0x13c06983b1076a 0x7437580650286))) (q (q (w 0x2ec48186a70e4e 0x221c1bf80030a8a 0x125401f89890fb6 0x1ff402a81670f22) (w 0x5c021889d0016 0x1e0038060807b 0x9e4043802d0119 0x444096800902d2)) (q (w 0x257c033857d024a 0x18424a871b0a36 0x22743fe800b000e 0x18c01d8038800f) (w 0xb606381468013 0x114076816d0012 0x1c9c03681670f22 0xf401f808b000e)))) (q (q (q (w 0xc00e80170ffa 0x10e469940398016 0xee03180590762 0x23bc01d802d01c5) (w 0x2ec07680390a32 0x1c9c03681670f22 0x1ff401e803f000e 0xc00e8495002e)) (q (w 0x2c09b80078016 0x146c03a86da802f 0x37040d3401d820e 0x19fc4f386a70c3e) (w 0x19a43368d19003a 0x2c2424a85e91812 0x2c00387210006 0x35bc43a400380c6))) (q (q (w 0x7cc3368005112e 0x9424a85e91812 0x5c39086950042 0x18c00580070006) (w 0xe0058007023a 0x2b2002c0b90f6d 0x137c0f3400787b6 0x239c09d800300c6)) (q (w 0x4c3dd400b80c6 0xc00280178f56 0xc2608174800b 0x69405b80da804b) (w 0x9841038777004a 0xcc40978cd114ba 0x17c485831d0642 0xc0c781cd0b86)))))))) (q (q (q (q (q (q (w 0x1eac04c89048073 0x2d8401c403d8006 0x72a01cc0030356 0x55401e8039004e) (w 0x6c001800b000a 0xc00b40058f72 0x24c4dc80aa8017 0x63c0d5811b063a)) (q (w 0x1426f80030336 0x233c04c8902802f 0x9e0018017120a 0x137446e80410065) (w 0x9c00280171206 0x5e48581aa800b 0x9e270800b0f6d 0x8c65c8171021d))) (q (q (w 0x234c019c51d00de 0x5a01cc0030062 0xc401c805f0616 0x63c0028003072e) (w 0x5e00180270396 0x208a013c0370211 0x37425b8bdd0102 0x322c0138b7f0152)) (q (w 0x1afc018810d0946 0xc48288cf0d12 0x5c00285a308ea 0x5c43dd401780c6) (w 0x27843d6800f0a3a 0x5c03784db0b9a 0x34a43cb40378006 0x1401b879906d6)))) (q (q (q (w 0xde00b84df0f46 0x284c06840398f6e 0x7d403780dd1972 0x1435f8db510e2) (w 0x5c01b8039120a 0x2c943fe40178006 0x221c00280170fb6 0x7c0054005806e)) (q (w 0x36452b40178f72 0x32c0a6803781ba 0x1a2c16f81b9037e 0x5ec07b80470f76) (w 0x5c01cc0030116 0x142d18475072e 0x20c16f403d80c6 0x234c0c5804d0d16))) (q (q (w 0xc0bd808b0336 0xe5c039803d09be 0xe4408c403f800a 0x106345817b0116) (w 0x6fc01bc0a9006d 0x17c694836505be 0x1a2c0d580410196 0x1cc2d1847511a6)) (q (w 0x22c0bd80f7072e 0xda021c0630006 0x137c02140378d16 0xf601e8005007e) (w 0x20c0c18187014d 0x6fc17182df0092 0x22c07b80cb006e 0xde020868b02f6))))) (q (q (q (q (w 0x11d4002803d120a 0x18c00183970b46 0x2c00180aa800b 0xfe00187ba807b) (w 0x1ec201ec03d09be 0x1426d87ad0022 0x10601e800b003e 0x72c00982370021)) (q (w 0x35c01e804109c2 0x10426f8003000a 0x233c6458026807b 0x9e001803d120a) (w 0x2dfc60f80a917b9 0x1a1c31480c107f2 0x9c00184a3120a 0x23c448288cf0112))) (q (q (w 0x9e0018005007a 0x9c26e803d0f6d 0x2bbc0b18010804f 0x241400288f10d0e) (w 0xc01e802711ba 0x18c23a80388023 0x7040238d04804f 0x5ec0458017004e)) (q (w 0x11d401b88f4802f 0x312013c0630006 0x22c0bb81fd01be 0xde0e0868f02f6) (w 0x72401b885305a5 0x7042fe80030002 0x5c013817b0116 0xc0088397000a)))) (q (q (q (w 0x241400088f0802f 0xc0028011002e 0x2e405a803e8003 0x2c240be40058002) (w 0x66458388d3000a 0x2d400180010172 0x2382000c0010172 0x78a002c0031612)) (q (w 0x5cc00c807102e6 0xc00088a1005e 0x1ac03f83868023 0x2dc0428053030a) (w 0x5e0e2871102e6 0x4400984db00f1 0x227200cc0030002 0x440008019002e))) (q (q (w 0x9e070809c8033 0x3c096807113d5 0x92c2a9854d0ad2 0x224c38780d1016e) (w 0x7c00c80170002 0x4008801300f2 0x154c00340138006 0x34405b84951aa2)) (q (w 0x444e80270062 0x237438880150022 0x440008013113a 0x2d7447740078032) (w 0x2d445040118ade 0xc00080070172 0x40f980068003 0x1e48587f08003)))))) (q (q (q (w 0x1eb43db84db0015 0x22005c03f198e 0x8c43881fb0cf6 0x4e000898900de) (w 0x5619a890b0f31 0xb3430f836504a5 0x1ec407c81ad1792 0x1e5c00a87a502ae)) (q (w 0x6c38787a30026 0xc43d587af0b92 0x18c0008cc70f6e 0xf6c6018102802b) (w 0x6941f6800f1136 0x15fc0ba85a50a9a 0x1ec430f812d0ae6 0x93c0068253050e))) (q (w 0x172400a808b008e 0x331c3d587b70036 0x1ebc01884950e1e 0x18c000800b007e) (w 0x17 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,40),(1,127),(2,139654688342112),(3,7895593808853796839453),(4,828760197904236585),(5,24),(6,140203236532414),(8,614086269717245613867443216504),(9,136354542829725),(14,9445872513899069849785),(16,2040039),(18,13503561654141930815526),(20,139103321981112),(21,1144051211059576928),(22,5497314398594276704273),(24,1843415),(25,17114603677),(26,12281454625),(29,633901470115528314335536849057),(34,12953526455),(37,614087777147674288634022060057),(40,103366039732372),(46,103366442385556),(49,229),(58,12685090965),(60,117656200593472),(62,12416491669),(65,140200551833772),(69,1499315),(72,1117016410968490048),(73,15033376793),(84,1220742),(97,140200686051478),(100,14942159953224739758086),(122,1026874047126118425),(134,1761413),(145,140204712927415),(152,140200686051463),(154,9076694405056833142919),(162,1153061707239055532),(165,12483698833),(174,16711622839),(188,140204444491959),(190,15033098265),(205,1134976383652405334),(231,69277353427011),(239,123707272642614),(244,77380034028856642444304548),(253,1116998273120780329),(259,1769972931565568044),(283,9335065928873150455894),(293,140754602959008),(295,140202833731774),(344,7181353014),(361,1144031961552986137),(386,140202765910112),(389,7896071240446439505981),(425,140203236532400),(451,140200686117036),(1101,9408695262138332397718),(1143,1117016417478754424),(1326,3837386693622905561120),(1334,1013418780964036744),(1338,14362534021),(1350,9076694401758298259591),(1383,14905446628855839596585),(1579,680061137596874760),(1628,15101173908),(1635,2089209),(1648,140202833854684),(1684,562985691710218269),(1704,9408956494009484279928),(1719,348491019114991808151419662332848987627561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728058 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x400584dd01e9 0xc4169400f80c6 0x746b740158006 0x17a447a86690cda) (w 0x84002802b0e42 0x2c4458015120a 0x3c470849511d6 0x5e00180630002)) (q (w 0x54482815d0009 0x2c00788e1002e 0x24c00540058006 0x403180f4801f) (w 0x3c182800b02fa 0x2974012400f800a 0x29d200ac0010b92 0x4c40548009021a))) (q (q (w 0x331c44e80450186 0x1a004c0010116 0x8dc3e7819b066a 0xc01881df119e) (w 0x1e663801309be 0xdac13083530095 0x1ff41b583990002 0xcd4387824b0282)) (q (w 0x1f6c1cb80291206 0x4c0038887198e 0x140058cc703f6 0x1e0008397001e) (w 0xeac32c823500b9 0x18bc01d83870752 0x354467088ef049e 0x92c24a8cc71972)))) (q (q (q (w 0x59c3c8802d0e1e 0x24444e80f30d7e 0x92c26f88870ffa 0x1c03c870f198e) (w 0x3c01880050016 0x315a003c0030002 0x6bc0eb889b0192 0x23243bb8015034a)) (q (w 0x99c567800d040e 0xe841b2836f06ce 0x73c01a808b1a52 0x446382c50562) (w 0x1f3c3f8800300c6 0xc0cd83970616 0x48c018800b09be 0x1400780070066))) (q (q (w 0x8d411c80508003 0x23bc140862f0cb2 0x32e46a88ce1028a 0x125438781790116) (w 0x12cc6a88ce0801b 0x52c0f4401387b6 0x1d403e8d510de6 0x2a34670838f0106)) (q (w 0x4c5368011026a 0x400680a900d2 0x1c3c125803302d2 0x1c0bc868b0116) (w 0x61cb800f000a 0x400484df00f1 0x140058031000e 0x3001e))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h44 h56 h58 h59 h64 h76 h79 h100 h106 h108 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728058 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3980 u79 79),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1041,Z1811,Z2753⟩,⟨⟨Z291,Z4058,Z291,Z291⟩,(R u120 Z1224 120),(R u120 (R u100 Z2043 100) 120),(R u121 Z3027 121)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4161,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,(R Z1444 u76 76),Z2339,Z3291⟩,⟨Z894,Z1573,(R u121 Z2516 121),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4000,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1078 21),(R u37 (R Z1888 u5 5) 37),Z2823⟩,⟨⟨Z395,Z4078,Z395,Z395⟩,(R u121 Z1274 121),(R u57 Z2083 57),(R (R Z3102 u108 108) u122 122)⟩,⟨Z698,Z1503,Z2370,(R u120 Z3307 120)⟩,⟨Z933,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2593 u122 122),(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4018,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1130 21),(R Z1931 u166 166),(R u120 Z2888 120)⟩,⟨⟨(R u65 Z447 65),Z4101,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1339 u122 122),Z2188,Z3167⟩,⟨Z777,Z1529,Z2398,Z3519⟩,⟨Z971,Z1657,Z2647,Z3942⟩⟩,⟨⟨⟨Z152,Z4037,Z152,Z152⟩,Z1182,(R u37 Z1969 37),(R u57 Z2925 57)⟩,⟨⟨(R u106 Z504 106),Z4140,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1390,(R u44 Z2242 44),Z3211⟩,⟨Z817,Z1550,Z2439,Z3651⟩,⟨Z1016,(R u106 (R u100 Z1752 100) 106),(R u120 Z2686 120),(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1060 85),(R u100 Z1851 100),(R Z2777 u56 56)⟩,⟨⟨Z300,Z4063,Z300,Z300⟩,(R u120 Z1228 120),(R u120 Z2047 120),(R u121 Z3037 121)⟩,⟨(R (R Z586 u28 28) u140 140),(R u21 Z1452 21),Z2349,(R u120 Z3295 120)⟩,⟨Z903,Z1584,(R (R Z2562 u58 58) u178 178),Z3903⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4004,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1085 21),(R u101 Z1892 101),(R u120 Z2837 120)⟩,⟨⟨Z402,Z4086,Z402,Z402⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2102 121),(R u57 Z3111 57)⟩,⟨Z710,Z1510,(R u106 Z2374 106),Z3319⟩,⟨Z943,Z1638,(R (R Z2618 u59 59) u179 179),(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4024,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1142 21),(R u101 Z1935 101),(R u120 Z2895 120)⟩,⟨⟨Z460,Z4126,Z460,Z460⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2213,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z783,Z1536,Z2404,Z3545⟩,⟨Z982,(R u37 (R u1 Z1672 1) 37),Z2662,Z3946⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4043,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1194,(R u101 Z1985 101),(R u121 Z2935 121)⟩,⟨⟨Z515,Z4146,Z515,Z515⟩,Z1421,(R u101 Z2304 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z824 u76 76) u79 79),Z1557,Z2465,Z3742⟩,⟨Z1022,(R u106 Z1756 106),(R u120 (R u100 Z2690 100) 120),(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3988,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1065 85),(R u100 Z1860 100),(R u120 Z2793 120)⟩,⟨⟨Z336,Z4069,Z336,Z336⟩,(R u57 Z1242 57),(R u120 Z2051 120),(R u121 Z3041 121)⟩,⟨Z631,(R u85 Z1482 85),Z2359,(R u120 Z3299 120)⟩,⟨Z923,Z1597,(R (R Z2567 u58 58) u178 178),Z3915⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4008,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1107 85),(R u101 Z1898 101),(R u120 Z2841 120)⟩,⟨⟨Z406,Z4090,Z406,Z406⟩,Z1316,(R u106 Z2150 106),(R u121 Z3132 121)⟩,⟨Z719,Z1514,Z2385,Z3326⟩,⟨Z954,Z1646,Z2636,(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4028,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),(R u101 Z1939 101),(R u120 Z2905 120)⟩,⟨⟨Z471,Z4131,Z471,Z471⟩,Z1370,(R Z2218 u108 108),Z3198⟩,⟨Z787,Z1540,Z2414,Z3608⟩,⟨Z988,(R u101 (R u65 Z1698 65) 101),(R u120 Z2678 120),Z3952⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4048,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1206 u56 56),(R u101 Z1996 101),(R u121 Z2939 121)⟩,⟨⟨Z521,Z4151,Z521,Z521⟩,Z1427,(R u101 Z2316 101),Z3242⟩,⟨(R u21 (R u1 Z842 1) 21),Z1562,Z2477,Z3810⟩,⟨Z1029,(R Z1787 u36 36),(R u37 (R u21 Z2710 21) 37),(R Z3971 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3992,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1073 85),(R (R u100 Z1868 100) u108 108),Z2797⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4073,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1256,(R u120 (R u100 Z2056 100) 120),Z3096⟩,⟨(R (R Z666 u69 69) u79 79),(R u85 Z1493 85),(R u106 Z2366 106),Z3303⟩,⟨Z927,(R (R Z1627 u28 28) u160 160),(R Z2588 u122 122),(R (R Z3919 u76 76) u79 79)⟩⟩,⟨⟨⟨Z88,Z4014,Z88,Z88⟩,(R u85 Z1111 85),(R u37 Z1907 37),Z2852⟩,⟨⟨(R u65 Z440 65),Z4097,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1331,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3144 121)⟩,⟨Z731,Z1518,Z2390,Z3428⟩,⟨Z967,Z1653,Z2643,(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z141,Z4033,Z141,Z141⟩,(R u85 Z1169 85),Z1958,(R u120 Z2909 120)⟩,⟨⟨(R u106 Z492 106),Z4135,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1384,Z2222,(R Z3206 u122 122)⟩,⟨Z793,Z1544,(R Z2430 u79 79),Z3642⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z1734 u36 36) u42 42),Z2682,Z3956⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4052,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u120 Z1218 120),Z2009,(R u121 Z2943 121)⟩,⟨⟨Z531,Z4157,Z531,Z531⟩,Z1435,Z2325,Z3260⟩,⟨(R u85 (R u65 Z868 65) 85),Z1569,Z2485,Z3825⟩,⟨Z1037,(R u100 Z1799 100),(R u101 (R u85 Z2736 85) 101),(R Z3975 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3981,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1045 21),Z1817,Z2770⟩,⟨⟨Z293,Z4059,Z293,Z293⟩,Z1225,(R u100 Z2044 100),(R u121 Z3028 121)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4165,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,(R Z1445 u76 76),Z2343,(R u120 Z3292 120)⟩,⟨Z898,Z1574,Z2537,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4001,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1080 21),(R u101 Z1889 101),Z2824⟩,⟨⟨Z396,Z4083,Z396,Z396⟩,(R u121 Z1277 121),(R u121 (R u106 Z2093 106) 121),(R (R Z3104 u108 108) u122 122)⟩,⟨Z700,Z1504,Z2371,(R u120 Z3308 120)⟩,⟨Z934,Z1634,Z2594,(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4019,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1131 21),(R u101 Z1932 101),(R u120 Z2890 120)⟩,⟨⟨(R u65 Z450 65),Z4102,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1340 u122 122),(R (R Z2196 u59 59) u171 171),Z3178⟩,⟨Z778,Z1530,Z2399,Z3521⟩,⟨Z972,Z1658,Z2649,Z3943⟩⟩,⟨⟨⟨Z155,Z4040,Z155,Z155⟩,Z1187,(R u37 Z1970 37),(R u57 Z2927 57)⟩,⟨⟨(R u106 Z505 106),Z4141,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1391,Z2276,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z818,Z1551,(R u44 Z2448 44),Z3661⟩,⟨Z1017,(R u106 (R u100 Z1753 100) 106),(R u100 Z2687 100),(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3985,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1061 85),(R u100 Z1854 100),(R u120 Z2790 120)⟩,⟨⟨Z305,Z4064,Z305,Z305⟩,Z1229,(R u100 Z2048 100),(R u121 Z3038 121)⟩,⟨Z618,(R u85 Z1475 85),(R Z2351 u42 42),Z3296⟩,⟨Z920,Z1586,(R (R Z2563 u58 58) u178 178),Z3908⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4005,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1103 85),(R u101 Z1894 101),(R u120 Z2838 120)⟩,⟨⟨Z403,Z4087,Z403,Z403⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2106 121),(R u57 Z3112 57)⟩,⟨Z713,Z1511,Z2375,Z3321⟩,⟨Z944,Z1640,(R (R Z2619 u59 59) u179 179),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4025,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1144 21),(R u101 Z1936 101),(R u120 Z2899 120)⟩,⟨⟨Z462,Z4127,Z462,Z462⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2214,(R (R Z3183 u58 58) u190 190)⟩,⟨Z784,Z1537,Z2409,Z3546⟩,⟨Z983,(R u37 (R u1 Z1677 1) 37),(R u120 Z2674 120),Z3947⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4044,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1199,(R u101 Z1986 101),(R u121 Z2936 121)⟩,⟨⟨Z518,Z4147,Z518,Z518⟩,Z1422,(R u101 Z2310 101),(R (R Z3237 u59 59) u191 191)⟩,⟨(R (R Z825 u76 76) u79 79),Z1559,Z2469,Z3752⟩,⟨Z1023,(R u106 Z1758 106),(R u120 Z2691 120),(R Z3966 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3989,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1066 85),(R (R u100 Z1865 100) u108 108),(R u120 Z2794 120)⟩,⟨⟨Z345,Z4070,Z345,Z345⟩,(R u57 Z1245 57),Z2052,Z3050⟩,⟨Z651,(R u85 Z1487 85),(R u106 Z2361 106),Z3300⟩,⟨Z924,(R Z1603 u79 79),Z2580,Z3916⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4011,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1108 85),(R u101 Z1901 101),(R u120 Z2842 120)⟩,⟨⟨(R u1 Z408 1),Z4092,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1317,(R u106 Z2161 106),(R u121 Z3137 121)⟩,⟨Z721,Z1515,Z2386,Z3327⟩,⟨Z956,Z1647,Z2639,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4029,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1166 85),(R u101 Z1940 101),(R u120 Z2906 120)⟩,⟨⟨Z473,Z4132,Z473,Z473⟩,Z1372,(R Z2219 u108 108),Z3200⟩,⟨Z788,Z1541,Z2416,Z3632⟩,⟨Z989,(R u101 (R u65 Z1703 65) 101),(R u120 (R u100 Z2679 100) 120),Z3953⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4049,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1213,(R u101 Z1998 101),(R u121 Z2940 121)⟩,⟨⟨Z522,Z4152,Z522,Z522⟩,Z1429,(R u101 Z2317 101),Z3257⟩,⟨(R u21 (R u1 Z847 1) 21),Z1563,(R Z2482 u108 108),Z3817⟩,⟨Z1030,(R u100 Z1796 100),(R u37 (R u21 Z2716 21) 37),(R Z3972 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3997,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R (R u100 Z1869 100) u108 108),Z2799⟩,⟨⟨Z353,Z4074,Z353,Z353⟩,(R u121 Z1265 121),(R u120 Z2057 120),(R (R Z3099 u108 108) u122 122)⟩,⟨(R Z669 u69 69),Z1496,(R u106 Z2367 106),(R u120 Z3304 120)⟩,⟨Z929,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2589 u122 122),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4015,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1112 85),(R u37 Z1910 37),Z2858⟩,⟨⟨(R u65 Z441 65),Z4098,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1336 u122 122),(R (R u106 Z2168 106) u122 122),(R u121 Z3150 121)⟩,⟨(R Z745 u143 143),Z1519,Z2391,Z3500⟩,⟨Z968,Z1654,Z2644,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z146,Z4034,Z146,Z146⟩,(R u85 Z1170 85),(R u37 Z1959 37),(R u120 Z2910 120)⟩,⟨⟨(R u106 Z495 106),Z4136,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1385,(R u44 Z2229 44),(R Z3207 u122 122)⟩,⟨Z794,Z1545,(R Z2432 u79 79),Z3644⟩,⟨(R (R Z1013 u28 28) u148 148),(R u106 (R u100 Z1749 100) 106),(R u100 Z2683 100),Z3958⟩⟩,⟨⟨⟨Z284,Z4055,Z284,Z284⟩,Z1220,Z2011,(R u121 Z2944 121)⟩,⟨⟨Z538,Z4158,Z538,Z538⟩,Z1438,Z2329,Z3261⟩,⟨(R u85 (R u65 Z873 65) 85),Z1570,(R Z2486 u108 108),Z3854⟩,⟨Z1038,(R u100 Z1800 100),(R u101 (R u85 Z2742 85) 101),(R Z3976 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3982,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1049 21),(R u100 Z1847 100),Z2771⟩,⟨⟨(R Z295 u69 69),Z4060,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u120 Z1226 120),(R u120 Z2045 120),(R u121 Z3029 121)⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4166,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,(R Z1446 u76 76),Z2344,Z3293⟩,⟨Z899,Z1580,Z2541,Z3898⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4002,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1081 21),(R u101 Z1890 101),(R Z2829 u56 56)⟩,⟨⟨Z400,Z4084,Z400,Z400⟩,Z1282,(R u121 (R u106 Z2096 106) 121),Z3105⟩,⟨Z701,Z1506,(R u106 Z2372 106),Z3309⟩,⟨Z936,Z1635,(R (R Z2615 u59 59) u179 179),(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4020,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1133 21),(R u101 Z1933 101),(R u120 Z2891 120)⟩,⟨⟨Z455,Z4124,Z455,Z455⟩,Z1341,Z2209,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z780,Z1532,Z2401,Z3524⟩,⟨Z979,Z1659,Z2651,Z3944⟩⟩,⟨⟨⟨Z158,Z4041,Z158,Z158⟩,Z1190,(R u37 Z1971 37),(R u57 Z2928 57)⟩,⟨⟨(R Z506 u76 76),Z4143,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1392,(R u37 Z2278 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z819,Z1553,(R (R Z2459 u64 64) u176 176),Z3663⟩,⟨Z1018,(R u100 Z1754 100),Z2688,(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3986,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1062 85),(R u100 Z1856 100),(R u120 Z2791 120)⟩,⟨⟨Z332,Z4065,Z332,Z332⟩,Z1235,(R u120 (R u100 Z2049 100) 120),(R u121 Z3039 121)⟩,⟨Z621,(R u85 Z1478 85),(R u106 Z2356 106),Z3297⟩,⟨Z921,Z1588,(R (R Z2565 u58 58) u178 178),Z3909⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4006,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1104 85),(R u101 Z1895 101),(R u120 Z2839 120)⟩,⟨⟨Z404,Z4088,Z404,Z404⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2109 121),(R u57 Z3117 57)⟩,⟨Z717,Z1512,Z2379,Z3322⟩,⟨Z945,Z1641,Z2630,(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4026,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1156 85),(R u101 Z1937 101),(R u120 Z2900 120)⟩,⟨⟨Z465,Z4128,Z465,Z465⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2215,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z785,Z1538,Z2411,Z3550⟩,⟨Z984,(R u37 (R u1 Z1678 1) 37),Z2675,Z3948⟩⟩,⟨⟨⟨Z179,Z4045,Z179,Z179⟩,(R Z1204 u56 56),(R u101 Z1987 101),(R u121 Z2937 121)⟩,⟨⟨Z519,Z4148,Z519,Z519⟩,Z1424,(R u101 Z2311 101),Z3239⟩,⟨Z830,Z1560,Z2471,Z3753⟩,⟨Z1027,Z1765,(R u120 (R u100 Z2692 100) 120),(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3990,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1068 85),(R (R u100 Z1866 100) u108 108),(R u120 Z2795 120)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4071,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u57 Z1248 57),(R u120 (R u100 Z2054 100) 120),Z3052⟩,⟨Z654,(R u85 Z1488 85),(R u106 Z2362 106),(R u120 Z3301 120)⟩,⟨Z925,(R Z1605 u79 79),Z2583,Z3917⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4012,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1109 85),(R u101 (R Z1904 u69 69) 101),Z2849⟩,⟨⟨(R u65 Z434 65),Z4093,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1326,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3138 121)⟩,⟨Z722,Z1516,Z2388,Z3328⟩,⟨Z957,Z1649,Z2641,(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4031,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1167 85),(R u101 Z1941 101),(R u120 Z2907 120)⟩,⟨⟨Z476,Z4133,Z476,Z476⟩,Z1373,(R Z2220 u108 108),Z3204⟩,⟨Z789,Z1542,Z2420,Z3633⟩,⟨Z990,(R u101 (R u65 Z1704 65) 101),(R u120 Z2680 120),Z3954⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4050,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u120 Z1215 120),(R u101 Z1999 101),(R u121 Z2941 121)⟩,⟨⟨Z524,Z4153,Z524,Z524⟩,Z1431,(R u101 Z2320 101),Z3258⟩,⟨(R u21 (R u1 Z849 1) 21),Z1565,(R Z2483 u108 108),Z3818⟩,⟨Z1032,(R u100 Z1797 100),(R u37 (R u21 Z2719 21) 37),(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3998,Z35,Z35⟩,Z1076,(R (R u100 Z1870 100) u108 108),Z2804⟩,⟨⟨(R Z376 u136 136),Z4076,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u121 Z1268 121),Z2064,(R Z3100 u122 122)⟩,⟨(R (R Z670 u69 69) u79 79),Z1500,(R u106 Z2368 106),(R u120 Z3305 120)⟩,⟨Z930,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2591 u122 122),(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4016,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1128,(R u37 Z1911 37),(R u120 Z2886 120)⟩,⟨⟨(R u65 Z443 65),Z4099,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1337 u122 122),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3155⟩,⟨(R Z746 u143 143),Z1520,Z2392,Z3501⟩,⟨Z969,Z1655,Z2645,(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z147,Z4035,Z147,Z147⟩,(R u85 Z1171 85),(R u37 Z1960 37),(R u120 Z2911 120)⟩,⟨⟨Z502,Z4138,Z502,Z502⟩,Z1388,(R u44 Z2230 44),(R Z3209 u122 122)⟩,⟨Z796,Z1546,(R Z2434 u79 79),Z3645⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z1750 100),(R u120 Z2684 120),Z3959⟩⟩,⟨⟨⟨Z287,Z4056,Z287,Z287⟩,(R u120 Z1221 120),Z2026,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z554,Z4159,Z554,Z554⟩,(R Z1441 u76 76),Z2332,Z3262⟩,⟨(R u85 (R u65 Z875 65) 85),Z1571,(R Z2487 u108 108),Z3866⟩,⟨Z1039,(R u100 Z1801 100),(R u101 (R u85 Z2745 85) 101),(R Z3978 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3983,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z1848 100),Z2773⟩,⟨⟨(R Z298 u69 69),Z4062,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1227 120),Z2046,(R u121 Z3036 121)⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4167,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,(R u21 Z1449 21),Z2345,Z3294⟩,⟨Z901,Z1583,Z2560,Z3902⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4003,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),(R u101 Z1891 101),(R Z2830 u56 56)⟩,⟨⟨Z401,Z4085,Z401,Z401⟩,Z1288,(R u121 (R u106 Z2100 106) 121),(R u57 Z3106 57)⟩,⟨Z709,Z1507,(R u106 Z2373 106),(R u120 Z3310 120)⟩,⟨Z941,Z1637,(R (R Z2616 u59 59) u179 179),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4021,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1140 21),(R u101 Z1934 101),(R u120 Z2893 120)⟩,⟨⟨Z459,Z4125,Z459,Z459⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2211,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z782,Z1533,Z2402,Z3525⟩,⟨Z980,(R u37 (R u1 Z1666 1) 37),Z2656,Z3945⟩⟩,⟨⟨⟨Z173,Z4042,Z173,Z173⟩,Z1193,(R u37 Z1972 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z512,Z4145,Z512,Z512⟩,Z1393,(R Z2299 u173 173),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z823,Z1556,Z2464,Z3668⟩,⟨Z1020,(R u106 Z1755 106),(R u100 Z2689 100),(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3987,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1064 85),(R u100 Z1857 100),(R u120 Z2792 120)⟩,⟨⟨Z333,Z4066,Z333,Z333⟩,(R u57 Z1239 57),(R u100 Z2050 100),(R u121 Z3040 121)⟩,⟨Z622,(R u85 Z1481 85),Z2358,(R u120 Z3298 120)⟩,⟨Z922,Z1592,(R (R Z2566 u58 58) u178 178),Z3913⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4007,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1106 85),(R u101 Z1896 101),(R u120 Z2840 120)⟩,⟨⟨Z405,Z4089,Z405,Z405⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u106 Z2148 106),(R u57 Z3118 57)⟩,⟨Z718,Z1513,Z2382,Z3325⟩,⟨Z946,Z1644,Z2632,(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4027,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1157 85),(R u101 Z1938 101),(R u120 Z2903 120)⟩,⟨⟨Z470,Z4130,Z470,Z470⟩,Z1369,(R Z2217 u108 108),Z3192⟩,⟨Z786,Z1539,Z2413,Z3557⟩,⟨Z985,(R u101 (R u65 Z1692 65) 101),(R u100 Z2676 100),Z3951⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4047,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1205 u56 56),(R u101 Z1995 101),(R u121 Z2938 121)⟩,⟨⟨Z520,Z4149,Z520,Z520⟩,Z1425,(R u101 Z2313 101),Z3241⟩,⟨(R u21 (R u1 Z836 1) 21),Z1561,Z2476,Z3756⟩,⟨Z1028,Z1782,(R u100 Z2693 100),(R Z3968 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3991,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1069 85),(R u100 Z1867 100),Z2796⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4072,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u57 Z1251 57),(R u100 Z2055 100),Z3085⟩,⟨(R (R Z665 u69 69) u79 79),(R u85 Z1490 85),Z2365,Z3302⟩,⟨Z926,Z1606,Z2586,(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4013,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1110 85),Z1905,Z2850⟩,⟨⟨(R u65 Z437 65),Z4094,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1328,(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z3143 121)⟩,⟨Z723,Z1517,Z2389,Z3375⟩,⟨Z962,Z1651,Z2642,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1168 85),Z1957,(R u120 Z2908 120)⟩,⟨⟨Z491,Z4134,Z491,Z491⟩,Z1375,(R Z2221 u108 108),(R Z3205 u122 122)⟩,⟨Z790,Z1543,Z2425,Z3641⟩,⟨Z995,Z1712,(R u100 Z2681 100),Z3955⟩⟩,⟨⟨⟨Z262,Z4051,Z262,Z262⟩,(R u120 Z1217 120),(R u101 Z2000 101),(R u121 Z2942 121)⟩,⟨⟨Z529,Z4156,Z529,Z529⟩,Z1433,(R u101 Z2322 101),Z3259⟩,⟨(R u85 (R u65 Z862 65) 85),Z1566,(R Z2484 u108 108),Z3820⟩,⟨Z1036,(R u100 Z1798 100),(R u37 (R u21 Z2720 21) 37),(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3999,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1077 21),(R u37 Z1873 37),Z2806⟩,⟨⟨(R Z378 u136 136),Z4077,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u121 Z1271 121),(R u57 Z2076 57),(R (R Z3101 u108 108) u122 122)⟩,⟨Z671,Z1501,Z2369,Z3306⟩,⟨Z932,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2592 u122 122),(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4017,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1129,(R u37 Z1913 37),(R u120 Z2887 120)⟩,⟨⟨(R u65 Z446 65),Z4100,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1338 u122 122),Z2170,Z3158⟩,⟨(R Z747 u143 143),Z1527,Z2394,Z3517⟩,⟨Z970,Z1656,Z2646,Z3941⟩⟩,⟨⟨⟨Z149,Z4036,Z149,Z149⟩,Z1180,(R u37 Z1961 37),(R u57 Z2923 57)⟩,⟨⟨(R u106 Z503 106),Z4139,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1389,(R u44 Z2233 44),(R Z3210 u122 122)⟩,⟨Z797,Z1547,Z2435,Z3649⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z1751 100),(R u120 (R u100 Z2685 100) 120),Z3960⟩⟩,⟨⟨⟨Z288,Z4057,Z288,Z288⟩,(R u120 Z1223 120),(R u100 Z2042 100),(R u121 Z3026 121)⟩,⟨⟨Z558,Z4160,Z558,Z558⟩,(R Z1443 u76 76),Z2333,Z3263⟩,⟨Z883,Z1572,(R u57 Z2490 57),Z3868⟩,⟨Z1040,Z1808,(R u101 (R u85 Z2746 85) 101),(R Z3979 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
