import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1294371) (lf 57349) (lf 57349)) (lf 30239321546759) (lf 5167980613) (lf 25233924200)) (node (node (lf 92919001325703) (lf 16912924726) (lf 92919001325703) (lf 92919001325703)) (lf 3020201997) (lf 7315628109) (lf 3490073)) (node (lf 99516071190675) (lf 8855234388183685070992) (lf 1876069) (lf 3293511)) (node (lf 121506840682645) (lf 864792845361676440) (lf 13429734148749316948012) (lf 3252619))) (node (node (node (lf 2483101701) (lf 12080021539) (lf 2483101701) (lf 2483101701)) (lf 819750800968704134) (lf 6912811079) (lf 17248936127)) (node (node (lf 95118293082253) (lf 1925187) (lf 95118293082253) (lf 95118293082253)) (lf 4228243471) (lf 16040714383) (lf 3309863)) (node (lf 87421443301523) (lf 12550824083) (lf 1892455) (lf 3473749)) (node (lf 2214830105) (lf 35738221912093) (lf 1648379043718709350) (lf 83572547584016))) (node (node (node (lf 1105927) (lf 11274838056) (lf 1105927) (lf 1105927)) (lf 101716168335497) (lf 44535120437257) (lf 3227907)) (node (node (lf 82209907429036952849072140) (lf 15301697636) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695688745) (lf 1080978823360118928) (lf 3277107)) (node (lf 88520954929301) (lf 1499191) (lf 66527500755045) (lf 3228003)) (node (lf 106113677893777) (lf 12953575583) (lf 13577312605488510992464) (lf 85772107743256))) (node (node (node (lf 7305658333200028598407) (lf 126455917625396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 876591) (lf 876621) (lf 3408145)) (node (node (lf 14161207443) (lf 16107110512) (lf 14161207443) (lf 14161207443)) (lf 132503030849705) (lf 1810525) (lf 3162431)) (node (lf 155035032051730) (lf 9076653869361651826838) (lf 66528037642281) (lf 3342701)) (node (lf 88255274414894044026257412) (lf 1441187619047604256) (lf 203417839222834) (lf 16912678936)))) (node (node (node (node (lf 286727) (lf 12886196288) (lf 286727) (lf 286727)) (lf 56628540137479) (lf 5167947781) (lf 207815952908346)) (node (node (lf 110510650499205) (lf 125357211287616) (lf 110510650499205) (lf 110510650499205)) (lf 11879686285) (lf 15906513101) (lf 3326235)) (node (lf 99516071190661) (lf 1466419) (lf 59930162274341) (lf 3424585)) (node (lf 990878240020267148) (lf 8254890043) (lf 132507057823917) (lf 3449251))) (node (node (node (lf 4630683653) (lf 1597475) (lf 4630683653) (lf 4630683653)) (lf 1384489) (lf 127007486189767) (lf 140754267586750)) (node (node (lf 112711552966797) (lf 983107) (lf 112711552966797) (lf 112711552966797)) (lf 11879702671) (lf 62127843418185) (lf 3457321)) (node (lf 100615582834823) (lf 33538661720085) (lf 61029808136231) (lf 3408215)) (node (lf 2214797329) (lf 35738356244535) (lf 132507192058063) (lf 92368640737296))) (node (node (node (lf 4764852231) (lf 126455112319016) (lf 4764852231) (lf 4764852231)) (lf 6789194545579406164104) (lf 12101532530700077006856) (lf 3326211)) (node (node (lf 6493974569610265067656) (lf 16913301604) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941055115281) (lf 22817767492) (lf 3473717)) (node (lf 119309428007063) (lf 1396149973036711974) (lf 62129454243913) (lf 3391845)) (node (lf 417827) (lf 105015642808479) (lf 13577312605488242360368) (lf 98966247473176))) (node (node (node (lf 40134925950983) (lf 12080578612) (lf 40134925950983) (lf 40134925950983)) (lf 1433773) (lf 1794253) (lf 3490067)) (node (lf 1220629) (lf 106114751766697) (lf 139103053652125) (lf 3350935)) (node (lf 120407060603027) (lf 101717107974297) (lf 893035) (lf 3309935)) (node (lf 99517145063557) (lf 1153027620231119008) (lf 2056419) (lf 98966515908636)))) (node (node (node (node (lf 1204357) (lf 15302115428) (lf 1204357) (lf 1204357)) (lf 96218610196615) (lf 112713432342661) (lf 2056411)) (node (node (lf 92919001391241) (lf 131954281152576) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 15906611405) (lf 3178789)) (node (lf 30238247673875) (lf 3959873587) (lf 13134568226422339960868) (lf 3195211)) (node (lf 720663361889681550) (lf 8254873627) (lf 139104127590605) (lf 3187075))) (node (node (node (lf 11074084997) (lf 876579) (lf 11074084997) (lf 11074084997)) (lf 10920688686960707141640) (lf 1035937878814244998) (lf 17249050865)) (node (node (lf 87420906365063) (lf 125357748158536) (lf 87420906365063) (lf 87420906365063)) (lf 16040452263) (lf 62127843385361) (lf 3195179)) (node (lf 1253401) (lf 11363464594523139899412) (lf 13208364209916567142438) (lf 3318163)) (node (lf 88521357631641) (lf 106115691405495) (lf 16040911055) (lf 9664225296))) (node (node (node (lf 9597689991) (lf 11275272232) (lf 9597689991) (lf 9597689991)) (lf 828759099802173576) (lf 119311039013061) (lf 3383707)) (node (node (lf 7674638256168252833928) (lf 15436021862) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416572945) (lf 186923151294484) (lf 3408183)) (node (lf 6789122479188201341064) (lf 11437260579116744491030) (lf 57731273269289) (lf 3359079)) (node (lf 55528357437477) (lf 7084410014100092207262) (lf 141303419363537) (lf 13087473688))) (node (node (node (lf 22541666230281) (lf 13087719478) (lf 22541666230281) (lf 22541666230281)) (lf 1925295) (lf 1925339) (lf 3277077)) (node (lf 1946361877) (lf 132504104607917) (lf 761889) (lf 3506497)) (node (lf 1286173) (lf 106115288703145) (lf 1941739) (lf 3441009)) (node (lf 125906229502117) (lf 565315) (lf 1728691) (lf 13087506460)))) (node (node (node (node (lf 1597587) (lf 16107421808) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 918844288368394372) (lf 140754468946156)) (node (node (lf 6198790635083801870468) (lf 15301640259) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228259887) (lf 16040730831) (lf 3309861)) (node (lf 3691192343) (lf 12550840499) (lf 129757741858980) (lf 3342667)) (node (lf 855771350710796430) (lf 35738222026805) (lf 9298240007368015970476) (lf 3309947))) (node (node (node (lf 11074183301) (lf 2064419) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331913224) (lf 57729259987013) (lf 141304157569216)) (node (node (lf 113810124955783) (lf 131954818023496) (lf 113810124955783) (lf 113810124955783)) (lf 8781505959783715618958) (lf 132505178579145) (lf 3326251)) (node (lf 1261025489527685140) (lf 101167217918100) (lf 1108012517094375590) (lf 3490145)) (node (lf 106113677910169) (lf 106115691372703) (lf 8855513644349823500462) (lf 15771762704))) (node (node (node (lf 13355835527) (lf 12080144436) (lf 13355835527) (lf 13355835527)) (lf 483373) (lf 936859236700815496) (lf 3178765)) (node (node (lf 10109040946669330530323) (lf 983147) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 91882494582086001678942224) (lf 1777816) (lf 3178813)) (node (lf 7969822190145161576584) (lf 7010591510958326464662) (lf 66527500738633) (lf 3506535)) (node (lf 55528894341157) (lf 35738356162593) (lf 1085498367919390896) (lf 10201423896))) (node (node (node (lf 79791760533807327459983364) (lf 12214689846) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288703013) (lf 6241787981) (lf 3375385)) (node (lf 3557007381) (lf 132503030800529) (lf 6913040483) (lf 3227973)) (node (lf 121506840682651) (lf 864792845495992488) (lf 1941613) (lf 3539313)) (node (lf 1026919682631049348) (lf 1630403) (lf 16577781943) (lf 15771861020))))) (node (node (node (node (node (lf 155653) (lf 11275583528) (lf 155653) (lf 155653)) (lf 56628540153895) (lf 6778593349) (lf 25233924200)) (node (node (lf 110511187370119) (lf 12885450816) (lf 110511187370119) (lf 110511187370119)) (lf 7315234853) (lf 100344827939109294114897932) (lf 3522841)) (node (lf 99516339626131) (lf 8855301943827497320592) (lf 59930162520133) (lf 3342663)) (node (lf 121506572181645) (lf 1531963) (lf 13429720636300764741676) (lf 3375481))) (node (node (node (lf 4630585349) (lf 12214255651) (lf 4630585349) (lf 4630585349)) (lf 1035927981531660455) (lf 4899528711) (lf 16846282943)) (node (node (lf 112710479126669) (lf 1925315) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 1071971074416623758) (lf 3326247)) (node (lf 100615582834835) (lf 837769598330101906) (lf 57731273252903) (lf 3490133)) (node (lf 2214830097) (lf 11658630518499585654812) (lf 1648379043718709294) (lf 85771570872336))) (node (node (node (lf 1543577607) (lf 13087604776) (lf 1543577607) (lf 1543577607)) (lf 101716705222821) (lf 12101532530700077023300) (lf 3252619)) (node (node (lf 82209907429036952849072136) (lf 15772450916) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446959) (lf 14698569875) (lf 3309875)) (node (lf 101715094462613) (lf 34638307680295) (lf 57731273498697) (lf 3309923)) (node (lf 106113677861009) (lf 105015911309471) (lf 13577312605488510992432) (lf 10604445720))) (node (node (node (lf 1122313) (lf 12080472116) (lf 1122313) (lf 1122313)) (lf 483363) (lf 181426532745282) (lf 3457297)) (node (node (lf 12013756563) (lf 16913399920) (lf 12013756563) (lf 12013756563)) (lf 106114751783057) (lf 761933) (lf 3211583)) (node (lf 87421711769747) (lf 9076653868811560468630) (lf 62129453998121) (lf 3211631)) (node (lf 99517413531813) (lf 1441187618913386528) (lf 2056439) (lf 10604478492)))) (node (node (node (node (lf 286739) (lf 1294403) (lf 286739) (lf 286739)) (lf 88859811084653856798556166) (lf 6778560517) (lf 2072827)) (node (node (lf 92919001325701) (lf 126456722931776) (lf 92919001325701) (lf 92919001325701)) (lf 15906250925) (lf 14832738501) (lf 3522845)) (node (lf 99516339626117) (lf 3691421747) (lf 13134568226422340206660) (lf 3457353)) (node (lf 990879889489035404) (lf 4228341811) (lf 139104396091597) (lf 3473785))) (node (node (node (lf 4630814725) (lf 13422362659) (lf 4630814725) (lf 4630814725)) (lf 26940786663461) (lf 113812943986823) (lf 140754267521214)) (node (node (lf 918828892453707908) (lf 1597560) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040468655) (lf 7583965261) (lf 3506473)) (node (lf 100615985488019) (lf 1387141674136125476) (lf 13208364209916567371846) (lf 3473751)) (node (lf 4362346521) (lf 35738356211759) (lf 132507192058031) (lf 98965710602256))) (node (node (node (lf 2617434119) (lf 11275165736) (lf 2617434119) (lf 2617434119)) (lf 828759099802173604) (lf 119310502125765) (lf 3350935)) (node (node (lf 7674566190327676371080) (lf 15435915366) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695672361) (lf 186923151294484) (lf 3506485)) (node (lf 119307817394325) (lf 1396149973036711958) (lf 62129454243881) (lf 3457381)) (node (lf 811043) (lf 12819292335) (lf 13577312604388730732592) (lf 100065759117336))) (node (node (node (lf 22541666164741) (lf 16912908340) (lf 22541666164741) (lf 22541666164741)) (lf 1532077) (lf 1925325) (lf 3522835)) (node (lf 1677893651) (lf 97318390276241) (lf 138553297944780) (lf 3375425)) (node (lf 120409073885339) (lf 106115288719529) (lf 909419) (lf 3342703)) (node (lf 125906229469349) (lf 1153027620231053472) (lf 2056403) (lf 100066027552796)))) (node (node (node (node (lf 1597573) (lf 15436333158) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 125907571875973) (lf 2056379)) (node (node (lf 110511187435657) (lf 12885884992) (lf 110511187435657) (lf 110511187435657)) (lf 1062946280693858444) (lf 14832738445) (lf 3195173)) (node (lf 1677910035) (lf 3691405331) (lf 130307497681093) (lf 3244363)) (node (lf 855771900802187414) (lf 16845889723) (lf 139104127590573) (lf 3195259))) (node (node (node (lf 13221568645) (lf 1925155) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331929636) (lf 1035941177349128326) (lf 17249050817)) (node (node (lf 96217938927759) (lf 126457259802696) (lf 96217938927759) (lf 96217938927759)) (lf 12819226767) (lf 7583965201) (lf 3244331)) (node (lf 18143619768341) (lf 1387141674136010772) (lf 131407143297191) (lf 3375457)) (node (lf 88521357631633) (lf 106115691405471) (lf 16040911023) (lf 125353990062096))) (node (node (node (lf 11208302727) (lf 16912810024) (lf 11208302727) (lf 11208302727)) (lf 828759099802157192) (lf 119310502109321) (lf 3178761)) (node (node (lf 1204243) (lf 16913317990) (lf 1204243) (lf 1204243)) (lf 62126769446953) (lf 581655) (lf 3473719)) (node (lf 7969714099905612644488) (lf 101717107957927) (lf 66528037642341) (lf 3408231)) (node (lf 29139809902597) (lf 1581121) (lf 141303419117745) (lf 109961363914776))) (node (node (node (lf 40134926016521) (lf 109963377180726) (lf 40134926016521) (lf 40134926016521)) (lf 1925307) (lf 1053962173398220994) (lf 3326229)) (node (lf 1677893637) (lf 132503030833297) (lf 663585) (lf 3522881)) (node (lf 33537319477269) (lf 106115288703129) (lf 1958123) (lf 3457393)) (node (lf 125906229436549) (lf 581699) (lf 1126035161941164210) (lf 125354795368476)))) (node (node (node (node (lf 106662426886276) (lf 1294456) (lf 106662426886276) (lf 106662426886276)) (lf 100617059360903) (lf 1026930679425286276) (lf 140754468946140)) (node (node (lf 1155085) (lf 15435874371) (lf 1155085) (lf 1155085)) (lf 7449485359) (lf 14027448463) (lf 3326245)) (node (lf 3691175955) (lf 12148170899) (lf 125909249589412) (lf 3457357)) (node (lf 1318945) (lf 35738222026781) (lf 9298226494919463764140) (lf 3342715))) (node (node (node (lf 13221666949) (lf 98967321215016) (lf 13221666949) (lf 13221666949)) (lf 97318121824421) (lf 40136939708425) (lf 3162371)) (node (node (lf 113811198828687) (lf 13422755912) (lf 113811198828687) (lf 113811198828687)) (lf 1450033) (lf 114912724066449) (lf 3178801)) (node (lf 1261021641035644936) (lf 828761849185206420) (lf 1108016365720617126) (lf 3514795)) (node (lf 106113677910161) (lf 12953575607) (lf 1974385) (lf 131951059927056))) (node (node (node (lf 11208417415) (lf 13087703092) (lf 11208417415) (lf 11208417415)) (lf 876589) (lf 972888033719779464) (lf 3211535)) (node (node (lf 10134659219) (lf 1925240) (lf 10134659219) (lf 10134659219)) (lf 91882494649641645491191824) (lf 14832853147) (lf 3277117)) (node (lf 7969822190145161560200) (lf 9076653869361651925158) (lf 66527500738601) (lf 3178861)) (node (lf 55528894275589) (lf 35738221944865) (lf 1153054011731607728) (lf 15771828248))) (node (node (node (lf 79791760605864921497911300) (lf 15772074038) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094042157) (lf 6241755205) (lf 3408153)) (node (lf 3556941829) (lf 132504104607889) (lf 106993846205060452603936802) (lf 3342661)) (node (lf 86322065875085) (lf 864792845495992472) (lf 62129722662989) (lf 3359091)) (node (lf 1368103) (lf 1728707) (lf 25233924200) (lf 131951865233436))))) (node (node (node (node (node (lf 286725) (lf 12080889908) (lf 286725) (lf 286725)) (lf 56627600613383) (lf 4899512325) (lf 25233924200)) (node (node (lf 110512261111943) (lf 13087801408) (lf 110512261111943) (lf 110512261111943)) (lf 7315365933) (lf 14027432133) (lf 3162395)) (node (lf 86321931657349) (lf 8855301943827497287824) (lf 55531981545509) (lf 3375433)) (node (lf 720662262378037388) (lf 4228358203) (lf 139104396091621) (lf 3408249))) (node (node (node (lf 4630618117) (lf 12885426211) (lf 4630618117) (lf 4630618117)) (lf 1035923583082487942) (lf 6912794631) (lf 140754267586798)) (node (node (lf 95118293049477) (lf 16107044931) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 1712209) (lf 3375401)) (node (lf 87421443301511) (lf 1482805) (lf 61029808365607) (lf 3539285)) (node (lf 4362346525) (lf 11658617006051033448476) (lf 1648378493627318318) (lf 10604380176))) (node (node (node (lf 2617319431) (lf 109962437656616) (lf 2617319431) (lf 2617319431)) (lf 97318121808009) (lf 12101532526851584983048) (lf 3260675)) (node (node (lf 79724190736521) (lf 131956697071716) (lf 79724190736521) (lf 79724190736521)) (lf 62125695688721) (lf 119860928987282) (lf 3375413)) (node (lf 119307280507029) (lf 30239992635415) (lf 57731273498665) (lf 3342691)) (node (lf 303139) (lf 12819325111) (lf 111225344864161882050265136) (lf 10200834072))) (node (node (node (lf 22541666164743) (lf 15772057652) (lf 22541666164743) (lf 22541666164743)) (lf 876603) (lf 1695949) (lf 3522833)) (node (node (lf 14161240211) (lf 2064504) (lf 14161240211) (lf 14161240211)) (lf 132504104607919) (lf 761885) (lf 3277119)) (node (lf 102815008792731) (lf 106115288719541) (lf 66527500509225) (lf 3244399)) (node (lf 95119098552453) (lf 869299194036617376) (lf 2023651) (lf 10469269532)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597598) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811120685952352403462) (lf 97926681079912863791333380) (lf 16980599003)) (node (node (lf 110511187370117) (lf 12885778496) (lf 110511187370117) (lf 110511187370117)) (lf 11611185293) (lf 15906480325) (lf 3178785)) (node (lf 702645114753925252) (lf 3959857203) (lf 13134568226422340206628) (lf 3490121)) (node (lf 88521357615255) (lf 4228341787) (lf 139104396091565) (lf 3506553))) (node (node (node (lf 9463472261) (lf 15301640227) (lf 9463472261) (lf 9463472261)) (lf 22542605918217) (lf 127007083520135) (lf 140753999085758)) (node (node (lf 1171471) (lf 2064451) (lf 1171471) (lf 1171471)) (lf 12819226791) (lf 7583965257) (lf 3522857)) (node (lf 100615985488007) (lf 1387141674136125460) (lf 13208364209916567371814) (lf 3490135)) (node (lf 4362346513) (lf 1432179870104240174) (lf 16175194319) (lf 100065222246416))) (node (node (node (lf 4764917767) (lf 15771959336) (lf 4764917767) (lf 4764917767)) (lf 792726454291169416) (lf 110514274869385) (lf 3416479)) (node (node (lf 7674638247921714299016) (lf 15772467302) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416605713) (lf 22817767444) (lf 3522869)) (node (lf 101715094446217) (lf 1396146124410372118) (lf 66527500755017) (lf 3506533)) (node (lf 1351717) (lf 12819292319) (lf 141303419363565) (lf 105563317338136))) (node (node (node (lf 40133852209157) (lf 105565330604086) (lf 40133852209157) (lf 40133852209157)) (lf 1925293) (lf 1794255) (lf 3178773)) (node (lf 1946329107) (lf 132503030833321) (lf 121510666272924) (lf 3408193)) (node (lf 120409073901723) (lf 106115288719513) (lf 876643) (lf 3375473)) (node (lf 125905424130181) (lf 1153027619828400288) (lf 2056371) (lf 105563585773596)))) (node (node (node (node (lf 1204359) (lf 1294443) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 125907840311429) (lf 141304224653533)) (node (node (lf 110512261177481) (lf 16913006656) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 15906480269) (lf 3227941)) (node (lf 30238247673863) (lf 92484965266054652776169490) (lf 130307497435301) (lf 3260747)) (node (lf 855771900802187406) (lf 12550824091) (lf 139104127393965) (lf 3219847))) (node (node (node (lf 10000375941) (lf 16107044899) (lf 10000375941) (lf 10000375941)) (lf 10920940888539839889416) (lf 1646665) (lf 17248952513)) (node (node (lf 113810124972175) (lf 13422649416) (lf 113810124972175) (lf 113810124972175)) (lf 16040583343) (lf 132505178595529) (lf 3260715)) (node (lf 13745439023113) (lf 99517816152213) (lf 1108016365720846534) (lf 3408225)) (node (lf 106113677910173) (lf 12953575611) (lf 131407143362735) (lf 126453501706256))) (node (node (node (lf 13355786375) (lf 100067638165556) (lf 13355786375) (lf 13355786375)) (lf 385069) (lf 972891882211819716) (lf 3227913)) (node (node (lf 1543675923) (lf 16107044971) (lf 1543675923) (lf 1543675923)) (lf 62125695639569) (lf 22951804950) (lf 3506487)) (node (lf 7969822190145161576596) (lf 105015777091751) (lf 62129454227529) (lf 3424615)) (node (lf 55528894308389) (lf 35738356260913) (lf 1153054011731837136) (lf 125354526933016))) (node (node (node (lf 40134926082057) (lf 125356540198966) (lf 40134926082057) (lf 40134926082057)) (lf 128655344124076) (lf 1679437) (lf 3211543)) (node (lf 3556974613) (lf 106114751733905) (lf 193520221159456) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 101716973658265) (lf 1925347) (lf 3482023)) (node (lf 810742502202318980) (lf 811075) (lf 2023655) (lf 126454307012636)))) (node (node (node (node (lf 1089541) (lf 2064542) (lf 1089541) (lf 1089541)) (lf 127005875364007) (lf 1026932878448541828) (lf 139105000063196)) (node (node (lf 9887652997286160605188) (lf 15436636262) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 4228243495) (lf 16040714439) (lf 3211559)) (node (lf 3691175943) (lf 12550856883) (lf 1062975421309026468) (lf 3375445)) (node (lf 18143888220177) (lf 35738221977645) (lf 1957999) (lf 3416479))) (node (node (node (lf 13221798021) (lf 100066832859176) (lf 13221798021) (lf 13221798021)) (lf 101716705222823) (lf 44535120453641) (lf 3187075)) (node (node (lf 927837190414786694) (lf 16913072200) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416622121) (lf 132505178546321) (lf 3211569)) (node (lf 1261025489527685128) (lf 99517749035156) (lf 9076870067985174806694) (lf 3539297)) (node (lf 88521223381137) (lf 106115691307167) (lf 62129856946225) (lf 9664659472))) (node (node (node (lf 13355901063) (lf 109963242962996) (lf 13355901063) (lf 13355901063)) (lf 385059) (lf 972891882211819656) (lf 3244303)) (node (node (lf 14161191059) (lf 2064491) (lf 14161191059) (lf 14161191059)) (lf 106114751783081) (lf 14698569883) (lf 3309885)) (node (lf 1269787) (lf 9076653869361651925142) (lf 57731139051561) (lf 3244397)) (node (lf 88253503491431971867082756) (lf 1441187619047702576) (lf 1153054011597390000) (lf 131951596797976))) (node (node (node (lf 79791760605869319544422404) (lf 131953610063926) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 7315267629) (lf 7315497029) (lf 3424537)) (node (lf 83417800140907063963435012) (lf 7084346957107568115856) (lf 15504023779) (lf 3211591)) (node (lf 121506572230805) (lf 833265998702641304) (lf 62129722662957) (lf 3391859)) (node (lf 30239724216359) (lf 1859779) (lf 25233924200) (lf 10469965852))))) (node (node (node (node (node (lf 155655) (lf 12215107638) (lf 155655) (lf 155655)) (lf 56628540203047) (lf 6778626117) (lf 2056315)) (node (node (lf 84122371432581) (lf 109964048269376) (lf 84122371432581) (lf 84122371432581)) (lf 11879686309) (lf 14832771277) (lf 3277083)) (node (lf 99516339658901) (lf 8855301943827363070096) (lf 57731139018789) (lf 3408201)) (node (lf 990879889489084564) (lf 4094124083) (lf 132507057823949) (lf 3424633))) (node (node (node (lf 2483200005) (lf 548899) (lf 2483200005) (lf 2483200005)) (lf 1035927981531652230) (lf 12027736542807803314182) (lf 1153058960071049406)) (node (node (lf 112710479093893) (lf 16107724912) (lf 112710479093893) (lf 112710479093893)) (lf 12819243183) (lf 5436448841) (lf 3408169)) (node (lf 100615985504407) (lf 33538661834789) (lf 56631493189671) (lf 3359063)) (node (lf 35736342700049) (lf 1564735) (lf 16175194343) (lf 9663963152))) (node (node (node (lf 4764803079) (lf 125355600674856) (lf 4764803079) (lf 4764803079)) (lf 101716705222793) (lf 12101532530700077023240) (lf 3293443)) (node (node (lf 114910844559501) (lf 15301804132) (lf 114910844559501) (lf 114910844559501)) (lf 35737416605737) (lf 6241689621) (lf 3391797)) (node (lf 101715094462601) (lf 34638307581975) (lf 66528037642343) (lf 3375461)) (node (lf 319523) (lf 12819325087) (lf 13577312605488510795824) (lf 92369177608216))) (node (node (node (lf 40133852209159) (lf 131953475846196) (lf 40133852209159) (lf 40133852209159)) (lf 10994736881380318609442) (lf 1679555) (lf 3391763)) (node (lf 7748434236364146507923) (lf 132503030849681) (lf 139103053766813) (lf 3326271)) (node (lf 120407194837147) (lf 101717107974313) (lf 1925227) (lf 3285391)) (node (lf 125905692598437) (lf 1153027620231119024) (lf 2023603) (lf 92369446043676)))) (node (node (node (node (lf 1106053) (lf 13423067208) (lf 1106053) (lf 1106053)) (lf 100617059377319) (lf 125907840344261) (lf 16980598971)) (node (node (lf 110512261111941) (lf 15772155968) (lf 110512261111941) (lf 110512261111941)) (lf 15906218149) (lf 13758931085) (lf 3244321)) (node (lf 1237015) (lf 3557187603) (lf 13134550210374361710628) (lf 3162443)) (node (lf 105014032031895) (lf 8254906427) (lf 132507057627309) (lf 3539321))) (node (node (node (lf 10000343173) (lf 15435874339) (lf 10000343173) (lf 10000343173)) (lf 26940786647049) (lf 927851487757353094) (lf 137455464202430)) (node (node (lf 148437156880390) (lf 2064579) (lf 148437156880390) (lf 148437156880390)) (lf 11745419407) (lf 5436416017) (lf 3162411)) (node (lf 711652314142883974) (lf 1387137825643986964) (lf 13208337187768711561254) (lf 3539287)) (node (lf 10625612834976674545680) (lf 1432179320012849198) (lf 16175194287) (lf 105562780467216))) (node (node (node (lf 4765048839) (lf 131952670539816) (lf 4765048839) (lf 4765048839)) (lf 828755251310133384) (lf 119311039013063) (lf 3547567)) (node (node (lf 7674638256168252850312) (lf 131956831289446) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446957) (lf 22817570836) (lf 3359031)) (node (lf 119309428007061) (lf 1396149973036613654) (lf 66527500754985) (lf 3539301)) (node (lf 29140078370853) (lf 12819226783) (lf 132507192107185) (lf 10201096216))) (node (node (node (lf 40134925950981) (lf 12214362166) (lf 40134925950981) (lf 40134925950981)) (lf 1532079) (lf 1925327) (lf 3227925)) (node (lf 3556941843) (lf 106114751766673) (lf 761937) (lf 3440961)) (node (lf 981886983818403986) (lf 101717107875993) (lf 1007723) (lf 3408241)) (node (lf 99517413499013) (lf 1597507) (lf 1859763) (lf 10469531676)))) (node (node (node (node (lf 1597575) (lf 1925278) (lf 1597575) (lf 1597575)) (lf 127005875314855) (lf 1026932878649893058) (lf 1153060609606910172)) (node (node (lf 110512261243017) (lf 13422362691) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 14027448519) (lf 3260709)) (node (lf 1677910023) (lf 12282405043) (lf 129757741859012) (lf 3293515)) (node (lf 855771900802154638) (lf 1126004372998078618) (lf 8855504637150434525356) (lf 3277179))) (node (node (node (lf 11074117765) (lf 983075) (lf 11074117765) (lf 11074117765)) (lf 10920940892388331929608) (lf 44535120453701) (lf 141304224686273)) (node (node (lf 96217938911367) (lf 15772221512) (lf 96217938911367) (lf 96217938911367)) (lf 16040452239) (lf 114912858284177) (lf 3309867)) (node (lf 18143619751945) (lf 101167217918116) (lf 1108016365720846502) (lf 3473761)) (node (lf 88521357598865) (lf 106115691372719) (lf 16040714415) (lf 9664552976))) (node (node (node (lf 11208351879) (lf 105565196386356) (lf 11208351879) (lf 11208351879)) (lf 368675) (lf 7969930299079227113608) (lf 3326217)) (node (node (lf 3422724115) (lf 16108052592) (lf 3422724115) (lf 3422724115)) (lf 62126769446929) (lf 1777864) (lf 3522871)) (node (lf 7969822186296669536392) (lf 105015642742935) (lf 62129454227497) (lf 3457383)) (node (lf 55528088969221) (lf 35738356260897) (lf 1153054011731837104) (lf 126454038577176))) (node (node (node (lf 79790579942186610048679940) (lf 126456051843126) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1417261) (lf 5436448837) (lf 3326231)) (node (lf 1946329093) (lf 132504104607913) (lf 1859683) (lf 3178821)) (node (lf 85837127663781805736280076) (lf 106115288604825) (lf 2056427) (lf 3506545)) (node (lf 1026915284316102788) (lf 1614019) (lf 2023607) (lf 10469859356)))) (node (node (node (node (lf 1409359877) (lf 11274616867) (lf 1409359877) (lf 1409359877)) (lf 127005875298439) (lf 1630279) (lf 140754468831452)) (node (node (lf 86321394720901) (lf 876611) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 13893165199) (lf 3227943)) (node (lf 10256632912558071889926) (lf 12282388627) (lf 129757741613220) (lf 3391829)) (node (lf 35736342732825) (lf 35738221977629) (lf 62129856897071) (lf 3383707))) (node (node (node (lf 7231862348606289805445) (lf 105564391079976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318121824393) (lf 57729259986953) (lf 3195139)) (node (node (lf 82209907429028706310520840) (lf 126459138850916) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 26941189333009) (lf 941365585509941392) (lf 3227955)) (node (lf 1261025489527668744) (lf 101167217803412) (lf 62129454243941) (lf 3195235)) (node (lf 106113677893785) (lf 12953575599) (lf 62129454063665) (lf 16912613392))) (node (node (node (lf 13356032135) (lf 125356405981236) (lf 13356032135) (lf 13356032135)) (lf 483375) (lf 972891882211803272) (lf 3326223)) (node (node (lf 10403111059) (lf 2064619) (lf 10403111059) (lf 10403111059)) (lf 97318524493969) (lf 1126020867820241050) (lf 3326269)) (node (lf 155035032059931) (lf 9076626847213796245654) (lf 66528037642313) (lf 3309933)) (node (lf 88255274378863047984037892) (lf 1441187619047702560) (lf 811059) (lf 10201530392))) (node (node (node (lf 84122371432583) (lf 12214796342) (lf 84122371432583) (lf 84122371432583)) (lf 4094009381) (lf 5167947789) (lf 3473689)) (node (lf 86321931657363) (lf 8855301943827497320616) (lf 1053968771944571074) (lf 3227975)) (node (lf 121506572230797) (lf 864792845495894168) (lf 62129722466349) (lf 3539315)) (node (lf 56628003282983) (lf 1613893) (lf 3080313) (lf 16912711708))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21f2304c56f0c11 0xd82473c8770a8e 0xcfa1acc3590bce 0xd720f7c10b03de) (w 0x7a419f4361862e 0x7d2475c10b11d3 0x9d2476c105020e 0x1d221dac3b5077e)) (q (w 0x3d419643bf8f3a 0x1c9a477c30b0e93 0x1c1638288f18f3e 0x19e4479c79f0d9d) (w 0x3d418581390696 0x23de15b80bc91eb 0x23e62f385ef0a6d 0x19e247dc1190271))) (q (q (w 0x40c0c248fd91e2 0xd5411348ff82c6 0x161442f4355855a 0x20fa480c86710d6) (w 0x9d2481c37506e6 0x14aa1d9c3b3077a 0x18cc30d43bd89f2 0x1e7c38e49058c16)) (q (w 0x1e7437649078e4e 0x224c1bb88509213 0x2436305861a9217 0x1782399c79f0e65) (w 0x21423bdc6510ef6 0xf3c13a490f86ea 0x244e2a385c89223 0x224a48ac3c10c51)))) (q (q (q (w 0x1caa48bc8e50c66 0xd6248cc7570eea 0xf341ae491b879a 0x1e7438f491d8bee) (w 0x21b2490c735123f 0x20f2491c83f06de 0x248e491836d06ee 0x1f2c3e3836b0f99)) (q (w 0x1ccc39349259246 0x1cce39d87388e4f 0xe440b047398de2 0x242e48587de82c3) (w 0x240c3e383710f99 0x24a64878868924f 0x9d2495c60b0c31 0x24b60f181eb1186))) (q (q (w 0x47a497c1bf0fc5 0x23cc37546758cea 0x24ce2f383389263 0x9d249ac10702a1) (w 0x6c40c8493785d2 0x24ee36783489273 0x187249ec30b065d 0x2506270893f8af2)) (q (w 0xf824a1c5850c3d 0x7ec1a449459262 0x215c1bb883a928f 0x1cc438b49499206) (w 0x252e13384630d6e 0x25362b985af04e9 0xf9a4a7c31b0671 0x192c35c495185ee))))) (q (q (q (q (w 0x1e743c246b984ce 0x25562ff89538d8e 0x17dc1ae4957927a 0x256e10a835892b3) (w 0xed41f343b98772 0x6c40a9495d83c6 0x25860d8880292bf 0x258e41d836f10a9)) (q (w 0x258c1ba83691079 0x1f9c1b787ea92c7 0x116c242845c92cb 0x19de325867692cf) (w 0xa1c13a4969823e 0x25b63ce86c692d7 0x21e2455c8ab0035 0x21fa4b7c84b06de))) (q (q (w 0x162c30f497186de 0x1cec365497389d2 0x25de19789758e46 0x25ee1858979899e) (w 0x25f63a587750e41 0x13d24bfc50f099e 0x154c3ea49219242 0x83c1ac49818fba)) (q (w 0xf161e282749307 0x1c8a268c92109a1 0x15e430f47238e76 0x1bbc3c48786930b) (w 0xf844c3c5fd0f0f 0x262e48f87849313 0x1d424c6c5ff099e 0x17dc1af498f8f3e)))) (q (q (q (w 0x1ade35b82669323 0xc0a4c9c21904a1 0x94412783cb050e 0x94a181c21706b2) (w 0x203400d499585da 0x94c14785d6901b 0x266618b8338932f 0x1a9a4cdc2f704a1)) (q (w 0x1b1e363899d8f3a 0x4140ad499f8466 0x268e0e682329343 0x1892384c7890e11) (w 0x1e0432049a58c16 0x16624d3c00d0d66 0x26a628b851b051e 0xcaa4d5c5ed0c5d))) (q (q (w 0x1e0438949ad8616 0x26c618b833a935f 0x1c1a4d9c1ad09e9 0x110c4dac71f0f3a) (w 0x26e62c88516936f 0xd224ddc5910a31 0x75428749bd8616 0x19263258648937f)) (q (w 0x192e326871f0991 0x145a4e0c31d0be5 0x1cb24e1c4c907fe 0x271e36a89c58e76) (w 0x26624a7c103129d 0x75411949c98206 0x9d24e6c5571397 0x42c4cc49cf863a)))))) (q (q (q (q (q (w 0x139407c84cc93a3 0x7542ae850e93a7 0x275e309827493ab 0x1c324ecc9c70699) (w 0x276e355870d8e76 0x158c2568237088e 0x193c34149dd85a6 0x277e20184c88d07)) (q (w 0x13d24f0c0f10fd1 0x6d41f449e3894a 0x190c320800c93cb 0x190e328893a8c83) (w 0xf9a328c99d0e3d 0x133249dc2ad054a 0x12242cd499d8e3e 0x64a2cdc5d70bb6))) (q (q (w 0x100c42f49e782ca 0x100c43949e990ba 0x273c1ae49eb90ea 0xc5c19b49ed843a) (w 0xe4e1c985f293df 0x1b5a356c64f0d59 0x84c13a46d78c9e 0x12b42b1844693e3)) (q (w 0x27d607a893c93e7 0x1b324fbc16504e9 0x269c13346cd8c9e 0x27e619085f2934f) (w 0x99a4fdc4ad0885 0x1c4c23146b38d66 0x1dce3ba87728e27 0x13d42e589fd8e6e)))) (q (q (q (w 0x100c2aa844293ff 0x18440b384de9403 0x273616989cc89bf 0x1bcc2e5864f0ef1) (w 0x280e07a832e8c9f 0x19fc385c7750e15 0x278607a89e0940b 0x4fa071c0e30645)) (q (w 0x26d42674323940a 0x281e184833c940b 0x27ca504c6ef07c1 0x1462191c0750646) (w 0xffc2674a0b8b26 0x283e48f867a941b 0x32508c4e30991 0x267231dc63d0c76))) (q (q (w 0x1394266463d8c9a 0x267618483368c9b 0x1aa2509c0e90671 0x285633f86a98eea) (w 0x46447d88fd09a9 0x27664ec84d4942f 0x275a50cc6cd1405 0x283c09c49d78aee)) (q (w 0x7245014a1b899a 0x130c2f94a1d838a 0x28861ff84c8943f 0x19f2511c1150279) (w 0x4e4377867d8f12 0x289630586268ddf 0x24261f189090e3d 0x4f2513c0630279))))) (q (q (q (q (w 0xf3431748fd91fa 0x1a163c886849453 0x13d2515c3c70c5d 0x21c06547398e72) (w 0x28be3cf86a4945b 0x1b3c4de4a318d9e 0x274a367c6eb0f3e 0x13323cfc4e51242)) (q (w 0x27c5164a3381d2 0x184e3098a2a945b 0x1352515c10f09a9 0x24721a8c351138e) (w 0x26ae09383cd1356 0xd3a4e3c0e10989 0x8ca498c3e11262 0x1bbc1f14a358d5a))) (q (q (w 0xcbc2ef850c8ddf 0x8dc50a813e946f 0x17ca51cc0750ac6 0x11c42ba88a3138e) (w 0x164c1da49c78aee 0x28ee305861907d2 0x18642f68287066d 0x2840c54a3d8516)) (q (w 0x29062d98274947f 0x133a4dac9b50891 0x246426a4a438806 0xc640fb8336948b) (w 0x1e743a94a4784d6 0x36c01c88aa8ea7 0x292618b833913de 0x14da382c7050889)))) (q (q (q (w 0x1e243b84a4b89fa 0x1d5629687550b86 0x1084266890709a9 0x1cec3ac852e8f13) (w 0x13541a8872d0bbe 0x1cb64be850a86a3 0x1c7a3abc7750ead 0x133427c852f0ea6)) (q (w 0x1d4651787508e3f 0xcfa3a5c7750e95 0xbbc1d94753820e 0xae23acc3e907da) (w 0x8741ad4a2f8166 0x293e4788782949b 0xd6a528c165072d 0xcfa529c5f70776))) (q (q (w 0x14d2018c02f0062 0x262c2664a558b3a 0x153c459498b8bf6 0x7c44634a578aca) (w 0x296e2c2861894b3 0xc644b5c2a712d5 0x29761f68339067e 0x14e252fc5ef066d)) (q (w 0x297c28c4a618bea 0x29962f7833a94c7 0x2312324c6490019 0xf12533c5610ab6) (w 0x7cc19d43c58796 0x29ae158835a94d3 0x17dc30583cb0c4e 0xd84156835e8797))))))) (q (q (q (q (q (q (w 0x13e429642ad862e 0x29be3c285fa94db 0x1bca538c59d0c5d 0xf141b046f38dea) (w 0x29d627c852e94e7 0x17dc5394a778842 0x1e8416a87dc94e7 0xeec2fb836094f3)) (q (w 0x128e05a84a294f7 0x29f63df82d511c5 0x29fe02980570191 0xf82540c49708bd) (w 0x275a541c5ff0f0e 0x2a1631686290b5e 0x103423189af0df1 0x15942b088b8935f))) (q (q (w 0xc5c093891c950f 0x2a2e17883ec9513 0x275c13a83c70c51 0x17b42b88618951b) (w 0x29761f4833914ba 0x18ae31585e30c59 0x18b645e84031191 0x2a3e01b828d03ed)) (q (w 0x10ca47bc4a111ed 0x15cc2dc443387f2 0x13fe1fe84fe8b73 0x105a217c3f9085d) (w 0xfec262441787ee 0x10761fb841c87f7 0x106a20cc3f70831 0xfe4218441b87ee)))) (q (q (q (w 0x13162b885968863 0x38a2cbc5710b31 0xd9453d40e3872a 0x16661b48a88872b) (w 0x16022c1c5690b05 0x71c10645818ad2 0x82e0e3820a841b 0x103218ac1c90629)) (q (w 0xfcc213440d87e2 0x7760e281dc884f 0x16922d1c56b0b45 0x15ac2d045a58ad6) (w 0x13ee2b684fa8b43 0x7820efc1c503bd 0x4b41dc41e1838a 0x264e04289928773))) (q (q (w 0x29da516c1bd1459 0xbb44cb4a778a86 0x27b62fc89ec932f 0x323acc1bb0eb1) (w 0x18fc00646478c8e 0x36322800c8c7f 0x362322c66701b1 0x19ac06c46678cd2)) (q (w 0x19a6357826681b3 0x99a335c6b104cd 0x1afc18a42678d6a 0x1ac636083148d5f) (w 0x118a18ac6c30629 0x1c4423146b58e1e 0x1b0638a84628d7f 0x118a361c71708c5))))) (q (q (q (q (w 0x1c6c24144638e32 0x1c3e3a084fa8907 0x13ea388c74509f5 0x1d0c27d47158e7e) (w 0x1c5e3be85e089f7 0x18222f0c77f0bc1 0x1e6c30447198f2e 0x1cfe3c986088e37)) (q (w 0x1912304c7990c11 0x1e7438b46458f3a 0x198e3ba86628e2f 0x1a02241c7750905) (w 0x1cec33346818e76 0x1a2e37a868a8ccf 0x362332c6f50cc9 0x1e4437040d98dea))) (q (q (w 0x19a63c886688dc3 0x1a4a35ac7910d69 0x1e5431f46938f2a 0x19ae3ca866a8c7f) (w 0x1c5235fc7950d7d 0x1e5439f46f58f2a 0x19563c086548e2b 0x1a52337c7810cdd)) (q (w 0x1e0434f46958f02 0x1be63c086f88d3f 0x1aba37fc7810dfd 0x1e0438746af8f02) (w 0x1a5e3b386968e1f 0x99a006c7670019 0x1d9c36042678ece 0x1c0639887008d83)))) (q (q (q (w 0x1b0a323c7310c8d 0x1ba437346c38e62 0x197e374865e8dcf 0x1a2234dc6e90d35) (w 0x1ba435146898dd2 0x195e37486568d47 0x1b7a339c6e90ce5 0x228c00d46df8dd2)) (q (w 0xfde1fb801a8dd3 0x6a398c8290035 0xfe400d43ef87de 0xff61fe801a87f3) (w 0x6a233c4670035 0x221400d473b9086 0x1d06457801a8e7f 0x6a3a1c8a70035))) (q (q (w 0x227400d474590e2 0x1dd63e8801a8ecf 0x6a3bec85b0035 0x64239401b8fe2) (w 0x4e00984728033 0xee200bc01708e5 0x72c38843b986d6 0x13ee0e584fa88e7)) (q (w 0x1c3a37ac1cb0de9 0x27b41ac470f8396 0x1dfe1b8895c8e23 0x28da3c0c6331475) (w 0x261c1f1479183aa 0x1e560ea85108f27 0x4c00b80191155 0x48c1fb479791b6)))))) (q (q (q (q (q (w 0x48c45547998252 0x17e429c479b8252 0x7e23e8c2170f3b 0x8644c9824f050e) (w 0x17f44a9832c8fe3 0xc6c19d48298616 0xf144ac484383d6 0x21c63c383de90b7)) (q (w 0x17f2442c39f0f25 0x11f44a5487190e2 0x1434287856904fa 0x228e2d385d6913b) (w 0x269431482b507a1 0xb5c4c443d18c16 0xc5c0f4833a914f 0x219c2a9885e915f))) (q (q (w 0x21d42a9887c92b3 0x154c2af88b092bb 0x23242a988e2930f 0x15042a988ce9313) (w 0x21742ac885e9327 0x23242ac88bc93db 0x4a4091873a946f 0x1e1e3c385fe9477)) (q (w 0x14dc2c4821313ad 0x17d42d388a30c4e 0x85c29b4a7b89fa 0x13f4548c5a71513) (w 0xe419b4a938bee 0x291e5238319152b 0xfa451e82a704ea 0x62a54bca5d07da)))) (q (q (q (w 0x112254cc33f151e 0x283c2654a9b895a 0x124414784c4953b 0x179c30c861b066e) (w 0x247c2674a9f8bc6 0x2a8e30586289543 0x7da552c59d0b85 0xcdc19c8039051e)) (q (w 0x2a9e30f861b0bda 0x291e18c8a470671 0xb8e17782e304e9 0x118a177c1110c81) (w 0x80c5364aa98956 0x13d44a085ca9557 0x2ab618c8a509283 0xb8e1f582e30c1e))) (q (q (w 0x2abe2b4856b0b85 0x2ac60e381c50465 0x2ace40881bb0f65 0x160e361875f0b05) (w 0x44455ac3130695 0x2ade28187168223 0x2ae62b08557118d 0x201a4c2c4e11309)) (q (w 0x28ca55dc3bb0782 0x99c36d4a3389c2 0x6439f46db874a 0x112255ec013002e) (w 0xd3255fc0750806 0x2240684ac18402 0x18cc5514ac3813e 0x2b1e2bc85c0958b))))) (q (q (q (q (w 0x342564c3c107d5 0x27c0448013096e 0x2b2e1b2835c8113 0x20b2566c4ab09e9) (w 0x2b3e0e281cb0a1a 0x2a8a08ac11505dd 0x1b92177c6330782 0x1b961c283ad04ce)) (q (w 0x1322568c4bd1585 0x18cc4954ad387e2 0xcf418b837e95ab 0x1d6c2c04ad7867e) (w 0x9f456cc5690d6a 0x2b2631a8ac895b7 0x1aee16d86690d75 0x160256ec0290a21))) (q (q (w 0xd9419c4adf84fa 0xf245174ae1862e 0x169c31889a4945f 0x2b961e68aa295c7) (w 0x281a573c5a71349 0x15b42864ae9839a 0xa6414b834e95d7 0x2bbe27c871695db)) (q (w 0x2b22578c1bb1591 0x73456b4af3836a 0x136026852e95eb 0x2bde14d829714d9) (w 0x2be603580f3027d 0x143457dc74b0f15 0x13257ec4f90c02 0x1a0c3c7404d8096)))) (q (q (q (w 0x2c061c783ac95ff 0x2b72581c0750469 0xd944f74add83ae 0x11ec2408510960b) (w 0x1c4c0758640960f 0xcf42f6861a9613 0x2374482888c9617 0x18c43198890961b)) (q (w 0x238c31a8894961f 0xd9419f4b0f961e 0x2c4e240850a9623 0x176258ac6310ff5) (w 0x13e40264b17897a 0x2c6e25e84589633 0x2b2a575c56915d5 0xf41fb4acb862e))) (q (q (w 0x2c7e2c681f6963b 0x8d2511c0651445 0x11dc2644b21804e 0x18bc2d386389647) (w 0x1ac11c4b258c52 0x1e2c3014b2783ae 0x285411c4b298d52 0x1c343c64a15827e)) (q (w 0x2af64478abc9657 0x192a596c1cd0a21 0x179c19e4b2f88ee 0x15a42b6850a9663) (w 0x2cd63ab878a9667 0xce259bc58d1255 0x18c44864b398612 0x2a1417883ea9677)))))))) (q (q (q (q (q (q (q (w 0x2cf631a83c1036a 0x2cfe15e82c70d6d 0x18a25a0c631166d 0x182c3188b37078a) (w 0x13a427387969687 0x2d1e307861c968b 0x2a1631a83b51509 0x11223a8c751046d)) (q (w 0x1e5a5a4c67f0e16 0x6ec1f54b4b88ea 0x12e43cb41bb85f6 0x183c30c4b4d896a) (w 0x9d42c68618969f 0x2d4e00b8b1c96a3 0x1a925aac5e90a6d 0x1d4429746438c86))) (q (q (w 0x1d462a284f90406 0xbc617882e504e9 0x43259bcb370769 0xbc41f341818302) (w 0xcf4547818496af 0x6400b874296b3 0xc6419e474391ae 0x259c20e845a96b7)) (q (w 0x2d7639e84f492cf 0x14e429a82b10441 0x19f633e8a0896bf 0xce227fc57509fd) (w 0x80c1194a09952a 0x62a5b0c1cd152b 0x138430d4b6389d2 0x16bc1e7862696cb)))) (q (q (q (w 0x29361e48a4c96cf 0x2d5a0bfc17f0195 0x2c7c19b4b57948e 0x178c2f386191412) (w 0x2da605a8796963f 0x132221ec43d0279 0xd225b5c74d0e46 0x168a5b6c3ab040e)) (q (w 0x73419d4b6f8ec6 0xfc4221889696e3 0x169c2ec4b7387e6 0x2dde107835a96eb) (w 0x2de648f87850bfd 0x3cc2654b7b95a6 0x1ccc3c64b7d8816 0x2e06087835896ff))) (q (q (w 0x2f25c1c1070671 0x2e160c981910566 0xd424981830155 0x2ae06580cf0512) (w 0x185a0c1c3fb0be5 0xeec1f442898b0a 0x211c2a9884e8927 0xf9c2e78ad4970f)) (q (w 0x18cc2494b89944a 0xac429982248927 0x21c0ad453380be 0xb5c25989fe9717) (w 0x17244fe84f4971b 0x18f6074863c93fb 0xfa25c7c2ab0601 0x2122545ca8b076a))))) (q (q (q (q (w 0x2a7a5c8c8450a9a 0x299428d4b1f963e 0x2e5625284589727 0x1bde31d86f70819) (w 0x17b45cbc8f70c5d 0x2e6e2af884e9733 0x1e7a5cec3c107d1 0x13f428c479f834a)) (q (w 0x2e8627e8516973f 0x2a8a535c2b514d5 0x2e225d1c5f70776 0x16c1124ba5966e) (w 0x2ea615d85c2974f 0x14ba5d5c28315b1 0x6d45ce49199232 0x150c201897e973b))) (q (q (w 0x23c426a4bad89f2 0x2ec6155862a975f 0x17225d9c72d099d 0x100c2654bb585ae) (w 0x13e429f850c976f 0x71c0e483489773 0x2ef608c84d49777 0x2ef4527ca4f0bfd)) (q (w 0x4d45d74bbf87e6 0xfcc2ff898d0f06 0x3d44c64baf87e2 0x21ba5e1c3f11783) (w 0x23cc3c14bc5977e 0xd2c5e4c5ff178f 0x2a7409c4bcb8616 0x268604589a0953b)))) (q (q (q (w 0xcfc19c831b1639 0x1fbc0b3880a979b 0x2f460d58138979f 0x2ef25e9c0f5099d) (w 0x25d41964bd587e6 0x2f662d7862a97af 0x2f6e31582b7032d 0x18025eec7830bfd)) (q (w 0x2f864788bdf8f06 0xfc41f9855f13f5 0x2b4c2728bce97c7 0x2f3e2ff8785123e) (w 0x22a25f2c2670e31 0x10a429a4bcf979e 0x65a5f3c5f50b62 0x9d400983cf0176))) (q (q (w 0xfbc0c580a5014e 0x1fbc0b281b102c6 0x135427084e5021e 0x1e0c48f88f115a6) (w 0x26342ff80e90f0a 0x2fa61f888a107e6 0xcfa5f5c55b0a1d 0x2fbe1ba8bed83d6)) (q (w 0x2fc62fa85a70c49 0x2f3e4058bcf17d1 0x2fa600c801307dd 0x2dea5f9c0f90659) (w 0x2cac3004bf589c2 0xfc40ea8bea9657 0x13945694beb87ea 0x7ac1b8833e97ef)))))) (q (q (q (q (q (w 0x2fee2c2892a97f3 0x2f3e5e78bc50f9d 0x24aa5feca751135 0x164430e4bff8b26) (w 0x28d651a874e9803 0x1352601c60b16cd 0xf3c0cb4c0587e6 0x2440a84c078166)) (q (w 0x2f3c4544c09836e 0x302e16883e0979f 0x27ee1f883f313f5 0x30364dd84190a35) (w 0x65a5e9c3f117a5 0x18cc4564c0f824a 0x2f8c2af8b2a9823 0x2f8e60888829657))) (q (q (w 0x65a608c0e91319 0x228405880a11222 0xe9c05681969223 0x1ec416b8a830182) (w 0x22940c5809b1222 0x1fbc31881b102ca 0x13c427288ad01d2 0x2b4c26784e109de)) (q (w 0x23c4602880b021e 0x1e143c18665123e 0x2efc2ff87cf0f1e 0x22a45e78be307e2) (w 0x30440a9409b90de 0xecc1f240c187e2 0x22b45fa890c8f63 0x298204dc09b1152)))) (q (q (q (w 0x21be21684fd0432 0x1802488c30b0e2d 0x5c5f44a618ab6 0x1e1e3c383e2979f) (w 0x2f3a5a7c585169d 0xa442cb4bcf9142 0x2fa627e851a97c7 0x17225ebcbd7099d)) (q (w 0x43c1a54c0585a6 0x2dce2778b729827 0x22a260aca0f0275 0x12d42ed4bc5978a) (w 0x177424c85d6982f 0x300e3188c029833 0x306e040808b07dd 0x30762708b790991))) (q (q (w 0x93a5facbf51151 0x30440c34c1f8432 0x1f3c04d83f10362 0x22a44058bf5178a) (w 0x1e1448f8bf68137 0x202a5e2c8a90bfe 0x2f143f74bf58362 0xc744b5409b8136)) (q (w 0x93c128835f06b2 0x226c420821706de 0x26c450854d0aca 0x306c18f835e92d7) (w 0x159444d8841042e 0x202a5e2c09b0a9a 0x13525fbc09b0b32 0x17e444d4a4f949e))))) (q (q (q (q (w 0x308e10b824e9843 0x1534420889b03da 0x1352612c09b0aca 0xe9c1ee4be197c2) (w 0x2f861f98be0984f 0x49c4054c29821e 0xf143884c2b8136 0x145a388c09b1142)) (q (w 0x16cc4fb4c2d851e 0x146c3178193185a 0x22b43f7860b17ea 0x17fc3c2891f13a6) (w 0x2fdc42c880b079a 0x13f404d85f91142 0x25aa4fbc8a91856 0x18c430b496b978a))) (q (q (w 0x22945e2c60b0b0a 0x2b4c27089fb115a 0x1e143c6891f0e1a 0x202a4fdc54d0bf6) (w 0x182c2fb862f079a 0x263c29588ad0b3a 0xfd41f985fb0f06 0x173428b452b8136)) (q (w 0x17b42f786290c5e 0x17dc40583cd123a 0x2294420836f0136 0x26c29585470a9e) (w 0x22a44fb889b1856 0x7ec10b8bfc8b9b 0x202c5f5891b1082 0x13545fb810f10b2)))) (q (q (q (w 0x1e0c1df88f1131e 0x22a42a985fb0f0a 0x173444c809b07e6 0x202c2d389aa93ef) (w 0x229444d809b0bf2 0x7ec48d880a9357 0x263c26a8a75021e 0x150404d83f311e2)) (q (w 0x26ae4d5854117be 0x173444c89f71152 0x2fac57d85fe93ef 0xdbc42c88a91082) (w 0x226404d89f706d2 0x24fc45645cd8b9a 0xefc569850b09c2 0x27de1fa83f1123e))) (q (q (w 0x1e1257dcb350bf5 0x29ba4fbc5fb13ee 0x55a59acbeb077e 0x85c1af41579822) (w 0x1534610896a97bf 0xad413a496b8136 0x79c1af8359063a 0x2fae04d88a1042e)) (q (w 0x247c3868b730991 0xfc42fd87850f1a 0x25ae454889712d6 0x22b45b9c4e10c39) (w 0x18143c2891f0992 0x22945e785610c22 0x14541f885a70b62 0x17344b5840f1152))))))) (q (q (q (q (q (q (w 0x112c22681568c0b 0x55e45485cd07e2 0x2cac24285d91149 0xa1c0ab88970832) (w 0x22a430285350e22 0x26c3cc84fd0bf2 0x1c420abc5cd0a2a 0x1e6445684fd1416)) (q (w 0x55e04d81570b9a 0x2fac18f8c1b049d 0x210410b853706be 0x17e42e6879902ae) (w 0x25aa0abc4fd0136 0x30a42e681570826 0xcc2098897184a 0x55e45485cd02ae))) (q (q (w 0x5444fd8453112d 0x2fd445485cd02aa 0x23c426780e91456 0x1e143c187ef123e) (w 0xfcc5bd85ff09ca 0x1216454889b07e2 0x18160f581010675 0x22a20abc1570909)) (q (w 0x182c0ab889913ee 0x22a44d58553115a 0x22a20abc1571132 0x21641b78841166a) (w 0x121604d815706d2 0x172a388c38f07b9 0x1dcc2bc896b89de 0x2f1445282d30f16)))) (q (q (q (w 0x21041f884c909c2 0x22b41b6888306de 0x22a43018785123e 0x121444c809b02ae) (w 0x1384456860b0c3a 0x180c3c2891f0992 0x7d2242c3f11152 0x5a407349ab851a)) (q (w 0x14d42d48bcf0986 0xfbc07f8153089a 0x15844528353043e 0x226c27e85f9081e) (w 0x225c20987990a9e 0x12142ad88990aca 0x55c454836f1082 0x302073c5cd0136))) (q (q (w 0x13f42fc8539089a 0x104c3cc854f1136 0x156c44c8565112e 0x22a41b78841090a) (w 0x39c2e6809b02ae 0x263407c87ef17ea 0x22a41b4885907e2 0x14d2060c09b02ae)) (q (w 0x13f4060844b0b4e 0x229444c889b0bf2 0x15842ad854f112e 0x22a442084850aca) (w 0x26c2e6815706de 0x3045e187ce8183 0x55e1c783de81cf 0xd8a0b4c5f71451))))) (q (q (q (q (w 0x26c21a9c5f7079a 0x284a1f7c36703d6 0x26c225c365062e 0x121607a88fa889b) (w 0x17364eb83c71559 0xb9e17982e704ea 0xd341d480d5134d 0xcda179c34916da)) (q (w 0x24da3ccc1eb0632 0xb8412847ef85ba 0x17e41ad48978426 0x127402a84329137) (w 0x107202ac45508be 0x17d429a49378076 0x1084116844493ef 0x120423149fb94ee))) (q (q (w 0x27062fc89c08903 0x7d229dc5f50a75 0x13f43e84a29807a 0x128e25b84a2955b) (w 0x9d2595c1ad0f49 0x3ec3244b35968e 0x643ba4b4781de 0x2dee3ed8013002e)) (q (w 0x2f0e2a6855f119d 0x1d0e46b80130e85 0x135a4afc12512bd 0x2f3e0a881550126) (w 0x77a5f5c5e90c31 0x191c34a811d1582 0x1c6a560c6b70d66 0x1b3438b832d168e)))) (q (q (q (w 0x149c300878f0f0a 0x2f925faca4f0a46 0x149c38b8bf5073a 0x2f962ff8785149e) (w 0x2fd615b84a10b71 0x23c41a6804f09a9 0x4743c787830dae 0x2ff608c834c97ef)) (q (w 0x20b2608c6c30c11 0x153c2a0881f07de 0x4e457f86009837 0xce406d87309843) (w 0x1cc40848a68984b 0x30a618b81290246 0x14ba522ca450a5d 0x30ae0e581c70842))) (q (q (w 0x72c0e284030a1d 0x7140e38b02985b 0x30965048c249607 0x3a40a08c210f89) (w 0x30b20a0c19b021e 0x30b62fd8785077e 0x2e8a617c3a71505 0x4244574c318c66)) (q (w 0x48c39848af86ce 0x30d64578c338252 0x29ca61bc3671361 0x30d44198c3703c6) (w 0x4243984c3786ce 0x85461b8c398202 0xc5c2fb8c3506be 0x13fc1c94c3586ce)))))) (q (q (q (q (q (w 0x20cc0f181eb04ea 0x30de1b389ee8727 0xab406e8393066d 0xc5c1af821706c2) (w 0x2824398436186ce 0xc5c1af821506c2 0xbc127436186ce 0x4b4400439383d2)) (q (w 0xd5c1c987311877 0x20e21c9c0db06ce 0x20d428f8c3d8b0a 0x30842a08547105a) (w 0x2c144124c3f833e 0xec08587e5187e 0x85c398882f03d2 0x36c1c9835b00b6))) (q (q (w 0x20dc18b8361021e 0x3a461a87c506ce 0xd9c4cc43618bee 0x4ba1b0c3610727) (w 0x2a3a06fc21501be 0x3342ec84590a2a 0x107c41a87a7097a 0xb4c16880631056)) (q (w 0x2ac411a8b030a5e 0x1e3c3c186ad131e 0x72c0e281c70c06 0x49c40040cd903e) (w 0x17dc15687c5025f 0x292e10e8a4a8a2b 0xace15382b30199 0xaec53580cd1049)))) (q (q (q (w 0x18043c786ad1562 0x207c28a88370bee 0x2b8418b833b06c2 0x28bc40040cd855e) (w 0x334417433b94d6 0x1c43d3833b043a 0x1ab455882350576 0x7140e386010f1e)) (q (w 0x14541b0881f062e 0x20b2066c8370bee 0x153c2ad882f1496 0xc5c2fb8a6b019a) (w 0x3361b0881f106e 0xc5c2fc8a4d1001 0x1e9c58b882a8677 0xb4421d8579106a))) (q (q (w 0x2b3c287852f05a6 0xefc4c78ab1046a 0x1e3c3c287830d5a 0xedc15388250bfa) (w 0x153c0e581c5038e 0x3243d342a78a02 0x1f94610819d0282 0x42c01787c50283)) (q (w 0x86c3988109006a 0xa9c1ad82af054a 0xcec417854f01d2 0x29ac1b0881f106e) (w 0xab406d810f062e 0xbc0a042a7819a 0x86c39880350216 0x153c07482af054a))))) (q (q (q (q (w 0x36c087833b105e 0x20dc1b0881f019a 0xa9c4168c290f8a 0xacc19b402f855a) (w 0xbc1ad83b7104a 0xa9c4168c290f8a 0x153c18b8a6b055a 0x207c41b833b105e)) (q (w 0x12f441a402f86c2 0xba01ac7a708b2 0x107c01a402f8bee 0xb44031882b07fe) (w 0x2c0c267852f05a6 0x247c4c78ab1046a 0x1e3c3c287830d5a 0x7140e3854f0c02))) (q (q (w 0x20941b0881f0396 0xda43e280e906ca 0x143201ac837005e 0x292c2ec882d0af2) (w 0x20d43d385ab097a 0xaec16982d11056 0x1ab41df8ab11606 0x72c0e2878f0f0a)) (q (w 0x292a066c6010bf2 0x156c41a882d0b56 0x20bc2fc80cd0ac2 0x207c41b8035019b) (w 0x1f141b2882506c2 0x2c0a01ac02f06d2 0x30f441641419652 0x12f42ec857915fa)))) (q (q (q (w 0xb442ce88350f4e 0x2ac429682bb05a6 0x1e3c3c186ad131e 0x20dc0e581c5038e) (w 0x504301882b0437 0xd41b0881f1836 0xd9441283690f8a 0x1f140668837005e)) (q (w 0xbc1b28369104a 0xbe1b0881f106e 0x183c01acb730991 0x145c0f883ff04ea) (w 0x247c41c85850a32 0xbc41985ff0f0a 0x20bc2ad882d09fa 0x207c2b088350a9e))) (q (q (w 0x1f92017c83706c2 0x247c07481070c9a 0x33641b86030f0a 0xda418b8339005e) (w 0xd9461d8c24854f 0x12f45ba42ad862e 0x86c41a882f055f 0xaec156882505a6)) (q (w 0x1e9c0a0882b1562 0x8d415387c500e2 0x71c301878f0d5a 0xd8440f802f038a) (w 0xabc3d342b3906e 0x7140e3823500e2 0x2ac416988350576 0x86c417878f0d5a))))))))) (q (q (q (q (q (q (q (q (w 0x5044158603104a 0xa9c41b802f0f8a 0xacc1ca8361103e 0x506156839480e3) (w 0xb4c41a8c3d159d 0x1c42bc8141104a 0x1ab45588785077e 0xbc41b86030f1e)) (q (w 0x29ba017c361103e 0xb4c5584071923e 0x16145cf41418ac2 0x1534416882f03d6) (w 0x2f1c1a6421b8ab2 0xa9e0e481c70c02 0x298a156cc391799 0xab2157c1eb0b0a))) (q (q (w 0x13f4127851b0432 0x157c10d8834855b 0x7240e38bfc8437 0x86c2b2881e8567) (w 0xcee0f88a0a8437 0x1f1408c8bc90699 0x71c0178823106e 0x17d451243618392)) (q (w 0x195c03c45158b4e 0x2ac42d182d10ed6 0x153c615852d046a 0x20d428a882f0b57) (w 0x1e0c356898f0282 0x2eec1d385ff0f1e 0xdcc40f88251792 0x71c1b0813106ea)))) (q (q (q (w 0x72c0e28009000a 0xbc411883704ba 0x140e385aa86c3 0x9740e581c50012) (w 0x1e0c4c7878f0d5a 0x71c269852e800b 0x16ae3c1898f0396 0x16ac2a082af1059)) (q (w 0xd8408c8005103e 0x1e3c36b834d0b76 0x71c0178823106e 0xbdc5ab42af8392) (w 0xd8441983e714b6 0x209415785fe8bfb 0x182c41b83a70bfa 0x17fc5e38bba855f))) (q (q (w 0x208c41b82af0bfb 0xe9c2fe42af805e 0x20dc157882f0a2a 0x20da157c02f1046) (w 0x7ac15645fd8bfe 0x207c417882d012e 0x15842a385531056 0x20d41b088370436)) (q (w 0xf9c412421b855e 0xd8455881410576 0xe9c35682af106a 0x17f43c786d71776) (w 0x86c0178823106e 0x14342bc892a855b 0x1e141df81cb038a 0x186a10dc5fd0436))))) (q (q (q (q (w 0x1e1448f8bef1466 0x17f430582ad103e 0xaca10dc21b105a 0x208c10d87c51792) (w 0x250210dc837005e 0xab616b84b3035a 0x3022157c1eb14c5 0x207c153810f019a)) (q (w 0x1e3c40086ad0282 0x1e2c3b982ad0f4e 0x208c2fd878d0e66 0x18c441a8837005e) (w 0x86c3058633104a 0xace08c87c4819b 0xbc41182a7019a 0xdd415940cd906e))) (q (q (w 0x50440f80cd0567 0x17ec153878f0d5a 0x18c44128835106e 0x86c01788230c66) (w 0x16cc10988f8819b 0x20cc3cc833704ea 0x1b5c1a682b303d6 0x7ac50585ff0f1e)) (q (w 0x207c417882d09fa 0x20dc2b085470aa6 0x71c0668631106a 0x86c01788230392) (w 0x3362468418805f 0x18a210dc3751811 0x169c2cd42a78bea 0x6e43d842b38c6a)))) (q (q (q (w 0x166e1b8879886c3 0x542017c02f1071 0x1cc22fec1290102 0x5441af808b063e) (w 0x4bc2fc82170bfa 0x10c62fe84350862 0x1cc62a68afb1855 0x305a3d8c59d0b81)) (q (w 0x255450e48338b5a 0x30b24aac02f1042 0x254c1974a1d8ab2 0xa4426249538bfe) (w 0x2ab44164a2f892a 0x1cc450e8431105e 0x1cc609781508863 0x10c6218882b012e))) (q (q (w 0x5540a8809709ad 0x208c1a6810f143b 0x20dc0e481c70862 0xf541f288248863) (w 0x54403182310576 0x2eec1a683a7021e 0x28ce0e281c9038e 0x145c619845302a9)) (q (w 0x20bc2c284fd011a 0x153c416882b106a 0x8d42ad85650ac2 0x1cc40e281c700c6) (w 0x1b341958a331046 0x207c2ff878f0d5a 0x20e40e281c90862 0x10c641b802f1042)))))) (q (q (q (q (q (w 0x1c5400286fd084d 0x504131800909aa 0x1c6a002c78f0d5a 0x98c005800912d2) (w 0x54c26b8435000a 0x1e9a002c8370f8a 0x1594168882b0126 0x1403182350462)) (q (w 0xd041b68825025e 0x1ab40e5877b038e 0x10c40e285ff0f1e 0x23c441b89550f8a) (w 0xeb2002c1c911e6 0xf4c1d186d90dc2 0x1441183791776 0x98c12e8257103e))) (q (q (w 0x17fc3c786cd0656 0x20844e98431038a 0x20dc4aa87c5005e 0x2b32002c1c911e6) (w 0x1c64360800989c6 0x2e418882704c6 0x20bc41685410b55 0x20d4318851514b6)) (q (w 0xd341d383d70016 0xddc41188251776 0x1ccc195800506de 0x17fc3c7878d0d9a) (w 0x20e40e281c70862 0x7243bd860711e6 0x20dc4aa87c50396 0x2002002c02f1042)))) (q (q (q (w 0x7244a9400b8362 0x3a40178821038a 0x274c3f2800b000a 0xbc41089550f8a) (w 0x2de441b8bdd106e 0x25f44ef4005906e 0xbe2fc8a4a8017 0x116a097c31d14a1)) (q (w 0x3043e74141883e 0x7161fa84fa8183 0x11ca0e3c3f50e1d 0xfd437a41c987ea) (w 0x8c624a8be28397 0x30212bc48b126d 0x2f4c060425d97aa 0xe8e3198bfe84c7))) (q (q (w 0x29d2218c6310a29 0x150458c44538a82 0xbee17d8af088e7 0x30227dc5f51521) (w 0x2ebc0604515977e 0x1b663188bfa8b57 0x1812240c5690901 0xdbc2fe460586ea)) (q (w 0x1b862a08afc8bfb 0x1fc237ac6330efd 0x157455f470f801e 0x160e2b485828e63) (w 0x2a2a3bfc5f71685 0x18d459b47a78c6a 0x1f3e2fa8b248f8b 0x2e223f2c6351749))))) (q (q (q (q (w 0x6d417147f18c66 0xc14134830685c7 0xc1e18d8604860b 0x1c3a302c5451555) (w 0x11e4597470f810a 0x116c01d896688f3 0x153c2ad88be9003 0x214404a87bc903f)) (q (w 0x1ecc2a087b49043 0x214404288aa8f6b 0x20960ea89569047 0x602413c1e31609) (w 0x118a0c0c00f002a 0x11142538069168e 0x118a415c0050886 0x13e44df482d89c6))) (q (q (w 0x20c600c8b52905f 0x62a41aca571721 0x20e630f8837945e 0xe1406a804d134d) (w 0x8cc197832b0532 0x1ab436689bd069a 0x14101830b0dae 0x8cc13d832a926f)) (q (w 0xc2c35686cd126e 0x190c11949378406 0x80c2a28af70546 0x35432346438c0a) (w 0x143c1a68029009a 0x25b41df88f3065e 0x26c18586a70d4a 0x15140ea84f90682)))) (q (q (q (w 0xcba026c0050406 0xc2c3668937003e 0x2b7a49bc3410136 0x143c286847d0b7a) (w 0x8d411989370e9e 0x1adc334875b009a 0x190c27c82030a8a 0x18142b581d50616)) (q (w 0x11f456c404d800a 0x143c28685bd04fa 0xd0404d89370e9e 0x8d411986050ad6) (w 0x16f627c82030a8a 0x15ac359857d0b45 0xcba321c0050eca 0x26d4264466983b6))) (q (q (w 0x1bde00286f68eb7 0x24de30684e70c35 0x1c2c3a589fb0a1d 0x277c38e8721131e) (w 0x2556270895389f2 0x20b2246c48d0c3d 0x144ef84cf168e 0x269e2fb8ae492d3)) (q (w 0x26d61c283870691 0xa9a4dfc1190275 0x14c24fdc60b0c66 0x166440e4a2f8096) (w 0x21ac3f088811467 0x29361ba8b829497 0x295e0408215049d 0x17ec531cb7f09e9))))))) (q (q (q (q (q (q (w 0x29d621084d494df 0x65c0cc81b102dd 0x46c189834c82df 0x2a4614f85a49517) (w 0x1431d866d01f9 0x2ac61ba8a1c9557 0x2e2a55fc27903c1 0x156445c4acd8212)) (q (w 0x18ba4c3c987118a 0x15cc5204acf8b66 0x2aaa520c5f50a7a 0x2b9608c811b023a) (w 0x2bc614b829f0b91 0x294e1b5821714a5 0x17042e4827d0b05 0x11f42be894a84fb))) (q (q (w 0x2bee002850f0a1a 0x1d2257ec703084d 0x1444e4749861a 0x18ee002863a913b) (w 0x18fa006c0050019 0x14324463f800a 0x190600286408c93 0x1ada323c0050c8d)) (q (w 0x1435c46b7800a 0x1ace00286b28d73 0x99a335c0050cd5 0x144a54267800a) (w 0x2c0e0028b3e9297 0x1b6a35dc0050d75 0x1458446db800a 0x1b9600286e49613)))) (q (q (q (w 0x2f9208ac0050229 0x141794b19800a 0x2c960028b4685e7 0x22aa002c0051581) (w 0x8541284ac181fe 0x4144554b298102 0x1a841054b2f81fe 0x150443b4b378c8e)) (q (w 0xdbc4404b3f90ea 0x191c35b4b438fc2 0x2d4e27e8a88968f 0x2d5e45e84af0f7d) (w 0x194a5bfcb2508c5 0x191c34c4b838c76 0x12b42e44b8983be 0x2e4660887169717))) (q (q (w 0x1e6c455808102b1 0x19242314b9f9342 0x13a42738b7a974b 0x2c0a5ddc61b175f) (w 0x2efe1ef83e30752 0xf4c3e3892712a1 0x2d043ed8a84978f 0x1e1431e833c950b)) (q (w 0x1f7c3708601039a 0x1f5c2a28a850bce 0x1f6c3e28431178e 0x15e448284e10c66) (w 0x26ba31ec7d515aa 0x13242558a85895a 0x14040cd891f14de 0x13141f5878501ee))))) (q (q (q (q (w 0x9a415585fb1316 0x3043ee85b90a8e 0x18f25e3c7d70fb2 0x18f6305863314b6) (w 0x13845dd8bc70f81 0x7041f54bbb8922 0x170c49382bb14f2 0x1e2c07487730672)) (q (w 0xf4c27685fb1316 0x14b20e0c7dd09c2 0x1b5c4c7834d0bbe 0x15e424881c0924f) (w 0x11b43ee85470bce 0x182c319859d1776 0x1f7c31e890515aa 0x18ac4fd87d7158a))) (q (q (w 0xf043e141c18c66 0x122c24641c18382 0x187c30684ec891b 0xa440c5463d8c32) (w 0xcb40138b8894f3 0xa2c1f54b898656 0x19d631f86748517 0xd6442d820f139d)) (q (w 0x4241b48a6890b7 0x29a61e2862e939f 0x2e925ddc39f17e5 0xec0ad4bc78802) (w 0x2f7a5e4c4190066 0x4641a54bcd8bf2 0x187c46f4bd38616 0x15dc30c4bd589c2)))) (q (q (q (w 0x17e45a94bdd8ae2 0x2f562b88bd496a7 0x2a225efc51f1185 0x17c29a4a898bf2) (w 0x2f8e2ba85730a6e 0x109a5f2c1070fb5 0x28225f9c7130dfe 0x13843c44bfd8bce)) (q (w 0x48c09486e89823 0x306e10189bc982f 0x262a612c4b314dd 0x18dc46f4c2981ea) (w 0x30b631988de9857 0x8da619c6830275 0x107c5ca4c358406 0x28d651a850c972b))) (q (q (w 0xc5c5658ba706b5 0x2e9e09286e89597 0x15dc2b886330c31 0x1b1c1954c3991be) (w 0x30ee2fa86268d8f 0x145a57ec64915f9 0x9b4514c5191452 0x146261ec5750ae2)) (q (w 0x4140a84c3f8476 0x310e2fa862e9883 0x311608081090dd1 0x5402e805902dd) (w 0x138430e88de988f 0xce407484cd1893 0xffc2018bde9897 0x11bc2174bdf8ae2)))))) (q (q (q (q (q (w 0x313e1e68816989b 0x31462b985770c5e 0x1754629c63111bd 0x2f8c6268c55897a) (w 0xbf417f85710ae6 0x17d461c827104da 0x15d42b989f6989b 0x30bc3174c4d989a)) (q (w 0x236c15d85770bea 0x30be61c888f0ae6 0x219408781070435 0x1e3c36b89bd069e) (w 0xf340fd887b0bfe 0x17d43178537074e 0x315e2ba85730aee 0x1ee43fc87db102e))) (q (q (w 0x30bc0d681a50356 0x313461c888f11b6 0x230c4968518985f 0x15d42b8827304e2) (w 0x15d42b98a88925b 0x2f965f287f89513 0x15cc2bb83a71885 0xdbc09383589887)) (q (w 0x15dc1ba8c4a989b 0x90c19e4c4b8ae2 0x46409c80e90672 0x223c1eb8c4b0fb6) (w 0x6ac4474c599872 0x73457d4c5b9872 0x25c318824f11ae 0x237c53a88b70c56)))) (q (q (q (w 0xefc45085670ae6 0xdd41d583a909f2 0x15041d38c5b0fb6 0xf8c61788cd11e2) (w 0x1e1448f892d18b2 0x1e3c37982bb0d06 0x30e444785f710f6 0x31762ff87830bce)) (q (w 0x41c26684e50ff1 0x22dc04b815101d2 0x3174087834714ee 0x66c62d87db06ea) (w 0x179c15d8c5907c6 0x247c3c786830de6 0x17dc43d898f0f0a 0x30e444785ff0f06))) (q (q (w 0x316e61788cd125a 0xf8462581ab0fb5 0x1bcc2f382bb18b6 0x17fc3c2891f0f1e) (w 0x1c5a62dcc39111e 0x159c13384f90e32 0xf7419583a903b2 0x23341858b6d0576)) (q (w 0x317661c888f185e 0x132401480ef0c81 0x18742708bf71316 0xe741cc86b311be) (w 0x159c2bb854118ba 0x1b3437988a10ae2 0xc2c5b68785123e 0x30e44478c2f119a))))) (q (q (q (q (w 0x237a62ec78f0dae 0xd628b83ff006a 0x316c4328c5d1186 0x1e1448f85f710f6) (w 0x15d42b885770bfe 0x15c42bb803498b7 0x1e1448f80358aea 0x172c46b4c5d8bfe)) (q (w 0x174e15d84a50ba6 0x17543dc84a51365 0x223c2b8857305f2 0xeac4a545d59872) (w 0x190407d86689367 0x15cc2bb862e98bf 0x1acc08d8c5e98c3 0xc2c5b6834b17ee))) (q (q (w 0x205c63083cd10f6 0x159c1ee839d0732 0x1b5c37982bb1142 0x23342ff878f0d9a) (w 0x317e61c888f185e 0x317c631c3a70c5d 0x15cc2bb8c5d1186 0x7a43744c5d98b6)) (q (w 0x316c6304c5f8242 0x30e444782bb184e 0x15042fd878f0de6 0xd3a613cc2f119a) (w 0xd7a630c45309a6 0xd7e1b38317138e 0x31643ed81ab1505 0x1e3c34182bb1896)))) (q (q (q (w 0x15042fd8785123e 0x223c61788cd125a 0x15dc63149c79872 0xcd41274c4b8ae6) (w 0x4643ed837502a2 0x2a0c1a5819b021e 0x223c3c786d70576 0x21ec4e383091872)) (q (w 0x23342a085fb06be 0x21944968c27185e 0xcd66258c5b18ba 0x3a404089bf0fb5) (w 0x914018833f0dd2 0x2dba018c063048e 0xc419a42458cd6 0xd7c43d89c70636))) (q (q (w 0x1e3c3418c5b184e 0x219449685410bf6 0xc661788cd18ba 0x91e13f82850a19) (w 0x236a19ac097116d 0x100c41740318062 0x20be0e9823886bf 0x15dc6278c530c4d)) (q (w 0x9c413682ff0ae6 0x189e2fb80311872 0x15c428c8a771185 0x263c11981cd0aea) (w 0x1e3c3c182030d5a 0xaec313860310f6 0x30bc466884d0a9e 0x2e0c03c46278062)))))))) (q (q (q (q (q (q (q (w 0x109408e84d4938f 0x189c62a88b694ef 0xbf417f85710ae6 0x9c41368c390062) (w 0x6ac1f0403191b6 0x189e0d28be485fb 0x2dbe07f81211811 0x32c0a8817b1271)) (q (w 0x1aca5c1c0b1024a 0x80c6304be58d2a 0x1e0c4c7878f0dae 0x312e2f38336984f) (w 0x8fe029823f0449 0xc42ba8571187d 0x1472627c84d187f 0x268c28c4c558832))) (q (q (w 0x15d42b8892d109a 0x140401881fb0576 0x268c61f8c3c9347 0x268e300878f0d5a) (w 0x23344d1854f189d 0x2f542ea49a3985e 0xaec2e585d311ae 0x1e2c3b9878d0e66)) (q (w 0x268c46185410c02 0x174e2528c2f119a 0x159c56c859f1295 0x3bc5d245d59142) (w 0x1324266840b080e 0x237c30e842509c2 0x22842b885670aee 0x263c2298785123e)))) (q (q (q (w 0x230c2a086010f06 0x7ec61788cd1346 0x16c3744bd58062 0x2dbc083803f1562) (w 0x205c3ed87f9018e 0x6b40d581a50f72 0x22dc22c823d0336 0x114c20f823b17be)) (q (w 0x15043008783131e 0x268c4618c39111e 0xc411f81fb119a 0x31e1ff8271185e) (w 0xf8412383850ba9 0x143c23e80c70f26 0x1bcc27c82bb0dc2 0x29b43c283bf0f1e))) (q (q (w 0x15043008783131e 0x268c4618c39111e 0x21940fd8c2f119a 0x1162063c03117aa) (w 0x8fc1ff85090ba6 0x263c229841f04e2 0x230c2a086010f06 0x7ec61788cd1346)) (q (w 0x3a4063898d0062 0x8ec5ea8865067e 0x2eda063c031047a 0x3a406388b71892) (w 0x247c2b88577067e 0x230c2a086010f0a 0x219461788cd1346 0xc411d823d17aa))))) (q (q (q (q (w 0x1fe41b48934818f 0x66c0d581a50fb6 0xc411f8c39111e 0x91211dc271185e) (w 0x1e4c1f082a3070a 0x16ec02d81d10476 0xbfc11282230466 0x2f5443280c7109a)) (q (w 0xaec2b3827104da 0x29b43c786ad0de6 0x15043008783131e 0x268c4618c39111e) (w 0xc40fd8c2f119a 0x31e0d586268063 0x236a111c55112a5 0x15ec4ff40318062))) (q (q (w 0x8f64788a748477 0x252a11fc1cd0665 0x205a122c57d0af6 0x24b442645d38782) (w 0x74416382388bab 0x75c205850e8c4f 0x8142128452926b 0x237c31888d692a7)) (q (w 0xc42b885730bae 0x18fc35e49a391ae 0x15ec23c85ca976f 0x2f7e03a844897ab) (w 0x1922617c4f10991 0x223a61ec113022e 0x312617e8c3f9872 0x172c15182830d6d)))) (q (q (q (w 0x177c1888aa90a5a 0x2a2c1a686470c92 0x80c03580650466 0x21ec4668119186a) (w 0xe9c31785f70bea 0x22842b385730aee 0x263c3c786ad0dae 0x180c3c587730f06)) (q (w 0x236c42685610fb6 0x1e3c3798c491346 0x21342b087db0c06 0x30fa624c9a311b6) (w 0x268c4268c4905a6 0x313e1ff898c9893 0x252a628c5f718a1 0x190262cc3990586))) (q (q (w 0x4f407580f3008e 0x1c4c08c88fb177a 0x21ec3ed88a10ace 0x1a0c0d5800918a2) (w 0x1ccc3c188f10f1e 0x268c3ed86030f1a 0x15c428e4c5b91b6 0x316c61f4c5d8aea)) (q (w 0x318e0238bbc98b7 0x15dc2558b7309e9 0xffc5e04b738ae2 0x230c496851710ca) (w 0x15d42b88c5b0aa6 0x31244d187db11b6 0xe361c6815e8fb7 0x14f2239c473149d)))))) (q (q (q (q (q (w 0x15642ea453d8bf2 0x2ac22eac8db0aca 0x135c0a949a3820e 0x1ee416888849783) (w 0x66c0d881b70ff2 0x12624c7db11b6 0x9c0ea81cf01de 0x22842b388290656)) (q (w 0x180c3c786cd0dae 0x2a2a414c30b11b6 0x1cc2234c5b8406 0x23b45068c5c98cb) (w 0x23b63ed826d01d2 0x221646d81a51109 0x3102506c0631781 0x2d844664bc18116))) (q (q (w 0x18bc2f385f5067a 0x1ab42b98577018e 0x314443d86030f1e 0x2a525b0c86511b6) (w 0x310c4a588cd04fe 0xeac5b0879316e6 0x22842b383a70752 0x1e34399878f0d5a)) (q (w 0x236c628887b0c06 0x8045554a9585a6 0x2b941a5834f0626 0x13844c584c90052) (w 0x2a541f081a50c3a 0x22842b8857705a6 0x1b5c37987db0262 0x180c3c2891f0f1e)))) (q (q (q (w 0x2a5646d8c5110f6 0x235c5b0c63117b9 0x15cc58b4a95952a 0x2e9a58bc0310ae2) (w 0x1fe410d8b6f11d6 0x1f6c1ba81a5018e 0x86c62f833e818f 0x129406780b1188a)) (q (w 0x31c30e84e109ea 0x1ee41ba81b70122 0x15dc54a82ad109a 0x21943ed80310ae2) (w 0x1e2c3b9878d0e66 0x237c46d8603102e 0x237a063c88f11ae 0x31e61c80c716c2))) (q (q (w 0x3a447688251185 0x2f3a301c84d11b6 0xc2c3ed83d71826 0x20a2412c1ad0f72) (w 0x20941ee83a90756 0x1e3c36b86f30c06 0xc941bc8785123e 0x21ec30088171892)) (q (w 0xb4c44287f918a2 0x235c44780c7109a 0x24231460391b6 0x20a61d588258d72) (w 0xf84442c39d0732 0x223c16986030f26 0x1e3c37988a10ace 0x21ec300878d0e66))))) (q (q (q (q (w 0x235c42680c718a2 0x18cc1f5460391b6 0x174c0dc88df0062 0x180e40b87db0c06) (w 0x237c476c6310c31 0x180e2b885770c06 0x20b432380fb0999 0x159c5b686b90d6e)) (q (w 0x77a54ac30b1142 0x99c34a871915de 0x172a133c5670d66 0xb3c14183e309e6) (w 0x310c13388cc95df 0x8a43c283a90756 0x2bbc19680270c06 0x1b34185832b11ae))) (q (q (w 0x1bcc3c58773111e 0x236c06386010f1e 0x192a133cc5110f6 0x2e245b0c713080e) (w 0x13c408e811b0c82 0x2bbc13383df0696 0x1e14450856711ae 0x1e2c3b986d70de6)) (q (w 0x9c44786030452 0x1e3c366832d0656 0x314443d830b0c02 0xf8a133c8db018e) (w 0x314c3154aef89e2 0xb625b9c573074e 0x6b408e811b176e 0x26f41a5829704f2)))) (q (q (q (w 0x16ec5b983dd07be 0xcb4195802704ce 0x1b5c379830b1142 0x21ec300878f0d9a) (w 0x180c11480c718a2 0x2092133c8db111e 0x159c16cc3ab07ae 0x17d429b46039142)) (q (w 0x7ec08d8a95119a 0x15cc30189bd0696 0xe641ce830b0aea 0x180c47688d68c07) (w 0x223c13388df17ee 0x1b5c18585710aee 0x1ccc3c2891f0f1e 0x314443d86010f1a))) (q (q (w 0x18aa063c8db018e 0x15cc06385d3185a 0x99e0d68c0a818f 0x6b41688c431505) (w 0x233445b8b170f72 0x15842a7856511ae 0x15de46d80c7109a 0x141c2e9c0351185)) (q (w 0x41c267886512ae 0x247c06387db01d2 0x180e46d85ff0f0a 0xd54126803503f1) (w 0x58c5c2819318ae 0xc4237826d0dd2 0x5442bb8785123e 0x236c2ff88170362))))))) (q (q (q (q (q (q (w 0x1f6c628887b0c06 0x23342a388d6806b 0xc45618c57097a 0x6c42bb88db018e) (w 0xe645a341f98fb6 0xf7c08d82cd052e 0xe9c5e5834907c2 0x1ee405e81ad02de)) (q (w 0xd4008801d03f2 0x11c4237827304e2 0x205c37988a10ace 0x1b5c432830b17ee) (w 0x314443d85ff0f1e 0x15dc3ed809711b6 0x15344fb88cc806b 0x15cc01a88b7085e))) (q (q (w 0x2ac4063857508de 0x1f6c40b81b10c06 0x15dc46d8c5110f6 0x7e62fa8be2806b) (w 0x7e446685410ba5 0x1e1448f80c7006a 0x235a01ac8db0bfe 0x129449685d90aa6)) (q (w 0x13944e984f510ca 0xc42b88573034a 0x7e62bb88db018e 0x1ccc0fc80350ff1) (w 0x17fc3c2878d123e 0x30ac2eb403591b6 0x15cc2b081f991ae 0x236c06380310ae2)))) (q (q (q (w 0x9ce0e6895684db 0x15cc496855303f1 0xd461f41f98ae2 0x157c2ec88d6806b) (w 0x24404b88b7097e 0x15dc136888e859b 0x48440b426d909a 0x94c02d81e90dd2)) (q (w 0x1f6c018837504a2 0x23321aac26d006a 0xd341d483ab1632 0xc2c5e589f717ee) (w 0x107c36b8c5110f6 0x15cc2ff8a4f0f1e 0x43c45085750ace 0xd52238c8db006a))) (q (q (w 0x11c443285d5066a 0xcd613680c70fb6 0xcd444781f911b5 0x7e6063803104da) (w 0x23340f685411185 0x1f6c46d8a89182e 0x107c4fb4355818e 0x21ec113830b13b2)) (q (w 0x16c0fc886506aa 0x15cc128825303f6 0x43c018857504e2 0xcd44478377006a) (w 0x9b4166826d0fb6 0x15c4237846b0ae6 0x31c3ed88db0062 0xd60e886b68063))))) (q (q (q (q (w 0x31e03281170275 0x11c0fcc04f046d 0x75c11c426d884e 0x5cc1ee41d7803e) (w 0x192421284d482e7 0x10c5274271987a 0x1ab41028425046e 0xf72102c6010f1e)) (q (w 0xb3618a838b070e 0x101c26484810a15 0x1e141df891f0e26 0xb343bd856f0c02) (w 0x1bcc13886470c82 0x18043c188f10f1e 0x13e410280eb01e6 0x1e4c1c286da859b))) (q (q (w 0x4cc31381ff1506 0x227c5f085ab08a6 0x1e3c35682cd07e6 0x3c43008783131e) (w 0x101c58984c883ff 0x1fac1a987e2859b 0x994358877a866b 0x168c53643558ade)) (q (w 0x2b7c1c3c6e10456 0x9c457b87610ed6 0x177c2d1852c88a7 0x9c4101876b069a) (w 0x1094239446b8232 0x11c60d3807a88df 0x3432083550e25 0x127c058843288e7)))) (q (q (q (w 0x269224fc459019e 0x2b9a25fc5a70bea 0x9541d7450b8bf2 0xbf43c98385074a) (w 0x2bac38945678356 0xefc3798567045e 0x4fc26684e508f6 0x1b8c320878f0d06)) (q (w 0x44c32386dd0c7e 0x6ac610811707e2 0x1e1448f84cf0816 0x1ea117c3250c02) (w 0x118a2b3c4630cae 0x6ac6108571987a 0x11ec205822f1096 0x247c26684cf07e2))) (q (q (w 0x7e2117c6010f0a 0x30f432484d500ca 0xd562b6835483f3 0x108c23c8b331611) (w 0x1e141df87310806 0x15ce079878d0e1a 0x7fc16682d308a5 0xefc48f852b09f2)) (q (w 0x1e0c4c788f10f0a 0x7fe07580f30c02 0x1c4c416847914dd 0x30f4320800d06aa) (w 0x2bf2229c1ab022e 0x135409e806500ea 0x1e3c341878508a6 0x6ac300878311e2)))))) (q (q (q (q (w 0xfd457a850e88f3 0x4c40ff847907e2 0x1e141df83d3064a 0x3ac07980e90c02) (w 0x101c26441ff845e 0x20b4295c46308f3 0x135402385758c92 0x212c0d58453027a)) (q (w 0x3cc07581ff1082 0x1e3c3418325045e 0x1e0c4788785123e 0x15ac5d241ff8c02) (w 0x8be10186051516 0x1bf41168aeb0d7d 0x8bc57e84271516 0x11ec201840b18c6))) (q (q (w 0x1b5c26684cf137e 0xefc48f878f0d06 0x2ef412e898f0f0a 0x114e300878311e2) (w 0x190c35981d10dc1 0x19041d483ab0ad6 0x263c4a98c270c0a 0x15cc57e45778f06)) (q (w 0x8da2b9c0eb01e6 0x804032834f07b2 0x3ac2bb85731446 0x1a0c36b845301e6) (w 0x2ef412e878f0d5a 0x18043c188f10232 0x69c63185668aef 0x26fc23d84030816)))) (q (q (q (w 0x97426684cf11f6 0x10941668ba4834f 0x2ef412e83bf09f2 0x212c0d380eb01e6) (w 0x1e1448f878311e2 0x15dc300878f0d06 0x20b44ef456783fe 0x2ef412e864915fa)) (q (w 0x212c0d380eb01e6 0x1e1448f878311e2 0x15dc300878f0d06 0x4f20d3c56703fe) (w 0x4640d38c630356 0x1e0c34188f103fe 0x22420d3c6010f1e 0x182c59d861d158e))) (q (q (w 0xe2e1c5831483ff 0x8d411c82970419 0x15de2788c208acf 0xc9426684730226) (w 0x24d43c1898f12a6 0x247c1df84f9059a 0x11ca2d5c6010f0a 0x24d416685ab01d6)) (q (w 0x247c19284f912a6 0x1e0c4c78785077e 0x30f441644738c02 0x13342788c210b57) (w 0x174e3008785123e 0x5d5911a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3456759802112509794809503356645026060241616900),(4,193521630421024),(5,196269604307017),(6,1805979735667294212),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(23,1071983720276615343),(24,235),(26,122105418945716624359235621),(38,886396201694690895436865437737),(42,8818579613908676976836),(56,22885113960),(68,4746623650774252489188737853563013),(77,1491011),(85,66800826099900788803485832),(96,548888),(99,1261030437329993735),(102,130305551278212),(108,15975105562108967944211),(111,55314591999054208163840151),(113,100067639189659),(115,8120721461),(136,1396149973036507155),(138,14647012062339038109700),(151,9224227823600595624093),(160,972888033585070151),(171,11806470185666434523168),(176,155039394127890),(180,137454926880927),(183,539799287967762446625228865678),(185,96716463925149483609071637),(191,547232367410423296172934414472),(192,995384038536683655),(193,9224480046622554079378),(211,54710091988563472859799577),(221,9445818439365110784145),(224,1139516820744765464),(226,222108194734179),(227,218259904036963),(228,224307217989731),(229,216060880781411),(235,89464348029139843910115333),(238,10773132750418941878276),(239,10773348923201055662084),(240,10773348927599370608644),(247,828761848849604741),(252,67963718601480210636933642069037170692),(255,911200341589562651661832945728),(258,4464580496827028414471),(261,10847144907794660253702),(262,10847144912193109417990),(269,54710129053215347442876561),(273,3800484193328966434857),(279,59489240613398293604212762629904580612),(280,138554573168781),(285,279805884676462600526424834080),(286,227056063946774),(287,1387199398966370324),(290,34156176271758433135837230),(291,13134550210374361653293),(299,125359158239381),(302,22951780407),(305,22817562677),(307,1441187619047546897),(310,807226369962101595873919500329),(312,123625283092449297627758596),(313,743160462661034004),(318,911158025127196121158239486018),(324,9445872513900143747292),(325,9445800424966601416864),(339,140754267463870),(342,911230263721344433026392137745),(343,1062975418490331305),(345,623994626214580123324206416044),(358,13135613061535890161741),(364,58488323989284749049410166249490931756),(369,5192923326923987777401299567616145),(371,72846414523256753850917009),(375,139104731275423),(376,1085496166010273969),(377,3456759802610970310560007358970267057571020804),(381,132504104460433),(382,1441187619047604249),(385,4868350291209779315007319813783688),(386,1080969475564830864),(387,1031423831812808851),(394,14905230450026009223186),(401,34154847944022551831978004),(410,6567788573550717616156),(413,1139536614974202029),(424,31435871654545605177688086),(425,824256599485046934),(426,15238812103562534223890),(428,855785096552431766),(431,107598235332395619991330857),(432,70729281719427358610677913),(451,498232870579514178751179433413860565303337),(453,14905252968024146075666),(454,155035367604251),(457,100617462030484),(458,106115154485398),(465,139103590424749),(473,1053948428495978655),(474,128655814025388),(476,869295344739147911),(478,13208364209916567396422),(479,3416421),(482,128655679742124),(485,9445872477612367298735),(488,77380587615828638147461278),(503,1031424932129874068),(507,108311694327940),(508,109411205955716),(509,14631461010),(510,124804368744580),(518,11953940561512800755716),(523,125358017413317),(524,112163609419908),(525,125357748953220),(526,125358017388676),(531,1468229558448218118),(535,113263121064070),(536,139104396042430),(537,126457663250566),(542,84627796074365790785314838),(549,106115154485269),(550,106115019333653),(553,36573843421003665807450132),(561,224307486228546),(563,112709740839044),(565,32704912984676647814894968633828507053612832276484),(567,1612355193965158407),(568,5354734418376218543577812869103620),(569,3671415751186331202920370653175833),(572,186923755470925),(576,224307687694402),(577,128452353245149422426816524),(578,1261038135790534681),(582,140754468577477),(585,1139516820946346144),(591,4665469252651981267735742023606408),(593,8781582534722819711121),(607,140754468872423),(610,1080994217999302828),(616,414375150746861588),(623,990912328638914717),(637,1085494518957400233),(639,15436906723),(645,1153060609002889399),(650,8120721463),(661,15054074446301195108418),(665,131404995559591),(669,130857387475110),(670,8781690634857772146854),(691,6004321182859828938078344638955526),(696,3911052053483666726916),(697,62641978924533236295213762279756701702),(698,102762605831886953731112964),(699,4464580491327926616084),(704,1639371844329504812),(705,490947340065587244),(715,1135039063399170220),(716,100617461948569),(717,1031430430090764457),(720,201218144985190),(721,201218144985134),(722,201218077802542),(725,3911128614677332025348),(732,1080995317645164718),(734,886454532439467932373360123940),(742,6899897530768982007965),(745,36573917221496805767938052),(746,475405548928849408186841726980),(752,237502699683890),(766,6752269527285920596103),(770,13208364209366676987945),(772,27112988730),(777,135255903658143),(789,17181819070),(790,138553767559237),(797,1751936540138848260),(798,1153060608667123868),(799,1769950938648330244),(800,1787965337157812228),(802,15384809751750262292499),(803,1823994134176776196),(804,1842008532686258180),(805,27985150020),(806,22817251348),(807,11843318661460032880688),(808,2793769),(810,3252489),(811,3350793),(815,3350799),(817,3481873),(818,3547409),(819,15827531609519291531283),(820,11363649242107861958661),(821,1769972931565568044),(823,3252501),(825,3350805),(826,19949268380100378662846468),(827,3350807),(830,1265547233580154912),(832,3514649),(833,3547417),(834,3186971),(836,3350811),(837,3547421),(841,3219749),(842,3252517),(843,3285285),(845,3350821),(847,3252519),(849,3350823),(852,3481897),(854,3547433),(855,14646976032994075500562),(857,1783483730447679532),(858,213862125764674),(859,1819512527466643500),(860,1842030525603495980),(861,277330607695589446404865884176),(864,220459195531330),(865,222658218786882),(867,1337602078235050020),(870,3547445),(871,1445689568937812006),(875,3547447),(876,16980517093),(879,3350845),(882,3910998008641286946860),(883,3350847),(887,19647258394216945212899348),(889,3547457),(890,76473192036146037067686053),(891,247610980104290664207699984388),(892,3252549),(895,3252551),(896,3318087),(898,12654934849062871531528),(900,3449161),(901,3481929),(902,3514697),(903,69823878703367138647023751),(904,11806470185666434523184),(905,217710416461890),(906,26374791226),(907,229256362475570),(908,26844553274),(909,27381424186),(911,31435871794173687307223060),(913,3514709),(915,2892119),(918,12581165904211053658180),(920,12101519019901194674201),(921,3514721),(924,176477790928928),(925,756685010740740136),(927,864771401797632064),(928,138548264091780),(929,1080983771162443888),(930,819735405523927094),(932,1387141674538803225),(933,3481957),(936,31133566412661804285370376),(937,828761848245624985),(938,279807698323500495343442067494),(939,3481959),(940,9445786914167316537489),(941,3837337142482669436936),(947,1035908187637710950),(953,3481969),(954,684627416702812184),(957,227057339220018),(958,810728206269186100),(959,139104396066999),(960,9335106469516872712352),(963,544971293066657824),(964,463921344053166100),(968,881506399244266231986032812052),(969,4464580475937112850464),(970,107598382910851808959569961),(971,119860593524856),(972,1031427131354554537),(973,824242854582845560),(974,1040455772025577638),(975,43984827621405),(979,1085496166010257568),(984,13577880060690827116624),(986,8486529173794392449040),(994,1139543212580937919),(999,1135044560554557630),(1000,1040455772025577641),(1010,9335160519312222462136),(1015,1053948428160475305),(1016,9335160519309470974136),(1024,8412688185645274931336),(1030,86871217586308),(1039,1035953266741813289),(1040,905298849701363728),(1041,7416248718502241697832),(1043,869295345544569001),(1044,58488323989284749049410164600022073376),(1045,54500498020113131516538543423025913877),(1046,224307486367810),(1047,89464347812967061796225029),(1048,8634058124478226407589),(1049,1153054009651175600),(1050,1035937876733272169),(1051,72544293960510360868069524),(1052,633901773527669423096294776980),(1057,8449437547607555735699),(1069,70729171038966764644147350),(1079,1040457421494231175),(1080,4464580475937247166496),(1090,58488323989284749049410166249289588768),(1099,8892371076208741654664),(1101,8523251547150365376678),(1102,7220795340957158834399698741477412),(1105,1153054011597578416),(1107,36574175475913290428973073),(1109,80273342496888),(1111,824258248953766021),(1139,8855473083358559150134),(1140,828761848581095557),(1141,828761848581169285),(1143,1387141674270367769),(1144,3383639),(1145,3383607),(1146,2287643992258695602198),(1147,131401304367238),(1148,130857387319462),(1149,1261038134381191188),(1150,1544752266052026376),(1151,6678442018044948668556),(1152,1067452075250319412),(1153,833265447134036008),(1154,16980345025),(1155,2810197),(1156,1535763211088166944),(1157,833231906056503320),(1158,17181941980),(1159,833265447134494760),(1160,1878068121399910453),(1161,111225640025578959729721392),(1162,1153058960070680735),(1163,17247961152),(1164,12654934865557425012774),(1165,828762947891486870),(1166,828762948696793238),(1167,3416405),(1168,187472907206688),(1169,833250047998476328),(1170,833201119059836952),(1171,1072180899670766655730818007062),(1172,833250051756556328),(1173,17181941996),(1175,869283249372995612),(1176,19647332212727234408218646),(1177,135802035544212),(1178,13134550210374361489413),(1179,140754468692125),(1180,5866771765253798805646),(1181,1153027619828392103),(1182,1387138925356941332),(1183,139104999932013),(1184,7464798320405253595352205399293984),(1185,1153060609002873052),(1186,1400655222401269792),(1187,1396207697866973234),(1188,833250047998459944),(1189,3911052053485881507884),(1190,132507191689388),(1191,101167217746067),(1192,9445818439365110988969),(1193,13208413748962577948679),(1194,66796988920401885345120297),(1195,544965795038658580),(1196,8855464075059792781364),(1197,7010591510957722353799),(1198,8855464076159304409142),(1199,65287861030954679141466247),(1200,756693258621624360),(1201,833250047327371304),(1202,6825997952930667626524),(1203,8412688185645274824836),(1204,841831266974849477654486622214),(1205,13577312604388730839088),(1206,3416373),(1207,833250050884157480),(1208,833258850064728118),(1209,1153060609002676381),(1210,2793781),(1211,1535756613347213332),(1212,306273915075067924),(1213,306275014788022292),(1214,2924885),(1215,3837377684774584614932),(1216,8855464059666629992472),(1217,7010591510958125162646),(1218,140754467790941),(1219,1080989268317249641),(1220,1135039062794510441),(1221,66527433555988),(1222,8120729620),(1223,3383655),(1224,828762948696850582),(1225,1080990362527146085),(1226,8892159400978538594440),(1227,77380144857937673180225672),(1228,101167352160404),(1229,8892199939422498898056),(1230,101167217803315),(1231,11400556238304780271652),(1232,65288783422205409042309253),(1233,6678482550991350866070),(1234,140754468913390),(1235,140754468397215),(1236,76171182126845240645615812),(1237,810740302977540228),(1238,1387141674270367780),(1239,32040223910915573769846788),(1240,828762948898160788),(1241,262466260354336282576882688044),(1242,1396149423549374502),(1243,12581147876616525365316),(1244,1139536614974398660),(1245,1139536614974398628),(1246,1396149973036736550),(1247,1261038133911388168),(1248,9224412492627606724791),(1249,1531353631047827548),(1250,3514711),(1251,178283313818643190094904737796),(1252,828762948898103443),(1253,89464348029142593159110694),(1254,89464680070542517336350758),(1255,8449433044008532385925),(1256,828762948898103429),(1257,22817447965),(1258,107598124629397786098835497),(1259,16845750444),(1260,315282213841453078),(1261,2695465),(1262,34154847944035746575597576),(1263,186923755470921),(1264,98966515687445),(1265,193528072994848),(1266,9445602264933326905501),(1267,7010605009111549714582),(1268,1026930678283411508),(1269,1026930678417629238),(1270,8412616116501197168692),(1271,101167352160420),(1272,8634116660276118233255),(1273,12101573059248231096328),(1274,1387138925356941337),(1275,130857387704518),(1276,9224480046622017282195),(1277,139103724642494),(1278,34156213156234434437316640),(1279,34156139369258139599110176),(1280,12101573074642065236038),(1281,1387137825643986969),(1282,22079373332),(1283,99516809379891),(1284,101167217918085),(1285,1139536614974136484),(1286,7379418289546906992649),(1287,2793753),(1288,22817644612),(1289,101167217917973),(1290,257506036793989633953746812936),(1291,315282212633387028),(1292,1950087779065298969),(1293,414348759582031892),(1294,6789163015433339715732),(1295,9224480046622621188243),(1296,22818627676),(1297,10330424401798990340103),(1298,1153060609338491070),(1299,1261083214357930006),(1300,8707894651362471149736),(1301,22952468550),(1302,7674552683927042113669),(1303,108202919607636518030729223),(1304,2548009),(1305,138550747504793),(1306,267426484283635801780595769380),(1307,1135032463845695593),(1308,279796513545776008663348224020),(1309,6752265019837868179496),(1310,9445872477612233072813),(1311,8117346603139205333137),(1312,8523413684433733386406),(1313,186923755315220),(1314,3837386691973973590038),(1315,1026923531727184040),(1316,6789226077372860645496),(1317,138542089404440),(1318,815249400431616153),(1319,8120746006),(1320,9224227823600260079773),(1321,1040437629077045417),(1322,1108012517094375535),(1323,6789226070776663449735),(1324,815246651383808100),(1325,1153060609606951141),(1326,77380587377133459514589332),(1327,124806919266468),(1328,206716307021865),(1329,207264116506656),(1330,1022418282630906004),(1331,1080989263015518249),(1332,9224480053220697628844),(1333,9076874545743393079471),(1334,13208364209916567396390),(1335,544992735691145248),(1336,137455463809135),(1337,8633904989444968382614),(1338,188023401160726),(1339,188023401013255),(1340,8744747577974843482260),(1341,77380144826437215941165225),(1342,1135039057156775977),(1343,6494006103054195196039),(1344,7969925795479666851976),(1345,544971293200875552),(1346,279806489102429377898132029444),(1347,1080973869852729385),(1349,170427993604115),(1350,9445840979902162370719),(1351,125355601207437),(1352,201218077802535),(1353,1085494519158726825),(1355,5192923326925279062998908862267552),(1356,564567155623429272985993978004),(1357,12101573076290862874632),(1358,3394507171931082637332),(1359,77380587620358628872487093),(1360,27984953364),(1361,140754468913342),(1362,13577880060690827116592),(1363,77380587534779237883355304),(1364,1837530777488334914),(1365,163423802254450952530827460612),(1366,1040457421293019305),(1367,1657386792460812336),(1368,6678482550991082406036),(1369,1026926828717899792),(1370,1396149973036482579),(1371,15385134056558467522610),(1372,125351909728297),(1373,12953575478),(1374,981897982156210240),(1375,10773348927599706152964),(1376,5792966771810396831864),(1377,62871559003799854209179781),(1378,139104731275454),(1380,1085473624880840863),(1381,4990042273254063587134293620932776),(1382,65288783476248604302254213),(1383,1126035162276544687),(1384,72845197015620544900505733),(1385,22817767491),(1386,16980476097),(1387,7084364968207005712532),(1388,504463086750023724),(1389,504463086750023729),(1390,107598382910851807147368453),(1391,1639371844329504817),(1392,106115154485396),(1393,139104731668711),(1394,19949305399692064763060228),(1396,99515734843429),(1397,1603340298196131876),(1398,1396146124343336982),(1399,1441203012411818032),(1400,13577312602188096593959),(1401,1085473624880832669),(1404,1261030437799796741),(1405,59152937987188693109471610799615492132),(1406,30830265051111516765470724),(1407,3088665),(1408,1432212305764409390),(1409,14905446628855839596585),(1410,106115154485412),(1411,13134550210374026240036),(1412,32039338422138197692694532),(1413,9445872497403442266260),(1414,14764826688),(1415,17247895616),(1416,869295345544495252),(1418,1157564202925031452),(1420,1349339381349826423685788787277198306413035526),(1421,8892235975917911023752),(1422,108312969494662),(1423,77380587620352028849905832),(1424,89464347758918367367462917),(1425,186923151401037),(1426,1842008535035191302),(1427,89464348029139843910148101),(1428,6789226074625289691271),(1429,86871082803233),(1430,13134824933800324931652),(1431,707149264137011320),(1432,135801834078356),(1434,9335115479466718380204),(1435,252559716987521837668862312452),(1436,101167217672243),(1437,16980517084),(1438,1108018012437602461),(1439,8486529194685113376822),(1440,16980517037),(1441,1135008822264774680),(1442,1139532215585316984),(1443,262463237744553761983627837444),(1444,10367538587771379154952),(1445,119860592836685),(1446,1085487370991116408),(1447,1153060609002873019),(1448,77380587633869977913082030),(1449,1071983720276615337),(1450,1130538762374013094),(1451,138551888052305),(1452,564555368375268550273622294676),(1453,102816485245076),(1454,237500686270496),(1455,74357461319984127709347974),(1456,15386368041207099785282),(1457,9334975827192111595660),(1458,140754468946013),(1459,9445859000902237937823),(1460,8043699237882254450808),(1461,23958618180),(1462,11437445232199360462895),(1463,55616823417928518548480145),(1464,828761849185075237),(1466,1085497268072218800),(1467,74355948497810652570968233),(1468,2793593),(1469,981897982155882520),(1470,1531279404817391621),(1471,3911052053485545758726),(1472,855785096552431639),(1473,4219196807856904024472061639458951),(1475,8855464068462723014696),(1476,51177306242105847302383458256748167174),(1477,13577312605488242303024),(1478,34156139369258138592346129),(1479,8855513613009849483408),(1480,126034427845963267241885746),(1481,8449491592453157060756),(1482,905331286368460871),(1483,9224480026826378436742),(1484,9076653866610255323270),(1485,8855193826645483528232),(1486,1153027619828261021),(1487,4381456091637809799042230037659768),(1488,129757876101316),(1489,140754468479159),(1490,3911052053483196825604),(1492,13577600837514064396392),(1493,504463086750023717),(1494,463926291855605780),(1495,9335047910074916995096),(1496,140750240489647),(1497,3984965149814424109076),(1498,111225344864159681416273937),(1500,13134590746619634556964),(1501,1387144422915194909),(1502,188021186420761),(1503,1000352269719158943043713048608),(1504,55616823422432118175875205),(1505,1080990362527146057),(1506,139104396026076),(1507,32039227755207094104539140),(1508,65289521431600288649969817),(1509,544969643463712790),(1510,8523224525002509721750),(1511,6789122479188201341073),(1512,1261043631469543444),(1513,1396149973036736537),(1514,126044094007427280969244720),(1515,306277763567206420),(1516,140753663148207),(1517,9445588745886496972950),(1519,99135754491495030840434713),(1520,66527433351190),(1522,1319612968828518444),(1523,127008761307337),(1524,127008962543780),(1525,140754468831459),(1526,1031425481885687956),(1527,1031423831812808852),(1528,140754267545831),(1529,32040297697891868742270982),(1530,131957436235919),(1531,207261633232903),(1532,1031430429688012948),(1533,140754468872421),(1534,135802035544197),(1535,140754468774061),(1536,1139548160047939789),(1537,1139545961829621919),(1538,111225344864159681416273961),(1539,788217906391597201),(1540,55616823417926319323906193),(1542,9335083949869938016388),(1543,7010483411371452121223),(1544,995352147396837396),(1546,1535741218305245192),(1548,1153054011597381808),(1549,11437445230550093045801),(1550,14832050244),(1551,8523224517304988532871),(1552,4464580457792821968916),(1553,8523224525001905701000),(1554,4464621029776383279121),(1556,544992735690924057),(1559,22817570849),(1560,16980123831),(1561,1950072384023330824),(1562,89464348038150891925479432),(1563,100617462030500),(1565,1153058959534121150),(1566,1842008533156159492),(1568,55616491367525793297137797),(1571,65893799828924820876370055),(1573,135802035544228),(1574,7010586999661312336025),(1575,13221437460),(1578,71335072983974559677186180),(1580,2292174751472993094187516430786604),(1581,1396172513025007635),(1584,886458764343928402717641728038),(1585,1540261310808268807),(1586,99135754491495030974652433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bac43c81cd1609 0x102c1df85d50ba6 0x18043c2891f099e 0x180e02782348bab) (w 0x189e08b806509aa 0x135434e81350acd 0x1ab431385730c7e 0x3cc3c188f10f1e)) (q (w 0x4c456b464381d6 0x175432181cd01d2 0x1ac63008473034e 0x17b455d86330c51) (w 0x220235fc33d0bce 0x73435886bf1622 0x11cc2ea80e90c86 0xcfa239c601034e))) (q (q (w 0x143c07485d5839a 0xfd44418365099e 0xefc48f809b07e2 0x9c4166846287eb) (w 0xefc48f864389f2 0x18043c188f10f0a 0x1ac622980eb01e6 0xa6433586e30759)) (q (w 0xd3c188823703a2 0x8045fb80650c4e 0x1ab436b86b10ae6 0x4645de84530f1e) (w 0x15ce300878311e2 0x15b45758ae90ef5 0x114c07485730ade 0x1e0c1df83f508e6)))) (q (q (q (w 0xfd60d386010f0a 0x1334267840b0b55 0x133c20585d288a7 0x1e1448f884b1082) (w 0x20f422583f50c02 0x112e1fa81a7107e 0xc4c0ce838d0ccd 0x195c324807b0222)) (q (w 0x102c63184630d12 0x23ec4df847b0806 0x1ee08c84cd099e 0x23c442588410c85) (w 0x11ce1e089fa833b 0x67442488531006 0x112c03d80f301d6 0x1a0c48f83bf11e2))) (q (q (w 0x1e143c1878d0dae 0x212c41f86010f1e 0x6760d383f51082 0x69e43a86d910f9) (w 0x78411b82550419 0x118a1fac567157e 0xfc461e800d06aa 0x2be2225c1130232)) (q (w 0x1e0c192844b09e2 0x11ec3c78683018e 0x1e1448f84cd099e 0x247c26685770c02) (w 0x2e92063c6010f0a 0x1e0c225c00d06aa 0x46408b80f301d6 0x31c2718601064a))))) (q (q (q (q (w 0x46408b844a8acf 0x11dc537444b864a 0x159c264844b0aef 0x18043c2891f0f06) (w 0x31c09980eb01e6 0x20b42bb84c88897 0x229416982368acf 0x22b41a986d903f6)) (q (w 0x202c18b844d1106 0x4d4225809b1132 0x1e3c356819d021e 0x189a09ac0c70c02) (w 0x1a6c0fc8649157e 0x340f0862683f3 0x23c412d83550d2e 0x4d45f081f9105a))) (q (q (w 0x23c406380f301d6 0x18043c786ad0f06 0x2bf212dc325033a 0x15ac5ef85c108d6) (w 0x20b42778a2304c2 0x1a0c36b825b09e2 0x1dcc3c6870d131e 0x7e424084c70f16)) (q (w 0x1ab406380f301d6 0x2f84192819d0f1e 0x1e0c478813509aa 0x18243bd425b8c02) (w 0x1a7434c83f484c3 0x18ba1aac63f0c8e 0x1dfc30588910f62 0x11dc44a80310bee)))) (q (q (q (w 0x112e48f84c908fa 0x112a09bc13714dd 0x2afc11a444b879a 0x2bf434c8203186a) (w 0xc245b8444d8c8e 0xdfc2268bf70c4e 0x11dc09b844b10da 0x223440484630802)) (q (w 0x1354074878b0ee6 0x3ac09a8be103f2 0x1e0c47880c701e6 0xc940ce878f0d5a) (w 0x1e1448f825b0992 0x103209bc1310c02 0x4f427a807508ee 0x1ccc34181370356))) (q (q (w 0x2f840fc86fb0f1a 0x31c07980eb026a 0x1e3c356878311e2 0x96c2648325033a) (w 0x4de3008785123e 0x189a12dc0310efd 0x1e3c3568bf715d2 0x8da225c78311e2)) (q (w 0x20b2226c235157e 0x18aa235c4e1161a 0x220431981a70f62 0xeb22bbcabb15c2) (w 0xc4429685ab8546 0x80c1a7834d0bbe 0x112c31f8afd0dc6 0x263c3c786d70aee)))))) (q (q (q (q (q (w 0x23c426a878b0ee6 0x11dc23e83d30f06 0x7e437d80e9081a 0x1ab43c188f117c2) (w 0x2352225c3250f1e 0x20543db827d05f6 0x4f423181a90ad6 0x112c03a8401086e)) (q (w 0x4dc1e9846b0992 0x4d45f084d503f2 0x1dcc06380f301d6 0x1a0c356891f11e2) (w 0x1e3c3c287830f16 0x31e0ce83250c02 0x4d6011843b0ded 0x4ec011843b135d))) (q (q (w 0x8c09f413789aa 0x1a0c2e984f10897 0x247c26784cd0f1e 0x2104235c6010f0a) (w 0x4da2bbc0c71096 0x4de26684cf08f6 0x20b42e9cb2309e9 0x4cc61e86410e26)) (q (w 0x247c4258841022e 0x18043c687330f0a 0x31c2bb80eb01e6 0x19242b384628267) (w 0x20fc0d5813d008e 0x1e3c341884b1082 0x3ac0798785123e 0x23c409984d50aee)))) (q (q (q (w 0x4ce06386010f06 0x108c09e840d185d 0x1c4c37c8641008e 0x18ac5c783ea8acf) (w 0x18cc36c83a305c6 0x189e01881b50782 0x1f9c099880310a6 0x31c423857701e2)) (q (w 0x191c18a40c7833a 0x6762038a108267 0x215c55d8ac510d5 0x4f42fa81ab0ae6) (w 0x30f4138806510c2 0x1a0c38984630c82 0x18043c188f10f1e 0x218c23580eb01e6))) (q (q (w 0x1e1448f819d10b2 0x6ac53743158c02 0xfa44d3837c8ae7 0x15de1e081b50c66) (w 0x11dc2b9885710d6 0x7e4231882d0992 0x278407980eb062a 0x2164431880508d6)) (q (w 0x1e1448f878f0d5a 0x4c4300878311e2 0xe0448e41f9818e 0x15dc43c810f0612) (w 0x20542428c210ef6 0x15bc2b688dd0fee 0x3d4266846b09e2 0x1e0c0fc89d304c6))))) (q (q (q (q (w 0x1e1448f878f0d06 0x7e609880c70c02 0xc561ce81d90665 0x11aa238c04708e1) (w 0x20ec420884b01ea 0xe1a063c0c703f2 0x219a1c3c2d315b6 0x16644074577980a)) (q (w 0x41c54c464390e6 0xda44cc465786e6 0x2642358c1070cd7 0xac11a46bf86d2) (w 0x4d421082030dee 0x1b762028ba48db7 0x21b2370c2d3155d 0xe1a371c7ed0d62))) (q (q (w 0xaf43618bf30ed2 0x21f42cc8818857b 0x18241c48710870f 0x7fe0ff88948dd3) (w 0x47a37dc3890ef5 0x20b44d786770006 0x186a08fc47b0182 0x7043f046778c62)) (q (w 0x6fc32b41c18f92 0xdb41dd835c8caf 0x195c48287fe8e23 0x1b8e37187cc8caf) (w 0x7023d8c6491059 0x1ede37186578cae 0x2cb23dcc21f0a71 0x1f6e30f8b0b0af2)))) (q (q (q (w 0x8e23fbc01f1641 0x1dea3fcc01f004e 0x1f72405c56f0ada 0x1aca33bc60b0cee) (w 0xe7419942bf857e 0x100c1aa4817839e 0xa142c043558052 0x20960ea87910666)) (q (w 0x213626489850f29 0x215a432c0b100c1 0xa7c2e246e38dc6 0x27da14fc2c1046e) (w 0x223e2d3887b89fa 0x226621086c30389 0x98644c86c304c1 0xf1244fc5f706c5))) (q (q (w 0xb0435948a18062 0xb2415f42cb8596 0xb262c2851e857f 0xd56210843b06a9) (w 0x1702452c39b07bd 0x1a8c10648b78a52 0x1aca106c42108c6 0x1bda461c23303fa)) (q (w 0x233626684cf08f6 0x1c6a46bc20305e5 0x74c49e48db8712 0x2c0c46148df81f6) (w 0xc2c195839d0732 0xa8615080ae9187 0xd24476c38f0ef5 0x98437d832c925b))))))) (q (q (q (q (q (q (w 0x264644c86dd061e 0x4d637b8135105d 0xbc2417c2c91121 0x204444483eb13ce) (w 0x26fe01888c50fe6 0x217c4358bc510cd 0x288e52d886693f7 0x2a8a544c373067d)) (q (w 0x21f42c985f7078a 0xc430582890c2e 0xf161868b028513 0x269a30bc4231321) (w 0x231440889918c62 0x30043a14a9590ea 0x65c31781670942 0x17dc1e681b10326))) (q (q (w 0x1f7443e88190ff6 0x182c54a82890c62 0x227c02b82249533 0x18ac2f685af0b4e) (w 0x1efa44fc5f70c52 0x104058811f18ca 0x111a08fc81d11ba 0x4142068435141a)) (q (w 0x58c08f8741003a 0x6c437c8193032e 0x20743ff8713079a 0x2a6446e87e11102) (w 0x1384060810f09a6 0x206208fc4ef08f6 0x1f7443e8a0d824e 0x2a5454c82890c62)))) (q (q (q (w 0x4d41e2832e9533 0x26bc001800103a6 0x2a6446e86c30c2e 0x3044e9811f09aa) (w 0x23c43c786cd0d5a 0x13843c6870d0f06 0x247c26784cd08f6 0x1b7208fc6010f0a)) (q (w 0x18ba09ac4010846 0x6c43a181970942 0x139c2748127079a 0x21f43fd88190bee) (w 0x2a6454a86d90fba 0x65a1e2c0f90c16 0x1b7609383cd113e 0x111c3a0808716ad))) (q (q (w 0x135c0a9806300a2 0x14646e8435026a 0x2d405880130e81 0x11dc27a81ad0f7e) (w 0x131c02889af08ea 0x237407487330e1a 0x108c41540518062 0x234c2e8887a9057)) (q (w 0x174620f842508b2 0xaec1688ad10f7d 0x13540258043046e 0x22f4209808d0ba2) (w 0x2c9402087411056 0x58c02884c9105a 0x64c0cb86dd02ce 0x207409383cd0362))))) (q (q (q (q (w 0x232444088e30ffe 0x3041e288dd0fc2 0x1e1448f878f0d5a 0x1e34386878311e2) (w 0x3bc07d80f90c02 0x2b62028c0c7023e 0x13343c88817160e 0x11c301411f83aa)) (q (w 0xefc48f884c85a3 0x21f44d38818878b 0x201c28588128ba3 0x12fc43b450b8c62) (w 0x19044a9850b134e 0x18c41e284070e26 0x7545758783131e 0xf163008785077e))) (q (q (w 0x1d0c27480a90315 0x2fd42d984a104ea 0x65c317816702ca 0x49c1e681b10326) (w 0x21f43fd88190bee 0x30430583c50fba 0x3bc07d80f901d2 0x10c11a43c58062)) (q (w 0x10e16884d50096 0x47c07d80ef0aea 0x30402881d515d6 0x1e3c36686ad018e) (w 0x23c43c283bf123e 0x2312028c6010f06 0x1b7208fc8e30512 0x1f84440881d0372)))) (q (q (q (w 0x47c4e98a99112a 0x47e58784cd09c2 0xa2654a86d90ba1 0x1ffc40e81bf0db9) (w 0x22543f0888111c6 0x47c07c828905a3 0x19043ae411f961e 0x2c1c205830f104a)) (q (w 0x75426684cf065e 0x2c3c1e282d08513 0x754021828901f2 0x1ab4028811f11e2) (w 0x1e1448f83bf0f06 0x304300878f0d9a 0x160c4b54051818e 0x1334267881708f6))) (q (q (w 0x11f42e5411f85a6 0xb464d784770513 0x17a428e80371355 0x118a1e2c61d0316) (w 0x160a144caa90512 0x1e4c27985cb08fa 0x2c9402181cf0652 0x1e0c47886ad0512)) (q (w 0x1dcc08f82d30dc2 0x1b343c2891f0f16 0x10a2bac6010f1e 0x13c459287930652) (w 0x1ab42ba84c9105a 0xb4c370878311e2 0x247c3c58773023e 0x18043c786cd0f0a)))))) (q (q (q (q (q (w 0x14406380c1023f 0x21d461888888aeb 0x180e2f687108ba3 0x18cc43681691011) (w 0x167448686dd8c16 0x18ba388c0c104fa 0xeec2fb81270c06 0x22543f08881103a)) (q (w 0x13bc13e859d0e22 0x180e06084e109c6 0x1c4643689a71011 0x2b541f585791751) (w 0x16743e588070372 0x2aec562862b0bee 0x13a41e247118e22 0x128413a8abd0b26))) (q (q (w 0x65c0b38165056e 0x1fb409381b10326 0x188443687cd1012 0x174438886dd0c66) (w 0x18c11b43c58062 0x2f3c0a881fb14fa 0xdb40df81271236 0x1f8444087ff103a)) (q (w 0x3a41ff83c5112a 0x274c30184cd0992 0x1e3c3568325018e 0x1e2c3b98785123e) (w 0x15d402885bb0c02 0x1204187864880a3 0x133c3c8832f0816 0xf1606081d5099a)))) (q (q (q (w 0x2c94575840708c5 0x1e1448f83bf078a 0x75402180c10d9a 0x1e3c356878311e2) (w 0x2c1c38944818c02 0x3bc32084810992 0x2bac02183c501f6 0x31c060805103aa)) (q (w 0x247c3c786cd0d5a 0x1e0c4788785077e 0x46c33340518c02 0x185c08d84d4878b) (w 0x11ec38989af0c82 0x1e1448f84cd099e 0x1e3c36688df11e2 0xc2c5fb87831016))) (q (q (w 0x80c57e44818c02 0xe3c38d4575869a 0x26f429881c90ef6 0xf722e8c30b131e) (w 0x13542e883470456 0xca446b84270b42 0x1bcc08f88c3039e 0x191c47886ad0dae)) (q (w 0x1324200876b0e06 0x1e1448f8b25105a 0x19043c1880b0e26 0x1b3446f848101de) (w 0x18041858bf70f1e 0x15d62698574823f 0x26fa2e8c82f1111 0x180e4088ab30782))))) (q (q (q (q (w 0xb2440c8473119d 0x174608785d10c06 0x234c1e085a71875 0x174444a88e3103a) (w 0x8ac05f85c5161e 0xcac4de81cd045a 0xe241c785a5015e 0x1dec303871b04be)) (q (w 0x8ae3b5830b0392 0x242e582d5035d 0x306c29882a30b46 0x15d426a822b0406) (w 0x11dc23e847f023e 0x20b426483ff0802 0x1dac346865b0e26 0x2c9431d863f0c82))) (q (q (w 0x30424080f901de 0x247c33286d7018e 0x1ccc4c788f10f0a 0x237c3c587730f1a) (w 0x1e0c405878f0d9a 0x144300830b17ee 0x1c4c4168478823f 0x24f40778b250c82)) (q (w 0x202c5fb811f03aa 0x304028830b11be 0x1e3c3668783018e 0x1463008785123e) (w 0x17d427e85a70a6d 0x17dc1dd8628823f 0xb560608b7e8457 0xe3e21180690889)))) (q (q (q (w 0xfd223cc2030a61 0xfd626a8a750876 0x135221dc77f11a9 0x108c034844d0096) (w 0x436189af0d32 0x120616989408097 0x167424086dd0e21 0x138c54c860b04fa)) (q (w 0x138427284ef09e2 0x247c3998773099a 0x18043c2878d0f16 0x1440638a4b0182) (w 0x15d609487408a63 0x10ee018843b10f1 0x35434c86a107e9 0x19d41aa84d487eb))) (q (q (w 0x215a1aac0290182 0xd522e2c8551746 0x100402586c307ea 0x30416880c10052) (w 0x73402142d18ff2 0xda406b81331362 0x30413287d91016 0x1322099c8f101d2)) (q (w 0x301416984ef05a2 0x18c442b859d10ce 0xf344d38ac50c5e 0x2154402860b0bee) (w 0xe1c3ee426590c6 0xb4c168435584b6 0x23c4099835505a3 0xb440d341338052)))))))) (q (q (q (q (q (q (q (w 0x4ce478813310f2 0x13c430584811531 0x132427084e509de 0x1dcc13287330266) (w 0x1e0c478878d0f16 0x1e3c3568785123e 0x166440441338c02 0xb4657081a78f9a)) (q (w 0x2aec0dc863307d1 0x1f2c403886d06e6 0x1dcc132813305a2 0x1e2c356891f11e2) (w 0x18043c787850f06 0x18cc2e2413381d2 0x4cc525426590ae 0x4ce02880c70a62))) (q (q (w 0x8d2168c11b1569 0x2a2c324802b0046 0xa409a8afc846b 0xe1e08f88e286ab) (w 0x8041fac0470899 0x8041fa84d48903 0xfd6349863f023a 0x2e820fac59303e9)) (q (w 0x14c642f88611202 0x9d21dac0310769 0xc41d942758062 0x171601886f48767) (w 0x1e022e8c0311351 0xc43ac46038062 0x185e0188a8c8c0f 0x4a32dc03114e5)))) (q (q (q (w 0xc454b40138062 0xb8e01882e28ccf 0x6200bc031002d 0xc45a840198062) (w 0x22601880888d27 0xbc236ec0310fc9 0xc43d342f18062 0x1c4601887c48deb)) (q (w 0xb9a3acc0310fdd 0xc459a42e78062 0xd8601883608ebb 0xaca3bfc0311061) (w 0xc453442b38062 0x1e9e01889f08f03 0x1aea018c03110b5 0x1a5457682bf04f2))) (q (q (w 0x10c240826d0622 0x1bf41aa813517ee 0x1e3c35686d707ea 0x1aee014878311e2) (w 0x9b418886950595 0x4d437e8bf70902 0x1e3c35683f506aa 0xb2e014878311e2)) (q (w 0xd1411981cd0679 0xc4449644818612 0xafc240877a8f8b 0x11344e387c50e36) (w 0x18ec34886410c92 0xb6c11c42bf8182 0x7840bb81a3138e 0x1c6c0b082590712))))) (q (q (q (q (w 0xafc0fe83450ef6 0x1a4400686870c92 0x1692006c0c10c76 0x342e085cb0536) (w 0x11dc200847d08fe 0xd540e4846309aa 0x1a2c36b8aab0c92 0x131c074878b0ee6)) (q (w 0xa41fa87630d7a 0x1e3c356878311e2 0x30402881330c02 0x1aea006c22903f2) (w 0x3408e84d50596 0x23c40fc80c100a2 0x8a409986010f06 0xdcc0dc8602801b))) (q (q (w 0x1f644608815111a 0x3611481f9001a 0x201442b847310c1 0x5de580877a82c3) (w 0x1bf438181cb0dce 0x226447682608537 0x7f414d84270802 0x2a2c16884d51016)) (q (w 0x34003811b01ae 0x7e4060805102c2 0x1e0c478878f0dae 0x3611481330c02) (w 0x10044e381a309e9 0x1e34399846308ee 0x113411a8aab098e 0x23c453b863b0d22)))) (q (q (q (w 0x30436b8a8b0f06 0xa4101805103f2 0x4cc300878f0d5a 0x1b6c23c41a38452) (w 0x68c230829b8ad6 0x341018a8b14ee 0x1ab436b81f90182 0x1e0c4c788f10f1e)) (q (w 0x3611481330c02 0x3f20d1c90503fd 0x68a15fca8b0fee 0xafc0d1c2031522) (w 0x1b0c35a87690cda 0x139427784e3161a 0x14400684c909c2 0x1ab436b81f90182))) (q (q (w 0x1dcc3c2891f0f1e 0x8a409986010f16 0x1da40d18234801b 0x2c34361804b105a) (w 0x133c27084ef09c6 0x304028800d099a 0x1e3c35686d703f2 0x1e0c4788785123e)) (q (w 0x4cc300878b0ee6 0x11dc27a400d8452 0x2aac32481a508c6 0x9b20d1c0290182) (w 0x11dc20084f507b2 0x80402584d5069e 0xfd437e81a3023a 0x1b5c0fc80c100a2)))))) (q (q (q (q (q (w 0x1e0c478878f0d5a 0x4cc300878d0e66 0xa4263800d0452 0x72c38a877a8597) (w 0x109c20082608397 0x13541d481cb0dfa 0x1c08d80d705a2 0x1b5c0fc80c10596)) (q (w 0x18043c188f10f1e 0xb2e00682290266 0x235416dc5f515c5 0x1bea1a2c6e11196) (w 0xd0c3bd43f58622 0xfd458186091506 0x7145df82bf08c3 0x138c41686c30ce6))) (q (q (w 0xb2c26484e509e2 0x1e0c0fc80c100a2 0x1e3c35686d70de6 0x341a28785123e) (w 0x4cc300878b0ee6 0x118411a42cb8452 0x1b0c02581c5177e 0x133c27884e3105a)) (q (w 0x1441a282cb099a 0x1b5c37981f90182 0x1e1448f878f0d5a 0x1e2c3b9878311e2) (w 0x3411481330c02 0x11dc22086f68597 0x1a4426484f5089a 0x2aac31d84e5034a)))) (q (q (q (w 0x118a220c0c10fee 0x133c27182350536 0x2a2c53b8441099a 0x1ccc00682cb0406) (w 0x1ab448f88f1131e 0x1e143c1878d0dae 0x14409986010f1e 0x3611481f90182)) (q (w 0xffc23a86f50ba1 0x5dc168429b89fa 0x8d432481fd01ae 0x71c02586e70052) (w 0x5de47884630e26 0x20741b981b90535 0x1f84464889511a6 0x340fc805110d6))) (q (q (w 0x30402881770452 0x1b5c3c1822903f2 0x180446e878f0d5a 0x5de1148133001a) (w 0x9f20e3c28303c1 0x1da415f88e31522 0x1ffc3618673167a 0x139427784e3105a)) (q (w 0x1ab448f87730992 0x1e3c3c2878b0dae 0x234c40e85f50c02 0x5dc09988dd112a) (w 0x8a40fc80c100a2 0x35433a4177801a 0x109c26a41e18182 0xd941b987ca8507))))) (q (q (q (q (w 0x71e0e382328537 0x2afa165c1210e81 0x19c402182050d2e 0x30402880fd1556) (w 0x1e3c356822903f2 0x816300878311e2 0xf940e682bb0465 0xdcc0dc83c1067e)) (q (w 0x1f8444a881d0406 0x1e3c356813310d6 0x8a40fc80510c02 0x5de0bb80e9001a) (w 0x22520d3c1a710d9 0x1b6c5f94441801a 0x304028804b026a 0x1e3c356822903f2))) (q (q (w 0x1136300878311e2 0x80c548827d161d 0x1b0c11a83e90ed2 0x13bc271882d0096) (w 0x6e41e084cd099e 0x1ab448f88f10ee6 0x1e0c3c5881d0dae 0xdcc300878f0f0a)) (q (w 0x4cc46e886b0fc2 0x8a40fc80c100a2 0x5de2208177001a 0x11063f585990fc5) (w 0x1e3c36b8c5b0409 0x8040d142058c02 0x172a230c2d1069e 0xeac35b447385a6)))) (q (q (q (w 0x3b402581a288f3 0x13d426684c908ee 0x30402881a509ca 0x247c3c786ad03f2) (w 0x1ccc3c188f10f0a 0x8a446e86010f1a 0x98223fc00d02ee 0x13544d7844d01ae)) (q (w 0x11841d4878311e2 0x30423f802915ca 0x247c26684c911ba 0x1e34399800d0f0a) (w 0x144300878f0dae 0x5dc114813303f2 0x238c2d389f6889b 0x113423b847d08e6))) (q (q (w 0x1354469841f09fa 0x13240148ae5040a 0x7e40608051099a 0x1e0c4788785123e) (w 0x4cc300878b0ee6 0x3411481771192 0x9f41c3417788fe 0x7ec1018a9111a6)) (q (w 0x237436187691192 0x133c0258234840b 0x20b43398205057e 0x11fc0bb84ef09c6) (w 0x23c43b9813311ba 0x1e2c36b86ad123e 0x18043c787850f06 0x7e40608051001a))))))) (q (q (q (q (q (q (w 0x29ac3c0400d8452 0x9943198b1e8097 0x1b8c55d8a4b158a 0x292c0e0826506e6) (w 0x247c26680ed0dc6 0x7e402886010f0a 0x4ce00685010452 0x10c0d3829b0ba9)) (q (w 0x1c4c525864104ca 0x102c20381330182 0x3411481f900a2 0x1e0c478878f0d5a) (w 0x1e1448f84cd01d2 0x1e1448f84c90c02 0x8bc14141338c02 0x1ada0bbc0070236))) (q (q (w 0xd3c0e8826d0532 0x10c4a984d50622 0x190408e8bf70402 0x1c4c36186ff02ee) (w 0x23c43c786ad0dae 0x5de5308783131e 0x31820d3c16110d5 0x181410187c50b56)) (q (w 0x5da102c98f09f2 0x277c264840b080e 0x29843c2891f046b 0x8a40fc80c10266) (w 0x1edc1324133801a 0xa0e27084e51496 0xa0a132c26510d5 0x1404114805103f2)))) (q (q (q (w 0x2502141c133001a 0x182c2d285a10582 0x69c32b889503fe 0x1b0c3738769040a) (w 0x13bc27884e3105a 0x7e4060805109ca 0x8a409984e10a02 0x1ccc3c786d70f06)) (q (w 0x29843c587730f1a 0x8ba099c00d0506 0x13e44a982cd126a 0x1b5c11481f90182) (w 0x1e141df891f0f1e 0x345308783131e 0x167449f85c283ff 0xf343ee862f05a6))) (q (q (w 0x1f0c12d860b0bee 0x6c440342058f96 0x29e4262422f8d62 0x2cec141c61d092a) (w 0x110414dc60b0316 0x13e437487168583 0x135406b82bd17e6 0x30436181e10346)) (q (w 0x18241cd815683c3 0x1abc1c588a482af 0x14140d281570ef6 0x784003804301fa) (w 0x101c38986c30cde 0x13344ef84c90816 0x340fc80c100a2 0x247c3c786ad0de6))))) (q (q (q (q (w 0x1e0c4c788f10f0a 0x8a4300878d0e66 0x8bc16041578266 0x7861028441020e) (w 0x18bc318859d0aed 0x17dc30583cd134e 0x13bc0f08855100a 0x292c0ab84e109ca)) (q (w 0x34280805103f2 0x4cc300878b0ee6 0x30411a41578452 0x1e1448f800d03f2) (w 0x7860ab82290c02 0x304205840302ed 0x55c006822903f2 0x2b72102c1e109c6))) (q (q (w 0xe920ebc1d715be 0xea42888235850a 0x3f422482d1045a 0x2a4460281d702ee) (w 0x2efc10284cf057e 0x19cc36f875f0ed2 0x13c4271882d0d86 0x7fc0f084e509de)) (q (w 0x7e4060805102ae 0x1ab436b86f3001a 0x1e141df891f0f1e 0x1e2c3b9878d0e1a) (w 0x4ce11481330c02 0x55e00980190e89 0x62a0bbc0190e81 0x191c01a41d78506)))) (q (q (q (w 0x41c0d8829a806b 0x199c0dc881483c3 0x10ea0ffc3730c66 0x1dcc37083450c0a) (w 0x18043c1878b131e 0x3428081ff111a 0x218c0fc87d90ad6 0x4cc46e822900a2)) (q (w 0x3406387c6801b 0x101c138846280a3 0x13342648ad301d6 0xc5c52940c796fa) (w 0x31c44a888111a6 0x1e143c1891f11e2 0x4ce02887e10c02 0x7742e48ad90a19))) (q (q (w 0x13cc12a82990546 0x1b9c2ef8311075a 0x2fdc1a7813d0d2a 0x13c023871308c6) (w 0x31c5de840717e6 0x23c43b989df0992 0x1b5c341891f077e 0x1e143c1878b01e6)) (q (w 0x464300846b0f1e 0x4cc1a0809b0fc2 0x31a099c325001a 0x1e143c1891f11e2) (w 0x7fe07a886a83f3 0x18043c2891f099a 0x1f32099c1330fc2 0x214a102c8571852)))))) (q (q (q (q (q (w 0x7a4544422d801a 0x2ac409081250e82 0x8b4074881d0372 0x2fda141c98b0266) (w 0x49c44082998616 0x2c940dc809702a2 0x118c435881d117a 0x247c4ef84c9080e)) (q (w 0x30411685fb0f0a 0x3a414181330262 0xa0c1bb88528507 0x22544c58133001a) (w 0xa0e14c8b248267 0xfb417483b507d1 0xafe4838a74857b 0xfc453780091509))) (q (q (w 0xb062fd878d0e66 0x23221a2c1eb1725 0x4cc1c3c0e917f2 0x2bca1c5c98b00a2) (w 0x7fc3f0439b85ee 0x14621c5c38b03ff 0x262a1d6c1e70b12 0x173c28b438b8716)) (q (w 0x2cf431585e51592 0xffc40186350782 0x10ee07c87e7037e 0xe5c09285e7172d) (w 0x275c0b28193032a 0xb7417a82e90eb2 0xf040df837707ca 0xbd640e80f90ffe)))) (q (q (q (w 0xa221f2c2c5035d 0xcac5928b8904f2 0x1b34006830b0532 0x17ec3c587730f1e) (w 0xbd4435444981de 0x4cc1c5822d070e 0x79c2c4851e8267 0x4ce099898a85eb)) (q (w 0xe1e09383cd0061 0xf3448e85ed0c51 0x1aca1c5c5f7024e 0x65a1f2c68f07ca) (w 0xf3448e8c091732 0x11362fb85fd024e 0x201a099c1331129 0x11863f58abb13ca))) (q (q (w 0x58423fcb3917ed 0x132426a80c706aa 0x1e143c1891f11e2 0x26c23081190c02) (w 0x3a4319860b0456 0x582063c0eb01e2 0x31c1b8860103f2 0x14aa063c0510382)) (q (w 0xa643c28b25123e 0x3d43e581618c02 0x182c115809b018e 0x31e099898b0c66) (w 0x12ac3eb82bb1225 0x17d42ce83eb0fba 0x6d41cd87130ee6 0x19043c58ac50c56))))) (q (q (q (q (w 0x180414c83c10f82 0x1f0c07c80fb01de 0x26c02881c10f96 0x706319860b0456) (w 0x2fe44088b9d0fe5 0x170a0fcc63306e2 0x15e42ce82bb0ee6 0x186431583eb0f16)) (q (w 0x288c1e081b50c02 0x7e442f89e1100a 0x3a40e080f101ea 0x262c319860b00a2) (w 0x2972063c133018e 0x118c592883b1292 0x21241de8407084a 0x263c2fa859d0992))) (q (q (w 0x1e0c562862b123e 0x18040dc83c10f0a 0x4c4060800d1006 0x1d620e0c0e90c66) (w 0xcfc19c85c50632 0x12060dc82bc83f3 0x14ae1bb8633100a 0x14ac07c816108c1)) (q (w 0x3a40e0837703f2 0x8ac06381310182 0x58609986330c16 0x262a0e0c71112a1) (w 0x18cc15e416182c2 0x118631981c0857b 0x17022bbc90314b9 0x1c4c55485a188fa)))) (q (q (q (w 0x10ec3208649109e 0x15dc41d80ef0532 0x133426480e90052 0x18ac48f87730b3a) (w 0x6e41e087850f16 0x211c41e88030c02 0x8ac09880c1001a 0x262a115c6330c16)) (q (w 0x10ee1bb81f901d2 0xaf42bbc1b9125d 0x1c44e945ab86ee 0x8ac21d852b0b56) (w 0x1c60b08133018e 0xfb41f483b10eb1 0x5862038712818f 0x2fdc3c2864116c1))) (q (q (w 0xc240f588890c02 0x266419c833f10da 0x220c07480f301d6 0x8143e6800d107e) (w 0x10ee441846a8457 0x107c1ff806308b5 0x13245de8135110e 0x116a2e2c88301d6)) (q (w 0x4f40d487af012a 0x107c09a88870b8a 0x23c42648bbd07fe 0x1e0c08c8683123e) (w 0x1804436878f0f0a 0x10ec075822b06ce 0x3441f888309b2 0x81603882050f9a))))))))) (q (q (q (q (q (q (q (q (w 0x185a115cc25161d 0xf3c5ec443b96ce 0x2d04499843a8b8b 0x309444845cf8c16) (w 0x6dc3d7822b0b9e 0x23a439f422b8336 0x8ac5588121024a 0x7ec0f6824e8457)) (q (w 0x484092834d0e7e 0x221c04b8151021e 0x118c20384011112 0x1b5c48f8b250992) (w 0xc2c3c787850532 0x6c4226886d0c02 0x8ac42b80f90fda 0x3441f888301d2))) (q (q (w 0xfd2115c8091316 0xf944da83f58a4a 0x6bc13d82c50b4a 0x13d422482890b82) (w 0x1e3c36b8783161e 0x1e2c3b9878d0e66 0x1a343b5864113a6 0x101c07d80ef0c76)) (q (w 0x2c94231847d08ee 0x247c2648299099a 0x9d20d7c6010f0a 0x164c1c182c5879e) (w 0x167449583e50c56 0xa2416085c104f6 0x6bc5fd88910892 0x101c23b847d1112)))) (q (q (q (w 0x3bc592864108c6 0x133426489d301f6 0x1e2c14c891f0ee6 0x252449286010f0a) (w 0x4cc00688090456 0x81409880711106 0x179c18c83d080e3 0x131460186168267)) (q (w 0x179c09981e30922 0xce419f892b0c36 0x6be1c9860b17de 0x17b418c894d0c5d) (w 0x215407a87ca840b 0xd6c0c680de8457 0xc413a831d072e 0x11bc3eb40df8bee))) (q (q (w 0x2c941f2c7d507a3 0x1544f4852581ea 0xf4c1ff87cf0c5e 0x3d440245d589b2) (w 0x3ac13846058f86 0x1902314c7c910c2 0x3ac08a813d18c6 0x8ac14187c9022b)) (q (w 0x1e0c478878f0d06 0x190408e8aec8caf 0x19b61d582d11506 0xf4c31c82050671) (w 0xc4435c42059266 0xf7c320827b17ee 0x8141d382d11506 0x13cc38984630cda))))) (q (q (q (q (w 0x1e3c36b86f308ee 0x1e1448f8ad30992 0x25425e845e840b 0x6b44ef87a10fa6) (w 0x1ccc2b984f50faa 0x247c26483ff0f1a 0x220213dc5fb0f0a 0x78c13d82050726)) (q (w 0xffc074833f068a 0x1e1448f84c90052 0xf4c31c898b0bf6 0x118a102c4d900a2) (w 0x11dc27987130cae 0x15cc3f0427b8052 0x13244c5827b07bf 0x17ec3c2891f15a6))) (q (q (w 0x17b45bb89d68caf 0x10dc4d785010baa 0xa4018810f09aa 0x11dc23184a50bee) (w 0x13ec29286288ce3 0x19c417a85d50bd2 0xffc252847708c6 0x17dc1e986390052)) (q (w 0x19c653a89ae8a4b 0x195c1e6852507bd 0x1e0c4c788f10c0a 0x1e1448f84c915a6) (w 0x1496028898b0bf6 0x1f2c22f8c3d144d 0x149233ac3ff13d6 0x159c26a4205840a)))) (q (q (q (w 0x1f2c28080eb187a 0x129426c80290cea 0x149623b846309e6 0x1c4c29281150fc1) (w 0xa4569847709e6 0x262c1b383df0992 0x1e0c478878f0d06 0x1442fd8785123e)) (q (w 0x3d41f282d4822b 0x17542f484fb0c52 0x17dc1e986390052 0x18a407a87e087cb) (w 0x11dc23183e51526 0x1e0c4c788f1094a 0x247c264802915a6 0xf3402885fb0f0a))) (q (q (w 0x4541bd898b0c0a 0xf7c1e982050c72 0x35408e81a2822b 0x116420f820589aa) (w 0xd14440862d012e 0x4c41ff80e910a6 0x1294519837b864a 0x1e0c478898b001a)) (q (w 0x247c264878d0e66 0xf9608a85fb0f0a 0x27c26b84bd01a1 0x49439d8087159a) (w 0x1ea45e782e70242 0x2c6a173c8030fce 0x1eb44f584fb8122 0x182438b452587fe)))))) (q (q (q (q (q (w 0xea410585270bab 0xc4c1688a8b0756 0x19bc34f80fd000e 0x69401487130d86) (w 0x1ecc27d88b08c53 0x13ee1ff84070802 0x7a4316c09f007d 0x17f4595880d0122)) (q (w 0x18a422085250b32 0x1c4c33780fd01a6 0x43c26a841f09f6 0x6b417383451562) (w 0xf9427a819b034a 0x1b5c074800d064a 0x1ccc3c188f10f1e 0xa41ff8ad30f1a))) (q (q (w 0x17ec3c2891f0992 0x4c41e986391316 0x21aa173c071022a 0x247c56988810506) (w 0xf964c585fb0f0a 0x1ffc292c1b10899 0xf9443589d3103a 0x214c074847708c6)) (q (w 0x247c2648ad31316 0x17f600685fb0f0a 0x56c3a28ad109ad 0x2445b782f90082) (w 0x201c3d687eb164a 0x135233ac0e910aa 0xa0c346cae50c52 0x1e3c36b84630cea)))) (q (q (q (w 0xa4569878311e2 0x4c43c2891f0992 0x19d60d681a50336 0xbe45c18ac307f1) (w 0x25c25e845916de 0x20743ff88bd0f7e 0x18e41ff86750802 0x247c264885307a6)) (q (w 0x6b40d2819b0f0a 0x1a3e226881c8ceb 0x17f427a819b0cea 0x3a400682e710a6) (w 0x262c2fd878d0e66 0x214a173c071022a 0xf94231467586ea 0x2b4c33a885306de))) (q (q (w 0x342fd8785123e 0x47c30987a687cb 0xbe424f85f50b4e 0x1efc17a8097097a) (w 0x6b440e88c9117a 0x11dc20084f50336 0xb9c42983e5080e 0xf4c0068639022a)) (q (w 0x13241ff878d0e66 0x1c42fd8785123e 0x47e02384d4822b 0x3ac61e813d0c92) (w 0x118c3f082e78356 0x247c264802915a6 0x18e423b83de8c73 0x23c43c7868307bf))))) (q (q (q (q (w 0x1e1448f84c90f06 0x1c431cc98b0bf6 0x1abe20f84588d2f 0x12941bd46b589aa) (w 0x1e0c478800d14de 0x247c264878d0e66 0xdee4c585fb0f0a 0x22041bd81a50d19)) (q (w 0x23c43c786d7001a 0x13240148ad30f06 0x262c2fd8785123e 0x1a5c098832500e2) (w 0x101c1a288c886f7 0xffc4c580e906f6 0x17ec3c2891f0992 0xd04525422d845a))) (q (q (w 0xc9434b8131045a 0xeac1d48b18845b 0x13545e5834d06aa 0x1efc604810f06ab) (w 0x3bc14c830b103a 0x13d40d6888110d6 0x1b5c07486570bfa 0x1e34399878311e2)) (q (w 0x2b4c4c5822d10a6 0x1e143c7891f0992 0x8b600680710bf6 0x8b431c838b1039) (w 0xf7a116c11500e2 0x1e3c341800d0cea 0x247c264878311e2 0x1c44c585fb0f0a)))) (q (q (q (w 0xdec1f2865686f7 0x3bc1aa43df80e2 0xf6c22443558616 0xa0c3c587730512) (w 0x169c24f43e58bf6 0xbe425e84498bb6 0x22f404883e511c6 0x6b4435881d0f7e)) (q (w 0x100427a88810336 0x195c1ef840708ee 0x1ccc006837b10a6 0x13241ff8ad30f1a) (w 0x262c2fd8785123e 0x456116811500e2 0xdee1b4836700a1 0x15cc173847708c5))) (q (q (w 0x1e0c478878f0d06 0x247c264802915a6 0xf7e4c585fb0f0a 0x214c34b836f0459) (w 0x5da08ac00d022a 0xf720bbc013002e 0x8b61958b8904f2 0xd341d585270415)) (q (w 0x1ada293c4d30696 0x1d022b9c399073a 0x4b409585fd91d6 0x115231cc317123a) (w 0x107c3148a6f094a 0x136410283ff064a 0x1e3c36b800d064a 0x1e34399878311e2))))))) (q (q (q (q (q (q (w 0x1f4c2648407099a 0x18043c2891f13be 0xf7c04d87cb00e2 0xf642e5420580e2) (w 0x18a4184847d0696 0x13cc57284d5067a 0xc9400682c1034a 0x8143ea81eb0136)) (q (w 0x23c43c786d700a2 0x3a43c587730f06 0x247c26484cd0052 0x1c43e586010f0a) (w 0x13241ff82c90fba 0x14410287d503d6 0x18043c2891f022a 0x8141ef8070840b))) (q (q (w 0x262c0748392840b 0x1752102c20500a2 0xb4426a85270752 0x3f4572800701ae) (w 0x9e444e45278182 0xc444a582470f26 0x19b40d18bf70bbe 0x20f429381a501da)) (q (w 0x1e3c36b8325001a 0x1ccc3c188f1077e 0x1b0c4c580290f1a 0x101c389869f0cde) (w 0x17ec3c2891f0992 0x81409880c100e2 0x2ac40928744848f 0x3f411780d311d6)))) (q (q (q (w 0x3a409883250fd6 0x173a069c80706ea 0x12cc43e80fd8c62 0x1354087821b0f5a) (w 0x69453784a50d5e 0x201c321809701a6 0xffc3c188f101d2 0x277c4c584c90052)) (q (w 0xdd42fd8785123e 0x86e23f81a281a7 0xc94006852701da 0x23c43c786d701d2) (w 0xa43c687330f06 0x1a7c33786c31316 0x247c26484070e26 0x30403885fb0f0a))) (q (q (w 0xdd406982050262 0x101c389866f048e 0x81409880c1022a 0x17ec3c2891f0992) (w 0x13c0d140d380e2 0x172c1ec82d1069e 0xb04279862908fa 0x2b9436c84d5109e)) (q (w 0x4c40608325022a 0x23c43c786d7040a 0x1dcc3c687330f06 0x247c26480290f16) (w 0x1c44c585fb0f0a 0x1352117c00d108e 0x4744d782478846 0x3b453781a308ee))))) (q (q (q (q (w 0x20f4117847f834a 0x4c40608325001a 0x1ccc3c188f1040a 0x247c26480290f1a) (w 0x1c44c585fb0f0a 0xd1443a422f81a6 0x26ba2eac37507fe 0x2fbc462426184c2)) (q (w 0x18a41a284fa8c53 0x13d40d683d90b96 0xea4130847708fa 0x1b5c07480d705a2) (w 0x1dcc3c687330f1e 0x107c1ba83ff0f16 0x3041928ae509aa 0x247c26480290262))) (q (q (w 0x1e0c478898b0f0a 0x4c4192821b0bf6 0x13243c6873301d2 0x262c2fd8785123e) (w 0x8bc2ea847f06ea 0x1ccc264802901a6 0x1e34074891f11e2 0x17ec4c587850f06)) (q (w 0x4c4060832500e2 0x13e428740d3840a 0x816108824e81af 0x18ac10dcbf5032d) (w 0x185c13a85f5078e 0x11fe1e78bda845f 0x12a27dc3cf0c55 0x262a025c60b0bee)))) (q (q (q (w 0x34c1bd83171426 0xf9436c87dc81a7 0xa0c23184070faa 0x9ec1ef84f50f92) (w 0x13243c687330136 0x1e1448f84cd0456 0x3d4433427b8c02 0x3e43e445d58fba)) (q (w 0x452314c9e10f82 0x9ee03880d304f6 0x187405080a30989 0x50426a46438316) (w 0x116232bc10f0292 0x2b3a336c4b70852 0x55a33ac5f5079e 0x19b432184e909ce))) (q (q (w 0x19b643e82ad0f5a 0x58c13a80a50e89 0x1a360c5818702ca 0x16c44d286310cd9) (w 0x1a3427484e702ae 0x11bc43b85f50cea 0x27ac16a80970082 0x1e0c4c78501080e)) (q (w 0x1e2c3b9878d0e66 0x182c09883ff01d2 0x1fac0d8800d107a 0x18043c2891f13a6) (w 0x12dc067466d900e 0x257c058801709ae 0x59c2e587450576 0x125404f857902c6)))))) (q (q (q (q (q (w 0x6c40c5861d030e 0x54c09a8a2a8d2f 0x1abe04d84d710e6 0xb1631786130589) (w 0x145c28f85e503ce 0xf3c1e382748d77 0x18542c986bd8c56 0x11f42e0859d0d76)) (q (w 0x1abc21a89af0d2e 0xab427987ad0122 0x1e0c478809b0582 0x1e2c3b9878d0e66) (w 0x132401483ff01d2 0x18043c2891f099a 0x6c4006883d0c16 0x10ea357c875100e))) (q (q (w 0x161417a85170bca 0x21d4357887d0c62 0x274c07787eb0cda 0x3441e8855100e) (w 0x247c26483ff099a 0xbd630586010f0a 0x19bc34f82830a4d 0x1e1438986c308c6)) (q (w 0x1e0c478878f0dae 0xbe431884488cdb 0x25c3d988c5097a 0x22c40d881ad07ca) (w 0x211c42f881109ea 0x19b420384770802 0x1ccc04d800d02e2 0x132401483ff0f1a)))) (q (q (q (w 0x18043c2891f099a 0x34c13d82f50262 0x1ad2224c071022a 0x29bc04b811d094a) (w 0x3b441d89e90346 0x118c3368283034a 0x23c404d800d080e 0xffc3c687330f06)) (q (w 0x247c26684c90052 0x4c406986010f0a 0x1fca337c07104f6 0x19bc42f86af93a6) (w 0x18043c2891f0892 0x454069827b05ea 0x43c1aa444980e2 0x20ec3d48bcf0532))) (q (q (w 0x1b5c04d83d306f2 0x3a43c188f10f1e 0x2aaa337c1ad0336 0xf64168834f009e) (w 0x116425e88670b96 0x1eac04b84d5083e 0xf66098885d15ca 0x1164516842b07f1)) (q (w 0x59c3a184b7016a 0x2d43a1442b82c6 0x10ac0c3893909ce 0x10ae45c87bb012e) (w 0x182c215863114b5 0x1ad636c88188857 0xf941aa810f0856 0x6b433783d90532))))) (q (q (q (q (w 0x100423e84f50336 0x5c4336847508ee 0x1e3c36b809b001a 0x1e34399878311e2) (w 0xffc074878b0ee6 0x247c26684c90052 0xbd409886010f0a 0x1c408a80d304f6)) (q (w 0x1f9a1aac4490a02 0x19c21ecc83b13a6 0x68c23b8531023a 0x6940768a6f0582) (w 0x14c601483ff0fd2 0x13d41f286d90ff5 0x14c44e9866d08ee 0xbd4224850106aa))) (q (q (w 0x23c404d8115001a 0xa43c687330f06 0x1e1448f84cd0992 0x4c403880d30c02) (w 0xb0c2d2427b84f6 0x29d421b85cb0b82 0x11fc11742f589aa 0x91e08e8246845f)) (q (w 0x6cc53784b30f41 0x2a45bd43558336 0x61c0b2816704ea 0x19d42d88baf0316) (w 0x12942d043e58c16 0x1f4c047845705aa 0x29d43ba841f084a 0x43c096812b09aa)))) (q (q (q (w 0xf943eb8bf5032e 0x18bc2ea859d06aa 0x1f244d383cd0c62 0x14431484d90c0a) (w 0x262c07485f70c16 0x1e2c3b9878311e2 0x1e1448f84c907fe 0x18c41c543558bf6)) (q (w 0xd044b1880510ce 0x112628588188717 0x142e4d381b11629 0x11bc3d284af0819) (w 0x142c3f18449037a 0x11dc38982d50df2 0x3041a0819b14de 0x13240148783131e))) (q (q (w 0x3e42fd8785123e 0x18c442744af9316 0x2c544d381270856 0x13d40d686b5134e) (w 0x101c23b8401152a 0x10ae1ff834108ea 0x18c4427836f0899 0x16745174531934e)) (q (w 0x18c421289a509aa 0xb5429888190892 0xe2c07c84af0856 0x3a42fb8341001a) (w 0x1e0c4c788f11316 0x247c264878d0e66 0xf7c1aa85fb0f0a 0x66c61287aa8717)))))))) (q (q (q (q (w 0x258c402844d036e 0x1e8a215c3411076 0x1e92257c1b1036e 0x12cc25787e3037a) (w 0x2d8a2d0c19b14de 0xdbc39d8013013e 0x19be25088f7179e 0x10400b847505a9)) (q (w 0x3a40b181670cde 0xf62338c4a1024e 0x18bc3388965089a 0x49c1e68193032e) (w 0x3a42fb860b0682 0x17bc29c43d981f2 0x1354450841f1136 0x544128810f050e))) (q (q (w 0x204c04b82171846 0x17dc4ef846f101e 0x2440ad467186de 0xb0421a8b2b09ae) (w 0xb5437c8671081a 0x3a41ef80c10e26 0xa43c1898f11e2 0x17ec3c2891f0992)) (q (w 0xdbc4c580f90b42 0x942160c00d1006 0xaec5e7862f06ae 0x172c59580970b3a) (w 0x11f4004880f0b82 0xdbc16084770802 0x3e42d083d91006 0x13241aa838b0856)))) (w 0x3a448f87330ee6 0x262c3c2878d0f16 0x182c00683df0bf6 0x2c18bee))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,3456759802112509794809503356645026060241616900),(4,193521630421024),(5,196269604307017),(6,8121024553),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(23,1071983720276615343),(24,7010591510957923836054),(26,17614319630945720442027993338986151940),(33,12618906069084391374855),(37,9334881264245730042028),(38,886396201694690895436865437737),(40,92369178271848),(42,8818579613908676976836),(56,544993836008177728),(61,4783975407861244568791948342761576232388861972),(68,539803519761609985081052635269),(77,1491011),(85,66800826099900788803485832),(96,548888),(99,9445602261634724995232),(102,130305551278212),(105,815218060121931868),(107,13134550211474074664996),(108,15975105562108967944211),(111,5071072873745186044816098726256792),(113,100067639189659),(115,8120721461),(126,9335137969974447169684),(136,1396149973036507155),(138,1134973633665237084),(143,188017964818439),(151,9224227823600595624093),(153,77380587372628760375746718),(154,3911038545436516827154),(155,6937425968304303876740808297332756),(160,972888033585070151),(171,8043708269823003770934),(176,1783483733333549122),(180,137454926880927),(183,539799287967762446625228865678),(185,96716463925149483609071637),(187,138553096519884),(191,547232367410423296172934414472),(192,995384038536683655),(193,9224480046622554079378),(206,22817841229),(209,58488181977756109082041701954087960582),(211,98962892128308),(215,633901771756583812196700725396),(221,9445818439365110784145),(224,9445872508949119828137),(226,222108194734179),(227,49187358577548517910310562427864137732),(228,224307217989731),(229,15238780575619450617906),(235,626473226597592430475019002004),(238,10773132750418941878276),(239,10773348923201055662084),(240,76472970796814341351121049),(247,828761848849604741),(250,76473302878739515617616004),(252,9334921797192333467796),(255,138550545940501),(258,6789190041979644346503),(261,10847144907794660253702),(262,2150123606938564385632907805646854),(269,72544367756477362286616726),(273,3800484193328966434857),(277,819754098428919829),(278,3568538476257635046128936893837132156448686086),(279,9445813924218598056086),(280,138554573168781),(282,11658833180482817392668),(285,279805884676462600526424834080),(286,227056063946774),(287,1387199398966370324),(290,34156176271758433135837230),(291,188021387747335),(299,125359158239381),(301,16980517047),(302,22951780407),(304,68623545465425249083121153958574702596),(305,22817562677),(306,98960341909556),(307,1441187619047546897),(310,807226369962101595873919500329),(312,123625283092449297627758596),(313,743160462661034004),(314,12483674284),(317,819721659749302364),(318,911158025127196121158239486018),(321,15091134545641507037205),(324,1010270297401716449599853969456),(325,9445800424966601416864),(332,207261633257479),(333,9335079442969091350676),(335,7464659628803211030386869069488136),(336,148438297731078),(339,140754267463870),(342,911230263721344433026392137745),(343,1062975418490331305),(345,76171219006822037211971756),(350,1139516820946231456),(351,187473645346838),(352,626452974876022648755146424385),(354,1126035162746159263),(356,1139543212245418148),(357,9297875169613139984516),(358,13135613061535890161741),(360,170428463505427),(364,58488323989284749049410166249490931756),(365,16980517095),(369,633901771793504321941212995729),(371,1012738325623492070250482147332),(375,139104731275423),(376,132504104681649),(377,3456759802610970310560007358970267057571020804),(378,61151912014806209675519645191368089622),(381,132504104460433),(382,1441187619047604249),(385,4868350291209779315007319813783688),(386,1080969475564830864),(387,1031423831812808851),(394,11363649248705133256724),(401,34154847944022551831978004),(410,6567788573550717616156),(413,1139536614974202029),(418,8449491592453157101716),(424,31435871654545605177688086),(425,824256599485046934),(428,855785096552431766),(431,107598235332395619991330857),(432,7121271971551890366617),(445,833266548525178984),(451,6789226072426266484889),(454,155035367604251),(455,12101532526851450544135),(457,100617462030484),(458,106115154485398),(461,1085473624411070621),(465,139103590424749),(470,1085493419445690537),(473,106115691282591),(474,12953575596),(476,869295344739147911),(478,13208364209916567396422),(479,3416421),(482,15827554140711836352531),(485,9445872477612367298735),(488,108207347042396888121933831),(492,3791471079915271557283577952636306147372105749),(498,5132041434884020786037140868988952),(503,1031424932129874068),(506,124825686516299126492553255),(507,108311694327940),(508,109411205955716),(509,14631461010),(510,124804368744580),(523,125358017413317),(524,112163609419908),(525,125357748953220),(526,125358017388676),(531,1468229558448218118),(535,113263121064070),(536,139104396042430),(537,126457663250566),(541,9445859000902237913247),(542,84627796074365790785314838),(544,815237304729124892),(548,1139497574660358198),(549,10330487447245501399045),(550,55617339971800228359774356),(553,102762605831886954201014292),(560,1139543209829400745),(561,224307486228546),(563,112709740839044),(565,4464589504577246797844),(567,1612355193965158407),(568,5354734420190529641733038620614660),(569,111225344855152482161532969),(572,122105418783589787358388268),(575,1153017722612998294),(576,9445602261633785389209),(577,128452353245149422426816524),(578,1261038135790534681),(582,140754468577477),(585,1139516820946346144),(591,4665469252651981267735742023606408),(593,8781582534722819711121),(599,725166961448943632),(607,140754468872423),(610,1080994217999302828),(616,414375150746861588),(623,990912328638914717),(637,140753461698719),(639,15436906723),(645,76471310324123234445688860),(650,8120721463),(658,55617339971799678469742740),(659,312073352306889129885289641558681731123550584414838788),(661,9334921794992504774708),(664,626452974138324048434080645160),(665,131404995559591),(669,130857387475110),(670,8781690634857772146854),(691,462830544142511811332885547935444894892036),(696,3911052053483666726916),(697,14905446628856040955950),(698,9297983256004196974724),(699,106113677860892),(704,1639371844329504812),(705,490947340065587244),(715,1135039063399170220),(716,100617461948569),(717,1031430430090764457),(721,201218144985134),(722,201218077802542),(725,1139516819939467292),(732,1080995317645164718),(734,886454532439467932373360123940),(738,140753663025311),(742,6899897530768982007965),(743,77380587593306241628364948),(744,9298240002969432588484),(745,1585453991985782816),(746,1080962876816883733),(752,237502699683890),(766,76169115852785214945378438),(769,1139536612759634080),(770,98966650945557),(771,1153027619828261009),(772,27112988730),(777,135255903658143),(779,1153056756215414943),(787,76473007568705299435217053),(788,98966516727829),(789,17181819070),(790,59243416400319521383055493),(796,76169115861799012075298973),(797,1751936540138848260),(798,1153060608667123868),(799,1769950938648330244),(800,1787965337157812228),(801,5132068672287477190451355664416913),(802,15384809751750262292499),(803,1823994134176776196),(804,1842008532686258180),(805,27985150020),(806,22817251348),(807,11843318661460032880688),(808,2793769),(810,3252489),(811,103370574050975667736207496),(813,828762948898226326),(815,3350799),(817,3481873),(818,3547409),(819,633901773084789919550507647136),(820,11363649242107861958661),(821,100617461899412),(822,513163423129345910647871396612144967622660),(823,23112659876102760094597396029865306327091317358632),(825,3350805),(826,137454457053343),(827,1139531662205255704),(830,1265547233580154912),(832,3514649),(833,3547417),(834,3186971),(836,3350811),(837,3547421),(838,4462580775571844199187077068275766),(839,76169115861792414401503380),(841,9445872513900143394990),(842,3252517),(843,2256022776069098108363080431538479060175686014443610308662),(845,3350821),(847,3252519),(849,3350823),(852,3481897),(854,3547433),(855,1531349228101337141),(856,100617461932185),(857,1783483730447679532),(859,1819512527466643500),(860,1842030525603495980),(861,75566645439068828461244575),(862,140753461674143),(863,6752323580377926148246),(864,220459195531330),(865,222658218786882),(867,1337602078235050020),(870,3547445),(871,1445689568937812006),(875,3547447),(876,16980517093),(878,1139545961829769400),(879,3350845),(882,3910998008641286946860),(883,3350847),(887,19647258394216945212899348),(889,3547457),(891,247610980104290664207699984388),(895,3252551),(896,3318087),(898,12654934849062871531528),(900,3449161),(901,3481929),(902,3514697),(903,69823878703367138647023751),(905,217710416461890),(907,229256362475570),(908,26844553274),(909,27381424186),(911,31435871794173687307223060),(913,3514709),(915,2892119),(918,12581165904211053658180),(920,12101519019901194674201),(921,3514721),(924,176477790928928),(925,756685010740740136),(927,864771401797632064),(928,138548264091780),(930,819735405523927094),(932,1387141674538803225),(933,3481957),(936,31133566412661804285370376),(937,828761848245624985),(938,279807698323500495343442067494),(939,3481959),(940,106115355779241),(941,3837337142482669436936),(942,1139540462862188716),(947,1035908187637710950),(953,3481969),(957,227057339220018),(958,810728206269186100),(959,981897982156251301),(960,1126035162746249388),(963,544971293066657824),(964,463921344053166100),(968,881506399244266231986032812052),(969,4464580475937112850464),(970,107598382910851808959569961),(971,119860593524856),(972,1031427131354554537),(973,824242854582845560),(974,1040455772025577638),(975,43984827621405),(979,1040433780048076967),(984,3911128614676862124036),(986,8486529173794392449040),(988,9076838540037124972679),(994,15238406774648604123174),(1000,1040455772025577641),(1005,7221171720672784258876600706965572),(1016,9335160519309470974136),(1020,10920940892388331790341),(1024,8412688185645274931336),(1029,27716837426),(1030,86871217586308),(1039,1035953266741813289),(1040,905298849701363728),(1041,7416248718502241697832),(1043,869295345544569001),(1044,58488323989284749049410164600022073376),(1046,224307486367810),(1049,1153054009651175600),(1050,1035937876733272169),(1051,72544293960510360868069524),(1052,633901773527669423096294776980),(1057,8449437547607555735699),(1074,59847953106111429574983815),(1079,1040457421494231175),(1080,4464580475937247166496),(1090,58488323989284749049410166249289588768),(1095,132506655170758),(1099,8892371076208741654664),(1101,8523251547150365376678),(1104,12819292332),(1105,1153054011597578416),(1107,36574175475913290428973073),(1109,80273342496888),(1111,824258248953766021),(1115,911158025053409146512668680231),(1126,841829452516177347846678298628),(1133,27381424189),(1139,8855473083358559150134),(1140,828761848581095557),(1141,828761848581169285),(1143,1387141674270367769),(1144,3383639),(1145,3383607),(1146,2287643992258695602198),(1148,130857387319462),(1149,1261038134381191188),(1150,1544752266052026376),(1151,6678442018044948668556),(1154,16980345025),(1156,1535763211088166944),(1157,833231906056503320),(1158,17181941980),(1159,833265447134494760),(1160,1878068121399910453),(1162,1153058960070680735),(1163,17247961152),(1164,12654934865557425012774),(1165,828762947891486870),(1166,828762948696793238),(1167,3416405),(1168,187472907206688),(1169,833250047998476328),(1171,1072180899670766655730818007062),(1172,833250051756556328),(1173,17181941996),(1176,19647332212727234408218646),(1177,135802035544212),(1178,13134550210374361489413),(1179,140754468692125),(1180,5866771765253798805646),(1181,1153027619828392103),(1182,1387138925356941332),(1183,139104999932013),(1184,7464798320405253595352205399293984),(1185,1153060609002873052),(1186,1400655222401269792),(1187,1396207697866973234),(1189,3911052053485881507884),(1191,101167217746067),(1194,66796988920401885345120297),(1195,544965795038658580),(1196,8855464075059792781364),(1197,7010591510957722353799),(1198,8855464076159304409142),(1200,756693258621624360),(1202,6825997952930667626524),(1203,8412688185645274824836),(1204,841831266974849477654486622214),(1206,3416373),(1207,833250050884157480),(1208,833258850064728118),(1209,1153060609002676381),(1210,2793781),(1211,1535756613347213332),(1212,306273915075067924),(1213,306275014788022292),(1214,2924885),(1215,3837377684774584614932),(1216,8855464059666629992472),(1217,7010591510958125162646),(1218,140754467790941),(1219,1080989268317249641),(1220,1135039062794510441),(1221,66527433555988),(1222,8120729620),(1223,3383655),(1224,139104395649183),(1225,1080990362527146085),(1226,8892159400978538594440),(1227,77380144857937673180225672),(1228,101167352160404),(1229,8892199939422498898056),(1230,101167217803315),(1231,11400556238304780271652),(1232,65288783422205409042309253),(1233,6678482550991350866070),(1234,140754468913390),(1235,140754468397215),(1238,1387141674270367780),(1239,32040223910915573769846788),(1241,262466260354336282576882688044),(1243,12581147876616525365316),(1244,1139536614974398660),(1245,1139536614974398628),(1246,1396149973036736550),(1248,9224412492627606724791),(1249,1531353631047827548),(1250,3514711),(1251,178283313818643190094904737796),(1252,828762948898103443),(1253,89464348029142593159110694),(1254,89464680070542517336350758),(1255,8449433044008532385925),(1256,828762948898103429),(1257,22817447965),(1258,107598124629397786098835497),(1259,16845750444),(1260,315282213841453078),(1261,2695465),(1262,34154847944035746575597576),(1263,186923755470921),(1264,98966515687445),(1265,193528072994848),(1267,7010605009111549714582),(1270,8412616116501197168692),(1271,101167352160420),(1273,12101573059248231096328),(1274,1387138925356941337),(1275,130857387704518),(1276,9224480046622017282195),(1277,990890881585020980),(1278,34156213156234434437316640),(1279,34156139369258139599110176),(1280,12101573074642065236038),(1281,1387137825643986969),(1282,22079373332),(1283,99516809379891),(1284,101167217918085),(1285,1139536614974136484),(1286,1080964526151753840),(1287,2793753),(1288,22817644612),(1290,257506036793989633953746812936),(1291,315282212633387028),(1292,1950087779065298969),(1293,414348759582031892),(1294,6789163015433339715732),(1295,9224480046622621188243),(1296,22818627676),(1298,1153060609338491070),(1300,8707894651362471149736),(1304,2548009),(1306,267426484283635801780595769380),(1307,1135032463845695593),(1308,279796513545776008663348224020),(1309,6752265019837868179496),(1310,9445872477612233072813),(1311,8117346603139205333137),(1312,8523413684433733386406),(1313,186923755315220),(1314,3837386691973973590038),(1315,1026923531727184040),(1316,6789226077372860645496),(1318,815249400431616153),(1319,8120746006),(1320,9224227823600260079773),(1322,1108012517094375535),(1323,6789226070776663449735),(1324,815246651383808100),(1325,1153060609606951141),(1327,124806919266468),(1329,207264116506656),(1330,1022418282630906004),(1331,1080989263015518249),(1334,13208364209916567396390),(1336,137455463809135),(1338,188023401160726),(1339,188023401013255),(1340,8744747577974843482260),(1341,77380144826437215941165225),(1343,6494006103054195196039),(1344,7969925795479666851976),(1345,544971293200875552),(1347,1080973869852729385),(1349,170427993604115),(1351,125355601207437),(1352,201218077802535),(1356,76472675162475864973869080),(1357,12101573076290862874632),(1358,3394507171931082637332),(1359,77380587620358628872487093),(1360,27984953364),(1361,140754468913342),(1362,13577880060690827116592),(1363,77380587534779237883355304),(1364,1837530777488334914),(1365,163423802254450952530827460612),(1366,1040457421293019305),(1367,1657386792460812336),(1368,6678482550991082406036),(1371,15385134056558467522610),(1372,125351909728297),(1373,12953575478),(1374,981897982156210240),(1376,5792966771810396831864),(1377,62871559003799854209179781),(1378,139104731275454),(1380,1085473624880840863),(1381,4990042273254063587134293620932776),(1387,7084364968207005712532),(1392,106115154485396),(1394,19949305399692064763060228),(1396,99515734843429),(1397,1603340298196131876),(1399,1441203012411818032),(1400,13577312602188096593959),(1404,1261030437799796741),(1405,59152937987188693109471610799615492132),(1406,30830265051111516765470724),(1407,3088665),(1409,14905446628855839596585),(1410,106115154485412),(1412,32039338422138197692694532),(1415,17247895616),(1422,108312969494662),(1423,77380587620352028849905832),(1426,1842008535035191302),(1427,89464348029139843910148101),(1428,6789226074625289691271),(1431,707149264137011320),(1432,135801834078356),(1435,252559716987521837668862312452),(1437,16980517084),(1439,8486529194685113376822),(1440,16980517037),(1441,1135008822264774680),(1442,1139532215585316984),(1443,262463237744553761983627837444),(1444,10367538587771379154952),(1445,119860592836685),(1446,1085487370991116408),(1447,1153060609002873019),(1449,1071983720276615337),(1450,1130538762374013094),(1452,564555368375268550273622294676),(1453,102816485245076),(1454,237500686270496),(1455,74357461319984127709347974),(1458,140754468946013),(1460,8043699237882254450808),(1461,23958618180),(1462,11437445232199360462895),(1466,1085497268072218800),(1468,2793593),(1471,3911052053485545758726),(1472,855785096552431639),(1473,4219196807856904024472061639458951),(1475,8855464068462723014696),(1476,51177306242105847302383458256748167174),(1477,13577312605488242303024),(1478,34156139369258138592346129),(1480,126034427845963267241885746),(1482,905331286368460871),(1485,8855193826645483528232),(1487,4381456091637809799042230037659768),(1488,129757876101316),(1489,140754468479159),(1490,3911052053483196825604),(1493,504463086750023717),(1494,463926291855605780),(1495,9335047910074916995096),(1496,140750240489647),(1497,3984965149814424109076),(1498,111225344864159681416273937),(1500,13134590746619634556964),(1501,1387144422915194909),(1502,188021186420761),(1504,55616823422432118175875205),(1505,1080990362527146057),(1506,139104396026076),(1507,32039227755207094104539140),(1508,65289521431600288649969817),(1510,8523224525002509721750),(1512,1261043631469543444),(1513,1396149973036736537),(1514,126044094007427280969244720),(1515,306277763567206420),(1522,1319612968828518444),(1523,127008761307337),(1524,127008962543780),(1525,140754468831459),(1526,1031425481885687956),(1527,1031423831812808852),(1528,140754267545831),(1529,32040297697891868742270982),(1530,131957436235919),(1532,1031430429688012948),(1533,140754468872421),(1534,135802035544197),(1535,140754468774061),(1539,788217906391597201),(1540,55616823417926319323906193),(1542,9335083949869938016388),(1543,7010483411371452121223),(1544,995352147396837396),(1546,1535741218305245192),(1548,1153054011597381808),(1549,11437445230550093045801),(1550,14832050244),(1551,8523224517304988532871),(1552,4464580457792821968916),(1553,8523224525001905701000),(1556,544992735690924057),(1560,16980123831),(1561,1950072384023330824),(1563,100617462030500),(1566,1842008533156159492),(1568,55616491367525793297137797),(1571,65893799828924820876370055),(1573,135802035544228),(1574,7010586999661312336025),(1575,13221437460),(1578,71335072983974559677186180),(1580,2292174751472993094187516430786604),(1585,1540261310808268807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c216ac39d1295 0x9ec06981150582 0x4f46318b0880e3 0x45608c80d381e6) (w 0x9ee04d88810fc2 0x26c43681150f99 0xb0607982e6822b 0xea404a89470499)) (q (w 0x1ae43e981eb0622 0xb3c54d81b30c86 0x7c3d082bb0586 0x19b42dd8941055a) (w 0x1f2c3e187c10cee 0x182c48281150582 0x1384006805104f6 0x138c27884ef09ca))) (q (q (w 0x23c43c786830dae 0x1e34399870d0f06 0x20b42fd878b0ee6 0x1c426380e90136) (w 0x48409285fc803f 0x6c41ba81159562 0x3a440e88530ffe 0x1fb45f781e084f7)) (q (w 0xb9e482883f1012 0x20621aac9610fcd 0x6f459d87a5055a 0x1fea1abc60b0362) (w 0x1f8c25782ad01fa 0x182c1aa837506ae 0xf3c60740fd85ce 0x7413a80b30e76)))) (q (q (q (w 0x149c0b281630f52 0x213c41e8803055a 0x18740c38bef0b26 0x182c098829b1676) (w 0xe2e07480fd05ce 0x484092801d0035 0x1f9c3f18ab10a4e 0xb9c07e838b0fd6)) (q (w 0x3a400f813104f6 0x1e1427284e1001a 0x1e0c478878f0dae 0x1e2c3b9878d0e66) (w 0x1a8c27186c30bf6 0x1c404d882d0ce6 0x26c23587e0803f 0x26c23587cc84f7))) (q (q (w 0x21c41fa83488717 0x170418883a90b4a 0xb0c16785790d72 0x1f2c33b89410c3a) (w 0x182c482838b08d6 0x13c427784e104f6 0x1ccc3c786d70f06 0x17ec3c587730f1a)) (q (w 0x26c3618769105a 0x45213dc07109c6 0x1ffc1ba81070362 0xb9a08ac81d10a6) (w 0xb9e48287ed020e 0xc441d489470571 0x1ae42ce83cf0166 0x9d415d82c30f52))))) (q (q (q (q (w 0x250415682cf0b82 0x20f4401884f02ca 0xa6c2bc8a7917de 0xd5c59d861d030e) (w 0x2e4215cc60b020e 0x23a400d43118752 0x3f45588121024a 0xae43f383750fc6)) (q (w 0x26c416811505ce 0x1e34399878b0ee6 0x13c42fd878f0dae 0x1c427284e109de) (w 0x92207ec27b001a 0x18740f1829114fe 0xf1c54182750576 0x2c40cb83a7079e))) (q (q (w 0x1fec15684af0f46 0x6c09280811676 0xdd407e81010212 0xb9c15c87e70fc6) (w 0x7c13d81150c16 0x1384006809b105a 0x1b5c27884ef09ca 0x1dcc3c687330f1e)) (q (w 0x6e03885fb0f16 0x7e40e86390ffd 0x2284233821506b5 0x18740f181eb098a) (w 0x27244e88b3b186e 0x3f630585f7062e 0xfc407e846b0f81 0x7c1c980e9099e)))) (q (q (q (w 0x247c27284e100a2 0xdec03885fb0f0a 0x7c3588440803f 0x1c4272801b0682) (w 0x7e0f58be88037 0x11aa028c2150d7d 0x46427884e301a6 0x1e0c478878f0d06)) (q (w 0x216403887c90c02 0xea411a40d38036 0xb5c45387930b96 0x3f62fd878b0ee6) (w 0xb4208ac09f0315 0x190427c83130622 0x18c45f8840b10c2 0x182c42c886713f6))) (q (q (w 0x8d648f84cf10d6 0x324124c2bb1505 0x24e40cb817b074e 0x8d407e87ab0162) (w 0x1df40208081024a 0x138407480ff020a 0x138c38984f109de 0x6c442c882d0dbe)) (q (w 0x1e1427287e9100a 0x3441d852b10ae 0x1b5c00d80d310d6 0x9ee03885fb0f1e) (w 0x18c45f8846f10c1 0x219c4fd8291846a 0x45433687ab01fa 0x484092877d003a)))))) (q (q (q (q (q (w 0x13bc305813109c2 0x1b7c271871309e2 0x20140d88859105a 0x215c3c284e50fd2) (w 0x21ac006883b0a56 0x263c3c786d701a6 0x9ec03885fb0f06 0xa4443342b98036)) (q (w 0x1eaa148c86b0c16 0x26bc14880fd022a 0x54c26784d7086a 0x138400e808b0cda) (w 0x1c4c27884ef0262 0x216441686df09c6 0x13943f488050362 0x3441d852b10ae))) (q (q (w 0x1e3c36b80d310d6 0x1e0c4c78785123e 0x6c13d80710bf6 0x35c43042918572) (w 0x2fc4263866d004e 0x219c4fd82350c62 0x2164389860b0262 0x20ec295885709c6)) (q (w 0x1e3c36b886b001a 0x1042fd8785077e 0x61c0b182910efa 0x9ec06981b109c2) (w 0x201403884e50fd2 0x28fc13a40278036 0x1eac0588197079e 0xa443be802701fa)))) (q (q (q (w 0xae40c3816502c6 0x1b7c0d8885704f6 0x20b4402852b0fd2 0x138427284ef09e2) (w 0x3441d885900e2 0x9e00d886b01a6 0x2fd2069c2c108d5 0x31340cb80d7842e)) (q (w 0x6cc06987c9024e 0x16742e482d70f56 0x1a0c478877310ce 0x1e0c3c586310c5e) (w 0x269c1e6860b0f1e 0x21ac13285fb0fd2 0x1394277882d100a 0x3441d885900e2))) (q (q (w 0x6c01388550bee 0x9e094895a8037 0x34e17082ed04e9 0x11ac3e540fd849a) (w 0xf12115c3250456 0xac32082d1071a 0xc2c141832f099e 0x1b3436b878d0532)) (q (w 0x1a243c2891f0f1e 0x1f742ce8bb4846b 0x1e843e6862f04cb 0x6cc0da860b0c62) (w 0x18143f089a7079a 0x9ee2fb832501ea 0x6d455d8ac51039 0x18c413287a08523))))) (q (q (q (q (w 0x269c1e681b30c5e 0x1f843e187cd0c16 0x13bc13d829108d6 0x8ac2fb878b0ee6) (w 0x138c389882d046a 0x1c407384e50bf6 0xf4413e42658036 0x18bc3ee859d07ca)) (q (w 0x269c1e6860b0c62 0x3d459286050fc2 0x263c277832501d2 0x17dc3c587730f06) (w 0x1c4c41682350456 0x39c27285fb09c6 0x996132801b00e2 0xb0c197830d15f5))) (q (q (w 0x17042e485090a06 0x16743e687dd04fa 0xf3431786330c62 0x1f843e1860b134e) (w 0x1b3407384cf08d6 0x1e141df891f0f1e 0x17dc2fd878b0ee6 0x9ec132862884f7)) (q (w 0x1c4c41682350456 0x13bc27185fb01ce 0x6c192807109ca 0x1ec08c81368457) (w 0x18c45f8887680f7 0x182c54c887d08de 0xab460387ac84cb 0x21dc21284d5021e)))) (q (q (q (w 0x21b4132868d0cea 0x20f40d8860b0b56 0x3440388810fd6 0x1e0c4c788f10262) (w 0x1e2c3b9878d0e66 0x2022132c0410bf6 0x214a13dc5770362 0x113440442918d1e)) (q (w 0x9ec1488493107e 0x11bc22442b99246 0xa8c1d742c19532 0x229c3c985c9070a) (w 0x1e9416082a385ae 0x4c40d881bd103a 0x1e2c3b98783131e 0x2d0c14842e78bf6))) (q (q (w 0x1702148c13110a6 0x17dc317859d127e 0x9dc62c43118c16 0xe9c4508a8310e2) (w 0x1e2c3b9831106af 0xb0616083118bf6 0xae4173829107b2 0x13c42778325001a)) (q (w 0x263c3c2891f0dce 0x3a459282650f06 0x20b42718713046a 0x13942fd81310182) (w 0x1c4270801b0456 0x1fb415684ae85cf 0x16ac305844d0a16 0x1f9c3ff89650fc6))))))) (q (q (q (q (q (q (w 0x3a4592826505ce 0x1c4c11a84e1001a 0x4c4060882d09c6 0x1ccc00d84e50456) (w 0x17ec3c587730f1a 0xe645c842ad80e2 0x21dc19684f905cf 0x18c43208bf1061e)) (q (w 0x30454c887d0816 0x2204305891f099e 0xc3c173832c86f7 0x133c20584f90c82) (w 0x1dcc15142e7923e 0x1a5a151c5fb0f16 0x1e2c3b9807109c2 0x24444088070bf6))) (q (q (w 0x9d21c5c00d107a 0x62c0c380a102ca 0x182c1c587ea871b 0xab41bd82a30f5a) (w 0x13843c2878f0d9a 0x3441e85ab10da 0x13bc27886e71102 0x20b42718713046a)) (q (w 0x17ec11581310182 0xe2e038801b09ca 0xf3c13a82eb0191 0x6440cb816502f6) (w 0x4143a281250162 0x1eb4048838b01fe 0x13bc270837b0546 0x1b343c286e709e2)))) (q (q (q (w 0x201c0d882ad0f1e 0x20f42d5886d0fd6 0x1c4c11a8881001a 0x4c4060882d09c6) (w 0x1c427285fb0456 0x4143a240918036 0x244020826501fe 0x1c4c11a84e10fd6)) (q (w 0x4c4060882d09c6 0x6c27285fb0456 0xee43a0409180e2 0x5ee429881d112a) (w 0x1cfc0c8c3cd004d 0x5ec249883f1012 0xae413d80ff020a 0x16ac3f6417b9246))) (q (q (w 0x5ee0bd87e70ffe 0x9c18f81050e81 0x6c41e6891d0522 0x214c40e8b43024e) (w 0x2c43d442658262 0xa8c0b181670cde 0x14c40c381970c5e 0x200c1aa8127079a)) (q (w 0x149213dc60b0bee 0xb9c224429186de 0xc4415cc0c11532 0x1e14156878f0d9a) (w 0x5ec132827b0522 0x17ec2718713046a 0x30441686e70036 0x139427784f10262))))) (q (q (q (q (w 0x244006807109c2 0x9ec14882c10456 0x1b9c27884ef09c2 0x9940bd8783131e) (w 0x138c38982350122 0x17ec09880c1105a 0x8ac038801b09ca 0xa8c3d4427b801a)) (q (w 0x18c40cb884f0162 0x1cec51d89a7079a 0x18ba148c80306aa 0x18c448d819701ae) (w 0x269c09381b1079a 0x35e1b7860b0bee 0x10401383570571 0xa441b780d7101a))) (q (q (w 0x99413d80ff020a 0x1b9c27884ef09c2 0xab43c786cd0f0a 0x8d4006809102f6) (w 0x30441684e30e26 0x1c427285fb0262 0x9f20bdc01b0456 0x85c2ce87f514da)) (q (w 0x246c31787fb03f6 0x269c09383cd0c62 0x1ffc4b287e30c16 0x2442fb817b0fce) (w 0x1e0c3c5898f0ee6 0x20b438985fb046a 0x3427284ef09c6 0x4c4060801b00e2)))) (q (q (q (w 0x30c441f401b8456 0x30da038c853107a 0xf0c13a409183d6 0x26dc267417b8792) (w 0xb7417480de8457 0x189206fc3bb07ce 0xc211ac433093a 0x236c3bd40319142)) (q (w 0x1862132c6490a0a 0xe5a13dc60b0b16 0x59c0c34291878e 0xcb433482648547) (w 0x268a132c4cf065e 0x2dc03042ad8362 0x28c0c542b98422 0xb060b181868147))) (q (q (w 0x220216ec40b0c81 0xac46642e98aea 0x133c19782650623 0xe740ec832a84cb) (w 0x2e241cc86b686ab 0xdee2588bb486af 0xe2e0b2875907d5 0x29021dcc31f1799)) (q (w 0x9d43d386750bd2 0x2a441d589bc8787 0xea44de43c58b4a 0x55a1e8c20b0d6e) (w 0xec413a4157802e 0xf6618b8bcc8763 0xb441efc29d0415 0x1f443b343e59516)))))) (q (q (q (q (q (w 0x103610b889a87eb 0x1a0c48f88f100f5 0x1e143c1878d0dae 0x25f4286442b8f1e) (w 0x20409281508883 0xec61db83b08893 0x19221dbc405178d 0xfd2226c0eb01e6)) (q (w 0x13e416643f587fa 0x232a166c3bf123e 0x15ac0fd82170a5a 0x13bc2e044678ada) (w 0x15ac2b48b3b11aa 0x2302235c98b09c2 0x11be0e681eb15d6 0x237423580e90679))) (q (q (w 0x1c5c184878b0ee6 0xefc237856d0ade 0x212c43186010f0a 0xd6a235c01b001a) (w 0x119c40a85f7079a 0x21e4006884b131e 0x15bc38b83090616 0x17ec3c287830ada)) (q (w 0xd4a237c01b08d6 0xc242788c21021e 0x30a43c1898f08ce 0x3d44258879102a) (w 0x34237896f0fb2 0x17ec3c287170616 0x6c235856d0ade 0x4b409588aa801b)))) (q (q (q (w 0x1ff407887de8037 0xfec23685b881e3 0xfa095c5f30c5e 0x166440d412d8462) (w 0x119e0f183368463 0x8541adc35b1142 0xe4c081810b1156 0x42e00685f7062e)) (q (w 0x4043cd80511155 0xc5c00689990212 0x36c504810c80a3 0x119c018410d862e) (w 0x42c0288393021a 0x2e5427a4051862e 0x9dc4a5410b89aa 0x8560068868821b))) (q (q (w 0x244463405180a2 0x11ae0f38a0a88cf 0x34028836710d1 0x48409288aa80a3) (w 0x11be60a84ce8243 0x113418982dd099d 0x247c27c84250e2e 0x12be2e6827485bb)) (q (w 0x17d433a85b316a9 0x283c47d44b18426 0x10f427a4503899e 0x10f608c81ab177a) (w 0x1416170821104a1 0x7a619f81e90241 0x67c50d450b9812 0x67e3ef87fd01e2))))) (q (q (q (q (w 0x482292c0e91435 0x42a156c2ad11d6 0x20445d88f10e6a 0x22ac3c4871d123e) (w 0x42412b88d1099a 0x173c5f880e90202 0x139430586311676 0x2482085c2ad0ffa)) (q (w 0x33a12bc9df095a 0xf1c252827505d6 0x1cd40cb84f5079e 0x22ac090891f0162) (w 0x3a40808109099a 0x15e45c687bd0a16 0x22ec04b860b0c3a 0x2e32285c8e104ae))) (q (q (w 0x142c0db87bd127e 0x2ac2285c8e10c16 0x2c405541e983d2 0x13d425284b30f7a) (w 0x1334455891f0e6a 0x7a407481010212 0x24cc0f182c48157 0x1724074859d067e)) (q (w 0x1cdc48f8773099a 0x12cc16b84f50e6a 0x142c05581b70f7a 0x238412b88bb012e) (w 0x1394280860b0216 0x3415687fd034a 0x133427c84408217 0x312c07488d1039a)))) (q (q (q (w 0x15e421d81af17e2 0xf4c3188b411256 0xab43fe860b09ca 0x2ac28541e9801a) (w 0x238412b88bb012e 0xab43fe84e5034a 0x102c5d240ab801a 0x13d42bd87350c96)) (q (w 0x6dc3de84b3171a 0x4740f488e10156 0x13940d2810b0236 0x2ae00682ad0ffa) (w 0x2d940cf85c5095d 0x42e30586311682 0x170432085291515 0x104479877317e6))) (q (q (w 0x19e433f84ef0e26 0x285c45584030816 0x3a408185030272 0x13943fe84e30232) (w 0x2ee44684103801a 0x172c3b78675077e 0x1ef425784b305ae 0xcfc0d981cd03c6)) (q (w 0x18742bc81030536 0x138427287fd11d6 0x238430581ab0a02 0x2ac3ef81190216) (w 0xb3439a4103801a 0x1134554846309ea 0x22ac33a804111a2 0xce40f1831b095e)))))))) (q (q (q (q (q (q (q (w 0x23ac50d80e9067e 0x42c4708103033e 0x1f7c08c81ab0c16 0x239443f809b0156) (w 0xafc4ef40ab801a 0x34055881a8207 0x182c54f89148157 0x140423089171036)) (q (w 0x2ac0dbc8e51126 0x4da055c051001a 0x1b5448f8681138a 0x161428c41e98da2) (w 0xb164ce834a857f 0xabc3cc859304e9 0x23c426a841f0572 0x22ac090871d0102))) (q (q (w 0xc1c0748109099a 0x1ff4272881b17da 0x67a157c1eb0ea6 0x9f20cfc7fd09ca) (w 0x13bc3b983a714e2 0x7a4271867f058a 0x23840748a1b17a2 0x182c36c833f1896)) (q (w 0x1f7c47288c70356 0xbbc40d42c5801a 0xabc16288931896 0x231c0f5887f0136) (w 0x2882157c00d11ca 0x15e439a851d123e 0x23842598b8d09ea 0x299460482bf0f7a)))) (q (q (q (w 0x1d4c3fe81a509ca 0x282c13a42c583d6 0x14bc27b879905df 0x134c12781fb0422) (w 0x2044c78c1f11a2 0x42426688ab0e3a 0x139418382c501d2 0x7ac3a987fd021e)) (q (w 0x282c1b04211801a 0x224c2cd875914be 0x46440d87df0422 0x231c0f588e5055e) (w 0x144006887f0156 0x84621688008157 0xa943cc8a5f05dd 0x25c157c24f04a6))) (q (q (w 0x46c1db42c583d6 0x9d4411820485df 0x282c18d803b07ee 0xcfc52f83370a36) (w 0x8160f582290f32 0x107c21083c311a1 0x1cf44f18454866f 0xd8634183ff083e)) (q (w 0xf0e2318a770c91 0x110604580810e81 0x115613a83191499 0x119424b841d08bd) (w 0x69412b450b92ce 0x129c5d5452789ca 0x29d417784428a57 0x143a297c2470842))))) (q (q (q (q (w 0xb3c2e5450f96d6 0xabe0f582ae8a63 0x2ef42b5c04f15f9 0x1d1c36b88f1069e) (w 0xd2a2bac1190e9e 0x11c45de45778da2 0x1a044e281390276 0x30cc39744718232)) (q (w 0x146401d80cc8b17 0x19f447d40cd8a36 0x109410483508b43 0xc640f182748b4b) (w 0x4422d5c339067e 0x11c632484710daa 0x24622e4c8f10785 0x173613884250412))) (q (q (w 0x14b62cf82070a59 0x17322cfc72d0991 0xf0c5f945cd89f2 0x4f45de800918c6) (w 0x247c34188f10e6a 0x173e08c87250e3a 0x23f2055c0ab0429 0x2c24033c24700ce)) (q (w 0x464201850301e6 0x12bc13b81dc842b 0x23442ba86750a22 0x3cc2638b090b9a) (w 0x138430e857901d6 0x77600688e50c16 0x23cc238804f069d 0x140c50b86790816)))) (q (q (q (w 0x1a5410a81dd17a2 0x1c4c40d882d0caa 0x138c00681190356 0x23c416e8bbc83bb) (w 0x12c43b7876d11a2 0x9dc16784af0b96 0x20b4361894b0c12 0x238427184ef0e26)) (q (w 0x138430e85791676 0x206c00688e50c16 0x26c0ee83a90756 0x4641b88893033e) (w 0x24a43ef805110fe 0x3405588c70452 0x23c052803e83bb 0x78c19e831b1156))) (q (q (w 0x17344688675095e 0x1c4c23186410082 0x173c26483ff080e 0x42c47082571176) (w 0x206c07480eb01e6 0x239430581dd1436 0x26c463819f0356 0x1f7c08c83711126)) (q (w 0x2ac43f82291252 0xd2a085c051001a 0x10f20eec6d7140e 0x247c34188f10e6a) (w 0xeda10ac7250e3a 0x6ac10a84c900ce 0x33419e40678232 0x234418484fd042b)))))) (q (q (q (q (q (w 0x4640f487890696 0x10d40f585010fbe 0x1a042b3844285bb 0x1b4c36a891f0e16) (w 0xcf4184834b0da2 0x3a407580f3098e 0x2952238c4e30232 0x234413e84fd0bea)) (q (w 0x19fc20f84210ee6 0x12b42388bd1142e 0x13842718b3b11c2 0x6ac47281eb0a02) (w 0x19a238c00d0232 0xb74033c7df01d6 0xb7600687df08e2 0x23cc3b988b7069d))) (q (q (w 0x2f4450b86790cfe 0x12c446885a5089a 0x15e42c988e1095e 0x20b430e8b3b0ffa) (w 0x46427084e509de 0x3440d860b0356 0x1294411845c88e3 0x2ef427a8413083e)) (q (w 0xc6c397873d0a36 0x8a419e81dd0bde 0x14940d581eb0232 0x239416e88bb08e2) (w 0x1f7c08c84d90356 0x16dc31741dd801a 0x17c426f879705bb 0xcdc50b44718bce)))) (q (q (q (w 0x9bc238833d01d2 0x18742c98591095e 0x7ac27084e50ffa 0x3403343378c16) (w 0x1a0c21b8b5c80cf 0x19c5e88a17153a 0x1f7c08c81ab066e 0x14c44a54067801a)) (q (w 0x2f4433f84ef0ee6 0x12bc238833d01d2 0x18742bc85930b22 0x138c3fe8b3b11c2) (w 0x46400684e109ca 0x185423843378c16 0x26ec5058519095e 0xcf42f385ef1546))) (q (q (w 0x10de30580e901e2 0x2f4450b83611539 0x19c45d8337086e 0xe9c1d483ab1036) (w 0x23940d584d903ba 0x1f7c08c810b03d6 0x26c1b8889310fe 0x34055892900a2)) (q (w 0x108c38240518452 0x2d2409e4067848e 0x3402888688157 0x42e17b88e080a3) (w 0xafc045808107f9 0x7760f58307055e 0x40c183cbf111a1 0x16bc17085da8207))))) (q (q (q (q (w 0x2d0449b8455169a 0x6be1ba81ae85c3 0x64a19bc3d301d2 0xae40a58693078e) (w 0x13b420f84db1002 0x2cec26a81211156 0x206c47881090202 0xcdc266871d035e)) (q (w 0x182c5b2827b07a6 0x52e47088bb012e 0x33219bc3c701a5 0x117a1b0cbf914be) (w 0x23ac4a78b4d1046 0x25ea22ac229126e 0x34472453183b6 0xb2e09282ca8acf))) (q (q (w 0x125c2194575903a 0x18ba219c45b08be 0x147a2d7c19717ea 0x116228fc1ed0826) (w 0x16405c8017081e 0x8b202cc8ab1046 0x147a2e7c6f30d9a 0x4b60f68413025a)) (q (w 0x23c43408723026d 0x23bc2edc6c50d96 0x179428d45fb8232 0x18060f684130bfb) (w 0x15ae26a856b0699 0x6b45c646398616 0x19c02289d88c87 0x2c9441640678846)))) (q (q (q (w 0xd2c1d489b28cab 0x25ec39281d90dae 0x19c2718655099e 0x2eea033c30b0806) (w 0x76618589d312ea 0x100c25684210455 0x19be0d88bc08cdb 0x94c12782a5044d)) (q (w 0x19c648e881c854b 0xb52339c82d0991 0x1b341a5832d0752 0x276439782070dae) (w 0xb56210830b14ea 0x14be478870b0a5d 0x1c8233bc6c50d92 0x279a297c71d0a5e))) (q (q (w 0xf241b1467d878e 0x6561c581948793 0x17ea1c5c1191435 0x1a7c38945fb81ea) (w 0xa7413f86e48d1b 0x10945d2429d869a 0x1a5e093881a8d1f 0x2b02351ca051535)) (q (w 0x4840ac8a1d0102 0x1ff440d81b11342 0x21fc26b891703b2 0x247418f8b9e8103) (w 0x1ff440d81270362 0x18c447084ad0f3e 0x22ec3ef84d7122e 0x11422346b5801a))))))) (q (q (q (q (q (q (w 0x14435a8080808b 0x20600687df0ace 0x2f0407f81911155 0x64609381b1143a) (w 0xcbc466802b099d 0xcb2223c96d123e 0xea41cc85a5164a 0x1c5c23186c10e32)) (q (w 0x144185896d059a 0x2b0c3de45a589f2 0x170a35ac2bb05ae 0x13541d48529048a) (w 0x1dbc1a58b6d069a 0xc2c2d286d10e52 0x182455b452980a2 0xe6436185cb0992))) (q (q (w 0xf745ea84f309e2 0x22235bc91f07c2 0x1ef425d811509ce 0x12ee15d82d70d6a) (w 0x23cc3b986eb0d6d 0x1ad6185834b0da6 0xea41d5819d1295 0x25b448f83550d6a)) (q (w 0x914552419d8616 0xe9c1d483ab0c5e 0x674368876f0696 0x22a429488d10bea) (w 0xc2c2b3800d0c16 0x41425d852980a2 0x43c40d81210362 0x1a5c43f81d90ffa)))) (q (q (q (w 0x1ad6006856700a2 0x1ade28d84fd0549 0x1ad4463841303da 0x1a5c40d8121024a) (w 0x182235ac00d012e 0x1dec36181750722 0x1c9438e84ab0d16 0x274c3cf84e5034a)) (q (w 0x19bc3fe80f9073e 0xc7c46888ab09f2 0x247401382170612 0x206c45483cd1236) (w 0x18c447086b500a2 0x5d62b3800d122e 0x14418585a50aed 0xb3417387128723))) (q (q (w 0xf82166c05112da 0x182173c1ad05ae 0x1ef45c180b1089e 0x5644de81fb05ce) (w 0x101c08641598362 0x91405b8bb304ea 0x5641d383a9032e 0xb3437686d116da)) (q (w 0x10438788d109f2 0x19f407480ff1156 0x206c0d8866f143a 0x1ad404b88a9064a) (w 0xc2c280863111c2 0x5d443f81d90ffa 0x340288567122e 0x17bc48e881a821b))))) (q (q (q (q (w 0xc42c981e70a32 0xb3627189ae82eb 0x111c26784cd0006 0x16443cb4577923e) (w 0x59c0be80b90c3a 0x5641d38193032e 0x22a42bb86ed0da2 0x18c4470860b086a)) (q (w 0x7643fe830b118e 0x1a420acc04101d2 0xe640ef815f0d0a 0xc08d8645073a) (w 0x25b4223832d065e 0x22aa0bec1d90616 0x2f0450e80ff02b2 0x5d443f81d90ffa))) (q (q (w 0x238435a8051012e 0x231c2b389170c62 0x206c0d8800d021a 0x5d443f81d90ffa) (w 0x238435a810d118e 0x1442b389170c62 0x343ef8081001a 0x43632783dc8103)) (q (w 0x277c4b4811d00cd 0x14bc1e841598806 0x134c34e85290586 0x91c500863f0c8e) (w 0x1b34478870b06aa 0x1c9438e87210dae 0x34454822902b2 0x3ec07784ad0616)))) (q (q (q (w 0xf541a5415980a2 0x14418584d30a52 0x1b5c3858a0107a3 0x133c5eb87250e42) (w 0x144185840302b2 0x195426445a5895a 0x11231fc0ef076e 0x108c39589d90e16)) (q (w 0xf141bd4045848e 0x14bc03b86d70ee6 0x194c3ad87250e42 0xedc32a863f0ed6) (w 0x8a40228b250c76 0x3ec07784ad0616 0x20b43ad407780a2 0x54c59283b700c6))) (q (q (w 0x3bc03b810f023a 0x1de256805101d2 0xd3434e83ab0415 0xe6436b81cb0696) (w 0x2f5c392871d0a5e 0xc2c0228229099e 0x271417a41cb80a2 0x1b4c36a85790ee6)) (q (w 0x1da427e83e50a2e 0x1c4c36188d10d3e 0xffc20083b705aa 0x22a411480450396) (w 0x231c25680510616 0xedc1154045801a 0x11408e811b09a6 0x206c0d888a900ee)))))) (q (q (q (q (q (w 0x12b402881d90ffa 0x72e00687df0b4a 0xcb4197839d03bd 0x18c40e588e083bf) (w 0x242c2b388bb09ae 0x1f7c04089710452 0x138451f41cb801a 0x247c25884c904ea)) (q (w 0xd2c1c886d111a2 0x34028830b1152 0x59c05a8b4a8417 0xea40c981971296) (w 0xa4a115c8a9074e 0xcac0c581cd0c2a 0x252c13a83990142 0x2344203896d0962))) (q (q (w 0xd2c1c8820b0da2 0x6c4454867d0456 0x7643fe830b1036 0xb0c16782bb00a2) (w 0x25c429482d70f7a 0x8a4040890b0fbe 0x342b3863111c2 0x82c25d81208417)) (q (w 0x1ff440d81b10396 0x25c4294805103b2 0x159c31888e10fbe 0x3411480811216) (w 0xe4410888d08417 0x3fc082822b1156 0x1ef4105814f0286 0x14a416b82cf0586)))) (q (q (q (w 0x6c40e580971152 0x25c40ec87fd1036 0x8a4040890b0fbe 0x159c31888e100a2) (w 0x17020a1c501001a 0x13e4368876f078a 0x15ec203859f0c96 0x1dac4168aa908c6)) (q (w 0x84620585308417 0x82c123cb250c92 0x1440a1811d0236 0x25c4114890b1152) (w 0x18c447087df0102 0x22aa0a1c00d0ace 0x1040b382bb0112 0xb040c380a307c2))) (q (q (w 0x13c43478afd0f7a 0x135417384e109c6 0x247c4e286eb0992 0xd2c36886d511e6) (w 0x206c0d884351152 0x1c843b985ca8113 0x1acc264857f059e 0x19044168aa908c6)) (q (w 0xb5607d80ef164a 0x17cc31784fd17e9 0xb5402088ab0c02 0x38c0b3816307f6) (w 0xea41d58193032e 0x22a41928089074e 0x1ff4185881b0362 0x34470860b03b2))))) (q (q (q (q (w 0x3ec07780e90ace 0x454260408980a2 0x116c30a8591092e 0x484209851f08be) (w 0x4560d880970292 0x128c30a82a30f2d 0x13542ce841f0d76 0x1b543b989c50b82)) (q (w 0x238430581b10da6 0x59c5b442a38c62 0xd2c1d38193032e 0x11f432187bd0546) (w 0x131c4d784750956 0x3ec08a808907fe 0x72c21a88a901d2 0xdbc185881b0362))) (q (q (w 0x1f7c4b881d90ffa 0x14411480811216 0x231c2b3863111c2 0xd2a044c00d0286) (w 0xe6436b873505b2 0x2f5c392891f073a 0xb32151c30b099e 0x5f426682cd8002)) (q (w 0x167435d42f5923e 0x1e5c23a859104fa 0x11640b384a50936 0xe9c20f8193032e) (w 0x1dbc1a584d50cae 0xffc17a86d10e52 0x10d445480890546 0xc2c40d81b1012e)))) (q (q (q (w 0x1f7c4b881d90ffa 0x14411480811216 0x159c31888e10c16 0x72c0068143118e) (w 0x2bc41cc82d48113 0x2aa418583490b9e 0x1c843b987250dae 0xdee592882d0992)) (q (w 0xdec1d483ab05a9 0x97c38d871685ab 0x43212fcb370392 0xd5a086c39d059e) (w 0xc2c4b6825f040e 0xae445542078c8e 0x127c13a82c1089e 0x14840f381ed0c2a))) (q (q (w 0x16741e2824d0d76 0x1dbc14485c10576 0x8a41a481fb040e 0x19f4463860b0616) (w 0x1dac0d8809702a6 0x118c23e810d07fe 0x18c447088a91552 0xa241ed84f4840f)) (q (w 0x25b43b987331712 0x81c36886d30daa 0x2aa41858229021a 0x118c23e86430f7a) (w 0x43631888e11152 0x65c13b80b304e9 0x4341d383ab0456 0xb5423e86430f7a))))))))) (q (q (q (q (q (q (q (q (w 0x3ec592882d08c6 0x23840e588a901d2 0x4740a185670c62 0x224087867d0236) (w 0x206c0ec87fd0362 0x242c3ef897100a2 0x43600682290102 0x81e17582df04e9)) (q (w 0xd243de81fb049a 0x73416c822b85ce 0x2f5c4bd839d0732 0x9d212fc30b1152) (w 0x8ac3de81e7180e 0x2fc3de42b985ce 0x252c25280b1059e 0x8c01280591156))) (q (q (w 0x2b4454801d0812 0xa2416786b2804b 0x58c01286490c82 0xeac0c9819702ce) (w 0x97c15c83a70752 0x1b4433087350ede 0x19f4086817d0dda 0x224087811d0236)) (q (w 0x18c44708143118e 0x25c21a88a90ace 0xc2c40d81b10396 0x1f7c4b881d90ffa) (w 0x14411480811216 0x76c5a34025801a 0xc2c5eb897b073a 0x1ca408f813a80b3)))) (q (q (q (w 0x15c2040c1170cf6 0x110c22284a900da 0xedc26787210e16 0xe640af406d8226) (w 0x19241878645065a 0x247c34484cf0816 0x5c433d882d12da 0x22a40cf81391436)) (q (w 0x2260d580f50262 0x19a4056c0091749 0x1c9448f86cd0e6a 0xd4c10b88d0821b) (w 0x4344c78309077a 0x18bc2ce84530e3a 0x134c43f85f7079a 0x22408781190226))) (q (q (w 0x6ac02880f51152 0x182c40d8917004a 0x342b3863111c2 0x252c16185ca823f) (w 0xcb450183990a12 0x25020a1c0f5062a 0x50c186894b0586 0x1dcc39e8315099e)) (q (w 0x138c277896d123e 0x286c33d867f0d06 0x22a408f81170272 0x940d5805101ea) (w 0x18c4470860b122e 0xbd208fc00d0ace 0x16740b4887f008a 0x247c3b9827d099e))))) (q (q (q (q (w 0x19ec33f84e309de 0x22a411481391436 0x940d5805101ea 0x2384305881b122e) (w 0x47c00685670c62 0x8450c8724808b 0x1c4c2778641099a 0x1dbc09f800904fa)) (q (w 0x3d42bb867b0e6a 0x127422e414380a2 0x83c10b85b90932 0xc2448e83530482) (w 0x5a445d859d0286 0x45c269887f00da 0x11408781190226 0x182c31888e1023e))) (q (q (w 0x245c0d584d91036 0x4c400688a90ace 0x96028802501ea 0x19c0ac810311c1) (w 0x269c43f860b1152 0x34012881b0ace 0x10944ec404580a2 0x2fc441c406d8412)) (q (w 0x20b4592806d11a2 0xc2c30588a909c2 0x47e07489a710fe 0x29dc1d483ab168d) (w 0x23c41a583550c72 0x1c9438e86d70d9a 0x1404454811f0992 0x21fc0ec87fd0616)))) (q (q (q (w 0x340128567134e 0x47e02880fb01de 0x269441c85b11689 0x1b44688bf10bea) (w 0x47c20387130c82 0x3a407780fb008a 0xc2c30585011152 0x269c43f81d90ffa)) (q (w 0x144012881b0ace 0xa8c4704045801a 0x22a420180670206 0x5741cb4067801a) (w 0x23842f380d901fa 0x13c1e88aa300b2 0x13541d383ab03f6 0x1b5c478834b069a))) (q (q (w 0x1c9438e81cd0732 0x22a4267897b17ae 0x206c4d3887f0616 0x14401285670c16) (w 0x3642f04059801a 0xea4320860902be 0xc2c27c839100da 0x316429440d980a2)) (q (w 0xd2c368896d065a 0x2a8c30b83a704ee 0x12c45f885f511c2 0x1b0434380d911a2) (w 0x101c20587130d86 0x19c45d809700b2 0x7643fe81b1008a 0x21fc185860b1152)))))) (q (q (q (q (q (w 0x9440d8567134e 0xaf2022c051001a 0x8a4449890b0372 0x2db42d140598fbe) (w 0x23845f888d1077a 0x1c7436b898f0416 0x118c20384c90e4a 0xc2c454876b105a)) (q (w 0x134c08e811b048e 0x269c43f8059008a 0x159c028881b0c16 0x343ef80251152) (w 0x1662ca8796808b 0x11e2033c4e90145 0xf3c51240a38752 0x1ff206cc5f50b66))) (q (q (w 0x1c3c560411f89ce 0x1ada0a1ca1d0cde 0x22c4d084d70826 0x2a0422d415983da) (w 0x238403b88bb0826 0x22c0ac814917f6 0x6c44548121024a 0x13a427387970fbe)) (q (w 0x1ff402288c7121a 0x159c4d3887f03b2 0x3402880251036 0x19f45ff827480ef) (w 0x1a6c144415d88fe 0xcb40ef82a307aa 0x1b5c36687730696 0x2fec392872111c2)))) (q (q (q (w 0x48403b801d099a 0x2434270815d021e 0xc2c0ec87fd0362 0x8a440d89a710fe) (w 0x94454856700a2 0x3402288c70fbe 0x2d3c0698c18808b 0x6e440d40778b0a)) (q (w 0x72e240881a82bf 0x1f7c02288931216 0x116012800d0452 0x21fc01289a70acd) (w 0x76e006881b001a 0x247c55083110665 0xf8c376820992da 0x9064d3881a841f))) (q (q (w 0xe74477424790fe 0xea41d5896d0d72 0x23d450d867b105a 0x46412fc1ab17a2) (w 0x3d400688a903b6 0x37a0edc051008a 0x31e1b580c70c16 0x6d41cd8bf50329)) (q (w 0xf0456285f50c56 0x13940d08a1a81bf 0x1ff406f881a832b 0x21fc08c81a1832a) (w 0x76c449824104fb 0x34012804501ea 0x204a012c56700a2 0x58c0c1404581ae))))) (q (q (q (q (w 0x164c30b40d781c6 0x97a071c60b0c32 0x46407a83410136 0x97e24088128307) (w 0x25e2036c11d00d9 0x133216ac1d50806 0x15e43ca42d992ee 0xb7e27084c70c3e)) (q (w 0x2a8a175c5b11349 0x1f5417ac3a3076a 0xc3e1d183b4861b 0x15e4270800b0f29) (w 0x2e201892b120a 0xb564bf85df05a9 0xcb2188c8f30f89 0x274a18ac30b0cee))) (q (q (w 0x27d2199c0f912ee 0x1b440f4896d03aa 0x75420182d48693 0xd2e2c58a7485ab) (w 0x1e421bdc3f1076d 0x1c9439086cd0e96 0xc2c1a4834c8723 0xf3c07143498232)) (q (w 0x3d41a440e39546 0xe6e2018bb28693 0xed21dec41d08b1 0x294413a43c58b1a) (w 0xf6e52d888887a3 0x148c1f4819b142d 0x7a45e9834d074e 0x102607a81190616)))) (q (q (q (w 0xf1621883c51255 0x126400780830779 0x1e5c214853516be 0x22aa1dec4e709d2) (w 0x53c07f8801085a 0x2d1a227c14d020a 0xcac021838903fa 0x23c43bd82d1137a)) (q (w 0xe9c36b86ad0d9a 0x9dc145874f0e8e 0x15e4262840b0a1a 0xef427b8beb0a1e) (w 0x113c41c84e109d2 0x14041b6887f0616 0x21441b9886903aa 0xe260df800d004a))) (q (q (w 0x1ff41c4800b1175 0xdb443f830b0666 0x21441b9886903aa 0x1f7c060800d004a) (w 0x3446883c5001a 0xef605b82748713 0xe2600689170711 0x341c482f5118d)) (q (w 0xdc30a818a8713 0xe2201bc51b0a2e 0x10621c4c00d122e 0x146401e8459891a) (w 0xf627e85850a2e 0x3446885f50711 0xfa41e0881a8713 0xc2c19987fd037e))))))) (q (q (q (q (q (q (w 0x6fe0ea800d0fbe 0x21440df8c3110fd 0x6fe1c4800d004a 0x6fc434815f0ccd) (w 0xe2400687df004a 0x13943fe41bf8a02 0xbd62fa82f48713 0xfb451e83b31035)) (q (w 0x231a1d9c15f07d2 0x3446881bf05ea 0x22ac0468c40837f 0xd641ae821f063e) (w 0x41401b408d8bf2 0x20c0a840378826 0x253c0f788ab0242 0x245c0df4083820e))) (q (q (w 0x7d428d4151801a 0xf1447041bf8a2e 0x72c17a890b1572 0x238455c88510fbe) (w 0x54448b82f5078a 0x7cc28d41ef91a2 0x7cc22c41f58826 0x13f42c285190a2e)) (q (w 0x15742b188c711c2 0x7ac0664359886a 0x214446384fd17f2 0x117621a85630aaa) (w 0xf143ee85530619 0x7bc0a887d70bea 0x1dfc25a85dc861b 0x145c30682f1081e)))) (q (q (q (w 0x2de44e9445f8a32 0x11f65338b8688f3 0x1fea23fca871089 0x94224bc7e70ac2) (w 0x17a422f44b58eb2 0x117e2c28a5b169e 0x12ee1e282f508f9 0x120440c85531021)) (q (w 0x14261e282f506ee 0x12ea287c5b30a6d 0x296c46745098a12 0x147e305881f0ac2) (w 0x147c424837704bd 0x7bc0a8830d0a12 0x1f1c2b087dc82a3 0x219c2b0883a83df))) (q (q (w 0x1d643d3824a84bf 0x13f42cd81eb08d6 0xc3628f88488497 0xf442344bb8976) (w 0x145a01ec835109e 0xafc2c281ed08b2 0x158446742bf89fa 0x7b45f444599092)) (q (w 0x18cc0a845098826 0x230422f88d482a3 0x205228fc55b0ac2 0x147c42583770902) (w 0x22d446c800d0fb2 0xafa28fc63302a2 0x212c46a88c10c6e 0x10d42b2855f0ab2))))) (q (q (q (q (w 0x2364465800d0a3e 0x19f4178415182a2 0xbc6087881b1592 0x1b4c35487570b79) (w 0xbc43fe451f83aa 0xd3440d81b90666 0x75418582030a3e 0xdcc1b6886910fe)) (q (w 0x236401288510fbe 0xbc645d845f118e 0xe9c199c15f07d1 0x1fc2294c51f1836) (w 0x1b72298c3bb0bee 0x21fc2948869163e 0x117c46382f10a62 0x9442888bb0fbe))) (q (q (w 0x1f1402642f191b2 0x28d4352857d131e 0x6e41f582bb1396 0x147c60d83a71036) (w 0xdcc43484f903aa 0x1361b6887f0406 0x4844ec84130281 0x8bc08781470292)) (q (w 0xdcc434830b0372 0xe8c40d836d10fe 0x21fc101804d118e 0x214445d87df06da) (w 0xbc447088d9004a 0x231c18783328283 0x9442887df0a52 0x21fa178c14111b2)))) (q (q (q (w 0x1f7a178c2f11746 0xbc443481410766 0xf9c5d883008283 0x117c46341c38386) (w 0xbc62a5854511c2 0x214448581cb0fbd 0x22ec0a8814105e2 0x117c3ea4141922e)) (q (w 0x211a0e5c7d30fba 0xbc6422884f08be 0xc06407845f1021 0x250c31e84870bb9) (w 0xddc0e043338b0a 0xbc41bb84811032 0x151c2a08b0f0396 0x5440a0800d0a9e))) (q (q (w 0x1ef403987508283 0x182c52d82fb118e 0x231c1d1822e80e7 0xaec03988e1009a) (w 0x206c0dc83c107d6 0x80c18589d9021e 0x1544210836d10fe 0x2e2a8800a809b)) (q (w 0x2c1f4830f118d 0x42a005c15f009a 0x242c01283ed0a92 0x5440af800b10a2) (w 0x2e3ef88d90282 0x14042018955154d 0x70a026c5510452 0x180c1d1830f14b6)))))) (q (q (q (q (q (w 0x8a402688c70c16 0x774470404d86e6 0x1442a18549118e 0x21a41b9804d10a2) (w 0x23640a081510016 0x32005c9170fbe 0x5440a0800b0a9a 0x13344c287908017)) (q (w 0x1364b6891f077e 0x8a41928c3106f9 0x21fa028c00b0262 0x121409c81fb1702) (w 0xfa415d819b1396 0x21fa039c0f507ce 0x1cc1d383bb17a6 0x134368867b0d4e))) (q (q (w 0xf144708ab901ea 0x2c02882f5118e 0x31c13e404d91a2 0x4c407a804d10a2) (w 0xb8c3fe404d8016 0xbac3cb40518f7a 0x12442fa80f1126e 0x2bf2039c92b120a)) (q (w 0x2ef41d3806b0222 0x23c4040828b0276 0x247c0cd86d70d06 0x133450d87250e3a) (w 0x2c1443f80730232 0x138424884c5051e 0xbd448283c51256 0x2344454800b0262)))) (q (q (q (w 0x6da035c04d10d2 0xdc410288c706e2 0x134434806b10a2 0x8741e8404d9176) (w 0x270a035c5f906c6 0x132039c4e10c2a 0x80c1a4404d922e 0x21a4040cc3110fe)) (q (w 0x42e45488d90016 0x17dc1dd83cb1595 0x12ba088c365062e 0xfac14584c505ca) (w 0x206c1e081b50c4e 0x2414495849101e2 0x6540d480508277 0x138440d83c11436))) (q (q (w 0x1c72028c119120a 0x5062668725124e 0x21fc098813b00a1 0x42c29082290222) (w 0x209c1d840518016 0x46407a81a08217 0x231c29f88e08223 0x21a41b8820508c2)) (q (w 0x94063887f0222 0x2c098805110a2 0x22ec026891711b2 0x21f422f8874809b) (w 0xbd4462405190e6 0x156c114830d078a 0x546006854f0ac2 0x1e3c37b86830895))))) (q (q (q (q (w 0x45c08985ff131a 0x239c125895c82bf 0x150418641a186e2 0x21da0dac2f1078a) (w 0xbd44ae41b7878a 0x141c4c641c191ce 0x218a0e1c00d12ae 0x1ec2b7856d1222)) (q (w 0x1b5c341891f11e2 0x1e3c3c287830f1a 0x102203dc5150bfe 0x1c4618854106fa) (w 0x212c42084bb1076 0x1340a8800d0262 0x3d403d40718016 0x2c0a8807b834e))) (q (q (w 0x72e026800d0a82 0xbdc0db836b07cd 0x8be063895c840b 0x72c11780c7036d) (w 0x3409885010a82 0x72e038800b009a 0xccc4f081950fe5 0x92e17b830101be)) (q (w 0x206406f81950ff5 0x1ec2a3824b0baa 0x1c40a8800d0262 0x2c08c804d0396) (w 0x27d414e8bd280f7 0x4642ed81e90bf6 0x37e18583410136 0x7a646582f51181)))) (q (q (q (w 0x2c0f480df034d 0x69e06381c081bf 0x31c02841c1840a 0x1442dd81a680a3) (w 0x3409881cb00f6 0x146038800b009a 0x154c28081b508f9 0x1ee1b8846080e3)) (q (w 0x7e4270819b0a49 0xdc408c8905057a 0x70408581b6836b 0x150403881b5045e) (w 0x1c600681310a02 0x151c18782a708b1 0xbc4423860b0b76 0x66c074838a8217))) (q (q (w 0xaf40fc81a109c2 0xdc403d80c7120a 0x3409880710216 0x2c026815100a2) (w 0x146366823e809b 0x1c64628547117d 0xb52026c6330099 0xafc430407b8aba)) (q (w 0x21da085c9ed10ce 0x1f6a0a8c875057e 0x247c1df89df09c2 0x13cc39841a18806) (w 0x68433d8707027a 0x1d4201846f01d2 0xd6446841a18232 0x7ac1b041b58aa2)))))))) (q (q (q (q (w 0x152446841b786e2 0x20446841c188ba 0x236403d88c705ea 0x20643480f51152) (w 0x2144063811110fd 0x20609888690102 0xbd4468813b0695 0x4c408c81a1118e)) (q (w 0x2040da80750452 0x124c0c08a488223 0x24141b28ae1072a 0x70423088e08277) (w 0x444428802506e2 0x245c040813b10fe 0x134005813111b2 0x42c07a80de8103))) (q (q (w 0x15642b2803d0a9a 0x204006855f161e 0x37e005804d086a 0x37c0d380c702a1) (w 0xf42a6800b0262 0x157c2b28b0f0ab2 0x204006804d086a 0x6dc23088c48017)) (q (w 0x2c3c01e800b06e2 0x342b2855f0ab2 0x2e02684350102 0x175c30685a91579) (w 0x145c143848d14b6 0x161427e85191452 0x153c44488911116 0xf6114855b0ac2)))) (q (q (w 0x224444482bf1115 0x10d42af85590a9a 0xf6a026c03d107e 0x182c25f888b0a82) (w 0x2060058893001a 0x17d413a87a70a1d 0x37e20789b8818f 0xc842f984c3157a)) (q (w 0x11ac5f380c70217 0x17d427e85090e7e 0x151c444888b10de 0x182c04088910aa6) (w 0xf441f804d110e 0xf60058893001a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,3456759802112509794809503356645026060241616900),(4,193521630421024),(5,16980123712),(6,991336),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,824246153117728888),(15,1040457421158785193),(18,11342266472),(19,7010591510957722378375),(23,1071983720276615343),(24,828762948294221974),(26,17614319630945720442027993338986151940),(27,5213205735017699707943876075659397),(30,140754468372544),(33,12618906069084391374855),(34,76473044417150852772601958),(37,9334881264245730042028),(40,1950149352387682324),(42,8818579613908676976836),(44,9335119974269313196152),(51,9334975827192111595665),(53,5071174386641796193434982054862998),(54,56628540227591),(56,8855473108647326589028),(57,12544943534330320011485),(59,9445872508951535935657),(61,454903698095939604),(64,140754468872256),(65,4077219946978719406829396137549944),(68,297137649689246119652764073990),(70,38385535613092612084228412906813964408),(72,125906363785385),(77,1491011),(81,14905446628856175190060),(85,257515709381282286892631638024),(86,871543943722318825598394351620),(96,548888),(99,1040455771220181161),(102,1031448572904898709),(105,132503634845865),(107,5071211535724598421478847825551515),(108,1153060608331341983),(111,1139536614974398665),(113,1153060609338417311),(115,8120721461),(120,85772108496917),(126,8892168405978568753288),(129,633900866869711746086570893334),(133,344407298688897810994176747262518280478784),(134,464163925975786027924992046276366051721222),(138,23478191420604367720176779267072277030448655401080),(143,1139532216457429020),(144,716156463525953656),(149,5071211539956281710151701403910290),(150,623994323798522638502382862469),(151,9224227823600595624093),(153,77380587372628760375746718),(154,3911038545436516827154),(155,6937425968304303876740808297332756),(160,272378244514537281425355489300),(161,2576046441349504671898634434488901506386018424),(165,2854839789053913166320847234774630434276384790),(171,981897982156128310),(172,4645127416183050059649887010603141),(174,77380587539249850483974294),(175,2454419173021956398432334995709972),(176,1783483733333549122),(180,137454926880927),(183,539799287967762446625228865678),(185,96716463925149483609071637),(186,76473007528174002367545464),(187,138553096519884),(189,105015642783903),(190,69288037699532420373596195410587844614),(191,547232367410423296172934414472),(193,477417298320597017),(200,55617339971799678469742712),(202,15944596504596),(206,567609765519758759036674243757835718885398),(207,702645112807104534),(209,58488181977756109082041701954087960582),(215,77380587372628209814413460),(221,9445818439365110784145),(223,76473007717332334281031812),(225,544991083940454420),(226,222108194734179),(227,49187358577548517910310562427864137732),(228,224307217989731),(235,626473226597592430475019002004),(236,35737819324445),(237,92915846938689),(238,76473450452694305189732505),(239,6247705145133200958469876819853316),(240,76472970796814341351121049),(247,8855193843688987762712),(250,1031448572972146821),(255,138550545940501),(259,102266461036689),(260,8458012414493703636367154459328518),(261,8275502924779131626367461053882421),(262,2150123606938564385632907805646854),(263,136124911159137433810166189934131753926662),(264,454893802491117573),(266,8449626709238071312548),(269,72544367756477362286616726),(273,3800484193328966434857),(277,3568541212807860701648161476651262215851532338),(278,3568538476257635046128936893837132156448686086),(280,100617461899384),(282,9445859000901499936902),(285,279805884676462600526424834080),(286,227056063946774),(288,140754468397176),(290,34156176271758433135837230),(291,140754467881014),(292,797203658860642336),(299,508962289404682272),(301,16980517047),(302,22951780407),(303,8855247895680609230900),(304,68623545465425249083121153958574702596),(305,22817562677),(306,68628292064254350806359430214459736070),(307,1441187619047546897),(310,807226369962101595873919500329),(312,123625283092449297627758596),(313,743160462661034004),(314,12483674284),(317,140754468872397),(321,15091134545641507037205),(324,1010270297401716449599853969456),(328,1126002723126501530),(332,207261633257479),(333,9335079442969091350676),(335,7464659628803211030386869069488136),(336,148438297731078),(337,2292174749055141454954959546269716),(338,69520023849408354581545094),(342,55617266184823383631536248),(343,9335083926778918805640),(345,76171219006822037211971756),(348,1961826282768031283269340672096096192530139555195846582322),(352,8117288055794293702803),(354,76473007604735746594119833),(356,1139543212245418148),(357,1134994527540666500),(358,32040223987476767435145223),(360,170428463505427),(364,414360306131959828),(365,16980517095),(366,1126035160665931951),(367,7221171720668504253933289908543509),(368,5192923329039903069093086125826168),(371,1441214007528112145),(372,9297848146915528572982),(375,32039227755207096587706374),(377,3456759802610970310560007358970267057571020804),(382,1441187619047604249),(385,4868350291209779315007319813783688),(386,1080969475564830864),(387,1153058959734538342),(392,1860040526133649446),(394,17614380569788744392402068601603268628),(401,34154847944022551831978004),(410,6567788573550717616156),(411,1085472525436395679),(413,1139536614974202029),(418,8449491592453157101716),(424,31435871654545605177688086),(425,824256599485046934),(426,11363649248705133297709),(427,36906350801662212663832040549811604140545234059270),(429,74355727132377068917301414),(431,107598235332395619991330857),(445,477421697306345478),(451,6789226072426266484889),(452,10469965917),(454,66497340266405617623793809),(455,12101532526851450544135),(456,103064911087296948547690516),(457,100617462030484),(461,3984965149814424150036),(470,1085493419445690537),(474,12953575596),(475,3911038544336803479558),(476,8523224525001905586323),(478,837764099362381959),(481,846783027205791484747553325060),(484,74355690216367624021074070),(492,8523224525002711048342),(495,10847144917140509089798),(498,93702598165046503502143494),(503,1031424932129874068),(506,59848580340443732211957862),(507,108311694327940),(508,109411205955716),(509,14631461010),(510,124804368744580),(518,8523251547150365376681),(523,125358017413317),(524,112163609419908),(525,125357748953220),(526,125358017388676),(531,1468229558448218118),(533,113945169505690240801775636),(535,113263121064070),(536,139104396042430),(537,8486475161939978813574),(539,5132016663692520213151887295184917),(541,9445859000902237913247),(542,871613161145075816903024762905),(544,1135000025098764425),(547,8458012414493703604840307800293382),(548,55616823422433217687486599),(549,10330487447245501399045),(550,1842008533156143110),(551,571997214337988090750588592248),(553,102762605831886954201014292),(554,348491185451003249883754425432314750410872),(556,8855473075661977755750),(561,224307486228546),(563,824258248953495652),(565,1139536614974136489),(568,5071147156192430542642417214136440),(569,111225344855152482161532969),(572,8120606749),(574,1080989266169765993),(575,8855337967673156640840),(577,128452353245149422426816524),(587,8855193845888011018268),(591,4665469252651981267735742023606408),(593,8781582534722819711121),(599,815247201609703581),(600,127005338443935),(602,7121280983148990349448),(616,414375150746861588),(623,990912328638914717),(637,140753461698719),(639,15436906723),(641,306275013378646036),(642,8892159402078049992839),(644,1040457421494231173),(645,8412688188944011034756),(655,11474338740137988890665),(659,508962288129548317),(661,4132561609405443358757),(662,108203030288100962167349295),(663,844307147164235817232902930487),(665,131404995559591),(669,130857387475110),(670,8781690634857772146854),(691,2064488),(693,56830784619343816698657758077882875908),(697,14905446628856040955950),(698,138548733993092),(699,8458027278236877186183341763887110),(704,1639371844329504812),(705,490947340065587244),(715,1135039063399170220),(716,100617461948569),(719,3984965149814424305732),(720,19647332212727234005508116),(725,828761848916811924),(727,619044377436069524903029891222),(732,1080995317645164718),(738,140753663025311),(740,1022570512784315483783228964868),(742,67958890910148779680882761941116837892),(744,9298240002969432588484),(745,1585453991985782816),(746,1080962876816883733),(766,135805055565988),(768,1112515015532159109),(770,98966650945557),(771,1153027619828261009),(777,135255903658143),(779,1153056756215414943),(788,98966516727829),(789,17181819070),(790,59243416400319521383055493),(797,1751936540138848260),(800,1787965337157812228),(803,1823994134176776196),(804,1842008532686258180),(805,27985150020),(806,22817251348),(808,2793769),(811,103370574050975667736207496),(813,828762948898226326),(815,3350799),(817,3481873),(818,3547409),(821,100617461899412),(822,4169432591651232620564),(824,1135008273449500822),(825,1837655572057980994),(826,137454457053343),(830,842261101920100502),(832,3514649),(833,3547417),(838,162185079259202),(839,32040334591379466069622788),(841,9445872513900143394990),(842,3252517),(843,100615582834808),(849,4169432575156343177224),(852,3481897),(854,3547433),(855,1531349228101337141),(856,100617461932185),(857,1783483730447679532),(860,1842030525603495980),(862,140753461674143),(865,222658218786882),(867,1337602078235050020),(870,3547445),(871,1445689568937812006),(875,3547447),(876,16980517093),(879,3350845),(883,3350847),(887,19647258394216945212899348),(889,3547457),(891,247610980104290664207699984388),(895,3252551),(896,3318087),(900,3449161),(901,3481929),(902,3514697),(905,217710416461890),(909,27381424186),(911,31435871794173687307223060),(913,3514709),(915,2892119),(921,3514721),(924,176477790928928),(927,864771401797632064),(928,138548264091780),(930,819735405523927094),(932,1387141674538803225),(933,3481957),(937,828761848245624985),(938,279807698323500495343442067494),(942,1139540462862188716),(953,3481969),(958,810728206269186100),(959,981897982156251301),(960,1126035162746249388),(963,544971293066657824),(971,119860593524856),(973,824242854582845560),(974,1040455772025577638),(975,43984827621405),(979,1040433780048076967),(984,3911128614676862124036),(986,8486529173794392449040),(988,9076838540037124972679),(1000,1040455772025577641),(1020,10920940892388331790341),(1029,27716837426),(1039,1035953266741813289),(1040,905298849701363728),(1044,58488323989284749049410164600022073376),(1046,224307486367810),(1049,1153054009651175600),(1051,72544293960510360868069524),(1057,8449437547607555735699),(1074,59847953106111429574983815),(1079,1040457421494231175),(1090,58488323989284749049410166249289588768),(1095,132506655170758),(1099,8892371076208741654664),(1101,8523251547150365376678),(1104,12819292332),(1105,1153054011597578416),(1109,80273342496888),(1111,824258248953766021),(1133,27381424189),(1139,8855473083358559150134),(1141,828761848581169285),(1144,3383639),(1145,3383607),(1148,130857387319462),(1149,1261038134381191188),(1151,6678442018044948668556),(1156,1535763211088166944),(1158,17181941980),(1159,833265447134494760),(1160,1878068121399910453),(1165,828762947891486870),(1166,828762948696793238),(1167,3416405),(1173,17181941996),(1176,19647332212727234408218646),(1177,135802035544212),(1178,13134550210374361489413),(1180,5866771765253798805646),(1181,1153027619828392103),(1182,1387138925356941332),(1184,7464798320405253595352205399293984),(1186,1400655222401269792),(1189,3911052053485881507884),(1191,101167217746067),(1195,544965795038658580),(1196,8855464075059792781364),(1198,8855464076159304409142),(1204,841831266974849477654486622214),(1206,3416373),(1208,833258850064728118),(1209,1153060609002676381),(1213,306275014788022292),(1216,8855464059666629992472),(1217,7010591510958125162646),(1219,1080989268317249641),(1220,1135039062794510441),(1222,8120729620),(1223,3383655),(1224,139104395649183),(1225,1080990362527146085),(1226,8892159400978538594440),(1227,77380144857937673180225672),(1229,8892199939422498898056),(1231,11400556238304780271652),(1234,140754468913390),(1235,140754468397215),(1238,1387141674270367780),(1239,32040223910915573769846788),(1245,1139536614974398628),(1246,1396149973036736550),(1248,9224412492627606724791),(1251,178283313818643190094904737796),(1253,89464348029142593159110694),(1254,89464680070542517336350758),(1255,8449433044008532385925),(1257,22817447965),(1258,107598124629397786098835497),(1259,16845750444),(1260,315282213841453078),(1261,2695465),(1262,34154847944035746575597576),(1263,186923755470921),(1271,101167352160420),(1273,12101573059248231096328),(1275,130857387704518),(1276,9224480046622017282195),(1278,34156213156234434437316640),(1279,34156139369258139599110176),(1285,1139536614974136484),(1286,1080964526151753840),(1288,22817644612),(1290,257506036793989633953746812936),(1291,315282212633387028),(1293,414348759582031892),(1294,6789163015433339715732),(1295,9224480046622621188243),(1300,8707894651362471149736),(1304,2548009),(1307,1135032463845695593),(1308,279796513545776008663348224020),(1313,186923755315220),(1314,3837386691973973590038),(1315,1026923531727184040),(1318,815249400431616153),(1319,8120746006),(1323,6789226070776663449735),(1324,815246651383808100),(1325,1153060609606951141),(1329,207264116506656),(1330,1022418282630906004),(1339,188023401013255),(1340,8744747577974843482260),(1341,77380144826437215941165225),(1345,544971293200875552),(1347,1080973869852729385),(1349,170427993604115),(1351,125355601207437),(1352,201218077802535),(1357,12101573076290862874632),(1360,27984953364),(1361,140754468913342),(1364,1837530777488334914),(1365,163423802254450952530827460612),(1366,1040457421293019305),(1367,1657386792460812336),(1372,125351909728297),(1374,981897982156210240),(1377,62871559003799854209179781),(1387,7084364968207005712532),(1394,19949305399692064763060228),(1396,99515734843429),(1399,1441203012411818032),(1404,1261030437799796741),(1406,30830265051111516765470724),(1407,3088665),(1409,14905446628855839596585),(1415,17247895616),(1422,108312969494662),(1426,1842008535035191302),(1427,89464348029139843910148101),(1428,6789226074625289691271),(1431,707149264137011320),(1432,135801834078356),(1435,252559716987521837668862312452),(1437,16980517084),(1439,8486529194685113376822),(1440,16980517037),(1441,1135008822264774680),(1442,1139532215585316984),(1446,1085487370991116408),(1449,1071983720276615337),(1452,564555368375268550273622294676),(1453,102816485245076),(1458,140754468946013),(1462,11437445232199360462895),(1466,1085497268072218800),(1468,2793593),(1471,3911052053485545758726),(1476,51177306242105847302383458256748167174),(1477,13577312605488242303024),(1485,8855193826645483528232),(1488,129757876101316),(1490,3911052053483196825604),(1494,463926291855605780),(1495,9335047910074916995096),(1501,1387144422915194909),(1502,188021186420761),(1505,1080990362527146057),(1506,139104396026076),(1508,65289521431600288649969817),(1512,1261043631469543444),(1522,1319612968828518444),(1523,127008761307337),(1524,127008962543780),(1528,140754267545831),(1529,32040297697891868742270982),(1530,131957436235919),(1533,140754468872421),(1534,135802035544197),(1540,55616823417926319323906193),(1542,9335083949869938016388),(1544,995352147396837396),(1549,11437445230550093045801),(1550,14832050244),(1553,8523224525001905701000),(1566,1842008533156159492),(1571,65893799828924820876370055),(1574,7010586999661312336025),(1575,13221437460),(1578,71335072983974559677186180),(1585,1540261310808268807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d43d385b50a6d 0x178c306860f157a 0xffc60e861a809b 0x26ec505804d003e) (w 0x222444584fd03d6 0x15842a98547107e 0x3401e80811122 0x2c3a01ec00b1126)) (q (w 0xf4449800d0aa6 0x16ec587404d8016 0x42c39f403d807a 0x17d44378be7018e) (w 0x13f4284846b0c16 0x151c41f88871116 0xf444885610abe 0x224c006804d1112))) (q (q (w 0x5ec035400b8016 0x1362c68274807b 0x62c0b380a90f2d 0x9d2035cb45030e) (w 0x17243624081825e 0x8444bd832f080e 0x267c1aa410b8616 0x42c07d82f3058e)) (q (w 0x80c28f806d1516 0x151412d887f0616 0x21a446388d103aa 0x2c16d88d91152) (w 0x4be14385dc8223 0x2db454583a90009 0x73c0e986d71836 0xc2c26682d90e4a)))) (q (q (q (w 0x4bc28c40058406 0x139c2f48b4d1452 0x4be2c2861f0c32 0x21fc09781d90ff9) (w 0x22ec088800b0482 0x139c30e411190d2 0x18c4088412f8c1a 0xe3c4b4411190a2)) (q (w 0x100c2ae870d0e46 0x21fc20f853c8277 0x129c0fd81fd0886 0x1acc58185811396) (w 0x2c9432086470ec2 0x23c438585a90086 0x139c38e87210f2e 0x25cc16f861f13be))) (q (q (w 0x1ff407780fb0b76 0x13dc355807b01f2 0x14442bc835f11a2 0xcac1cc83550aba) (w 0x100c3a689d50bbe 0x2364454813b0d96 0x10e318800b03aa 0x21440218bfb118d)) (q (w 0x10e318811110d2 0x1fea088c4b70195 0x2a2c085413b93a6 0x42e0ea851f0406) (w 0x102c5938651099d 0x67435389cc82a3 0x82c592811d0402 0x2c16980f50182))))) (q (q (q (q (w 0x164430c41818aae 0xfc455086ec833b 0x2b20d0c20f07c6 0x44c341873515f2) (w 0x286c392891f022e 0x44c0d040ad899a 0x2020d0c6ef022e 0x20630e859302f6)) (q (w 0x1bb439a882907c1 0x133416684ce834f 0xf8a0dac91f0aee 0x8ca0dbc3e1110a) (w 0x29dc2968935006a 0x7060d58322806b 0x1b44ec82ef099d 0x108418582030a5e))) (q (q (w 0x74e10e83c88397 0x131c271838f16fd 0x4d403489f283d3 0x1c240f484c9076e) (w 0x158c3b78771123e 0x276c54d413581de 0x7e62d9802e83d3 0xe5a0fec1ab0159)) (q (w 0x22843cb831d02d6 0x18742c9859104ea 0x7e40fe84e102d7 0x68443f839f0ffa) (w 0x22a446c81ab0306 0x155c005860b05a6 0x22ec55c84fd17ce 0x186a102c54b11a2)))) (q (q (q (w 0x1e5c43f81d9023e 0x2f9c305819d134e 0x1dfc28b411f89fa 0x185427384e90a32) (w 0x164c33e8274833b 0x19d401b861d0242 0x2f9c30581b1033a 0x83e3ef820b89fa)) (q (w 0x152c468811f040a 0x10c47088511572 0x81600588691176 0x274c1cf81a51211) (w 0x182c0fc816a845f 0x1ff4102881a82d7 0x10c47082d3045e 0x816005886910a2))) (q (q (w 0x1944168c3d0111 0x6ac0fe8151142a 0x75416988a911b2 0x5a2044c85110d2) (w 0x139c27487970b62 0x2e4260423f8c16 0x115c03084890162 0x5340a7842d043e)) (q (w 0x133c1ff8837165e 0x6c446385790722 0x49c046861d024e 0x182c1e6823f0362) (w 0x1bb427881b680c3 0xcbc365896d0e66 0x18443f830b05b2 0x231c0ea80890fbe)))))) (q (q (q (q (q (w 0x1ff445d88a911b2 0x10c47082d3045e 0x814005886910a2 0x21fc0c1820e80c3) (w 0x47c5f3819d02d6 0x22ec46c806109fa 0x2384169822f0ffa 0x2c43488510086)) (q (w 0x86c0b440619036 0x1f7c0d8808d824e 0x8bc3fe83cd0112 0x42c43f88e105a6) (w 0x214446888a911b2 0x12a044c81b10d2 0x1874134859108e2 0x21fc2708081079a))) (q (q (w 0x4c40c181fd0702 0x1ff445488d907a6 0x214447082d3045e 0x18404488c710d2) (w 0x2c021860b040a 0x2361e6808c8097 0x6d43768735036d 0x6c4046887f0616)) (q (w 0x22a446c804b0fbe 0x2384169822f0ffa 0x184044886910a2 0x2c021860b040a) (w 0x21fc27880048097 0x66c0d587df011a 0x214445488d90096 0x18404488d110d2)))) (q (q (q (w 0x2c021860b040a 0x182c0eb40059036 0x3a440d81b1047e 0x3e43fe80f50fbe) (w 0x60443f85010097 0x2432030c8e111b2 0x13f45f38b450416 0x10c03088c71036)) (q (w 0x1ff407a87df10a2 0x232030c86901f2 0x23630580898362 0xe741198a3105e5) (w 0x2c6101830b0652 0x25b417981cf0655 0xc2c37586ed11e6 0x73c363410b8406))) (q (q (w 0xeac03c86b3046e 0xf8c1ee81ad0752 0x18ec32980b10216 0xc2c101806d0c82) (w 0x21fc046881a80f3 0x184468854b00f2 0x238416988a911b2 0x22ec428800b0086)) (q (w 0x3d43ef80ef01f6 0x21a400280f90ffa 0x14640288724800b 0x1462708615099a) (w 0x101419382610cf1 0x1a8c50a813f09c6 0x1d40d581c103fa 0xe6403d856305a6))))) (q (q (q (q (w 0x19d404040618016 0x206a03cc60b1036 0x147203cc079047e 0x16c40e689a50c2a) (w 0x13a45a282d91792 0x23627e85f509c2 0x19f40c38125165d 0x18742c9827502ca)) (q (w 0x206c0d88675011a 0x1e443f83790616 0xf4c26b80610fbe 0x238421a88a911b2) (w 0x214403d88c70086 0xe7c3fe860b000a 0x1bba046c8690016 0xb4c0d581c109a6))) (q (q (w 0x1ec03c88c68163 0xb4c11787fd000a 0x21a4428804311c2 0x2bbc266407b8016) (w 0x1b2c4b687230dda 0x1ec43f830b065a 0x214400582d310d2 0x1ee046804311c2)) (q (w 0x22640d808910fd 0x12b403087df0396 0x23842b188a911b2 0xe7c3fe88d10c16) (w 0x2243ef40618016 0x8bc05883150ffa 0xb4c45488d9095a 0x182c47085630016)))) (q (q (q (w 0x10c03d806111a2 0x186002886910a2 0x315203dc5f903a5 0x226054828d014a) (w 0x23607284dd07f5 0x2a618e89c1072e 0x612072c8d90301 0x56c06b8121005a)) (q (w 0x15e40d8812f02aa 0x12b409a84731036 0x39446384fd09ae 0x158c21a88a911b2) (w 0x10c4708851000a 0x1ff407a87df01d2 0x182c434806101f2 0xf4c1bc887f0bea))) (q (q (w 0x1e4025402d8016 0x18401680f90ffa 0x206a016c04310d2 0x4d45c5859d02d2) (w 0xb4c2b188a911b2 0x12e30588e10016 0x43c0d884d702a9 0xc2c10189d91036)) (q (w 0x1084025887f06f2 0x10c1e9802d11a2 0x1421a800b10a2 0x1ff407a87df01d2) (w 0x16434806101f2 0x9a016c317139d 0xd9c1ec402786de 0x12e1b78a568087))))))) (q (q (q (q (q (q (w 0x2aaa03cc36f1651 0xfc437b40e58182 0x47e2fb87808217 0x2bf209ac0c1138d) (w 0xdbc1c3414d87e6 0x556318827a829f 0x4b20adc3750589 0xdd40ee408f811e)) (q (w 0x6061f889ae825b 0x4ca0cec3f317e5 0x15a41224133862e 0x72e1f9868e836b) (w 0x832003c00707c9 0x17b423841cf8846 0x7561f8828883a7 0x15aa0a3c1470cad))) (q (q (w 0x100c11141dd84ba 0x81607f82c083fb 0x74a0e7c3f3039d 0x2abc0ea41d3879e) (w 0x69e1d081a683ab 0x8dc00480210b91 0x1ab439a8a8b0466 0x1c9438e891f0dae)) (q (w 0x82e2a58203099a 0xc443a58a8b0069 0x1b5c35688f1131e 0x80c392871d0e42) (w 0xf1c349403589f2 0x14bc295839a841b 0x290c27c8bad0cda 0x12a40378ba4841f)))) (q (q (q (w 0x247c0c084ce8437 0x7633d84e3003a 0x186c30f860f0099 0x88e2358274809b) (w 0x8be04085e90c1e 0x90206bc16701ad 0x23640c1887f0c62 0x60c12342418016)) (q (w 0x432122c00b11b2 0x45c22983530612 0x171a086c10f0226 0x13bc3b9894b0586) (w 0x4e450d867f09c6 0x6ac0b4859d021a 0x31a123c399073a 0xc745f384df00b2))) (q (q (w 0x16611f85ef0be2 0x6c2848247118d 0x18742bc805906a6 0x85c454860b047e) (w 0x1ff446c818310fe 0x1e5a02cc00b073e 0x187404085910b6e 0x65c0cc817902ce)) (q (w 0x2063058169079a 0x6c09c801d1435 0x5a45fa8081021e 0x1ff4468853f118e) (w 0x60c43f839f00b2 0x10d40ed860b0356 0x2c470881b11b2 0x25b43a486b8803b))))) (q (q (q (q (w 0x19ec41682cf0586 0x43409c8a1b0dde 0x85c40d88a90356 0x2c46c818310fe) (w 0x5ac18f833480b3 0xfe400d80510f3e 0x21bc27e85bf0852 0x231c0d08aad0a12)) (q (w 0x21fc0d5821700b2 0x10d40ed82450306 0x146005881b11b2 0x65c064809f0035) (w 0x1e7c5fa87fd0366 0x16fc0b488210f7a 0x14fc0d082bb05ae 0xf3400e805111a2))) (q (q (w 0x904470860b1036 0x6ac21a81db0452 0x2c46c818310fe 0x7643480610fbe) (w 0x7e43fe823f045d 0x155425688c70f3e 0x1461e6843111c2 0x23442a4899111c1)) (q (w 0x2c0ed886900a2 0x7445d806111b2 0x2c46c8182803b 0x21fc00e881a80a3) (w 0x7643487df00a2 0x14fc12982ed11c1 0x23440e688c70116 0x85c198846b1156)))) (q (q (q (w 0x9c18485ef063e 0x53c48e891b0d9a 0x274c1cf8725079a 0x76c43481910ffa) (w 0x1841b788d90016 0x120a028c01d024e 0x9dc39081ad013a 0x15ec13a84cd09a2)) (q (w 0x19f44168aa9080e 0x190432c87130962 0x47408d863b0c92 0x7643fe81b11152) (w 0xb6c4708211003a 0x184028887f10d2 0x75a02cc00b11b2 0xa8c28382d909c2))) (q (q (w 0x50c2278059013b 0x1ff40d8830b1152 0x182c280801d03b2 0x21fc43482db11c2) (w 0x236403081db00a2 0x41404e40598016 0x22a402c810f0242 0x7643fe81b10616)) (q (w 0x23843058501003a 0x14443f886905b6 0x2c46c806103b6 0x155416d88e080b3) (w 0x1840ed80591176 0x18aa02cc00b11b2 0x2762d68833066e 0x2745a285c50099)))))) (q (q (q (q (q (w 0x2384026c8bb0c62 0x164468853f0a86 0x1ff446c806103b6 0x2c028887f03b2) (w 0x2d140c3405990d2 0x184c09085b1020a 0x11ac06b80c70cfa 0x182c0d884fd0bea)) (q (w 0x18c403b8b448193 0xf5c0db4077978a 0x1b34115832d07aa 0xb6439281cd0cfa) (w 0x236445484e1099a 0x2c0ec87fd0616 0x11ac1de88aa821b 0x18bc0a1c5e50c02))) (q (q (w 0xae41d3819717ea 0x6c408682050cfa 0x1b4437680970c16 0x1b421a817d0e6a) (w 0x234411488a90616 0x1dc470801d0192 0x1ff402c88c700c2 0x21a4028887f03b2)) (q (w 0x148c26a410d8016 0x1ca4086810f069a 0x22a421a817d0da2 0x324468806d0452) (w 0x7643fe8059118e 0x7403088d903b6 0x21fc434800b0616 0x152445d410d80a2)))) (q (q (q (w 0x234403b88e1021a 0x1ff402c88c70192 0x76c00e886903b2 0x21fc46c800b00c2) (w 0x5d200ec81b00a2 0x183c05440518d2e 0x1ec19d817b04ea 0x111202cc31709fa)) (q (w 0x1862b184430436 0x23442a28a5b118d 0x1ee305863105b6 0x231a086c2910d25) (w 0x134c5b286d90e3e 0x182c3188bf111a2 0x206c2ce86bc829f 0x21fc5a08b650282))) (q (q (w 0x18c45f888d104b6 0x2344101814f0c16 0x18c4305807b17e2 0x1ee470825b10fe) (w 0x182c06c820d0861 0x141408641418c62 0x1e5c2f388ab09b6 0x2cec21d81010212)) (q (w 0x243c04b81af013a 0x182c08c881b0fbe 0x96c43f8b410c62 0x67a086c85102aa) (w 0x27459d8b450296 0x22ec08686310db2 0x74470807b10a2 0x27640d800b07a6))))) (q (q (q (q (w 0x4b44688543118d 0x46440d87df0282 0x2f120a0c25b10fe 0x23442a188c71822) (w 0x76c04e814117e2 0x2384318807b10a2 0x182c00e800b11b2 0x2b40a887b080f7)) (q (w 0x144c30e409d8aae 0x14c27684570256 0x11b424c8081002a 0x16e45fa822508ca) (w 0x14cc04e88c700b2 0x44c08b81690562 0xd4c3ef84d90356 0x22a446c8599079a))) (q (q (w 0x214416985bb0c16 0xc5c087807b0016 0x206c43f85f7003a 0x13940f087fc80a7) (w 0x8409a405989c2 0x5ba010c2370466 0x1e5c25780bb079e 0x81424a81670b26)) (q (w 0x62c0c3861d0cfa 0x13943fe81070362 0xe5a04ec60b09c2 0x9d41e3831902da) (w 0xcec06f87970cea 0x2344056c4fd17ce 0x2b2095c60b0a96 0x5fc49c40ad8c16)))) (q (q (q (w 0x6c45a280b5096e 0xe9c133414f8126 0x53c2d887bd0c5e 0x17d430581e1168a) (w 0xf8c1d481a682a3 0x1ff40d2816b87c2 0xd437988d102a2 0x22a446c8725123e)) (q (w 0x155c280800b05a6 0x54402c84cc82a3 0x16603d801d0a02 0x1c940d686ad0041) (w 0x80c16984cd0416 0x4ac05688d10043 0x1f7c02c88c7013a 0x46408d811d1036))) (q (q (w 0x22a446c810f00a6 0x2c42888bb003a 0x6541d2405380f6 0x1b9c36f83af04aa) (w 0xbf4004838508c6 0x1a0c37786f10e7a 0x1f7c0d581390d02 0xc9445488d90b32)) (q (w 0x1ec00582d3003a 0x2144029881b10fe 0x16440e984ae80b3 0x7cc30e8a79067a) (w 0x1ff409081b1020e 0x182c27084e5013a 0x80c2a58232813b 0x1ff4257867511a2)))))))) (q (q (q (q (q (q (q (w 0x252c13b83a104fe 0xeac354873d0012 0x1bbc33f86830752 0x23640d58bd10b42) (w 0x1ef20a8c2d31152 0x18bc25183a705ce 0x23442fa85b10852 0x133439280350de6)) (q (w 0x23640f084e1168a 0xb4c305801d1152 0x1ec2ab85010016 0x247c379816a82db) (w 0x69427284cd0e4a 0x22a446c816d0ffa 0x5ae005807b05a6 0x23c45458a770041))) (q (q (w 0x1334392871d0dae 0x27405688d10406 0x1f7c0b588c70256 0x22a446c881b02a2) (w 0x214445d860b003a 0x164029807b0016 0x234410b835a8043 0x17dc1b384670a7e)) (q (w 0x10b44324053862e 0x12cc45587bd0432 0x16ac27a81010212 0x133448f84b10e6a) (w 0x14fc0d284e511a2 0x56c15688c70ffa 0x206c3ef890f012e 0x8a445d810f0232)))) (q (q (q (w 0x2c0ed805310fe 0xa8202cc01d11b2 0xb5c17380c30092 0x116c32f80631042) (w 0x13bc41686630de2 0x19fc340841f07fe 0x2f4450b85031436 0x23643ef84d90356)) (q (w 0x1040ce40499152 0x42426a80091156 0x16ac47887350202 0x133433a871d123e) (w 0x14fc0d284e511a2 0x56c15688c70ffa 0x22ec3058049121e 0x76c029887f0452))) (q (q (w 0x8402c801d11b2 0x8640d800b00f6 0x1ff42938a5913dd 0x1261b486b10cb6) (w 0x1243ef84d30381 0x8403d801d0016 0x31449c4053821e 0x21c45588ff02c6)) (q (w 0x1ef4083815300fe 0x66c0d281ad0ffa 0x1ddc39b894080b3 0xdec030870d0e16) (w 0x12b426b805909a6 0x10d430588a911b2 0x43c00582d30ac6 0x1f7c40d811d0236))))) (q (q (q (q (w 0x14c43f80618232 0x14e010807b003a 0x1dcc0e78583053d 0x100c200827f0d52) (w 0x28e40558a150cfe 0x2c403a81390382 0x12b416985630356 0x149c01688c680c7)) (q (w 0x1ac402487fd0f36 0x22a446c80630fbe 0x8403d801d0016 0xb6428887f00a6) (w 0x782024c1511035 0x149c12b87fd09c2 0xeac35c40638a02 0x132c0ea82850752))) (q (q (w 0x247c3b983e307c2 0x1cf439a87370de6 0x234203fc4f513fe 0x172c33a876d047a) (w 0x187453c8579095e 0x2ae30581070362 0x2c625684e10712 0x23440f9820f118d)) (q (w 0x18bc2f385f5067a 0x2d40c780cb0932 0x21c04f8b45030a 0x1ef409081070156) (w 0x6940d680590ffa 0x206c058807f0336 0x12b426b80490fbe 0x182c00e88a911b2)))) (q (q (q (w 0xb4c0108563086a 0x2144029807b0016 0x2d6c063402d805a 0x13f450580cd0093) (w 0x152446388d103d6 0x10d401681db0aaa 0x2c46c807b0042 0xc64063401d803a)) (q (w 0x1d4c52681e30bde 0xb60b381928043 0x77411b834307c1 0x23cc47886a90de2) (w 0x4f433c867f0d02 0x8ec23140538232 0x14a03dc82d1552 0x1ec22685cd00ca))) (q (q (w 0x3ac0d580f30aae 0x1ab40e3405385a6 0x19634c873d13fe 0x118c5de87270011) (w 0x3ac079844d029a 0x101c0e58a4480ff 0x80c27c80350992 0x5cc1f0409f8a96)) (q (w 0x30e32586a68163 0x9d4495828f067d 0x3141e7881a818b 0xdfc5fe8a471546) (w 0x18c45a0825b03ee 0x1400583d315ae 0xf2062c01d01d2 0x62430e818d051e)))))) (q (q (q (q (q (w 0xc5c305823f0536 0x3c456b8a8f1036 0x2c00e80e907a6 0x264285403d800a) (w 0x206c00880150366 0x6242738b4507f6 0x13fc2f9808d16b2 0x2a3c26c860b007a)) (q (w 0x3a41e980f115ae 0xc5c2fb800b003a 0x7a411c4011800a 0x21fa01ec0750806) (w 0xf445d80530022 0x31447082d31572 0x1f7c45488d9118e 0xf4c56b81cd10a2))) (q (q (w 0x7407480050016 0x9d42d9811e8023 0xf645084fd0152 0x6c31782b70101) (w 0x22842fb860b095e 0x2d140e9401b9036 0x18bc23185b708ea 0x10413a83cf089a)) (q (w 0xce445583191036 0x6c1bf8933129e 0x2b5c00881f103e6 0x7407487df01e2) (w 0x1400583d30c16 0x12008c8a911b2 0x13ec257401b8462 0x2d142d6881b00a7)))) (q (q (q (w 0x143188b411676 0x12cc39c82e680eb 0x1640314081835a 0x63c0a788bb09ae) (w 0x2043de80a1030a 0x16c4257862f074e 0x6c430585f50cea 0xb7202ccb4509c2)) (q (w 0x16743aa4063879e 0x182c49586250af2 0x65c0a48054811b 0x15631784a10932) (w 0xd443de841f0945 0x1541d386210102 0x18c2578083011a 0x15646881b10c16))) (q (q (w 0x23cc4788a8b0785 0xcf40e682330d4a 0x101c57280550bce 0x22ec26483ff0052) (w 0x80c27c81fd006a 0x13845a2805911a2 0x22a446c832503c2 0x140b8887f118e)) (q (w 0x2c169801d01d2 0x6c03a88e11572 0x15640d88510022 0x143421d81cd1661) (w 0x101c2e487471036 0x23442a284f90b3e 0x3a4495857917e2 0x3dc45488d90c16))))) (q (q (q (q (w 0x1ff4272801d01da 0x1c4a02ccb410c62 0x18e35587330012 0x8e41a380810269) (w 0x6d203ac2d30466 0xd3c2e183a90756 0x1a9435688f30ef2 0x8cc57489d88107)) (q (w 0x1c4c37f808304da 0x12ac5d2811d0402 0x8da041c2d313fa 0x28c04081351522) (w 0x1d94031807503a2 0xb4c08e86410c8e 0xe9c498406384ae 0x1ec32482010c5e))) (q (q (w 0x17d4041859d00c6 0x18e12b82d30a42 0x101c5d2811d013d 0x3b407b80350992) (w 0x234201ac2d309ca 0x238455c803500c6 0x3b40d284e500b2 0x21fc02a87fd01ee)) (q (w 0x7407488c70036 0x2364002800b0c16 0x4409888511152 0x63c04381528037) (w 0x6143178419060a 0x2242d8851d0526 0x2d14274861503e2 0x38c33a80ab095e)))) (q (q (q (w 0x135c2b184ad00c2 0x182c0d880ad1176 0x21fc36c88e105a6 0x7407480110cd6) (w 0x1400583d310a2 0xd600d84fd0bea 0x2b9401480c30ff1 0x28415582fe80ab)) (q (w 0x1ef404980cb019e 0x2fd44fe84a50966 0x2144468854b0b3a 0xe9c4a2405991c2) (w 0x179c184862f069a 0x29dc0d184c880c7 0x23cc47887331516 0x1a9c35286ab123e))) (q (q (w 0x18c19e81cd0466 0xf4c074805500b2 0x4c445488d9064a 0xb4c40d81b102e2) (w 0x2144468854b0406 0x2d4088405591c2 0x18b202cc06b0142 0x65c090841303e6)) (q (w 0x16425783cf0166 0x1540d687bd0126 0x21fc40d81b10c16 0x7407480050cd6) (w 0xc4c07240558016 0x27744ec806900de 0x2c00e842100c2 0x152030c203064a))))))) (q (q (q (q (q (q (w 0x234403088bb013a 0x206c0988171006a 0x3a4008866b10fe 0x6c36c88e1003a) (w 0x2c201ac00510a2 0x1674379862f074e 0x12b427a89fd0e7a 0x17d405688bb0ac6)) (q (w 0xb4c40d860b003a 0x156272800b034a 0x191c00484ab00c9 0x3b407b82d3174a) (w 0x2912030c4e5034a 0x47403684250bbe 0x2344101854b00c2 0x21fc01a87fd00aa))) (q (q (w 0x140436c88e10cd6 0x22a442880110036 0x2c002832511b2 0x1fd2002c01d01d2) (w 0x127a008c86101f2 0x2540338ac3083a 0xfda00dc4bd0366 0x210c1578413010a)) (q (w 0x13440d4035868a 0x7407c87fd000a 0x1ac41b875c809b 0x1b3c1734055968a) (w 0x14ec3de83a703f6 0x16c421484a30c5e 0x6c4074867500aa 0x3e43fe800b1036)))) (q (q (q (w 0x238400e80f50fbe 0x1406485f50c16 0x1f7c07c87fd1036 0x15600e886901ea) (w 0x1804209823508b5 0x5740908149024a 0x18630581b1012e 0x16441680810f79)) (q (w 0x3a41d383cf04ea 0x1404b88a911b2 0x3e43fe881b0362 0x2c00e80f50fbe) (w 0x16bc0b1814280b3 0x19f402c8193032e 0x2c944638061022a 0x154468806d0a7e))) (q (q (w 0x9445480e90c16 0x206c0d8836f11b2 0x1ff400289710616 0x21a407a87df01f2) (w 0x22ec02688e1003a 0x134434405990d2 0x6f418188d0809b 0x1a5c4638a1d0a7e)) (q (w 0x2c1e980e900a2 0x3e43fe88d9004a 0x7407a87df012e 0x482028c8e1000a) (w 0x231c50e844902b2 0x234440d853f0362 0x3a4028887f00aa 0x1ff446c8005004a))))) (q (q (q (q (w 0x21a407a87df01f2 0x16402688e1003a 0x4cc19e404d9176 0x16b441980530486) (w 0x2cec5a08631168a 0x74074890f01e2 0x1400583d30452 0x1072028c04d1176)) (q (w 0x3c426c845511d6 0x52a029c1550c62 0x434318805305c2 0x16ec00583d30452) (w 0x13445d8051006a 0x14600e80e9000a 0x187426f85950025 0xc6c5f388ab168a))) (q (q (w 0x78c19e85ef0be2 0x19d403f84af0082 0x6ac45d88a901d2 0x21fc305801d01e2) (w 0x8a448787df06ce 0x231c29f88d10016 0x4e46c8005004a 0x17bc18c83cf0445)) (q (w 0x4c0f5833d086e 0x74074890f1036 0x16aa009c0050452 0x2344305881b0cea) (w 0x4c01a88c70a7e 0x22ec026805111c2 0x14012801d01d2 0x150c183401391b2)))) (q (q (q (w 0x182c3188077118e 0x4c46c8005004a 0x10600e80f90ffa 0x231c096807701e1) (w 0x18c40a08b650206 0x7402088690c16 0x4c46c8005004a 0xf4064881a8083)) (q (w 0x3d43fe87df0c16 0x11ac00e886901f2 0x231c2a488d109fa 0x4c02088e10aaa) (w 0x13646c8005004a 0x134024c1eb0091 0x231c46884fd08d6 0x10447085550a92))) (q (q (w 0x9400e80e90026 0x2122002c8d9000a 0x4e40f88470a82 0x2d0445084310db2) (w 0x2c1e9837f001a 0x153c427401d800a 0x182c01e40418a8e 0x1164026c4fd0676)) (q (w 0x3400e847d0082 0x2c1e9837f0702 0x1584401401d800a 0x2e6c23f40519032) (w 0xb6c0094053950e 0x4e36c8005001a 0x145c02ac12f0efd 0x13f401e85931416)))))) (q (q (q (q (q (w 0x11e424b403d8c16 0x13f406f8be7007a 0x10422c847d00a6 0x166002800d04be) (w 0x76009801d06d2 0xcec0288675095d 0x13f41e9801d06f2 0x182c23e804108b2)) (q (w 0x140058013001a 0x212c2b088d4803b 0x18e23b818080c3 0x132426684f50052) (w 0x1ccc032c4e5034a 0x1e143c68497123e 0x140400585ff003a 0x184029843508fa))) (q (q (w 0x76002800d0026 0x19e41e856110f9 0x1a62f285ef06b9 0x11642fa80d90c2d) (w 0x14009800d0082 0x3a462781be80d7 0x1ac0398187006e 0x1e1448f80530b26)) (q (w 0x60c0f781b10bfe 0x19c02880d700c2 0x13f42fa80590c16 0x125c23e804108b2) (w 0x34005825f08f2 0x146201bc0050026 0x125c01b851700aa 0x2f9c12f80df08f2)))) (q (q (q (w 0x11f4020845909fa 0x14006801300a6 0x27dc21683f8806f 0x1564a784af0b66) (w 0x14402a8065092d 0x1e143c6891f0e66 0x18400e800b0bfe 0x7d419d84350a02)) (q (w 0x1164029847d09fa 0x3400980370082 0x15044304013800a 0xbe400d401d90be) (w 0x2a0c0d6801b8f6a 0x28c4de8b37052e 0x3bc07d83550c8e 0xa6418580e90022))) (q (q (w 0x232c43b88b30386 0x4c11485590a82 0x1e3c36686d701ce 0x2c006801d0bfe) (w 0x2fc00d4037800a 0x42c13c828108ee 0x1324057832b00fa 0x19741ab85730ca6)) (q (w 0x1904323863b105a 0x3a407780fb164a 0xc2c458817d16da 0x1abc2a681830532) (w 0xdc45f88c110ea 0x39c00982291322 0x1e3c33286cd0dae 0x742ff8785123e))))) (q (q (q (q (w 0x14005800d05b6 0x342a088128037 0xde1b78030803b 0xb6c00d801d1021) (w 0x13845e2401b800a 0x17fc3c2891f0992 0x6a00ec3ff000a 0x25c4ca401b8db2)) (q (w 0x4f4631814c8083 0x3cc0d58119177a 0x23c43c7868301d6 0x2cea028c5ff0f06) (w 0x1504085405389c2 0x13d4023805108ee 0x4645de843d027a 0x1a0c00680eb0356))) (q (q (w 0x1ccc3c188f10f1e 0x133426480290f1a 0xa62ff8785123e 0x6bc3ea85410fad) (w 0x14c26680e90052 0x2cfc2ff8785123e 0x3412d82db0c62 0x4c002800b07a6)) (q (w 0x7416440538036 0x4c029801b03d6 0x154c1a988188037 0x8c132810b0612) (w 0x4fc08781170226 0x11ec131800d0272 0x10c4ac84cf099a 0x4e44ae810f042e)))) (q (q (q (w 0x344c3843511f6 0x1b3434187830356 0x17fc3c2891f0f1e 0x25741c98958803b) (w 0x7402880e901ea 0x10d4009800b0a42 0x6c0068981130e 0x264c038401d800a)) (q (w 0x3400d801d00a7 0xc2444d401d800a 0x1e3c36688a1065e 0xa1c0e689590bfe) (w 0x261c04b8c2304a2 0xdbc00d8053042e 0x4c002800d003a 0x4a41fc83f480ab))) (q (q (w 0x15402188af0246 0x6c02985210026 0x10e00e8005001a 0x70c3c2829902f9) (w 0x8a44ac80558bfe 0x3040098987086a 0x10c4ae801d0262 0x14005800d0036)) (q (w 0x1fcc2a987fa8087 0x247c01084cd09ca 0x6c02985ff0f0a 0x4c00e804306ea) (w 0x31a010c005001a 0x226c2f78043863a 0xa1c02cc2171142 0x85c1b7824f04a2))))))))) (q (q (q (q (q (q (q (w 0x344c3809700a6 0x1960b084c880c3 0x1eec03284e10719 0xa5414b8a83035a) (w 0x28c0d889bd166e 0x154c1aa813b1032 0x247c36680e90452 0x191c320880b0f0a)) (q (w 0x1b5c09880c10532 0x14842ff87830f1e 0x8407d80ef00a6 0x74030895d0616) (w 0x344ac800b0026 0x2e22032c0050036 0x244446d871b04b2 0xa0c36680650392))) (q (q (w 0x17fc3c787850532 0x30402985210452 0xc2c01080ef0262 0x4c00e806112ba) (w 0x1400d800d12b2 0xaac47c833880c3 0xdd42d5821304a2 0x25c01080e900c2)) (q (w 0x344c38053003a 0x7600d8013000a 0x85c1a0803d0669 0x10c5568b53093a) (w 0x145c266859109ca 0x1e141ff810f123e 0x11ac2ff898d149e 0x2ab420f800509fa)))) (q (q (q (w 0x57a010c01d0026 0x232c3eb81370356 0x1e0c478878f0d06 0x247c266847b07e2) (w 0xf64c685ff0f0a 0x1f740c081ab0895 0x2f0c01e854711aa 0x140400d800d0042)) (q (w 0x11ec3c78683003a 0x17fc3c2891f099a 0x10e002800b131a 0x12745d781f9045d) (w 0x2e92029caad16a6 0x3cc004886310b2 0x14c0d5811701ea 0x107c52780d50c0a))) (q (q (w 0x1ccc00e8013155a 0x1400585ff0f1a 0x26314801b0baa 0x2443080f50fad) (w 0x3402185d50a8e 0x2062004c01b000a 0x8242b98295045e 0x60436180030002)) (q (w 0x345e188d50276 0x263423d84e10026 0x17fc3c2891f099a 0x7428081310182) (w 0x6002800b0036 0x42a380450fe9 0x13342728013001a 0x142ff8785123e))))) (q (q (q (q (w 0x219c2a388608003 0x3401080010007 0x6002801b0012 0x7427e846b00b1) (w 0x922010c01306de 0x66c0348253074e 0xc450e846b03ce 0x22e404b8a0d06de)) (q (w 0x6c5e1800b003a 0x10e0098005001a 0x10c2a380450021 0x84009800101d2) (w 0x6002800d0012 0x17cc0ab84c30e89 0x182c2fa8be710de 0x21f4184855f10e6))) (q (q (w 0x1b3400d893d065e 0x7b40e685ff0f1e 0x145c2c8801317d2 0x3427e898d07fe) (w 0xe5a004c01d000a 0x35c1e3877d0642 0x182c2fa80c710de 0x1fa42af885d100a)) (q (w 0x2fa40f6800910ce 0x263426683ff09ca 0x42ff8785123e 0x4c27e846b0036) (w 0x26002800d003a 0x55c3a284c313f1 0x17d45f380c710de 0x21cc28480df0c16)))) (q (q (q (w 0x11ac00d887d0abe 0x3400e801309fa 0xe645c44011800a 0x244438d802184b2) (w 0xc2c14c82830392 0x4c11480ef0022 0x1b3404d801d0a02 0x42ff87850f1e)) (q (w 0x2429080050016 0xc8450f80188013 0x37c5f3886f0efa 0x182c2fa80c70a12) (w 0x6c433855f10ba 0x7400984fd08d6 0x260048005001a 0x146c38d84f71221))) (q (q (w 0x132419583ff039a 0x247c5b6882d0ae6 0x191c280830b0042 0x4602a80ef01f6) (w 0x440e4871b1221 0x15407782830042 0x1e3c36686d70a02 0xc2c40582990f0a)) (q (w 0xc47385ff0f06 0x404d80091786 0x8a4002800b001a 0x600e801b0026) (w 0x40028c4f003d 0x4a001c013003a 0x26000801d0122 0x22e4215815b0fb9)))))) (q (q (q (q (q (w 0x6c009822911aa 0xf2008c001003a 0x442a388b302b6 0x2404d88e70bfe) (w 0x3400580031786 0x4280801b000a 0x122001c013003a 0x13f4235800101d2)) (q (w 0x26001801d0026 0x3ac07982711059 0x235446787dd0052 0x151c02887d68023) (w 0x460068bc30022 0x299401a808b1819 0x23c40088375055e 0x2447385ff0f06))) (q (q (w 0xc07483ef0136 0x6c002800d0016 0x4c00e800103d6 0xff41fc87d08003) (w 0x1354023814c8007 0xdbc09183b8800b 0x2e10b8c4c8013 0x461bb80971335)) (q (w 0x1a82005c3cd0015 0xdbc02c40138e02 0x14d402f82208037 0x2bfc2ff401d8a6e) (w 0x12c04580028043 0x241b78217049e 0x13f42fe85388007 0x1e34680068053)))) (q (q (q (w 0x85c25a831d0819 0xcc068403586d6 0xce20b841b091e 0x17fa01ec5871741) (w 0x4f2021c1ad14c6 0x6b454140218042 0x11e2008a10808b 0x1261bb81b91439)) (q (w 0x1462fc842d0f71 0xcf4074898d11c9 0x13f40f8851b07fe 0x22840544053862e) (w 0xbc15a836280ab 0x152017c5f9043a 0x1562f5826b09fa 0xc5c02a89d70be5))) (q (q (w 0x9ac13785f909fa 0x9d419d805280ab 0x14e02a84fd043a 0x3741b186230be5) (w 0x14c29b831701b6 0xcf202cc5f909fa 0x183400c405f83e2 0x293c472401981be)) (q (w 0x38421785f30032 0x17c13a802f021e 0x14dc20f849d00b2 0x5402a80530f3a) (w 0x5618b84fd0bf2 0xfe40f981f50429 0x17e429b8535043e 0x6600a831709fa))))) (q (q (q (q (w 0x7cc58e80510831 0x11a42cb85d10a32 0x17e44eb85f307f6 0x13400a831709fa) (w 0xfda026c0190b4e 0x146c01d80cd00a2 0xc5c27e81f100be 0x10ba026c04d002a)) (q (w 0x1e7402e83f903ea 0x13410e85b5005e 0x6400a831709fa 0x109c00983de802b) (w 0x15344694013809e 0x15044644019917a 0x1584471402f91a6 0x151c469404d90a6))) (q (q (w 0x10ac440404f91c6 0x14604d80010fc2 0x3ac02f830903b9 0x165c08c80e901e6) (w 0x1464207888100a2 0x10d40f5801f002a 0x1e0c478878f0dae 0x151c46e87e10452)) (q (w 0x262402784fd11c6 0xf200ac00d0002 0x156c429401f881e 0x157c471403d9192) (w 0x15944294053917a 0x121c0c54055917a 0x260c1d6827480b3 0x1761ae831d00d2)))) (q (q (q (w 0x7e308801f02ed 0x92016c1b10059 0x81c019402591ba 0x119402c8415017a) (w 0x2940f2803f001e 0x16242ec403384ea 0x159c0298a3701a6 0xcc0bb84a10936)) (q (w 0x1104472802d032e 0x64c0b2827502c6 0x29e40698b748067 0x94275802f1312) (w 0xcc209841108a2 0x9d405281e5007e 0x23940a98165005a 0xce0c981630882))) (q (q (w 0x7b42ec89890049 0x62c2458491007e 0x2ec0bb80a700b2 0x65c01982b70552) (w 0x58c22088e5005a 0x2dd401740258326 0x3f42c784b903ce 0xa2019c8e501a6)) (q (w 0x13c014c1e7081e 0x159c26b80331312 0x2dc02b801704ea 0x943a08c470172) (w 0xb40cb815311ca 0x64c0b1844102ca 0x13c0148052804b 0x9cc12640299312))))))) (q (q (q (q (q (q (w 0x1104006802901a6 0x5c02b8c4701d2 0x2dc13a802d0172 0x9c4408165032e) (w 0x64c0b181050e82 0x2394012810710d6 0x45c01187b0802f 0x4e409f84cd0226)) (q (w 0x1a0c45688dd131a 0x17fc3c2891f0f1e 0x10fc002402391ca 0x30f41388021149e) (w 0x17fc3c188f1001a 0x20b42e98462800b 0x8c07980eb000a 0x1e143c6891f0e66))) (q (q (w 0x239445688dd0bfe 0x861e081ba800b 0xdac011c1ff00a1 0x1342b085ff002a) (w 0x181c01088e300a6 0x6a43df813111ba 0x1440e81ab112a 0x8a010c8e5001a)) (q (w 0x13400a8095006a 0x17fc2b0804f00a6 0xf040108b0f0c6a 0x4c4472800d11ba) (w 0x6ac44a81a90f7e 0x94a002c005103a 0x41c220886b04e6 0x193200ac0e901fe)))) (q (q (q (w 0x54010c7ff16f2 0x3a400287e111ca 0x7ec54540159102 0xa6412786d7088e) (w 0x25c0e6878f0f0a 0x154c2af89570bfe 0x3445688e300a6 0xc2c47280050fc2)) (q (w 0x77c1ce8be48047 0xac3c383ab0d9a 0x6b4022878f0a0e 0xe0c2ff8957131a) (w 0xbe406988950f7e 0x2374185802305ee 0xaec11488e5001a 0x21ac08380208047))) (q (q (w 0x239444080150046 0x5607480050fc2 0x12c03c82870061 0x861a0874105d2) (w 0x10cc1768145006d 0xc1298019009e 0x8400780390076 0xc7c338400f8882)) (q (w 0x3400a800f0246 0x3e00287e111ca 0x133434a84e30e25 0xac366891f03be) (w 0xc2c3c787850a0e 0x21ac2ff8957131a 0xddc5a18375112a 0x22b446e80e9001e))))) (q (q (q (q (w 0x143f088e5001a 0xe9c00b400f8452 0xc2c44a8229045a 0x22b440e81b110d6) (w 0x71200ac86b0652 0x1324203891116da 0x20b4231871b0d66 0xe641ce86410c8e)) (q (w 0x26b407780fb164a 0xc2c45688dd127a 0x51c45e4017923e 0x1324023801507fe) (w 0x19244168463099a 0x247c37988ad11ba 0x2eec3ff878311e2 0x1b5c36680170616))) (q (q (w 0x17fc3c282990f1e 0xddc44a837510d6 0x23940028b430fc2 0x3ec015898c802b) (w 0x4c02380068047 0x2a2c1688a4f0a46 0x19ca003c00d0236 0x1c00a86490a0e)) (q (w 0x1b3448f80170046 0x1e3c3c282990dae 0xdd444a886b0bfe 0x22b446e83771686) (w 0x143f088e5001a 0xa6400b40138452 0x94c0e681e310d6 0x1e14309827501a6)))) (q (q (q (w 0x20743c786cd0dae 0x225c2d385f50bfe 0x28dc04b8013005e 0x344c480050fc2) (w 0xdec031401591ca 0x1934264804301ee 0x6c43df87ff09ca 0x43c08e8a1d1812)) (q (w 0x4c00780050fc2 0x1e1448f8007103a 0x8a42ff878f0dae 0x140446e88ad11ca) (w 0x18a003c895002a 0x132402180f70872 0x1efc3ff84e50c9a 0x237450e8c090362))) (q (q (w 0x3c00287e1001a 0x20743c2891f0026 0x293c00a85010bfe 0x5e4728895000e) (w 0xa94447808f00a5 0xb2c092808b03da 0x1c527841f002e 0x341a0881d002a)) (q (w 0x4c00780050fc2 0xba003c8e5112a 0x2c1e6804f00ba 0x13a005c5f7024e) (w 0xe00180190082 0x79c0108009005d 0x2072001c00303ca 0x3400388810016)))))) (q (q (q (w 0x4c00287e111ca 0xbdc0f68252800f 0x13c01784410042 0xc01b801b0246) (w 0x16c49d82268007 0x6402780110c6a 0x16241da40038006 0xbdc31a88a314f6)) (q (w 0x14c04785748013 0x1c001800f0012 0x3400287e10026 0x265c159400991ca) (w 0xbdc31a85a7012e 0xc0048989146e 0x143f088e5001a 0x2072001c0070026))) (q (q (w 0x3c00380030092 0x72001c0050fc2 0x207400f867502d2 0x17d42d384fd17ce) (w 0xf402a854f11a6 0x340018853009a 0x111ca 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h28 h42 h43 h47 h48 h58 h59 h62 h64 h81 h94 h112 h116 h122 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u44 := (R u48 (R u43 (R u42 Z2224 42) 43) 48)
  have u111 := (R u47 Z2382 47)
  have u45 := (R u48 (R u47 (R u43 Z2383 43) 47) 48)
  have u39 := (R u48 (R u47 (R u43 Z2387 43) 47) 48)
  have u63 := (R u48 (R u47 (R u43 Z2388 43) 47) 48)
  have u15 := (R u48 (R u47 (R u43 Z2389 43) 47) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3961 u15 15),(R u1 Z3 1),(R u1 Z3 1)⟩,Z944,(R u42 Z1723 42),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z175,(R Z4063 u62 62),Z175,Z175⟩,(R u21 Z1082 21),(R u37 Z1913 37),Z3437⟩,⟨Z488,Z1231,Z2541,Z3649⟩,⟨Z710,(R Z1446 u124 124),(R Z2777 u62 62),Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3983,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z983 u81 81),(R u43 Z1773 43),(R u127 Z3246 127)⟩,⟨⟨Z287,Z4092,Z287,Z287⟩,(R u21 Z1143 21),(R u101 Z2000 101),Z3505⟩,⟨Z539,(R u121 Z1280 121),Z2594,Z3712⟩,⟨(R u48 Z790 48),Z1514,(R (R Z2827 u39 39) u63 63),Z3895⟩⟩,⟨⟨⟨Z88,Z4020,Z88,Z88⟩,Z1023,Z1831,Z3321⟩,⟨⟨Z377,Z4142,Z377,Z377⟩,Z1189,(R Z2061 u112 112),Z3559⟩,⟨Z592,Z1341,Z2649,Z3769⟩,⟨Z817,(R u127 Z1589 127),(R Z2880 u64 64),Z3918⟩⟩,⟨⟨⟨Z139,Z4043,Z139,Z139⟩,(R u21 Z1052 21),(R u37 Z1876 37),Z3393⟩,⟨⟨(R u65 Z447 65),(R Z4162 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1215,Z2329,Z3606⟩,⟨(R (R (R Z644 u5 5) u15 15) u45 45),Z1392,Z2665,Z3817⟩,⟨Z908,(R (R Z1631 u28 28) u64 64),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R Z3938 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3966 u15 15),(R u1 Z10 1),(R u1 Z10 1)⟩,Z956,(R u42 Z1730 42),(R (R (R Z3129 u45 45) u62 62) u63 63)⟩,⟨⟨Z180,Z4071,Z180,Z180⟩,(R u85 Z1105 85),(R u101 Z1934 101),Z3449⟩,⟨Z499,Z1235,Z2560,Z3654⟩,⟨(R Z722 u94 94),(R u21 Z1456 21),Z2792,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3990,(R u1 Z44 1),(R u1 Z44 1)⟩,Z989,Z1797,(R u127 (R Z3260 u111 111) 127)⟩,⟨⟨Z293,(R Z4097 u124 124),Z293,Z293⟩,(R u85 Z1158 85),Z2023,Z3512⟩,⟨Z546,Z1305,Z2613,Z3718⟩,⟨(R u48 Z795 48),Z1554,Z2838,Z3900⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4027,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1036,(R Z1844 u44 44),Z3327⟩,⟨⟨Z400,(R Z4146 u62 62),Z400,Z400⟩,Z1194,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3568⟩,⟨Z601,(R (R Z1363 u28 28) u59 59),Z2653,Z3776⟩,⟨(R u21 (R u1 Z847 1) 21),Z1596,(R Z2884 u64 64),Z3923⟩⟩,⟨⟨⟨Z151,(R Z4047 u124 124),Z151,Z151⟩,(R u85 Z1060 85),(R u101 Z1891 101),Z3408⟩,⟨Z459,Z1219,Z2375,Z3613⟩,⟨Z651,Z1423,(R u37 (R u21 Z2710 21) 37),Z3824⟩,⟨Z923,(R Z1655 u94 94),(R u121 Z2939 121),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3973 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,Z968,Z1751,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z184,Z4075,Z184,Z184⟩,(R u85 Z1112 85),(R u101 Z1939 101),Z3488⟩,⟨Z515,(R u57 Z1248 57),(R Z2567 u58 58),Z3663⟩,⟨(R Z772 u111 111),(R u21 Z1467 21),Z2796,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4005,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1010 u28 28),(R Z1815 u107 107),(R u127 Z3292 127)⟩,⟨⟨Z331,Z4106,Z331,Z331⟩,(R u85 Z1168 85),Z2030,Z3519⟩,⟨Z565,(R Z1313 u58 58),(R Z2619 u59 59),Z3756⟩,⟨Z804,Z1580,(R u127 Z2849 127),Z3904⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4031 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1040 u116 116),Z1855,Z3341⟩,⟨⟨Z405,(R Z4151 u124 124),Z405,Z405⟩,Z1199,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3574⟩,⟨Z612,(R Z1367 u59 59),Z2657,Z3784⟩,⟨Z896,Z1600,Z2893,Z3927⟩⟩,⟨⟨⟨Z158,Z4052,Z158,Z158⟩,(R u85 Z1068 85),(R u101 Z1901 101),Z3417⟩,⟨(R u42 Z472 42),Z1223,(R u48 (R u47 Z2439 47) 48),Z3618⟩,⟨Z671,Z1431,(R u101 (R u85 Z2736 85) 101),Z3828⟩,⟨Z927,(R u37 (R u1 Z1666 1) 37),(R u121 Z2944 121),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3977 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,(R Z1760 u106 106),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z188,Z4087,Z188,Z188⟩,(R u21 Z1131 21),(R u101 Z1987 101),Z3495⟩,⟨(R u43 Z522 43),(R u121 Z1268 121),(R (R Z2589 u116 116) u122 122),Z3670⟩,⟨(R Z776 u111 111),Z1501,Z2803,Z3871⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4013 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1015 u28 28),Z1821,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨Z344,Z4110,Z344,Z344⟩,Z1180,Z2049,Z3525⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1337 u94 94) u122 122),(R Z2644 u116 116),Z3762⟩,⟨Z809,Z1585,Z2855,Z3913⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1046 21),(R Z1867 u116 116),Z3372⟩,⟨⟨(R Z429 u41 41),(R Z4156 u124 124),(R Z429 u41 41),(R Z429 u41 41)⟩,Z1205,(R (R (R (R Z2272 u106 106) u107 107) u112 112) u124 124),Z3598⟩,⟨Z616,Z1388,Z2661,Z3791⟩,⟨Z901,Z1614,(R Z2908 u116 116),Z3934⟩⟩,⟨⟨⟨Z163,Z4059,Z163,Z163⟩,(R u21 Z1077 21),(R u37 Z1907 37),Z3432⟩,⟨(R u42 Z478 42),Z1227,(R u57 Z2490 57),Z3635⟩,⟨Z701,(R Z1442 u124 124),Z2753,Z3832⟩,⟨(R Z934 u81 81),(R u101 (R u65 Z1698 65) 101),(R u121 Z3040 121),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3963 u15 15),(R u1 Z5 1),(R u1 Z5 1)⟩,Z945,(R u42 Z1726 42),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z176,Z4065,Z176,Z176⟩,(R u21 Z1083 21),Z1931,Z3439⟩,⟨Z491,Z1232,Z2547,Z3651⟩,⟨Z715,Z1447,(R Z2778 u62 62),Z3858⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3985,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z984 u81 81),(R u43 Z1774 43),(R u127 Z3252 127)⟩,⟨⟨Z288,Z4094,Z288,Z288⟩,(R u21 Z1144 21),(R Z2009 u111 111),Z3506⟩,⟨Z541,(R Z1282 u81 81),Z2604,Z3713⟩,⟨(R u48 Z792 48),(R Z1524 u62 62),(R (R Z2830 u39 39) u63 63),Z3896⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4021,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1026,(R Z1839 u44 44),Z3322⟩,⟨⟨Z378,Z4143,Z378,Z378⟩,Z1191,(R u121 Z2109 121),Z3560⟩,⟨Z594,Z1352,Z2650,Z3773⟩,⟨Z820,Z1591,(R Z2881 u64 64),(R Z3919 u15 15)⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,(R u21 Z1053 21),(R (R (R u37 (R Z1888 u5 5) 37) u39 39) u45 45),Z3395⟩,⟨⟨(R u65 Z449 65),(R Z4163 u62 62),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1216,(R u48 (R u42 Z2340 42) 48),Z3608⟩,⟨Z645,Z1393,Z2666,Z3820⟩,⟨Z920,(R (R Z1632 u28 28) u64 64),(R u121 Z2935 121),(R Z3940 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3967 u15 15),(R u1 Z15 1),(R u1 Z15 1)⟩,Z959,(R u42 Z1732 42),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z181,Z4072,Z181,Z181⟩,(R u85 Z1106 85),(R u101 Z1936 101),Z3458⟩,⟨Z502,(R u57 Z1239 57),(R Z2562 u58 58),Z3656⟩,⟨(R Z723 u94 94),(R u21 Z1458 21),Z2793,Z3862⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3993,(R u1 Z45 1),(R u1 Z45 1)⟩,Z990,Z1798,(R u127 (R Z3261 u111 111) 127)⟩,⟨⟨(R Z298 u69 69),(R Z4098 u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1159 85),(R u48 Z2025 48),Z3514⟩,⟨Z550,(R (R Z1310 u28 28) u58 58),(R Z2615 u59 59),Z3721⟩,⟨(R u48 Z796 48),Z1558,Z2839,Z3901⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4028,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1037 u116 116),Z1846,Z3328⟩,⟨⟨Z401,Z4148,Z401,Z401⟩,Z1195,(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3569⟩,⟨Z604,(R (R Z1364 u28 28) u59 59),Z2654,Z3780⟩,⟨(R u21 (R u1 Z849 1) 21),(R u127 Z1597 127),(R Z2885 u64 64),Z3924⟩⟩,⟨⟨⟨Z155,(R Z4048 u62 62),Z155,Z155⟩,(R u85 Z1062 85),(R u101 Z1892 101),Z3410⟩,⟨(R u42 Z463 42),Z1220,(R (R Z2376 u106 106) u112 112),Z3614⟩,⟨Z654,Z1425,(R u37 (R u21 Z2716 21) 37),Z3825⟩,⟨Z924,(R Z1656 u94 94),(R u121 Z2940 121),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3974 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,Z1754,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z185,(R Z4076 u124 124),Z185,Z185⟩,(R Z1128 u94 94),(R u101 Z1940 101),Z3489⟩,⟨(R u43 Z516 43),(R u57 Z1251 57),Z2573,Z3665⟩,⟨(R Z773 u111 111),(R u85 Z1488 85),Z2797,Z3867⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4006,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1011 u28 28),(R Z1817 u107 107),(R u127 Z3294 127)⟩,⟨⟨Z334,Z4107,Z334,Z334⟩,(R u85 Z1169 85),(R u48 Z2031 48),Z3521⟩,⟨Z566,(R (R Z1314 u28 28) u58 58),Z2639,Z3758⟩,⟨Z805,Z1582,(R u127 Z2850 127),Z3910⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4032 u62 62),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1041 u116 116),Z1859,Z3351⟩,⟨⟨Z406,(R Z4152 u62 62),Z406,Z406⟩,Z1200,(R u47 (R u43 Z2188 43) 47),Z3577⟩,⟨Z613,Z1369,Z2658,Z3786⟩,⟨Z897,Z1606,Z2905,Z3928⟩⟩,⟨⟨⟨Z160,Z4053,Z160,Z160⟩,(R u85 Z1073 85),(R u101 (R Z1904 u69 69) 101),Z3420⟩,⟨(R u42 Z474 42),Z1224,(R u48 (R u47 Z2444 47) 48),Z3619⟩,⟨Z683,Z1432,(R u101 (R u85 Z2742 85) 101),Z3829⟩,⟨Z929,(R u37 (R u1 Z1672 1) 37),(R (R u121 Z2945 121) u122 122),Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R Z3978 u15 15) u124 124),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z979,(R Z1762 u106 106),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z247,Z4089,Z247,Z247⟩,(R u21 Z1133 21),(R u101 Z1988 101),Z3496⟩,⟨(R u43 Z528 43),(R u121 Z1271 121),(R (R Z2591 u116 116) u122 122),Z3675⟩,⟨Z777,Z1503,Z2804,Z3872⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4017,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1016,Z1822,Z3317⟩,⟨⟨Z346,(R Z4111 u124 124),Z346,Z346⟩,Z1182,Z2050,Z3545⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1338 u122 122),(R Z2645 u116 116),Z3763⟩,⟨Z811,(R u127 Z1586 127),Z2859,Z3914⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4037,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1048 21),(R Z1868 u116 116),Z3384⟩,⟨⟨(R u65 Z434 65),(R Z4157 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1206,(R u101 Z2311 101),Z3602⟩,⟨Z617,Z1389,Z2662,Z3810⟩,⟨Z903,Z1620,(R Z2910 u116 116),Z3935⟩⟩,⟨⟨⟨Z164,Z4060,Z164,Z164⟩,(R u21 Z1078 21),(R u37 Z1910 37),Z3433⟩,⟨(R u42 Z479 42),Z1228,Z2511,Z3641⟩,⟨Z702,(R Z1443 u124 124),Z2765,Z3833⟩,⟨Z936,(R u101 (R u65 Z1703 65) 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3964 u15 15),(R u1 Z6 1),(R u1 Z6 1)⟩,Z946,(R u42 Z1727 42),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z177,Z4066,Z177,Z177⟩,(R u21 Z1085 21),(R u101 Z1932 101),Z3441⟩,⟨Z496,Z1233,Z2551,Z3652⟩,⟨(R Z718 u94 94),(R u21 Z1449 21),Z2790,Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3987,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z985 u81 81),(R u43 Z1785 43),(R u127 (R Z3258 u111 111) 127)⟩,⟨⟨Z290,Z4095,Z290,Z290⟩,(R u85 Z1156 85),Z2011,Z3508⟩,⟨Z543,Z1288,Z2607,Z3715⟩,⟨(R u48 Z793 48),(R Z1525 u62 62),(R (R Z2832 u39 39) u63 63),(R Z3897 u15 15)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4022,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1027,(R Z1842 u44 44),Z3323⟩,⟨⟨Z380,Z4144,Z380,Z380⟩,Z1192,(R (R Z2112 u106 106) u107 107),Z3563⟩,⟨Z595,Z1355,Z2651,Z3774⟩,⟨(R u21 (R u1 Z836 1) 21),(R u127 Z1592 127),Z2882,Z3920⟩⟩,⟨⟨⟨Z149,Z4045,Z149,Z149⟩,(R u21 Z1057 21),(R u101 Z1889 101),Z3399⟩,⟨⟨(R u65 Z450 65),(R (R Z4165 u62 62) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1217,(R u48 (R u42 Z2342 42) 48),Z3610⟩,⟨Z647,Z1421,Z2667,Z3821⟩,⟨Z921,(R Z1653 u94 94),(R u121 Z2936 121),Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3968 u15 15),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z962,Z1735,(R u121 Z3137 121)⟩,⟨⟨Z182,Z4073,Z182,Z182⟩,(R u85 Z1108 85),(R u101 Z1937 101),Z3469⟩,⟨(R Z507 u106 106),(R u57 Z1242 57),(R Z2563 u58 58),Z3658⟩,⟨Z751,(R u21 Z1461 21),Z2794,Z3863⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4001,(R u65 Z62 65),(R u65 Z62 65)⟩,Z992,Z1801,(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨Z300,(R Z4099 u62 62),Z300,Z300⟩,(R u85 Z1166 85),(R u48 Z2028 48),Z3515⟩,⟨Z555,(R (R Z1311 u28 28) u58 58),(R Z2616 u59 59),Z3722⟩,⟨(R u48 Z797 48),(R (R Z1577 u15 15) u63 63),(R u127 Z2840 127),Z3902⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4029,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1038 u116 116),Z1848,Z3331⟩,⟨⟨Z402,Z4149,Z402,Z402⟩,Z1196,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3570⟩,⟨Z605,(R (R Z1365 u28 28) u59 59),Z2655,Z3782⟩,⟨Z883,(R u127 Z1598 127),Z2887,Z3925⟩⟩,⟨⟨⟨Z156,Z4050,Z156,Z156⟩,(R u85 Z1064 85),(R u101 Z1895 101),Z3412⟩,⟨(R u42 Z466 42),Z1221,(R (R Z2377 u106 106) u112 112),Z3615⟩,⟨Z660,Z1426,(R u37 (R u21 Z2719 21) 37),Z3826⟩,⟨Z925,(R Z1658 u94 94),(R u121 Z2941 121),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3975 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,Z1757,Z3198⟩,⟨⟨Z186,(R Z4077 u62 62),Z186,Z186⟩,Z1129,(R u101 Z1941 101),Z3491⟩,⟨Z520,Z1256,Z2586,Z3666⟩,⟨(R Z774 u111 111),(R u85 Z1490 85),Z2799,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4009,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1013 u28 28),Z1818,(R u127 Z3299 127)⟩,⟨⟨Z335,Z4108,Z335,Z335⟩,(R u85 Z1170 85),Z2043,Z3522⟩,⟨Z567,Z1322,(R Z2641 u116 116),Z3759⟩,⟨Z806,(R u127 Z1583 127),Z2851,Z3911⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1044 21),(R Z1865 u116 116),Z3353⟩,⟨⟨(R u1 Z408 1),Z4154,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1201,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3578⟩,⟨Z614,Z1372,Z2659,Z3787⟩,⟨Z898,Z1608,(R Z2906 u116 116),Z3932⟩⟩,⟨⟨⟨Z161,Z4057,Z161,Z161⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1905,Z3424⟩,⟨(R u42 Z475 42),Z1225,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3620⟩,⟨Z694,Z1434,(R u101 (R u85 Z2745 85) 101),Z3830⟩,⟨(R Z930 u81 81),(R u37 (R u1 Z1678 1) 37),(R u127 (R u121 Z3036 121) 127),Z3954⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3979 u15 15) u62 62),Z35,Z35⟩,Z980,(R Z1763 u106 106),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R Z268 u5 5),Z4090,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u21 Z1140 21),(R u101 Z1996 101),Z3500⟩,⟨(R u43 Z532 43),(R u121 Z1274 121),(R Z2592 u122 122),Z3707⟩,⟨Z788,Z1511,Z2806,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4018,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1020,Z1825,Z3318⟩,⟨⟨(R Z349 u69 69),(R Z4112 u62 62),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1187,Z2056,Z3546⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1339 u94 94) u122 122),Z2646,Z3764⟩,⟨Z814,Z1587,Z2863,(R Z3915 u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1049 21),(R Z1869 u116 116),Z3385⟩,⟨⟨(R u65 Z441 65),(R Z4158 u62 62),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1213,(R u101 Z2320 101),Z3603⟩,⟨Z618,Z1390,Z2663,Z3813⟩,⟨Z904,(R (R Z1628 u28 28) u64 64),(R Z2911 u116 116),Z3936⟩⟩,⟨⟨⟨Z165,Z4061,Z165,Z165⟩,(R u21 Z1080 21),(R u37 Z1911 37),Z3434⟩,⟨Z480,Z1229,(R u121 Z2516 121),Z3644⟩,⟨Z704,(R Z1444 u124 124),Z2766,Z3835⟩,⟨Z941,(R u101 (R u65 Z1704 65) 101),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R Z3958 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3965 u15 15),(R u1 Z9 1),(R u1 Z9 1)⟩,Z954,(R u42 Z1729 42),Z3105⟩,⟨⟨Z178,Z4067,Z178,Z178⟩,(R u85 Z1103 85),(R u101 Z1933 101),Z3446⟩,⟨Z497,Z1234,Z2557,Z3653⟩,⟨(R Z720 u94 94),(R u21 Z1452 21),Z2791,Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3989,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z988 u81 81),(R Z1788 u39 39),(R u127 Z3259 127)⟩,⟨⟨Z291,Z4096,Z291,Z291⟩,(R u85 Z1157 85),(R u48 Z2022 48),Z3509⟩,⟨Z544,Z1293,Z2610,Z3716⟩,⟨Z794,Z1553,(R u127 Z2837 127),Z3898⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4026,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1032,(R Z1843 u44 44),Z3325⟩,⟨⟨Z395,(R Z4145 u124 124),Z395,Z395⟩,Z1193,(R u42 Z2135 42),Z3564⟩,⟨Z599,Z1358,Z2652,Z3775⟩,⟨(R u21 (R u1 Z842 1) 21),(R u127 Z1595 127),(R Z2883 u64 64),Z3922⟩⟩,⟨⟨⟨Z150,Z4046,Z150,Z150⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),Z3403⟩,⟨Z455,Z1218,Z2365,Z3612⟩,⟨Z648,Z1422,Z2700,Z3823⟩,⟨Z922,(R Z1654 u94 94),(R u121 Z2938 121),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3969 u15 15),(R u65 Z19 65),(R u65 Z19 65)⟩,Z967,Z1750,(R u121 Z3138 121)⟩,⟨⟨Z183,Z4074,Z183,Z183⟩,(R u85 Z1109 85),(R u101 Z1938 101),Z3471⟩,⟨Z512,(R u57 Z1245 57),(R Z2565 u58 58),Z3661⟩,⟨Z762,(R u21 Z1462 21),Z2795,Z3864⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4003,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1001,(R Z1813 u107 107),(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R (R (R Z326 u5 5) u15 15) u39 39),(R Z4100 u62 62),(R (R (R Z326 u5 5) u15 15) u39 39),(R (R (R Z326 u5 5) u15 15) u39 39)⟩,(R u85 Z1167 85),(R u48 Z2029 48),Z3517⟩,⟨(R Z560 u107 107),(R (R Z1312 u28 28) u58 58),(R Z2618 u59 59),Z3724⟩,⟨(R Z798 u15 15),(R (R Z1579 u15 15) u63 63),(R u127 Z2841 127),Z3903⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4030,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1039 u116 116),Z1849,Z3339⟩,⟨⟨Z404,Z4150,Z404,Z404⟩,Z1197,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3572⟩,⟨Z607,(R (R Z1366 u28 28) u59 59),Z2656,Z3783⟩,⟨Z894,(R u127 Z1599 127),Z2889,Z3926⟩⟩,⟨⟨⟨Z157,Z4051,Z157,Z157⟩,(R u85 Z1066 85),(R u101 Z1896 101),Z3415⟩,⟨(R u42 Z469 42),Z1222,(R u48 (R u47 Z2437 47) 48),Z3616⟩,⟨(R Z669 u69 69),Z1428,(R u37 (R u21 Z2720 21) 37),Z3827⟩,⟨Z926,Z1659,(R u121 Z2943 121),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3976 u15 15),(R u65 Z27 65),(R u65 Z27 65)⟩,Z971,(R Z1759 u106 106),(R Z3205 u122 122)⟩,⟨⟨Z187,Z4079,Z187,Z187⟩,(R u21 Z1130 21),(R u101 Z1985 101),Z3493⟩,⟨(R u43 Z521 43),(R u121 Z1265 121),(R (R Z2588 u116 116) u122 122),Z3668⟩,⟨(R Z775 u111 111),(R Z1496 u94 94),Z2802,Z3870⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4011 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1014 u28 28),Z1819,Z3305⟩,⟨⟨Z343,Z4109,Z343,Z343⟩,(R u85 Z1171 85),Z2044,Z3524⟩,⟨Z576,(R (R Z1336 u94 94) u122 122),(R Z2642 u116 116),Z3761⟩,⟨Z808,Z1584,(R u127 Z2852 127),Z3912⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4035,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1045 21),Z1866,Z3359⟩,⟨⟨(R u1 Z414 1),Z4155,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1202,(R (R (R (R Z2270 u106 106) u107 107) u112 112) u124 124),Z3579⟩,⟨Z615,Z1384,Z2660,Z3789⟩,⟨Z899,Z1609,(R Z2907 u116 116),Z3933⟩⟩,⟨⟨⟨Z162,Z4058,Z162,Z162⟩,Z1076,(R u37 Z1906 37),Z3430⟩,⟨(R u42 Z477 42),Z1226,Z2488,Z3632⟩,⟨Z695,Z1437,(R u101 (R u85 Z2746 85) 101),Z3831⟩,⟨(R Z932 u81 81),(R u101 (R u65 Z1692 65) 101),(R u127 (R u121 Z3038 121) 127),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3981,(R u1 Z37 1),(R u1 Z37 1)⟩,Z982,Z1765,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z284,Z4091,Z284,Z284⟩,(R u21 Z1142 21),(R u101 Z1997 101),Z3501⟩,⟨(R Z533 u15 15),(R u121 Z1277 121),(R (R Z2593 u116 116) u122 122),Z3708⟩,⟨Z789,Z1512,Z2813,Z3881⟩⟩,⟨⟨⟨Z87,Z4019,Z87,Z87⟩,Z1021,Z1828,Z3319⟩,⟨⟨Z376,Z4141,Z376,Z376⟩,Z1188,(R Z2059 u112 112),Z3557⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1340 u94 94) u122 122),Z2648,Z3767⟩,⟨Z815,(R u127 Z1588 127),Z2878,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1050 21),(R Z1870 u116 116),Z3390⟩,⟨⟨(R u65 Z443 65),(R Z4159 u62 62),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1214,(R Z2325 u111 111),Z3604⟩,⟨(R (R (R Z642 u5 5) u15 15) u45 45),Z1391,Z2664,Z3816⟩,⟨Z906,(R (R Z1629 u28 28) u64 64),(R u57 Z2927 57),(R Z3937 u124 124)⟩⟩,⟨⟨⟨Z172,(R Z4062 u124 124),Z172,Z172⟩,(R u21 Z1081 21),(R u37 Z1912 37),Z3436⟩,⟨Z486,Z1230,(R Z2537 u81 81),Z3645⟩,⟨Z706,(R Z1445 u124 124),Z2769,Z3841⟩,⟨Z943,Z1712,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3959 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
