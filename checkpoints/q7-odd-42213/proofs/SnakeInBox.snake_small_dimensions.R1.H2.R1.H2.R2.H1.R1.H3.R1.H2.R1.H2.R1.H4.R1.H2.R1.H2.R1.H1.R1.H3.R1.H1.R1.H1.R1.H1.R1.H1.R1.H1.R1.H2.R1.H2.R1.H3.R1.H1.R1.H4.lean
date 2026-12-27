import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2727956 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3440925) (lf 286725) (lf 286725)) (node (lf 122606352326811) (lf 138550679928886) (lf 122606352326811) (lf 122606352326811)) (lf 136901614280873) (lf 8255152219)) (node (node (lf 10268778631) (lf 3342667) (lf 10268778631) (lf 10268778631)) (lf 1368227) (lf 69823350956087) (lf 12986944727638820388896)) (node (node (lf 84672462880915) (lf 3539327) (lf 84672462880915) (lf 84672462880915)) (lf 828759099802157192) (lf 811075) (lf 17114718439)) (node (node (lf 84122774184073) (lf 15771877406) (lf 84122774184073) (lf 84122774184073)) (lf 11215908654132681342992) (lf 7449747535) (lf 1720444884832075838))) (node (node (node (lf 2483101701) (lf 3195179) (lf 2483101701) (lf 2483101701)) (node (lf 18144022470673) (lf 15435874371) (lf 18144022470673) (lf 18144022470673)) (lf 12819341499) (lf 15101305051)) (node (node (lf 9887797121270329483268) (lf 3375457) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 125905424130181) (lf 106115691372719) (lf 13134568226422340206628)) (node (node (lf 12147925139) (lf 136349106503696) (lf 12147925139) (lf 12147925139)) (lf 4094042157) (lf 6912794631) (lf 1153052362329948336)) (node (node (lf 10404224882845128286226) (lf 15033720928) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 7084346957107568115856) (lf 53331750412305) (lf 17249050849))) (node (node (node (lf 1006706695) (lf 3359031) (lf 1006706695) (lf 1006706695)) (node (lf 53328528744465) (lf 138553498501216) (lf 53328528744465) (lf 53328528744465)) (lf 68723839311901) (lf 6510338139)) (node (node (lf 96216999387271) (lf 3506535) (lf 96216999387271) (lf 96216999387271)) (lf 88859811084653856798556166) (lf 9371810785588483047582) (lf 130857387475110)) (node (node (lf 2080579607) (lf 10201423896) (lf 2080579607) (lf 2080579607)) (lf 15906349229) (lf 1695949) (lf 2039929)) (node (node (lf 981886983952621714) (lf 105564391079976) (lf 981886983952621714) (lf 981886983952621714)) (lf 103916265447573) (lf 1843409) (lf 3326211))) (node (node (node (lf 13355901063) (lf 3506497) (lf 13355901063) (lf 13355901063)) (node (lf 106113677893777) (lf 17046683755) (lf 106113677893777) (lf 106113677893777)) (lf 139101174472861) (lf 140202833862815)) (node (node (lf 97317584773257) (lf 3252619) (lf 97317584773257) (lf 97317584773257)) (lf 10920940892388331929636) (lf 106115557171361) (lf 68726792429645)) (node (node (lf 100615985488007) (lf 126454307012636) (lf 100615985488007) (lf 100615985488007)) (lf 12819226791) (lf 5167947789) (lf 1711436586065690716)) (node (node (lf 103914654638229) (lf 125356405981236) (lf 103914654638229) (lf 103914654638229)) (lf 12819292327) (lf 6376071191) (lf 3178773)))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 1204357) (lf 1204357)) (node (lf 122608365609119) (lf 123158187999296) (lf 122608365609119) (lf 122608365609119)) (lf 136902151184537) (lf 14832853147)) (node (node (lf 9731907717) (lf 3359063) (lf 9731907717) (lf 9731907717)) (lf 29139809902597) (lf 69823216705591) (lf 123709890896033)) (node (node (lf 29139004465171) (lf 9663963152) (lf 29139004465171) (lf 29139004465171)) (lf 10994736881380318609442) (lf 1459208065340948484) (lf 17114718383)) (node (node (lf 101715631349909) (lf 11274616867) (lf 101715631349909) (lf 101715631349909)) (lf 106114751783057) (lf 7449731087) (lf 140203773386943))) (node (node (node (lf 4630683653) (lf 3326251) (lf 4630683653) (lf 4630683653)) (node (lf 35736342749209) (lf 1925315) (lf 35736342749209) (lf 35736342749209)) (lf 1548349) (lf 14832853149)) (node (node (lf 95118293082253) (lf 3514795) (lf 95118293082253) (lf 95118293082253)) (lf 8412490009117514285188) (lf 140200686117039) (lf 15839568068)) (node (node (lf 99516071190661) (lf 86871619387416) (lf 99516071190661) (lf 99516071190661)) (lf 7315234853) (lf 15503777927) (lf 1007699)) (node (node (lf 87421711769747) (lf 15436374118) (lf 87421711769747) (lf 87421711769747)) (lf 3959873587) (lf 15101206735) (lf 17249018049))) (node (node (node (lf 4764852231) (lf 3506487) (lf 4764852231) (lf 4764852231)) (node (lf 88521357631633) (lf 136354743648356) (lf 88521357631633) (lf 88521357631633)) (lf 68723570745373) (lf 6510338079)) (node (node (lf 113811198713999) (lf 3309933) (lf 113811198713999) (lf 113811198713999)) (lf 100616656707719) (lf 35738221944865) (lf 66527500738601)) (node (node (lf 3691175955) (lf 139648178307096) (lf 3691175955) (lf 3691175955)) (lf 3288719399) (lf 1695939) (lf 8121024600)) (node (node (lf 51131384569883) (lf 125355600674856) (lf 51131384569883) (lf 51131384569883)) (lf 103366442524820) (lf 745555) (lf 3514795))) (node (node (node (lf 13745036271623) (lf 3227973) (lf 13745036271623) (lf 13745036271623)) (node (lf 123705863905425) (lf 139654889193596) (lf 123705863905425) (lf 123705863905425)) (lf 139100905906333) (lf 1144037465621479582)) (node (node (lf 7674638247921714299016) (lf 3375485) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318121824421) (lf 106115288670369) (lf 16980484325)) (node (node (lf 819742003734659206) (lf 139648446742556) (lf 819742003734659206) (lf 819742003734659206)) (lf 16040583343) (lf 14832771277) (lf 1711436585126035516)) (node (node (lf 8117288054694580748428) (lf 136351522422836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 101717107974297) (lf 1540282755513466902) (lf 3375385)))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 1335431) (lf 1335431)) (node (lf 7010483411371519295630) (lf 15772155968) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 9150449853405433594008) (lf 68725987057755)) (node (node (lf 92919001391241) (lf 3490135) (lf 92919001391241) (lf 92919001391241)) (lf 55528894275589) (lf 69823216672799) (lf 1153045214564941984)) (node (node (lf 29139004465157) (lf 100065222246416) (lf 29139004465157) (lf 29139004465157)) (lf 1925293) (lf 1876165) (lf 16040960209)) (node (node (lf 828750302635278484) (lf 12214255651) (lf 828750302635278484) (lf 828750302635278484)) (lf 97318390276241) (lf 14966972615) (lf 17249067257))) (node (node (node (lf 13221568645) (lf 3326257) (lf 13221568645) (lf 13221568645)) (node (lf 53330676293663) (lf 16913031292) (lf 53330676293663) (lf 53330676293663)) (lf 33539064504349) (lf 139103322218701)) (node (node (lf 918828892453732493) (lf 3424613) (lf 918828892453732493) (lf 918828892453732493)) (lf 30239724216359) (lf 140200551866527) (lf 61029942616135)) (node (node (lf 10537312389) (lf 98966247473176) (lf 10537312389) (lf 10537312389)) (lf 11879686309) (lf 13960265924) (lf 679987)) (node (node (lf 120409073885339) (lf 16643981347) (lf 120409073885339) (lf 120409073885339)) (lf 33538661834789) (lf 123709085573265) (lf 3162371))) (node (node (node (lf 9597689991) (lf 3211583) (lf 9597689991) (lf 9597689991)) (node (lf 106113677910169) (lf 15772467302) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665309) (lf 6376087583)) (node (node (lf 927837190414786694) (lf 3285391) (lf 927837190414786694) (lf 927837190414786694)) (lf 127005338427527) (lf 1441187619047604256) (lf 1925227)) (node (node (lf 3691175943) (lf 92369446043676) (lf 3691175943) (lf 3691175943)) (lf 4228243495) (lf 1925339) (lf 8523849851)) (node (node (lf 85835946946058649289785356) (lf 136350717116456) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1499191) (lf 1802436) (lf 3211529))) (node (node (node (lf 22541129293829) (lf 3227975) (lf 22541129293829) (lf 22541129293829)) (lf 8264866511433774596240) (lf 9298023808194401632412) (lf 53332690051153)) (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (lf 101716705222821) (lf 9445602264933595545760) (lf 16980484269)) (node (node (lf 18143619751945) (lf 98966650126366) (lf 18143619751945) (lf 18143619751945)) (lf 35737416622121) (lf 15906480325) (lf 140754468831452)) (node (node (lf 1302559) (lf 12214362166) (lf 1302559) (lf 1302559)) (lf 136902151184567) (lf 8120967257) (lf 3490073)))) (node (node (node (node (lf 873787397950718084) (lf 3424553) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8191210140627843072142) (lf 15033172035) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 4094124083) (lf 53332555702301)) (node (node (lf 6198790635083801870468) (lf 3391835) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 95119098552453) (lf 96114251522628260181950494) (lf 6913040483)) (node (node (lf 99516071190675) (lf 123154966773776) (lf 99516071190675) (lf 99516071190675)) (lf 1925307) (lf 15369543813) (lf 17248690353)) (node (node (lf 1269787) (lf 1597475) (lf 1269787) (lf 1269787)) (lf 11879686289) (lf 14966972559) (lf 141304358772929))) (node (node (node (lf 13221666949) (lf 3424565) (lf 13221666949) (lf 13221666949)) (node (lf 35736342732817) (lf 126458870415456) (lf 35736342732817) (lf 35736342732817)) (lf 35738221977629) (lf 14832738461)) (node (node (lf 25840603766799) (lf 3359079) (lf 25840603766799) (lf 25840603766799)) (lf 56627600613383) (lf 140200551768223) (lf 13208364209916567371846)) (node (node (lf 1237015) (lf 13087473688) (lf 1237015) (lf 1237015)) (lf 12684992677) (lf 13960249480) (lf 2039991)) (node (node (lf 837756402579759250) (lf 17046683683) (lf 837756402579759250) (lf 837756402579759250)) (lf 1387141674136125460) (lf 14027432081) (lf 3252619))) (node (node (node (lf 10134610055) (lf 3375425) (lf 10134610055) (lf 10134610055)) (node (lf 123708011454623) (lf 16643981419) (lf 123708011454623) (lf 123708011454623)) (lf 106115557138589) (lf 140202833862875)) (node (node (lf 44533509398537) (lf 3359091) (lf 44533509398537) (lf 44533509398537)) (lf 8486322021408760414342) (lf 106115691389089) (lf 1007723)) (node (node (lf 87421443301511) (lf 10469531676) (lf 87421443301511) (lf 87421443301511)) (lf 7449468943) (lf 6241787981) (lf 8523833403)) (node (node (lf 121506840682651) (lf 105565196386356) (lf 121506840682651) (lf 121506840682651)) (lf 1396146124410372118) (lf 14765555860) (lf 3293455))) (node (node (node (lf 9740061023700435124228) (lf 3195211) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 319523) (lf 35738356244535) (lf 106389051217826615441096736)) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (lf 828759099802173604) (lf 1597507) (lf 69826438291535)) (node (node (lf 10330573015638421454868) (lf 13087522846) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 26941055115281) (lf 15906480269) (lf 1153060608667254972)) (node (node (lf 86441664369572614550798350) (lf 126456051843126) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 106115288703145) (lf 1549304248956297240) (lf 3244315))))) (node (node (node (node (node (lf 286739) (lf 3490077) (lf 286739) (lf 286739)) (node (lf 88521357582479) (lf 139650191573046) (lf 88521357582479) (lf 88521357582479)) (lf 136901614280857) (lf 8255135771)) (node (node (lf 11342520455) (lf 3178833) (lf 11342520455) (lf 11342520455)) (lf 1351717) (lf 69823350956079) (lf 141302345490653)) (node (node (lf 1220629) (lf 83572547584016) (lf 1220629) (lf 1220629)) (lf 385069) (lf 1614019) (lf 16040911055)) (node (node (lf 88520954929289) (lf 136350046027806) (lf 88520954929289) (lf 88520954929289)) (lf 106114751783081) (lf 6375989319) (lf 1720444884831944766))) (node (node (node (lf 4630585349) (lf 3244331) (lf 4630585349) (lf 4630585349)) (node (lf 35736342749213) (lf 15436636262) (lf 35736342749213) (lf 35736342749213)) (lf 12685107355) (lf 139103322218715)) (node (node (lf 86321394720901) (lf 3408225) (lf 86321394720901) (lf 86321394720901)) (lf 99517413499013) (lf 106115691372703) (lf 13134550210374361710628)) (node (node (lf 86321931657349) (lf 138548129792016) (lf 86321931657349) (lf 86321931657349)) (lf 7315267629) (lf 12027736546106338197510) (lf 140753461969072)) (node (node (lf 10404368998033204142098) (lf 15301640227) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3691421747) (lf 53331750395921) (lf 17249050817))) (node (node (node (lf 1543577607) (lf 3408183) (lf 1543577607) (lf 1543577607)) (node (lf 53330676293657) (lf 139653010145376) (lf 53330676293657) (lf 53330676293657)) (lf 33538661785629) (lf 69825498701915)) (node (node (lf 113809185431687) (lf 3539303) (lf 113809185431687) (lf 113809185431687)) (lf 100617059377319) (lf 9371806279240076607646) (lf 66527500755045)) (node (node (lf 30238247673863) (lf 15771828248) (lf 30238247673863) (lf 30238247673863)) (lf 15906218125) (lf 1679555) (lf 8121024600)) (node (node (lf 1286173) (lf 11274838056) (lf 1286173) (lf 1286173)) (lf 101716973625493) (lf 15101206673) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3522881) (lf 13356032135) (lf 13356032135)) (node (lf 123705863938193) (lf 17047576702) (lf 123705863938193) (lf 123705863938193)) (lf 103915996946589) (lf 140202699612319)) (node (node (lf 114910844690577) (lf 3449251) (lf 114910844690577) (lf 114910844690577)) (lf 10920940888539839889416) (lf 141300197728441) (lf 68726792429613)) (node (node (lf 711652314142883974) (lf 15771861020) (lf 711652314142883974) (lf 711652314142883974)) (lf 11745419407) (lf 7315628109) (lf 1711436586065690684)) (node (node (lf 121508719763613) (lf 126455917625396) (lf 121508719763613) (lf 121508719763613)) (lf 855785096552431766) (lf 5973270551) (lf 3277077)))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 1335429) (lf 1335429)) (node (lf 87421577519247) (lf 125357211287616) (lf 87421577519247) (lf 87421577519247)) (lf 136901614182553) (lf 14967070875)) (node (node (lf 92919001325701) (lf 3408215) (lf 92919001325701) (lf 92919001325701)) (lf 55528894308389) (lf 69823216705567) (lf 141302345474209)) (node (node (lf 15944596496389) (lf 10939924496) (lf 15944596496389) (lf 15944596496389)) (lf 1433773) (lf 1679557) (lf 16040714415)) (node (node (lf 101715094446217) (lf 11275624488) (lf 101715094446217) (lf 101715094446217)) (lf 12953460911) (lf 14027448519) (lf 1153061708313116862))) (node (node (node (lf 9463472261) (lf 3391789) (lf 9463472261) (lf 9463472261)) (node (lf 53328528793625) (lf 16643981379) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026805) (lf 15101305037)) (node (node (lf 112710479126669) (lf 3539297) (lf 112710479126669) (lf 112710479126669)) (lf 8412526037914533249156) (lf 140200686117023) (lf 15839568036)) (node (node (lf 10268876933) (lf 10200834072) (lf 10268876933) (lf 10268876933)) (lf 7315365933) (lf 1035941177349128326) (lf 1007667)) (node (node (lf 102815008792731) (lf 1925155) (lf 102815008792731) (lf 102815008792731)) (lf 3691405331) (lf 1712335) (lf 141303956119745))) (node (node (node (lf 2617434119) (lf 3522871) (lf 2617434119) (lf 2617434119)) (node (lf 106113677910173) (lf 138553766936676) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187765) (lf 69825498701903)) (node (node (lf 113810124955783) (lf 3342701) (lf 113810124955783) (lf 113810124955783)) (lf 127005875314855) (lf 11806208975238779502624) (lf 1621361843598311524)) (node (node (lf 30238650327047) (lf 86871887822876) (lf 30238650327047) (lf 30238650327047)) (lf 4228259887) (lf 1794255) (lf 8121024600)) (node (node (lf 51129505521685) (lf 126455112319016) (lf 51129505521685) (lf 51129505521685)) (lf 101167217803412) (lf 679955) (lf 3547567))) (node (node (node (lf 22541129293831) (lf 3260741) (lf 22541129293831) (lf 22541129293831)) (lf 123708011454617) (lf 7084401006900703232156) (lf 1144037465621381278)) (node (node (lf 7674638256168252850316) (lf 3391869) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 101716168335525) (lf 141300197695665) (lf 15906676941)) (node (node (lf 1253401) (lf 10603487262) (lf 1253401) (lf 1253401)) (lf 16040452239) (lf 15906513101) (lf 141304224653501)) (node (node (lf 8117414157133615939732) (lf 138550545711156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297269) (lf 1540279456575832086) (lf 3408153)))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 1597575) (lf 1597575)) (node (lf 8191075032088930599054) (lf 136352327729216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9150418326558640242840) (lf 53332555816989)) (node (node (lf 10268844169) (lf 3539287) (lf 10268844169) (lf 10268844169)) (lf 88253503491431971867082756) (lf 69823216607263) (lf 9445746397716005126304)) (node (node (lf 10182728842672787832836) (lf 105562780467216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1532079) (lf 1613957) (lf 17248936145)) (node (node (lf 828746454143238280) (lf 12215148598) (lf 828746454143238280) (lf 828746454143238280)) (lf 11879686313) (lf 16040714439) (lf 141304358969569))) (node (node (node (lf 11074117765) (lf 3309875) (lf 11074117765) (lf 11074117765)) (node (lf 18143888220177) (lf 17046683715) (lf 18143888220177) (lf 18143888220177)) (lf 68723570860085) (lf 123709890863261)) (node (node (lf 918828892453707908) (lf 3457381) (lf 918828892453707908) (lf 918828892453707908)) (lf 56628003282983) (lf 105015642808479) (lf 57731273252903)) (node (node (lf 12147990677) (lf 100065759117336) (lf 12147990677) (lf 12147990677)) (lf 12685025453) (lf 114362498449544) (lf 1666398938913718322)) (node (node (lf 102815008776339) (lf 16644333688) (lf 102815008776339) (lf 102815008776339)) (lf 29140480991253) (lf 14027448465) (lf 3187075))) (node (node (node (lf 10134560903) (lf 3277119) (lf 10134560903) (lf 10134560903)) (node (lf 123705863954585) (lf 136354877866086) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021045) (lf 8523604047)) (node (node (lf 927837191354310790) (lf 3309935) (lf 927837191354310790) (lf 927837191354310790)) (lf 127005875298439) (lf 1441187618913386528) (lf 893035)) (node (node (lf 84022336846697872777953286) (lf 98966515908636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7449468967) (lf 1053962173398220994) (lf 8389615707)) (node (node (lf 85837127663781805736280084) (lf 138549740404776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11437260579116744491030) (lf 1802388) (lf 3227913))) (node (node (node (lf 22541666164741) (lf 3293511) (lf 22541666164741) (lf 22541666164741)) (lf 8265006124671624773776) (lf 9298010295745849426076) (lf 53332690051105)) (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (lf 97318121808009) (lf 9445602264933595480224) (lf 139104127590573)) (node (node (lf 48930482233365) (lf 100066161770526) (lf 48930482233365) (lf 48930482233365)) (lf 26941189333009) (lf 13758931085) (lf 140754468831420)) (node (node (lf 34636696870935) (lf 13087719478) (lf 34636696870935) (lf 34636696870935)) (lf 101717107875993) (lf 6510288921) (lf 3522841)))) (node (node (node (node (lf 1089541) (lf 3457321) (lf 1089541) (lf 1089541)) (node (lf 8191210140077751713934) (lf 15033983072) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8254906427) (lf 68725987057693)) (node (node (lf 1155085) (lf 3490139) (lf 1155085) (lf 1155085)) (lf 125905692598437) (lf 106115691405495) (lf 1876069)) (node (node (lf 10268876947) (lf 125353990062096) (lf 10268876947) (lf 10268876947)) (lf 1053944579064430754) (lf 1630279) (lf 140753462198480)) (node (node (lf 17044376608787) (lf 1335363) (lf 17044376608787) (lf 17044376608787)) (lf 12953460905) (lf 16040714383) (lf 17249050873))) (node (node (node (lf 13221798021) (lf 3473717) (lf 13221798021) (lf 13221798021)) (node (lf 53328528777233) (lf 15033262176) (lf 53328528777233) (lf 53328528777233)) (lf 68723839311925) (lf 16980353181)) (node (node (lf 9961593105863934074886) (lf 3408231) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 56628540203047) (lf 9371810785588751548590) (lf 13208364209916567371814)) (node (node (lf 30238247673875) (lf 123155503644696) (lf 30238247673875) (lf 30238247673875)) (lf 11611185293) (lf 647245) (lf 2089191)) (node (node (lf 981871590655615122) (lf 17046986878) (lf 981871590655615122) (lf 981871590655615122)) (lf 1387137825643986964) (lf 15101206733) (lf 3260675))) (node (node (node (lf 11208351879) (lf 3408193) (lf 11208351879) (lf 11208351879)) (node (lf 88521223381137) (lf 16644923512) (lf 88521223381137) (lf 88521223381137)) (lf 139101174472885) (lf 123710025195679)) (node (node (lf 82209907429036952849072140) (lf 3391859) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8486322024707295297670) (lf 106115691323553) (lf 1941739)) (node (node (lf 100615985504407) (lf 13087506460) (lf 100615985504407) (lf 100615985504407)) (lf 11879702695) (lf 7315529805) (lf 8255135803)) (node (node (lf 121506572230805) (lf 12080144436) (lf 121506572230805) (lf 121506572230805)) (lf 1396149973036613654) (lf 6376071251) (lf 3326223))) (node (node (node (lf 84122371432583) (lf 3244363) (lf 84122371432583) (lf 84122371432583)) (lf 417827) (lf 69823350956091) (lf 12986944728738600517664)) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (lf 792726454291169416) (lf 565315) (lf 69826438291503)) (node (node (lf 10330573011789929414664) (lf 123155906297886) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 35737416605713) (lf 1695823) (lf 2089087)) (node (node (lf 86441664369572614550765582) (lf 12214689846) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115288703129) (lf 1794139) (lf 3293467))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 105014166282391) (lf 12885450816) (lf 105014166282391) (lf 105014166282391)) (lf 106115288604825) (lf 104576584825608357357961242)) (node (node (lf 84122371432581) (lf 3211601) (lf 84122371432581) (lf 84122371432581)) (lf 29140078370853) (lf 69823350956063) (lf 123710025212065)) (node (node (lf 15944596496403) (lf 85771570872336) (lf 15944596496403) (lf 15944596496403)) (lf 876591) (lf 1630403) (lf 16040911023)) (node (node (lf 101715631349911) (lf 138549069316126) (lf 101715631349911) (lf 101715631349911)) (lf 97318524493969) (lf 7449731143) (lf 1720444884026638398))) (node (node (node (lf 4630618117) (lf 3260715) (lf 4630618117) (lf 4630618117)) (node (lf 53328528793629) (lf 1925187) (lf 53328528793629) (lf 53328528793629)) (lf 12819325083) (lf 123709890977949)) (node (node (lf 95117487743109) (lf 3440993) (lf 95117487743109) (lf 95117487743109)) (lf 125906229436549) (lf 140200686117047) (lf 13134568224772871192612)) (node (node (lf 99516339658901) (lf 139647641436176) (lf 99516339658901) (lf 99516339658901)) (lf 4094009381) (lf 15503843527) (lf 140753327751344)) (node (node (lf 10404369013426366930962) (lf 15302156388) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 3959857203) (lf 1513262256791076940) (lf 141304224555201))) (node (node (node (lf 2617319431) (lf 3424567) (lf 2617319431) (lf 2617319431)) (node (lf 53330676293649) (lf 126459138850916) (lf 53330676293649) (lf 53330676293649)) (lf 68723570810925) (lf 6510338127)) (node (node (lf 96217938927759) (lf 3178857) (lf 96217938927759) (lf 96217938927759)) (lf 96218610196615) (lf 1581121) (lf 57731273498665)) (node (node (lf 1677910023) (lf 136349643374616) (lf 1677910023) (lf 1677910023)) (lf 8707709976289488437388) (lf 1794253) (lf 991336)) (node (node (lf 33537051025429) (lf 13087604776) (lf 33537051025429) (lf 33537051025429)) (lf 103915996881045) (lf 1712273) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 123708011454621) (lf 138555109113976) (lf 123708011454621) (lf 123708011454621)) (lf 139100905971885) (lf 140202699514015)) (node (node (lf 6493974569610265067656) (lf 3187075) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 10920940892388331929608) (lf 106115557105825) (lf 13429720636300764741676)) (node (node (lf 819742003801809042) (lf 136349911810076) (lf 819742003801809042) (lf 819742003801809042)) (lf 16040452263) (lf 7315496973) (lf 1711436586065559612)) (node (node (lf 121508719730829) (lf 12080472116) (lf 121508719730829) (lf 121508719730829)) (lf 106115288719541) (lf 5570617367) (lf 3211543)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 122606218076303) (lf 126456722931776) (lf 122606218076303) (lf 122606218076303)) (lf 7084382990303170461848) (lf 122060556427418)) (node (node (lf 10268778629) (lf 3424599) (lf 10268778629) (lf 10268778629)) (lf 55528088969221) (lf 34638307647519) (lf 1153045214564942032)) (node (node (lf 29139004497941) (lf 92368640737296) (lf 29139004497941) (lf 29139004497941)) (lf 1417379) (lf 15369609413) (lf 140203773255855)) (node (node (lf 6789122479188201341064) (lf 12080021539) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11879702673) (lf 14966989007) (lf 17249067261))) (node (node (node (lf 10000343173) (lf 3178801) (lf 10000343173) (lf 10000343173)) (node (lf 35736342749201) (lf 16644595832) (lf 35736342749201) (lf 35736342749201)) (lf 35738222026781) (lf 16980386013)) (node (node (lf 112711552966797) (lf 3375461) (lf 112711552966797) (lf 112711552966797)) (lf 8412526040113556504708) (lf 105015911309471) (lf 15369535652)) (node (node (lf 12147957909) (lf 10939990040) (lf 12147957909) (lf 12147957909)) (lf 7315234829) (lf 13356277897) (lf 811091)) (node (node (lf 120407194837147) (lf 1335403) (lf 120407194837147) (lf 120407194837147)) (lf 92484965266054652776169490) (lf 14027448465) (lf 17248821441))) (node (node (node (lf 4764917767) (lf 3359035) (lf 4764917767) (lf 4764917767)) (node (lf 123705863954589) (lf 139653278580836) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187741) (lf 69825498701855)) (node (node (lf 113811198828687) (lf 3211631) (lf 113811198828687) (lf 113811198828687)) (lf 127004935774343) (lf 1441187619047702576) (lf 1621361843598311464)) (node (node (lf 2080563207) (lf 10469269532) (lf 2080563207) (lf 2080563207)) (lf 3288719375) (lf 1925327) (lf 17249018041)) (node (node (lf 51129237020685) (lf 11275165736) (lf 51129237020685) (lf 51129237020685)) (lf 103366241058964) (lf 6107586579) (lf 3383707))) (node (node (node (lf 22541666164743) (lf 3293509) (lf 22541666164743) (lf 22541666164743)) (lf 123708011454609) (lf 9298023808194401697964) (lf 1144036915530023070)) (node (node (lf 7674638256168252850312) (lf 3416479) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 92919941079177) (lf 7121298999747529801888) (lf 15906676909)) (node (node (lf 18143619768341) (lf 10940039198) (lf 18143619768341) (lf 18143619768341)) (lf 8781505959783715618958) (lf 14027432077) (lf 141304224522429)) (node (node (lf 8117414155484147122316) (lf 139650057355316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115288719529) (lf 1540282755513368598) (lf 3424537)))) (node (node (node (node (lf 1335443) (lf 3375401) (lf 1335443) (lf 1335443)) (node (lf 8191210140627843104918) (lf 138551351017536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150449853405433495704) (lf 68725718605853)) (node (node (lf 11342585993) (lf 3293529) (lf 11342585993) (lf 11342585993)) (lf 88255274378863047984037892) (lf 96111964126363120197550110) (lf 1153045214564843680)) (node (node (lf 10182836931262867980292) (lf 9664225296) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1925295) (lf 15369543813) (lf 17248919761)) (node (node (lf 828750302635278472) (lf 12885426211) (lf 828750302635278472) (lf 828750302635278472)) (lf 106114751766673) (lf 13893165199) (lf 17249067233))) (node (node (node (lf 13221601413) (lf 3375413) (lf 13221601413) (lf 13221601413)) (node (lf 35736342732825) (lf 17047249022) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860061) (lf 139103322218653)) (node (node (lf 1171471) (lf 3506533) (lf 1171471) (lf 1171471)) (lf 30239321546759) (lf 140200551833775) (lf 61029808365607)) (node (node (lf 12147925125) (lf 105563317338136) (lf 12147925125) (lf 12147925125)) (lf 11879686285) (lf 13289160840) (lf 2089209)) (node (node (lf 120407194820755) (lf 16912449571) (lf 120407194820755) (lf 120407194820755)) (lf 33538661720085) (lf 15101206733) (lf 3195139))) (node (node (node (lf 11208302727) (lf 3309887) (lf 11208302727) (lf 11208302727)) (node (lf 106113677910161) (lf 138553901154406) (lf 106113677910161) (lf 106113677910161)) (lf 139100906021021) (lf 8523603999)) (node (node (lf 44533509398543) (lf 3342703) (lf 44533509398543) (lf 44533509398543)) (lf 6715398561535624495238) (lf 106115691421857) (lf 909419)) (node (node (lf 87421443301523) (lf 100066027552796) (lf 87421443301523) (lf 87421443301523)) (lf 4228243471) (lf 1679437) (lf 8389615675)) (node (node (lf 85837127663781805736280076) (lf 139649252048936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1396149973036711974) (lf 1605780) (lf 3244301))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 22541666230281) (lf 22541666230281)) (lf 1335331) (lf 9298023808193998979228) (lf 53332555800609)) (node (node (lf 1812111379) (lf 3539325) (lf 1812111379) (lf 1812111379)) (lf 101716168319113) (lf 9445602264933327044768) (lf 9298226494919463764140)) (node (node (lf 10330320810210796666888) (lf 105563719991326) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35737416622097) (lf 15906611405) (lf 140754468700348)) (node (node (lf 86440483642843358226989070) (lf 123157516910646) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 136901614297257) (lf 8120901657) (lf 3162395)))) (node (node (node (node (lf 872488965) (lf 3522857) (lf 872488965) (lf 872488965)) (node (lf 1318945) (lf 15301640259) (lf 1318945) (lf 1318945)) (lf 8254873627) (lf 68725718491165)) (node (node (lf 24740957921293) (lf 3277149) (lf 24740957921293) (lf 24740957921293)) (lf 99517145063557) (lf 106115691405471) (lf 59930430971941)) (node (node (lf 99516339626131) (lf 126453501706256) (lf 99516339626131) (lf 99516339626131)) (lf 1417261) (lf 6912860231) (lf 140753462198448)) (node (node (lf 32437673631771) (lf 1597603) (lf 32437673631771) (lf 32437673631771)) (lf 11879653521) (lf 8781650092566125265038) (lf 141304224751841))) (node (node (node (lf 7231862348606289805445) (lf 3506485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 53330676293661) (lf 15772418144) (lf 53330676293661) (lf 53330676293661)) (lf 35738221912093) (lf 9298167940976811278492)) (node (node (lf 9961593105864873598982) (lf 3424615) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 56628540137479) (lf 9371810785588751548574) (lf 13208337187768711561254)) (node (node (lf 1677910035) (lf 125354526933016) (lf 1677910035) (lf 1677910035)) (lf 15906218149) (lf 745549) (lf 2089143)) (node (node (lf 981886983952629915) (lf 98967321215016) (lf 981886983952629915) (lf 981886983952629915)) (lf 11363464594523139899412) (lf 123709085556881) (lf 3293443))) (node (node (node (lf 13355835527) (lf 3440961) (lf 13355835527) (lf 13355835527)) (node (lf 106113677893785) (lf 16912449643) (lf 106113677893785) (lf 106113677893785)) (lf 106115557073053) (lf 140202833862863)) (node (node (lf 82209907429036952849072136) (lf 3506547) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1384489) (lf 141300197744817) (lf 1958123)) (node (node (lf 100615582834823) (lf 123155772080156) (lf 100615582834823) (lf 100615582834823)) (lf 12819243183) (lf 5436448781) (lf 2072701)) (node (node (lf 103914386186381) (lf 13087703092) (lf 103914386186381) (lf 103914386186381)) (lf 11437260579116744491030) (lf 5973368855) (lf 3457297))) (node (node (node (lf 9731907719) (lf 3260747) (lf 9731907719) (lf 9731907719)) (lf 811043) (lf 35738356211759) (lf 12986944728738600452128)) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (lf 828755251310133384) (lf 581699) (lf 13503516619794991923246)) (node (node (lf 10330573015638421454856) (lf 125354929586206) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 35737416572945) (lf 5436465223) (lf 69826438225983)) (node (node (lf 88521357615255) (lf 15772074038) (lf 88521357615255) (lf 88521357615255)) (lf 136902151184565) (lf 6376104027) (lf 3326235))))) (node (node (node (node (node (lf 1106053) (lf 3359007) (lf 1106053) (lf 1106053)) (node (lf 105014166282383) (lf 13087801408) (lf 105014166282383) (lf 105014166282383)) (lf 136902151184553) (lf 14967087323)) (node (node (lf 92918464454789) (lf 3244369) (lf 92918464454789) (lf 92918464454789)) (lf 55528357437477) (lf 34638576148511) (lf 123710025113761)) (node (node (lf 29138736029715) (lf 86871082516496) (lf 29138736029715) (lf 29138736029715)) (lf 876603) (lf 1613893) (lf 17114718415)) (node (node (lf 88520954912905) (lf 139648580960286) (lf 88520954912905) (lf 88520954912905)) (lf 11879702697) (lf 7449862223) (lf 14093884496544365527102))) (node (node (node (lf 2483200005) (lf 3309867) (lf 2483200005) (lf 2483200005)) (node (lf 18144022437905) (lf 1597547) (lf 18144022437905) (lf 18144022437905)) (lf 104466222637210) (lf 16980353243)) (node (node (lf 112709673787525) (lf 3490145) (lf 112709673787525) (lf 112709673787525)) (lf 6641602578041397330052) (lf 106115691307167) (lf 13134568226422339960868)) (node (node (lf 10537345173) (lf 85772107743256) (lf 10537345173) (lf 10537345173)) (lf 3020201997) (lf 13893165191) (lf 1007715)) (node (node (lf 10404369013426501148690) (lf 15435874339) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3557187603) (lf 1513254010252525584) (lf 17249018081))) (node (node (node (lf 4764803079) (lf 3473719) (lf 4764803079) (lf 4764803079)) (node (lf 88521357631641) (lf 15772450916) (lf 88521357631641) (lf 88521357631641)) (lf 68723570810909) (lf 8523620447)) (node (node (lf 113810124972175) (lf 3178861) (lf 113810124972175) (lf 113810124972175)) (lf 127005338443943) (lf 35738356260913) (lf 66527500754985)) (node (node (lf 3691192343) (lf 138548666662936) (lf 3691192343) (lf 3691192343)) (lf 1433647) (lf 1925325) (lf 991320)) (node (node (lf 51129237069845) (lf 123156577386536) (lf 51129237069845) (lf 51129237069845)) (lf 103366442524836) (lf 15101206673) (lf 3449251))) (node (node (node (lf 1122313) (lf 3178821) (lf 1122313) (lf 1122313)) (node (lf 106113677861009) (lf 139654620758136) (lf 106113677861009) (lf 106113677861009)) (lf 139100905971869) (lf 1144037465621479630)) (node (node (lf 7674566190327676371080) (lf 3219847) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 10920940892388331913224) (lf 141300197728417) (lf 13429788191944845393964)) (node (node (lf 819742003801809030) (lf 138548935098396) (lf 819742003801809030) (lf 819742003801809030)) (lf 12819226767) (lf 14027432133) (lf 14020088513050138345532)) (node (node (lf 6936696433977169445004) (lf 15772057652) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 101717107974313) (lf 1540282755513466950) (lf 3293463)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 122606218043535) (lf 12885778496) (lf 122606218043535) (lf 122606218043535)) (lf 9150449853405433594024) (lf 1810525)) (node (node (lf 11342520453) (lf 3473751) (lf 11342520453) (lf 11342520453)) (lf 55528894341157) (lf 69823216672815) (lf 1013431976714698912)) (node (node (lf 29138736029701) (lf 98965710602256) (lf 29138736029701) (lf 29138736029701)) (lf 1532077) (lf 13758931077) (lf 9372022478413690945710)) (node (node (lf 720660063086346376) (lf 12080930868) (lf 720660063086346376) (lf 720660063086346376)) (lf 106114751766697) (lf 16040730831) (lf 141304359002305))) (node (node (node (lf 11074084997) (lf 3211569) (lf 11074084997) (lf 11074084997)) (node (lf 53328528793617) (lf 16912449603) (lf 53328528793617) (lf 53328528793617)) (lf 68723839311931) (lf 15101304989)) (node (node (lf 918820095555379332) (lf 3391845) (lf 918820095555379332) (lf 918820095555379332)) (lf 1368103) (lf 140200551866551) (lf 1892455)) (node (node (lf 99516339626117) (lf 92369177608216) (lf 99516339626117) (lf 99516339626117)) (lf 90673421238059478307602444) (lf 14027382921) (lf 811059)) (node (node (lf 102814874558611) (lf 1925283) (lf 102814874558611) (lf 102814874558611)) (lf 1482805) (lf 15101206735) (lf 9482770506747171569856))) (node (node (node (lf 4765048839) (lf 3391803) (lf 4765048839) (lf 4765048839)) (node (lf 88521357598865) (lf 15435915366) (lf 88521357598865) (lf 88521357598865)) (lf 139101174472891) (lf 8523604059)) (node (node (lf 927828394321764486) (lf 3244399) (lf 927828394321764486) (lf 927828394321764486)) (lf 100617059360903) (lf 1441187619047702560) (lf 1621361843598295080)) (node (node (lf 3691241495) (lf 10940022812) (lf 3691241495) (lf 3691241495)) (lf 7449485359) (lf 1794243) (lf 17181909176)) (node (node (lf 51131384569877) (lf 15771959336) (lf 51131384569877) (lf 51131384569877)) (lf 846777897163456660) (lf 14832672917) (lf 3178761))) (node (node (node (lf 13745036271621) (lf 3342661) (lf 13745036271621) (lf 13745036271621)) (lf 7084274890716363292816) (lf 9298023808194401697948) (lf 1843297)) (node (node (lf 7674638256168252833928) (lf 3441021) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101716168335497) (lf 9445602264933595545776) (lf 16980484301)) (node (node (lf 13745439023113) (lf 92369580261406) (lf 13745439023113) (lf 13745439023113)) (lf 1450033) (lf 14832738501) (lf 139104127525053)) (node (node (lf 8117414157133615890572) (lf 105565330604086) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115288719513) (lf 1540282755110715414) (lf 3473689)))) (node (node (node (node (lf 1597587) (lf 3408169) (lf 1597587) (lf 1597587)) (node (lf 8191210140627843104910) (lf 139650862661696) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4228358203) (lf 68725987057741)) (node (node (lf 11342651529) (lf 3359067) (lf 11342651529) (lf 11342651529)) (lf 99517413531813) (lf 96114251527134608856825886) (lf 1153045214430625952)) (node (node (lf 86321931657363) (lf 13087408144) (lf 86321931657363) (lf 86321931657363)) (lf 1532067) (lf 15369609413) (lf 17248919729)) (node (node (lf 828750302635262088) (lf 12886237248) (lf 828750302635262088) (lf 828750302635262088)) (lf 12953460909) (lf 16040845519) (lf 17249067201))) (node (node (node (lf 11074183301) (lf 3391797) (lf 11074183301) (lf 11074183301)) (node (lf 53328528777241) (lf 125359358771296) (lf 53328528777241) (lf 53328528777241)) (lf 35738221977645) (lf 16980353229)) (node (node (lf 17043571204103) (lf 3539301) (lf 17043571204103) (lf 17043571204103)) (lf 56628540153895) (lf 140200551833759) (lf 61029808136231)) (node (node (lf 6641530511650192507012) (lf 10201096216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 15906250925) (lf 13960265864) (lf 2040039)) (node (node (lf 120409073901723) (lf 16912769148) (lf 120409073901723) (lf 120409073901723)) (lf 1387141674136125476) (lf 1712333) (lf 3227907))) (node (node (node (lf 13355786375) (lf 3350935) (lf 13355786375) (lf 13355786375)) (node (lf 123705863954577) (lf 139653412798566) (lf 123705863954577) (lf 123705863954577)) (lf 106115557138605) (lf 69825364353055)) (node (node (lf 44532435656713) (lf 3482023) (lf 44532435656713) (lf 44532435656713)) (lf 8486285992611741450374) (lf 106115691389105) (lf 876643)) (node (node (lf 100615582834835) (lf 105563585773596) (lf 100615582834835) (lf 100615582834835)) (lf 7449600047) (lf 5436448837) (lf 8523833435)) (node (node (lf 85837127663781805736230924) (lf 100067638165556) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1396149973036711958) (lf 14765555860) (lf 3244303))) (node (node (node (lf 9739988966106397196292) (lf 3162443) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 303139) (lf 1564735) (lf 12986944728738600517712)) (node (node (lf 5570207763) (lf 3359103) (lf 5570207763) (lf 5570207763)) (lf 101716705222793) (lf 9445602263833815416992) (lf 1957999)) (node (node (lf 84628054144109948558278664) (lf 10603749406) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 35737416605737) (lf 14832738445) (lf 139104060407996)) (node (node (lf 86441664369572614550798358) (lf 125356540198966) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614297241) (lf 66526963769369) (lf 3195163)))) (node (node (node (node (lf 1409359877) (lf 3162411) (lf 1409359877) (lf 1409359877)) (node (lf 18144022470681) (lf 15302418532) (lf 18144022470681) (lf 18144022470681)) (lf 94905178124558541550665754) (lf 12839492372788972978204)) (node (node (lf 42333143965709) (lf 3318163) (lf 42333143965709) (lf 42333143965709)) (lf 125906229469349) (lf 140200686117051) (lf 13134568226422340206660)) (node (node (lf 10537312403) (lf 15771762704) (lf 10537312403) (lf 10537312403)) (lf 3288703013) (lf 5302181895) (lf 130857723101360)) (node (node (lf 50029859676187) (lf 15033172003) (lf 50029859676187) (lf 50029859676187)) (lf 12953460881) (lf 1712209) (lf 141304224751809))) (node (node (node (lf 1105927) (lf 3522869) (lf 1105927) (lf 1105927)) (node (lf 35736342700049) (lf 136354475212896) (lf 35736342700049) (lf 35736342700049)) (lf 68723839311917) (lf 1826911)) (node (node (lf 87420906365063) (lf 3457383) (lf 87420906365063) (lf 87420906365063)) (lf 88858040197222780681601030) (lf 9371810785588751483038) (lf 13208364209366475784230)) (node (node (lf 30238650343447) (lf 126454038577176) (lf 30238650343447) (lf 30238650343447)) (lf 12684992653) (lf 12175328519692063703106) (lf 1892535)) (node (node (lf 981886983818403986) (lf 100066832859176) (lf 981886983818403986) (lf 981886983818403986)) (lf 1387141674136010772) (lf 14027432081) (lf 3318163))) (node (node (node (lf 11208417415) (lf 3473729) (lf 11208417415) (lf 11208417415)) (node (lf 123705863938201) (lf 16913358972) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472877) (lf 123710025097375)) (node (node (lf 82209907429036952849055752) (lf 3539315) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 26940786663461) (lf 106115557171377) (lf 1941613)) (node (node (lf 100615985488019) (lf 125354795368476) (lf 100615985488019) (lf 100615985488019)) (lf 16040468655) (lf 7315497029) (lf 68726792364093)) (node (node (lf 121508719730843) (lf 123157382692916) (lf 121508719730843) (lf 121508719730843)) (lf 12416639127) (lf 6376071239) (lf 3522833))) (node (node (node (lf 92919001325703) (lf 3293515) (lf 92919001325703) (lf 92919001325703)) (lf 1351843) (lf 35738356211743) (lf 12986944728738332016672)) (node (node (lf 10403111059) (lf 3506559) (lf 10403111059) (lf 10403111059)) (lf 828759099802173576) (lf 680003) (lf 13503584176538449985582)) (node (node (lf 10330573015638421438472) (lf 126454441230366) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11215841098488869093392) (lf 6376005711) (lf 1720444884832075870)) (node (node (lf 105014166282395) (lf 136351656640566) (lf 105014166282395) (lf 105014166282395)) (lf 101716973658265) (lf 6241869907) (lf 3391773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x88c535c47f099d 0x29be2f88a0894db 0x29c628e86450bcd 0x22963f688e31149) (w 0x118c1e74a738cf6 0x1e0a151c12f0546 0x29de2488a758ea2 0x29e624f84a90635)) (q (w 0x1a5a53dc7290f05 0x23b44574a7d8f32 0x1f3444485ec915f 0x17b253fc17d0fd2) (w 0xf22540c6490be6 0x2222541c45907f6 0x23e44204a8591f2 0xf5c544c7e9150f))) (q (q (w 0x29da545c3a302f2 0x23b44754a8d8c9a 0x1d84548c8a3151f 0x1b8430b8a938cf6) (w 0x123c15883d4952b 0x203441182950612 0x1ec43db87b30f72 0x30c0744a97800a)) (q (w 0x1fa254cc5530166 0x2a762f48a9b950a 0x2a7e3c1872b07ad 0x1f1c3e488fd1092) (w 0x154a550c88d1122 0x17a2551c65f0cb6 0xe8c1eb4aa58e62 0x23e447b4aa7829e)))) (q (q (q (w 0x1e0c555c8e91553 0x2ab63a886550eca 0x4d4557c5130ba9 0x2ace08683b89563) (w 0x2a0255ac7310872 0x102c4e04a818282 0x9644c24ab79426 0x65255cca41142a)) (q (w 0x129c18d4abb84a6 0x9440ca4abd893a 0x2b0634c86b8957f 0x228c3ffc8ed0ffd) (w 0x2b163c787749587 0x284a563c12d0ba5 0x2b2651f898304b2 0x200641c88e31001))) (q (q (w 0x2ada565c8ed10b5 0x239c43c4acd8812 0x2b3420289d0959f 0x9444bd4ab7956e) (w 0x10140ca8acd84d6 0x2b4e2e0868c95a3 0x228256ac45b1589 0x2b6647b8ad791f2)) (q (w 0x23663e688d90e65 0x274256dc7990d21 0x20e256ec3ff0806 0x2b44504483991c6) (w 0x94c4ba4ad1938e 0x2b460ca8ad104d6 0x223e45f88d7111d 0x1aa256fca871069))))) (q (q (q (q (w 0x2b8e2888ae18dd2 0x179c56bcad71111 0x229e45488a695cb 0x2b2c41b4ae790c2) (w 0x180c20e81a695d3 0x180e451867c883b 0x24bc49a84071289 0x1ca43bf4aeb956e)) (q (w 0x2bbe28585d095db 0x2b744de840b13d1 0x2bc6240878295bb 0x2162579c4010e9d) (w 0x1b0c51b4af591f2 0x2be62e0853695ef 0x252a3fbc8e70fed 0x1f940a94afb84ba))) (q (q (w 0x2bf654388588fcb 0x132c42e8839077d 0x2c06096895295ff 0x17621c7c38f0635) (w 0x91c1094b038a16 0x2c1e42083d4960b 0xeea584c5c10d2d 0x1dfc24c4b0b8746)) (q (w 0x26f2586c72b074a 0x4b44f44b0f825a 0x1efe3df87e69623 0x27b23f3c7c91005) (w 0x227c43f4803825a 0x2c4e184853f104e 0x13ba58ac1210791 0x116c3ba4b178736)))) (q (q (q (w 0x94425584f49633 0xc243e188289637 0x2c7603182fc9053 0xf8a58fca7b0bcd) (w 0x1cbc3514b218592 0x2c9623387749647 0x2c02593c247031d 0x18ec2e94b01824e)) (q (w 0x2cae123896e9653 0x2cb64de83f313ad 0x2cb41ff83e9137d 0x14d42b38536965b) (w 0x2cc6198831a965f 0x62599c8ed106d 0x27fa516c9b3145a 0x20f259ac3f30816))) (q (q (w 0xb0c1f14b379152 0x12be257831a9673 0x134459dcaf511ed 0x2cfe57484d2967b) (w 0x2d064ef826b13b1 0x2d0e12f824712f5 0x2d1613f828105f9 0x1a425a3c6df0ef1)) (q (w 0x63a5a4c2530c5a 0xcdc18d4b4b84be 0x2d3e47c88b8969b 0x1d5c3c14b51915a) (w 0x2d465a886bc96a7 0x2bfa5aac0fd0421 0x209c1844aff8872 0x94c3308694904f)))))) (q (q (q (q (q (w 0x271c2058a3e96af 0x2d6e16682fe96b3 0x1c6a5aec5930e1d 0x15bc2a945718ae2) (w 0x1a5434b85910c0e 0x1bc41c9872496bf 0x2d8e53d85e896c3 0x2d9612e8125032d)) (q (w 0x25e64b689790031 0x625b3c61b03ad 0xbfa5b4c15d02ae 0x2da45014b6b8736) (w 0x2bf42674b69946a 0x1f3442083d896db 0x23ba5b8c83516df 0x238c4774b739072))) (q (q (w 0x2dde5b9876496eb 0x186c3b24b79877e 0x2df631c8b0296f7 0x134a5bfc093031d) (w 0x6525c0c36f043a 0x183c3b24b838126 0x29b457e83d2970b 0x2a1c47443d388fe)) (q (w 0x1d44240876507aa 0x24c41f58932970f 0xfdc20189d69713 0x12041ea4b899712) (w 0x2e3642c84ce9717 0x2e3e2408b6d07a9 0x133c565cacb11d5 0x20dc47688169723)))) (q (q (q (w 0x2e5609181969727 0x2e5e40c88e310b9 0x224a5ccc60b0ccd 0x2e6e42585ef0f96) (w 0x23d25cec5110d59 0x14e25cfc7650f96 0xeda5d0c50b0b6e 0x111c30d8b7796ee)) (q (w 0x2e9610d89289747 0x23325d3c2311251 0x2b3e37e853f159e 0x1f2447e8891163d) (w 0xf5442288490f8e 0x22323e3c4810c8e 0x223647e87c991c6 0x1cac3988af10bce))) (q (q (w 0x21123e3c6470f8e 0xf54422c8fd11c6 0x23843db4b1f8f06 0xc6a5d4c0051046) (w 0x238c40c4bab88ca 0x114e2298baa9033 0x2eae3e288eb0ec9 0xeda5d6ca910ec9)) (q (w 0x1c9c3504baf8746 0x2ece32385e69763 0xc6a5dac3a307a9 0x1a8a22ac45508d2) (w 0x2b643c144698516 0x1214326867f176f 0x84c21284ba9773 0x1f0c3e04bbb8432))))) (q (q (q (q (w 0x1f0e45488908f83 0x4741e448919092 0x2efe14582e0977b 0x2c7a5e0c4811769) (w 0x92c4944bc38902 0x2f1e3a88764978b 0x1a025e4c491163d 0x126c2784bcb9522)) (q (w 0x2f3e4748764979b 0x1d92572cae50cf5 0x2ba42674bd19722 0x19ea5eac3b917a7) (w 0xcdc38d4bad975a 0x2b5c33d4bd78e46 0x1c6c5eb86f497b3 0x2f76565876297b7))) (q (q (w 0xf625efc43b09a6 0xe8c2f68be19122 0x1f2c3f94be3828e 0x13d422e8abc8fe7) (w 0x125f2c24b09ee 0x2c1a3dbc7b90f6e 0x15ac37a47b98f9a 0x852583c71d0e46)) (q (w 0x1d40be4be78356 0x2fae36f871e97d3 0x212a40ec7cb1039 0x2fb61ea884b8f96) (w 0xc223e5c7cb107d 0x1b7c3b0483f9752 0x208e41183089753 0x1a7a5f7c72f07a9)))) (q (q (q (w 0x21ec29f4bf18e4e 0x2fce225831a90f7 0x2fd623184510635 0x29a25fbc79114c5) (w 0x2fee3c88bf98f36 0x2ff633181ad0c19 0x2ffe41b88ed0fd5 0xf22600c8af102d)) (q (w 0x1cac5784c038672 0x210447b8b8b180b 0x90c33f88a10f9a 0x5fc45286808f9b) (w 0x301e09f83da9083 0x3026121823712ad 0x12605c72b0f05 0x8523d8c7b30f62))) (q (q (w 0x124460347b38352 0x206e46b881a981b 0x8dc33d4c0f8fde 0x2f865f085ea9823) (w 0x133a609c1470746 0x50c0be4c158882 0x1fb647187ec982f 0x306e0bc8c1990ba)) (q (w 0x2eca60ec47f07b5 0x25ca60fc64717b2 0x2bd44444c218282 0x2bd61d183d89113) (w 0x40c611c60f0ba5 0x309e28c86ac984b 0x17aa614c4911559 0x30640be4c2b8e62))))))) (q (q (q (q (q (q (w 0x2e7c4314c1989a6 0x1d442408bd0973f 0x30be087817e985b 0x3aa618c1a903d5) (w 0x1cac3b24c338152 0x23ac61bc3b9186b 0x1fd23e2c7c5106e 0xdbc5f547f591ca)) (q (w 0x1fc459b83b8906f 0x17b456b867e91d7 0x30e61cc80ea966f 0x86261dc7a91429) (w 0x191c4ea4c3d8272 0x31060d48100987f 0x20f461b4c43823e 0x2140734c3791e6))) (q (q (w 0x311e47c8814988b 0x1c8a624c09101d9 0x6b40f54c4b8f36 0x313e205874e989b) (w 0xeda628c7a9142d 0x8945d64bd397a6 0x28c6224c53888e 0x11b6211846c988b)) (q (w 0x34262ac1e90666 0x25c0cb4c5786c6 0x316e1be84d298b3 0x2fca62ec44712ad) (w 0xce42384bf388ae 0x31261ce8c4898bf 0x11be237830f08e9 0xf6a23acadf0771)))) (q (q (q (w 0x318e2688c6195fa 0x1762632c7a71485 0x18bc4b44c678a0e 0x31ae40e82e098d3) (w 0x134a60dcc1b09a5 0x22b2636c441046a 0x12143c14c6f91f2 0x1cbc3504c718caa)) (q (w 0x1c7263ac3bb18e7 0x3b22b5c7230ad6 0x67c5894c77818a 0x31bc47b4c79833a) (w 0x31be47188fc91ef 0x12fe185830f097d 0x58e004800702c5 0x1d8c5bacb751161))) (q (q (w 0x113422e831a98f7 0xc3c15483c698fb 0x320619d81ee98ff 0x320e37c86fb1625) (w 0x652642c72d0d79 0xbc1e54c8780aa 0x29da644c129032e 0x1cc42f74a778caa)) (q (w 0x32361c584f49917 0x13d427b84a118f9 0xc6c63e8bcc991f 0x2f3664783970716) (w 0x18c4647c5b50d2d 0x22c647188b09923 0x22f2649c6df0ee5 0x2a8c4b84c6f98de))))) (q (q (q (q (w 0x2af2551c9dd13ce 0x325627884f7072e 0x1a5245fc8d7117d 0x311c45c4c978b5e) (w 0x2e560468b949173 0x66c05b80b9107d 0x8840fb81fb033a 0x22ce46b88b2816f)) (q (w 0x311e0ca802d0321 0x1d3a64cc60f0bb1 0x108462f4c9b8f4e 0x2af262fc3cb0792) (w 0x327627884f7072a 0x126c25083970635 0x17aa64fc4f109ee 0x146c35e4c85990a))) (q (q (w 0x328e24d831a9943 0x1a8a652c1ab084d 0x6ac0f54ca78a0e 0x32ae37487729953) (w 0x1752598c35d1661 0x23ec3c04cad825a 0x32c62e08722995f 0x12659c5790165)) (q (w 0x27463c47c18f82 0x32d611081d303ae 0x2fca65bc38b17e5 0x32e627b84f50942) (w 0x3b265dc0c50431 0x12145564cbd817e 0x12be25a84ae997f 0xf2a25ac31308e1)))) (q (q (q (w 0x1a6435d4cc1854a 0x300e60183ca9987 0x3316004800702d1 0x331e47f87c30bdd) (w 0x218a664c68b032d 0xcc0f7486390ca 0x3336063859c9997 0xf2c2ea85110551)) (q (w 0x59c0078164999f 0x96455e84f482cb 0x22f647188bc82cf 0x9fc471c12d0795) (w 0x334e31685d299a3 0x1436375850d0d51 0x1bae22f844f0635 0x3356185831308e5))) (q (q (w 0x202a66bc0310ba9 0x56c0c8480b90ca 0x336e2948af899b3 0x255266ec75118e1) (w 0x258266fca010882 0x2b1a670ca550882 0x121459e4ce38c5a 0x53c5004b3d99ba)) (q (w 0x32dc64f4ce5930a 0xe5c27b4cb79972 0x195453a4cb988ae 0x315e02d8c5699cf) (w 0x1c3a16cc28105b1 0x1414295470f8dba 0xb5614082d48a57 0xb5a16dc28105b5)))))) (q (q (q (q (q (w 0x1b6c37a42d78502 0xaa613f82a88deb 0xaaa153c27f054d 0x9fc15642ab84fe) (w 0x2d7636e8b5c855b 0x2a0a598c27f1661 0x1b4c3734a83824a 0x1b9636986e48dcf)) (q (w 0xb0215fc279057d 0x9ec1d642c184f2 0x148e27e8522875b 0x1bfa149c2770525) (w 0x13ec28446ff8daa 0x1bf636a86fc8a13 0x2d9214ac2770529 0x20c5ad4b6587f6))) (q (q (w 0x2da64dd8b6896b7 0x3072622c25b1889 0x140c5af4ce9829e 0x31fe18b8c7e96bf) (w 0x314a64ec2551939 0x1b546414c538c36 0x2a660098a989907 0x2a5a586c3a31619)) (q (w 0x1ef40024a9784ee 0x1ed63da80048f7b 0xc22002c7bb0009 0x208418447bb903e) (w 0xc264128308903f 0xeb2197c82b065d 0x213420f43ad9066 0x107e427841e9043)))) (q (q (q (w 0x14fa412c8770a7d 0x21f429f482b90f2 0x213643f853e9067 0x181229fc8810a7d) (w 0x2264302484f912e 0x181644d860490ef 0x1cca43cc8db0e65 0x2374399487d91be)) (q (w 0x201e47c88068e67 0x213a410c8f91041 0x23b4197484f91f2 0x107e476841e865f) (w 0x21e243bc8ed10ed 0x235c3ee487991da 0x1fc645487f08fbb 0x1812404c8a91011))) (q (q (w 0x219440246059152 0x1f7e43287de900b 0x20923ddc8e50f75 0x239c3da482591ca) (w 0x207e473881e8f6b 0x1f4a415c8e71055 0x238440747d391c2 0x21964708868901f)) (q (w 0x21aa434c8e110e1 0x2344002486b91a2 0xc264688308800b 0x1f62419c8d11065) (w 0x227c3fd47d9913e 0x21b644f886c8ff7 0x2252438c89f10e5 0x227c3de4873913e))))) (q (q (q (q (w 0x213644f884c8f7b 0x1ff23edc8570fb5 0x215c41847fd90ae 0x215e51480189063) (w 0x622a4c5490031 0x266400c45038a06 0x2206513801890ff 0x6227cc4f90031)) (q (w 0x150c00c45058a0a 0x153e2a780188a87 0x6244ac9c50031 0x281c00c4897943e) (w 0x226e51880189133 0x6244fca350031 0x288c00c48a993e6 0x235e49c801891a3))) (q (q (w 0x6246dca1b0031 0x245c00c48dd93ba 0x664ad801891bf 0x154a00bc0170aa5) (w 0x342a948e1933a 0x4e0098552801b 0x215a2a9c9af11c1 0x9d443f4857935e)) (q (w 0x22064d6888090ff 0x225227cc99b09f1 0x269444b48959316 0x22664cb8898912f) (w 0x227a44dc9b71135 0x264c454489f9376 0x23464d488d09153 0x236a46bc92d11ad)))) (q (q (q (w 0x263c46e48db9342 0x237e48588de91bb 0x2ee200cc94f0031 0x1c54c48e18462) (w 0x239e1458c7491cb 0x11fc5538afd0995 0x1a9e14586a691db 0x23e61458b23076d)) (q (w 0x259a485c08119b5 0x20fa48bc4390876 0xa2449cc3a7074a 0x14e24adc3bf0772) (w 0xaa24ccc5c10a22 0x26761e58c03005e 0x23e659988af11f1 0x3400980171459))) (q (q (w 0x145429c49ad94b6 0x55c28149c58b82 0x55c51649dd82ba 0x53c1eb49f382ba) (w 0x25c4cc4a0788fe 0x240442583d69437 0xe8c2488a77143f 0xa7c1e54a23829e)) (q (w 0x196432e8012944f 0x28c61a087749453 0x2d6c17e83310559 0x12445534a35859a) (w 0x2c8e28385d49533 0x2ee608d812b1129 0x1b4c191855f1625 0x1c7263ac6a10d46)))))))) (q (q (q (q (q (q (q (w 0x11fc5014ceb8e02 0xe8c5034ced890a 0x2774282853499df 0xf2a678c15702ba) (w 0x11044a94cf3853a 0x16bc3464cf58876 0x1a7a67cc65d19ef 0x10e44764cfb8a0e)) (q (w 0xe8c23a8aa691db 0x225267fc47f19fb 0x13d2680c15d02ae 0x2cfc1db4d038952) (w 0xe241ca8ca29a0b 0x13d2651c4f709e2 0x1bdc3c04d078942 0x342e01b83c69a13))) (q (q (w 0x1c9c3b04c7f98fe 0x34364578a8f0d42 0x343e15982b9107d 0xc6a63fcc7f0791) (w 0x1eda1c4c3950712 0x190c5a943958276 0x3446085817e96a7 0xb82689c2b71985)) (q (w 0xf5a68ac27904ee 0x4ee09d8d178756 0xf1a321c6430cf5 0x143f14d1987ca) (w 0x190e3098642800b 0x18ec68dc1330ba5 0x347e15b86bc9a3b 0x4d427c4d218d32)))) (q (q (q (w 0x149c2994d238242 0x349e31b8aee9a4b 0x2262694c1050f79 0x34ae0068013002e) (w 0xf62696c72b07a9 0x4c44f4d2f856a 0x3ba698ca63001a 0x32f2699c0a30112)) (q (w 0x12ac2794cbd80fa 0x34de2d680ee9a6b 0xe5269cc48b0f05 0x4fc1eb41438286) (w 0x34ee40581f6872b 0x2aa454f4d3d9202 0x34fe45588a11096 0x1b4c36c876314b9))) (q (q (w 0x125c18488529a83 0x40c2e94d43882e 0x351e36c87609a8b 0x10d46a4c7550ec9) (w 0x352e2898538886b 0x35366998cbd1459 0x353e1a5834f0f01 0x35461a5834f0f09)) (q (w 0x1b9a6a9c78f0ee5 0x35563698825118e 0x20b269ac7971a69 0x220a6abc3810f76) (w 0x1b9a412c5a7104a 0x1f0443748838646 0x13ec0148d598a12 0x35761f283c89ab7))))) (q (q (q (q (w 0x14fa6afc6d70d41 0xd2c1ea48319062 0x351e3698d469ac3 0x358e13c827705c5) (w 0x35226b2c3210ed1 0x95469a4d49885e 0x1600281149acf 0x1af208ac24b1a69)) (q (w 0xd246614d69809a 0x161c35c4349869e 0x116c6ae4d6b8b06 0x35a60258d689adb) (w 0x1c8a6b7c5570a11 0x1a6434f4d718e02 0xf9422d83c69ae7 0x35de3788abc9aeb))) (q (q (w 0x1b4c44188291195 0x1b6436a877e9107 0x11ec3ac87829af3 0x35f6380878a9af7) (w 0x192c33f85810efd 0x357e3698d5e9aff 0x140a5f8cbf10ec5 0x1b460b4d818076)) (q (w 0x360e01382e2982f 0x3400b8013112d 0x35961918d649b0b 0xb9a6c3c1351135) (w 0x35fa6c4c17f181e 0x9fc6c04d8b8e4e 0x34ae5088d2a9b03 0x1e026c6c39f1221)))) (q (q (q (w 0x4fc1ec4d8f8eb2 0x17542b7863c9b23 0x119437887728adf 0x31c2d980ea9b27) (w 0x365e03e85329b2b 0x1b926ccc78d0ee9 0x1bf26cdc84d1192 0x35dc3924d9d91aa)) (q (w 0xddc4134d7789e6 0x1b243a54d9f86e2 0x368e3c68d929b43 0x13ba6d2c4a109dd) (w 0x35326d3c3e50946 0x214c24c4d4d8492 0x13445cb82e48933 0x4846018cce90a7))) (q (q (w 0x35ec5894da99562 0x36ae42e84ce9af7 0x2aa43c24dad8fda 0x134459d87849b5f) (w 0x344c63787849b63 0x36d640481fa9b67 0x17146dbc07d0a6d 0x2aa460283d69b73)) (q (w 0x134442c8c05950e 0x36f645c82e49b77 0x1a8c600cc0105c5 0x35726dfc699056e) (w 0x1e0a6e0c4590266 0x2dd434f4dc39552 0x2dd637085570ec2 0x37161cf825509e5)))))) (q (q (q (q (q (w 0xe7c2e282551aed 0x161435e4d778f46 0xadc34c86c51a26 0x372628585d49b8f) (w 0x372e39186f70efd 0x80e077820301d1 0x26b26e6c6f70f0d 0x2a326e7c5ab0b6e)) (q (w 0x2d3c6504dd1908a 0x18f412480e69943 0x374e2a580c70b66 0x2eb25c8cb91178d) (w 0x212c4614dd58ea2 0x2f426ecc3d51baf 0x133a5e8c61b0882 0x2a241ed4bdd97ba))) (q (q (w 0xea458f4a8982fa 0x1ee440a4ddb8eb2 0x298c00b8d309bbb 0x36be6d788a09a63) (w 0x19ea6efc9010f09 0x36f435e4ae795ce 0x36f63628699056e 0x21246f0c7f102e9)) (q (w 0xb94607817c9bc7 0x37962d18680981f 0xc6a6f3c61b0cf5 0xf1a6f4c3970716) (w 0x364c53c4deb84fe 0x5fc452867e9b27 0x37be45186789bdb 0x37c609981350031)))) (q (q (q (w 0xf5a6f9c38d01d5 0x1cac6fac859150e 0x11045e884cf1bef 0x37ee09085049bf3) (w 0x134a287c50f0a71 0x4846f84dfd9596 0x30162408c049be3 0x14da6ffc0890a6d)) (q (w 0xc42984e018b8a 0x12046dd4e038a6e 0x381615b8c629b77 0x214a703c1210ba9) (w 0x342c1e44e09856e 0x382e2148c929a17 0x2b6633d8ad90efd 0x1dfa706c59f0cf9))) (q (q (w 0xcc40724e0f8ea2 0x384e3838bda9c23 0x385637786370ee1 0x385e1c680c501d5) (w 0x38660998bf50791 0x1d3c3ba83c10ba5 0x38761a484d09c37 0xf5a70fc6e10d3d)) (q (w 0x19fa710c13f08fe 0x37dc5e84d6b9ad6 0x37de09f847f14da 0x388e23e82bb07a9) (w 0x50c712c2bd07b1 0x50e41388230f7a 0x389e2c0857d0d71 0x233437f4d6b9ad6))))) (q (q (q (q (w 0x3b401580ea9c53 0x38b61bd84d29c57 0xa4a717c2af05fd 0x4fc60e4e318652) (w 0x38ce21d8762983b 0x1d3a71ac5110551 0xac0594e378f52 0x3ba015c0eb01da)) (q (w 0x197c64b4e398166 0x38f643c88fa9c77 0x12f625e83130981 0x2252260c5910a55) (w 0x1dc271fc15502b2 0x18b42ec4e418f42 0x391637487709c87 0x113c3758de91a0d))) (q (q (w 0x108c0df4c9f993e 0x2e162148b849a0f 0x17a2548ca910cf9 0x2b5c2f44e478e52) (w 0x1d446294ad78cf6 0xb3c1f14e498c9a 0x1d445d588fa9c97 0x186c2238a751757)) (q (w 0x393e3d18c9e9c9b 0x842728c085032d 0x2146804e53818a 0x395e3c8874e9cab) (w 0x5540ac80851129 0x396e0ac81949cb3 0x13c272ec07b049e 0x65a72fccb914f2)))) (q (q (q (w 0x2b5a730c19100a6 0x39965d68e638e52 0x2c6a71ac5131c69 0x2f2c3b44b1b8f2e) (w 0x399e60182a89797 0x2a40774e698796 0x39b654285e89cd7 0x39be0af81611129)) (q (w 0x39b2738ce350bb1 0x19fc47088a10e52 0x11341c48be491c3 0x118431d8ac48713) (w 0x2ede5db867a889b 0x39b62f6888f0d71 0x3272447c88f0d79 0x14442e843898712))) (q (q (w 0xf8c1ad82d69ce7 0x39de2e087249ceb 0x2b5a73ccc6f0f01 0x18443208e7b8b92) (w 0x39fe6b284d29cfb 0x170434a4e81887e 0x9e413d83d49d07 0x3a1e0a385ea9d0b)) (q (w 0x1a42744c5130ba1 0x8dc3404e8b8f56 0x3a3e08681789d1b 0x17ba748c24302f1) (w 0x3f427c4e939542 0x182474485d31d2b 0x191c2408aa09d2f 0x337432a8cc69d33))))))) (q (q (q (q (q (q (w 0x331e27f84fd029e 0x3a5274dc7090f15 0x3a762e98e958256 0x3a7e304860b0d21) (w 0x1d12750c5f50e8d 0x144c2ec4ea38d86 0x1e845694ea58262 0x3aa6304860b1d4f)) (q (w 0x1d4424088d91719 0x1a3410e87951466 0xe8c28084ff0d1e 0x3aae2e08b8d8876) (w 0x13e22fbc5f70e8d 0x17c43a34ead8a26 0x3ac636486a29d5f 0xa0c15289c3143a))) (q (q (w 0x13e41e483cd07fe 0x63a759c50109f6 0x34ec4494eb5810a 0x3ad60918eb49a77) (w 0xe8c21d88d9179d 0x28625e7c50109fe 0x94c0dd4eb79d5e 0x16a43474eb984be)) (q (w 0x13f469d85ee9d77 0x25c2074d3b89fe 0x1e2a75ec18f0322 0x109475fc7070cba) (w 0x3b060dd81bd002e 0x3b0e00b800d09f1 0x28942b48ec58b5e 0x18ac3178ec09d8f)))) (q (q (q (w 0x3b06512879516ae 0x2eec075830b0165 0x2407f8017018e 0x246838eb28013) (w 0x133453a836f0c7e 0x24544318aa91162 0x23d447488ef12ee 0x874111823913b6)) (q (w 0x11045c88bcf0eca 0x18bc51789590ea2 0x183c512862d0c56 0x3b1c7608a330902) (w 0x281474b8eb71d3a 0x11045e3400993e2 0x2674a80089777 0xf242118459037d))) (q (q (w 0x642683c3fb1d2a 0x108c74ec1bd04a2 0x341c07f83c91506 0x65a541ce9507f6) (w 0x9440dd4d07811a 0xa2c7584eb384ba 0x1752758c50109f6 0xcf41534ec18a22)) (q (w 0x2e74354808d1d8f 0x1b2450e85111332 0x3fc7594ec99386 0x64a765c193032e) (w 0x25c7654ecd812e 0x6a44ac4ecb880a 0x140427e8d1e9d9f 0x28647658ec89da3))))) (q (q (q (q (w 0x3a5454187470be2 0x16ec7624a838e8a 0x2474b8a829d8b 0x2a0e36487448013) (w 0x38d42ea4ecb9386 0x3b5636187489da7 0x2476bcea1126d 0x1c1c332878a8013)) (q (w 0x3b6e31d87769db3 0x3b7607e813109f1 0x1dd276fcd231d81 0x3b3c4bb4ee18c5a) (w 0x13e43168e889d9f 0x2ecc3238aa09dc7 0x3b9627f84fd028e 0x17cc39a8a330902))) (q (q (w 0x53c3248d3a9dcf 0x4ac75685d49dd3 0x3b8c50c8ee7126e 0x31ac45b4ead89f2) (w 0x3b8e39a8a3298d7 0x245158ead13e1 0xff46854ead940a 0x11843cf87749dcf)) (q (w 0x245158ead0c76 0x2c5e2038b169dd7 0xeec776c7cb116d 0x140427d828b0d4a) (w 0x2c5c4e18cab143a 0x13ee3cf87730dbe 0x3a1c54dca9b02f1 0x13ea777c147162f)))) (q (q (q (w 0x13c227dc3a3021a 0x13ec49b84091d66 0x108c2128ee713b6 0x1e7c7758959037e) (w 0x3a5c4f884f91d5a 0x1d3a27dc0091456 0x2a6c5404ead8812 0x3ace4ed810d0be6)) (q (w 0x4fc11284fd0792 0x3b9c1fe8eb29dcf 0x8947568937027e 0x1e7c27e862d1432) (w 0x6cc0d7897712b2 0xd745a641af81fa 0x28944cd84f109ee 0x97412881bc86bb))) (q (q (w 0x3bba5a6c40906ba 0x43412c8a190be6 0x8740ec8959037a 0x13f41e4835d13b6) (w 0xd765a6893709fe 0x8dc2f98a9b0bd5 0x286254dc4ff09fa 0x43454d8eb38c5a)) (q (w 0x18ec4ac4a9b828e 0xd741fe89db1536 0x1dcc0d78b4d126e 0x6be07e879f0eea) (w 0xbf21aec24f16fd 0xa2c4e1840b012e 0x2ed41db82af0506 0x216442d8a871666)))))) (q (q (q (q (q (w 0x2a6e1d18439099e 0x3b8a5a6c4030791 0x2a6c4ed4ee78902 0x144411e8a1d169a) (w 0x24dc31d85d512b2 0x307c7714a9b8be6 0x3b3a60fc4ff09fa 0x307c767c231047a)) (q (w 0x183c77380fd1536 0xee440081d29537 0x174c54d8eb29003 0x6be0d78a0501fa) (w 0x2a6e46c88350771 0x286260fc3fd0791 0xe8c1ca4eb399a6 0x224c4258aa6872b))) (q (q (w 0x102474e4eeb8bde 0x1d3a74ec42308c2 0x3f42e98eef8eda 0x3bce39b8a209de3) (w 0x28647678b8f056e 0x270c21480fd19a6 0x100c4ed83a30816 0x3a745028ef11dc6)) (q (w 0x3a760d780ff01fa 0x10a44318ee7099d 0x17cc7438893046a 0x13f44ac8cd31432) (w 0x77c2e94ef189fe 0x2c5a778c0fd1de2 0x13fc27e82370be6 0x276c0868eb3028e)))) (q (q (q (w 0x2814230845b12b2 0x6bc74e89371de2 0x3a5c4f884fb01fa 0x20020d7c0091456) (w 0x13ee1d18447021a 0x348c2b7c56f0ba5 0x186c0cc84fb13b6 0x256450c8237145e)) (q (w 0x64c0fe81969003 0x24dc74a856e83fb 0x3b7455748019002 0xe740774b1789f2) (w 0x6bc58b88009a47 0xbea58bc9f11d2e 0x192456b4e9586de 0x13fc09f822b0be6))) (q (q (w 0x3b3c23f8ee89d3b 0x24dc0c88409140a 0x183c07f81991d3a 0x25dc2e981d90ba6) (w 0x200476e8b170352 0x245158e9713e2 0x133a400ca19035e 0xdf42684b179bea)) (q (w 0x3ace5128ec49d3b 0x2e32578c75115e1 0x276c5e7860f1d66 0x1d3a762c7510806) (w 0x3baa767c4090f56 0x19844bb847f029e 0x3b7631f84ff09fa 0x38f63a88e3d15e1))))) (q (q (q (q (w 0x13fc31f8edd1466 0x3b8a774c3a30a02 0x100c4ed8ee91d8a 0x6bc51788011936) (w 0x27c474b80091456 0x3b147678a049d8b 0x3b1640080091456 0xff450284411859)) (q (w 0x183c4ac84fb13b6 0x1a54346821d03b2 0x17ba27dc7a70332 0x3bae27f84fd028e) (w 0x3baa1cac4910729 0x13fc1d187330f86 0x3bc631f87510a02 0x281477ac3fd1935))) (q (q (w 0x3bac3e188ff15e2 0x3bde31f8ef113b6 0x140427f83a30e65 0x3acc27d47338ea2) (w 0x6bc5178c9b1dee 0x200476289371d2e 0x3b8c0048a2b13e2 0x276a004c0091456)) (q (w 0x202442441af87fa 0x388423f81f71003 0x1ba43554e21827e 0x34ec23f8a049d2f) (w 0x34ee0a7821d04ca 0x2812762c24d0d21 0x1e6c3d48a2f15e2 0x1dd41e08cd29def)))) (q (q (q (w 0x4a77cc62d0e9e 0x182c2c68efb8b76 0x86277ec6910d2e 0x3bfe0078eb902b2) (w 0x18fc3058d3b0375 0x3bf456989770332 0x34ee50c800f144a 0x1ccc5028c1f13b5)) (q (w 0x17bc51987c3198e 0x16a434a863f1452 0x18cc0ec8a2f0026 0x6ec211863503b6) (w 0x13f469d86090382 0x286400784ff144a 0x281260fc977029e 0x1eac5198a2f198e))) (q (q (w 0x25dc60f87930f3a 0x18fc74947939432 0x100c49b814709f6 0x13fc27e85c11936) (w 0x183c75544fb8902 0x13ec4ed8ee9179e 0x3bc449b44fb8ea2 0x307e2e08ecf0d2a)) (q (w 0x96460f8ef513b5 0x2e2a27dc4fb140a 0x14e260fc8c31096 0x204129853716be) (w 0x804316868c9a77 0x20c57c853916be 0x28942e08d3b081a 0x1d3c77c84c50012))))))))) (q (q (q (q (q (q (q (q (w 0x1e9c3c984fb145e 0x8064f880091432 0x4c30586091d15 0x34ee12c8e3b1922) (w 0x28bc69d82011409 0x1e9c3c98a2509f6 0x3b8c4f880091432 0x1ccc0d78a048403)) (q (w 0x3a1c77287c30902 0x6be27f84fd0be6 0x12041d182b7163d 0x102c50289db1386) (w 0x6bc49b84090806 0x3b8c27dc6470ea2 0x304a399ca2f0e9e 0x24dc4e185f3056e))) (q (q (w 0xff4204840713b6 0x3b923c9c4ff09fa 0x14443544c138be6 0x1b145718a1c9a77) (w 0x2f0442388bf1da2 0x102c4ed89c3056e 0x120460989370806 0x1cd45198793140a)) (q (w 0x17cc74347938e9e 0x1cca609c4ff09fa 0x1cdc51089f10f26 0x191c57847338402) (w 0x1ea45198a051d27 0x28bc5d9888d0f22 0x13f43c8879b1466 0xe8c1dc488d89fe)))) (q (q (q (w 0x49c4ed8cf51d57 0x25dc0fe8103025a 0x28144808cc70f96 0x1e6c3d48ef7145e) (w 0x102c39a8a330c8e 0x22342f989370102 0x7f409689da9d9f 0x12044258977176a)) (q (w 0x28144808cc709f6 0x1e6c3d48ef7145e 0x28ca0fec647056e 0x24dc04081fd0f22) (w 0x223476789c30be6 0x1cdc51082010e66 0xbfa0fec00913e2 0x2ca2100c07f080a))) (q (q (w 0x87433d44fb824e 0x3abc51547338c1e 0x18c29b488d83fa 0x108c75481be9d9f) (w 0x14d2754c62d0eea 0x1e847544ed18a52 0x223450c8009001e 0x3b9609385d29d53)) (q (w 0x28647548ef18c6a 0x7f45158ed7111a 0x7dc40083d69d53 0x3bde2e0868e9003) (w 0x28bc663897704a6 0x1a4277ec6090c16 0x3c06304860b0f2a 0x25645368afd140d))))) (q (q (q (q (w 0x3c0e129825f12ee 0x276c1d1843b1e02 0x28bc77e8a33158e 0x8d42674efd8c12) (w 0x28ac77e8ed69e03 0x28cc5978a289dfb 0x1840ac8977198e 0x63a782c081144a)) (q (w 0x3ba44ed8f05025a 0x2cbc0094ee98102 0x109477f805d0196 0x289409381bb037e) (w 0x3c75c8ee90102 0x3a520dfcea1126e 0x21641db84cd0506 0x103c4218a871666))) (q (q (w 0xebc1d1843b154e 0xf32597c47f098a 0x276c1ff862f1ce2 0x7041878423165e) (w 0x17c0ac89770376 0x2040df8197031e 0x28bc75089371d72 0x3aa477e800f1456)) (q (w 0x240fe888d1432 0x18bc2e941bf93e2 0x11dc21184f08383 0x4e40ac83d70372) (w 0x2872597c00f032a 0x10144e18eb11332 0x1d445198799165e 0x20ec54388d91166)))) (q (q (q (w 0xe8c22383b9106a 0x4b409389db12b2 0x9ac28084ff0206 0x16d45144b2f8102) (w 0x6ec3178a7d0d22 0x288c51987991d3e 0x5641fd897713b6 0x2894597818f032e)) (q (w 0x3b5c040826b001e 0x223450c81bf140a 0x7f45158ea9145e 0x133a004c9f10012) (w 0x4c75941bb8452 0x7f628885d8837f 0x2b1c446c5f5126d 0x4c7614a7d8e8e))) (q (q (w 0x16bc51281be965f 0x289459741bf8ad2 0x3a567658a1c965f 0x25c09683ff032d) (w 0x3aa604b888c9d3f 0x1b0c510852515f2 0x18843158b2f0e8a 0x29f43a38e95143a)) (q (w 0x14c402b8ede94fb 0x3a562e089990a22 0x29f24e2c08d1389 0x197c3474a7d9d2a) (w 0x3ac629285309d2b 0x24dc50e8a1b1385 0x28842fa86c30d8e 0x3aa44e14a1b8a4a)))))) (q (q (q (q (q (w 0x14dc2888a1d0d92 0x18845978a1b0a62 0x21e44214a1b8c56 0x286e50d87449d53) (w 0x6fa5e7c751179d 0x3c0a0dfca1b0c42 0x9ac4ac8a050872 0x22344ed83a304be)) (q (w 0x22360df85af0d1e 0x286e0a78b9b1531 0x19745cdc9771466 0x223431f8eb38cbe) (w 0x22364ed84ff09fa 0x286e27f84fd1435 0x46c27c80810a71 0x2c0c2da850b0256))) (q (q (w 0x22340df865b165e 0x17d449b89f114fa 0x9ac6474eb98e8e 0x19645028b2f0f32) (w 0x25dc50d8a331dba 0x6fc2fa89371d72 0x29f43a3888d13b6 0x174250dc63f13e2)) (q (w 0x183459745678ace 0x1a343d68a049d73 0x183459785bb171a 0x1d1c0df888d1436) (w 0x244f88a7d13b6 0x28bc6938eb88b77 0x244468a1b0b76 0x27c453e8747037e)))) (q (q (q (w 0x6fe3158aee8013 0x16ee12f82650819 0xe8c446c48107ad 0x196432d8b9a9437) (w 0x29f631f84ff09fa 0x13f453e8eb3165d 0xf6a53ec63f09fe 0x3bac449884b1dce)) (q (w 0x24dc50282b7028e 0x100420183fd1386 0x29f631f8a7d13b6 0x25dc220824d12b1) (w 0x3be45178cc7185a 0xff450287351466 0x4fc6f14b8d843a 0x25dc08680751b22))) (q (q (w 0x9b412c8959122a 0x270c20685bb056e 0x27c44ed83a3043a 0x2f3c51945bb926e) (w 0x183c3168735145e 0x16ec2038915940a 0x27c44ed80091456 0x16ec20489148b77)) (q (w 0x27c44ed80091456 0x1a3434a860f171a 0x6fc39b8a2114fa 0x326c4f880091456) (w 0x28ac3d380091456 0x46c27c40098012 0x16ee3108e890ba6 0xeda004c5c10011))))) (q (q (q (q (w 0x212c6ef49158876 0x13fc3238e3c92b3 0xe8c0048a190a02 0x26724bbcee313e2) (w 0x64c7608a7d812e 0x24dc09c8403025a 0x23f43e48c130bde 0x1cd4519864715e2)) (q (w 0x13fc27e897713b6 0x25de4f880091432 0x28644f887931de5 0x1e4e517879b0012) (w 0x6bc3a7497792ee 0x1ea40048a1913e2 0x1cd45198977140a 0x3ab449b41af8f26))) (q (q (w 0x25dc50287a9035e 0x1e4e05580ee835f 0x16ac39149778b7e 0x1c942c7871c93b7) (w 0x2e36288853093e3 0x133a5cdc5250a6d 0x1d145154bcf847a 0x28867518a209827)) (q (w 0x3ada663c6490cf5 0x260d78a2b0012 0x64a0d7c6c70e89 0x3b1c3544ddf8256) (w 0x170429c4de38d5a 0x286476487449c7b 0x28ac1f987470be2 0x3ab600483e907ee)))) (q (q (q (w 0x17c450c85a90a71 0x6060c085d49d67 0x1a2429c81871d81 0x46c2a44eb99ce6) (w 0x60404680810322 0x3ae4756899b1d66 0x3b020c0ceb70e8e 0x2040ca4eb38236)) (q (w 0x18ac5814ec382ba 0x2cbc764c12b1d8f 0x3acc76185bb09f2 0x2475b8eb90302) (w 0x1ce451541819d5a 0x1dc20c0c0090302 0x222ddc6e90f1a 0x3ab65158b2f8e72))) (q (q (w 0x12941f14eb79d5e 0x3b2e04b85389d73 0x1b244e18ed78b82 0x3adc50c8181143a) (w 0x304a0c0cb2f1456 0x17420c0c181165e 0xe40c94b2f8c5a 0x1cfc5104c138062)) (q (w 0x6042888a1d0012 0x29f40c941819d5a 0x288619d82a6943b 0x289a53ec1b3084d) (w 0x10ec2674ead87ce 0x27bc0a38aea9d6f 0x15042d78e129dbb 0x2a941ec4e138f2a))))))) (q (q (q (q (q (q (w 0x3b8e2588ca49dbf 0xe641c6831b17ea 0x2e1c3398b1e9dcf 0x3ba62408751171e) (w 0xe3a775c29f078d 0xe1c17f438f8706 0x15c2954ef3858e 0x3bf629885390b26)) (q (w 0x3bfe2b185fd0a7d 0x3c0e244848f1625 0xce4782c03b054d 0xafa783c6ab0d52) (w 0xafe35c86bd06a6 0x3332784c3f50e9d 0x8c44834ccd8b5a 0x90c5d34f0b848a))) (q (q (w 0x11843d18778974f 0x4c00b88d69e1b 0x402787c943001a 0x16a477d4f118242) (w 0x51c55283d69df7 0xc6a789ca85150e 0x1dc41a08f158842 0x87c7474f178eea)) (q (w 0x9c3e08efe9e33 0xedc3b283b90ec6 0x1640ad80ce9e37 0x33e62b83ef07c6) (w 0x2c9a49cc9390771 0x111c5bd4b2782b2 0x11143b24b7b8ea2 0x544697829498af)))) (q (q (q (w 0x209c41187bd101e 0xedc1948768901f 0x3c765478b33088a 0x2d8a78fc57d0a45) (w 0x2422790c4810c8e 0xdf4033851b1c02 0x22fc68a82e30d7a 0x2e2c36288471036)) (q (w 0x1cd439b89b9134e 0x9f413b827b04f2 0xfac4c883fd132a 0x245268ac4011312) (w 0x2eb248ac27704f6 0x21fa700c61b0882 0x36b40bc4f238242 0x3c9609a8cf29b5b))) (q (q (w 0x3c9e0ae815710fd 0x4b475683e71439 0x3c9c0948cf29d5b 0x21fa756c3e71d5a) (w 0x24aa794c1190252 0x26c47568f2b9d42 0x17d43a14ead8e72 0x3cbe75089b09e5b)) (q (w 0x133a798c3e71e49 0x170438f4f338446 0x3cde363874a9e6b 0x1aa45d4c60f1751) (w 0x3cee3a389b09e73 0x3acc43f4f3d8e72 0x171c13480ec9e7f 0x2bb657685e89e83))))) (q (q (q (q (w 0x14e27a1c6a31345 0x38d46564f458b86 0x4b44718c031e8f 0x26c42fa892b07d2) (w 0x3ab679e8ead0e72 0x1d3a79ec07502fd 0x2aec4b54f498f3a 0x6427a5c139029e)) (q (w 0x25ac03f82531e52 0x264409c814f1e96 0x19845a44f299d5a 0x4c00b887e9693) (w 0x51c1ec4f4b801a 0x3d3e13d82791e9b 0x269c43f808319b5 0x1b2436181211312))) (q (q (w 0x39cc55889a319a6 0x329c5974f518c5a 0x18b47a88e731346 0x9dc7a78843115e) (w 0x2644671892b04fa 0x1e8477c4ca79d5a 0x329e65389b11df3 0x1fc40bc81031d81)) (q (w 0x17cc0a383d91092 0x2654121827b04f2 0x268c201892b07fa 0x329c4cf874f1a2a) (w 0x267a68acead1322 0x26c46538f519d5e 0x3abc4d84d159a2a 0x34543cd8f3a9ea7)))) (q (q (q (w 0x267c2f889b09eab 0x3d5468a879b194e 0x34564228780994f 0x3b027aac26b09e9) (w 0x1b144d18b9d0786 0x146c0338af89eaf 0x269c7ab86bd1ac6 0x10044c4827d0e6e)) (q (w 0xf6442388bf1036 0x326c201892b028e 0x9ec13c8ead1322 0x3d5e323877e9ac7) (w 0x191c5e14f598ea2 0x9e439a89b90ea2 0x267c756899104f6 0x2f0e65389b51ac6))) (q (q (w 0x26546b1c3fd1c6d 0x3d6e7a98bc39786 0x25ac4a6844107a5 0x3ca462c825304be) (w 0x26d413d827907fe 0x4b47568991194e 0x3cfa1e9cf5b133e 0x269c4d1890b138a)) (q (w 0x1d1436386c9194f 0x3d6c4cf8bc31362 0x26c479583d31312 0x4b462c43d39786) (w 0x267c4958ead84d6 0x2f0c4d885f10bea 0x1d1c1e9899507f2 0x3cea794cbc31362)))))) (q (q (q (q (q (w 0x36a443f4f3b9786 0x242c1fd826b1912 0x17c42fa899f1256 0x26c413a8f291e76) (w 0x3ca61e989951786 0x3cee3cb8701160d 0x3bae1fc844b1dd5 0xf4c4ca83f9144d)) (q (w 0x3cfc0168f229e7f 0xe3c18082f900aa 0x9d41fc829f1dd6 0xe3e1e989951356) (w 0x269c1c781af1311 0xe3e5e189b11e52 0x269c1c78ea31345 0xe3e5e189b11e52))) (q (q (w 0x32e45f98a791919 0x111c4a643d39cbe 0x9ec0818127077a 0x2f0e1c7898d04ee) (w 0x1a8c35086e10a11 0x397e13e82770002 0x1b244d387371361 0x101462c4eeb8d8a)) (q (w 0x397c77589891e47 0xeec08987e310d6 0x111c4ca894d04ba 0xc000827b0876) (w 0x22bc1c7898d04ee 0xedc5998bc302d6 0x9dc13d8ec11346 0x2ccc5e1838f131a)))) (q (q (q (w 0xe3c48a898c8003 0x18e43148f4a8007 0x3ce40fe47e39356 0x21ae36489a30a22) (w 0x175476085071e85 0x269a48ac27d04ee 0x3b044d186c50e6e 0x38da435c86b1362)) (q (w 0x26247978bc3880e 0xeec081891510d6 0x44958003132a 0xe3c4c6827704f6) (w 0x654788af1666 0x16ac35287e318cd 0x1c0467587230dbe 0x3b044d186c3134e))) (q (q (w 0x331a13ec27d04ee 0x1e5c13e47e38456 0x25343a889b90736 0x9dc13d83b7088e) (w 0xc4ca838f131a 0x9f638389da8007 0x9ec00181030775 0xe1c7898d04ee)) (q (w 0x26e400187351361 0x1cec4d340038ea2 0x262439a89b10d8e 0xe3a889b90006) (w 0x21ae3a887351371 0x26c445780030e89 0x6599800110d6 0x26c2001c2990601))))) (q (q (q (q (w 0x2642435cea10e72 0x9ec13c886b1e9a 0x2be2435c0011086 0x3f4095887f00ba) (w 0x25c10a8219031e 0x17c44cf82530cc2 0x1cd44d8840f0e8e 0x26344ca8bc11372)) (q (w 0x11dc435892b071e 0x53c4b581391d0a 0x4421899107b2 0x63a48ac27b04f2) (w 0x1bb4153812b005e 0x268c2888b9d0d52 0x26244d887450d92 0x2454202840904a2))) (q (q (w 0xf640a7813912d6 0xe3c13d82791322 0x21ac49580011086 0x1b24653899e922b) (w 0x1d1c3a285f10d8e 0xfcc1fb89891362 0x21ae435892b122a 0x1bb4153812b1d81)) (q (w 0x268c2888b9d0d52 0x24561c789890d92 0x4e479383d91321 0x28d443f811b0326) (w 0x268c28986c3134e 0x25c2e089990a72 0xe3c13d8279122a 0x267c43588431e56)))) (q (q (q (w 0x21fe3a280011d5e 0x1ea44c88bc11329 0x1cd44dc874f0e72 0x210c1c7898d04f2) (w 0x21fc4d8886b0002 0x21ae2148b468003 0x21fe3ba863b1299 0xedc1dd8429021a)) (q (w 0xe3c4c6827704f6 0x210c5998001136a 0x10244c8892b1e9e 0x44da879f07e2) (w 0x44da879f0e9e 0x10a421c887e922b 0x2e2c4218b33076e 0x1ce439a89911372))) (q (q (w 0x263413b827b04f2 0x265400089b5071e 0x40c633487f922a 0x26d43cd887e922b) (w 0x18ec3ba487f8002 0x3abc5a4899e929b 0x44da8bc11372 0xe3c4c6887f1362)) (q (w 0x9e41ec814f12d6 0x196c7a5498984f6 0x1a5c34885670cbe 0x3d442b3c9ab0c5a) (w 0x25ac4c4899504a2 0x9ec13c83d9029e 0x21fc4d88001136a 0x6ce0d981009313)))))))) (q (q (q (q (q (q (q (w 0x268e00087a31369 0x26e24d3c097031d 0x268c4ca8bc10f1a 0x44da82791312) (w 0x9e6495838f131a 0x2c2c0818cd31ea1 0x9dc13c88431666 0x21fc4d88001136a)) (q (w 0x3d4a13cc38f131a 0x163434b498990fe 0x276e21487749347 0xfbc64f4a358c5a) (w 0x9d64d5827504d6 0x159a4d5c485099d 0x170c484456784a6 0x26ac10e822d0d2e))) (q (q (w 0x1cf44dc856712d6 0x2ccc42d8275132a 0x267c3168a35076e 0x26d413b827b1312) (w 0x24ac1c7898d0002 0x26d213ac2791322 0x613a80010f42 0x3d4213ac5590c3d)) (q (w 0x643f89b10002 0x6000887f1e5d 0x2c2213bc2591611 0x2eca13cc62d0f4a) (w 0x9ee6bf857d0e52 0xe3e73b8b810d2d 0x65a2b3c1031645 0x1c3a43fc4050116)))) (q (q (q (w 0x1c74392858f8b1e 0x9a42e386949213 0x9943178b089257 0x98c2e18d3292d7) (w 0x6060c089369313 0x359a49bc79519f1 0x1b4c77f498d873e 0x265620188e29323)) (q (w 0x36a2476c22311d9 0x1534709499f802a 0x26d61f28cb69363 0x2dd24dcc23d17a1) (w 0x1e5c1e94a358ab2 0x2c2e3cb8d9287a7 0x36ca591c2291c41 0x1b146df4b478d8a))) (q (q (w 0x2dd62a08dd29693 0x19aa470c64711c1 0x344a334c6690a96 0x1b24522466b8d8a) (w 0x2544904b818d8e 0xa5c6ba4bd193a2 0x11a634c846898cf 0x421984451aad)) (q (w 0x40858d28993f 0x2c9631d8b24994f 0x105c0798d69107d 0xb841dd83b70696) (w 0x20743e58bb507b2 0x415b83a31096 0xb8419083b6907f 0xe8c40e87cb107e))))) (q (q (q (q (w 0x3774170483f856e 0xadc362834906ae 0x3cc3de43498cd6 0x1a8c1ec80291ad2) (w 0x2ccc4578a870776 0x241d18817102a 0x1b14145869907a2 0xeea65bc001056e)) (q (w 0xe8c3e5883f003e 0x142241fc3d10012 0x1a840118cc78abe 0xb8c41f88b70d46) (w 0x1b14413886d196e 0xe8c1a48699056e 0x433586d50516 0x1d6c2e6887c99d7))) (q (q (w 0x21ec43285088b9b 0x356267cc55f0eb7 0xc8c6758cf90b9a 0x22dc35186a10abe) (w 0x371c1e88009107e 0x11c170866b0daa 0xadc36286bd05c6 0xeea2e6c0010d32)) (q (w 0x1b4171483f8522 0xe643924cf98572 0x1cd450b4d138de2 0xf626acc6471a53) (w 0x1e6c5924d67856e 0x2a1c5428ede9ad3 0xaa43b783cc9aeb 0x164c689871b1d82)))) (q (q (q (w 0x1d408185371226 0x1fa40be817900ce 0x28342d582b71aea 0x189c39b8d2b1562) (w 0x30244e08e1b0c6e 0x28242f98d591ad2 0x27bc49a81471df2 0x1e6c579879b0e72)) (q (w 0x35a62e186969ab3 0x35646bfc4030e9d 0x4f42f54d598f36 0x3bb43514d938b96) (w 0x10641ea4da98776 0x2fbc35d4419882e 0x36165238d8497df 0x5fc0be80f31ab5))) (q (q (w 0x4f42f44db38002 0x25ae3d6896a9b7f 0x374e03f82c905f9 0x37ea6eec6c913a9) (w 0xeac1ec4dfb826a 0x4a47284e138292 0x38862fa8da09c37 0x39460968e6711c5)) (q (w 0x261a72fc26b032d 0x236a733c6490c8e 0x65a742c15902aa 0xbfa775c4e505e6) (w 0x4b41fd8eeb012e 0xc6c1b28b069dd7 0x3bfe1fd88e29df3 0x139c2b785511df1)))))) (q (q (q (q (q (w 0xa7c13f845b0896 0x65c5b282e9052e 0xfec0968eff05da 0xbb61fd812d0792) (w 0xfec77cc12d0791 0x3ca62f887429e4f 0x3bfc1768eeb1e4d 0x241c11d894a85db)) (q (w 0x89411789049dd7 0x10ec7744eeb9dd6 0x5c46f4ee98746 0x3bfe48f8013001a) (w 0x239a4d1c9a30d21 0x8fc7164f2b915e 0xe8c6fa84cc9c5b 0xcfc78a4df58902))) (q (q (w 0x2c140f481eb06ce 0x53c1ed4367842a 0x193c3bf4f158922 0x19442f447578eae) (w 0x33b45504f2f8282 0x193c3298b129e73 0x8a40be4f3f8002 0x19fc2ac867a9e87)) (q (w 0x2de00080b69e97 0x32d263cc00118f1 0x46414cb58002 0x256e000895a9907) (w 0x31d2687c0011a1d 0x43d84c758002 0x1ed600087b48f63 0x1eda3e0c0010f81)))) (q (q (q (w 0x43de47b78002 0x209e00088268f7b 0x208a414c0011051 0x43dd48238002) (w 0x207e000881e8f77 0x35ea184c0010611 0x45894d7b8002 0x367e0008d9e9627)) (q (w 0x356a6abc0011aad 0x40024d5b8002 0x220e0008882800b 0x50a6a1c0011a85) (w 0x478141438002 0x24e600089389e07 0x203a78dc0011e35 0x12140dd40018002))) (q (q (w 0x22141bd85a68377 0xbfa407c82b1626 0x27e27a7c07f0592 0x13ec4b04f518e6e) (w 0x45c0918a2c9ea7 0x64c0ca82731eb7 0x146c28985349ebb 0x3d7409c8cf10bde)) (q (w 0x8c45ea4f5d8cde 0x3d7e242864d1816 0xc045a2839d1eb9 0x251432681f11ba6) (w 0x2a141418a7b098a 0x193411884cf10b2 0xabc17e4f5d890a 0xa0c7ae89ff1782))))) (q (q (q (q (w 0x12142678859150e 0x3a5c5244f5d8462 0xd4c3db8823051e 0x30145e080f30296) (w 0x299404b8f5d166a 0x29d43c286d5128a 0xa0c32687830eb2 0x133c42c8a87004e)) (q (w 0x60411884851ebe 0x1ef440982c0966b 0x27dc36189f88583 0x2cd67578b349ebb) (w 0x9d4419c8331139 0x2994594896484eb 0x29d459a810d0bee 0x3d7c08184850c9a))) (q (q (w 0x227441c83b6913b 0x36ac242864d1816 0x274241cc4850462 0x3b04524489d9d5e) (w 0x40c44e828b1d5e 0x133c42d8b33076e 0x193460582311072 0x209a41ccf5f090a)) (q (w 0x1ce45004b358f7a 0x3d8639c89be9b57 0x3d8e07980f503ed 0x44c0d287f50fc1) (w 0x21ec2d180ba8feb 0x17bc02487b70fae 0x16243fa81c70cfa 0x29ec0fb81fb06b2)))) (q (q (q (w 0x3d8c54280270daa 0x2d4c40385f30462 0x19343c187590f0a 0x1b3c15f4049890a) (w 0x208c37e828f050a 0xb9205dc8cf0daa 0x231440682950d96 0xa2c366869e857f)) (q (w 0x1bec1a78353057e 0x168c03b80bb0606 0x16046b7887b0ab6 0x231443387cf0daa) (w 0x21ec2c481f880ef 0x1dc33e8619038e 0x5343db87bd1026 0x1b546058a070bc6))) (q (q (w 0x1d643938b530f0a 0x3d8c3f081130f06 0x9c242864d0462 0x1ec203bc5f30e82) (w 0x9c0248077029a 0x2a1c1188f63169e 0x604242864d100e 0x22bc40c88a70be6)) (q (w 0x216442d885d10c2 0x3d7c2428231099e 0x8c46058bd31072 0x19ea024c4850c9a) (w 0x218445380779846 0x3d7c0818049099e 0x12632684850462 0x133a05dc0970601))))))) (q (q (q (q (q (q (w 0x1240a6c90110c6 0x1c7a024c231090a 0x1f3a15fc33d0662 0x20421acc0790f62) (w 0x295a14ac2950f7a 0x236a365c7350e6e 0x28f400b800d0026 0x1b3e3e0853e8d9b)) (q (w 0x24ea3ebc23d1bcd 0x251476a85f10c5a 0x2b5439d893f0e6a 0x116c3c78cab127a) (w 0x1fd613084f28f1f 0x2d3c1ec872f0d75 0x123c68a8bb4900f 0xeea408c2bb0df6))) (q (q (w 0xbc17c48138516 0x9c14a483985fe 0x322214ac3b70772 0x1ed43f2486787f6) (w 0xc2c189846a8fcb 0x1914320887a918b 0x4a41f48cc0919f 0x2bf657e8a6c9a2b)) (q (w 0x17626f3c47f07ae 0x14ca7afc5130256 0x3d8e28985d9005a 0x3d961d1814707ad) (w 0x137626e84d70e9d 0x3d9e364839b139d 0x1b6c36e85c10e35 0x3dae36d87729ed3)))) (q (q (q (w 0x247a7b6c6db1a75 0x1d1452d491f873e 0x3db45234f6f89ba 0x296c7b78f671ee3) (w 0x21a429144dd89ba 0x46c0c84f6f90f6 0x65407d81969ee7 0x55c0ae88569eeb)) (q (w 0x341e0958d069eef 0x301a7bcc2b71769 0x1d448f4c07856e 0x3df67b48a3c9ef7) (w 0x3df27bfc22702f9 0x296c4e78da10be2 0x3df63cb8f710e6a 0xd241958433104d))) (q (q (w 0x2d3c1db86a1196e 0x205c40a8b33115e 0xe8c52f828b05c2 0x27f47b589e7056e) (w 0x13ac1f884df07fa 0x1b1434c86d106de 0x33aa1a4c9cf1ee2 0x3de41db84890656)) (q (w 0x2d3c5438b330746 0x205c45786a1102a 0x13ae36286990516 0x1a8265bcf7b1e1d) (w 0x1df46614c6b98d6 0x2a1c5a78d7507b6 0x51c03a82e5102a 0x215a3bec2b70d8a))))) (q (q (q (q (w 0x4b44cf88671cc2 0x17d451e894304d6 0x296c7b88da10be2 0x394242bc9cf1c6e) (w 0x3b547b848679562 0x3dee0958e5e9ed7 0xb5c1f18f77011a 0x28f44a1826b1d86)) (q (w 0xc547b585f10bea 0x296a26ec6af09ba 0xb8226ec4dd0e72 0x27f415b8f6b89d6) (w 0x215c4f3828b09ba 0x273c7b886c506de 0x3c3a26ecf7d14c6 0x27f43a483ef0bea))) (q (q (w 0x15442a6854709d6 0xfbc65b48578d8a 0xb8417382b713fa 0x151c1b7828b10ae) (w 0x273c36285510a9a 0xd2452d8f7d14c6 0x247a42bcf7109ba 0x3c3c4fe85f50efa)) (q (w 0x215c4f383fb07ca 0x298c26e834914b6 0xdbc4e78f711efa 0xd262a8854d0a8e) (w 0xbb226ec12b032d 0xe6c1a445479d5a 0x1df65c982e68693 0x17b242bc1471ae9)))) (q (q (q (w 0x3b6c4b1491f828e 0x1cc4743496394be 0x3d9c3a14b9387b2 0x1cdc52d4cb79ee2) (w 0xd245288cb71d5b 0x1aac78286a8996f 0x21e276dc6db0622 0x5242f44f058b96)) (q (w 0x3dc63d68f689ecf 0x3dc451e85f11d59 0xd2665b834914a2 0x2602643c05f190d) (w 0x3dd410e8253167a 0x1e542828a5f14c6 0x38f47b485130f42 0xdbc4d785f1147a))) (q (q (w 0x273a65bc3491422 0x296c7b68a471506 0x1a0c3458c3c9d5b 0x288c2e98df51302) (w 0x14144f3811b0876 0x1e8428983ff14be 0x3da471e8cb701a2 0x153418a89af073a)) (q (w 0x28f41a48a1106de 0x12ec29480970be2 0x1cec53183150632 0x3ab41a4873f13fa) (w 0x2be452d85f51286 0x17c451e8ead012e 0x1cdc52d85f51286 0x12ee317868e81a3)))))) (q (q (q (q (q (w 0x1cdc52d80d10e8d 0x53c1188dba81a3 0x51c6dd454d8c8e 0x17b24c0c6470486) (w 0x2aea61ec6471d32 0x56c1f14abb82b6 0x10ec4b14cb787e6 0x258e36d84290872)) (q (w 0xa4a6ddc0610a55 0xcac3504293804e 0x18bc68d4325864a 0x3db47518a469d5b) (w 0x2c4a7b4c0d114a2 0x1cd452d4f7186ae 0x10dc4144f779ed2 0x2ba42664f7d8856))) (q (q (w 0x258c0a38df49f03 0x28444fe836f13ce 0x1e9c51e4f838692 0x10043a789811f0b) (w 0xdbc39c89fd1f06 0x296c7bb8a631422 0x11c27c1c3491ed2 0x65c1e4876d03c6)) (q (w 0x26540968ac705e6 0x1d3c1a483190622 0x194c78d43198816 0x2894368875115e2) (w 0x1e6c52f46d18746 0x2aa45998a8f0da2 0x216442d814902a2 0x279c4b184cd1bea)))) (q (q (q (w 0x1ce44fe84810632 0x1d3c1a48a1106de 0x296c7c189430816 0xc667bb8a631ed2) (w 0x333a368c73913f9 0x28f44c08943025a 0xdbc4d7874f0f4e 0x3b6c1a48a110622)) (q (w 0x1b6c35586a90076 0x17cc2e38a3c92c7 0x1b6c36e874d0e36 0x258c4d7c4031286) (w 0xc5418883a11db6 0xa2c7b549638692 0xe82512c6c5056e 0x279c18a8311135e))) (q (q (w 0xd244b18a47144a 0xdbc0688a51139e 0x250c7a38994935f 0x1d3c3d38a3d0be6) (w 0x291c51289e7135e 0x344528836f12c6 0x14da4b1c9cf0622 0x260428d89430126)) (q (w 0x1e9c38c8a3d0f8e 0xd24508836f0e9e 0x28f432387cc935f 0x1d3438d859f0b8e) (w 0x26bc20189430f9b 0x1b745238a2513ce 0xc441d0836f0db6 0x34452882b7062a))))) (q (q (q (q (w 0x258c4e783491422 0x1b6c36e87cc948f 0x3b6c4d784031286 0x284415b8963148e) (w 0xe844e780d114a2 0x1b4418a83490622 0x171438d40d18632 0x3447b48a5a8f9b)) (q (w 0x14840a88c8481a3 0x296c3c887cc92c7 0xe840688a631ed2 0xc5436e83110632) (w 0x1342068c3490db6 0xadc3e343118486 0x2efc45c8cc2862b 0x22b45a7866a8633))) (q (q (w 0xe865b68f648693 0x34436d86dd0e39 0x1e123e6c7a90f8f 0x120474c8aa5143e) (w 0x22e632385f3028e 0x31624d7c79b0f8d 0x2d342b78e5103c6 0x4b47b68ab1158e)) (q (w 0x154633789af0aa2 0x273c1db828305f1 0x240415782b70f96 0x34457883a31dd2) (w 0x284432386d10876 0x29444d78a5f0f9a 0x279c39a8a630e6e 0x3ba45fb45518aa2)))) (q (q (q (w 0x27f44e789e7056e 0x15441fb840b0806 0x28443e3873714a2 0x3e144d78a5f0f9a) (w 0x1adc58f45518f8e 0x191c74c8c3d154a 0x51c24088b90be6 0x29444fe8f850da3)) (q (w 0x298c3a887370e72 0x1f3450887c70e6a 0x15444a189af14be 0x1f1e3088c828aa3) (w 0x17442ea81270c79 0x250e09381908f9b 0x287a4d7cae709a5 0x279e55089cf954a))) (q (q (w 0x27f6240814715e2 0x3822508c28b076d 0x41c0a14a1f8902 0x294601b82a6948f) (w 0x1a7a48fc647123d 0xeda52fc6a31c62 0x327c6ab8a63874a 0x192c37c877e95cf)) (q (w 0x2d363dd88c68c97 0x2fde143837705cd 0x363a61ec15f1885 0x170c3474c4388f6) (w 0x208c15a87b6990b 0x4f40a287c0993f 0x1e43e988229987 0x333e1218eb68fa7)))))))))) (q (q (q (q (q (w 0x2e4a608c61b1821 0x2e4e0a38047008a 0x363e241847b104d 0x2c9a018c0310bb1) (w 0x171c3904e0980f6 0x1b6c36e8f349c63 0x1aea068ca3d01a2 0x24c07646db8e4e)) (q (w 0x53c5528a068dbb 0x185c6f24a3d8c92 0x39460a887b69bcb 0x1aea4b1c2bd12c5) (w 0xeda76dc35106ae 0x1f2c2668bb505be 0xd7216fc8631096 0x9744a14f1b824e))) (q (q (w 0x3cd61228e9c9287 0x3427a3c05d0425 0x3462a88a5b1d5e 0x1d8a2a8c60111b1) (w 0x214424b46018dc6 0x296e3d28774892f 0x10e41df4f6988b6 0x1ef41d64f6b8516)) (q (w 0x10dc14783be875b 0x3dde21f86009edb 0x209a7c1c5c10a61 0x20444d4f858752) (w 0x3ae61f78eb89f0f 0x3e2628e82b31625 0x24c44a3878f1291 0x360e00f8d828f1f)))) (q (q (q (w 0x1b5e36c86d711b1 0x2a5a69cc7591a71 0x2a5e14583a3050a 0x1e0a7c5c0bf00c9) (w 0x2c227c6c759082e 0xfbc0c84f8f84be 0x298e2198a629f23 0x236205ec3550179)) (q (w 0x252a1aac3d50836 0xcc51043d584a6 0x3e4e1d288d89443 0x1c6a7cac15d1135) (w 0x52468b4f978b26 0x1bce37982a69a2f 0x133a7ccc2b70a45 0x29e20e7c1cf0396))) (q (q (w 0x34418d4a7981a2 0x239606888e48637 0x2af25afc0d116bd 0x3445f24abd81a2) (w 0x2c1e0688b0697cb 0x2fd222ac0d108a9 0x3445f94bf581a2 0x31f60688c7c97e7)) (q (w 0x32525edc0d117b5 0x3444da4c9581a2 0x2cc60688b30936b 0x3272257c0d1095d) (w 0x3440b34c9d81a2 0x1bae06886ea82cf 0x32229c0d108a5 0x344651400d81a2))))) (q (q (q (q (w 0x4e06880129947 0x28a200bc0d1002d 0x3446bb4a2981a2 0x38660688e189aef) (w 0xf4a6f4c0d11bd1 0x34458543d381a2 0x393e0688e4e9617 0xe225e6c0d11799)) (q (w 0x34478b438981a2 0x3b9e0688ee69e2f 0xd9a77dc0d11df5 0x34479d436781a2) (w 0xd561d4835481a3 0x3ce0c080f30fc9 0x226a195c32b1e05 0x96449447e582aa))) (q (q (w 0x26d279dcacd1276 0x3446e4f9b8f5a 0x3e7e0b083e29f3b 0x22a27d0c47d104d) (w 0x226a7d1c00d002e 0x3bec0068fa5802e 0x34c27d3c5b50b52 0x23427d4c5b50b52)) (q (w 0x3eae00680170026 0x3e727d6c6f70e45 0x22527d7c0170026 0x2bea7d8c00d002e) (w 0x12e474d4afb84a2 0xf247dac4531f67 0x3ee634c86a09f6f 0x1da27ddc4b90635)))) (q (q (q (w 0x1cac1db4fbd8876 0x3f063808bda9f7f 0x3e9600680131f49 0xedc14a831f0999) (w 0x10ac21b8826852b 0x3f1622089509f87 0x1d927e3c25f18b1 0x25c57c4fbf9f7e)) (q (w 0x3f2e11f89049f93 0xf2a7dbc78d1f6d 0x1a643514fcd84fe 0x9a42e38d229f9f) (w 0x2d0c1ea895c9a47 0x2cae595895087ab 0x2d0e3c68fb51b31 0x5f27dac39d05fd))) (w 0xfd180d2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3456759802112509794809503356645026060241616900),(1,6789194547778630516869),(2,19949194611137382822494212),(4,1491011),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(21,515044718053547161499015979150),(24,120956212289669),(36,4685909879624235917343),(59,12987174413968998072352),(91,389300641935207681905832873525591345864708),(93,828759099802157209),(94,9961593115210722435078),(103,62266801009150399167463567),(104,77078319199902630703136940),(121,16321605477540953281576964),(138,9408708775685859303581),(157,1396149973036507155),(161,3456759802610970293228846808983953707041439748),(166,1724914395572043808),(177,86871620378757),(178,100066162573463),(179,633893309312739995191319216287),(192,548888),(215,8121016361),(217,842260551560233107),(221,11806488200064943775769),(223,1843405),(224,15100780692),(231,11806335077677747380245),(254,15369732244),(256,7121235938906178003079),(257,62870636590030026458628232),(314,2515281262251981717995589676318748),(315,1153045214430503071),(316,139103321989280),(317,7748752081750438496604443441225760),(318,140754602811568),(329,10773132750418941878293),(330,3568538476257635046128936893837132156448686086),(337,828761848849604741),(339,810742502202318980),(340,1026915284316102788),(341,1026919682362613892),(342,1026919682631049348),(351,130855843766437),(352,252559716987521837668862312452),(362,819750800968704134),(363,1035923583082487942),(364,1035927981128999046),(365,1035927981531652230),(367,1072075721353374567144484126761),(374,1008912431551160473),(388,1806001728584532012),(392,11806353092076257017881),(394,314467903397406372079757353001),(396,272378244514577812723161440294),(397,102266259734690),(402,13134550210374361653293),(405,21103705478202829551900480125868154935),(407,126034501461787381667758092),(420,13171470721219257884713),(426,124833028297934009629335590),(428,19948751844240868136501252),(430,716156463458975889),(435,36890539414285154468593473806165786772),(452,77378373727300121617735825),(455,792359005102975345869925654588),(458,11437553313092724842521),(464,19647332235249081842401305),(470,163425616602537183589726994436),(489,9408708773487171616928),(490,725163659088871452),(524,1396149423549374502),(526,1270082716897075218),(527,126035017979635242799349786),(538,1711436584052023325),(550,140204712665245),(553,1139514621721690274),(554,1139514621251829917),(564,107598235332395619655786537),(566,9298023808193998979227),(567,1135012671898681500),(570,1400652473018236948),(587,118479379190005248588890142),(588,120897230824728158263427102),(599,1148522920622260386),(602,9298023808193663434908),(605,1013431975908999325),(606,1144019871287656606),(607,1144019871287582878),(608,126458804101254),(622,828750302635163781),(629,89767428043307229095829545),(636,80273342496835),(637,16979828889),(641,887298196832829572),(642,896305396087570564),(644,178125984538628),(646,1876173),(647,114362967720069),(657,1468229558850871302),(661,126457663250566),(671,15053020595190753755202),(673,923326993851793540),(675,869295895300350105),(676,932334193106534532),(678,4685909879623900332063),(679,986377388634980484),(680,15237452008780970213426),(681,119860593524899),(691,565269),(693,140753461944496),(695,1135030266030686356),(696,1153052360450875589),(711,1144045712428376238),(733,140204712960220),(742,59488956659663841706005026728650768388),(763,8120967193),(768,14020088513049668321325),(769,15348127970173423058976),(770,129661795582611912733114394),(801,106390158035981287140098077),(805,14093884496543895789647),(820,139653010940062),(821,13208364209366676987945),(851,107598382910851808959569961),(869,16711139430),(870,1008926177124515936),(871,262470492037476332790507159556),(872,38387896242242553723150361),(875,227056332455986),(877,13208422760010325221414),(878,7674638256168789745806),(882,1639370194458083372),(883,1639378441399271468),(885,1139516821281816738),(889,76473302878739515617616004),(890,1135037413527748780),(894,1648378493358686254),(895,1648386740299874350),(903,1144045712428351662),(921,12987503211926369583192),(939,210015244632155),(941,32039854985043497856811012),(958,11400556238304780255240),(967,7121127828872801714200),(969,62871706577752443885592712),(984,1751936540138848260),(985,67102393472023290916814995),(986,1769950938648330244),(987,1787965337157812228),(988,1860020734655873062),(989,1751958533056086060),(990,1823994134176776196),(991,3318039),(992,1842008532686258180),(993,3514711),(994,15385147558008749203476),(995,21104030009139818081447655068085469228),(996,3449175),(997,3547445),(998,9298167939326604247193),(1001,2150079032935904588249800676261892),(1003,106390084249006641569603613),(1004,3318031),(1005,3350799),(1006,3481873),(1007,3547409),(1009,12986944727638819987481),(1010,76168193389470842753155196),(1011,3514653),(1014,3449113),(1016,3514649),(1017,3547417),(1018,77378373754336014173970577),(1019,3219739),(1021,3318043),(1022,3350811),(1023,3416349),(1024,232751467765222564116929134614),(1025,1143998427991883828),(1026,3547421),(1027,1022632168259496368033604354070),(1028,3514655),(1029,3547423),(1031,17614096561584327188230061121174118446),(1032,4686022490505305563183),(1033,11363649242107862130708),(1036,3449129),(1037,3481897),(1038,3547433),(1039,1769972931565568044),(1040,124826092160020613624643610),(1041,1783483730447679532),(1042,32039854998555396720312336),(1043,1819512527466643500),(1044,1842030525603495980),(1045,14499618272979467206722),(1048,11252991316006586122306),(1049,12876304794493026664514),(1051,130855843242033),(1052,828759099802173573),(1055,11363649242107861958661),(1056,240188176162202172338382995464),(1058,3137847),(1061,3547447),(1062,14942340130748496445506),(1063,124826092304153396034289690),(1065,257511175503540295367743766536),(1067,15237433991631265382425),(1073,3547457),(1074,3252549),(1075,1026921882258309273),(1076,3252551),(1077,1153060607592603709),(1078,3318085),(1080,3318087),(1081,3318105),(1083,126035018123768025208995866),(1084,1878068121400131634),(1085,14610298737421724516418),(1086,1945622115810689074),(1087,7121204408760111628421),(1088,80273342496875),(1089,37480722140567033904218156),(1092,2810177),(1094,11437553318590417354774),(1095,12654934865557425012774),(1096,2810167),(1098,756685010740740136),(1099,1026900988382969956),(1100,864771401797632064),(1101,1134987379439861884),(1102,136350716928040),(1103,1143994578694602878),(1106,2892057),(1107,3514721),(1108,819735405523927094),(1111,3416421),(1112,3449189),(1113,3481957),(1116,4685968444011913338905),(1118,3449191),(1119,3481959),(1122,864795044384989340),(1127,14610298741271156064322),(1128,1035908187637710950),(1131,684627416702812184),(1132,1860053722890649650),(1133,1008886589873487968),(1134,810728206269186100),(1135,657604719426961424),(1136,314466089676599525261210542102),(1137,101167217803417),(1138,4422080338314117699579800034803847),(1139,881506399244266231986032812052),(1141,1265544484197122068),(1142,2398324456702026702877),(1147,3137893),(1148,126034354072493372836585513),(1156,9445877009802451091630),(1157,127008693756039),(1162,14764515349),(1163,1134992872366907445),(1167,103367843486943063728119833),(1173,1153045214564393105),(1179,140202833838287),(1180,51177427936563469212387987540404125700),(1185,869295893689606294),(1190,140754468438173),(1196,1400689310483333182),(1197,51177427936563469212387987541813526534),(1201,108211478896886720470900743),(1205,15101075613),(1211,7563957791726800871560),(1212,711649014467035166),(1216,4685909879623900332057),(1220,1013406683718885509),(1222,1148524020469325969),(1224,15053034108739421585474),(1226,136901345706137),(1228,15369773192),(1230,8412544059460069523593),(1231,101167217836179),(1233,1153045214430617760),(1235,761196308224721044),(1237,11806488200064943783967),(1238,1117012568181407864),(1239,240188780772721979183956623392),(1240,1148556458747240655),(1242,9445602261084834906272),(1244,4612235510912603635741),(1250,125909182128261),(1255,115767265224433908457070614),(1261,140754468700221),(1262,7268841412844082880644),(1267,115759333124482213349875734),(1272,140753327743152),(1273,9150409303414520447096),(1278,38388006882169651531800601),(1283,1396151622304153631),(1288,11363649245956354228265),(1293,11437553318590417379350),(1294,8412544059459062907028),(1295,2576123542324171682469133957726216),(1296,98967322140813),(1297,572025875844210719),(1298,38387195256937462955900969),(1299,1031425481885687956),(1300,1148541615004549255),(1302,1116972980930379896),(1304,1153060608734363821),(1306,37783433336941040001228877),(1310,103374594995274041088466975),(1315,28317776302989068642130713966038496449290116964356),(1320,810742502202318997),(1325,1139534415548391612),(1327,7221260807318735326679160785797124),(1329,1387177408666705956),(1333,11806208974138932199455),(1334,11806208974138932191261),(1335,1008911877768159296),(1336,12618036870511172665423),(1337,10367507070271844188192),(1338,1720444885033271358),(1339,1720444885032951839),(1340,1148524020670759074),(1341,1720444882952806462),(1342,855787295844065427),(1343,28413003703170326266560520),(1344,1540284403572531225),(1345,8120999977),(1346,3383639),(1347,3383607),(1348,217896187293743957622208512008),(1349,217896187293811511616619069460),(1350,14093884498192760234015),(1351,3416445),(1352,14056855885013754445856),(1353,309521886043776935682948923424),(1354,309521885785522518650746675232),(1355,3456788386828252150479121295447848218536230916),(1356,1396185707164639263),(1357,36875853429412795251048468),(1358,1265563178243866646),(1359,115463853326531619990200342),(1360,12655038443398636167190),(1361,8302039248048467902494),(1362,1540282755513212950),(1363,1396149973036736543),(1364,3383679),(1365,3137917),(1366,4686035995257343541279),(1367,1212549),(1368,1482885),(1369,11363464594523139842073),(1370,11363568183911840456729),(1371,833250051756654632),(1372,9297884160865784561694),(1373,8301863596116719902856),(1374,869299742987010207),(1375,7121271962204766388360),(1376,13208364209916567396422),(1377,2892061),(1378,1148557007965921468),(1379,14765432985),(1380,9150310206077084893214),(1381,3121473),(1382,869283249036984350),(1383,274854729019115366590001463342),(1384,455608181404255965171851526174),(1385,140752589668572),(1386,1148557007965921461),(1387,29319919527920164615225366),(1388,314473646274705433077383626784),(1389,9408852909568585900192),(1390,833250051756556328),(1391,2548021),(1392,16980418756),(1393,2072805),(1394,29319919527920164615536672),(1395,51177813401382350662789591059287801872),(1396,2629941),(1397,833231906056503320),(1398,115465033918161135642279958),(1399,1802445),(1400,14093884498192558989367),(1401,140754199945385),(1402,1396146124611698710),(1403,8412724170455587283040),(1404,15101116552),(1405,869283249036443676),(1406,11474167580812160262173),(1407,160950945412874526877777371156),(1408,84122639171612),(1409,14765629588),(1410,67101249760377172994998414),(1411,9445868003702573760684),(1412,140752589652128),(1413,9408978994413287415970),(1414,7748667831708851914846762539794462),(1415,756688860037414952),(1416,1116976830227611700),(1417,262470492037476332793191841836),(1418,103366442524819),(1419,19647332235249081641074710),(1420,1153060607593291957),(1421,9408708773486836048025),(1422,7342632896587577229447),(1423,38387896201690914952200230),(1424,7010591510957722353799),(1425,28412155085398837223964697),(1426,140754468380829),(1427,5866771764703707332743),(1428,16979828884),(1429,6198831172421740118044),(1430,833250047327371304),(1431,16980385988),(1432,105015844151461),(1433,3416373),(1434,262463237744553761983627837444),(1435,29319919509901367253925910),(1436,7010591510958125162646),(1437,3137857),(1438,4686035980412996812831),(1439,1391648023012311072),(1440,6641553030194527731764),(1441,77078356052853982623973535),(1442,101166412488840),(1443,314470019239010186554421731369),(1444,31133566403654604560826376),(1445,8301741982433502462088),(1446,1643872141999194156),(1447,3383655),(1448,13171443699621292458022),(1449,1720444883154198590),(1450,57429880105953286979477646),(1451,9445881507353287975065),(1452,8264974595073636040744),(1453,1040432680804884615),(1454,1144045712428294318),(1455,9445746390018014355616),(1456,1153060606787821737),(1457,115465033918152339146391574),(1458,869294244422164616),(1459,703187724824897537175839735820),(1460,9371635123209427206198),(1461,869295894495019144),(1462,1400655222401368096),(1463,1860016886029533206),(1464,1391642524783001622),(1465,3121461),(1466,623989487800123290906336002184),(1467,37783433282875301464260644),(1468,37783433282875301464145940),(1469,14020097521897922011165),(1470,13758603412),(1471,720660063086346385),(1472,1035953266741813289),(1473,828750302635278481),(1474,1711489367120257146),(1475,314474552304843223513463930918),(1476,1121498015665127448),(1477,11437553318590417354790),(1478,15369633990),(1479,38385793119740276106379296),(1480,38388006873149807692054560),(1481,103374594954723499815542791),(1482,828750302903738501),(1483,2629929),(1484,1144037465621381275),(1485,127007553347720),(1486,1876132),(1487,1445724208050700348),(1488,1679496),(1489,37783433305389451108974621),(1490,549702807101422341259813699608),(1491,711652310518341665),(1492,1711498165360763002),(1493,1724948484660625468),(1494,309521885637935054162676383776),(1495,1387141674270367780),(1496,13134635782615975370788),(1497,12618144956902229557318),(1498,1396149973036736550),(1499,314473645795076575262272897056),(1500,756688860038086696),(1501,14020097521897586565149),(1502,846777897163399315),(1503,89464348029142593159110694),(1504,11437553318590417379366),(1505,16711688361),(1506,7121168378313757147160),(1507,1711437685778513980),(1508,38387896201687066325860383),(1509,309517654397557393561750044704),(1510,77378373727311666691178653),(1511,11806353092076257116189),(1512,1116968032187777040),(1513,19647332235247982129479712),(1514,19647332235247982129446932),(1515,140753461969069),(1516,12654903335411828588576),(1517,9445868003702574022860),(1518,37783433354935644885319712),(1519,37783433354935644281241632),(1520,26599393612832144051453974),(1521,28413003703182972529459225),(1522,77378373727307818400473245),(1523,67102393593621030745907350),(1524,84628054184646193696653329),(1525,130855843790957),(1526,1950092727203282982),(1527,886458763938104537795170590758),(1528,940942028867007175288410374204),(1529,869298644079460514),(1530,851279847053607069),(1531,89464348029149190027550728),(1532,1157564758922084476),(1533,141303955308668),(1534,1148538865956675741),(1535,2531609),(1536,13171443665532405186568),(1537,101167217877140),(1538,15237582613718174720022),(1539,93695551328666361425813529),(1540,864776896871931929),(1541,1720444882952634419),(1542,11437553313091718209561),(1543,2109588490735310590562870363340808),(1544,106390084249006641569308697),(1545,887310291930628229),(1546,11806479192865823260701),(1547,84628054247701536751951879),(1548,217897094172621145327458762760),(1549,217897094172621145327458762772),(1550,11437274089914821238809),(1551,13245334237813953413158),(1552,819741997224108055),(1553,1212509),(1554,761877),(1555,15369273477),(1556,4686035995257209282591),(1557,1540279455770370070),(1558,38388006873149807557795872),(1559,84628054238689389224984581),(1560,66497856775239681491239059),(1561,62870636653085369849487502),(1562,1711436584052031539),(1563,15790975927630359339028),(1564,7674624745369370738828),(1565,1157563659410440256),(1566,100615985537171),(1567,1144006670839177256),(1568,716158662482231443),(1569,1720444884026400827),(1570,7674552683927042113669),(1571,828750302635278469),(1572,7674606730971398152334),(1573,1139547610896007344),(1574,66499000599473590939918484),(1575,140754199847065),(1576,1157564758922084416),(1577,309521885637935051961304080413),(1578,41875144472763756836151099224833032332),(1579,14020088513049064284205),(1580,828755250907390100),(1581,11806208974137992675345),(1582,7084252354570109820981),(1583,76169411045734638519812244),(1584,1445689568937689110),(1585,19647332212727234408218646),(1586,1157564758922084448),(1587,9334921796642577686697),(1588,1144038015242321948),(1589,267426484283635801780595769380),(1590,11806479192864883712025),(1591,3137895),(1592,1720444884831707167),(1593,13134568226422339821604),(1594,484579372508127609298420768501293839138852),(1595,62870636662092569238446216),(1596,2150128559605231334346751075393563),(1597,1607853794636169276),(1598,869298643609600157),(1599,8412562077158187901096),(1600,66497856833789775383339156),(1601,314470321470415540720478142508),(1602,1013431976714305681),(1603,828754151395762311),(1604,828761847977156741),(1605,1540282754305253398),(1606,9445602264933327036576),(1607,1153045214430601376),(1608,1153060607928934560),(1609,140754468438125),(1610,77378373745326614956474527),(1611,1153045214564835488),(1612,13154549853),(1613,16711950520),(1614,77378373745326614956466321),(1615,17613609726801645310645872814238875652),(1616,15237906878391454023718),(1617,633883637721715641268445642897),(1618,855787295844065437),(1619,14942159953224739758086),(1620,66497856896837421320347796),(1621,140754468774076),(1622,13154820249),(1623,1873567272162672702),(1624,140753462108336),(1625,1067447680156934276),(1626,3166850113202627131669033295454382120826470417),(1627,7010586999661312336025),(1628,9445602261634590810272),(1629,67102393539577835217404049),(1630,7674638256169192398983),(1631,4686035995257544867871),(1632,1031425481885515909),(1633,1842008533156159492),(1634,100066162565253),(1635,178128199131140),(1636,77681785940469776760602760),(1637,66497856797758229383905413),(1638,8781650092015765151889),(1639,96718677692073663508422681),(1640,101167217795225),(1641,16980385940),(1642,1135011022027219100),(1643,9933234309),(1644,6789226065828525580436),(1645,127008693616775),(1646,1720444885033033759),(1647,9297978754048064987190),(1648,9298194926832661831741),(1649,139103321890969),(1650,1135007172259708951),(1651,1720444885033009183),(1652,1396151622304055327),(1653,886396201694690895436865437737),(1654,1144014365272825887),(1655,1396151622304178207),(1656,6752237998240103989380),(1657,828761848581095557),(1658,810733703222796349),(1659,1153045214564942031),(1660,89464348038143194538647559),(1661,13134969048988400787554),(1662,2287666511357753417748),(1663,2398346975800010727444),(1664,6752265019837868179496),(1665,77380661164109754017374368),(1666,19647258416744840498020384),(1667,101165808427141),(1668,1720506457818873918),(1669,103366442524805),(1670,126035128867289459990429732),(1671,2150190453584585897409895756611588),(1672,84628054144112147782762501),(1673,1153060606787821713),(1674,1031424932129742981),(1675,170428463505427),(1676,869298094457921700),(1677,14765432989),(1678,16980025501),(1679,108202698242201285109932073),(1680,108202698242202934377373737),(1681,8301796025628695298184),(1682,936862535100989575),(1683,2072781),(1684,136902083592256),(1685,981897982156210240),(1686,1396183508611162150),(1687,11437229051169969717255),(1688,1144034165945630846),(1689,7674638256169058181253),(1690,9408708775685859311775),(1691,7637744768020833730696),(1692,1720444882952609823),(1693,1933541),(1694,115758115495227372037423126),(1695,13023973324872827199510),(1696,208924121587772),(1697,311992928795602618697247981598),(1698,1802261),(1699,208915598762076),(1700,1711436584052072507),(1701,13959757957),(1702,614081130122138649675026276472),(1703,1720444884831576111),(1704,1720444882952527919),(1705,1148557009039663292),(1706,37480722203628425615786028),(1707,32038895664264827462058000),(1708,1139547607808778304),(1709,342311506240749574),(1710,869298094457921684),(1711,1603340298196131876),(1712,11437229051170506792998),(1713,16711688373),(1714,1711436584051941421),(1715,11437445226701466705942),(1716,1153045214430232721),(1717,7261974179330826700152283356323872),(1718,1139516820879220884),(1719,178126320082948),(1720,1153061707843240112),(1721,13134568226422474448964),(1722,15237433991631265382422),(1723,9334921799390081573009),(1724,210015244607582),(1725,519972560299795235629690440237428496515116),(1726,1153061707843354814),(1727,140754199945369),(1728,108312969494662),(1729,10920940888539839766533),(1730,1026940575633997924),(1731,9297974246605583335548),(1732,2109588490735310581555671108583432),(1733,945892580172075521807861014560),(1734,869294795519344656),(1735,14905541226988472623148),(1736,11437229051169768464409),(1737,1540279455770157075),(1738,7637744768021773295756),(1739,936857587298738311),(1740,140204712886460),(1741,269902968788186869195566759980),(1742,1837529677708247086),(1743,14905446628855839596585),(1744,66527232196649),(1745,140204712566957),(1746,77378373745326616365891759),(1747,77378373745326066475860127),(1748,257522057164172478927826354196),(1749,138555176222774),(1750,217897094246462164817825415188),(1751,1589840494832894014),(1752,38387453479834795660148768),(1753,693273021172060340957357342726),(1754,129660762420795607546511374),(1755,114362498031751),(1756,13288743047),(1757,126457663250583),(1758,31133566412661804285370376),(1759,12617996333166320885779),(1760,106115154485405),(1761,1860056473280430142),(1762,9445602264933595340945),(1763,13208332683068297371689),(1764,1679508),(1765,115461861443008313514999902),(1766,14094388902452215398462),(1767,136354073288824),(1768,11474446839726003904543),(1769,6789226070776663449735),(1770,314474552489441286234153910304),(1771,2941239),(1772,1616826354777866278),(1773,4685896367176019271718),(1774,9371702663459204046949),(1775,828746454143139973),(1776,15827450544176243048456),(1777,1031432078888337540),(1778,106390084249003342296252433),(1779,19647258425752038611853334),(1780,106115355779234),(1781,103366442524835),(1782,240188780625111979652970348552),(1783,125731864331660682236395552),(1784,99515802632220),(1785,7674633752568625479820),(1786,38385793119740276307787798),(1787,2535541380471338592508879848054809),(1788,309514328670826706480123846678),(1789,896315842521899142),(1790,1715907196182986784),(1791,114362498031749),(1792,309521885637935051962109394973),(1793,13960265861),(1794,255035295425001063863829135382),(1795,13154820243),(1796,5866771764703707406471),(1797,140754467790909),(1798,12987449133546267705376),(1799,1720444885033402462),(1800,52292129844532700460974216),(1801,170427993604115),(1802,17181941965),(1803,7674633752569565028492),(1804,828761848916754589),(1805,6789217058628868120709),(1806,7261894951168312449307894763348000),(1807,107599010100150317097787460),(1808,66527231811609),(1809,11437445232199360462895),(1810,11437445226701466550279),(1811,13208337187768711651407),(1812,1765480330611507246),(1813,7674638256168252850309),(1814,11806208974138261053457),(1815,828759099801927719),(1816,9445804952208077619345),(1817,14020088513050138124341),(1818,108313439436965),(1819,16711688376),(1820,4219246330294658346999938901147780),(1821,1153045213557817503),(1822,15101100168),(1823,6198822165229935296552),(1824,139104060448988),(1825,139103322013844),(1826,140754468774108),(1827,1540298698834771990),(1828,38388006895680449608409117),(1829,7010591510958125006983),(1830,38388006895683748747452445),(1831,9334921797192467628192),(1832,14647012062338903851012),(1833,57430433512784046031290513),(1834,55314555042511816999641128),(1835,17114800312),(1836,50780751177563630822563880),(1837,6789122482486937452679),(1838,828749752879423623),(1839,8301904129062719357064),(1840,828750302635262087),(1841,37178048044889095188774934),(1842,309514329740872988887919886358),(1843,139648580722783),(1844,8412544059460069523588),(1845,62870636653085369849487496),(1846,272378244514564324466952290326),(1847,6752265023136403062824),(1848,990886487297138836),(1849,1876188),(1850,569509848836932696514374058118),(1851,140753327890608),(1852,1616862093402554430),(1853,29319919527921814285320214),(1854,4612122917624927748118),(1855,940931148534558564588571697184),(1856,114859759342597481028755488),(1857,140752589668512),(1858,8264857501485405077600),(1859,12617969308269216718873),(1860,1802373),(1861,9187491980684071280800),(1862,106389051208817216625811481),(1863,84628054238689389493559318),(1864,84628386437726844896854036),(1865,14093884498192760315959),(1866,8302025739450421870751),(1867,16980418724),(1868,12655038445048104935446),(1869,1153061707239112879),(1870,11806208975237504303121),(1871,99517145022617),(1872,991257),(1873,8121016421),(1874,14765236357),(1875,139103322226908),(1876,1400686560898859058),(1877,1387141674270367764),(1878,15100977309),(1879,991329),(1880,127007553347780),(1881,15369183379),(1882,5903665252851260727429),(1883,11806479192865823432736),(1884,9408708772936409096342),(1885,1013431976714690720),(1886,614076294640315697284754096276),(1887,1153061707440578750),(1888,1876116),(1889,828762947488784519),(1890,9445746397716004724893),(1891,15101173908),(1892,123708816695429),(1893,114362364010649),(1894,828755250437603476),(1895,114360417583239),(1896,127006747459719),(1897,94569275629716),(1898,66527366520920),(1899,123708212846745),(1900,1153061706232479903),(1901,13208337187768711503919),(1902,58035265456530580094386199),(1903,103374594981763241535127574),(1904,140754468741308),(1905,1148521271623147677),(1906,14765236377),(1907,77075699519013497903227025),(1908,38388006895667805359087654),(1909,711654512695975969),(1910,2924853),(1911,1139547609755001016),(1912,139103321694361),(1913,1040432680737775752),(1914,136904298733749),(1915,123709958095008),(1916,103366442524825),(1917,123709689569415),(1918,131407076262084),(1919,981897982155816976),(1920,11806208975238779346969),(1921,2576128490155799620174094440783916),(1922,1878068121399869459),(1923,1062975418825867432),(1924,140754199961769),(1925,711647912471830561),(1926,1139540462862344349),(1927,981897982155882520),(1928,99516138307731),(1929,15237433991631735283737),(1930,1396185707164516383),(1931,9445872497404113436834),(1932,84628054238688839737745430),(1933,716158662683574417),(1934,15385147558008279416877),(1935,1468229559052197894),(1936,945889557857517473086323482646),(1937,869287647553724564),(1938,101167217844357),(1939,106115490029721),(1940,8121024609),(1941,1032535084037082625523725967380),(1942,8121024537),(1943,12617982822367438823449),(1944,100617462030469),(1945,11806208975238779363357),(1946,11806353092076256960529),(1947,66527366414377),(1948,6957495422603290617428008413421590),(1949,869283245211238424),(1950,84628054184646193696636945),(1951,314468810017930061361778638892),(1952,8301827550826086908040),(1953,84628054292732034997731336),(1954,123708212650120),(1955,67102725513416617487417479),(1956,139104932864184),(1957,12986944728738331992096),(1958,1396146124410372121),(1959,6789226074625289691271),(1960,136901412306998),(1961,1139537159830421532),(1962,77379554359468630516039833),(1963,1720444884832075873),(1964,1720444885033402465),(1965,9150292209824074612856),(1966,8486529194685113376822),(1967,14765203589),(1968,136900472389672),(1969,120960239321221),(1970,1396149973036736537),(1971,12617996333166321131539),(1972,1139534415548391605),(1973,93091014645392451370721300),(1974,11363649248705133256724),(1975,262474119257666047147430658054),(1976,2251609936497372893390938420232236),(1977,828750302635278483),(1978,828750302635253896),(1979,14020088513049668362285),(1980,11437445230550093045801),(1981,8301904129062719258757),(1982,15089914069593136472110),(1983,84628054139606348930883592),(1984,1391648023146627120),(1985,15101116612),(1986,14905446623357811671084),(1987,9297848144166145523836),(1988,17614360255191490719705165482711916583),(1989,59847953106111429574983815),(1990,1720444882952626235),(1991,1153045214430208153),(1992,7121267459154894831764),(1993,15237560097920202006581),(1994,76169078833186381616939132),(1995,1153051260939264199),(1996,98530332310453589293457414),(1997,8301904128514842706080),(1998,65894058146388948185825332),(1999,7010591510957521100935),(2000,122105418783589787358388268),(2001,8043708269823003770934),(2002,1135026966690889852),(2003,1135030815786934396),(2004,1144038015041675390),(2005,1035947774888738918),(2006,140751448440943),(2007,981897982156111924),(2008,8043708269822064246824),(2009,1153061707238989983),(2010,828755251309977736),(2011,631425892784817696069005861012),(2012,13134568226422474448932),(2013,9408699767386824523935),(2014,14020088505352482988085),(2015,114859316620739711664037924),(2016,77380661429847974045417676),(2017,14905446628856040955950),(2018,6198808639032118452264),(2019,8301863588420004290708),(2020,123708347064473),(2021,5756032705080064180249),(2022,101167217795220),(2023,13134550211474074664996),(2024,84628054144109948558254087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727956,get4 s2727956 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727956 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6a590c15d1641 0x3c627e9c3870726 0x6ac18d4fd58282 0x11540f781eb0152) (w 0x93413289749faf 0x12cc256831a9fb3 0x5c00980189fb7 0x6a41b34fdd801a)) (q (w 0x21de3a9887686cf 0x13ba7cacf951401 0xa3c1db4fdf8dd6 0x97c5bf4fe1886e) (w 0x3ec25bfc951121a 0x4c7d14fb18026 0x3f8e24d831a9f47 0x3f961cd8efd1961))) (q (q (w 0xd9a7cfc2c91f3d 0x12847f1436782aa 0x57c0b088da8943 0xd9e00a83669fc7) (w 0x2ce265bcfdb196d 0xcec1564b398966 0x3f9e17d8d3301de 0x3fa632d865f1f5d)) (q (w 0x3f9a7f5c329076d 0x2f327f3c0950b86 0x2f9c18d4fed8f5a 0x353c2664fef9fb6) (w 0x20e415682f89fe3 0x2cc62568b309fe7 0x3c3a7fac25f134d 0x37a42794ff78cb6)))) (q (q (q (w 0x4960928fc69ff3 0x3f1e0ad82530321 0x3fee0b0815f1459 0x3c227fec71905fd) (w 0x114c62f4fff8f4e 0x2547da50018792 0x5540ac8a2c9f6b 0x401631289aca007)) (q (w 0x401e2d885bd1359 0x26b2771cee30635 0x402632e86590c66 0x5e2447c88f1d0d) (w 0x197c4d64e87828e 0x40363858720a017 0x3912807c6631359 0x2c747e450118f42))) (q (q (w 0x2a142f74b1d812e 0x40562a2866ca027 0x227a80bc1551151 0x110450b501980fe) (w 0x18c16d501b8f52 0x407e3cd874ea03b 0x3cfa810c51d166d 0x1847a350238dc6)) (q (w 0x40961a987809e8f 0x3b12813c6c114a5 0x18cc8024ec58c6a 0x196432e89ac8c67) (w 0x403e332900ea00b 0x31f422e8709160d 0x188c3188faea053 0x3fc62418ff08c63))))) (q (q (q (q (w 0x14aa3f2c1590fc9 0x40ae29a85390b16 0x39b2816c6f70d81 0x309a736c6530a3a) (w 0x56480b4c278542 0x5640aa889ea02f 0x40c65ff8178a05f 0xbf4819c35b05b5)) (q (w 0x165429950358602 0xf641a88d42a06f 0x2d3437243519eca 0x40e637b8f58969b) (w 0x17047e48b5f1dad 0x2f9e2588be6a077 0x3a4a81ec5af1359 0x326a81fcbc71556))) (q (q (w 0x8a40bc50418816 0x41160d681e8a087 0x13da823c28f1625 0x1b3a824c25d18fa) (w 0x40b2825c5210a3a 0xa4459a502d8a36 0x1bc3de8d8e966b 0x413e1ba8db0a09b)) (q (w 0x41464c1814f13fd 0x299a7d0c4791f41 0x415632390538e7a 0x415e0aa81591131) (w 0x410a82cc7e902f1 0x11543ba50438282 0x416e5a785cc88ab 0x416a54bc289152d)))) (q (q (q (w 0x1a8445b88ad103a 0x416e1d186990516 0x2fa21aaca8706a9 0x90479e4be98482) (w 0x41762e287249e7b 0x3a2a82fc65b1f45 0x32447f48e3b0c62 0x275a318c2590f3e)) (q (w 0xefa745c3fd07e2 0x21ac47350618f96 0x1c0c36048e7877e 0x2a5e54b83baa0c7) (w 0x2cd2832c33b01d5 0x9644b74b35851e 0x41a664d89dea0cf 0x1c8a6accd5913b1))) (q (q (w 0x2040c6506b8e06 0x1aa437986aca0db 0x41be0408a2c8de7 0xa9628a82a50d59) (w 0x41c64e386c9146d 0x262c3648e971349 0x37745264e9784fe 0x2d1604b8b449bbb)) (q (w 0x26f2839c6c91279 0x2d1283ac9e10d92 0x27c65a5077880a 0x319c2504cb583ae) (w 0xfb41618ff298cf 0x41e65ff83be9fe7 0x41aa831c52520c5 0x12c418d506b8b56)))))) (q (q (q (q (q (w 0x41f61c68c76a0f7 0x7bc0d680ad1359 0x23483740ad83d6 0x41fe2d58faea0df) (w 0x22cc7dcc6c51f71 0x420e385871aa103 0x133c842cb3b1815 0x42262408b8f210f)) (q (w 0x1e6c3748f071955 0x422e11a895c9e0f 0x3eea846c2af2059 0xe8c2e644b18962) (w 0x3eee1458a0314ae 0x423e2d4865f0d19 0x357a848c5a10cfd 0x362247bcd7911ee))) (q (q (w 0x3362849c075047e 0xd744924cd987ee 0x425e036817ca12b 0x1fa284cc3a51625) (w 0xa141db509b9e26 0x42168428bd4a13b 0xe8c2408f810771 0x2c861f98b20a13f)) (q (w 0x374a80bc15b202d 0x1b142344dd387e6 0x151e1fd854688d3 0x3d3a05dc40b0175) (w 0xffc0924f4f87e6 0x348e0488d22824b 0x220a850c7a71d05 0x17cc3f148838646)))) (q (q (q (w 0x3cbe2e48f2e8fc7 0x3b8a48fc5f3123d 0x9947f64ee397ea 0x238611888e09fdb) (w 0x412a7b7c4fd1edd 0x1b1418c504b89fa 0x3f367e690008633 0x1732800c6c520b5)) (q (w 0xf4479c45cd8516 0x13f627e8f889e73 0x40a27c4c2631fcd 0x4cc1e44fe78f2e) (w 0xd9a233c4672053 0x1dec79c4367822e 0x3f9e2308fe69e73 0x65a82dcbfb0e9d))) (q (q (w 0x417c34650a384b6 0x188c346505fa11e 0x94c71d50a58cb6 0x91c80b8194a14f) (w 0x102c1fa8932a153 0x4206840883aa157 0x3b144d18c911fed 0x1c6a31ac635049a)) (q (w 0x3ee428386df1dfa 0x3fde56f8f789d8b 0x42b65a7881b0b99 0xf6c857c5e30d79) (w 0x2a9a858c8431176 0x196c80550b3908a 0x42d67d98454a017 0x3fba85bc0810a6d))))) (q (q (q (q (w 0x1af265dcfdb1976 0x232c3734fef9bae 0x232e11a81788dcf 0x393a5b7cb6f0fd1) (w 0x173c29950b987de 0x14842f750bb832e 0x42fe32e8c96a17b 0x249a842d085099d)) (q (w 0x2f82860c23d0486 0x1cbe0a3888f0e5e 0x1a4a447c69914a5 0x388a349c24d2016) (w 0x256624086fb12b2 0x196451480171f39 0x212c50d4f9d8cba 0x272436189caa187))) (q (q (w 0x1b1c51c50c59702 0x1b1c49f50c7938e 0x41cc49750c9925e 0x188c32d8690a0e7) (w 0x3a562d48e94a197 0x295a866c5290a09 0x278a867ca4d0d86 0x28e2868c9e10d86)) (q (w 0x1b0c49f4af795ee 0x114c3ba50d3927a 0x269436189a8a1ab 0x436639d89baa1af) (w 0x239a291c8710a45 0x21c61458b33115e 0x239e39f873713fd 0xeea54eca9d02f1)))) (q (q (q (w 0x436e1d3813d2062 0x2a762e5813d1539 0x3db41df82911271 0x3cae5998f2a9273) (w 0x27a286ecd8f099d 0xdc72150df8e6e 0x390e2888b9d0de6 0x3ec2870c5b10d1d)) (q (w 0x2ca2871c6270c6e 0x1f47c550e5823e 0xb4e169852902c2 0x5e27c5c73913ad) (w 0x50433f88a5914a 0x1c1439150e78c92 0x43ae01b85d8a1d3 0x260c648900b0d21))) (q (q (w 0x284c51f87a51592 0x43be1368d68a1db 0x5040ba80751242 0x1e9431689d121da) (w 0x2482878ca13147e 0x43b434b82270b86 0x284c51f87a50c5a 0x28c43b850f3843a)) (q (w 0x43d64a689269463 0x7ba7b8c5851ee1 0x86287bc0a30262 0x43ee32f90f9818e) (w 0x31c10c858d01d9 0x239e75088e6a1fb 0xbe441c833d0559 0xc2618484989073))))))) (q (q (q (q (q (q (w 0x126631386371359 0x195487fc4852109 0x17840ba51018452 0x189c31b8fdca207) (w 0x3abc4ef51058c76 0x1e843168b08a20f 0x10b421e8826a213 0x10c42218826a217)) (q (w 0x443e1ba8310a21b 0x444663886551c8d 0x24ea889c3a50771 0x1cfc49951159d5e) (w 0xb02473c8e7222f 0x423457651198b96 0x446e48f8d75211b 0x30c288ec62d1ce5))) (q (q (w 0x447e5168c31823e 0x284a890c11f1459 0xe7417d51238e6e 0x43dc61888db059a) (w 0xee41dd84290506 0x24644ae8b330c76 0x410c465884312f6 0x19c1d18a1b1d22)) (q (w 0x51c0bc821d02f6 0x17a42479118a24b 0x245428f131aea 0x299a88cc14707a2) (w 0x44a639b91278e76 0x10dc1df831f09a5 0x14e4285900aa257 0x260c49085c30d1e)))) (q (q (q (w 0x4494896c7370c5a 0x5ec03390431d42 0x51c0bc823f043a 0x4496750912911ce) (w 0x2a1c897ca1b224d 0x51c89291318fd2 0x449639b88e71d42 0x51c5428aa92235)) (q (w 0x4494891511b8c8e 0x124478951239d42 0x5e487687e90caa 0x19bc39b862d21e6) (w 0x1dd2879c4c5028e 0x4496230863b0f46 0x51c0bc823712ca 0x1fa2899d0f3147e))) (q (q (w 0x43cc51f91332236 0x3a848918737224e 0x2f4489650f391ce 0x284c16e821d047e) (w 0x93488f5123947e 0x10e41b7896516b6 0x448c1d084d10852 0x3a241e884111306)) (q (w 0x43cc2f98a3f0c5a 0x286c54388590902 0x239c0a38ea11426 0x17bc2918fc28823) (w 0x29ec6a880410b12 0x7ec0ba84d10f0a 0x104411491010caa 0x20243e188591202))))) (q (q (q (q (w 0x2124543884b0fe2 0x51c3578a1b0902 0x3a845098a5911ce 0x11fc11483a08823) (w 0x3a8420891288a47 0x276c67e44118e6e 0x43b45338d518922 0x28fc3d2862d0e76)) (q (w 0x17cc20884c50e6e 0x437c75088e721e6 0x204c52444119d42 0xe8c4218b331c86) (w 0x51c8978e4393a2 0x17cc8988e90a1db 0x51c50990ed147e 0x104475088e70e6e))) (q (q (w 0x43ce2278de8a1db 0x1244564877509ea 0x13147218f6508ee 0x1cec53387a50cde) (w 0x2a5a721c9b30c5a 0x191c24485e90b96 0xf6415a83d10012 0x2a147b291270746)) (q (w 0x1fac3f48b33150e 0xad62f98a59028e 0x25944c187a30711 0x2fa411b822b1242) (w 0x28fc2f982b502f2 0x26cc4e884131c86 0x1044750814707a2 0xad639b90ed11ce)))) (q (q (q (w 0xad615a8ea121bd 0x240a1c4c7471289 0x421410e82391ad2 0x178431a89270872) (w 0xe8c5038a1b1252 0x12042f8893b0c5a 0x2ccc4ed8eaa8823 0x24ec31684111086)) (q (w 0x1cec4a487a10be2 0x24d41c485f11276 0xad449888e7128a 0x432c6488f0e8823) (w 0x19bc4948f3b1c76 0x25246a887a50c6b 0x239c3d2862d0e76 0x445420882b51262))) (q (q (w 0x43d215ac2b5128a 0xad2208c4290872 0x18ec22a42b58e6e 0x2a5e7ec895691cf) (w 0x40526a8c62d15a5 0x3a844b24e438a82 0x4c00b85029fb3 0x145e28c85170aa6)) (q (w 0x40c0868b291fb1 0x11844a64519856a 0x405675089e89fb3 0x51484b45198a32) (w 0x51c2f98f20a12f 0x432e594895c9e43 0x614582850001 0x17b252dc46114b5)))))) (q (q (q (q (q (w 0x51c6ba9119009e 0x1cdc28c404f950a 0x3a644228b628a33 0x437e32384811436) (w 0x134c267847b1b3d 0x241d180009b3f 0x51c610400187a2 0x43b630787e29843)) (q (w 0x193c87ac5c90bd1 0x1ec43f08112a203 0x172c7b341138302 0x3d9e1248fd68fc3) (w 0x24ea1c4c5190711 0x25141c485f119a6 0xad628c82b50206 0x44c07985cb0bd1))) (q (q (w 0x123c1588bb481e7 0xad639b82b48713 0x236a7ebc6191625 0x39a88ac11b0256) (w 0x5446975119817e 0x15ce2b985d69a5f 0x245647c8915077d 0x1ef26cec8291b39)) (q (w 0x256a88fc1090222 0x447c886495b807e 0x3e067c08a10a21b 0x204a88fc3a31421) (w 0x200442181c51666 0xb4616886c0838b 0x392a891c11b0ba5 0x285a725c6eb09aa)))) (q (q (q (w 0x2762894c9490812 0x20fa896c4090806 0xe9c6ad512f8222 0x189c2e85131877e) (w 0x44d615b8d74a267 0xe8c15b8b6f02f1 0x4442e64b6f828e 0x2ccc40d88bf1026)) (q (w 0x44de1d18843108e 0x44e60bc8bff1d55 0x2daa89dc39b05f1 0x5e289ec405012e) (w 0x8dc086913f91d6 0xee28a0c3a3028e 0x1fa45998a85154a 0x43478c91438fd6))) (q (q (w 0x450c0bc4f198282 0x451612890b8a287 0x44d28a3c10d2285 0xdbc5df5135829e) (w 0x43411b8b6ea293 0x8445cc821896df 0x1faa5ccc0c521fa 0xfe4277487190e2)) (q (w 0x51c5f450fd8736 0x2a1c5428a3ca297 0xc2c18784c2947b 0x27bc21c89548987) (w 0xeac07a8b22a29b 0x53c0a3892881eb 0x453e89b8f789647 0x20743e58d831025))))) (q (q (q (q (w 0xa2c8008fb9116e 0x400615b83a30d8a 0x2a928a8c7311765 0x1d3a8a9c7e9150a) (w 0x40c4409515587e2 0x3d42818c10d046e 0x382c5084f518e72 0x5fa8abc3a32002)) (q (w 0x35d482c5079a0f2 0x4566205901ea0b3 0x3a42523c479148d 0xe8c21c810d11d6) (w 0x4576599883ea2b7 0x2f841ec872d1fdd 0x2c22397c72f0e62 0x2f86316877509c2))) (q (q (w 0x2a627f7c26b2211 0x2a661d183b715be 0x59c4b786551e31 0x10a422f844f1bd2) (w 0x25443ba85f51316 0x18b44e8892f14b6 0x3bb41df515f9fde 0x141c36f81030d4e)) (q (w 0x18b48998e4119a6 0x40c83046a78516 0x1b7c7dc8cd3116e 0x1a9c336870b0e42) (w 0x2b4c499873f127e 0x17d431a8a990b82 0x1dec364828b0e92 0x1bac2148fef0c5a)))) (q (q (q (w 0x257a31ac44f1bd2 0x25f42fa86551e32 0x37a40b38635127a 0x117c23084291fde) (w 0x3cb44964635889e 0x18d43ba46a79d2e 0x18d67f7862d0d4e 0x1fc44c1821f21e1)) (q (w 0xefc6f4883d02ce 0x1314214845f089e 0x25943ba810d1366 0x29244a28a5b0516) (w 0x3fbc316915f0c6a 0x1bac6f4900c8c6b 0x140c59746a7889e 0x3eca52dc00d002e))) (q (q (w 0x301c52946658cca 0x3040744a99950e 0x3bb61c6807d0183 0x3b6278cc6eb0ee9) (w 0x16ac29b50618956 0x457e57b8525012e 0x1b328b0c1472271 0x32c28b1c6270c6e)) (q (w 0xe6c7f951658736 0x435c3a44ff38616 0x62458e8504a2cf 0x3d7c15685d30236) (w 0x66c3674b1d9f92 0x51c397419b833e 0x1a328b4c2b70e5f 0x11d47b245b58b6a)))))))) (q (q (q (q (q (q (q (w 0x45ae1be88ec88eb 0x410a8b6c517165d 0x455a84dc47f2136 0x9ac81d516f9fee) (w 0x1b7c67d8e3ca2e3 0x1bdc658871b05ee 0x33ee2e086991582 0x199676c866520f5)) (q (w 0x19ec3f18225124d 0x45ce1b884d0a0f7 0x24c47ec823712a5 0x2a844e78b62a2eb) (w 0x45ca4e7c491029e 0x16cc36e51738906 0x431c3a246dd818e 0x45e61c6831aa2ef))) (q (q (w 0x240a743c2371d0d 0x44a8bdc9270476 0x24c29947e18fc2 0x45f604985388a67) (w 0x45fe13383ef09e9 0x22526f5cdeb131d 0x46061248d33197a 0x23e230fc8330c3d)) (q (w 0x20ce1458a112262 0x3442898c0731985 0x1cc6174d1180e6 0x460e6ad8812985f) (w 0x461621e837709a5 0x461e3bf83570df9 0x179c2f4804d1edd 0x462609385d8809b)))) (q (q (q (w 0x462e2dc85ad1f61 0x44a8c6c4930f09 0x2c0462c518f804e 0x17644ee8192a323) (w 0x3b2e2888ecaa327 0x1eda728c1491ca1 0x16b45cd5195808a 0x3a3e0a38e8ea32f)) (q (w 0x466608781070f81 0x227a85ac78d2169 0x1e8c87e519b817e 0x24fa633c45b18ce) (w 0x433429a50fd856a 0x309c04b8eb30a22 0x35d435985ec984f 0x1b0c50550cd950a))) (q (q (w 0x349c009519d941a 0x44cc29a858b0a56 0x467e28880971d96 0x43a686a838721d1) (w 0x9ca8d0c1210ba5 0x9fc5ce4cb7996e 0x46968628744a347 0x39028bbceaf22ed)) (q (w 0x469437491770c5a 0x419e83389c09c83 0x286a8d3cea1125d 0x329c88551a9828e) (w 0x14e402b8530a217 0x46b64018948a357 0x3cca8d7c655139d 0x2bdc3a24f338872))))) (q (q (q (q (w 0x38928d9ceaf2363 0x3e8441187bd1ca2 0x53c6024e2588f2 0x4d446b51b58caa) (w 0x2b4c2608fc8a36f 0x446718b1ca373 0x18b42e091b916c2 0x4062671d1090f42)) (q (w 0x338c86950198236 0x338e72091b30e8a 0x46ce2d585b70019 0x17b2671cea119c5) (w 0x36fa8dcc1450a42 0x98c6424dbf8b96 0x3abc8cf893a990b 0x338c88e8ce31c82))) (q (q (w 0x44542e94ce39d42 0x467e24d84269c83 0x1b0438987110ee1 0x390429482cd0a6e) (w 0x41c48af809722c6 0x3906750893a8e27 0x338c75787450e26 0x1dd418b846a8e27)) (q (w 0x3bc42e08b61163a 0x11ae31687a12212 0x24b43d085c121d1 0x2c763168cd3025a) (w 0x46c0c3850515f1 0x1e84584890b19a6 0x2d863168f5f1d2e 0xad45b08fef08d5)))) (q (q (q (w 0x11ae67187130e8a 0xd6c36085291bf5 0x43543828cd30e46 0x18b474b87a10b82) (w 0x2d847508b1c96c3 0x338c389874508d6 0x1e8c509446b95c6 0x443450847138f36)) (q (w 0x8f45e94ae39026 0x1eec4164b1d8872 0x3a647234b6186fe 0x191c2f981470da2) (w 0x8f412289048da3 0x134c5748a1099c7 0x26fa574c23d0872 0x3f82723c9d50902))) (q (q (w 0x2cfe1d1837b167e 0x3a5e3ac84890f05 0x357c45988f11c65 0x357e36c86d30516) (w 0x38da838c08d1bbd 0x111c5d650e987e2 0x457e11b910d8c36 0x1aa401b86ed054d)) (q (w 0x327e1588c9ea377 0x44a8dec755176a 0x6043db887b0c2a 0x1ec40a583da8227) (w 0x1b9441088c7193e 0x38cc3b28563038e 0x2a1c0848111237a 0xa141458f3310b2)))))) (q (q (q (q (q (w 0x35041d1822317a6 0x2a3c11183a317aa 0x29020a5cf3310b6 0x188434741c78f4e) (w 0x197c87042858cb6 0x275423f814a9043 0x8f430d8c2d130e 0x2bc43398bc68297)) (q (w 0x20d43e58aa911ea 0x2862b280a08ce7 0x159652089991495 0x3d0421283990635) (w 0x41f487d80c70426 0x37a2212c2690b5e 0x32e464a81670896 0x261c5358a0282cf))) (q (q (w 0x117c3bc48c7942e 0x40447f947798de2 0x188c58c87750dd6 0x39cc31a4a6b8f4a) (w 0x19bc23589e914ce 0x1cf453587a51632 0x26ca31ac6230e72 0x18d639c863508d6)) (q (w 0x188c31a84e10ee9 0x188c58446358f4a 0x27a2311c6350f4a 0x29ae7c5863588d6) (w 0x11ac65cc7391365 0x319c7f98f189e67 0x21c2633c62d0f4a 0x319c4e890f10d8a)))) (q (q (q (w 0xad45358a53021a 0x259431683d10f4a 0x131488e8a4904ca 0x9e410e89450cde) (w 0x3da439c846b1e66 0x1d47bf42798c5a 0x268c2a98a5a90e3 0x1e947618c910c5a)) (q (w 0x9e41f7826b0c46 0x11042248d4284f3 0x1f8c323855d03ae 0x1ffc455867b0d02) (w 0x17cc0bc87eb0fe6 0x2ff2311c2370c32 0x7c0bc4a5b8c52 0x14843974a6b82fa))) (q (q (w 0x29ac3e0472f857a 0x217454387ed0276 0x36433f4bfd90b2 0x3c4c3f488a102fa) (w 0x5f2633c5f3028e 0x4ec1ed8a6b232a 0x3794455884b0fe6 0x20a463386450a7e)) (q (w 0x10fc21783751046 0x17cc73e84cf09a2 0x1143674c67828e 0x1914535817d1bca) (w 0x1fb4453813b07b6 0x21744308a871e26 0x17cc73e8c6710b2 0xe6407746cf828e))))) (q (q (q (q (w 0x9b40764c678b8a 0x350e049890e9923 0x29f2799c45f1579 0xfbc7f6444f889e) (w 0x3da6222909c94fb 0x11c2079c7e101e5 0x14fa3f0c1df0846 0xdd44124f7f8c22)) (q (w 0x110458083c89fe7 0x2162808c3af0852 0x10e40244dc39b86 0x438621d8048a13b) (w 0x11d2878c23f18b5 0x49c65b44758746 0x64c14d84db01c6 0x2c846e98f4f1d86))) (q (q (w 0x14d4815806300c2 0xfcc2888c271d96 0x2fcc1e440e3812e 0x19cc5e9429b87f2) (w 0xe8c145843b1422 0x3fdc5d746738902 0x1ce44544c278902 0x440058015196f)) (q (w 0x225433989b69ba7 0x326c5a2879b1342 0x4400580150e9e 0x10ac45f8cea8ce7) (w 0x2894613884706ee 0x102c44a828b1ef2 0x4400580150ce6 0x9fc4ca46738902)))) (q (q (q (w 0x26ec3398dd2984f 0x4461388dd1132 0x19ce39a80150016 0x19cc4d487371365) (w 0xaf414a46739366 0x1f2c5e08d171ef2 0x1d8c47a88631096 0x374c24087510746)) (q (w 0x1cdc46887351376 0x1b7c37489b70876 0x9fc33989a50d56 0x309c46e88991336) (w 0x5400580111366 0x1cfc4544295925a 0x4400580150902 0x94c74989a08ce7))) (q (q (w 0x40c42c818f1552 0x427c266896d0272 0x237421d8a231bea 0x2d1417d83ff06de) (w 0x26dc140827f012e 0x2c00a801108d6 0x1b245ce89a48503 0x9fc3a28281112a)) (q (w 0x19cc00580150022 0x5439f88a91352 0xa064d480110016 0x26a4140873b113d) (w 0x4400580151132 0x2e7486b87448503 0xa0413fc6af04fe 0x2c4a140c295125a))))))) (q (q (q (q (q (q (w 0x212c1ec42958b06 0x1aae83b898a8ce7 0x188431585a90aa5 0x323a2d4c6910d2a) (w 0x19642a9899b8c56 0x16a63cc85a90cba 0x269631587ad1611 0xa045a2c4091c6d)) (q (w 0x9fe13f89b3125a 0x309e4c783fb19a1 0x323e4c7845b1bd5 0x20fa2d4c26b0b51) (w 0xa4459988af18e6 0x20d4856883a98e7 0x101c3a74cd18746 0x17626f5c7ab1a2f))) (q (q (w 0x9344a74ec38c5e 0x134c23f844112da 0x1a424a7c21d09a2 0x10ec58b496d8c42) (w 0x18bc2e84f4f8746 0x427e3228b129fef 0x3202856c6170c22 0x9ac56d4c818672)) (q (w 0x44761168b3c95b7 0x17aa8cac2291679 0x12a423851bd8e52 0x43ba8dfc4210616) (w 0x4ac2ea50ef8f5a 0x470e08387b4a383 0x387634c8edb1c39 0x2f6a8e2c07d2231)))) (q (q (q (w 0x1ce42068dfb1d82 0x13144dd87a70e9e 0x2a3c3b451c78eba 0x164c8e351c990b6) (w 0x18ac7d48d310a4e 0x30d450851c78c42 0x316a61acb33151e 0x2a3c7df4c5b848a)) (q (w 0x16f46984fbf9666 0x11e485645bd8b62 0x133c340867f0696 0x1b146b550ad89a6) (w 0x1e6c6bf51cb8d32 0x473e01d85d4a39b 0x474676084031cd2 0x3ed4189805f05b5))) (q (q (w 0x78c817847104e6 0x316476685470d16 0x313c39c83c9158e 0xa7414b84030e6e) (w 0x27b440191cd23a2 0x29c470e8b129007 0x290c50b85f30486 0x1d4c3aa8c9b0f52)) (q (w 0x1d9437186e10e52 0x2a145a788f10ed2 0x22dc45688b310c6 0x1a645198a610d46) (w 0x11f4370880e9c3b 0x42b432287691a92 0x23c474084cf09a6 0x22cc43190cd114e))))) (q (q (q (q (w 0x23c645b88ad116a 0x133c1ed82bd17f9 0x1914426853f1f42 0x17cc0a38a87219a) (w 0x15fc4074bfd8486 0x42b46a4867b08fa 0x23a445084cf09a6 0x1b8c3708bfd10b2)) (q (w 0x90c73e88f10d4a 0x1ea45218a170be6 0x141c5348e1d1936 0x10a40a3860f0eda) (w 0xf2450185d30baa 0x28cc530874f0e72 0x100439b8a570d32 0x35945fe48f1949a))) (q (q (w 0x1fa41a58623151e 0x39f460d8dad0fd6 0x90c30d88cb0882 0x51c5218a170be6) (w 0x2fec5018c9b0f52 0x28cc530874f0e72 0x31d2311c73714ae 0x11e445788ab1ad6)) (q (w 0x306c3f587f308fa 0x1a6446584411b5a 0x8dc73e8c51046e 0x1ce450181471466) (w 0x1fcc7488c5097fb 0x1e9c5218bfd1186 0x2ff639c8a03028e 0x319260dc61d1625)))) (q (q (q (w 0xa0c5fd8bfd0be6 0x1d3c311873714ae 0x23c4081813312d2 0xa7c52684010506) (w 0x299c401894913da 0xce41e28ed28c47 0x23c60338536878b 0xc2c198833d1211)) (q (w 0x1d342ea8e3517fb 0x1d364f683c30e6e 0x1cac30d901b0ec9 0xadc1ec874f20b6) (w 0x1fa45478a870d96 0x4cc0bc89690fd6 0x51c2f983c90206 0x35964ea89ed14ce))) (q (q (w 0x35946d6c7391405 0x188c1e2874d1292 0x1d3653389ed1006 0x285c4b483fd2051) (w 0x25243a68243046e 0x27b44018623078a 0x1a6463543c594ce 0x3ea4478474d856e)) (q (w 0x18848e38a4d1692 0x174c7608a690a0e 0x27543658cd30baa 0xa0c1f583c31406) (w 0x290c77a8a171936 0x27b44018623078a 0xec15543c594ce 0xaaa311c5d903fa)))))) (q (q (q (q (q (w 0x188e31180371ce6 0x14c470185110555 0x29a43108fa9238e 0x200e1d786230c5a) (w 0x36444c382591c75 0x280c52b83a3056e 0x20d48aa8737150e 0x111c50b83bf0f56)) (q (w 0x25a4534810d1006 0x1884317862d1a62 0xebc14186230c56 0x3d32401c94913aa) (w 0x280c52b83a3056e 0x27548aa8b498e6e 0x3eec7608a4c98d7 0x22fc1dd8103021e))) (q (q (w 0x211c1d18b331036 0x1cdc6358a031086 0x275414187a922aa 0x17cc5b74c6b9292) (w 0x31ae6358a1696df 0x1ce43658b6f1405 0x290c4a489d512d2 0xadc57a48039006)) (q (w 0x210c39c8b4895eb 0x18ec534843b1f7e 0x27541418c6b1006 0x200e533860f1292) (w 0x188a5a4c03b21d5 0x5f2311c3af1006 0x200e0a38baf17fe 0x34ea5b7c12b239d)))) (q (q (q (w 0x2dbc15582a7067a 0x46c8cd4bff875e 0x31ae127818f01ca 0x14e25e9c43b17a5) (w 0x2ffc3114d3ba366 0x65480c81908c47 0xbc0cb4bffa05e 0x2ffe1298bff0256)) (q (w 0x280c67683a317a5 0x261c118873919db 0x45645344d659486 0x359682082831aca) (w 0x359450b87a9189d 0x40ba6b2c62314ce 0x38760c985d50076 0x74a71ac37b1f41))) (q (q (w 0x1fec30d8ba3083a 0xe8c1bd8fa117f6 0x133c269883d0fce 0x10e41df8b3310b6) (w 0xdbc7178e12883b 0x249467184d3083a 0x2ccc543885b1cba 0x285c21c83bf106a)) (q (w 0x49c8178969157e 0x40c08d812b113e 0x298439c8a031c3a 0x25c0f8840b0506) (w 0x35943a790411486 0x10763118a670816 0x2a1447a91bd0ec1 0xab2671c8350f96))))) (q (q (q (q (w 0xec7608d6597fa 0x359270ec3af0baa 0x34c26b2c3af0a22 0x149c2b481370c52) (w 0x40ac29a8539001e 0x387401b8d650ba2 0xebc39b874f05ea 0x188c20e8c511acb)) (q (w 0x90c6324c5194ce 0x38be47a8fbc9c3b 0x3a1a632cc651ac9 0x2cfc1ac4e878be6) (w 0x29ac5c981071c4a 0xe8c0a3880302f2 0xb745198a611b5a 0x2cfe21d8a85150e))) (q (q (w 0x29ac5c981070581 0x51c401817907b2 0x28cc59f8dad0746 0x10ec5428a8705ba) (w 0x17cc1a58a4d0506 0x2fec21d8ccf09a6 0x20f459987f110b6 0x25246b28e1d106a)) (q (w 0x188c20e8c5118ca 0x2fe259fca67078a 0x2cfc6d68baf0876 0x10746288d650506) (w 0x2cfe53383c50c46 0x38943e88e2d00f1 0x41c5c982c10f6a 0xf640bc817d14d6)))) (q (q (q (w 0x2a1c1d185f3028e 0x20f43f88835150a 0x216c26784d30696 0x28cc5308baf1666) (w 0x387416e82831292 0x314463289491aca 0x188c39c8a03083a 0x192160ca67078a)) (q (w 0x39ca032c0cb0a4e 0x10e453489690c76 0x314459f82c10876 0xec71e42c1878a) (w 0x1d1220ec02f078b 0x18842e946239bba 0x1f461ff8ecc8f6b 0x2cfe0868447077d))) (q (q (w 0x290a5c9cea10581 0x14a46cb4bf99d5e 0x31962888e0698a3 0x39c2628c5c518a1) (w 0x1d1c1604d658c5e 0x277408d8ecc9b2f 0x2c8476b803b1b02 0xfcc4dd84cf08ee)) (q (w 0xefc8d64b219406 0x38765c982830206 0x38740c983c516d1 0xfcc590885b1666) (w 0x2e4c4a480971406 0x1d943078ac6878b 0x379c4f68a8f0e56 0x231c0a78ced10b6))))))))) (q (q (q (q (q (q (q (q (w 0x11042628283130e 0x231e1e8846b14d2 0x227c4cc890b219d 0x40bc4d387450236) (w 0xf144638253083a 0x365c2f88a43012e 0x29a42208b931292 0x227a1e2c2c108d6)) (q (w 0x27144cc88c78102 0x2fe43118b219d66 0xb045c98949078a 0x377475988c6878b) (w 0x188e01780970e8a 0x33b21b3c24706cd 0x3fc4c38ecd07e6 0xce419d81ed0352))) (q (q (w 0xa0c56389ed055a 0x2fe207fceb3024e 0x29a407f81ed8c5e 0x33b44f640ff88d6) (w 0x290c7fa812513ba 0x462459389871d5e 0x49c2358a691376 0xa0c07f889f03da)) (q (w 0x10745fc40ff8c46 0xb045c9894901fe 0x320207fc3c512d2 0x290c3178d6504be) (w 0x4963a381270be2 0x25241e2896901fe 0x252207fc2c11726 0x4961608b93024a)))) (q (q (q (w 0x39c19880330165 0x34c42de80c701da 0x38421e2c62b0c42 0x227c51082a7017e) (w 0x40bc0c7811b025a 0x290c04983c51692 0x88c11e8925130e 0x252409289690472)) (q (w 0x49607f821d1726 0x2cc156856d1d95 0xffc8178c6b0676 0xf145ff8b4905e2) (w 0x24944c38a430122 0x25a411c8223047a 0x8b449243c5843a 0x40bc0fe8f89130e))) (q (q (w 0x290c17582f107fe 0x1d1c2f88197031e 0x7f61e28127043a 0xa640f4846d03dd) (w 0x11ac0fe8033053a 0xf14093821d098a 0x261a019c3c503da 0x9141168a4317fe)) (q (w 0xcc17a8091124a 0x252416080ff024a 0xdc43f40339726 0x4961358f2281ff) (w 0x227c643839b0401 0x9ac07f81250236 0x25240198a17080a 0x3fe1608bf91726))))) (q (q (q (q (w 0x4965218eaf0581 0xbc44f8eb30551 0x3c9c72f8e610672 0x3fc4f691ad07f6) (w 0xcc50b812504d6 0xaaa019cb931292 0xcc20e83af1642 0x2e4c4a480ff024a)) (q (w 0x110411c84d28067 0x9c08387bc81ff 0x3f841dc8fa1057a 0x1f2c7b283d9175e) (w 0x4960a383a31096 0x146c73b82f715f1 0x230c34f8cfb0dbe 0x41044a48125116e))) (q (q (w 0x326c34c8a3314c2 0x4963d387391406 0x4944ea834908d1 0x2f6c37b8efd0a0e) (w 0x170439c81bf1406 0x49652686af0f4e 0x388c4318a47199d 0x1f2c1d183b91096)) (q (w 0x17c81a41ed8876 0x102c04b8ecd05fa 0x49452181ed1292 0x1abc3ae8a3314c2) (w 0xa441418fe107a2 0x27541dc8103175e 0x29341d1843b1422 0x3b3c81a41258f96)))) (q (q (q (w 0x2ec04b871905fa 0x1ce43a785f31292 0x2ee36586af0066 0x2ccc67584792161) (w 0x49450886e31186 0x27b41d1843b2002 0x252434c86c5132a 0x280c2f98a4d056e)) (q (w 0x1ea439c8a17173a 0x1b2c019874f20b6 0x470205dc0bb13aa 0x17c453341258a26) (w 0xcc5ce40bb8176 0x7f6093896883db 0x24941be85d515d2 0x7b452685390b8a))) (q (q (w 0xe8c894840b13aa 0x100c4f687391406 0x252405d85f114ce 0x18a42e942018be6) (w 0x2ba44b481270583 0x1714698892506fa 0x27540f68a4d0b56 0x280c1d191290816)) (q (w 0x299c20189ed0e72 0x17cc4a480bb0be2 0xdf4817909485d7 0x245c5348ae90296) (w 0x28cc314862712d2 0x2d420a5c3a313aa 0x1b1434c8469056e 0x46c0a585d285e3)))))) (q (q (q (q (q (w 0x14942948d31113e 0x14dc28d82f114ae 0x141c289850b05d6 0x27540f68a4d0402) (w 0x100c4f691290816 0x299c39c8a030176 0x52e2f989490be2 0x10ec7df885b18b5)) (q (w 0x2ba44b484fb14d2 0x24942e9837d0c1e 0xe8c0a5818b0126 0x27544f68a030516) (w 0x102c89484030e72 0x17c42f98a671292 0x2ee0f68a4d0176 0x10e44b484fb14d1))) (q (q (w 0x49c761414b8876 0x8061fb819083db 0xbae190831f077d 0xe8c11a810d17a9) (w 0x2bc42c3878085e3 0x4240258aa90226 0x2c5c30e8859004e 0x30b42678bd317aa)) (q (w 0xbc43a883a3171e 0x3a72089c4410902 0x1e546b842f1845a 0x15042a5863c8693) (w 0x10763238dd4878b 0x174a236ce6315b1 0x15b6307861b1602 0x16bc2dec6211f5d)))) (q (q (q (w 0x3fa434a86910c47 0x21fe3d382531336 0x231e67a8bab15e1 0x245e0b5912d1712) (w 0x34a510c8451e29 0x39e433540d386d6 0x2c868e480fe948f 0x2c9e22084851721)) (q (w 0x326a5a4c73513d9 0x18b431789eb122e 0x245e3078b490c7e 0x44725a8c2691ad1) (w 0x1e9c5844b6986fa 0x2cec1784b93922e 0x12445c98b4115e2 0x26f45a4863f0cde))) (q (q (w 0x243c43f89712082 0x3e2c48b87a716a2 0x44240c485d296a3 0x2d444f58c9b122e) (w 0x44746a889ea922f 0x21fc4b8873513da 0x243c64d912d06fa 0x41044de89171256)) (q (w 0x34fc33e487f8f4e 0x16b481b8c44922f 0x172c7544b51811a 0x14da5c9c3ab1c26) (w 0x134403388591942 0x16ac625836f143e 0x10a43ba86271f5e 0x254c37b823d2112))))) (q (q (q (q (w 0x191c69384fb168e 0x1a643cd873513da 0x27ac43f89df225a 0x1d0456e82b70d8a) (w 0x2d1e2408b48943f 0x1da50fd12d143e 0x41646ba81031142 0x191c4a985f3046e)) (q (w 0x2f844f68fd913be 0x101c4de82b70e6a 0x51c3cd8b4713b2 0x3c4c45087e280ef) (w 0x229c45a47e38be6 0xadc6968a46968f 0x2eae33588c31096 0x27825fcc7390819))) (q (q (w 0x27ac4f18f07143e 0x1cdc5fc816b1712 0x184c825891e943f 0x3d2c5508953020a) (w 0x3f6482c8a6b0cf6 0x1fa4450917500ee 0x277c2f9864710ae 0x1cd44f689e50c62)) (q (w 0x1e7c39b89e3056e 0x3a2c0a389eb137a 0x1de50f84091262 0x273c2f98be113bd) (w 0x24c403b89710caa 0x287c3cf8e8b0812 0x407c39a89ed13d6 0x1e74770407793d6)))) (q (q (q (w 0x17cc0dd89df0852 0x101c4e7893113b2 0x1ce44eb82dd15ba 0x19544f5874100ee) (w 0x2162318c73513da 0x18c44ec879f980a 0x53c32a901f080e 0x275c39a89ed12e2)) (q (w 0x18c64f580770e72 0x18b46938aa315a5 0x18c40f889eb0f3a 0x24c436889d88c63) (w 0x27b480f9159080e 0x278c39c89d70e6a 0x277c03b89eb0e6e 0x1c09b40778c62))) (q (q (w 0x212c45e8bee8c63 0x3b045eb8a50939f 0x24043c386f7173a 0x124432a8c0d1096) (w 0x42842868aa293cb 0x17044f2897104b2 0x21fc49880770ea2 0x3e2c15b87ab1f16)) (q (w 0x27966f589e3137a 0x25c455182592141 0x19ac461884b1e2a 0x17040df8bdb0dee) (w 0x3e2c15b89e513c2 0x1eac3ae8deb137a 0x327a3d5c9e300ee 0x340c82449e18752))))))) (q (q (q (q (q (q (w 0x1cd44f449e584ba 0x212c3e48ede943f 0x1bdc7ac890111fa 0x243c1cf85c50e46) (w 0xadc42b87e917d2 0x26f403b873713c6 0x287c4f68647080e 0x24c42f98e8b028e)) (q (w 0x27a43d489e90812 0x24044e788fc8813 0x38dc4f449cf8f02 0x10a420e44098812) (w 0x11743828b0694a3 0x279c53a4be198fa 0x32541c58c7c93cf 0x279a5f2cbe50496))) (q (q (w 0x1eaa5f7c647028e 0x27a420489df0e6e 0x32aa204ca1f13da 0x16f23d5c38b0dd6) (w 0x229434045bd837e 0x34e2cd80d2914b 0x441c2cdc5690c45 0x166e2cd89de8c47)) (q (w 0x1b3a5fcc623143d 0x12043c046cf8486 0x1dc7498f8a97ff 0x191c33e88a11552) (w 0x8f43148952981b 0x167c5fc89ed181a 0x27644f4859b0c1e 0x15a483f86230812)))) (q (q (q (w 0x27b474989d68b37 0x188e03b87350e72 0x2c4a5fcc6ed0d51 0x1e8c3d54c0d94e2) (w 0x312e08d88dc8f57 0x1e0a3fac39f0fe9 0x166c3484c6ba30e 0x1e5c3874c818d2a)) (q (w 0x3c6264fc71f0e4a 0x1eb47184ca18f46 0x4ac66b4ced873e 0xc6095803099af) (w 0x33ee133839f01dd 0x2d2a681ccf51859 0xd4c4134b4b824e 0x2c4c21f84949a5b))) (q (q (w 0x1e0c70783571f1a 0x215642688550ea2 0x4112318c00f0c61 0x1e5c6be4d658c52) (w 0x35c63c68e149ad3 0x44326bec4811e69 0x96c0594d978ea2 0x2fc26eac0e901da)) (q (w 0x251a5f8c8af151e 0x470a6eec9d30816 0x2a1413d4de7821e 0x9ee323867f1552) (w 0x3802708c5b92389 0x8c2844e01847a 0x149c6fd8ec08a13 0x6647884e15971a))))) (q (q (q (q (w 0x2d406181f51136 0x146c6ff859d02ca 0x202433586bd0dee 0x4fc4238849117e) (w 0x261450a847f183a 0x1a1410e825704da 0x18ac3108fa50d12 0x1ce450082b70d32)) (q (w 0x1cdc52a89d30d8a 0x1a2c5798d7f128e 0x12043c58a688187 0x51c2ce83db040e) (w 0x2a1c5a7866b0dee 0xb946de88150a36 0xadc262837d04de 0x251c49180750d8a))) (q (q (w 0x7d46b18a1483eb 0x28044e98d7f0186 0x1a14317873915e6 0x18ac3108fa50d12) (w 0x30e345873714aa 0xadc89b83a31b21 0x45544e989471402 0x285455c8deb04d6)) (q (w 0x1df47b541f58cde 0xdf4145810d00ea 0x280447689848d13 0x1a244a38739214e) (w 0x1cdc52a86c506fa 0x43424084748d13 0x280439a8ddd14d2 0x10e44e98f090e9e)))) (q (q (q (w 0x942b0819a8efb 0x33e423481d703a6 0x20f440d88b30fce 0x26140868f6b1076) (w 0x248c1348257128e 0x1df4362828b0d12 0x29544f581f50872 0x28bc52e87370186)) (q (w 0x259c345860f043a 0x18847d2857b0c5e 0x8a44a540258c56 0x2464116897a8187) (w 0x7d628b86a88337 0x207c27f85011f25 0xc8c37e88cd1056 0x161c2fe834f0ac6))) (q (q (w 0x13345e38e331a82 0x216c47a87830f02 0x20d459987cb1552 0x13fe21d87510eba) (w 0x140608d812b0a91 0x145e310862b1f61 0x46da344ceaf138d 0xdf407f468b8242)) (q (w 0x1df62888bf88dfb 0x28be28285030a69 0x1da41a5855b1625 0x3a046a484d3099e) (w 0x15042a2866697f3 0x344484b87b68ccf 0x468c86c91669a93 0x235a6c8ca790ef6)))))) (q (q (q (q (q (w 0x17c42fa89a10b52 0x5400580111b22 0xc8c3b145a994f2 0x383a6c8c43f099a) (w 0x26b270eca7506ae 0x2cf2718c6210c56 0x2b2c5e34b3d8446 0x398e2408441099a)) (q (w 0x2f22738c1ab042d 0x1e5c8304bc98746 0x3a0631691629cf3 0x1a2a050c32d0141) (w 0x95c87d432d825a 0x16d631585b48d17 0x113a745c7ad22e1 0x1e8c655444f893a))) (q (q (w 0x3a462f9914a893b 0x17326cec6d51b39 0x1be473645cd8746 0x32ee1248cba9cdb) (w 0x392a353c7a30d4d 0x1eb40b34e4b8022 0x3aa61be909282cf 0x436a761c22b21cd)) (q (w 0x51c82c4ecf820e 0x3b5e324907a9da7 0x109213ac55904e9 0xc147f944258cbe) (w 0x156632487e2860b 0x2c823a6c6c50e99 0x17cc88d47e38882 0x32d61108cb49643)))) (q (q (q (w 0x203a419cb331065 0x35e442a4305860a 0x21566a38bf8901f 0x2fe64bf86c312f9) (w 0x351e52a86c31495 0xbe21a4c5c10691 0x467a6bcc39b07da 0x3a0a0d8cc7d0362)) (q (w 0x3b863d68edf84d6 0x3bd633783d50d1d 0x9ac77086071611 0x3c4e21f8e2c9e13) (w 0x330c1d686d70a7d 0x38cc0a2813d028e 0x14fc36986d9060e 0x1b244e943079986))) (q (q (w 0x15c45ed43ad9496 0x16762d7859c8ae3 0x12d236bc61b1559 0x1e545ab44b58616) (w 0x2ab63a28a648db3 0x2d5e51b84691471 0x3c663a985fd0ec9 0x6ea3cfc79f1355)) (q (w 0x27da0ddccdd1676 0x1a82791c14722aa 0x35841704f35863e 0x2ace2238ab29ac3) (w 0x36a2708c0ab1c21 0xb8c6688023003e 0xe8c15b84eb175e 0x1c7a00fc28b0d32))))) (q (q (q (q (w 0x216436f8aa91a12 0x34263a884cf17ba 0x8d4240814d17fd 0x3d3608f85d29b53) (w 0x37ca74ec2391d39 0x370c4d54df38b8e 0x11ac4e949ab890a 0x25b632d896c9f13)) (q (w 0x1c3a7c5c2531f4e 0x39dc2cb86f50616 0x2be45c682f717b6 0x3e360df85c10e6e) (w 0x26643948dcd0ae1 0x130402b85ef1c7a 0x1dec2e08f8d0a36 0x240442487c30c7e))) (q (q (w 0x71c7c9c7371096 0x51c33784811936 0x3e9c2068c9a9f4f 0xf442628ea114ca) (w 0x3e9e4a389eb2352 0x12f26f0cde11079 0xbd45ce4fa9840a 0x2b4c0128a4b0aca)) (q (w 0x1cd45348fa72142 0x10042038a150816 0x71c64d83f51402 0x3e92012c9d30cde) (w 0x1a5432d865f0c56 0x3e2e1298f8b0d2e 0x292c2b2818b1d81 0x17343628d829f4f)))) (q (q (q (w 0x295415b8fa71026 0x2ccc40d88bf0e6e 0x19bc5538843108e 0x1cd45348491004a) (w 0x28041d18f8b130a 0x326c20189eb07ee 0x2f6a7c5c66f038e 0x3e9e34d866b0dee)) (q (w 0x385473986211f49 0x211c45f8fa71496 0x120415b81bf07b6 0x1cdc2e08a6914aa) (w 0x26dc0a381c70e6a 0x326c20689470cde 0xb747c583d1098a 0x8fc60741c7804a))) (q (q (w 0x43c2e64e1580ea 0x206c4218b331026 0xf647d3c847117e 0x1dc1fe81669f6b) (w 0xf644c28ab90746 0x71c50a89b71e2a 0x29a401282b70cde 0xb46f14ab98e6a)) (q (w 0x292c2b28ec10a22 0xff44f583a31f4e 0xb743378ab91936 0x28547c58947004a) (w 0x3e2c4a38147038e 0x9439b8a54804b 0x71e5af8e3c804b 0x3a92012c0251b55)))))))) (q (q (q (q (q (q (q (w 0xf9c67943fd8c5e 0x4ec20d88789573 0x1eec3d883a901ee 0x9c1948a5f101a) (w 0x22bc34c8fcf1ae6 0x6b4312860c81ef 0x106e3108e728277 0x18961fc829f2275)) (q (w 0xc623d8c6b715d9 0x23c0014319856e 0x1fcc455827a8007 0x2a46334a5f8fd2) (w 0xa86150830099e7 0x38927c5c36b01d1 0xa1c3a64e259c46 0x3e1e0468f868e9b))) (q (q (w 0x3e52429c37d10a5 0x3eee55c8f9582ae 0x9cc2e2839d0e3d 0x1bd41e287e50e1e) (w 0x37245638a1d18b2 0x265425a8297053a 0xbb472b8a270792 0x12d61ff8737004a)) (q (w 0x29a27ddcfbb1401 0x21648da8fe98e76 0x351c1e4842914da 0x289c7dd8a150e8a) (w 0x12d453283ff12ce 0x25c72f4fbb930a 0x1f9272fc3ff05da 0xffc72f8fbb1e4a)))) (q (q (q (w 0x1ea46bf47d18fa2 0xeb43a14e5f94ca 0x1f4452085f11d82 0x280272fc26b1cbe) (w 0x398444d4f259f2a 0x397c7cac99f1912 0x31941534e5f8fa2 0x1df45ce80891136)) (q (w 0x29541d6851118a2 0x144429c89d30d8e 0x3b023bec5c5075a 0x14d4294889b006e) (w 0x14445ce8eb31f0e 0x1fa45908fe898a3 0x290439f8a011d22 0x251c3be89230b82))) (q (q (w 0x274c3638a5518a2 0x1cec52a4c65875a 0x1fa27ddc9d30d8e 0x3eec5348e911642) (w 0x31444a3877d1246 0x1b1c52a873f1402 0x3e923bec3ad13a6 0x1df4520841b1d62)) (q (w 0xeb4288850d18ca 0xeb64e986c714aa 0x10a477c450d9e52 0xf6c543885914da) (w 0xeb43a2477d88fe 0x1cdc628ca6514db 0x4e43be82b714aa 0x1f444e987e5130a))))) (q (q (q (q (w 0x31423becf250386 0x1f443be8c518806 0xffc536477d8386 0x2b1a632c40314ca) (w 0x4b45814eb18c42 0x945564b038c56 0x2ab60128a65075a 0x2902792c12d1f29)) (q (w 0x2b1c31787d1155a 0x3c92556c12d1482 0x11dc5e74f259d3e 0x6d40d4856e9f2b) (w 0x314479241b58202 0x267c7c3456f9d3e 0x314609681931d9a 0x36042ea4c6598ca))) (q (q (w 0x28040ab815d11c6 0x15bc6328185025a 0x248c1be8c629d3f 0x259c52a825b056e) (w 0x2994662877d0e6e 0x4b450a847f14da 0x319409c8985043a 0x274c74f83d10ade)) (q (w 0x1df45b28e5e8efb 0x31940c18185025a 0x3abc556477d8ade 0xf240f18ac694db) (w 0x29b453284b5025a 0x4b463281850efa 0x2abc3f241858ade 0x12d66288185025a)))) (q (q (q (w 0x12d4201850d14c9 0x91c09687d1155a 0x2a7a0c2c56f030a 0x399c33d44b58922) (w 0x15be1be8c0e8a1b 0x1df60bc913102fd 0x10fc37191c909a5 0x170436c47d186ee)) (q (w 0x3acc83a87448fcb 0x20446e8a1f012e 0x49c0cb4a6d811a 0xd0c2bc86f4953f) (w 0x2ab63238e1c8af3 0x1e544cd8f9d1901 0x29b4285853896cb 0x1a1c32c865d1f5e))) (q (q (w 0x29b44cc468793be 0x31463ca8ad2981f 0x36da5c1c2671705 0x21bc2844c658a52) (w 0x425c6ad8db30efa 0x17cc32389fc9b6f 0x10bc1d48b169cbf 0x2a1461583d69d3f)) (q (w 0x322c1eb4c2b950e 0x3e4c550851b1917 0x3c963d3863f1f1a 0x874307862f1a05) (w 0x12047928c8115a6 0x27b44eb840d028e 0x1d7450f873920d2 0x1d0420489d900ee)))))) (q (q (q (q (q (w 0x1e9c43f89310cde 0x1c6c37b8c4290ff 0x2f7442c86df1552 0x11ec2178751099e) (w 0x340e1cc91789903 0x14e2792c59317b5 0x23c2874f87811e 0x8c43268bb68a1f)) (q (w 0x218c6be4f93890a 0x1fcc4384f9d9202 0x275c72f8b489f4b 0x277c3a0840913b2) (w 0x2d2639c807710fe 0x10fc1bb8dfd1eed 0x3eee59d91729bfb 0x216443088a704f5))) (q (q (w 0x146c09c8c8a9fd3 0x171412d8537031e 0x254c5808d7d121e 0x26e4431884b0f92) (w 0x3a4c240890111fa 0x275c4f687510c8e 0x21fc4ef8739143e 0x24c43a0840913b2)) (q (w 0x428a50fc0771692 0x3a4a645c9531602 0x29b44f64f9d9f3a 0x21fc4ef8d431f3a) (w 0x2b745c4840913b2 0x1dc3a08b491262 0x1d044988add143e 0x350c6454a1f9692)))) (q (q (q (w 0x1ce44eb8f9d121e 0x1d0420489d900ee 0x2d24498887f13be 0x29b650f8e5713da) (w 0x1d842c98fd317d5 0x1d4429b8faf084e 0x18a40f181d9151e 0x23ec4f68fa90b36)) (q (w 0x4644766856d0ba6 0x2df439c86230e6a 0x29b44de8097024e 0x1dc43f89df131e) (w 0x24c43a0840913b2 0x166e50f89531692 0x2f3a4c7cecb1379 0x27b44318a1f8902))) (q (q (w 0x1ce439a890113ae 0x10244ec84410c46 0x277c03b859b0e82 0x1eb413b407790fe) (w 0x102603b901484ef 0x3a322cdc0a91871 0x263c86846238c36 0x24c42e087450d8e)) (q (w 0x27a439f89e30bea 0x1dc4f4874700ee 0x1dc75789e890ff 0x263c43f89de931f) (w 0x110442a868090ff 0x263c4ef4a6d8c36 0x31444d885bc931f 0x11ac5b28687181e))))) (q (q (q (q (w 0x412a343c07713d2 0x156c3b049df94d6 0x277a33bc6170cee 0x8ac54081411b7e) (w 0x1e8c7fc47618c92 0xe7c2e28cbc93bf 0xa8604782a09693 0x1eea5b2c1410bd9)) (q (w 0x8f45364beb88fa 0xd0e1a18cb294db 0x1a1e4c7866f0d0d 0x19544f58cf50f3d) (w 0x97c4b8846b029e 0x263c4eb821d04a6 0x27b403b89e910fe 0x3bda3cfc9d90d0e))) (q (q (w 0x21645548a750c7e 0x263c61684cf0c1e 0x27b443f89d70902 0x63a607ccf50d0e) (w 0x3ebc10780a71896 0x263c2de82850d1e 0x24462480c7017e 0x25c448785c71a46)) (q (w 0x263c60782230472 0x1dc31a45bd92a6 0x212c3988a068c6b 0x2bc479c89010bde) (w 0x146c31f8aa30272 0x3f2425d8b7d134e 0x27b443f89d70b82 0x70c4c78b010d0e)))) (q (q (q (w 0x1e7c31a89eb0b7a 0x242c46e45bd93b2 0x41d44f18eb3138a 0x26f44c787450d8e) (w 0x16f431ac07713d2 0x16f475089308b7b 0x2c2203bc07713d2 0x40ec31a45bd843a)) (q (w 0x1dc2628b410f5a 0x1024498898f0cde 0x1eac63f8de880ef 0x3b02204c39b08b6) (w 0x1d445d14635825a 0x212c40e8d608d0f 0x1a9c3b9479f8562 0x1e2c24f8de88d4f))) (q (q (w 0x127e32e870704fa 0x1da3d5c65915b5 0x17047f2487f97e6 0xde404e832e91bb) (w 0x22bc3718325050e 0xcbe22d8076864b 0x268c2cb8ba90e35 0x48451343798b5e)) (q (w 0x189418080551136 0x11ac14f839b054a 0x2c546c3462587f2 0xfe44db8bf30536) (w 0x37ec29685d48537 0x3bcc16387050d82 0x351c1cd8b5b0536 0x18943a483f9136e))))))) (q (q (q (q (q (w 0x11ac0c289470bea 0x17d41d6874a8537 0x29521d6c185128e 0x157c6db452d9e6e) (w 0x12312c6a30d42 0x24420746a39b06 0x36123a5c18f0322 0x2c5a487c65b0cbe)) (q (w 0x3a6432385f3154a 0x18a462649318486 0x25c60a390de92a7 0x9240ee8e5318f9) (w 0x268e2538c7c931f 0x27824d3cc6f1a3d 0xfa447143ab8756 0x26f60408e5a91c7))) (q (q (w 0x116e22d840909ed 0x1da4e2c6b7123d 0x1d46ab49d79ac6 0x27860988aae93b3) (w 0x2a5456c84451905 0x191c3a88bad1cfa 0x27a615b8fb493c7 0x2e741ec8fa71499)) (q (w 0xcc1d18147056e 0x27ae5018a5713aa 0x246c1cf85c51b95 0xb429a491b8c8e) (w 0x27b62888ec11bc6 0x171452a90390ae1 0x24744b08b290baa 0x204c8188fa70206)))) (q (q (q (w 0x146c39489ed1236 0x24045f4891f0bd2 0x212c59987f10f86 0x1cdc1d788431092) (w 0x51c1d186470f52 0x31f42bc8e169237 0xe7c2e28dc50e4a 0x29fc52f8f6e93db)) (q (w 0x1d47488a951cfa 0x1d444f6891d0482 0x40c44b08fd914aa 0x51c1d186470d36) (w 0x2e7248eca4f1352 0x27b62888ec12376 0xe8c503c91b1acd 0x1cdc4fb8a451e46))) (q (q (w 0x289e1d787a913da 0x281e1d18147140d 0xb8c33b80732095 0x23d42f68dbf0b92) (w 0x2a1446c881b114e 0x20d441d883d0f96 0x11a40b88c009547 0x1754307850713c6)) (q (w 0x204c53181030ba6 0x1b1414586471546 0x2b9a0b8c7510d32 0x1f2c5f482e71ed2) (w 0x17b24f1c7f3103a 0x2a8e44989010f62 0x298c03981071a1d 0x1f2c4f188131ed2))))) (q (q (q (q (w 0x28040b882b31546 0x131481889551fb2 0x1b1414586470012 0x1b7c82e417193f6) (w 0x2fa47dc89111b1a 0x224c44587f3115e 0xa2c3238171154a 0x24446c6905c82e3)) (q (w 0x3ee431286df0482 0xace34c86c50012 0x5bc03a82eb1aad 0x1adc37d82e3177e) (w 0x2a145548bb31eae 0x20743e582b3115a 0x1b1414584c50fe6 0x1cc4395813d13f6))) (q (q (w 0x206c8a44625874a 0x1fbc37b86b70e3a 0x3ee41598f570dbe 0x224c45b89011766) (w 0xa2c39587310c4a 0x4572312c13d0d8a 0x157c3f5875b1ab6 0x3ee423482b30b92)) (q (w 0xa2c00488b710fa 0x19e23adc9fb0d32 0xe0429f87ef8b46 0xb9c2e4860f0642) (w 0x229c2e987c1105e 0x5b46f3816f11b2 0x22b445a8103021e 0x1f2c1598a111026)))) (w 0x13143ad87f3103a 0x1a64362828b0012 0x5be09e814513f6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51509734915701146394773334972493348868),(1,828759100070633605),(2,19949194611137382822494212),(4,1491011),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,314468205850280745918492221481),(18,138555177050236),(21,515044718053547161499015979150),(24,120956547833989),(25,17047003262),(36,4685909879624235917343),(38,6936846558568276579039490383396940),(39,8376949633909195156085946972315652),(50,7637699731475139723399),(59,1474612),(80,1207024624592855044),(86,41210530509533317509903960959219826808),(91,389300641935207681905832873525591345864708),(93,139646433239129),(94,9961593115210722435078),(96,62870636662084321626095751),(97,5829873724570430832665),(103,62266801009150399167463567),(104,77078319199902630703136940),(105,131402243891334),(113,8449617692692162298009),(121,6936816843773731898761890507046916),(122,28412155085388391460806675),(123,2556434541387787902933573609886845588766185488550363045894),(127,11806479192864883712017),(137,314474552821352054828417941533),(138,9408708775685859303581),(146,1253509),(157,1013431976647188637),(161,3456759802610970293228846808983953707041439748),(165,9371635109461035032629),(166,1724914395572043808),(177,86871620378757),(178,100066162573463),(179,68009198625297191075578015),(183,105321984629384678131201826542691087415302772623806835441438760983),(184,23386178466952771598606684844848597346136017281046),(192,548888),(194,138550613057660),(205,8264852992934283845665),(215,8121016361),(216,66195809909387146512580765),(217,842260551560233107),(218,9298167906887386955923),(221,4686035980413802111001),(223,1843405),(224,15100780692),(226,28409064391208423985656142097124633493288001970198),(227,9445746390018014052488),(231,11806335077677747380245),(246,123708212748441),(250,129757741793486),(254,1143998427991883804),(256,9187302795410364612756),(257,62870636590030026458628232),(314,307041169708493862060008423452),(315,123709823656095),(316,139103321989303),(317,124834577955048838708977696),(318,140754602811568),(319,10939588632),(320,12886237208),(322,1013430326641557663),(329,10773132750418941878293),(330,2150170653798176453410861072367660),(333,869294245227233401),(336,1031425481550143621),(337,828761848849604741),(338,15369412741),(339,810742502202318980),(340,1026915284316102788),(341,1026919682362613892),(342,1026919682631049348),(345,266416405572989741149099575313020401865419083651162130),(346,139103724535960),(351,130855843766437),(352,14698127508),(360,1071983718196174983),(361,1040432129908023431),(362,819750800968704134),(363,1035923583082487942),(364,1035927981128999046),(365,1035927981531652230),(367,1072075721353374567144484126761),(373,1387137825576951828),(374,1008912431551160473),(376,11806208975237504294929),(386,2150158271677774314969489882955825),(387,4605621133465306559240972617652546375589748740),(388,311992928758686608703401328670),(392,11806353092076257017881),(394,314467903397406372079757353001),(396,33249260523575288963399721),(397,102266259734690),(402,8458074321168365905515481684746257),(405,21103705478202829551900480125868154935),(406,99515802632216),(407,139101174472756),(417,130302598029444),(420,140203236532400),(424,3456787025698743909333700374361388492098052118),(426,15237452002731508555814),(428,19948751844240868136501252),(430,716156463458975889),(435,8191345248066774179987),(444,940911809411383594886909370490),(452,11437553313092724973609),(455,792359005102975345869925654588),(458,11437553313092724842521),(464,19647332235249081842401305),(469,262463237633895815541051154436),(470,1135006623174983801),(482,1135030266232430748),(489,9408708773487171616928),(490,725163659088871452),(510,15100780677),(516,9334921797192333533346),(520,77380587192420445796605976),(524,1396149423549374502),(525,15369773275),(526,38388006895682650980712480),(527,126035017979635242799349786),(530,557135585567047417109750620296),(538,1711436584052023325),(550,140204712665245),(551,1139516821147476115),(553,1139514621721690274),(554,9445872497402972487837),(557,77380587377133459514605728),(563,139100570427549),(564,13134545706772720951337),(565,2072697),(566,314470019017617731374748532758),(567,1135012671898681500),(570,2287666511357753368596),(587,118479379190005248588890142),(588,1139547059999326328),(590,139103590424764),(591,9445881507353221144738),(592,869299743725289634),(599,1148522920622260386),(600,1148522919883980959),(602,115463853326531619520241686),(605,1013431975908999325),(606,1144019871287656606),(607,1144019871287582878),(608,126458804101254),(609,1144019320927789214),(622,828750302635163781),(629,89767428043307229095829545),(636,80273342496835),(637,16979828889),(638,2150190460838805019490860472279079),(639,93394205601230858849075253),(640,932334193576419462),(641,887298196832829572),(642,896305396087570564),(644,178125984538633),(646,106394843783698885439586336),(647,114362967990405),(651,1013431426019033128),(652,1139537711398584345),(657,2398346975800010727449),(661,126457663250566),(662,9298194909241751044137),(665,936857587298803857),(671,15053020595190753755202),(673,923326993851793540),(675,106115020169369),(676,932334193106534532),(678,4685909879623900332063),(679,986377388634980484),(680,15237452008780970213426),(681,119860593524899),(684,3579082715553922801689),(690,1134981881210372192),(691,565269),(693,140753461944496),(694,689119468974743604),(695,17281748958193625693593963363058196488),(696,9445868003702574022853),(697,120960037585037),(700,138554371768461),(711,1144045712428376238),(717,7674624745370176069774),(718,8781663611061588770958),(724,1148524020670759033),(730,140752589668557),(733,140204712960220),(734,140752589652001),(742,886454532439467932373360123908),(763,8120967193),(768,14020088513049668321325),(769,15348127970173423058976),(770,129661795582611912733114394),(783,307041169708493860410606764060),(785,106390084249003342497554457),(786,191579574001277104935785962248999709459551752198234135),(792,810733705035423879),(793,9150598491985956544632),(794,15369412761),(801,106390158035981287140098077),(805,14093884496543895789647),(818,9445881497455267430559),(819,139653010940109),(820,139653010940062),(821,13208364209366676987945),(825,1950088878576943126),(827,940940819941250607205258559565),(835,38388006895661207953637405),(836,123156577591336),(837,8301967182756440096913),(841,5192910944804508034723052925460600),(849,49183545378064469805294304435057606662),(851,77380587570801439376154786),(853,106113812078632),(869,16711139430),(870,1008926177124515936),(871,2535563673063673692252236503261201),(872,4685936918814521745433),(875,38388006895666156427010077),(876,1148541613997547673),(877,13208422760010325221414),(878,7637744768021773361297),(882,1639370194458083372),(883,1837536825003573292),(885,1139516821281816738),(889,9335083933375921455236),(890,1135037413527748780),(894,11806479192864413949969),(895,1648386740299874350),(903,1144045712428351662),(905,141304223694912),(919,3837386686475408711687),(921,12987503211926369583192),(933,5030513005693466192156705556693137),(934,32644797613767974040477737),(939,210015244632155),(944,56830176156968597781785874686936342553),(956,1153060607593291949),(958,1012719580189738306000136642580),(967,7121127828872801714200),(969,62871706577752443885592712),(975,130870057143776410199203876),(981,9408852908469007163545),(984,7748727257969004527486289706278934),(985,67102393472023290916814995),(986,15101288596),(987,1787965337157812228),(988,1860020734655873062),(989,1751958533056086060),(990,1823994134176776196),(991,3318039),(992,1842008532686258180),(993,3514711),(994,15385147558008749203476),(995,21104030009139818081447655068085469228),(996,3449175),(997,3547445),(998,9298167939326604247193),(1000,37782658519626953905217568),(1001,2150079032935904588249800676261892),(1003,106390084249006641569603613),(1004,3318031),(1005,3350799),(1006,3481873),(1007,3547409),(1008,9298154414233064145051),(1009,37782916774043986040168465),(1010,140202833338521),(1011,3514653),(1014,3449113),(1015,871539107576435633693263134737),(1016,3514649),(1017,3547417),(1018,9445602264933595324561),(1019,3219739),(1021,3318043),(1022,3350811),(1023,3416349),(1024,232751467765222564116929134614),(1025,217895582830901706501524758536),(1026,3547421),(1027,1022632168259496368033604354070),(1028,3514655),(1029,3547423),(1031,519972560685161018099072178292426002579486),(1032,4686022490505305563183),(1033,11363649242107862130708),(1036,3449129),(1037,3481897),(1038,3547433),(1039,1769972931565568044),(1040,8302025738897511932049),(1041,1783483730447679532),(1042,32039854998555396720312336),(1043,1819512527466643500),(1044,1842030525603495980),(1045,14499618272979467206722),(1048,11252991316006586122306),(1049,1032473428561901739074327486470),(1051,130855843242033),(1052,71637267356225689452093606),(1055,11363649242107861958661),(1056,240188176162202172338382995464),(1058,3137847),(1061,3547447),(1062,14942340130748496445506),(1063,124826092304153396034289690),(1065,257511175503508768520681955336),(1066,517282369375186869726752533728843304239136),(1067,15237433991631265382425),(1073,3547457),(1074,3252549),(1075,1026921882258309273),(1076,3252551),(1077,1153060607592603709),(1078,3318085),(1080,84628054184645643940839441),(1081,3318105),(1083,126035128804232467466305562),(1084,1878068121400131634),(1085,14610298737421724516418),(1086,1945622115810689074),(1087,869298643609600052),(1088,80273342496875),(1089,4575283464424686755886),(1092,2810177),(1094,11437553318590417354774),(1095,1117019159478968419),(1096,2810167),(1098,756685010740740136),(1099,1026900988382969956),(1100,864771401797632064),(1101,1134987379439861884),(1102,136350716928040),(1103,1143994578694602878),(1106,240188176162202172338383011860),(1107,3514721),(1108,819735405523927094),(1111,3416421),(1112,3449189),(1113,3481957),(1116,4685968444011913338905),(1118,3449191),(1119,3481959),(1122,864795044384989340),(1123,445705566935737865860366737463),(1125,84628054292730935486103572),(1127,14610298741271156064322),(1128,1035908187637710950),(1131,684627416702812184),(1132,1860053722890649650),(1133,1008886589873487968),(1134,9445768917361798684841),(1135,657604719426961424),(1136,38386973837475527985979414),(1137,100617461989529),(1138,4422080338314117699579800034803847),(1139,1153060604506030237),(1141,1265544484197122068),(1142,2398324456702026702877),(1144,13960265737),(1147,4685954937063738163236),(1148,126034354072493372836585513),(1156,9445877009802451091630),(1157,127008693756039),(1159,8412728730136951906404),(1162,8458527442281703817503829112725540),(1163,2576106208444534829790038247866390),(1165,423352640585937293799928259695839770124313),(1166,12856914394406621732795250226738325435647036361963401910624262),(1167,12618144956901021376537),(1173,1153045214564393105),(1176,314466088827968230330042884118),(1179,140202833838287),(1180,51177428023221085793878941840464576518),(1185,869295893689606294),(1190,140754468438173),(1191,792349633234360415119676465200),(1193,8080520668986331078804),(1196,38387195225417763256680495),(1197,51178016225478991900676069276831260692),(1201,108211478896886720470900743),(1205,15101075613),(1206,1153045214363123871),(1208,38386973837467280977862681),(1211,7563957791726800871560),(1212,711649014467035166),(1216,4685909879623900332057),(1220,1013406683718885509),(1222,1148524020469325969),(1223,3914975527847423274356054047203469),(1224,15053034108739421585474),(1226,136901345706137),(1228,15369773192),(1229,140752589529248),(1230,8412544059460069523593),(1231,101167217836179),(1233,7121303503895436451997),(1234,123708817023136),(1235,115758484614792717451845673),(1237,38387896201692564555038751),(1238,1117012568181407864),(1239,240188780772721979183956623392),(1240,1148556458747240655),(1242,9445602261084834906272),(1244,4612235510912603635741),(1246,828750303037956231),(1250,846789374361613980962442764313),(1255,314473646274736963220564008998),(1259,16711688244),(1260,2150093891843337966134717160038409),(1261,140754468700221),(1262,7268841412844082880644),(1263,76471679389625042964070560),(1264,1286277),(1266,633902376256387104909458383001),(1267,38388006882169651330474006),(1268,255046175499114172394724597782),(1269,76775275867550358601900057),(1270,15369404584),(1272,140753327743152),(1273,9150409303414520447096),(1278,38388006882169651531800601),(1283,338953308486412302021832950934341232697369),(1288,11363649245956354228265),(1293,11437553318590417379350),(1294,8412544059459062907028),(1295,96718751479049958212427805),(1296,1724948479962562591),(1297,572025875844210719),(1298,38387195256937462955900969),(1299,338953308770467554809843376754900372627481),(1300,1148541615004549255),(1302,1116972980930379896),(1303,729663413110751364),(1304,140754468700333),(1306,37783433336941040001228877),(1310,15237447502430818721823),(1315,314473646274732458521425010729),(1320,57126431012789236640972832),(1325,140202430685341),(1327,10367642179909664235552),(1329,1387177408666705956),(1333,10330573015638421454853),(1334,517287690242321588260864987486463006875677),(1335,1008911877768159296),(1336,12618036870511172665423),(1337,10367507070271844188192),(1338,1720444885033271358),(1339,1720444885032951839),(1340,1148524020670759074),(1341,1720444882952806462),(1342,8301904128513567596697),(1343,28413003703170326266560520),(1344,1540284403572531225),(1345,8120999977),(1346,3383639),(1347,3383607),(1348,217896187293743957622208512008),(1349,217896187293811511616619069460),(1350,14093884498192760234015),(1351,3416445),(1352,14056855885013754445856),(1353,309521886043776935682948923424),(1354,309521885785522518650746675232),(1355,8301899612812734611484),(1356,8377249254085287559378848803184665),(1357,36875853429412795251048468),(1358,3468384220218468237331),(1359,828750302903738504),(1360,12655038443398636167190),(1361,130568674455297117665943574),(1362,1540282755513212950),(1363,1396149973036736543),(1364,3383679),(1365,3137917),(1366,1720444885033295919),(1368,1482885),(1369,11363757328498918924313),(1370,11363568183911840456729),(1371,833250051756654632),(1372,824258248953725061),(1373,8301863596116719902856),(1374,869299742987010207),(1375,7121271962204766388360),(1376,13208364209916567396422),(1377,2892061),(1378,1148557007965921468),(1379,14765432985),(1380,9150310206077084893214),(1381,3121473),(1382,869283249036984350),(1383,274854729019115366590001463342),(1384,455608181404255965171851526174),(1385,140752589668572),(1386,1148557007965921461),(1387,29319919527920164615225366),(1388,314473646274705433077383626784),(1390,833250051756556328),(1391,2548021),(1392,16980418756),(1393,51177428023221085351112044226535464966),(1394,29319919527920164615536672),(1396,250093206785087918140614320157),(1397,833231906056503320),(1398,115465033918161135642279958),(1399,1802445),(1400,14093884498192558989367),(1401,140754199945385),(1402,11437445226701668032534),(1403,8486529217774857560160),(1404,15101116552),(1405,869283249036443676),(1406,11474167580812160262173),(1407,160950945412874526877777371156),(1408,84122639171612),(1409,123708816924825),(1410,67101249760377172994998414),(1411,9445868003702573760684),(1412,140752589652128),(1413,9408978994413287415970),(1414,7748667831708851914846762539794462),(1415,756688860037414952),(1416,1116976830227611700),(1417,262470492037476332793191841836),(1418,103366442524819),(1419,19647332235249081641074710),(1420,1153060607593291957),(1421,9408708773486836048025),(1422,29318849481636657039179805),(1423,38387896201690914952200230),(1424,15238051006223510593561),(1425,86871619592215),(1426,140754468380829),(1427,38388006873149805678551069),(1428,16979828884),(1429,6198831172421740118044),(1430,833250047327371304),(1431,16980385988),(1432,860288146021327007),(1433,3416373),(1434,2150185501824428796423941451300870),(1435,29319919509901367253925910),(1436,6789226074075533926550),(1437,3137857),(1438,4686035980412996804637),(1439,11363757328497979400217),(1441,77078356052853982623973535),(1442,16711688345),(1443,2924897),(1444,869282699684225159),(1445,1013396238090027144),(1446,32947139744644019507281964),(1447,3383655),(1448,7637834838364650610821),(1449,1720444883154198590),(1450,57429880105953286979477646),(1451,881482829618542753614930550825),(1452,8264974595073636040744),(1454,1144045712428294318),(1455,9445746390018014355616),(1456,32038674262801896899411984),(1457,115465033918152339146391574),(1458,12617996333165515628569),(1459,703187724824897537175839735820),(1460,4686035980412527042577),(1461,869295894495019144),(1462,1400655222401368096),(1463,11074216069),(1464,1391642524783001622),(1465,3121461),(1466,623989487800123290906336002184),(1467,37783433282875301464260644),(1468,37783433282875301464145940),(1469,14020097521897922011165),(1470,13758603412),(1471,557123798208224245995716968464),(1472,1035953266741813289),(1473,869295893421146257),(1474,1711489367120257146),(1475,314474552304843223513463930918),(1476,1121498015665127448),(1477,11437553318590417354790),(1478,15369633990),(1479,38385793119740276106379296),(1480,38388006873149807692054560),(1481,549493034300260371),(1482,828750302903738501),(1483,2629929),(1484,42207532596392711060459475653507555464),(1485,127007553347720),(1486,1876132),(1487,1445724208050700348),(1488,1679496),(1489,37783433305389451108974621),(1490,549702807101422341259813699608),(1491,711652310518341665),(1493,38387453520386983515840553),(1494,309521885637935054162676383776),(1495,1387141674270367780),(1496,13134635782615975370788),(1497,12618144956902229557318),(1498,1396149973036736550),(1499,314473645795076575262272897056),(1500,756688860038086696),(1501,14020097521897586565149),(1502,846777897163399315),(1504,11437553318590417379366),(1505,16711688361),(1506,7121168378313757147160),(1507,1711437685778513980),(1508,38387896201687066527186975),(1509,309517654397557393561750044704),(1510,77378373727311666691178653),(1511,11806353092076257116189),(1512,1116968032187777040),(1513,37781330218939061262123040),(1514,19647332235247982129446932),(1515,140753461969069),(1516,12654903335411828588576),(1517,9445868003702574022860),(1518,37783433354935644885319712),(1519,37783433354935644281241632),(1520,5192920850138506127530135626465437),(1521,28413003703182972529459225),(1522,9445602261633315627165),(1523,77077212197062438848536726),(1524,84628386437713650757320721),(1525,117571946960034927953240108),(1526,1950092727203282982),(1527,38388006895680450212585497),(1528,126035128867289459990233148),(1530,851279847053607069),(1531,89464348029149190027550728),(1532,8486529181490973843486),(1533,141303955308668),(1534,1153061158020030629),(1535,14093884496544365289527),(1537,101167217877140),(1538,15237582613718174720022),(1539,93695551328666361425813529),(1540,864776896871931929),(1541,1720444882952634419),(1542,3813571725788089097429268836132368943237414956),(1544,106390084249006641569308697),(1545,887310291930628229),(1546,11806479192865823260701),(1547,84628054247701536751951879),(1548,217897094172621145327458762760),(1549,20771337599841348607198328976205774877),(1550,11437274089914821238809),(1551,13245334237813953413158),(1552,100066161532951),(1553,1212509),(1554,761877),(1555,106113812078644),(1556,4686035995257209282591),(1557,15237406960138366410774),(1558,38388006873149807557795872),(1559,84628054238694337497210885),(1560,8117414157133750182035),(1561,62870636653085369849487502),(1562,126035128835757662777286697),(1563,15790975927630359339028),(1565,1157563659410440256),(1566,100615985537171),(1567,1144006670839177256),(1568,716158662482231443),(1569,1720444884026400827),(1570,7674552683927042113669),(1571,828750302635278469),(1575,140754199847065),(1576,140202833854684),(1577,309521885637935051961304080413),(1578,41875144472763756836151099224833032332),(1579,14020088513049064284205),(1580,828755250907390100),(1581,11806353092076122742801),(1582,7084252354570109820981),(1583,76169411045734638519812244),(1584,1445689568937689110),(1585,19647332212727234408218646),(1586,127007552839815),(1587,779210706197250184),(1588,1144038015242321948),(1589,115465919361883271307444302),(1590,11806479192864883712025),(1592,1720444884831707167),(1593,126034501659974902866935813),(1594,484579372508127609298420768501293839138852),(1595,62870636662092569238446216),(1596,2150128559605231334346751075393563),(1597,1607853794636169276),(1598,869298643609600157),(1600,77378926872896806870016032),(1601,314470321470415540720478142508),(1602,1013431976714281105),(1603,828754151395762311),(1604,828761847977156741),(1606,9445602264933327036576),(1607,1139516820946182196),(1608,68009752068149049088393352),(1609,140754468438125),(1610,77378373745326614956474527),(1611,1153045214564835488),(1612,13154549853),(1613,16711950520),(1614,77378373745326614956466321),(1615,71335109796399012845584558),(1616,1139531664957227170),(1617,633883637721715641268445642897),(1618,855787295844065437),(1619,14942159953224739758086),(1620,66497856896837421320347796),(1621,140754468774076),(1622,13154820249),(1623,1873567272162672702),(1624,140753462108336),(1626,386578382959305066761281567924922548912145),(1627,1121476580557750326),(1628,12282257528),(1629,549700692145365843257385468049),(1631,4686035995257544867871),(1632,1031425481885515909),(1633,1842008533156159492),(1634,100066162565253),(1635,178128199131140),(1636,77681785940469776760602760),(1637,66497856797758229383905413),(1638,8781650092015765151889),(1639,96718677692073663508422681),(1640,93393320049403090404974596),(1641,16980385940),(1642,1135011022027219100),(1643,10268778629),(1644,9187302795410767290516),(1645,127008693616775),(1646,1720444885033033759),(1647,9297978754048064987190),(1648,9298194926832661831741),(1649,93394131737687874331000854),(1650,1135007172259708951),(1651,1720444885033009183),(1652,1396151622304055327),(1653,886396201694690895436865437737),(1654,1071986468787331217),(1655,1396151622304178207),(1656,6752237998240103989380),(1657,779210707002597512),(1658,810733703222796349),(1659,1153045214564942031),(1660,89464348038143194538647559),(1661,7674714813513627435144),(1662,2287666511357753417748),(1663,2398346975800010727444),(1664,6752265019837868179496),(1665,102266460979345),(1666,19647258416744840498020384),(1667,101165808427141),(1668,515036253764817218455659315232),(1669,103366442524805),(1670,126035128867289459990429732),(1671,2150190453584585897409895756611588),(1672,84628054184646193965113349),(1673,1153060606787821713),(1674,1031424932129742981),(1675,140754200043689),(1676,869298094457921700),(1677,14765432989),(1678,16980025501),(1679,108202698242201285109932073),(1680,108202698242202934377373737),(1682,936862535100989575),(1683,2072781),(1684,136902083592256),(1685,981897982156210240),(1686,14905469169393964777511),(1687,1396146124410396679),(1688,1144034165945630846),(1689,7674638256169058181253),(1690,9408708775685859311775),(1691,7637744768020833730696),(1692,1720444882952609823),(1693,119859921879173),(1694,115758115495227372037423126),(1695,13023973324872827199510),(1696,208924121587772),(1698,1802261),(1699,9298194966416557285481),(1700,8052809885670516157665752629059602),(1701,13959757957),(1702,614081130122138649675026276472),(1703,1720444884831576111),(1704,140754468741342),(1705,1148557009039663292),(1706,37480722203628425615786028),(1707,32038895664264827462058000),(1708,1139547607807819828),(1709,342311506240749574),(1710,869298094457921684),(1711,37782879934618826499858473),(1714,8080394567646874599564),(1716,1148544913472233662),(1717,7261974179330826700152283356323872),(1718,1139516820879220884),(1719,178126320082948),(1720,17114833101),(1721,13134568226422474448964),(1722,15237433991631265382422),(1723,9334921799390081573009),(1724,869295344739205284),(1725,519972560299795235629690440237428496515116),(1726,96718751479049957876768785),(1727,140754199945369),(1728,108312969494662),(1730,1026940575633997924),(1732,2109588490735310581555671108583432),(1733,945892580172075521807861014560),(1735,14905541226988472623148),(1736,114859759342613973703311405),(1737,1540279455770157075),(1738,7637744768021773295756),(1739,314474552489441284032781615133),(1740,140204712886460),(1741,269902968788186869195566759980),(1742,4095636594410358423596),(1743,1000352270494106844473351020576),(1744,66527232196649),(1745,140204712566957),(1746,77378373745326616365891759),(1747,77378373745326066475860127),(1748,314473646274561299195126587417),(1749,138555176222774),(1750,139654687866934),(1751,1589840494832894014),(1752,38387453479834795660148768),(1753,693273021172060340957357342726),(1754,129660762420795607546511374),(1756,13288743047),(1757,126457663250583),(1758,31133566412661804285370376),(1759,1540282755512999955),(1760,106115154485405),(1761,1445725307562344510),(1762,9445602264933595340945),(1763,13208332683068297371689),(1764,1679508),(1766,14094388902452215398462),(1767,136354073288824),(1768,11474446839726003904543),(1769,16711442486),(1770,4219246330294658315468693994274948),(1771,2941239),(1772,1616826354777866278),(1773,4685896367176019271718),(1774,9298280511169976664088),(1775,828746454143139973),(1776,11400231966485950660616),(1777,1031432078888337540),(1778,106390084249003342296252433),(1780,106115355779234),(1781,136904298733737),(1782,240188780625111979652970348552),(1783,125731864331660682236395552),(1784,99515802632220),(1785,8301823051074750234764),(1786,38385793119740276307787798),(1787,2535541380471338592508879848054809),(1788,309514328670826706480123846678),(1790,37783433323410446352719904),(1791,114362498031749),(1792,37783433305411993647718429),(1793,13960265861),(1794,255035295425001063863829135382),(1795,13154820243),(1796,5866771764703707406471),(1797,140754467790909),(1798,12987449133546267705376),(1799,1720444885033402462),(1800,7563885733583007129735),(1801,170427993604115),(1802,2109588495873503591856173706559505),(1803,7674633752569565028492),(1804,828761848916754589),(1805,6789217058628868120709),(1806,1720444885033271343),(1807,107599010100150317097787460),(1808,66527231811609),(1809,11437445232199360462895),(1810,421967749342159461738577318738276605116420),(1811,13208337187768711651407),(1812,1765480330611507246),(1813,7674638256168252850309),(1814,11806208974138261053457),(1815,15938549889018276356149),(1816,1117016417478754424),(1817,14020088513050138124341),(1818,122105418783589787157012497),(1819,16711688376),(1820,4219246330294658346999938901147780),(1821,1153045213557817503),(1822,15101100168),(1823,6198822165229935296552),(1824,123155503849568),(1825,139652943683742),(1826,140754468774108),(1827,9371765736939972976680),(1828,38388006895680449608409117),(1829,626455997522896847766402809991),(1830,38388006895683748747452445),(1831,9334921797192467628192),(1832,1787965339640979460),(1834,55314555042511816999641128),(1835,17114800312),(1836,50780751177563630822563880),(1838,828749752879423623),(1839,4686035998006323896345),(1840,828750302635262087),(1841,38388006873149807222194205),(1842,309514329740872988887919886358),(1843,139648580722783),(1844,8412544059460069523588),(1845,62870636653085369849487496),(1846,38387232159456451478806550),(1847,6752265023136403062824),(1848,67102393593621030745907342),(1849,1876188),(1850,569509848836932696514374058118),(1851,140753327890608),(1852,140201625657503),(1853,29319919527921814285320214),(1854,4612122917624927748118),(1855,940931148534558564588571697184),(1856,139103053660256),(1857,140752589668512),(1858,8264857501485405077600),(1859,10330613560679719968788),(1860,1802373),(1861,123708011520153),(1863,84628054247708133821751321),(1864,10330613560680525275153),(1865,14093884498192760315959),(1866,1013430876330262687),(1867,1720444882952609847),(1869,1153061707239112879),(1870,11806208975237504278545),(1871,37781330218942360132517910),(1872,991257),(1873,8121016421),(1874,14765236357),(1875,139103322226908),(1876,257518126937652015980712460305),(1877,1387141674270367764),(1878,15100977309),(1879,991329),(1880,123709756448921),(1881,15369183379),(1882,5903665252851260727429),(1883,11806479192865823432736),(1884,9408708772936409096342),(1885,1013431976714690720),(1886,614076294640315697284754096276),(1887,1153061707440578750),(1888,1876116),(1889,3579064711049407307796),(1890,7221171713721017722928102115713060),(1891,15101173908),(1892,123708816695429),(1895,3246865667546488709139),(1896,127006747459719),(1897,28413003635619630860673044),(1898,66527366520920),(1899,106391228194838840603246623),(1900,1153061706232479903),(1901,13208337187768711503919),(1902,58035265456530580094386199),(1903,1153045214564720793),(1904,123709957873817),(1905,77075699505508196780597405),(1906,14765236377),(1907,77075699519013497903227025),(1908,38388006895667805359087654),(1909,711654512695975969),(1910,936844939492425863),(1911,1139547609755001016),(1912,139103321694361),(1914,68010268698597895616839708),(1916,103366442524825),(1917,123709689569415),(1918,131407076262084),(1919,981897982155816976),(1920,11806208975238779346969),(1921,2576128490155799620174094440783916),(1922,1878068121399869459),(1923,1139547610291798184),(1924,1153045214363394201),(1925,711647912471830561),(1926,1139540462862344349),(1927,981897982155882520),(1928,99516138307731),(1929,11806479192864682352657),(1930,1396185707164516383),(1931,9445872497404113436834),(1932,1711436584253612092),(1933,716158662683574417),(1934,15385147558008279416877),(1935,1468229559052197894),(1936,115465033918153986870272025),(1937,77380439960811799161544727),(1938,77380550641284494938177735),(1939,106115490029721),(1940,8121024609),(1941,126034501659974902867107860),(1942,8121024537),(1943,1540281106245607449),(1944,100617462030469),(1945,9334921801041160978591),(1946,107598382910851810972803117),(1949,869283245211238424),(1950,84628386437713650757304337),(1951,314468810017930061361778638892),(1952,8301827550826086908040),(1953,84628054292732034997731336),(1954,123708212650120),(1955,8191250673024489439367),(1956,139104932864184),(1957,12986944728738331992096),(1958,14765236371),(1959,37781330218940160975044630),(1960,16710942774),(1961,1139537159830421532),(1962,77379554359468630516039833),(1964,1720444885033402465),(1965,9150292209824074612856),(1966,8486529194685113376822),(1967,14765203589),(1968,136900472389672),(1969,120960239321221),(1970,1396149973036736537),(1971,626464157218677831915835392145),(1972,11363757328498919055401),(1973,93091014645392451370721300),(1974,11363649248705133256724),(1976,2251609936497299083896645445173292),(1977,828750302635278483),(1978,828750302635253896),(1979,14020088513049668362285),(1980,11437445230550093045801),(1981,8301904129062719258757),(1982,15089914069593136472110),(1983,1010196854899879905402200621122),(1984,250083535267882063511752671273),(1985,15101116612),(1986,14905446623357811671084),(1987,114362364010629),(1988,92367299223592),(1989,72240992360238507778736264),(1990,5192925808246298729413015441449129),(1991,1153045214430208153),(1992,7121267459154894831764),(1993,38387896215218208723443743),(1994,11806776448033617313821),(1995,1153051260939264199),(1996,98530332310453589293457414),(1997,8301904128514842706080),(1998,38388006895667805358989329),(1999,7010591510957722427527),(2000,14905446628856175190060),(2001,981897982156128310),(2002,130869466784905209873350673),(2003,770029838001851637697752670233),(2005,1035947774888738918),(2006,140751448440943),(2008,981897982156013608),(2009,1153061707238989983),(2011,631425892784817696069005861012),(2012,13134568225872583925796),(2013,14130777953351474946080),(2014,14020088505352482988085),(2015,15385147558008749203492),(2016,77380661429847974045417676),(2017,14905446628856040955950),(2018,6198808639032118452264),(2019,8301863596116719902868),(2021,5756032705080064180249),(2022,58035486826500206351319188),(2023,13134550211474074664996),(2024,84628054144109948558254087),(2026,10330573027183696257049),(2027,17614238568165740544017971682778382365),(2028,140754468479133),(2029,860288145685758111),(2030,981897982155915292),(2031,633901771793504323591621427362),(2032,11363649248705133297709),(2033,8264965591174996852832),(2035,77077433585028865186873501),(2036,11843381705806428364832),(2037,11363685274753373192237),(2038,8301904129064732737693),(2039,139103321989273),(2040,115464222261428487545389103),(2043,15101100189),(2045,9150409306713055330424),(2046,9482567807375242477704),(2047,136904298651817),(2048,3984960646211910934569),(2049,9150301217023463555192),(2050,9408956494009484279928),(2051,9150598490336890331256),(2052,77078171598925696362324088),(2053,9150598493085333971064),(2054,9445795929614452129967),(2055,9408956492908697215096),(2056,6789217054778697719869),(2057,1860038328654020630),(2059,716156463525953590),(2062,1035937327917416615),(2063,16980582584),(2064,255044968012298237997077495830),(2065,21104030004188964766253804729301155886),(2066,14093884496541143916583),(2067,9150657026134043983974),(2069,126456991645830),(2070,127004733988935),(2072,2048763556934763688188181169250326),(2073,1035927981732978822),(2078,9150598490336890814584),(2079,38388006895682649437208631),(2080,136904298537113),(2081,10330573033780765990932),(2083,17614319690372888063741565640496234533),(2085,32040334654432609967423492),(2086,172881056005580874663032708443925809012742),(2087,314470018906806646047871598609),(2088,1116992773750194199),(2089,136351723798648),(2090,1116993320955682911),(2091,7084265880767993774144),(2095,633893310308972276956525748278),(2097,15503843494),(2098,62870636653088118829883534),(2099,8301791526421677801502),(2101,140752992198832),(2102,6789122479188201341063),(2103,1116976830026424440),(2104,101165338640517),(2105,8412471985919958523928),(2107,106114214813849),(2108,217895582757038166813528195080),(2110,7674633752569565028488),(2112,11400574282943886073892),(2113,1153051260939264175),(2114,314465182133603519358027694100),(2115,38386863053418398359117856),(2116,38386863053417298511839264),(2117,8264843959344669401113),(2118,7748727289401961281182186307117078),(2119,1153045214430617759),(2120,106389051217824415813468177),(2123,10330573020586693566471),(2124,2150158270771006118239079124811820),(2125,28413003680664972916105236),(2126,4685909879623765975069),(2127,2150175607070007400802309141545004),(2128,136904298971296),(2130,9445872500154771832991),(2132,55616454474037644938477622),(2133,1121498023382663192),(2135,108202698242201286384861207),(2136,1029997548557217049954692292646),(2137,1724912745834782751),(2138,77078356052853981348880541),(2139,114362498097287),(2140,9334921796641302511769),(2141,66800826271056817103773832),(2142,12618036868861502078983),(2143,1153061707440578720),(2144,702645111263600673),(2145,15975452360722967076886),(2146,1035953269896061033),(2147,8486511172590022500448),(2148,8486258962214796730392),(2149,1139533860959944732),(2150,124825465155388385865949206),(2151,9371981942711529709673),(2153,8486529178192438960152),(2154,9445872497403442348194),(2155,1035953269560516713),(2156,15503483006),(2158,1000352270494106844473351045152),(2159,38386973837467280977862678),(2160,4686035998006323879967),(2161,1139532215585407016),(2162,16979828883),(2164,16711688375),(2166,1585388571379097625),(2167,123709823656081),(2168,11806208974137992618001),(2169,1139516821281841314),(2170,1540282755714842646),(2171,8117414157133615865989),(2172,67103020796430335752716433),(2174,1139509671972618264),(2175,314465182133594508309072961556),(2176,1540300897656700950),(2177,84628312655236007744143368),(2178,139103053660188),(2180,16980385952),(2181,2150098845719558013830939430526982),(2183,96717644530288697423372305),(2184,115465033918149039067750422),(2185,1387141674538803220),(2186,1008890439170834528),(2187,127003793997848),(2188,62870046294216368882516103),(2191,11363649245956488470569),(2192,9150292207624044707960),(2193,14765203603),(2194,16980123805),(2195,136354945024120),(2196,9372067487464949284888),(2197,96725429056282854917668884),(2199,11363649242107862032389),(2201,16980336836),(2202,124825391327876393631817759),(2203,93997782959210404992327709),(2204,217895582830901704302031716372),(2206,106114214838425),(2207,217895582757101217208311398420),(2208,29319698022857948136710169),(2209,232759325967531010742139666452),(2210,9334921796641302503577),(2211,232759325967531010742408126486),(2214,7084369465202650300469),(2215,31133566376633007601950749),(2216,12618144956902229458995),(2217,1265563178243612694),(2219,762648444786766013192722620457),(2220,139104932405401),(2221,240186966387719751873025220630),(2223,309521885637935051961304064025),(2224,26598581888537805700931604),(2226,1153052361591627945),(2228,31435871735614796516892697),(2229,19647073949299154459271185),(2230,1139536614907396302),(2231,633901768472689502878735704105),(2233,11806488200064071442464),(2235,126458870956153),(2237,5756068777312087449624),(2238,114362363879569),(2239,77378373754333265394868369),(2240,515036255277603405470345863208),(2241,6247232244784786599469680049668102),(2242,11806208965891655467037),(2245,981899629007347752),(2246,14093884489946221633567),(2247,1365185175439622160390),(2249,544749234625507592137553805444),(2250,4686035980412996804633),(2251,127007485730952),(2252,15089733919008555704326),(2254,8486529200182671515712),(2256,14765432979),(2257,1876131),(2258,126459139391609),(2259,92369178271784),(2260,11437553318590417379353),(2261,13960249479),(2262,1143996227424518168),(2263,69824894394399),(2264,1035953273654157408),(2266,1860056469454905375),(2268,12618036868861904756743),(2270,1540298698431971350),(2271,9408974489714014150812),(2276,1445724207111176252),(2277,7261974179028521453763783190454304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2727956 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20f445987f10565 0x2aa470e42b39076 0x15ec456875102de 0x3f647d184691402) (w 0x37244aa86290a0e 0x40c08685d30baa 0x4f431282b31026 0xa2c3238a0702e2)) (q (w 0x1cdc39a89eb144e 0x2f0c71b83f10f52 0x24744bf416f93ae 0x34bc7b2839508ee) (w 0x5bc7a883a31236 0x1cdc39a89eb144e 0x2f0c71b83f10f52 0x32946f4416f93ae))) (q (q (w 0x10a408684f312a2 0xe8c4c58baf0776 0x5ec12080788567 0x50c3e78107153a) (w 0xacc14782910f76 0x25bc55187f30f96 0xf6423b848f0912 0x27343238f65072a)) (q (w 0xaca03cc1470746 0x3a5c23b848f166a 0x1f0c4808dbf16c6 0x210c424884b1666) (w 0x51c4e6864700f2 0x2f8a03cd1af12de 0x272c03c8521057a 0x191c0b789bf1392)))) (q (q (q (w 0x1cdc39a89eb0012 0x1ea44f68e3707e2 0x1e64eb83af1786 0xc8c1c4841913b1) (w 0x3e9c00f82e30da6 0x1b148008a2509d6 0x5be15b83a30516 0x1c7439283690b1d)) (q (w 0x3e9c7bc42b389ae 0x137c5f042e78746 0x1e62f980788703 0xdbc21482b309e5) (w 0x4004512801f0dbe 0x1cd449f91290d8a 0x24bc3d484c50e6e 0x43a44998e371786))) (q (q (w 0x3da45b98c568567 0x163e4f6893c8833 0x1e45e189d7075e 0x2d1403c82b3168a) (w 0xacc2c7407993ae 0xace49d8deb075e 0x2d7c26080571c79 0x1cd44f5458f8b82)) (q (w 0xacc1e88bc30e6e 0x18965a289d700f2 0x1d3c39a83f11405 0x1a5a312c6250f52) (w 0x2e345ed475b8c56 0x3e8c2cb85910c5a 0x428434b86070eb6 0x43a43d489f50b82))))) (q (q (q (q (w 0x5bc7d5475b80f2 0x15c42cb8fb11b0a 0x18b42c78531171a 0x170434b86070e6e) (w 0x2f0c3d484c52142 0x1ea42e086970c56 0x89e11381748b1f 0xf647d389ed146d)) (q (w 0x271c1d183af056e 0x1cdc51c47cf828e 0x1d6c2c787cf8f9e 0x275c03c82b31786) (w 0xe5203cc625168a 0x51c81842b39ba2 0x1f3c80085f312c2 0x2d1c33d458f8746))) (q (q (w 0x27e42f986471f72 0x1ce4145858f13ea 0x18962f98a268b1f 0x1cd44f5858f146e) (w 0x1ea47ec87390e6e 0x17cc5398e8e8b1f 0x271c61f89bf12a2 0x1b7c307862d0b1e)) (q (w 0x13843b987751fb2 0x1ea410e874f0e6a 0x163e1d78f070e72 0x27b23adc49108e9) (w 0x420459f48b5875e 0x99473b89550dbe 0x320c6ce491b8516 0x46bc0b889f8923b)))) (q (q (q (w 0x1d3c1f887370c4a 0x1f3c4fa49d98f52 0x25fc12589608f9f 0x278c0b7817093c7) (w 0x1cdc262862513b2 0x27663d4874f07e2 0x25448d7824b12dd 0x1d3c1f889d9137e)) (q (w 0x25824ecc5f30f52 0x257c4a8895502de 0xfc461089d8940f 0x92c3e787a90e9e) (w 0x13142238a0704ca 0xfc439b873513d6 0x2802513c7a90e9e 0x274c5258a5502de))) (q (q (w 0x2dec12c87ce94e7 0x23d41ca89e312fe 0x284441a87cb150e 0x278e1d184c502de) (w 0x210c4af8b331565 0xadc3e783d904ca 0x278c7918a450c4a 0x1cdc39a89eb0746)) (q (w 0x289c3d4874f07e2 0x30841258a068c4b 0x17cc32381711b2e 0x27dc4fc891b0f9e) (w 0x13a410e84c50c4a 0xfc439b873513d6 0x1f3a0b8c7a90e9e 0x131450389d904ca)))))) (q (q (q (q (q (w 0x51c39b873513d6 0x1d3c1f88171137e 0x3a1c3e742658f52 0x20f424887f120ce) (w 0x9940868ab308ea 0x289c0b889bf0746 0x1cd41f889eb14e6 0x163c45a874f0e6e)) (q (w 0x345c3d48079098a 0x1cd44a441718f52 0x3cfc5e48bc484cb 0x111c2198347124e) (w 0x1b8c370801f1212 0x24f480086c50dbe 0x1cdc49f82b713da 0x6041d787a90ea2))) (q (q (w 0x9943bd892f1282 0x38dc27483f11266 0x2d1403c81711786 0x24f4649900084cb) (w 0x9944a390fd093a 0x138449783af0f52 0x2f0c71b83f11266 0x1e65a2817100f2)) (q (w 0x191c56b8729176d 0x1e603c89d682e3 0x4ea132c3a313d1 0x9c079413b8cb6) (w 0xfc6293853081e7 0x3c122c7c3e500ed 0xc37a4625874e 0xe6c73b82a10a1e)))) (q (q (q (w 0x17043d6827907da 0xa862ba86f48007 0x3d8c336873b0a55 0x15142da862b04ee) (w 0x1c2e087ad0a82 0x17640168e3c8a1f 0x1506289800d0c42 0x39d22bac5251f05)) (q (w 0x58c39184db09d2 0x164c770869504b2 0x1c2e087ad0982 0x144c2a085750006) (w 0x1a5a001c5c11c06 0xa0b1c6950c0e 0x141429840038a1e 0x154c00980170a06))) (q (q (w 0x26d403b450f8b82 0x1f3e1f28e688a83 0x14e02a805307c5 0x22d65ed87032189) (w 0x1d14484c73f2191 0x2e3445a491b84d6 0x246c34a85910e8a 0x22d62e087ad04f2)) (q (w 0x24fc2888ea31279 0x3a2c658906b1dfa 0x143c75088b50736 0x35e2287c5c10f5a) (w 0xc2c19e870f0596 0xe6c6588e770dea 0x1d1245ac7ad04f2 0x106c45a8ea120e6))))) (q (q (q (q (w 0x1cf43d68f090a96 0x3242001c0030a1e 0x6fc001450f873e 0x55c08d8f908007) (w 0x246e6e08076916b 0x2c624dad07d0dd5 0xca41df49d78f46 0x37a463e8ca88653)) (q (w 0xeb24ecc24b0716 0x6144a3429b8536 0x278e8648f28875b 0x25c180829d19e1) (w 0x27a61f2839b20ee 0x1f3a4f5cd1510cd 0x18d41f2812d20e2 0x27ac46d45478a8e))) (q (q (w 0x151c0ae815713d2 0x431c3a143e587ca 0x3abc1f28e408a8f 0x187a1f2c0770006) (w 0x185c3e346359e96 0x207c42884948e87 0x1f248a883b6892b 0x3d6448088fd0f96)) (q (w 0x45cc7e18d9e8f8f 0x27a63958e328f9f 0x17b24f5c0251481 0x7044aa49ed97b2) (w 0x281e1dc8ab30206 0x65a513cdbf1a91 0x8061fb82011caa 0xee2539c43f1051)))) (q (q (q (w 0x2ccc48a49e993d2 0x183c61a49158516 0x38040024aa3922a 0x2b5c53581790e52) (w 0x2a146df88ab0fe6 0x17cc121867b1142 0x2b5e11d8d96955f 0x31b471986f7106d)) (q (w 0x2b6e03c8a08906f 0x6ea0e3c5c1038d 0x1b7c1c74ae78876 0x23d45e38e330c1e) (w 0x170459987cb10b6 0x43fa1c7c43b0ea2 0x38044aa4b358452 0x2cee59d8a749683))) (q (q (w 0xd0437a4b47999e 0x2d7e09083cc96b7 0x1d925b1c64121e9 0x229c61b47278e4e) (w 0x2e3621d8eaa96e7 0x1fc454788611cfd 0x3a7a5d4c43f0fd6 0x5440794bbf88f2)) (q (w 0xedc1dc8bc70cea 0x2a3c3e484cf1436 0x23f4431884b0f96 0x124726890111f6) (w 0x9c3de4bc39d26 0xee47f08fa102a2 0x2ed41ec8e13076e 0xf44004884b0f96))))))) (q (q (q (q (q (q (w 0x11fc58b4bc58746 0xeac1ed4bc9829e 0xeae1e8800907ae 0x1b9216fc3a305bd) (w 0x232418183711f02 0x158c2c3884d159e 0x1d8c57887810bfa 0x23d44808bc71a82)) (q (w 0xf44004875105be 0x2b8a2fec43b0746 0x212c3e5879f1a5e 0xa2c1d183d10012) (w 0xf261e480768dcb 0x24d23cfc12716f9 0x2f5c25848c980f2 0x17f624085fc95c7))) (q (q (w 0x25425ecc7511f25 0x186c7174be1824e 0x49c1dc89510f96 0x38ca5f1c43b0206) (w 0x1d742fe4bb19762 0x31425c82168bfb 0x12e602a86c0842f 0x274a5f9c48102e1)) (q (w 0x2ca600c9c11f8a 0xcd607680e7066a 0x17cc0a3824317e5 0x303e09f8f4297e7) (w 0x39ea61cc84517fd 0x26e2624c6410c26 0x19ea625c7510902 0x30e450d4c4d9b5e)))) (q (q (q (w 0x23d45d84c398ea2 0xedc41d87cb1166 0x11fc7a74bb18876 0x11147f5876298af) (w 0x31fe200807698df 0x44c5e381cb0771 0x1c3a0e5c4410746 0xbdc1378cb10cbe)) (q (w 0x23142608af9012a 0x1dd458481e10c62 0x410439b862d0ba6 0x7863d38af31936) (w 0x39da462c75117bd 0xd7e1af830b0dea 0x1c8c2b882f71c79 0xd7c38742f78b82))) (q (q (w 0x6fc041899905ee 0x7847c684c10b22 0x1e9c39a87371936 0x410449a41e180f2) (w 0x94089892685ef 0x1a3403b862d0c5e 0x1704579821d2156 0x25043d390a11936)) (q (w 0x37ac0f082f72082 0xbdc820894885ef 0x18842e842f78e6a 0x18b47928d3086bf) (w 0x170457c8ad30c42 0x38f428585110f4e 0xf2a387c73503c2 0x3d32200c4010242))))) (q (q (q (q (w 0x23ac0ba4bdf8c5e 0x25a421c810d028e 0x100403b83a317be 0x249444f823f0066) (w 0x19c04780950106 0x37ac50b82f70e1e 0x3ffc50144018e6a 0x3d3a200c7350802)) (q (w 0x8d47e5470f8902 0x2f52645cc2d11d7 0x2c32648c3a30902 0x32c44288f3f0dee) (w 0x24441b7881f013e 0x95c636831f03ae 0x20145548b3f021a 0x27ec4aa897310c6))) (q (q (w 0x121450388f511d2 0xe3c3b28c2d0906 0x2467a8b911902 0x1dc10e85c10ea2) (w 0x1b7c7cb8af890a3 0x23d40ba876700ce 0x2acc41e87cb0fe2 0x34ac1d18447021a)) (q (w 0x21444f789571dba 0x183c317862100ee 0x2b4c57985b5043a 0x1e9c8508c9b0b82) (w 0x37ac16e87410ea2 0x78439c840105ee 0x27ac3ce8d5085ef 0x7860f0866f05ee)))) (q (q (q (w 0x86a17bc47917d5 0x181c30489c71f2a 0x2ccc009851710b6 0x162c030805d12de) (w 0x14d467f83b90ad2 0xe8c2e889510a72 0x2c3c09380810876 0x26fc76081031772)) (q (w 0x427a200c7390a22 0x1b84371867d0ea6 0x8f430d84350eca 0x25444e689c317c6) (w 0x23d441e88a7024e 0x40c21d83b90f96 0x271c1af8efa8b17 0x20429c859f0b16))) (q (q (w 0x20d45438e231772 0x272c081843b0772 0x1ce44df83a30e6e 0x162e289902a86bf) (w 0x1da2dac63b1d49 0x38ec7d8445988b2 0x25bc833896d134a 0x3d1c295479d898a)) (q (w 0x281e6bf807690a3 0x4502579cef900ed 0x8dc2364b0d8be6 0x11b632385f3028e) (w 0x40c5878e87125d 0x227603c889c97c7 0x1e4a5f5ce732189 0x1da3c9c261073e)))))) (q (q (q (q (q (w 0x37a408a4c819a16 0x1a5c32e8516822b 0x19643484c938d2a 0x324c2d785171f62) (w 0x27543cc826b1336 0x127a649c89d138e 0x2fac796449f8f32 0x324c497849f0a2e)) (q (w 0x275444e89c70e76 0x127e03c89d11316 0x3b8478483790cd9 0x23ec4978a8f04d6) (w 0x7c48d78a770bea 0x1dec7c487510f3a 0xc4df87ad093e 0x2744344807913a2))) (q (q (w 0x43cc278400380f2 0x30c444a437989ea 0x3c6442a44f1a1ee 0x4cc60081ba8f3b) (w 0x1d7409f870f00ee 0x10ec6484855898a 0x40c42a892f161e 0x88c5f0892e90ab)) (q (w 0x1da42ac8550452 0xc4e0489d9d5a 0x1cd44ea485590aa 0x27425f5c85517c3) (w 0x33fa5f5cbeb0bea 0x27040818b0f0876 0x274224fc855093e 0x2fac3a38c938e6a)))) (q (q (q (w 0x21544ea849f125e 0x21560998076893f 0x27043ae8c010876 0x1c845548dcc97d7) (w 0x741ac4ca98fd2 0x5e40bf80f90086 0x1fcc4028b6703a6 0x26fc39e8c3e8087)) (q (w 0x1fb44538e871822 0x74e2f9885d10c2 0x2c4c45586451821 0x2f8c62487f31752) (w 0x1ce44df814708f2 0x74c26784d30696 0x254486085f30c36 0x2fac5878133125e))) (q (q (w 0x27044e689c30206 0x3d820e9c07700f2 0x74c6e44ba9828e 0x1eda5f1c9d30aaa) (w 0x51409e88cf003a 0x5e40bf8c1116ce 0x30dc3f588a30fce 0x17cc30d810d0f8a)) (q (w 0x24348c59180803b 0x30464e187b700de 0x243405582492231 0x233c33f859f01b2) (w 0x27344e1836f1822 0xfc2f985450aaa 0x19c0a0896f027a 0x8453883069967))))) (q (q (q (q (w 0xee41df86110e62 0x2a145998a8f0f8a 0x17cc21d885910b6 0xbac1d28822860f) (w 0x304445587cb0772 0x134c1b7834b1966 0x1cdc4e58307199e 0x90c00e89510a8a)) (q (w 0x155403c89c10876 0x4f401f89c3139a 0x3032175c14112de 0x134c39883a50696) (w 0xee48958611199e 0x2ccc3e28a8510c2 0x10ec3f587e90fe2 0x5fa183c5f30486))) (q (q (w 0x2254183817905d6 0x2df40818131023e 0x90c2f9801d12a2 0x1cdc4e589cd1386) (w 0x1e44e0843b0aaa 0x142c1af8dc88263 0x1e44e084011392 0x274c5f18131125e)) (q (w 0x23d45e38be08263 0x134c1a589390f96 0x8f43e2885b099e 0xfc4a889c90c36) (w 0x2fac5dc81270802 0x274c4e689c3161e 0xbae08180791382 0x29b46f2804311e9)))) (q (q (q (w 0x1f1429e885b1146 0x17cc121861b003a 0x1a042ae81d2803b 0x270c30d801d03ae) (w 0x17cc4e08243139a 0x1ffc03c810317d6 0x763f988ab0fd6 0x1fac18386170f89)) (q (w 0x14ec00e89508087 0x10c03b81d30266 0x1cdc4e589cd1386 0x1e40818beb1382) (w 0x745d48178803b 0x270412181030be6 0x274c175892f00f2 0x26fc2f989fc803b))) (q (q (w 0x19a471f8e6f125e 0x1cd431f866f13aa 0x4ce4f080791382 0x5f20e9c41d13a9) (w 0x19ec45587f31752 0x20449782430be6 0x18fc03c89c100ce 0xbae2c685910a6e)) (q (w 0x225439a81b50cd1 0x274c0998e0305d6 0x19bc31e860f003a 0x181c7d8858d0b22) (w 0x2b1c49741338262 0x1dc03c89c10486 0xbae5638076836b 0xc1e121830702fd)))))))) (q (q (q (q (q (q (q (w 0xd2c89590990771 0x2eb21a5c4cf09a6 0x174a1afc7530c22 0x219a099c01d0266) (w 0x27043a08add0802 0x2aba200c07700f2 0x8c429dc9ed0a42 0x2ea461185f30c92)) (q (w 0x272c4e18401125e 0x100603c89c10e6e 0x1e44e090e117c1 0x174a200c96f0802) (w 0x2f8229ec60f003a 0x315407245558da2 0xebc44a8031006a 0x6d41b385d909e2))) (q (q (w 0x4cc2008e09043a 0x24bc11e895113a6 0x2704122890d0486 0x3920dac01d00f2) (w 0x77c1998b051cb2 0x2145ba41df8152 0x77c0f381a9112a 0x2544704866f0152)) (q (w 0x100406381b5047a 0x24bc00e89d30266 0x914486821d0486 0xdb20dac0791382) (w 0x39c418d870d071a 0x40fc4ea81b50962 0x31c29e898b0876 0x100470482d9137e)))) (q (q (q (w 0x8f44a889d30266 0x90c497801d0402 0x2704122890d043a 0x38fa099c73700f2) (w 0x1dc56e81911c36 0x7420087410266 0x914486821d13a6 0x1e44e08243125e)) (q (w 0x6d61608fb08267 0x270411e89510266 0x4ce00e813100f2 0x77e37085a31795) (w 0x1e442d58ae31db1 0x38fa0f3c9d50e0e 0x2b740cb819119ae 0xb663c88ed88403))) (q (q (w 0x30b40f3436788ee 0x33644df82010876 0x27043a0898b1656 0x79e0e181f100f2) (w 0x10744ea83670741 0x17cc03c89c10876 0x4c40da81e7125e 0x274c29e801d0802)) (q (w 0x12dc16c42018266 0x10744ea8201137e 0x17cc03c89c10876 0x4c40da81e7125e) (w 0x74200853d0266 0x30fc29d420193a6 0x17cc1008ba90e6a 0x270c0da81e7125e))))) (q (q (q (q (w 0x272c09880791382 0x274c00e84010e6e 0x74a00ec1330a7a 0x391a098c5f30e6a) (w 0x6d603c89c10e72 0x30fc0da8b3b179d 0x395c03c89c113aa 0x1d04098892f15ba)) (q (w 0x30fc4638f608263 0x4c41d7873513aa 0x30044a880791382 0x274c29e8133003a) (w 0x1cac5ea401d80f2 0x4c621c89b9047a 0x1da099c7a30ef1 0x43489541b587f6))) (q (q (w 0x3c9c03b41d3846a 0x806231807683cf 0x1da14bc29700ed 0xf1c03b42d98806) (w 0xe861e5807686cf 0x1da151c2a300ed 0x112c03b43c787d6 0xfae22b80768797)) (q (w 0x1da096c12d00ed 0xf3c03b43cd879a 0x4de1d78136879f 0x1da097c12f00ed) (w 0x46403b411d823a 0x48609080768233 0x1da094c12900ed 0x4d403b43c18782)))) (q (q (q (w 0xf0e1e18076826b 0x1da1fcc3f900ed 0xa7403b43fb87fe 0xf9e1f38076853b) (w 0x11ca1f4c3e900ed 0x114403b43ff875e 0xa7e14f80768803 0x1032201c3af0825)) (q (w 0xebc207440d875e 0xa9e1d782a6881f 0xab2155c3af0555 0xebc23742ad875e) (w 0x112e23280768827 0x1da228cbf500ed 0x300c03b4457995a 0x119662f807688c7))) (q (q (w 0x1da229c45300ed 0x330403b446f9912 0x12de1d78cd488e7 0x1da278cd1d00ed) (w 0x35b403b453b933a 0x17666d180768a7b 0x1da334cd1900ed 0x357403b470d9b4e)) (q (w 0x1ffe4cf80768ef3 0x1da44acab100ed 0x386403b48c795aa 0x26766f880769317) (w 0x1da1e9c3d300ed 0x346c03b499f9616 0x29b658c807693c3 0x1da50eca1d00ed)))))) (q (q (q (q (q (w 0x3b9c03b4a719e22 0x26564ca8076955f 0x1da176c2ed00ed 0x2c9403b4ab19c36) (w 0x2b567988076958f 0x1da56ecb4300ed 0x3b8c03b4ae39f6e 0x2c2e7e68076960b)) (q (w 0x1da587cbbd00ed 0x119c03b4b199f36 0x1bce1d786f288cf 0x1da592c3af1e0d) (w 0xebc28c42a5854a 0x2cae86a80768a33 0x1da41cc3af1071 0xebc87e486790ce))) (q (q (w 0x2d0e80880769677 0x378a0b3c16700ed 0xebc15a4b75875e 0x2ea61d78ebc856b) (w 0x1da5d6d1a100ed 0x2c5403b4bb99c0e 0xcb61968076962b 0x1da318c3af0c61)) (q (w 0x61403b4bbd9d62 0x2ae655c8076830b 0x1da471c8e300ed 0x116c03b43ad875a) (w 0xa6e14d807688b7 0x1da1d7c3af0e95 0x102403b474b96be 0x275e4eb80768813)))) (q (q (q (w 0x3ba03bcb0300ed 0x53c62b45bf8b7e 0x1eb485d8b089607 0x3fa5afc26b0b82) (w 0x10041e64be390b6 0x6f630481bc8803 0x29ca3b0c5f30ec1 0x2a445bd4a73885e)) (q (w 0x3a948904a918c36 0x2a143f68a2697d7 0x363a513c85910ba 0x21ec5138bcf230a) (w 0x17cc323823d109a 0x2a725fac6190c26 0x208c84b87b7194e 0x45cc688847b1b1e))) (q (q (w 0x3fa452f8bcf230a 0x17cc323823d17ea 0x190c7a58d7a97eb 0x1fcc52f8aa91156) (w 0x300e8b991850fd2 0x294a606c1051539 0x20948e58c118e76 0x3664524842921e2)) (q (w 0x17cc5158a590b76 0x19fc7a5860f0c26 0x299c3eb8a650cf6 0x1fcc6018b4f1156) (w 0x29645138d490fd2 0x16ee2f98c0d1456 0x260a3ebc7291c01 0x2a1409c8ffb2222))))) (q (q (q (q (w 0x2a3c4f44a279552 0x1a745e949e99666 0x1d4424083a317ba 0x144c7c34c038876) (w 0x260c59a894498ab 0x434c3a24c5794ce 0x32267ae874498bf 0x329e3d6839b1ced)) (q (w 0x2a146ba908d0bd9 0xc8c79a4cad9552 0x1e4e2db87929967 0x10a465ec60f1859) (w 0x1edc7a5887a9983 0x2c5a0b6c10f02da 0x3b0266ac3a30872 0xcf41534cd9824e))) (q (q (w 0x1ab435485d5006e 0x33fe15b8ee899eb 0xe2e3cb838b09dd 0x1e8c1bc8f331929) (w 0xb8c011846886f3 0x1cac60f86da8047 0x273a60fc481139e 0x1732685c2b70902)) (q (w 0xe8c40984690052 0x2ed423c8cea8b9b 0x1b8c41a8a87169e 0x204e15b9001223e) (w 0x1f120b3c25902cd 0x3f5a688c4470c36 0x16b46924d158c26 0x89432486028b5b)))) (q (q (q (w 0x259453289831a22 0x2042824603947e 0x2dd2688c5390a62 0x468c2828535012e) (w 0x49428884571d66 0x313c2058ffc9a2f 0x494688845719ea 0x14d403191a31d66)) (q (w 0x180a627c5110102 0x3466081818910a2 0xadc0a78b711d55 0x299c75c89ff0746) (w 0x260c13986491522 0x111c51f89210476 0x11dc0984b7192ca 0x2dc455f821b1426))) (q (q (w 0x40c4e88d19032a 0x29944b28a53147e 0x180c23b821a96e3 0x2dc489e8a130262) (w 0x313c51f896514ca 0x189c030806300ba 0x3b4429a86070c12 0x115c68b80810026)) (q (w 0x183c760810319b2 0x170473985690b3e 0x49468885ab0b8a 0x4c68d185111d66) (w 0x3abc4ae8aff15a1 0xbfc17e836f0506 0x214423b821d0312 0xb7408181f10436))))))) (q (q (q (q (q (q (w 0x27d411c8b028437 0x257448c8a0912f6 0x44f410d8eaf0aca 0x336422b869b01c6) (w 0x181c2e285c11d82 0x15a400986270c12 0x3acc0928d110b56 0x18c0308e732346)) (q (w 0x204768853500ba 0x3b448bb81310a22 0x49468885c10102 0x144409891a31d66) (w 0x18f404b86f281c7 0x38c282854f0a6a 0x49468885690b82 0x3acc22b8cd91ce6))) (q (q (w 0x7d2071c5112346 0x41e2098c63d0dd2 0x24ec22382330bea 0x3abc520895d1232) (w 0x414c4ff41f58506 0x8dc2238803083a 0x299451f89650be6 0xbd43a781f5128a)) (q (w 0x1aa45ce87150506 0x17142e0806701c6 0x40c01680990a22 0x16ac09886271d82) (w 0x14c42b485c10b8a 0x183c07185110a6a 0x3abc0718e4083eb 0x15963d688dc8437)))) (q (q (q (w 0x9b4760802d0131 0x144426085650d2a 0x1eb44cc85c101c6 0x1a5407087228acb) (w 0xb60168ec081c3 0x133c65a84771749 0x240c07f823906ea 0x1f9c42d90c9012a)) (q (w 0x24d461b87c50e8a 0x16442ca84470aca 0x249c081857b0aea 0x5c0c089471282) (w 0x3a8476080fd01f6 0x106c315802d0a0a 0x468c235821b1332 0x7d430780e30a22))) (q (q (w 0x3f617982a681f7 0x1c7c47a86df1f79 0xa9c59f82f30f96 0x164c2b282bf1426) (w 0x14ac297802d078a 0x7d430785112056 0xa0c4b280e3128a 0xca07fc0fb14ca)) (q (w 0x17cc11b841d0e76 0x3fc2928e31147e 0x7d43078a65088e 0x3ec4b280e3128a) (w 0xafc07e871e81ff 0x373c01b85932056 0x3b0437484990a32 0x7d428880ff2266))))) (q (q (q (q (w 0x1ab407d80e3128a 0x78467a40378a22 0x1e6c38d40fb8a22 0x164c07d83c50dd2) (w 0x1cdc815852b0a5e 0xde28881f5006e 0x38c01b86311d81 0xfc201bc5110ba2)) (q (w 0x28b207dc0130b56 0x26417a874f0bee 0x2e7435485c50e2a 0x235c46d85350a62) (w 0x468c760811f0a0a 0x18a407d862f01c6 0x144401b8e730c72 0x3f40168d3a81fb))) (q (q (w 0x144401b8e730c52 0xb442a8ec0805b 0x17442e08130806f 0x14142a185490a62) (w 0x14440168bb92346 0x16dc8d540fd806e 0x144407e80fb81f6 0x24ea07ec02d054a)) (q (w 0x2d3c35f40ff93c6 0x1d42f988408263 0x24844e88237128a 0x7d64b28945147e) (w 0x86e29484b91da1 0xbce10e84f71811 0x3fc2fa8eaf0a8d 0x1c543a781f50436)))) (q (q (q (w 0x1aa414f83c30e22 0x46ac2cf85c5173a 0x3b042e881030c1e 0xa9407e841b0a9e) (w 0x468c0168bb9006e 0x31b201bc0e30a22 0x1ec402740fd86de 0x191c0a38857123e)) (q (w 0x409a027caa9150a 0x114a07fc2af056e 0x1c7a0fac76d2106 0x4348b0421b8e16) (w 0x134a14fc237088e 0x1f42d642a5860a 0xc1639e89fe85eb 0x1fb46a481050ef9))) (q (q (w 0x1df484b91988787 0x17cc797876087e3 0x2a143238aec8973 0x170425d452f9552) (w 0x43122b2c24d0a8f 0x95c3474569806e 0x16563ca8ebe8b27 0x25bc32f824d1d75)) (q (w 0x16b64e0875118e2 0x10a421d8b2d15e5 0x8b415784cf1e2a 0x1b04431884b090a) (w 0x16442b4890112de 0x3aec2d6865f0b2e 0x3e2412f893713aa 0x469c4e0862f0e8a)))))) (q (q (q (q (q (w 0x26fc6808b7e8b5b 0x49c62282af1e2a 0x240449786c11096 0x275466e8ea10ad2) (w 0x25bc2cb85990b22 0x98c410868f126e 0x27042d6890d0b62 0x18bc0e187451f12)) (q (w 0xdbc68445918006 0x469a2d6cb3d090a 0x16b44b785b184a6 0x16b22dbcf89043a) (w 0x1a3c32f896f0446 0xc4e08c010b6e 0x3e242d7893713aa 0x16de2c8895108d6))) (q (q (w 0x25bc066873f05a9 0x27543418cbf0b3a 0x30044d8857100aa 0x15d457c90631382) (w 0x11ac00180370a4a 0x16dc30785911f12 0x1d142b487030b5e 0x17d4772892e80ab)) (q (w 0x33602a85170e8e 0x3e2411185c10b59 0x16c4142456992a2 0x11ac600856912de) (w 0xe00189c1019a 0xc066caef1f61 0xe2e080550a2e 0x275462886590199)))) (q (q (q (w 0xe02a85170006 0x15655780a31b29 0x3363de8e97104d 0x34e2001c0030d11) (w 0x1e9c56945698c9a 0x26fa2bac00313a2 0x95c49787391916 0x18bc2d7869504a6)) (q (w 0x1e9c2ba860f0a2e 0xc4e880791382 0x300421d889c8b23 0x274403c89c10b22) (w 0x27422c8c75d0006 0x16462c8800317c2 0x1644012862d0ae9 0x33522c8c00313a2))) (q (q (w 0x5322d6c47f029e 0x2f840a6ccdd090a 0x274c4a88c010446 0x25bc2ba862d0c5e) (w 0x274403c89c10b22 0xc64945758006 0x272c3688f608b23 0x274403c89c10e6e)) (q (w 0x1ce44e845b18006 0xa3c06645b78006 0x324458e8aa90222 0x5240a8895910b2) (w 0x33541d189c9179e 0x1e6c5038b250872 0x24bc2db89bf1c8e 0x16444ea8c3f0b62))))) (q (q (q (q (w 0x27044e189cd047a 0x7439b89cb00f2 0xc4e88575138e 0x1d3c27d840c819b) (w 0x25442c8c79b158e 0x15d44e3801d019a 0x1ce400189d100f2 0x272a066c00313a2)) (q (w 0x1e44e087370aaa 0x334a2aac00313a2 0x10342bac7750782 0x15544e38f490c5a) (w 0x27443cd8079137e 0x1c6a2aac92f0006 0x3914871858d0b2e 0x27443cd80cd0dd2))) (q (q (w 0x3a5c411458d8006 0x9c1478aa91ca2 0x2c7466a8bd510b2 0xe8c21c823d179e) (w 0x44240c48cd2804f 0x256401389c70313 0x15544a88a070746 0x275472389bf0b22)) (q (w 0x272439a874f0e72 0x270c4e6879b0b1a 0x1cdc4e580791382 0x33431f800313a2) (w 0x72c2ee80f2804f 0x2a9c50d8eab076e 0x1f2c54788790f92 0x23ec47e82bd1096)))) (q (q (q (w 0x1d4453a8b1f1202 0x18fc4e689d51c8e 0x1cdc4e58699019a 0x274403c89c10876) (w 0xe8c01389d30006 0x1ce45038735137e 0x272400189d102d6 0x1c3c0b9847481e7)) (q (w 0x1cd44ea8e4713fa 0x18fc03c89c10876 0x274401389d3019a 0x24bc4df81470006) (w 0x5d428b85bc876f 0x15c403380f70b2e 0x170429885370a0e 0x1cc42f7851b0d66))) (q (q (w 0xf6c1eb82bd0576 0x240447d87e91096 0x391c53a8c051542 0x27044e189cd13aa) (w 0x18fc39b89cb00f2 0x274400e89c7019a 0x24bc4df81470006 0x274c4e480f3076e)) (q (w 0x127c76340f3804e 0x197432c896f1f62 0x3344df80f30cc2 0x9c00e89c713a6) (w 0x274439c800313a2 0x271c3d380370006 0xc4e88027003a 0x28c09781ee8007))))))))) (q (q (q (q (q (q (q (q (w 0x2d342c38c42803b 0x10ec3ce40279b36 0x36426940cd8afe 0x1f5405040d781ae) (w 0x11ac03c89448143 0x1e9453640f39fde 0x165c8b240f78c5a 0xede31687a519ee)) (q (w 0x20e220dc41b22d9 0x5427086eb06ca 0x31542e981370eea 0x2c24653839b22ca) (w 0xedc20d85c112d6 0x18b4079816b0f4a 0x994529436581ee 0x308423585191492))) (q (q (w 0x5ac1e8827700f2 0xc07b862d01e6 0x3ce3168e7306ca 0x3eaa07bc4050005) (w 0x44221b2c9ad0e6e 0x88c2d643b784a6 0x106e4a989ac880b 0x127e09683e91439)) (q (w 0x2ed228bc487154d 0x123c5438aa9204a 0x30bc3de87ce8a33 0x2c3c6408a2c8aab) (w 0x3e7c4d98b3908a2 0x4bc55c457f87ce 0x317a2bfc57f1ff6 0x434a2c3c73f006e)))) (q (q (q (w 0x1ce44a2458d806e 0x1d14357858c8b23 0x16b661287648b1b 0x10322d8c1e10005) (w 0xb742dbc74f0e72 0x43c03990788b7b 0x207467c85548c07 0x1e0a303c8630fe6)) (q (w 0x93c87c46099a7a 0xc0618080028c63 0x116a31ec27f1351 0x4641e4445b8f46) (w 0x1ace01b8a488d13 0x318a35fc0bf1459 0x16cc4d646c18562 0x2abc7358b048de7))) (q (q (w 0x11bc516470ba0fa 0x19bc17687ff137a 0x41b238ac1b504a2 0x17c46d0471b82b2) (w 0x1df63a88bb68ec3 0x5a60da87ff02d1 0x6d40b48c2702cd 0x9ac62c8e610322)) (q (w 0xdc5834169836a 0xfac43f87090f07 0x26a23cec1e7065e 0x1e7213fc27f21b2) (w 0xf2c0b5827f1bd2 0x246213fc77b03ce 0x3bac4bd895d0442 0x6d404981968f3b))))) (q (q (q (q (w 0x1c5451f47a584ce 0x21fc55e8c8c8e2b 0xfac0da8251184e 0x308c61447b183ce) (w 0x290c4fa897b0f9f 0x13d41b487828fab 0x6d4613887f1bd2 0x79c19783cb07d6)) (q (w 0x2bec8d789548797 0x1164214841d0c36 0x1e0e2f8832f030a 0x261c30d814f1cc9) (w 0x17c43c18a0312d2 0x61422c84291cce 0x10a41e587d5065e 0x1e7413f832f030a))) (q (q (w 0x11640b487a50f62 0x124436b43cb83ce 0x27fc4b28a670daf 0x10a41e58983147e) (w 0x79c197818508b2 0x1e43d8827f02d2 0x61421487ce84ff 0x25ec4fa81e7065e)) (q (w 0x1e5c52143cb82d2 0xf2e13f81690796 0x25923c1c79704fd 0x299c4c189ff0dae) (w 0x61422c84290f52 0xf2c13f81e7065e 0x6161e58eaf0f06 0x3abc38a87a904fd)))) (q (q (q (w 0x236a1e5c169030a 0xbb438d87ff08de 0x61413f84e7036a 0x5a60b483cb03ce) (w 0x6d417680e310cd 0x9ac6138b18830b 0x5a60968169030a 0xa0c2c2511379)) (q (w 0x1934548407f80fe 0x2a3c2d68eaa836b 0x38c4fb41e79666 0x70609381c084ff) (w 0xbb6223861b0ed1 0x3ea1e5c6ed0e41 0xa237c6270b9e 0x189c00942fd85fa))) (q (q (w 0x2dac00144e78c6e 0x1b5e0a78d748b5b 0x2122376c037146d 0x1924553814f1b6a) (w 0x1c6e1cb83448e2b 0x1e0e3cb8a7909e5 0x7b23cec4990ee9 0x55c0ae801913ba)) (q (w 0x88c49447a599ae 0x30c49347b1846a 0x8a449d40c38f62 0x252a3d8cba712f6) (w 0x24ea3e7c23d0462 0x241a3ead0c12116 0x252c4bc8239010a 0x6404289048fff)))))) (q (q (q (q (q (w 0x55c3ff8223045a 0x8740c88e61032e 0x3f1a116c3e9025a 0x8b61f4822d025a) (w 0x1ffe02984631fb5 0xfa4410c21d0321 0xa043d2822d024e 0x8b40e184c502d6)) (q (w 0x8b4093821d032e 0x8c44bc422d87d2 0x3c2c0cd47a591b6 0x55c3d28ab10337) (w 0xfa410e815b02ba 0xbc1d047a5845a 0xfa410e8129031a 0x310446d402f8f4a))) (q (q (w 0xfa4093818d0ffe 0x6323ffc16b0502 0x24641f4818d8126 0xbc3ff895d0472) (w 0x8b4262821d0f4a 0xbe116897b025a 0xbc410823d1601 0x632017c3e90f4a)) (q (w 0x8c40cd895d024e 0x1e9401781f10446 0xbe10e83e9045a 0x63648182431231) (w 0x66e11f82451275 0x4bc2398ab92349 0x2e62116c73f1fc6 0x114429d83e306b6)))) (q (q (q (w 0xa8c6408ab91fb6 0x2e623d2c12f08e6 0xe3425988db00a6 0x8b43d2898b187a) (w 0x6342c382431342 0x227401787b10336 0x28fa116c21d0e7a 0x90c2c847a58e72)) (q (w 0x1ffe017822d0f4a 0x11cc051853b01cd 0x3fec803857f025e 0x12cc06287390276) (w 0x262c64d89b281cf 0x8a44a240e781ce 0x39c64d84739306 0xbc116821d0ffe))) (q (q (w 0xbc64d894481cf 0x248229dc7ff045a 0x39c29d823f1936 0x2482073c7ff045a) (w 0x1644116823f0e72 0x44622c8c22d005e 0x32ec029900b0156 0x26cc05f859b1fb6)) (q (w 0x2ac4d648218b8e 0x15fc16b813b1c2e 0x171c39f83e30d16 0x2c3c516457f9042) (w 0x12cc7ed84510546 0x260c4d988210afe 0x164429d82290e72 0x87411687ff01ce))))) (q (q (q (q (w 0x259411a894481cf 0xd9c1989064845b 0xa8e05f80111fb6 0xa8c199833f01d5) (w 0x87447580bf0b8e 0x30c0088fdb0faa 0xbc2c3802f01ce 0xcce39c822c8547)) (q (w 0xa8e01780e70546 0x197c32d81bf1fb9 0x16c2c38219046a 0xa8c39c83e3045a) (w 0x1f54061821d02c2 0x258202dc02f01ce 0x2b5400c42a3835e 0x6cc238415f82be))) (q (q (w 0x2b5423183c90032 0xa00cc15f133a 0x13143ae80190546 0x16c01780c30e7e) (w 0x259a00cc0e7046a 0x8d4073801908d6 0x39c199802f0b0e 0x3a841164019805e)) (q (w 0x161c0178019078e 0x641e3802f045a 0xf1c2c3894480b7 0x7aa061c02f0032) (w 0x7aa073c1a9023a 0x1a2c009411d90aa 0x140c2eb415f82c2 0x21540f780ab02be)))) (q (q (q (w 0x39c00e811d035a 0x2a442a81ee803b 0x84200ec01d1fb6 0x3146f981dd07be) (w 0x2ae10084511fb6 0x16c055862f0039 0x151a00ec21d0032 0x15cc0f440ab8cbe)) (q (w 0x151c32d820d1dfe 0x1142073c8550c5e 0x4760f582110966 0x4740d68ec71dfd) (w 0x16c42a862f043a 0x237a08ec0c3047e 0x39c08e816107fa 0x87400e8c3d0156))) (q (q (w 0x76061823f00b6 0x3b1c25d865b0aa5 0x197c64240ab90aa 0x237c2e3862f0156) (w 0x7400a800b0022 0x30c11f805b043a 0x16e3a28a3e803b 0x90c00e8019078e)) (q (w 0x1cfc86340ab8186 0x90c00e8a3f0156 0x641e383e70186 0x1b1c39f897e803b) (w 0x8a448440ab8006 0x7423983e70156 0x1d140178019078e 0x641e3801d08e6))))))) (q (q (q (q (q (q (w 0x25b42614019805e 0x76310826b0f56 0x225a017c097145d 0x14ca055c0031506) (w 0x368444b40c38b8a 0x140c00185f52346 0x1c8c1b7894e81cf 0x1e0431f86f72142)) (q (w 0x212c42c890115e2 0x1d4424083db150e 0x265c15b8735113e 0x1cdc3d3807911a2) (w 0x51c2e080e71366 0x22a2073c5030006 0x28b208ec27901e6 0x329c03c80031506))) (q (q (w 0x47428888970dea 0x57e2858503061a 0x264c65c8e210005 0x140c0af828101ce) (w 0x3a8451640e7912e 0x57c14080e703c2 0x16dc2ba40e78a06 0x18b44d98c9b03c2)) (q (w 0x39c4db87a108d6 0x140c0af828102d6 0x236a073c5032346 0x41dc496415f8bee) (w 0x1d8451641618502 0xa040b08b450006 0x39c46d8503125a 0x1d245164161912e)))) (q (q (q (w 0x236c0b085f300f2 0x3abc46d41ad81ce 0x1b446e941b381ce 0x1cdc39a88d1113e) (w 0x6b44cb81b31366 0x39c46d81610a06 0x22a43688996835b 0x39c46d873900f2)) (q (w 0x6ce39b88d102c2 0x436486b87351365 0x140c0d681b31376 0x6b43a38a2c835b) (w 0x39c46d81610be6 0x2fcc46d40e78a22 0x174459788a90c1e 0x26cc39a8739113e))) (q (q (w 0xa044cb80e708d6 0x4dc2ea41619136 0x11ac03c89b2826f 0x57a0b0c1611136) (w 0x26b208ec89b023a 0x153c2a4811d00f2 0x2aa08ec1610a86 0x2d145168161005e)) (q (w 0x39c08e8f0f15c2 0x5842a1854f0a92 0x2f0444f402f9136 0x1cd488282b7226e) (w 0x2dd42e888a9112e 0xd948ac87390006 0x1524073846b135a 0x226c0b085430a9e))))) (q (q (q (q (w 0x39c22b802f1132 0x22a4368889e8157 0x57e39a889e823b 0x183c74088a917e6) (w 0x226407385d10e72 0x26b405588d7005e 0x153c2a1889b08d6 0x1e3a017c1610a92)) (q (w 0x66c0c640ab82d2 0x63618b81b082c3 0x2d220cdc25b1d69 0x92470841ad84aa) (w 0x6ce2e3850e8363 0xe2a0eecc8f0811 0x138472541e18952 0x8363698b4c8403))) (q (q (w 0x2d0a114c5f31d85 0x1b5456742a38876 0xc5e2408930861b 0x2fba199c9a3131d) (w 0x10ec4f443658be6 0xf7e071849e8717 0x3fc200fc6c5003d 0x1e8c35344098ea2)) (q (w 0x156005805488af 0x7d2070c5c701c1 0xa2400041f58ede 0xa2627183808003) (w 0x1d3c1c0c40b0005 0xe461c880028817 0xa1c9c3930005 0xa5c00142998532)))) (q (q (q (w 0xe0e1c18002852f 0xa1cdc39b0005 0x101c00143f587ea 0xfb61f68002880f) (w 0xa1fcc3f90005 0xba4001439d873a 0xe1e1c3800285d3 0xa1c2c3850005)) (q (w 0x25400140918122 0x25e04b8002812b 0xa045c08b0005 0x20c0014087810e) (w 0xa7614e80028107 0xa1f9c3f30005 0xb0c00143e787ce 0xb1616280028587))) (q (q (w 0xa163c2c70005 0xb2c00142cd859a 0x23e04780028597 0xa177c2ef0005) (w 0xfec00142c98592 0x11c663f800287f7 0xa17cc2f90005 0xbec00142ff85fe)) (q (w 0xb5616e82d48007 0xaa216bc2dd05ad 0xb7415342a985ba 0xaae16e82aa854f) (w 0x26217dc2dd0829 0xb74201409985ba 0x103616e840c8807 0x16ea16ec2dd081d)))))) (q (q (q (q (q (w 0x10ec021440f8486 0x1ab419e82a68087 0x25c29a42a78d52 0x127e0718a0a882b) (w 0x2262254c73d0065 0x225a259c9ef0592 0x3dc4f244e1806e 0x5ac355828089c7)) (q (w 0xa0428284148503 0x1b24270450381ce 0x2bca270c5030e8a 0xe0464d450587d2) (w 0x10ec40988968a1f 0xfdc16c88a9054e 0x1cdc46880e7005e 0x13845168b451132))) (q (q (w 0x1e9c3e645038a06 0x1d7407385030e9e 0x18f42a78543005e 0x5ac2708a2d0e6e) (w 0x138475088d689c3 0x14ce03c8a2d0a07 0x3fdc27080e7026d 0x3c4c86e413781ce)) (q (w 0x14cc44c453b847e 0x1e4439c811c8a67 0x234427088d70e9e 0x4dc46d85330e6e) (w 0x57e72f815e823b 0x138446b83f51152 0xbc09b88db0a66 0x425c2aa411d823a)))) (q (q (q (w 0x2a8c44f885b0fd6 0xa2c3628ecf0e6a 0x234408e82a7112e 0x39c44084f90e6e) (w 0x138446b82430be6 0x4dc46d85330876 0x3abc516411d805e 0x47609b88db023a)) (q (w 0x14c404c84c101c1 0x170423885391dfa 0x47427080e71936 0x226204cc7a70e6e) (w 0x235c017807902be 0x26446d402f89c2 0xbe5168cb7005e 0xba04ccd4f16c1))) (q (q (w 0x3d2c82540e18a06 0x57e1cd8300826f 0x43c0bd80210775 0xa9e1f685ac8043) (w 0xbf227cc09705fd 0x3ba281c3f3012e 0x21e0528391010e 0x16fa299c2c901c1)) (q (w 0x1e45074543873a 0xfe4277454794b2 0x24fc5a28a0c8a93 0xe1c18d454f8e6e) (w 0x1c2c545538726 0x15d604b85368ae7 0x15fe532843b18ad 0x146077805101d5))))) (q (q (q (q (w 0x3822c3c08b1ef5 0x162e7ba819502ba 0x14e2c5805301c1 0x3822c8c46b128d) (w 0x3c3a2dbc58b00fe 0xb9a2ddc6210c56 0x28da0b7c16f0902 0xb0436645bf9506)) (q (w 0x3822eac85516fa 0x2f3231ec15902aa 0x38c2df465b87de 0x1a9e03682e48b7f) (w 0x347a354c735147d 0x2a1c5a783d90bc6 0x38c51b46ab856e 0x1b365418a3e8d5b))) (q (q (w 0xe8c88f86ab1069 0x1aa2355c6c50d32 0x1c9c68f45bf8b7e 0x20d43e58b4f11ea) (w 0x1b563c8840a8da7 0x2bda393c73500b5 0x28fa3a4c6af01c6 0x16fc39387490daa)) (q (w 0x16fc39d8a388b7f 0x1b5614e88e28b7f 0x24ea393c08b1bbd 0x1cd451f85bf0bea) (w 0x1d260a382648b7f 0x1dbe2e98b850791 0x28fc01b86af2361 0x17d451f478f95b6)))) (q (q (q (w 0x1f3651c87370f57 0x2a0c04b478f8f1e 0x2d1451f80e3146e 0x1ffe3c7893b1412) (w 0x24ec5048b4500b5 0x44540cb405b8f1e 0x16c36480f7030a 0x290c511897b159a)) (q (w 0x11ac52081690b7e 0x2d1451f80e3146e 0x1ffc3c7893b1412 0x2bdc16582a680b7) (w 0x27d43a28a370d92 0x28fc07187ff00b6 0x28243c7893b168a 0x1d1439f8af680b7))) (q (q (w 0x121417889188f1f 0x290c4ae83d504b6 0x1e3a178c05b0b7e 0x183c175478f81c6) (w 0x65c10e82a3185a 0x23d23ffc12d07f6 0x63c71981392186 0x2ebc10e81030d3a)) (q (w 0x13fc601843b171a 0x1d1436486c30ffe 0x28dc2358a410ea2 0x1e3c4fa848101c6) (w 0x1e3e02d85bf1486 0xbc094829d0741 0x21f40aa81590746 0x2d6453b85db12f6)))))))) (q (q (q (q (q (q (w 0x12044808a750ea2 0x4a62df8a4300b6 0x65410e8c1507a9 0x21644808a770252) (w 0x1e3c5ac8a871096 0x16c2df8a430902 0x874601812c8fff 0x16fc5218193032a)) (q (w 0x1e6c5208b5900b6 0x1cdc51c86c50816 0xba409c78f147e 0x15d421480610d12) (w 0x1c6414e8863099a 0xbfc17e812906de 0x286c030c3db055e 0x12043ff88130272))) (q (q (w 0x1a6402d85bf1486 0x102c3cd8a4116b2 0x28fc39b8a390d8a 0x1ce44fa41298f1e) (w 0x1e3c51f81290d13 0x290c648812c8253 0x874081805b0b7e 0x4a609486ac9027)) (q (w 0x28da26ec4dd0b15 0x27d4071848122de 0x290c3cd8739140e 0x1cdc51c805b0b7e) (w 0x20863c78a3f1482 0x208441cc79b0815 0x20863c78a3f1482 0x49c409844112b9)))) (q (q (q (w 0x208402d8193032a 0x204c09c80609027 0x1ffc5ac84810e9e 0x27d439b8a390d32) (w 0x16c2df8a430e72 0x28fc41080e3146e 0x40c54d40618f1e 0x286c09c85dd0326)) (q (w 0x1ffc030843b0746 0x27d40718a370d32 0x16c39b8a390e72 0x2d642df8a430ea2) (w 0x1863c78a3f1042 0xbc23ffc78f0f49 0x64c0cb813918c2 0x290c240895d024e))) (q (q (w 0x27d415b805b0b7e 0x18439b8a390ffe 0xbc63c78a3f05b2 0x4e410e8b6d07b5) (w 0x11040968193032e 0x120441082d905e2 0xadc02d85bf1486 0x1cdc51c87ff13ea)) (q (w 0xbc6030878f147e 0x38cc6c88563004d 0x23d44808f1910b2 0xb7c58f8b87150e) (w 0x10ec1d18f79003e 0xadc68586fb05e2 0x1843ff89f50902 0x286409488210ea2))))) (q (q (q (q (w 0x1cdc51c805b1476 0x16fc521878f147e 0xf34154839c804f 0x144c228859b01da) (w 0x215429c907d018e 0x5843ea85c50baa 0x16c4d0821d0f62 0x2572030c027006e)) (q (w 0x17142ea89191d3a 0x347c28d85370b56 0x211c54388bf10b2 0x120415b86c507b6) (w 0x51c02d85bf1486 0x1a6449d873913ea 0x28e40138037146e 0x1b8c64141298e6e))) (q (q (w 0x2e445ee861d0c2a 0x1d4424084411b52 0x278466083c885e3 0x2efc178895d10aa) (w 0x11c43a7879b1482 0xdc51b80610252 0x1cdc51c8a19028e 0x1ce44fa85bf1486)) (q (w 0x1eac013893b00b6 0x1e92030c0271276 0x114649d81298bea 0xcec156459b804e) (w 0x174031800301d2 0x1c2e28db9073a 0x10a44a6895c8f1f 0x29043cd84cf19aa)))) (q (q (q (w 0x21640a384810e1e 0x166c4fa91a9150e 0x28fc2df8a4300b6 0x184013893b0bea) (w 0x34cc87288da8f4b 0x17141ce878f1482 0x5cc0b087d5171a 0x28dc17387a5043a)) (q (w 0x46a44218b33006e 0x28e42cd89f50902 0x290c2fa8a3f0e6e 0x24ec02d80610b7e) (w 0xb9c3764027804e 0x290c09489f50902 0x1cdc51c805b0b7e 0x442a030c5f5147e))) (q (q (w 0x1bec78081750a42 0x2eac4ae87d51a3e 0x28dc56386990d8a 0x1fc442c80370f36) (w 0x211c4248a87117e 0x12040a382b707b6 0x2904030873913ea 0x16fc5218a3b1432)) (q (w 0x16c0b5802700ce 0x17d451f87371472 0x1a6436286bc80c3 0xdc5788a370bbe) (w 0x211c42588bf1202 0x12040a382b707b6 0x28e402d85bf1486 0x1842fa8a3f0e6e)))))) (q (q (q (q (q (w 0x1862fa8a3f0d12 0x28dc03080e31275 0x4a439c86cc8253 0x178c602881482e7) (w 0x1b146de82e50bbe 0x24c48c42e7856e 0x1cdc51c82e706fa 0x5cc4fa8a83147e)) (q (w 0x290c030893b0252 0x9c033805b0b7e 0x18404a802680c3 0xf246608f4c8253) (w 0x11c44ae899d11b6 0x1c3c1788083011e 0x17d40a38bbf147e 0x9c50c893b02c2))) (q (q (w 0x16fc521812900c2 0x25c013417380b6 0x5cc3e642e780c2 0x5ce37682e71276) (w 0x11ac51f80611071 0x2c547778bac85cf 0x43944ae8cd508e2 0x51c041808f11b6)) (q (w 0x28fc173893b02c2 0x12040b98a4108d6 0x16fc521802700b6 0x27d202dc12900c2) (w 0x18404b805b08a2 0x1cd45214027804e 0x257421c8c9100b7 0xba030cb451412)))) (q (q (q (w 0x18ec0cb8e610062 0x25741ea812721ca 0x324421d84391482 0x28243a08027235e) (w 0x40cc17e4031968a 0xe4c18041298602 0x25c39b857282e7 0x2654093806085cf)) (q (w 0x321c0c9821d0206 0x1ce44fa812900be 0x25c1c0873705fa 0x290465f897a80c3) (w 0x10a4307876d1d0a 0x4b457982eb0326 0x874081803085e3 0xb6c0ac89bd0326))) (q (q (w 0xcc48d782ff12f6 0x290c17882ad0616 0x9c4fa80e30e6a 0xe045a28a090e6e) (w 0xb9c030840b012e 0x3de409640318e72 0x246474e8859150e 0x64c0ca83d5049e)) (q (w 0xe82030c97b0902 0x145401c88af16ae 0x40ac6c088430a0e 0x3a140ac815507b6) (w 0x46bc4bd80610272 0x290c4fa82b70902 0x28e401387350e72 0xc45a28a090e6e))))) (q (q (w 0x289408c8a1c8073 0x25ec74286ad0d36 0xdf472b8a43235e 0x2344fa8919005e) (w 0xe404087390126 0x1cdc51c8741004e 0xe60188b451412 0x206c45f85cd0d59)) (q (w 0x210c4238b33115e 0xe8c5a28a091716 0xfdc4fa82b705b2 0x1cdc51c80310072) (w 0x55c017403980b6 0x2f82ba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6287809437951800097018229366759442),(1,792724804889280552),(2,19949194611137382822494212),(4,1491011),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,100609676443681),(14,633893310272011227667870621849),(15,38387195256940211869229097),(16,762655692254032948622690271237),(17,59156649663194098976360092661241380869),(18,138555177050236),(19,15033172057),(21,515044718053547161499015979150),(22,1876021),(23,824242854582845560),(24,1121519462786007080),(25,17047003262),(27,229),(28,136904231297120),(33,46691668915620048241870534991365218324),(36,4685909879624235917343),(38,6936846558568276579039490383396940),(39,1022576859423561568849089470468),(40,7674638256168252833927),(41,57430765657760713921413252),(42,631411987850383259507547480116),(50,7637699731475139723399),(59,123708816695348),(60,2040001),(63,84121834545192),(65,9195020328),(67,7674624745369370665000),(69,84121834528808),(71,9195003944),(72,84122371432488),(74,9731907624),(75,10268778536),(76,7748194942241065057763209997778960),(80,1783485376896278532),(85,869264005636980760),(86,41210530509533317509903960959219826808),(91,389300641935207681905832873525591345864708),(93,139646433239129),(94,9961593115210722435078),(96,62870636662084321626095751),(97,108864805740689),(102,63144820480370397701593152072028954656),(103,62266801009150399167463567),(104,77078319199902630703136940),(105,131402243891334),(107,11806281034482084618249),(112,9798992004),(113,1876121),(115,108311694327940),(121,139103321989175),(122,28412155085388391460806675),(123,106115288473640),(125,14631338119),(126,11806713413031996661785),(127,74962182358064795186700327),(137,314474552821352054828417941533),(138,77076142290424057174417565),(142,80273342496821),(144,10000425012),(146,1253509),(148,69520023849405603923410984),(150,10268876852),(151,86321663090740),(152,15237506057474526461990),(153,139102986444973),(154,10000310324),(155,479135186984953884648568411380231012761604),(157,123709756268701),(161,3456759802610970293228846808983953707041439748),(165,9371635109461035032629),(166,4686035980413802119199),(175,869295894159228968),(176,1008889889078911009),(177,1153045214363517088),(178,100066162573463),(179,8301904129063323426868),(180,12953264180),(182,263407354616386068016471487694240978560891386668924934),(183,38387195256937462955843609),(184,38386973855494324340654102),(185,828757450198941736),(192,548888),(194,869295893823824007),(196,139103321923737),(198,8080543201829485658269),(205,707149264204210309),(214,106113543577735),(215,8121016361),(216,923325345322639495),(217,1013416028762390664),(218,314474552489378214395135647773),(221,4686035980413802111001),(222,995397782834741403),(223,1843405),(224,15100780697),(226,28409064391208423985656142097124633493288001970198),(227,1153045213020946568),(229,7708078258839841491549495354630173),(231,11806335077677747380245),(233,96725429056282854917644313),(238,1139516820946296884),(239,2535551293664240172732358511034385),(240,1148524020469530799),(243,15385147574501423636533),(246,123708212748441),(250,76472712488368409553420340),(254,1143998427991883804),(256,76471679385118692879810695),(257,62870636590030026458628232),(262,4021840609816753848364),(267,77077212143019243320066193),(269,1062963875161702575),(275,84625951183758698876117000),(276,436893146400628756),(278,9150287705672744706081),(306,31133566345106709893292054),(314,307041169708493862060008423452),(315,123709823656095),(316,139103321989303),(317,124834577955048838708977696),(318,140754602811568),(319,100065826603062),(320,10939998248),(322,1013430326641557663),(324,623991603678498999639901225117),(329,10773132750418941878293),(330,2150170653798176453410861072367660),(331,95118829191208),(332,95118829854760),(333,1135013217291935796),(334,90718635196456),(335,37782510927654468697956377),(336,1135037413527888044),(337,828746452464836669),(338,435579043755362817560307727573784619073568),(339,869295344537632808),(340,1026915284114505769),(341,1026911433608568873),(342,1026915284114505781),(345,38388006895662307666550809),(346,139103724306485),(351,130855843766437),(352,14698127508),(353,100617059360808),(354,96218475716648),(355,127005338427432),(356,100616522227752),(357,127005875298344),(358,127004801294376),(360,1071983718196174983),(361,1040432129908023431),(362,819750800901324841),(363,1035923583015108649),(364,136901614051380),(365,1035927981531652230),(366,9150449853405432553513),(367,130868618329269356340879401),(372,97317987590184),(373,14765203508),(374,14020088505352818434077),(375,101716033871912),(377,633882126416831126747511791641),(378,113812608000135),(379,14352044306644888641580),(380,828759099600830504),(381,9150449853405433364521),(382,828753601908244520),(383,828759099600601128),(384,828759099466383400),(386,140204376522806),(387,1393940871747516481617255878604299629070811144),(388,311992928758686608703401328670),(390,33551455035463848864268334),(392,11806353092076257017881),(394,314467903397406372079757353001),(395,38386973733881740769042454),(396,33249260523575288963399721),(397,102266259734690),(402,8458074321168365905515481684746257),(404,11363685274753373151252),(405,21103705478202829551900480125868154935),(406,81922609283096),(407,139101174472756),(409,477901982886594815883943747725),(410,515044717463179285298995593348),(417,130302598029444),(420,140203236532400),(421,3568538477255042852988783921808678113652244500),(424,3456787025698743909333700374361388492098052118),(426,15237452002731508555814),(428,19948751844240868136501252),(430,716156463458975889),(431,37782510954695860020543520),(434,4686035998006122569753),(435,103366442385460),(444,9334921797191058325663),(448,136901614051368),(449,106114751782952),(450,97318524297256),(451,11879702568),(452,11437553313092724973609),(453,15385147566805177770004),(455,93398965311575586572345397),(456,97318390079528),(458,11437553313092724842521),(461,12953460776),(462,11879456808),(464,101166076821556),(469,767554863178799545422083964932),(470,138546787024920),(471,5030513005692728290866910381350965),(475,139103321710745),(480,103916265185332),(481,8539907198078623210515696288243737),(482,1135030266232430748),(483,136901614297140),(484,103366442254388),(485,9445804948358646071469),(486,103365100077108),(487,846777896022474804),(489,9408708773485896532020),(495,100615582826548),(498,106115153993780),(499,101717106917416),(500,101717107744820),(501,106115557072948),(502,106115288719400),(504,1012719580189738312597810446361),(505,101717107744808),(506,136901614297128),(508,106115287646248),(509,101715093651496),(510,15100780677),(511,9298010295745312423989),(512,842263300809064500),(513,9150418326556760252457),(514,292764215905869853),(515,136902151184424),(516,115464222261430136812830767),(517,140754199715880),(518,7084382990301290471465),(519,8052730667180552387086685472792601),(520,77380587192420445796605976),(521,1135012671898484789),(522,108864805740584),(524,37783433282871452972195881),(525,5030547674663953338593341550526584),(526,38388006895682650980712480),(527,126035017979635242799349786),(530,557135585567047417109750620296),(538,1711436584052023325),(549,139100905906228),(550,140204712665245),(551,1139516821147476115),(553,1139514621251829812),(554,9445872497402972487837),(555,9335115465172194959522),(556,106115556941876),(557,9334921797191058325556),(561,101166680801332),(562,76169411045734636842025012),(563,139100570230836),(564,13134545706772720951337),(565,2072697),(566,38387453493360437479317529),(567,139103053193351),(568,136901613223976),(569,9150296712871999447073),(570,2287666511357753368596),(586,262462633466165444101101944862),(587,118479379190005248588890142),(588,1139547059999326328),(590,139103590424764),(591,105563384741952),(592,869299743725289634),(596,12282273918),(599,1148522920622260386),(600,1148522919883980959),(601,58034601211620937035071528),(602,115463853326531619520241686),(603,1135011021691519029),(604,846835615589746799792688979993),(605,1013431975908999325),(606,1144019871287656606),(607,1144019871287582878),(608,126458804101254),(609,1144019320927789214),(622,828762947488784520),(624,84122438516868),(625,633902376256351068415522447400),(627,139103053660295),(629,89767428043307229095829545),(632,16979828788),(636,828759099600740392),(637,16979828889),(638,2150190460838805019490860472279079),(639,93394205601230858849075253),(640,932334193576419462),(641,824250002281013288),(642,103366375186484),(644,178125984538633),(646,106394843783698885439586336),(647,136904298405928),(651,1396148323769294879),(652,15237582629110666403887),(657,2398346975800010727449),(661,126457663250566),(662,9298194909241751044137),(663,15237582622516415496214),(665,824250550828695592),(669,8194885799888424430850827299790865),(670,1139516820878950452),(671,15053020595190753755202),(672,9445602261083559821364),(673,7563885725885284810792),(675,8053940288),(676,77378373754336014173110312),(678,4685909879623900332063),(679,136896043286552),(680,15237452008780970213426),(681,102266460979240),(682,29233155023826909103109874083126882960977139220486),(684,3579082715553922801689),(690,123709957595293),(691,565269),(692,1720444883153936415),(693,140753461944496),(694,689119468974743604),(695,17281748958193625693593963363058196488),(696,9445868003702574022853),(697,15436152965),(698,114362498097192),(700,138554371768461),(703,42208100647457216849416785117988691988),(707,8301904129062719234088),(709,6789226065828122787972),(710,83571004727320),(711,106115288719412),(712,83571206201368),(713,8302034753246813479057),(714,140202833731774),(718,8781663611061588770958),(724,1148524020670759033),(726,869295894293446696),(728,16711950376),(730,16979828869),(731,55617339931263982550155304),(733,1013431426018902040),(734,9445854467609822928937),(742,7261984144513478249273217291558953),(746,1008919576765530164),(748,140204712501300),(763,8120967193),(766,38388006918185803495940137),(768,14020088513049668321325),(769,217895582757060687011158106117),(770,129661795582611912733114394),(771,324020668841039237498354952528067994521461376692723730),(772,314473645684251962642765398038),(783,307041169708493860410606764060),(785,106390084249003342497554457),(786,1878068121399894035),(792,67103020796429785594249361),(793,9150598491985956544632),(794,3925099952609621029030692009565788943832842268),(798,87421443301508),(801,106390158035981287140098077),(805,14093884496543895789647),(813,77378373722796522057474201),(818,9445881497455267430559),(819,139653010940109),(820,869298094457782324),(821,13208364209366676987945),(825,1950088878576943126),(827,940940819941250607205258559565),(835,38388006895661207953637405),(836,136904230830134),(837,8301967182756440096913),(841,5192910944804508034723052925460600),(849,49183545378064469805294304435057606662),(851,89464347790445215167488007),(852,140202765910112),(853,31133566498232946454339625),(857,16643981412),(863,74959267538327718255951992),(864,160950945486661509220533534742),(869,16711139430),(871,2535563673063673692252236503261201),(872,4685936918814521745433),(873,6267574083974059259697620790468649),(874,824242853374230568),(875,15237433991631265382431),(876,1148541613997547673),(877,13208422760010325221414),(878,7637744768021773361297),(882,1072088114392736766869849317405),(883,1837536825003573292),(885,1139516821281816738),(886,15033204832),(889,9150566960191360868472),(890,1135037413527748780),(894,11806479192864413949969),(895,1648386740299874350),(901,5172529480954918044955637892317236),(902,77378373745326066140176436),(903,38388006751547119590703126),(905,141304223694912),(906,29318738769647016182276110),(909,8707732500884695056524),(915,828746454143115304),(919,3837386686475408711687),(921,12987503211926369583192),(929,2576175538225075449395465035399212),(932,3800484172986658922521),(933,103365100068916),(934,32644797613767974040477737),(939,210015244632155),(941,38385608629780440087207956),(944,66527232270377),(951,14020354239722945462324),(956,869298094457651252),(958,314474552489441286234153926688),(961,77076142290418560287391904),(967,8412368394333375078440),(969,923344037020311688),(974,9445872512798282973304),(975,13758603417),(985,67102393472023290916814995),(986,15101288596),(987,1787965337157812228),(988,1860020734655873062),(989,1751958533056086060),(990,1823994134176776196),(991,3318039),(992,1842008532686258180),(993,3514711),(994,15385147558008749203476),(995,2576175537922622593017881794355236),(996,3449175),(997,3547445),(999,711654509541597217),(1000,37782658519626953905217568),(1001,2150079032935904588249800676261892),(1002,1008892088639037473),(1003,37782510954694210417598493),(1004,3318031),(1005,3350799),(1006,3481873),(1007,3547409),(1008,9298154414233064145051),(1009,37782916774043986040168465),(1010,140202833338521),(1011,3514653),(1014,3449113),(1015,871539107576435633693263134737),(1016,3514649),(1017,3547417),(1018,9445602264933595324561),(1019,3219739),(1021,3318043),(1022,3350811),(1024,232751467765222564116929134614),(1025,217895582830901706501524758536),(1026,3547421),(1027,1022632168259496368033604354070),(1028,3514655),(1029,3547423),(1031,519972560685161018099072178292426002579486),(1032,4686022490505305563183),(1036,3449129),(1037,3481897),(1038,3547433),(1039,1769972931565568044),(1041,1783483730447679532),(1042,32039854998555396720312336),(1043,1819512527466643500),(1044,1842030525603495980),(1045,14499618272979467206722),(1048,11252991316006586122306),(1049,1032473428561901739074327486470),(1051,63144820685877512273553139284926767129),(1052,139104932274216),(1055,11363649242107861958661),(1058,3137847),(1061,3547447),(1062,14942340130748496445506),(1063,124826092304153396034289690),(1065,257511175503508768520681955336),(1066,10537312308),(1073,3547457),(1074,3252549),(1076,3252551),(1077,1153060607592603709),(1078,3318085),(1080,84628054184645643940839441),(1081,3318105),(1083,126035128804232467466305562),(1085,14610298737421724516418),(1087,869298643609600052),(1089,4575283464424686755886),(1092,2810177),(1094,11437553318590417354774),(1095,1117019159478968419),(1096,2810167),(1098,1089588),(1102,15100780596),(1106,240188176162202172338383011860),(1107,3514721),(1111,3416421),(1112,3449189),(1113,3481957),(1114,869295344135118995),(1116,4685968444011913338905),(1118,3449191),(1119,3481959),(1122,38388006945207401125904416),(1123,1148557007965921332),(1124,136899398729752),(1125,84628054292730935486103572),(1127,14610298741271156064322),(1132,1860053722890649650),(1136,38386973837475527985979414),(1137,100616321048628),(1138,4422080338314117699579800034803847),(1139,1153060604506030237),(1141,702640711069343769),(1142,2398324456702026702877),(1144,13960265737),(1147,4685954937063738163236),(1148,126034354072493372836585513),(1157,127008693756039),(1159,8412728730136951906404),(1162,126038633730647414276530217),(1163,2576106208444534829790038247866390),(1165,106115154288692),(1166,2576140869556192473976843096408108),(1167,12618144956901021376537),(1173,1153045214564393105),(1180,51177428023221085793878941840464576518),(1185,869295893689606294),(1190,140754468438173),(1193,8080520668986331078804),(1197,51178016225478991900676069276831260692),(1201,108211478896886720470900743),(1205,15101075613),(1206,1153045214363123871),(1208,38386973837467280977862681),(1211,7563957791726800871560),(1216,4685909879623900332057),(1220,1013406683718885509),(1221,828757999820709940),(1222,1148524020469325969),(1224,15053034108739421585474),(1226,136900204765236),(1229,140752589529248),(1231,9408978994413287260212),(1234,123708817023136),(1235,115758484614792717451845673),(1237,38387896201692564555038751),(1238,1117012568181407864),(1239,240188780772721979183956623392),(1240,1148556458747240655),(1242,5131964671117859730789843736862856),(1244,4612235510912603635741),(1246,828750303037956231),(1250,846789374361613980962442764313),(1255,314473646274736963220564008998),(1259,139102986444852),(1260,66498041319243261653786772),(1261,140754468700221),(1263,76471679389625042964070560),(1264,14765236276),(1266,633902376256387104909458383001),(1267,38388006882169651330474006),(1269,138555176222816),(1270,29319919527920163809918998),(1272,140753327743152),(1273,9150409303414520447096),(1278,38388006882169651531800601),(1288,11363649245956354228265),(1294,8412544044065698775092),(1295,96718751479049958212427805),(1296,1724948479962562591),(1297,572025875844210719),(1298,38387195256937462955900969),(1299,8377249239881553192331087629189185),(1300,1148541615004549255),(1302,1116972980930379896),(1304,140754468700333),(1306,37783433336941040001228877),(1310,15237447502430818721823),(1315,314473646274732458521425010729),(1320,57126431012789236640972832),(1325,140202430685341),(1327,10367642179909664235552),(1329,1387177408666705956),(1333,10330573015638421454853),(1335,1008911877768159296),(1336,84672462872628),(1337,15089999660526313381934),(1338,1720444885033271358),(1340,1148524020670759074),(1341,1720444882952806462),(1342,8301904128513567596697),(1343,28413003703170326266560520),(1344,1540284403572531225),(1345,8120999977),(1346,3383639),(1347,3383607),(1348,217896187293743957622208512008),(1349,217896187293811511616619069460),(1350,14093884498192760234015),(1351,3416445),(1352,314474552489441279634735104029),(1353,309521886043776935682948923424),(1354,309521885785522518650746675232),(1355,8301899612812734611484),(1356,8377249254085287559378848803184665),(1357,36875853429412795251048468),(1358,3468384220218468237331),(1359,828750302903738504),(1360,12655038443398636167190),(1361,126035128849273409461723177),(1362,1540282755513212950),(1363,1396149973036736543),(1364,3383679),(1365,3137917),(1366,1720444885033295919),(1367,77075551877505264414498868),(1369,11363757328498918924313),(1370,11363568183911840456729),(1371,833250051756654632),(1373,8301863596116719902856),(1374,869299742987010207),(1375,7121271962204766388360),(1376,13208364209916567396422),(1377,2892061),(1378,1148557007965921468),(1379,140754468184116),(1380,9150310206077084893214),(1381,3121473),(1385,140752589668572),(1387,314474552489441284032781590545),(1388,314473646274705433077383626784),(1389,136904230830144),(1390,77078356052853981348880436),(1391,2548021),(1393,631425892784817685623443980340),(1394,29319919527920164615536672),(1395,4686035980413332348953),(1396,250093206785087918140614320157),(1397,833231906056503320),(1400,14093884498192558989367),(1402,11437445226701668032534),(1404,15101116552),(1406,11474167580812160262173),(1409,4611978782643293782047),(1410,77075441242078467832651828),(1411,9445868003702573760684),(1412,140752589652128),(1413,58035486826496356852596788),(1414,3578938596517422014489),(1416,1116976830227611700),(1417,262470492037476332793191841836),(1418,103366442246196),(1419,19647332235249081641074710),(1421,9408708773486836048025),(1422,29318849481636657039179805),(1424,15238051006223510593561),(1425,86871619592215),(1427,38388006873149805678551069),(1428,16979828884),(1429,9445872497402972487732),(1432,860288146021327007),(1433,3416373),(1434,314465182133594508309005803540),(1435,29319919509901367253925910),(1437,1139494275453984792),(1439,11363757328497979400217),(1440,3691784822940294361216161908531254),(1442,16711688345),(1443,314474552489441271389002047513),(1445,1013396238090027144),(1447,3383655),(1448,7637834838364650610821),(1449,1720444883154198590),(1450,57429880105953286979477646),(1453,1135037413527748797),(1454,1144045712428294318),(1455,8301926652010738950280),(1456,32038674262801896899411984),(1457,1540284404982284310),(1458,12617996333165515628569),(1459,703187724824897537175839735820),(1460,4686035980412527042577),(1463,11074216069),(1465,13023964316573926596628),(1467,37783433282875301464260644),(1468,37783433282875301464145940),(1469,14020097521897922011165),(1470,13758603412),(1472,1035953266741813289),(1473,869295893421146257),(1476,1121498015665127448),(1477,11437553318590417354790),(1478,11363757335096324431892),(1479,38385793119740276106379296),(1480,38388006873149807692054560),(1481,549493034300260371),(1482,828750302903738501),(1483,2629929),(1485,127007553347720),(1486,1876132),(1487,1445724208050700348),(1488,1679496),(1489,37783433305389451108974621),(1492,614076294640225621443714646069),(1494,14765154356),(1495,1387141674270367780),(1496,309517654655852330344134361124),(1497,12618144956902229557318),(1499,314473645795076575262272897056),(1501,14020097521897586565149),(1502,123709756219444),(1503,4611978784842451255318),(1505,172884213550897362678838340424301384450072),(1506,1072088114281894175589920055334),(1507,1711437685778513980),(1508,2398346975799809409055),(1509,309517654397557393561750044704),(1510,77378373727311666691178653),(1511,11806353092076257116189),(1512,1116968032187777040),(1513,37781330218939061262123040),(1515,140753461969069),(1516,38388006895682650980753439),(1517,9445868003702574022860),(1518,37783433354935644885319712),(1519,15100780691),(1521,15348254055017117622289),(1522,9445602261633315627165),(1523,77077212197062438848536726),(1524,84628386437713650757320721),(1525,9150575938799622209656),(1526,1950092727203282982),(1528,126035128867289459990233148),(1529,4685909894467978453017),(1530,21103644608692004141345673642869235737),(1531,89464348029149190027550728),(1532,8486529181490973843486),(1533,141303955308668),(1534,1153061158020030629),(1535,14093884496544365289527),(1538,15237582613718174720022),(1539,93695551328666361425813529),(1540,864776896871931929),(1541,1720444882952634419),(1542,3468384220218736713747),(1543,84628054292745229539942408),(1544,140204376522854),(1545,887310291930628229),(1546,11806479192865823260701),(1547,84628054247701536751951879),(1548,217897094172621145327458762760),(1549,20771337599841348607198328976205774877),(1550,11437274089914821238809),(1551,38387453524891682856165414),(1553,1212509),(1557,15237406960138366410774),(1558,38388006873149807557795872),(1560,8117414157133750182035),(1561,62870636653085369849487502),(1562,126035128835757662777286697),(1563,15790975927630359339028),(1564,38388006954214600514904086),(1565,1157563659410440256),(1566,100615985537171),(1568,716158662482231443),(1571,828750302635278469),(1572,3579078226246403072022),(1573,4686035998006323896349),(1574,314470019017617731374748778528),(1576,140202833854684),(1577,309521885637935051961304080413),(1581,11806353092076122742801),(1582,7084252354570109820981),(1585,19647332212727234408218646),(1586,127007552839815),(1587,779210706197250184),(1588,1144038015242321948),(1589,115465919361883271307444302),(1590,11806479192864883712025),(1591,114859316620756203868667949),(1593,126034501659974902866935813),(1594,484579372508127609298420768501293839138852),(1595,62870636662092569238446216),(1596,2150128559605231334346751075393563),(1597,1607853794636169276),(1598,869298643609600157),(1600,103366442131508),(1601,314470321470415540720478142508),(1604,1035953270835585078),(1608,38385793119740276307656724),(1610,77378373745326614956474527),(1611,1153045214564835488),(1612,13154549853),(1613,16711950520),(1614,77378373745326614956466321),(1615,71335109796399012845584558),(1616,1139531664957227170),(1617,633883637721715641268445642897),(1618,855787295844065437),(1620,5699990995260531499331072037732414),(1621,140754468774076),(1622,124830113842981351729848342),(1623,1873567272162672702),(1624,140753462108336),(1625,13134550210374361554989),(1630,66797837569688675704823840),(1631,4686035995257544867871),(1633,1842008533156159492),(1634,100066162565253),(1635,178128199131140),(1636,77681785940469776760602760),(1637,66497856797758229383905413),(1638,8781650092015765151889),(1639,96718677692073663508422681),(1640,93393320049403090404974596),(1641,16980385940),(1642,19647332212729982784610326),(1645,127008693616775),(1646,1720444885033033759),(1647,9297978754048064987190),(1648,9298194926832661831741),(1649,93394131737687874331000854),(1650,1135007172259708951),(1651,1720444885033009183),(1652,1396151622304055327),(1653,886396201694690895436865437737),(1654,1071986468787331217),(1655,1396151622304178207),(1656,6752237998240103989380),(1657,779210707002597512),(1661,7674714813513627435144),(1662,2287666511357753417748),(1663,314474552710815711071929016361),(1665,102266460979345),(1666,19647258416744840498020384),(1667,101165808427141),(1669,314473646274736963220765335593),(1670,126035128867289459990429732),(1671,2150190453584585897409895756611588),(1673,1153060606787821713),(1674,2150175606465101724096830399414301),(1679,108202698242201285109932073),(1680,108202698242202934377373737),(1682,936862535100989575),(1683,2072781),(1684,136902083592256),(1686,14905469169393964777511),(1689,7674638256169058181253),(1690,9408708775685859311775),(1691,7637744768020833730696),(1695,13023973324872827199510),(1698,1802261),(1699,9298194966416557285481),(1700,8052809885670516157665752629059602),(1701,13959757957),(1702,614081130122138649675026276472),(1705,1148557009039663292),(1706,37480722203628425615786028),(1707,32038895664264827462058000),(1708,1139547607807819828),(1709,342311506240749574),(1711,37782879934618826499858473),(1714,8080394567646874599564),(1716,1148544913472233662),(1717,7261974179330826700152283356323872),(1719,178126320082948),(1720,17114833101),(1721,13134568226422474448964),(1722,15237433991631265382422),(1723,9334921799390081573009),(1725,519972560299795235629690440237428496515116),(1726,96718751479049957876768785),(1730,1026940575633997924),(1732,2109588490735310581555671108583432),(1733,945892580172075521807861014560),(1735,14905541226988472623148),(1736,114859759342613973703311405),(1737,1540279455770157075),(1738,7637744768021773295756),(1739,314474552489441284032781615133),(1740,140204712886460),(1742,4095636594410358423596),(1744,66527232196649),(1746,77378373745326616365891759),(1748,314473646274561299195126587417),(1749,138555176222774),(1750,139654687866934),(1752,38387453479834795660148768),(1753,693273021172060340957357342726),(1756,13288743047),(1757,126457663250583),(1759,1540282755512999955),(1761,1445725307562344510),(1762,9445602264933595340945),(1763,13208332683068297371689),(1767,136354073288824),(1770,4219246330294658315468693994274948),(1771,2941239),(1772,1616826354777866278),(1773,4685896367176019271718),(1774,9298280511169976664088),(1776,11400231966485950660616),(1778,106390084249003342296252433),(1780,106115355779234),(1782,240188780625111979652970348552),(1783,125731864331660682236395552),(1786,38385793119740276307787798),(1787,2535541380471338592508879848054809),(1788,309514328670826706480123846678),(1790,37783433323410446352719904),(1791,114362498031749),(1792,37783433305411993647718429),(1794,255035295425001063863829135382),(1797,140754467790909),(1798,12987449133546267705376),(1799,1720444885033402462),(1801,170427993604115),(1802,2109588495873503591856173706559505),(1806,1720444885033271343),(1807,107599010100150317097787460),(1808,66527231811609),(1809,11437445232199360462895),(1810,421967749342159461738577318738276605116420),(1811,13208337187768711651407),(1812,1765480330611507246),(1813,7674638256168252850309),(1814,11806208974138261053457),(1816,1117016417478754424),(1817,14020088513050138124341),(1818,122105418783589787157012497),(1820,4219246330294658346999938901147780),(1821,1153045213557817503),(1822,15101100168),(1825,139652943683742),(1826,140754468774108),(1828,38388006895680449608409117),(1830,38388006895683748747452445),(1831,9334921797192467628192),(1832,1787965339640979460),(1835,17114800312),(1838,828749752879423623),(1839,4686035998006323896345),(1841,38388006873149807222194205),(1842,309514329740872988887919886358),(1846,38387232159456451478806550),(1851,140753327890608),(1852,140201625657503),(1854,4612122917624927748118),(1857,140752589668512),(1859,10330613560679719968788),(1860,1802373),(1864,10330613560680525275153),(1865,14093884498192760315959),(1866,1013430876330262687),(1867,1720444882952609847),(1869,1153061707239112879),(1872,991257),(1873,8121016421),(1874,14765236357),(1875,139103322226908),(1876,257518126937652015980712460305),(1877,1387141674270367764),(1879,991329),(1883,11806479192865823432736),(1890,7221171713721017722928102115713060),(1891,15101173908),(1892,123708816695429),(1895,3246865667546488709139),(1897,28413003635619630860673044),(1898,66527366520920),(1899,106391228194838840603246623),(1900,1153061706232479903),(1901,13208337187768711503919),(1902,58035265456530580094386199),(1903,1153045214564720793),(1904,123709957873817),(1909,711654512695975969),(1910,936844939492425863),(1912,139103321694361),(1914,68010268698597895616839708),(1918,131407076262084),(1920,11806208975238779346969),(1921,2576128490155799620174094440783916),(1926,1139540462862344349),(1929,11806479192864682352657),(1930,1396185707164516383),(1931,9445872497404113436834),(1933,716158662683574417),(1934,15385147558008279416877),(1935,1468229559052197894),(1936,115465033918153986870272025),(1938,77380550641284494938177735),(1940,8121024609),(1941,126034501659974902867107860),(1943,1540281106245607449),(1949,869283245211238424),(1950,84628386437713650757304337),(1951,314468810017930061361778638892),(1952,8301827550826086908040),(1954,123708212650120),(1956,139104932864184),(1957,12986944728738331992096),(1958,14765236371),(1959,37781330218940160975044630),(1960,16710942774),(1961,1139537159830421532),(1962,77379554359468630516039833),(1964,1720444885033402465),(1965,9150292209824074612856),(1966,8486529194685113376822),(1967,14765203589),(1970,1396149973036736537),(1971,626464157218677831915835392145),(1972,11363757328498919055401),(1973,93091014645392451370721300),(1974,11363649248705133256724),(1976,2251609936497299083896645445173292),(1977,828750302635278483),(1979,14020088513049668362285),(1980,11437445230550093045801),(1982,15089914069593136472110),(1983,1010196854899879905402200621122),(1984,250083535267882063511752671273),(1986,14905446623357811671084),(1989,72240992360238507778736264),(1991,1153045214430208153),(1992,7121267459154894831764),(1993,38387896215218208723443743),(1996,98530332310453589293457414),(1998,38388006895667805358989329),(2000,14905446628856175190060),(2002,130869466784905209873350673),(2006,140751448440943),(2009,1153061707238989983),(2012,13134568225872583925796),(2013,14130777953351474946080),(2014,14020088505352482988085),(2015,15385147558008749203492),(2016,77380661429847974045417676),(2019,8301863596116719902868),(2023,13134550211474074664996),(2024,84628054144109948558254087),(2026,10330573027183696257049),(2028,140754468479133),(2029,860288145685758111),(2031,633901771793504323591621427362),(2032,11363649248705133297709),(2035,77077433585028865186873501),(2036,11843381705806428364832),(2038,8301904129064732737693),(2045,9150409306713055330424),(2048,3984960646211910934569),(2049,9150301217023463555192),(2050,9408956494009484279928),(2052,77078171598925696362324088),(2053,9150598493085333971064),(2054,9445795929614452129967),(2055,9408956492908697215096),(2057,1860038328654020630),(2059,716156463525953590),(2062,1035937327917416615),(2063,16980582584),(2064,255044968012298237997077495830),(2065,21104030004188964766253804729301155886),(2070,127004733988935),(2072,2048763556934763688188181169250326),(2078,9150598490336890814584),(2079,38388006895682649437208631),(2081,10330573033780765990932),(2083,17614319690372888063741565640496234533),(2085,32040334654432609967423492),(2086,172881056005580874663032708443925809012742),(2087,314470018906806646047871598609),(2088,1116992773750194199),(2089,136351723798648),(2090,1116993320955682911),(2091,7084265880767993774144),(2095,633893310308972276956525748278),(2097,15503843494),(2101,140752992198832),(2103,1116976830026424440),(2104,101165338640517),(2108,217895582757038166813528195080),(2110,7674633752569565028488),(2114,314465182133603519358027694100),(2115,38386863053418398359117856),(2116,38386863053417298511839264),(2119,1153045214430617759),(2120,106389051217824415813468177),(2123,10330573020586693566471),(2125,28413003680664972916105236),(2126,4685909879623765975069),(2130,9445872500154771832991),(2132,55616454474037644938477622),(2135,108202698242201286384861207),(2136,1029997548557217049954692292646),(2137,1724912745834782751),(2138,77078356052853981348880541),(2139,114362498097287),(2140,9334921796641302511769),(2142,12618036868861502078983),(2143,1153061707440578720),(2149,1139533860959944732),(2150,124825465155388385865949206),(2151,9371981942711529709673),(2153,8486529178192438960152),(2159,38386973837467280977862678),(2160,4686035998006323879967),(2162,16979828883),(2166,1585388571379097625),(2167,123709823656081),(2168,11806208974137992618001),(2176,1540300897656700950),(2177,84628312655236007744143368),(2180,16980385952),(2183,96717644530288697423372305),(2185,1387141674538803220),(2187,127003793997848),(2191,11363649245956488470569),(2193,14765203603),(2194,16980123805),(2195,136354945024120),(2197,96725429056282854917668884),(2199,11363649242107862032389),(2202,124825391327876393631817759),(2203,93997782959210404992327709),(2204,217895582830901704302031716372),(2207,217895582757101217208311398420),(2209,232759325967531010742139666452),(2210,9334921796641302503577),(2211,232759325967531010742408126486),(2214,7084369465202650300469),(2215,31133566376633007601950749),(2217,1265563178243612694),(2219,762648444786766013192722620457),(2221,240186966387719751873025220630),(2223,309521885637935051961304064025),(2224,26598581888537805700931604),(2228,31435871735614796516892697),(2229,19647073949299154459271185),(2231,633901768472689502878735704105),(2233,11806488200064071442464),(2237,5756068777312087449624),(2238,114362363879569),(2239,77378373754333265394868369),(2241,6247232244784786599469680049668102),(2242,11806208965891655467037),(2246,14093884489946221633567),(2247,1365185175439622160390),(2249,544749234625507592137553805444),(2250,4686035980412996804633),(2251,127007485730952),(2252,15089733919008555704326),(2254,8486529200182671515712),(2260,11437553318590417379353),(2261,13960249479),(2262,1143996227424518168),(2263,69824894394399),(2266,1860056469454905375),(2268,12618036868861904756743),(2270,1540298698431971350),(2271,9408974489714014150812),(2276,1445724207111176252),(2277,7261974179028521453763783190454304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2727956 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28fc02dc0270e8d 0xbfa01cc03900c3 0x207c24b41198596 0x576219911282b3) (w 0xb9e2f585830bd1 0xa52178c5630419 0x1e045608e0f1db6 0xa563a886991906)) (q (w 0xe4e371828f0d41 0xf5622286e318f6 0xfde2f986472371 0x2a3c35083b50ecd) (w 0xed63968729115e 0x1c4438286eb0ee5 0x20c16482a688a3 0x145632486d6892f))) (q (q (w 0x351a2b1c4ab1ad1 0x12dc0f04583806e 0x13bc12884c283c3 0x293222fc45f09ee) (w 0x159c1df44b7806e 0x230c45d87cb11f2 0x9ac27b45678516 0x3dc7aa44f781ee)) (q (w 0x5c009811c8b37 0xffc00e90bf001a 0x13dc2cd899b0842 0x3dc135828113ca) (w 0x38200ec39b02d2 0x3600b8013001a 0x161c2db40139336 0x5e13588b507de)))) (q (q (q (w 0xa064b6865f0019 0x3a0c32e86590019 0x212c60343ff9336 0x19640df800c8843) (w 0x19b227bc5950f16 0x58c5ed82810b2e 0x4720b1c9a50d2a 0xc0203fc07f0116)) (q (w 0xd9a08ec337067a 0xcde1f3844b052e 0x1542225c9770019 0x31c00645518bfe) (w 0x1d541d4841e8b2f 0x20bc3fb881f0346 0x2e542c541a386fe 0x107e12f809707e6))) (q (q (w 0x2a7a0b9c29702e5 0x162e04b83fb04be 0x166e17e80630251 0xc0417c808305b5) (w 0x9ac0e38b5e8b6f 0x9c22dfc09701ee 0x32c400685c50cc6 0x1c2474d856b0e46)) (q (w 0x9f41e9887f237e 0x116419781690f2e 0x15ae01c893a87a7 0x5560cb815500fd) (w 0x924054839101dd 0xe1c16382fe8723 0x4bc66583cc858f 0x121c2468822825f))))) (q (q (q (q (w 0x311c02943ab8756 0xf641d4815880a7 0x12948bf415987b6 0x27bc0b48932890f) (w 0x17d61d18f688bd7 0x17fe50581691279 0x112a34ac43b16ed 0x424202ac055010a)) (q (w 0x10ec16f40858c8a 0x112e313800c85bf 0x54005801101c1 0x46541893c8017) (w 0x25da00ac12b09c1 0x25c5d044e184b6 0x1af621d8c5c8d5b 0x692008c0370021))) (q (q (w 0x3e60fd81f901f2 0x9244bb859701d9 0x1e8c23087f4834b 0x165e1ce81a483f3) (w 0x2c07b825106f1 0x16ce2d9800c8d9b 0x2c4a384c2c30dd5 0x1252388cc83231a)) (q (w 0x2844106435786ae 0x21841a5420d9ed2 0xd2e3f587f11666 0x24041a6880b01f1) (w 0xc0c37d87111b62 0x24046c58d6a81f3 0x2482181c8ab1186 0xd366e78bd10b2e)))) (q (q (q (w 0x1d3a2cbc4391921 0x79c47d476787ea 0x7f60fe89488edb 0x7423c0cdc3099d) (w 0x21ac00f41d1834e 0x111458947a5a002 0xe0c1f68da48f57 0x1ec63898e448707)) (q (w 0x6a4618833303d1 0x6a6005824b023e 0x15e1648057054d 0x2a2c219848d1625) (w 0x4fc29f91992272 0x4664222913883d3 0x7a609f853f03d2 0x3ce079827913fd))) (q (q (w 0xab213cc6571625 0x27ba198c2ff0662 0x27c424c43338e72 0x1c4c1cd87b10dd2) (w 0x1c242774657898a 0x1ba600583ed07c6 0x344c16184a11fbd 0xe6c2e28095054e)) (q (w 0x32384c00b07da 0x208a314c6390c52 0x1a0231cc433088a 0x2184455867b019a) (w 0x1fac3f887f3151e 0x1ec62d0867c819b 0x32746e284a30805 0x9544da47cd8016)))))) (q (q (q (q (q (w 0x3aaa3e6c00b0f9a 0x1fde223810d1bc2 0xc6a3ffc00b14f1 0x2c55e431b8016) (w 0x2086005887e9027 0x3252417c00b18f9 0x2c2a048418016 0x12be00584ae8a83)) (q (w 0x114a375c00b0dd5 0x2c67844538016 0x215e0058ca290a3 0x262a433c00b1aed) (w 0x2c6f4486b8016 0x21f6005899e90f3 0x2f3243fc00b1c9d 0x2c78b48818016))) (q (q (w 0x22660058aae912f 0x2b8a44dc00b15b9 0x2c250489f8016 0x22a60058fda8943) (w 0x3fb2468c00b1609 0x2c7f348d78016 0x237600590b891b7 0x2caa22ac00b08a9)) (q (w 0x2c65048df8016 0x239e00588e6920b 0x4512483c00b1ecd 0x2c8c949098016) (w 0x24b60058a7c921b 0x12c2212c00b0849 0x2c28044b18016 0x24be00589de8a03)))) (q (q (q (w 0x116a498c00b1a05 0x2c5f2445b8016 0x252e00589d8926f 0xa2222bc00b08ad) (w 0x2c08a42898016 0x59e0058166822b 0x7d21bcc00b06f1 0x2c3c141f58016)) (q (w 0x253e00590b48f07 0x1992385c00b0e15 0x2c22846658016 0xf4e00583d288a3) (w 0x196a271c00b09c5 0x2c2a9465b8016 0x89e03a82268017 0x33b22a9c13f0fed))) (q (q (w 0xd0402880eb01a6 0x13d425184a1067e 0x1eb42e3826d10ae 0x3ae08d807e80a3) (w 0x4ca0dac2250369 0x45c03f433f8932 0x138a08bc1950322 0x13ec53243418f2e)) (q (w 0x245a271c98321c2 0x10a489f44f58c9a 0x245e315800c90af 0x2f1a27ac49109e9) (w 0x120421d82df11ea 0x254621c8a1e85bf 0x25d24acc0951e89 0x101c5758a170566))))) (q (q (q (q (w 0x25be2fe8a5492bb 0x10e445f8ceb12bd 0x2e3c42384370856 0xe8c24082b71ef2) (w 0x25e64b789f892ef 0x195451f85651305 0x164a2b2c63f0c8e 0x262e0d88593a016)) (q (w 0x3cbc53a8e1d0929 0x12563278a851552 0x43b40a383a306a1 0x110c54388ab158a) (w 0x44fc3f487f30852 0x43411b8e870be6 0x11340798965147e 0x284c3bd8a5914ca))) (q (q (w 0x5e21a8c1470746 0x10e48a340438086 0x50a4c7c2430be6 0x31bc01086b50c4a) (w 0x1d441d183d91d2e 0x1ba235ace0f151e 0x13b2374c39b0e26 0xc6a4c9c24b105e)) (q (w 0x20fc027418d831a 0x1fac3f48a671666 0x43414f8e8706a2 0x265e2f989ff0746) (w 0x18940108c6f0285 0x23a43f488351096 0x3d64297890111f6 0x1bdc3a883650912)))) (q (q (q (w 0x236c1a38b0714ce 0x28ac279882f08ba 0x27fc0a383a314b2 0x292434c89450be6) (w 0x2a543d5445d94ca 0xd3412091611cfa 0x2964515854b0af6 0x25142f989ff028e)) (q (w 0x111452f8b128a97 0x45840bc8e7d152a 0x191c3a885f3028e 0x18961b28489091e) (w 0x24842e281a91a99 0x152c31486250482 0x29241cd8a591456 0x123c3238751006e))) (q (q (w 0x1e5c53383650912 0x27fc4a2912514ca 0x21243e191b88353 0x31bc41381430f7a) (w 0x41c02788e9106a 0x1d442f983a3021e 0xd94244848f0c8e 0x41f42bc8c9e809f)) (q (w 0x24845e885c50406 0x152c31281a90482 0x191c2478489009e 0x1e5c533875106ca) (w 0x25144ff8a591456 0xdc524839b14a6 0x6a68928a650496 0x11dc255836514cd))))))) (q (q (q (q (q (q (w 0x92c53281a908ba 0x29244cb8965224a 0x294c4a289ff006e 0x29220d4ca130736) (w 0x51c01b81a904ca 0x6a6529894513fe 0x170401b83ff02c5 0x117607981638f5a)) (q (w 0x284c0d48a3f1592 0x11dc1b241a983e2 0xa2469a84f314ce 0x1eae1258a65126e) (w 0x30c446dc5c51a99 0x10a412086291242 0x28ac75586250a96 0x17cc14f896514b2))) (q (q (w 0x191c3a880371492 0x25141b28489091e 0x9047e8454b93fe 0x254c83e882e932f) (w 0x24841a68bd10b8a 0x40c08387bd132e 0x8463788270a96 0x2c8447487e9106a)) (q (w 0x1d441b2848f0912 0xe6c3d5879714ce 0x51c1d18a591456 0xa7c4b2824b006e) (w 0x17cc15a8a6513fe 0xe7c2764021928a 0x2fa450889210852 0x2c8423b87e9106a)))) (q (q (q (w 0x24dc3cb8a6706ca 0x92c52480210806 0x17cc14f8965006e 0x25144ff81470746) (w 0x58a010c2b514ca 0xad40108a3f1592 0x860f88a130352 0x6a6161808f054d)) (q (w 0x128c37486eb1ff6 0x107482942a79426 0x10a41538a650c36 0xfb41cd84a309de) (w 0x365a153c9651426 0x1e8c5338a650c8e 0x259411b82a70f2e 0x25142f980211426))) (q (q (w 0x264c0d480e0854f 0xe6c25182a7187a 0x84509849707da 0x10c44418f2a8353) (w 0x41e43f585a306e6 0x1d479e8ded1b12 0xa9e11b810d0516 0x1f34214806720f1)) (q (w 0xa9a201c5c51b8a 0x2994201892120aa 0x43414585f30946 0x2d9a153c945046e) (w 0x1d47dc8d490142 0x180c45987f10fce 0x111c41d883d20f2 0x8dc767810d167e))))) (q (q (q (q (w 0xa9a050c5f30516 0x28ac0508a650e26 0x1b140108a13128a 0x1c82050c1a914a6) (w 0x1bdc36f89210b8a 0x1fc47ac8fb91e7a 0x20ec41e8aa91166 0x25142f983bf106a)) (q (w 0x1be429f42a78516 0x412c53f87c71986 0x90403a8a9506be 0x191c3a8828b0be6) (w 0x100e46d8920877f 0xa9c0878107077e 0x296451584f30852 0x3292153c24b128a))) (q (q (w 0x10c6251887909be 0x24dc21882a720a5 0x30f401b8a490946 0x2c4a153d12514ca) (w 0x297c2198373092a 0x3cf483c8d890fd2 0xdce03a82410be6 0x2aa424a8303101d)) (q (w 0x343c1718815103a 0xdcc08783bf0866 0x90403a8ecf152a 0xf54323828b0be6) (w 0xdce34c86c50ea2 0x24842e2839f1a99 0xa9c3cb8a6706e6 0x25948928c3d14ca)))) (q (q (q (w 0x28ac01b8a490142 0x7c4509894514b2 0x6a4529802107a2 0x1c14056831a8143) (w 0x6ac2bc871f0e06 0x254c0f581ef1b9e 0x1cfc05040ad806e 0x38ec71840218042)) (q (w 0x28fc56487ad04ee 0x8650981f10042 0x118431d838308a9 0x46bc53340a18e26) (w 0x43c63941a986a2 0x14740f481430dc2 0x3cbc6df82bb0726 0x433428b8a8112c6))) (q (q (w 0x2a1c5428b4f0dae 0x5043f587e9115e 0xe8c324822b0be6 0x168c6f741ab8d32) (w 0x185c3708359076a 0x433425c89630bd2 0x5f43248a85169e 0x6ac0bc810714d6)) (q (w 0x7a611581410be6 0x46e430b87ef06b1 0x29ac0be86490972 0x7ae11585f30282) (w 0x50c222828f175d 0x212c28b8f65091a 0x20d445081eb1126 0x5e4535810703d2)))))) (q (q (q (q (q (w 0xdc52481a90356 0x50452c8a2b0746 0x260c4a2822b0be6 0x9c20d4ca530042) (w 0x1c4c050887f0e12 0x28650983ed14ca 0x10a427784a514cd 0xa4437b83bd1eb2)) (q (w 0x3d2c2cf904b0e46 0x1c420d5ca590cfe 0x299c1de8569088a 0x147451581ab0f2e) (w 0x19247a5904b0522 0x3d2c825810f14b2 0x2a045528f2f1b7e 0x2ccc5428aa91156))) (q (q (w 0x29643f587e90fe6 0x251411585f30282 0x294c1cd89830c92 0x27fc0508a1307da) (w 0x2924010866f0352 0x17cc8af89648357 0x2844c18649128a 0x319a0f4c0210cde)) (q (w 0x248415682610676 0x5dc033806f0602 0x2a54825801b021e 0x36fc2f4872903d2) (w 0x50452c8a811e5e 0x19244a2822b0be6 0xfb4529839b1306 0x6a44ff80a11426)))) (q (q (q (w 0x6ac52480210cde 0x11143004177806e 0x1d447ac85691906 0x23fc73e8f4b20a6) (w 0x2a143e18a8f1142 0xdc52481771116 0x8ac2f981411456 0x294c4c18649128a)) (q (w 0x19bc0d489ff0142 0xacc89340a18042 0x844c1894513fe 0x2840bbc2b514ca) (w 0x3f52050c0a10e7e 0x17cc0a0903122a6 0x3e9449041a98c92 0x12847dc81f9116e))) (q (q (w 0x18ec78681330dbe 0x2a9437091828357 0x2a142348fb92372 0x1fac3f48b33115e) (w 0xdac41741e98516 0x7ae1cf87f50e42 0x1d447368a950a7d 0x7ac3cb8e7d14ce)) (q (w 0x3b405485790942 0x17141cf826101de 0x21c41f880671242 0x6ac53281e902fa) (w 0x27fc76781a912ca 0x99434c86c50516 0x28ac52980371492 0x17cc0a08a1314b2))))) (q (q (q (q (w 0x260c32489450456 0x5dc076c0a10042 0x14bc556830c82ef 0x6a63f48a5f1552) (w 0x15e438f87050319 0x15ec07789ad0152 0x17141cf82610f26 0xfc403389210a7e)) (q (w 0x2a540d4817d10e2 0x39f44b280371492 0x1cf453387511c92 0x1abc15a8a6502ee) (w 0x8ac32480a101da 0x284c52c8a2b0be6 0x251401089830282 0xc80e85368143))) (q (q (w 0x87c4ff855300ce 0x13bc1f082f881db 0xc2c19e80ed07da 0x3bf428586f516b6) (w 0x3cc53280211306 0x39dc4b58965006e 0x1eb42e0839b0e46 0x251450980a1147e)) (q (w 0xfb416582f881db 0x1bd419e875b13fe 0x38c4569866d0a8a 0x3b439d906b14ce) (w 0x844c1839b1cee 0x111c08680370f5a 0x29944a2896b12ca 0x284c0508a3f01e6)))) (q (q (q (w 0x3be2cc8e3081db 0x6cc13690ef1d06 0x5d411380671242 0xa2c59f883d0fe2) (w 0x2594086821f01da 0x299401b896b1492 0x28451f80f30f5a 0x284c01089830282)) (q (w 0x12b46524021928a 0x3b6807894e8143 0x332021c2430085 0x3e840be884d0c2e) (w 0x28ac4ff81471e9e 0x844a2824314b2 0x186c066817e82ef 0x30620c6c243021a))) (q (q (w 0x27fc0bb814706ee 0x8421d89450486 0x306a0bbc6450c82 0x194c5e3840903a6) (w 0x2aa4547843b0c9e 0x5743f888610fd2 0x6a63f58b33021a 0x187461b87e703ad)) (q (w 0x10ec327865310f6 0x41c63781a28357 0x11d41a78b33151e 0x12046fa8c391086) (w 0x10ec1d181472352 0x24e417841a38ea2 0x1f141c588612256 0x5fc3f587f11666)))))))) (q (q (q (q (q (q (q (w 0x18b475341b38876 0x7a6881817e83af 0x1edc29f809f0355 0x193c0378cc30357) (w 0x4340d481e90ca6 0x38c20f5c13d028a 0x95c2c98335018e 0x144c0f581f99242)) (q (w 0x260c4658e3d1742 0x7a403385c10caa 0x28fc0eb8a650352 0x28ac52c863f0c8e) (w 0x841168965021a 0x1f040d541eb928a 0x223a0d5c6530c9e 0xe9c5168a9b19b6))) (q (q (w 0x434010843901e2 0x1bc0d540f1928a 0x4340d481e900d2 0x292407881f90357) (w 0x38f4288850b0a26 0x19544c181eb0bb6 0x7a403387510b82 0x28fc0eb8a650352)) (q (w 0x28ac52c863f0c8e 0x841168965021a 0x51c8ad40f1928a 0x28fc2f9873d13fe) (w 0x18fc010894503ae 0x6a60788a6712ca 0x188c06b855d1049 0x1f9c453885b16ce)))) (q (q (q (w 0x186c0c68c370f8a 0x10e42f986410c8a 0xdc4d8418d821a 0x17043ca868d1c62) (w 0x6a4532818d147e 0x259411680f114ce 0x25140108a591456 0x253c4c140f18c7e)) (q (w 0x159451f8a670c92 0x18fc53281d70c76 0x6a621d834a831b 0x6a20f5c56501e1) (w 0x37920d4c0cd0c2e 0x1edc467861716e6 0x24c20fcc5f300de 0x24841248d4d17ce))) (q (q (w 0x4e40a2813d03f2 0x30f40d481e902f2 0x2964515916113fe 0x90c2f9843b0c7e) (w 0x296c6e786450c82 0x299c4a2818d0042 0x19244c180f103d6 0x298c34e86b8827b)) (q (w 0x46f418486ff1c66 0xdd47d088d31986 0x38b4426853f2096 0x218430b8ccf09a6) (w 0x2ccc5478a85169e 0x1fac3f487f1019a 0x1a6412185f30876 0x7a630b81de8353))))) (q (q (q (q (w 0x5f466181f98a7e 0xd3439d8a530352 0x17cc21d8a591456 0x296c32286410486) (w 0x19244c181eb14ce 0x63401080371492 0x4f4083810f01e2 0x1cf40bb4277928a)) (q (w 0x7ac53385f304ee 0x5de4a280f1031a 0x7e6034919903f1 0x14fc42d86171f7d) (w 0xa2c1b7919909a6 0x24841a681a500da 0x4f40bb806703f2 0xdc52d8a491b9e))) (q (q (w 0x190432286491306 0x296451585f30486 0x3c40c6843b128a 0x1b60f58a670042) (w 0x28fc09ec62f18a1 0x3c40f58a6700da 0x190c152406d8c7e 0x216c33f8f4b04f6)) (q (w 0x20d441e8b33114e 0x4214241847b1272 0x292482980f18872 0x8b452c8a2b006e) (w 0x27fc0a285f3021a 0x1b44c78439161a 0x5de4a2802112ca 0x402c5338b351305)))) (q (q (q (w 0x1b40eb8d27200a 0x259408680210872 0x6360bb8a3f128a 0x514589851f0bdd) (w 0x74c49c86e10c2a 0x1f145428861156a 0x1fa43f88b330716 0x74e08684390fd6)) (q (w 0x216c47a88371c1d 0x20d459987cb1552 0x1d440bb8a3f0b82 0x840c68a6514ce) (w 0x7ae036894512ca 0xdfc2f7888918d9 0x20b40ba8069008e 0x3dac49c87bb028a))) (q (q (w 0x74c0f58ab51eda 0x299c842848308f6 0x8b40368a591456 0x259408680210872) (w 0xdc524818d14ca 0x6344d841d3928a 0x5dc51f81d3006e 0x5d40338538831b)) (q (w 0x25647b5883d0fe2 0x260c137850b0282 0x38c45698661200a 0x74c3ca83ff031a) (w 0x28fc2e080371492 0x2594116810d02ee 0x5de4a28021098a 0x35c30f85fb0699)))))) (q (q (q (q (q (w 0x3d2c33d827b0aaa 0x229c42d817f0cfe 0x20d441e8b330fe2 0x5144c184831272) (w 0x28ac8a18049210a 0x29240bb81c314b2 0x90c2f98a9d006e 0x35e03689450042)) (q (w 0x1ac47be86e70d41 0x1d5c2f383b10df6 0x19ec30f85c90aa2 0x22bc5428aa91156) (w 0x168c3f587e90fe6 0x1a646f6817f0b42 0x5fe21b82430be6 0x297c13a8a852201))) (q (q (w 0x121482181710fd2 0x90c2f981410452 0x74e1ce8d4c831b 0x37b40bf859f1242) (w 0x17cc01b8a4900da 0x260c61e80d70486 0x28ac52c81c3031a 0x294c36889ff02ee)) (q (w 0x25140108a65056a 0x2d4c826834c82ff 0x3d2c33d861f0bf6 0x2a1455488ab07ee) (w 0x28ac3f487f314be 0x90c2f981c314b2 0x363c37d904e83d7 0x1bc3db87bd1046)))) (q (q (q (w 0x74e2e281d28453 0x5e40a282291242 0x17cc54e817f03d6 0x10ac21b806d0486) (w 0x6344c18c3d01ae 0x5dc5158a590386 0xad452986d113fe 0x5fe4a2802114ca)) (q (w 0x17146a680a11261 0xa2c3628ea91242 0x6344c18c3d02fe 0x1b444ff80d70852) (w 0x5dc0e18a591456 0x17cc01b8a4914a6 0x299415a89450042 0x450c0a389fe8143))) (q (q (w 0x299c6cc84290e7a 0x842f982430142 0x299431d806d128a 0x276c59a40a182ee) (w 0x40143498a671306 0x17040eb87a11a4e 0x299431d80a1147e 0x5dc03689450042)) (q (w 0x9ec7bb891c8143 0x2aa445388f51c1e 0x24e441a883d0f96 0x1d44241847b152a) (w 0x29645158a67168e 0x17cc8a1814506be 0x292421d806d0486 0x25140508021006e))))) (q (q (q (q (w 0x35c8b0830481af 0x28421d82430be6 0xca206bc9450042 0xdec42d88c51666) (w 0x1edc3de88230a76 0x3ea0bfc43b00de 0xa14516900b0a16 0x27fc1fe8c3d0976)) (q (w 0x299c2e0843b1922 0x84036857f049a 0x28fc0bb80a10eba 0x2fac76340fb81ae) (w 0x248431785930362 0x25142bf80fb047e 0x1d740bb806d0042 0x35c51f85c10142))) (q (q (w 0x3b1c8d58bea8143 0x18bc09e90050a16 0x35c51f85c10142 0x3d2c29f40a182ee) (w 0x2a14455919916c6 0x1fa43f98a5f0a42 0x35e2f9817d14fe 0xb2403282c11359)) (q (w 0x142c28980e71ff6 0x39e03385d7187a 0x1b452c8a2b01ae 0x28431d82430206) (w 0x294c36889ff02ee 0x25140108a67056a 0x133c7168d8e81f7 0xecc3588fce831b)))) (q (q (q (w 0x17242a887571766 0x19fc33d816d1ade 0x2a1455488af114e 0x216442d88611fd2) (w 0x51434c85f3020e 0x5b60878cc310de 0x134c0c6836f0805 0x3ec0a287bd02da)) (q (w 0x43c0368a591456 0x90c01b8a49020e 0x1b444ff8177187a 0x8453382b514a6) (w 0x8a207dc9450142 0x18ec073418d80d2 0x241c1ba892081cf 0x208c6c783470622))) (q (q (w 0x5140b687b70f7a 0x10dc21580e701ae 0x1b452c8a2b01f6 0x2924083810f0206) (w 0x28431d8243006e 0x294c36889ff02ee 0x25140108a67056a 0x3d2c6ad846881cf)) (q (w 0x224c45588b707ee 0x41c14586c50c0e 0x7ea07dc2430be6 0x46e402088931016) (w 0x10dc215818d06b2 0x504242804901ae 0x294c07d80e71306 0x1b452c8a2b056a))))))) (q (q (q (q (q (q (w 0xdc5248107021e 0x90c2f98a670142 0x294a020c021128a 0x39e4ff80498e7e) (w 0x16840fc40fb9cbe 0x412c06b816d966e 0x43c52c8a2b01f6 0x2a5421d835f020e)) (q (w 0x90c2f98a670ea2 0xdc524806d0042 0x10453289450142 0x14fc7f4853a81af) (w 0x35c0a28cc30f7a 0x296451581d31242 0x2a541af8107021e 0x1b412185f30ea2))) (q (q (w 0x260c61e80371492 0x27fc0bb843b0376 0x299c0208a651cbe 0x35e4a280a10042) (w 0x2c4c3de8a5f212d 0x11ec06b8dfd1b1e 0x2d1c1af8a950906 0x104532843b0ea2)) (q (w 0x296451585f30486 0x41c087806d0042 0x251405080371492 0x402c25d404194ce) (w 0x2b9c53240d7849a 0x3b1c06b898319a6 0x299c0208a3f0b82 0x28408181770042)))) (q (q (q (w 0x3b44c14041928a 0x10a439e89ff0a46 0x8431d8d711b32 0x35e020894502ee) (w 0x168459b851d1821 0x5f40d48c1081f7 0x296451580fb03f2 0xd7c3bd8107021e)) (q (w 0x29242f9824300da 0x35c532843b006e 0x296c1a681f10042 0x5dc02089450142) (w 0x1b40a3830480db 0x692036c041128a 0x200c682806706de 0x296c6e783050746))) (q (q (w 0x1b4145804102ee 0x10ec2f980371492 0x8412180d714ca 0x200c18240fb928a) (w 0xa2c07d892100ea 0x10401b8a4900da 0x251412185f30876 0x1b601080d714ca)) (q (w 0x17cc1af816d14fd 0x27fc39e804081f7 0x251403689830a46 0x8406b8a650876) (w 0x3b1c802813c8043 0x40c0208021147e 0x400a010c1770142 0x94455f81970256))))) (q (q (q (q (w 0xabc81685ee8083 0x2aa41ee8a7b0f0a 0x1c9a036ca87150a 0x28622f82ad198a) (w 0x4642b98bfd0559 0x1dec04b83010142 0x1b341cd8ab70e26 0x28650986570042)) (q (w 0xc042b9833f0559 0x299c39d809704fa 0x2adc1cd86570142 0x2863898a130042) (w 0xdb407f805d01c1 0x174c26f87050236 0x1e741bc89051ebe 0x260c83182510932))) (q (q (w 0xf6425a8477055e 0x294c5438aa907ae 0xe8c88f801f106a 0x17601b8a490042) (w 0x1e742e785ab1a49 0x46c07082010eea 0xfbc09289f30326 0xf8a06bc02111ba)) (q (w 0x6f4189849b05ae 0x60c51681010ba6 0x35c0468081030e 0x237412e890907de) (w 0x35e4ff873f0042 0x1aca02ec64700ba 0x1cf44ff8af5226e 0x113439d896514a6)))) (q (q (q (w 0x1c4c050805d14ce 0xd0202eca1314ca 0x140448640ff8736 0x15c2958513078a) (w 0x15d429c89ff0e7e 0x6d4726859f0922 0x25c3ae866f12ca 0x15e53386490042)) (q (w 0x260c02b825d153d 0x15e01080970082 0x1c04068811d0e39 0x1832080c7970736) (w 0x6e40c984150b9e 0xb6c007805f00c6 0x1c7427784a50f12 0xab4187811d0672))) (q (q (w 0x1ab44d681010ae6 0x25c18082ff006e 0x7843cb839b04fa 0x10402b802101fe) (w 0x284c0108ab7012e 0x15e02e800f8eba 0x2b5c031c94312c9 0x4060108a670c8e)) (q (w 0x18fc323856314cd 0x1d8c33b820c8233 0x47647488351142 0xc346ce86170831) (w 0x14bc5b185ed0b0a 0x123c244811d150a 0x4761d1875113ce 0x248430d823b1cc9)))))) (q (q (q (q (q (w 0x2c6c49b839f12ca 0xe7c243413d8f2e 0x5de88f86b282db 0x27fc57a88431666) (w 0x60e529802107de 0x27fc1b783190d65 0x840c1873d1636 0x1e2c37b811914a6)) (q (w 0x18fc32489830956 0x4663238a670f2e 0x27fc357811d224d 0x8451583ef0306) (w 0x400c080411d8232 0x104049808d1242 0x8408e813d0042 0x27cc4a141018232))) (q (q (w 0x4f64b2825d172a 0x299c8d78e4913fe 0x20d40bb41838042 0x9744404177a26a) (w 0x8bc732861b12ca 0x5dc4ff816d1242 0x60c3cb873b14a6 0x840808983023a)) (q (w 0x49c20d41018232 0x1a1c4b282890f3e 0x1d74128873b14ce 0xfbc4ff83a3006e) (w 0x2a3489341198042 0xabc83181191306 0x294c5438aa907b2 0xe8c88f86ab106a)))) (q (q (q (w 0xa2c01083ef13fe 0x46608080371492 0x2348018f731459 0x4761288041030a) (w 0xa5463c85c90c09 0x122c5a78aa91c4e 0x28d447488f30926 0x186c0da8b7b1c9a)) (q (w 0x1d4434c83d50c92 0x1b1435589ff027a 0xdc5248a591456 0x299c010811d1306) (w 0x12440368834827b 0x352a036c3a3223e 0x1b4073416d811a 0x2924533813d14a6))) (q (q (w 0x4744c18649006e 0x1b601081010232 0x292452986ab0609 0x404036873b006e) (w 0x15e509805d00ae 0x53c516849713fd 0x41c40c989830236 0x8404b81390082)) (q (w 0x15c5098021156e 0x241422882d08083 0x14a485b85350b9e 0x63c08d812b01c2) (w 0x126443c906a80bb 0x62c51685d3089e 0x94402e808d0102 0x1b140118cd080bb))))) (q (q (q (q (w 0x1c4c02e8a53056e 0x447c41d881b1166 0x299401b8a490516 0x53c4c180410272) (w 0x8450983ef13fe 0xa24056405d80ae 0x252c524801f14a6 0x186c4b28037024e)) (q (w 0x9441f789ff0c1e 0x2036c75d0042 0x2aa428c8baf1d2e 0x23d4474884b0f96) (w 0x191c3a8806d0eca 0x841f789ff14b2 0x1e7c52d89ac8003 0x1b4a036c61b12ca))) (q (q (w 0x33aa040d11f0d8a 0x22ec37185e506aa 0x400434c8081106a 0x1acc15b911f186a) (w 0x39e4036873b14a6 0x260c0a4800114ce 0x841f789ff029e 0x10402b8a1300ba)) (q (w 0x1768918a2c8003 0x172031c61b00c5 0x241425083e3059e 0x1b7c22b405d8266) (w 0x228c036c8af1f72 0x1b603688ba8103 0x128426a86f10e35 0x1b4857850c811b)))) (q (q (q (w 0x12434c86c50102 0x2bc04683e3055e 0x183c24c86370b56 0x53c4ff88dd00ba) (w 0xaac77589830516 0x2e0c4a1811d1492 0x84532803720e2 0x1814186405d8272)) (q (w 0x177409e85a10b46 0x260c20e867d03e6 0x250c08e89211dd6 0x23cc4538a2b1706) (w 0x2aa470e8e0f14ea 0x4e4031876511d2 0x299c32387510042 0x10402b8a1300ba))) (q (q (w 0x47482840418002 0x15c00080410e7a 0xe22000ca130042 0x452020caad108a) (w 0x260c02bc4ab194a 0x4ac35f405d8c92 0x18e1ae82190236 0x124427a81c91001)) (q (w 0x2992036c3a3029e 0x2e463c40818142 0x1b440087150b46 0x24840a784910886) (w 0x974133898312ca 0x2964515821d04a2 0x1c4c3ce857b1426 0x299400084290042))))))))) (q (q (q (q (q (q (q (q (w 0x1b61d18a670c8e 0x41bc5128b9b14a5 0x24bc279844f06de 0x16ac24e8a490042) (w 0x453c529408d8f3a 0x23423b84d720d6 0x1274524879d1082 0x8940e283d6811b)) (q (w 0x2344c1814f0922 0x299424e8a490e26 0x191c50980010852 0x1b404083a314ce) (w 0x3f644b2808101ae 0x1b65098a650e26 0x1b7c529900113fd 0x1b46a9873b0e7a))) (q (q (w 0x299424e8a490102 0x1b600084291426 0x375c57a400f801e 0xabc339408199d6) (w 0x294c63590631202 0x2362bd83a30102 0x2860c78c4120dd 0x254c4d6808d0272)) (q (w 0xdc093879f1492 0x284c533802104ba 0x191c22389650852 0x10441488d50ea2) (w 0x29642228a67001e 0x3e000806d0866 0x260c24890b31519 0x3e533806d001e)))) (q (q (q (w 0xfbc45a906f09b9 0x97400789ff011b 0x4036844712ca 0x252a007c0211426) (w 0x2be69a8e790c52 0x260c0a780811821 0xdc0938a49015e 0x1e5c32d89ff01fe)) (q (w 0x2594007802104ba 0x1b42238433088a 0x650980010852 0x2aa43de8d2d0f09) (w 0xa3c084804b0eb2 0x33543c088590522 0x254458e85972112 0x12041d1823d0872))) (q (q (w 0x3c27d8964801f 0x28ac53280371492 0x191c000802114b2 0x10ec5e1404b94ce) (w 0x5ac1d184810096 0x299c32380010042 0x5608d80148097 0x1bcc19a406d817e)) (q (w 0x86410886670c16 0x46c0958a2d017e 0x1b1402640af849e 0x18643098a85122a) (w 0x216c7f487310c1e 0x316c57489af10b2 0x10e411e864706fa 0x49c837818e809b))))) (q (q (q (q (w 0x2e6123815b187a 0x139c693860d1359 0x8240ff8e4d14ca 0xb2403283e308ee) (w 0x64c0ca811b145a 0x191c1f980970e4e 0x484e898302b6 0x12c4ff802114ce)) (q (w 0x157c15c883280cb 0x1b142348fb905c2 0x206402488af0516 0xdf462d885b10ba) (w 0x402589ff0872 0x19601b8a4900ca 0x40c8428477015d 0x194490809306ba))) (q (q (w 0x10e484e898302b6 0x19bc01081c3047a 0x27fc53386470002 0x2e427140658096) (w 0x12c4ff806512ca 0x12e000802114ce 0xc6c4d684230c19 0x366444b8a311db2)) (q (w 0x1963c68fb31ae2 0x2f2a053c0a70a85 0xa642cf83450dbe 0xc6a043c087014a) (w 0x8544d680c5036e 0x29612786310432 0x26c3408ac303a9 0x82c71580e50b3e)))) (q (q (q (w 0x109c18d409b8332 0x12c4052809b042e 0x24412780a7010e 0x21e1ce8a650c36) (w 0x8f430d87d715c9 0x3b45e489828137 0x18ec6b88d990852 0x3adc71a84d2814b)) (q (w 0x2f5c33240a78876 0x19424c87070b56 0x1d544dc40658f1a 0x2be4268b131f42) (w 0x44bc7d08e5119a9 0x29c42d8b331e3a 0xe8c0ef88cf109a 0x1914320861b0872))) (q (q (w 0x400c00a83ae814f 0x2484043824f0f1e 0x131452c8a2b014e 0x10e401b8a4913fe) (w 0x19453280970002 0x12c01086ad201e 0x75408481a6810f 0x23d43e588050772)) (q (w 0x1b8404f87fb05da 0x10e41d180af1f42 0x2f8a04fc47d0c36 0x27c05ccf1d06f6) (w 0x400a04fc61b0746 0x18c101917d006a 0x2484127839d0b8a 0x2efc23b809f00c7)))))) (q (q (q (q (q (w 0x191404385e119aa 0x27fc52c8a2b0c82 0x7c401b8a490002 0x403c0328a65012e) (w 0x21e02580210d5a 0x1cec4138e2314a5 0xa443aa87bd150e 0x5240a88859051e)) (q (w 0x33545e78bd31372 0x27fc1d18a591456 0x259421c80371492 0x403c0328a650002) (w 0x2fe02580210d5a 0x23a428d8e512025 0x2e8c3b285750522 0x17ec3a985c91b9e))) (q (q (w 0x844ff83a31456 0x421c80371492 0x42471240c58c36 0x1f2c3e28a53225e) (w 0x22ac451873b1096 0x31404f85a10cfa 0x12c52c8a2b1046 0x10e401b8a490746)) (q (w 0x11e423e8a650c36 0xe8c05c800113fe 0x299430d800113fe 0x21c05f847700c6) (w 0x1ab480780650826 0x12c00084c5012e 0x18e4b281f10042 0x19672e8015032d)))) (q (q (q (w 0xdf44908093049e 0x259403182dd15d2 0x27fc1d18001098a 0x18e01b8a490042) (w 0x2ea46e7816d2005 0x18c093824714b6 0x840258001098a 0x25940528a6480c7)) (q (w 0x18c4c184051606 0x44ff83a30096 0x400c2898b5080c7 0x1e7c52d8ba9135a) (w 0x24844b28983024e 0x874122823d0462 0x4262802100c6 0x6025873d0096))) (q (q (w 0x12e2e2851322f9 0x21da031c79907fd 0x16fa043c651033e 0x28fc010809f8f5a) (w 0xeba052ca130002 0xe740488f4100da 0x25b481e406d84a6 0x94c3ca86d91336)) (q (w 0x31c718868e8173 0x2447a0806d041e 0x8e449085c7073a 0x299405c8a670226) (w 0x27fc52c8253076e 0x451f80a5098a 0x40f4347406d8042 0x3b2401a900b1aca))))) (q (q (q (q (w 0x49c0f6862f04be 0x2d2c5ef807e806b 0x451f80352006 0xd603689650042) (w 0x29948028cdd14cd 0x259412f8ef10976 0x842e086ad080a 0x212c4808001147e)) (q (w 0x29401a898319de 0x3ac26e403593fe 0x1b61f982531f8e 0xab203fc15700fd) (w 0xb2428183e3097e 0x27c55d8037002a 0xd41f98c130326 0x28fc01080971c7a))) (q (q (w 0x29601a873d0002 0x38f4052851313e5 0x28fc0108035012e 0x32c10940358002) (w 0x3bc01540a583b6 0xe7c2e390ef0796 0x1e1c52489210dee 0x240488f85f5016e)) (q (w 0x212c0888b331012 0x2a9c67e88431092 0x402c4c1814f0922 0x3b7c3a884470c7e) (w 0x3cc3d689a514ca 0xd452c8a2b04d6 0x25940108001147e 0x260c8b589208057)))) (q (q (q (w 0x28fc010825304d2 0x72a05bc0350002 0x210c5328b33151e 0x284c05b888d2212) (w 0x28fc52c89650056 0x3d6a05bc3a30002 0xe7c02840a5814a 0x88c0a6405187de)) (q (w 0x266c802892a8173 0x284a05fc2690f2a 0x14a062ca6501e6 0x128c7c880cf16aa) (w 0x3daa029c15b07de 0x292065ca490206 0x44a052c1232006 0xac50940cf8472))) (q (q (w 0x25944908a59019e 0x28fc129910914ca 0x35e53380210002 0x284c3078b9f0df9) (w 0x3962e08ee10d1e 0x2ccc01b80cb1d8d 0xdf411c84d310b6 0x402c32f80531426)) (q (w 0x1d4406b89ff01ca 0x94c8848a65088e 0x451f8021006a 0x14e4b2892114ce) (w 0xdf424290871f01 0xdc5098a490872 0x451f803501e6 0x260c1108a670caa))))))) (q (q (q (q (q (q (w 0x32e490896500a6 0x9ac046802b13fd 0x32c5328b691426 0x8401a80531306) (w 0x24845338001147e 0x41bc23b87b28057 0x56c431818f099a 0x2f1c05289ff11ea)) (q (w 0x18cc1be843b05be 0x3b8477a8a130c1e 0x97c0e185c1006a 0x451f8ef114ca) (w 0x402a029c1f10042 0x248453380530f3e 0x840008a3f0056 0x2da44b58a1280a7))) (q (q (w 0x3bc453280531306 0xd401089210056 0xae5338001147e 0x43bc67d85772015) (w 0x14e04985c31dc2 0xd402982dd00c9 0x28fc01582690126 0x2da046c0210002)) (q (w 0x27fc0468983029e 0x1094718408d94ce 0x284c05c898302b6 0x4424532844700a2) (w 0x24c046896514ce 0x451f802b04d2 0x2e842c940a58042 0x284c05c8983014a)))) (q (q (q (w 0x2594223808d00a2 0x442453280930b86 0x451f802b04d2 0x65a028ca670042) (w 0x3d6a046ce5d1eb6 0x10940c786331316 0x14c04682dd02b6 0x9a404985c3006a)) (q (w 0x840008a3f0056 0x288c532405380a2 0x28fc01582692212 0x14c4c180210002) (w 0x256c7ad408d94ce 0x34cc4f9818f0206 0x13346c8836f06e2 0x23ec43187cb151e))) (q (q (w 0x10ec66e84851202 0x2344ff892d1426 0x1d4402880531306 0x24c134910914ca) (w 0x28ac533802b0b86 0x28fc010803514b2 0x9ac031402b8002 0x844ff88ed1426)) (q (w 0x1cf40158001147e 0xd41358a1306fa 0xac4b287e51306 0xffc0008a3f0042) (w 0x451f802b0f2a 0xd405f8920806b 0x451f802b0042 0x3e3c8048e82806b))))) (q (q (q (q (w 0xac3ca803504be 0x60108001147e 0x8649f829f14a9 0xae048838100c9) (w 0x3c5224035849e 0x2cec52b854f01c6 0x439b8009149e 0x261c01a892480a3)) (q (w 0x2d1450740359292 0x2d144a440539282 0x14452a4063942e 0x244a028c0010e6e) (w 0x2d1450a402b8056 0x38c5254065928e 0x1074501408d928e 0x186c22385f3053e))) (q (q (w 0x24cc4a081128123 0xdc4fb40a59292 0x91c0aa8116816f 0x32e31a867a817f) (w 0x23e047808301c1 0x77c066835902f9 0x10ec290904b0c2e 0x33612185f31cfa)) (q (w 0xaf437f81311069 0x2c4c3db88cd1fc2 0x1a641d188cf1056 0x23d44258e2481af) (w 0x1b846718fbd1fc2 0x261a073c3a30c2e 0x70c4a481fd017e 0x24ca076c3810e6a)))) (q (q (q (w 0x2d1449440ef84fe 0x8fc0d140ff92ea 0x6ec4fe870f0c9e 0x326a080c1470876) (w 0x266c1404109881a 0x44e3cd8c3a8223 0x2a1429789c51ae9 0x253208ac6470be6)) (q (w 0x3a1c1dc89570852 0x2ca44ab41178746 0x20d408b8103021a 0x3b7450b81150fd2) (w 0x1ce43a7873513de 0x1e45048a15141a 0x45e00081130e6e 0x46684790a50019))) (q (q (w 0x1704081875b12ea 0x27bc50b8d270852 0x101c39a87750ba6 0x947a4862d07ea) (w 0x45e0008113022e 0x20d442588ff0d69 0x224c44587c30fd2 0x20440a3891f022a)) (q (w 0xc83e82da823b 0xa0c2e2839d0f1e 0x5ec1dd891300ce 0x1fa441a821d0482) (w 0xe8c02781150c4a 0x282c4f78edd12ba 0xdc39c874f0be6 0x151c5048a05141a)))))) (q (q (q (q (q (w 0x439b877b00f2 0x1e46944123822e 0x472091c0010246 0x4763a886470be6) (w 0x31bc0bd883f0fa5 0x23a43f488350482 0x45424486250a42 0xd94027811d1022)) (q (w 0x282c4f783a3028e 0x17cc3a880370e72 0x28145068a0f142e 0x48c3c887a91412) (w 0x13e08b80010e6e 0x1a4208ec0790001 0x255c54b862f0222 0x2740e8411192ea))) (q (q (w 0x1bc3db81430ff2 0x111c08682330fee 0x20f43f38835150e 0x14da037c3a31566) (w 0x244c04a8257038e 0x2a1c1ec82bd00de 0x122424785c90b96 0x11d454d883512ea)) (q (w 0x4342238ab30eb6 0xe8c3a88a0f140a 0x21143c3406f8b82 0x44432a8491072a) (w 0x2f6c34c86f700de 0x170401b81bf1416 0x285c76e89ef0ea2 0x283439a874f0e72)))) (q (q (q (w 0x1d7402787a7023a 0x13e0008737022e 0x5e4214894d0fa9 0x432a037c16b0772) (w 0x9c0378103021a 0x27ac559810080df 0x3c8451d802700de 0x2ccc3f887c31202)) (q (w 0x46a442188491096 0x51c1d1804f0002 0x1dd4081885680df 0x456c4b4863b1652) (w 0xe8c5348a430486 0x40278735028e 0x15ec06b409d80de 0x183c31480e713da))) (q (q (w 0x293423e85d3019a 0x25a4081810f020e 0xdc7a78bbf1cfa 0x290c121829f0086) (w 0x240278a5714c2 0x1cd400081470e6e 0x1be037809d0002 0xa04ec5f3004d)) (q (w 0xc2c1c382c5055a 0x4394473808f01c2 0x3c2088c0370b6a 0x2554086898f028a) (w 0x191c01b89f70222 0x90c4fd809d0012 0x280a08bc04f13ea 0x280408b811d8e6a))))) (q (q (q (q (w 0x45e04e806f0002 0x6cc091ca9d02fd 0xfc3c781031222 0x3d3404780e10ba6) (w 0x120c23d80371d4a 0x10745a389550c1e 0x27ec00486471b2e 0x474027843b0486)) (q (w 0x27403789f5022e 0x18b43b8406f8002 0x4760f38842822f 0x4ae21d91a90ea2) (w 0x40c0868c690ba5 0x324408c89868263 0x17045848523043a 0x1dd437781030852))) (q (q (w 0x13c316811719a6 0x1bc00080250e6a 0xc1c38b5c8233 0x2f7c47540038a6e) (w 0x19c04a808f02ea 0x1fc41ec82af0006 0x2e3441a883d150e 0x17040df8bdb0262)) (q (w 0x1cd40958033173a 0x1bc0008737009e 0x4643ae81470746 0x18fc59a89728007) (w 0x10a42e08ad320be 0x334c3ba86ef0206 0x280c027862d022e 0x4a08bc0010e6a)))) (q (q (q (w 0x18bc126813b211e 0x383c0d580988027 0x1f1442d88fb18da 0x57430786f7074e) (w 0x417c5ed8ab31eda 0xdc05b81bf071e 0x1d444fd80090b82 0x25cc0098955021a)) (q (w 0x45c4f5843b0376 0x1cd4501804f0cde 0x4c4aa82350002 0x27ac21d81bb12e6) (w 0xc39a8a03022e 0x13c000806f0cde 0x27aa001c0010ece 0x402037ca0112e2))) (q (q (w 0x293c51c89f90042 0x274037873702d6 0x13c001879b0f4e 0x51c38740218002) (w 0x185c09183068133 0x11ec241843b083a 0x24446a28647168e 0x23c070803f0f1e)) (q (w 0x183c01b8ea51e9a 0x27d4048841d12aa 0x243c8809913f6 0x1e9c04e806f0876) (w 0x13c00080030f36 0x4044fa40218042 0x8412182351476 0x2743cd804f00de)))))))) (q (q (q (w 0x8600080030f4e 0x221459b80fb0b4d 0x15ec073882b01ae 0xb04526800d019a) (w 0x41c01b847d16fa 0x2c5c4b48103021e 0x456c0218e7d177e 0x10ec1d181470486)) (q (w 0x280c5218a5714c2 0x1cdc004802117f6 0x1e9c04e8791009e 0x439c80010006) (w 0x99401b8a0a8007 0x1e450689ef028e 0x8600180010e6e 0x25b41408c970019))) (q (q (w 0x407c4bc40439336 0x35ea027c0010e6e 0x2404181835f0906 0x1d445a38a9507aa) (w 0x1bc76786070876 0x1e6c14586c50d32 0x27ec01b874f13ee 0x90c2f986470da2)) (q (w 0x103402780010012 0xc010816b098a 0x24680f89ea80df 0x326c4fa816f0dd9) (w 0x1314206806f009e 0x40b580030042 0x13e00086cb0043 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16643981365),(1,65974254764057),(2,19949194611137382822494212),(4,1491011),(5,12483698728),(6,14631420108),(7,21103644618596734414470504948317986845),(8,83571004219416),(9,140752589152413),(10,10268876934),(11,1013416031312617512),(12,100609676443681),(14,633902378433287562539098644520),(15,38387195256940211869229097),(16,819724959223291929),(17,59156649663194098976360092661241380869),(18,138555177050236),(19,15033172057),(21,616552173907135139144893005840),(22,1876021),(23,824242854582845560),(24,1121519462786007080),(25,17047003262),(26,76775976591553205245247504),(27,229),(28,15033639008),(32,38388006895662307666681897),(33,140752589160607),(36,136351723749478),(37,10268844165),(38,21103644618596734193105065866166509585),(39,819721109724635161),(40,345757127243893513008320278488681537576984),(41,136896378830872),(42,42373564366741046240971477182202290228),(43,1148524020469325981),(45,15033376864),(46,631424380557650022708934352991),(48,16644833376),(49,1144051203006005272),(50,1135044003617046552),(54,8301859079322549526568),(59,123708816695348),(60,2040001),(63,6752197464743005823016),(64,255046175609803645685705547798),(65,9195020328),(66,12986944725439192760337),(67,126035128795224717851353117),(69,84121834528808),(70,138546787418136),(71,9799016488),(72,136901546704992),(74,9731907624),(75,10268778536),(77,37782510954694209545183261),(78,15033114649),(79,123708011388968),(80,614066622385104966220795510904),(82,5152182695445617290240116119543832),(83,11419163618633396224047630236323976818715500191761),(85,869264005636980760),(86,343045836609956672449970554027740773908600),(87,1393940870750453483152542626525872306040176669),(92,4686035980413802111005),(93,139646433239129),(94,9961593115210722435078),(95,55616454474037645743136808),(96,62870636662084321626095751),(97,108864805740689),(98,1117016410968490048),(101,479138177808791629520237456221808969908252),(103,314474552821352054828417916945),(104,77078319199902630703136940),(105,131402243891334),(112,9798992004),(113,1876121),(114,2765598695637348561582981298038903110474375185),(117,689132665798303784),(118,616541595547810420342785294360),(119,100062269456408),(120,11601851323299759068540681236761832753480912240646),(121,1139547060267655288),(122,28412155085388391460806675),(123,106115288473640),(124,14161920102095138001024206787878018213646294650811763153690652),(126,11806713413031996661785),(127,1121483172929060888),(132,75263934170635029637931049),(136,1153060603364286504),(137,141303955292224),(138,124826276812129276138823702),(142,11474437830874998693941),(144,10000425012),(146,1253509),(148,69520023849405603923410984),(150,10268876852),(151,8117414157133615767604),(154,10000310324),(155,479135186984953884648568411380231012761604),(157,123709756268701),(165,9371635109461035032629),(166,4686035980413802119199),(172,51510140682738183356459431167650938902),(175,869295894159228968),(176,1008889889078911009),(177,138553566175392),(178,100066162573463),(179,1013416031379775540),(180,12953264180),(184,38386973855494324340654102),(185,828757448319205416),(192,548888),(196,139103321923737),(205,707149264204210309),(210,65894131807252909323853960),(214,106113543577735),(215,8121016361),(221,4686035980413802111001),(223,1843405),(224,15100780697),(231,11806335077677747380245),(235,16980386014),(238,1139516820946296884),(239,2535551293664240172732358511034385),(243,15385147574501423636533),(244,309515538777355047513528467473),(250,9335047911177784369204),(269,1062963875161702575),(275,84626320145663420233056273),(278,9150287705672744706081),(316,21103644603739337658778825546034151455),(318,140754602811568),(319,100065826603062),(322,1013430326641557663),(329,10773132750418941878293),(331,95118829191208),(333,1135013217291935796),(334,90718635196456),(336,1135037413527888044),(337,828746452464836669),(340,1026915284114505769),(342,1026915284114505781),(346,139103724306485),(351,130855843766437),(352,14698127508),(353,100617059360808),(354,96218475716648),(355,1040432680737505320),(356,100616522227752),(358,127004801294376),(361,1040432129908023431),(362,819750800901324841),(364,136901614051380),(371,1540279456575905814),(372,97317987590184),(373,14765203508),(375,101716033871912),(377,633882126416831126747511791641),(378,113812608000135),(379,14352044306644888641580),(381,9150449853405433364521),(382,828753601908244520),(383,828759099600601128),(384,828759099466383400),(394,314467903397406372079757353001),(395,38386973733881740769042454),(397,12483674284),(402,8458074321168365905515481684746257),(405,21103705478202829551900480125868154935),(406,81922609283096),(407,139101174472756),(408,564556274626897879481773891624),(409,136902083084342),(411,1139511322648936488),(417,130302598029444),(420,140203236532400),(427,274854727617041208801543684126),(430,716156463458975889),(435,103366442385460),(448,136901614051368),(450,97318524297256),(451,11879702568),(456,62870525909568882736169000),(461,12953460776),(462,11879456808),(464,101166076821556),(469,8032601757908981983470255819898884),(470,138546787024920),(480,103916265185332),(481,8539907198078623210515696288243737),(482,1135030266232430748),(483,136901614297140),(484,103366442254388),(486,103365100077108),(487,846777896022474804),(489,9408708776236152127540),(490,37783433336941040000999469),(495,100615582826548),(498,106115153993780),(499,101717106917416),(500,101717107744820),(501,106115557072948),(505,101717107744808),(506,136901614297128),(508,106115287646248),(509,101715093651496),(510,15100780677),(511,140754602959008),(512,842263300809064500),(516,115464222261430136812830767),(517,140754199715880),(518,7084382990301290471465),(519,8052730667180552387086685472792601),(520,77380587192420445796605976),(526,38388006895682650980712480),(527,1013410532009648168),(528,130870020281816208548028441),(538,1711436584052023325),(549,139103053660364),(553,139100905914420),(556,106115556941876),(557,1139516820946157620),(558,1117016415599329400),(561,101166680801332),(562,76169411045734636842025012),(563,139100570230836),(564,13134545706772720951337),(565,2072697),(566,38387453493360437479317529),(567,139103053193351),(568,136901613223976),(569,9150296712871999447073),(587,106115154108456),(588,1139547059999326328),(591,105563384741952),(596,12282273918),(599,140200551833772),(601,58034601211620937035071528),(603,17046683748),(606,1144019871287656606),(608,126458804101254),(609,1144019320927789214),(622,828762947488784520),(624,7563957790077264994440),(629,89767428043307229095829545),(632,16979828788),(634,314466089824173472353328816150),(635,1153061708313141438),(636,828759099600740392),(637,16979828889),(638,2150190460838805019490860472279079),(639,93394205601230858849075253),(641,824250002281013288),(642,103366375186484),(644,178125984538633),(647,136904298405928),(650,15237447502430147493919),(661,126457663250566),(662,9298194909241751044137),(665,824250550828695592),(670,1139516820878950452),(671,15053020595190753755202),(672,1153027619761160244),(675,8053940288),(676,77378373754336014173110312),(678,4685909879623900332063),(679,136896043286552),(684,3579082715553922801689),(691,13245230674814068760617),(693,15033171992),(694,689119468974743604),(695,17281748958193625693593963363058196488),(696,9445868003702574022853),(697,15436152965),(698,114362498097192),(700,138554371768461),(705,1135033558257049705),(707,8301904129062719234088),(709,1013396238089224232),(710,83571004727320),(711,106115288719412),(712,83571206201368),(713,614086269680406192556596142200),(714,140202833731774),(717,69520577260744911948415016),(718,8781663611061588770958),(724,1148524020670759033),(726,869295894293446696),(728,16711950376),(729,119860794851473),(731,69520023849412203543560232),(733,1013431426018902040),(734,9445854467609822928937),(742,7261984144513478249273217291558953),(746,1008919576765530164),(748,140204712501300),(757,819690320177823768),(763,8120967193),(766,38388006918185803495940137),(767,1026875694917255192),(772,314473645684251962642765398038),(788,14832746653),(796,14610384314609596538926),(798,87421443301508),(805,14093884496543895789647),(818,1153061706232332447),(820,869298094457782324),(821,13208364209366676987945),(836,136904230830134),(837,8301967182756440096913),(842,37783433282878050243330084),(849,49183545378064469805294304435057606662),(851,89464347790445215167488007),(852,140202765910112),(853,31133566498232946454339625),(854,13758570536),(862,864776898751209525),(864,160950945486661509220533534742),(871,2535563673063673692252236503261201),(872,4685936918814521745433),(874,824242853374230568),(877,13208422760010325221414),(878,7637744768021773361297),(882,1072088114392736766869849317405),(890,1135037413527748780),(894,11806479192864413949969),(895,1648386740299874350),(900,9445872482560169353256),(901,631412290081838163164841181236),(902,77378373745326066140176436),(906,29318738769647016182276110),(919,3837386686475408711687),(921,12987503211926369583192),(929,2576175538225075449395465035399212),(932,3800484172986658922521),(933,103365100068916),(934,32644797613767974040477737),(944,66527232270377),(950,14130768977489174126645),(951,14020354239722945462324),(956,869298094457651252),(958,314474552489441286234153926688),(960,38387896201692564689485856),(961,9408708775685859410080),(975,13758603417),(978,5192923322690312046675212768813097),(984,106389051217826614836723729),(986,15101288596),(987,1787965337157812228),(988,1860020734655873062),(990,1823994134176776196),(991,3318039),(992,1842008532686258180),(993,3514711),(996,3449175),(997,3547445),(999,711654509541597217),(1000,37782658519626953905217568),(1002,1008892088639037473),(1004,3318031),(1005,3350799),(1006,3481873),(1007,3547409),(1008,9298154414233064145051),(1009,37782916774043986040168465),(1014,3449113),(1016,3514649),(1017,3547417),(1021,3318043),(1022,3350811),(1023,140200686117036),(1027,1022632168259496368033604354070),(1028,3514655),(1033,106115691282591),(1037,3481897),(1039,1769972931565568044),(1040,106115557081140),(1041,1783483730447679532),(1042,32039854998555396720312336),(1043,1819512527466643500),(1044,1842030525603495980),(1045,14499618272979467206722),(1048,11252991316006586122306),(1052,139104932274216),(1061,3547447),(1063,124826092304153396034289690),(1064,824242854582878340),(1065,257511175503508768520681955336),(1066,10537312308),(1073,3547457),(1074,3252549),(1075,1139516821214584977),(1076,3252551),(1077,101166747983924),(1078,3318085),(1081,3318105),(1085,14610298737421724516418),(1086,1148557006153965620),(1096,2810167),(1098,1089588),(1100,9408636702147627589684),(1101,9408979010358151995444),(1102,15100780596),(1103,77078356052834189938163764),(1106,240188176162202172338383011860),(1107,3514721),(1108,105015642783903),(1111,3416421),(1112,3449189),(1116,4685968444011913338905),(1118,3449191),(1119,3481959),(1123,1148557007965921332),(1124,136899398729752),(1128,9408623198495705374772),(1131,1013416031379972253),(1132,1860053722890649650),(1135,1153060607593136180),(1136,38386973837475527985979414),(1137,100616321048628),(1138,4422080338314117699579800034803847),(1144,13960265737),(1147,4685954937063738163236),(1148,126034354072493372836585513),(1157,127008693756039),(1159,8412728730136951906404),(1162,126038633730647414276530217),(1163,123709890969806),(1165,106115154288692),(1176,12483698833),(1189,8117436684477735870612),(1192,96718751479049957876867101),(1193,8080520668986331078804),(1196,123708212650024),(1207,623991297720391897348741439529),(1211,4624775665312032990113618190475296),(1216,4685909879623900332057),(1220,1013406683718885509),(1222,1148524020469325969),(1224,15053034108739421585474),(1226,136900204765236),(1235,115758484614792717451845673),(1237,38387896201692564555038751),(1239,240188780772721979183956623392),(1240,1148556458747240655),(1244,4612235510912603635741),(1246,828750303037956231),(1255,314473646274736963220564008998),(1259,139102986444852),(1261,140754468700221),(1264,14765236276),(1267,38388006882169651330474006),(1269,138555176222816),(1270,29319919527920163809918998),(1278,38388006882169651531800601),(1288,11363649245956354228265),(1294,8412544044065698775092),(1296,1724948479962562591),(1297,572025875844210719),(1298,38387195256937462955900969),(1299,8377249239881553192331087629189185),(1300,1148541615004549255),(1304,140754468700333),(1310,15237447502430818721823),(1315,314473646274732458521425010729),(1320,57126431012789236640972832),(1325,140202430685341),(1333,10330573015638421454853),(1335,1008911877768159296),(1336,84672462872628),(1337,15089999660526313381934),(1338,1720444885033271358),(1345,8120999977),(1346,3383639),(1347,3383607),(1348,217896187293743957622208512008),(1350,14093884498192760234015),(1351,3416445),(1352,314474552489441279634735104029),(1353,309521886043776935682948923424),(1354,309521885785522518650746675232),(1356,8377249254085287559378848803184665),(1359,828750302903738504),(1360,12655038443398636167190),(1361,126035128849273409461723177),(1362,1540282755513212950),(1364,3383679),(1365,3137917),(1376,13208364209916567396422),(1379,140754468184116),(1380,9150310206077084893214),(1381,3121473),(1385,140752589668572),(1387,314474552489441284032781590545),(1388,314473646274705433077383626784),(1389,136904230830144),(1391,2548021),(1397,833231906056503320),(1400,14093884498192558989367),(1404,15101116552),(1406,11474167580812160262173),(1412,140752589652128),(1413,58035486826496356852596788),(1416,1116976830227611700),(1417,262470492037476332793191841836),(1418,103366442246196),(1425,86871619592215),(1427,38388006873149805678551069),(1432,860288146021327007),(1433,3416373),(1440,3691784822940294361216161908531254),(1442,16711688345),(1447,3383655),(1449,1720444883154198590),(1453,1135037413527748797),(1456,32038674262801896899411984),(1458,12617996333165515628569),(1460,4686035980412527042577),(1463,11074216069),(1468,37783433282875301464145940),(1469,14020097521897922011165),(1470,13758603412),(1472,1035953266741813289),(1476,1121498015665127448),(1477,11437553318590417354790),(1478,11363757335096324431892),(1480,38388006873149807692054560),(1481,549493034300260371),(1482,828750302903738501),(1483,2629929),(1488,1679496),(1492,614076294640225621443714646069),(1494,14765154356),(1495,1387141674270367780),(1496,309517654655852330344134361124),(1497,12618144956902229557318),(1499,314473645795076575262272897056),(1501,14020097521897586565149),(1502,123709756219444),(1503,4611978784842451255318),(1506,1072088114281894175589920055334),(1507,1711437685778513980),(1509,309517654397557393561750044704),(1512,1116968032187777040),(1515,140753461969069),(1516,38388006895682650980753439),(1517,9445868003702574022860),(1518,37783433354935644885319712),(1519,15100780691),(1526,1950092727203282982),(1528,126035128867289459990233148),(1529,4685909894467978453017),(1530,21103644608692004141345673642869235737),(1531,89464348029149190027550728),(1532,8486529181490973843486),(1533,141303955308668),(1534,1153061158020030629),(1535,14093884496544365289527),(1538,15237582613718174720022),(1539,93695551328666361425813529),(1540,864776896871931929),(1541,1720444882952634419),(1542,3468384220218736713747),(1543,84628054292745229539942408),(1544,140204376522854),(1546,11806479192865823260701),(1547,84628054247701536751951879),(1548,217897094172621145327458762760),(1550,11437274089914821238809),(1551,38387453524891682856165414),(1553,1212509),(1557,15237406960138366410774),(1558,38388006873149807557795872),(1560,8117414157133750182035),(1561,62870636653085369849487502),(1562,126035128835757662777286697),(1566,100615985537171),(1568,716158662482231443),(1572,3579078226246403072022),(1573,4686035998006323896349),(1574,314470019017617731374748778528),(1576,140202833854684),(1577,309521885637935051961304080413),(1581,11806353092076122742801),(1585,19647332212727234408218646),(1586,127007552839815),(1594,484579372508127609298420768501293839138852),(1595,62870636662092569238446216),(1600,103366442131508),(1601,314470321470415540720478142508),(1604,1035953270835585078),(1608,38385793119740276307656724),(1612,13154549853),(1613,16711950520),(1620,5699990995260531499331072037732414),(1621,140754468774076),(1622,124830113842981351729848342),(1623,1873567272162672702),(1625,13134550210374361554989),(1630,66797837569688675704823840),(1631,4686035995257544867871),(1634,100066162565253),(1635,178128199131140),(1636,77681785940469776760602760),(1638,8781650092015765151889),(1640,93393320049403090404974596),(1641,16980385940),(1645,127008693616775),(1646,1720444885033033759),(1647,9297978754048064987190),(1648,9298194926832661831741),(1650,1135007172259708951),(1651,1720444885033009183),(1652,1396151622304055327),(1653,886396201694690895436865437737),(1655,1396151622304178207),(1657,779210707002597512),(1663,314474552710815711071929016361),(1666,19647258416744840498020384),(1667,101165808427141),(1669,314473646274736963220765335593),(1670,126035128867289459990429732),(1673,1153060606787821713),(1674,2150175606465101724096830399414301),(1679,108202698242201285109932073),(1680,108202698242202934377373737),(1683,2072781),(1689,7674638256169058181253),(1691,7637744768020833730696),(1695,13023973324872827199510),(1700,8052809885670516157665752629059602),(1706,37480722203628425615786028),(1707,32038895664264827462058000),(1708,1139547607807819828),(1711,37782879934618826499858473),(1719,178126320082948),(1720,17114833101),(1721,13134568226422474448964),(1725,519972560299795235629690440237428496515116),(1726,96718751479049957876768785),(1730,1026940575633997924),(1735,14905541226988472623148),(1736,114859759342613973703311405),(1737,1540279455770157075),(1738,7637744768021773295756),(1739,314474552489441284032781615133),(1744,66527232196649),(1748,314473646274561299195126587417),(1749,138555176222774),(1750,139654687866934),(1753,693273021172060340957357342726),(1756,13288743047),(1757,126457663250583),(1759,1540282755512999955),(1763,13208332683068297371689),(1767,136354073288824),(1770,4219246330294658315468693994274948),(1772,1616826354777866278),(1773,4685896367176019271718),(1774,9298280511169976664088),(1778,106390084249003342296252433),(1787,2535541380471338592508879848054809),(1788,309514328670826706480123846678),(1790,37783433323410446352719904),(1791,114362498031749),(1792,37783433305411993647718429),(1794,255035295425001063863829135382),(1797,140754467790909),(1798,12987449133546267705376),(1799,1720444885033402462),(1801,170427993604115),(1802,2109588495873503591856173706559505),(1806,1720444885033271343),(1807,107599010100150317097787460),(1808,66527231811609),(1809,11437445232199360462895),(1812,1765480330611507246),(1813,7674638256168252850309),(1816,1117016417478754424),(1820,4219246330294658346999938901147780),(1822,15101100168),(1825,139652943683742),(1830,38388006895683748747452445),(1832,1787965339640979460),(1835,17114800312),(1839,4686035998006323896345),(1841,38388006873149807222194205),(1842,309514329740872988887919886358),(1851,140753327890608),(1854,4612122917624927748118),(1860,1802373),(1864,10330613560680525275153),(1865,14093884498192760315959),(1866,1013430876330262687),(1872,991257),(1873,8121016421),(1879,991329),(1890,7221171713721017722928102115713060),(1891,15101173908),(1897,28413003635619630860673044),(1898,66527366520920),(1899,106391228194838840603246623),(1901,13208337187768711503919),(1910,936844939492425863),(1918,131407076262084),(1920,11806208975238779346969),(1921,2576128490155799620174094440783916),(1929,11806479192864682352657),(1930,1396185707164516383),(1933,716158662683574417),(1935,1468229559052197894),(1938,77380550641284494938177735),(1940,8121024609),(1949,869283245211238424),(1951,314468810017930061361778638892),(1956,139104932864184),(1957,12986944728738331992096),(1960,16710942774),(1961,1139537159830421532),(1964,1720444885033402465),(1966,8486529194685113376822),(1976,2251609936497299083896645445173292),(1977,828750302635278483),(1980,11437445230550093045801),(1983,1010196854899879905402200621122),(1986,14905446623357811671084),(1989,72240992360238507778736264),(1993,38387896215218208723443743),(1996,98530332310453589293457414),(1998,38388006895667805358989329),(2000,14905446628856175190060),(2006,140751448440943),(2012,13134568225872583925796),(2013,14130777953351474946080),(2016,77380661429847974045417676),(2019,8301863596116719902868),(2023,13134550211474074664996),(2036,11843381705806428364832),(2045,9150409306713055330424),(2048,3984960646211910934569),(2049,9150301217023463555192),(2050,9408956494009484279928),(2053,9150598493085333971064),(2054,9445795929614452129967),(2055,9408956492908697215096),(2059,716156463525953590),(2063,16980582584),(2064,255044968012298237997077495830),(2065,21104030004188964766253804729301155886),(2079,38388006895682649437208631),(2081,10330573033780765990932),(2083,17614319690372888063741565640496234533),(2089,136351723798648),(2091,7084265880767993774144),(2095,633893310308972276956525748278),(2097,15503843494),(2110,7674633752569565028488),(2116,38386863053417298511839264),(2123,10330573020586693566471),(2125,28413003680664972916105236),(2126,4685909879623765975069),(2132,55616454474037644938477622),(2136,1029997548557217049954692292646),(2139,114362498097287),(2142,12618036868861502078983),(2150,124825465155388385865949206),(2151,9371981942711529709673),(2153,8486529178192438960152),(2159,38386973837467280977862678),(2160,4686035998006323879967),(2168,11806208974137992618001),(2176,1540300897656700950),(2183,96717644530288697423372305),(2187,127003793997848),(2191,11363649245956488470569),(2194,16980123805),(2195,136354945024120),(2202,124825391327876393631817759),(2203,93997782959210404992327709),(2214,7084369465202650300469),(2219,762648444786766013192722620457),(2228,31435871735614796516892697),(2231,633901768472689502878735704105),(2233,11806488200064071442464),(2237,5756068777312087449624),(2242,11806208965891655467037),(2247,1365185175439622160390),(2250,4686035980412996804633),(2251,127007485730952),(2254,8486529200182671515712),(2261,13960249479),(2262,1143996227424518168),(2263,69824894394399),(2266,1860056469454905375),(2268,12618036868861904756743),(2276,1445724207111176252),(2277,7261974179028521453763783190454304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2727956 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x280a037ce57096d 0x8403787491cae 0xc0008079081a 0x25f2001c04f02d6) (w 0x382010ca370086 0x13e2e28dff1b72 0x16543838bd7095d 0x13e28d804e80df)) (q (w 0x2664578ec511f1 0xe00087390005 0xaa05bc127017d 0x255c6cb8ad7043a) (w 0x1ea40898935016e 0xc3238aeb0002 0xee48c78bae8057 0x46bc50040bf8746))) (q (q (w 0x2dc4aa40cd930a 0x18445548d7a81af 0x284434a86e1106a 0xc32381811762) (w 0x39e14587510876 0x2ecc3a18c351115 0xf540738731074a 0x10ec00181810d32)) (q (w 0x3ee37c86fb0ea2 0x25cc84e84fb12a9 0x1db2080c0010e72 0x41e578843b0ea2) (w 0x49c54f87330ba5 0x314c47f8957114e 0x27bc3a880ff151a 0x1ce432381130056)))) (q (q (q (w 0x18c49a840b012e 0x403c800315d6 0x2fec05389688057 0x9141c0874f01da) (w 0x252453084b71b5a 0x6043248647006a 0xd6001802b0002 0x232053c0371279)) (q (w 0x249a076c0a71072 0x25044a4800f0222 0x40c088390f36 0x2dc4b3410d8006) (w 0x29a452e80cd001e 0xf4408689471bba 0xc076802b0302 0x1ce4499410f8002))) (q (q (w 0x1ce441c8a008223 0x4001810f0222 0x24043e580be821f 0x437c578814902a2) (w 0x25044a480a7001e 0x45e21d80030302 0xc042cd87190ae9 0x102c0838033012e)) (q (w 0x1cdc1e881170702 0xd4087802b0002 0x25cc70080d6820f 0x43843a883810e72) (w 0x43c0838dad0222 0xc000802b006a 0x31d2015c0010e6a 0x341471188b708f2))))) (q (q (q (q (w 0x44dc37283a322de 0x25a46d6823d0872 0x13ec14586c50d32 0x298425b8bfb14d2) (w 0x191c031894914ae 0x60439b86410c8a 0x16f201ac0010006 0x1e400189470f36)) (q (w 0x382c00f40d78002 0x44c032849f2002 0x403c854f00c6 0x1447a940658006) (w 0xf44000873714aa 0x18ec4af40518006 0x2fc2148cab0eea 0x2a1c599885912a2))) (q (q (w 0x2e2c29081491086 0xe8c25b831521be 0x1e6c01582b70006 0x18ec4bb40bf8002) (w 0x28943d2801f0992 0x8f48c241078d36 0x11e44b48ceb10b6 0x52c27d85671666)) (q (w 0x1b14083915722de 0x194028879b017e 0xac01a80d70002 0x259c78d8922817f) (w 0x437c007837d0272 0x2974066808d144a 0x19402880bf14d2 0x35c01a818107a2)))) (q (q (q (w 0x3c205fc0030056 0xd740818015007e 0x8f402690171222 0x40427d8955024a) (w 0x1ce450189fb01de 0x35c19980350302 0x405f80790056 0x405f8dab0006)) (q (w 0x24d467f8948806b 0xc0008737127e 0x2040388e50807f 0xb8c21986391aae) (w 0xa2c36290010646 0x28942758041003e 0x153c031849f056e 0xfc001818100a6))) (q (q (w 0x295a01fc00100f2 0x106000873712de 0x334445b88170045 0x1b1488f8bc51546) (w 0x33fc53084b70516 0xfc21d8041056e 0x1e419940238eba 0x1c639c80ee809b)) (q (w 0x1efc1d381531549 0x3ec6c780e70a42 0x10247078a750c96 0x191c870875107aa) (w 0x357c34c80030876 0x222c47d8dad0d8a 0x1c43628aa310b6 0x8c026843b1ea2)))))) (q (q (q (q (q (w 0xac0018001006a 0x10a015c0010e6a 0x33ba01ac7a704a6 0x874648408195be) (w 0x10446698b090206 0x43d380030c5a 0x1bdc0f38cae817f 0x27ac5ed843b0ea2)) (q (w 0x170424081bf017e 0x143c49a8949006e 0x1e4001856b0f4e 0x62406b40bf8002) (w 0xc2b589eb0122 0x422066c0bf0002 0x3fa073c00100f2 0xc0008063235e))) (q (q (w 0x1d4408e8b8a81df 0xadc21d83a3096e 0x3c605f875d0082 0x7c88f8081130d) (w 0x3bc020843b01e2 0x3343ae80e7006a 0xac2b58001017e 0x439a83d10006)) (q (w 0x2062878110803f 0x10ec66e8aa311f5 0x33439a8dac819b 0x25cc64d818913d6) (w 0x1c439c80350d8a 0x13404081111ea2 0xc015856b003e 0x1cdc04c401f8002)))) (q (q (q (w 0xae362828b0002 0x20600188c90001 0x16841de85c9208d 0x244c3e588d90b46) (w 0x23a4244848f1522 0x874127810311ea 0x6540c98b7b1c9a 0x2dc82b89570d7a)) (q (w 0x191c1c080530302 0x1a6441c8a150ea2 0x15cc2a78b45093e 0x1341d18737012e) (w 0xc040850f0062 0x109c00540538002 0xabc0f181d905fe 0x49c54f83dd0ba6))) (q (q (w 0x393448089571096 0x12f40a78491151a 0x1ce41d1805301fe 0x191c50a8097009a) (w 0x143c01888390702 0xc0318081168a 0xfc032400b8002 0x2c0408001009a)) (q (w 0x22fc2e6849e807f 0x211c59988af1036 0xadc07f8f151086 0x2d142a78333006a) (w 0x15ac00080630102 0x1cd40058003007e 0x19d43c0400b8002 0xfe3a8843b207e))))) (q (q (q (q (w 0x4440868481128e 0x7c0138647014e 0xc00089490016 0x24cc33780be80a7) (w 0x14c3d3874f07ea 0x13d2029c0030002 0x1c54491854d01aa 0x96c4c28ce50c1e)) (q (w 0x49c05b85d3043a 0x3c04b8967153e 0x20e40c080ed14ba 0x143c01886470702) (w 0x12041e880030002 0x7c240803f0016 0x143c01886470016 0xafc156400f8002))) (q (q (w 0x15d47ac859b0dee 0x2a44474859f1552 0x42a44aa823d16f6 0x25c870812512e6) (w 0x1ce40388a010d36 0xe0405d8647001e 0x14c28780311072 0x7c00180010e6e)) (q (w 0xa4663400f8016 0x23bc45884691f72 0x1d0c4368bc716f2 0x3d6453a847b1b1e) (w 0xa655183d511f6 0x10ec14586990d8a 0x191c06b80a70ea2 0x24fc005800f0302)))) (q (q (q (w 0x25244a080010e6e 0xf4408840318006 0x4018856b01ce 0x257a018c00f0006) (w 0x254401b808d09f6 0x206c45f88590b9a 0x211c5438b33115e 0x3c0288f791086)) (q (w 0x120400186470062 0xfe00f80bb0016 0xac48a85ab0895 0x4693879b0d8a) (w 0x344c1278e388057 0x24441b780930b8a 0xac42d8c5b09a6 0x349c8a68955047a))) (q (q (w 0x1e6c08084fb024a 0x3d4403887391402 0xc400784c5007e 0xc005801f0176) (w 0x23dc014402b8002 0x1c414586990d8a 0x1d44011843b1ea2 0x405d86470056)) (q (w 0x3c00f80030302 0x62404840238016 0xc011856b13d6 0x3c2014c0010062) (w 0x3c00f80410d56 0xa421d875d0046 0x3344b9401f8016 0x3d4403880350d8a))))))) (q (q (q (q (q (q (w 0x1ce4014801f1406 0xc00080230ad6 0xe018800b001e 0x2e29891ab0a55) (w 0x600087350005 0x2902001c46b14a9 0x11ac500400f88d6 0x8e31b844a803f)) (q (w 0x16ca014cea10001 0xe1463b402b8b72 0xd63a280008063 0xe7c0d68d3301c1) (w 0x3dfa01fc5c504aa 0x36fc0d040418c2e 0x19042e48753109e 0x4ec0064051950a))) (q (q (w 0x14e3178ec71d2a 0x18e12c87ad0085 0x245a029c24d00a5 0xdc62889b10c42) (w 0x382038c66100cb 0x23c71e8cdb0a26 0x465c5d0800c8103 0x8744818285012a)) (q (w 0x1dec4a080a5019e 0x251c39f89330b82 0x58a04cc029056a 0x47c02940a59e76) (w 0x29449a8099124e 0x24ec04082b503e2 0x288c88b40998052 0xad44a380991252)))) (q (q (q (w 0x2660008eaf0052 0xa404c873b1291 0x4014858c8133 0x440148099127e) (w 0x32008c0290002 0x1ab400a85250f6a 0xa604b890b15f2 0x26600880390022)) (q (w 0x65200ec7990039 0x29e008819101d6 0x2de5c681031751 0x14dc0378a290a55) (w 0x1704356879500ca 0x258405c8a57012e 0x11ac036841f12fe 0x264001843b0072))) (q (q (w 0x2da037c0110002 0x25fc27f82530c7a 0xc3a08a230902 0x27e426280110002) (w 0x19451484c0816f 0x14dc2b980b714ae 0x26423585c10d5a 0x4404b80390002)) (q (w 0x7452b406f80de 0x27e431e897f1446 0x3dc2c38017014e 0xc0378a0d04d6) (w 0x401c809908d6 0x475780038022 0x767578000802f 0x3612037c6af002d))))) (q (q (q (q (w 0x19435689b10cb2 0xe401a90cf0d86 0x44071806f003a 0x5e000846b002e) (w 0xe204cc5830e89 0x1fc053409f813e 0x64a03fc01109ba 0x173c5d440a7802a)) (q (w 0x243c129863d0d1e 0x15cc71e86ad0b82 0x288c01a8bf90d86 0xe400180970e82) (w 0x1bc00b80e3003a 0x1bc64480110002 0xe00880e30002 0x44001801d013d))) (q (q (w 0x4235806f0132 0x12cc19885028007 0x15cc42881930236 0x25c07183f307a2) (w 0x27e001801100de 0x27c0a68bf90069 0xe420f806d0d7a 0x38c03f821d003a)) (q (w 0xfcc00b800100de 0x29a00bc0110006 0x25c24b857310a2 0xc1f9806f002e) (w 0x1bc04c40038022 0xe000846b0006 0xf8c17e8b3105fd 0x1b635b8bfe802f)))) (q (q (q (w 0x1be5468e9312e9 0x38203fc0e31499 0x34dc314409980f6 0x27e054839903de) (w 0x3f02053c46b0001 0x29424f40a98f2a 0x2a403f85fd1446 0x242c2e080151d8e)) (q (w 0x234363802d1702 0x401a86c9014e 0x7401c816b0006 0x1cfc5c040158022) (w 0x4400a827f005a 0xc00080350d92 0x2512001c4f10003 0x13842d940119d5e))) (q (q (w 0x3104070807b0e16 0x4b444c80550c7a 0x560008a5b048e 0x3e1200eca730081) (w 0xb61ed83d70562 0xd62e48615010d 0x307202ac1210741 0x402a407b95fa)) (q (w 0x364c1738f9880ab 0x21a43db85cb1c26 0x1fe0a383d10012 0x26aa043c0010d45) (w 0x3e4539408d8c9a 0x1844020842f0ffa 0x12147c9808d0c2e 0x2272046c7510c9a)))))) (q (q (q (q (q (w 0x2a1c40340a58002 0x3b5c28a88a0814f 0x216439587b88153 0x8f422089b9099e) (w 0x4124870a816f 0x24844c68982817f 0x382066c2410456 0x1c8a044c07d0112)) (q (w 0xd8c1ad859d0d06 0x242c292906305aa 0xd9a067c7030b5e 0x41d040d58002) (w 0x38e00083c881af 0xfaa073c0010b1d 0x41e640eb8002 0x3be00083ce81db))) (q (q (w 0x482078c00110a9 0x41e040f78002 0x3ee000813481f3 0xbaa07fc001065d) (w 0x458841018002 0x4260008b88820f 0x1502086c0011041 0x4231410f8002)) (q (w 0x45e00084648227 0x14f208cc00108a5 0x42ec411b8002 0x47e0008668823b) (w 0x1de2090c0010e19 0x444a41238002 0x4c600088c68257 0x21aa002c0010009)))) (q (q (q (w 0x464041338002 0x4ee000887c826b 0x287209ec00113c1 0x453841438002) (w 0x5260008898828b 0x2b1a0a5c0011329 0x46ac41518002 0x2ae00080aa82a7)) (q (w 0x227a0aac0011135 0x446841578002 0x58e0008b0a82bb 0x46b20b6c00111bd) (w 0x45d6416f8002 0x5fe000856c82ef 0xcb20c1c0011629 0x447141858002))) (q (q (w 0x62600083ac830f 0xf920c5c00108b5 0x43a5418d8002 0x67e00081dc832b) (w 0x1da0d0c00113ad 0x448d40778002 0x69e00084668347 0xfa20d4c0011779)) (q (w 0x41e341ab8002 0x6c600082d8835b 0x1162096c0010259 0x40b341b38002) (w 0x6d6000840082cf 0x11c20dbc00103e9 0x40b441b98002 0x6f600083fa82d3))))) (q (q (q (q (w 0xa720e2c00107f1 0x400c41c78002 0x72600083e68033 0xa5a0e5c00107bd) (w 0x414d41d18002 0x75600085d483a7 0x15220ecc0010a09 0x42c541db8002)) (q (w 0x78600083d283bb 0x5ca0f3c001066d 0x43b741738002 0x7b6000829283d7) (w 0x17fa0f9c0010da9 0x42f541f58002 0x6000812e83f3 0x49c0c7819b0131))) (q (q (w 0x49e5108ce68133 0x341c31e8f7301c1 0x7140b3412f937a 0x7f64f58a648337) (w 0x273c3958dd90db5 0x80e129812e8403 0x2365ec861b0119 0x2c40e385130079)) (q (w 0x5cc123824f0c7a 0x25c356812f0326 0x4d4070403d825a 0x3ec07040b18306) (w 0x71c06b412f81ee 0x464058420981f6 0xf8c105c2c30592 0x79e0e481e71152)))) (q (q (q (w 0x37c06d80690179 0x134406c817c80d3 0x34fc42c87e90cfe 0x2f61218481180a) (w 0x71407881b301c5 0x36e0e285ac81b3 0x3fc1cd87a303b5 0x71e0e380ee841b)) (q (w 0x6160c1818501c2 0x129c40981d10b6d 0x38407d81c6841f 0xb3406d40fb8306) (w 0x83c10640db8106 0x3520c1c1c50736 0x714106881303a2 0x183c62641c781fe))) (q (q (w 0x1c8c1b086f702da 0x71404a85c505fe 0x83423b87a30736 0x249c625893283a3) (w 0x214a107c9350312 0x24ec48c816100ea 0x58437b8ccc82c3 0x120451b86c50402)) (q (w 0x307a100c037056e 0x6f40084211856e 0x85629380e08427 0x9cc07d839d11c9) (w 0x5cc0cb85ab036e 0x25c35680230c4e 0x84c0d3812d0202 0x11ac4a28213007a)))))))) (q (q (q (q (q (q (q (w 0x3c9400642138312 0x1ab46e78537042f 0x4b41608037012e 0x86462589648433) (w 0x25c16381328433 0x3abc10c8a128443 0x443bd875d0f5e 0x160441842198426)) (q (w 0x19fc1bf8f4b2202 0xc841a78d3f1542 0x12041218317017a 0x296450989811172) (w 0x51c1e880090c8e 0x2f610c809d0bee 0x4cc161838709f1 0xdc0de89f70433))) (q (q (w 0x8962f88ed48447 0x8944af82231279 0x1d442f886471c02 0x8844fc4223806e) (w 0x6f427c4221837a 0x882112c2c3070e 0x258210cc1bd0432 0x864110c9550e7e)) (q (w 0x1d442f886471c02 0x86488b893e8433 0x21440e542198446 0x24d44f781f3012e) (w 0x51429942198432 0x4cc0b1842307c6 0x44c01782250636 0x6f409681f303b2)))) (q (q (q (w 0x84c10c89ff128a 0x1c5c17f402f817a 0x5b407d87770106 0x1dac07d41638232) (w 0xbfc38f87230106 0xf8c0b1838706d2 0x72410541f38392 0x167c30781f28417)) (q (w 0x11dc0a088e102e2 0x2740f383e31306 0x82c0e48a130486 0xbfc0bb808e83cf) (w 0x183c0b1c163070e 0x79c51388a10cf6 0x284c121809d0c8e 0x27fc10581c90412))) (q (q (w 0x27405e874714ca 0x2743a341e7805e 0x1072105c02f03e7 0x3c407184291846) (w 0x90c70089650392 0x1d441058a1313fe 0x2f4017809d03ce 0x6e480f402f8c8e)) (q (w 0x295205ec02f0312 0x407c0f3ca150da2 0xbc0dc8737017a 0x6e480f8daa817b) (w 0x86a05ec02f017a 0xe1c31482a10b56 0x3c4099813d0226 0x5fc4934133806e))))) (q (q (q (q (w 0xf146dd413d8c36 0x4b408081430aea 0x2eec4934143806e 0x50c3e78e0c8417) (w 0x2a3c453820b007a 0x191c57888fb11fe 0x1d74099813d0e6e 0x2aac037413d8372)) (q (w 0x24d4096803d03d6 0xbc3a881b9027a 0x1be4781406f817a 0x107423681710892) (w 0x255c73e8a950c36 0x243a886471812 0x282c507814707a2 0x4ca09ec0371cbe))) (q (q (w 0x283409e81338372 0x1cdc037809d1cbe 0x1be05e875d005e 0x5fc1518cbf12e5) (w 0x1ce40268111007a 0x4cc5a0403d8372 0x1d44323875d0e72 0xbc01e809d0666)) (q (w 0x302a017c06f017a 0xf6c5c585e3134e 0x19f201ec2b70902 0x259430c855b047a) (w 0x35cc14380031aaa 0x248406185071f9e 0x347c6be8b530a36 0x22fc45388591202)))) (q (q (q (w 0x211c4248a871096 0x42c437c88af007a 0xadc34c86c50422 0x12042358a490c8e) (w 0xc2c154404d806e 0x42dc0db82d501da 0x8c83185250b56 0x1be01b85d30256)) (q (w 0x294a05ec6f10551 0x41c02680c380de 0x22aa026c3d108d6 0x2edc33d872b17da) (w 0x1bec37c843d1a2a 0x1b141088ddb2112 0x30c11e8481056e 0x292452c800312ca))) (q (q (w 0x191c026803707a2 0x61a026c46b020e 0x61c08982a916de 0x41c02689ff0356) (w 0x6242358a13128a 0x13601b802f0302 0x3d2c0658d4910f5 0x1d1c53240c38486)) (q (w 0x10f45fa89ae8197 0x446121864706ee 0x50e241847b1045 0x5c63ac842d0f01) (w 0x1fb44538b530185 0x21744308fe91552 0x5c4411917310b2 0x4441218647181a)))))) (q (q (q (q (q (w 0x191c20781110286 0x2592061ca591456 0x32c23580c30006 0x11ac50a40c3813a) (w 0x13406181119426 0x418c529404d805e 0x4e41ed82af056e 0x96c049884b031e)) (q (w 0x2bc424089211202 0x3a22061c6471f3a 0x44c1548b9503c6 0x27fc0d581d9030e) (w 0xb043cf800d0186 0x72a061c037020e 0x40fc4c189ff02b6 0x259430d8441197e))) (q (q (w 0x30e2f889450186 0x4e44c18c410131 0x24844f391af04b6 0x25140838f9d0902) (w 0x1d443238e0112ca 0x107401d8c988133 0x61c08982a30552 0x2644ff80190356)) (q (w 0x30c3a38945020e 0x29bc6d0403b806e 0xbc01d8a0b1426 0x1a9201dc037009a) (w 0x179c039872d1b66 0x19fc2be82830f6e 0x3b441190971b7e 0x22bc3e488a71626)))) (q (q (q (w 0x10a4217875f0fe6 0x23ec47e88ff0c22 0x29d43be87811202 0x90c6fe8647152a) (w 0x14445040738ea2 0x191c64187430cf6 0x28ac7ac804900a3 0x27fc1218dfd152a)) (q (w 0x191c5248e011cbe 0x294a024c0370ea2 0x472c49080e105a6 0x1ef402085a10036) (w 0x425c6df867b0cfe 0x1fcc3e488bd114e 0x12448088fd11fe 0x260c41487fb187a))) (q (q (w 0x1cc242847b1b1e 0x90c6fe8a591456 0x25940788e5f13fe 0x1d443238a491c02) (w 0x3eec70e401b806e 0x90c3a3801b0093 0x284a00dc09d0c8e 0x27400d8a0b1b42)) (q (w 0xdc026802f0076 0xee0d8874e8037 0x1ce493804d8f36 0xaa204cc1130551) (w 0x4ac21480ed17fa 0x24fc3cd82b72112 0x13401b87370ef6 0x191c0018073047a))))) (q (q (q (q (w 0x3e42378774809b 0x4bc3cd901f00e7 0x134084901e8187 0x6c01781890186) (w 0x183c3cd89da809b 0x51c5f981e7062e 0x2f407641438e6e 0x8c2d581b70ee6)) (q (w 0x2f601b812b0ba6 0x407c05e8073025d 0x1ce40a18a010f36 0x13600d802f009a) (w 0x6c02681531429 0x1ce0d880e2809b 0x24fc34c86c50079 0xaa201ec037127a))) (q (q (w 0x52c03983390256 0xf4039c037025a 0x1cdc57889011096 0x1ce40398932807b) (w 0x31040278d1e8287 0x2c8c34c86c501e2 0x24f449f820f1206 0x4e41e8873700e6)) (q (w 0x23f44f388bd006e 0x3e745788481007a 0x6c01786470286 0x1e0201ec04d0eba) (w 0x763a8877d003a 0x1fec020805115b1 0x7423d8d8f1052 0x37f4006857b011a)))) (q (q (q (w 0x3c45be82c1152a 0x27dc4fd89f90386 0x397c3a880091682 0xdc32382430092) (w 0xf404e87370e72 0x76026801b005e 0x340bd85ab11e1 0xb043f48815010e)) (q (w 0x146c0e180f116fa 0x4f408a872f1726 0x27bc0a39169056e 0x1a6450287510e72) (w 0x282c39b8a0d0d8a 0x27401b8073126a 0x13400e8073126a 0x251200dc01b005e))) (q (q (w 0x744138401d8b22 0x5a432381830316 0x74c532402f838a 0x36c384802e807b) (w 0x71c07d82f304e2 0xf407f87a30316 0x2740e280d90736 0x2992017c169003a)) (q (w 0x42c09b403d8a5a 0x51c6068c491da6 0x4548b488a1046e 0x259452986c5056e) (w 0x11ac8928a591492 0x740a38647007a 0x248201ec03702d2 0x3fc235898310ce))))))) (q (q (q (q (q (q (w 0x32b43f48e910196 0x191c0a391af007a 0x27fa01ec169003a 0x173c17a401f803e) (w 0x48405882710046 0x62c0cf81a10236 0x68c53280ff0f46 0xf400f80e7031a)) (q (w 0x5a400e809d005e 0x2548bd402f8036 0x10a4086841d058e 0x3ca486980db030a) (w 0x71406c89270c36 0x251401b85f102d2 0x11247b8403d82d2 0x1df456c89ed082e))) (q (q (w 0x186c6248e65152a 0x1263a88647046e 0x292402480d912c9 0x2740a38ea114b2) (w 0xbc1e88009007a 0x7e201ec0370036 0x5a42628945031a 0x10a406d80fa809b)) (q (w 0x186c794841d1eba 0x7140c68955046e 0x3ea028c03701b2 0x125c11b861b14a2) (w 0x36402889ff12ca 0x13404e81c5009a 0xf6017801b007a 0x13144a2876103e9)))) (q (q (q (w 0xdc01e801b02d2 0x10741958a9280a3 0x1d443238a951cfa 0x1fa2043c3d10012) (w 0x24845298e91022a 0x30c44a5803f015a 0x3c40d9824b028e 0x30cc05182a8811b)) (q (w 0xfc0638d95032a 0x21c1208921073e 0x23430786290af6 0x191c4f3875d1b9e) (w 0x260c0d9824b12a6 0x1244b280f1235e 0x240a38a591492 0x274750803707a2))) (q (q (w 0xf4017801b00a2 0xf40f9804c807b 0x11241ab403f8036 0x2b643be8141082e) (w 0x8dc30d8049083a 0x29244ff81a312ca 0x27401f8a2b14b2 0xbc3a8803d009a)) (q (w 0xdc00d84c50c8e 0x292a00dc01b00f2 0xbe01b8a4908d6 0x45a40b080f7009d) (w 0x6e436282b7017a 0x15ac51b84810122 0xe439b8a39004e 0x29040078a3f0f36))))) (q (q (q (q (w 0x24201ec0370036 0x28fc01e89f5035a 0x28fc56d801b001e 0x16a007c01b001e) (w 0x1b41ed403d8036 0x9c5438aa91856 0x120400d856b028e 0x10a408180e2807f)) (q (w 0x51c01384cf02f2 0x6c50484810ad6 0x12409987d48093 0x21643ae80390372) (w 0x1cdc51c803f0fd2 0x3c3a8801b1412 0x19c3ea817c8093 0x146c100853703aa))) (q (q (w 0x1b140b091690b8a 0xfc3f48049056e 0x12048d7863f12f6 0x15ac51b89fd028e) (w 0x3c3a880270072 0x6c39b8a391412 0xf451f8689006e 0x1874811400f8036)) (q (w 0x6e00d8060804f 0x51c60b8a6b00fd 0x3c03c801a8073 0x1dd407c8cd2801f) (w 0xbc7a4801b8c5a 0xdc0078a4b0f42 0x65c045863c805f 0x25f4129803d8322)))) (q (q (q (w 0x7044af84410172 0x4b400781f5037a 0x361201fc037127a 0x4b403b85d3019e) (w 0x6bc52280370352 0x3c01f893d07a2 0x25f201fc037005e 0x6ac1518fc7029a)) (q (w 0xbc01f89f70032 0x3c49e812d03ea 0x3c4029403f806e 0xfe750803e8093) (w 0x3c3d3803b1279 0x6e43a7403b806e 0x216460a895e809b 0x845438013043a))) (q (q (w 0xadc09383db12fa 0x3c3d3866f009a 0x51c2408737148a 0xfc52480370076) (w 0x27da009c037005e 0xfc52480130e72 0x1e45054013806e 0xdc01f8a490026)) (q (w 0x3ac26181da8027 0xbe0978cd28043 0x35201dc5250019 0x54c509403f8552) (w 0x1b8c1a98278809b 0x36a43c0861d0c2a 0x235a027cbdd00f6 0x2efc027405181ce)))))) (q (q (q (q (q (w 0x87c3a88441164e 0x2be2027c491027e 0x16ec831852505de 0x1d14869808102ee) (w 0x14e01b800f037a 0xf6129812d0079 0x17042ba80770075 0xee01b81a917f2)) (q (w 0xec8da88e903d5 0x11ac09681890ea2 0x110405c405b801e 0xec0c4822100c3) (w 0x16c00781dd08d6 0x1c7a01dc00f0406 0xa84381906305d2 0x5dc02a81130b76))) (q (q (w 0x1d742e0808101ee 0x16e01b859121a6 0x5a401d80292339 0x14c3a286c300b6) (w 0xa601b8013001e 0x62201dc62d0201 0x25944c1803b00c2 0x6f400781c1007a)) (q (w 0xa44a281691426 0x3e2a01ecea10053 0x20c805826f0686 0x2c2473b8723000e) (w 0x1704693802f03ae 0x18b40b68151070e 0x2592029c1c50f42 0x3c4c1804f014a)))) (q (q (q (w 0x16e5158a590026 0x30b45ee80270f01 0x25941168441177e 0x1d442408a2b14b2) (w 0x110465e40278026 0x2044b2822d02ee 0x294c0b5800f0092 0x110437d8da880c3)) (q (w 0x3c0248965004e 0x1843a8814702d6 0x14c532805b80b6 0x714509800f02d6) (w 0xa401e81c913fe 0xbc162816280c3 0x1b631687a102da 0x1ee007866f03fa))) (q (q (w 0xa401e806100b6 0x38c078896480b7 0x51203fc4290882 0x38408985d30fc2) (w 0x20610480fb025e 0x2041648083002d 0x1fc0dd89831ff6 0x1d7402d89ff0412)) (q (w 0xf4030807b098a 0x390c56940178052 0x170439282a10dea 0xa601b800f0ef6) (w 0x1d743bd83d10042 0x66c1cd87ad00f6 0x3ac07d4021801e 0x66c3d684970052))))) (q (q (q (q (w 0x844ff839b001e 0x1ec3ae80171426 0x2a0c00bc03d00c2 0x14247e740218026) (w 0x21bc3de828d05c6 0x80a014c829104e 0xcec154403d8356 0x3c40f7800101da)) (q (w 0x39c0b34001806e 0x18601d800e80b7 0x364401688730bf1 0x240442c88e91096) (w 0x33748da91af029e 0x12043a8800f0cde 0xdbc36e8920805b 0x183c2208e6301ca))) (q (q (w 0x174c805800d12ca 0x5a450980770092 0x94c0d4812d0ea2 0x29640168983001e) (w 0x284c00b80610312 0x27fc010894502d2 0x2e44b2402d8042 0xf40e0807f1306)) (q (w 0x6ac0b48a13001e 0x25140308189005a 0x2cc776402d8042 0x2c24744900b04de) (w 0x1704693802f03ae 0x18b40b68a3102a2 0x3194070403d8f42 0x26242e38a53028a)))) (q (q (q (w 0x24844b282b70332 0x13c093860906de 0x59432a919516d2 0x2964009898308e6) (w 0x1d4424081471456 0x131400b803d14ca 0x3c016816b13fe 0xdc4360404f8042)) (q (w 0x124240822d004e 0x131401e8a65009e 0x51c0b58017001e 0x9e016802113fe) (w 0x84013845d1425 0x3a2401f404f801e 0xdc1cb84e509d2 0x174c0818226807f))) (q (q (w 0x1bdc3c389010fe6 0xb40a3803f0e46 0x3cc53287510f5a 0x5c4ff84910caa) (w 0x13c13689210b82 0x9c509800f1306 0xdc5ed404f8042 0x294c210890080c3)) (q (w 0x18437b87030f0e 0xb4027862b1c62 0x3cc53287510f5a 0x5c4ff84910caa) (w 0x284c00789830b82 0x284c0318021004e 0x9e0078021004e 0x10a449082630001))))))))) (q (q (q (q (q (q (q (w 0x18bc53281bb16d2 0x302000c00f0006 0x9bc1c680b30112 0x5b45188177000e) (w 0x18b4693802f0d2e 0x6ea001c5c10f42 0x25940018a650882 0x260c0b5800f0002)) (q (w 0x26406b40019426 0x3eb43c34003806e 0x40c11387e91552 0x1954744803f0006) (w 0x29943a880e70282 0x43c136892101e6 0x9c00b80010f5a 0xb42e080211306))) (q (q (w 0x2d6c8064007801e 0xbe01b810d09ca 0xe5c19e8ca9044d 0x48c09a82a90206) (w 0x18ac718802f023e 0x39c0a08655000e 0x24840798a650ea2 0x43d6810f04da)) (q (w 0x844c18027002e 0xdc007802d0b82 0x1aec27e8ac0800f 0xdb46b986f70dc2) (w 0x2d3c2e880590a0e 0xf8c19288af006a 0x1a6436287eb0fd2 0x4345298227059e)))) (q (q (q (w 0xc277873f0206 0x5dc744803f01c2 0x43c073814114b2 0x13bc1cb82a8806b) (w 0x38c4017811f026a 0x11dc24580350c56 0x39c00985c1000e 0x9b449080f314ca)) (q (w 0x1444b287ad021e 0x3c01380170002 0xdc0108983005a 0x349c80581d68003) (w 0x37c0e68174800f 0x24842d2807506fa 0x1fb43ee8257110a 0x217442f868f1056))) (q (q (w 0x193c2f086e10c1e 0x2e44267863f0ca6 0x3c337878117ba 0x4c3a88a2b14b2) (w 0x162406e40358882 0x14fc79f877f0b02 0x1f743b286150c3a 0x216c42f8aa9151e)) (q (w 0x1d41be86fd10b2 0xfe41484410ea2 0x38aa027c1bf0b25 0x23d47fd886301fa) (w 0x38c45e380c70d16 0x248412b804f0c1e 0x11dc241847b007e 0x11046fe8035007f))))) (q (q (q (q (w 0x25940038a650ea2 0x5c00985c10092 0x640168a2b14b2 0x3c000805b1426) (w 0x21ea01ac0270042 0x1b8442e89910786 0x2e4426786530c9e 0x4c3a8878117ba)) (q (w 0x11046fe803f0882 0x1c4b28a650ea2 0x5c00985c10092 0x640168a2b14b2) (w 0x3c000805b1426 0x601a80270042 0x1e5fb8b972309 0x5e00785b10001))) (q (q (w 0x342a00cc0c319a5 0x945ed87510dee 0x24fc36281bf0032 0x326c2e080730212) (w 0x43d387370026 0x6601b8017001e 0x5c00080731191 0x218c78040198032)) (q (w 0x291c480896119c2 0x43c2010c48117fe 0x183c4888bc71596 0x25cc021905f04ae) (w 0x1bdc0108cdf0376 0x6c0128bdb0ea2 0x326c2e080a5037e 0x5c3d387370026)))) (q (q (q (w 0xdc00780010032 0x3cfc85e80288043 0x1b8424784890e62 0x35cc1ed83d9050e) (w 0x22b442587c31f9e 0x141c46188c1102a 0x1bdc77e866b014e 0x51c5ed87511726)) (q (w 0x9434c86c5056e 0x13450689ef037e 0x4c2e080790a8e 0x5c3d387410e6e) (w 0x401080190012 0x439c8037001e 0x3e10b85748003 0x4b404b8cc90201))) (q (q (w 0x17040d48077001e 0x5a44a2400f806e 0x6f44a240139426 0x142c00540178372) (w 0x3abc0078a368017 0x292401b81bd08d6 0x25c54f4019806e 0x6449e4021837a)) (q (w 0xdc5248ea1006e 0x9e24c81008033 0x65c139839d04fa 0xec0d3878d012e) (w 0x11ac0de810714ce 0x40c484c5003a 0xd60648dd4805b 0x299c0ab8d71201d)))))) (q (q (q (q (q (w 0x4ac801403b8002 0x41c0de80970326 0x6f4083803a807f 0x624016801d08d6) (w 0x343318154805b 0x1e3408e86650046 0x3a8c00c40239ae2 0x426c42c81ce8077)) (q (w 0x17cc3248559147a 0x14c036404388fe 0x260c4b28043147e 0x5ac3c6802302a2) (w 0x12024c00114ce 0x426c3f480f514d6 0x51c3248043147a 0x2992002c5f30486))) (q (q (w 0xb401d89ff0092 0x10e23e910e805b 0x1c94069857901d1 0x2544ac839d0ae2) (w 0x12601b85c104de 0x13622082431bed 0x8408081e301c5 0x15aa010c0f1037a)) (q (w 0x147404d404f801e 0x844a240518c8a 0x17c29540218076 0x17141e282ff0aea) (w 0x9cc0c98101073a 0x5c04b812d032e 0x13143378945007e 0xb4010875d0d5e)))) (q (q (q (w 0x5c3ae804f0076 0x5e016803b128a 0x3847638a2900c9 0x861fe8bdf01e2) (w 0x124802850b2355 0x1e542e0806507fe 0x1d745338021098a 0x274038803f8002)) (q (w 0x5ac533802d0eba 0x126000803b002e 0x46e4027c89119d1 0x14e0028649057a) (w 0x228c45281ed1a19 0x20343708de50b46 0x29cc17b8b130082 0x16623e8243087e))) (q (q (w 0x16e32285a12041 0x216c60c850917e1 0x1b8c789837b10ca 0x1640f48b1310f6) (w 0x1a9202cc47d0486 0x22bc0f680690ac2 0x22ac45188a50fbe 0x20343708de50b46)) (q (w 0xbdc58980410fb2 0x10fc2638a731f42 0x1a9202fc47d0486 0x14243388069064e) (w 0x306486688af0fba 0x219442c885b10be 0x1f6c3718f1306f6 0x185c0208b1310f6))))) (q (q (q (q (w 0x16c367847d0d32 0x3c4a020c1470486 0x77c58986e32392 0x16c02c805f0082) (w 0x51c34c86cf08fa 0xc40ae40418486 0x2f44124802b0722 0x260c52d80411242)) (q (w 0x90c73e8bbf00a6 0x640048021147e 0x299c52c802d0eba 0xec4ff8017028e) (w 0x28fa010c0010092 0x5ac4c1804d007e 0x20943718bca8057 0xc630d8441015e))) (q (q (w 0x134c352831f16c1 0x23d447788631162 0x1b845e587690aae 0x11f430d84410062) (w 0x39f45df80411bf2 0xfe0a3869900a2 0x7c401f8071147d 0x844b2822d0056)) (q (w 0xb43ae80190012 0x5c0b58a6714b2 0x4024803b13fe 0x439e8948802f) (w 0x6425481868033 0x414c75080170002 0x35a00bc001002e 0x25240de803302de)))) (q (q (q (w 0x15aa00ccea10002 0x1cec49f40219d5e 0x11ac007402b802e 0x640158021037a) (w 0x4893400f9d42 0x3e00b800f14a6 0x11c022804f16c9 0x1451e87e9181e)) (q (w 0x52a002c5f30c92 0x252400780010066 0x3c0dc8e570002 0x3541628118802f) (w 0x1cdc047812905fa 0x3c53481b900aa 0x13401f40198002 0x290c04e89690faa))) (q (q (w 0x5ac0048c9b0266 0x280c39b8a5714c2 0xcc00c875d002e 0x400781b9149a) (w 0x3c0dc8e57006e 0x464d8a42802f 0x5c39c800e8033 0x23c0e2815e801f)) (q (w 0x285c01981c500aa 0x16a200bc001001e 0x3ec0ed808302e6 0xe6c3cb81c503c2) (w 0x20c0b987fe8043 0xe6c0f080fb03b6 0x3abc50981c50f2e 0x832015c017001e))))))) (q (q (q (q (q (q (w 0x23c5d0402d8276 0x1964342800d02ee 0x1e5403283ff0cba 0xac010800f1412) (w 0x2a010c01708d6 0x1942e090050cba 0x5c0078a13005a 0x5c0108a3f0e76)) (q (w 0x395c50b400b8056 0x4007800b0372 0x3c03c800a801f 0x1cc3a38a668017) (w 0x44a48a430176 0x1e340a8400f8016 0x16ac0928dd4802f 0x2d4049846b004e))) (q (q (w 0xdf4404892103f6 0x1924702884906de 0x260c23f8ce9029e 0x4740118d71047a) (w 0x11ac00e811112ca 0x6242b580ab056e 0x1ba010c0010016 0x11ac00e8a53025a)) (q (w 0x3c0c480170042 0x3c39a801f0016 0xdc7578a48802f 0xf6c76d8158803b) (w 0x7e0058001056e 0x384c146806b0f79 0x205442582e105ca 0x1bfc33580a71186)))) (q (q (q (w 0x1f447d0881f119a 0x2efc23e85d30c1e 0xadc36280f118c6 0x4005837d14b2) (w 0x260c12380a08043 0x9e0788139029e 0xd2010c2450041 0xaa40da831b1262)) (q (w 0x54679818f198a 0x84490825b0126 0x373c006857b004e 0x3abc00982c10f3e) (w 0x2c00e80f10302 0x1d840054015806e 0x5600e80151822 0x7400a87611289))) (q (q (w 0x12c31e40158016 0xac405b402186ba 0x1ec2013c00b08fa 0x1d943a98b130c8a) (w 0x2a3c45386e1086a 0xdf442d88610fc6 0x8f43e884410dfa 0x37e2015c00b0c36)) (q (w 0xb611e847f029e 0x248401680211305 0x4c4b280270056 0x6040968eaf14b2) (w 0x54008856b003a 0x462b5800f002e 0x27fa009c1b300ad 0x1cd42b580111d5e))))) (q (q (q (q (w 0x3e007873d001e 0x25240398a8314cd 0xdc0058001149a 0x3466989b08023) (w 0x3c09681a900ee 0x13da007c0370022 0x251200ac6f708ee 0x3c49e87351506)) (q (w 0x3e01b800b0022 0x36540bb81e50329 0x2df40d2800d0112 0x24c412485c50582) (w 0x2932008c0f1036a 0x405d80179b42 0x249200ec0370016 0x14dc00880670ade))) (q (q (w 0x3428d89870b56 0xadc8b48243000a 0x285c1608b7d0d8a 0x299c39b807914ae) (w 0x293451980f1003a 0x3c0a380bb0066 0x3601b80010016 0xdc00080170015)) (q (w 0x2c1be8e148023 0x207c71480a6802f 0x1c3f4847d08f2 0x14dc033817d1512) (w 0x147400b89250b8a 0x1b1415b91690a36 0x1cdc03c8a57142e 0x25a411b801114ce)))) (q (q (q (w 0x29840078147001a 0x2c00080bb149a 0x1ce45334007806e 0x40038a03003a) (w 0x2c7108a4c800f 0xa2006c0370002 0xea423e836f0d4e 0x384c1ec83db0e4a)) (q (w 0x212c14386df0dc2 0x20544568fcf0d3e 0x19ac05385071186 0x945ed86f71dfa) (w 0x1a6415b801b037e 0x1e9c52b8a170d8a 0x299c39b80790032 0x3c5018147001a))) (q (q (w 0x17045268a3314c2 0xdc00580071486 0x6b400c40118002 0x1c008800d14ce) (w 0x432003c001001e 0x364c6825520fa 0x2fa008cea1001d 0x3a440be892100ce)) (q (w 0x2c4a00bc00b028e 0x37940218f13010a 0x51c1218e7d177e 0x1fcc45587f110c2) (w 0x92469980028033 0x5c00c89210292 0x29640788a5b1b9e 0x1cd40118a650486)))))) (q (q (q (q (q (w 0x2a1401c40038016 0x23d4474884b0fe6 0x191401886e10ed2 0x1f44732802b1046) (w 0x259430d80270882 0x29945df8e7d0006 0xbec00289830046 0x240b584c50486)) (q (w 0x51c39a8a4914b2 0xdc005800f000e 0xe7c04f87828007 0x5f4490806704c2) (w 0x33407881471d22 0x3042002c00b0366 0x143f48017a26a 0x6cc009805d1306))) (q (q (w 0x2a2002c00b0e6a 0x183c5298983056e 0x2994098873b0046 0x342009c00b1426) (w 0x44d44564019806e 0xa1c00c8a531f72 0x29243ae831d0dc6 0x387a00cc0370016)) (q (w 0x35bc2be85a70d8a 0x17a433c872d1e3e 0x22bc3e188a716ca 0x641d588431092) (w 0x3c0a38a590c92 0x29244438921073e 0x260a00cc0370016 0x4c30d8019001a)))) (q (q (q (w 0x35243e0886f10ea 0x248408280670b8a 0x425c535817902fa 0x8dc0a3816b1d22) (w 0x1cd4509800512ca 0x36005800f000e 0x8c3078ed71305 0x192400b40138262)) (q (w 0x1b8c3a640178016 0x1b1434c801f1966 0x299400b873b14a6 0x2a1c5a788ab0026) (w 0x1fac3f487f3115e 0xc5098005001a 0x3c004816b028e 0x1c39a8a4914b2))) (q (q (w 0x1cd44ff80370016 0x44007809d000e 0xe00380110d52 0xe001873d000d) (w 0x7dc466819d103d 0x19ac6e385df0dfe 0x212445f88091a42 0x294c3628c07108e)) (q (w 0xdbc1bb83710692 0x11fc0a38a4914b2 0x601b800b0002 0x21645438c071821) (w 0x260c23f80010996 0x11043ca83ff043a 0x5ac262803d14ca 0x6005873512ca))))) (q (q (q (w 0x16740a2812b0429 0x1c1c102820703fe 0x19846288e310b2a 0x163ca83ff0e6a) (w 0x314471881170b29 0x2639a8ec7200a 0x1f43f48cdb1531 0x24081812f2086)) (q (w 0x260c137800108fe 0x3a844ff803d000a 0x1cd41ff82fb014a 0x1c007816b0f2a) (w 0x600584c50006 0x136c390833d01dd 0x1c1c01787ff09b2 0x40146288e310b2a))) (q (q (w 0xffc2e087351d8e 0x5460340058f2a 0x89c3f48a87014e 0x1b1415b80050206) (w 0x1cec1368a531242 0x31450981470eba 0x3a844ff8a491592 0x43ca873507fe)) (w 0xc3378007001e 0x1c39e80370016 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h28 h36 h42 h43 h56 h58 h59 h64 h100 h106 h108 h116 h120 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2727956 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3454,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z754,Z4063,Z754,Z754⟩,Z1435,(R u37 Z2284 37)⟩,⟨⟨(R u100 Z176 100),Z3670,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 (R u65 Z868 65) 85),Z1560,(R Z2461 u64 64)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3886,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R Z1041 u116 116),(R u37 (R u1 Z1678 1) 37),(R u120 Z2837 120)⟩,⟨⟨Z593,Z3976,Z593,Z593⟩,(R Z1206 u56 56),(R u37 Z1961 37),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z779,Z4089,Z779,Z779⟩,(R u85 Z1475 85),(R u106 Z2356 106)⟩,⟨⟨(R Z270 u5 5),Z3758,(R Z270 u5 5),(R Z270 u5 5)⟩,Z925,Z1584,(R Z2563 u58 58)⟩,⟨⟨(R u106 Z495 106),Z3915,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u21 Z1078 21),(R u43 Z1785 43),(R u120 Z2909 120)⟩,⟨⟨(R Z639 u5 5),Z4000,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1229,Z2020,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z795,Z4139,Z795,Z795⟩,Z1516,(R u43 Z2383 43)⟩,⟨⟨Z332,Z3791,Z332,Z332⟩,Z959,Z1604,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u43 Z519 43),Z3934,(R u43 Z519 43),(R u43 Z519 43)⟩,(R u85 Z1111 85),(R u101 Z1889 101),Z3052⟩,⟨⟨(R Z670 u69 69),Z4019,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1326,(R u120 (R u100 Z2054 100) 120),Z3327⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z817,Z4160,Z817,Z817⟩,Z1542,Z2418⟩,⟨⟨Z396,Z3854,Z396,Z396⟩,(R Z1011 u28 28),Z1644,Z2770⟩,⟨⟨Z555,Z3954,Z555,Z555⟩,(R u85 Z1166 85),(R u37 Z1912 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z709,Z4042,Z709,Z709⟩,(R u123 Z1385 123),(R u43 Z2177 43),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z760,Z4070,Z760,Z760⟩,Z1439,(R u101 Z2311 101)⟩,⟨⟨(R u100 Z180 100),Z3716,(R u100 Z180 100),(R u100 Z180 100)⟩,Z897,Z1566,Z2476⟩,⟨⟨Z465,Z3898,Z465,Z465⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z1734 u36 36) u42 42),(R u120 Z2841 120)⟩,⟨⟨Z603,Z3981,Z603,Z603⟩,Z1216,(R u37 Z1974 37),Z3257⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z783,Z4094,Z783,Z783⟩,Z1500,(R u106 Z2362 106)⟩,⟨⟨Z287,Z3763,Z287,Z287⟩,Z932,Z1588,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z499,Z3919,Z499,Z499⟩,(R u21 Z1083 21),(R u100 Z1801 100),(R u57 Z2924 57)⟩,⟨⟨Z645,Z4004,Z645,Z645⟩,(R u57 Z1248 57),(R u100 Z2042 100),(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3578,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z805,Z4145,Z805,Z805⟩,Z1520,(R u43 Z2389 43)⟩,⟨⟨Z336,Z3816,Z336,Z336⟩,Z970,Z1620,Z2662⟩,⟨⟨(R u43 Z528 43),Z3939,(R u43 Z528 43),(R u43 Z528 43)⟩,(R u21 Z1130 21),(R u101 Z1894 101),(R (R (R (R Z3076 u28 28) u58 58) u59 59) u188 188)⟩,⟨⟨Z681,Z4026,Z681,Z681⟩,(R (R Z1337 u89 89) u122 122),(R u57 (R u43 Z2076 43) 57),Z3337⟩⟩,⟨⟨⟨Z146,Z3635,Z146,Z146⟩,⟨Z821,Z4167,Z821,Z821⟩,Z1546,(R Z2431 u107 107)⟩,⟨⟨Z402,Z3873,Z402,Z402⟩,Z1016,Z1649,(R u120 Z2790 120)⟩,⟨⟨(R Z564 u107 107),Z3960,(R Z564 u107 107),(R Z564 u107 107)⟩,(R u85 Z1170 85),(R u101 Z1933 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z719,Z4047,Z719,Z719⟩,Z1423,(R (R u43 Z2193 43) u59 59),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z771,Z4074,Z771,Z771⟩,Z1443,Z2332⟩,⟨⟨Z184,Z3722,Z184,Z184⟩,Z903,Z1572,(R Z2484 u108 108)⟩,⟨⟨Z476,Z3902,Z476,Z476⟩,(R u85 Z1064 85),(R u106 (R u100 Z1752 100) 106),(R u120 Z2888 120)⟩,⟨⟨(R Z614 u108 108),Z3985,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1220,(R u101 Z1995 101),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3551,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z787,Z4100,Z787,Z787⟩,Z1506,Z2369⟩,⟨⟨(R Z297 u69 69),Z3778,(R Z297 u69 69),(R Z297 u69 69)⟩,Z941,Z1595,Z2600⟩,⟨⟨(R u106 Z503 106),Z3923,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u85 Z1103 85),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u57 Z2928 57)⟩,⟨⟨Z654,Z4011,Z654,Z654⟩,Z1293,Z2046,Z3317⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3608,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z809,Z4149,Z809,Z809⟩,Z1532,(R u43 Z2395 43)⟩,⟨⟨(R Z349 u69 69),Z3823,(R Z349 u69 69),(R Z349 u69 69)⟩,Z981,(R (R Z1631 u28 28) u64 64),Z2700⟩,⟨⟨(R u43 Z532 43),Z3943,(R u43 Z532 43),(R u43 Z532 43)⟩,(R u21 Z1140 21),(R u101 Z1901 101),(R u57 Z3106 57)⟩,⟨⟨Z692,Z4031,Z692,Z692⟩,Z1341,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3352⟩⟩,⟨⟨⟨Z153,Z3645,Z153,Z153⟩,Z825,Z1550,Z2437⟩,⟨⟨Z406,Z3877,Z406,Z406⟩,Z1026,Z1655,(R u120 Z2794 120)⟩,⟨⟨Z576,Z3964,Z576,Z576⟩,Z1187,(R u101 Z1937 101),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z724,Z4051,Z724,Z724⟩,Z1427,(R u43 Z2229 43),Z3437⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3510,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z775,Z4085,Z775,Z775⟩,(R u21 Z1452 21),Z2344⟩,⟨⟨Z188,Z3735,Z188,Z188⟩,Z921,Z1579,(R u57 Z2490 57)⟩,⟨⟨Z488,Z3909,Z488,Z488⟩,(R u85 Z1073 85),(R u106 Z1758 106),(R u120 Z2905 120)⟩,⟨⟨Z618,Z3990,Z618,Z618⟩,(R u120 Z1224 120),(R u101 Z1999 101),Z3300⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z791,Z4134,Z791,Z791⟩,Z1512,(R u106 Z2373 106)⟩,⟨⟨Z308,Z3784,Z308,Z308⟩,Z946,Z1599,(R Z2615 u59 59)⟩,⟨⟨Z512,Z3927,Z512,Z512⟩,(R u85 Z1107 85),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R Z665 u69 69),Z4015,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1311 u28 28) u58 58),(R u100 Z2050 100),Z3322⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z813,Z4156,Z813,Z813⟩,Z1538,Z2411⟩,⟨⟨Z372,Z3833,Z372,Z372⟩,Z986,Z1638,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z543,Z3947,Z543,Z543⟩,(R u21 Z1145 21),(R u37 Z1907 37),(R u57 Z3118 57)⟩,⟨⟨Z701,Z4035,Z701,Z701⟩,(R (R Z1365 u28 28) u59 59),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3388⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3663,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 (R u1 Z842 1) 21),Z1554,Z2457⟩,⟨⟨(R u1 Z417 1),Z3881,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1037 u116 116),Z1659,Z2823⟩,⟨⟨(R Z588 u28 28),Z3968,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1194,(R u101 Z1941 101),(R Z3210 u122 122)⟩,⟨⟨Z748,Z4058,Z748,Z748⟩,Z1431,(R (R Z2249 u36 36) u42 42),Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3456,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z755,Z4064,Z755,Z755⟩,Z1436,(R u37 Z2296 37)⟩,⟨⟨(R u100 Z177 100),Z3689,(R u100 Z177 100),(R u100 Z177 100)⟩,Z883,Z1562,Z2464⟩,⟨⟨Z459,Z3895,Z459,Z459⟩,(R u21 Z1044 21),(R u101 (R u65 Z1692 65) 101),(R u120 Z2838 120)⟩,⟨⟨Z596,Z3978,Z596,Z596⟩,Z1213,(R u37 Z1969 37),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z780,Z4090,Z780,Z780⟩,(R u85 Z1481 85),Z2358⟩,⟨⟨Z284,Z3759,Z284,Z284⟩,Z926,Z1585,(R Z2565 u58 58)⟩,⟨⟨Z496,Z3916,Z496,Z496⟩,(R u21 Z1080 21),(R Z1788 u36 36),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R Z640 u5 5),Z4001,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u57 Z1239 57),Z2026,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3574,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z796,Z4140,Z796,Z796⟩,Z1517,Z2385⟩,⟨⟨Z333,Z3792,Z333,Z333⟩,Z967,Z1605,Z2649⟩,⟨⟨Z520,Z3935,Z520,Z520⟩,(R u85 Z1112 85),(R u101 Z1890 101),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z671,Z4020,Z671,Z671⟩,Z1328,(R u100 Z2055 100),Z3328⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z818,Z4161,Z818,Z818⟩,Z1543,Z2424⟩,⟨⟨Z399,Z3861,Z399,Z399⟩,(R Z1013 u28 28),Z1645,Z2771⟩,⟨⟨(R Z560 u107 107),Z3956,(R Z560 u107 107),(R Z560 u107 107)⟩,(R u85 Z1167 85),(R u37 Z1913 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z713,Z4043,Z713,Z713⟩,(R Z1388 u89 89),(R u43 Z2179 43),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z761,Z4071,Z761,Z761⟩,Z1440,(R u101 Z2317 101)⟩,⟨⟨Z181,Z3718,Z181,Z181⟩,Z898,Z1569,Z2477⟩,⟨⟨Z470,Z3899,Z470,Z470⟩,(R u85 Z1060 85),(R u106 (R u100 Z1749 100) 106),(R u120 Z2842 120)⟩,⟨⟨Z605,Z3982,Z605,Z605⟩,(R u120 Z1217 120),(R u101 Z1985 101),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z784,Z4097,Z784,Z784⟩,Z1501,(R u106 Z2366 106)⟩,⟨⟨Z288,Z3764,Z288,Z288⟩,Z933,Z1589,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u106 Z500 106),Z3920,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u21 Z1085 21),(R Z1817 u107 107),(R u57 Z2925 57)⟩,⟨⟨Z647,Z4006,Z647,Z647⟩,(R u57 Z1251 57),(R u120 (R u100 Z2043 100) 120),Z3309⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3579,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z806,Z4146,Z806,Z806⟩,Z1527,Z2390⟩,⟨⟨Z344,Z3817,Z344,Z344⟩,Z971,(R Z1627 u28 28),(R (R Z2668 u36 36) u56 56)⟩,⟨⟨Z529,Z3940,Z529,Z529⟩,(R u21 Z1131 21),(R u101 Z1895 101),(R (R (R (R Z3077 u28 28) u59 59) u64 64) u188 188)⟩,⟨⟨Z684,Z4027,Z684,Z684⟩,(R (R Z1338 u89 89) u122 122),(R u57 (R u43 Z2080 43) 57),Z3339⟩⟩,⟨⟨⟨Z147,Z3637,Z147,Z147⟩,Z822,Z1547,(R Z2433 u107 107)⟩,⟨⟨Z403,Z3874,Z403,Z403⟩,Z1017,Z1650,(R u120 Z2791 120)⟩,⟨⟨Z565,Z3961,Z565,Z565⟩,(R u85 Z1171 85),(R u101 Z1934 101),Z3199⟩,⟨⟨Z720,Z4048,Z720,Z720⟩,Z1424,(R (R u43 Z2194 43) u59 59),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z772,Z4076,Z772,Z772⟩,Z1444,Z2333⟩,⟨⟨(R u100 Z185 100),Z3724,(R u100 Z185 100),(R u100 Z185 100)⟩,Z904,Z1573,Z2485⟩,⟨⟨(R Z481 u42 42),Z3903,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u85 Z1066 85),(R u106 (R u100 Z1753 100) 106),(R u120 Z2893 120)⟩,⟨⟨(R Z615 u108 108),Z3986,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u120 Z1221 120),(R u101 Z1996 101),Z3296⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3560,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z788,Z4101,Z788,Z788⟩,Z1507,Z2370⟩,⟨⟨(R Z298 u69 69),Z3780,(R Z298 u69 69),(R Z298 u69 69)⟩,Z943,Z1596,Z2604⟩,⟨⟨(R u106 Z504 106),Z3924,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u85 Z1104 85),(R (R u100 Z1866 100) u108 108),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z656,Z4012,Z656,Z656⟩,Z1296,(R u120 Z2047 120),Z3318⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3610,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z810,Z4151,Z810,Z810⟩,Z1533,(R u43 Z2399 43)⟩,⟨⟨(R Z352 u69 69),Z3824,(R Z352 u69 69),(R Z352 u69 69)⟩,Z982,(R (R Z1632 u28 28) u64 64),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z533,Z3944,Z533,Z533⟩,(R u21 Z1142 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z3111 57)⟩,⟨⟨Z694,Z4032,Z694,Z694⟩,(R Z1362 u28 28),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3353⟩⟩,⟨⟨⟨Z155,Z3649,Z155,Z155⟩,Z827,Z1551,Z2439⟩,⟨⟨(R u1 Z408 1),Z3878,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1027,Z1656,Z2797⟩,⟨⟨Z578,Z3965,Z578,Z578⟩,Z1188,(R u101 Z1938 101),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z736,Z4052,Z736,Z736⟩,Z1428,(R u43 Z2230 43),Z3439⟩⟩⟩,⟨⟨⟨⟨Z35,Z3512,Z35,Z35⟩,⟨Z776,Z4086,Z776,Z776⟩,(R u21 Z1462 21),Z2345⟩,⟨⟨Z247,Z3739,Z247,Z247⟩,Z922,Z1580,Z2541⟩,⟨⟨(R u106 Z489 106),Z3910,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 (R Z1075 u69 69) 85),Z1765,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z619,Z3991,Z619,Z619⟩,(R u120 Z1226 120),(R u101 Z2000 101),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3568,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z792,Z4135,Z792,Z792⟩,Z1513,(R u106 Z2374 106)⟩,⟨⟨(R Z323 u5 5),Z3786,(R Z323 u5 5),(R Z323 u5 5)⟩,Z954,Z1601,(R Z2616 u59 59)⟩,⟨⟨Z515,Z3931,Z515,Z515⟩,(R u85 Z1108 85),(R u37 Z1873 37),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R Z666 u69 69),Z4016,(R Z666 u69 69),(R Z666 u69 69)⟩,(R (R Z1312 u28 28) u58 58),(R u120 Z2051 120),Z3323⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z814,Z4157,Z814,Z814⟩,Z1539,Z2412⟩,⟨⟨Z377,Z3835,Z377,Z377⟩,Z988,Z1640,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z544,Z3948,Z544,Z544⟩,(R u85 Z1156 85),(R u37 Z1908 37),(R u57 Z3124 57)⟩,⟨⟨Z704,Z4036,Z704,Z704⟩,(R (R Z1366 u28 28) u59 59),(R u43 Z2171 43),Z3390⟩⟩,⟨⟨⟨Z172,Z3665,Z172,Z172⟩,(R u21 (R u1 Z847 1) 21),Z1557,(R Z2458 u64 64)⟩,⟨⟨(R u65 Z434 65),Z3882,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1038 u116 116),(R u37 (R u1 Z1666 1) 37),Z2824⟩,⟨⟨(R Z589 u28 28),Z3972,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1196,Z1958,Z3211⟩,⟨⟨Z749,Z4059,Z749,Z749⟩,Z1432,Z2276,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3458,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z756,Z4065,Z756,Z756⟩,Z1437,Z2299⟩,⟨⟨Z178,Z3690,Z178,Z178⟩,Z894,Z1563,Z2465⟩,⟨⟨Z460,Z3896,Z460,Z460⟩,(R u21 Z1052 21),(R u101 (R u65 Z1698 65) 101),(R u120 Z2839 120)⟩,⟨⟨Z597,Z3979,Z597,Z597⟩,Z1214,(R u37 Z1970 37),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3522,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z781,Z4092,Z781,Z781⟩,(R u85 Z1487 85),Z2359⟩,⟨⟨Z285,Z3760,Z285,Z285⟩,Z929,Z1586,(R Z2566 u58 58)⟩,⟨⟨Z497,Z3917,Z497,Z497⟩,(R u21 Z1081 21),(R u100 Z1797 100),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R Z643 u5 5),Z4002,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u57 Z1242 57),(R (R Z2032 u36 36) u56 56),Z3306⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z797,Z4141,Z797,Z797⟩,Z1518,(R u43 Z2387 43)⟩,⟨⟨Z334,Z3793,Z334,Z334⟩,Z968,Z1606,Z2651⟩,⟨⟨(R u43 Z521 43),Z3937,(R u43 Z521 43),(R u43 Z521 43)⟩,Z1128,(R u101 Z1891 101),(R (R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z677,Z4021,Z677,Z677⟩,Z1331,(R u120 (R u100 Z2056 100) 120),Z3331⟩⟩,⟨⟨⟨Z139,Z3620,Z139,Z139⟩,⟨Z819,Z4165,Z819,Z819⟩,Z1544,Z2428⟩,⟨⟨Z400,Z3866,Z400,Z400⟩,(R Z1014 u28 28),Z1646,(R Z2776 u56 56)⟩,⟨⟨(R Z561 u107 107),Z3958,(R Z561 u107 107),(R Z561 u107 107)⟩,(R u85 Z1168 85),(R u37 Z1915 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z717,Z4044,Z717,Z717⟩,Z1421,(R u43 Z2185 43),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z765,Z4072,Z765,Z765⟩,Z1441,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u100 Z182 100),Z3719,(R u100 Z182 100),(R u100 Z182 100)⟩,Z899,Z1570,(R Z2482 u108 108)⟩,⟨⟨Z471,Z3900,Z471,Z471⟩,(R u85 Z1061 85),(R u100 Z1750 100),Z2852⟩,⟨⟨Z612,Z3983,Z612,Z612⟩,(R u120 Z1218 120),(R u101 Z1986 101),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z785,Z4098,Z785,Z785⟩,Z1503,(R u106 Z2367 106)⟩,⟨⟨Z293,Z3775,Z293,Z293⟩,Z934,Z1591,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u106 Z501 106),Z3921,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u21 Z1086 21),(R u100 Z1848 100),(R u57 Z2926 57)⟩,⟨⟨Z648,Z4007,Z648,Z648⟩,Z1256,(R u100 Z2044 100),(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z807,Z4147,Z807,Z807⟩,Z1529,Z2392⟩,⟨⟨Z346,Z3820,Z346,Z346⟩,Z972,(R (R Z1628 u28 28) u64 64),(R (R Z2672 u36 36) u56 56)⟩,⟨⟨(R u43 Z530 43),Z3941,(R u43 Z530 43),(R u43 Z530 43)⟩,(R u21 Z1132 21),(R u101 Z1896 101),(R u123 Z3085 123)⟩,⟨⟨Z689,Z4028,Z689,Z689⟩,(R (R Z1339 u89 89) u122 122),(R u57 Z2083 57),Z3341⟩⟩,⟨⟨⟨Z149,Z3639,Z149,Z149⟩,Z823,Z1548,(R Z2434 u107 107)⟩,⟨⟨Z404,Z3875,Z404,Z404⟩,Z1018,Z1653,(R u120 Z2792 120)⟩,⟨⟨Z566,Z3962,Z566,Z566⟩,Z1180,(R u101 Z1935 101),Z3200⟩,⟨⟨Z722,Z4049,Z722,Z722⟩,Z1425,(R (R u43 Z2195 43) u59 59),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z773,Z4077,Z773,Z773⟩,Z1445,Z2339⟩,⟨⟨(R u100 Z186 100),Z3730,(R u100 Z186 100),(R u100 Z186 100)⟩,Z906,Z1574,(R Z2486 u108 108)⟩,⟨⟨(R Z484 u42 42),Z3904,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1068 85),(R u100 Z1754 100),(R u120 Z2899 120)⟩,⟨⟨(R Z616 u108 108),Z3987,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1222,(R u101 Z1997 101),(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z789,Z4102,Z789,Z789⟩,Z1510,Z2371⟩,⟨⟨Z300,Z3782,Z300,Z300⟩,Z944,Z1597,Z2607⟩,⟨⟨(R u106 Z505 106),Z3925,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u85 Z1105 85),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z657,Z4013,Z657,Z657⟩,Z1305,(R u100 Z2048 100),Z3319⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3611,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z811,Z4152,Z811,Z811⟩,Z1536,(R u43 Z2401 43)⟩,⟨⟨Z363,Z3825,Z363,Z363⟩,Z983,Z1635,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z539,Z3945,Z539,Z539⟩,(R u21 Z1143 21),Z1905,(R u57 Z3112 57)⟩,⟨⟨Z695,Z4033,Z695,Z695⟩,(R (R Z1363 u28 28) u59 59),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3375⟩⟩,⟨⟨⟨Z158,Z3651,Z158,Z158⟩,Z830,Z1552,Z2448⟩,⟨⟨(R u1 Z411 1),Z3879,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1029,Z1657,Z2804⟩,⟨⟨(R Z586 u28 28),Z3966,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1190,(R u101 Z1939 101),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z745,Z4056,Z745,Z745⟩,Z1429,(R u43 Z2233 43),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3515,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z777,Z4087,Z777,Z777⟩,(R u21 Z1467 21),Z2349⟩,⟨⟨Z261,Z3746,Z261,Z261⟩,Z923,Z1582,Z2554⟩,⟨⟨Z491,Z3911,Z491,Z491⟩,Z1076,(R u43 Z1782 43),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z621,Z3992,Z621,Z621⟩,(R u120 Z1227 120),Z2009,Z3302⟩⟩,⟨⟨⟨Z87,Z3569,Z87,Z87⟩,⟨Z793,Z4136,Z793,Z793⟩,Z1514,Z2379⟩,⟨⟨(R Z326 u5 5),Z3787,(R Z326 u5 5),(R Z326 u5 5)⟩,Z956,Z1602,(R Z2618 u59 59)⟩,⟨⟨(R u43 Z516 43),Z3932,(R u43 Z516 43),(R u43 Z516 43)⟩,(R u85 Z1109 85),(R u37 Z1875 37),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R Z668 u69 69),Z4017,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1313 u58 58),Z2052,Z3325⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z815,Z4158,Z815,Z815⟩,Z1540,Z2416⟩,⟨⟨Z378,Z3840,Z378,Z378⟩,Z989,Z1641,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z546,Z3952,Z546,Z546⟩,(R u85 Z1157 85),(R u37 Z1909 37),Z3158⟩,⟨⟨Z705,Z4037,Z705,Z705⟩,(R Z1367 u59 59),(R u43 Z2174 43),Z3395⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3666,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 (R u1 Z849 1) 21),Z1558,(R Z2459 u64 64)⟩,⟨⟨(R u65 Z437 65),Z3883,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1039 u116 116),(R u37 (R u1 Z1672 1) 37),(R Z2829 u56 56)⟩,⟨⟨(R Z590 u28 28),Z3973,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1199,(R u37 Z1959 37),Z3231⟩,⟨⟨Z751,Z4060,Z751,Z751⟩,Z1433,(R u37 Z2278 37),Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,Z4066,Z758,Z758⟩,Z1438,(R u101 Z2304 101)⟩,⟨⟨Z179,Z3691,Z179,Z179⟩,Z896,Z1565,Z2470⟩,⟨⟨Z462,Z3897,Z462,Z462⟩,(R u21 Z1057 21),Z1712,(R u120 Z2840 120)⟩,⟨⟨Z602,Z3980,Z602,Z602⟩,(R u120 Z1215 120),(R u37 Z1972 37),(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3524,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z782,Z4093,Z782,Z782⟩,(R (R Z1496 u89 89) u125 125),(R u106 Z2361 106)⟩,⟨⟨Z286,Z3762,Z286,Z286⟩,Z930,Z1587,(R Z2567 u58 58)⟩,⟨⟨(R u106 Z498 106),Z3918,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u21 Z1082 21),(R u100 Z1798 100),(R u57 Z2923 57)⟩,⟨⟨(R Z644 u5 5),Z4003,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u57 Z1245 57),(R (R Z2034 u36 36) u56 56),(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3577,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z804,Z4143,Z804,Z804⟩,Z1519,(R u43 Z2388 43)⟩,⟨⟨Z335,Z3810,Z335,Z335⟩,Z969,Z1608,Z2656⟩,⟨⟨(R u43 Z522 43),Z3938,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1129,(R u101 Z1892 101),(R (R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z678,Z4025,Z678,Z678⟩,(R (R Z1336 u89 89) u122 122),(R u120 Z2057 120),Z3333⟩⟩,⟨⟨⟨Z141,Z3632,Z141,Z141⟩,⟨Z820,Z4166,Z820,Z820⟩,Z1545,(R Z2429 u107 107)⟩,⟨⟨Z401,Z3868,Z401,Z401⟩,(R Z1015 u28 28),Z1648,(R Z2777 u56 56)⟩,⟨⟨(R Z563 u107 107),Z3959,(R Z563 u107 107),(R Z563 u107 107)⟩,(R u85 Z1169 85),(R u101 Z1932 101),(R Z3183 u58 58)⟩,⟨⟨Z718,Z4045,Z718,Z718⟩,Z1422,(R (R u43 Z2191 43) u59 59),Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z768,Z4073,Z768,Z768⟩,Z1442,Z2329⟩,⟨⟨(R u100 Z183 100),Z3721,(R u100 Z183 100),(R u100 Z183 100)⟩,Z901,Z1571,(R Z2483 u108 108)⟩,⟨⟨Z473,Z3901,Z473,Z473⟩,(R u85 Z1062 85),(R u100 Z1751 100),Z2858⟩,⟨⟨(R Z613 u108 108),Z3984,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1219,(R u101 Z1987 101),Z3294⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z786,Z4099,Z786,Z786⟩,Z1504,(R u106 Z2368 106)⟩,⟨⟨(R Z295 u69 69),Z3776,(R Z295 u69 69),(R Z295 u69 69)⟩,Z936,Z1592,Z2594⟩,⟨⟨Z502,Z3922,Z502,Z502⟩,Z1102,(R u100 Z1851 100),(R u57 Z2927 57)⟩,⟨⟨Z650,Z4008,Z650,Z650⟩,Z1288,(R u120 Z2045 120),Z3313⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z808,Z4148,Z808,Z808⟩,Z1530,(R u43 Z2394 43)⟩,⟨⟨(R Z348 u69 69),Z3821,(R Z348 u69 69),(R Z348 u69 69)⟩,Z979,(R (R Z1629 u28 28) u64 64),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨(R u43 Z531 43),Z3942,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u21 Z1133 21),(R u101 Z1898 101),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z690,Z4029,Z690,Z690⟩,(R Z1340 u122 122),(R u106 Z2161 106),Z3351⟩⟩,⟨⟨⟨Z152,Z3641,Z152,Z152⟩,Z824,Z1549,Z2435⟩,⟨⟨Z405,Z3876,Z405,Z405⟩,Z1023,Z1654,(R u120 Z2793 120)⟩,⟨⟨Z567,Z3963,Z567,Z567⟩,Z1182,(R u101 Z1936 101),Z3204⟩,⟨⟨Z723,Z4050,Z723,Z723⟩,Z1426,(R (R u43 Z2196 43) u59 59),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3509,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z774,Z4078,Z774,Z774⟩,(R u21 Z1449 21),Z2343⟩,⟨⟨(R u100 Z187 100),Z3733,(R u100 Z187 100),(R u100 Z187 100)⟩,Z920,Z1577,(R Z2487 u108 108)⟩,⟨⟨Z486,Z3905,Z486,Z486⟩,(R u85 Z1069 85),(R u106 Z1755 106),(R u120 Z2900 120)⟩,⟨⟨(R Z617 u108 108),Z3988,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u120 Z1223 120),(R u101 Z1998 101),(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z790,Z4133,Z790,Z790⟩,Z1511,(R u106 Z2372 106)⟩,⟨⟨Z305,Z3783,Z305,Z305⟩,Z945,Z1598,Z2613⟩,⟨⟨Z506,Z3926,Z506,Z506⟩,(R u85 Z1106 85),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z660,Z4014,Z660,Z660⟩,(R (R Z1310 u28 28) u58 58),(R u120 (R u100 Z2049 100) 120),Z3321⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z812,Z4153,Z812,Z812⟩,Z1537,Z2402⟩,⟨⟨Z371,Z3830,Z371,Z371⟩,Z985,Z1637,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z541,Z3946,Z541,Z541⟩,(R u21 Z1144 21),(R u37 Z1906 37),(R u57 Z3117 57)⟩,⟨⟨Z697,Z4034,Z697,Z697⟩,(R (R Z1364 u28 28) u59 59),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3385⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3661,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 (R u1 Z836 1) 21),Z1553,(R Z2456 u64 64)⟩,⟨⟨(R u1 Z415 1),Z3880,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1032,Z1658,Z2806⟩,⟨⟨Z587,Z3967,Z587,Z587⟩,Z1193,(R u101 Z1940 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z747,Z4057,Z747,Z747⟩,Z1430,Z2242,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3517,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z778,Z4088,Z778,Z778⟩,Z1470,(R Z2354 u42 42)⟩,⟨⟨Z262,Z3756,Z262,Z262⟩,Z924,Z1583,(R Z2562 u58 58)⟩,⟨⟨(R u106 Z492 106),Z3913,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u21 Z1077 21),(R u43 Z1783 43),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z622,Z3999,Z622,Z622⟩,(R u120 Z1228 120),Z2011,Z3303⟩⟩,⟨⟨⟨Z88,Z3570,Z88,Z88⟩,⟨Z794,Z4138,Z794,Z794⟩,Z1515,Z2382⟩,⟨⟨Z331,Z3789,Z331,Z331⟩,Z957,Z1603,(R Z2620 u59 59)⟩,⟨⟨Z518,Z3933,Z518,Z518⟩,(R u85 Z1110 85),(R u37 (R Z1888 u5 5) 37),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R Z669 u69 69),Z4018,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R Z1314 u28 28) u58 58),(R u120 Z2053 120),Z3326⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z816,Z4159,Z816,Z816⟩,Z1541,Z2417⟩,⟨⟨Z379,Z3841,Z379,Z379⟩,Z990,Z1643,Z2753⟩,⟨⟨Z550,Z3953,Z550,Z550⟩,(R u85 Z1159 85),(R u37 Z1911 37),Z3178⟩,⟨⟨Z707,Z4041,Z707,Z707⟩,(R u123 Z1377 123),(R u43 Z2175 43),Z3399⟩⟩,⟨⟨⟨Z175,Z3668,Z175,Z175⟩,(R u85 (R u65 Z862 65) 85),Z1559,(R Z2460 u64 64)⟩,⟨⟨(R u65 Z443 65),Z3885,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1040 u116 116),(R u37 (R u1 Z1677 1) 37),(R Z2830 u56 56)⟩,⟨⟨(R Z591 u28 28),Z3974,(R Z591 u28 28),(R Z591 u28 28)⟩,(R Z1205 u56 56),(R u37 Z1960 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z753,Z4062,Z753,Z753⟩,Z1434,(R u37 Z2281 37),Z3452⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
