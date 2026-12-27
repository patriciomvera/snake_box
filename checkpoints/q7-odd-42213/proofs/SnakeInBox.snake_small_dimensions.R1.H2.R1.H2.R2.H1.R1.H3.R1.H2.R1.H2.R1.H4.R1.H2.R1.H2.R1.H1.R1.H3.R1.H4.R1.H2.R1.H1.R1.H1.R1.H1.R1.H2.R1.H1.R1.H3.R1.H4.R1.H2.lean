import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2613905 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 10200834072) (lf 548883) (lf 548883)) (lf 8191210140627843072142) (lf 864796144299262110) (lf 141302345490653)) (node (node (lf 92918464454789) (lf 15033720928) (lf 92918464454789) (lf 92918464454789)) (lf 6641602578041397330052) (lf 12101532530700077023300) (lf 1859795)) (node (node (lf 46732801155093) (lf 13422649416) (lf 46732801155093) (lf 46732801155093)) (lf 4228243471) (lf 5436465225) (lf 3490073)) (node (lf 1261025489527685140) (lf 1414164371881811994) (lf 53332555767837) (lf 3359063))) (node (node (node (lf 4630683653) (lf 10469269532) (lf 4630683653) (lf 4630683653)) (lf 53328528777233) (lf 141300197728417) (lf 129757943185604)) (node (node (lf 95117487743109) (lf 15771959336) (lf 95117487743109) (lf 95117487743109)) (lf 819750800901554310) (lf 745539) (lf 16980599003)) (node (node (lf 117108257235077) (lf 16913358972) (lf 117108257235077) (lf 117108257235077)) (lf 4362477613) (lf 1008921229322191048) (lf 3457321)) (node (lf 87421711769747) (lf 35738221912093) (lf 139103322218709) (lf 3359079))) (node (node (node (lf 2617434119) (lf 10940039198) (lf 2617434119) (lf 2617434119)) (lf 88521223381137) (lf 46734412161093) (lf 1908905)) (node (node (lf 82209907429036952849055752) (lf 109963377180726) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1044931881915941000) (lf 5436448781) (lf 25636356158)) (node (lf 30238247673863) (lf 12550840499) (lf 117112082825364) (lf 3473719)) (node (lf 88521223397525) (lf 106115557073053) (lf 53332690034719) (lf 3252619))) (node (node (node (lf 13745036271621) (lf 12080930868) (lf 13745036271621) (lf 13745036271621)) (lf 1368227) (lf 1630279) (lf 16040935630)) (node (node (lf 10403094675) (lf 13422362691) (lf 10403094675) (lf 10403094675)) (lf 4094009381) (lf 5436465223) (lf 3482023)) (node (lf 100615985488019) (lf 1396149973036613654) (lf 1794139) (lf 3227975)) (node (lf 86441664369572614550798358) (lf 4362592311) (lf 123710025162911) (lf 9663963152)))) (node (node (node (node (lf 1335429) (lf 100065759117336) (lf 1335429) (lf 1335429)) (lf 35736342749213) (lf 11806208975238779502624) (lf 141302345474209)) (node (node (lf 110512261111941) (lf 16912449571) (lf 110512261111941) (lf 110512261111941)) (lf 30239321546759) (lf 12101532530700077006856) (lf 1024085)) (node (node (lf 83418980732527781374738436) (lf 123159530176596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226791) (lf 6510223437) (lf 3326235)) (node (lf 88520954929301) (lf 16845889723) (lf 68725718556701) (lf 3539287))) (node (node (node (lf 11074084997) (lf 100066027552796) (lf 11074084997) (lf 11074084997)) (lf 53330676293657) (lf 1153027620231151776) (lf 129757942939812)) (node (node (lf 918828892453707908) (lf 12080144436) (lf 918828892453707908) (lf 918828892453707908)) (lf 10920940892388331929608) (lf 1794253) (lf 1711436585126035516)) (node (lf 117110136348821) (lf 4362477585) (lf 1008921229187940496) (lf 3195179)) (node (lf 102815008776339) (lf 68723570810909) (lf 139103322218653) (lf 3506535))) (node (node (node (lf 11208302727) (lf 105563719991326) (lf 11208302727) (lf 11208302727)) (lf 123705863938193) (lf 11953868503918561476612) (lf 893035)) (node (node (lf 114909770817673) (lf 12214689846) (lf 114909770817673) (lf 114909770817673)) (lf 1417379) (lf 14027432133) (lf 141304224555201)) (node (lf 47832447049751) (lf 6863008549520194945170) (lf 52232641372183) (lf 3277117)) (node (lf 121506572230797) (lf 139100905971885) (lf 6510338127) (lf 3391869))) (node (node (node (lf 22541666230281) (lf 12886237248) (lf 22541666230281) (lf 22541666230281)) (lf 29140078370853) (lf 47833655336967) (lf 202317388120112)) (node (node (lf 12013756563) (lf 14362001475) (lf 12013756563) (lf 12013756563)) (lf 11879686285) (lf 12322848423588720590862) (lf 3227913)) (node (lf 118208171532423) (lf 1396149973036613654) (lf 14832853203) (lf 3457353)) (node (lf 122606352326811) (lf 4228341791) (lf 1008928926708973774) (lf 100065222246416)))) (node (node (node (node (lf 1597575) (lf 109961363914776) (lf 1597575) (lf 1597575)) (lf 53328528793625) (lf 1441187619047604256) (lf 1153045214564941984)) (node (node (lf 110512261243017) (lf 105564391079976) (lf 110512261243017) (lf 110512261243017)) (lf 3691372583) (lf 128106595131529) (lf 2023607)) (node (node (lf 117108257235091) (lf 123159664394326) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715618958) (lf 6510223377) (lf 3522847)) (node (lf 720660063086346376) (lf 1548349) (lf 105181121531399715324264476) (lf 3318163))) (node (node (node (lf 11074183301) (lf 109961632350236) (lf 11074183301) (lf 11074183301)) (lf 106113677910173) (lf 1597507) (lf 196819561267238)) (node (node (lf 113809185431687) (lf 117659824472116) (lf 113809185431687) (lf 113809185431687)) (lf 97318121808009) (lf 1925327) (lf 141304224522429)) (node (lf 7822230220957683957892) (lf 106114751766697) (lf 14698602707) (lf 3326251)) (node (lf 981886983952629915) (lf 106115557187741) (lf 139103053652125) (lf 3285391))) (node (node (node (lf 13355835527) (lf 116558836432926) (lf 13355835527) (lf 13355835527)) (lf 123708011454617) (lf 14295834821) (lf 2056427)) (node (node (lf 7674638256168252850316) (lf 13087801408) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1532079) (lf 14832738501) (lf 3187075)) (node (lf 100615582834835) (lf 103915996995749) (lf 1540282755446259734) (lf 3408193)) (node (lf 121508719763613) (lf 9298023808194401697964) (lf 6376087583) (lf 3408255))) (node (node (node (lf 79791760605864921497911300) (lf 1597603) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 99517413531813) (lf 98530627489893313900199942) (lf 1657384043480219696)) (node (node (lf 15944596496403) (lf 876611) (lf 15944596496403) (lf 15944596496403)) (lf 15906218149) (lf 14966972615) (lf 3178773)) (node (lf 7895918115861830975622) (lf 855784546461073558) (lf 16846119067) (lf 3195211)) (node (lf 105014032031895) (lf 106115691405495) (lf 1004422578034032798) (lf 109960827043856)))) (node (node (node (node (lf 1089541) (lf 10201423896) (lf 1089541) (lf 1089541)) (lf 18143888220177) (lf 106115691323553) (lf 15906709701)) (node (node (lf 15944059559941) (lf 116559507521576) (lf 15944059559941) (lf 15944059559941)) (lf 96218610196615) (lf 1044945627757707400) (lf 17181884648)) (node (node (lf 86321931657349) (lf 15033262176) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622097) (lf 123709085556937) (lf 3227943)) (node (lf 87971199090824) (lf 33539064504349) (lf 139103053766869) (lf 3473761))) (node (node (node (lf 1105927) (lf 10469859356) (lf 1105927) (lf 1105927)) (lf 123705863954585) (lf 1630403) (lf 860201)) (node (node (lf 113810124955783) (lf 138550545711156) (lf 113810124955783) (lf 113810124955783)) (lf 792726454291169416) (lf 1679437) (lf 1139548160517701820)) (node (lf 47830433718291) (lf 864788446912544936) (lf 1531274456545656852) (lf 3506485)) (node (lf 33537319477269) (lf 139100906021021) (lf 9298154428528259072156) (lf 3457393))) (node (node (node (lf 1122313) (lf 138549069316126) (lf 1122313) (lf 1122313)) (lf 1335331) (lf 117111747289221) (lf 13429788191944845393964)) (node (node (lf 1543675923) (lf 123158187999296) (lf 1543675923) (lf 1543675923)) (lf 1053944579064430754) (lf 14832738445) (lf 3293443)) (node (lf 118208171548823) (lf 99517749035156) (lf 999917328870719638) (lf 3522881)) (node (lf 8117414157133615939732) (lf 35738356244511) (lf 105784551419033653416149022) (lf 3539327))) (node (node (node (lf 92919001325703) (lf 14228414548) (lf 92919001325703) (lf 92919001325703)) (lf 11342749829) (lf 118211393151111) (lf 2023603)) (node (node (lf 29139004497941) (lf 16913031292) (lf 29139004497941) (lf 29139004497941)) (lf 8707709976289488437388) (lf 14966972559) (lf 3375385)) (node (lf 13745439023113) (lf 1107989974220062870) (lf 68725987057755) (lf 3342667)) (node (lf 7010483411371519295630) (lf 106115691307167) (lf 1585320401457348640) (lf 15771762704))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10939990040) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8191210140077751713934) (lf 860289795624386718) (lf 141302345490641)) (node (node (lf 110510650499205) (lf 1925155) (lf 110510650499205) (lf 110510650499205)) (lf 1368103) (lf 99135754491495030974873608) (lf 1859763)) (node (node (lf 29139004465157) (lf 15772221512) (lf 29139004465157) (lf 29139004465157)) (lf 11879702695) (lf 6510223439) (lf 3522841)) (node (lf 1261021641035644936) (lf 12819341499) (lf 68725987057741) (lf 3424599))) (node (node (node (lf 4630814725) (lf 10940022812) (lf 4630814725) (lf 4630814725)) (lf 53330676293661) (lf 141300197630113) (lf 129757943185572)) (node (node (lf 95118293082253) (lf 138549740404776) (lf 95118293082253) (lf 95118293082253)) (lf 1384489) (lf 12175328519692063703106) (lf 16980598971)) (node (lf 117110136316053) (lf 35737416572945) (lf 941365585509941392) (lf 3506473)) (node (lf 102815008792731) (lf 68723839311917) (lf 123709890928797) (lf 3408231))) (node (node (node (lf 4765048839) (lf 92369580261406) (lf 4765048839) (lf 4765048839)) (lf 106113677893785) (lf 42336097181701) (lf 15638012073)) (node (node (lf 114908697059465) (lf 116560447045686) (lf 114908697059465) (lf 114908697059465)) (lf 385069) (lf 7315497029) (lf 25636356158)) (node (lf 47830433718279) (lf 12148170899) (lf 990909030104334484) (lf 3506487)) (node (lf 103914654638235) (lf 139101174472877) (lf 53332690001999) (lf 3449251))) (node (node (node (lf 22541666164741) (lf 12214255651) (lf 22541666164741) (lf 22541666164741)) (lf 1466531) (lf 47834058006599) (lf 7315529777)) (node (node (lf 12013707411) (lf 13423370312) (lf 12013707411) (lf 12013707411)) (lf 7315365933) (lf 6376005711) (lf 3514795)) (node (lf 118208171532435) (lf 170428463505446) (lf 6376104027) (lf 3375433)) (node (lf 86441664369572614550798350) (lf 4362592303) (lf 123710025097375) (lf 10939924496)))) (node (node (node (node (lf 1597573) (lf 105563317338136) (lf 1597573) (lf 1597573)) (lf 53328528793629) (lf 1441187619047702576) (lf 141302345375905)) (node (node (lf 92919001391241) (lf 16912769148) (lf 92919001391241) (lf 92919001391241)) (lf 3691323431) (lf 110514274869385) (lf 1024053)) (node (node (lf 83418980840616371454885892) (lf 14227955796) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11745419407) (lf 6510223433) (lf 3391773)) (node (lf 88520954929289) (lf 12550824091) (lf 105181121531399715726983196) (lf 3277149))) (node (node (node (lf 13221568645) (lf 105563585773596) (lf 13221568645) (lf 13221568645)) (lf 53330676293649) (lf 9445602264933595480224) (lf 24025825350)) (node (node (lf 9961593105864873598982) (lf 13087703092) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 10920940892388331913224) (lf 1925325) (lf 141304224768221)) (node (lf 117110136283269) (lf 106114751783081) (lf 14430150867) (lf 3244331)) (node (lf 120407194820755) (lf 95509714816837451367415836) (lf 139103053717709) (lf 3539303))) (node (node (node (lf 13355786375) (lf 10603749406) (lf 13355786375) (lf 13355786375)) (lf 123708011454621) (lf 117111747322053) (lf 1941739)) (node (node (lf 6493974569610265067656) (lf 15772074038) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1532077) (lf 14832771277) (lf 17248821441)) (node (lf 47832446984199) (lf 1482805) (lf 188022797295686) (lf 3309885)) (node (lf 121508719730843) (lf 139100905971869) (lf 53332689936415) (lf 3416479))) (node (node (node (lf 40133852274697) (lf 548899) (lf 40133852274697) (lf 40133852274697)) (lf 29139809902597) (lf 4899528711) (lf 1657384043480219696)) (node (node (lf 14161240211) (lf 14362894422) (lf 14161240211) (lf 14161240211)) (lf 15906250925) (lf 14027448519) (lf 3293453)) (node (lf 118209782210711) (lf 1396149973036613654) (lf 14832853147) (lf 3490121)) (node (lf 122606352326799) (lf 4228309039) (lf 1008928926708973726) (lf 105562780467216)))) (node (node (node (node (lf 1335443) (lf 116558433779736) (lf 1335443) (lf 1335443)) (lf 35736342749201) (lf 1441187618913386528) (lf 9445746397716005126304)) (node (node (lf 7379454313395251101828) (lf 11274838056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3691307015) (lf 128107132035209) (lf 16577650871)) (node (node (lf 99516339626131) (lf 14362173526) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 123709085573321) (lf 3178789)) (node (lf 87971199107220) (lf 35738222026805) (lf 123709890978005) (lf 3375457))) (node (node (node (lf 13221666949) (lf 116558702215196) (lf 13221666949) (lf 13221666949)) (lf 123705863954589) (lf 565315) (lf 24025546790)) (node (node (lf 96217938927759) (lf 123157382692916) (lf 96217938927759) (lf 96217938927759)) (lf 128104984289445) (lf 1794243) (lf 1153060609606910172)) (node (lf 1237015) (lf 97318390276241) (lf 14430134419) (lf 3375413)) (node (lf 981886983818403986) (lf 139101174472891) (lf 9298167940976811344076) (lf 3375473))) (node (node (node (lf 11208417415) (lf 117658348077086) (lf 11208417415) (lf 11208417415)) (lf 123708011454609) (lf 117111478853765) (lf 1941613)) (node (node (lf 7674638256168252850312) (lf 109964048269376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1925295) (lf 15906480325) (lf 3227907)) (node (lf 118207768879251) (lf 103915996995733) (lf 1540282755446259734) (lf 3440961)) (node (lf 121506572181645) (lf 9298023808194401632412) (lf 6376054863) (lf 3441023))) (node (node (node (lf 84122371432583) (lf 13422362659) (lf 84122371432583) (lf 84122371432583)) (lf 11611218085) (lf 118211393167559) (lf 2056439)) (node (node (lf 29138736029715) (lf 1925187) (lf 29138736029715) (lf 29138736029715)) (lf 12684992653) (lf 16040714439) (lf 3227925)) (node (lf 7896026205551422750854) (lf 1107989974220161190) (lf 9224371956933029675162) (lf 3244363)) (node (lf 122606218076311) (lf 106115691405471) (lf 1843297) (lf 116557896908816)))) (node (node (node (node (lf 1409359877) (lf 15771828248) (lf 1409359877) (lf 1409359877)) (lf 35736342732825) (lf 141300197744817) (lf 15906709669)) (node (node (lf 42333143965709) (lf 117659019165736) (lf 42333143965709) (lf 42333143965709)) (lf 100616656707719) (lf 1044949476249747592) (lf 2097398)) (node (node (lf 99516339658901) (lf 15772418144) (lf 99516339658901) (lf 99516339658901)) (lf 4362477615) (lf 114912724066449) (lf 3375401)) (node (lf 1269787) (lf 35738221977645) (lf 121510733455517) (lf 3490145))) (node (node (node (lf 1006706695) (lf 15771861020) (lf 1006706695) (lf 1006706695)) (lf 106113677910161) (lf 1728707) (lf 7047028777)) (node (node (lf 1187857) (lf 105565330604086) (lf 1187857) (lf 1187857)) (lf 1044931881915957412) (lf 5436448837) (lf 1153060608667254972)) (node (lf 17044108140551) (lf 797232803100295312) (lf 117112149942421) (lf 3522869)) (node (lf 51131384602653) (lf 106115557138605) (lf 1826911) (lf 3482023))) (node (node (node (lf 13745036271623) (lf 11274616867) (lf 13745036271623) (lf 13745036271623)) (lf 303139) (lf 13758931077) (lf 16980484301)) (node (node (lf 1812111379) (lf 12885778496) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 15906480269) (lf 3326211)) (node (lf 100615582834823) (lf 846776247694688404) (lf 1108007568553951382) (lf 3547567)) (node (lf 8117414157133615939724) (lf 4362592315) (lf 123710025195735) (lf 83572547584016))) (node (node (node (lf 110511187370119) (lf 14362001443) (lf 110511187370119) (lf 110511187370119)) (lf 99517413499013) (lf 927851487757353094) (lf 2056419)) (node (node (lf 46731190542357) (lf 116561655005256) (lf 46731190542357) (lf 46731190542357)) (lf 4228259887) (lf 8781650092566125265038) (lf 3408153)) (node (lf 18143619768329) (lf 9076653868811560468630) (lf 53332555816989) (lf 3359055)) (node (lf 8191075032088930599054) (lf 105015911309471) (lf 12986944728738600452128) (lf 138548129792016))))) (node (node (node (node (node (lf 1106053) (lf 92369177608216) (lf 1106053) (lf 1106053)) (lf 1318945) (lf 1581121) (lf 141302345490593)) (node (node (lf 92919001325701) (lf 1335403) (lf 92919001325701) (lf 92919001325701)) (lf 30239724216359) (lf 12101532526851584983048) (lf 1728691)) (node (node (lf 46732801187861) (lf 138551887888456) (lf 46732801187861) (lf 46732801187861)) (lf 12819243183) (lf 53331750395977) (lf 3244315)) (node (lf 1261025489527685128) (lf 12685107355) (lf 53332555702301) (lf 3473751))) (node (node (node (lf 9463472261) (lf 92369446043676) (lf 9463472261) (lf 9463472261)) (lf 35736342700049) (lf 869299194305052832) (lf 127558517031076)) (node (node (lf 112710479126669) (lf 100067638165556) (lf 112710479126669) (lf 112710479126669)) (lf 10920940892388331929636) (lf 1695949) (lf 1135045110511911098)) (node (lf 99516339626117) (lf 4362477609) (lf 1008921229322190992) (lf 3522857)) (node (lf 120407194837147) (lf 68723839311901) (lf 139103322218701) (lf 3424615))) (node (node (node (lf 9597689991) (lf 98966650126366) (lf 9597689991) (lf 9597689991)) (lf 123705863938201) (lf 46734143692805) (lf 15638012073)) (node (node (lf 114909770817679) (lf 117659958689846) (lf 114909770817679) (lf 114909770817679)) (lf 10994736881380318609442) (lf 7315628109) (lf 17249050849)) (node (lf 47832447000599) (lf 12550856883) (lf 120960574849172) (lf 3522871)) (node (lf 121506840682651) (lf 139101174472861) (lf 6510338135) (lf 3187075))) (node (node (node (lf 40133852209157) (lf 12215148598) (lf 40133852209157) (lf 40133852209157)) (lf 1859747) (lf 5302198343) (lf 7047094321)) (node (node (lf 10403111059) (lf 14227767363) (lf 10403111059) (lf 10403111059)) (lf 11879686309) (lf 6375989319) (lf 3547567)) (node (lf 118209782145171) (lf 170428463505430) (lf 6241869851) (lf 3408201)) (node (lf 86441664369572614550765582) (lf 4362592287) (lf 122610245099679) (lf 92368640737296)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (lf 18144022437905) (lf 1441187619047702560) (lf 1153045214564942032)) (node (node (lf 110511187435657) (lf 98967321215016) (lf 110511187435657) (lf 110511187435657)) (lf 2751782919) (lf 128107132035271) (lf 696373)) (node (node (lf 86321931657363) (lf 15772319828) (lf 86321931657363) (lf 86321931657363)) (lf 12819226767) (lf 53331750363153) (lf 3522845)) (node (lf 88520954912905) (lf 16845856923) (lf 105181121531399715726917660) (lf 3342685))) (node (node (node (lf 10000375941) (lf 10469531676) (lf 10000375941) (lf 10000375941)) (lf 88521357631641) (lf 1153027620231053472) (lf 24025825318)) (node (node (lf 87420906365063) (lf 109963242962996) (lf 87420906365063) (lf 87420906365063)) (lf 128104447402149) (lf 1695939) (lf 141304224653533)) (node (lf 6641530511650192507012) (lf 97318524493969) (lf 14698586323) (lf 3260715)) (node (lf 837756402579759250) (lf 95509714830349899516968988) (lf 121510330736797) (lf 3309933))) (node (node (node (lf 10134610055) (lf 13087522846) (lf 10134610055) (lf 10134610055)) (lf 106113677861009) (lf 13758963909) (lf 1958123)) (node (node (lf 7674566190327676371080) (lf 138550679928886) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1925293) (lf 15906513101) (lf 141304157438144)) (node (lf 84023517546408279781031942) (lf 33538661720085) (lf 188022797295638) (lf 3350935)) (node (lf 88521223348365) (lf 139100905906333) (lf 6510338079) (lf 3359103))) (node (node (node (lf 40134926016521) (lf 1597475) (lf 40134926016521) (lf 40134926016521)) (lf 10773096719422698307588) (lf 5839118407) (lf 202317387923504)) (node (node (lf 7748434236364146507923) (lf 15033172035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12684992677) (lf 14966989007) (lf 3293455)) (node (lf 118209782145159) (lf 105015642742935) (lf 14967070875) (lf 3539273)) (node (lf 122608365609119) (lf 4228309023) (lf 1008928926708908190) (lf 9664225296)))) (node (node (node (node (lf 1597587) (lf 117657945423896) (lf 1597587) (lf 1597587)) (lf 53328528793617) (lf 106115691421873) (lf 1153045214564843680)) (node (node (lf 7379454317793297612932) (lf 13087604776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 88858040197222780681601030) (lf 1044949476249747652) (lf 17249001705)) (node (node (lf 117108525670547) (lf 15772336214) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622121) (lf 114912858284177) (lf 3227941)) (node (lf 84122707067016) (lf 35738222026781) (lf 139103322218715) (lf 3408225))) (node (node (node (lf 13221798021) (lf 117658213859356) (lf 13221798021) (lf 13221798021)) (lf 88521357598865) (lf 581699) (lf 1908841)) (node (node (lf 113810124972175) (lf 12080472116) (lf 113810124972175) (lf 113810124972175)) (lf 128104447385737) (lf 1925339) (lf 1153060609606910140)) (node (lf 17044108140563) (lf 106114751766673) (lf 1744981) (lf 3391797)) (node (lf 981886983952621714) (lf 103916399665309) (lf 8265136760400524181660) (lf 3408241))) (node (node (node (lf 13355901063) (lf 123155906297886) (lf 13355901063) (lf 13355901063)) (lf 8265006124671624773776) (lf 13490495621) (lf 8389501005)) (node (node (lf 7674638256168252833928) (lf 116561118134336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1532067) (lf 13758931085) (lf 3252619)) (node (lf 87421443301511) (lf 103366241173668) (lf 118211661586583) (lf 3473729)) (node (lf 6936696433977169445004) (lf 1564735) (lf 6376054815) (lf 3473791))) (node (node (node (lf 92918464454791) (lf 13423108168) (lf 92918464454791) (lf 92918464454791)) (lf 99517145063557) (lf 113812943986823) (lf 2023651)) (node (node (lf 46730922074131) (lf 1925315) (lf 46730922074131) (lf 46730922074131)) (lf 15906349229) (lf 13893165199) (lf 3277077)) (node (lf 1253401) (lf 1107989974220161174) (lf 1810525) (lf 3260747)) (node (lf 105014031999119) (lf 106115691372719) (lf 53332690051153) (lf 117657408552976)))) (node (node (node (node (lf 2483101701) (lf 138548666662936) (lf 2483101701) (lf 2483101701)) (lf 53328528777241) (lf 141300197744801) (lf 15637979301)) (node (node (lf 9887797121271134789636) (lf 123156577386536) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 819750800968704162) (lf 1044949476249731208) (lf 2015464)) (node (node (lf 117108525703317) (lf 138553498501216) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605737) (lf 123709085556881) (lf 3408169)) (node (lf 10404368998033204142098) (lf 35738221977629) (lf 139103053766813) (lf 3514795))) (node (node (node (lf 2617319431) (lf 138548935098396) (lf 2617319431) (lf 2617319431)) (lf 123705863954577) (lf 1859779) (lf 7047028777)) (node (node (lf 26939175854089) (lf 12214362166) (lf 26939175854089) (lf 26939175854089)) (lf 1044928033423917192) (lf 6241787981) (lf 3129438)) (node (lf 30238650343447) (lf 864788446912544912) (lf 120960574963908) (lf 3359031)) (node (lf 85837127663781805736280076) (lf 106115557138589) (lf 53332690034775) (lf 3506545))) (node (node (node (lf 22541666164743) (lf 11275624488) (lf 22541666164743) (lf 22541666164743)) (lf 319523) (lf 14295801989) (lf 16980484269)) (node (node (lf 1812127763) (lf 15772155968) (lf 1812127763) (lf 1812127763)) (lf 3288703013) (lf 8707854109071898083468) (lf 3350935)) (node (lf 118207768879239) (lf 103366241058964) (lf 1108003719927611542) (lf 3178821)) (node (lf 8117414157133615890572) (lf 35738356211759) (lf 123710025195679) (lf 85771570872336))) (node (node (node (lf 110512261111943) (lf 14362632278) (lf 110512261111943) (lf 110512261111943)) (lf 12148121765) (lf 963883583311200390) (lf 2056403)) (node (node (lf 29138736029701) (lf 117661166649416) (lf 29138736029701) (lf 29138736029701)) (lf 3288719375) (lf 1712209) (lf 3424537)) (node (lf 10330320810210796666888) (lf 1531963) (lf 53332555767885) (lf 3391829)) (node (lf 8191210140627843104918) (lf 105015642808479) (lf 1585320401457250336) (lf 85772107743256))))) (node (node (node (node (node (lf 1204357) (lf 98966247473176) (lf 1204357) (lf 1204357)) (lf 18144022470681) (lf 35738221944865) (lf 141302345474257)) (node (node (lf 110511187370117) (lf 1925283) (lf 110511187370117) (lf 110511187370117)) (lf 3154452519) (lf 12101532530700077023240) (lf 1126035161941164210)) (node (node (lf 83417800140907063963435012) (lf 117661971955796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702671) (lf 5436448841) (lf 3293467)) (node (lf 1261025489527668744) (lf 12819325083) (lf 68725987057693) (lf 3490135))) (node (node (node (lf 10000343173) (lf 98966515908636) (lf 10000343173) (lf 10000343173)) (lf 53328528744465) (lf 1153027620231151792) (lf 129757540286628)) (node (node (lf 918828892453732493) (lf 105565196386356) (lf 918828892453732493) (lf 918828892453732493)) (lf 10920940888539839889416) (lf 1679555) (lf 2072701)) (node (lf 117108525670533) (lf 3288670225) (lf 1008921229322158224) (lf 3162411)) (node (lf 102814874558611) (lf 33538661785629) (lf 123709890863261) (lf 3457383))) (node (node (node (lf 10134560903) (lf 100066161770526) (lf 10134560903) (lf 10134560903)) (lf 106113677893777) (lf 11953832472922519257092) (lf 1925227)) (node (node (lf 97317584773257) (lf 123157516910646) (lf 97317584773257) (lf 97317584773257)) (lf 1433773) (lf 6241755149) (lf 17249050817)) (node (lf 47832446984211) (lf 12282388627) (lf 1761367) (lf 3391803)) (node (lf 103914386186389) (lf 103915996946589) (lf 53332690001951) (lf 3219847))) (node (node (node (lf 40134925950981) (lf 12885426211) (lf 40134925950981) (lf 40134925950981)) (lf 1351717) (lf 5839069255) (lf 202317388120144)) (node (node (lf 12013723795) (lf 14228676692) (lf 12013723795) (lf 12013723795)) (lf 12685025453) (lf 5302181903) (lf 3383707)) (node (lf 100615985488007) (lf 170427993604118) (lf 14967087323) (lf 3424585)) (node (lf 88521357615255) (lf 4228341815) (lf 122609976598687) (lf 98965710602256)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (lf 35736342749209) (lf 11806208975238779502624) (lf 1013431976714698912)) (node (node (lf 110512261177481) (lf 100066832859176) (lf 110512261177481) (lf 110512261177481)) (lf 30239724199943) (lf 128106595147913) (lf 2023639)) (node (node (lf 99516071190675) (lf 138552693194836) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 5436416017) (lf 3490079)) (node (lf 720660063086346376) (lf 9224227824150620029082) (lf 105181121517887267174711324) (lf 3211615))) (node (node (node (lf 13221601413) (lf 13087506460) (lf 13221601413) (lf 13221601413)) (lf 88521357631633) (lf 1153027620096835744) (lf 196819561267238)) (node (node (lf 96216999387271) (lf 116560312827956) (lf 96216999387271) (lf 96216999387271)) (lf 128104447402121) (lf 1794255) (lf 141304224653501)) (node (lf 7822122132367603810436) (lf 106114751783057) (lf 14295916691) (lf 3309867)) (node (lf 981871590655615122) (lf 106115557187765) (lf 139103053717661) (lf 3342701))) (node (node (node (lf 11208351879) (lf 109961766567966) (lf 11208351879) (lf 11208351879)) (lf 123705863905425) (lf 112713432342661) (lf 1925347)) (node (node (lf 7674638247921714299016) (lf 12885450816) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1433763) (lf 14027432077) (lf 3162371)) (node (lf 87421443301523) (lf 1387141674136010772) (lf 188022327394326) (lf 3375425)) (node (lf 121506840682645) (lf 7084401006900703232156) (lf 6376087639) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 1335363) (lf 40134926082057) (lf 40134926082057)) (lf 10773132750418740527108) (lf 5839052807) (lf 202317119488048)) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (lf 11611185293) (lf 14027448463) (lf 3522833)) (node (lf 6715326495144419672198) (lf 135802505322647) (lf 14698569883) (lf 3162443)) (node (lf 87421577519247) (lf 4228243487) (lf 1008928926440472734) (lf 13087408144)))) (node (node (node (node (lf 873787397950718084) (lf 123155503644696) (lf 873787397950718084) (lf 873787397950718084)) (lf 53330676293663) (lf 141300197744829) (lf 1153045214430625952)) (node (node (lf 1155085) (lf 109962437656616) (lf 1155085) (lf 1155085)) (lf 100617059377319) (lf 936859236700815496) (lf 17181884648)) (node (node (lf 117110136283283) (lf 138552827412566) (lf 117110136283283) (lf 117110136283283)) (lf 3288719401) (lf 123709085573265) (lf 3309861)) (node (lf 87971199107208) (lf 68723839311931) (lf 123709890977949) (lf 3440993))) (node (node (node (lf 7231862348606289805445) (lf 123155772080156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106113677910169) (lf 1614019) (lf 860233)) (node (node (lf 113811198713999) (lf 15772057652) (lf 113811198713999) (lf 113811198713999)) (lf 128104984289417) (lf 1053962173398220994) (lf 1153060609606779068)) (node (lf 30238247673875) (lf 106114751733905) (lf 51132995510293) (lf 3473717)) (node (lf 1286173) (lf 139100906021045) (lf 9298167940976811278492) (lf 3441009))) (node (node (node (lf 13356032135) (lf 15771877406) (lf 13356032135) (lf 13356032135)) (lf 8265006124671490523280) (lf 14295867589) (lf 8389500973)) (node (node (lf 1204243) (lf 117660629778496) (lf 1204243) (lf 1204243)) (lf 1925307) (lf 15906611405) (lf 3260675)) (node (lf 100615985504407) (lf 103366241173652) (lf 1108007568553951430) (lf 3506497)) (node (lf 8117288054694580748428) (lf 35738356244535) (lf 6375989279) (lf 3506559))) (node (node (node (lf 110510650499207) (lf 14227767331) (lf 110510650499207) (lf 110510650499207)) (lf 12148088997) (lf 118210990497927) (lf 2023635)) (node (node (lf 15944596496389) (lf 16912449603) (lf 15944596496389) (lf 15944596496389)) (lf 15906218125) (lf 16040845519) (lf 3277079)) (node (lf 18143619768341) (lf 1107986125593821334) (lf 53332555817045) (lf 3293515)) (node (lf 122608365592727) (lf 106115691372703) (lf 1585320401457348688) (lf 123154966773776)))) (node (node (node (node (lf 2483200005) (lf 86871887822876) (lf 2483200005) (lf 2483200005)) (lf 35736342732817) (lf 141300197728433) (lf 15906414757)) (node (node (lf 86321394720901) (lf 11275165736) (lf 86321394720901) (lf 86321394720901)) (lf 783718705347707014) (lf 745549) (lf 2097384)) (node (node (lf 99516071190661) (lf 16912449643) (lf 99516071190661) (lf 99516071190661)) (lf 3288703017) (lf 123709085524113) (lf 3424553)) (node (lf 10404369013426366930962) (lf 68723839311925) (lf 123709890928845) (lf 3539297))) (node (node (node (lf 4764803079) (lf 10603487262) (lf 4764803079) (lf 4764803079)) (lf 123708011454623) (lf 1613893) (lf 1908937)) (node (node (lf 82209907429036952849072136) (lf 13087719478) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1044931881915957384) (lf 7315529805) (lf 3129406)) (node (lf 47830836387863) (lf 12282405043) (lf 120960574963860) (lf 3424567)) (node (lf 85837127663781805736230924) (lf 139101174472885) (lf 6510338139) (lf 3539313))) (node (node (node (lf 40133852209159) (lf 12080021539) (lf 40133852209159) (lf 40133852209159)) (lf 1351843) (lf 7822338331541218279556) (lf 1135037413930401964)) (node (node (lf 10134659219) (lf 138551351017536) (lf 10134659219) (lf 10134659219)) (lf 7315267629) (lf 1695823) (lf 3449251)) (node (lf 118209782161559) (lf 1499191) (lf 1108007568553853078) (lf 3227973)) (node (lf 1302559) (lf 35738356211743) (lf 123710025162959) (lf 86871082516496))) (node (node (node (lf 84122371432581) (lf 15033172003) (lf 84122371432581) (lf 84122371432581)) (lf 12148056197) (lf 1646665) (lf 2056371)) (node (node (lf 46730922074117) (lf 123158724870216) (lf 46730922074117) (lf 46730922074117)) (lf 3154436111) (lf 53331750412361) (lf 3473689)) (node (lf 10330320810210796666888) (lf 4094124059) (lf 68725987057749) (lf 3473749)) (node (lf 8191210140627843104910) (lf 864796144299327662) (lf 1585320401323032608) (lf 86871619387416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x248e10483df0819 0xde2492c4670a95 0x1e5a1b8c3710cf2 0x249e37e83798f86) (w 0xd72494c33f06e9 0x1b02495c12504ea 0x1e042a8492d87da 0x24be0c286f90dce)) (q (w 0xd5a498c5c70aa1 0x1f3c3c04933877a 0x154449bc763126b 0x24e6233863b090a) (w 0x1e1437087a70c5d 0x24ee3e7873c8dc3 0x24fe1b2893d8df2 0x1f224a0c5cd1259))) (q (q (w 0xa141b149438f96 0x9b4162828587d6 0x1b4436a87130e56 0x251600186cf0da6) (w 0x33a4a3c1450301 0x252625b80a90162 0x7060e080e10359 0x75c0ee83850369)) (q (w 0x253649a86f89297 0x1f4c360494f8a9a 0x25463c186df8dbe 0x254e2f185dd096d) (w 0x2556359867d0a7d 0x1f324abc14906c9 0x55400b49598f9e 0x5242a7495b829e)))) (q (q (q (w 0x257e4a8854c92bb 0x157a4b0c1490baa 0x11cc2acc5590cee 0x114c2a0455f8bbe) (w 0x4fc49849638256 0x1b9c3e686c29263 0x1b1c36288d892cb 0x247436588de92cf)) (q (w 0x19cc359496992ce 0x25b611c819692d7 0x25be1f983f905b1 0x1c2a4b8c237032d) (w 0x48c29f470b8f96 0x25d6322869e92e7 0x25943a749778d8a 0x1d424bdc40912f3))) (q (q (w 0x1f1c3b8497d8f96 0x94411b88548ee3 0x26063e7879292ff 0x26162fe89838f9a) (w 0x1e124c3c7930bf9 0x23024c4c7a70f76 0x1e924c5c88f12ea 0x1f2c3be46df8dbe)) (q (w 0x20424c7c795131b 0x114424c49918c7e 0x265632186209327 0x152c4c0c9810f01) (w 0x26664b28792932f 0x1d5c4cdc79d0f35 0x103c4cfc5fd133b 0x268e2f0855a9343))))) (q (q (q (q (w 0x14f24d2c9850d81 0x267c20949a78896 0x26ae23b85589353 0x1d3a4d6c3e10d81) (w 0x1d3c20849af8f9e 0x26ce3e686e71363 0x24ec3a749b58d7e 0x26e62088363136f)) (q (w 0x26ee41381231065 0xd5a4dec5c50bf5 0xcc416c49bf8cf2 0x270e22585449383) (w 0x7ea4e2c3e10821 0x1cf41b149c7845a 0x272e1ea84109393 0x273644c81231119))) (q (q (w 0x273e47d81231159 0x1e844e8c7cf0f65 0x229409188c293a7 0x275e348869c93ab) (w 0x19fc35a49d98c8a 0x243c09188b893b7 0x1cbc3c8877693bb 0x1a6a4efc2c50946)) (q (w 0x278e47e89e18d1e 0xd5a4f2c6910d35 0x27a608b89e78686 0x1a72273c4e70a95) (w 0xefc35b49eb8c8a 0xb1436e873093db 0x27be347869c8e63 0xdc24f8c52b0a7d)))) (q (q (q (w 0xf2c35b49f38536 0x27de35182d893eb 0x1e6e371879b0bf9 0x27e62fd89831259) (w 0x22ba4fdc22d0321 0x26ee4dd811b023a 0x210a4fec5af0a7d 0x132424d49ff845a)) (q (w 0xb9416c4a018932 0x28163e587349407 0xd5a503c4770ab9 0xa5c1b84a098796) (w 0x282619f8a089417 0x1b0a506c9af0f99 0x9444534a0f9366 0x94446a4a119166))) (q (q (w 0x94446b4a139212 0x1a142ae4a159222 0x91412188d8942f 0x91411688549433) (w 0x97c13082bc9437 0x287e17582d8943b 0x1e82510c5e10ab1 0x1a141bb4a238f9e)) (q (w 0x1a842b94a258cee 0x1cbe39782c4944f 0x18423e6c9d10f99 0x16a44fa49d18ad6) (w 0x1b9c3c0854c9453 0x662516c7931457 0x5a517c2430236 0x54c426c841109a)))))) (q (q (q (q (q (w 0x214a518c15902ba 0x28c443e88eb12b6 0x21e44ad88509463 0x1a4c1bb495b91ce) (w 0x98413188651467 0x90c1e2842e946b 0x28e64db840c946f 0x270a51dc3e10819)) (q (w 0x2340c849c38b5a 0x28fe11085fa947b 0x1502520c08d032d 0x26dc1b04a4388ba) (w 0x2916345881c86c3 0x2722355c6ab0d0d 0xf844dc49c98dce 0x291e1f083629373))) (q (q (w 0xd8a524c6e70e7a 0xe74525c3e11472 0x1f264be87c8949b 0x1c7639a87cb0e39) (w 0x1d4a4bec1190331 0x197a527c71f0f86 0x1b943c44a5189a6 0x1d3a529c7450aa6)) (q (w 0x11443124a559492 0x29662e2854a94af 0xa9252dc2170ffd 0x1e1c2a54a5d84ce) (w 0x17141b187430dc6 0x1f0c3c146e387c2 0x152c52fc7d30f07 0x85c1f2841094c3)))) (q (q (q (w 0x1b9c3c0854a94c7 0x299e3e1876694cb 0x29ae2438a698f2e 0x1f0c39f4a6d8bfa) (w 0xd8c537c7d30e7f 0x1b43ed4a718d82 0x29d63e086d294e7 0x188431282f10cbd)) (q (w 0x29e61e482d894ef 0x1edc53dc7c30e3d 0xede1db8a7894fb 0x128c0018a750ee5) (w 0x29e619f835894eb 0x1df63be87cb0ec9 0x29fe0d2859d0ae5 0x188a540c65b0c41))) (q (q (w 0xf3416c4a838cb6 0x17344d243b98772 0x1b7436d4a8587ca 0x1b761a180ec8db7) (w 0xb0431282eb14a1 0xb62528c2770c46 0xd641ab83fb05da 0x17da543c33f1252)) (q (w 0x17343eb8a899336 0x1e743c34a8b9282 0x279a546c7430f0f 0xf5436049e78226) (w 0x2a461a282d8951f 0x29c2549c1251411 0x1a344094a9587c2 0x29c61f68a70952f))))) (q (q (q (q (w 0x26742064a998b9a 0x265c2fc4a9b8bf2 0x2a7628585fe932f 0x1daa54fca8d06cd) (w 0x2a8e3918aa18f3a 0x1c0a552c2a9090e 0x2a9e0c387038dca 0x25ba554c68b115d)) (q (w 0x8c4217842d0782 0x2ab628885fc9557 0xa557c0fb104d 0x7f2369c6d50da6) (w 0x1a40c246d58346 0x17142e688529563 0x2ad619f83549567 0x1c921bcc3790e3d))) (q (q (w 0x1c96154871f8dca 0x1afa3a2c6e50e89 0x18f42434ab787aa 0x1cea55cc06f0a16) (w 0x9f455a46e58dca 0x1cae39582c48e77 0x128a55dc06f0909 0xebc16c47738ee6)) (q (w 0xf1c1da82d8957b 0x1ee63dd87b8876b 0x6942b94abf8f32 0x1cd43e586fa9583) (w 0x2b0e07d88308e6b 0x252562c03106ad 0xbb41ab4ac78052 0x2b2e34688a69593)))) (q (q (q (w 0x1da2566c6c70d31 0x2b3e37f87698f76 0xd22557c101155d 0x2b3c0c34ad181d2) (w 0x142c28887f095a7 0x2b5e099836695ab 0x2b66037806b0fc9 0x2b6e0c389270bfd)) (q (w 0xda256ec65d0c45 0x8744154adf827a 0x24f40c24ae18452 0x1bea572c36915c7) (w 0x1b3c0014ae7931a 0x1a3445c46cf8da2 0x2ba61f68ade8da3 0x1c8254fca9f0a9d))) (q (q (w 0x2bae37f87218f76 0x251c576c94d0a9d 0x17e2578c14515df 0x8742fc4af38b02) (w 0x2bde03487f495eb 0x61257cca9910a5 0x5141b34afb8282 0x2bfe0d284b695fb)) (q (w 0x1d4c37ec7c30df9 0xda2581c1811603 0x17144cb4b0587be 0x2c262c08828960f) (w 0x61a585c13f108d 0x26bc3c04b0d80ca 0x26be22e86248f03 0x612587cb010309))))))) (q (q (q (q (q (q (w 0x17142fc4b1180de 0x2c56345890e9627 0xd9a58bc0fd030d 0x762373c6e70e7a) (w 0x28c0684b198342 0x15444c085fc9637 0x2b3e56781849303 0x151258ec13f109d)) (q (w 0x17343604b1f88ba 0x171444d4b2187ca 0x2c960d080ec9647 0x2a9c3cf4b27822a) (w 0x2ca6346890e954f 0x332595c5811079 0x1f3c38d4b2d80fe 0x27f239ec73d165f))) (q (q (w 0xfb44b04b318a5e 0x2cce34688d492c3 0x65a59ac68d120d 0x7ea59bc08d046a) (w 0x14ac2ad4b3981c2 0x128c3b8878e9677 0x2cb604f8b2c8ee3 0x6621e8c38507a1)) (q (w 0x2a342a74b3d8122 0x1a244574b3f86d6 0x2af61dd8abc9683 0x19a25a1c2ed07a5) (w 0x2d1618b86bd0f9a 0x2bfa1b0c3610821 0x254c10081fd09ea 0x134c3114aff8872)))) (q (q (q (w 0x13ac3074b478c4a 0x3ec10d8af09693 0x2d3653e82a89697 0x1502581cb030825) (w 0x86c2094b4f8a56 0xf943604b51874a 0x55c1ba4b538baa 0x4f45718ade96ab)) (q (w 0x2bac0c34adf87c2 0x2b8e037863d0552 0x18f45abc06f0551 0x119c2ea855096b3) (w 0x10a41978abc96b7 0x3ec4144b5d885a 0x1a6c33b853c96bf 0x186c1aa4b618b42))) (q (q (w 0x1a6c33986790d6a 0xb941aa4b638d3e 0x2d9617586b50cfe 0x1af45b3c7cd0cdd) (w 0x2dae3e187d296d3 0xc1420082cb0671 0xb1c165840096db 0x1c002817096df)) (q (w 0x1df63be848896e3 0x2ad25b9c6cb13c1 0x155a562c33f158a 0x15725bac5310bb6) (w 0x2dde34981650a66 0x2de603780690fe1 0x2dee1df89211579 0xb625bec79d0f51))))) (q (q (q (q (w 0x126a1e0c3b10782 0x18fc34e4b7f8c7e 0x18c44c4854e9703 0x1dae5be876a9707) (w 0x2df602a805706ed 0x2e1633489d30c55 0x1eda5c3c9370909 0xc2414f4b898f86)) (q (w 0x1a1451283751717 0xfac2e789de971b 0x138c25f865707ce 0x19bc33486bf0d7a) (w 0x1f3c3e187b30fa6 0xa2c31887a10f4a 0x2e463d9866e971f 0x65a5c9c2830c59))) (q (q (w 0x2df45c54b958092 0x57c2ae837706ea 0x66401483589717 0x17544964b97823e) (w 0x2e6e3a0836a9733 0x10b421783f50781 0xfb40a48b9a973b 0x2e7e36f862c9737)) (q (w 0x2e8e1f68ba18baa 0x185a5d2c5dd0365 0x1e925d3c5a50a32 0x1b7c3154b6b96d6) (w 0x22dc4a988449753 0x1eec3d349539156 0x1eee2f086148f4f 0x2e2c5d5c15f1469)))) (q (q (q (w 0x176c2cb86109717 0x1e8659787a0975b 0x2162597c08712f9 0x64a5d7c9170baa) (w 0x2d0a5d8c197004e 0x2d0e1ac83570706 0x1d9a5d9c11b06b9 0xc0c21647679712)) (q (w 0xeec55e896f1713 0x10bc19a896e976b 0x2cc1884bb78852 0x2af45da896f065e) (w 0xd5a5dacbb70776 0xfc416c4bb98cfe 0x2ef652f854c9777 0x2efe013802906b9))) (q (q (w 0x2e62501c3051405 0xd045014b99977a 0x2f06217835706ba 0xd525e1c1230a81) (w 0x1a0c1ac4bc58d06 0x2f262958bc2978f 0x2cfa36dc6db0005 0x119c3184bcb88ce)) (q (w 0x2f3e0598200979b 0x10025e8c0ad01a5 0xb441e94bd38706 0x2f5e13f835897ab) (w 0xcfc494830906ed 0x19bc3b3848697b3 0x2f645e94bdb8a1e 0x2b241ac4bd39252)))))) (q (q (q (q (q (w 0x1c00281729593 0x1f5c3c3855297bb 0x2f86192897a97bf 0x25ee2ea83e512f5) (w 0x6625f1c605032d 0x1d6c3ac4be58c12 0x2f9e1ea83728eb3 0xff41b8830b0401)) (q (w 0x17545de8b5297d3 0xb96172833897d7 0xd5c5ec8a8717a5 0x2d427d4bd3867e) (w 0x2fb62338b8289f7 0x27925f7c4510a81 0xc9c3fd4bf18d96 0x12402780ca97e7))) (q (q (w 0x2fde19387f097eb 0x2fe611f896f0859 0x2fee0068005025d 0x1e925fec05306e5) (w 0xd7c5d547a58f86 0x2ffe2d0853e8f87 0x30061e183b305b1 0x664601c02b0a81)) (q (w 0x2da2602c6770242 0x1faa603c3270a1e 0x1d6c3884c09864e 0x302e0ab81928e23) (w 0x2d84606c6190d65 0xe944144b618b42 0xe944184c0f919a 0x1d642084c11920a)))) (q (q (q (w 0x2d4c1f289b29827 0x21640a488cc9367 0x19fc32586b4982b 0xefc21483571782) (w 0xcfc1a181729783 0xa76130829c982f 0x1a921a4c2630691 0x193433046a58ca2)) (q (w 0x11f621c847c8c9b 0x117a23dc43908f5 0x984150445f886e 0xa7e130829e8543) (w 0xa0232fc64b0cbd 0x1a44494428184be 0x306634786968cc3 0x1a62568c38b15a1))) (q (q (w 0x97c5014c1b8d22 0x24ce08d89329407 0xa5232cc6490cb1 0x10cc224429584ba) (w 0x111e21984468893 0x9b2238c43508e1 0x96c137426d84b6 0x2d563488b5484df)) (q (w 0x2d6a596c2411659 0x5245824b5b827e 0x2d961e48b64983b 0x2b7a57fc23315fd) (w 0x8ec5db4adf841e 0x2d863628b60976f 0x139a5c6c6771719 0x18dc5f644e78ba6))))) (q (q (q (q (w 0x2ed611d8bb497db 0x2f6a543cbd9150d 0xd7c5c54bdb8c6e 0x252600889489717) (w 0x25125c7c639171d 0x1b64001494584b6 0xe36b80028db3 0xb1236bc7270589)) (q (w 0x1cb416247278e52 0xe063a38380858b 0x128a394c76f0945 0x1ddc251472d8eea) (w 0x128e3bc84a28e8f 0x13a63e7877b09d1 0x1c021c0c7cb0701 0x1e7438747018f3a))) (q (q (w 0x1c363ad870c8e1f 0x1b5a377c75b0ddd 0x1f1439446d78f8a 0x1c9e3e387268e53) (w 0x1bca374c7c10dd1 0x1f0438a46f38f82 0x1c663e087188e2b 0x1d823adc7c10ebd)) (q (w 0x1ec4001475f8f82 0xb163d882c48007 0x1baa396c7b10e59 0x1e4437646eb8f22) (w 0x1c1e3c887068ddb 0x1d1a36cc7910db1 0x1d3438447478f22 0x1d3647a80168e13)))) (q (q (q (w 0x5a256c4ad002d 0x10dc00b443b8876 0x1d864368016886f 0x5a218c431002d) (w 0x10f400b44398872 0x129e2538016887b 0x5a259c4b3002d 0x238c00b476f912a)) (q (w 0x1dde47380168eeb 0x5a3bcc8d1002d 0x23ac00b477b91f2 0x1e7645f80168f23) (w 0x5a3d8c80f002d 0x22ac00b47c191de 0x1f1e3f780168f8b 0x12da00bc82f002d))) (q (q (w 0x21c425b4015802a 0x2e00584b68f97 0x1f2a008c011096d 0x221c3a644b7910e) (w 0x1f2e1318ad08e9b 0x10c23b0c2590ec1 0x99421e443190de 0x1dbe42e876e887b)) (q (w 0x1dda3bac8750ee9 0x21a43bc477790f2 0x1dee445877a8ef3 0x1e723c8c87d0f21) (w 0x200c3d8479d90ca 0x1f0644087c08f63 0x1f1a3e2c8610f89 0x208c00b47c78fc6)))))))) (q (q (q (q (q (q (q (w 0x1f3e10b8a84802f 0x2e2a3f1c64114a1 0x144a447ef8d26 0xe741cf883c901f) (w 0x56c0a88436905f 0x21c61ef895690db 0x1f6444ac74506c9 0x22fe1f689569157)) (q (w 0x9dc468c34306b1 0x444090876e91c7 0x23ae23388ac91cf 0xcfc477c27506b1) (w 0xe7c1d2882691eb 0x2526297843691f3 0x2eea528c54512e6 0x10bc214832f066a))) (q (q (w 0x2b462ba85fa950b 0xa925c5c5750bf1 0x8a454e4bbb949e 0x3086099855c983f) (w 0x308e182830d0195 0x1222612c03106a9 0x2b9c29c4c278a16 0x1adc17589f695cf)) (q (w 0xcbc16c49f78d76 0x4dc3694c29866a 0x30b6145862c9857 0x128a617c5bf0d81) (w 0x1572618c5030a12 0x3dc0c34c338cfa 0x17062e085f8986b 0x19a261bc3250825)))) (q (q (q (w 0x96c1524c398c92 0x14c453f4c3b84ba 0x1efa53fc6a10bca 0x58c0764c3d8e06) (w 0x44c0d083430a66 0x31063df866e987f 0x5360a680030ded 0x1bde3a387ad0cb1)) (q (w 0x30bc3d6c9830bf1 0xd92617c5770b7e 0xfdc1ba4c43826e 0xcfc623c16b188b) (w 0x16fc2fc4c498d26 0x1702626c5771897 0x4d40c045c18aee 0xb143a4413581ea))) (q (q (w 0xc37a42c58756 0xeae094853e8007 0x15ec62546f58b5e 0x312e19a80a88e93) (w 0x20aa26ac4d50151 0x18ba627c7eb045e 0x4ac2184c518516 0xf844674c53822e)) (q (w 0x11d623a849698ab 0x14fa62bc5ab134d 0x3c436c4c598256 0x30f661e866a98b7) (w 0x2c00880150ef1 0xa26144836698bb 0x317e04f808301a9 0x17fa5e8c07717a1))))) (q (q (q (q (w 0xfa43604c618a12 0x17409d818487d3 0x30ae0a08c2a8277 0x1f7a631c16b1091) (w 0xd92632c2470462 0x31a609e8c6787da 0x7824d5c1691355 0x26642fd4c6b8e22)) (q (w 0x31be2bf85fe98db 0x1562503c169140d 0xbec35f4c718bce 0x31d619f835698e7) (w 0x31de0b681650ef5 0x31e612e825b054d 0x61a001c0030215 0x18aa63dc06301fe))) (q (q (w 0xef441e44e589ca 0xefc63a4c7d877e 0x320627f877298ff 0x163a641c3bf1569) (w 0x1b4c3c580f501e2 0x121a642c7730e5a 0x14ac1d54c8780de 0x322e06c80029913)) (q (w 0x1032646c035086d 0x2bea1ecc39707b2 0x1a4c4944afb80ba 0x324639082a8991f) (w 0x324e0c38aeb0555 0x2dee1df888b16f5 0xdea646c25f1919 0x237462e4c9582d6)))) (q (q (q (w 0x150426885b698bb 0x7260e480d0992f 0x1cba64cc0150871 0x1e4264dc315063a) (w 0x245400a800b0022 0x327e5348488993b 0x293c1544ca18bfa 0x45c5f74ca38822)) (q (w 0x11dc0b6855c994b 0x1d642064ca78d26 0x29ae53585fe9953 0x32ae37e87530819) (w 0x61a656c9591359 0x1b7c6164b019602 0x32be49d83648dbf 0x32ce2088cb18e9e))) (q (q (w 0x122265ac7a10551 0x31d265bc6ff0ed2 0xa9a65cc3bd0252 0x11842ac4cbb8516) (w 0x61449e8ae8997b 0x29bc4a0493d827a 0x1b02574cae9197f 0x173442c47ad8f5a)) (q (w 0x99c1c88ab49983 0x4d463d86d29987 0xf841b241358276 0x33163a287aa8277) (w 0x331e2e485bf0e8d 0x33262e485bf0ee5 0x1afa665c74506c5 0x272438d4ccd92b2)))))) (q (q (q (q (q (w 0x2926524871a9393 0x612667c4611841 0x334e1548cd195d6 0x2af266ac4eb0a41) (w 0x2edc5da8b5d061e 0x161c2fc430f8476 0x98c12f8354976b 0x61c49385fc99af)) (q (w 0x327e64f85f699b3 0x336e094812b002d 0x259266ec3bd06b9 0x337e3c9896587aa) (w 0x240c427830f0fe1 0xc3c3f94ce190ea 0x338e43c890d10a2 0x208e41183bd19ad))) (q (q (w 0x326623984771931 0x258a672c1170871 0x113c24e4ce78a56 0x45c66d444f8a36) (w 0x20e041844e99b7 0x113e24d802b0929 0x283a659c3e11965 0x32ca674c3e50b9a)) (q (w 0x45c2a04ceb864a 0x33be1458ca299db 0x2e3252eca7b14b9 0x15561af8555146a) (w 0x291a51acc2506ad 0xa2c61687ab0e8a 0x260e4c186bc984b 0x1b3434d4cf18bf2)))) (q (q (q (w 0x33d605680ca99e7 0x1d4a67bc3e5141d 0x214a67cc62d0f4a 0x1b1c34d4cfb827a) (w 0xd9267fc91719fb 0x155a680c13d07be 0x13942fe4d0388c2 0x11c6021847089cb)) (q (w 0x341609e83df03c9 0x341e1ee829106c5 0x1b64615829306cd 0x18aa684c72f0e56) (w 0xafa272c4e509c2 0x2382685c2830626 0x343621a84330902 0x96069802501a1))) (q (q (w 0xdca2e5c5cb0bf9 0x4f45824d0f852e 0x344607281b4960b 0x225a689c3890d49) (w 0x14342fe4d15811a 0x88c5794d17844e 0x3466099837095e7 0x346e2f185130c29)) (q (w 0x2a268ec6c50d35 0xba401684d903a6 0x662016c0cd01a6 0x2f020e9c087023e) (w 0x5543b742e98d92 0x1a4468e4d1f829e 0x348e2d085449a43 0x3496098800d0125))))) (q (q (q (q (w 0x11ea693c46717b5 0x15742ef8d298096 0x5644d14d2b8ab6 0xddc02481949a5b) (w 0x28b651685f89a5f 0x33a4cbc467132d 0x12a4054830519aa 0x17b45b782550802)) (q (w 0x1441a2837103da 0x329c5be847900ae 0x34c6295855d0ab6 0x662699c15f0ab5) (w 0x28942ae4d3580fe 0x12c3b74d3782be 0x34ee03d843a9a73 0x156c69ec4f108f5))) (q (q (w 0x1a3c299855d1a7f 0x55403f876e9a83 0x350e0c98199029e 0x8d46a2c155032d) (w 0x11943154d4780e6 0x1e4c4ac8b209a93 0x3536087876e9a97 0x353e3378abf0bfd)) (q (w 0x65a6a5cd4b0bfd 0x28b26a8c07302ba 0x11c0cc4d538aea 0x355e2108d558326) (w 0xd40cc842106b9 0x5640c94d598056 0x35765918a2c9ab7 0x111a6afcbc70c49)))) (q (q (q (w 0x352223c6cf0eba 0x2c8c2fb4d618146 0x43408c876e9ac7 0x359e4a889249acb) (w 0x35a610b85c70bf9 0x63a6b5c3fd16a9 0x32a6b6c11900fe 0x1dba6b7c0b30606)) (q (w 0x15726b8c16102ce 0x11442a24d738a56 0x4ac08b876e9aeb 0x1a445fe86609aef) (w 0x2dac3164bfd867e 0x35ee029829e9af3 0x2aaa6bec28306e1 0x1dba1d8c3b11852))) (q (q (w 0xdd41b980df00a6 0x36062ba87ac9aff 0x27826c1c1450a99 0x139c2744d858d8e) (w 0x18aa273c93508c6 0x1f3433344e99312 0x14f26c3c6bd1313 0xec45db4d898a56)) (q (w 0x8ec61484248763 0x3636228853c9b17 0x153a6c7c06b1a4d 0xfc45014d91926a) (w 0x3656181829e9b27 0x121a6c9cd931569 0x168435d4d978ec6 0x366e52f86bc9b33))))))) (q (q (q (q (q (q (w 0x1cea6cecb6b0d7d 0x4945eb43c7878e 0x36860b68d729b3f 0x368e141816706ed) (w 0x28b26d2c2e70195 0xd8a6d3c5790b7a 0x5142a74da984ba 0x61403587ec9b57)) (q (w 0x1cbc383819e9b5b 0x10a41c38a028e0f 0x1a2c47b4daf885e 0x23926d9c6c51b63) (w 0x36de47b8db58d12 0x18426dcc68d11c9 0xcc29f4dbb8d96 0x1a2447b4dbd8a7a))) (q (q (w 0x2b9e57381809b7f 0x370607d821d0b02 0x23b46e1cd1d1b7d 0x5bc0d2882d1b82) (w 0x2394099843302ea 0x156c07284311b7a 0x15bc2b5868f0ada 0x37161288dba9b83)) (q (w 0x15ac6de8dc311c9 0x85c6754dc38ade 0x1c441f681e09b8f 0x37264a085cd0fb2) (w 0x371c4678cfd1b7d 0x5644258dc311da 0x36f44728dc1101a 0x156c09980e50862)))) (q (q (q (w 0x15ac2b6856f117a 0x2144be4dc78d1e 0x77c105816f105a 0x20320b7c2050862) (w 0x6940ac882d043a 0x5be072816f1096 0x1fb24bec21d0bfd 0x16403582bf066e)) (q (w 0x5646e4884a9b97 0x66c2ad813302de 0x224c347856d0ade 0x20320b7c8bd1b8e) (w 0x10c20b7c16f1b82 0x23b42ad80e51b86 0x1a3c2b6856f02de 0x370634688a882df))) (q (q (w 0xd741ab83431919 0x370e07c8180991b 0x31526e3c2290301 0x25442a94c559b76) (w 0x160429c4dbb8baa 0x3842184dcd81f6 0x15bc6de853f1b9f 0xf844a84dd18ad6)) (q (w 0x142c2404dd38b8a 0x1da421984350c6a 0x375e34588a89bab 0x5245a985d517bd) (w 0x8e43084bdf886a 0x376e21a8daa9bb3 0x1b146ed8dd91019 0x377621a8a5911da))))) (q (q (q (q (w 0x2bca6ecc6c51bb1 0x3ec4a34af38b8a 0x23b46ec880d0436 0x24d4381879315e6) (w 0x6944168ddd0f12 0x18426eec56b0ada 0x81410b88ed0d8a 0x154c3c4871103c2)) (q (w 0x377442581490baa 0x66c21a868911ee 0x37761f0856b0ada 0x239244ac8950f11) (w 0x27b26efcddd1ba2 0x23dc6e08de18d8e 0x233c6e888e50d12 0x22f40b788e91bbe))) (q (q (w 0x373a0b7c56b0ae2 0x47c21845718242 0x171c1058a2c9b9f 0x49c22985449ba3) (w 0x378e1118a3a9bbf 0x1d6451d4de5873a 0x257621a895c9477 0x379e1a083430365)) (q (w 0x25426f4c27706b9 0x10d46f5ca590b8a 0x31ae63587889bdb 0x6bc01782451295) (w 0x177c5a4494b8862 0x91411c81ae9693 0x52421a8dba9bdf 0x31ae63585529b77)))) (q (q (q (w 0x10d42a74df1886a 0x3ac072855a9be7 0x2c2184df59bde 0x13bc1004df7802a) (w 0xef40d94df98c2a 0x8dc0d74dfb870a 0xbc41404dfd8486 0x380611b81929bff)) (q (w 0x3142701c1a11059 0xf1435b4e05886a 0x373e0708dce9c0f 0x10c26d7cdaf06b9) (w 0xd741ab827f0686 0x382e2d786b89c13 0x383607081270861 0x2252707cd9d0c55))) (q (q (w 0x380c4254e11828a 0x3bc49f8dc69c07 0x156c099845d0a82 0x16ac0d7800b0bce) (w 0x1a3c2958dbd0b5e 0x10c44798ded11d2 0x11746914dc787c2 0x1adc1c281b31c1a)) (q (w 0x1b142d08dbd0cfa 0x171c6f84ded8862 0x8b442583df0292 0x23a40158199040a) (w 0x4842d789f10a8a 0x385622e84309c27 0x14ac2ba8b0711d1 0x88c70a85410a8a)))))) (q (q (q (q (q (w 0x20340908e13105a 0x10d46f688ed1b8e 0x1ae26e3c4310336 0x13ac00584cb0cb6) (w 0x384e31f849d0932 0xe143468a351151 0xf2c51a4e158366 0x104a70ace151b82)) (q (w 0x38542184e178eb2 0x5bc4678dc711ca 0xf2c6e04dc7917a 0x38563628a289b83) (w 0x6cc09283cb1c11 0x5bc6e387cb0716 0x7146d74dc78862 0x19fc3e589ed024a))) (q (q (w 0x36e23e5c3c50d8e 0xbc2a14daf8b5e 0x8c46dc8e0d03ba 0x1adc33e86a3036a) (w 0x36bc1e286c70862 0xf143e58a351152 0x371c218816f11e6 0x1f2e28b8614836b)) (q (w 0x15026d7c6410d3d 0x18fc01386970cee 0x2a72704c45d1c26 0x38244708ab914d2) (w 0x1adc2ba88f3086a 0x38263638daf1126 0x23a2709c94d0301 0x8747044af195e2)))) (q (q (q (w 0x20346fe84289c13 0x23946f688ed1c12 0xe1c51a88a90d1a 0x6cc1c58385071a) (w 0x371c36381b5105a 0x24a0dac16f0862 0x36bc2a080c70922 0x109c214869f032a)) (q (w 0x3e47098930818f 0xd5c4f088a911d2 0xe3609e820b086a 0x12462ad84f10ab9) (w 0x23b4063838d1019 0x2b9a063c6c70b42 0xd5c454438d8866 0x4f4103838c9263))) (q (q (w 0x944214438d81f6 0x23942da838d101a 0x69c425882d018e 0x38400383870352) (w 0x1b1c07480e501d6 0x64a063c4d70aea 0xc1450f41a784a2 0x23cc4378429085e)) (q (w 0x90c11b81b08353 0x2784578438d8352 0x8140e2882d01f2 0x10d41ab81a91152) (w 0x156a0d4c38d101a 0x31c0d4438d8d1e 0x38436386b70d6a 0x124400a40c781d2))))) (q (q (q (q (w 0x1a3c07280eb11e6 0x7a60f481928353 0x24c24c7c98f1b99 0x2b9e4728a1f8d1a) (w 0x2bc607480e113e2 0x6a457885ab15cd 0x28f20d4c0e901c2 0x10d45834af1846a)) (q (w 0x85c1118e02960f 0x37b62ba8b071b8f 0x37b447685a115cd 0x23b2573c0e101d2) (w 0x2b9c35b86c51bd6 0x6a447483e1086a 0x2392063c0c7119e 0x3a40758a1f17fe))) (q (q (w 0x13c42f641a981c2 0x36ec474855b0aba 0xe744984a1f9096 0x1b043ec8759081a) (w 0xf84474838d0b76 0x287c0d0882d1bd6 0xf840d488ed1b8e 0x39407580e1086a)) (q (w 0x2ffc6dc41a981d2 0x19cc67e493191da 0x2b9e2d589f0943f 0x19cc0d48a1f119d) (w 0x287e2d789f08353 0x6c2063c1a9018d 0x6a61c283c51c02 0x2c1a6ddc581160d)))) (q (q (q (w 0x36ec472853f0aea 0x64c102823911da 0x20b407280eb01c2 0x2f7c4254b078342) (w 0x3502583c8cf160e 0x1b142f64dbb891e 0x70c0c88dbb0d2e 0x157427880e10342)) (q (w 0x394075868f0ab6 0x3840f481b09b77 0x394075868f0ab6 0x6a458388e91b76) (w 0x31c1c280e501c2 0x7a64c68dcc8353 0x23b41f0840d0ea2 0x20b40d8821b1346))) (q (q (w 0x23946e0868f0866 0x1574278801515ce 0x3ac07088f30ab6 0x1a3c1c2839101ca) (w 0xf2c5a5882c960f 0x2d2e21a868d1152 0x1e2410d83911475 0x28ee21a882d1b56)) (q (w 0x239451d81cb0a7d 0x38458388e91696 0x8745774a3b81d6 0x3e44988145086a) (w 0x2b9c2f380149263 0x23a434688e5071a 0x20b40d888a91262 0x28ec46783c5077e))))))))) (q (q (q (q (q (q (q (q (w 0x31c1c281a9101a 0x6d407080eb01ca 0x31e0b788bd11e6 0x27c20d4c4d10a81) (w 0x14fa0dac52b192e 0x104c46741a98352 0x224c15f8dcb0626 0x61402c8dd500de)) (q (w 0x28ee64b853e9263 0x10ec229827f006d 0x24c44708a3b01d6 0x1d643c2886f0506) (w 0x514381818500b2 0x1e2438681bd012e 0x6d447484351b56 0x66c34588a918a6))) (q (q (w 0x23b410e88f70b0e 0x10d40a28a9f105a 0x22a462981b511d2 0xd5a04bc8f70d16) (w 0x314c04b83911bce 0x25e47b868b1152 0x6d60ca81e70331 0xe140dec3571bad)) (q (w 0x28ec34280eb0366 0x23dc04b880d0ae2 0x24c60158198812f 0x1a140e58a351bad) (w 0x23dc22e85410a8a 0x31c04b84311c1a 0x6f2573c8bd02de 0x3ac074853f0396)))) (q (q (q (w 0x22f404b8e0d15ce 0x25e06388f702de 0x1032074c63b1c09 0x85c2fc41cb9962) (w 0x2bbe191841095cf 0x36da583c2151b91 0x252a04bc0c7012e 0x168c29f854501d6)) (q (w 0x15c634488e50ae2 0xe2c1c280e10379 0x6f62b881b1035e 0x69c0708bb10861) (w 0x1e1c3eb89ad119e 0x8e40f988e90a96 0x10d42dd81bd0bc2 0x15c6365869a83e7))) (q (q (w 0x23a4696852b1b69 0x26b43e987830a96 0x10d40de8571119e 0x2e1c47041bd91ee) (w 0x10c447481d31be6 0x4cc072815900b2 0x10d411c8193036a 0x2e5a0dacdcf0866)) (q (w 0x39468884310716 0x23a46fa8dcf0326 0x22a40da884b0baa 0x23dc0de81f30d16) (w 0x212c099896c837b 0x34344ae8df30926 0x18ac3d48aa10f0e 0x94430a869f09fa))))) (q (q (q (q (w 0x212a1c5c4350d96 0x1a2c5ef88a9036a 0x23a40f9838b119e 0x6d647b81bd0d1e) (w 0x9144708b3d1125 0xe141e986370c72 0x373c33c83571592 0x101434588a90d3a)) (q (w 0x1a7a0dec63511ee 0x6f446741f38d96 0x6d60da863503e6 0x383a0decb6b0c55) (w 0xf54216438b886a 0x10d40de86bc8927 0x5bc0da88bc837b 0xe2a063c097018e))) (q (q (w 0x1b2c467816f87c2 0x5142748df2836b 0x15c621a89e111d2 0x25c063880d036a) (w 0x5142a941b5917a 0x1a3c6ed88e89297 0x10d44a54b4b8d3a 0x2e1e1f086be9297)) (q (w 0x1f5c34f86cb119e 0x2d2a629c6350f0e 0x20340da8c530c6a 0x25e45e8097018e) (w 0x31e2ab80550ab5 0x14ac06385bb0379 0x18d434780971b6e 0x2d2e23c8558836b)))) (q (q (q (w 0x33f44674c5382d2 0x1d14145868f148e 0x18d44498e050f56 0x6d645e81b50c82) (w 0x325e347852b018d 0x1d0a688c6390715 0xf7c0f08dbb8e1e 0x27ba6e0c13d1a02)) (q (w 0x117c31241b5836a 0x14c2ae4a839506 0x37c41ef88ce9b8f 0x37260a482050496) (w 0x372e34e86350715 0x5ba6e6c2330c21 0x5be36588cf0c6e 0x1a7c34d867316c1))) (q (q (w 0x6cc6ee88ce96c3 0x2d8c1c283cb077e 0x5bc5b088e502de 0x36626e7c8ed001a) (w 0x440d9865b070a 0x376408e85e30ada 0x5140a4880d1096 0x38143d5874506ce)) (q (w 0x23cc32088930516 0x23b42d0816f001a 0x15b46ec4dd58c6e 0x71c0d981ad025a) (w 0x1a5c33986b7070a 0x5bc002800d1baa 0x71e47685a11b9e 0x348c33b86190d2d)))))) (q (q (q (q (q (w 0x71c4aacbff12aa 0x36e447685a102de 0x8020e3cdcf1152 0x348e0068def02aa) (w 0x36b26dcc06b0309 0x12026d6c205047a 0x18546e7c4fd0c6e 0x1e1438187691b5a)) (q (w 0x10cc21a8dab0f12 0x348c40681450bc6 0x6cc2f180b9070e 0x167c2d18011035e) (w 0x23cc2b5868911ca 0x348e476816f001a 0x1da46d68dcf0c2d 0x36ac3c487850e06))) (q (q (w 0x36b62198435028a 0x18442dd86370379 0x36b66d6880d0472 0x185c2b684ed0be1) (w 0x2f7c4674dd58c22 0x6ba6ecc84b04a2 0x66c2dd856d1b92 0x373c30641af9096)) (q (w 0x36ac3c28769035e 0x36b46ea8dd9101a 0x5bc0e388f71a46 0x23b40068433086a) (w 0x17540de41af91d2 0x1a7433a87e2837b 0xe2c449863500fa 0x1a2c1f088a91a22)))) (q (q (q (w 0x1b1436588f7119e 0x18fc34f41c791e6 0x348e1df8b628f0b 0x1e126d6c3e11a21) (w 0x23b40d788e1038e 0x25e45e8097036a 0x1b8a0d7c4510c41 0xa2c54f41c78516)) (q (w 0x37262e289ac8dc7 0x297c6e7c5c50d79 0x376621a8a591bab 0x25e0da88e9012e) (w 0x4ea0dac451169d 0x89c5564ddb8e8a 0x27f608e89fc9bbb 0x25bc2124de78a56))) (q (q (w 0x1e243a28c669bd7 0x2576425814912ba 0x31a633c67514ad 0x1ada6f6c6730cfa) (w 0x83c6e04def8386 0x37c610d840c9b83 0x183a2b6c56d13a1 0x83c20649d18a32)) (q (w 0x23a26fac3df1be7 0x35d24aec5dd12ba 0x14cc0764e038246 0x38160a9810f0686) (w 0x37da704c52f0a7d 0x2d2a6fbc8f30022 0x16542b94b4b82ba 0x383e2978bee9c1b))))) (q (q (q (q (w 0x37da513c5db144d 0x37da709c5db0bbe 0x22fa70cc5e30bba 0x1aca45fc14914a6) (w 0x133429e8a538cfa 0x1ec23e44c98992 0x1a7424e84950d1e 0x1a3c6e54e1b8c7e)) (q (w 0x212c1f08bdf11d2 0x183c6e28239119e 0x167c2d28db697bf 0x17c25efcbdf1b6f) (w 0x129430b89e10472 0x113470d4dc58952 0x3714252816f11c2 0x17c20b7cbdf1b6e))) (q (q (w 0x38444a54bdf93c2 0x37144f088e89b8b 0x8fc5ef4dc587c2 0x233c2dd8dc497bf) (w 0x36dc30b4bdf97be 0x203425484a517be 0xbfc3834bdf82de 0x34140f083a50746)) (q (w 0x83c6fa83d9160a 0x23a42f0884b027a 0x1d1438887831296 0x26b43ec87d30eb2) (w 0x1b2c47b88cf07c2 0x21ac2dd8bdf0d8a 0x2034250800111e2 0x2940ed400182de)))) (q (q (q (w 0x20b43f685a70492 0x10441c883a50652 0x1b1447b80971bea 0x233c10788bd07c2) (w 0x24ec68041db8d96 0x1b2c46781db0e9e 0x8cc30741db917a 0x33343a742ff8b4e)) (q (w 0x128610d840d07b3 0x212c17f882d074a 0x23dc46783e103b6 0x5bc40686c50d96) (w 0x18320b7c8bd0002 0x22f4000816f1b6e 0x5be31a862a8003 0x4ea0edca23086a))) (q (q (w 0x76c34f4707828a 0x8fc70c861483b7 0xa2c4678b9b1096 0x143c337486b9b5a) (w 0x1fb446788f18652 0x212a4a5c24f04a2 0x154c6fb81490bc6 0x185430b85bb0ace)) (q (w 0x23842b8880d1296 0x23a4435889312ea 0x1ea43d3878713c2 0x445e84350c56) (w 0x1a7c31a81db0f66 0x177445f884a83b7 0x197a2b8c5bb086a 0x188c1aa886b85ea))))))) (q (q (q (q (q (q (w 0x9dc34e86750cf2 0xe2c68886351126 0x15cc2c98db48717 0x22a41f0838a917f) (w 0x1b143658db3119e 0x645e800103b6 0x3a20edc531018d 0x22f4470894b9446)) (q (w 0x26b43b18d0c935b 0x10c24d6c00109fa 0x18f44d64b058222 0x36b446749ad91c2) (w 0x26b431f86970d96 0x252c3b149ad917a 0x1fb431e806d0906 0x37dc289851711c2))) (q (q (w 0x120e27e8433086a 0x25c3398677117d 0x445e8483135a 0x120c68e88f68907) (w 0x3a44e9866a917f 0x23843f6863d064e 0x194c6fb85130a2e 0x25c45e86b30ae6)) (q (w 0x32d204bc6c509fa 0x18f419380e900da 0x144c28b88e10fda 0xa2c04b85951bee) (w 0x23dc45f86730cee 0x25e00088bd0906 0x23a4241c5711bed 0x22f404b8e1309da)))) (q (q (q (w 0x384c4ae40978002 0x31541c588a88ae3 0x1b14303860b1b66 0x15c4305c69b0717) (w 0x182a2b8c001117a 0x22f42b88df709da 0x2a8468645718002 0x182e31b862b0f52)) (q (w 0x2382335c43508fe 0x427e866b12ea 0x22f41c580971126 0x13b424140978002) (w 0x15c434788e9012e 0x19aa04bc001117a 0x25c28c88e109fa 0xc9433740018002))) (q (q (w 0x10d46ea854a812f 0x46ec88ec8717 0x18dc49b8d0c8907 0x15c6470850b124a) (w 0x288c32080e91125 0x238431a8d0d0ec6 0x120c47488bd13de 0x120c4f788e881d3)) (q (w 0x19ae35386cc8907 0x3a4241c63f0905 0x142c24188e081d3 0x600088ed01d2) (w 0x3a647084350c15 0x27c2241c1211609 0x114424a460b823a 0x22fe111840c917b))))) (q (q (q (q (w 0x24de03c80850861 0x159c4a5c47b0aad 0x25760d485b7095e 0x36224d6c12313e1) (w 0xa0c1544b0588a2 0x2f7e298855a9737 0x34aa62ac34706ed 0x57c34989370a66)) (q (w 0x37fc31049378002 0x383a65ac6810c4a 0x1ec0cb4d018222 0x2688c15b1a1b) (w 0x17142b84d2b93ae 0x15c60008d2111da 0x212a697c15b1a5d 0x34bc5c68157037a))) (q (q (w 0x1504342852b11d2 0x6f6000869110de 0x1d644678325081d 0x1eac102841d0752) (w 0x15c4317819711ee 0x23a4141804907aa 0x1a142958a2506ea 0x40ad8691086a)) (q (w 0xdc420e8d308753 0x12c02b8601032e 0x56c3488da1192e 0x23a42b88db09b5b) (w 0x20b41d4853d1b5a 0x48c08e84311152 0x18d40de81110242 0x224c00086910d36)))) (q (q (q (w 0xea62b88dbe837b 0x233c6d6c325141d 0xdc410283d5083a 0x11ec0258057032e) (w 0x15742ad85bb09e2 0x36c6000815f1126 0x15641ea85bb1751 0x2e343428b7d06ea)) (q (w 0xea4474815f1b62 0x1a6c31f81bd11ca 0x21bc21a86910c82 0x6f669586350002) (w 0x1a724e5c9cb06f5 0x142c0744ba98c6a 0x36ce02b84829a57 0x14f26dac68506e9))) (q (q (w 0x48c1ac4db78b42 0xac01981949b7f 0x93c49b80929b8b 0x2ddc0ca81930916) (w 0x6f40af8dc50862 0x12c69b448b8002 0x17b249bc6930092 0x2d4c4254b778952)) (q (w 0x122c11c895911d2 0x7142428a3b0ec6 0x14fc07680590ad6 0xd1c29781950326) (w 0x10cc21a84310906 0x1144470845d0002 0xf5460940ed837a 0x224c1b8876d064a)))))) (q (q (q (q (q (w 0x1e40248205090a 0x10d40ca819300b2 0x375a0e2c0010866 0x1a9c07681c50246) (w 0x3b60de845111c2 0x3b4000863513ad 0x1b2c69588ec81db 0x114447086910d36)) (q (w 0x3b44678001037a 0x7162ad88e881db 0x37da241c6931675 0x14fc0d484f10b32) (w 0x1a4c295855b0aba 0x122e07688f70002 0x157447484510ae1 0x37141a3843100ae))) (q (q (w 0x43488685037a 0x7122b8c0ed11ee 0x14444d085bb0b8a 0x2dbc6a387ed0652) (w 0x88c2b8837107aa 0x22a4218882d073a 0x1a1419f834713fa 0x348447681bd1b8a)) (q (w 0x43488cfd119e 0x29620e2c0ed11ee 0x15c614184350dc2 0x14ac2ae8db30915) (w 0x3484476857111d2 0x407688f70d22 0x24dc69881968917 0x23a44a88a588ae3)))) (q (q (q (w 0xff442585cd0ae2 0xd1c0e2843105b2 0xddc4fe83d5068a 0x23b42458a2506e2) (w 0x1a446908cfd1b8a 0x4479886f086a 0x2ea407688f7037a 0x21b2076c0010d22)) (q (w 0x443780ed08ba 0xea447240ed837a 0x18142f641c581da 0x1242ac819703da) (w 0x28945c6837516fa 0x1a6c3208db10d0a 0x117c25284a90d3a 0x714474815f1b8a))) (q (q (w 0x1a4407681bd10de 0x1a445c040ed8002 0x3b600080ed037b 0x71613b810f06b1) (w 0x1dda1d4c27714f1 0x2434008800b002a 0x43c08f87768863 0x9dc1a083548917)) (q (w 0x1fb619589c08ae3 0x21b626285630945 0x25461f383eb13bd 0x20aa4d0c0350501) (w 0x145427d49c18796 0xcfc094835889f7 0x34ae31b8d489827 0x34c611582170fbd))))) (q (q (q (q (w 0x1ec252dc22914b5 0x206c0058011002a 0x2ce606f8b389a6f 0x289e2ca8531144d) (w 0x421c3c3870365 0xd926a4c5130a32 0x36ce49d8db1828a 0x370a6e2c38305b1)) (q (w 0x9c15c4dcb840e 0x5544fd4dd58062 0xe1e1c381fa93f7 0x17f25e0c6c71781) (w 0x15626ebc50d042a 0x167c4d34dd982be 0x52c144826c934f 0x1cbc39586d90e2a))) (q (q (w 0x291c39e8c3a84db 0x37de2e2854c9beb 0x37fe1b387430f0e 0x30ea6fac3251be9) (w 0x119c192862f0f42 0x2222317c25d0c6a 0x291c4334e0f8d12 0x384e34488769c23)) (q (w 0x1afa70cc68b10bd 0x30ea70dc7450fb2 0x293e1928411149e 0x38763a7895916a5) (w 0x5b40b28bd70ec1 0x33f270fc33f10f6 0x37c3b04e218d22 0xedc711cac506ae)))) (q (q (q (w 0x19845fe8373052e 0x1a4419f888304b2 0x37566ea88f49c4b 0x389e0238641057d) (w 0x389c3b080df11c5 0x47c5eb4dd59baa 0x56c0a887611c53 0x18e461d4e2b867e)) (q (w 0x83c208875314f6 0x216c1928e2b1002 0xc14433883f1baa 0xfd45ec83fd0612) (w 0x33a26eac3d50d22 0x3854400887f041e 0x20fc1c483570236 0xfc4433832507f6))) (q (q (w 0x9dc42d827d05b2 0x220c6ea83b706aa 0x30ea1c4c33f04b2 0x10443a98a7b1752) (w 0xe244108209064a 0xfec1f8883f10ce 0x9f413b82d910b6 0xf546ea83b706aa)) (q (w 0x1a4419f888304b2 0x86c1928b028713 0xe441df882110ce 0x37c3b08ac51526) (w 0x216c0998bfd01de 0x198471588011c4a 0x25ec41f4dd58712 0xc9410d81611c3e)))))))) (q (q (q (q (q (q (q (w 0xe4443388210ec2 0xd5c63f8a0917ae 0x216c19f8bfd1baa 0x198471588011c4a) (w 0x4943b043898712 0x86c41f882102ce 0x21ea6eac0df041e 0x59c0b6883f17d6)) (q (w 0x37c09981250ec2 0x32ae65581809c3f 0xace02982b31c4d 0xe946ea8e1d0819) (w 0xe244448e1f1042 0x2ff41ea8167107e 0xae26eac16d10f6 0x4ac7094e1f85ce))) (q (q (w 0x37c6ea8e258ec2 0x18b26eac3891112 0xc945ac8e278f42 0x2e0442d88730c72) (w 0xea6348825d0752 0x38ae0378cd118f1 0x31e21d4cdd50751 0x38ac4394aeb95d6)) (q (w 0x81c4eb86350c7e 0x9fc3b08161107e 0xef441080530266 0x375653c83a910ce) (w 0x3892715c50b14d5 0xe244448dd501be 0xcfc0298e2300a6 0xb6413e83549bab)))) (q (q (q (w 0xdcc1fa83f1157a 0xcfc44182591baa 0x37561d488670d22 0x14c1598d93057d) (w 0x37c3b08bfd008e 0x220c562835706aa 0xfd468742b3867e 0x375442d82b3157a)) (q (w 0x220c12c83a910ce 0x384a159c691067e 0xed45a18889022e 0x2f644418abd0cc2) (w 0xcfc159838904b2 0x190416043a98d22 0xea43b080271a1f 0xed45a183770536))) (q (q (w 0xb9c1c48abd067e 0x19841c182d905da 0x1a441598bd904b2 0x2bac0c343a99106) (w 0x18d431f887300de 0x3bc1d4885b0d3a 0x219c4108b430436 0x220c12c8abd076a)) (q (w 0x1a4419f8bd90712 0x293a1c4c2b30cc2 0xbbc5fa43a98c6a 0x44c16c8a030ec2) (w 0x20fc41087e107f6 0x814107821b044a 0x216a177c88304b2 0x33a1d4c2ad0752))))) (q (q (q (q (w 0x1a720e6c0d3039a 0xd541bb82ef0752 0xcfc1c48357158a 0x19843488bd907aa) (w 0x9f416c42ef8566 0x1984177886707e2 0x1a441598bd904b2 0xcfc1c483551106)) (q (w 0xbbe12e8bcc8567 0xf545aa43899446 0x2d4c35f83a9907e 0x97431687a70faa) (w 0x1f5455b86609043 0x18b443d87a702be 0x2fc431a88671042 0x1a4419f825d0d3a))) (q (q (w 0xea2410c2b31002 0x1f5435e86bf0b9a 0x18d412e862d0f4e 0x21fc1598801067e) (w 0xace348869d1042 0xea66df861d1785 0x30ea410c12b11dd 0x4fc5f548ef864e)) (q (w 0x2bae0348186949f 0x291a6c9c6c513c1 0x1e9c3164dd584ba 0x9743164e138e82) (w 0x3842712c6351c47 0x1eac3a28b63077e 0x974362869f1c4a 0xd62708c2b310c6)))) (q (q (q (w 0x9dc52b4e2d8d0a 0x38c6362869e9c5f 0x216a719c6350d3d 0x278443d4e358c82) (w 0x1d043d38e249c6f 0x1a7c12e814506ce 0x792712c2b310c6 0x1f840a485c7017a)) (q (w 0x81411b824d107e 0xefc213842f07aa 0x384443f82b310c6 0xc9443340bd8626) (w 0x1c3c1538c3b017a 0x9743a087430e42 0x18d46d7885b04b6 0x2f671288010d3e))) (q (q (w 0xefc213c2370851 0xf5441f8dd510ce 0x2f41b38da90292 0x2004159886304ba) (w 0x295a05ece371c4a 0x1b1c05e470f8d02 0x35e66bc86be817b 0xacc43183e104ba)) (q (w 0x21ea712c0bd10ce 0x21fc36185c513de 0x1d143ec86351c22 0xf84712825d148e) (w 0x2f443382b310c6 0x21dc7178872817b 0x1b1c6fa88669c23 0x29f43374df584ba)))))) (q (q (q (q (q (w 0x38961f08e1a94fb 0xacc431825d148e 0x38de269845e9c5f 0x383a679c68f19e5) (w 0x389c63c4e0f817a 0x974320885b00de 0x16ec35e4c798c6a 0x1d843ea8c971c73)) (q (w 0x18b46ac83430f4e 0x20040918bc30752 0x383c43b852b18f2 0x1a6c34e863504ba) (w 0x1d8671788670d1e 0x1a743b0863f10e5 0xc3c41f47618d1e 0xd9c47781490fc2))) (q (q (w 0xbbc3d587450e3e 0x190431f885b10e6 0x1b2c441825904ba 0x1d8443d81f30c6a) (w 0x218a12cc2b310c6 0x96443382b31baa 0x31e63ec8b869107 0x9644338e251105)) (q (w 0xbba12cc2b310c6 0x220e31a87410f4e 0x514400813312e1 0x9741b38149107e) (w 0x1d8443d82b310c6 0xa9c1c4871a8567 0x97444182b300b2 0x18d43b0887b04b6)))) (q (q (q (w 0x662159c63f10e6 0x18bc43343898246 0x21ec31f88730566 0x2bf2159ce350ec2) (w 0x19e46df483f84ba 0x1e9471148838d3a 0x96443f8dcf0fa6 0x1a7212cc76110f6)) (q (w 0x384442d47618566 0x19d431c86370d12 0xacc05e88890ec2 0x171454a40bd84b2) (w 0xace2978ca484b3 0x15c23b0c2371bd5 0x8640c34afd875e 0x375605e8e18994b))) (q (q (w 0x31826f5c4cd0c41 0x1a3442f4c618afa 0x18bc4394e0f817a 0x291c0f988668c5f) (w 0x3bc1a787331276 0x1adc29f88630722 0x1a5c33986770d22 0x96c12e86c50b42)) (q (w 0x383c43b80bd10be 0x1a7a05ecdd51112 0x96e6ea88890d8e 0x2a5242fc9d710c5) (w 0x21fc2e2885f04ba 0x2f612d8867017a 0x256435e425b8c82 0xc9461d871b10bf))))) (q (q (q (q (w 0x219c2e2825b10b6 0x2224690887f19fa 0x1a4405e86351baa 0x2f431f862e90ef) (w 0x1f84126842c8c5f 0x23bc40083d50626 0x1c7c41f8da91876 0x219c17787ab0e8a)) (q (w 0x37d431f862f10e6 0x21dc431825b10b6 0x375444480bd0c6a 0x96e2768616817b) (w 0x2222177c3e50819 0x288c316462f9baa 0xc947138c3a8fc3 0x190442d8cfd10ce))) (q (q (w 0x2f443d868f04ba 0x1a3c34e862f0c6a 0x66205ec0bd10f6 0x164153425d810a) (w 0x200601a845e8c5f 0x1af241fc52b17fd 0x10741b8485b96d6 0x3b44064863832e)) (q (w 0xe36295838c81db 0x1322245c1230915 0x1a3c4d144c98996 0x219e3498da0901b) (w 0x30b2436c64910d9 0x83c68248738c72 0x21ee0068d4090ef 0x1bda43fc12314a1)))) (q (q (q (w 0x85c67446f78c92 0x23be0198d589113 0x27ba273c5d309cd 0x129429349a38c82) (w 0x12bc2f745278a52 0xd0c0e245298bd6 0x139e28084e6838b 0x17ae2bb857d0945)) (q (w 0x3de05e80f718b5 0x17be5bc8a731021 0x111a528cc631175 0xa2c1b34447817a) (w 0x2a562d4882a94e7 0xea25bcc4d30d75 0xea634d86770cf2 0x153a4a6c94d1b55))) (q (q (w 0x602616c4670272 0x190415d494f929e 0x316e233862a9877 0xa52631c1450305) (w 0x4e42a64ce9807a 0x3400281309a0b 0x4e42368a748263 0x29d605e854d0a96)) (q (w 0x33926a0c4670a9d 0x8b40d94ce58256 0xd9a6acc2010406 0x1bc40834da1828e) (w 0x34d2083c0bd0d9e 0x43c0c94d35823e 0x9440cc4da982a6 0x8dc4ae8bdc9bab))))))) (q (q (q (q (q (q (w 0x140cc8dbd032a 0xefc19f8679010a 0x48c13a835d077a 0x2576410868512c6) (w 0x12cc21b85b70a85 0x17542a64963894e 0xa6415c4df58292 0x5540a787c09c1f)) (q (w 0x37a60918de89c23 0x1e43f68e0f05b1 0xd0c51d8963096a 0x9dc1ac82630d0a) (w 0xeec1df83af077a 0x25764ae81231bd2 0x258e3ef8221103d 0x258c10582150fb9))) (q (q (w 0x240c61487f092c7 0x1f1a6f4c50b0a22 0x1fe4008800b002a 0x96e12d86109c1f) (w 0x199c33782df0ded 0x26164c286bc9c33 0x388e1f08cb10815 0x76418682f31b89)) (q (w 0xbce0fe89c703ae 0x15624e3c11711c5 0x15626e2c05300ae 0x1b0a712c0470096) (w 0x173c35e4b6796ce 0x147428b800a9c5f 0x38ee34085429c6b 0x38f609f820f0309)))) (q (q (q (w 0x38fe2fe84bd0bf1 0x1b3a5c7c0bd171d 0x2f436d46cf817a 0x1b4e05e86d28db7) (w 0x1cba36cc0bd0db1 0x2f4398472f817a 0x1cae05e872a8e63 0x1c9a36bc0bd0dad)) (q (w 0x2f40a64727817a 0x277e05e89de829b 0xb1264dc0bd1935 0x2f409a42c5817a) (w 0x321605e8c84826b 0x322a001c0bd0005 0x2f46154c8b817a 0x342605e8d089857))) (q (q (w 0x9b24a8c0bd12a1 0xf946f940bd817a 0x37ce08a876e84db 0x1e2a720c64113ad) (w 0x14343fd4e438e5a 0x32a43ec4e45920a 0x391e1f28b211953 0x1c6414a4e49842e)) (q (w 0x142c5b342958e56 0x3936285866e9c97 0x1f02727c5c50d85 0x246c00a800b0022) (w 0x394e36d84a29ca3 0x103420983d71935 0x2ed61118bb49cab 0xd545df83430f61))))) (q (q (q (q (w 0x2de62688b789caf 0xaea72cc4cb092d 0x20ca72dc2bf0052 0x6ca72ec10101f2) (w 0x120a075c0eb0ade 0x11ec2ac448382be 0x83c09f894e8adf 0xdd414b8a909cbf)) (q (w 0x29a548c69106e2 0x26dc49142f785ee 0x394a4dbc3df06ca 0xcc0cc4e618882) (w 0x2b9a731c45f0056 0x4842a24e658afe 0x9c24b4e6788a6 0x1f4a734c4530a8a))) (q (q (w 0x1afc1528e6b94f6 0x18e4737c28b1cdb 0x192c32886b49ce3 0x188440086229ce7) (w 0x2006327864b0956 0xd5c64686851785 0x243273ac1231aaa 0x248473a8e778d12)) (q (w 0x105420d84191ce6 0x65c06f8198882b 0xd8c39e82a89cf3 0x16415b88a10516) (w 0x100a15bc6350626 0x65c73c874d02aa 0xb5c169835f056e 0x106c34f841907aa)))) (q (q (q (w 0x5440ad874c8807 0x39f64f288ca9cf7 0x2432201c41b0806 0x6640908e7f8d1a) (w 0x106c1b7869a9d03 0xdbe20c84031762 0x232c34f82b71d01 0x10641ea840306de)) (q (w 0xade20a88b70836 0x6ba1b7c28b06c5 0x2b920d7c64f0c96 0x386c6d844038516) (w 0x1a64465868f122a 0x34dc1ea86411836 0x12ac25884b5056e 0x18fc31144158836))) (q (q (w 0xa945ac82671206 0x272420cc64f0c96 0x272631c83d50516 0x2d6c740c9e11939) (w 0x1afc48187d30f06 0x1a4442b86990c7e 0x12ac4e488cb07ee 0x22841ea84b50962)) (q (w 0x106c15b8d37082a 0x12d425884ab0626 0xa2c1b988ca856f 0xd2434344158506) (w 0x48c090853b1cf6 0x66473c81971cc6 0x106431f86951036 0x99c02c86230c4e)))))) (q (q (q (q (q (w 0xb5c32882a50552 0x18e4327864b0956 0x48473d453b9142 0x1bc40d81991cc6) (w 0x16445084ab1206 0x1a4420a49c98c7e 0x272431189a1067e 0xdc4327864b059a)) (q (w 0xa0c450828b1196 0x6640188e7a882b 0x18fc481806f1036 0x16420a86210c4e) (w 0x232c1b8864f0c96 0x105614188a10516 0x171442b816b1939 0x39446f48b690b9a))) (q (q (w 0xb5c44383130d96 0x18e425a84b10956 0x1c0c0c149a19142 0x188c31f89a09393) (w 0xdc420a82ab04ce 0x14ec141828b1196 0xadc327864b0626 0xade21188a10c72)) (q (w 0x37a420ac68f1701 0x39443378dcf193a 0x1c7c4ac87bf0d96 0x221c18982b70e36) (w 0x12d425884ab05ae 0x252a15bc8a10c72 0x221e3478c970a56 0x6ba4a5ccbd0c61)))) (q (q (q (w 0x195c4ef49a18c7e 0x18c43d0841896b7 0x2e3c73e44198c72 0x24543c2890308ce) (w 0x23cc323831313c2 0x39fa65ec2b71142 0x194432586b30b42 0x142c54487bc9bd3)) (q (w 0x26844814e7b9c9a 0x39442da85c51cf6 0x15d425a84b10956 0x1acc31c8de90b6b) (w 0x22dc74086510c96 0x248473983c5077e 0x12c42558313197a 0xade15b88a1096a))) (q (q (w 0x39ca4d0c29f06e5 0x35ec1ba4cbd8d8e 0xcfc4d04d7b86e6 0x24824d0c69117fa) (w 0x2dec7394e7b8d12 0x1c6a73ec2d31242 0x372a373c2a90dce 0x16842da4e818e02)) (q (w 0x1acc189868d121a 0x32f41e286510c96 0x278448a8e7d116e 0x1b1c71989210d8e) (w 0x119c24045b59242 0x27bc21f8915197b 0x193c32586410c42 0x143c33787b714ce))))) (q (q (q (q (w 0x36bc15b4e7d8c6e 0x2434365895c9d07 0xadc3458689116e 0x33c2742ce830b6a) (w 0x39442bf85c5044e 0x1054365890d122a 0x18d431b8903035e 0x6be25a84b10956)) (q (w 0x2da42e289ef1939 0x394448185110c8a 0x12c425586cb1cfa 0x3a1469b81af096a) (w 0xcdc70785b51d06 0x12c42558313056e 0x1a415441af896a 0x2484705883a856f))) (q (q (w 0x382e0a3854c8b6b 0x3402a80511ab1 0x43c0a781929c1f 0x14c0278d589cfb) (w 0x14c5ca4d59801a 0x8a40a28cb280a7 0x192c13b8622972b 0x3a0e45b8cb38c9e)) (q (w 0x36f2742c52b1b6d 0x1042743c5a10a56 0x156a744c3e5041e 0x55c4b64e8b944a) (w 0x3a3e0ab83709d1b 0xe441ce839f0b69 0xda22dac64b0ca2 0xd0c1aa4e918a92)))) (q (q (q (w 0x3a560b583709d27 0x3a5e1c9839b0e61 0x39ea74cc9351249 0x24545ca891b0d8a) (w 0xc4c34f869d0d1e 0x2e2a5cac1af11ba 0x38c48d89f10452 0x1a1c40685bb0692)) (q (w 0x215c347852b071a 0x51409e899b122a 0x102c71187570266 0xb5c32888b70b6a) (w 0x232c1f083130c9e 0x243465981af11ba 0x38e4eb88cb172a 0xd5c35881d107a5))) (q (q (w 0x48c4b982b10332 0x6bc16b82cd1106 0x1a7433c86770d3e 0x1b14727891a8563) (w 0x1d3c4ac868b1242 0xac445b85b50816 0x275c48a88cb07c2 0x6bc46e831313de)) (q (w 0x38c40d8e7f0d3e 0xb3419c40e39d06 0x232a0d7c1af05a6 0x38c0d742b193ae) (w 0x8a40378ca281c7 0xd261458a46859b 0x20ea1e9c2290821 0x4343a64b8b8236)))))))))) (q (q (q (q (q (w 0x1c5638a872a972b 0x388e107813f125d 0x393473fcccd0f65 0x38c32081ae9d07) (w 0x215c74a88ca81c7 0x6be1ea83e507c2 0xd5274dc2050821 0x34a40c84e9d8cf2)) (q (w 0xf5468c4e9f8aba 0x3a463a28e909a33 0xa7c14e805710cd 0x371e02b8dc6853b) (w 0x104a750c05708f5 0x3a6438d4ea3869a 0x1a2c45b4ea58552 0x28e651c8db09d4f))) (q (q (w 0x19dc33c89331475 0x39ea754c69d0246 0x3a9a73dc69f0d8e 0x12d473d890d1d52) (w 0x1a7c36586c71242 0x360c1584e7b9036 0x17146e787d30f06 0x1a7c365891b1cf6)) (q (w 0x39ee4f789149b07 0x48c1ab4d839b06 0xe442da88b71d53 0x1f641118759081a) (w 0xf844fe86c31076 0x1a7446586770cf2 0x17146c188dd13ae 0x1b1448d89ef122a)))) (q (q (q (w 0x1ec3a645b58d3e 0x64c0cb8bb101c2 0x20ec42b822d03fa 0x153457981330292) (w 0x1f4c3eb87831336 0x232c1ff83e10d86 0x2434400869d0d22 0x360c46e82d705a6)) (q (w 0x171425a84b10bd2 0x1b1448d89ef122a 0x316a2dac5b50d3e 0x142c4c245e99446) (w 0x1b0a486c5c51003 0x3ab61f08eab9156 0x3ac62e28eaf828a 0x23742da881b0562))) (q (q (w 0x1a7c362891b1b06 0xc9445042b19cf6 0xd5a2dac40b1966 0x19e41c883a51716) (w 0xac4490868b116e 0x22dc2da8d8311ba 0x1afc3ec87590d16 0x237434888cb07c2)) (q (w 0x1a7415889211b06 0x2e2e49a8d408b6b 0xa2c45b8cb31141 0x1f643a283690d16) (w 0x24541f081450d7e 0x1a74348868f1196 0xac44908d8311ba 0x2a22158c5b51036))))) (q (w 0x246c3d485c50a16 0xa2c2338de90c62 0x190431f88a11206 0x1acc2ba82b10c6a) (w 0x232c48a86510c96 0x22dc67e86910d1e 0x16d63638e73077e 0x2a26145814517d9))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,207993875794555023565875363844),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(18,7674638256168252850309),(22,66800826099900788803485832),(41,91819959591047),(65,1044947826981871749),(75,1657381842846228521),(94,421967749017640905964235219188644524998660),(99,1108007568553951367),(113,1925297),(116,13422428227),(117,116010960257179),(118,548888),(123,14942159953224739758086),(131,163423802254450952530827460612),(152,954862087519248519),(154,983009019136208714960300400665),(157,170428664832022),(166,212945636025492529259076435972),(183,24026882118),(211,1013416029299327124),(212,117112082899092),(215,1058464121072656447),(218,118211795820692),(222,1646775),(224,837758051981418645),(226,99517144965267),(227,3579060201954503745577),(228,547232368000732618430704918670),(229,2398355985748178763798),(230,62870636581021727692275848),(233,905323041642455173),(237,1108007568822427783),(244,15385021453371428806681),(249,15571099841),(300,436896996973273126),(301,1153045214430617760),(302,761196308224704645),(310,1441187618913247257),(311,1315079681447600132),(320,810742502202318980),(322,170427993677865),(324,1396146123806261255),(330,262460819745340580137078677510),(334,968391029551333543),(335,95668787273862),(336,100067236438150),(344,1925352),(345,117111478722707),(347,89464347790445215167488017),(354,307041168527758110209454997532),(358,2109610781212689651809977171755033),(370,864788446912512165),(372,76472859994752709356159124),(375,1441187618913255455),(377,318541185977412686956187226029941211709588),(379,1067465272343003277),(383,8302034746649542385821),(391,77379886400857008009109649),(420,170428664832041),(432,19647332212727234408218646),(439,170428463505449),(440,104465886920854),(444,2892073),(448,1878035133500973082),(451,4503234731599910820776388678795406),(452,959366237170901128),(453,53332622893123),(454,122060220833942),(468,1153049612007153817),(469,990909030104211613),(472,77379886400846562447302801),(474,8633927506343123763357),(475,9335106447525834768546),(476,9335106447525364908189),(480,8633945525139679756445),(483,100617462063261),(488,9298023808193998979227),(489,11806353092076257017881),(492,2629694),(500,210013029621791),(513,18740379530540038844760072),(522,1761481),(524,8670284993008436035609),(531,9445602264933595340953),(536,981901280825409620),(539,887298196832829572),(540,896305396087570564),(541,950348591616016516),(542,124804368744580),(547,22972247214609227875139588),(548,1459212463857246212),(551,1044949476249747589),(559,954875284611965060),(568,12027664488512367419431),(570,7674777890300112208007),(573,113263121064070),(574,117661570228358),(577,999917329071923353),(581,815235655193903188),(584,1108003719927685270),(585,1153027619291398207),(592,292768064666312729),(593,15053020595190753755202),(595,923326993851793540),(598,932334193106534532),(601,986377388634980484),(603,119860593524899),(612,1153060607123661005),(618,887303695062114436),(626,13209454081025988223008),(627,227054990254153),(628,23019192390),(637,71939277553794800009076881),(659,123159329702032),(660,123160269340830),(669,89469993336374727784398886),(682,7933050320630171631750),(684,122060220711062),(687,1013428127551529110),(694,1153045214363123867),(695,8191322755910046236806),(696,103366643851433),(730,16980467905),(736,12986944727088862855199),(741,12986944721041146249247),(756,227056131170377),(757,123314344747336099095494722),(759,900803498021822473),(773,990910129816969369),(791,10921089541962360733732),(806,1958094),(812,1639378441399271468),(815,138554371571884),(816,104465887043734),(821,141302278127741),(850,138555311210682),(853,77682819070750989487849650),(871,1751936540138848260),(872,138550545711189),(873,1787965337157812228),(874,67102393593621030745907350),(875,1751958533056086060),(876,1823994134176776196),(877,1842008532686258180),(878,7748447747163028619411),(879,468426042454237225),(880,188573224058918),(881,391851654179528726),(882,3547445),(883,31434100668023791245508616),(884,3252489),(885,3318029),(886,3318031),(887,3547409),(889,3252501),(890,1139527817807437981),(891,37480722203628425615786028),(894,3449113),(896,3514649),(897,3547417),(899,1396163717603188761),(900,3350811),(901,3416349),(902,3547421),(903,1044952225699930276),(904,3547423),(906,1319612968828518444),(908,3252519),(910,2531625),(911,3547433),(912,3481897),(914,15975348768584749072392),(915,1769972931565568044),(916,14352044320389790793794),(917,1783483730447679532),(918,14794766178158820032578),(919,1819512527466643500),(920,1842030525603495980),(922,2531609),(925,103366375415981),(926,2548009),(927,3449143),(930,3547447),(931,14942340130748496445506),(932,1585320401255530525),(934,129202415255684),(940,3547457),(941,3252549),(943,3252551),(944,579414275993122874328551252121),(947,3023177),(948,3481929),(949,2941257),(951,756685010740740136),(952,12950091770787864870978),(953,14610298737421724516418),(954,900800198816596040),(955,954843394345042004),(956,864771401797632064),(957,1134987379439861884),(958,12581147876616525348872),(960,2810177),(961,3449175),(962,2097353),(963,3514711),(968,963850593599782998),(973,1932097572764778528),(974,819735405523927094),(976,2941225),(978,3449191),(979,3481959),(982,436900847075967008),(984,684627416702812184),(988,3481969),(989,9445746393866908729503),(992,1008886589873487968),(993,118209782243481),(994,810728206269186100),(995,657604719426961424),(996,3121473),(997,9445746397715132317841),(998,3137905),(999,53331683188767),(1008,27716812838),(1009,9298212979719380738184),(1014,8633945523490613698722),(1015,7933045808234115694745),(1024,53332622778400),(1030,1013428127752511638),(1031,38884340957047103400135936313234882695),(1040,959366238378991749),(1041,106115020120092),(1047,1134992872366907445),(1055,1139534415213011092),(1062,711649014467035166),(1069,2941022),(1071,3383390),(1073,77680605177702377904586888),(1075,968391031162069127),(1077,138554371571901),(1078,15053034108739421585474),(1080,1396163717603188767),(1081,24025423913),(1083,86441664383096057816621070),(1085,118210922987667),(1087,66498779207020608142491780),(1089,1044952223686361241),(1091,999917329072111816),(1092,53330676416543),(1098,188570405363734),(1109,210560637919254),(1118,1044952225498603718),(1119,11806353092076257116189),(1128,99516809379987),(1137,99517144924307),(1139,7859069664260307075112),(1141,900818887359651892),(1143,9482513769128321556613),(1144,1657381842376466449),(1146,824258248953725061),(1148,810733703222796349),(1158,53332153016352),(1169,11806208974138932191261),(1170,188022797295689),(1171,2892057),(1172,1107989974220185750),(1173,846776247090651269),(1174,210013029589023),(1175,28412966809682178847457288),(1176,887297097791078533),(1177,869294245831483545),(1178,3383639),(1179,968374535467376775),(1180,28412966823212770012610568),(1181,3383607),(1182,2029313002488157380616),(1183,154485544902678),(1184,210013230915615),(1185,3416445),(1186,51509734935509093791482097238045409284),(1187,10330568524683647590420),(1188,7859263343234412232836),(1189,13208868674100882374694),(1190,1265559328744988697),(1191,3468379716618840883220),(1192,262470492037476332793527459884),(1193,8302039248048467902494),(1194,9445872500154838982804),(1195,1396163717401862175),(1196,3383679),(1197,7822108621017824526366),(1198,8265100717857529208985),(1199,51682885484566),(1200,5838921759),(1201,711654512695975969),(1202,27717525598),(1203,141304223498304),(1204,141295566454848),(1205,1153060609405583580),(1206,1013397337601654920),(1207,8633945526239057166495),(1208,869282149525799048),(1209,990909030104211609),(1210,17181515945),(1211,139103322054825),(1212,21542715454),(1213,3210026235789811384351),(1214,12986944727638283100185),(1215,869283249036984350),(1216,29319919505397767626555414),(1217,2891870),(1218,53332622835744),(1219,1855536379099480096),(1220,210563725328464),(1221,1153021564997255208),(1222,3416405),(1223,13023838211936606199833),(1224,128103305773080),(1225,1044952225028817032),(1226,1062973770363863209),(1227,3579091739247999787040),(1228,23690199102),(1229,3514721),(1230,2892097),(1231,1445708813008764960),(1232,855784546662465704),(1233,1761449),(1234,436900846270660640),(1235,1013427028241260745),(1236,29319919473864323226796064),(1237,999917328266420359),(1238,990910129817165977),(1239,1044959372659425413),(1240,1855518784765689888),(1241,391848904930623519),(1242,35738289045536),(1243,2398346975798534316054),(1244,292764215570382880),(1245,689132662241525788),(1246,12986944727638753280032),(1247,135802303979668),(1248,9334917296341484306460),(1249,959379434061930644),(1250,1441187618577842208),(1251,117110136447123),(1252,1950072384023330824),(1253,6490980194982786978697902001881120),(1254,6198795141428650868776),(1255,7379386762146062336052),(1256,8302034753246612496544),(1257,3023207),(1258,6715303975492518330420),(1259,1900727),(1260,13490380969),(1261,1153060608666992819),(1262,9297848145814540156980),(1263,262470492037476332793191841836),(1264,2097367),(1265,140750910832712),(1266,2097335),(1267,103366241001619),(1268,117110606307475),(1269,16510427305),(1270,9445872513898734166197),(1271,1900759),(1272,120960709206164),(1273,855784545856962695),(1274,9445872513898734067869),(1275,633901773306272447823716139170),(1276,29319919527915764756774943),(1277,5866771764703707332743),(1278,1139527817807241369),(1279,6198831174628346757150),(1280,1044947826982305928),(1281,1053947328648847525),(1282,3416373),(1283,9076766473647195152519),(1284,1139511323186667668),(1285,855784546259771542),(1286,3137857),(1287,423374103261872160),(1288,6641553030194527731764),(1289,7822144650911939199040),(1290,7895931627206777421888),(1291,1108003719122149526),(1292,725165861937872960),(1293,725165861937872926),(1294,127554691555464),(1295,1139528917520195732),(1296,1013428126947205270),(1297,3383655),(1298,116010759012502),(1299,1139534415481462938),(1300,9445872513899069612189),(1301,227055460081686),(1302,3579091739247999451158),(1303,869294244422164616),(1304,689133764974657566),(1305,968374537145335958),(1306,103366241173637),(1307,9445872482559699689625),(1308,26296534932603932728623129),(1309,76170591758968490734878868),(1310,7416311777694326096017),(1311,106389051217826614903808017),(1312,905311496300576913),(1313,117112082432133),(1314,138548666081304),(1315,170428664832038),(1316,163281839251494),(1317,292766964819214368),(1318,2398324456701355622429),(1319,47833118138393),(1320,7932964725840985636894),(1321,1153060608667254995),(1322,176475978784806),(1323,1044959372659728548),(1324,188022998622278),(1325,711652310518341665),(1326,15532901661179784798246),(1327,3137879),(1328,210562785665094),(1329,1441205211434975263),(1330,227055460081734),(1331,3449161),(1332,2892105),(1333,257520848017045989606123896840),(1334,257520848090832965900962103304),(1335,3137847),(1336,51680737804319),(1337,170427993628694),(1338,56826646987983072070371289755790917636),(1339,9298212983020935807172),(1340,100617461989524),(1341,3449129),(1342,163284456702000),(1343,1139531116677685405),(1344,1139538264241840324),(1345,76473118397805573973508228),(1346,633896029395852146353091379345),(1347,609137228241178122638452768916),(1348,391853303446970393),(1349,436899746758975519),(1350,2810167),(1351,25637150814),(1352,70729171034457117501440150),(1353,1139511323186667653),(1354,9335065932722111774748),(1355,116558433525784),(1356,53330005245983),(1357,29319919527907518889558048),(1358,1585320401322975264),(1359,391851654179504150),(1360,3514697),(1361,2695465),(1362,257515709381291302889053274120),(1363,1589788262325714952),(1364,116560313163860),(1365,77379886400854259230040221),(1366,1585320401456857105),(1367,810733700538114069),(1368,10330361346455935041553),(1369,117658348167263),(1370,103366375415972),(1371,3129535),(1372,12101501001654193168409),(1373,99135754459968184181399577),(1374,8633945525140149616802),(1375,3023201),(1376,75566055071195379098968221),(1377,7379400237759766667285),(1378,103366375415941),(1379,7379454324941129851014),(1380,99517749108884),(1381,105565196558400),(1382,139104731594945),(1383,1481701871268839432),(1384,12987503176741796053024),(1385,1481701871268823048),(1386,109960827248721),(1387,170434436194342),(1388,756683907134595081),(1389,29319845686869884097691656),(1390,1139538264241578148),(1391,2398324448454548594696),(1392,864776896871931929),(1393,22064667280066536146149396),(1394,18740379517029239962648584),(1395,12986944728738600329247),(1396,436879402975092761),(1397,10330361346455935025169),(1398,154487222747158),(1399,11806208975237504303121),(1400,7416307274094698725521),(1401,12986944724889839869981),(1402,12986944728738600034329),(1403,7895855029175781105673),(1404,7895918085620898390054),(1405,10330424401798990340103),(1406,106115422920873),(1407,579423947990079194407487381654),(1408,1445673074249859080),(1409,19647258394216945212899348),(1410,120960709206217),(1411,3578916065323333632017),(1412,6715317457704702353462),(1413,6715326459403781218327),(1414,10330505461644010881029),(1415,1445673074249875464),(1416,10330505466592283009046),(1417,1585320401323089952),(1418,138552692867125),(1419,10330415389651463372805),(1420,66497856775239681491239059),(1421,62870636653085369849487502),(1422,7379409246058533036055),(1423,120960574455941),(1424,210013230997535),(1425,963862685744357416),(1426,63475173286816934754680979),(1427,64383048328718116948459667),(1428,138552693194805),(1429,9297861642867715055701),(1430,7674552683927042113669),(1431,905311496569036933),(1432,1139527814250397843),(1433,116561117970485),(1434,117661971955765),(1435,905310946544763025),(1436,8191075032088595030158),(1437,1108007568553975958),(1438,905316444572688532),(1439,3210048754887929675798),(1440,116560313163828),(1441,76169411045732989051043988),(1442,486445940669276201),(1443,127558517104804),(1444,8302025743298712887456),(1445,999917328669024391),(1446,13614165527149926465544),(1447,118211795779732),(1448,11806479192864883712025),(1449,210012559908895),(1450,855784546461016217),(1451,89464347903039054343880729),(1452,10920801280799883444249),(1453,2535571103424878000936832075251758),(1454,633896029395861152452834492561),(1455,6715317451105014849557),(1456,140754468741333),(1457,140754468438197),(1458,1153060604975915181),(1459,468426043662254128),(1460,57180913532976),(1461,3137895),(1462,864796143695233182),(1463,105565935476894),(1464,963857191877664901),(1465,15101255873),(1466,1108009218089869510),(1467,1008928925903593630),(1468,1153060606586691772),(1469,869298644079460476),(1470,1107994922022486151),(1471,114362699792520),(1472,2015433),(1473,468422194700271638),(1474,59380607795248),(1475,25636118583),(1476,9445602264932722991264),(1477,227054990204950),(1478,7785350250207089180806),(1479,309517049565613613484863782953),(1480,226506375299120),(1481,24026341480),(1482,8670676863907626270852),(1483,815249399827603589),(1484,423386197419876374),(1485,10921224649951651635208),(1486,633896029395829624506663829661),(1487,57180913385510),(1488,468422194163400735),(1489,468422193693638687),(1490,68010305438936717872816274),(1491,9445872500153832251552),(1492,2015337),(1493,968374536138596406),(1494,9445746396066401747101),(1495,1135024764445753439),(1496,87971199107205),(1497,846776246755106969),(1498,12987070831177568362525),(1499,77379886400860856299806865),(1500,138001327235220),(1501,11843278096073809510436),(1502,210562785665046),(1503,103366240837765),(1504,9334921795541790883988),(1505,959382182505652377),(1506,124807187701924),(1507,124806717800596),(1508,968391031027835033),(1509,3210062265686811787286),(1510,1612345847042351142),(1511,67102393539577835217404049),(1512,62871559003799854343397511),(1513,609137228573228533610041229460),(1514,9298023808193663434908),(1515,99517748904069),(1516,1107986125795221654),(1517,328801258926383112),(1518,963870386419851397),(1519,1108007568822427798),(1520,3468280653922062114848),(1521,9482639886408683274376),(1522,9482639885309171630216),(1523,1107986125593821247),(1524,8191178623676855869590),(1525,47833118138390),(1526,47833655066646),(1527,117112082866324),(1528,15101075639),(1529,1134986279256465449),(1530,6494006103054195196039),(1531,900799095143538729),(1532,633896030576466281221019943071),(1533,954848893111279751),(1534,104465887043719),(1535,1139534415078768788),(1536,9335106449725394895010),(1537,959382179284066437),(1538,1112506216687542405),(1539,468426043192320017),(1540,864770297587703849),(1541,824246703410585748),(1542,9445872513899606802629),(1543,9297978754048064987190),(1544,9298059818841827450941),(1545,959367338091905181),(1546,9297978755151536250903),(1547,7896021713497137275014),(1548,17181769943),(1549,17181769911),(1550,11437373174605322436639),(1551,12986944727637813633049),(1552,1108003719927611415),(1553,7047444454062500708488),(1554,57178967171113),(1555,12101532540045925842952),(1556,8633945523490613641361),(1557,14647012062339038109700),(1558,1540278906215669779),(1559,436899197338763296),(1560,15053020599039849799746),(1561,1130538760830238870),(1562,10330320812410021150725),(1563,1441187618913329184),(1564,202317321011248),(1565,96768366002340),(1566,1265570875898986544),(1567,968373436358566035),(1568,237501491576880),(1569,1396149973036507155),(1570,9076667379610442522774),(1571,9076766464300138512543),(1572,968380035039142047),(1573,61662338040781445480423556),(1574,1585320401255964704),(1575,7084274891259944075280),(1576,1612345845901353001),(1577,999917328669073543),(1578,1107986124788383891),(1579,1139527817807634633),(1580,990909030104211589),(1581,196819561406537),(1582,981897982156210240),(1583,62871559003799854209179781),(1584,1585320400853245984),(1585,10330568524683177787400),(1586,869283249304879120),(1587,1112516665605169316),(1588,170427993546777),(1589,232759024105051520956086042646),(1590,3579091739247529934880),(1591,12987070831176964505632),(1592,968387732626989206),(1593,25635987503),(1594,103366375415956),(1595,9298127387684947132540),(1596,28991561783),(1597,10330559509787811454981),(1598,869298644079050780),(1599,1139516820879220884),(1600,980480551227314684194674253890),(1601,1139516820879220900),(1602,168797668150216573936684183442075429158916),(1603,99135754491495030974652441),(1604,990910129817165981),(1605,207993875794555024665588318212),(1606,887312492832915590),(1607,968378385771700374),(1608,15680200863405396246536),(1609,257506036793989633953746812936),(1610,74356870862035935812698271),(1611,122060220833927),(1612,579421832775745762476176982148),(1613,14905446628855839596585),(1614,981902380337037398),(1615,257520848090887012944982867976),(1616,257520848090832965900827885576),(1617,257511175503540295367743766536),(1618,10330307299411780313096),(1619,968389382095954055),(1620,1724914395572043808),(1621,19647332235236435579551764),(1622,227055459901495),(1623,227053312335894),(1624,176475777458198),(1626,8560239617486827618436),(1627,10367538587771379154952),(1628,959372835784401053),(1629,10920940896236622610440),(1630,12101532534548837507140),(1631,170980568129567),(1632,1134993975838253151),(1633,100617461145637),(1634,2941239),(1635,14942340134597927993410),(1636,14610298741271156064322),(1637,238048428613670),(1638,3383358),(1639,1108003719926571031),(1640,1337586683192983560),(1641,257506036793998641153001570312),(1642,1008921229187940551),(1643,12617949347),(1644,29319919473846178935898120),(1645,959366236432547868),(1646,869294244891959444),(1647,23690993758),(1648,77378632022259989718745104),(1649,77379074744117759553290256),(1650,7859209291242790887558),(1651,968391031363379333),(1652,10846928735012546469897),(1653,292764215100571670),(1654,959382182505652371),(1655,257511175503571824413627383816),(1656,53332622934048),(1657,138553499246784),(1658,53198639737299335484866695),(1659,423374102322216991),(1660,21542797350),(1661,7895918079571503816727),(1662,16980558017),(1663,1108003169030340694),(1664,117111478493331),(1665,1108007568553951303),(1666,1540282755445891091),(1667,170428664832047),(1668,51509734935509093791491108286060707844),(1669,1044928031409709095),(1670,905311496300576903),(1671,96768365985928),(1672,905324141154082951),(1673,138555311210687),(1674,6198795139233184546856),(1675,12986944728737324933137),(1676,100616454529047),(1677,9445746389468392456351),(1678,16980558049),(1679,6198822165229935296552),(1680,16980385975),(1681,140754468479157),(1682,4300366066397728973297321344311428),(1683,391853302977011720),(1684,113263121064073),(1685,24025620553),(1686,9076811512392851906713),(1687,9076622340863711936647),(1688,711647912471830561),(1689,9076798001593969991833),(1690,815239503753126021),(1691,981897982155882520),(1692,7342560826347343609896),(1693,63778253305456582278062212),(1694,122608969900166),(1695,74356870952117275618099334),(1696,188022327418902),(1697,50780788098074475718909992),(1698,720663361822457991),(1699,87421443252359),(1700,8634089656273023344775),(1701,3579082725450198548511),(1702,54710092132703402162421800),(1703,3837359667078345654304),(1704,968361891083722887),(1705,8153897781426361991190),(1706,87971199090823),(1707,9482495752528909729927),(1708,549711270910478348705445650567),(1709,968361891486441620),(1710,529889115277649301378974351382),(1711,1044942877837525140),(1712,62870636653085369849487496),(1713,106393368089208984949096488),(1714,6198813158030546354216),(1715,51682885574718),(1716,12986944724889504325663),(1717,824256600089026713),(1718,5903665252851260727429),(1719,52896666541324006669254792),(1720,6752265023136403062824),(1721,1108003720128938134),(1722,120960574890132),(1723,7859128219301800099880),(1724,6979829798),(1725,9076653868811560534184),(1726,104465886789671),(1727,609123930057148854216512536616),(1728,995348850271567904),(1730,16980304065),(1731,59380607991888),(1732,120960709206212),(1733,579414276066963901515499298961),(1734,120960574963913),(1735,391853302977077265),(1736,227054990180374),(1737,16980386007),(1738,97318054715526),(1739,15200585535083281694728),(1740,9445872506202488479932),(1741,2809950),(1742,2940990),(1743,99517748977797),(1744,1396163716931960851),(1745,9076622340864114483239),(1746,57128128270896396512624776),(1747,4612122917624860639254),(1748,968373436425642131),(1749,1540278906014588953),(1750,423374103261814816),(1751,2097321),(1752,1396163717401862169),(1753,1860034479021023257),(1754,1108001519562055830),(1755,1139534415078768836),(1756,10330505461644010897425),(1757,2547999),(1758,120960574963845),(1759,959366238378950809),(1760,3468280650071825137689),(1761,10330415389651731947542),(1762,122060220457095),(1763,1108003719927357575),(1764,1720428389808480311),(1765,10330415389101976133654),(1766,9445746397716004724893),(1767,25636380759),(1768,3579082729296207519766),(1769,1544788004341030967),(1770,1013416029299310728),(1771,12986944728737324982289),(1772,999917328065290393),(1773,238048629940246),(1774,1585320401456799761),(1775,990909029500035205),(1776,1139548159443738805),(1777,11806353092076122857501),(1778,11806353092075787296797),(1779,1139528917520195737),(1781,1044959372391325892),(1782,138003609215111),(1783,77380587633858428141805723),(1784,11806208975238779346969),(1785,64381498707634834069553192),(1786,188022327271455),(1787,188022998622230),(1788,633893310382754741953678794902),(1789,8043649714781443809426),(1790,8043649699386536173714),(1791,436896996302045206),(1792,869282149525799060),(1793,990909029500231833),(1794,968373436022988947),(1795,9445872513898734166173),(1796,120960574455955),(1797,1540282755446136851),(1798,76473782476094126723580058),(1799,549711271242537766876087525511),(1800,8264857501485405077600),(1801,20871708710),(1802,1139548159779184797),(1803,1950094376806252576),(1804,911161349451776071113921626178),(1805,2547774),(1806,176477455261727),(1807,6973648475517619568776),(1808,16980123831),(1809,28412966809700321191993352),(1810,122060220211335),(1811,19932184614),(1812,99517748945029),(1813,31435650392701960785756168),(1814,116010624778388),(1815,25636331607),(1816,16980443361),(1817,2097257),(1818,8634089656273022886021),(1819,1067469673342738564),(1820,3129567),(1821,1022438075987951764),(1822,10330568530181138620424),(1823,1585320401457225760),(1824,1499305),(1825,12876304794493026664514),(1826,9298059812248247607377),(1827,436884902009634847),(1828,53330676514847),(1829,3837359668177387634736),(1830,1657381843987144752),(1831,210013231177790),(1832,1008926177124515936),(1833,262470492037476332790507159556),(1834,1000352269719158943043713048608),(1835,56826191981916165036359704),(1836,8154384229017440518280),(1837,1044931881915957381),(1838,954848886466486293),(1839,3468379734761185419284),(1840,17614096571487847391846150224063021060),(1841,7822338331541218001049),(1842,106390084249006641368277023),(1843,990909029500002437),(1844,8117526773515532419205),(1845,3137833),(1846,3837202016899514548260),(1847,3837202020748275032100),(1848,279253416688295972),(1849,140754468823228),(1850,959370086870941849),(1851,15772319869),(1852,87971199082632),(1854,815239504155844755),(1855,3022910),(1856,15827545123067422515222),(1857,468427692459933744),(1858,1139534415213011140),(1859,1139534415213011077),(1860,1441187618107940889),(1861,9076798001592157913238),(1862,1013410532143865992),(1863,855784545655709849),(1864,130869725246509817381969958),(1865,103366241058963),(1866,968378385771577503),(1867,15089914069593136472110),(1868,227055460081737),(1869,1441240395807178800),(1870,135802303979684),(1871,4990005140191410126943527120322708),(1872,113263121064103),(1873,96716463884617087231197205),(1874,257519941138182298953914302472),(1875,15772057725),(1876,959370086871089305),(1877,51681207705622),(1878,51681409032214),(1879,423386198091161625),(1880,436896996973273113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613905,get4 s2613905 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613905 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe435f823b0925 0x215c3d383270faa 0x119c5d18631171e 0x1a3c46589150516) (w 0x23cc323869b0d22 0x16d4490863501c6 0x18fc48186411142 0x1e0c49240e38562)) (q (w 0x32ce2e28dcf0fa6 0xa2c3188ccf06cd 0x232c1fb8e949b07 0x1f4c3a287a51b06) (w 0x16ec2f686bd0fb2 0xb4c295829d110e 0x190445084b50962 0x246c65989150d2a))) (q (q (w 0x18fc48180e30d96 0x248473b82b10c6a 0x3a8474540e38b6a 0x17341088984853b) (w 0x156402b8b8c8b6b 0x316a6c1ce8b0ab6 0x19044504dcf93a6 0x4740c948a18562)) (q (w 0x2df41ff8e0e9bd3 0x156c2ac868508f6 0x16ec2e6885702b2 0x12d425882d705a6) (w 0xffe2e28cf085af 0xaaa25ac63f0561 0x1d9c7264e0f84ce 0x99c313843f0912)))) (q (q (q (w 0x192c0378a7d0556 0xc9415886350c9e 0x142c07188dd1142 0x1e6a73bc4b51206) (w 0x393434787bd05ae 0xac431a890d122a 0x38c46e88a1064a 0x206c25a89030a16)) (q (w 0x2ec45ca42d79cee 0x206c0ac8d470326 0x8ac3fc82051cee 0x88c41d821710ae) (w 0xb5e07188dd05ae 0x18d47268e990f65 0x240c45083250562 0x171407188dd096a))) (q (q (w 0x1af216bc2d7122a 0xe7c20984b5941a 0x268468e88b71242 0xf541f088cb0d22) (w 0x237419282d3141e 0xa8c16b891b01c6 0x2bb40c2479b9142 0x26d41ea83710266)) (q (w 0x1064141828b1196 0x38c46e832508ce 0x228431f890300de 0x371414f44198562) (w 0x106448a89b5035e 0x38c46e832505a6 0x1e6c2dd88a10546 0x10665808412835f))))) (q (q (q (q (w 0x192c32885a90d65 0x17840b58e8a8ca3 0x10fc2428467122a 0xa2c13388cb0c4e) (w 0x299c5ac82ab0506 0x192c3ec87d30e3e 0x3a9a45bc06f0c9e 0xb4c45082a31342)) (q (w 0x1afc1ea83e11196 0x18d468e8921116e 0x83c42b88a1064a 0x246c07188dd035e) (w 0xac431f890305ae 0x24842338b8e916f 0x1a3c32888cb122a 0x23cc32386950d22))) (q (q (w 0x228407188dd064a 0x18fc48182d71236 0x298435e46518562 0x1d9e3b38c869343) (w 0x86c41d8651116d 0x6be07188dd035e 0x2682328c3910815 0x31543a6483b88ce)) (q (w 0x349c3fc8d47053e 0x55c4b68bb100b2 0x20ec2ea88570472 0xb4c2338b8f1196) (w 0xb4e15188f30c8e 0x14ee151828b0a75 0x65c5d889370e99 0x14ec465815f10f6)))) (q (q (q (w 0x1af410287d90e3e 0x38c46e83250f36 0x1a6c158863f1142 0x189a29dc1af1036) (w 0x26d413382051cc6 0x192c25583e11ce2 0x3762255c3250c9e 0x12ac465815f053a)) (q (w 0x12c429d85bb110e 0x18fc45080e311ba 0xa760d7881b0562 0x248414e82d31229) (w 0x38c46e83251a3a 0x246c0d7881b1142 0xac431f890305ae 0x1d643288e72835f))) (q (q (w 0x18c45c787ab1242 0x24541f0828b08ce 0x1a54348868f1196 0x191c31f8903035e) (w 0xc94158863511e6 0x38e45080e311ba 0x2a720d7c3e119dd 0x386c1b7429d954e)) (q (w 0xb4e66286308563 0xa2c35f8e6b16b1 0x102a16bc32507c2 0x11ea255c6bf141a) (w 0x30ac39544b180a2 0x1a4c0b58b3a8a77 0x192e2e486bc8c8f 0x2c9a327c0211915)))))) (q (q (q (q (q (w 0x1946297834702c2 0x1afa3a6cc2b0301 0xa0c1b9479b87b6 0x138e271866e8ff3) (w 0x183a40dc06f0911 0xc9420548578a3e 0x17f42bc8c309143 0x50c36d48b78bf2)) (q (w 0xc8420548cb8272 0xb7c33348dd8746 0x161c57a48f38cde 0x24562be85fe9207) (w 0x246e0a2803d06cd 0x1cba25ec4bd0ce1 0x1512490c3e307b6 0x49c58f49a18056))) (q (q (w 0x27ee03989fa941b 0xdc4530c2830c61 0x2bb628185ea954f 0x17da57ac1210329) (w 0x90c6f44b018a16 0x2c961a38b24963f 0x37da593c22b15dd 0x6e42054b95926a)) (q (w 0x322e0a586da8373 0x232c36d846f0a9d 0x1cb43c5858c998b 0x1cb61df89c08b1b) (w 0x21523c5c0690555 0x7e24e0c2310496 0x1ec3bd4de98346 0x2822735c10f1cc7)))) (q (q (q (w 0x1b242174e738236 0x98416c4e77877e 0xdd41bb83f107ea 0x7c1554e7b81c6) (w 0x93c3ef401f8036 0xe6c1a74e958472 0x9a44a24ea784d2 0xc7c18b872a928b)) (q (w 0x3ad626286589d67 0x2aa54aca9511b1 0x13c14f40ab8602 0x3ade11c881e8603) (w 0x12f275cc5c710b1 0x138c2b1858d098a 0x98c1308372897b 0x9a41d3834e8b1b))) (q (q (w 0x3af60ad877a9d77 0xa0275fc14706c9 0x38c16c4ec18cba 0x203e071880e85b3) (w 0x2a1a4b7c0e312dd 0x38c5554a8781c6 0x1f8e07187e29557 0xed21dcc0e30771)) (q (w 0x38c53b43b581c6 0x2af60718abc94ef 0x2bfa1e0c0e30781 0x38c5ce4aff81c6) (w 0x280e0718a02973b 0x2fe25dbc0e3176d 0x38c6004bf981c6 0xede07183b69803))))) (q (q (q (q (w 0x2d725e9c0e317a5 0x38c0054b5d81c6 0x2a160718a848017 0x30a24fbc0e313ed) (w 0x38c0084c2981c6 0x5607180148023 0x3262187c0e3061d 0x38c6c54c9981c6)) (q (w 0xec607183b09b17 0x35223f6c0e30fd9 0x38c71a4d4981c6 0xbce07182f29c6b) (w 0x2a423b0c0e30ec1 0x53c3bd40e381c6 0x205c11f87fe9523 0x2c3e24ec392fe))) (q (q (w 0x19c619286709d8b 0x1de2763c3dd0e5d 0x8b44234ec9821e 0x543ce4ecb9ce6) (w 0x543bd4ecd8016 0x144c6a4800b1d9f 0x8c43ee4ed18a32 0x3b12627cc4f0476)) (q (w 0xd62762c0150022 0x1dba769c26304be 0x10b276ac00b002a 0x130c3334ed78fda) (w 0x39dc57e87ec9db3 0x2e41c382009db7 0x190c6af40b982aa 0x447674d5f84ee)))) (q (q (q (w 0xe6c3974ecf8016 0xe944124edd8726 0x3b86234854e9dbf 0x2abc3fe8105100d) (w 0x2abe0a58ee0820b 0x286e50d8eb7106d 0x32a4ffc9ff1049 0x7740f783b9065a)) (q (w 0x32a75bc09f03ae 0x56c4f94ee18166 0x3b8e09f8dca93e7 0x76405181a305b1) (w 0x211a0ecc3b903ba 0x9dc55a4ee5847e 0xff41fd82d89dcf 0x2d7e5af88089dd3))) (q (q (w 0x1ec2179c1a105e5 0x3bae3fe8113024a 0x3b5275ecebd1199 0x447664ed58022) (w 0xfc61f882d89d9b 0x38fc46584e10945 0x5dc07f85fd189a 0x20aa0bbc4350b8a)) (q (w 0x138645d88df1412 0xb02772cee5118d 0x9dc57e86430fda 0x1e40aa818e95fb) (w 0xbce0a782f29ddb 0x10bc777c33112dd 0x1fb45fc4427884e 0xfc2778c3c30766))))))) (q (q (q (q (q (q (w 0x335c76d43f187ea 0xa6403c82b89db7 0x11162228e609de7 0x39860b081670f81) (w 0x3bd607a80ff0db5 0x282a179c01305e5 0x178c7624ef787fa 0x1b5416c4ef98bba)) (q (w 0xf5455346d59dd2 0x3bee19583c0954f 0x64a77ec2b50331 0x3c060ab8eff8472) (w 0x3c0e12f8a7910c1 0x19ba782c157150d 0x14446a74abf957e 0x3c260b080169e0f))) (q (q (w 0x56c0a88d210ef5 0x207c57988549e17 0x20dc07d88169e1b 0x15340bb854a9e1f) (w 0x1ffa0bbc7871336 0x2f4a788c81f01f6 0x3c4e19f8ac91cf6 0x387e1388e1f1d39)) (q (w 0x18c2674cce902fd 0x3c5e35f8f1596d6 0x37c002815b025d 0xd5c1db8b429e33) (w 0x208e41188689e37 0x1a7278ec7d70d79 0x1b846d54f1f8c82 0x171c10b8a2c9e43)))) (q (q (q (w 0x28b2792c1491e47 0x374c2a64f278b8a 0x118c6cb4dd38b8a 0xf2c5d94f2989ce) (w 0x3cae32e82d89767 0x15c45e28add05b1 0xaf41608303076e 0x9dc04886430ae3)) (q (w 0x86c1f08caa95bb 0x3cb60a7879c9957 0x3cbe04280790ef5 0x3cc608d83b506b9) (w 0x190434e86750fc5 0x1a24799c1c51e5e 0x3cde3ac87be9e6b 0x188a79cc7b311e1))) (q (q (w 0x28742b84f3b8d5e 0x10f4541457184ee 0x7142b8808500f2 0x3cd429a864104ee) (w 0x191404885709507 0x2a0e79a8a831e7b 0x231a79ac6891209 0x3d064608f3f9966)) (q (w 0x297e6a08a5f0d7d 0x1c1a4e4c9c90f11 0xf2c5dc4f438e8a 0x134c32f4e159c2a) (w 0xd74312862305ea 0xbd613b8641178e 0x189431180331c6d 0x134e3ea86be8067))))) (q (q (q (q (w 0x23326cec3e11b39 0xcc1ac4e378d12 0x1a747a2c6750cf2 0x3d1e29a864104ee) (w 0x3d262378293167d 0xd741a0827105b1 0x3d361da8f4b86ae 0x26027a7c6891239)) (q (w 0x3d462e1850308da 0x1a627a9c2111459 0x37863638de10ce6 0x3d56311844d10d5) (w 0x27ac33a8e9d0c4a 0x18b27abc2770c8a 0x19545ad4f598522 0x3d6e7ab8f4696b7))) (q (q (w 0x205c2e285811535 0x3bac40583e1043e 0x1f6c4718391077e 0x9dc40487b11cae) (w 0x20dc65588d89537 0x3bc0898391077e 0x5141a188e306aa 0x32ae13b88c70f82)) (q (w 0x3b4c6af88e3086d 0x1e74089882891c7 0x2642234d5f9d62 0x26340df85390136) (w 0x1e7c3ca81430e1a 0x1fa42e28af3145a 0x3ac42c082290002 0x35c1a183550722)))) (q (q (q (w 0x14d46af81b7025e 0x279c3bc409981de 0x16046f0872d1056 0xefc749409b8aea) (w 0x1f1a223c8bb0f3a 0x89c39687dd13ce 0x514793870d843a 0x238c04c809b088e)) (q (w 0x23c4bb8a9b1956 0x3d6c2b8807d0112 0x3d1c23f864504ee 0x1f12044ca831c82) (w 0x169c00a4099829e 0x1a2445c409b8b2e 0xc4c6c744478112 0x2a0e79b841091c7))) (q (q (w 0x36ba54dc5c71ea5 0x2962655c4470d8a 0x29662e28d9b11d6 0x209c0cb822d1089) (w 0x153457981330292 0x1f4c3eb87831336 0x1b1c45383e10d86 0x29642e280910d3e)) (q (w 0x390445288070c82 0x22465588b3088e 0x29666cd854c888f 0x395e0a28d5f8b8a) (w 0x229465588b3088e 0x3aba044ce410112 0x32dc0c244478b76 0x32de3b484869957)))))) (q (q (q (q (q (w 0x152a6e6c5a91b99 0x13a623685d309d2 0x190413b8f450d31 0x225644a8d409d27) (w 0x1ad4214865d12dd 0x3d1e34680888d6b 0x19a27a9c13317d5 0x5545484f5b8636)) (q (w 0x1274275847c9523 0x3ba40714f5d8932 0x3d7e33a862481c7 0x3cb27b0c27908aa) (w 0x26742094f2d82aa 0x2df421c499d8bfe 0xa8618182a09ec7 0x1dea7b2c2c1057a))) (q (q (w 0x365a7b3c16102ce 0x12126cbc4671b22 0x17fa7b4c059088a 0x10627b5c2270a22) (w 0x3db6112806b0652 0x1a627b7c20f0301 0x238c3f44f718c82 0x11bc2368e5291c7)) (q (w 0x394e288866e88df 0x3dce11583290821 0xb627bac0b501a5 0x3dca7bbc333065a) (w 0x3de6288822b133e 0x120218cc319141d 0xf5c7634f7b89fa 0xecc4b78ed69d8f)))) (q (q (q (w 0x109e11b84270786 0x1efa72fc5d51cbd 0x8ac5564e179c2e 0x3b5e2888329157e) (w 0x3df60a781550ef1 0x25027b7c13f1edd 0x2ef62e28149177a 0x10a27bfc96f0851)) (q (w 0x8c45558eef9dde 0x3bc4777842e9f03 0x9ac4a24eef847e 0x2fe46148d24928b) (w 0x34961e183b3078a 0x2302778c30513ed 0x2d8c4564f838c7e 0x1e144564f858f0a))) (q (q (w 0x1a347c283bf1f0f 0xefc4df8cfc9f0b 0x186c4ed4f89900e 0x22ca30dc35d06ae) (w 0x1a6430d89db9966 0xefc4ed461b9a3a 0x69a30dcd1d0c36 0x32cc5f688b30266)) (q (w 0x3e2e44688a50516 0x3e3630d8691137e 0x1a447c683bf1f15 0x25ba30dcf890c36) (w 0x39de73b842916ca 0x21127c4cd23100d 0x9445f686b50292 0x218445289db0516))))) (q (q (q (q (w 0x1a443398b63111a 0x34944224f8b99fa 0x4cc0a48bb1032e 0xa2c4ed8bed04a2) (w 0xefc4468861114a 0x3e2467e86911f16 0x14d47c2847f0c36 0x234a30dc68d1e8e)) (q (w 0x349646c89db9966 0x173c7b44f859a3a 0x21242a5896d0ba6 0x52c0a38aa10f0e) (w 0x2e0c3d481330292 0x32cc14588d918a2 0x3e1434888bb08ce 0x202c448878511a6))) (q (q (w 0x186e0768f470c36 0x234a5c1c7b91c99 0x259c3638cb31702 0x1ec7644f698c36) (w 0x74c7be81970326 0x144455f8aac9d93 0x81411a87eb064e 0x212434688a71d92)) (q (w 0x22ec6598bbd11a6 0x22442e28f690d22 0x186c36389671016 0x89c558461b9e8e) (w 0x4fc108894e955b 0x2bae1138aea9563 0x2b8a5dec9c90a99 0x27246a04ec98432)))) (q (q (q (w 0x10b41d98c289393 0x3da61fb823b150a 0x22b2219c4330889 0x27227bec8a51512) (w 0x81c4a74f8580de 0x1e127c4c13f0baa 0x348c7be4f8b8d8e 0x186c34886c71f16)) (q (w 0x22327bec68d19fa 0x3d1c3468f7d1a46 0x171c5584f7d8d8e 0x3e3631f86969563) (w 0x3bc46c8bb91451 0x186c07d882b0e5a 0x1cb67be868d114e 0x1cb42e281771e39))) (q (q (w 0x3e14469472d8c36 0x224430d872d1f1a 0x1cea396cf7d1e8e 0x2f645dccee9076e) (w 0x22ec4248f8f8cc2 0x1cb40998145027e 0x1a3445388690c36 0x140c642472d9efa)) (q (w 0x17f46308c4d00ba 0x1c0c07f8185145a 0x153449a87930f12 0x395c2704c858b8a) (w 0x1a9c4b380ef01f6 0x1cb46af896689c3 0x5147c788ba9abf 0x2ac44248d5f0266)))))))) (q (q (q (q (q (q (q (w 0x229c434861b09c2 0x1cb44b38f7d0d1a 0x1cb61458dfe89c3 0x22ec0a28f471122) (w 0x186c7be84e10d22 0x1a41938c909563 0x8f40c087eb0dfe 0x15b47064c91840a)) (q (w 0x346c5d38c5d0bba 0x3e2446988491922 0x28a44158a8901f6 0x259c46c868d114e) (w 0x22ec14581451562 0x138433986770d22 0x3d1c30d8f7d1122 0xefc3638b6289c3))) (q (q (w 0x186e11f8f7e8adb 0x236c346856d1169 0x28a65d484e189c2 0x2ac63638e3309c1) (w 0x2b2a5d4c63711a5 0x18e44488ba915ba 0x2ac443484e11016 0x2b7631c84e09597)) (q (w 0x1f4077870d02fd 0x15c41ac8059011e 0x1c0c34688a704ee 0x23642e2854d0f12) (w 0x22445d489771ec2 0x22ec565814515ba 0x28a433c86911562 0x18920bfc4e10c6a)))) (q (q (q (w 0x1892270c6211d82 0x231a2b8c45504fe 0x1fb415f470d92c2 0x1f6435e47ed943a) (w 0x106c6b083f0943b 0x2ac670983669453 0x5400580110ee9 0x51409f8ee49597)) (q (w 0x1cd639a834e95bb 0x2a02648c5e31bf1 0x3ba46be4a81889a 0x86c41b4d5f854a) (w 0x1a842ce86b89ac3 0x71e23381c68b3b 0x65a6bec15715e1 0x1a8c7954df982ae))) (q (q (w 0x196c2d886b28d47 0x50c02e8bbc9c1b 0x3b061f28846977b 0x3b961b78a6f0d85) (w 0x2bb225fc4bf0ded 0x31ec2fc85fd1196 0x1d5c37e899b0302 0x1740c24aed8ea6)) (q (w 0x1b7e1f086de80bb 0x248417086390555 0x5e420884130db2 0x32143ab87230286) (w 0x8a40bb80f501fe 0x17140bf83250d4e 0x4cc57887e682ef 0x1b7e36f88a49e57))))) (q (q (q (q (w 0x29d27b0c68d1f0d 0x324c3d98063126a 0xb1417182e10cd2 0x16042be8577058b) (w 0xf6c1f18cf10c72 0x2ef457684110826 0x22a445a86a70452 0x22cc2e2817f064a)) (q (w 0x37e436f4a758d8a 0x3b5c3f3808d046a 0x201c4448639108a 0x5fc19288ad14ea) (w 0x1b7e36288b30b8a 0x374c7bc8f2b1089 0x29d62e283e112c2 0x3b5c4228d7d0fcd))) (q (q (w 0x1a4434e86351112 0x5dc4038a75114a 0x22d445686df01de 0x17140bf83251152) (w 0x22347b086c51166 0x1bc66c46df8d1a 0x91430b4a758452 0x1adc35186ba9afb)) (q (w 0xe0c1e746a38772 0x29d62858a74879f 0x1066037821b0831 0x102a6e7cdcf1871) (w 0x1f3461c4f2b9e6e 0x139c5c84f618d7a 0xc6c76e44e78a02 0x36ce6d986f89723)))) (q (q (q (w 0x6c00f8aa3184d 0x1a8e2d486a29547 0x185c30a85a51df1 0x316a7bec2390d8a) (w 0x3e1e2428f7f8ed6 0x27240a18139088a 0x18f445488b500de 0x25a222c47f11d6)) (q (w 0x229427e8c5113a6 0x25a7c4cd211efa 0x16a430984fd0ece 0x11143f38105047a) (w 0x21147c488071b1e 0x20ec2dd85d50b9e 0x32cc45986c511d6 0x223431e832509ce))) (q (q (w 0x5fc36f847f0d1a 0x146c05284dc888b 0x113632d844d0b62 0x135226ec22b1351) (w 0x136c17b44d5805e 0x136e19f882085ef 0x3cb2309c33f1c51 0x3b4083476782ae)) (q (w 0x20863498e8a820f 0x3d324bbc9771ead 0x335c7a549a99da6 0x2a1e7698a869c53) (w 0x2d6a05cc00d0171 0x10d42374b5b8c92 0x3a2e0a58f4888df 0x3c6a5e9ced317a5)))))) (q (q (q (q (q (w 0x14047944f1b9da6 0x12f661c84bc9e53 0x14fa61cc0091d6d 0x4a42d783570d0a) (w 0x1b145b04eb78796 0x3b6e1df8eda96c3 0xbca05cc4af0171 0x1b2477742f3821a)) (q (w 0x2a6e09f8a9a9ddf 0x318a61cc22f1871 0x37c1ba4c6380de 0xd5c13e812f1dd2) (w 0xcfc3488ab5158a 0x2c0c0998bd89e5b 0x26fa7a4c391076e 0x1d4a7a5c3cb0236))) (q (q (w 0x36b252ec62314ba 0x253c099866107aa 0x3d360bf85c50452 0x3d5e42f879315e5) (w 0x2c47748b6d0399 0x3bac69b8bfd00ee 0x28241e3844d0b3a 0x1ff432984fd0796)) (q (w 0x1f6c5798669012e 0x217c76b87930f66 0x20444018639064a 0x2c60bf85c5080a) (w 0x6f47398f571061 0x5fc2e28f4d0162 0x398477486608163 0x16764408a93078e)))) (q (q (q (w 0x20dc796821b1e91 0x220442a83250b3a 0x18b22cec69102ea 0xa0c04b89d393a6) (w 0x34740de88fe9527 0x2c622286910162 0x15dc1ed83e30589 0x33c450784130afa)) (q (w 0x6dc31c832515da 0x41148bbd0d4e 0xd2c464817f0b8a 0x2bb62c08cf0858b) (w 0x171411482c51052 0x88c57642c582fe 0x3e0c34e8f4b1052 0x5fc2e282c51012))) (q (q (w 0x2bb63628784858b 0xb1646082c5118e 0xda25dec5bb12bd 0xf84796c28b1c36) (w 0x3d26162817f028a 0x86c7a6c93f128d 0x96614582589eaf 0x2e7a7c4c2391a35)) (q (w 0x205c7c8c6390b8a 0x1d5474d81969f27 0x1f04390807b02aa 0x26fc133810f054a) (w 0x29742054e9b9d3a 0xc9474d83910d5e 0x15c412c88550c72 0xa2c7c9869d0cea))))) (q (q (q (q (w 0x18fc3c286c512c2 0x3d240bf82c507c2 0x3caa52ec4450162 0x13f45b180970722) (w 0x23fc2dd82390c2a 0xa2c31c8f91173e 0xc947a4881107c2 0xb140bf8961109e)) (q (w 0x3a6e52e84450162 0x1b1447f828b1f21 0xb141f08a5d1d36 0x2c6222817f0162) (w 0x8a44a781331f1d 0x1a4468e889d0b8a 0x3d5c41242c590ba 0x22742dd86c51b9a))) (q (q (w 0xf840a28dd312be 0x397c42182c5111e 0x6f444742c582fe 0x4cc59b87e492bf) (w 0x22742e28dd31ef2 0x258442187850d8a 0xb14402895f07c2 0x11140bf80b1112e)) (q (w 0x231c2e28a748163 0x257e74c86f8858b 0x16742e28229030e 0x397c0378535058a) (w 0x1c7c5ab42c582fe 0xddc24282830eda 0x4cc09c81430866 0x119c41d89c90b9e)))) (q (q (q (w 0x18d41928f291b9e 0x1bc348833f1836 0xb1616286c502fe 0x4e40a184331f0d) (w 0x119c41d89c90b9e 0xb14464863d1e52 0x24fc63142c580de 0x5fc16283e1028a)) (q (w 0x16766598816858b 0x21545aa8d6b1771 0x32cc440883b0baa 0x3cfc162833f0b3a) (w 0x12b24e4cd210b3b 0x64c766810f0172 0x18443b385950b4a 0x17544238239172e))) (q (q (w 0x19e47a5883b0b76 0x272443288091a3a 0x1676162859d0d8a 0x19ba432c32516cd) (w 0x1ee433484bf897e 0xe840dd85390efe 0x6ee1ec840b0822 0x14e23bfc1c702fd)) (q (w 0x26343d981bb097a 0x51c3d18a230866 0x359c5f686310b9e 0x1dfc14584671d16) (w 0xc9431e84e71b9e 0xf8416280ed0d4e 0x3dea0ddc17f0b3a 0x15d41b2860d0a92))))))) (q (q (q (q (q (q (w 0x2abc6e784330a72 0x24d44c68a671d7e 0x1d3c3a887531276 0x2d52162c5bb0816) (w 0x348444e44bd867e 0x15260dd888f1966 0x297a2cec5171da9 0x15243bfc3e1028a)) (q (w 0x1cc6a647a382fe 0x25b45cb81930fca 0xb1409982390652 0x25842e788951086) (w 0x13a45b183911076 0x347434f86790c6a 0x227436287a3100a 0x6ec2a483e11966))) (q (q (w 0x3d1c0bf84450162 0x6ee4eb88c08163 0xb16112806b030d 0xf844ab8a6f16a5) (w 0x3ba45e786d489d3 0x1b5614189ca8a93 0x3d323d1c6391561 0xd8a4abc14507c2)) (q (w 0xa924e4c28b05a6 0x86c0c049cb8c72 0x297e0d281fc94bb 0x20b441c8c851049) (w 0x3bc50486a701f6 0x17142c08a2c94df 0x3bc5048a6f0ffa 0x88c11487fc94df)))) (q (q (q (w 0x4cc7878a6f14eb 0x1a447898a0914df 0x5fc05880ef1e06 0x2abe23f86df0696) (w 0x44648177111d 0x18e400f41779d62 0x88c3ec81070e3e 0xc941a58a0f0d86)) (q (w 0x52c06c83e10b8a 0x9ba00fc8091ba6 0x1d3c152840b05c2 0x1d0449d87170e42) (w 0x18e474583690db2 0x5dc0bf40d98516 0x41c00f8804820f 0xc9406c401f82fe))) (q (q (w 0x3fc07a83e1028a 0x7c40b889d118e 0x1b7c557834b0002 0x7e0bf80b108fe) (w 0x1a445048a6f17a5 0x3660bf840501de 0x204440281c71011 0x41e06c817f020e)) (q (w 0x23fc44e8a89118d 0x111406c8107102e 0x28b200fc0b1003e 0x4cc10282411612) (w 0x1fa404681950332 0x171444786391dae 0x64c1028dac81b3 0xf842e28dd30266))))) (q (q (q (q (w 0x1f9411a8192820f 0x25847bc81331086 0x3641f081071ba6 0x3660bf80ef0b8a) (w 0x64c02c8205035d 0x4cc7964107832a 0xf841928639020e 0x5fc06c889d118e)) (q (w 0x6f400f80b101de 0x35a4285883081b3 0x24d43c98af31e1a 0x39cc2a38ab30a9a) (w 0x10145e981570266 0x41e077869102fe 0x56c08386130f81 0x11142028bd302a2))) (q (q (w 0x36405880ef02fe 0x3b92083c01f0d22 0x17147a0817787c2 0x20ec44b46df82fe) (w 0x104236fc5c50dbe 0x99c73741b98372 0xc9431e83e11766 0x119c628471782fe)) (q (w 0x28260dc874f1446 0x18f41928717106e 0x23fc44e88c707c2 0x5fc22281070dbe) (w 0x7e058801f01b2 0x209206ccac31021 0x2d7a083c80501f6 0x1b7e0778e151a42)))) (q (q (q (w 0x36438bc28b1795 0x5fc1f0814515da 0x1b143c2881081b3 0xc9431e8a0894df) (w 0xf8406c87fd14de 0x3bc36f8e15020e 0x11140bf801f0162 0x8e43b3819281b3)) (q (w 0x3e0c41d85d5108e 0x41e362869f1a42 0xc941458bbb0371 0x6e61f088971062) (w 0x16474a83251a4d 0x4cc0a481950326 0x1b7e1f080ef0e2e 0x225442181331dfd))) (q (q (w 0xf840dc86df12c2 0x2f5c1ac8267020e 0x1e1433c8f4b0c6a 0x3bc06c8d1d0d3e) (w 0x5fc00f86c50162 0x332c3c4401f888a 0xa2c1698a468163 0x10443c0854c81b3)) (q (w 0x4fc10785d507ca 0x1bf448d8184820f 0x3d1c00f417f9276 0xc8418d8730803f) (w 0x11161db8e288373 0x1b7e2ca85dd0c21 0x1c5e33a868306e9 0x283a04cc1550131)))))) (q (q (q (q (q (w 0x4e44a747819242 0x2e441cd87808f13 0x282636286969237 0x29be2cc85ab1da9) (w 0x2cc2557cabf0bf9 0x249c0c04abf822a 0x1bc2858cd89587 0x2bce018854495db)) (q (w 0x10ae215832f13ed 0x27de131826106ed 0x24842068b910821 0x27c09381dc9663) (w 0x7bc71a80cc966f 0x169421841ef834a 0x3bc421745a58b2a 0x1e7c5894b638852))) (q (q (w 0x15946184b138e06 0x2e4618282d88acb 0x2ee60c08b950df1 0x9b25ddc39104d9) (w 0x32dc37f4bcb9c3a 0xb14035850f179f 0x318e1908920858b 0x7ba040c0811871)) (q (w 0x1cba0f7c09f0466 0x104a61cc3950742 0x3b72631c40d18c6 0x2cc65988c630586) (w 0x2c62642c1150f89 0xb742094b19822a 0x3b1216ec39b069e 0x10da65bc25b0992)))) (q (q (q (w 0x115c25b8011002a 0x10d42a54ccb88ba 0x152e1258b62886b 0x1726a6c75d0891) (w 0x14b4560405d8286 0x37da560c5af0d42 0x9a405e4d67828a 0xf14364854a817b)) (q (w 0x36b675182aa8a97 0x326a6e7c63d1035 0x326e209840d07b6 0x2f61af80010179) (w 0x2c2a1a6c34d0555 0x1c7c6d64b0b828a 0x16ac7624dad8eb2 0x1bc40844df78b32))) (q (q (w 0x762084c0ed0d9e 0x1d2464041d9845e 0x2a8a378ce3f0bfa 0x277a010c63d0042) (w 0xca43f24aa38b0a 0x2b40664c81864a 0x38a63648b629c2b 0xd3a144c14b0511)) (q (w 0x1a7a38ec2ab0e3a 0x14b429e43a98752 0x253a737c5991cbf 0x51410e8e8b81f2) (w 0x3a6674c87929d2b 0x3a6e33b868506e5 0x1d0a751c08f057d 0x36c60a48db11d02))))) (q (q (q (q (w 0x2ab2438c93b10e1 0x2ab62888327187a 0x150a06dc0db1b81 0x2c008843b025a) (w 0x196c66584b7002a 0x36c61f68db0987b 0x61a5e7cbcf030d 0x16bc70347358e6a)) (q (w 0x2b3e56784869b83 0x38f2703c67d0a79 0x8646dc4e3d80de 0x98c1df83549b73) (w 0xa2c7904e8184be 0xa2c2338f209d9b 0x3bfe289860c9de3 0x36da781c0df0259))) (q (q (w 0x19cc5044f0d8cfa 0x25562d089549e43 0x30363508c0d1cdd 0x366435b86191e19) (w 0x294c6db4d998b42 0x294e2d08ccb187a 0x4461ec4b70875 0x2afc506867d1c1a)) (q (w 0x16846658a531b6e 0x1adc6cc8f2094a7 0x36cc7b74d998b42 0x18dc44b4db387be) (w 0x17547114e0d8c72 0x395661c8e549c47 0x3c3628285850bfd 0xf7418ac3150821)))) (q (q (q (w 0x14bc69d43dd9caa 0x3956733853f0322 0x15140aa814f086d 0x4742d78e671caa) (w 0xc561f183149cab 0x251a66fccdf0bf1 0x5144604947843a 0x381e70386b69e43)) (q (w 0x3c1266bccd710c1 0xc847634f058246 0x1dba796c413081a 0x2f461178c5f17a2) (w 0x63a2c7ce430b1d 0x18c4654c5f80e6 0x10d47058c8a9c87 0x30d60318c34886b))) (q (q (w 0x104a645c063162d 0x362a705c3a1063a 0x1b3c3ae4d8b8682 0x1d762e2885e8d9f) (w 0x1dd272ac22d1ca9 0x15ec6184f3f80fe 0x1b0a7a4c5fd0bf2 0x190c24e4f4b87de)) (q (w 0x199a7a6c4510122 0x1a045404f578c92 0x1d1c76e8f2c9edf 0x370e0a28dc29e5b) (w 0x3de607e80f30db5 0x1b627bac5151ee9 0x3dbc62b4b17962e 0x1264275847d0022))))))))) (q (q (q (q (q (q (q (q (w 0x11440488f4d1cde 0x14bc08b853e98af 0x3dbe005843a9e9b 0x2aea7bdc28b1495) (w 0x93c3074abb88ce 0x3e3e0908cb49f0f 0x3e4624e804b0929 0x1ec27c9ce8110c1)) (q (w 0x92442b4f958256 0xc6c25f8f5a90af 0xc9c3c544bf8586 0x36e66dc87e48f17) (w 0x2c3607b8b0d0db1 0x2c0a7cbc1430272 0xf6c4ef4f998626 0x88c11587dc9f37))) (q (q (w 0x3e7e1f0888e9f3b 0x2d627d0c6db1e91 0x1c0439087570daa 0x3d5a36ac3250dfe) (w 0x3a841b84f578a16 0x2bd60438af49f47 0x155a7d2c12b17ad 0x36d42ad4fa78a56)) (q (w 0xf542dd86c29b6b 0x22227d4c3711042 0x18e45c24fab864a 0x1a2c4514fad864a) (w 0x15147c7853c9f5f 0x3ec631e8e4c9f1f 0x3ba419f8e1f06ed 0x4c64f9829b0262)))) (q (q (q (w 0x87c3a78329081d 0x18d43374e1f873a 0x103c3aa87b913ae 0x242411183290a22) (w 0x179c23d4fb3873a 0x3ce27dac55b0aba 0x18b446a87f31446 0xabc5d88971046a)) (q (w 0x275c3bb88fb0c6a 0x27cc141834713d6 0x55c3488e8f06ea 0x27cc1ea8fb293e7) (w 0x1fcc4b888d512da 0x122c4578833046a 0x37e411681950262 0x275a098c87902ae))) (q (q (w 0xd1c4f9c377055e 0x4c404280790eee 0x27ca098c69102ae 0x1e43bb834702a2) (w 0x2e224f9c691010a 0x19d453b4b898612 0xe140e181ac9d1f 0x148a072c1e701ca)) (q (w 0x36340e1c4a9095e 0x3cdc33641e78b2a 0xca41f084110cdb 0x1a4446b87f5118a) (w 0x194c27e8f8d0d1e 0x1a842ca81c30d66 0xca4336840e9e73 0x230c46a87f307c2))))) (q (q (q (q (w 0x3e3433b869103ce 0x194c79c801f0386 0x1a8435b86b30722 0x8fc30684fd040a) (w 0x70e2ca8611047a 0x6b42ac800d08f5 0x39635b838501ca 0x1a843088def144d)) (q (w 0x12bc07241ad8b2a 0x70c2ca86110d42 0x9b2072c1ad144e 0x18dc33387bf0eb2) (w 0x194c291825311ae 0x23f435b86b30722 0x12bc0728853102a 0x13f430886a10952))) (q (q (w 0x7c0e185950c1a 0x1e1429141ad8f0a 0x12a425781ad049e 0x6b62ca860d0c22) (w 0x2ffc2b983850381 0x7062ca86a10a5a 0x17540a4846718d5 0x15cc461819b07da)) (q (w 0x23ec68e86770d22 0x1adc0e08851120e 0x184410286a101ca 0x1e140d681c30b2a) (w 0x6b61f08a3881cb 0x70613182650d0d 0x70e112820f0fbd 0x70c424820d0fd5)))) (q (q (q (w 0x8362ed80e483cf 0x103e457801f1161 0x2cd22cac32715c5 0x1ac47d466d96c2) (w 0x13c47344a278fe6 0x31ae36489e09473 0x37be43e801f10f1 0x39a664e801f0861)) (q (w 0x1f1279cc0930331 0x10dc7424fb38d1a 0x10c40088015096e 0x1f2a742c51d1c6a) (w 0x19cc61947cb8bbe 0x3ede2e486c29867 0x60265ec6371979 0x72a00dc1850036))) (q (q (w 0x6c36d4fb987c2 0x1d4c49d86fd1886 0x36ec60e46db8e9e 0xc01d803d10ee) (w 0x36c00d81851cca 0x21c46d986f90f26 0x16da001c1450b8e 0xee2a285410ad2)) (q (w 0x36e3f3808d1159 0x21c3ef814f0f8d 0x53c79f4877811a 0x355443b884f0fe2) (w 0xcea43bc1990326 0x14f2165c2cb05a2 0x3076665833b8b3e 0x26ba6d9c6850351)))))) (q (q (q (q (q (w 0x128a6ddc27f178e 0x1a142ab4e658af2 0x10ec2ab4f3f8cf2 0x7c4614fbb8872) (w 0x1ebc32c4fbd918a 0x26ec1ab4fbf8e62 0x12ac10483911f83 0x3f0e1a583e51366)) (q (w 0x3c041bb80530915 0x3f0c428895b0472 0x256e19f83250c26 0x1a744ad86411131) (w 0x256e5f888d50d22 0xd2c1c883a51f81 0x3f0e31f88fa9f83 0x122c6e2860500a5))) (q (q (w 0x241c0af8bd306ee 0x1a445f889e512b6 0xce4407495b867e 0x2dbc12a84a509da) (w 0x14c420e81ed0bda 0x371c49b829b00a6 0x278408d848b1b8a 0x57c1bb8bd90cc2)) (q (w 0x57c7898691067e 0x256c3488879120e 0x54430987768673 0xcfc43c8d2f1e26) (w 0x24347e1480f8d22 0x3c641bb8053040a 0x1a74407811b0916 0x256c484833f0d22)))) (q (q (q (w 0xe7472443398672 0x235467e8b14901f 0x2aa619c8aa892b7 0xe7c7244fc3921e) (w 0x3f1e12087f29f8b 0x203c72588330652 0x18d447d85cd07ca 0x22bc34889d713d6)) (q (w 0x256c4f981970672 0x256e19c88af0d22 0xf9435f89591c3d 0x20cc3f98339115e) (w 0x24245098245049e 0x256e4f9819712b6 0x17544f9cd83120d 0x102a509c8790b76))) (q (q (w 0xc9467b4d83873e 0x242446a82171c3f 0x2aa44878d2119fa 0x1a444ad88991426) (w 0x81452087f292b7 0x392c507851111f6 0x14247df4a1396ce 0xa9404b866904d2)) (q (w 0xa0c42f871b0f66 0xf541ed83e306e2 0xc9431c890b1426 0x16ec2e289f29427) (w 0x33f448488d51426 0x1a4443c890f1a42 0x4c444c8339115e 0x27924f9c95b10a2))))) (q (q (q (q (w 0x1a9c2028a138d9a 0xdc402487769553 0xfdc4b883471762 0x21443488c45046e) (w 0x14c3bb4fc992b6 0x9c1ba8371068e 0x3c044b6823907aa 0xc943488aa90956)) (q (w 0x256c42881311132 0x27cc7e488d5073e 0x2352098c339115e 0x2cbc47d495b9c42) (w 0x22bc4ad8b1493e7 0x3f1c4f9495b8672 0x203c48685111066 0xce445782170f9e))) (q (q (w 0x55c428815f120e 0x4c40a8815b0eee 0xc94255413192b6 0x24246908fc28673) (w 0x37c0b841318262 0x4cc0778a8682e3 0x1fda4adc185030e 0x1be24f9c66f0a1e)) (q (w 0x297607c8a5d1716 0x2aa65b08d931bdd 0xaec7b2808b0679 0x98412f800f0592) (w 0x2eac3ce433d859e 0x2e2e00780090026 0x16344fb87670801 0x24009879d0d22)))) (q (q (q (w 0xb3e16a82cf001e 0xcf2200c68b1115 0xcf6167835f0c82 0xf8419e82b10edd) (w 0x240078779059e 0x142c4c042b18026 0xac440142cf88ce 0xcf63b885d88563)) (q (w 0x36fa3b8c51d0c1d 0x15725d5c25f04c6 0x1a4c0af84831a7a 0x169c4e84d3d8a56) (w 0xa4c235863093a3 0x179c247847a8527 0x1a741c681970aba 0x1ddc29582370d1e))) (q (q (w 0x4c3c88a310d1a 0xac4401800f0012 0x32cc3ba4def9082 0x1b1c55487851102) (w 0x24009868b1116 0x37be6f782b1001e 0x27843658a991101 0x1e1c6fa4fc38562)) (q (w 0xdbc7e1874310fa 0x24009876f0516 0x10026fac3ed001e 0x37d46d782b10d8e) (w 0x16ec6814def9bde 0x1f5c547858c9a07 0x39ec09985510f0e 0x119c13182c90d22))))))) (q (q (q (q (q (q (w 0x200c15887c310fa 0x2a3c0de8874951f 0x39ec3b3884d0baa 0x21f413182c90d22) (w 0x243ce82b10f86 0x1f0e4018013001e 0x256435f8d191b21 0x1f0e6f787c2951f)) (q (w 0x3e4c68cc6891115 0x1f0c4308dbf10f2 0xac4401825f04c6 0x222c34488788f87) (w 0x99412f8b469bdf 0x34ac5b58fb6968f 0x134e1f084d29a57 0x13142b18f2d19ad))) (q (q (w 0x103454e85fd0722 0x1f643eb87591336 0x134c3dc86670d7e 0x142c1f0888510de) (w 0x18dc20282b10452 0x134e5418e4c898b 0x134c18d8d2b0989 0x1014158822907c2)) (q (w 0x2d1c32f44c58c6e 0x5ac4fb45638c46 0x2400984c50f3a 0x1734420868f001e) (w 0x4c00485c50f22 0x8a428589a5001e 0x2102262c4050562 0xf841f2879d192a)))) (q (q (q (w 0x3c00482630026 0x1e4434783d504c2 0x3c00980091966 0x1a4c2c644c5898a) (w 0x2a0c659887c9507 0x1ec410889a49507 0x17341ea850b1716 0x21a454183f7109a)) (q (w 0x3c004879d098a 0x20ec43e4b478026 0xfdc42685cd168e 0x24009879d1506) (w 0x2a0e2628869001e 0x1f1c42e83371875 0x119c16782271d9a 0x2400986370f86))) (q (q (w 0x21a4130825f001e 0x158a130ca83098a 0xb26132825f0592 0x2a0c13081450f85) (w 0x309c03787c284c3 0x18d4320843f0ede 0x1aa432982c90c4e 0x1e543cb894314ce)) (q (w 0x222c1c885870bee 0x21847c9882319ae 0x97c00780090026 0x1314434850b04ca) (w 0x208e7b8885c8ac7 0x142c5a3c9830bed 0x1aec3298d869717 0x217c3b14cd78d8e))))) (q (q (q (q (w 0x1bc29e843f184e 0x19043bb876f0a56 0x335c44582c90afe 0x1e4426288690a16) (w 0x3c009800904c2 0x10042b14cd78aea 0x16044f887768803 0x10041e28017025a)) (q (w 0x1314434857519ae 0x4c00482610f22 0x5d42b1834b001e 0x9863e186371716) (w 0x100636383c516f1 0xd6e4308cdb06b5 0x221c0e084af0d49 0x158e29582d50d1e))) (q (q (w 0x4c2e2879108fe 0x9842dd800f0012 0x5bc3b58ab896f3 0x155c32084610ede) (w 0x1f0c34786c71832 0x4c2e287910a56 0x1314434800f0012 0x5be5bc82610b76)) (q (w 0x208a5bcc3e70d7d 0x1f0c363868f00de 0x1bc320885c9047 0x208e41187c30592) (w 0x1f0c320806f0edd 0x208c43e801f0592 0x21a400780090026 0x208e0b78879098a)))) (q (q (q (w 0x10cc77a81370305 0x288c53382930912 0x1efc3d987b70e06 0x97c31386530cce) (w 0x142c442886f04ca 0x208c0b788791506 0x17242df86370f86 0x7a400b429384c2)) (q (w 0x117c61384010eca 0x5bc43c847f087e 0x131443487c31046 0x3c00980090c6e) (w 0x299c220848883d3 0x199c14987b70946 0x21e4285888510de 0x16fc31b882302de))) (q (q (w 0x98431386530b92 0x3464132825f03d2 0x18aa0b7c16f10f2 0xb220f4c62d08e2) (w 0x21d435382618c7e 0x30643c8429382de 0x100652b8879003e 0x21e400f84150f21)) (q (w 0x24009863f14ae 0x21d4132825f001e 0x5be149888b02de 0xa4e11483251925) (w 0x3c00480130801 0x1b1c31f826504be 0x1b2c4ba426584c2 0x117e2d185448803)))))) (q (q (q (q (q (w 0xb542b185db0d49 0x706347852b0382 0x1dbc77889e10f21 0x1e7431b87c31b5e) (w 0x5bc44086cb13ca 0x3c00482650eea 0x8fc3dd42658026 0x11c61f68ee485ab)) (q (w 0xd6a244c4cb0c21 0x98c1c8839f074a 0x3eb212fc25f001e 0x139c131c5cf16b6) (w 0x119c41d83db07c6 0x97c0e0887d0956 0x19043b783251bde 0x98416487750c6a))) (q (q (w 0x5bc440886f1116 0x2400982650ef2 0x5bc4408aa9001e 0x4e2c986108013) (w 0x60a0b7c5a31911 0x1a3c2ab41c1807a 0x9860ac8a2084bf 0x2421d843904bd)) (q (w 0x996344877684bf 0x4cc0af8ead0f39 0x83c69b868f0aba 0x97c2dd85e1109a) (w 0x129c25684390966 0x157212fc0090876 0x1a3c004843b0872 0x8a410b8d371462)))) (q (q (q (w 0x12b4259825f1ca2 0x97e2a38009094e 0x26d2164c39f0395 0x3c7c3b7435b864a) (w 0x97c42683e506b6 0x5ac2ae425f8d1e 0x10ec21c825f098b 0x3eea12fc68f0012)) (q (w 0x1cfc1b245638b76 0x1a3c004856286cb 0x157409983648ac7 0x158c36187d30d1e) (w 0x10e412f879d07c2 0x1b6212fc0090876 0x7a22b1c0f501fe 0x29da39fc7730ebe))) (q (q (w 0x10f47b886410d8e 0x1a3c12f8c5d086e 0x2425384b3095a 0x21a63a28a1c9047) (w 0x21a2437cc2106cd 0xa2c4378fbb0b76 0x10e43ce88230ede 0x208e004868f0876)) (q (w 0x10e47dd84c50bd9 0x97c62e8b730876 0x2425984a7095a 0x29da262c8230d1e) (w 0x168c29e45ed8c7e 0x1dec31f84e09047 0xd2c21b843d0d16 0x12cc56580090546))))) (q (q (q (q (w 0x138600484a7095a 0x125424c808f0a49 0x2b2c21c84370c86 0x2425384ad0966) (w 0x1dea270c4e10ede 0x1384292cdb70d16 0x1386004843b086e 0x99673482650ef5)) (q (w 0x129c25984c509c2 0x17b2270c009095a 0x12b42598acb0d4e 0x10f40048437094e) (w 0xcfc35589e490df 0x2c4c4a346ab8d22 0x394410e86ab0f3a 0x3bc66d85750f62))) (q (q (w 0x150429e8bc31b6e 0x10f4437877b1cd2 0x131464e843b086e 0x2425384ad0966) (w 0x18dc270c4e10f8a 0x10f43208a768d57 0x21be00484a7086e 0x2d8443cccb31ca1)) (q (w 0xd2c044877710de 0x12b42628c9d09c2 0x21be00484b3094e 0x344c35282d11af5) (w 0x1e74348833f0d0e 0x36dc3b7843d1de2 0x2f0c3d8886f0d56 0x327427084370876)))) (q (q (q (w 0x12cc25384ad098a 0x131464e88790012 0x2425984a7095a 0x12b4262826509c2) (w 0x99600484b3094e 0x10dc292443d9f66 0x9943e280090876 0x327221ec43d0eee)) (q (w 0x10f472884c51966 0x2425984a7095a 0x8e405c443d89c2 0x177c06344b38bc6) (w 0x1a1e2ed80c68a4b 0x193e0c2864f030d 0x1502352cdeb14ed 0x47c3c846ab8242))) (q (q (w 0x56c3c8479d821e 0x1cc3c8486f82a2 0x2143c8487980fe 0x1dc70a488580f2) (w 0x1aa43e48c36943b 0x15023e4c3a50436 0x295e1ae8a218c3a 0x17fa53bccd10555)) (q (w 0x1a1452b4a838b06 0x26fc1ab8b138d3a 0x114465a8d8c9717 0x35d4018863f1843) (w 0x2bce01a8af298bb 0x13be06a84ef0195 0x27ba644c32f0781 0xc944e54c9d9442)))))))) (q (q (q (q (q (q (q (w 0x33462f28bde9397 0x335e192863d09a5 0x2a7e1458467153d 0x4840148be515e5) (w 0x336e1928d8297cb 0x2602167c5c7059d 0x3e02689c5c309fe 0x150268ccaab1df6)) (q (w 0xd629580350062 0x34ae1028313085d 0x13ce27984f70ab1 0x61227bc06f1975) (w 0x14fa020c05f0082 0x35265dc52b0b26 0x33b2067c0cf03d6 0x8b417941eb8a5e))) (q (q (w 0x75c1e881dc85e7 0xf46018825c83bb 0x2f7a224c4bb0891 0x17946654ced8bb6) (w 0x360e22986aa9a6f 0x117a6c3c59b0a7d 0x19cc2b9445f823a 0x32ec67685db01c2)) (q (w 0x17842b740e18a56 0xa2c05885529977 0x119c0a485d51146 0x150430489308163) (w 0x1e9462d45539b7a 0x18d436189318fa6 0x241427488cd13ae 0x36de5b085d507ca)))) (q (q (q (w 0x2f8e1c6893717c5 0x87c20885e90e9d 0xf5445187fb064a 0xdc4482807900e6) (w 0x20f40298d11032e 0x17cc4b489d70c6a 0x3c2c5f18917023a 0x484088877b13ca)) (q (w 0x36dc42c4deb96c2 0x245c6f58239037a 0x2794785896917c6 0x484088877b0be6) (w 0xca45074deb96c2 0x237c5d787fb07c2 0x8141288239049e 0xdba6f7c54716c2))) (q (q (w 0x10241b7c74f1276 0xf844178323043e 0x1e846284409907a 0xa2c5f987a18552) (w 0x237c0f9863508ce 0x228c48287fb0812 0x1dec797807b00e6 0x16408889dd023a)) (q (w 0x37bc0cb81931762 0x24126f7c53516c2 0x2c61f680b10f0a 0x37bc0aa88591b5e) (w 0x17cc4b489e1122e 0x2d8409081110ef6 0x245c0998dee9beb 0x19043a289ef0276))))) (q (q (q (q (w 0x4ee1f086bf0fb2 0x26da70acb611bea 0x21640cb89b78266 0x1fec6a3824f00e6) (w 0x20bc70a88a30812 0x4743bd883d1bea 0x2d84088812113ba 0xdbc20544098a6a)) (q (w 0x2d8409d4df5864a 0x14fc01589488277 0x168c22f8d550332 0x20bc6fa4949848a) (w 0xf8409d89491146 0x4ee5b0888b0812 0x14fc65182831449 0x64c0ca860900b2))) (q (q (w 0x28964eb863513ca 0x28940af897b122d 0xf9441788a3064a 0x20f478088590412) (w 0x4ec4668deb1292 0x34f2512cb611116 0x36dc48b815f17c6 0x3c0442c8a2513d6)) (q (w 0x23344f286911bd6 0x22e209dcb610276 0x2d8409d89dd05ea 0x33e42054a258a6a) (w 0xe44145863907c2 0x277434889bf119a 0x4ec45c83250a6a 0x28965b08a251146)))) (q (q (q (w 0x10dc0738a211b7d 0x2f0c30481931aaa 0x18242a240e78a7e 0x10ec6df8d550c3a) (w 0x39e07386850a5e 0x39c5f28e2d0aa5 0xea4512869d01cf 0x14d409d88b913ba)) (q (w 0x216209dcb611116 0x10dc0a786410162 0x10246f785411aaa 0x245c4668c050cee) (w 0x27940f982510d36 0x4ec46f896913c2 0x2c62f98b611116 0x4b209dc21315dd))) (q (q (w 0x14fc6de8f0301c2 0x1cba070c5310b26 0x154e18a8409998e 0x277625284af0b6d) (w 0x201a45ec63f1179 0x2896115822901b6 0x2f8e64c84730015 0x2f964d28665141d)) (q (w 0x326631a89ef081d 0x159c27684cb1d89 0x17f44938b1099f3 0x161c4dd853e9b6f) (w 0x12aa6f5c5350aea 0x1b7c65b4def87c2 0x8e436285a11efa 0x37d631f88ac996f)))))) (q (q (q (q (q (w 0x2ade3ea8ab70859 0x341c1cb871504dd 0xa94354801d05c2 0x1d1438f89430552) (w 0xc9433887bf0f6a 0x1b5a338c6390516 0x7413787131eb2 0x1c7c51182a9054a)) (q (w 0xa2c19287bf0f66 0x145c762426f8c72 0x9bc04b46d78a3a 0x13f431c88b5072e) (w 0x13f433886571bde 0x2e7a137c325116a 0x169c2dd895307be 0x18e41378d7d0c2a))) (q (q (w 0x9144f288a50516 0x23e42dd86110aea 0x26d46f78b9f040a 0x2234145832507c2) (w 0x18d44f288a51b5e 0xc4c3d38ab684df 0x22c44758b8f18a2 0x9bc4538a1113c2)) (q (w 0x22942f988b51152 0x18d46d7888d13ca 0x2c4207426f8c7e 0x9be13788b913c2) (w 0x2e7c5c78e910fb1 0x22a431c83250d7e 0x36bc446828b116a 0xf8434b868f1162)))) (q (q (q (w 0x7cc45389e5114a 0x2e84422465784de 0x22e42078cb70c72 0x229c45883e10cae) (w 0x9bc34b81f30d1e 0x36bc452888d0516 0x11442f6426f93ca 0x195e33b8675134e)) (q (w 0x22bc32b8c5b1159 0x1a7434788b10112 0x1e941a4888d0c82 0x1afc3ec87450fa6) (w 0x1b2c45386c507c2 0x195c5a0467184de 0x1a743388637115a 0x1d141a4888d0c82))) (q (q (w 0x229c1f086bf0fb2 0x9bc36288b90d96 0x19c649886be8caf 0xf941b881571089) (w 0x19c6141867107aa 0x14041f183db16b5 0x25c33486bf1c5e 0x288c3d387b30faa)) (q (w 0x22a447586710c62 0x34b2338c325115a 0xf941ba88450d0a 0x1312389c15f07aa) (w 0x8145d88197126e 0x57c43d8713136a 0x223419286711162 0x275c0de86350c82))))) (q (q (q (q (w 0x229c32b88a50d22 0x9bc36288b90d96 0x195e194897a84df 0x19c60ae81530f89) (w 0x353a23ec47d1cb1 0x5644224713864a 0x22b44f5888c8e2b 0x14d42078fab0d1e)) (q (w 0x361445c49319172 0x254c49888a692a7 0x24c645c8535081e 0x25ee19283e11369) (w 0x7a43af8cc90d79 0x1ee404b85090a06 0x1d3c3aa8a2312b2 0x326400f88b51152))) (q (q (w 0xdea0f4c8b90a6a 0x18ac1418461142e 0x154c35e475f8c5a 0x25c334850905c6) (w 0x22a43af8a230f66 0xf6c1ea868f116a 0xc942098c99136a 0x1d7a2a9c8b9081e)) (q (w 0x7a42a987d30f4a 0x326434789b507aa 0x25ec452816b064a 0x14d42078931108a) (w 0x139439f41e99172 0x33343c9455398c2 0xf8461785530e7f 0x7c45a88a91b3a)))) (q (q (q (w 0x22344ec88a51932 0x22e429a88ad03d2 0x26ac2dd8b9e83d3 0x4641f084c50516) (w 0x28f4452888d021a 0x37e43f389eb02b2 0x28941158827100e 0x7a410282230452)) (q (w 0x14d42078c990d1e 0x24c442288b9115a 0x13163638f8c83d3 0x103c34781e9114e) (w 0x7a645688b90a6a 0x83c498c3e51369 0x22ca4d3c32512f7 0x103c34781e91a3a))) (q (q (w 0x1d3a0f4c8b90a6a 0x216c43949ab995a 0x229445885c510b7 0x223436389e512a6) (w 0x22bc45c8b611166 0x6f44524a1183d2 0x22b44468a1782ee 0x22cc2e28a11114e)) (q (w 0x7a445788b916c2 0x284420a88b09423 0x19144f74a11915a 0x3632512c8ad1422) (w 0x168451ec6970cee 0x7a445788b90d8a 0x2ade4568a110c8a 0x229c7588c57100d))))))) (q (q (q (q (w 0x2adc45989750d8e 0x19144528a251162 0x7a44578a1113b2 0x32cc0f4c8b9115a) (w 0x28961928e4a9423 0x16ec2e687150719 0x28444d188b08e2b 0x142c39f85fe956f)) (q (w 0x4142c0829c9743 0x22340f4806f02ea 0x30be413821d156e 0x155c0998461159d) (w 0x155e295868f071a 0x16ec6db8ccf14d9 0x1bc31e850b0aae 0x2adc446852b03d2))) (q (q (w 0x326650888b10d1e 0x3262656c0050259 0x30bc4578827043a 0x36f41f28d80985f) (w 0x88c0ac8671108a 0x1a3c45c8cfd114e 0x201c38a852b104e 0x19c650888b1185e)) (q (w 0x229c42283e51449 0x22c434788b919fa 0x2adc446863b1422 0x37dc29e8d3703d2) (w 0x1c54338838d0922 0x22e461788070a56 0x19c650888b10d1e 0x18ec38ac50b012d)))) (q (q (q (w 0x18ec2858712944b 0x229c1118ab7111a 0x22c434788b919fa 0x22bc2c081e91422) (w 0x193a338c8270ce2 0x61c5ab85370082 0x201c03782291036 0xc94285863d1152)) (q (w 0x1efc38f8703111a 0x2292389c7b714ce 0x254c4584c2f87c2 0x278445849539422) (w 0x28943898d4e9933 0x223431d850b064a 0x2292389c8070452 0x18c462882831042))) (q (q (w 0x1af42dd855908c2 0x2564590884502b2 0x289438987b31446 0x19c40db8953114e) (w 0x223431d8a111162 0x22e20f4c1e9156e 0x19c60f488b31b26 0x22e43388b61081d)) (w 0xf4c1e91166 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,170157302114651187086601204246794580754457),(4,163),(5,119860593524869),(8,119860593524871),(9,9445746397715938058400),(10,119860593524883),(11,702641815212294172),(13,1261025489527685125),(15,16979255381),(16,3578997139463481761797),(18,7674638256168252850309),(22,66800826099900788803485832),(25,8560307180278673342613),(26,118211795525765),(29,76170591736445543856177300),(32,10330505465492771381255),(41,91819959591047),(46,10330568516987066195975),(64,5131994374424140835061297017135237),(65,1044947826981871749),(68,92914571714612),(75,1657381842846228521),(76,6641544022998964535348),(77,1013431426018943123),(85,9961593115210722435078),(88,123709353566332),(92,67103020661321796974485639),(94,421967749017621098016838501415330152333316),(99,1108007568553951367),(103,67405289081771194986889352),(108,468412848516030505),(109,6641516992599805034512),(112,68010157995618205814718616),(113,6752283043033209102486),(114,1153060607929073883),(115,636371608423672212854179831956),(116,13422428227),(117,116010960257179),(118,548888),(123,14942159953224739758086),(130,810733705034899477),(131,391848904930615321),(132,25388475337673277540712452),(152,116560514719828),(154,983009019136208714960300400665),(157,11806208975237504294929),(166,212945636025492529259076435972),(183,1013428127954018461),(184,7895918115861831000198),(187,51681409032233),(191,1042470337879146586326182313991),(211,1013416029299327124),(212,117112082899092),(214,3210026235790281146393),(215,31434469634434311320240136),(218,118211795820692),(220,1842030526073356337),(221,127556771184694),(222,1646775),(224,10330352335408188260359),(225,711647910324084761),(226,99517144965267),(227,3579060203603771187241),(228,547232368000732618430704918670),(229,2398355985748178763798),(230,62870636581021727692275848),(233,905323041642455173),(236,626464157218677831915835392145),(237,1108007568822427783),(238,5111711971772587458231506138464396),(243,864777999537676313),(244,12080611380),(245,117111143178387),(247,557121078272726585324201902213),(249,15571099841),(262,1153060607929049303),(300,436896996973273129),(301,1153045214430617760),(302,761196308224704645),(303,968354193227153473),(304,1013428126947205273),(305,20771114478476800894792357039871213609),(306,99515601305732),(310,1441187618913247257),(311,123707138973748),(320,810742502202318980),(322,170427993677865),(324,1396163716931985415),(329,257520847020746148896355549192),(330,262460819745340580137078677510),(334,29319845655344686706098184),(335,95668787273862),(336,100067437764742),(344,12886237208),(345,117111478722707),(347,89464347790445215167488017),(354,31434764849902829858619409),(356,37781330218940160975044630),(357,102816216842384),(358,2109610781212689651809977171755033),(359,3579060203601556398102),(361,170981038014502),(362,9445746393866908999839),(363,328798510617272345),(364,102266259734690),(366,96725429056282854917668884),(370,864788446912512165),(372,76472859994752709356159124),(375,1441187618913255455),(377,8191345248066774179987),(378,138550613188756),(379,130302598054029),(383,8302034746649542385821),(384,95668787273871),(391,9445602259984048185489),(394,1441187618040913952),(396,3468280653921189625873),(412,35738289143849),(413,1013427028241260740),(414,2150173131189928875084353894891550),(420,170428664832041),(422,732891937578996597262670536712),(429,35738288988192),(432,19647332212727234408218646),(434,231451358846998),(439,176475777458217),(440,104465886920854),(444,2892073),(448,1878035133500973082),(451,4503234731599910820776388678795406),(452,959366237170901128),(453,53332622893123),(454,122060220833942),(468,140751784026265),(469,990909030104211613),(472,9445602249538486378641),(474,851279847053607069),(475,1139514621721690274),(476,1139514621251829917),(480,869298643609600157),(483,100617462063261),(487,7084410015749225414812),(488,761199057473577093),(489,11806353092076257017881),(492,2629694),(494,1000352269719158940293994381341),(500,210013029621791),(504,869299743725289634),(511,53332488675360),(512,123708548587689),(513,18740379530540038844760072),(516,262472608284849956900372332588),(522,1761481),(524,180758892994059742028555821076),(531,77380587377125211902304409),(533,5192923322692747408753945948192913),(536,981901280825409620),(537,262470492295739760873408970758),(538,123625283051928447866822660),(539,887298196832829572),(540,896305396087570564),(541,950348591616016516),(542,9798992004),(546,9334867748498441519252),(547,1004350550021955609),(548,1459212464192790532),(550,1139523419156750481),(551,1044949476249747589),(559,1013427027301343385),(567,32039855025575894636969988),(568,51680737828895),(570,7674777890300112208007),(573,113263121064070),(574,547234182496469370972278947974),(577,999917329071923353),(580,9445746397715266904224),(581,815235655193903188),(584,1108003719927685270),(585,1153027619291398207),(592,292768064666312729),(593,15053020595190753755202),(595,923326993851793540),(597,35738289143856),(598,932334193106534532),(600,113263121064079),(601,8301967165713808564359),(602,2629726),(603,119860593524899),(606,855784546662342809),(607,911161349451776070013604601903),(610,139104731340993),(612,1153060607123661005),(617,31435650307129169282465824),(618,108313439338637),(621,959367338091946117),(622,29319919473864323226796049),(624,80273342496840),(625,1657381843852976176),(626,13209454081025988223008),(627,468422195304538160),(628,47833118335007),(631,7637744768020833730696),(633,131406069620886),(635,89464347903042902634561561),(637,71939277553794800009076881),(658,9076811512392852299911),(659,123159329702032),(660,123160269340830),(669,2150098843603716468584700197396484),(676,4503148070054836992469201363058833),(677,9335065932172423872669),(681,487342837612791354812980556332859304460320),(682,7933050320630171631750),(683,4503227310606700725208936060493832),(684,122060220711062),(687,1013428127551529110),(689,14942245541958624911366),(690,123314344747336098826960923),(694,16980123829),(695,8191322755910046236806),(696,1044959371854258309),(710,135252682399907),(711,2515281262251981731506388558430236),(714,22064409012135406325628945),(718,68010121075103512023670824),(722,9335065932723455115348),(730,53331682910233),(736,12986944727088862855199),(741,12986944721041146249247),(756,227056131170377),(757,123314344747336099095494722),(758,1135031364603158724),(759,900803498021822473),(773,990910129816969369),(777,100617461899397),(781,77379554359467530198991007),(791,10921089541962360733732),(803,999917329071923359),(805,25636380751),(806,1958094),(807,46524683745734436907960492245091680262),(808,959367336615452819),(811,3210026235788737634321),(812,1639378441399271468),(815,138554371571884),(816,104465887043734),(821,141302278127741),(822,1139534415144861749),(835,9076811514592211124359),(849,9445872500151751557277),(850,1135034664614502596),(853,959382182505422981),(858,633901773896446660991476039839),(871,1463706163987136516),(872,138550545711189),(873,1787965337157812228),(874,46694123277847525458444566250060513305),(875,8302016732799110881332),(876,1823994134176776196),(877,8296300305348318085153005750108166),(878,7748447747163028619411),(879,9445872500154771439775),(880,188573224058918),(881,391851654179528726),(882,3547445),(883,31434100668023791245508616),(884,3252489),(885,3318029),(886,3318031),(887,3547409),(888,8032705744873831707113114852130845),(889,3252501),(890,1139527817807437981),(891,37480722203628425615786028),(894,3449113),(896,3514649),(897,3547417),(899,1396163717603188761),(900,3350811),(901,3416349),(902,1008906378532282399),(903,1044952225699930276),(904,3547423),(906,13577272065942689947689),(907,124807321936022),(908,3252519),(910,257509664014224383754369138696),(911,3547433),(912,3481897),(914,15975348768584749072392),(915,1769972931565568044),(916,14352044320389790793794),(917,1783483730447679532),(918,436896996302069782),(919,1819512527466643500),(920,1842030525603495980),(922,18135842811238431282331656),(925,103366375415981),(926,2548009),(927,2891838),(930,3547447),(931,14942340130748496445506),(932,1585320401255530525),(934,983009018435182895615164186628),(940,3547457),(941,3252549),(942,27716755543),(943,108207937621971962007044200),(944,58337607564905675761115289),(947,716156463525953590),(948,3481929),(949,2941257),(951,756685010740740136),(952,8302034753246612160657),(953,14610298737421724516418),(954,900800198816596040),(955,954843394345042004),(956,864771401797632064),(957,1134987379439861884),(958,12581147876616525348872),(959,391853304118173721),(960,122105418914195275392581664),(961,3449175),(962,2097353),(963,3514711),(964,3468379716618840866835),(965,10920940888539705581585),(968,963850593599782998),(973,25636118587),(974,7896021699202881994838),(976,31434654101875048415805448),(977,30239321538582),(978,3449191),(979,3481959),(982,436900847075967008),(984,684627416702812184),(988,3481969),(989,9445746393866908729503),(992,1008886589873487968),(993,1335320),(994,810728206269186100),(995,657604719426961424),(996,37782916774043985570406425),(997,9445746393866841620625),(998,3137905),(999,53331683188767),(1008,27716812838),(1009,1135031363059392648),(1014,8560158547195238596744),(1015,7933045808234115694745),(1020,1107989974220161063),(1024,53332622778400),(1030,1013428127752511638),(1031,436884901539864605),(1037,99135754491495030840434713),(1041,1013427028241186973),(1047,1134992872366907445),(1053,6308945993),(1055,1139534415213011092),(1062,711649014467035166),(1067,8302034753246343700625),(1069,6308683817),(1071,3383390),(1073,77680605177702377904586888),(1074,3837346149681387257897),(1075,968391031162069127),(1076,2547806),(1077,138554371571901),(1078,15053034108739421585474),(1079,7896030706402270937174),(1080,1860034479222349855),(1081,24025423913),(1083,5903647235698736742416),(1084,7895895594564756512854),(1085,118210922987667),(1087,66498779207020608142491780),(1089,1044952223686361241),(1090,7895967656007152246870),(1091,999917329072111816),(1092,53330676416543),(1098,391853303916847126),(1104,1441187619047702569),(1109,210560637919254),(1115,1010265462141159845005571407904),(1118,117111948648646),(1119,11806353092076257116189),(1125,15089828501747556081668),(1128,99516809379987),(1134,1441220604597878829),(1137,55012655588433900626952217),(1139,7859069664260307075112),(1141,900818887359651892),(1143,9482513769128321556613),(1144,1657381842376466449),(1145,202317119488045),(1146,824258248953725061),(1148,810733703222796349),(1153,12987070831177568067609),(1158,53332153016352),(1162,12986944723789992796192),(1165,122105418914195276265070624),(1168,1819512527936544812),(1169,11806208974138932191261),(1170,188022797295689),(1171,2892057),(1172,1107989974220185750),(1173,846776247090651269),(1174,210013029589023),(1175,28412966809682178847457288),(1176,35737349390367),(1177,869294245831483545),(1178,3383639),(1179,968374535467376775),(1180,28412966823212770012610568),(1181,3383607),(1182,2029313002488157380616),(1183,154485544902678),(1184,210013230915615),(1185,3416445),(1186,51509734935509093791522631834990166022),(1187,84628386433217747979804692),(1188,8301994188960907337876),(1189,13208868674100882374694),(1190,1265559328744988697),(1191,3468379716618840883220),(1192,262470492037476332793527459884),(1194,1153060607929000084),(1195,3210026233039958515732),(1196,3383679),(1197,693320777690042823561326043144),(1198,8265100717857529208985),(1199,154487692648521),(1200,5838921759),(1201,711654512695975969),(1202,27717525598),(1203,141304223498304),(1204,141295566454848),(1205,1153060609405583580),(1206,1013397337601654920),(1207,869299742987010207),(1208,869282149525799048),(1209,990909030104211609),(1210,17181515945),(1211,123708548489385),(1212,21542715454),(1213,35737349382169),(1214,12986944727638283100185),(1215,869283249036984350),(1216,29319919505397767626555414),(1217,2891870),(1218,53332622835744),(1219,1855536379099480096),(1220,210563725328464),(1221,1153021564997255208),(1222,3416405),(1223,13023838211936606199833),(1224,128103305773080),(1225,1044952225028817032),(1226,1062973770363863209),(1227,3579091739247999787040),(1228,23690199102),(1229,3514721),(1230,29319845686888028388589600),(1231,1445708813008764960),(1232,990909025943101573),(1233,1761449),(1234,436900846270660640),(1235,35736879620121),(1236,815247201408360596),(1237,176477925023799),(1238,990910129817165977),(1239,1044959372659425413),(1240,1855518784765689888),(1241,391848904930623519),(1242,35738289045536),(1243,5571209477225103745053),(1244,292764215570382880),(1245,689132662241525788),(1246,12986944727638753280032),(1247,135802303979668),(1248,869283249305419806),(1249,959379434061930644),(1250,1441187618577842208),(1251,117110136447123),(1252,468412848314703913),(1253,1333101226581344292),(1254,6198795141428650868776),(1255,7379386762146062336052),(1256,8302034745000006516893),(1257,24764022822),(1258,6715303975492518330420),(1259,1900727),(1260,13490380969),(1261,900825485100638272),(1262,1135030266232430748),(1263,262470492037476332793191841836),(1264,2097367),(1265,140750910832712),(1266,2097335),(1267,103366241001619),(1268,117110606307475),(1269,16510427305),(1270,9445872513898734166197),(1271,1900759),(1272,120960709206164),(1273,111229440194466433341136944),(1274,9445872513898734067869),(1275,135252212474006),(1276,29319919527915764756774943),(1277,5866771764703707406471),(1278,1139527817807241369),(1279,6198831172421740118044),(1280,1044947826982305928),(1281,105015844151461),(1282,3416373),(1283,9076766473647195152519),(1284,139104731594977),(1285,855784546259771542),(1286,120960574529669),(1287,423374103261872160),(1289,138553499058359),(1290,7895931627206777421888),(1291,7416401817245575446569),(1292,725165861937872960),(1293,725163659088871452),(1294,62871558931741709610090631),(1295,1139528917520195732),(1296,1049455825259896980),(1297,3383655),(1299,7822320286348798533641),(1300,42705668583690570088764369582725144712),(1301,227055460081686),(1302,3579091739247999451158),(1303,869294244422164616),(1304,689133764974657566),(1305,968374537145335958),(1306,103366241173637),(1307,9445872482559699689625),(1308,67405731970289092424966277),(1309,76170591758968490734878868),(1310,1153049062721364169),(1311,106389051217826614903808017),(1312,905311496300576913),(1313,117112082432133),(1314,138548666081304),(1315,170428664832038),(1316,163281839251494),(1317,292766964819214368),(1318,2398324456701355622429),(1319,47833118138393),(1320,7932964725840985636894),(1321,633901772974222061043531022488),(1322,176475978784806),(1323,8597142120530619834516),(1324,6308945942),(1325,711652310518341665),(1326,26296830094016060927975446),(1327,67103463518288104782012566),(1328,196823789404230),(1329,1441205211434975263),(1330,227055460081734),(1331,3449161),(1332,2892105),(1333,257520848017045989606123896840),(1334,257520848090832965900962103304),(1335,9335047913926496157736),(1336,51680737804319),(1337,170427993628694),(1338,702645111263600673),(1339,257506036793989633953746829320),(1340,100617461989524),(1341,3449129),(1342,163284456702000),(1343,1139531116677685405),(1344,1139538264241840329),(1345,12987070831176628936736),(1346,77378373745326065200660625),(1347,9076622342513382047892),(1348,391853303446970393),(1349,436899746758975519),(1350,2810167),(1351,1860087262558740550),(1352,9297875169613139968124),(1353,752158317744758825),(1354,9335047902374241239068),(1355,116558433525784),(1356,53330005245983),(1357,436899747228540953),(1358,1585320401322975264),(1359,391853303446970390),(1360,3514697),(1361,17614238568165740544017971682778382365),(1362,257515709381291302889053274120),(1363,13208692997978199736383),(1364,16980385955),(1365,9445602257235269116061),(1366,32644834489234024825012241),(1367,3837359668177857282080),(1368,57178295943190),(1369,117658348167263),(1370,103366375415972),(1372,12101501001654193168409),(1373,99135754523020228232028185),(1374,869298644079460514),(1375,139102516387987),(1376,9335052420825128099997),(1377,1589788262325731348),(1378,103366375415941),(1379,7379454324941129851014),(1380,99517749108884),(1381,981897982156275784),(1382,139104731594945),(1383,257515709381291294091886379016),(1384,12987503176741796053024),(1385,1481701871268823048),(1386,109960827248721),(1387,170434436194342),(1388,756683907134595081),(1389,29319845686869884097691656),(1390,58337386136381010359820311),(1391,2398324448454548594696),(1392,864776896871931929),(1393,22064667280066536146149396),(1394,18740379517029239962648584),(1395,12986944728738600329247),(1396,436879402975092761),(1397,10330613552982870097937),(1398,29319919442325929816432660),(1399,11806208975237504303121),(1400,7416307274094698725521),(1401,120960574595205),(1402,959377231817392261),(1403,7895855029175781105673),(1404,7895918085620898390054),(1405,10330424401798990340103),(1406,7416460411876467294344),(1407,68009604521225754697244822),(1408,1585320401457348681),(1409,19647258394216945212899348),(1410,120960709206217),(1411,3578916065323333632017),(1412,6715317457704702353462),(1413,819741999438700567),(1414,8215069157966257656968425051930630),(1415,1445673074249875464),(1416,10330505466592283009046),(1417,9076757454351970492564),(1418,138552692867125),(1419,8215069155850157857294708054753286),(1420,66498779238544706425299091),(1421,62870636653085369849487502),(1422,7379409246058533036055),(1423,959372834039341206),(1424,210013230997535),(1425,963862685744357416),(1426,63475357754257671850197139),(1427,11806353092076256960529),(1428,138552693194805),(1429,9297861642867715055701),(1430,7674552683927042113669),(1431,905311496569036933),(1432,14906410421716555046944),(1433,116561117970485),(1434,117661971955765),(1435,66498779238544706290983045),(1436,8191075032088595030158),(1437,1108007568553975958),(1438,905316444572688532),(1439,3210048754887929675798),(1440,116560313163828),(1441,76169411045732989051043988),(1442,486445940669276201),(1443,53332622934096),(1444,8302025743298712887456),(1445,999917328669024391),(1446,13614165527149926465544),(1447,118211795779732),(1448,11806479192864883712025),(1449,210012559908895),(1450,855784546461016217),(1451,89464347903039054343880729),(1452,10920801280799883444249),(1453,37782953658532082238308398),(1454,77378373754332164943773841),(1455,6715317487940734992405),(1456,16980386005),(1457,77380587498735597725696160),(1458,1153060604975915181),(1459,468426043662254128),(1460,57180913532976),(1461,3137895),(1462,864796143695233182),(1463,105565935476894),(1464,963857191877664901),(1465,15101255873),(1466,1108009218089869510),(1467,1008928925903593630),(1468,25636069431),(1469,869298644079460476),(1470,1107994922022486151),(1471,114362699792520),(1472,2015433),(1473,1914087022747263024),(1474,59380607795248),(1475,25636118583),(1476,1153027619224346784),(1477,117110606307476),(1478,7785350250207089180806),(1479,309517049565613613484863782953),(1480,860289795288826018),(1481,24026341480),(1482,227055661408278),(1483,815249399827603589),(1484,423386197419876374),(1485,10921224649951651635208),(1486,77378373722804218773110941),(1487,57180913385510),(1488,436899746289270816),(1489,468422193693638687),(1490,68010305438936717872816274),(1491,9445872500153832251552),(1492,109964048539712),(1493,117110136397977),(1494,9445746396066401747101),(1495,1135024764445753439),(1496,87971199107205),(1497,1139510222534189209),(1498,12987070831177568362525),(1499,9445602263832338882705),(1500,3579060181061098192916),(1501,1441255788969713689),(1502,122601385476118),(1503,103366240837765),(1504,9334921795541790883988),(1505,959382182505652377),(1506,124807187701924),(1507,124806717800596),(1508,968391031027835033),(1509,391848905735921689),(1510,1612345847042351142),(1511,257515709381291294091886362632),(1512,4219238902654275056262650025615400),(1513,9076662876011016405140),(1514,9298023808193663434908),(1515,99517748904069),(1516,1107986125795221654),(1517,328801258926383112),(1518,963870386419851397),(1519,1108007568822427798),(1520,3468280653922062114848),(1521,8043748802220925706402),(1522,3874253156324269867040),(1523,1107986125593821247),(1524,8191178623676855869590),(1525,47833118138390),(1526,47833655066646),(1527,117112082866324),(1528,15101075639),(1529,1134986279256465449),(1530,6494006103054195196039),(1531,900799095143538729),(1532,77379554359460933129224351),(1533,954848893111279751),(1534,104465887043719),(1535,1139534415078768788),(1536,1139516821281816738),(1537,959382179284066437),(1538,1112506216687542405),(1539,468426043192320017),(1540,864770297587703849),(1541,824246703410585748),(1542,9445872504552885543125),(1543,9297978754048064987190),(1544,9298059818841827450941),(1545,959367338091905181),(1546,9297978755151536250903),(1547,7896021713497137275014),(1548,17181769943),(1549,17181769911),(1550,8302016735000147902669),(1551,12986944727637813633049),(1552,70125815064418157965148292),(1553,7047444454062500708488),(1554,57178967171113),(1555,12101532540045925842952),(1556,869296994543485073),(1557,14647012062339038109700),(1558,1540278906215669779),(1559,819754092590522420),(1560,15053020599039849799746),(1561,138003139313814),(1562,10330361346456203501573),(1563,1441187618913329184),(1564,14905446628856040898589),(1565,96768366002340),(1566,65894242622850078675615876),(1567,968373436358566035),(1568,237501491576880),(1569,1396149973036507155),(1570,9076667379610442522774),(1571,9076766464300138512543),(1572,968380035039142047),(1573,61662338040781445480423556),(1574,1585320401255964704),(1575,725166955476254736),(1576,1612345845901353001),(1577,999917328669073543),(1578,1107986124788383891),(1579,76473118343762928268026009),(1580,990909030104211589),(1581,196819561406537),(1582,8117526769665832190117),(1583,5903647236803349586055),(1584,1585320400853245984),(1585,14906410421716555104288),(1586,869283249304879120),(1587,1112516665605169316),(1588,170427993546777),(1589,139103322169537),(1590,3579091739247529934880),(1591,12987070831176964505632),(1592,968387732626989206),(1593,25635987503),(1594,103366375415956),(1595,9298127387684947132540),(1596,28991561783),(1597,10330559509787811454981),(1598,869298644079050780),(1599,1139516820879220884),(1600,92368640942129),(1601,1139516820879220900),(1602,64381941429492603098791988),(1603,99135754491495030974652441),(1604,7121294490099111927953),(1605,10330415394599735599109),(1606,887312492832915590),(1607,968378385771700374),(1608,77379554422519023688474774),(1609,257506036793989633953746812936),(1610,74356870862035935812698271),(1611,122060220833927),(1612,140749568655412),(1613,122113314174702019414401056),(1614,968391031967228052),(1615,257520848090887012944982867976),(1616,257520848090832965900827885576),(1617,257511175503540295367743766536),(1618,10330307299411780313096),(1619,968389382095954055),(1620,1724914395572043808),(1621,257515709381282286892631638024),(1622,6641530511650192507015),(1623,227053312335894),(1624,176475777458198),(1625,6510272585),(1626,8560239617486827618436),(1628,959372835784401053),(1629,68010010381126071257055366),(1630,1477228511902638148),(1631,170980568129567),(1632,1134993975838253151),(1633,100617461145637),(1634,123625283020391703589830660),(1635,14942340134597927993410),(1637,119861063303365),(1638,3383358),(1640,1108005919286091926),(1641,257506036793998641153001570312),(1642,1008921229187940551),(1643,3578997148810740047904),(1644,29319919473846178935898120),(1645,11806479192865823432745),(1646,869294244891959444),(1647,860240861450698784),(1648,77378632022259989718745104),(1649,77379074744117759553290256),(1650,7859209291242790887558),(1651,968391031363379333),(1652,48854808053496109162595436496372809748),(1653,292764215100571670),(1654,1108009218089869462),(1655,257511175503571824413627383816),(1656,53332622934048),(1657,138553499246784),(1658,53198639737299335484866695),(1659,423374102322216991),(1660,1004424226965717044),(1661,7895918079571503816727),(1662,16980558017),(1663,1108003169030340694),(1664,117111478493331),(1665,1108003719926767687),(1666,1540282755445891091),(1667,170428664832047),(1668,51509734935509093791491108286060707844),(1669,1044928031409709095),(1670,905311496300576903),(1671,96768365985928),(1672,905324141154082951),(1673,29319661214948090383171606),(1674,6198795139233184546856),(1675,12986944728737324933137),(1676,9445602253386978418845),(1677,9445746389468392456351),(1678,16980558049),(1679,6198822165229935296552),(1680,16980385975),(1681,140754468479157),(1682,1008916280579383360),(1683,391853302977011720),(1684,113263121064073),(1685,1153027620095795233),(1687,9076622340863711936647),(1688,711647912471830561),(1689,9076798001593969991833),(1690,815239503753126021),(1691,8228216247906159075487),(1692,7342560826347343609896),(1693,63778253305456582278062212),(1694,7933059328379182063750),(1695,74356870952117275618099334),(1696,188022327418902),(1697,50780788098074475718909992),(1698,720663361822457991),(1699,87421443252359),(1700,1013429776953188487),(1701,3579082725450198548511),(1702,1747442840008957956),(1703,3837359667078345654304),(1704,968361891083722887),(1705,8153897781426361991190),(1706,87971199090823),(1707,9482495752528909729927),(1708,549711270910478348705445650567),(1709,968361891486441620),(1710,529889115277649301378974351382),(1711,49185147950899696429733863185801617444),(1712,8264843959344669401113),(1713,106393368089208984949096488),(1714,6198813158030546354216),(1715,1540284404713578521),(1716,12986944724889504325663),(1717,824256600089026713),(1718,5903665252851260727429),(1719,52896666541324006669254792),(1720,6752265023136403062824),(1721,1108003720128938134),(1722,120960574890132),(1723,7859128219301800099880),(1724,6979829798),(1725,9076653868811560534184),(1727,609123930057148854216512536616),(1729,959382182840967301),(1730,16980304065),(1731,986405430476644500),(1732,120960709206212),(1733,477902286077379502661369585809),(1734,120960574963913),(1735,391853302977077265),(1736,227054990180374),(1737,16980386007),(1738,97318054715526),(1739,3837314624484532207624),(1740,1153060607929000124),(1741,2809950),(1742,24092614711),(1743,99517748977797),(1744,1396163716931960851),(1745,9076622340864114483239),(1746,57128128270896396512624776),(1747,4612122917624860639254),(1748,968373436425642131),(1749,1540278906014588953),(1750,8782540869556344792471200375939080),(1751,2097321),(1752,3209981195944106106905),(1753,117111747141780),(1754,9076798001592627814550),(1755,240188780329932554224498057238),(1756,693297202197227846362175053846),(1757,1044952223686230149),(1758,120960574963845),(1759,959366238378950809),(1760,9445872513898264404125),(1761,84628017354219986402648089),(1762,122060220457095),(1763,1108003719927357575),(1764,1720428389808480311),(1765,10330415389101976133654),(1766,9445872500154972758173),(1767,12101424440460393652249),(1768,3579082729296207519766),(1769,436896996973273110),(1770,1013416029299310728),(1771,12986944728737324982289),(1772,999917328065290393),(1773,238048629940246),(1774,1585320401456799761),(1775,990909029500035205),(1776,1139538263839088821),(1777,11806353092076122857501),(1778,11806353092075787296797),(1779,1139528917520195737),(1780,57430876234641815261855886),(1781,64383048216109430539526196),(1782,138003609215111),(1783,35738154885168),(1784,11806208975238779346969),(1785,64381498707634834069553192),(1786,128105184821300),(1788,824246703410585736),(1789,8043649714781443809426),(1790,8043649699386536173714),(1791,436896996302045206),(1792,869282149525799060),(1793,990909029500231833),(1794,968373436022988947),(1795,9445872497405590012092),(1796,120960574455955),(1797,11806208965891655467037),(1798,13423149161),(1799,10921215642752396894216),(1800,8264857501485405077600),(1801,20871708710),(1803,1661864000654540832),(1804,911161349451776071113921626178),(1805,2547774),(1806,176477455261727),(1807,423374101852454943),(1808,16980123831),(1809,3210048756535586398216),(1810,122060220211335),(1811,19932184614),(1812,76472860116356498109776032),(1813,31435650392701960785756168),(1814,116010624778388),(1815,25636331607),(1816,16980443361),(1817,2097257),(1818,1013429776952729733),(1819,138550679609398),(1820,3129567),(1821,1022438075987951764),(1822,84628017435291377369079833),(1823,1585320401457225760),(1824,1499305),(1825,123615875086324775648419849),(1826,9298059812248247607377),(1827,436884902009634847),(1828,53330676514847),(1829,3837359668177387634736),(1830,1657381843987144752),(1831,210013231177790),(1833,1657381843986939921),(1834,76472417308913291784069273),(1835,53332152868889),(1836,8154384229017440518280),(1837,1044931881915957381),(1838,954848886466486293),(1839,120960977641668),(1840,8264965591174996852832),(1841,76169742915970285777748092),(1842,1010196854899879905402200621122),(1843,990909029500002437),(1845,623982535000677781013844230268),(1846,3837202016899514548260),(1847,139102919499972),(1848,279253416688295972),(1849,1139511323186667673),(1850,959370086870941849),(1851,5192923324203904674261184871137439),(1852,87971199082632),(1853,9076667379610442629270),(1854,815239504155844755),(1855,3022910),(1856,139101174407331),(1857,468427692459933744),(1858,626465669999504546960073957460),(1859,1139534415213011077),(1860,1441187618107940889),(1861,28412966733120985450618902),(1862,1013410532143865992),(1863,1135042911354323140),(1865,1153038066262646953),(1866,29319919505384022590332953),(1867,15089914069593136472110),(1868,194070111248457),(1869,116011228913830),(1870,135802303979684),(1871,4990005140191410126943527120322708),(1872,113263121064103),(1873,8560194570494699421841),(1874,257519941138182298953914302472),(1875,11363487112520941248532),(1876,959370086871089305),(1877,51681207705622),(1879,423386198091161625),(1880,436896996973273113),(1881,1783483730447704105),(1882,1639378441399410732),(1883,139102516584605),(1884,9297870650066969813079),(1885,11363433064927097757716),(1886,76167972019532010070442038),(1887,1396163717401862163),(1888,819741997962616886),(1889,869283245211238424),(1890,981897982156111924),(1891,14905446628856175190060),(1892,180753754358305062459988410385),(1893,76471236537145840095379486),(1894,3837314618985766264857),(1895,1135026966690889852),(1896,9298172442926567202940),(1897,12148039828),(1898,981897982156013608),(1899,468427693869244433),(1900,1657381842846326853),(1901,9335065917328211648672),(1902,14905446628856040955950),(1903,6198808639032118452264),(1904,53199193144132843315757192),(1905,10330568523584068886553),(1906,51681207705641),(1907,103366375415977),(1908,860288145685758111),(1909,6678405983748827086872),(1910,6235720160275651002503),(1911,9335065917327406284959),(1913,6494042136800291659911),(1914,15089819494548301324294),(1915,824254950418931862),(1916,8302039248048468779060),(1918,8596943937406124630164),(1919,9445746397716005118153),(1920,1013410532143866004),(1921,6641530511650326749316),(1922,74356797043533342997471385),(1923,3837359667076198039569),(1924,55314223014629288371585052),(1925,8301859076023881072764),(1926,12986944719391476154397),(1927,8264843990133075779605),(1928,5829873772402676318229),(1929,9076622342513583374484),(1930,210563456614438),(1931,57179302772774),(1932,7822243731756700311687),(1933,58035486812987758201766036),(1934,3506270),(1935,2015401),(1936,7379517332449589927959),(1937,3579082729298489237526),(1938,3579082729298489434143),(1939,436899747228549142),(1940,468422195304538120),(1941,1661864000788856880),(1943,9297920205609078169724),(1944,6678505071188846551193),(1945,1135006623242330236),(1946,138551887568968),(1947,3023169),(1948,495226796502223160088556781700),(1949,9482765992150951239844),(1950,1139521218791415961),(1951,122060220711091),(1952,1008916279908294710),(1953,1950106471769759769),(1954,9113736524087724253348),(1955,11342110805),(1956,1010265461440143036156815343645),(1957,210013029523487),(1958,120960574726291),(1959,138553498271829),(1960,436896997912608790),(1961,83018966900767),(1962,76170886942895869164757156),(1963,1657383493724545097),(1964,196819561144367),(1965,1657384043480096815),(1966,8560253131035562279046),(1967,135805256892580),(1968,58830852177968),(1969,74356280534697629862477956),(1970,8560108998253152895110),(1971,9297983259302731743356),(1972,77380587377132908483698833),(1973,1585320401322582033),(1974,2693517401724400336913),(1975,65894242622850079749456006),(1976,17181884585),(1977,1441205211435089937),(1978,62569327548896197049720968),(1979,837766848812695697),(1980,15089733919008555704326),(1981,292766964819238944),(1983,180876642803785),(1985,128105319039030),(1986,3210062254139926298644),(1987,8302034753246813429905),(1988,9445746389468392448153),(1989,16980189377),(1990,17181884617),(1991,70125815064415409186078873),(1992,1044949476249731207),(1993,139101174259764),(1994,64381978300462753186365464),(1995,8215069162197756433160695963656215),(1996,53497365864910494728634388),(1997,2150158270771006118245676999884844),(1998,702640713217089569),(1999,819747495520755752),(2000,58488181990143065298071515038870454276),(2001,7600959387707968512150),(2002,117110136520837),(2003,1108007568553976006),(2004,1720493267437797526),(2007,138549739823144),(2008,1657377994085629993),(2010,74356870952117272933744774),(2012,292766964819165206),(2014,1139528367697477686),(2015,37480722275684918933962796),(2016,54710461067571678857928765),(2018,563003284097769503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613905 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1652207c3291b1d 0x11e45c645958432 0x11e62ad85591d8a 0x21140b582ff19da) (w 0x1d645a888271d12 0x2da445287d909fa 0x201c43081770d7a 0x18e434781e904de)) (q (w 0x11e2338c88d064a 0xcf40b582ff0ac2 0x138c452865509fa 0x1ee41a486690cde) (w 0x22d445488610faa 0x1a3c2a381e90be6 0x19c444683250c72 0x274475042ff908a))) (q (q (w 0x1a1457f84f506f6 0x5ac2ad85590402 0x8cc1ea83e1114a 0x1f643a282fe867b) (w 0x2114347833d0d7e 0x288c0b5875e85ff 0x12ac3a788a507aa 0x209c47c8b511bde)) (q (w 0x9bc403884505fe 0xc9431c868f03d2 0x201c192897b111a 0x229217fc88d04de) (w 0x22b4544833d93ca 0x201c365888d0c7e 0x19045b988b104de 0x15fc5a3437b83e6)))) (q (q (q (w 0x18c223cc50b03d2 0x138e31d8ab90ed6 0x17ea318c4151159 0x161c28886559306) (w 0x90c12688270fce 0x2d02338c1e9040a 0x64c03d84e10222 0x1c4e45681971762)) (q (w 0x21144138b2f0131 0x14442fd82150442 0x82c04c88448ebf 0x1dae45789bb0242) (w 0x34c066844b1895 0x13f402a804d092e 0x47409085fb09c2 0x66434488af0ed6))) (q (q (w 0x1d7c3f380db1cf2 0x171433887131306 0x7a445686311162 0x22bc4dd8d74819b) (w 0x3342ba857f0b0e 0x22ba066c1e9115a 0x16ec3cf855718de 0x1bc5888db70e06)) (q (w 0xada06dc1e90c7a 0x1a240f442b7864e 0x13862308c508897 0x21142abc5e71a6d) (w 0x1f1464b828b15d2 0x27c429e8dbd022a 0x161c45788270a56 0x19c60f485750afe))))) (q (q (q (q (w 0x1a24099838d115d 0x1c4e2dd81e91562 0x260c20a8b011159 0x201a389c28b0e26) (w 0x19c445788270c16 0x1c4c2ba857f0b0e 0x359c403467183d2 0x17146598d9b019a)) (q (w 0x36d2066c6711162 0x173442283f702d6 0x1a4462346718b76 0x18c428580da8e27) (w 0x5ac40388450422 0x2d3a06dc13302be 0x328445780ef087e 0x844037847915da))) (q (q (w 0x37ac32a475f8a16 0x22ba32ac1e90a56 0x82c413447988f2 0x201c23c8b1f0caa) (w 0x36c318850b0ebe 0x33445286910ce2 0x118478a86bc88f3 0xdc434282830aba)) (q (w 0x11e442283f7188a 0x2294348867101b6 0x32cc6fa40db819a 0x1a4406d88b10d3a) (w 0x33631c80cd114a 0x265474784d70a79 0x22445688af08a2 0x19dc34788b11966)))) (q (q (q (w 0x1a9c320869d0cea 0x336066888d03d2 0x36e5ce8c891509 0x336066837b1165) (w 0x17fa1bdcc1d1d89 0x17c36944799586 0x6842db405f80ca 0x1f1404c81fb0356)) (q (w 0x30c03f80c900e6 0x1aaa04cc4cb19f2 0x34ca061c45d0a56 0x2a2c42240c98d26) (w 0x2f7c0648159114a 0x7ee2e689f88357 0x144c3f3840f1159 0x201c2658ec50dae))) (q (q (w 0x135e06688a704de 0x7a426b85931681 0x135e45986071932 0x31ba303c3e518d9) (w 0x23e42cd88af0e7e 0x5ac45283e11f72 0x2f7c0998d4b108a 0x33e42ba84fd0d1e)) (q (w 0x229c26b822903d2 0x8a46a94631819a 0x166c5a046558b8a 0x80c06282570ce3) (w 0xf5432a813303fa 0x1e4c42289590d82 0x22c42e285fb0f9e 0x13f40ba82290c62)))))) (q (q (q (q (q (w 0x135c2f98cf90aea 0x7a42b580cd114e 0x25646e4833c818b 0x1a3c0d541fd8f26) (w 0x201c2ff81fd1162 0x1a3c0ac8bde8357 0x88c33888268407 0x13f42b480c50356)) (q (w 0x7a426b8cf90aea 0x662062c0cd114e 0x8b42d9811d0132 0x135c2f980c50b6e) (w 0x2660f486a70996 0x135c06681fd114d 0x15d427e822b137a 0x6ae26b80cd114e))) (q (q (w 0x1f9c04c8f251089 0x33445385750356 0x135c40389e5114a 0x6ae3478fa68133) (w 0x16cc67c80991162 0x7a435384d70be6 0x132c0628ec509d6 0x174327881a8133)) (q (w 0x190444641fd80de 0x22a428a88ad03fa 0x1c0c2db81b70a6a 0x17fc3cb8a670f3e) (w 0x3b1427581ab1162 0x8a427e857519f2 0x18d406688a70132 0x17cc06285b30d2e)))) (q (q (q (w 0x7a435384cb09ae 0x135c2f9852683fb 0x7f634b81fd0c7e 0x95e3488dc91149) (w 0x17fc3c9895903fa 0x26411481ab1162 0x31476285b309d6 0x132c67c857509fa)) (q (w 0x7a426b85f30d4e 0x19aa04cc0cd114e 0x135c0f480c58be6 0x17b204cc099019a) (w 0x7f65f784510d02 0x12bc19ec1ab0b65 0x135e265852119aa 0x132c25784eb0679))) (q (q (w 0x12bc2ed8886867b 0x10fc7bf84808a4f 0x13f42938e5f1162 0x120645686370132) (w 0x14822b4c0991b19 0x12a425780991b1a 0x23ac24045b38a5a 0x14b42b485271162)) (q (w 0x28fa240c8af0b66 0x1a9c0f445278a22 0x16ce0438d3a8ad3 0x13ea2a9cc4d0aa5) (w 0x12945bb44f389e6 0x172427f85f689f7 0x18c61f689a48bdb 0x1a4c1a3816506ed))))) (q (q (q (q (w 0x19560908c028c9f 0x1eb2335c1211341 0x82c2e6867187da 0x11842dd8a6c8d57) (w 0x290a360c55d0ab6 0x22ac5c3473f8a56 0x275c452875f87c2 0xe3417f81330c82)) (q (w 0x278406686cd114e 0xdea17fc1e90d4e 0x1b3417f85db0bbe 0x7a435380cd0a56) (w 0x49c64242ff93c2 0xe3406f843886f7 0x2b9a21cc1ab192e 0x3b123b5c5cd1332))) (q (q (w 0x3465647978b3e 0x36f421c89f09043 0x17c3b948618a56 0x1e5e2c9879691f3) (w 0x35e24a9c3e1164d 0x11c3bb499987c2 0x25c23bbc0df004e 0xb9c5c849a182b2)) (q (w 0x26f615c83838706 0x12442ae848f1a51 0x27e628d8a1c891f 0x8bc61483f31bd1) (w 0x205407c88349423 0x11845308c94943b 0x5ac2ad85590d0a 0x164424f858a944b)))) (q (q (q (w 0x18944d78436893f 0x162c13f843c8b17 0x9fc22d86268b17 0x1646192841888b7) (w 0x3d8a36ac6d5030d 0x28fe19f864f17ae 0x1cee1f88abd0e75 0x10f2521c20f103d)) (q (w 0x2c3a530c113024a 0x1b52542ce89041e 0x7c40a46d580de 0xc946044ab79026) (w 0x2b9e2f782a91587 0x2bfe3fb821310a9 0x2412580c68b122d 0x167c76a4b0f8d16))) (q (q (w 0x45c7ca4b2f8b26 0x2dde4b0885096d3 0x8fc1df86c91ced 0x2e7607c8ca49723) (w 0x10f25efc15518bd 0xd7413f83570686 0x42c0e083689807 0x42e3798c2b0da6)) (q (w 0x2cfa0e0cf7701a5 0x68c0ff46f3828a 0x16962d085a48347 0x191a437c15f10dd) (w 0x179410146478bc2 0xdee094837a8407 0x2da2505c3f51415 0x3a045e04b3f8246))))))) (q (q (q (q (q (q (w 0x2f0611b8eec96d3 0x36624aac6c512a9 0x4ac6dd4c098d8a 0x30ae3488c44983b) (w 0x3252343c5310d0d 0xfd439d4c458d26 0x152e2d4854a87eb 0x3a1239dc5991819)) (q (w 0x19247df4c0d8a2e 0x2aee31d8aba8c93 0xcf2623c63718b5 0x3b4c789433d89da) (w 0x152611785489897 0x344a2f4c6370bd1 0x18ec27b4c4d88c6 0x316e31b8d9689ef))) (q (q (w 0x22e262fc4911d3d 0x16e2636c81d0202 0x2c21e45b9894a 0x6860d281a118df) (w 0x18c25eac2c717a9 0x141448a46318b9a 0x97608f825c8a0b 0xd7248ac41510f5)) (q (w 0x2944fc4c85823e 0x145c28e8aca814b 0x2b2e1458ba293f3 0x23ec04489a311f9) (w 0x2e8c09182f49747 0x230217ac8ad0d8a 0x39c60889d71bde 0x1b1443a81231292)))) (q (q (q (w 0x1b2c4698897064a 0x2e8e34488fa81cf 0x1b1448282f501ce 0x7c79a40e7915a) (w 0x39c4f183a911f6 0x32a45c340e7915a 0x278e10d82f587c2 0x2bba644c1151c11)) (q (w 0x1b2c2144aef843e 0x12243dd4c95877a 0x12c65d44898bc2 0x5641308239032e) (w 0x185c5d68c0c9933 0x183a606c2490b52 0x1212650c5170bbe 0x297a224c4870892))) (q (q (w 0x17740094a5f845a 0x329661588588027 0x228c0588f47121d 0x275c4664ca9922e) (w 0x245c654881d028a 0x228a654c8a30c82 0x32b648b890f1e8e 0x233244ac3e11129)) (q (w 0x36bc4b488951c82 0x3d0c63c4895922e 0x10044eb88df119a 0x207444a89050c8a) (w 0x228c2f98cad0162 0x228c4d18ca9122e 0x89419489c48803 0x31e6058890e912b))))) (q (q (q (q (w 0x1004191806d1a4d 0x351c73e877a9953 0x93c69a896110b2 0x1002656cca90ff6) (w 0x32b43684cb79512 0x2072656ccb7103a 0x32b448780b11512 0x13ac7674cad8802)) (q (w 0x98410184890f76 0x32b446f44898472 0xa2c7524cb7919a 0x16ec4f288cd1977) (w 0x1fec308863d00da 0x100428e84cb17e6 0x122448b89050472 0xa2c23387a09993))) (q (q (w 0x1fec03689e5119a 0x18d4767851717e6 0x3b44482869f1992 0x1e8624489170802) (w 0x237c291830f0da1 0x245c4458905195a 0x243c25484af0912 0x1e1411c87a10026)) (q (w 0x1e864f288cc8953 0x1b4448744a98952 0x17742f18ecf0b3e 0x8e425486170c2a) (w 0x333e3c280929993 0x1ec4828bf31975 0x10041518059199e 0x245c25486150b76)))) (q (q (q (w 0x233434f86350912 0x8e433c8b9713ca 0x1dea65dccc90d36 0x32ec73c896d02aa) (w 0x332434d8679172e 0x167c5944cbb8472 0x18542ee85e31d9e 0x12a611c84a90c2e)) (q (w 0x7a44f2830f196d 0x245c44589050952 0x12263c28cbb0912 0x185c2b385b90be1) (w 0x30545cc44a98c2a 0x2ebc4f28859119a 0x122624489e1122e 0x1fea2b7ce250add))) (q (q (w 0x1cc48b89051952 0x43c3bd8e2500f6 0x25a40cb81931762 0x16e60f485f30912) (w 0x3af42f8cbaf02ed 0x34002815502ba 0x12242f989690802 0x53c0a985f09733)) (q (w 0x25a420081d30ef6 0x17c65cc84890be6 0x2efc10983910395 0x47c69a81990ff6) (w 0x36a40ac877b10b2 0x17c44828cad122e 0x4cc24485f312d2 0xcfc5cb45f19732)))))) (q (q (q (q (q (w 0x17c25ccc1e91e16 0x25a45cc88cd07c2 0x17c60f484890be6 0x25a41f28cb10275) (w 0x2e6620085f30912 0x2e6446686131e15 0x8e412788590ff6 0x1a3409981e90be2)) (q (w 0x2e6631c8c248be3 0x21646e289b3122d 0x14c4b682050c0a 0x43c08f877b0092) (w 0x1a4419f8bd306ee 0x12244b483250d96 0x7a42f884010be6 0x24ec1a44ca98d1a))) (q (q (w 0xc9410284110e9e 0x32a446683e10802 0xd2624485f312d2 0xd242dc85bb02ed) (w 0x17c43468ca9119a 0x12242f989690802 0x2e64200434998f2 0x16e61458d788913)) (q (w 0x17c65ac873d06d1 0xcee665833b1d9d 0x20745448b73122d 0x100424488df0692) (w 0x31e653984008e7b 0x1d043d388730801 0x3b4416a487398f2 0x245c42c868f19da)))) (q (q (q (w 0x21cc0998145027a 0xd2440e873d120a 0x17cc244896911be 0x12264b489e485ab) (w 0xa0c0d58439147d 0xf945078ca30b76 0x222c3238859041e 0xd2440e806f0d22)) (q (w 0x122419289050c7a 0xcfc7d284010be6 0x2d6239ec2d5119a 0xddc14185e90e36) (w 0x20ec5d78f6710e7 0xcfc7d2873d122e 0x24143488349103a 0xb544668489064a))) (q (q (w 0x21ca39ec4010be6 0x130c3244873864a 0x2aec33484bf0726 0x1d3c3b187b30816) (w 0xb6c10083d50bd2 0xd143bd82d9015a 0x8f45f48873068e 0x20ec3fd85bb0b9e)) (q (w 0x222c47b8d271e52 0xc9431e806f0d22 0x22e420085f30912 0xd2440e89050e7a) (w 0x12fe16a88cd1ece 0x20f441780f90831 0x130c2d18a0c8987 0x23342448325097e))))) (q (q (q (q (w 0x22e420085f305aa 0xd2440e89050e7a 0x1b3e3678448897f 0x12fc42c813f1509) (w 0x24141a4881d00de 0xb544668489064a 0x3b3a25fc4010be6 0x218422b85df0bb6)) (q (w 0x14ac44585a31046 0x4cc248833a9047 0x20f407080f902fa 0x3a243a986fd1046) (w 0x14ac3238859041e 0x1cf445c84bf122e 0x2074482806f0d22 0x233424483250692))) (q (q (w 0x38620085f305aa 0x10640f48cc31925 0x20f4261821b01f6 0x83c36a417d80de) (w 0x2f4c77480ef10b2 0xf1c6cf8c771252 0x1014348888b067e 0x1a445be85548677)) (q (w 0x203420cc5590d0a 0x83c42c816b0bc2 0xd2440e84010546 0x17cc16a88cd0912) (w 0x20343428c44897f 0x104442c83d502d6 0xa0c38087571d12 0x31b425f8ae3030e)))) (q (q (q (w 0x18f4037817d0676 0xb544668489064a 0x38448784010be6 0xcee1a4881d120a) (w 0x384487833f0da1 0x100225fc2d5119a 0x245c482869110e6 0xb5446684890676)) (q (w 0x12fc1a4881d0be6 0xc940378a848677 0x17cc16a88cd0912 0xd2440e89050802) (w 0x5f225fc33b0266 0x3d9c368833f1b3e 0x243c19d84bf10b2 0x100431e832501c2))) (q (q (w 0x12244828349103a 0x3862f982d5119a 0x5f6099813f1949 0x2e4a19dc6390cd1) (w 0x6f446643499446 0xb5607082d50803 0x15ca244c9d117c5 0x36320d2c1a50b2e)) (q (w 0x2d5225fc52d0b26 0x43c3bd44c3868e 0x3d9c6154555823e 0x1b5631c88a28ae7) (w 0x2474396c1450e59 0x398a39ec8a305aa 0x39ac0c94823810e 0x1eb2417c23712e2)))))))) (q (q (q (q (q (q (q (w 0x247408d883d0446 0xc8c651487385aa 0x64c3fd8059040a 0x21ca47bcaf1032a) (w 0xf8447b811b1656 0x19d42b8882f11be 0xb5448e863f0d3a 0x2074451828b0daa)) (q (w 0x305409986d10e7a 0x1b8449246d186be 0x1b54368890508ce 0x171452c88a30516) (w 0x1fea368c2d5123a 0x20f43c982471bba 0x28b42a68581126a 0x1a340f4833f02fa))) (q (q (w 0x237c36888cd040a 0x1b5616a891d0b8a 0x29845fe80771451 0x31f448280db18ea) (w 0x160427e850b107a 0x1e4c4458a2d0bfa 0xb5448e854d126a 0x216456285728dc3)) (q (w 0x1b8410e821118fa 0x24d43c98ddd0ff6 0x7a419f817d0a9a 0x1a3416a891d0b8a) (w 0x1b4446688df0daa 0x15ce1fb8b5482fb 0x4cc3c989650cc1 0x21641058dd10bf2)))) (q (q (q (w 0x24cc41e85810ae6 0x24742e281e9067e 0x5f440e868d05aa 0x5f646f86d1119a) (w 0x101436686d10f41 0x24120bec2d502fa 0x1b3460d45739966 0x1a34044817c8da3)) (q (w 0x1b560488afc82fb 0x25d2370c1511d79 0x2434482473d8d9a 0x257446f82230e7a) (w 0x5f448782d5123a 0x2f5416c473d907a 0x1b744f48ac9070a 0x2c4a1c2c52f0686))) (q (q (w 0x1b762108ea9137e 0x5f448783a90326 0x243c36e83a88f43 0x2dc06846dd82fa) (w 0x2de2c98ccb0a2e 0x2dc48e85c71271 0x7ac197843f09aa 0x2e5c3bd809310fe)) (q (w 0x151c44581df182e 0x1cf43d081331146 0xeec5bd8d55120a 0x1640be890f1cea) (w 0x2e5a05bc6dd0332 0x2a44068c6550d0a 0x243c0cc80b710b2 0x2de36e87a102fa))))) (q (q (q (q (w 0x1dea197c6e11199 0x135615981d31aaa 0x5f448786dd016e 0x1fc039877a816f) (w 0x5740a9877a8dbb 0x248c1c88b8a8dc3 0xf7c1b4893b0e9e 0x4cc145817d121e)) (q (w 0x1cf44518a9110b2 0xcbc0db86e1122e 0x20be16a891c86d3 0x48c0cc89c71e5d) (w 0x171c21f893890e7 0x2a4448b81eb10b2 0x34448286e10ef6 0x66426a813300b2))) (q (q (w 0x20bc09181931aaa 0x208a26ac8731146 0x21ce09181950566 0x1fec1c889e90db9) (w 0x23de4178b27081a 0x3d344f481d10709 0x14ac0e88a56870b 0x21c448b89ad13de)) (q (w 0x1d3c1c286dd04aa 0x222c20283df11ee 0x1354102882f0be6 0x48c0ca88a310b2) (w 0x24c2b38e24870b 0x2f24295802b1476 0x90c3d08917135a 0x135441785f3049a)))) (q (q (q (w 0x237a015c123032a 0xe16439802b070a 0x48c4e38f2f0329 0x23de3488bd28f43) (w 0x1e841c288cd0056 0xcba015c12310e6 0xcbe01588cd0c26 0x277451d8567110d)) (q (w 0x1b842298c8d03a2 0x26b45e4852b02ba 0xac41785f30246 0xc8c1b041d189aa) (w 0x20f4120828b0ff6 0xf7c0e88bdd06d2 0x2164102812311be 0xd7c26a802b0266))) (q (q (w 0x1b820e8c8a3065e 0x245c1b4cbc908ba 0x48c0e88a2f016e 0x2de26a802b0316) (w 0x17f42a284511c89 0x21c479287930aea 0x245c2e3873d0482 0xac102812306d2)) (q (w 0x2dc4ae88df09aa 0xcbc42c882f0be6 0x2fc37680aa8057 0x1d643778b2707ba) (w 0x26042fe84690f3e 0x17140368c4d0646 0x20f448f89051c8a 0xea055c7fb11be)))))) (q (q (q (q (q (w 0x399c22989dd08fa 0x81441785f30156 0x554099823503be 0x55c4668a910316) (w 0x56448b873d1146 0xac11b822d0246 0xa471640ab89aa 0x241205bc1230caa)) (q (w 0x2ac4178873038e 0x1cf4451823711be 0x2fe26a802b045a 0x2fc46686911e09) (w 0x15ba05fc02b1116 0x2774055819510e6 0x17cc2958a3b0ace 0xac1168123105e))) (q (q (w 0x2fc48b89ad09aa 0x2ae70e82ee8057 0x343205fc23517bd 0xcfc51941c782ba) (w 0xbbe014877a83a3 0x39142dd82211309 0x208c41e8e250ff6 0x65c08d855500e6)) (q (w 0x36a416a891d0326 0xac487817d122e 0xb54318891c865f 0x1fec722821506d3) (w 0x216446681d31a6a 0xcbc0ac815f0dc2 0x5f448b82d5123a 0x38b2197c02b121e)))) (q (q (q (w 0x156c712853305de 0x38b45f98e0e85df 0x1e7c230871f0aba 0x228c72285fd14da) (w 0xb5448e82051e66 0x16448289ef0c6a 0x62c0c682ef0b76 0x5f448b868f065e)) (q (w 0x1b720c6c02b121e 0x245c0c5818d122a 0xcbc015890f02fa 0xb5412686cc831b) (w 0x16ec5f98aae85df 0x1b453584610ab2 0x160417787fb1c8a 0x228c0ca811b107a))) (q (q (w 0x247419782051e66 0x27844f7863505aa 0xac487817d122e 0x39141b442ef920a) (w 0x1eb21b4c2d5123a 0x160416a891d1982 0x90446f883d07be 0x21644668369049a)) (q (w 0x634177815902be 0xb5448e832f040a 0xac487817d122e 0x243c0be8917082a) (w 0x1a240be402b8056 0x6047218186831b 0x128c6188a8285df 0xcbe45b85c30b7a))))) (q (q (q (q (w 0x6b610d83a50359 0x317431f870f1b19 0x201c0d688a513b2 0x6b62b488b904de) (w 0x209c2d18ddf1841 0x2ce4096436993b2 0x22f40fe84f50062 0x1f2432984510c52)) (q (w 0x1e5c2cf86010c12 0x6dc0d685750132 0x22c4083884506d2 0x22e434b82ff064a) (w 0x229c34888070ad2 0x2764446826f019a 0x6b61268a408063 0x3344538b991149))) (q (q (w 0xe1672b88a486d3 0xcba1eec3970395 0xa3c1efc99b0db6 0xc6c1e983610eae) (w 0x1d5a147c229028a 0x42a1b0c14507be 0x1c0c75f801b0d12 0xe94197879f0e8a)) (q (w 0x2374206872b0e62 0xa3c0a2822907ba 0x7a406688a7114a 0xd82085c8b51152) (w 0x42c3a7875302fe 0x7a445488b50452 0x22940a280cd114e 0xf401f86f28217)))) (q (q (q (w 0x51449f8145030a 0x30b45468ebe807b 0x1cac37486d300e2 0x1d3c20883290636) (w 0x6141ee88a9195e 0x22d401e893f0036 0xe8c452814506d2 0x72c0f480cd114e)) (q (w 0x22940a280cd114e 0x183c24086d6807b 0x111c01fc5350b46 0x1f9c413844b115e) (w 0xf410282250436 0x229c452810b1166 0x11642a2403d819a 0x22b2038c37b0f8a))) (q (q (w 0x3be403880a51076 0x1c62d18c890b76 0x1c4422813f1779 0xca41128a0e80e3) (w 0x33445380710fce 0xd6c44640718b76 0xf406688a71c82 0x229c413821b007b)) (q (w 0xfc3f3410b819a 0x42c038803d044a 0xf201fc0cd114e 0x22ba01ec03f040a) (w 0x201c01e803f8896 0x275c617403d84de 0xf432080cd114e 0x229c0188c2e80e3))))))) (q (q (q (q (q (q (w 0x98c41d4031819a 0xc94454846709ce 0x7a4038888d0c72 0x33445383db07c6) (w 0xc45a04071807a 0x7a403888ad0c7e 0x143c5674031807a 0x22c417f8b40807b)) (q (w 0xfa018c1e90062 0xf943b5407185fe 0xc41c288b28217 0x1a9c50980711162) (w 0x5fe066803103d2 0x14f40e5c67713d5 0x114424e80991f1e 0x2660bf88070c7e))) (q (q (w 0x22c2131c03f00b2 0xc445980711966 0x98e13188ad04df 0x88c1d285871339) (w 0x22cc2e28a16851f 0x22c406688a70062 0xfa17fc8ad00e2 0xbfc44680910132)) (q (w 0xfe0bf8807115a 0x8b40c981331a81 0x24d43cc8d69108a 0x18dc24387630ed2) (w 0x98c06688a70a16 0x23ac01888b3104e 0xfc23f80711162 0x5fc403844b1376)))) (q (q (q (w 0x266c2e28bb4807f 0x229c0f482570fae 0x22c401888b3019a 0x22b2018c03f00e2) (w 0xc6018826f1702 0xfe27f846314d9 0x25f2038c1350ee5 0x17f204cc50b0b0e)) (q (w 0x6c23740cd89fe 0xc4c01241358aa2 0x7a627a84b082ff 0x13d40f484b717c5) (w 0x351c73c826484af 0x98e046823703a6 0x133c29084ed0171 0x2b403980d30196))) (q (q (w 0xd0c08783568173 0x63c08d80b884df 0x105c13788790f22 0xc3c13182370836) (w 0x2e60ef8a3110fa 0x15fc5458d4710a5 0x142c363802b120e 0x2444126887d16ba)) (q (w 0xe245fe88c511fa 0x231217fc24d00e6 0x20d41adc20b03f6 0xef42ba8a3110de) (w 0x39d469a887f0326 0xd86126887d0246 0xd841b4c689120d 0xac47e850b05fe))))) (q (q (q (q (w 0x93443e8b5d0d8e 0x133c05442ff9222 0xe0c1868c2301a6 0x1eb2054cabd0776) (w 0x241c2c083d51566 0x2e4429820b0246 0x46c41a8911023e 0x226c1338e708173)) (q (w 0x231418983371d3a 0x1b2c5f8842f0d36 0x21f41ea80a90172 0x21e4126811f0236) (w 0x13f45bf40a9821e 0x214c02a820b03f6 0xbfc2c38263035a 0x1b2c462802b1222))) (q (q (w 0x2a45ae8bfd0d8e 0x20d443e824d10f2 0x43c08f87910236 0xefc36384288153) (w 0x6b6068887e8173 0x98e309886f1251 0xc217fcabd0061 0x9f41ae430d877e)) (q (w 0xd861fc896f157a 0xdee34385250021 0x243a1c0c3e70701 0x19dc5e943858b02) (w 0xefe34680308713 0x30a419a896f0345 0x3460c580d08347 0x6320c5c33f1b7d)))) (q (q (q (w 0x1ec6a2418d803e 0xf760a7843c866b 0x62449443df866a 0xcfc20e842106ae) (w 0x243a0c4c69113ca 0xd5a1fcc91702fa 0x111e09483bd1b16 0x10f2225c68f1f19)) (q (w 0x23ea229c127022a 0x1a241fc44598d1a 0x11a6346890888c7 0x3d3a23ec68b05a9) (w 0x31a2240c909003e 0x12c64278487997e 0x228c25bc6891131 0x6962ee81a4899f))) (q (q (w 0x74c6d481c70879 0x13d66aa843c89ab 0x10f22a8cc8d169d 0x2bd43f78ca7068e) (w 0x3b822aac15f0a56 0x10f22b4c29f1b2a 0xc22b7c16d02ca 0x11c1b845dd8d16)) (q (w 0x32e401846018092 0x1b5e015881c8c13 0x20ca13dc27b1909 0x12b236dc57f0b0e) (w 0x15410046dd804e 0xc5476e8c9a8dd3 0x1bce09888128ddb 0x832387c68b11bd)))))) (q (q (q (q (q (w 0x7c488420d8d8a 0x1dae345882e8e7b 0x2cc23bdc68910a1 0x322421e4797998e) (w 0x147430b47a19bbe 0x1f2608e89488f8b 0x1cc23f3c6890de5 0x1a3444c47ef8746)) (q (w 0x208e28e8ed4900f 0x209e419801f1069 0x2b3a422c3911795 0x1b040998db71a06) (w 0x21c628586c180de 0x10f2439c661077d 0x6646aa815100fe 0x21fe08e82410326))) (q (q (w 0x228a445ccfd1601 0x1cc21d488d8d12 0x36920c8c1911ada 0x14fa0eec1dd016a) (w 0x23bc01848a59c5a 0xc40948cdc914f 0x1aa416f84129153 0x1bec38089430eae)) (q (w 0xf740c943a38746 0x137619484dc8d53 0x291a456c1f31221 0x1d643a284111a16) (w 0x22be1f085ff0f3e 0x2422458c959170d 0x28d4018473d8e7a 0x22d66a8843c9167)))) (q (q (q (w 0x237a2a8c5510061 0x1140fc48b78d12 0x26846d48dfb087a 0x22e611b81591762) (w 0x13d246ec15918e1 0x46c1de8da9177e 0x1242475c243145e 0x14b46c348ef8266)) (q (w 0x248e1ab8030922b 0x8d46a38d350d51 0x34d46aa825e8d53 0x33ca12fcda90236) (w 0x97c1df49258be6 0x90412f8030877f 0x20c052877884bf 0x24ce0a28cfa8107))) (q (q (w 0x14642898d491edd 0x24fe0058c3c9273 0x38b24a1cedf1145 0x252662c812b15e6) (w 0x22424b2c32516a1 0xe9441a497d9286 0x4463743a591ae 0x26762dd81aa9303)) (q (w 0x169c04d85971301 0x165e00a89808137 0x165a2d3c2490f89 0x9242d38bad0f96) (w 0x75c04f85228b4f 0x235a0d0c0050342 0x3c9a0ebc8d5003e 0x1f923e2c21d0b0e))))) (q (q (q (q (w 0x111e4128843088e 0x28b2008c011127d 0x2c322dec5bd0af6 0x41b28c390282) (w 0x3ac4483414186be 0x31ec77a874c86cb 0x1d361af800115f6 0x60a3e5c8b10e9d)) (q (w 0x165a49fc7430e02 0x165a2ccc5990b56 0x249c7b545198a32 0x1ca46a645ab95d6) (w 0x249e4bb85dc8e53 0x7024bbce411181 0xb44057869d056a 0x19dc716843b13f2))) (q (q (w 0xeac48a89491352 0x9244e385a30252 0x23ec00f88fc815f 0x11f40e0cb611b26) (w 0x2e8c16a42b581ce 0x30446f842d18382 0x22543f880af1062 0x2e1c1f087d90eb2)) (q (w 0x25dc1688b6110ea 0xb445b082d50bba 0x234c3658dae815f 0xad440840af815e) (w 0xad649380af815e 0x17cc15a8e31105d 0x392057c0af0c8a 0x45c46840e58d8a)))) (q (q (q (w 0xf941ec826c856b 0x14cc0b1855a85a3 0x31a41f68e1a87b3 0x21d63628dcc8a67) (w 0x1de2164c3e10591 0x13ca3bcc16302d2 0x272a279cbe30bce 0x19dc34e48d18516)) (q (w 0x114431f8541124f 0x260634589cc92ef 0x2dd24d4c89912ee 0x83c44849cb8d1e) (w 0x15a41b949d19086 0x35c47748ac7013e 0x29e45e98ac902ce 0xcfc2b4c69110ba))) (q (q (w 0x178441d889a93d3 0x32e44f449f98b76 0x16bc6ef49e9845e 0x26942b287ac941b) (w 0x9b40f0837f0e62 0xc6c19087590e22 0x173459088890fb2 0x223a2b2c22907ca)) (q (w 0x1594421816b0ebe 0x2244099889f1126 0x228c362889d0d8e 0x210c45589408acb) (w 0x57c0ac888f1f3e 0x224444e8565100a 0x4cc45186c70d8a 0xc22b2c6a713c2))))))))) (q (q (q (q (q (q (q (q (w 0x278444d43bd877a 0x22ae4b0888e8ebf 0x1f9456c831317b5 0x1b2c42e83b11556) (w 0x28a600f888c942f 0x1be459785171b71 0x364441286110c2a 0x8fc0a28a1713f2)) (q (w 0x1b2c5f8888f08ce 0x39e24fcca291132 0x145c259843d0126 0x12ce3088615165e) (w 0x2cbc50bcccb0a79 0x178c2d184b2945f 0x20146028a2f04b6 0x1a6c009867713f2))) (q (q (w 0x8fc3658a291132 0x2dcc44d401388fe 0x1e1444b40138026 0x4e365801304b7) (w 0x4c4218bf11155 0xd52009cb731136 0x722259c27d0776 0x17720d1c1ff0346)) (q (w 0x6dc0ef885d088e 0x2c8a0e4c6891132 0x22742888b4713c2 0x239c43b44478026) (w 0x226c4028cb31a8e 0x72441289e1043a 0x2264009889d03be 0x111c3f282050d12)))) (q (q (q (w 0x25843af41c98aea 0x135a2f1c9e5111e 0x2c8c60c81ab091a 0x227427e8b470b76) (w 0x3b5226bc5750d4e 0x16b42cd8b1b016a 0xea61d480308ebf 0x209410e868b100a)) (q (w 0xfcc4b78c290ebe 0x178c42184d70392 0x227442e84470fca 0x81434488990026) (w 0x39d401841c98aea 0x81410e868b100a 0x2c8c0ac8b1e87e7 0x14441138b47100a))) (q (q (w 0x1a2444c8013113a 0x13f419e8d62888f 0x3b5422387e50ebe 0xfcc41285ad0b36) (w 0x106c35f87d71336 0x21741ea841712de 0x2264009889d0d4e 0x7242ba82050d12)) (q (w 0x49c69c802c8393 0x13f40fe88bd022a 0x2c8c6598b47112e 0x16b42ba86a71136) (w 0xcf42f381a2805b 0x3b543f280b5005a 0x21742d6859b088e 0x22643538013113a))))) (q (q (q (q (w 0x7242ba82050d12 0x351c4738d42805b 0x87411088050fca 0x4c44e802d104a) (w 0xb610286891132 0x4742858d150331 0x201441287e5168e 0x84410582150b9a)) (q (w 0x22742ba802d1086 0x81434488990026 0x225c4e181fc805b 0x1a9c4f8889b1966) (w 0x2d409485dc816b 0x2264009889d005a 0x19ac68f41a38d12 0x351c47381930332))) (q (q (w 0x88440288430fca 0x68c412821d0416 0x4c44e8205005a 0x1772016c6891132) (w 0x58c443843d19ce 0x2184063884313ba 0x17341c6868f0a56 0x161c67885bb1646)) (q (w 0x2274353885d104a 0x353c0bf8ad88347 0x142c5358805087a 0x3834118815902c6) (w 0x210c2308257112e 0x1a3c29580c717c6 0x173419e838d0356 0x33c476a85bb1646)))) (q (q (q (w 0x21742ba85ad0b36 0xb40d1889d0d4e 0x5fe00986891132 0x60444d875d0df1) (w 0x2f420e4c13302d2 0x14443f280ad1422 0x24344c2889709fa 0x227442e889b1646)) (q (w 0x200444b40ad8026 0x14ac4308a070b76 0x21740e480ad0d1e 0x1dbc08e880501de) (w 0x322444e80b5024e 0x4c01681a302fe 0x225a056c6891132 0x16d4447850b037a))) (q (q (w 0x20140568843090e 0x68c0bf80b5023a 0x22743448899005a 0x332c6c4402d8026) (w 0x228a05ac599015b 0x33c20bfc02d1b0a 0x96a0d1c5c5043a 0x1b1c009889d1966)) (q (w 0xb4451817f1136 0x27344a388048027 0x564700402d81de 0x19407e818282ff) (w 0x95e23988dc8393 0x25212dca251085 0x1dba04ac0d3004a 0x37ca19ecb371632)))))) (q (q (q (q (q (w 0x24542ce43f3824e 0x47422b860f088f 0x2094402845f0b46 0x84c104820f0fca) (w 0x117e44c889d040a 0x2092239c4511f1d 0x168c4a18491136e 0x1a3c29f8891165e)) (q (w 0x210c353852b0026 0xc226bc5351302 0x4a4018416f82de 0x1a9c4be839f0bbb) (w 0x106406445e39122 0x14d44c040c982be 0x228c267852b0352 0xf545fe8f9e8833))) (q (q (w 0x12d40098891081a 0x4ac6bb84390b76 0x2014114868b0062 0x14ac0d485e30832) (w 0x2244451885d099e 0x2c8c48144198026 0x240a25ac7571336 0xe8c4ef879f0b86)) (q (w 0xf5c01685bd0e06 0xbec5fe888f028a 0x12d4206841307aa 0x20144128a750b0e) (w 0x178c4e681291aee 0x4c448889f1126 0xb601885351136 0xbee0098eb11121)))) (q (q (q (w 0x27a41ab8bbb1085 0x1f9417d888f067e 0x20944e188971a2e 0x12e401680311206) (w 0x226c009889102ea 0xe8e47b888e85f7 0x12d60098133028a 0x1c0c49a8d050269)) (q (w 0x227c17d879f0f26 0x12e401684b51b4e 0x4c44882290062 0x228c20c8b231136) (w 0x22fc6bd8f9e826b 0x16b44128b4317aa 0x19dc34e861d0a8a 0x6a47548dbf1f82))) (q (q (w 0x224409a88051b66 0xb401885350026 0x4d645184b90832 0x2f546bd8dc9111d) (w 0x18742a285ad1686 0x3aa46df86770d3a 0x22444028db30352 0xb4018889b0026)) (q (w 0x256445184b90832 0x153a17dc1350e9e 0x227c41280f108de 0x22441148da70972) (w 0x106444d88a30026 0x313461688f888df 0x6c23789c3112e 0x12d46d38181030a))))) (q (q (q (q (w 0x24d437e82fb0452 0xb409a874f0ea6 0x228c44f88930062 0x226c25c80131122) (w 0x6e451868b0832 0x3c8c79281330745 0x133a09ac0131122 0x63444d401b8036)) (q (w 0x46e08d803085f7 0xe8e451888d1301 0x95e10182571da9 0x210c13683e512f1) (w 0x12442dd8ed50bca 0x1a3c0098891071a 0x17344bc44198a56 0xc2237c26d07ca))) (q (q (w 0x5ac6bb888f0592 0x4cc237884302d2 0x178c44882290832 0x228c44688990026) (w 0xb261d188050036 0xb220cc6610061 0x1a2c0df85ff0982 0x178c44882290b0e)) (q (w 0x4c07782fb1132 0x1c0c3cf86fb0e16 0x1a2c0188129104a 0x337a094c2fb1132) (w 0xc401686610b06 0x5144478b230d16 0x226409481810266 0x8a4077889b05f6)))) (q (q (q (w 0x201416480131122 0x317a016c8a30746 0x56412b887b0322 0x210c41287e5100a) (w 0x85c111822b0452 0x4c448885d040a 0x179c76a41298d1e 0x1dba0dfc5670323)) (q (w 0xe3464b816308ba 0x22440858843037e 0x15d45a7801b0026 0x6fe01684cf13e2) (w 0x2014164ceaf111d 0x17cc2948d1f1ae2 0xc21d1c5bb1136 0x13c445e43438686))) (q (q (w 0x6c2b38ed509da 0x13064cb889688df 0x201459683a30325 0x81411582290fca) (w 0x13e4276846f0982 0x15d42b38ed50b6e 0x6c2f980131122 0x16ec0df889b005a)) (q (w 0x35540d681988747 0x21741028229100a 0x6b601880131122 0x19dc237c61d0d39) (w 0xc445289730a8a 0x15142378e2c899f 0x11be018853f0cee 0xb445183a30d16))))))) (q (q (q (q (q (q (w 0x4d21d1c8a3096e 0x130209ac0310afe 0x85c26785751352 0x22642e380131122) (w 0x21141ab4135826a 0x161c001888f067e 0xc409a88051536 0x4c44882171126)) (q (w 0x4c44888431f8a 0xcfc11785688007 0x3abc497888f15b2 0x119c00988911646) (w 0x12d4402889b112e 0x1a2c01884cf100a 0xb40df889b0006 0x22642c388250aea))) (q (q (w 0xb46ba88a30afe 0x228c2bf88990aea 0x19ac01781dc826b 0x24543b7833d1daa) (w 0xd2c17989fb0a8a 0x8a40d687e5100a 0x209409a82050456 0x15d42bf85871132)) (q (w 0xc00d80131122 0xb40df889b0746 0x34d468f401b9146 0xc7d780310326) (w 0x228c01681bf1136 0x201411587e5040a 0xbe00988910452 0x4d60ff83830195)))) (q (q (q (w 0x6640c980b71a3d 0x27fc34581ad8062 0x77644c81b703be 0x7fe25a8d5d1135) (w 0x7744028faf0062 0x6fc44d8003111a 0xbc00d88a3005a 0x7fe0ff889a83bb)) (q (w 0x22441ea84bd1f3d 0x25e445f42f38026 0x4c4488b2305e6 0xc01881ff100a) (w 0x25f4412868b1136 0xb400d802f0026 0xe45181bf03ba 0xc200dc2131261))) (q (q (w 0x9c4018402d958a 0x7761aa8030805f 0xc20ffc3590061 0xebc01842719252) (w 0xcf61dd803085e7 0xc2091c1230061 0x24ac018435586ba 0x4b61a5812c86af)) (q (w 0xc2092c1250061 0x43c01841138226 0x45e08b8030821f 0xc208fc11f0061) (w 0x9d4018412b8256 0xcfe19f803084eb 0xc21a8c3510061 0xd04018435386a6))))) (q (q (q (q (w 0x9de13b80308683 0xc213ec27d0061 0xd2c140427f84fe 0xd661e580308503) (w 0xc21aec3c90061 0x27d401843a392e6 0xeee55a8030875f 0xc21e4ca870061)) (q (w 0xed401843cb8fc6 0x12d653c8030876b 0xc225ecbbf0061 0x2f2401844c19786) (w 0x13c65b2803089db 0xc227ccac90061 0xedc01845299686 0x153e5e98030876f))) (q (q (w 0xc22b4cbd90061 0x2f5c01845bd972e 0x19ae5ae80308cc3 0xc237dcbc50061) (w 0x1bd4018470b978e 0x1d7e61f80308deb 0xc23f1c8f50061 0x323c0184801982e)) (q (w 0x221e63f8030908b 0xc2446cc830061 0xacc01848a598ea 0x22ae62480308567) (w 0xc245ecc7d0061 0x338c01848dd9aee 0xc3e187803091eb 0xc247bcbfd0061)))) (q (q (q (w 0x74c01848f999c2 0x240e701803083a7 0xc21e3c3c70061 0x27b4018490d991a) (w 0x24a67028030922b 0xc2495cd9f0061 0x122c018492f96d2 0x24d61a58cb48917)) (q (w 0xc24a1cce70061 0x7140184947935a 0x25ce4df8030838b 0xc24bccc130061) (w 0x257401848839106 0x26066d4803092bb 0xc24cbcd350061 0x339401849a9938e))) (q (q (w 0x136e26d8030935b 0xc24dbce9d0061 0x39cc01846138c26 0x270e6258030937f) (w 0xc2082c34b0209 0x3c6c01849c79dd6 0x27764f38030939b 0xc24f3cee70061)) (q (w 0xba401849e99db6 0x27b6765803085d3 0xc24facde10061 0x3cc401849f99e7a) (w 0x27fe7a2803093f7 0xc2508cbb30061 0x3adc0184a299d26 0x15b62b680309467)))))) (q (q (q (q (q (w 0xc22b8c5710061 0xd2c1e74a359a46 0x11162228030879f 0xc251fc34b14a5) (w 0x3074018495b92b6 0x291e5d580309483 0xc2529c34b1e05 0x295c018426584ca)) (q (w 0x7ae0f5803094af 0xc21fac3f50061 0x3c140184a599722 0x116e22d803094f3) (w 0xc22c5c58b0061 0x29840184a83967e 0x20861a5882094c3 0xc2543cc030061))) (q (q (w 0x32540184a8b9f4a 0x97612e8030951b 0xc20e8c1d10061 0x3214018402b8056) (w 0x2de05b80309523 0xc2131c2630061 0x1354018418b8316 0x6260c4803089ab)) (q (w 0xc236bc6d70061 0x2a4018479d8f3a 0xe261c480308153 0xc21b0c3610061) (w 0x9ec01840b98172 0x346068803084f7 0xc2137c26f0061 0x22e401846d58daa)))) (q (q (q (w 0x23ae47580309173 0xc2354c6a90061 0xeac01849499292 0xad615a80308757) (w 0x11ca018c4b30061 0x1b2c30a434b8696 0x12ce5bb890688e7 0x1e4254dcad71921)) (q (w 0x2e7255ac16702c2 0x16b42cb4abd80d6 0x1bc14e459b8b36 0x2b1e5698c26958b) (w 0xa161b382850a75 0x14ee31c8e27054d 0xd9a4a2c3e71289 0xf9c142493f927e))) (q (q (w 0xa16135826906c6 0xa2c47489131c26 0x1b1c5804ac98c72 0x2edc57b853a95a7) (w 0x121c1a788530722 0x21f43398dc1143a 0x2444363828b02ea 0x2b24346890716c2)) (q (w 0x14ee58086c70d36 0x226c564c6c71b5d 0xb7c2044ad78a76 0x19bc5bc8f0d0bfa) (w 0x1ee47ac899b0cce 0x142c10e8a2312b2 0x244439987370e72 0x23a44898b6115ae))))) (q (q (q (q (w 0xa1427b44098c6e 0x1ccc39b893b0e42 0x244c145853b15af 0x3e2c48b4aeb91d2) (w 0x14cc4294af18d16 0x14cc5698d188a67 0x2bc447e8aeb1136 0x1a9c580453390fa)) (q (w 0x2bc4336891695e3 0xc7c0318d088cdb 0x2de415282a7026e 0x1c847ac828506ce) (w 0x1cdc49d8a2312b2 0xa2c29d86390e66 0x2cd2152c8e91226 0x14cc41a88fd0812))) (q (q (w 0x14ce56989748813 0x245c20482a51136 0xc6c4dc42a58d16 0x262436144098522) (w 0x184430b85bb09fa 0x26264f188348a77 0x2b1a4dcc66d1221 0x277c07e80650886)) (q (w 0x25646218b791a12 0x16fc2e486371276 0x21b2032c50b134a 0x103460f86671d2e) (w 0x1943a787930f66 0x134c4d283210b92 0xf8431b82290812 0x14c3c840658a16)))) (q (q (q (w 0x14c157829e8813 0x2442221c19706ee 0x7c429486d97e2 0x144c28c4ac790a2) (w 0x6c62b581b08a33 0x26b42c5868117dd 0x7ac24a849d0096 0x15ae1cb87ee892b)) (q (w 0x10441ce83d504e1 0x1e222c5c325186e 0x37c0da40f181e2 0x167c2c980150abe) (w 0x389436e4015960a 0x14ac2288bef092e 0x14645f185df0012 0x167c2c980090b2e))) (q (q (w 0x6ba00ac015160a 0x258446140df8646 0xf7c2458192892f 0xf7e11b81d3066a) (w 0xcf417b845b014d 0xdc3858243049a 0x74c043845506aa 0x7c0be403784fe)) (q (w 0x5f633c81fe814f 0x64c0cb810d10f1 0xbde2ea883a83a7 0x116e08c810d094d) (w 0x205417ac22905e9 0x21f472488531caa 0x14cc46b80af1222 0x241c23f89d7118a)))))))) (q (q (q (q (q (q (w 0x22146ea448b8c8a 0x129e09181c512ba 0x48c4b98a570d39 0x14ce09189230d0a) (w 0x28c21d1c5750745 0x64c4cb886f06b6 0x355479c435b849a 0x142c1ad845d0842)) (q (w 0x13041d486cb1222 0x20d425381230746 0xea21adc8fd077a 0x2a2c3c881231aae) (w 0x14cc1ad86850a5e 0x396401d435b91ae 0x16cc0ca8dd500aa 0x340401b8bef0f22))) (q (q (w 0xc341ad84511206 0x21f40918533077a 0x3b9444d403791ae 0x245c1f686c71b5e) (w 0x2acc348868b118a 0x8dc50a88531116 0xdc46b8d550077 0x235c01d803680ab)) (q (w 0xd6e10a81fa8077 0x226c1d1c28b1531 0x1fd4288835a894f 0x226a1adc4a70116) (w 0x22b431a86410b72 0x28c446283ed06b6 0xec0c9819910de 0x14bc29f857511ae)))) (q (q (q (w 0x222a01dc0550f22 0xec22e85410cee 0x1a6a01dc03711ae 0x2924154405582fa) (w 0x214a1adc8c50516 0xc8c1ad8f010036 0x1b9a1adc89b00b2 0x2314099828b064e)) (q (w 0xd6c46b886d034e 0x226c47e87f50c76 0x9c042808710f2 0x1e003891100b2) (w 0xd6e0908b350f39 0x6640ca82391001 0x1a3413f8054894f 0x13064aa86c5120e))) (q (q (w 0x1a2c00284a70cc1 0x141ad84c1122e 0x11ca003c5f3000e 0x1efc2dd866f09fa) (w 0xaa438d871f10be 0x28c4189896d00b2 0xf541f6842d10a6 0x1b2c12880071af2)) (q (w 0x231414588ad0c6a 0xd6e44d85f310da 0x2794239cb991189 0x270a253c8d71136) (w 0x235c1cf83a50236 0xd1c11c84088983 0xf941ba837110a6 0x1a4426084ab07aa))))) (q (q (q (q (w 0xc9461288c510de 0x129c36289170c72 0x1c44d835b11ae 0x71444283ca800f) (w 0x1b1433a89170d16 0x1c320869f0d3a 0x71635386cd000f 0xd6e34583a906d1)) (q (w 0xf845d041c5838a 0x2842204c2230797 0x64a253c83504ee 0xd6408d83571462) (w 0xf2c41a8205042e 0xd5e00389110812 0xd5e1ab89f911f9 0x24441ab8581094d))) (q (q (w 0x245c46b868d000e 0x4843c84357838a 0x8d46a38e790332 0x8ac26944098116) (w 0x4cc0e944a78652 0x1f6441a8ddb0482 0x10244298b21101e 0x1c48884a70fea)) (q (w 0x3bca260c63707c2 0x1024196817304ee 0x48c4d48885032a 0x25243588a9082e7) (w 0x9540ef8a3104ea 0x22140cc819502e6 0x48c1d489a9088a 0x1c43e84c11466)))) (q (q (q (w 0xd5c483835f11ae 0x315a0b9c1c5122e 0x241c0b988fd0c8a 0x5ce0e2891706ae) (w 0x5cc0e2ce411189 0x95610b8d4a82e7 0x194c1058ad10d65 0x266c51b8667106a)) (q (w 0x1f543eb83130f72 0x18dc28586c316ce 0x2acc4ba88fd0ce6 0x214c1f680071222) (w 0x21f40b986c7084e 0xcb678f8691118a 0xd5e196835b122d 0x64c442811106d1))) (q (q (w 0x245c0b9897106b7 0xf447b24409865a 0x53c5188155110a 0x1a5434881df0812) (w 0x2ec21e8cf1f06ae 0xd6c0cb440997ba 0x23f46eb87f486b7 0x1f5c4cd80910116)) (q (w 0x1a4446288531282 0x244478f83d11566 0x66c5834427800e 0x107c19b838f0fea) (w 0x14c15f87ed0836 0x4cc2138e790f22 0xf44429840906b6 0xcb448b83570d2a)))))) (q (q (q (q (q (w 0x19cc0b980071222 0x3c7c34888c50cf2 0x161c28881fa8337 0x7ec196891683f7) (w 0x8dc41a87f510a6 0x66c1028243049a 0x5cc78f8691118a 0x2d9a0b9c0071222)) (q (w 0x244431c8511064e 0x66e0b9889b000e 0x1fd4126817711ad 0x5cc44d83ed0336) (w 0x66e00389110b9a 0x226c2e68e1f11ad 0x7ee003891102e6 0x7ea196c327155d))) (q (q (w 0x8140cd88c51c42 0xd5e345819b922e 0x1a440fd83f504c5 0xd5e1ab820510fa) (w 0x20d43fa85870a4d 0x77c5598243049a 0x23144a087d71336 0x1c488819b06ae)) (q (w 0x1fd412083a486b7 0xd6c46b89531496 0xa2c4a087d90eb2 0x24440cd8357118a) (w 0x8140b9889b000e 0xd5e1458a4c8337 0xddc31a85111525 0x1a440ab833f13ae)))) (q (q (q (w 0x5cc44d80071222 0x8d43fa823711ae 0x254a1adc19b10a6 0xd6c462828b14aa) (w 0x8d43fa80071222 0x8dc46b81731136 0x25a1adc19b10a6 0x275c3dc86350a22)) (q (w 0xd5c20988c50eaa 0x1fd4191835b073a 0x8b411a88d7106a 0x8140cd8853046e) (w 0x5cc44d80071222 0xc8e0de88fc8337 0xf5438f8b9b06e1 0x25c25381570f7e))) (q (q (w 0x1b420281fb10a6 0x244428681731136 0x1e421abc323000e 0x63c08c8a5f1ab2) (w 0xd1443c88350b76 0x130c1b8858b0d7a 0xf543ac895906ea 0x134c0ab87bf0f66)) (q (w 0x7ec2858853012e 0x244419183570fea 0x10140cd889b000e 0x226c192869102e6) (w 0x55c0e9411982e6 0x85c41a87f510a6 0x244408c82230456 0x231208cc19b000e))))) (q (q (q (q (w 0x5cc44d8119184a 0x4660b9889b0c72 0x22fc18a8e0b1f35 0xedc1dd41d38446) (w 0xc1416582d883f7 0xc34054842f09e2 0x21f449786c70172 0x46446b819b02e6)) (q (w 0xc8e1938f068153 0x154014863f0125 0xd5e34f81991aaa 0x245c3448037120d) (w 0x1a2c01bc1190152 0x7e439d81b28153 0xecc0c983070222 0x10a44298a311802))) (q (q (w 0x16e41ea83ed085a 0x1a7c60288c50c6a 0x245c3638cfd1c42 0x226c43e89070152) (w 0x46446b819b02e6 0x2a601b868d036e 0x244443e8aab15f1 0x20d408c88d7000e)) (q (w 0x5cc44d828b0152 0x1efc03687248367 0x23f41d88e4d0fea 0x16e41f6878510a6) (w 0x235c003891110fa 0x18e405488350232 0xc4c0b9889b0516 0x47401d41b38366)))) (q (q (w 0x2a441a8119120e 0x235c56981b28077 0xc0410040a98232 0xfdc0ab837117d2) (w 0x142c5a385bb1566 0x66c0b981bd11fa 0x24442bf811911ae 0x1a4467f803b000e)) (w 0x1dc11911ae 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,138549740183592),(3,123709420675158),(4,163),(5,119860593524869),(8,981900731069595794),(9,12953387048),(10,123709488275657),(11,702641815212294172),(13,35737349382161),(15,16979255381),(16,3578997139463481761797),(18,7674638256168252850309),(21,138548733771828),(22,103366375022644),(23,95119098552372),(24,106114818875444),(25,8560307180278673342613),(26,118211795525765),(27,117658012532788),(29,117660026347606),(30,257513593650255363414241189896),(31,257520848090864494397089906696),(32,10330505465492771381255),(41,91819959591047),(42,140748495421492),(46,10330568516987066195975),(47,14647043593583743614985),(50,262472607473148181110921273369),(56,381133865048022566926482073413704879431705),(64,5131994374424140835061297017135237),(65,38551770269441239042385948893747748928),(68,92914571714612),(74,4219236426774196490002951008534662),(75,1657381842846228521),(76,12987070831176158781465),(77,123709890871453),(82,61964864567030738534408327),(83,8322211925),(84,963854438668623925),(85,391848905735929887),(86,990911779219087566),(87,15100878920),(88,123709353566332),(90,1139530566922313934),(91,959350842464444468),(92,1139516821348810804),(94,421967749017621098016838501415330152333316),(95,716156463324733575),(97,118211795427461),(98,141300130095201),(99,1108007568553951367),(100,999917327058534553),(102,12986944728737727979552),(103,67405289081771194986889352),(104,7859002109165579575348),(108,468412848516030505),(109,77378373722796522057474193),(111,31434469634430462425440264),(112,138553566232700),(113,6752283043033209102486),(114,139103322226907),(115,1013419877589385268),(116,13422428227),(117,116010960257179),(118,548888),(120,3468379716619109343251),(123,14942159953224739758086),(130,702645110458195989),(131,391848904930615321),(132,25388475337673277540712452),(133,53332488495135),(135,84122639949876),(137,86321663205428),(139,117107988783156),(141,86321931657268),(143,84122639835188),(145,117108257234996),(146,86321663090740),(148,64987289832554499406102561),(149,117107988668468),(150,5756068780064155664437),(152,116560514719828),(154,36889910659587441266796815693953204360),(157,11806208975237504294929),(160,38458884080889031420923865267594511380841123487762),(166,212945636025492529259076435972),(183,1013428127953821748),(184,7895918115861831000198),(187,51681409032233),(190,135800693096500),(191,968380033428299924),(196,869295344202227764),(197,959367336950964276),(198,712789),(200,67405658192317795200655400),(208,36558009417785308485768611325489086597),(209,436899747228524569),(210,9224385467181551575197),(211,1013416029299327124),(212,117112082899092),(213,122060220833990),(214,527413237523670071582745067560),(215,31434469634434311320240136),(216,995397782834741403),(218,118211795820692),(220,1842030526073356337),(221,127556771184694),(222,1646775),(223,1135025314872434728),(224,139103322046536),(225,711647910324084761),(226,117659086274614),(227,968384431541919879),(228,10330505473188882989061),(229,14161617065),(230,62870636581021727692275848),(232,968374536339898420),(233,435579043897361967706576557386363562172445),(235,1139528367697559616),(236,626464157218677831915835392145),(237,1108007568822427783),(238,103366039732276),(243,864777999537676313),(244,13423403151),(245,117111142899764),(247,557121078272726585324201902213),(249,15571099841),(253,9334876755697360715828),(254,1135024217777578132),(255,97867541938228),(257,120410952949913),(262,139103322202327),(298,436899746759057439),(299,64987289981184286387281960),(300,436896996973273129),(301,59487942833847847839469784452108189726),(302,761196308224581684),(303,7932807100958975205428),(304,1013428126947205273),(305,9076653868809882091572),(306,80273342496820),(310,1441187618913247257),(311,103364361871412),(312,1107989974219931700),(314,92919806599220),(315,11342749748),(317,846771847970201652),(318,11611185204),(319,11074052148),(320,774711505958502453),(322,6287809440369651736244738735775769),(324,1396163716931985415),(327,4612122911576070422557),(329,257520847020746148896355549192),(330,262460819745340580137078677510),(334,29319845655344686706098184),(335,95668787273862),(336,100067437764742),(338,7896075705558462013465),(344,12886237208),(345,117111478444084),(346,117108995416116),(347,10920940888539839799313),(354,31434764849902829858619409),(356,55012323321860591949512729),(357,102816216842384),(358,2109610781212689651809977171755033),(359,3579060203601556398102),(360,35738154688537),(361,170981038014502),(362,16913277052),(363,328798510617272345),(364,102266259734690),(366,96725429056282854917668884),(370,864788446912512165),(372,76472859994742263861379124),(375,1012719580152844817852717539348),(377,106115557187636),(378,436884902009823257),(379,5839069215),(381,117659019157544),(383,869298643609600052),(390,139101174472756),(391,9445602249538486280244),(394,1441187618040913952),(396,3468280653921189625873),(401,3837359667075728277521),(406,31435650401713006385037329),(407,1010265462141159845005101645856),(410,905311496703254663),(412,35738289143849),(413,202317387661353),(414,106115557072948),(415,12282388532),(416,12550823988),(417,12013690932),(420,27717329000),(421,70125815064418157159718965),(422,732891937578996597262670536712),(424,103915862663220),(425,103915862532148),(426,103365100077108),(427,77377451282005096542634036),(428,139100905775156),(430,139100905906228),(432,7121303489051828060212),(434,64685353205765261402497049),(436,117661972275286),(439,176475777458217),(440,104465886920854),(444,2892073),(445,9076811512392852275335),(448,1878034033922203674),(449,105016045478050),(450,9298113844446847803421),(451,4503234731599910820776388678795406),(452,7785390790849267400756),(453,53332622893123),(454,122060220833942),(465,53330005270559),(468,140751783796788),(469,990909030104014900),(471,9445872513898733871156),(472,9445602249538486378641),(474,851275997957562420),(475,1139514621251829812),(476,1139514621251829917),(477,103366375276596),(478,106115556941876),(479,64985666469539169065148481),(480,869298643609600157),(483,100616925061172),(484,9076622330418150146100),(485,3579082721601908039712),(487,7084410015748688412725),(489,11806353092076257017881),(492,1108007568553533587),(494,716156463525970052),(495,7416460399780765007924),(500,210013029621791),(504,869299743725289634),(505,7859069666459330330664),(506,869299743725207604),(508,138552828133500),(511,53332488675360),(512,138551954997302),(513,18740379530540038844760072),(516,7896026206651404198021),(519,391853304117927953),(522,1761481),(524,104465886789684),(533,5192923322692747408753945948192913),(536,981901280825409620),(537,262470492295739760873408970758),(538,123625283051928447866822660),(539,887298196832829572),(540,8191322759755786788996),(541,950348591616016516),(542,9798992004),(545,609136926009709714779413880982),(547,4564069586452262520522745436053544),(548,812186592599899355134134648836),(549,17181630665),(550,1139523419156750481),(551,1044949476249747589),(553,117108525670534),(556,116561654906933),(557,7563894739682481840262),(559,549696155869285856738294374431),(561,138552828133461),(564,123159530176565),(567,120960574455860),(568,51680737828895),(569,963870381587308585),(570,7674777890300112208007),(572,29319845686869884097708052),(573,113263121064070),(574,16913276981),(576,123159530176599),(577,999917329071923353),(579,53330005188633),(580,4564091872093458728512109260570781),(581,5131979528815444902260767392759861),(583,9076847541189870796937),(584,1108003719927685270),(585,1153027619291398207),(586,70125556787483128968265780),(587,954863182399832095),(591,12839492374438441811996),(592,292768064666312729),(593,15053020595190753755202),(595,3837359656631978672145),(596,5192920848324600974852965203689628),(597,35738289143856),(598,932334193106534532),(600,7379409251556091420697),(601,963886879093719095),(602,100616321007668),(603,116559507857448),(606,103363288014900),(607,123709756711113),(610,139104731340993),(612,1153060607123661005),(615,990909026278735924),(618,968384431541919796),(619,4564074539420017271046970278338600),(621,959367337286344756),(622,3579091732649453518865),(624,1612398074985373737),(625,3578997151558109806617),(626,13209454081025988223008),(627,468422195304538160),(628,47833118335007),(630,968391031027605556),(631,7637744768020833730696),(632,1153060604707446836),(633,4422097670382395207890436906729617),(634,720660062952112260),(635,10920801284648174125081),(636,97868145918004),(637,123160269267102),(642,12986944723789791436832),(652,123709689569481),(658,9076811512392852299911),(659,12986944728738600034321),(660,76169411045731338307141684),(669,77379554481049322679763006),(676,549700692145365843257385468049),(677,1139534413736198301),(679,9076662876008936013876),(680,7933059321779763331124),(681,59490092482030194679300900618838229024),(682,7933059328928938000537),(683,1004420928699408543),(684,122060220711062),(689,14942245541958624911366),(690,1139528914500247592),(692,1107986125392363572),(693,15089999660526313381934),(694,16980123700),(695,118209782145156),(696,1044959371853865012),(697,1135017065582436439),(710,135252682399907),(711,2515281262251981731506388558430236),(712,22065294554935084257058836),(714,22064409012133757058187281),(715,14631420108),(716,139103053717710),(717,121510330744989),(718,68010121075103512023670824),(722,1139534415615606868),(723,9445746396616157536401),(725,3579082704007037354001),(729,7785431311701242953865),(730,53331682910233),(732,57178765844521),(734,801728704870916148),(736,12986944727088862855199),(741,12986944721041146249247),(750,117108525670452),(753,64382384200889967424544808),(756,27716673609),(757,123314344747336099095494722),(758,1585320401323024457),(759,900803498021822473),(760,180757986115227590320183255062),(768,104465886683271),(771,29319919527915765427863583),(772,959372835784204340),(773,990910129816969369),(777,100615582687284),(781,77379554359467530198991007),(791,10921089541962360733732),(792,436893148011298847),(803,1013428127954034847),(804,4575283464424686731308),(805,25636380751),(806,1958094),(807,118209782268051),(808,959367336615452819),(810,959382179619610757),(811,3210026235788737634321),(812,1639378441399271468),(815,138554371571884),(816,97866468073524),(821,77378373754321719448969268),(822,123709420126261),(824,3579091739245851967519),(835,1108009218089869447),(849,9445872500151751557277),(850,1135034664614502596),(852,716156463324733492),(853,436899745081057309),(858,633901773896446660991476039839),(864,40878122108417200351131589983590416409),(871,54500457405776322641773450942004379652),(872,1135034664480145591),(873,1787965337157812228),(874,7416460405278927691828),(875,138546787024920),(876,1823994134176776196),(877,954848891298914397),(879,9445872500154771439775),(880,9298127371192272715900),(881,391851654179528726),(882,3547445),(884,67102725648525156399825031),(885,3318029),(886,122113314174702018944639008),(887,3547409),(888,8032705744873831707113114852130845),(889,116560514154520),(890,1139527817807241268),(891,37480722203628425615786028),(893,124807187562548),(894,3449113),(896,3514649),(897,3547417),(899,1396163717603188761),(900,3350811),(902,1008906378532282399),(903,138551350526005),(904,3547423),(905,968380035039117471),(906,13577272065942689947689),(907,124807321936022),(908,3252519),(910,257509664014224383754369138696),(911,3547433),(912,3481897),(915,1769972931565568044),(916,262470492258846274375257702404),(917,1783483730447679532),(918,436896996302069785),(919,1819512527466643500),(920,1842030525603495980),(922,18135842811238431282331656),(925,1153060608465920213),(926,1139533865390080096),(927,118211795386501),(930,3547447),(931,14942340130748496445506),(932,1585320401255530525),(934,1012754948353597334298070089753),(940,3547457),(941,3252549),(942,27716755543),(943,968361341596360756),(944,58337607564905675761115289),(947,716156463525953590),(948,3481929),(949,16912220213),(951,756685010740740136),(952,8302034753246612160657),(953,14610298737421724516418),(954,900800198816596040),(955,954846144130785364),(956,7932964730244871258176),(957,116558836768798),(958,12581147876616525348872),(959,391853304118173721),(960,122105418914195275392581664),(961,3449175),(962,2097353),(963,3514711),(964,3468379716618840866835),(965,10920940888539705581585),(971,6490633545776819385620021253677088),(973,25636118587),(976,990909029500035206),(977,30239321538582),(978,3449191),(979,3481959),(982,436900847075967008),(984,684627416702812184),(988,3481969),(989,9445746393866908729503),(992,1008886589873487968),(993,1335320),(994,4612122915421945012246),(995,657604719426961424),(996,1013427025019642009),(997,21542477879),(998,3137905),(999,53331683188767),(1008,27716812838),(1009,824251650474549300),(1011,116560514490392),(1020,1107989974220161063),(1024,7896012694752540540980),(1027,116559507267624),(1030,1013428127752511638),(1031,436884901539864605),(1037,99135754491495030840434713),(1040,702645114753835061),(1041,68010121075104611535298600),(1043,1139528367697264668),(1047,16912449632),(1053,6308945993),(1055,1139534415213011092),(1058,968378385771446324),(1062,711649014467035166),(1067,8302034753246343700625),(1069,6308683817),(1071,3383390),(1072,999920077985456290),(1073,77680605177702377904586888),(1074,3837346149681387257897),(1075,968391031162069127),(1076,2547806),(1077,138554371571901),(1080,4990005140187646527233892479664153),(1081,104465886789717),(1082,1139534415682330781),(1083,5903647235698736742416),(1085,118210922987667),(1087,959367336481202321),(1089,1044952222545420340),(1091,1139516820878950452),(1092,53330676416543),(1094,1139516820879081524),(1098,1441187618577653777),(1104,1441187619047702569),(1106,103366375145524),(1107,9482513769126442344500),(1108,959372834509135924),(1109,968380035038961716),(1111,4705937492887522946511520341090336),(1112,27716493367),(1113,103366039478324),(1114,7932820611757925081220),(1115,138551350698048),(1116,539806844012529086469766324276),(1118,869298640253255708),(1119,11806353092076257116189),(1125,15089828501747556081668),(1128,1333101227520892964),(1134,7859069662060276514856),(1137,55012655588433900626952217),(1139,7859069664260307075112),(1141,968380033294082100),(1143,1108003719927685143),(1144,1657381842376466449),(1145,202317119488045),(1146,77379074744064431091859472),(1147,104465886666804),(1148,77378632022200064992854032),(1158,887312490618208308),(1162,9445872513898734166068),(1165,122105418914195276265070624),(1168,1819512527936544812),(1169,103366039601204),(1170,138552895078497),(1171,1900755),(1172,968358592548855860),(1173,97867072053300),(1174,210013029589023),(1176,35737349390367),(1177,963857185367072791),(1178,8560239617486022017077),(1179,968374535467376775),(1180,68010121084113462272213138),(1181,3383607),(1182,2029313002488157380616),(1183,2029312998639262662664),(1184,210013230915615),(1185,968391031362986036),(1186,51509734935510604948797150121458548742),(1187,990910129816936500),(1188,120960574332980),(1189,13208868674100882374694),(1190,1265559328744988697),(1191,3468379716618840883220),(1192,262470492037476332793527459884),(1194,139103322153108),(1195,3210026233039958515732),(1196,3383679),(1197,693320777689943685545651806216),(1198,8265100717856723771444),(1199,154487692648521),(1200,5838921759),(1201,711654512695975969),(1202,11806479192864413949977),(1203,141304223498304),(1204,141295566454848),(1205,1153060609405583580),(1206,1013397337601654920),(1207,869299742987010207),(1209,135802303709236),(1210,17181515945),(1211,14295834772),(1212,959367336950997044),(1213,35737349382169),(1214,9298023796647515365416),(1215,869283249036984350),(1216,968361891083739188),(1217,2891870),(1218,53332622835744),(1219,1855536379099480096),(1220,64683287120878964335632409),(1221,1153021564997255208),(1222,3416405),(1223,13023838211936606199833),(1224,128103305773080),(1225,1044952225028817032),(1226,1062973770363863209),(1227,720660062750679092),(1228,57178967171110),(1229,3514721),(1230,118211795796063),(1231,1445708813008764960),(1232,968380033428299912),(1233,1761449),(1234,436900846270660640),(1235,35736879620121),(1237,176477925023799),(1239,1044959372659425413),(1240,1855518784765689888),(1241,391848904930623519),(1242,35738289045536),(1243,135802303840308),(1244,117654187327541),(1245,689132662241525788),(1246,57733181517058012800630920),(1247,1139511321576022068),(1248,869283249305419806),(1249,1107986123714625588),(1250,1441187618577842208),(1251,5608481308422950846488),(1252,468412848314703913),(1253,123709756727494),(1254,58035486799474759088373812),(1255,7379386762146062336052),(1256,7084306415905969283097),(1257,24764022822),(1258,6715303975492518330420),(1259,1900727),(1260,13490380969),(1261,900825485100638272),(1262,103364630306868),(1263,262470492037476332793191841836),(1264,2097367),(1265,292766964819140633),(1266,2097335),(1267,103366375317556),(1268,9335065917327406268468),(1269,16510427305),(1270,76470498649366287536783390),(1271,1900759),(1272,120960709206164),(1273,111229440194466433341136944),(1274,1139538263839088692),(1275,135252212474006),(1277,6420205617060791918644),(1278,1139527817807241369),(1279,9113736524087724113972),(1280,1044947826982305928),(1281,105015844151461),(1282,3416373),(1283,9076766473647195152519),(1284,139104731594977),(1285,869295345141883030),(1286,1139527817203261573),(1287,423374103261872160),(1288,1139500876215558196),(1289,138553499058359),(1291,990911779084845262),(1292,725165861937872960),(1293,725163659088871452),(1294,7895909108658213396501),(1295,1139528917520195732),(1296,1049455825259896980),(1297,3383655),(1298,886439425257561323634829811816),(1299,7822320286348798533641),(1300,1153038066262548532),(1301,227055460081686),(1302,3579091739247999451158),(1303,68010121093121211618361384),(1305,139102516387892),(1306,140754468479028),(1308,67405731970289092424966277),(1309,76170591758968490734878868),(1310,1153049062721364169),(1311,633901772974222061043530793013),(1312,127557644099636),(1313,5829873724570430832665),(1314,138548666081304),(1315,117108928356404),(1319,47833118138393),(1320,7932964725840985636894),(1321,5756068781163868618805),(1323,8597142120530619564084),(1324,9335065917326936498228),(1325,711652310518341665),(1326,26296830094016060927975446),(1328,86321663098932),(1329,1441205211434975263),(1330,227055460081734),(1331,3449161),(1332,2892105),(1333,257520848017045989606123896840),(1334,257520848090832965900962103304),(1335,9335047913926496157736),(1336,51680737804319),(1337,170427993628694),(1338,702645111263600673),(1339,257506036793989633953746829320),(1340,74356797043522897435631668),(1341,3449129),(1342,163284456702000),(1343,1139531116677685405),(1344,1139538264241840329),(1345,959348643239198744),(1346,2398292919408463626248),(1347,103364026220596),(1348,391853303446970393),(1349,117109934825524),(1350,8301904132361724076084),(1351,1860087262558740550),(1352,846766900167876660),(1354,9335047902374241239068),(1355,116558433525784),(1357,6288180870441847107265703883235366),(1358,1585320401322975264),(1359,391853303446970390),(1360,3514697),(1361,17614238568165740544017971682778382365),(1362,257515709381291302889053274120),(1363,13208692997978199736383),(1364,16980385955),(1365,9445602257235269116061),(1366,32644834489234024825012241),(1367,3837359668177857282080),(1368,57178295943190),(1369,117658348167263),(1370,7896030709700805820502),(1371,1139528367697231896),(1372,12101501001654193168409),(1373,12101455965657785245721),(1374,10330505473189151449105),(1375,139102516387987),(1376,9335052420825128099997),(1377,105562780344361),(1378,29319845655349634978226196),(1379,1139528367697281054),(1380,16980123817),(1381,468422193693663263),(1382,139104731594945),(1383,257515709381291294091886379016),(1386,109960827248721),(1387,6267527032882026087529810676203545),(1388,756683907134595081),(1389,29319845686869884097691656),(1390,58337386136381010359820311),(1391,2398324448454548594696),(1392,864776896871931929),(1393,22064667280066536146149396),(1394,18740379517029239962648584),(1395,732920956632160204818661842982),(1396,436879402975092761),(1397,529896670658107937205472534553),(1398,29319919442325929816432660),(1399,11806208975237504278545),(1407,8264852992934283845665),(1408,138552827101237),(1409,19647258394216945212899348),(1410,120960709206217),(1412,6715317457704702353462),(1413,819741999438700567),(1414,8215069157966257656968425051930630),(1415,138551887462453),(1416,10330505466592283009046),(1418,138552692867125),(1419,8215069155850157857294708054753286),(1422,7379409246058533036055),(1423,959372834039341206),(1424,210013230997535),(1425,963862685744357416),(1426,63475357754257671850197139),(1428,138552693194805),(1432,14906410421716555046944),(1433,116561117970485),(1437,1108007568553975958),(1438,905316444572688532),(1442,486445940669276201),(1443,53332622934096),(1444,8302025743298712887456),(1445,999917328669024391),(1446,13614165527149926465544),(1449,210012559908895),(1451,89464347903039054343880729),(1452,10920801280799883444249),(1453,37782953658532082238308398),(1455,6715317487940734992405),(1456,16980386005),(1457,77380587498735597725696160),(1459,468426043662254128),(1461,3137895),(1462,864796143695233182),(1463,105565935476894),(1464,963857191877664901),(1465,15101255873),(1470,1107994922022486151),(1472,2015433),(1473,1914087022747263024),(1474,59380607795248),(1475,25636118583),(1476,1153027619224346784),(1478,7785350250207089180806),(1479,309517049565613613484863782953),(1482,227055661408278),(1484,4362526761),(1487,57180913385510),(1488,436899746289270816),(1490,68010305438936717872816274),(1491,9445872500153832251552),(1492,109964048539712),(1496,87971199107205),(1499,9445602263832338882705),(1500,3579060181061098192916),(1504,7121204408210355814535),(1510,1612345847042351142),(1511,257515709381291294091886362632),(1514,1135012671898640540),(1520,3468280653922062114848),(1522,3874253156324269867040),(1523,1107986125593821247),(1524,8191178623676855869590),(1525,47833118138390),(1526,47833655066646),(1527,117112082866324),(1528,15101075639),(1530,6494006103054195196039),(1531,900799095143538729),(1532,77379554359460933129224351),(1533,954848893111279751),(1535,1139534415078768788),(1536,1139516821281816738),(1539,468426043192320017),(1540,139103322153148),(1541,824246703410585748),(1542,77380587521265688409940052),(1543,9297978754048064987190),(1544,9298059818841827450941),(1548,17181769943),(1549,17181769911),(1554,57178967171113),(1556,869296994543485073),(1558,1540278906215669779),(1560,15053020599039849799746),(1561,138003139313814),(1562,10330361346456203501573),(1563,1441187618913329184),(1564,14905446628856040898589),(1565,96768366002340),(1568,237501491576880),(1569,1396149973036507155),(1571,24025686089),(1575,725166955476254736),(1576,1612345845901353001),(1577,999917328669073543),(1578,1107986124788383891),(1581,391857152945471496),(1584,1585320400853245984),(1585,14906410421716555104288),(1586,869283249304879120),(1587,1112516665605169316),(1589,139103322169537),(1593,25635987503),(1600,92368640942129),(1603,99135754491495030974652441),(1605,10330415394599735599109),(1609,257506036793989633953746812936),(1611,122060220833927),(1612,8302003220352303620249),(1614,968391031967228052),(1615,257520848090887012944982867976),(1616,8302025743298712567953),(1619,968389382095954055),(1621,257515709381282286892631638024),(1625,6510272585),(1630,1477228511902638148),(1632,1134993975838253151),(1634,123625283020391703589830660),(1635,14942340134597927993410),(1638,3383358),(1640,1108005919286091926),(1641,257506036793998641153001570312),(1643,3578997148810740047904),(1644,29319919473846178935898120),(1645,11806479192865823432745),(1652,48854808053496109162595436496372809748),(1653,292764215100571670),(1654,1108009218089869462),(1655,257511175503571824413627383816),(1656,53332622934048),(1657,138553499246784),(1658,53198639737299335484866695),(1659,423374102322216991),(1662,16980558017),(1664,117111478493331),(1667,170428664832047),(1671,96768365985928),(1672,905324141154082951),(1677,9445746389468392456351),(1678,16980558049),(1680,16980385975),(1682,1008916280579383360),(1683,391853302977011720),(1685,1153027620095795233),(1687,9076622340863711936647),(1688,711647912471830561),(1694,7933059328379182063750),(1695,74356870952117275618099334),(1699,87421443252359),(1703,3837359667078345654304),(1706,87971199090823),(1709,968361891486441620),(1711,49185147950899696429733863185801617444),(1712,8264843959344669401113),(1714,6198813158030546354216),(1717,824256600089026713),(1719,52896666541324006669254792),(1720,6752265023136403062824),(1721,1108003720128938134),(1722,120960574890132),(1724,6979829798),(1725,9076653868811560534184),(1727,609123930057148854216512536616),(1729,959382182840967301),(1730,16980304065),(1732,120960709206212),(1734,120960574963913),(1735,391853302977077265),(1736,227054990180374),(1737,16980386007),(1741,2809950),(1742,24092614711),(1744,1396163716931960851),(1745,9076622340864114483239),(1749,1540278906014588953),(1750,8782540869556344792471200375939080),(1751,2097321),(1752,3209981195944106106905),(1755,240188780329932554224498057238),(1758,120960574963845),(1760,9445872513898264404125),(1761,84628017354219986402648089),(1762,122060220457095),(1763,1108003719927357575),(1765,10330415389101976133654),(1767,12101424440460393652249),(1769,436896996973273110),(1772,999917328065290393),(1774,1585320401456799761),(1775,990909029500035205),(1777,11806353092076122857501),(1778,11806353092075787296797),(1779,1139528917520195737),(1782,138003609215111),(1783,35738154885168),(1784,11806208975238779346969),(1788,824246703410585736),(1790,8043649699386536173714),(1791,436896996302045206),(1792,869282149525799060),(1795,9445872497405590012092),(1798,13423149161),(1800,8264857501485405077600),(1803,1661864000654540832),(1804,911161349451776071113921626178),(1808,16980123831),(1809,3210048756535586398216),(1810,122060220211335),(1812,76472860116356498109776032),(1813,31435650392701960785756168),(1815,25636331607),(1817,2097257),(1818,1013429776952729733),(1819,138550679609398),(1820,3129567),(1821,1022438075987951764),(1822,84628017435291377369079833),(1823,1585320401457225760),(1824,1499305),(1826,9298059812248247607377),(1827,436884902009634847),(1828,53330676514847),(1829,3837359668177387634736),(1830,1657381843987144752),(1831,210013231177790),(1833,1657381843986939921),(1834,76472417308913291784069273),(1837,1044931881915957381),(1838,954848886466486293),(1839,120960977641668),(1840,8264965591174996852832),(1842,1010196854899879905402200621122),(1846,3837202016899514548260),(1847,139102919499972),(1852,87971199082632),(1853,9076667379610442629270),(1855,3022910),(1857,468427692459933744),(1859,1139534415213011077),(1860,1441187618107940889),(1861,28412966733120985450618902),(1862,1013410532143865992),(1863,1135042911354323140),(1866,29319919505384022590332953),(1867,15089914069593136472110),(1868,194070111248457),(1869,116011228913830),(1873,8560194570494699421841),(1875,11363487112520941248532),(1877,51681207705622),(1879,423386198091161625),(1880,436896996973273113),(1881,1783483730447704105),(1882,1639378441399410732),(1884,9297870650066969813079),(1885,11363433064927097757716),(1888,819741997962616886),(1889,869283245211238424),(1891,14905446628856175190060),(1892,180753754358305062459988410385),(1894,3837314618985766264857),(1898,981897982156013608),(1899,468427693869244433),(1900,1657381842846326853),(1905,10330568523584068886553),(1906,51681207705641),(1908,860288145685758111),(1911,9335065917327406284959),(1915,824254950418931862),(1918,8596943937406124630164),(1919,9445746397716005118153),(1920,1013410532143866004),(1924,55314223014629288371585052),(1926,12986944719391476154397),(1927,8264843990133075779605),(1928,5829873772402676318229),(1931,57179302772774),(1932,7822243731756700311687),(1934,3506270),(1935,2015401),(1936,7379517332449589927959),(1940,468422195304538120),(1941,1661864000788856880),(1947,3023169),(1949,9482765992150951239844),(1951,122060220711091),(1952,1008916279908294710),(1955,11342110805),(1956,1010265461440143036156815343645),(1957,210013029523487),(1960,436896997912608790),(1961,83018966900767),(1962,76170886942895869164757156),(1963,1657383493724545097),(1965,1657384043480096815),(1966,8560253131035562279046),(1967,135805256892580),(1968,58830852177968),(1969,74356280534697629862477956),(1972,77380587377132908483698833),(1973,1585320401322582033),(1974,2693517401724400336913),(1976,17181884585),(1977,1441205211435089937),(1978,62569327548896197049720968),(1980,15089733919008555704326),(1981,292766964819238944),(1985,128105319039030),(1986,3210062254139926298644),(1987,8302034753246813429905),(1988,9445746389468392448153),(1990,17181884617),(1992,1044949476249731207),(1993,139101174259764),(1995,8215069162197756433160695963656215),(1996,53497365864910494728634388),(1998,702640713217089569),(1999,819747495520755752),(2000,58488181990143065298071515038870454276),(2001,7600959387707968512150),(2004,1720493267437797526),(2008,1657377994085629993),(2010,74356870952117272933744774),(2012,292766964819165206),(2014,1139528367697477686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613905 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec46280a9006d 0xee31f849c806f 0x340400485b308a2 0x46626585b68153) (w 0x24e408c863f0695 0x24680852d0152 0x46408e89768233 0x13ac00541198396)) (q (w 0x5ce18b866e8017 0x420cdc57b1545 0x265424c84cd09d6 0x14b434084510c86) (w 0x2a468080090b66 0x24d4540800a8023 0x46431f86810932 0x2405485b308a2))) (q (q (w 0x2e0088d010a5a 0x2e005812312ed 0x2e02008c51508e9 0x123427585991d1e) (w 0x2c6c684cb08a2 0x2a431f84988153 0x360c680843d00f6 0x1ec01d84510016)) (q (w 0x360c2288d01087a 0x24cc462400b8016 0x1dc008403b9616 0x1de3e886bc8023) (w 0x2112054c3f506e1 0x45c21e41198ade 0x1e4a08bc1b51286 0x1747bc41b38eba)))) (q (q (q (w 0x29920dac32f05de 0x3d220e5c5c308da 0x38bc2c742ef8e62 0x1e4c3c38e3f0fae) (w 0x1714515854d145a 0x88c67843019ea2 0x9c45458d70860f 0xd2e11e860e865f)) (q (w 0xd6e2ef85db145d 0xd2e3f284fd0695 0xfa20c8c5e50321 0x29bc50b43a58b9a) (w 0xf4629585e50bce 0x14ac1e885650ab5 0x203c41243d18d1e 0x4c44883f311ba))) (q (q (w 0x15d4285860687d3 0x85c2e683e913e2 0xf4442180131122 0x294c43d4427912e) (w 0xfcc46e88e70ede 0xfce2958bff1d0e 0xfce1f984271139 0x5444e83e917dd)) (q (w 0xf44421852b07e6 0x11440088a6e87d3 0x22744448c81160a 0x210c0098891002a) (w 0x269200ac3e907a2 0x225c10b83f38a16 0x31c2dd801507ca 0x2244295868f07d2))))) (q (q (q (q (w 0x561e888430026 0x22741068525145d 0xfa4347852b002a 0x191c1688842802b) (w 0x224410d8fb9111e 0x1a3c295855b0266 0x21842d1897d104a 0x4c0df889d10ba)) (q (w 0x135c44743d1802a 0xf4440281590906 0x228c347852b0ab6 0xd6c00a81bf113a) (w 0x540df889d0a56 0x6fe2d1846e802b 0x278c34588250bba 0x201434e8691111e))) (q (q (w 0x6b21adc0131122 0xd6c11c868b0246 0xd6e09184ce835b 0x1e9431f8c47112d) (w 0x22444478b870fa6 0xf4600a889b0026 0x35fc41283d50941 0x224423789490bba)) (q (w 0xfa619f86910026 0x1d6420683d5065d 0x1a4400988910fb2 0x2f54016432f867e) (w 0xf541388d7b1ae2 0x209410d832f0d7e 0x29e440283e90b46 0x4c448885d067e)))) (q (q (q (w 0xf4434586910d4e 0xe7c0df41ad835a 0x22440d685e312fa 0x225a0d6c6a70026) (w 0x320440287e51b1e 0x183411c823d0a32 0x1b142d080e50c22 0x4c44881ad05aa)) (q (w 0x2b3a0d6c0151136 0x383428b846715b2 0x132428c8ed5112e 0x1b14072860d09fa) (w 0x210c00a889b027e 0x2b6401e40e5835a 0x25f4168403d8fca 0x119c01e8249037f))) (q (q (w 0x4c44888971c1a 0x5444d813f040a 0x224442b81be807b 0x32044d942d18026) (w 0x2244072803d05a2 0x210c00a889b0026 0x195a01ec205035a 0x9143f28825073a)) (q (w 0xf4402824f06b6 0x226c0098891040a 0xf60d68843002a 0x178c4be851d088d) (w 0xf944d9840d1902 0x226c5a987d90eb2 0x4c44888a3002a 0x183c30886c508be)))))) (q (q (q (q (q (w 0x4c4488535007a 0xf60d688430be6 0x20944be82090155 0x210c01e85a10b46) (w 0x226c0098891035a 0xc6c3c0403d802a 0x1d1c63183a11872 0x1d3c3c985fd0a06)) (q (w 0x16142bd885f0446 0x2244449889f060e 0x227400a8b230026 0x395442140ab807a) (w 0x217465984e9112e 0x2ac412888f1122 0x226c01e889d0006 0x2012055c013002a))) (q (q (w 0x224444780ab1d62 0x227400a889b0026 0x2e0444b40ab807a 0x227405586911966) (w 0xf600a889b007a 0x2c40281bd0591 0x5444d80131122 0x20ea055c03d0b76)) (q (w 0x2ac44b803d0b76 0x12dc00ac0151136 0x544398898807b 0x1c646748b9e8157) (w 0xdfc016872b0202 0x9b418d81e10722 0x20141f28e89041e 0x5ac2b7815f1086)))) (q (q (q (w 0x29c44d889f0266 0x1c0c3ac80151132 0xd7c35e87d90e22 0x18ac021829481cb) (w 0x8a41f94043973e 0x1e9444f8042835b 0x10e1af86bd0fa6 0x644605845b1049)) (q (w 0x210c10282231a8e 0x142c3f287cf130a 0x22740648897094e 0x64642e8d21037a) (w 0xb640f0c27d0775 0x1a34122c569076e 0x5444c885d06fa 0x2012136c89b0d1e))) (q (q (w 0x1b1444e83d30322 0x194c20583910d76 0x9b40218f5b0636 0x226c07280ab07aa) (w 0x1f543dc87d90eb2 0x228c00988910d7a 0xf400a8899014e 0x210c0b588728087)) (q (w 0xb8c20583d507ca 0x226c02183210cd2 0x1f543dc87d90eb2 0x29c00988910d7a) (w 0x10e01e80151132 0xc8433482e30815 0x18fc54082568157 0x393453188971086))))) (q (q (q (q (w 0x209474b825e81cb 0x17ec75a85810f5e 0x1f9407284070cc6 0x1b1433d889d1ee6) (w 0x227c32986bb0d72 0x5444c80a71136 0x2ae1c880ab1146 0x142c072c415112d)) (q (w 0x1b1412786168323 0x13f46408191113a 0x228c05586670cd2 0x5444c80a71136) (w 0x22fc1df88248157 0x32041028d93113a 0x2014055840b081a 0x2264053889b1146))) (q (q (w 0x154a055c759002a 0x224c44f8229035a 0x64600a8899014e 0x209410d81411be1) (w 0x1b147c685a7112e 0x1c0c3e9868f113e 0x22543f287451886 0x3e7c5cf82910156)) (q (w 0x1f543dc87d71336 0x1d64021888f1136 0x4c44886bd0fb2 0x5444c80a71146) (w 0x64444e4141807a 0x2e7c14880ab0282 0x266c021888f1f3e 0x1f543eb87a50f72)))) (q (q (q (w 0x224435e87d90fa6 0x226a021c03d0026 0x226401e80a713de 0x10e0218635002a) (w 0x201a055c3e30d85 0x2d2c76a4141802a 0x201441282031aca 0xf2c09482290446)) (q (w 0x1cc432485eb0972 0x5444c8893113e 0xc35380131122 0xb8c7958e4c8323) (w 0x224431b81910642 0x39fc33341918026 0x4c4488f9f0322 0x6462858637111e))) (q (q (w 0x217416d8ee91449 0x199c3d98a230d26 0x14e40778128835b 0x12e4127c4410a0a) (w 0x6b439889df0bd6 0x1ed43de898d1336 0x18dc449889f0cce 0x6b600a88990a16)) (q (w 0x17ac5d083d510e5 0x2264449889f0e62 0x4c4488229002a 0xb8c70b8e4c84af) (w 0x201411482570642 0x4c44881ad0192 0x3260c8816b0c6e 0x17342df85c91086))))))) (q (q (q (q (q (q (w 0x1a1c23d41918b76 0x3e7a0d6c68f1396 0x288c66683d5144a 0x1f9411e877084af) (w 0x3b5412b87b311e2 0x137c2eb8843035a 0x1a3c31b847f0b76 0x208a12bc0131122)) (q (w 0x8f42b0860f1942 0x151c2dd88430bb2 0x1674306426d913a 0x228c25c86c5041a) (w 0x9b42e88b5b13be 0x1f9416f87270f1e 0x227c478866f0cce 0x224444e85bb1126))) (q (q (w 0x96c7cf426d8026 0x288c73f83d507ca 0x4c448868f0f66 0x20140df884284b7) (w 0x3e1c11e82490d8a 0x1f9427e860f0c1a 0x95c12d88f104da 0x64444e80131122)) (q (w 0x64631b80430b76 0x924362897d0819 0x2244307860d040a 0x6b476a41bf8026) (w 0x1f940df851d0a2e 0x1ee4009889111e2 0x1afc3ec87d50eb2 0x22420dfc63708fe)))) (q (q (q (w 0x6fe0df83db0026 0x386425c857d049d 0x1f5c4c687b91336 0x1a9c3cd87d10faa) (w 0x172400980031122 0x6fc44e850b0b7e 0x16ec00a88991126 0xc6c74140038c6e)) (q (w 0x18dc009889107c6 0x23c41a5866e837f 0x4c448825b0636 0x227431b85bb1086) (w 0x10c0018191037e 0x274418d89b4847b 0x3e1c40280131122 0x16ec27e850f0fca))) (q (q (w 0xfbc0ef81bf113a 0x10c0018191047a 0x96c18d866e83bf 0x6440ef80131122) (w 0x10c2dd86370006 0x5444c82fb01ca 0x1a2468e88a28007 0xbec00a88990d1e)) (q (w 0x6b2021c0151132 0x6fc06440e5895e 0x16ec2df879b1086 0x4c44886bd1642) (w 0x226c44b879312b2 0x32600a8899014e 0x26fc09483cb111d 0x22442ba85b10236))))) (q (q (q (q (w 0xf5413141298026 0x88c1e58ba1111e 0xc2ba8129104a 0x228c44b8043113a) (w 0x29c44d868f0282 0x224400a8899007a 0x256432541298026 0x2a743c980c90283)) (q (w 0xf444b80030aea 0x224409488050452 0xe021889d0026 0x22640c684151135) (w 0x2822001c003002a 0x14ea00ac63f0d1e 0xf612886c91c66 0xf2003c01f000d))) (q (q (w 0x1acc563865307da 0x185c28c86a10dbe 0xf600582510d92 0x16ec1f681491d55) (w 0x144c7c48615158e 0x2c483803d0b4a 0xf600382510d92 0x1b7c68d8ba70b2d)) (q (w 0x16e41f687ff1d86 0xf405780130c72 0x2dcc23f86c90be6 0x1b7c68d8430807b) (w 0x19d44288a81047e 0x16e47c6863f07da 0x4c364801f0c72 0x31ac336847f015e)))) (q (q (q (w 0x381a009c6c9146a 0x1684364830d08a2 0x12fc51f40438026 0x370451c812c8193) (w 0x19f429789391dfe 0x363425f8d750192 0x4c2d080430012 0x4e364803d02ea)) (q (w 0x214201ecb61152d 0xf541f687451536 0xa2c62885b90f56 0x119c31a8daf0006) (w 0x1c01b88fb03e6 0x1b2401e8c6b04a2 0x2b1a01ecb610026 0x2a240018eef12c2))) (q (q (w 0x4c0e08aa9054a 0xf66c9803d16c2 0x4c3648daf1c19 0x397408288128087) (w 0x31ac00f866c8193 0x25847778850820b 0x241c47d8a890006 0x2d846358ab7020a)) (q (w 0x38a2082c0090026 0x1c2d282510012 0x4a601e810518d6 0x148c29d8c290925) (w 0x94430b80090cb6 0x169467e896b0ca6 0x4c3648c6b000e 0xecc0828043007a)))))) (q (q (q (q (q (w 0x48c259403d8252 0x1c7c98a5905d2 0x1e01e8c6b04a2 0x289c021c50f18b5) (w 0xc4f482530fe6 0xf448381451512 0x4c47d80071026 0xc34604410596e6)) (q (w 0x100a082c105007a 0x28a400183ed00de 0xec00988fd0d92 0x152c413820706be) (w 0x29645638007156e 0x14d400f887d007a 0x2ada003cb73020a 0x2d84413401396c2))) (q (q (w 0x322c36c86ec807b 0x6464de83728253 0xa0d6cb811021 0x180c0e641bf93ce) (w 0xddc2ac804f0092 0x2df44f0816d16da 0x20f20e0c33f0d22 0x230a0e6c6db070a)) (q (w 0x24b442841df9612 0x7c3fa423d9186 0x333438d424f8fe6 0x3f4031873484af) (w 0x98e15288c484b7 0x388451a8aeb1189 0xc01b881511fa 0x2acc5cf426d8d8e)))) (q (q (q (w 0x73c05c86b507aa 0x231414582a512e6 0x18fc34c86730d22 0x1b1c31c8037102a) (w 0x21f42a58911078a 0x16d20e7c00304da 0x8c43fa88530a22 0x24440e78b63048e)) (q (w 0x205443e83c50a96 0x1a6a0e7c6c7006e 0x9b636386b70ce6 0x9f6614823b0859) (w 0xa94148ce211189 0xc3414ac037102a 0x3484462426d84da 0xa9440a42c9800e))) (q (q (w 0x2acc33842a5806e 0xc8c3fa42d190a6 0x21f415282d1061e 0x87436380030c72) (w 0x20540e788351222 0xb241368575006e 0xd344ad41cf8522 0x1c0c38f8c37030e)) (q (w 0x142c0378c410eb2 0x23f2136c229064a 0x2224429826d1702 0x1a4400183250c72) (w 0x73c46b8037102a 0x61c5c186fe84db 0x8a4192863900de 0x9b469089108523))))) (q (q (q (q (w 0xc0e788d708e6 0x9b613b8c3a839f 0x20d447e821d1741 0x2d8451989751222) (w 0x15d40e78037102a 0xb464ba8a28854b 0xa961ea81cf054a 0x37c2168c2d1039d)) (q (w 0x142c33387bf0eb2 0x25d448888fd0c6e 0xe4441a82d116c2 0x1adc1d788d70ca6) (w 0x205415289150d66 0xa961ea81cf006e 0x73c15286731ee1 0xa5c15681fa854b))) (q (q (w 0x306c348833f06e6 0xab613b89b683f7 0xc341ac898911ad 0x205434d82ad0722) (w 0xa940fd88c5006e 0x5c20fdc87d039e 0x23dc20c843d02c2 0x9dc4db8f1e854b)) (q (w 0x278c46242ad839e 0xdc40a84b505a3 0x3ba4023817085bf 0xa5c15285690322) (w 0x2052171c3530d22 0xd6441a803713c6 0x1b1c46b82ad0722 0x9c0c842e983f6)))) (q (q (q (w 0x2314348829705c6 0x9dc16f835305d2 0xd741db8359106a 0x1b1c46b82ad0722) (w 0x73c01b887d03f6 0x1e7c78687968323 0x1c0c42f81fb8eae 0x4cc0c086f90e02)) (q (w 0x38e07c822901c6 0x61c380870303f5 0xccc687805919b2 0x142c7b687f501c6) (w 0x8a443e88e91226 0x3e41c88e4910a6 0x38c1768037102a 0x23a448989d911fa))) (q (q (w 0x214c01b881510fa 0x205416883911c92 0x23f2071c391006e 0x244c032868d0916) (w 0x20540c881cf11d2 0x4047cc41fb806e 0x644322848b1cb6 0x4060e78037102a)) (q (w 0x10fc3fa806b1955 0x16bc09385430102 0x18dc285868d120e 0x4cc55a810111fa) (w 0xa5c1fe8ef71d36 0x20d41dc81fb118a 0x8a4724885301c6 0x73c01b881510fa)))))))) (q (q (q (q (q (q (q (w 0x3862040c3910322 0x17f43a48f0d0b92 0x1bfc38187b90f3e 0x20d410e88e90d4e) (w 0x18dc04088d7078a 0x38e2858037102a 0x282c01d896f04f9 0x2af40c087f50266)) (q (w 0xf0c36381cf01c6 0x287443e8c010766 0xf1441a821d0322 0xdc40a808111ae) (w 0x191460d82628077 0x235c363803b11fa 0x73c01b88150102 0xee0c889b90322))) (q (q (w 0x642040c3d51349 0x3a8c3fa40e3852a 0x8a44e28f730626 0x266414187cb07c2) (w 0x1f2c46b410191fa 0x187c29e418181c6 0x15d42be86b9120e 0x1fd404782c1115e)) (q (w 0x3dcc3cb83130cca 0x244c5f28181138a 0xf84114803b11d2 0x191405789110202) (w 0x64407188d711fa 0x19cc01b8815039e 0xee0e78f1f0cee 0x23f401d89d91189)))) (q (q (q (w 0x1940e2403b839e 0x244c4748037102a 0x64407188d70076 0xee0c889b9039e) (w 0xef417981b11251 0x251c523890d086e 0x196091817f09da 0x159c4b9830d0b6d)) (q (w 0x9440258e251ae6 0x5746aa8195163e 0x251c27684d10246 0x38c22e806481c7) (w 0xa080c03709da 0x10844f041818582 0x47c0cc827f06aa 0x6c6344802a8323))) (q (q (w 0x64425e81c5861a 0x2dcc08080371212 0x10844c04101806e 0x2dcc3e089e104de) (w 0x301a080c0370202 0x38943fb80030b76 0x65c47f807300f2 0x19ba0c8c15d038e)) (q (w 0x23fc001850f064e 0x1f543dc84150c82 0x1fdc46383ed0d7e 0x6444bf824d0312) (w 0x4620c8c9ef0c6a 0x644080411987ea 0x9dc0014101806e 0xdc5b981008323))))) (q (q (q (q (w 0x71e34289228203 0x21120e7c33d04f5 0x9fc54841fb87e2 0x9de1fa884484c7) (w 0x9ee47d85811061 0x9da14ac9a3006d 0x38c032427782be 0x38e0af856880cb)) (q (w 0x9344c089971169 0x2564344823c855b 0x7344b185fb0f26 0xb2c075423d95aa) (w 0x25bc45c81f90ec2 0x14c42dd8031047a 0x1142478e250d0a 0x10f413b815d032e))) (q (q (w 0x5d43e184d51302 0x3ae03288eb0056 0xb6213bc341071d 0x9dc02883110062) (w 0x15643268dfd0d0a 0x76c0638dc51bda 0x105411e85bb1696 0xac0ba87c30d1e)) (q (w 0x19415688eb1b0a 0x10742118189046e 0x1084137843d02ba 0x361434780eb13c2) (w 0x3cfa028c2ad13de 0x197c25284fb08f6 0x16f434183510c4e 0x5fc131842109aa)))) (q (q (q (w 0x1408f81cf114e 0xa546c289e100a2 0x14608085f3006e 0x65402581c70ab9) (w 0x171c428406582ba 0x33f401540c79212 0x32cc02840eb92e6 0x5fe2c383fe8203)) (q (w 0x2e0442788310416 0x406080805112e6 0xa2c0e3cf1f0005 0xfb43ec874506d6) (w 0x21540a485d5125a 0x25cc0288101118e 0x13d2075c8a501d6 0x3ac121826f04c6))) (q (q (w 0x64c400892281d7 0x94402885471aaa 0xa421e40eb81d6 0x349a080cd550332) (w 0x73e47f87f7064e 0x8dc49183430201 0x2152075c35501d6 0x7343d641db8e1a)) (q (w 0x76c028423d9566 0x234365835683b7 0x2361288b3d0332 0x12a4121c4fd18b5) (w 0x4cc1ab8059061e 0x1b2c1d487c30332 0x151c0ba81a701ce 0x3ac18683bd00a2)))))) (q (q (q (q (q (w 0x152046c08d04a2 0x1b2c12881f31dfa 0x260c2934055811a 0x20cc3f986db0b8a) (w 0xef402883a9011b 0x24220d3c30d0056 0x15434481a70752 0x69e075830d0056)) (q (w 0x23d4131c6391595 0xc02883a91186 0x82c11e426f8176 0x9bc4ae883311ea) (w 0x19ac1ea868903b6 0x69c05d824d061e 0xef402885470012 0x154075830d0056))) (q (q (w 0x7160e280ea834f 0x23020edc05503b5 0x8f631c88771596 0x2ec11e850b193d) (w 0x7ac31c8093087e 0x99402c85750566 0x35540cc840908de 0x2acc210895d0006)) (q (w 0x154028854703b6 0x214205dc0eb034e 0x1b6c41988c30d56 0xac1de80bb0d12) (w 0x2ee0ed80eb061a 0x35540cc80b70125 0x108429a83df0d52 0x24e0d380bb01d6)))) (q (q (q (w 0x23635486890119 0x14205bccb311f5 0xef4186802b011a 0x23607580bb0126) (w 0x1084700825d07b9 0x2ec5e080eb034e 0x2574049408d811a 0xc3401586891212)) (q (w 0x15602a80eb011a 0x1540ba81c50de5 0x10840a88100811b 0xfc40c583a90832) (w 0x3ac19e808d148e 0xbcc5d2405580aa 0x25bc30d820103f2 0x5540cb80450062))) (q (q (w 0x9440ba87c30236 0x15408f810f087a 0x116365869b0cf2 0x1dea046c83b00a1) (w 0x154091808d0baa 0x144022856d05aa 0x116365878501ce 0x2752046c1891a21)) (q (w 0xcd2049c2630d12 0x24c3bd40bb846e 0xac04680bb0246 0x43c21e80510ada) (w 0x1b540018055023e 0x273a046c1750f86 0x114484808d1966 0x63402a812300a2))))) (q (q (q (q (w 0x1e4001404580a2 0x1561458aa480a3 0x18e435e8b6b18a1 0x2360a9887a80f3) (w 0x112049cb73118d 0x123c4d040bb8d1a 0x123a075c68f02b2 0x54e29586550dc2)) (q (w 0x57c69e8dc710c5 0x268c00141898a56 0x6244668471034f 0x3ac42c8cc113c2) (w 0x27bc0a9882f0a56 0x1a3c6c280bb121e 0x155423888cc82a7 0x33040a989eb0006))) (q (q (w 0x14ac4f780eb10b2 0x1a3c6c2890f105e 0x2c48240eb8176 0xfe441780371966) (w 0x18bc0cb415381d6 0xd9c11b89450266 0x240442782891b42 0x1714659871b10d2)) (q (w 0xa2c0ba80ed0eba 0x62602285b907da 0x288c61487b313e5 0x10a462883130766) (w 0x23fc4bf8467085a 0x16e41ea83ed0312 0xc01b81750f86 0x54c363869f0c6a)))) (q (q (q (w 0x54a0c4c0eb0162 0x6247a041c59592 0x2c40758037038a 0x2c0a986c713ca) (w 0x6263c288fa8163 0x1b1c07580371966 0x4c446181051212 0x2c605d80b102a6)) (q (w 0x2c6058868b0089 0xa05dc00b1181 0xc7439840eb857a 0x3a5c206841307b6) (w 0xa5c1da4105862a 0x54e19f858d06e6 0xcfc4598bd51af5 0x86c10487fe838b))) (q (q (w 0x76c52187fc83b7 0x2154107881683b7 0x88c00b41f994b6 0x85c40f42378f82) (w 0x358440b423d8446 0x824426424d94ea 0x94608f810f002e 0x213410f807f0fbd)) (q (w 0x1fc3ee425d903e 0x9741048213002e 0x64c6aa819902a2 0x1a441bb4017840a) (w 0x94478c805304bb 0x81419f80170246 0xcfc024825c802f 0x5c746801702ae))))))) (q (q (q (q (q (q (w 0x47c087843c80a7 0x5e00b80531e02 0xcfc30084f91dd1 0x946102819280a7) (w 0x10f200bc0170236 0x56c0a8833f0b7a 0x213200bc205002e 0x2bfa12ec7c1042e)) (q (w 0x9744cb82659a62 0x8140ab815b02a2 0x87c41b425d802e 0x15a44fd8f9d0fee) (w 0x63c03f802902fa 0x5d41588205023e 0x47e12e8017080a 0xe240298b250f81))) (q (q (w 0x5d4158811b031e 0x5f634889c280a7 0x1cf40d8418f84ba 0x351c11b41b19212) (w 0x1fdc0c7810f046f 0x21540298837043e 0x97400b8405040a 0x8dc7ce4053823e)) (q (w 0x5c08d810f047a 0x9740298251023e 0x20dc08d817c80a7 0x9740298209042e) (w 0x7bc0ea4017802e 0x3ba2029c09f097a 0x8a43fb410f878e 0x8ac40b411f8fb6)))) (q (q (q (w 0x280c5fa418f844a 0xed405187c10776 0x3ba41fd81250226 0x10640be83770ad2) (w 0x75619f88810d22 0x8a4158810f0831 0x7e4102840503aa 0x75600b818f023e)) (q (w 0xed40148d6f06e5 0x248c0ff809f1dd2 0x1ec4348809f89f2 0x6dc19f82b1138e) (w 0x1a44092809e83df 0x7bc11488811cc2 0x47c0ea816702c2 0x101419f81f9031e))) (q (q (w 0x68204fc017040a 0x145c28e851f0136 0x10f40598125004a 0x26e0b081670606) (w 0xff404d869106e5 0x494029409b867e 0x5840b383b5087a 0x2102029c09b0012)) (q (w 0x213a04dc803041e 0x1a440018b811f0a 0x2ce19f892301de 0x21340b6885313ce) (w 0xed4099820f13ba 0x205208fc0170136 0x248c4e3816d17d6 0x4cc0db811f0ffe))))) (q (q (q (q (w 0x14c04d83b5067e 0x47e00b8205013e 0x21444298f470165 0x277442685dd02da) (w 0x4cc19f802d1246 0x81404f8053041e 0x9b419c80028167 0x63e1ea8309060a)) (q (w 0x213c04a806f0485 0x21340b288531702 0x25600186910266 0x2dc428f80e51c69) (w 0xc0c1858095004a 0x63c47b837302a6 0x83c0598391076a 0x14c348809b067e))) (q (q (w 0x9600b8205013e 0x271c49183910671 0xc1f281b7067e 0x147c7068864812b) (w 0x34a04dc00309fa 0x20542ea809b060a 0x13402388f7023e 0xf9404a800502da)) (q (w 0x27c02980250ffe 0x1f8a026c205002e 0x20540b6856f138e 0x1ffc02680af05ee) (w 0x5c1028053004a 0x1ec2012c09f036e 0x59c0b089c70cc2 0xcfc3ed82130ffe)))) (q (q (q (w 0x13601281b7002e 0x59c0b0892b0f8d 0x9402682250386 0x27dc0874025867e) (w 0x940e186910832 0x84c08787fe809b 0x13415887db0832 0x1360128017080a)) (q (w 0x99c31c83251cd9 0xed414d83bb0006 0x15a41ea89c70506 0x1a4420c817d06ee) (w 0x5c202833f0562 0x25a029c025036e 0x213c42985e90f66 0x147c77481c11c1a))) (q (q (w 0x32c06980a309fa 0x13c14d800305ca 0x814202843d0092 0xed41dd8113024a) (w 0x5f44fb83770ad2 0x27c19f86910832 0x14c107804d004a 0xce41c881e0804b)) (q (w 0x1a441bb829b0006 0xcfc00783d51dd2 0x5c01281db02ce 0x940ed81670832) (w 0x39045c6400f802e 0x1014158816b101a 0xa7c04486f2809b 0x5f41bb85691506)))))) (q (q (q (q (q (w 0x382027c691067e 0x27ac00984db0fce 0x14a40e240138d22 0x1a4419f8a8316c2) (w 0x284013813480a7 0x27340fb81f103ea 0x2adc0e28bd51dd2 0x1ec4459801300a6)) (q (w 0x13440a804f02c2 0xac43fe821f0fb6 0x76c1028405067e 0x94348800f049a) (w 0xf5419c4013802e 0xcfc45981c50722 0xa7a013c003080a 0x13619f83770ad2))) (q (q (w 0x1347848691004d 0x1a4401e8f1f0d22 0x5ac720804c804f 0x1a44009821b004e) (w 0x940ed824d001e 0x16bc096400f802e 0x314a009c5410a7a 0x5ac55a40178bce)) (q (w 0x9e1258a8c804b 0x36a01ec22f0149 0x1a44697404d848e 0x14e31c8172809f) (w 0x6a01fc5c3007d 0x144426e401b8652 0x25613580bc8113 0xa041c22f0105)))) (q (q (q (w 0xccc001409b8662 0xbe0178002813f 0xa050c32b0005 0x190400140a5866e) (w 0x2ce3228002815f 0xa045c08b0005 0x244001408f811e 0x21604280028123)) (q (w 0xa03ac0750005 0x9d4001407d80fa 0x32e1578002817b 0xa069c2970005) (w 0x9cc00140db8532 0x43e13c800281c3 0xa089c29b0005 0xae4001411f8576))) (q (q (w 0xe15f8002824b 0xa0209ac2a3053d 0x29c18041538546 0x5f61fa827082e7) (w 0x188431282f102a5 0x234c00588d482a7 0x32c62a843c831f 0x1b3a065c08500a2)) (q (w 0x2d5c155828d0046 0x119c3c18a7b185a 0x6865338abb00de 0x39e40cb815b0879) (w 0x704300843c8383 0x70e58e88108383 0x3e8a0e2c10d0879 0x1a4c2958d730922))))) (q (q (q (q (w 0x64c49b81c483ab 0x7165d8815f032e 0x18dc037832519dd 0x2561eb809483c3) (w 0x10f20f7c15f03a9 0x13e342852f009e 0x3684683809511a1 0x1cdc49d872106c6)) (q (w 0x35ca04ac28b0e66 0x11c6b941f19a7e 0x2cc34e41f588ee 0x125433a86a483ef) (w 0x7fe228863f1702 0x16ec2ae846100f1 0x14ac3478c9702d2 0x83e230899c80f3))) (q (q (w 0x252a109c46105a5 0x1af47d485bb0506 0x80210fca2312b2 0x1fda100c55903d2) (w 0x220a09dc3e50276 0x2bc4eb42378322 0x62c0278a208487 0x10f2027c9d70246)) (q (w 0x12d20c5cf6310ce 0x26c201ac12b006a 0x5ac20c821f07aa 0x92e4eb8635001e) (w 0x54a128c6cd0d3d 0x49c21e41538d02 0x7c212eca1f157e 0x12c6b941f18a56)))) (q (q (q (w 0x1a3c2958fb50097 0x11e023804a84db 0x12e1ba83090269 0x9be1a381650c9e) (w 0xc9431c82570551 0x9ce3668f8c84af 0xdda027c613009d 0x1f040a883470096)) (q (w 0x12e348807b010e 0x2c446c8d9d188d 0x1ee47f8243118e 0x3aa043c0af046d) (w 0x3c5a11bc1810542 0x2cc4eb42758c6e 0x114439e86cc84ef 0x9dc11b80570932))) (q (q (w 0x1a7c04880b101d6 0x2c23440578166 0x151c03d80570322 0x1fdc1b78aee80af) (w 0xf840cb8a1b046a 0x11547ae407b90aa 0x215403d8e1102aa 0x1a7434888c712c2)) (q (w 0x15c05888d90a8e 0xf8412b407b8c7e 0x16402588c70516 0x15c05888d900f6) (w 0x56c0a8843c8097 0x270c7a9885480f7 0x2364440812314f2 0x151c0d886910162))))))))) (q (q (q (q (q (q (q (q (w 0x16406f87f68123 0x64c0ca8205046a 0x37c0998a9e81bf 0x2424091896110aa) (w 0x236404888c7031a 0x23fc02b863b0162 0x18ec06c40918096 0xc746af40d988ce)) (q (w 0x24206fc2db04d2 0x141c37b41518d16 0x55631d833b0cde 0x56e5118aa71999) (w 0x1c6c3d980df02a9 0x173c42a815702b6 0xc9441d84e70baa 0x24406c88c702a2))) (q (q (w 0x12c47f863b08ce 0x23b405888d900ae 0x64425a404b9102 0x3984774827080af) (w 0x24644080bd005e 0x39841dd8569076d 0x2f634888810122 0x24405e812b0969)) (q (w 0x23fc41d85d510aa 0x1a442a3873d03ee 0x56c3a78b308123 0x50c09c86d9017b) (w 0x20dc1268a5d0266 0x205c48c88ed024e 0x23fc23386370096 0x1a442a3873d03ee)))) (q (q (q (w 0x38ea06cc0190122 0x117434c86290d5a 0x36408780af135e 0x36634885470e7a) (w 0x16bc1178be903b1 0x29747cb80bc81bf 0x1fdc06f8837049a 0x56c37c87b311e2)) (q (w 0x16ec2ea88551cc2 0x246444088ed1076 0x151c39e804b102e 0x33d206fc4670c6e) (w 0x10f404f80a300ea 0x1d611786510a92 0x2f406b81431619 0x20dc126812d14ba))) (q (q (w 0x1fdc0ad86f900ea 0x3bc42a82c51cc2 0x20ec06f85bb0baa 0x18dc233809101b2) (w 0x23b439e81f711fe 0x205c2a389191102 0x47a03ac6910096 0x1c72048c3730706)) (q (w 0x12aa05ec06304d6 0x4a206bc3251242 0x1c043a882ab02f6 0x1cdc39c8a050e42) (w 0x1b6406b82691d4e 0x2f61928639017a 0x18fc22881530a79 0xb64017818081af))))) (q (q (q (q (w 0x230a017c0db0092 0x36646a80071a42 0xbe2017c02f023d 0x27e07080a3013e) (w 0x36e32e80e10c45 0x14602880850879 0x21617582f10301 0x2402065c0cb032d)) (q (w 0x12c48840df9eae 0x43e0dc84a281c3 0x49e114800f1011 0x54612482330fbd) (w 0x172a0adc2831799 0xca4729417b8a06 0x27e32e809e832b 0x6c61b683830249))) (q (q (w 0x6e642c82111039 0x13bc17c84cd0a41 0x205a051c0a301aa 0x53c02840d581c2) (w 0x1704038414f8332 0xca038cc6102f6 0x298454340338df6 0x2ec40e0417b877a)) (q (w 0x336c00784108383 0x22ec022880883b3 0x8de0af8270845f 0x48c35880650aa1) (w 0x58c21e4065928e 0x7a4374847a8493 0x486090843c84af 0x6a629581230351)))) (q (q (q (w 0xe7448e8de7106d 0x82c4244269873e 0x67a105c23d1056 0x3760f281e301ba) (w 0x277a0cfc16b0ffd 0x57c0cf41e39e96 0x7960fb88c0833f 0x8f63ac86e505b9)) (q (w 0x1f6417e871101b9 0x37616181e3141e 0x78e3cf87ab09c9 0x17242fe81410f25) (w 0x18dc408414189fe 0x208458281f084e3 0x26ac6f1427994a6 0x2bc34c4281873a))) (q (q (w 0xa363458b288513 0x211c08a8a070879 0x456295868f1052 0x3ba416c834506e9) (w 0x142c55742958012 0x25a14bc63b064a 0x30dc14cc7550f72 0x18ec111839d0a16)) (q (w 0xa6631c82988537 0x2d6407980410251 0x1d64381871f0452 0x1c5446187bf0de6) (w 0x239448588fb1732 0x3bc4f88639064a 0x113427985968083 0x1efa094c00914fe)))))) (q (q (q (q (q (w 0x1fcc03481951b5a 0x1bcc0b582290252 0x2e6444488c310a2 0x27c431c83250082) (w 0x1bcc461404181de 0x243c0208e5d1732 0x69c2ba80ef13e2 0x2c1448240418d16)) (q (w 0x27c408e881d0522 0xa443ff429f921e 0xc944448557109e 0xa8465381148543) (w 0x14ac1928b991112 0x27c46de8de708a6 0x6dc29588611b12 0x4560048575053e))) (q (q (w 0x1bac13584c70139 0x8f4598878b0182 0x1efc3ac871f0dde 0x1fcc0348511032a) (w 0x8a414888fb0252 0x230c42886f302d6 0xc9431c8b991112 0x6dc14f81151216)) (q (w 0xa6c40f409d8aea 0xc944448557109e 0x35cc23b8d8910c2 0x44421e868f02ba) (w 0x15d42958dbd13e2 0x27c46de82790012 0x3062ba868f0a56 0x2ac3cd8ebb13bd)))) (q (q (q (w 0x256450285030bea 0x104c3a787510532 0x16142bd839d0446 0x242c4728833064a) (w 0x69c020809d0182 0x57c0e240418d16 0x1063468040813b 0x14ac4f88dbd04f1)) (q (w 0x33dc42a40ab8d1e 0x1b142ab832503f2 0x36244f080c18b76 0x41208ac00910c2) (w 0x143c11280971e6e 0x303400a87f311f6 0x242440986390d8a 0x230a082c1151216))) (q (q (w 0x41430581311732 0x4566c98908820b 0x127c3c68105034d 0x6dc02085750d4e) (w 0x27a082c0410ed6 0x1d3c09d409f879a 0x27410f8a1b0482 0x6dc5cc88c702be)) (q (w 0x1a3408241298c72 0x4ee45887b2820b 0x36347800d04dd 0x71628b851d0b2d) (w 0xc9419c8def1d81 0x20bc055811483f3 0x34c14a41158d16 0x36e38b837101b6))))) (q (q (q (q (w 0x1042ba868d0229 0xf945f04115820a 0x20dc2ab88550412 0x36240d385bb04d2) (w 0x826004890910c2 0x1a341048d930ed5 0x1042ba8105022a 0x33b433981a48083)) (q (w 0x2dbc1e741058a62 0x6961458ad6822b 0x234c424850b0b69 0x202c2ba8b050aae) (w 0x15d46c4886111b2 0x1a3c0208cfd0012 0x3c745508ab88413 0x17341088aec844b))) (q (q (w 0x1fcc0998aac847b 0x1aec2158c330ca6 0x241e282310d6e 0x15ec75d895084d3) (w 0x9a44198e5d0b0a 0x21441ea846108ca 0x69424385b909c6 0x3e3446188fb0516)) (q (w 0x1b1c34785751c42 0x1a3431c88e51216 0xa2402082091666 0x82459986c70d1e) (w 0x11a41048a970082 0x10438741a58412 0x2bb434581b88413 0x9be25888c084d3)))) (q (q (q (w 0x15d4582855704d2 0x21846c482698b76 0x242ba89f101de 0xa2c53887fe84f3) (w 0x279413c880900f2 0x27c422988610b76 0x9e600485750156 0x2b541128bf716cd)) (q (w 0x105c20e861d0146 0x11841ea83f10836 0x219c4f781d50c72 0x16ec6de8ca70ade) (w 0x114c0238d8910c2 0x14ac347857513e2 0x362443082690012 0x15d405589f101de))) (q (q (w 0x824522800904f2 0x71c0d2876b034a 0x13dc47d40478d1e 0xa2c06f82850d1a) (w 0x1c0c4cd80708147 0xa32038c7d90fae 0x1a7a023c1a5008e 0x177c05641a58166)) (q (w 0x364c41740ad8bb6 0x1a2c02385f303ab 0x8266c9847c808f 0x89600480ad10c1) (w 0xa431486531709 0x1154227849d08c2 0x22ec08a81ee8053 0x212435083a30d72))))))) (q (q (q (q (q (q (w 0x27bc2ab8619016a 0x12440588d8910c2 0x1a3c0ae8d7308ee 0x4442958dbd087a) (w 0x237c134c00913e2 0x20ac2c0858711aa 0x2c402088d90aea 0x2cca13cc1a7008e)) (q (w 0x9e405885750c16 0x16e213cc041008e 0x89446a428587da 0x17cc0ea85750b12) (w 0x756058882b0162 0x80c5a4848904ad 0xfb442485e104c2 0x22ec31c85b907aa))) (q (q (w 0x69c0ea8a19013a 0x11c05882790be6 0x10600485750082 0xb62023c5cd19e1) (w 0x244b7409d8012 0x80e0048aaa83ab 0xf02112c00905fd 0x245db42578012)) (q (w 0xa360048bf884f3 0xeda14ac0091801 0x2421d42998012 0xa7e00484ac8537) (w 0x3ba2150c0090761 0x247b442a38012 0xab600486a28557 0x2d8a157c0090a91)))) (q (q (q (w 0x2402642b18012 0xace0048438809b 0xe0a15cc00907e9 0x2443042bb8012) (w 0xafe0048f62857b 0xd82160c0090911 0x2418742c38012 0xb2e0048494858b)) (q (w 0x2a2168c0090f91 0x2412240a98012 0x7ee00481fa848b 0x9f20bec00902f9) (w 0x2408c427d8012 0x62e004818a8233 0x7fa0d8c0090361 0x2401741ff8012))) (q (q (w 0x260048090805f 0x18f41458b4d1f61 0x33442cc8a168123 0x1eca169c52b0922) (w 0x10a216cc66f043e 0xc9c04842dd83aa 0x43402842df80da 0xb72171c1970326)) (q (w 0x26e10182310136 0xa7216ec2a301b5 0x204c0648833043a 0x1fcc36382a08193) (w 0x16ac150c8d510a2 0x53211ec291047a 0x2c440518eb3074a 0x1c7c4ac87b90da6))))) (q (q (q (q (w 0x1e6423587450e06 0x353c715879f0f26 0x3cc285806f153a 0x8a415040a381fa) (w 0x8f40518211044e 0x23ec48588e50c72 0xc5c1438b4c8147 0x28c58a405380a6)) (q (w 0x204c47d806f0192 0x11042df86f68147 0x17b42fb88f30cce 0x1d943ca87b51036) (w 0x1a3405140c98a16 0xa1c63982a88147 0x28e2a380a281e7 0xe3207ec77d0a71))) (q (q (w 0xb4a0a6c9591c72 0x5a6347825d02d2 0x1e7c55c820f0bed 0x142c37f87030ed2) (w 0x5e00b829e841f 0x16ec55c8a690bed 0x1a3c6b9838d08c2 0x29cc423423d8a16)) (q (w 0x1d1464b843d02c6 0x206c64f876d0b76 0x1cfc2a0856f087e 0x8f4099818301de) (w 0x1a3c10786c10422 0x18e4295850b00de 0x84c53941638146 0xb4c2f381330356)))) (q (q (q (w 0xe8c39d87ff016a 0x1b1c4048c190516 0xb4a107c68f1c42 0x95440487ff033e) (w 0x1a3c107880b1732 0x29140b1850b0c72 0x1040d380a302c6 0x1e9c27081aa8147)) (q (w 0x29cc2cc87410bce 0xb4c0b481330156 0x18e43478487109e 0x2ae0518811034e) (w 0x2224427816b05a5 0x230471088d3064a 0x28c0d3868f0156 0x28c58780a308b2))) (q (q (w 0x3e450f88368147 0x23bc05a40ab81de 0x1a5c145873b127e 0x1a3c71086c7118e) (w 0x2152055c0ab0a56 0x58e099816b150a 0x144f080c10025 0x58c1c6887b03e2)) (q (w 0x23645cc8325118e 0x16295868f0156 0x3a1c2d080ad0565 0x14ac0028bff0027) (w 0x2b42cf8596800b 0x143b540ab8bbe 0x160d3806f0146 0x2ac15e85a10ed5)))))) (q (q (q (q (q (w 0x1440b80e5102e 0x364c23440058146 0x28c3b580a3000a 0x191c4bd884e800b) (w 0x234c5cc83251182 0x116440888ff16e6 0x160d380a3000a 0x1242051c1311185)) (q (w 0x30c2cc829f02ba 0x278436689fd04d2 0x234058868f0a56 0x532056c0b11666) (w 0x1c5442387b302b2 0x1ae2060c50b04aa 0x19fc08a8e5f0c32 0x27f416980b50b32))) (q (q (w 0x35cc24886cd16fa 0x34f44eb89e503de 0x14ac5cc80c102be 0x2b405886390d1e) (w 0x2b65cc80ac816b 0x2d4056868d0145 0x8141ea81c0815b 0x87c3a78c371142)) (q (w 0x20dc463839d02be 0x2b446c81291732 0x82431c808d0162 0x1060208005034e) (w 0x8d46a38bb10ee9 0x2b64448ad5109e 0xb64056820911fd 0x2345cc88c102be)))) (q (q (q (w 0x2c446983250c72 0x105400281a70082 0x288c0ad8a8e800b 0x3b6465e404188ce) (w 0x1ea45118aa10f66 0x6843db40ad8a0e 0x3a2a05ac325012e 0x140c4c340c18452)) (q (w 0x4cc53b40c38396 0x17c74c86f0822b 0x8a42e2895f030e 0x17e52e813901f2) (w 0x1b6439589210631 0x16e02d80610da6 0x80c04d80a104ad 0x10b4050829480c3))) (q (q (w 0x1fc14d409b8852 0x18ec536407380e6 0x267c6f2407f88ce 0x171414041298446) (w 0x44608881208263 0x8ac036850d00fd 0x351c088819880db 0x18ec233805480ff)) (q (w 0x2b74035804280ab 0x1ae65988308087 0x10e06a804311fd 0x32cc5ca8f211021) (w 0x17142fe87930243 0x1fdc65987f0829b 0x32cc137415b8fea 0x57e659881082bb))))) (q (q (q (q (w 0x36c442a415d82ba 0x57406a8837118e 0x23020aec0050076 0x414088c900be) (w 0x4c4404405f8b8a 0x17e03589db00be 0x23640b1c77f118d 0xec02f80d511fe)) (q (w 0x1be46e5405f800a 0x32cc0e1884f10be 0x74662416982be 0x1e4c1a781871e92) (w 0x366c42f8a050df2 0x4e407c839d00ee 0x238448085c50182 0x764ed815f1966))) (q (q (w 0x23641ce859100e9 0x53411d8ad480ef 0x1401d820502ba 0x814035801d1c42) (w 0x56a0a6c0050076 0x2154710823b0086 0xec47f883b0baa 0x10c03b805e8087)) (q (w 0x35447f883701f2 0x10e002803b029a 0x14580868b0ae5 0x10e021876b00bf) (w 0xdc0a6ccb30095 0x6ea0aec043000a 0x2b5476b81290c6a 0x574427823502b6)))) (q (q (q (w 0x2c42e289db101e 0x10c01b804b00d6 0x32cc01d4043800a 0x1be46e14129800a) (w 0x204410e81211182 0x1fc415581688243 0x1b1c42f87931bba 0x7409088110b8a)) (q (w 0x1ac0948811043a 0x2f3a00ec0050076 0xfdc155809b0bde 0x25346e141218d8e) (w 0xaac287815a8253 0x1dc00286c70242 0x18dc07c8129118e 0x20ec2ea885508ce))) (q (q (w 0x1401d88ff01aa 0x9e41e181d480ef 0xaac463409b8136 0x259c3fb809b1512) (w 0x1dc10d821911b2 0x20dc41d85d510aa 0xec00e80d511fe 0x17c00ec043000a)) (q (w 0xda00ec01d0ed6 0xda03bc0051966 0x2f82090c0050262 0x444065860107aa) (w 0x275c60581571bf2 0x213c09088c10d22 0x1dc47d85c5101e 0x276c111839d003e)))))))) (q (q (q (q (q (q (w 0x1401b806b0162 0x7401b804b00be 0x1fa00ec0050086 0xec580401f8116) (w 0x9ac12d4043800a 0x232c0d98f488097 0x12e07c894f0096 0x66c35d86531689)) (q (w 0x6cc2fc405f8aea 0xe441cc83a700be 0x262c31c80c30096 0x232400088bb0d8e) (w 0x1514297812c8097 0x1b4c22880190a7a 0x5d400080c30ee6 0x15d405388c31192))) (q (q (w 0x50c67885850af6 0x233402580c101e2 0x202a00cc47f1d2a 0x11fc34f86c7031e) (w 0x12e14080b3014e 0x17e40c80b111b5 0xfac1f38ebb05dd 0x217c77287330f26)) (q (w 0x40c21a8f4880ef 0x366c03b879306ce 0x402f885f10d2 0x12c03bcb990516) (w 0x1fe05982508097 0x12c40e80770162 0x2ec404404b8b8a 0x11fc02588c300ef)))) (q (q (q (w 0x10c2e28019014e 0x7c3f54019803a 0x1b1c40581d70416 0x2c446f401f840a) (w 0x7c34f404b903a 0x2c445d401f8166 0x7c42d808b9012 0x88c11085c50096)) (q (w 0x740028019043a 0x2c40e40198086 0x740de8018803f 0x204c05888d48033) (w 0x6634580188183 0x694363868b1079 0x6f441440c38e5a 0x30e41580c30197))) (q (q (w 0x40e0618eb11051 0x1b64031826b0525 0x1e240a180bd1236 0x18e2e286391772) (w 0x11445f7802902a5 0x13f403180ef0c7e 0x20e441685c5155e 0x9dc31c80c3064a)) (q (w 0xa608180a71066 0x1d5c37e899b0369 0xe7c13b8c370ea6 0x20b406181030052) (w 0x2c41940299072 0x1ff40028835014e 0x7401480c38d16 0xa600c8005106a))))) (q (q (q (q (w 0x29400182831bfd 0x51439680b3011e 0x1f7406580b10ffa 0xe05887fd044e) (w 0xa40018ae10185 0x740028019106a 0x29cc4b481a48007 0x51437c893b0d16)) (q (w 0x118431f89928033 0x242404d86391d9a 0x2364053882f12d2 0x215402c87f70d16) (w 0x3b8c0c182050432 0x3e40a280191b86 0x1a2c710882e8033 0x6646c8019118e))) (q (q (w 0x2c0c09c81430179 0x23b44178075064a 0xe744ab88c71232 0x35448880f90032) (w 0x1a9c1394029800a 0x255c46386910052 0x3e400c8405049a 0x38406a8911106e)) (q (w 0xe002801d0006 0x10c0538b6101b1 0x1a2c00185f3105e 0x7601b88148033) (w 0xa636286910511 0x10e36280af0d3d 0x10c5b08b991f79 0x1a2c00285f3105e)))) (q (q (q (w 0x20ba00cc0190006 0x6434585f31a42 0x1a447c640038006 0xee01d89168033) (w 0xac441d85d51381 0x20bc4b483c50b5e 0x261202cc03b1966 0xac4102824715aa)) (q (w 0x17141e285af0d8e 0xec02c88ff120a 0x14001803b1a4a 0x3dd42cd8d8c80b3) (w 0x37743fd808f014a 0x2e5442c87930462 0x23342e28145090e 0x25a436386770096))) (q (q (w 0x23e13b81a503ee 0x114473780110b2d 0x37743f580830023 0x121c5ca88490f26) (w 0x171446f8abf028a 0x26e33b89fc8107 0x1e84041880b03ee 0x236446f88bb0b5e)) (q (w 0x1640598277011e 0x20e002803b0006 0xb3c47d8277092d 0x184428813f0422) (w 0x242446a80c10d8e 0x29c0018083121e 0x20ba030c0050076 0x283406b40838ae6)))))) (q (q (q (w 0x29600185af011f 0x294417872d0801 0x1401d806100b2 0x1b1c4c88a3c814b) (w 0x2c4052804b0b5e 0x12e02c847f0006 0x16bc030808f00b1 0x12e025800311be)) (q (w 0x1343c98ddd049d 0x1cb42e28fbd10be 0x242446a80c10d8e 0xc030804b121e) (w 0x12e002803b014e 0x5cc427813305b9 0x3b5c3f8809f149e 0x23042e28229036e))) (w 0x32cc48088e11d62 0x9b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,1278005),(2,1761333),(3,139103321989175),(4,609136623999638260204197675048),(5,14295834777),(6,118209782112297),(7,100609676443681),(8,9335011880181339136135),(9,1139534415213011093),(10,139103322169545),(11,968387730009636996),(12,17181515959),(13,4362330129),(14,14362001432),(15,1135024217575620632),(16,3578997139463481761797),(18,824246153117728854),(19,1013416031782412340),(20,139103321907240),(21,138548733771828),(22,103366375022644),(23,70124560519167615516966952),(24,106114818875444),(25,70125519857959035557027892),(26,968391030155026484),(27,14362550358),(29,14362312790),(30,7564070381167729320071),(31,31435650370187261385113608),(32,1860087258397990985),(33,16980385832),(34,12953264180),(35,53332488224799),(37,123153624334389),(38,2821379144014842779286259843776048940114575385),(39,117110270533684),(40,84122438541352),(41,468418344866095112),(42,26297088384462990667489288),(43,100615246479400),(45,144295343342228364847142642719826139815945),(46,10330568516987066195975),(47,7181172760),(49,17614238553303206038001818550547980308),(50,77682819070744941636558900),(53,900805693891338268),(54,29319919505393919000387601),(56,7768425350806505642397481509838873),(57,950343643813781641),(58,76472823056181831385227304),(59,959366781020323864),(60,7933059305835971665961),(61,100615582834820),(62,110510113611816),(63,1135030264890130472),(64,860240861450600480),(65,138551887888471),(66,1067480666646577192),(67,117108256440360),(68,436900845264011281),(69,100059853537304),(70,118210923012243),(72,3578997143312242384904),(73,968380034971336758),(74,93393430666822635571552297),(75,1657381842846228521),(76,12987070831176158781465),(77,1139546509706240153),(78,12483674284),(80,106114751782952),(81,116558500888630),(83,8322211925),(84,869295344537747508),(85,1013432526336352469),(86,1616849446669754441),(87,1908776),(88,1581209),(89,15638011944),(90,2109586025737003400016413822623769),(91,954873078675595348),(92,1139516821348810804),(93,959366786456289334),(95,716156463324733575),(96,116553870213144),(98,141300130095201),(99,8265096195010676318292),(100,69122371057127326215199044197729771545),(102,12986944728737727979552),(103,67405289081771194986889352),(104,7859002109165579575348),(105,100617059360808),(106,123159664394264),(107,8117526769662610022441),(108,1139534415010627648),(109,626472017376453753539619110952),(110,211027135900989943118299341258489932218928410822696988),(111,1657434621216620641),(112,123159664861280),(113,9076766458802043297844),(114,123709756727496),(115,1013419877589385268),(116,13422428227),(117,1044926384022028328),(118,548888),(120,3468379716619109343251),(121,14094645594981558198280),(123,14942159953224739758086),(126,257519336601517054287587475464),(128,743181909715222674),(130,8302021239695863947414),(131,391848904930615321),(132,25388475337673277540712452),(133,53332488495135),(135,262470492037476332793661702193),(137,100616522227752),(138,373889325706566921832274010120),(139,968391031362994228),(140,968380035038740532),(141,86321931657268),(143,1044931881714614312),(145,117108257234996),(146,792724804889280552),(147,5608247083309310836769),(149,117107988668468),(154,95668719894569),(157,24763703351),(160,53331616145440),(166,123155570679881),(167,5903674260050582601768),(168,1013398437380734992),(170,7464233770477266452524478480351273),(173,1008923977698115600),(177,67706560945655461943189529),(183,1013428127953821748),(184,7895918115861831000198),(185,307041169856054295601378197526),(187,51681409032233),(189,106113409269812),(190,1107991623487373364),(191,563003285573992477),(192,1044931881580167208),(196,140751716122696),(197,74356870965618727242055812),(198,712789),(200,11073388584),(202,1657381843987079185),(207,968374535332282392),(208,8539151960962760566000599467106329),(209,436899747228524569),(211,1761320),(212,968391031631585332),(214,135250131353624),(215,31434469634434311320240136),(216,57733181580107307199561768),(220,9297870665461944557601),(223,103366374359080),(226,123709689569425),(227,2015272),(228,10330505473188882989061),(230,1135023664799686749),(231,67707225244619846342483976),(232,968374536339898420),(233,435579043897361967706576557386363562172445),(234,106115691282591),(235,1139528367697559616),(236,96720817640487003382743081),(237,711654513232584737),(238,103366039732276),(239,7822239228153448603702),(240,22065294563949980898557977),(241,1945612220138905632),(242,1107985568723550248),(243,864777999537676313),(244,13423403151),(245,117111142899764),(249,15571099841),(250,9076766475296462413959),(251,16510427176),(252,819741997962592297),(253,7932969247040047595572),(254,1135024217777578132),(255,138552760934452),(256,67103315989388004120846486),(257,1153027619291390109),(261,864778000343506977),(262,139103322202327),(274,106115557081140),(279,819690320177823768),(283,9076766462650870865972),(289,1499176),(290,9335160489072229793844),(292,968361341193601156),(293,7932924197842452906032),(294,1008892088639037473),(300,436896996973273129),(303,7932807100958975205428),(304,1013428126947205273),(305,47832447131679),(306,1008893187613794337),(310,7933059328377571426441),(312,109961364185112),(314,40136872542246),(315,13490380840),(316,1153027620096696465),(317,7822320292946741272648),(318,9445602264933461123217),(319,11074052148),(322,57178295967775),(324,17181884456),(326,9445746381770133438623),(327,4612122911576070422557),(328,3578997148809330630676),(331,3579091728801162666016),(332,139100905914420),(334,29319845655344686706098184),(335,113809252466820),(337,105015642783903),(338,64684541936372975169208372),(342,1153060607928680605),(343,67102135271649454511538321),(344,9445872497404247769248),(346,117108995416116),(347,10920940888539839799313),(348,106115691372596),(349,12819341489),(351,9076694401208206639236),(352,557140121105158536195325821085),(353,869299742114480180),(354,1153027618150424628),(356,1139534415145738326),(357,8560248631284561641524),(358,2109610781212689651809977171755033),(359,3579060203601556398102),(360,123709353599129),(361,9335160505017161736342),(362,16913277052),(363,328798510617272345),(367,436889299720675345),(369,720662262310944808),(377,106115557187636),(378,436884902009823257),(390,139101174472756),(406,31435650401713006385037329),(413,202317387661353),(415,12282388532),(416,12550823988),(417,12013690932),(420,27717329000),(426,103365100077108),(428,139100905775156),(434,64685353205765261402497049),(436,117661972275286),(444,2892073),(445,9076811512392852275335),(448,1878034033922203674),(451,4503234731599910820776388678795406),(453,53332622893123),(454,122060220833942),(468,140751783796788),(469,990909030104014900),(478,106115556941876),(483,100616925061172),(484,9076622330418150146100),(492,1108007568553533587),(508,138552828133500),(519,391853304117927953),(522,1761481),(524,104465886789684),(537,262470492295739760873408970758),(542,9798992004),(545,609136926009709714779413880982),(548,812186592599899355134134648836),(549,17181630665),(553,117108525670534),(561,138552828133461),(572,29319845686869884097708052),(576,123159530176599),(583,9076847541189870796937),(584,1108003719927685270),(597,35738289143856),(602,100616321007668),(607,123709756711113),(610,139104731340993),(624,1612398074985373737),(625,3578997151558109806617),(627,468422195304538160),(628,47833118335007),(632,1153060604707446836),(652,123709689569481),(679,9076662876008936013876),(683,1004420928699408543),(684,122060220711062),(689,14942245541958624911366),(692,1107986125392363572),(693,15089999660526313381934),(694,16980123700),(695,118209782145156),(696,1044959371853865012),(697,1135017065582436439),(712,22065294554935084257058836),(714,22064409012133757058187281),(715,14631420108),(717,121510330744989),(723,9445746396616157536401),(730,53331682910233),(750,117108525670452),(756,27716673609),(757,123314344747336099095494722),(759,900803498021822473),(760,180757986115227590320183255062),(768,104465886683271),(772,959372835784204340),(777,100615582687284),(792,436893148011298847),(804,4575283464424686731308),(812,1639378441399271468),(816,97866468073524),(850,1135034664614502596),(852,716156463324733492),(864,40878122108417200351131589983590416409),(872,1135034664480145591),(873,1787965337157812228),(875,138546787024920),(876,1823994134176776196),(881,391851654179528726),(889,116560514154520),(890,1139527817807241268),(893,124807187562548),(896,3514649),(897,3547417),(899,1396163717603188761),(900,3350811),(905,968380035039117471),(906,13577272065942689947689),(911,3547433),(912,3481897),(916,262470492258846274375257702404),(918,436896996302069785),(919,1819512527466643500),(920,1842030525603495980),(927,118211795386501),(931,14942340130748496445506),(932,1585320401255530525),(934,1012754948353597334298070089753),(940,3547457),(941,3252549),(943,968361341596360756),(947,716156463525953590),(953,14610298737421724516418),(955,954846144130785364),(956,7932964730244871258176),(959,391853304118173721),(962,2097353),(963,3514711),(976,990909029500035206),(977,30239321538582),(988,3481969),(989,9445746393866908729503),(994,4612122915421945012246),(997,21542477879),(998,3137905),(1008,27716812838),(1020,1107989974220161063),(1047,16912449632),(1053,6308945993),(1055,1139534415213011092),(1071,3383390),(1077,138554371571901),(1080,4990005140187646527233892479664153),(1082,1139534415682330781),(1083,5903647235698736742416),(1087,959367336481202321),(1091,1139516820878950452),(1092,53330676416543),(1094,1139516820879081524),(1098,1441187618577653777),(1106,103366375145524),(1108,959372834509135924),(1109,968380035038961716),(1115,138551350698048),(1118,869298640253255708),(1125,15089828501747556081668),(1137,55012655588433900626952217),(1146,77379074744064431091859472),(1147,104465886666804),(1148,77378632022200064992854032),(1165,122105418914195276265070624),(1170,138552895078497),(1171,1900755),(1173,97867072053300),(1176,35737349390367),(1181,3383607),(1182,2029313002488157380616),(1184,210013230915615),(1192,262470492037476332793527459884),(1194,139103322153108),(1196,3383679),(1197,693320777689943685545651806216),(1202,11806479192864413949977),(1204,141295566454848),(1206,1013397337601654920),(1212,959367336950997044),(1218,53332622835744),(1223,13023838211936606199833),(1224,128103305773080),(1227,720660062750679092),(1235,35736879620121),(1241,391848904930623519),(1242,35738289045536),(1243,135802303840308),(1245,689132662241525788),(1252,468412848314703913),(1257,24764022822),(1259,1900727),(1264,2097367),(1265,292766964819140633),(1270,76470498649366287536783390),(1271,1900759),(1274,1139538263839088692),(1278,1139527817807241369),(1279,9113736524087724113972),(1280,1044947826982305928),(1287,423374103261872160),(1288,1139500876215558196),(1289,138553499058359),(1297,3383655),(1305,139102516387892),(1309,76170591758968490734878868),(1312,127557644099636),(1320,7932964725840985636894),(1323,8597142120530619564084),(1331,3449161),(1333,257520848017045989606123896840),(1338,702645111263600673),(1342,163284456702000),(1347,103364026220596),(1348,391853303446970393),(1349,117109934825524),(1354,9335047902374241239068),(1358,1585320401322975264),(1367,3837359668177857282080),(1368,57178295943190),(1369,117658348167263),(1371,1139528367697231896),(1373,12101455965657785245721),(1375,139102516387987),(1376,9335052420825128099997),(1377,105562780344361),(1378,29319845655349634978226196),(1382,139104731594945),(1383,257515709381291294091886379016),(1389,29319845686869884097691656),(1391,2398324448454548594696),(1392,864776896871931929),(1393,22064667280066536146149396),(1394,18740379517029239962648584),(1395,732920956632160204818661842982),(1396,436879402975092761),(1413,819741999438700567),(1416,10330505466592283009046),(1419,8215069155850157857294708054753286),(1437,1108007568553975958),(1443,53332622934096),(1449,210012559908895),(1452,10920801280799883444249),(1453,37782953658532082238308398),(1455,6715317487940734992405),(1456,16980386005),(1465,15101255873),(1472,2015433),(1476,1153027619224346784),(1479,309517049565613613484863782953),(1482,227055661408278),(1484,4362526761),(1492,109964048539712),(1496,87971199107205),(1522,3874253156324269867040),(1523,1107986125593821247),(1526,47833655066646),(1527,117112082866324),(1528,15101075639),(1533,954848893111279751),(1541,824246703410585748),(1543,9297978754048064987190),(1544,9298059818841827450941),(1554,57178967171113),(1560,15053020599039849799746),(1562,10330361346456203501573),(1563,1441187618913329184),(1564,14905446628856040898589),(1575,725166955476254736),(1581,391857152945471496),(1586,869283249304879120),(1587,1112516665605169316),(1603,99135754491495030974652441),(1609,257506036793989633953746812936),(1611,122060220833927),(1612,8302003220352303620249),(1614,968391031967228052),(1625,6510272585),(1632,1134993975838253151),(1635,14942340134597927993410),(1640,1108005919286091926),(1641,257506036793998641153001570312),(1643,3578997148810740047904),(1653,292764215100571670),(1654,1108009218089869462),(1656,53332622934048),(1657,138553499246784),(1662,16980558017),(1685,1153027620095795233),(1703,3837359667078345654304),(1706,87971199090823),(1709,968361891486441620),(1717,824256600089026713),(1724,6979829798),(1730,16980304065),(1732,120960709206212),(1736,227054990180374),(1737,16980386007),(1745,9076622340864114483239),(1749,1540278906014588953),(1750,8782540869556344792471200375939080),(1755,240188780329932554224498057238),(1762,122060220457095),(1767,12101424440460393652249),(1769,436896996973273110),(1772,999917328065290393),(1774,1585320401456799761),(1775,990909029500035205),(1804,911161349451776071113921626178),(1809,3210048756535586398216),(1810,122060220211335),(1815,25636331607),(1819,138550679609398),(1822,84628017435291377369079833),(1826,9298059812248247607377),(1827,436884902009634847),(1829,3837359668177387634736),(1831,210013231177790),(1840,8264965591174996852832),(1842,1010196854899879905402200621122),(1847,139102919499972),(1853,9076667379610442629270),(1868,194070111248457),(1875,11363487112520941248532),(1879,423386198091161625),(1880,436896996973273113),(1884,9297870650066969813079),(1891,14905446628856175190060),(1892,180753754358305062459988410385),(1926,12986944719391476154397),(1927,8264843990133075779605),(1928,5829873772402676318229),(1940,468422195304538120),(1949,9482765992150951239844),(1962,76170886942895869164757156),(1967,135805256892580),(1968,58830852177968),(1973,1585320401322582033),(1977,1441205211435089937),(1980,15089733919008555704326),(1981,292766964819238944),(1985,128105319039030),(1992,1044949476249731207),(2000,58488181990143065298071515038870454276),(2010,74356870952117272933744774),(2012,292766964819165206),(2014,1139528367697477686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613905 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x213c06d813302e5 0x1345f283d507ca 0x23042e28229036e 0x32cc48088e11d62) (w 0x32cc4608691015e 0x1d40b1404d9d62 0xc025804d11fe 0xec04180050076)) (q (w 0x6dc0b9404d800a 0x1c0c02d8b1680b3 0x1e7c1cd83931236 0x16e1148ddd0112) (w 0x1fa4008c03d0021 0x232402c813900b6 0xe40008eb10b8a 0x2c2c02c403d8452))) (q (q (w 0x8a4758803d1192 0x16bc3d082770002 0x16e28a8596807b 0x11843fb849b1402) (w 0x1e1c3a78dab112a 0x16ec3a1893b1582 0x13a4757870710aa 0x1e8403e803d118e)) (q (w 0x2cc002803b0b5e 0x1a04352403d84ee 0x1f4228849d0a7a 0x3e42030c0b30f42) (w 0x3bc229847909fa 0x15d42d6845103fa 0x2334114814500c2 0x2cc13b803d105e)))) (q (q (q (w 0x1401d804b009a 0x1f345a9403d8006 0x18d4427815b032a 0x66434e822d0482) (w 0x4744fe80510cee 0xc01d8811157e 0x12c002803d01aa 0x142c74c85fc809b)) (q (w 0x202404d81e480a3 0x1d649389fc80c3 0x1d647b980110fb5 0xf843ff8e4f0fb2) (w 0x1e84030807509d2 0x32cc02680b304ee 0x354001803b0b5e 0x460258005007a))) (q (q (w 0x136116814f05c5 0x171c03f80511209 0x4740268859042e 0xf406a8011103a) (w 0x1014002803b0006 0xe6c32440118096 0xf8c1ed8c370676 0x283c3a787b30a12)) (q (w 0xc942e28b95155e 0x38ba01ec6390452 0x3de46d68c310fb2 0x2abc0a1806302f2) (w 0xc9431c85c50452 0xc942e28f610716 0xec01e804d8c72 0x1460258011000a))))) (q (q (q (q (w 0x1122030cddf01ad 0x1d8c3b981c90eb6 0x36442e785070df2 0x18e441d84e718b6) (w 0x23b4031c06f08ce 0x18447f40759232 0xc94053807500ff 0x20bc2d780050076)) (q (w 0x17a43d9815480eb 0x16ec2e782af05b6 0xc9441d84e7039e 0x1bc23f863911da) (w 0x4fc463885500fe 0x16bc03a8133028a 0xec0018051105e 0x1460258011000a))) (q (q (w 0x47403ac22d1815 0x18440888c1109e 0xc9400280d51112 0x4400185af1732) (w 0x2722030c0510096 0x42436c8ea71d8e 0x1540a3809500ce 0x18e407683250296)) (q (w 0x18202ac50b08ce 0x14406a803b1966 0x1d442c4061800a 0x21fc3fd822b059e) (w 0x119c08e86e3119a 0x8b475c806c80eb 0x233443f81930ff6 0x6dc03a813300aa)))) (q (q (q (w 0x207408e891f014e 0x15400f890480ab 0x4402880d500c2 0x12c002803b0006) (w 0x242c02c80028023 0x1401d80a711ca 0x90c7de401f8452 0x243c025801f028a)) (q (w 0xec05380111212 0x242401e801f800a 0xec05380110096 0x12c00f804d000a) (w 0xec05380111212 0x374c051401f800a 0xf6002803b014e 0x524428822d05c5))) (q (q (w 0x28c001803d0266 0xec053890f156e 0x2adc0518b99000a 0x444878909003e) (w 0x12c002803b014e 0x184444a81508023 0x13a449d85bb0e9e 0xb5200fc7071d5e)) (q (w 0x12e008803d96c2 0x23ec014877f1185 0x7c461402981b2 0xa405986970d22) (w 0x36436280030b52 0x29c025801105aa 0x214200fc0050076 0x4cc2dd87f3055e)))))) (q (q (q (q (q (w 0x18c41d840f1c46 0x119c19288e51216 0x3ef415682c700de 0x1b1400188fb1512) (w 0x12c00882d501b2 0x7c002803b014e 0x2e6400c8fbc8007 0x12c06c801f0006)) (q (w 0x1b14002803b014e 0x10a001c01105aa 0x36455b80a31732 0x4416a8003007a) (w 0x1a2c002803b014e 0x204405888d28007 0x235c5f888c4800b 0x13f407480b48023))) (q (q (w 0x6641d85bb0c1e 0x7e42480b10ffd 0xa60588bf11011 0x7201ec1610879) (w 0x75413e4043831a 0x12e13c83b30786 0x243a026c2c911ad 0x13448b405181b2)) (q (w 0x19a4280810e809b 0x3343a340558cce 0x1667868749198e 0x162030c37b0879) (w 0xd1c73d40598446 0x2422031c69302ca 0x146c02d406d80a2 0x1d62c18e6480b7)))) (q (q (q (w 0x3264712810d053d 0xb044b681931762 0x9840ac81050bc2 0x16461c81d280ff) (w 0x20e09d871480b3 0x22631c88311052 0xc4f0868f00c9 0x21a032c0030056)) (q (w 0xc02740878006 0x13c65980ba809f 0x21e01b808704b2 0x48c043895501c1) (w 0x25540a640878006 0x19401b808711a6 0x48c022802b0016 0x141c32c400b8006))) (q (q (w 0xde050809c8057 0x3622032c0031465 0x155c067859709b2 0x33441c6826d0922) (w 0x391418988590266 0xb3456f8ae509fa 0x2414037863b0d82 0x1a3c0e3828b0a56)) (q (w 0x20bc005881d0452 0x1b34225408787c2 0x237c16a8087011f 0x18fc0fa8498810f) (w 0x1a3c228811708ee 0x177452b40958006 0x21c410e883d117a 0x2c40e852b13de))))) (q (q (q (q (w 0x254482863b105e 0x26e001868f038e 0xd404ec00d0315 0x21c4668035867e) (w 0xc34781c70136 0x26e095873e810f 0x202204fc3e119ad 0x222404f87ff0496)) (q (w 0x296001832514ea 0x205c009c013107d 0x25437a8811014a 0x21c295800b1016) (w 0x162052c003034e 0x78c07987491e1a 0x256439087570f3e 0x1be437f87010e06))) (q (q (w 0x4cc67540598c76 0x213c12582d31182 0x1a3c46983251112 0x2b844388003012a) (w 0x18e429586f50d1e 0xd446340b58006 0x9340378325035e 0x2d400988ff11b2)) (q (w 0x1a3c04a86f50c72 0x21c295800b014a 0x462009c003034e 0xd6001888d04fe) (w 0x4e0438d850025 0x4c01d81ff0ae5 0x2042043c003105e 0x35465981ad18ce)))) (q (q (q (w 0xc0c880af16c2 0x26444eb8076814b 0x1de2e28cb302ee 0x29403b856d1015) (w 0x2d8406a800b0076 0x1de0018013010e 0x6442288f5f03ed 0x22052c003015e)) (q (w 0x15c15282990612 0x644348833f037e 0x27d205ac003015e 0x3ac40d188d30aea) (w 0xc47f88311182 0x1dfc4b4869e8177 0x2d405d8cb3118e 0x2bc5198a41014a))) (q (q (w 0x4c01d80770016 0x2e001808716c2 0x16c10e832d0fd1 0x19473784fd1052) (w 0x230422882cb0c72 0x1cb42e289d70006 0x30d402e8fa0814b 0x1be43c9821d01e2)) (q (w 0x2404519885f00d6 0x1714052863f11c2 0x1a4669405d8006 0xa2c3fb8219064e) (w 0x20dc463805b028a 0xb2c03289d71cde 0x23fc31c84510c7e 0x16e0018b6100ba))))))) (q (q (q (q (q (q (w 0x398420c83fb0489 0x2154348833f1516 0x20ec54485d5118e 0x1dc005805b1966) (w 0x21c5b080130076 0x26dc566400b8006 0xa92009c003061a 0xc3444382b9005a)) (q (w 0x1bec311405b8006 0x196001809a80bb 0x2aa034c0030569 0x1802035cb3b19da) (w 0x44c08f80eb0576 0x2a2c0b6843c80ef 0x20ac01881fb00c6 0x18e001833f106a))) (q (q (w 0xe5c38480dd0ad5 0x391c2c1857900ea 0x21e2e683e50216 0x204434d80e70d99) (w 0x1a3c001800b0d4e 0x9247da409b812a 0xfb400f807980f2 0x18ec347852b1af2)) (q (w 0x194117828b000a 0x29600181a7012a 0x1b3205acc251011 0x1a6c04681a900c2) (w 0x2c353863b016a 0x254347852b00ca 0x294202809b034e 0x166a030c01d0006)))) (q (q (q (w 0x14ac1d5875f002e 0x30447bd40178006 0x8a4574884f002e 0x26e35388ff0516) (w 0x26e04d863b1849 0x6dc00b8087108d 0x28ea043c8c90002 0x61c09980ef19a2)) (q (w 0x391c02c88471622 0x1bc0438c0f1052 0x230446381270282 0x4353809b1192) (w 0x254347852b02ea 0xc0058065034e 0x3ee40f08c1080b3 0x7e2043c6a707c2))) (q (q (w 0xf640ed8087181e 0x2ac0998c97087a 0x164072816f00d6 0x1a3c0ba800b0d4e) (w 0xc03281a7012a 0x188c22b886a80b3 0x71c4db86751ebe 0x2c3538191015e)) (q (w 0x26e5cc80878006 0x1660308059118a 0x26dc20f82f3005d 0x10f4001869d0d3e) (w 0x2bc03488d71482 0xbe0018191034e 0x23fc5748079109d 0x14ac4698b730516))))) (q (q (q (q (w 0x327445440a58d1e 0x14ac2ee80171092 0x87443840178006 0x2ba400b8079103e) (w 0x29431c868f0a56 0x296145809500ca 0x35e41f6807910a9 0x1a3c295828b014a)) (q (w 0x1e604a863900ca 0xa2c42483ed1af1 0x1e45b9806b0ef2 0x18431c80650d1e) (w 0x20a2035c059005e 0x21c42da821d002e 0x230445d80930a16 0x254032863900d6))) (q (q (w 0xbc030852b0d1e 0x3dc56d401780b2 0xef403a8835043a 0x8ec212872f0e62) (w 0x11942358313063e 0xb7c27180910fea 0x23f403789130a16 0x214c1f583e707aa)) (q (w 0xa2c31c8d7907da 0x29f415b40658006 0x10b43fa83130a1e 0x2444365823f058a) (w 0xf541f6885300ca 0x1a9c0ff88fd1af2 0xc31c828b0016 0xbc00b88c511ae)))) (q (q (q (w 0x5e000806100b2 0x18fc16584bf0a31 0x2a017c00308a2 0x20241d48405018a) (w 0x1d9a02cc0030136 0x8e40c9819901a2 0x3541688c0f03f2 0x1a9c404812300b2)) (q (w 0x21c00b85470016 0x2fba02cc0030136 0xa3c34088290bba 0x114416584fd0d4a) (w 0x2c35388c11f06 0xc043809b064a 0x2b3c465807480c3 0x142c01f8a6b0042))) (q (q (w 0xc9403784670522 0x2c03082290c72 0x232404380170002 0x62010c09b00b2) (w 0x1c0c71e88470466 0x151421f8abb0eda 0x259441485dd0b46 0xbc46081a10ea6)) (q (w 0xc9431c8021118e 0x14d4043809b00b2 0xc00b80010016 0xa9c01184848033) (w 0x863b1871b00ce 0x2c35381ff0009 0x5c65980238006 0x21c00b872d0032)))))) (q (q (q (q (q (w 0x2c35381fe807f 0x1aa456140598006 0x48c1318b8f003e 0x119c02f800b1016) (w 0xa32030c0030046 0x2e3c018801f0626 0x1b2c34d867904c6 0x8c233808700c2)) (q (w 0x4005805f01aa 0x2362011c0030a8e 0x1e8a02fc8d3005e 0x5c01181450516) (w 0x8e00c803f010e 0x5c02c8cb31181 0x238c146403f8046 0x17540188847058a))) (q (q (w 0x230434d883b0cf2 0xfc463802f0d96 0x64011822f1176 0x10f200bc003002e) (w 0x6440df806900ee 0x66001833f1516 0x90a011c02510a5 0x2a2c348801d013a)) (q (w 0x62017c003067e 0x27447e4019815e 0xfe001833f0d22 0xc19f86910139) (w 0x2c3538a1280c3 0x19620280170be6 0x19e2a782670229 0x9410e8ab31b6d)))) (q (q (q (w 0x18240be80630266 0x1a4403088d70a16 0x6402c803f005e 0x19400b833f1516) (w 0x177403340258006 0xbe001869112f2 0x1824418821d02fd 0x164005800511a6)) (q (w 0x940328cb30006 0x8c20c4025802e 0x3c4da83d507ca 0x244400883250006) (w 0x64030802506be 0xc00b833f1516 0x23dc01e84188023 0x41c1ea884f0047))) (q (q (w 0xc0078811136a 0xf5401187fe807b 0xc00789b51366 0xfe19281068047) (w 0x207c0d0875312c9 0x2f9a031c3251096 0x1d5c5ac81d90506 0x256c37f87010e42)) (q (w 0x1bc017803f00c6 0x1a4429a803d0046 0xc9400784050c72 0x16419f8a8b0022) (w 0x5c00c800b009e 0xa4405400b8006 0x368c010402381aa 0x12ec0f58729087a))))) (q (q (q (q (w 0x212455d8c87087e 0x1042ea85cf0ec6 0x119c037883b1e52 0x14d402f88cf11b6) (w 0x8c00886390d22 0x2a2c00c80610016 0xd7c0278025067e 0x2152005c003002e)) (q (w 0x23fc730883b0baa 0x1a440058bf102fa 0xcfc545801100b2 0x2e0018017004a) (w 0x3862008c6890dad 0x5e42f85c90bea 0x604173808500b9 0x1dca00cc0030322))) (q (q (w 0xda010c5eb0e9a 0x1f41a081810032 0x6441de817b03ba 0x18c200cc0030166) (w 0x265c21e40238422 0xc08d82411aaa 0x634679801c804b 0xbe01983548053)) (q (w 0xce05381a70075 0xde005841506c9 0x5dc0c88f3b136d 0x1a7401d86750b8a) (w 0xc31f869f082a 0x241c04f81a6807b 0x23ec01fc00b1966 0x2a1a01ec00b007a)))) (q (q (q (w 0x1fcc4288359017e 0x8ac10b88331376 0x30436b803d0446 0xf6001800b1026) (w 0x2c01f86cd0311 0x2c06084050be6 0x7201ec03d0d4e 0x21dc12f847f016e)) (q (w 0x85c41989bb0fe6 0xf410282230456 0xc00580c11026 0xc005802e807b) (w 0x29c0d3801c805f 0x46c1168100807f 0xc943e58410809f 0xfe01e83e1007e))) (q (q (w 0x13e001804f1421 0xa620285f30051 0xa202cc6cd0f09 0xf401f80298d4e) (w 0x29c20a801c807f 0x1a9c047804280bb 0x101401e85f300ba 0x82c12f826480bb)) (q (w 0x17e00184050be6 0x23402f804f0111 0xba02fc223034e 0xbe0018191015e) (w 0x204453a83590106 0x29c00e805f04e2 0x17401f803d0dae 0x1014492403f8006)))))))) (q (q (q (q (q (q (q (w 0xf4014803e80bb 0x10540eb80588053 0xfe00180450016 0x27fc34c81d70d99) (w 0x2c0c880af034e 0xa42f9803f008a 0x13842ac40618006 0x2d1c3c985bb1446)) (q (w 0x13c41585810bfe 0x1b34318801f02b2 0x13e00180450be6 0x13a031c073091d) (w 0x1145d489e1011a 0x17cc01f80050a16 0xf403080430006 0x46c080404f8052))) (q (q (w 0x65a030c0031422 0x8840ac87eb00c6 0x814022882b0416 0x85400f40638006) (w 0x46c0128d5b0fd6 0x1a3c4f7808d00c6 0x7e0018205008a 0x17cc01f804f0086)) (q (w 0x1b5a012c029007a 0xc347880b19fa 0xa401280430d12 0x3ef402c4025807a) (w 0x10142f9800b082a 0xa60018025045e 0x17340ef89ed00c1 0x142c00582971a9e)))) (q (q (q (w 0xa404688c10c6e 0x8bc40481a7064a 0x230c0088003004a 0x4600180250016) (w 0x8bc008805f00b9 0xc01480251012 0x44659801c8023 0x4601280291182)) (q (w 0x967b58379056d 0xea014c0370021 0xa475880378d12 0xea014c011082a) (w 0xbd4008403d814e 0x2e64014802f0722 0xf6344803c8053 0xa4461803f882a))) (q (q (w 0x10fc4c740438016 0x77c022c629153a 0x8a41ac86af1052 0xa446088c30022) (w 0x6444ff8699005e 0xc057800b0086 0xa400588c31c6e 0x14dc5338dce809f)) (q (w 0x8a438a8d4f0f6e 0x18dc285800b1186 0x440278291064a 0xa601480431182) (w 0x241c41981cd0345 0x64400984150032 0x10e001800b015e 0x26408f83490f25))))) (q (q (q (q (w 0xef411288330142 0x10c47d802f0c6e 0x6440578013121e 0x241a021c0030016) (w 0x10c00584150e5a 0xb7c01188f4809f 0x13c47d850b0d8e 0x166001800b0086)) (q (w 0x20cc10e80f70539 0x1cbc39883bd00ea 0xf541f3823b084a 0xc7c428846508d6) (w 0x138c6bc87f30626 0x242c16f809115d2 0x1bc28580530516 0x16448780030c72))) (q (q (w 0x2354021804f11f6 0xfe01f80438016 0x13e00880010052 0xc1de83590d99) (w 0x1604357804480b3 0x2b8441586cd11a6 0x1e4a022c5f300b2 0x87431b8a9d0fc2)) (q (w 0x1a2400188bd120a 0x107c0e6811f0506 0x17cc02c80450026 0x27fc144802f0086) (w 0xc00580af0322 0x440008029009e 0x1bfc3dc8016808b 0x8200bc6390df2)))) (q (q (q (w 0x2612010c57d0aee 0x8601085c90a06 0x13e10880711281 0x15dc2be89511af1) (w 0x10cc09b8ab080b3 0x6741c0405d81fa 0x1d2c3978705075a 0x3fc07a85630da6)) (q (w 0x3245a385bf00ba 0x1194235831f00b2 0x138c01180530122 0x236c469850b00de) (w 0xac2011c0030516 0xef43638021040a 0x162010c0030aea 0x138c0488465063e))) (q (q (w 0x18e4010890500de 0x274c06f40218516 0x15f400b802080a7 0x18e414580530aee) (w 0x241436388f8802f 0xb0c42c40218006 0x10bc21280ef0d8e 0x11942df831300ba)) (q (w 0x1bc2718b470122 0x9463280210a16 0xef40bd8039002e 0x14c02781b70046) (w 0x10c01f86390516 0x5e02186890006 0x2e410184f103a9 0x8e00182310d8e)))))) (q (q (q (q (q (w 0x234c07d85811589 0x1f7201ccae11056 0x207c16f86c704f2 0x160413d81cd117a) (w 0x2e202cc0030afe 0x3c44161883d189e 0x16fc02e80ef01f6 0x138c5a3846508d6)) (q (w 0x5d4010850b00de 0x14c0278059004a 0x18e400580170072 0xc1458043007e) (w 0x402280430d12 0x38da00bc0290022 0x230c0c880af0026 0xa400b88bb0016))) (q (q (w 0x16d442340138006 0x1a2428588cd0046 0x230c01e84151182 0x5c01488bb0016) (w 0x1a2470c40218022 0x17242df87990f72 0x3f46788a9d0882 0x20a40ef8b5f043a)) (q (w 0x2304285806f0042 0x5d4000803d082a 0x18e4008800b1186 0x772000c0170026) (w 0xc1aa40118006 0x5e00183428027 0xc32010c003067d 0xc1ac40258006)))) (q (q (q (w 0xe600184188053 0x12d201fc0030791 0xc01640438006 0x1160018224805b) (w 0x15a2027c0030531 0xc33040538006 0x17600186fa80b3 0x229202fc0031119)) (q (w 0xc47b40618006 0x19600183c680c7 0x26da033c0031255 0xc30940698006) (w 0x1c600189fe80d7 0xae2039c0030ae1 0xc2a740758006 0x9e001802680ef))) (q (q (w 0x1b5a03cc00303a1 0xc12f407d8006 0xc600180308107 0xb12042c0031155) (w 0xc1de40878006 0x23e00180a88113 0x642048c0030489 0xc0be40938006)) (q (w 0x3e001800e812b 0x6fa04cc00301c5 0xc02b409b8006 0x276001817a80af) (w 0x69a001c003046d 0x2c446c809f9732 0x23fa052c001102e 0x20da054c001082a))))) (q (q (q (q (w 0xbc1c8802913c6 0x29400080a908fe 0x2cc039812e8053 0x5c017800b0032) (w 0x9402e80130022 0x4049802911b2 0x2e64008c0a502ea 0x1312009c001123a)) (q (w 0x4c46c891d0d1e 0x34ac2f840178002 0x1bc09e83ed127a 0x3c3c2ca87f68033) (w 0x2154011804b106e 0x23fc4b4828b0032 0x4c46c8025002e 0x2c484891d0022))) (q (q (w 0x1a2405281750002 0x46000800b1212 0x244400580010901 0x1f2008c0110002) (w 0x1eea009c0111b26 0x61c5738205038a 0x18b43d587030e3e 0x178443a882b01f6)) (q (w 0xa2c362820d02ea 0x5e00388d300de 0x79c4158a950b4d 0x5c424893d040e) (w 0xa2c31c88d300de 0x20bc00386c5002a 0x2c009809f00da 0x1e00881a70002)))) (q (q (q (w 0x2352009c23300fd 0x1a24003401596e6 0x2c008809f002a 0x1a43628f54800f) (w 0x71c34f86751ebe 0x24c00588fb0166 0x54003803c802b 0x7cc46a40178022)) (q (w 0x2c47d863f1732 0x440038017007a 0x2bc03881c6802f 0x5c23f800b0126) (w 0x1fd407d8ec88033 0x10b404388350626 0xf54365823f004e 0xa146bc88d710a6))) (q (q (w 0x241c00e828b05ae 0x2e64028401d8c7a 0x5c00c801d014e 0x8e0058011000e) (w 0x643448b990181 0x7454480230016 0x1c008800b0032 0x7a41c34007802e)) (q (w 0x303c04187e88023 0xf946c984ab0036 0x22c19288c71012 0x4c0088200802f) (w 0x56411c80e5011a 0x5c42385e104c2 0x105400088c71012 0x24c2008c1a7000e))))))) (q (q (q (q (q (q (w 0x269c45d4013864a 0x1c00088c716e6 0xcea00bc011034e 0x1ee43d780970056) (w 0xb841ca86ff0e62 0x16446498187050e 0x20a45af821b15c6 0x5d446488cd10ea)) (q (w 0x1a24192806f0c7a 0x23040d38b731176 0x4400588c3082a 0x231c00b88470bc2) (w 0x2312000c001000e 0x2c00088c3031a 0x2bc3684001800e 0xdcc3bb81b0800f))) (q (q (w 0x8400580d300a6 0x402b809b0126 0x404d804f0d22 0x420280068023) (w 0x2d6c02a40078022 0x173c1f183db015a 0x9d431987b30ba6 0x119c020883b0506)) (q (w 0x2bc00a80090c6e 0x4448780070d22 0x2c48588e5120e 0x404d80930042) (w 0x1a240198007834e 0x17c0eb4007800e 0x1c04980010016 0x1ddc0474009834e)))) (q (q (q (w 0x11405080d3024a 0x26c049800b11aa 0x1e003800100ae 0x2c0d3800908c5) (w 0x15bc03b4007800e 0x4349802100b2 0x1ac15f8dd88013 0x4600086930042)) (q (w 0x1ffc5fd80650545 0x2fea00ac0010016 0x14c151813500ca 0xfc01c8079002f) (w 0x1a4c003800b02d6 0x181422140198002 0x1ac03d80990022 0x4600086930042))) (q (q (w 0x1c000800f0025 0x2154725884e8027 0x65c6e285bb03da 0xf5409a80150092) (w 0x67c01c807900a6 0x101400483250d26 0x420a80070c72 0xa4442740158026)) (q (w 0x540ba801910aa 0x3bc20a80070026 0x2b8a00ac4050012 0x213c4da83d50ff2) (w 0x4400c80130ffe 0x3bc00a89e113ae 0x105400683250012 0x101400380210d26))))) (q (q (q (q (w 0x1bca004c001001e 0x5c01f400d831a 0x84005803906ee 0x3e0008691000e) (w 0x240058037120d 0x35ac11c84428013 0x46035869d00f6 0x1a442c88b8111f5)) (q (w 0xb41c880070de6 0x16407780671066 0x3c0b38161087a 0x4c428835f0146) (w 0x3e00080210016 0x434880210021 0x240c6800e8023 0x235404289068013))) (q (q (w 0x3e00480010016 0x202c001801f0101 0x2400084150d22 0x234c2e6850b0b6a) (w 0x22da001c009082a 0x235400188d91b26 0xe00488d70016 0x441fd80910d99)) (q (w 0x294400c803913c2 0x1a441af80031092 0x63400488d70002 0xe004800b11aa) (w 0xd410881cd008d 0x241c06088511212 0x18c04e80090016 0x46000800300ea)))) (q (q (q (w 0x3304009c1cd19e1 0xec01a882f0372 0x18c04e80b10016 0x1a24000800300ea) (w 0xda402640118022 0x24005801116e6 0xf400740118006 0x8400180110e26)) (q (w 0x844009400f8002 0x3044288909018e 0x224005805b0012 0x151c058817100c2) (w 0x25403a8063001e 0x1a2400180010d22 0x4058805b07f2 0x2c00785470006))) (q (q (w 0x6145f680048023 0x17bc15387230e02 0x18e45c4820504a6 0x99c0088b810d96) (w 0x2c400481710086 0x4d414180950266 0x1c010869106e6 0x4001807500c6)) (q (w 0x32002c00f0a8e 0x26000800f0016 0x4cc48487c51065 0x140b0843d00ce) (w 0x1d40318691012a 0x2c402d83f90042 0x2c2a380030002 0xfe4344800f0012)))))) (q (q (w 0x3c2a380b100b6 0x2600080030016 0x1400486cb0519 0xdcc09a83030062) (w 0x18c00380210d22 0x800300ea 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h28 h44 h51 h56 h58 h59 h63 h64 h92 h108 h114 h115 h120 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613905 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3920,(R u1 Z16 1),(R u1 Z16 1)⟩,Z775,(R Z1603 u127 127),Z2464⟩,⟨⟨Z179,Z4000,Z179,Z179⟩,Z930,(R Z1839 u44 44),(R u121 Z2942 121)⟩,⟨⟨Z475,Z4108,Z475,Z475⟩,(R u21 Z1143 21),(R u56 Z2017 56),Z3437⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1470 u25 25) u61 61),Z2342,Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3941,(R u1 Z44 1),(R u1 Z44 1)⟩,Z792,Z1648,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z285,Z4029,Z285,Z285⟩,(R Z988 u115 115),(R u37 Z1882 37),(R u121 Z3137 121)⟩,⟨⟨Z500,Z4159,Z500,Z500⟩,(R u56 Z1197 56),(R Z2058 u120 120),Z3512⟩,⟨Z645,Z1514,Z2367,Z3784⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3962,(R u1 Z102 1),(R u1 Z102 1)⟩,Z814,Z1723,(R u124 (R u114 Z2688 114) 124)⟩,⟨⟨Z379,Z4053,Z379,Z379⟩,(R Z1041 u92 92),(R u37 Z1909 37),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨Z520,(R u121 Z1268 121),(R (R Z2167 u108 108) u122 122),Z3577⟩,⟨Z698,Z1540,Z2386,Z3854⟩⟩,⟨⟨⟨Z152,Z3984,Z152,Z152⟩,(R u85 (R u65 Z868 65) 85),Z1765,(R (R (R Z2853 u115 115) u120 120) u127 127)⟩,⟨⟨(R u65 Z437 65),Z4079,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1081 21),(R u37 Z1959 37),Z3335⟩,⟨Z550,(R (R Z1362 u25 25) u28 28),Z2276,Z3645⟩,⟨Z747,(R u63 Z1560 63),Z2415,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3924,(R u65 Z22 65),(R u65 Z22 65)⟩,Z780,(R Z1627 u28 28),Z2477⟩,⟨⟨Z183,Z4013,Z183,Z183⟩,Z944,(R Z1844 u44 44),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z481,Z4115,Z481,Z481⟩,(R u85 Z1166 85),(R u56 Z2025 56),Z3449⟩,⟨Z592,(R u85 Z1488 85),Z2348,Z3724⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3945,(R u65 Z64 65),(R u65 Z64 65)⟩,Z796,(R Z1655 u92 92),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R Z298 u69 69),Z4036,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1014 u28 28),(R u101 Z1891 101),(R (R Z3182 u61 61) u64 64)⟩,⟨Z504,(R u56 Z1202 56),(R Z2063 u120 120),Z3519⟩,⟨Z656,Z1519,Z2371,Z3791⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3966,(R u65 Z117 65),(R u65 Z117 65)⟩,Z818,(R Z1737 u50 50),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z397,Z4059,Z397,Z397⟩,(R u85 Z1061 85),(R u101 Z1932 101),Z3306⟩,⟨Z531,Z1282,Z2188,Z3602⟩,⟨Z706,Z1544,(R u63 Z2390 63),Z3874⟩⟩,⟨⟨⟨Z158,Z3988,Z158,Z158⟩,Z894,Z1774,(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4083,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1105 85),(R Z1983 u55 55),Z3353⟩,⟨Z556,(R (R Z1366 u28 28) u59 59),(R u101 Z2307 101),Z3656⟩,⟨Z754,(R u63 Z1569 63),(R Z2429 u127 127),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3928,(R u65 Z27 65),(R u65 Z27 65)⟩,Z784,(R (R Z1631 u28 28) u64 64),(R Z2484 u108 108)⟩,⟨⟨Z187,Z4019,Z187,Z187⟩,(R u51 Z954 51),Z1860,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z489,Z4124,Z489,Z489⟩,Z1180,(R u56 Z2031 56),Z3467⟩,⟨(R Z613 u108 108),Z1500,Z2355,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3949,(R u65 Z69 65),(R u65 Z69 65)⟩,Z806,Z1659,(R (R (R u51 Z2619 51) u55 55) u59 59)⟩,⟨⟨Z333,Z4040,Z333,Z333⟩,Z1027,(R u101 Z1896 101),Z3200⟩,⟨Z510,Z1219,(R u121 Z2102 121),Z3525⟩,⟨(R Z668 u69 69),Z1529,Z2375,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3970,(R u65 Z127 65),(R u65 Z127 65)⟩,Z822,(R u114 Z1752 114),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z403,Z4066,Z403,Z403⟩,(R u85 Z1066 85),(R u101 Z1936 101),Z3318⟩,⟨Z541,Z1319,(R (R Z2195 u44 44) u59 59),Z3615⟩,⟨Z713,Z1548,(R u63 Z2398 63),Z3882⟩⟩,⟨⟨⟨Z164,Z3992,Z164,Z164⟩,Z920,Z1787,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z460,Z4091,Z460,Z460⟩,(R u85 Z1109 85),(R u101 Z1995 101),Z3412⟩,⟨Z560,(R Z1388 u92 92),(R u101 Z2322 101),Z3663⟩,⟨Z762,Z1580,(R Z2434 u127 127),Z3906⟩⟩⟩,⟨⟨⟨⟨Z35,Z3934,Z35,Z35⟩,Z788,Z1640,(R u114 Z2579 114)⟩,⟨⟨Z258,Z4023,Z258,Z258⟩,Z968,(R Z1868 u108 108),(R u124 (R (R Z3100 u92 92) u122 122) 124)⟩,⟨⟨Z496,Z4135,Z496,Z496⟩,Z1190,Z2048,Z3501⟩,⟨(R (R Z617 u92 92) u108 108),Z1506,Z2361,Z3761⟩⟩,⟨⟨⟨Z88,Z3955,Z88,Z88⟩,Z810,(R u101 (R u65 Z1698 65) 101),(R u56 (R u51 Z2654 51) 56)⟩,⟨⟨Z344,Z4048,Z344,Z344⟩,(R Z1036 u92 92),Z1905,(R Z3209 u122 122)⟩,⟨Z516,(R Z1230 u120 120),(R (R Z2139 u41 41) u44 44),Z3569⟩,⟨Z683,Z1536,Z2380,Z3829⟩⟩,⟨⟨⟨Z141,Z3979,Z141,Z141⟩,Z830,Z1756,(R Z2778 u50 50)⟩,⟨⟨(R u1 Z408 1),Z4070,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1940 101),Z3325⟩,⟨Z545,(R (R Z1338 u92 92) u122 122),(R Z2218 u108 108),Z3619⟩,⟨Z720,Z1556,Z2404,Z3886⟩⟩,⟨⟨⟨Z175,Z3996,Z175,Z175⟩,(R u114 Z925 114),Z1809,(R u121 Z2938 121)⟩,⟨⟨Z471,Z4100,Z471,Z471⟩,Z1128,(R u101 Z1999 101),Z3432⟩,⟨Z567,(R Z1392 u92 92),Z2332,Z3670⟩,⟨Z771,Z1587,(R (R Z2458 u44 44) u64 64),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3921,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z776,(R Z1605 u127 127),Z2469⟩,⟨⟨Z180,Z4006,Z180,Z180⟩,Z936,Z1841,(R u121 Z2943 121)⟩,⟨⟨Z476,Z4109,Z476,Z476⟩,(R u85 Z1156 85),(R u56 Z2019 56),Z3439⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1475 85),Z2343,Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3942,(R u1 Z45 1),(R u1 Z45 1)⟩,Z793,Z1652,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z287,Z4032,Z287,Z287⟩,Z989,(R u37 (R Z1888 u5 5) 37),(R u121 Z3138 121)⟩,⟨Z501,Z1199,(R Z2060 u120 120),Z3514⟩,⟨Z647,Z1515,Z2368,Z3786⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3963,(R u1 Z104 1),(R u1 Z104 1)⟩,Z815,Z1725,(R u114 Z2689 114)⟩,⟨⟨Z386,Z4054,Z386,Z386⟩,(R u21 Z1044 21),(R u37 Z1911 37),(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64)⟩,⟨Z521,(R u121 Z1271 121),(R Z2168 u122 122),Z3578⟩,⟨Z700,Z1541,Z2387,Z3861⟩⟩,⟨⟨⟨Z155,Z3985,Z155,Z155⟩,(R u85 (R u65 Z873 65) 85),Z1770,(R u56 Z2875 56)⟩,⟨⟨(R u65 Z440 65),Z4080,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1085 21),(R u37 Z1960 37),Z3337⟩,⟨Z551,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u37 Z2278 37),Z3652⟩,⟨Z748,(R u63 Z1562 63),Z2417,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3925,(R u65 Z23 65),(R u65 Z23 65)⟩,Z781,(R (R Z1628 u28 28) u64 64),Z2481⟩,⟨⟨Z184,Z4014,Z184,Z184⟩,(R u51 Z945 51),Z1848,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z484,Z4118,Z484,Z484⟩,(R u85 Z1167 85),(R u56 Z2028 56),Z3452⟩,⟨Z596,(R u85 Z1490 85),Z2352,Z3746⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3946,(R u65 Z65 65),(R u65 Z65 65)⟩,Z797,Z1656,(R (R (R u51 (R Z2615 u49 49) 51) u55 55) u59 59)⟩,⟨⟨(R Z326 u5 5),Z4037,(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z1015 u28 28),(R u101 Z1892 101),Z3187⟩,⟨Z505,Z1213,(R u121 Z2093 121),Z3521⟩,⟨Z657,Z1525,Z2372,Z3792⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3967,(R u65 Z118 65),(R u65 Z118 65)⟩,Z819,Z1749,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z400,Z4060,Z400,Z400⟩,(R u85 Z1062 85),(R u101 Z1933 101),(R u124 Z3309 124)⟩,⟨Z532,Z1288,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3603⟩,⟨Z707,Z1545,Z2391,Z3875⟩⟩,⟨⟨⟨Z159,Z3989,Z159,Z159⟩,Z897,(R u51 Z1775 51),(R u56 (R Z2882 u55 55) 56)⟩,⟨⟨(R u65 Z450 65),Z4084,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1106 85),(R u101 Z1985 101),Z3378⟩,⟨Z557,(R (R Z1367 u25 25) u59 59),(R u101 Z2311 101),Z3658⟩,⟨Z759,(R u63 Z1571 63),(R Z2431 u127 127),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3929,(R u65 Z31 65),(R u65 Z31 65)⟩,Z785,(R (R Z1632 u28 28) u64 64),Z2485⟩,⟨⟨Z190,Z4020,Z190,Z190⟩,(R u51 Z956 51),Z1863,(R u121 Z3041 121)⟩,⟨⟨Z491,Z4127,Z491,Z491⟩,Z1182,Z2042,Z3488⟩,⟨(R (R Z614 u92 92) u108 108),Z1501,Z2356,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3950,(R u65 Z70 65),(R u65 Z70 65)⟩,Z807,(R u37 (R u1 Z1666 1) 37),(R (R (R u51 (R Z2620 u49 49) 51) u55 55) u59 59)⟩,⟨⟨Z334,Z4041,Z334,Z334⟩,Z1028,(R u101 Z1898 101),(R Z3205 u122 122)⟩,⟨Z512,Z1220,(R u121 Z2106 121),Z3563⟩,⟨(R Z669 u69 69),Z1530,Z2376,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3971,(R u65 Z128 65),(R u65 Z128 65)⟩,Z823,Z1753,Z2753⟩,⟨⟨Z404,Z4067,Z404,Z404⟩,(R u85 Z1068 85),(R u101 Z1937 101),Z3321⟩,⟨Z542,Z1320,(R (R Z2196 u41 41) u59 59),Z3616⟩,⟨Z715,Z1550,(R u63 Z2399 63),Z3883⟩⟩,⟨⟨⟨Z172,Z3993,Z172,Z172⟩,(R u114 Z922 114),Z1796,(R u121 Z2935 121)⟩,⟨⟨Z462,Z4092,Z462,Z462⟩,(R u85 Z1110 85),(R u101 Z1996 101),Z3415⟩,⟨Z564,(R Z1389 u92 92),Z2325,Z3665⟩,⟨Z763,Z1582,Z2435,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3935,(R u1 Z37 1),(R u1 Z37 1)⟩,Z789,Z1641,(R u114 Z2580 114)⟩,⟨⟨Z262,Z4024,Z262,Z262⟩,Z970,(R Z1869 u108 108),(R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124)⟩,⟨⟨Z497,Z4136,Z497,Z497⟩,(R u56 Z1191 56),Z2050,Z3508⟩,⟨Z618,Z1511,Z2362,Z3762⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3956,(R u1 Z89 1),(R u1 Z89 1)⟩,Z811,(R u101 (R u65 Z1703 65) 101),(R u51 Z2657 51)⟩,⟨⟨Z353,Z4050,Z353,Z353⟩,(R Z1037 u92 92),(R u37 Z1906 37),(R Z3210 u122 122)⟩,⟨Z517,(R Z1231 u120 120),Z2152,Z3570⟩,⟨Z687,Z1537,Z2382,Z3830⟩⟩,⟨⟨⟨Z146,Z3981,Z146,Z146⟩,(R u21 (R u1 Z836 1) 21),(R u114 Z1757 114),(R u114 Z2796 114)⟩,⟨⟨(R u1 Z411 1),Z4073,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1076,(R u101 Z1941 101),Z3327⟩,⟨Z546,(R Z1339 u122 122),(R Z2219 u108 108),Z3620⟩,⟨Z721,(R u63 Z1557 63),Z2409,Z3895⟩⟩,⟨⟨⟨Z176,Z3997,Z176,Z176⟩,Z926,(R Z1814 u115 115),(R u121 Z2939 121)⟩,⟨⟨Z472,Z4103,Z472,Z472⟩,(R u21 Z1131 21),Z2009,Z3433⟩,⟨Z570,Z1393,Z2333,Z3680⟩,⟨Z772,Z1591,(R Z2459 u64 64),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3922,(R u65 Z19 65),(R u65 Z19 65)⟩,Z777,Z1606,Z2471⟩,⟨⟨Z181,Z4007,Z181,Z181⟩,Z941,(R Z1842 u44 44),(R u121 Z2944 121)⟩,⟨⟨Z478,Z4112,Z478,Z478⟩,(R u85 Z1157 85),Z2022,Z3445⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1481 85),Z2344,Z3721⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3943,(R u65 Z62 65),(R u65 Z62 65)⟩,Z794,(R Z1653 u92 92),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z288,Z4034,Z288,Z288⟩,(R Z1011 u28 28),(R u101 Z1889 101),(R Z3155 u127 127)⟩,⟨Z502,(R u56 Z1200 56),(R Z2061 u120 120),Z3515⟩,⟨Z648,Z1516,Z2369,Z3787⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3964,(R u65 Z115 65),(R u65 Z115 65)⟩,Z816,Z1727,(R u124 Z2693 124)⟩,⟨⟨Z388,Z4055,Z388,Z388⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1913 37),(R u124 Z3302 124)⟩,⟨Z522,(R u121 Z1274 121),(R (R Z2169 u108 108) u122 122),Z3579⟩,⟨Z701,Z1542,(R u63 Z2388 63),Z3866⟩⟩,⟨⟨⟨Z156,Z3986,Z156,Z156⟩,(R u85 (R u65 Z875 65) 85),(R u51 Z1771 51),(R u56 Z2878 56)⟩,⟨⟨(R u65 Z443 65),Z4081,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1103 85),(R u37 Z1969 37),Z3339⟩,⟨Z554,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u37 Z2285 37),Z3653⟩,⟨Z749,(R u63 Z1563 63),Z2421,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3926,(R u65 Z25 65),(R u65 Z25 65)⟩,Z782,(R (R Z1629 u28 28) u64 64),(R Z2482 u108 108)⟩,⟨⟨Z185,Z4017,Z185,Z185⟩,(R u51 Z946 51),Z1850,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z486,Z4119,Z486,Z486⟩,(R u85 Z1169 85),Z2029,Z3458⟩,⟨Z602,(R u85 Z1493 85),Z2353,Z3749⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3947,(R u65 Z66 65),(R u65 Z66 65)⟩,Z804,(R Z1657 u92 92),(R (R (R u51 (R Z2616 u49 49) 51) u55 55) u59 59)⟩,⟨⟨Z331,Z4038,Z331,Z331⟩,Z1019,(R u101 Z1894 101),Z3198⟩,⟨Z506,Z1214,(R u121 Z2096 121),Z3522⟩,⟨(R Z665 u69 69),Z1526,Z2373,Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3968,(R u65 Z125 65),(R u65 Z125 65)⟩,Z820,(R u114 Z1750 114),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z401,Z4063,Z401,Z401⟩,(R u85 Z1064 85),(R u101 Z1934 101),(R (R Z3314 u120 120) u127 127)⟩,⟨Z538,Z1305,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3613⟩,⟨Z708,Z1546,(R u63 Z2392 63),Z3880⟩⟩,⟨⟨⟨Z160,Z3990,Z160,Z160⟩,(R Z906 u50 50),(R u51 Z1782 51),(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨Z455,Z4085,Z455,Z455⟩,(R u85 Z1107 85),(R u101 Z1986 101),Z3388⟩,⟨Z558,Z1384,(R u101 Z2317 101),Z3660⟩,⟨Z760,(R u63 Z1572 63),(R Z2432 u127 127),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3930,(R u65 Z32 65),(R u65 Z32 65)⟩,Z786,Z1634,(R Z2486 u108 108)⟩,⟨⟨Z191,Z4021,Z191,Z191⟩,Z957,(R Z1865 u108 108),(R u124 Z3083 124)⟩,⟨⟨Z492,Z4128,Z492,Z492⟩,Z1187,Z2044,Z3491⟩,⟨(R (R Z615 u92 92) u108 108),Z1503,Z2358,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3951,(R u65 Z71 65),(R u65 Z71 65)⟩,Z808,(R u37 (R u1 Z1672 1) 37),Z2647⟩,⟨⟨Z335,Z4044,Z335,Z335⟩,Z1031,(R u101 Z1901 101),(R Z3206 u122 122)⟩,⟨Z513,Z1222,Z2117,Z3564⟩,⟨(R Z670 u69 69),Z1532,Z2377,Z3827⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3972,(R u65 Z129 65),(R u65 Z129 65)⟩,Z827,(R u114 Z1754 114),(R u56 Z2767 56)⟩,⟨⟨Z405,Z4068,Z405,Z405⟩,(R u85 Z1069 85),(R u101 Z1938 101),Z3322⟩,⟨Z543,(R (R Z1336 u92 92) u122 122),Z2211,Z3617⟩,⟨Z718,Z1553,(R u63 Z2401 63),Z3884⟩⟩,⟨⟨⟨Z173,Z3994,Z173,Z173⟩,Z923,Z1798,(R u121 Z2936 121)⟩,⟨⟨Z463,Z4094,Z463,Z463⟩,(R u85 Z1111 85),(R u101 Z1997 101),Z3417⟩,⟨Z565,(R Z1390 u92 92),Z2329,Z3666⟩,⟨Z767,Z1584,Z2437,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3938,(R u1 Z38 1),(R u1 Z38 1)⟩,Z790,Z1642,(R u114 Z2583 114)⟩,⟨⟨(R Z272 u5 5),Z4025,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z984 u115 115),(R Z1870 u108 108),(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124)⟩,⟨⟨Z498,Z4139,Z498,Z498⟩,Z1193,Z2052,Z3509⟩,⟨(R Z640 u5 5),Z1512,Z2365,Z3763⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3959,(R u1 Z91 1),(R u1 Z91 1)⟩,Z812,(R u101 (R u65 Z1704 65) 101),(R u56 Z2666 56)⟩,⟨⟨Z359,Z4051,Z359,Z359⟩,(R Z1039 u92 92),(R u37 Z1907 37),(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z518,(R Z1232 u120 120),(R (R Z2164 u108 108) u122 122),Z3572⟩,⟨Z695,Z1538,Z2383,Z3831⟩⟩,⟨⟨⟨Z149,Z3982,Z149,Z149⟩,(R u21 (R u1 Z842 1) 21),(R u114 Z1758 114),(R u114 Z2797 114)⟩,⟨⟨(R u1 Z417 1),Z4074,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1077 21),Z1957,Z3328⟩,⟨Z547,(R (R Z1340 u92 92) u122 122),(R Z2220 u108 108),Z3632⟩,⟨Z723,Z1558,Z2412,Z3896⟩⟩,⟨⟨⟨Z177,Z3998,Z177,Z177⟩,(R u114 Z927 114),(R Z1817 u115 115),(R u121 Z2940 121)⟩,⟨⟨Z473,Z4104,Z473,Z473⟩,(R u21 Z1132 21),Z2011,Z3434⟩,⟨(R Z586 u28 28),Z1447,Z2340,Z3708⟩,⟨Z773,Z1596,(R (R Z2460 u44 44) u64 64),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R u65 Z21 65),(R u65 Z21 65)⟩,Z778,Z1620,Z2475⟩,⟨⟨Z182,Z4008,Z182,Z182⟩,(R u51 Z943 51),(R Z1843 u44 44),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z480,Z4114,Z480,Z480⟩,(R u85 Z1158 85),(R u56 Z2023 56),Z3447⟩,⟨(R (R Z591 u28 28) u44 44),(R u85 Z1487 85),Z2345,Z3722⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3944,(R u65 Z63 65),(R u65 Z63 65)⟩,Z795,(R Z1654 u92 92),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R Z297 u69 69),Z4035,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1013 u28 28),(R u101 Z1890 101),Z3158⟩,⟨Z503,(R u56 Z1201 56),(R Z2062 u120 120),Z3517⟩,⟨Z650,Z1517,Z2370,Z3789⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3965,(R u65 Z116 65),(R u65 Z116 65)⟩,Z817,(R Z1735 u50 50),Z2700⟩,⟨⟨Z396,Z4056,Z396,Z396⟩,(R u85 Z1060 85),(R u37 Z1914 37),(R u124 Z3303 124)⟩,⟨Z528,(R u121 Z1277 121),Z2170,Z3591⟩,⟨Z703,Z1543,Z2389,Z3868⟩⟩,⟨⟨⟨Z157,Z3987,Z157,Z157⟩,Z883,(R u51 Z1773 51),(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4082,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1104 85),(R u37 Z1971 37),Z3341⟩,⟨Z555,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u101 Z2304 101),Z3654⟩,⟨Z751,(R u63 Z1566 63),Z2426,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3927,(R u65 Z26 65),(R u65 Z26 65)⟩,Z783,(R Z1630 u64 64),(R Z2483 u108 108)⟩,⟨⟨Z186,Z4018,Z186,Z186⟩,Z953,Z1854,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z488,Z4122,Z488,Z488⟩,(R u85 Z1170 85),(R u56 Z2030 56),Z3465⟩,⟨(R Z612 u92 92),Z1496,Z2354,Z3752⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3948,(R u65 Z68 65),(R u65 Z68 65)⟩,Z805,(R Z1658 u92 92),(R (R u51 (R Z2618 u49 49) 51) u59 59)⟩,⟨⟨Z332,Z4039,Z332,Z332⟩,Z1025,(R u101 Z1895 101),Z3199⟩,⟨Z507,Z1216,(R u121 Z2100 121),Z3524⟩,⟨(R Z666 u69 69),Z1527,Z2374,Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3969,(R u65 Z126 65),(R u65 Z126 65)⟩,Z821,Z1751,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z402,Z4065,Z402,Z402⟩,(R u85 Z1065 85),(R u101 Z1935 101),Z3317⟩,⟨Z539,(R (R Z1309 u25 25) u28 28),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3614⟩,⟨Z710,Z1547,(R u63 Z2394 63),Z3881⟩⟩,⟨⟨⟨Z161,Z3991,Z161,Z161⟩,(R Z908 u50 50),(R u51 Z1785 51),(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨Z459,Z4086,Z459,Z459⟩,(R u85 Z1108 85),(R u101 Z1988 101),Z3399⟩,⟨Z559,Z1386,(R u101 Z2320 101),Z3661⟩,⟨Z761,(R u63 Z1573 63),(R Z2433 u127 127),Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3931,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z787,Z1636,(R Z2487 u108 108)⟩,⟨⟨Z247,Z4022,Z247,Z247⟩,Z967,(R Z1866 u108 108),(R u124 (R (R Z3099 u108 108) u122 122) 124)⟩,⟨⟨Z495,Z4131,Z495,Z495⟩,(R u56 Z1189 56),Z2046,Z3495⟩,⟨(R (R Z616 u92 92) u108 108),Z1504,Z2359,Z3760⟩⟩,⟨⟨⟨Z87,Z3952,Z87,Z87⟩,Z809,(R u101 (R u65 Z1692 65) 101),(R u56 (R u51 Z2653 51) 56)⟩,⟨⟨Z336,Z4045,Z336,Z336⟩,Z1034,(R u101 (R Z1904 u69 69) 101),(R Z3207 u122 122)⟩,⟨Z515,Z1225,Z2135,Z3568⟩,⟨Z671,Z1533,Z2379,Z3828⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3976,(R u65 Z130 65),(R u65 Z130 65)⟩,Z829,(R u114 Z1755 114),(R u56 Z2768 56)⟩,⟨⟨Z406,Z4069,Z406,Z406⟩,(R u85 Z1073 85),(R u101 Z1939 101),Z3323⟩,⟨Z544,(R (R Z1337 u92 92) u122 122),(R Z2217 u108 108),Z3618⟩,⟨Z719,Z1554,(R u63 Z2402 63),Z3885⟩⟩,⟨⟨⟨Z174,Z3995,Z174,Z174⟩,(R u114 Z924 114),Z1800,(R u121 Z2937 121)⟩,⟨⟨Z470,Z4099,Z470,Z470⟩,(R u85 Z1112 85),(R u101 Z1998 101),Z3427⟩,⟨Z566,(R Z1391 u92 92),Z2330,Z3668⟩,⟨Z769,Z1585,(R (R Z2456 u44 44) u64 64),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3940,(R u1 Z43 1),(R u1 Z43 1)⟩,Z791,Z1647,(R u114 Z2586 114)⟩,⟨⟨Z284,Z4028,Z284,Z284⟩,(R Z985 u115 115),(R u37 Z1875 37),(R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124)⟩,⟨⟨Z499,Z4158,Z499,Z499⟩,(R u56 Z1195 56),Z2055,Z3510⟩,⟨(R Z643 u5 5),Z1513,Z2366,Z3764⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3961,(R u1 Z92 1),(R u1 Z92 1)⟩,Z813,Z1712,(R u124 (R u114 Z2687 114) 124)⟩,⟨⟨Z378,Z4052,Z378,Z378⟩,(R Z1040 u92 92),(R u37 Z1908 37),(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z519,(R u121 Z1265 121),(R (R Z2166 u108 108) u122 122),Z3575⟩,⟨Z697,Z1539,(R u63 Z2385 63),Z3832⟩⟩,⟨⟨⟨Z150,Z3983,Z150,Z150⟩,(R u85 (R u65 Z862 65) 85),Z1760,(R Z2803 u120 120)⟩,⟨⟨(R u65 Z434 65),Z4077,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1080 21),Z1958,Z3333⟩,⟨Z548,Z1341,(R Z2221 u108 108),Z3635⟩,⟨Z724,Z1559,Z2413,Z3897⟩⟩,⟨⟨⟨Z178,Z3999,Z178,Z178⟩,(R u114 Z929 114),Z1818,(R u121 Z2941 121)⟩,⟨⟨Z474,Z4105,Z474,Z474⟩,(R u21 Z1141 21),Z2016,Z3436⟩,⟨(R Z587 u44 44),(R u21 Z1455 21),Z2341,Z3712⟩,⟨Z774,(R Z1601 u127 127),(R (R Z2461 u44 44) u64 64),Z3919⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
