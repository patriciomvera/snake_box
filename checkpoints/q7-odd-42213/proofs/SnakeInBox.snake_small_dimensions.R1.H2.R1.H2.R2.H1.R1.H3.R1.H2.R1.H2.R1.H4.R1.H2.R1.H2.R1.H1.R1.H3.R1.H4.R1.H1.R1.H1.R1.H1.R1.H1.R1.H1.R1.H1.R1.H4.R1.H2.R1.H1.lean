import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2644702 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 16845856923) (lf 1007715) (lf 141838207991812)) (node (lf 945853788618670227) (lf 127007083520135) (lf 3244315) (lf 945853788618670227)) (node (lf 29140078370853) (lf 5839151123) (lf 125354795368476) (lf 29140078370853)) (node (lf 7449600047) (lf 15436906723) (lf 7449600047) (lf 7449600047))) (node (node (lf 4764803079) (lf 516155) (lf 1859795) (lf 4764803079)) (node (lf 10182981046451145162756) (lf 114912455614661) (lf 3277117) (lf 10182981046451145162756)) (node (lf 25841275035655) (lf 1098999269854716100) (lf 109963377180726) (lf 25841275035655)) (node (lf 11289668611578937106450) (lf 61029942616135) (lf 11289668611578937106450) (lf 11289668611578937106450))) (node (node (lf 40134925950981) (lf 46734143692805) (lf 2056411) (lf 40134925950981)) (node (lf 118207768879239) (lf 14027432133) (lf 3244369) (lf 118207768879239)) (node (lf 1035927981531660455) (lf 119311307448473) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1098981675520925860) (lf 57731273498697) (lf 1098981675520925860) (lf 1098981675520925860))) (node (node (lf 9887797121270329483268) (lf 1026932878649892996) (lf 3260675) (lf 9887797121270329483268)) (node (lf 1270046982634954770) (lf 14966972559) (lf 1179664) (lf 1270046982634954770)) (node (lf 1433773) (lf 778331) (lf 1433773) (lf 1433773)) (node (lf 101717107974297) (lf 200118431744044) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 9798992004) (lf 4094124061) (lf 811059) (lf 9798992004)) (node (lf 3557007379) (lf 963883583378350214) (lf 3211559) (lf 3557007379)) (node (lf 55528088969221) (lf 14295916691) (lf 1490998) (lf 55528088969221)) (node (lf 1450033) (lf 486445941139456036) (lf 1450033) (lf 1450033))) (node (node (lf 11208302727) (lf 4228341815) (lf 2007269) (lf 11208302727)) (node (lf 47830433718291) (lf 8560262138234951729288) (lf 3227973) (lf 47830433718291)) (node (lf 56627600613383) (lf 51682885648406) (lf 126456051843126) (lf 56627600613383)) (node (lf 12550856883) (lf 495453140528414790) (lf 12550856883) (lf 12550856883))) (node (node (lf 40134926082057) (lf 11953868503918762827780) (lf 1126034063100707004) (lf 40134926082057)) (node (lf 1253401) (lf 1695823) (lf 3318163) (lf 1253401)) (node (lf 26940786663461) (lf 14967087323) (lf 26940786663461) (lf 26940786663461)) (node (lf 34088551858198) (lf 7047258153) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 1216014783430647814) (lf 56630151028807) (lf 3350935) (lf 1216014783430647814)) (node (lf 270233571774644236) (lf 5436448841) (lf 85772107743256) (lf 270233571774644236)) (node (lf 4094042157) (lf 6376087639) (lf 4094042157) (lf 4094042157)) (node (lf 101717040758936) (lf 15906676941) (lf 101717040758936) (lf 101717040758936)))) (node (node (node (lf 565253) (lf 11658617006051033448476) (lf 2007251) (lf 565253)) (node (lf 5704491033) (lf 44535120453701) (lf 3195179) (lf 5704491033)) (node (lf 125905692598437) (lf 981902380739747986) (lf 1867876) (lf 125905692598437)) (node (lf 11215841098488869093392) (lf 130307497435301) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 13356032135) (lf 4228259873) (lf 16443547829) (lf 13356032135)) (node (lf 47832446984211) (lf 181425459019852) (lf 3342663) (lf 47832446984211)) (node (lf 10847144912193109417990) (lf 8191327264458147414166) (lf 126457259802696) (lf 10847144912193109417990)) (node (lf 4094074917) (lf 9076870068535266394310) (lf 4094074917) (lf 4094074917))) (node (node (lf 92919001325703) (lf 125907840344261) (lf 8188051518) (lf 92919001325703)) (node (lf 119309428007063) (lf 6375989319) (lf 3211631) (lf 119309428007063)) (node (lf 468400752277372936) (lf 14698569883) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 101717107859607) (lf 128108608659657) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 1771031555610981269512) (lf 56630687883271) (lf 3211535) (lf 1771031555610981269512)) (node (lf 2214830097) (lf 14027448521) (lf 109961363914776) (lf 2214830097)) (node (lf 11611185293) (lf 770128) (lf 11611185293) (lf 11611185293)) (node (lf 8254890043) (lf 7449927727) (lf 8254890043) (lf 8254890043)))) (node (node (node (lf 882795696314450053) (lf 12685058205) (lf 2023603) (lf 882795696314450053)) (node (lf 3557007365) (lf 468418346611163204) (lf 3326251) (lf 3557007365)) (node (lf 125906229436549) (lf 990910679573217476) (lf 109962437656616) (lf 125906229436549)) (node (lf 3959857203) (lf 9003056068993060733092) (lf 3959857203) (lf 3959857203))) (node (node (lf 40133852209159) (lf 4026925088) (lf 16577650871) (lf 40133852209159)) (node (lf 10256777044238822162438) (lf 14631420108) (lf 3260747) (lf 10256777044238822162438)) (node (lf 127005875314855) (lf 9076798001593970114710) (lf 127005875314855) (lf 127005875314855)) (node (lf 9002857885867424759972) (lf 9076870068535266164902) (lf 9002857885867424759972) (lf 9002857885867424759972))) (node (node (lf 110511187370117) (lf 125908377247941) (lf 3195139) (lf 110511187370117)) (node (lf 972878685320454294) (lf 14966972615) (lf 3342703) (lf 972878685320454294)) (node (lf 8560118009301034123400) (lf 14832803997) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9076626847213796245654) (lf 15638241481) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 188435) (lf 118211393167559) (lf 3227927) (lf 188435)) (node (lf 270353) (lf 5839167571) (lf 126454038577176) (lf 270353)) (node (lf 4228259887) (lf 655392) (lf 4228259887) (lf 4228259887)) (node (lf 16845873339) (lf 16040714415) (lf 16845873339) (lf 16845873339))))) (node (node (node (node (lf 1106053) (lf 9224227824150620029082) (lf 1007699) (lf 1106053)) (node (lf 1946361875) (lf 127008023109831) (lf 3178789) (lf 1946361875)) (node (lf 55528357437477) (lf 12470404365078758055954) (lf 126454307012636) (lf 55528357437477)) (node (lf 11879702695) (lf 1876069) (lf 11879702695) (lf 11879702695))) (node (node (lf 2617434119) (lf 4228309039) (lf 1859763) (lf 2617434119)) (node (lf 10182981059645553131524) (lf 128107668906181) (lf 3350935) (lf 10182981059645553131524)) (node (lf 56628003282983) (lf 1761367) (lf 116560447045686) (lf 56628003282983)) (node (lf 12282405043) (lf 57731273252903) (lf 12282405043) (lf 12282405043))) (node (node (lf 22541666230281) (lf 55530236715013) (lf 2056379) (lf 22541666230281)) (node (lf 118209782161559) (lf 14832738501) (lf 3293521) (lf 118209782161559)) (node (lf 1035923583082487942) (lf 8255168603) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1499191) (lf 7047274569) (lf 1499191) (lf 1499191))) (node (node (lf 9887797121271134789636) (lf 1026937276964839556) (lf 3293443) (lf 9887797121271134789636)) (node (lf 119859250954395) (lf 1712209) (lf 100065222246416) (lf 119859250954395)) (node (lf 1532077) (lf 6376054863) (lf 1532077) (lf 1532077)) (node (lf 101717107875993) (lf 1941733) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 73733) (lf 4094074925) (lf 679987) (lf 73733)) (node (lf 5704687635) (lf 1035941177416278150) (lf 3227943) (lf 5704687635)) (node (lf 10773348923201055662084) (lf 14698602707) (lf 1638472) (lf 10773348923201055662084)) (node (lf 3288719401) (lf 468429893160960036) (lf 3288719401) (lf 3288719401))) (node (node (lf 13355786375) (lf 4228309039) (lf 2007253) (lf 13355786375)) (node (lf 30238247673863) (lf 8560262142083443769480) (lf 3293509) (lf 30238247673863)) (node (lf 56628540203047) (lf 47834259308566) (lf 116561655005256) (lf 56628540203047)) (node (lf 12282388627) (lf 495453140528414758) (lf 12282388627) (lf 12282388627))) (node (node (lf 79791760533807327459983364) (lf 11953940561512800755716) (lf 7449862207) (lf 79791760533807327459983364)) (node (lf 2214797335) (lf 5436465223) (lf 3178861) (lf 2214797335)) (node (lf 26940786647049) (lf 14832853147) (lf 26940786647049) (lf 26940786647049)) (node (lf 30239925518358) (lf 57731139051561) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 113809185431687) (lf 56630687899719) (lf 3178761) (lf 113809185431687)) (node (lf 990895282853224588) (lf 5436448785) (lf 1245208) (lf 990895282853224588)) (node (lf 7315267629) (lf 6376054863) (lf 7315267629) (lf 7315267629)) (node (lf 101716906541208) (lf 15906676909) (lf 101716906541208) (lf 101716906541208)))) (node (node (node (lf 11074117765) (lf 12685107381) (lf 2007219) (lf 11074117765)) (node (lf 3556974597) (lf 40136939708425) (lf 3244331) (lf 3556974597)) (node (lf 99517145063557) (lf 1744981) (lf 1884262) (lf 99517145063557)) (node (lf 11879702697) (lf 9003074085041039229124) (lf 11879702697) (lf 11879702697))) (node (node (lf 7305658333200028598407) (lf 4161241136) (lf 16443416757) (lf 7305658333200028598407)) (node (lf 47832446984199) (lf 1695949) (lf 3162443) (lf 47832446984199)) (node (lf 96218610196615) (lf 9076798002144061571222) (lf 117661971955796) (lf 96218610196615)) (node (lf 32988906012708) (lf 9076870068535266394278) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 110511187370119) (lf 125908377215173) (lf 7382745150) (lf 110511187370119)) (node (lf 119307817394313) (lf 7449731143) (lf 3244399) (lf 119307817394313)) (node (lf 468400752277356552) (lf 14832853205) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 7010591510958326464662) (lf 15638257865) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 7674638247921714299016) (lf 12027664488512367419398) (lf 3178773) (lf 7674638247921714299016)) (node (lf 270365) (lf 14027432137) (lf 116558433779736) (lf 270365)) (node (lf 15906218149) (lf 6308888608) (lf 15906218149) (lf 15906218149)) (node (lf 4228341811) (lf 1648378493358686254) (lf 4228341811) (lf 4228341811)))) (node (node (node (lf 1105927) (lf 12684992669) (lf 2056419) (lf 1105927)) (node (lf 5704687645) (lf 468414498119122952) (lf 3244337) (lf 5704687645)) (node (lf 1026915284316102788) (lf 1098999269854716114) (lf 126455112319016) (lf 1026915284316102788)) (node (lf 3557187603) (lf 9003074083391570215076) (lf 3557187603) (lf 3557187603))) (node (node (lf 40134925950983) (lf 1613893) (lf 2056315) (lf 40134925950983)) (node (lf 100615582834835) (lf 1679437) (lf 3293515) (lf 100615582834835)) (node (lf 127005875364007) (lf 119311441764553) (lf 127005875364007) (lf 127005875364007)) (node (lf 1098981675520925874) (lf 9076870067985174806694) (lf 1098981675520925874) (lf 1098981675520925874))) (node (node (lf 92919001391241) (lf 125907840311429) (lf 3219847) (lf 92919001391241)) (node (lf 972878684850667656) (lf 16040714439) (lf 3252619) (lf 972878684850667656)) (node (lf 8560118009301034107016) (lf 14832738461) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9076653869361651826838) (lf 15638241449) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 3422740499) (lf 127007486189767) (lf 3277079) (lf 3422740499)) (node (lf 88521223381137) (lf 6107603027) (lf 1277980) (lf 88521223381137)) (node (lf 7449485359) (lf 1859683) (lf 7449485359) (lf 7449485359)) (node (lf 12819325083) (lf 131407143362735) (lf 12819325083) (lf 12819325083))))) (node (node (node (node (lf 1204357) (lf 1548349) (lf 1007667) (lf 1204357)) (node (lf 3556974611) (lf 118211393151111) (lf 3309861) (lf 3556974611)) (node (lf 29139809902597) (lf 14430150867) (lf 1376296) (lf 29139809902597)) (node (lf 12819226791) (lf 59930162274341) (lf 12819226791) (lf 12819226791))) (node (node (lf 4764917767) (lf 516151) (lf 1728691) (lf 4764917767)) (node (lf 1237015) (lf 119310502109321) (lf 3178821) (lf 1237015)) (node (lf 30239321546759) (lf 52232641372183) (lf 117659958689846) (lf 30239321546759)) (node (lf 12550840499) (lf 61029808365639) (lf 12550840499) (lf 12550840499))) (node (node (lf 40133852274697) (lf 55531042086981) (lf 16846119099) (lf 40133852274697)) (node (lf 118209782145171) (lf 15906480325) (lf 3342673) (lf 118209782145171)) (node (lf 1035927981531652230) (lf 6376087579) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 34638307581975) (lf 7047274537) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 86321394720901) (lf 1630279) (lf 3318163) (lf 86321394720901)) (node (lf 1286173) (lf 5436465225) (lf 125353990062096) (lf 1286173)) (node (lf 12483674284) (lf 778327) (lf 12483674284) (lf 12483674284)) (node (lf 101716973658265) (lf 15906676941) (lf 101716973658265) (lf 101716973658265)))) (node (node (node (lf 2483101701) (lf 4094074909) (lf 67076786634802) (lf 2483101701)) (node (lf 1946361861) (lf 1035945575865442438) (lf 3309863) (lf 1946361861)) (node (lf 10773348927599370608644) (lf 14430134419) (lf 1736788) (lf 10773348927599370608644)) (node (lf 3288703017) (lf 486445941139210276) (lf 3288703017) (lf 3288703017))) (node (node (lf 13355835527) (lf 12819316910) (lf 2007221) (lf 13355835527)) (node (lf 47830433718279) (lf 8560262142083443753096) (lf 3342661) (lf 47830433718279)) (node (lf 10846928735012546469894) (lf 51682885550102) (lf 117661166649416) (lf 10846928735012546469894)) (node (lf 12550824083) (lf 468430992672604198) (lf 12550824083) (lf 12550824083))) (node (node (lf 92918464454791) (lf 11953940565911115702276) (lf 8188182622) (lf 92918464454791)) (node (lf 1677910025) (lf 6376005711) (lf 3309933) (lf 1677910025)) (node (lf 468400752277372964) (lf 14967070931) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 34088551759894) (lf 7047028777) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 1187857) (lf 47833655336967) (lf 3178765) (lf 1187857)) (node (lf 1318945) (lf 5436416017) (lf 92369177608216) (lf 1318945)) (node (lf 4094009381) (lf 14967062734) (lf 4094009381) (lf 4094009381)) (node (lf 4228358203) (lf 1957999) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 13221601413) (lf 12685107357) (lf 2023651) (lf 13221601413)) (node (lf 5704458245) (lf 44535120453641) (lf 3260715) (lf 5704458245)) (node (lf 125906229469349) (lf 5704925252) (lf 98967321215016) (lf 125906229469349)) (node (lf 11879653521) (lf 9003074085041039229092) (lf 11879653521) (lf 11879653521))) (node (node (lf 1122313) (lf 4161241120) (lf 16577781975) (lf 1122313)) (node (lf 10256632912558071889926) (lf 1794253) (lf 3195211) (lf 10256632912558071889926)) (node (lf 127005338443943) (lf 9076770979996205891734) (lf 126458065109076) (lf 127005338443943)) (node (lf 103916265447589) (lf 8781695141208057757862) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 84122371432581) (lf 117111478853765) (lf 3162371) (lf 84122371432581)) (node (lf 828750302635278472) (lf 14027448519) (lf 3285391) (lf 828750302635278472)) (node (lf 8560081976655523119240) (lf 14832853149) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9076653869361651925158) (lf 15638257833) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 7674638256168252850312) (lf 12027736546106405347334) (lf 3277077) (lf 7674638256168252850312)) (node (lf 2214797329) (lf 14027399313) (lf 117657945423896) (lf 2214797329)) (node (lf 15906349229) (lf 770080) (lf 15906349229) (lf 15906349229)) (node (lf 12819341499) (lf 16040911055) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 1543577607) (lf 1564735) (lf 2056403) (lf 1543577607)) (node (lf 5704687621) (lf 468418346611163144) (lf 3309873) (lf 5704687621)) (node (lf 1368103) (lf 1098997070630109380) (lf 100067638165556) (lf 1368103)) (node (lf 3959873587) (lf 9003074085041038983332) (lf 3959873587) (lf 3959873587))) (node (node (lf 22541666164741) (lf 46734412161093) (lf 1007707) (lf 22541666164741)) (node (lf 118207768879251) (lf 5436448837) (lf 3342667) (lf 118207768879251)) (node (lf 127005875298439) (lf 119311441764505) (lf 127005875298439) (lf 127005875298439)) (node (lf 1098979476296319140) (lf 1908841) (lf 1098979476296319140) (lf 1098979476296319140))) (node (node (lf 110511187435657) (lf 125908377182341) (lf 3227907) (lf 110511187435657)) (node (lf 7969822190145161576584) (lf 13893165199) (lf 3187075) (lf 7969822190145161576584)) (node (lf 483373) (lf 1826911) (lf 483373) (lf 483373)) (node (lf 9076653868811560468630) (lf 128108474212521) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 14161207443) (lf 127008023060679) (lf 3293463) (lf 14161207443)) (node (lf 10805805200) (lf 5704933395) (lf 100066027552796) (lf 10805805200)) (node (lf 4228243495) (lf 6913040483) (lf 4228243495) (lf 4228243495)) (node (lf 16845889723) (lf 1958125) (lf 16845889723) (lf 16845889723))))) (node (node (node (node (lf 1204359) (lf 4094124085) (lf 811091) (lf 1204359)) (node (lf 5704458259) (lf 127008023044231) (lf 3326245) (lf 5704458259)) (node (lf 55528894308389) (lf 14698586323) (lf 1474612) (lf 55528894308389)) (node (lf 16040583343) (lf 486445941139456068) (lf 16040583343) (lf 16040583343))) (node (node (lf 4765048839) (lf 516143) (lf 9224480056518695862450) (lf 4765048839)) (node (lf 30238247673875) (lf 7969930299079227113608) (lf 3195205) (lf 30238247673875)) (node (lf 56628540153895) (lf 51682885648454) (lf 125356540198966) (lf 56628540153895)) (node (lf 12148170899) (lf 61029808136231) (lf 12148170899) (lf 12148170899))) (node (node (lf 40134926016521) (lf 55531042021381) (lf 1810621) (lf 40134926016521)) (node (lf 118209782145159) (lf 13758931085) (lf 3342675) (lf 118209782145159)) (node (lf 1384489) (lf 549490837693284378) (lf 1384489) (lf 1384489)) (node (lf 34088551858214) (lf 7047258185) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 918828892453707908) (lf 47834058006599) (lf 3326211) (lf 918828892453707908)) (node (lf 4093911069) (lf 5436465169) (lf 126453501706256) (lf 4093911069)) (node (lf 3288703013) (lf 778319) (lf 3288703013) (lf 3288703013)) (node (lf 101717040857256) (lf 15906676909) (lf 101717040857256) (lf 101717040857256)))) (node (node (node (lf 303109) (lf 4094009373) (lf 2007267) (lf 303109)) (node (lf 3557007385) (lf 1646665) (lf 3326247) (lf 3557007385)) (node (lf 99517413531813) (lf 14698569875) (lf 1753174) (lf 99517413531813)) (node (lf 3288670225) (lf 128108474179749) (lf 3288670225) (lf 3288670225))) (node (node (lf 13355901063) (lf 4228358177) (lf 16443547861) (lf 13355901063)) (node (lf 47832447000599) (lf 647245) (lf 3293511) (lf 47832447000599)) (node (lf 10847144907794660253702) (lf 9076798002144061571270) (lf 125357748158536) (lf 10847144907794660253702)) (node (lf 1482805) (lf 131407143297191) (lf 1482805) (lf 1482805))) (node (node (lf 110510650499207) (lf 117111747322053) (lf 8188182590) (lf 110510650499207)) (node (lf 17593863946248) (lf 7449747535) (lf 3342701) (lf 17593863946248)) (node (lf 468396903785332744) (lf 14967070875) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 105015777091751) (lf 15638257893) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 44533509398537) (lf 56629748359175) (lf 3244301) (lf 44533509398537)) (node (lf 2214830105) (lf 12396576851988690042896) (lf 100065759117336) (lf 2214830105)) (node (lf 7315365933) (lf 6376005665) (lf 7315365933) (lf 7315365933)) (node (lf 4094124083) (lf 7449927759) (lf 4094124083) (lf 4094124083)))) (node (node (node (lf 13221798021) (lf 12685058221) (lf 2023635) (lf 13221798021)) (node (lf 5704687641) (lf 44535120437257) (lf 3309867) (lf 5704687641)) (node (lf 125906229502117) (lf 9003002018649834406084) (lf 100066832859176) (lf 125906229502117)) (node (lf 3691421747) (lf 8707908163813707907236) (lf 3691421747) (lf 3691421747))) (node (node (lf 22541666164743) (lf 4161142816) (lf 16577781943) (lf 22541666164743)) (node (lf 10256777027746147745798) (lf 1794255) (lf 3244363) (lf 10256777027746147745798)) (node (lf 100616656707719) (lf 9076798002144061472918) (lf 126459138850916) (lf 100616656707719)) (node (lf 846777897163571364) (lf 9076843046387410583718) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 92919001325701) (lf 125907571875973) (lf 3187075) (lf 92919001325701)) (node (lf 972865490711134344) (lf 14966989007) (lf 3309935) (lf 972865490711134344)) (node (lf 8560118005452542083208) (lf 14832804045) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9076653869361651925142) (lf 128108608430249) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 1204243) (lf 12027736550504854511622) (lf 3211543) (lf 1204243)) (node (lf 270361) (lf 1728595) (lf 125354526933016) (lf 270361)) (node (lf 3288719399) (lf 6308888608) (lf 3288719399) (lf 3288719399)) (node (lf 12685107355) (lf 16040911023) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 2617319431) (lf 4228341815) (lf 2056371) (lf 2617319431)) (node (lf 10182836931263069306884) (lf 468418346611146760) (lf 3309875) (lf 10182836931263069306884)) (node (lf 30239724216359) (lf 1098999269653364932) (lf 126455917625396) (lf 30239724216359)) (node (lf 3691405331) (lf 1892455) (lf 3691405331) (lf 3691405331))) (node (node (lf 40133852209157) (lf 55531042054213) (lf 1007675) (lf 40133852209157)) (node (lf 100615582834823) (lf 7315529805) (lf 3211601) (lf 100615582834823)) (node (lf 819750800968704134) (lf 119311441666201) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1098981675319574692) (lf 7047274597) (lf 1098981675319574692) (lf 1098981675319574692))) (node (node (lf 110512261243017) (lf 954875284611965060) (lf 3252619) (lf 110512261243017)) (node (lf 972878685320454280) (lf 16040845519) (lf 3219847) (lf 972878685320454280)) (node (lf 163831125229612) (lf 6376087639) (lf 163831125229612) (lf 163831125229612)) (node (lf 101717107974313) (lf 15638012073) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 14161240211) (lf 118210990497927) (lf 3326231) (lf 14161240211)) (node (lf 1351717) (lf 6107619411) (lf 109961632350236) (lf 1351717)) (node (lf 7449468967) (lf 15504023779) (lf 7449468967) (lf 7449468967)) (node (lf 12550824091) (lf 1071986469257216176) (lf 12550824091) (lf 12550824091))))))
set_option maxRecDepth 65536 in
private def p2644702 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76a29cc26b064d 0x7020e9c1d30832 0x75a0dbc1b70826 0xbe419441c18346) (w 0x104e201845083b7 0x14ee02980590011 0x229ec26b0659 0xe7229fc037007a)) (q (w 0x71a1cbc397081e 0x42c0af822b023e 0x115c22f84830926 0x8ae000845508ba) (w 0xe7620c84230765 0xae4033806b00e5 0x1ae205832880cf 0x1ce19084110631))) (q (q (w 0xcda18cc1970391 0xc72190c331082e 0x137c25a433184aa 0xce13f8032866f) (w 0x11322a0c27d0669 0x93c18b45438806 0x15161128450849f 0x5922a3c4770169)) (q (w 0x119423e4549821e 0x125c26484ba88cb 0x76223ec15f0562 0x69c0dd454b826e) (w 0x153e13f80088a9b 0x12660af84690931 0xe2a2a8c3050635 0x136c23c45538812)))) (q (q (q (w 0x1556215831a88f3 0x78c28e455786b2 0x78428b45158a2a 0xaaa28ac51503ca) (w 0x11fa28ec2a90582 0x8640dd447f88d2 0x156e21e84508ab3 0x105e20b842503b1)) (q (w 0xca224bc49702bd 0x2f4004455d8826 0x10e40ec455f8182 0x68c21685588ac3) (w 0x2fc05d80088ab3 0x158e1128236817f 0x109a2b2c225038d 0xcdc2684567888a))) (q (q (w 0x151219bc3f30562 0xd942b28569880a 0x15b626d845c8ad7 0x5322b7c21702c9) (w 0x84c2b74571820e 0x42b684b68427 0x116c2a3456d8562 0x6ca22dc00108b2)) (q (w 0x136c25b4547832e 0x15ce1b283268adf 0x109a1f4c3e90725 0x71a0d6c1ad0886) (w 0x86c0b24575832e 0x11a42334215842a 0x119e0d380808437 0x11a618a8407070d))))) (q (q (q (q (w 0x5922bbc1a9084d 0x8942ba45798352 0x15f622084268af7 0x53a2bfc0f706e9) (w 0x8fc18a45818796 0x124e249815e8b07 0x1616000845d08be 0x161e22f845d0001)) (q (w 0x159a160c2c104bd 0x126426c45678616 0x162e0d181b88b13 0x71a2c6c09709d5) (w 0x12dc158458f8812 0x16461f18394896f 0x117622f845d0a7d 0x114222fc3eb0729))) (q (q (w 0x1154000453f880a 0x115e055845588ae 0xcb22c9c0af0655 0x25c2834595814a) (w 0x16661ae83748b2f 0x33a2cdc23b0629 0x8842c4459d8156 0x1134228818107e6)) (q (w 0x160608385808b3f 0x33a2d0c25d0731 0x1242c045a38092 0x169e1b283748b4b) (w 0x1d22d4c4cb07c1 0x16241f9407580b6 0x16ae18283328b13 0x7fe10081ff084d)))) (q (q (q (w 0x1d2100c18f0471 0xc1418e4075832a 0x16b604884fc832b 0x10e4062830d0669) (w 0x16c606280088b5f 0x129a1cdc23b0735 0x762253c4bf09be 0xeb22d9c02f0062)) (q (w 0xdfc1d945b5880e 0xfb413283ba8b6f 0xf341e285308b73 0x103c21181b88b77) (w 0x103c21181bc8b7b 0x170621981948b7f 0xeda10dc21b0001 0x170e1bf83cf086a))) (q (q (w 0x6f2116c1f50459 0x7622e2c4310232 0x6160d181c1030a 0x7022e3c37d0755) (w 0x61411645c9886e 0x7e4213422d8382 0x17361be83ac8b97 0x10ec22445cf84d6)) (q (w 0x68c11681ba8ba3 0xf941288392845b 0xf961bf83b084a3 0x92c158856f0951) (w 0x4c0b8811a8953 0x5c619e85c08027 0x168222fc42908bd 0xf042e7456f885e)))))) (q (q (q (q (q (w 0x118e23180008783 0x222cc4590001 0x12440af400188c2 0x57e24a815e88c3) (w 0xac20d0c49f0341 0x12d415844918966 0x127e25c82b0892b 0xac2259c4bb0561)) (q (w 0x131c18142b1897a 0x124626e84908607 0x118222cc4df08b1 0x137c24a446189be) (w 0x122e26d848a892b 0x57a000c4d50001 0x135424f415f89aa 0x12ae26484aa893f))) (q (q (w 0x130a257c4c9095d 0x132423144b58992 0x12ce26484b288c7 0x123a243c4a3090d) (w 0xc033448f8946 0x41c2a981b280cf 0xf341e4852e8947 0x12ee21b83b68973)) (q (w 0x10b40d181130379 0x14441e3850a897b 0x149c1e385208987 0xbf417d856c898f) (w 0x6dc07f838a8993 0x161226ac315080e 0x53226dc1230252 0x29c2c344dd823a)))) (q (q (q (w 0x154e1b0855a89bf 0x71606781c502a1 0x11ea225c44b06ed 0x168605c855b8002) (w 0x54404a80870046 0x2ac10d45c1819e 0x173e0678095010e 0x173c01e80370435)) (q (w 0x67c0e445d3810e 0x47c24945d5814e 0x17661b083748baf 0x57e108815f0941) (w 0x124a000c00108e9 0x87c11181c508ba 0x20c11c820f046e 0x5be0b7815e838b))) (q (q (w 0x93a108c3530571 0x20c231424f86ae 0x11d620281c688bb 0x137a250c1250395) (w 0x5413044df8156 0x10cc075831f058e 0xb1e19d831a802b 0xcc22edc4630909)) (q (w 0x31c2d843318866 0x5e40bd844e8b63 0x5e40bd84528bbb 0x53c01184548bbf) (w 0x2540438385019e 0xbec17783150086 0x132c2668491096a 0xdd415f82cd07c2))))) (q (q (q (q (w 0x5ac07b838586f2 0x125425f44b5851e 0x12fe0c782ee892b 0x6dc0df81a303d1) (w 0x33c011814e8997 0x131425f44cd806e 0x132c07f84cd0436 0x51c0648219010e)) (q (w 0x11a41238245051e 0xdd4166842d096a 0x13ea123c0f706f2 0x125417744b58122) (w 0x91e12384b4892b 0x12fe234823f0a15 0x5ac15f84910b51 0xe1417d85828923))) (q (q (w 0xdd4166816b0922 0x91c07b84bf06f2 0x5dc23a85dc848f 0x5240e3438582f2) (w 0x11d61c3838d0812 0xae20b5c16b07c1 0xc841a983e184f2 0xc1419d824f0636)) (q (w 0xcca25fc42d0a46 0x10e428683050676 0x16a42b284be8b53 0x52c0a480cf014a) (w 0xafc1c3838d0812 0x63c1478495057a 0x91c166835d06c2 0x52e07b837506f2)))) (q (q (q (w 0x133405c847f0561 0xac411084988173 0x132c102818b046a 0x1e405c80ff02ce) (w 0x142c02482e9019e 0x10b416681470192 0xaf423a40b986c2 0x91e24a8491044a)) (q (w 0x89423a82430ad9 0x33c24880790156 0x2e4123804905d2 0x52c0c78361059a) (w 0x2e607b837906ea 0x7320a5c4090759 0xbba123c17902ee 0x40514475894e))) (q (q (w 0x28e07f84ca8003 0x171a248c0250759 0xe2224cc17b02ee 0x8c248438986fa) (w 0x126e2c3849a8923 0xb1a124c2bd0491 0x10fc22842c7860a 0xb1a25fc221094f)) (q (w 0x9f41d842c78866 0x16a61be8490899b 0x8d22f0c305063d 0xb3c22645e3840a) (w 0x22f2c36706ee 0x5c004400180f2 0x17a601b859c8bcf 0x53a05cc0b90a21))))))) (q (q (q (q (q (q (w 0xf40a945eb801e 0xcec2a0403d8212 0x8c00045ed860a 0x54a000c151019e) (w 0x17be0a380c90146 0x11bc1a2806101d1 0xbb42c3821b0562 0x1e408182e905ca)) (q (w 0x5441bc83750046 0x124067803d02a6 0x161c2604061840a 0xdc02182ef010e) (w 0xaf415f846881d3 0xc5401184c8868b 0xd1417280cf02a2 0x12411f8095053e))) (q (q (w 0x11be1b3845088d3 0x92612482bd08e9 0x5341c6817d02dd 0x89c0af416f83da) (w 0x5be0f6816f0206 0xdf424581c50261 0x5341c5817d0926 0x5bc10780a3046e)) (q (w 0x17bc01b80430492 0x8e411b820503da 0xf40a381af0192 0x10b41bc8375059a) (w 0x18400040a38172 0x10b405180490bde 0x605c803d035e 0x1c201ec43f089d)))) (q (q (q (w 0x40c08f806900c6 0x10c0a981510122 0x1154177847108da 0x17a404384c508b2) (w 0x1702021c0950ba6 0xd14166804301d2 0x11a404a837906ea 0x144407b80010172)) (q (w 0x10e26c83f28003 0x600083c90a21 0x1860c5818d092d 0x18e1fb813b0765) (w 0x8da000c0010a1d 0x83c24b40698446 0x24601285a080e3 0xc52051c4bf08f9))) (q (q (w 0x110c22440b985f6 0x47e2b481c881d3 0xfca0b7c2430535 0xbdc18a41c589ae) (w 0x29413283208487 0xb361fa82b88493 0xbbe17882f30571 0xc6c18e82c304c1)) (q (w 0xe2e1fb83b885e7 0x10fe1b383610965 0x12da034c18b00d1 0xdda221c36706c2) (w 0xfb4229446985ca 0x11c60ce81c688db 0x159223ac2e906f1 0x99419c4405880a))))) (q (q (q (q (w 0x10841db44c1814a 0xc1419844c58672 0x132613e83208663 0x147628e82630551) (w 0xaaa08fc225023d 0xc82027c04f05ea 0x222b4c27f018e 0x10940df45c1861a)) (q (w 0xb441bb40138026 0xea22e9c2e50532 0xdda2f7c2cf0596 0x4ba2f8c0f505da) (w 0x3cc1ba45f38166 0x17de11282348beb 0x22146c2dd0519 0x30c19942dd80a6))) (q (q (w 0xccc16c828a8bf3 0x14641e1851a8bf7 0x5c1c7811a8a33 0x1154252824a871f) (w 0x146e2da8538894b 0x16d61f381170729 0xcd22fec37f0729 0x2b410d45ff860a)) (q (w 0x69c2f340a98152 0xc7c300c1b70376 0x18161b285f48c07 0xcd213dc27b0761) (w 0x10d42a04607886a 0x1826129831c8a83 0x182e21583590891 0x183619982d90669)))) (q (q (q (w 0xc7618d82c30639 0xc82307c18f046d 0x49c2b54285850a 0x182621786088ad7) (w 0x155a127c42b049d 0xdd2308c305067a 0x94c039461381da 0x69c18680808c2b)) (q (w 0x3041424617817a 0x18661128232850b 0xe4a30dc30d0a81 0x8d230ec25306fe) (w 0xb5c153461f81e6 0xa9e060832100a6 0x154230ac3410c29 0x10841c94551867a))) (q (q (w 0x37602980dc8c43 0x762311c43903b9 0xad41b646258272 0x16ae21c85aa8c4f) (w 0x6f2314c3fd0729 0x6f2315c1a30862 0x72a316c431022a 0xa1c2e0462f80d6)) (q (w 0x170621a83210666 0x6e608a81a50371 0x18c609a819302b1 0xcaa0eac43703a9) (w 0x10d42f6463385f2 0x15de21b85768bdb 0xea41d6817f0259 0x18de07c84e08c6b)))))) (q (q (q (q (q (w 0x3a231cc0f709d5 0x86a10ac165042a 0x37a31dc08b013a 0x9d206fc05f0682) (w 0xd942ae463d8596 0x31c2a5455d844a 0xcc619d83308a97 0x16da25ec1df0979)) (q (w 0x150c19445b78276 0x13361bf84cc8c7f 0xdc21c5c1350715 0xd942bf42918522) (w 0x16de21b85b68aff 0x97a05ec0bd0c35 0xcfc2a0461b802e 0x154621985508a83))) (q (q (w 0x178205ec33f0179 0xefc2e646418866 0x16a61df85a88b9b 0x18c22a5c4390a95) (w 0x10c40dc463187aa 0x18b60f2862c8373 0xe221c5c3d50715 0x10cc3014389877e)) (q (w 0xed420a83b88c07 0xee60d3862c876b 0x139627283bf09cd 0x146222ec08d08b9) (w 0xdc0a744e78b76 0xbe42c145198252 0x8461ab82108c5b 0x71a161c2c30c35)))) (q (q (q (w 0xeaa1abc1ed03de 0x5e60bd81790b1e 0x27a2c7c0510011 0x43204fc45508e6) (w 0x2bc317410d82ce 0x18be1b2850e8c37 0x7240e38023016d 0x10f41b4844c8c87)) (q (w 0x191e25882748c8b 0x103e2078421063d 0x4ba324c0a50651 0x14a2325c463091a) (w 0xdb2293c527077e 0xf4426643498692 0x11ae22a846a87a3 0x182085c5db0215))) (q (q (w 0x133611a8239043e 0xc3421c80c50665 0x19360f081848bb7 0x42a2d5c0c30b55) (w 0xc9a085c1b3001e 0x162a1b5c36b04ce 0x1e404f464f83be 0xd8c1af84b68ca3)) (q (w 0x194e0bd83f286bf 0x15b22e2c1e10b89 0x10dc3124655847a 0x9541a080728c4b) (w 0x95607f839a80e7 0x5421cdc1270c35 0x86c323461b824e 0x77413285948c8f))))) (q (q (q (q (w 0x195e05883288b2b 0x73232cc53f038d 0x196e2e68325864a 0x8da32ec05d0555) (w 0x52c2b2465f81ee 0xcfc32e4661824e 0x146e135851a8cbb 0x71a025c46b0095)) (q (w 0xe6a0a5c1270296 0x19621cdc1270cb6 0x1240a9446b86ba 0x198e045845a8cb7) (w 0x89433083250cb1 0xc41454325824e 0x19960d882388517 0xc52333c22508a5))) (q (q (w 0x41c0d9466985f2 0xd9c1f7844c8cd7 0x40c0c681528cdb 0x4a413885cc8cdf) (w 0xfc01c849a8b9b 0x88401e449b8322 0x19ce024829e8ce3 0x19d609784610911)) (q (w 0x19de1138221092d 0x190a33cc4010755 0x3e4307455b8ab6 0x190e21483948c1f) (w 0x54233dc09d0b0d 0x94328467d804e 0x194617c81db064e 0x39e11b80e70465)))) (q (q (q (w 0x5f40f6816d092d 0x8e40a8815308c6 0x32c06680ad046e 0x86c138832a82db) (w 0x74319417d8152 0x7b6094827102a2 0x6840f981ef0465 0x7ce122831483df)) (q (w 0xcac1688343096e 0x25417c816d03b6 0x161c0f7840d010e 0x21c04a82f908c6) (w 0x12fa0b6c37d03da 0xfbc24b82b106d2 0x5ac1c481490b8e 0x6340be8463099e))) (q (q (w 0xc9a0b5c5cd0316 0xdc33e417d8c7a 0x2a6054821b0656 0xbe40b681f302d5) (w 0xde20b5c087012a 0x161c1ba835f068a 0x191a0b6c0f7015a 0x33c1b180370092)) (q (w 0xbe40b681db0656 0x2540d7816b01ee 0xe6a0b5c505010e 0x18b4323416d844a) (w 0x7b6043809505a2 0xdc0e6823102a1 0x5b40f685e9024a 0x2bc0ed82f90b26)))))))) (q (q (q (q (q (q (q (w 0x4c2057c16b0a0a 0x4960a7815302ee 0xcac0b5c027029d 0xdd201bc0ad006e) (w 0x7b60ed816d8196 0x2b6056858706bd 0xc5405682bd06f1 0x21c04a81ed05f2)) (q (w 0x43401b40ad8196 0xde24380a90436 0x53a054c225089d 0x1214093861b021a) (w 0x92a0f7c4630c8e 0x33c1bc8049057a 0x2b401b84ad01ee 0x6bc0578095010e))) (q (q (w 0x54201bc2f9062a 0x1412056c14f021a 0x68201bc597006e 0x12bc0e240af88c6) (w 0x7842ac410d84ea 0x71623683b48343 0x91624684650169 0x92e12082670ad9)) (q (w 0xeda133c1f10819 0x2c2f54271827a 0x2c007815284eb 0x496244812485a3) (w 0x8aa1a1c09d0cc5 0x8ae08381970202 0xd0e19380250685 0xd7e1f183d9072d)))) (q (q (q (w 0x5321b1c07908b5 0x82c10380610bae 0xc521b4c1970366 0xe2617c83270522) (w 0x27425282bd06e1 0xc9c012831500f2 0xe261c481db05f2 0xdd400880f30ca1)) (q (w 0xe6e01b82f9062a 0x1196012801106c5 0x7bc1b980f10095 0xa4425282af057a) (w 0x44012865108ca 0x76c03c8315064e 0x12e1c4803705f2 0x118c2c3836908b5))) (q (q (w 0x76c17c8327004a 0xdc083809d0116 0x92a01bc39b0096 0x5aa025c23d04da) (w 0x740a740f18042 0x76078832b0046 0xa6a01bc365006d 0xe4a078c26d0076)) (q (w 0x12c323416b879e 0xdfc0b5404b8022 0x7be0ce826682d7 0xda111c223092d) (w 0x124431a4037828e 0x660328018847b 0x6cc08581670465 0x81c105849680cb))))) (q (q (q (q (w 0xf6c1f183968467 0x13ec07d84e08497 0x10c408a864e81f7 0x9b62d684ee84cf) (w 0x1892148c1e30a11 0x123c02142af8346 0x90432a4043825e 0xe9c0bf80428483)) (q (w 0x894229865905a6 0xbe41938025006e 0x25410d403783b6 0x6041f9432b810e) (w 0x442bf83628303 0x76c17c8327004a 0xd9401b83650cd2 0xd941a181da806f))) (q (q (w 0x13aa0edc2f9012e 0xfdc1d94343896a 0x64c099815886d3 0xdce10c81b682b3) (w 0x6e42de845f02c9 0x55c0ad81830426 0xe2602b858e8373 0x6e61c481150371)) (q (w 0x6ec0db81a50a91 0xee41ed81b88713 0xe6e1f683b48373 0x221dcc2250631) (w 0x60c0a2445f8b66 0x5f60be8370828b 0x88a1cdc2650735 0xda40b2421f843e)))) (q (q (q (w 0x416082822a8447 0x8ae12b81190731 0xbe40be863b0961 0x14441e4850482fb) (w 0x11b6214859088cb 0x9ea025c2d30095 0x7422d427b87ea 0x11041aa8448803b)) (q (w 0xe6e08e839a86ab 0x17f2220c06302c9 0xb9c1bb445b879e 0x1216231823286ef) (w 0xc42243c1050365 0x15dc101807f06a2 0xec0a8407f8352 0x80e21a83d08353))) (q (q (w 0x17121a8c33d0b55 0x77c15743d18346 0x8ae218822a855f 0x9ea031c43700c5) (w 0x10d4262427b87a6 0x6e60f281b8891b 0x562095c12b02f1 0xb1413082a50546)) (q (w 0x46c0d281650636 0xe44301800302e6 0x107c2248425063e 0x6dc21683590376) (w 0x181428141598432 0x3cc07b84e882e7 0x9861b281ec82f3 0xe22151c0f30bed)))))) (q (q (q (q (q (w 0x119401b42a58426 0xe462cd83928713 0xbe41c483e306fe 0x107e2168037077a) (w 0x7b427683c509f1 0x7ac01b841f06ca 0xca4012817c83d7 0xd942b9817d85f2)) (q (w 0xe6c22941ed85f2 0xe6e1b285730cb2 0xdfc1c9823b0cd1 0xef41c483e30852) (w 0x9ec15c441f806e 0xa8615082c084f7 0x139c14781ed0a3d 0x76c28a41ed806e))) (q (q (w 0x70c0f081ed078a 0x7b601b841f03d6 0x154c229804b0629 0x9429482250162) (w 0xbe41b283290ae6 0xe8433385148097 0xd942b9804b078a 0x79c0d7803705f2)) (q (w 0x2c60f5841f03da 0x147a0f5c2250735 0x5f601b83a102fa 0xe4420a842303ad) (w 0x145a0f6c3e30852 0x7b41128529078a 0xef40be8453043a 0x139c14783890162)))) (q (q (q (w 0xd9419480a50ae6 0x5f617c8037083e 0xef41c984150459 0xe241f184290162) (w 0xdc1b28329014a 0xbe42cd817d05f2 0xe8433385168163 0x15cc058804b078a)) (q (w 0xdc17c841f06ca 0x2c613286328097 0xfb40ee821d08a5 0x2941db83b50846) (w 0x10dc2b9832904ca 0x5fc325417d86ca 0x8942bd84530746 0x15cc0ed811f004a))) (q (q (w 0x51c01b82f906ca 0x141c045809d0096 0x7b621682a483b7 0xa9627b83bf09f1) (w 0x2940f680b10715 0x12c0ef82af086e 0x98427740b183b6 0xdc1de82f903d6)) (q (w 0x17c0f584c684c3 0x9840f281ed0c62 0x12c01b83bd05f2 0x1402058c0b103b6) (w 0xa940d08173077e 0x76c01b86050afe 0xe8c28941738162 0x149c11286590ae6))))) (q (q (q (q (w 0xbe4058836502e6 0x166c1254037806e 0x12c17c8037022a 0xefc298403783b6) (w 0xf0c29b404b878e 0x42a025c04b0a5e 0x4c2058c15d040e 0xdc286410b803e)) (q (w 0x57610380608263 0xfb41da839d0b29 0x100c209844d043a 0x5ce21b836502fa) (w 0x5ca038c20900e1 0x7520bec13907aa 0xfb410e83bb0846 0xcb431f841304ca))) (q (q (w 0xe6a0eac4370652 0xcb20edc3650826 0x72e05981cb004e 0x7ae1dc85f30af5) (w 0x54a0f6c0410b0d 0x96415c424b831e 0x5ce09c817284b3 0x492130c0f70469)) (q (w 0x19940a9412588b2 0x8d411080608583 0x122c0f542f98472 0x52409741eb8926) (w 0x83407381b3070a 0x116423984890142 0x15ec112819708aa 0x115423980a081cf)))) (q (q (q (w 0x5262bf84ea8143 0xca21c4c3010cad 0xd8e05083630602 0x104c22985b9064d) (w 0xe4605984a08717 0x65c0d9800f01cd 0xe6e214845a81cf 0x94c1ec86210c11)) (q (w 0xc5a1cec42b07c6 0xc5e2158353060e 0x93a1d0c1270781 0x1c4266424f8682) (w 0x62e0c582368747 0x13ea034c0690745 0x10433743a381e6 0xfcc268845908c2))) (q (q (w 0x114c32c836b02fe 0x8941c480b30826 0x10625f83a1023e 0xb72023c0470495) (w 0x1cc18d80d70612 0xb4c08640738682 0x71c2b983a702fe 0x2cc20984530a7e)) (q (w 0x4361b2855d044a 0x62a0e3c2d106c5 0x8a4243418b844e 0x92e0cb83910712) (w 0x6cc1c884a70209 0x4160cb83890496 0x1ac06580110039 0x41c335840b0336))))))) (q (q (q (q (q (q (w 0x1922008c1050946 0x4c075401d85ee 0x740394013802a 0x71a00ac3410636) (w 0x41c2b88153003e 0x8641ac8012803b 0x18400e850709f6 0x125414784bf0082)) (q (w 0xdd41b880ed01f2 0xf2421580370966 0x4e2fa80c90a0a 0x13640a6848f0215) (w 0x167c1f981030cde 0x424057401d8a8a 0xe9c206814d00f6 0x8bc008801d06fa))) (q (q (w 0xca419380250462 0x19141ba82270a8a 0xbfc25f843d0aa6 0x4628283c90026) (w 0x40c200837d0b3d 0xafc15e8387071a 0x14141e4801106e2 0xb3c2a185728023)) (q (w 0x4600883710596 0x44009c3230c5d 0x8e2008c5110292 0x113200ec20f031a) (w 0x100c20980418302 0x1ce07f845a80d7 0x9ac203823d0659 0x1cc0a940af8a72)))) (q (q (q (w 0x1ce13582950a06 0x1ac2a284910169 0xcb420184070602 0x12fc0308073064e) (w 0x116c289406b89ae 0x12fc030815301fe 0xf8c215826b052a 0x3c40f6829a80e7)) (q (w 0xbdc180831f0476 0x12cc25b8073064e 0x10ac1b882e505d2 0x71a039c0110a0a) (w 0xdc22885450462 0xca401280f301ee 0x2d621e82ff064e 0x1ce28285a700e6))) (q (q (w 0x12cc24f847b00d5 0xdc416482e9016a 0x10ac03983590422 0x14142d380f701e6) (w 0x1ae285801107c6 0x1ac039c3410739 0x4c2d386390022 0x140c30e84fe80d7)) (q (w 0xf141e6837501e6 0x1ac1de842b0a0a 0x142a05ac01107c6 0x185428280eb879a) (w 0x1ac00880b506b2 0x144a008c3650292 0x7aa035c50902fa 0x894105845302fe))))) (q (q (q (q (w 0x2d625f80e70af6 0x5fc29c836b0085 0x196422984130166 0x440a38225023e) (w 0xc041224043821a 0x14e4057853d0046 0x29429e40af8a36 0x78c0be80d50a26)) (q (w 0x3b431b850900b6 0x51c057806a8167 0x10e02180c90022 0x13ec1ac80150a15) (w 0x10c1ba80ed01e6 0x2fc06d40158856 0x17c1ee82ac8087 0x37a035c2530682))) (q (q (w 0x4c00a40af81da 0x560ac85068027 0x2ba05fc42104a1 0x13aa06fc50b0522) (w 0x1442009c57f0026 0x8940ed40e7877e 0x13c4129835e81e3 0x4428881b9022a)) (q (w 0x41600983c3077e 0x3c600983bd01e1 0x1d4155802d0519 0x13941a0805f05ea) (w 0xb61de804b054a 0xd940e583890169 0x51c01b851f032e 0xf0c08640758022)))) (q (q (q (w 0x4c2d380f700ea 0x13bc1e180de80eb 0x13e205ac0f70a52 0x2d403a81050372) (w 0x4c0088323005a 0x169c07c80f701da 0xb40788508805b 0xae405f824e805b)) (q (w 0x1ac18b82a905aa 0x94c215834100be 0x78c05785a680d7 0x4401680130096) (w 0x12c2bf82a48097 0x2cc2d3404b8026 0xd9401680110386 0xf0c27840758a16))) (q (q (w 0x169c07b80af89f2 0x13a203ac01300ea 0x181420783590afe 0x1d4129806b0726) (w 0xf8c00983bd0856 0x5ca025c0110096 0xb40258013077a 0xfc0b740118022)) (q (w 0xb60cc80b08027 0x1502025c0790141 0xf141d4406b8186 0x1e61fa83e480eb) (w 0x4fa006c00d0299 0xc61d983b10062 0x28606784c10539 0x2c601b80110a19)))))) (q (q (q (q (q (w 0x2ce15583d904c5 0xc8419a834d06d9 0x2fe00580ce816b 0x33c00f80210759) (w 0x31404040df8b52 0x8da040c30d0356 0x7c2c240f1848e 0x73405f80cf033a)) (q (w 0x7e2ea80f10392 0x2fe29280370a45 0xa62078c3e30735 0x156a082c5ef04d2) (w 0x2760cb808b013a 0xf2084c08b0cf5 0x254231403d8452 0x21422c410b810e))) (q (q (w 0x47e07c8200821b 0xab203cc28300f1 0x8c067413f85de 0xe42ce414d8072) (w 0x5be1e6865a82b3 0x1e20b9c2bd0499 0xe42c34079886a 0xcf4197403f807e)) (q (w 0x10e42fc417d860a 0x6662f382a88303 0x1e20cdc2b30c4d 0x1042284079879e) (w 0x6e607b82388083 0xa6414f802104ed 0xd9c1728370838f 0x72e14386068393)))) (q (q (q (w 0x7620f5c0f70bed 0x6ae21c81ab018a 0x8da0f6c4350665 0x7c0f5820182d2) (w 0x83e07b8225003f 0x183a114c44306e9 0x37c2c2422f844a 0x43211cc37d0932)) (q (w 0x9f40cc410d8126 0x9c20ccc33f017a 0x119a11ec4370502 0x7460d181bb03a2) (w 0x4ec2db818703b9 0x9441444187886e 0x12ec16d82458572 0xc34003843106fe))) (q (q (w 0x73c0dd4247861e 0x97a0e7c1a303ea 0xe641ca82c504f6 0x10dc03f85c9036a) (w 0x1074002843106fe 0xc3c03e830d0612 0x73c12383b2800b 0x10c41bf8437000a)) (q (w 0xb6c0628244800b 0x1c25d83b303ba 0x1421381fd088a 0x10c421b837f0346) (w 0x109c0ff81f903a2 0x68c1bf8437000a 0x16d40b240058862 0x14218837f0276))))) (q (q (q (q (w 0xe540ba81be800f 0x88c03ec431022e 0xdfc21b8005000e 0xc442e540058346) (w 0xf9c15b81bf02ca 0x46411583950512 0x4f400484310006 0x10dc1d983b10b6e)) (q (w 0x1e00281a306fe 0x1f60d1837f00f9 0xad412f83fd0725 0x7740fe84270622) (w 0x8f409e84bb005e 0x10c40d1837f086e 0x140048007000a 0x18a203fc07d02ca))) (q (q (w 0x10c41bf807f0232 0x8ac144407f800e 0x61c25d802f0012 0xdfc03f813b07f6) (w 0x1e00380050346 0xae203fc4310b69 0x109c183825907d2 0xa2401781dd03fa)) (q (w 0x59421881a3075e 0x1c1bf806300fe 0x22017c3f5086e 0x15bc00441758232) (w 0xedc09ec13d02ea 0x1c1bf8005005e 0x4f41d9402f886e 0x10dc003800506fe)))) (q (q (q (w 0x8f41158008800f 0x141bf8007005e 0x1241e6829a800f 0x10dc1438270805f) (w 0x2412d82cc827b 0x61c0ba8398830f 0x4ec03e81650ace 0x68c21b83b70762)) (q (w 0x1c09e80050862 0x159c220413b86fe 0x4641cc825b0572 0x68c21b807d0012) (w 0xdfc09e80050862 0x16003813b0506 0x12003c30b0af9 0x85c0df4005879e))) (q (q (w 0x3c203ec431022e 0x4ee1f1816b0586 0x4f61f183d90c85 0x8e206fc3bf01bd) (w 0x39c2894175877e 0x14841e1852881cf 0xecc0c18030830f 0xf14289403187fe)) (q (w 0x4541508030839f 0xdfc21a83b10232 0x10c41e7816b08b6 0xdc00885348063) (w 0xa740b9829a83a3 0x77619f84c882e7 0x3720fac27d0cb9 0x158206ec0c1067e))))))))) (q (q (q (q (q (q (q (q (w 0x117403841f98346 0x83c0558563070a 0x12120fec0f703d6 0x136432941ff8126) (w 0x19c4237812f091e 0x5a40af81f106ae 0xe1410780ab03fe 0x7ac11285d50ac6)) (q (w 0x1902097c1fd01ee 0x10bc22d41ff86b2 0x198412481cc841f 0x85e1128127078a) (w 0x8940938405089d 0x8a623a82288447 0x1fa020c43d0081 0x168a03fc37f079e))) (q (q (w 0x3bc114808d09be 0x72e06081ca81df 0x65621986010329 0xce2114c42f0bc1) (w 0x4c4287423987c2 0x8f6008850e8263 0x9160c5823305f1 0x1432000c0010a0d)) (q (w 0x5340924247812e 0x24c02483cb0b02 0x912083c107010a 0xa0c1da41258966) (w 0x69c0df414d87ea 0x15ec011809c8493 0x93e112824b8772 0x15ec052811d0919)))) (q (q (q (w 0x65428342518772 0x94e26a8506832b 0x141a104c20908f9 0x9e415341bb8376) (w 0xf8c12c816a84b7 0x69c283425f885e 0x9ae06085ec834f 0x141a087c10f0a0d)) (q (w 0x70428341bd837a 0x6fe0df85068383 0x141a0dbc1b70a0d 0x10cc2834271885a) (w 0x9ee218850684ef 0x141a0f2c1e50a0d 0x77c28341138226 0x7860f0850683bf))) (q (q (w 0x141a0d1c1a30a0d 0x45428341a5834a 0x45e08b8506822b 0x79a08cc1190a0d) (w 0x6d428341af835e 0x79e10c8506836b 0x141a10cc58b0a0d 0x84c283417182e2)) (q (w 0x6160c285068427 0x141a140c5bd0a0d 0x12f428342898b7e 0xa462658506851b) (w 0x141a150c2c70a0d 0xcc428342a58c2e 0xaa63158506854f 0x141a156c5510a0d))))) (q (q (q (q (w 0xf4428342b38c9a 0x6860d08506856b 0x141a116c22d0a0d 0x99c28342af855e) (w 0xade1b9850684cf 0x141a15cc54d0a0d 0x14283422b8456 0x1f603e8506800b)) (q (w 0x141a018c0310a0d 0x7fc28341f983f2 0x926124850683ff 0x38a03fc07f0a0d) (w 0x7840e040e38696 0x187c00e86768383 0x215fc0f30966 0x30406b42c3800a))) (q (q (w 0x19d2162c053067e 0xb601680650416 0x2da032c3d9027d 0x15940e68025033e) (w 0x11e409383c50296 0x9611284930b12 0x4fe1ce833b0479 0x151a0a5c0210435)) (q (w 0x1401842c782ce 0x92e04b824a8063 0x19e2100c2010469 0xce2165c5dd02ee) (w 0xb3621c830d018a 0x8e2ba80230631 0x12a2167c38500e1 0xaf618a82bd012a)))) (q (q (q (w 0xce20d4c3cd0351 0x52a068c32f01a2 0x52e14f82990016 0xa640058021013d) (w 0x29c22b400b853e 0x27e0ad85048043 0x1412059c0b304b5 0x170c2dd4115822a)) (q (w 0x10940dd415b8972 0x2f428941bb8822 0x69c0de42d18012 0x6f62a7851c834f) (w 0xcd2159c0c30565 0x30406d802b0376 0x14602885048377 0x12a0abc1570a09))) (q (q (w 0x2c4287400f801e 0xb4e0d083a28097 0xf1423280050a25 0xb4c31c42d58a0a) (w 0xb6e09f850a85a7 0x79c1a185a30a1a 0x3240008119037e 0x31400480b104e2)) (q (w 0xb4c0d180a5018e 0xb7628280b10a1e 0x142c15e82f70471 0xd9c19582b105d2) (w 0xde4286835d06c2 0x143c1ad835906ea 0xd7411c42bd8162 0x168c1ba82bb0a16)))))) (q (q (q (q (q (w 0xcac2ec85a10562 0x21e2878095010e 0x6241ff83f90429 0x142c339816f05c6) (w 0x4fc11d8259071e 0x19b4043850d03fe 0xaf4224841d0876 0xd5414880ff0a32)) (q (w 0xe0c282827103ce 0x324058850f07c6 0xbc1bd8254810f 0x168413784910a32) (w 0x143409f850b0b46 0x13ec1a1808d0106 0xf8c03e8513010e 0x70c16e80010586))) (q (q (w 0x9c406482d30346 0x1414058850f0872 0x6b40b2407d85aa 0x864133810f0702) (w 0xc340c282af0426 0x152c1468009018a 0x143c21c807d03be 0x1f60d182710162)) (q (w 0x20e2928011017d 0x21e2158211063d 0x92204ac3df0a09 0xcfc12d40bf84ee) (w 0x6602a8018818b 0x19202ac4290275 0x5ec165406584ae 0x5be13b81be8277)))) (q (q (q (w 0x37a04ec0970139 0x43c28240df86fa 0x5ee1ed8504821f 0x14120c4c3d50a09) (w 0x64c28241ad87ae 0x16e02d85048327 0x141202fc05f0a09 0x134282405780ae)) (q (w 0x44e0898504809b 0x14120f1c1e30a09 0x4cc28241df83be 0x4d609a85048267) (w 0x141209cc1390a09 0x4dc28241118222 0x7960f28504826f 0x5020aac1550a09))) (q (q (w 0x51c0a14141828e 0x46e0a3811a8287 0x6ba0f4c14703d1 0x4541cc4147828e) (w 0x220d7c17b04f6 0x6ae0f180570356 0x7fe02f80950555 0xe2a10cc01109e5)) (q (w 0x74c0ec821d0846 0x10dc09c81d5014a 0x50e2b4814283a7 0x17fa0eac05701b5) (w 0x4e420b41d98bf6 0x1ae0f180c300d6 0xa2a10bc46b042d 0x44c0db423985b2))))) (q (q (q (q (w 0x76618281d88227 0x8b2124c1390355 0x55a12ac27703c2 0xaa20a2c09f028a) (w 0x87c2384157822a 0x176a12dc18d00c2 0x6ac00485af0472 0x34e028805701a6)) (q (w 0x4d60c4813506d1 0xe5a018c3e30061 0x83a0d5c17b022a 0xe52107c11107ce) (w 0x44621483eb0222 0x7e205dc0bb0459 0x31e0ef8137018e 0x13ea09bc1df02ad))) (q (q (w 0x108c0df41578136 0x27a11cc27b072a 0x1bc11b409f8326 0xac425985cf043e) (w 0x1be17580f705ce 0x57611b815d0469 0x1682094c1290351 0x6942b342678922)) (q (w 0x33424180ac834b 0x542010c2750042 0x30c0e0400d801a 0x33601d8240815b) (w 0x6520e0c2f503e9 0xcf415684470376 0x7d6022849a8377 0x552095c12b00e1)))) (q (q (q (w 0xb020aac11502f6 0x87c0ae42758092 0x17a40c680a708c6 0xf3407b82750b46) (w 0x96411440a78126 0xc1419e831c82bb 0x30c06a421f84ee 0x3ec284822983c6)) (q (w 0x9d402d84e084eb 0xbb40728323049e 0x91c28684eb06f2 0x91e28681570a16) (w 0x1384284805b0451 0x3e40768323049e 0x143404b82470c72 0x3e6112824a80b7))) (q (q (w 0x3e2088c1110429 0x6c402340f98646 0x9bc1204047823e 0x35401a829f053a) (w 0xdbc09240d58116 0xa72092c36105d2 0x90a066c299019a 0x99413780d10482)) (q (w 0xd8409280d5019a 0x3460e4808b06ba 0x12dc03081290211 0x42424040d58966) (w 0xd1c11880e10252 0x35417d843d0aa6 0xdd425f837105d2 0x3ec04581c901a2))))))) (q (q (q (q (q (q (w 0x11c27040d1808e 0x3fc00c404780b6 0x6c0138009029e 0xc5411d82410526) (w 0x99419c82cd05ee 0xd741b08125019a 0x28a00cc0c30872 0xec09081530202)) (q (w 0x12dc03081090352 0x54a00dc4bf0966 0x167c11882970202 0x6c21e85530172) (w 0x641ba837105d2 0x344023808b0392 0x30c21c80e500b6 0x100403a40198a12))) (q (q (w 0x6e33683ef04d2 0x55c28580190b19 0x13aa00cc50d01f2 0xdfc08840278186) (w 0x50201dc18907c6 0x2642ad40478306 0x7fa03ac1970112 0x22619f82f104f2)) (q (w 0x22e091813b02a1 0x74a04cc20d0545 0x8c33a40a383c6 0x17c41ae80a08173) (w 0x71c0a584b08143 0x3d417680a0819b 0x34602d85328143 0xa6a06ac12f0a11)))) (q (q (q (w 0x102048c0cf0122 0xfc26984b70886 0x174c06682e90122 0x24c04280870476) (w 0x53418281c301ee 0x35428981890272 0x106287828f00b6 0x175401181770059)) (q (w 0x65c112857b0ac6 0xea016c3b90196 0x13f41bf8359026a 0x10ac047802d098e) (w 0x144c21a83c7051e 0x15e4003402d8082 0xdfc107815d00c6 0x10ac09c814d086a))) (q (q (w 0x4e40a682110986 0x144c1de828f005a 0x342003c50f0082 0x5241478007012e) (w 0x2141268090800f 0x9942e1402d8956 0x8ec0a7802f023a 0xf8c078816b01fe)) (q (w 0xbe02483cd0852 0xee00380a70a11 0x24c23a81070059 0x12418980f7048a) (w 0xa3c00c81c3079a 0x143c003803b079a 0x11405040078292 0x4ec113865e805b))))) (q (q (q (q (w 0x7ac0ac84848077 0xec07b80850126 0x12ac12640418786 0x19dc23a809102ea) (w 0x6e413081f50442 0x3dc0428093012e 0x11602083c30076 0xfc13780df02e5)) (q (w 0x8cc24984ab08c6 0x24c04b8045040e 0xf0c01d80f7010a 0xeac14a844a808b) (w 0x434244812d0c6a 0x33a01cc3c30072 0x6cc204803904ce 0x82c10081b902ce))) (q (q (w 0x2140498041008a 0xe61e1803b01ee 0x12ac231826f02e5 0xe601c80068077) (w 0xe41b2816d0a79 0x169401d4039800e 0x1241e184db092e 0xee0428093012e)) (q (w 0x106103822104c1 0xec080818d0cb5 0x1241e1808b0082 0x12ca003c039000e) (w 0x11d42ec843f08d2 0x1e00384ea8073 0x186201dc0f30071 0x97a020c20b058e)))) (q (q (q (w 0x2e42bd404580f2 0x10fc1bb4049844a 0x712031c23308fa 0x15ec128811d06ba) (w 0x1c2854085844a 0xcec2ab84fa800f 0x25c047850d060a 0x5242874007800e)) (q (w 0xdc2954007800e 0x1c27540878a5a 0xde01b8218800f 0x8c00380c900e9) (w 0x3640034075844a 0x30c12480da8117 0xc140e5850903c6 0x23e003850f067a))) (q (q (w 0x1c1b280a30105 0x6ca047c08f0646 0x3e00380c9001e 0x18bc19e830503d9) (w 0x1240bf845306ba 0x1594011800f040e 0xc6405280990082 0x65c189839f000e)) (q (w 0x342007c08f044a 0x8940ed8023013a 0x14ca011c00f0312 0x6b411281db0496) (w 0x212011c00f0046 0x8c02d81ad04fa 0x3c0984023801e 0x16c03585088083)))))) (q (q (q (q (q (w 0x1c00780230082 0x1c30884fa801f 0x1424025832300ea 0xc8c125850c8047) (w 0x1424011804b044a 0xcfc02f80da8047 0x1c01180c303c6 0x34c02140418096)) (q (w 0x16c19e808b03aa 0x8c06181e3001e 0x3e020804b000e 0x1c007814701b5) (w 0x2941dc85088047 0x1382011c0230083 0x1740078509045e 0x3ea011c0070046))) (q (q (w 0x3c003822f00ea 0xe429040438646 0x36407682450086 0x51c020800f000e) (w 0x62011c023001e 0x8c01cc33d067e 0xd242aa4041800e 0x30c182860d06a2)) (q (w 0x10e0208439000e 0x66c05a82d70165 0xc029856904fe 0x12600380c30872) (w 0x3ea025c20b00c5 0x16e036850d0136 0x2402c861301ad 0xd741b6834f0102)))) (q (q (q (w 0x30c21c81810c1a 0x1040218049000e 0x12c0f9851080bb 0x183c08f822100ca) (w 0x62c28684e10bb2 0x35c076805b001e 0xc2c186853b0012 0x30c024805d05ee)) (q (w 0x640218041000e 0x6600380390086 0xac029802902b5 0x144a014c00f000e) (w 0xaac16b80b5086a 0xf141de827f0642 0xa400380c1001e 0xa1c03c80b48053))) (q (q (w 0xa42dd84b9086a 0xa600380c1001e 0xf14003805905a1 0x73c007402b801e) (w 0x1484127852a8073 0x324011833d067e 0x641e68323000e 0xb5c05a4023801e)) (q (w 0xe413e81dd0556 0xef400380290056 0x3ac00380c30872 0x8e0118019001e) (w 0x1c011833f0a15 0x1e0078019079a 0xb7c062820304c5 0x9ac2e080b50336))))) (q (q (q (q (w 0x10d419f80030182 0x1c11e400f84fa 0x142c03985108033 0x6400381308047) (w 0x66144846c800f 0x1c08a817b03ca 0x89409382168053 0xe627e85030057)) (q (w 0x176401d8071057d 0x1061bc82e90316 0xcf401c80f30046 0xab410882c90c22) (w 0xe0c0228029000e 0x8e00382ad06a6 0xa621c80c304a9 0x1162011c0070046))) (q (q (w 0x9423b818d001a 0x9bc0ce807b016e 0x19841f88565039a 0xf3411183ef024e) (w 0x8c11e400d844a 0x1c0f3860a8047 0x59400381a4804b 0x1e409a81af04b2)) (q (w 0x9ec21a837f00fe 0x4ac11b4039800e 0x8940bc803b0546 0x13e420d802509d2) (w 0x5ec01c846d015e 0x4fc278811507c6 0x8c003801109ea 0x10c09b84ee8087)))) (q (q (q (w 0x5ba021c0070046 0x5e411a4045800e 0x81401282250093 0x11b420d8423008a) (w 0x1c08a83e302f6 0x16c40c2404b8046 0x55202cc00703be 0x1c0c98133009a)) (q (w 0xfc0468090809b 0x5e423a85d9096e 0x414026800900ee 0x13f40c3802d09c6) (w 0x84c02c85210a52 0x8ec12e8025008a 0x105420d842306f6 0x5ec01c846d0356))) (q (q (w 0xc1408a801107c6 0x8c0258007027e 0x46008850f0086 0x140a012c02309d5) (w 0x3bc00a8021024e 0xf3407b81e90b46 0x861c180070386 0x74038867704c1)) (q (w 0xb607b818b0076 0x1c0f4801509f9 0xbc010802d00fa 0x8c00882db004a) (w 0xa2008c23d000e 0x4da00ac4eb000e 0x1c11c4021800e 0x8140f380488047)))))))) (q (q (q (q (q (q (w 0x89400383e30046 0x4540f284ef004b 0x62014c00702f6 0x66003817b022a) (w 0xb600480570289 0x2200cc0290031 0xdfc05e822b001e 0x144a017c00707b2)) (q (w 0x1424017833f0056 0xfe2e880a88073 0x9cc05b847f0961 0xfbc1d2819f0922) (w 0x343308565039a 0x3611281270446 0x10e079803b00d1 0x1162dd800d0a25))) (q (q (w 0x3c41f681b5007d 0x9ec02280550062 0xfe003801107c6 0x102024c0e902c9) (w 0xfc284404181e6 0xcd201cc0190072 0x95c004854f0182 0x4f41af84150842)) (q (w 0x1c19f827b034e 0x157c01a80da807f 0xcfc1e28127029e 0xfc07f81190a26) (w 0xbe2848007005e 0x9ec22d85bb0019 0x140a01ac00707c6 0xadc01a85310086)))) (q (q (q (w 0x1c1f1827b08b6 0xfdc1098048806b 0x45c02280550062 0x4413d83e3006a) (w 0x102017c007005e 0xbc284401b8036 0x13ac28780190072 0x14404f82128033)) (q (w 0x3c4236802d0502 0x45413d81a702f6 0x742014c029000e 0x894192802d83b6) (w 0xbc1e2802c805f 0xba016c22507b2 0x15ac1e681d1079e 0xc8c008802d010e))) (q (q (w 0x6401483230106 0x143200cc019006e 0x32401240298022 0x96003817b022a) (w 0x4541f181e70045 0x148c136800702f6 0x640648011004a 0x49c2f286528023)) (q (w 0x18412d81f1007a 0x3dc1128563046a 0xa42f4810b09ae 0x142400c801101ee) (w 0x42c24e81908023 0x5a4055837900de 0x176400f8235070a 0x6607b82250ac6))))) (q (q (q (q (w 0x6fa011c007036d 0x1c1384025800e 0xb600382768053 0x68a017c00704f5) (w 0x1c0f34031800e 0xde0038170806b 0x94a01cc0070425 0x1c0af403f800e)) (q (w 0x600380008087 0xa92022c0070541 0x1c1534049800e 0x13600382ac8097) (w 0x682028c0070569 0x1c15c4055800e 0x166003822c80af 0x7e2002c0070009))) (q (q (w 0x1c0ca405b800e 0x18600380be80bb 0x792031c00703c1 0x1c0054065800e) (w 0x1a6003807c8017 0x77a035c00705a5 0x1c087406d800e 0x1c600382b280df)) (q (w 0x2ea039c0070225 0x1c0634075800e 0x1e600381ba80ef 0x2b203dc007043d) (w 0x840084007800e 0x37402780fc8043 0x1d419f800908be 0xbc028806300aa)))) (q (q (q (w 0xf6400884390062 0x6c27d402f89d6 0x8400880550a16 0x14289802f09d6) (w 0x1600880690022 0x143a00dc06300b1 0x1ac2d34005800a 0x19a002c0050022)) (q (w 0x3f40a0804702c2 0x4616280530066 0x58c0fb811b00c1 0x14026804901c6) (w 0xa1417080108043 0xbc401080090182 0x92008c07b0096 0xc0ec8419088e))) (q (q (w 0x441798037002e 0xc1402683530422 0x1422001c005005a 0x1ca008c0650056) (w 0xb404482f3088e 0x140268211060a 0x304223805c802f 0xe02680170006)) (q (w 0x5f2008c33d0021 0x144c21a82830b32 0x4402682110746 0x1e2008c4eb0c22) (w 0xcf42ab8003086a 0x143c00884eb060a 0x461e981c08007 0x86a001c0030a19)))))) (q (q (q (q (q (w 0xc0c1d3850b0026 0xd5c0f7803d008a 0x7f427d804306b2 0x175428980e706fa) (w 0x8d40b48553070a 0x89400f80ab0cbe 0x4e00280f70a22 0x1424009839f025d)) (q (w 0x143c28680050002 0xb3c11b40038006 0x894079803b0c3e 0x143403480148027) (w 0x6f2001c50f0006 0xcfc032807300ae 0x13ea00ac00500be 0x5e10280350546))) (q (q (w 0xfa00ac0950029 0x5c00a850b047e 0x19428883130052 0xf200ac4eb000a) (w 0x174c0c58043066e 0x89411a820108ea 0x104c1b7800a802f 0x89400b858305fa)) (q (w 0x4c0028511047e 0x138428980110a16 0x154c00a860f001a 0x2e2758509044a) (w 0x361a28209057d 0x8a005c00b0005 0x1940cc86370bc6 0xf2402f800f0022)))) (q (q (q (w 0x13ac28884c301ce 0x2c1128005077a 0x64284400b8a12 0xc00580050002) (w 0x177c0b480428003 0x8dc11a84bf0bea 0xc401381d7043a 0x592005c06b0872)) (q (w 0x12401181fb00de 0x1c401c80730012 0x1b403b84eb000e 0x40c26e40078872) (w 0x47c10e80430c46 0x26018818f0c1e 0x3e005806309d5 0x62c30782210011))) (q (q (w 0x154275400980d6 0x4e00285108023 0xf241a280090929 0x3c1b383790026) (w 0x1ac2ec802701ca 0x18c2744009851e 0x16a005c00b0bea 0x1c419f81dd0286)) (q (w 0xde2007c43900c6 0x13a41e4801d001a 0xd741b3800f09ee 0x62c01380090016) (w 0x16002806b0bb2 0x2601484390035 0x24274804109e1 0x14008800b06ce))))) (w 0xc0348007004e 0x58850f0002 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2644702 : (runProg 5 (evenMask 217) (s2644702,get4 s2644702 0) p2644702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  intro h10 h15 h28 h44 h46 h58 h59 h62 h64 h79 h120 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u126 := (R (R (R Z3979 u15 15) u62 62) u79 79)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u60 := (R (R (R Z3978 u15 15) u79 79) u124 124)
  have u63 := (R (R (R Z3980 u15 15) u79 79) u127 127)
  have good : Claims4 f s2644702 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1493 85),(R u57 Z2923 57),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z455 u74 74),Z1801,Z3445,(R Z455 u74 74)⟩,⟨Z894,(R u57 Z2080 57),Z3953,Z894⟩,⟨(R u21 Z1144 21),(R (R (R Z2537 u81 81) u97 97) u117 117),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u63 (R u32 Z1557 32) 63),(R u121 Z2942 121),(R u1 Z92 1)⟩,⟨(R u10 Z481 10),Z1845,Z3602,(R u10 Z481 10)⟩,⟨Z942,(R Z2169 u74 74),Z4053,Z942⟩,⟨(R Z1256 u17 17),Z2600,(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩,⟨⟨Z157,Z1727,(R u126 (R u121 Z3137 121) 126),Z157⟩,⟨Z547,(R u101 Z1932 101),Z3691,Z547⟩,⟨(R Z984 u81 81),Z2264,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1340 u74 74),Z2650,(R Z1340 u74 74),(R Z1340 u74 74)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1761 u97 97),Z3323,(R Z270 u5 5)⟩,⟨(R (R Z639 u5 5) u15 15),(R u101 Z1999 101),(R (R Z3897 u15 15) u79 79),(R (R Z639 u5 5) u15 15)⟩,⟨(R u85 Z1060 85),(R u63 (R u48 Z2385 48) 63),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1423,(R (R (R Z2777 u53 53) u56 56) u62 62),Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u32 Z1503 32),(R u57 Z2927 57),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u10 Z465 10),(R Z1813 u97 97),Z3500,(R u10 Z465 10)⟩,⟨Z899,(R u121 Z2100 121),(R (R Z3965 u15 15) u79 79),Z899⟩,⟨Z1182,(R (R Z2563 u58 58) u178 178),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z117 65),(R u63 Z1566 63),(R u126 (R u121 Z2977 121) 126),(R u65 Z117 65)⟩,⟨Z516,Z1868,Z3635,Z516⟩,⟨Z946,(R (R (R Z2193 u44 44) u59 59) u171 171),Z4058,Z946⟩,⟨(R u121 Z1274 121),(R (R Z2615 u59 59) u179 179),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z161,(R Z1734 u33 33),(R u126 Z3209 126),Z161⟩,⟨Z565,Z1958,Z3756,Z565⟩,⟨Z990,(R u101 Z2304 101),Z990,Z990⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u60 Z2662 60),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1771,Z3328,(R (R Z326 u5 5) u15 15)⟩,⟨(R (R Z695 u46 46) u142 142),(R u48 Z2022 48),Z3918,(R (R Z695 u46 46) u142 142)⟩,⟨(R u21 Z1078 21),(R u63 Z2394 63),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R (R Z1445 u96 96) u124 124),(R u126 Z2796 126),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z1525 u62 62),(R u121 Z2933 121),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u10 Z472 10),Z1819,Z3519,(R u10 Z472 10)⟩,⟨Z922,(R Z2112 u97 97),(R (R Z3973 u15 15) u79 79),Z922⟩,⟨(R Z1205 u56 56),Z2586,(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1614 32),(R u121 Z2981 121),(R u65 Z130 65)⟩,⟨Z528,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3651,Z528⟩,⟨(R Z962 u17 17),Z2218,Z4107,(R Z962 u17 17)⟩,⟨(R u10 Z1305 10),Z2641,(R u10 Z1305 10),(R u10 Z1305 10)⟩⟩,⟨⟨Z175,Z1750,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z175⟩,⟨Z601,(R u37 Z1969 37),Z3820,Z601⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z2320 101),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨Z1375,Z2676,Z1375,Z1375⟩⟩,⟨⟨(R Z374 u136 136),Z1785,Z3384,(R Z374 u136 136)⟩,⟨(R u48 Z792 48),(R u120 Z2043 120),Z3928,(R u48 Z792 48)⟩,⟨(R u85 Z1108 85),(R (R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64) u176 176),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u21 Z1456 21),(R u63 Z2824 63),(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R u126 Z1545 126),(R u121 Z2938 121),(R Z87 u74 74)⟩,⟨(R u10 Z476 10),(R (R Z1839 u44 44) u164 164),Z3525,(R u10 Z476 10)⟩,⟨Z929,(R Z2165 u74 74),Z4022,Z929⟩,⟨(R u57 Z1242 57),Z2591,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z150,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u121 Z3041 121),Z150⟩,⟨(R Z538 u15 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3666,(R Z538 u15 15)⟩,⟨Z971,Z2222,Z971,Z971⟩,⟨Z1336,Z2645,Z1336,Z1336⟩⟩,⟨⟨Z182,Z1755,Z3319,Z182⟩,⟨(R Z614 u74 74),(R u101 Z1995 101),Z3825,(R Z614 u74 74)⟩,⟨Z1040,(R u126 Z2374 126),Z1040,Z1040⟩,⟨Z1391,(R u120 Z2685 120),Z1391,Z1391⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z1796,Z3425,(R u10 (R u1 Z408 1) 10)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u57 Z2067 57),Z3933,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u21 Z1131 21),(R (R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64) u176 176),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u85 Z1482 85),(R u120 Z2842 120),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1496,(R u57 Z2924 57),(R u65 Z19 65)⟩,⟨(R u10 Z460 10),Z1808,Z3488,(R u10 Z460 10)⟩,⟨Z896,(R Z2086 u33 33),Z3954,Z896⟩,⟨(R u85 Z1156 85),Z2541,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1558 32),(R u121 Z2943 121),(R u1 Z102 1)⟩,⟨(R u10 Z484 10),Z1858,Z3613,(R u10 Z484 10)⟩,⟨Z943,Z2170,Z4054,Z943⟩,⟨(R u121 Z1265 121),Z2604,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z158,Z1728,(R u126 (R u121 Z3138 121) 126),Z158⟩,⟨Z548,(R u101 Z1936 101),Z3694,Z548⟩,⟨(R Z985 u81 81),(R u37 Z2290 37),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1341,(R u60 Z2655 60),Z1341,Z1341⟩⟩,⟨⟨(R Z272 u5 5),(R Z1763 u97 97),Z3325,(R Z272 u5 5)⟩,⟨(R (R Z668 u69 69) u79 79),Z2011,Z3902,(R (R Z668 u69 69) u79 79)⟩,⟨(R u85 Z1062 85),(R u48 Z2387 48),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1428,(R u126 (R u120 Z2790 120) 126),Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u32 Z1511 32),(R u57 Z2928 57),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u10 Z469 10),(R Z1814 u97 97),Z3501,(R u10 Z469 10)⟩,⟨(R Z906 u17 17),(R u121 Z2102 121),(R (R Z3969 u15 15) u79 79),(R Z906 u17 17)⟩,⟨(R u32 Z1187 32),(R (R Z2565 u58 58) u178 178),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z118 65),(R u63 Z1571 63),(R u126 (R u121 Z2978 121) 126),(R u65 Z118 65)⟩,⟨Z520,Z1869,Z3639,Z520⟩,⟨Z954,(R (R (R Z2194 u44 44) u59 59) u171 171),Z4103,Z954⟩,⟨(R u121 Z1277 121),(R (R Z2616 u59 59) u179 179),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z163,(R Z1735 u33 33),(R u63 Z3231 63),Z163⟩,⟨(R u10 Z566 10),(R u37 Z1959 37),Z3810,(R u10 Z566 10)⟩,⟨Z1001,(R u101 Z2311 101),Z1001,Z1001⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2663,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z333,Z1773,Z3351,Z333⟩,⟨(R Z723 u74 74),(R u48 Z2026 48),(R (R Z3919 u15 15) u79 79),(R Z723 u74 74)⟩,⟨(R u21 Z1080 21),(R u63 Z2399 63),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R Z1446 u96 96) u124 124),(R u126 Z2797 126),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u126 Z1533 126),(R u121 Z2934 121),(R u65 Z67 65)⟩,⟨(R u10 Z473 10),Z1822,Z3521,(R u10 Z473 10)⟩,⟨Z923,Z2117,(R (R Z3974 u15 15) u79 79),Z923⟩,⟨(R u120 Z1215 120),Z2588,(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨Z139,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u121 Z2982 121),Z139⟩,⟨Z532,(R u101 Z1889 101),Z3661,Z532⟩,⟨Z968,Z2219,Z4114,Z968⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2642,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z176,Z1752,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z176⟩,⟨Z609,(R u37 Z1970 37),Z3821,Z609⟩,⟨(R (R Z1015 u28 28) u148 148),(R u126 Z2361 126),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1388,(R u120 Z2679 120),Z1388,Z1388⟩⟩,⟨⟨Z402,(R Z1787 u33 33),Z3412,Z402⟩,⟨(R u48 (R u32 Z793 32) 48),(R u120 Z2049 120),Z3929,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u85 Z1109 85),(R (R u48 (R (R Z2457 u44 44) u46 46) 48) u176 176),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u21 Z1458 21),(R (R Z2829 u53 53) u56 56),(R u21 Z1458 21),(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨Z88,(R u126 Z1546 126),(R u121 Z2939 121),Z88⟩,⟨(R u10 Z478 10),(R (R Z1842 u44 44) u164 164),Z3547,(R u10 Z478 10)⟩,⟨(R Z932 u81 81),(R Z2166 u74 74),Z4027,(R Z932 u81 81)⟩,⟨(R u57 Z1245 57),Z2592,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z151,Z1712,Z3105,Z151⟩,⟨Z541,Z1905,Z3668,Z541⟩,⟨Z980,Z2251,Z980,Z980⟩,⟨(R Z1337 u74 74),Z2646,(R Z1337 u74 74),(R Z1337 u74 74)⟩⟩,⟨⟨Z184,Z1757,Z3320,Z184⟩,⟨(R Z615 u74 74),(R u101 Z1996 101),Z3854,(R Z615 u74 74)⟩,⟨Z1041,(R u126 Z2375 126),Z1041,Z1041⟩,⟨Z1392,(R u120 Z2686 120),Z1392,Z1392⟩⟩,⟨⟨(R u1 Z420 1),Z1797,Z3427,(R u1 Z420 1)⟩,⟨Z814,(R u57 Z2070 57),(R (R Z3940 u15 15) u79 79),Z814⟩,⟨(R u21 Z1133 21),Z2488,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u85 Z1487 85),Z2851,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1500,(R u57 Z2925 57),(R u65 Z21 65)⟩,⟨(R u10 Z462 10),Z1809,Z3495,(R u10 Z462 10)⟩,⟨Z897,(R u121 Z2093 121),(R (R Z3963 u15 15) u79 79),Z897⟩,⟨(R u85 Z1166 85),Z2560,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u63 (R u32 Z1560 32) 63),(R u121 Z2944 121),(R u1 Z103 1)⟩,⟨Z512,Z1859,Z3632,Z512⟩,⟨Z944,Z2188,Z4055,Z944⟩,⟨(R u121 Z1268 121),Z2606,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z159,Z1729,(R u121 Z3150 121),Z159⟩,⟨Z554,(R u101 Z1937 101),Z3696,Z554⟩,⟨(R Z988 u81 81),(R u37 Z2291 37),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1358,(R u60 Z2656 60),Z1358,Z1358⟩⟩,⟨⟨Z284,Z1765,Z3326,Z284⟩,⟨Z671,(R u48 Z2016 48),Z3910,Z671⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u63 (R u48 Z2388 48) 63),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1434,(R u120 Z2791 120),Z1434,Z1434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1512 32),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u1 Z38 1)⟩,⟨(R u10 Z470 10),(R Z1817 u97 97),Z3505,(R u10 Z470 10)⟩,⟨(R Z908 u17 17),(R u121 Z2106 121),(R (R Z3970 u15 15) u79 79),(R Z908 u17 17)⟩,⟨(R u32 Z1193 32),(R (R Z2567 u58 58) u178 178),(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1603 u79 79) u96 96) u127 127),(R u126 (R u121 Z2979 121) 126),(R u65 Z127 65)⟩,⟨Z521,Z1870,Z3641,Z521⟩,⟨(R Z957 u17 17),(R (R (R Z2195 u44 44) u59 59) u171 171),Z4104,(R Z957 u17 17)⟩,⟨(R u121 Z1280 121),(R (R Z2618 u59 59) u179 179),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨Z173,(R Z1737 u33 33),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z173⟩,⟨(R u10 Z567 10),(R u37 Z1960 37),Z3816,(R u10 Z567 10)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z2313 101),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u60 Z2667 60),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z353,Z1774,Z3372,Z353⟩,⟨Z777,(R u48 Z2029 48),Z3922,Z777⟩,⟨(R u21 Z1081 21),(R (R (R Z2432 u79 79) u112 112) u127 127),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u21 Z1449 21),Z2806,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u126 Z1536 126),(R u121 Z2936 121),(R u65 Z68 65)⟩,⟨(R u10 Z474 10),Z1825,Z3522,(R u10 Z474 10)⟩,⟨Z924,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z4017,Z924⟩,⟨(R u120 Z1227 120),Z2589,(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨Z141,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u121 Z3039 121),Z141⟩,⟨(R Z533 u15 15),(R u101 Z1891 101),Z3663,(R Z533 u15 15)⟩,⟨Z969,Z2220,Z4117,Z969⟩,⟨Z1325,Z2643,Z1325,Z1325⟩⟩,⟨⟨Z178,Z1753,Z3317,Z178⟩,⟨(R Z612 u74 74),(R u101 Z1985 101),Z3823,(R Z612 u74 74)⟩,⟨Z1038,(R u126 Z2365 126),Z1038,Z1038⟩,⟨Z1389,(R u120 Z2680 120),Z1389,Z1389⟩⟩,⟨⟨Z404,(R Z1788 u33 33),Z3417,Z404⟩,⟨(R u48 Z795 48),(R u120 Z2056 120),Z3930,(R u48 Z795 48)⟩,⟨(R u85 Z1111 85),(R (R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64) u176 176),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u85 Z1475 85),(R u120 Z2838 120),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1553,(R u121 Z2940 121),(R u1 Z90 1)⟩,⟨(R u10 Z479 10),(R (R Z1843 u44 44) u164 164),Z3550,(R u10 Z479 10)⟩,⟨Z936,(R Z2167 u74 74),Z4034,Z936⟩,⟨(R u57 Z1248 57),Z2593,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨Z155,Z1723,(R u63 (R u57 Z3117 57) 63),Z155⟩,⟨Z542,(R u37 Z1906 37),Z3670,Z542⟩,⟨Z982,Z2253,Z982,Z982⟩,⟨(R Z1338 u74 74),Z2647,(R Z1338 u74 74),(R Z1338 u74 74)⟩⟩,⟨⟨Z185,Z1758,Z3321,Z185⟩,⟨Z616,(R u101 Z1997 101),Z3866,Z616⟩,⟨(R u21 Z1046 21),Z2382,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1393,Z2689,Z1393,Z1393⟩⟩,⟨⟨(R u65 Z447 65),Z1799,Z3428,(R u65 Z447 65)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u57 Z2074 57),Z3945,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u21 Z1140 21),(R u57 Z2490 57),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u85 Z1488 85),(R u128 (R u120 Z2887 120) 128),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1501 32),(R u57 Z2926 57),(R u65 Z25 65)⟩,⟨(R u10 Z463 10),Z1811,Z3496,(R u10 Z463 10)⟩,⟨Z898,(R u121 Z2096 121),(R (R Z3964 u15 15) u79 79),Z898⟩,⟨(R u85 Z1170 85),(R (R Z2562 u58 58) u178 178),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u63 (R u32 Z1562 32) 63),(R u121 Z2945 121),(R u1 Z104 1)⟩,⟨Z515,Z1866,Z3633,Z515⟩,⟨Z945,(R (R (R Z2191 u44 44) u59 59) u171 171),Z4057,Z945⟩,⟨(R u121 Z1271 121),Z2613,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z160,Z1732,(R u128 (R u126 Z3200 126) 128),Z160⟩,⟨Z558,(R u101 Z1938 101),Z3706,Z558⟩,⟨Z989,(R (R Z2299 u46 46) u173 173),Z989,Z989⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u60 Z2661 60),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z298 u69 69),Z1770,Z3327,(R Z298 u69 69)⟩,⟨(R u10 Z683 10),(R u48 Z2020 48),Z3911,(R u10 Z683 10)⟩,⟨(R u21 Z1077 21),(R u63 (R u48 Z2390 48) 63),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R (R Z1442 u96 96) u124 124),(R u120 Z2792 120),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u32 Z1514 32),(R u121 Z2932 121),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u10 Z471 10),Z1818,Z3506,(R u10 Z471 10)⟩,⟨Z920,(R u121 Z2109 121),(R (R Z3971 u15 15) u79 79),Z920⟩,⟨(R u32 Z1199 32),Z2583,(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1609 32),(R u121 Z2980 121),(R u65 Z129 65)⟩,⟨Z522,(R u37 Z1873 37),Z3649,Z522⟩,⟨(R Z959 u17 17),Z2217,Z4106,(R Z959 u17 17)⟩,⟨Z1288,Z2639,Z1288,Z1288⟩⟩,⟨⟨Z174,Z1749,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z174⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z1961 37),Z3817,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z2317 101),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1372,(R u120 Z2674 120),Z1372,Z1372⟩⟩,⟨⟨Z372,Z1775,Z3375,Z372⟩,⟨(R u48 Z790 48),(R Z2034 u56 56),Z3924,(R u48 Z790 48)⟩,⟨(R u21 Z1085 21),(R u48 Z2444 48),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u21 Z1452 21),(R u63 Z2823 63),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 Z1544 126),(R u121 Z2937 121),(R u65 Z71 65)⟩,⟨(R u10 Z475 10),Z1831,Z3524,(R u10 Z475 10)⟩,⟨Z927,Z2164,Z4018,Z927⟩,⟨(R u57 Z1239 57),Z2590,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z149,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u121 Z3040 121),Z149⟩,⟨(R Z534 u15 15),(R u101 Z1895 101),Z3665,(R Z534 u15 15)⟩,⟨Z970,Z2221,Z4141,Z970⟩,⟨(R Z1335 u74 74),Z2644,(R Z1335 u74 74),(R Z1335 u74 74)⟩⟩,⟨⟨Z181,Z1754,Z3318,Z181⟩,⟨(R Z613 u74 74),(R u101 Z1986 101),Z3824,(R Z613 u74 74)⟩,⟨Z1039,(R u126 Z2372 126),Z1039,Z1039⟩,⟨Z1390,Z2683,Z1390,Z1390⟩⟩,⟨⟨Z406,(R Z1791 u33 33),Z3424,Z406⟩,⟨(R u48 (R u32 Z796 32) 48),Z2064,Z3932,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u21 Z1130 21),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u85 Z1481 85),(R u120 Z2839 120),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u32 Z1554 32),(R u121 Z2941 121),(R u1 Z91 1)⟩,⟨(R u10 Z480 10),(R (R Z1844 u44 44) u164 164),Z3560,(R u10 Z480 10)⟩,⟨Z941,(R Z2168 u74 74),Z4043,Z941⟩,⟨(R u57 Z1251 57),Z2594,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨Z156,Z1726,(R u63 (R u57 Z3118 57) 63),Z156⟩,⟨Z546,(R u37 Z1908 37),Z3690,Z546⟩,⟨(R Z983 u81 81),Z2258,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1339 u74 74),(R u60 Z2649 60),(R Z1339 u74 74),(R Z1339 u74 74)⟩⟩,⟨⟨Z187,(R Z1760 u97 97),Z3322,Z187⟩,⟨(R Z617 u74 74),(R u101 Z1998 101),Z3868,(R Z617 u74 74)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u48 Z2383 48),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1422,(R u120 Z2692 120),Z1422,Z1422⟩⟩,⟨⟨(R u65 Z450 65),Z1800,Z3430,(R u65 Z450 65)⟩,⟨Z883,(R u57 Z2076 57),Z3949,Z883⟩,⟨(R u21 Z1142 21),(R u121 Z2516 121),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u85 Z1490 85),(R u120 Z2908 120),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2644702 ok2644702)
