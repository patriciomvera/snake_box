import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2749861 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109960827043856) (lf 155653) (lf 155653)) (lf 12953329821) (lf 680003) (lf 7315693613)) (node (node (lf 110510650499207) (lf 15301640227) (lf 110510650499207) (lf 110510650499207)) (lf 127005875364007) (lf 1794255) (lf 2040033)) (node (node (lf 29138736029715) (lf 16644571200) (lf 29138736029715) (lf 29138736029715)) (lf 3691405331) (lf 1540282755446259734) (lf 3326251)) (node (node (lf 1261021641035644936) (lf 17047683198) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4094124083) (lf 15101321431) (lf 3211615))) (node (node (node (lf 2483101701) (lf 109961363914776) (lf 2483101701) (lf 2483101701)) (lf 1335331) (lf 97926681079912863791333380) (lf 2023635)) (node (node (lf 1155085) (lf 13087604776) (lf 1155085) (lf 1155085)) (lf 828755251310133384) (lf 5436465167) (lf 3482023)) (node (node (lf 86321931657363) (lf 1925315) (lf 86321931657363) (lf 86321931657363)) (lf 103916265447589) (lf 136904298930389) (lf 3522871)) (node (lf 14698127515) (lf 4094074925) (lf 15101272225) (lf 3539301))) (node (node (node (lf 1105927) (lf 10469531676) (lf 1105927) (lf 1105927)) (lf 55528894341157) (lf 47833655336967) (lf 16577781975)) (node (node (lf 9731956871) (lf 116560312827956) (lf 9731956871) (lf 9731956871)) (lf 7315267629) (lf 12396576851988690042896) (lf 3211543)) (node (node (lf 6641530511650192507012) (lf 125358553464916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101717107859607) (lf 745499) (lf 3227973)) (node (lf 846764701413228684) (lf 69823350956079) (lf 15369543845) (lf 3482023))) (node (node (node (lf 1122313) (lf 12214255651) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 1646665) (lf 16846119099)) (node (node (lf 720655664502898824) (lf 125356540198966) (lf 720655664502898824) (lf 720655664502898824)) (lf 11745419407) (lf 1744981) (lf 3326245)) (node (node (lf 12282175639) (lf 15772418144) (lf 12282175639) (lf 12282175639)) (lf 136901614297257) (lf 630813) (lf 3457359)) (node (lf 999903581619568790) (lf 17114325175) (lf 1876169) (lf 3359103)))) (node (node (node (node (lf 9518817198302440767492) (lf 9664552976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15100813465) (lf 1728707) (lf 69826438291503)) (node (node (lf 92918464454789) (lf 876579) (lf 92918464454789) (lf 92918464454789)) (lf 1384489) (lf 1679437) (lf 139654621561024)) (node (node (lf 15944596496389) (lf 14227767363) (lf 15944596496389) (lf 15944596496389)) (lf 12148170899) (lf 9076770979996205891734) (lf 3309875)) (node (lf 101715094462601) (lf 16845873339) (lf 14967070935) (lf 3440993))) (node (node (node (lf 4630814725) (lf 125354526933016) (lf 4630814725) (lf 4630814725)) (lf 811043) (lf 112713432342661) (lf 2056371)) (node (node (lf 112709673787525) (lf 123156577386536) (lf 112709673787525) (lf 112709673787525)) (lf 876603) (lf 7449731087) (lf 3383707)) (node (node (lf 117108525670547) (lf 17047249022) (lf 117108525670547) (lf 117108525670547)) (lf 828761849185206420) (lf 136903762026649) (lf 3277119)) (node (lf 14698373275) (lf 103916399665309) (lf 106993846205060452603936802) (lf 3457383))) (node (node (node (lf 2617434119) (lf 117658213859356) (lf 2617434119) (lf 2617434119)) (lf 99517413531813) (lf 98531217821735768159698950) (lf 2040025)) (node (node (lf 11745222791) (lf 126455917625396) (lf 11745222791) (lf 11745222791)) (lf 11611185293) (lf 6107603027) (lf 3326231)) (node (node (lf 47830433718291) (lf 16644735060) (lf 47830433718291) (lf 47830433718291)) (lf 9076653869361651925158) (lf 1126021967331868826) (lf 3293511)) (node (lf 14966595735) (lf 11732696719070832541742) (lf 61029808136231) (lf 3539315))) (node (node (node (lf 40134925950983) (lf 548899) (lf 40134925950983) (lf 40134925950983)) (lf 56628540153895) (lf 1477220814650114056) (lf 208915397443644)) (node (node (lf 87970662154376) (lf 16644489270) (lf 87970662154376) (lf 87970662154376)) (lf 26941189333009) (lf 118761551708356) (lf 3326247)) (node (node (lf 118209782161559) (lf 15301697636) (lf 118209782161559) (lf 118209782161559)) (lf 136902151184565) (lf 69825498701915) (lf 3391829)) (node (lf 1318945) (lf 35738356162593) (lf 2039977) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 10200834072) (lf 1204359) (lf 1204359)) (lf 88521223381137) (lf 55530505183301) (lf 1007699)) (node (node (lf 92919001391241) (lf 2031651) (lf 92919001391241) (lf 92919001391241)) (lf 26940786647049) (lf 7315497029) (lf 3227907)) (node (node (lf 46730922074117) (lf 15033172035) (lf 46730922074117) (lf 46730922074117)) (lf 6863008549520194945170) (lf 119311441764553) (lf 3473717)) (node (lf 7969714099905612644488) (lf 35738222026805) (lf 17114587351) (lf 3539297))) (node (node (node (lf 11074084997) (lf 16644243480) (lf 11074084997) (lf 11074084997)) (lf 1859747) (lf 117111747289221) (lf 1126035161941164210)) (node (node (lf 95118293049477) (lf 15771959336) (lf 95118293049477) (lf 95118293049477)) (lf 1532077) (lf 14966972559) (lf 3244303)) (node (node (lf 117108525703317) (lf 125357748158536) (lf 117108525703317) (lf 117108525703317)) (lf 34638307680295) (lf 136903761928345) (lf 3375425)) (node (lf 33537319477269) (lf 103915996946589) (lf 59930162520101) (lf 3244397))) (node (node (node (lf 11208302727) (lf 10469859356) (lf 11208302727) (lf 11208302727)) (lf 99517413499013) (lf 127007083520135) (lf 1040507)) (node (node (lf 1187857) (lf 139650057355316) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 6107586579) (lf 3473689)) (node (node (lf 47832446984211) (lf 126458199326806) (lf 47832446984211) (lf 47832446984211)) (lf 9076653868811560468630) (lf 745501) (lf 3457353)) (node (lf 14966546583) (lf 12953575607) (lf 1612349146650951718) (lf 3219847))) (node (node (node (lf 40134925950981) (lf 13422362659) (lf 40134925950981) (lf 40134925950981)) (lf 88858040197222780681601030) (lf 972888033719779464) (lf 1720444884831944766)) (node (node (lf 1812127763) (lf 109964048269376) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 118761551593620) (lf 3457321)) (node (node (lf 12282159239) (lf 15435915366) (lf 12282159239) (lf 12282159239)) (lf 106115288604825) (lf 69825364451415) (lf 3359063)) (node (lf 53330676293661) (lf 1441187618913386528) (lf 1925227) (lf 85771570872336)))) (node (node (node (node (lf 1597587) (lf 100065759117336) (lf 1597587) (lf 1597587)) (lf 123705863938193) (lf 55530236715013) (lf 679987)) (node (node (lf 7379454313395251101828) (lf 98967321215016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1333091880732508168) (lf 1695823) (lf 3318163)) (node (node (lf 83417800140907063963435012) (lf 15435874371) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1387141674136125460) (lf 123709622509721) (lf 3408183)) (node (lf 7969822190145161560200) (lf 35738221977629) (lf 6510338129) (lf 3391845))) (node (node (node (lf 11074183301) (lf 92369446043676) (lf 11074183301) (lf 11074183301)) (lf 55528357437477) (lf 1630279) (lf 16712130743)) (node (node (lf 918828892453707908) (lf 105565196386356) (lf 918828892453707908) (lf 918828892453707908)) (lf 1053944579064430754) (lf 53331750412305) (lf 3178773)) (node (node (lf 99516339626117) (lf 16644636744) (lf 99516339626117) (lf 99516339626117)) (lf 1396149973036711958) (lf 9150593986187843141784) (lf 3506497)) (node (lf 103914386186381) (lf 35738356244535) (lf 1603340847750594596) (lf 3244399))) (node (node (node (lf 11208417415) (lf 11274616867) (lf 11208417415) (lf 11208417415)) (lf 6641602578041397330052) (lf 127008023044231) (lf 8523833403)) (node (node (lf 82208726765350394861289480) (lf 109963377180726) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7449468967) (lf 14295916691) (lf 3326235)) (node (node (lf 10268893331) (lf 139652339056726) (lf 10268893331) (lf 10268893331)) (lf 136901614297269) (lf 6510190621) (lf 3195211)) (node (lf 14966513807) (lf 140200551866551) (lf 2040039) (lf 3441021))) (node (node (node (lf 40134926082057) (lf 14362001443) (lf 40134926082057) (lf 40134926082057)) (lf 127005338443943) (lf 1679555) (lf 2089209)) (node (node (lf 14161191059) (lf 125357211287616) (lf 14161191059) (lf 14161191059)) (lf 3691421747) (lf 52232641372183) (lf 3195179)) (node (node (lf 1253401) (lf 2031723) (lf 1253401) (lf 1253401)) (lf 9150449853405433594024) (lf 123710025195735) (lf 3490135)) (node (lf 53330676293649) (lf 869299194305118368) (lf 1007723) (lf 100065222246416))))) (node (node (node (node (node (lf 286725) (lf 117657408552976) (lf 286725) (lf 286725)) (lf 15100813469) (lf 811075) (lf 7315497005)) (node (node (lf 92919001325703) (lf 15302156388) (lf 92919001325703) (lf 92919001325703)) (lf 127005875298439) (lf 1925327) (lf 2040001)) (node (node (lf 46730922074131) (lf 139650862661696) (lf 46730922074131) (lf 46730922074131)) (lf 92484965266054652776169490) (lf 9076798002144061571270) (lf 3178801)) (node (lf 1261025489527685128) (lf 94905178124558541550665754) (lf 15101321423) (lf 3318163))) (node (node (node (lf 4630585349) (lf 116558433779736) (lf 4630585349) (lf 4630585349)) (lf 303139) (lf 97926681115943859833552900) (lf 2023603)) (node (node (lf 9887797121271134814221) (lf 109962437656616) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 385069) (lf 6375989319) (lf 3514795)) (node (node (lf 99516071190675) (lf 2031683) (lf 99516071190675) (lf 99516071190675)) (lf 103915996881045) (lf 123709622493337) (lf 3359035)) (node (lf 120407060603027) (lf 4094074909) (lf 123709958062240) (lf 3359079))) (node (node (node (lf 1543577607) (lf 13087506460) (lf 1543577607) (lf 1543577607)) (lf 55528894275589) (lf 56629748359175) (lf 16577781943)) (node (node (lf 96216999387271) (lf 117659824472116) (lf 96216999387271) (lf 96216999387271)) (lf 7315234853) (lf 12396644407632502292496) (lf 3227927)) (node (node (lf 7822122132367603810436) (lf 126458065109076) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015642841255) (lf 6376087635) (lf 3293509)) (node (lf 846763051944411276) (lf 69823216705591) (lf 125909249589412) (lf 3359091))) (node (node (node (lf 13745036271623) (lf 12215148598) (lf 13745036271623) (lf 13745036271623)) (lf 30239724216359) (lf 40136939708425) (lf 1144052309766652090)) (node (node (lf 79724123619464) (lf 126456051843126) (lf 79724123619464) (lf 79724123619464)) (lf 12819226767) (lf 5704933397) (lf 3211559)) (node (node (lf 14429659287) (lf 16644833376) (lf 14429659287) (lf 14429659287)) (lf 136901614297241) (lf 12839366270349736509468) (lf 3178833)) (node (lf 999903581619568782) (lf 17114325167) (lf 1876137) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 16644177936) (lf 1106053) (lf 1106053)) (lf 12953329809) (lf 1859779) (lf 13503516619794991923246)) (node (node (lf 110510650499205) (lf 1925155) (lf 110510650499205) (lf 110510650499205)) (lf 26940786663461) (lf 5436448837) (lf 3162371)) (node (node (lf 29139004497941) (lf 14228676692) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 9076798002144061472918) (lf 3375413)) (node (lf 119307280507017) (lf 16845889723) (lf 17114587355) (lf 3473761))) (node (node (node (lf 78582687194285503361908741) (lf 126454038577176) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1351843) (lf 125908377215173) (lf 1859795)) (node (node (lf 95118293082253) (lf 125355600674856) (lf 95118293082253) (lf 95118293082253)) (lf 10994736881380318609442) (lf 100949364644900102929432590) (lf 3227913)) (node (node (lf 117110136283283) (lf 116561655005256) (lf 117110136283283) (lf 117110136283283)) (lf 846776247694688404) (lf 136904298930377) (lf 3309887)) (node (lf 981886983818403986) (lf 106115557138605) (lf 15504023779) (lf 3506535))) (node (node (node (lf 4764917767) (lf 123155772080156) (lf 4764917767) (lf 4764917767)) (lf 125905692598437) (lf 118211393167559) (lf 2039993)) (node (node (lf 13892706439) (lf 12080472116) (lf 13892706439) (lf 13892706439)) (lf 12684992653) (lf 5704933395) (lf 3375385)) (node (node (lf 30238247673863) (lf 139652204838996) (lf 30238247673863) (lf 30238247673863)) (lf 9076653869361651925142) (lf 794715) (lf 3375433)) (node (lf 14966841505) (lf 106115691405495) (lf 1612349146651181126) (lf 3252619))) (node (node (node (lf 13745036271621) (lf 1597475) (lf 13745036271621) (lf 13745036271621)) (lf 56627600613383) (lf 1477224663142154248) (lf 2089087)) (node (node (lf 1204243) (lf 139650191573046) (lf 1204243) (lf 1204243)) (lf 35737416622097) (lf 118761551708308) (lf 3375401)) (node (node (lf 12282159251) (lf 15772450916) (lf 12282159251) (lf 12282159251)) (lf 101716973658265) (lf 53332690001999) (lf 3473749)) (node (lf 35736342732825) (lf 1441187619047702576) (lf 1646761) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 10939990040) (lf 1335431) (lf 1335431)) (lf 106113677893785) (lf 42336097181701) (lf 1007667)) (node (node (lf 110511187435657) (lf 2031779) (lf 110511187435657) (lf 110511187435657)) (lf 10920688686960707141640) (lf 893005) (lf 3252619)) (node (node (lf 46732801155093) (lf 15033983072) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 136903762043093) (lf 3506485)) (node (lf 7969822190145161576596) (lf 4362575931) (lf 17114587343) (lf 3228003))) (node (node (node (lf 13221568645) (lf 139648178307096) (lf 13221568645) (lf 13221568645)) (lf 1351717) (lf 125907840311429) (lf 17114800375)) (node (node (lf 112710479093893) (lf 16644374568) (lf 112710479093893) (lf 112710479093893)) (lf 1532079) (lf 122059683840142) (lf 3293455)) (node (node (lf 99516071190661) (lf 126457259802696) (lf 99516071190661) (lf 99516071190661)) (lf 30239992635415) (lf 9150593986187843240136) (lf 3408193)) (node (lf 2214830101) (lf 864795044787683500) (lf 55531981545509) (lf 3309933))) (node (node (node (lf 13355786375) (lf 15771861020) (lf 13355786375) (lf 13355786375)) (lf 125906229502117) (lf 127008023109831) (lf 1007707)) (node (node (lf 26940249612297) (lf 105565330604086) (lf 26940249612297) (lf 26940249612297)) (lf 4228259887) (lf 102157552558725185994768402) (lf 3490073)) (node (node (lf 47832446984199) (lf 14362173526) (lf 47832446984199) (lf 47832446984199)) (lf 106115288719541) (lf 794709) (lf 3490121)) (node (lf 12819062927) (lf 140200686117047) (lf 1108012517094375590) (lf 3375485))) (node (node (node (lf 22541666230281) (lf 13423108168) (lf 22541666230281) (lf 22541666230281)) (lf 88859811084653856798556166) (lf 745551) (lf 1720444884026638398)) (node (node (lf 10134659219) (lf 116561118134336) (lf 10134659219) (lf 10134659219)) (lf 11215841098488869093392) (lf 1761367) (lf 3506473)) (node (node (lf 14429642887) (lf 15772467302) (lf 14429642887) (lf 14429642887)) (lf 136902151184553) (lf 69825364418639) (lf 3408215)) (node (lf 35736342700049) (lf 12953575609) (lf 893035) (lf 10939924496)))) (node (node (node (node (lf 873787397950718084) (lf 105563317338136) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863905425) (lf 55531042086981) (lf 1666398938913718322)) (node (node (lf 7379454317793297612932) (lf 100066832859176) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1333091880732491784) (lf 5436465223) (lf 3326211)) (node (node (lf 83418980732527781374738436) (lf 15436636262) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387137825643986964) (lf 136903762043081) (lf 3424567)) (node (lf 1270064574820999186) (lf 4362575925) (lf 6510338081) (lf 3424613))) (node (node (node (lf 13221666949) (lf 98966515908636) (lf 13221666949) (lf 13221666949)) (lf 29139809902597) (lf 47834058006599) (lf 17114783975)) (node (node (lf 1171471) (lf 12080144436) (lf 1171471) (lf 1171471)) (lf 1417261) (lf 53331750395977) (lf 3227925)) (node (node (lf 117108525670533) (lf 139651399532616) (lf 117108525670533) (lf 117108525670533)) (lf 1396146124410372118) (lf 9150593986187708924056) (lf 3522881)) (node (lf 6936696433977169445004) (lf 69823350956091) (lf 1603336999258325028) (lf 3285391))) (node (node (node (lf 13355901063) (lf 11275624488) (lf 13355901063) (lf 13355901063)) (lf 8412526040113757855906) (lf 8486466157489772093634) (lf 8255135803)) (node (node (lf 82209907429036952849072136) (lf 116560447045686) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228243471) (lf 14698602707) (lf 3244321)) (node (node (lf 100615582834835) (lf 125359358771296) (lf 100615582834835) (lf 100615582834835)) (lf 106115288719529) (lf 794653) (lf 3244363)) (node (lf 14966841487) (lf 17114325179) (lf 1892553) (lf 3473789))) (node (node (node (lf 79791760605864921497911300) (lf 14362632278) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 100616656707719) (lf 1794253) (lf 17114800321)) (node (node (lf 7748434236364146507923) (lf 126456722931776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 1540282755446358086) (lf 3244331)) (node (node (lf 18143619768341) (lf 2031851) (lf 18143619768341) (lf 18143619768341)) (lf 9150449853405433495704) (lf 15101321435) (lf 3539287)) (node (lf 10625756950164750401552) (lf 1597507) (lf 1925347) (lf 105562780467216))))) (node (node (node (node (node (lf 155655) (lf 123154966773776) (lf 155655) (lf 155655)) (lf 10805780625) (lf 1614019) (lf 13429720636300764741676)) (node (node (lf 110511187370119) (lf 15435874339) (lf 110511187370119) (lf 110511187370119)) (lf 8486322024707362447522) (lf 1794243) (lf 16711950529)) (node (node (lf 29139004465171) (lf 13422362691) (lf 29139004465171) (lf 29139004465171)) (lf 12282405043) (lf 8191327264458147414166) (lf 3211569)) (node (lf 1261025489527668744) (lf 12819341499) (lf 17114603743) (lf 3375457))) (node (node (node (lf 2483200005) (lf 117657945423896) (lf 2483200005) (lf 2483200005)) (lf 319523) (lf 117111747322053) (lf 2056419)) (node (node (lf 86321394720901) (lf 116559507521576) (lf 86321394720901) (lf 86321394720901)) (lf 483373) (lf 7449731143) (lf 3522821)) (node (node (lf 117108257235091) (lf 2031811) (lf 117108257235091) (lf 117108257235091)) (lf 846777897163571364) (lf 136903762026697) (lf 3391803)) (node (lf 120409073885339) (lf 106115557187765) (lf 1859683) (lf 3408231))) (node (node (node (lf 2617319431) (lf 109961632350236) (lf 2617319431) (lf 2617319431)) (lf 88255274378863047984037892) (lf 56630687948871) (lf 16577650871)) (node (node (lf 11745239183) (lf 123157382692916) (lf 11745239183) (lf 11745239183)) (lf 7315365933) (lf 1728595) (lf 3277079)) (node (node (lf 1237015) (lf 14227955796) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 16846151899) (lf 3342661)) (node (lf 846764701413179532) (lf 69823216672815) (lf 1892455) (lf 3391859))) (node (node (node (lf 22541666164743) (lf 12885426211) (lf 22541666164743) (lf 22541666164743)) (lf 56628003282983) (lf 1477224663142154308) (lf 1007725)) (node (node (lf 87970662170764) (lf 12214689846) (lf 87970662170764) (lf 87970662170764)) (lf 104465350049934) (lf 5704818709) (lf 3227943)) (node (node (lf 100615582834823) (lf 139653010145376) (lf 100615582834823) (lf 100615582834823)) (lf 106115288703145) (lf 1826911) (lf 3342675)) (node (lf 999903581619536014) (lf 1581121) (lf 16711983305) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 139647641436176) (lf 1335429) (lf 1335429)) (lf 15100813457) (lf 1613893) (lf 13503584176538449985582)) (node (node (lf 92919001325701) (lf 1335403) (lf 92919001325701) (lf 92919001325701)) (lf 22542605918217) (lf 663629) (lf 3187075)) (node (node (lf 46731190542357) (lf 14362001475) (lf 46731190542357) (lf 46731190542357)) (lf 12282388627) (lf 9076798001593970114710) (lf 3391797)) (node (lf 119309428007049) (lf 9224227824150620029082) (lf 140202699579599) (lf 3490145))) (node (node (node (lf 9463472261) (lf 10201423896) (lf 9463472261) (lf 9463472261)) (lf 1368227) (lf 117111478853765) (lf 1859763)) (node (node (lf 112710479126669) (lf 126455112319016) (lf 112710479126669) (lf 112710479126669)) (lf 1433773) (lf 14966972615) (lf 3293453)) (node (node (lf 86321931657349) (lf 117661166649416) (lf 86321931657349) (lf 86321931657349)) (lf 846777897163456660) (lf 123709622395033) (lf 3326271)) (node (lf 1286173) (lf 106115557138589) (lf 8634112179769926238370) (lf 3539303))) (node (node (node (lf 4765048839) (lf 125354795368476) (lf 4765048839) (lf 4765048839)) (lf 99517145063557) (lf 127008023060679) (lf 16711884985)) (node (node (lf 13892968591) (lf 15772057652) (lf 13892968591) (lf 13892968591)) (lf 103365704188044) (lf 6107619411) (lf 3408153)) (node (node (lf 47830433718279) (lf 123159664394326) (lf 47830433718279) (lf 47830433718279)) (lf 9076626847213796245654) (lf 6510305309) (lf 3408201)) (node (lf 10403111055) (lf 12953575611) (lf 1612349146651181094) (lf 3449251))) (node (node (node (lf 22541666164741) (lf 1335363) (lf 22541666164741) (lf 22541666164741)) (lf 56628540203047) (lf 1477224663142137864) (lf 1720444884832075870)) (node (node (lf 1543675923) (lf 12885450816) (lf 1543675923) (lf 1543675923)) (lf 35737416605737) (lf 972894631594852500) (lf 3408169)) (node (node (lf 14429642899) (lf 16644866148) (lf 14429642899) (lf 14429642899)) (lf 136901614280873) (lf 69825498701911) (lf 3490133)) (node (lf 53328528777241) (lf 1441187619047702560) (lf 16711753897) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 92369177608216) (lf 1597575) (lf 1597575)) (lf 123705863938201) (lf 55531042054213) (lf 811091)) (node (node (lf 110512261177481) (lf 17046683683) (lf 110512261177481) (lf 110512261177481)) (lf 1333091880732508196) (lf 13758931085) (lf 3260675)) (node (node (lf 46732801187861) (lf 15301640259) (lf 46732801187861) (lf 46732801187861)) (lf 29140480991253) (lf 119311441764505) (lf 3522869)) (node (lf 7969822186296669536392) (lf 4094124085) (lf 9371954918371161194702) (lf 3309923))) (node (node (node (lf 11074117765) (lf 10469269532) (lf 11074117765) (lf 11074117765)) (lf 29140078370853) (lf 125908377182341) (lf 16712130791)) (node (node (lf 112711552966797) (lf 139649252048936) (lf 112711552966797) (lf 112711552966797)) (lf 1925295) (lf 53331750412361) (lf 3440913)) (node (node (lf 117108257235077) (lf 13422649416) (lf 117108257235077) (lf 117108257235077)) (lf 34638307581975) (lf 8265118743802991411352) (lf 3440961)) (node (lf 4093878293) (lf 864795044787617948) (lf 59930162274341) (lf 3342701))) (node (node (node (lf 11208351879) (lf 16644276252) (lf 11208351879) (lf 11208351879)) (lf 125905692565637) (lf 118211393151111) (lf 1007675)) (node (node (lf 44532435656713) (lf 12214362166) (lf 44532435656713) (lf 44532435656713)) (lf 7449485359) (lf 14430150867) (lf 3522841)) (node (node (lf 10256632912558071889926) (lf 15772336214) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 101717107974313) (lf 6510256157) (lf 3539273)) (node (lf 14966546575) (lf 12953575599) (lf 1892581) (lf 3391869))) (node (node (node (lf 40133852274697) (lf 14227767331) (lf 40133852274697) (lf 40133852274697)) (lf 88859811120685952352403462) (lf 12175328519692063703106) (lf 17114816703)) (node (node (lf 10403094675) (lf 117660629778496) (lf 10403094675) (lf 10403094675)) (lf 11215908654132681342992) (lf 52232641470487) (lf 3522857)) (node (node (lf 14429905047) (lf 16644882534) (lf 14429905047) (lf 14429905047)) (lf 136902151184537) (lf 12913153249393756520526) (lf 3424599)) (node (lf 53328528744465) (lf 12953559225) (lf 909419) (lf 92368640737296)))) (node (node (node (node (lf 1089541) (lf 10201096216) (lf 1089541) (lf 1089541)) (lf 123708011454617) (lf 55531042021381) (lf 2056439)) (node (node (lf 7379454317793767399558) (lf 105564391079976) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 11342766217) (lf 6376005711) (lf 3350935)) (node (node (lf 83418980840616371656237074) (lf 1925187) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 11363464594523139899412) (lf 136903762043033) (lf 3473719)) (node (lf 10537361555) (lf 4362575917) (lf 6510223393) (lf 3457381))) (node (node (node (lf 13221798021) (lf 100066027552796) (lf 13221798021) (lf 13221798021)) (lf 55528894308389) (lf 56630151028807) (lf 17114783959)) (node (node (lf 1215997189231337478) (lf 13087703092) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 3288703013) (lf 44535388905489) (lf 3277077)) (node (node (lf 117110136348821) (lf 117661971955796) (lf 117110136348821) (lf 117110136348821)) (lf 1396149973036613654) (lf 1794139) (lf 3547567)) (node (lf 720662262378037388) (lf 35738356211759) (lf 13134568224772871192612) (lf 3309935))) (node (node (node (lf 13356032135) (lf 12080021539) (lf 13356032135) (lf 13356032135)) (lf 8412490009117514285188) (lf 8486430125394151096454) (lf 17114816731)) (node (node (lf 82209907429036952849055752) (lf 117659958689846) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449600047) (lf 14430134419) (lf 3178789)) (node (node (lf 118207768879251) (lf 126458870415456) (lf 118207768879251) (lf 118207768879251)) (lf 106115288719513) (lf 696397) (lf 3293515)) (node (lf 855771900466610318) (lf 12819292335) (lf 1892521) (lf 3506557))) (node (node (node (lf 84122371432583) (lf 15033172003) (lf 84122371432583) (lf 84122371432583)) (lf 127005875314855) (lf 1925325) (lf 2089185)) (node (node (lf 1220629) (lf 12885778496) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 1540282755446358038) (lf 3260715)) (node (node (lf 13745439023113) (lf 17046683755) (lf 13745439023113) (lf 13745439023113)) (lf 9150449853405299277976) (lf 123710025162959) (lf 3178845)) (node (lf 10805813401) (lf 565315) (lf 2056427) (lf 9664225296))))) (node (node (node (node (node (lf 286739) (lf 126453501706256) (lf 286739) (lf 286739)) (lf 12953329817) (lf 1630403) (lf 69826438291535)) (node (node (lf 84122371432581) (lf 15436374118) (lf 84122371432581) (lf 84122371432581)) (lf 8486285992611741450374) (lf 1053962173398220994) (lf 1843393)) (node (node (lf 46732801122323) (lf 13423370312) (lf 46732801122323) (lf 46732801122323)) (lf 12550840499) (lf 9076798002144061571222) (lf 3309873)) (node (lf 88520954929289) (lf 12685107355) (lf 140202699612375) (lf 3408225))) (node (node (node (lf 4630683653) (lf 123155503644696) (lf 4630683653) (lf 4630683653)) (lf 417827) (lf 125907840344261) (lf 2056403)) (node (node (lf 95117487743109) (lf 117659019165736) (lf 95117487743109) (lf 95117487743109)) (lf 876591) (lf 7449862223) (lf 3547567)) (node (node (lf 99516339626131) (lf 17046683715) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163571348) (lf 119311307448473) (lf 3211583)) (node (lf 12550627475) (lf 106115557187741) (lf 6913040483) (lf 3424615))) (node (node (node (lf 4764803079) (lf 116558702215196) (lf 4764803079) (lf 4764803079)) (lf 88255274414894044026257412) (lf 56630687883271) (lf 2040055)) (node (node (lf 13892722831) (lf 125356405981236) (lf 13892722831) (lf 13892722831)) (lf 12684992677) (lf 5839167571) (lf 3293463)) (node (node (lf 30238247673875) (lf 15772319828) (lf 30238247673875) (lf 30238247673875)) (lf 7010591510958326464662) (lf 14967070875) (lf 3227975)) (node (lf 14966595739) (lf 11732417495893935570990) (lf 61029808365607) (lf 3506547))) (node (node (node (lf 40133852209159) (lf 12886237248) (lf 40133852209159) (lf 40133852209159)) (lf 30239321546759) (lf 12101424440460528091144) (lf 892989)) (node (node (lf 87970662170760) (lf 15772074038) (lf 87970662170760) (lf 87970662170760)) (lf 35737416622121) (lf 1531270608053633044) (lf 3309863)) (node (node (lf 118207768879239) (lf 126459138850916) (lf 118207768879239) (lf 118207768879239)) (lf 106115288703129) (lf 53332690034775) (lf 3375445)) (node (lf 999903581216882830) (lf 35738356260913) (lf 2040009) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 85772107743256) (lf 1597573) (lf 1597573)) (lf 15101075617) (lf 46734412161093) (lf 1007715)) (node (node (lf 110511187370117) (lf 1925283) (lf 110511187370117) (lf 110511187370117)) (lf 26940786663433) (lf 630853) (lf 3195139)) (node (node (lf 29138736029701) (lf 14362894422) (lf 29138736029701) (lf 29138736029701)) (lf 12550824083) (lf 123709622509781) (lf 3424565)) (node (lf 6789122479188201341064) (lf 1548349) (lf 14967038159) (lf 3514795))) (node (node (node (lf 10000343173) (lf 15771828248) (lf 10000343173) (lf 10000343173)) (lf 1466531) (lf 125908377247941) (lf 1728691)) (node (node (lf 112711552868493) (lf 11275165736) (lf 112711552868493) (lf 112711552868493)) (lf 1417379) (lf 13893165199) (lf 3211535)) (node (node (lf 99516339658901) (lf 123158724870216) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 136904298930329) (lf 3350935)) (node (lf 2214830107) (lf 106115557073053) (lf 1876069) (lf 3178861))) (node (node (node (lf 10134560903) (lf 126454307012636) (lf 10134560903) (lf 10134560903)) (lf 125906229469349) (lf 118210990497927) (lf 2056315)) (node (node (lf 927837190414786694) (lf 16644472884) (lf 927837190414786694) (lf 927837190414786694)) (lf 1433647) (lf 5839151123) (lf 3424537)) (node (node (lf 47832447000599) (lf 125358687682646) (lf 47832447000599) (lf 47832447000599)) (lf 9076653869361651826838) (lf 745557) (lf 3424585)) (node (lf 12819062935) (lf 106115691372719) (lf 1612345298024710182) (lf 3187075))) (node (node (node (lf 40133852209157) (lf 1597603) (lf 40133852209157) (lf 40133852209157)) (lf 56628540137479) (lf 119310502109321) (lf 1720444884832075838)) (node (node (lf 3422724115) (lf 13087801408) (lf 3422724115) (lf 3422724115)) (lf 35737416605713) (lf 117112082825364) (lf 3424553)) (node (node (lf 118209782145171) (lf 139653278580836) (lf 118209782145171) (lf 118209782145171)) (lf 136901614280857) (lf 69825498701903) (lf 3539285)) (node (lf 35736342732817) (lf 1441187619047604256) (lf 1117019166727536808) (lf 83572547584016)))) (node (node (node (node (lf 1335443) (lf 98966247473176) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 46734143692805) (lf 811059)) (node (node (lf 110512261243017) (lf 17046986878) (lf 110512261243017) (lf 110512261243017)) (lf 1333088032240467976) (lf 13758922892) (lf 3293443)) (node (node (lf 46732801122309) (lf 15302418532) (lf 46732801122309) (lf 46732801122309)) (lf 1387141674136125476) (lf 123709622509769) (lf 3359031)) (node (lf 7969822190145161576584) (lf 35738221977645) (lf 1843297) (lf 3375461))) (node (node (node (lf 13221601413) (lf 10940022812) (lf 13221601413) (lf 13221601413)) (lf 24741763391493) (lf 8412634141899923931268) (lf 16712130775)) (node (node (lf 918828891648401540) (lf 100067638165556) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532067) (lf 44535523123217) (lf 3457297)) (node (node (lf 117110136316053) (lf 15772221512) (lf 117110136316053) (lf 117110136316053)) (lf 1396149973036711974) (lf 9150562459341049888920) (lf 3473729)) (node (lf 88521223397525) (lf 1564735) (lf 1603340847750594628) (lf 3211631))) (node (node (node (lf 13355835527) (lf 139648446742556) (lf 13355835527) (lf 13355835527)) (lf 125906229436549) (lf 127007486173319) (lf 8523833435)) (node (node (lf 44533509398537) (lf 13087719478) (lf 44533509398537) (lf 44533509398537)) (lf 4228243495) (lf 14698586323) (lf 3195163)) (node (node (lf 10256777044238822162438) (lf 16644751446) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 101717107974297) (lf 794701) (lf 3162443)) (node (lf 14966841499) (lf 12819325111) (lf 15504023721) (lf 3416479))) (node (node (node (lf 40134926016521) (lf 14228414548) (lf 40134926016521) (lf 40134926016521)) (lf 100617059377319) (lf 1695949) (lf 1148555360443547838)) (node (node (lf 12013707411) (lf 123158187999296) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 47834326425623) (lf 3162411)) (node (node (lf 118209782145159) (lf 139653412798566) (lf 118209782145159) (lf 118209782145159)) (lf 136901614182553) (lf 12913288357382577635406) (lf 3473751)) (node (lf 53330676293657) (lf 12953559201) (lf 876643) (lf 98965710602256)))) (node (node (node (node (lf 1409359877) (lf 13087473688) (lf 1409359877) (lf 1409359877)) (lf 8265006124671490523280) (lf 97926090784102505085681668) (lf 2023651)) (node (node (lf 7379454317793767399556) (lf 11274838056) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 11342749833) (lf 7449747535) (lf 3449251)) (node (node (lf 83418980840616371454885892) (lf 1597547) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1387141674136010772) (lf 123709622493385) (lf 3506487)) (node (lf 12550643867) (lf 4362575901) (lf 1585320401457250336) (lf 3506533))) (node (node (node (lf 7231862348606289805445) (lf 105563585773596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528088969221) (lf 56630687899719) (lf 17114783927)) (node (node (lf 1216014783430647814) (lf 109963242962996) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 4094042157) (lf 53331750363153) (lf 3326229)) (node (node (lf 117110136283269) (lf 123159530176596) (lf 117110136283269) (lf 117110136283269)) (lf 11437260579116744491030) (lf 778331) (lf 3178821)) (node (lf 846764701413228692) (lf 69823350956087) (lf 1603340847750348836) (lf 3342703))) (node (node (node (lf 7305658333200028598407) (lf 12080930868) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8412526037914533249156) (lf 8486466157489704943750) (lf 17114816699)) (node (node (lf 720655664502898824) (lf 123157516910646) (lf 720655664502898824) (lf 720655664502898824)) (lf 12819226791) (lf 14698569875) (lf 3227941)) (node (node (lf 10268893319) (lf 15033262176) (lf 10268893319) (lf 10268893319)) (lf 101717107875993) (lf 696349) (lf 3342667)) (node (lf 999887088542466190) (lf 140200551833775) (lf 2040037) (lf 3539325))) (node (node (node (lf 92918464454791) (lf 15033720928) (lf 92918464454791) (lf 92918464454791)) (lf 100617059360903) (lf 1695939) (lf 2089153)) (node (node (lf 15944596496403) (lf 15772155968) (lf 15944596496403) (lf 15944596496403)) (lf 3959873587) (lf 1540278906820018198) (lf 3309867)) (node (node (lf 1261025489527685140) (lf 17047576702) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4228358203) (lf 140202833862871) (lf 3342685)) (node (lf 10805813393) (lf 581699) (lf 7315693645) (lf 13087408144))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ea4c1c43f09f5 0xd3a4c2c4450ad6 0x1e221a3c3470c46 0xcb21a7c6cf0f9a) (w 0x261e09c82510762 0xcb24c4c3050695 0x19c24c5c139049a 0x131c27e498d8ca2)) (q (w 0x26463088670931f 0x14023ccc7d70f31 0x60c36586a90ee2 0x2de24a80b69327) (w 0x265617c81130631 0x163631e858d0a05 0x1d2c4cbc7e30ee1 0x10fc23485011333))) (q (q (w 0x173c30b833a9337 0x1a8435187a90e3e 0x9a428087770ef2 0x1f8c38b46a1887e) (w 0xce44cfc6cb133b 0x1f524d0c2f902fe 0x265c36549a38fae 0xce24d3c4fd134b)) (q (w 0x1f9c38f86710c26 0x1dd43bc869f0d46 0x202c17888b29353 0x13f24d5c07d0106) (w 0x189c27549ad8c32 0x58c31e8506935f 0x26ce3f187e09363 0x141628286210a15)))) (q (q (q (w 0x13b2285c57d0896 0xc624dac13f085a 0x26de30c83990216 0x26e6186830b0355) (w 0x26ee48083771139 0xae24dec209032d 0x65a1e6c3cd07aa 0x169c2e549bf840e)) (q (w 0x22fc29288c09383 0x14c449549c3919e 0x149c4a449c58a52 0x208a4e2c9c51272) (w 0x271441888210a4a 0x14c4297892e938f 0x258c29689389393 0x14ac41349c99392))) (q (q (w 0x14ae4e488311042 0x1d9a4e5c13709d5 0x24024e6c7710fc6 0x1cca107c963041e) (w 0xdd44dd49cf8fae 0x27463e8875886eb 0x26ec1ba83711165 0xdd63f1878486e3)) (q (w 0x139a4ddc59f0fc2 0x1f0c30d49cd939a 0xdbc45947c38d52 0x8240c8436b86d6) (w 0x1c3e3e6870e93a7 0x27563d487c10eed 0xd1a4ebc99d0e15 0xf841a549d987c2))))) (q (q (q (q (w 0x1f5c3b449db8c7e 0xdd61ba877093bb 0x1e324efc6a90e15 0x278639c878d8f1e) (w 0x14224f1c9cf0e19 0x1844336444d889a 0x279e35187ea93cb 0x233a4f4c42509d1)) (q (w 0xdae1b5889906ee 0x19c24f5c44f0a09 0x1f8c39849ed877e 0x1b5e3e886d693df) (w 0x1cc24f8c6c102a9 0x7f40ee49f3933a 0x20ec09b884693eb 0x27e6311832693ef))) (q (q (w 0x77a4fdc42509e1 0x1c5c19b49fd83fa 0x233c09b894893ff 0x1a6634c86c69403) (w 0x252a363c9f307dd 0x1d72501c8d1026e 0xaac23a86ff0f06 0x281e1848326940b)) (q (w 0x113c00d4a098256 0x2836124832c9417 0x1c06155869d0e01 0x13ea507c4d509d5) (w 0x185c2dd4a119322 0x26c62c889b09427 0x1b0a50ac1fd0321 0x4c446046c38f96)))) (q (q (q (w 0xc9a4fbc9f7025e 0x1a743644a17860a 0x28663eb870c8d93 0x249644989250035) (w 0x286e3b6878f0e25 0x1daa50ec4e70636 0x16ec273879d0f82 0x287e22785088ed7)) (q (w 0xae2510c277068d 0x27bc3f043d987b2 0xfc2511c3ef13df 0x1e3c3b64a2593c6) (w 0x282e2038a0a8edb 0x1e8a513c2150321 0x28ae3cb8a298fc6 0xd32516c6570ce1))) (q (q (w 0x173a517c6210c5e 0x3d40ee4a2b9456 0x28ce30c84e69463 0x152237fc6ff0555) (w 0x13f20d1c4df0346 0x19141a644df9322 0x8b41178863146b 0x5940ad801a946f)) (q (w 0xfb251cc92911d6 0x1c5c19d4a3b93e6 0x1c3c3ec4a3d8d52 0x24ea51fc3190e1f) (w 0x1f343ec4a418b22 0x29162ad88449487 0x642523c67912b1 0x1a0c47a4a498126)))))) (q (q (q (q (q (w 0x29362ad880e9497 0x2062527c6791295 0x22da528c81706b2 0x2946528836306de) (w 0xfb2529c3bf066d 0x1a0c4794a558e62 0xefc51d833694af 0x1f564e787d494b3)) (q (w 0x6624e7c0fd0329 0x1f3439a4a5b825a 0x151c2ca4a5d8dde 0xec079801a8a8f) (w 0x151427484eb0a0e 0x27443db4a5f89aa 0x2842530c60b08ea 0x1a7c35187e70ef2))) (q (q (w 0x15b419b871b0e3e 0x1f343ba469f877e 0x13ec3bac7e70d47 0x184c30c89ed1423) (w 0x1d3a34fc56d0d3e 0x298e3c4874f8f9a 0x1c6a532c59f08d6 0xcdc38dc7e70f9a)) (q (w 0x1f2c3484a678ce2 0x29ae00486fb14d3 0x1d6a377c7cd0ddd 0x29a623a800914d2) (w 0xc5a536c6290ced 0x1f2c3ad4a6f85f2 0x29ce30785b894e3 0x13ea53ac3050651)))) (q (q (q (w 0x1f5c3a64a778ada 0xbe419b47698ed2 0x29ee11e85ba94f3 0x3ea34dc69d0d35) (w 0xb1c15c469d8612 0x2624194832707ae 0x154c4114a7d860a 0x2a064cb87d294ff)) (q (w 0x1c7c541c78f0ef1 0x281e0938a06950b 0xae2543c23d0529 0xefc53c4a898616) (w 0x2a361df8a669517 0x13ea547c61509cd 0x13ea548c6a90ee2 0x278c1f64a93898e))) (q (q (w 0xae254bc319152b 0x1f543344a998cbe 0x2a761cd83f11537 0x1d4a54fca850675) (w 0x2a8e3798aa18f1e 0x782552c29908d6 0x1a9c36a4aa783fe 0x2aa62c485068dab)) (q (w 0x22555c10d1075 0x27fa348c6930d22 0xf441a546938d52 0x2ab60cf81e093ff) (w 0x11a2557c0730305 0x1c043df4ab180f2 0x2ad60a2817e9567 0x2ade41c80791089))))) (q (q (q (q (w 0x8b41408a890695 0x2ae618283249513 0x1c8237ac6a70de9 0x1a0c45c47218d4e) (w 0x2af634188f89577 0x1c5255fc68311a5 0x29ac15546a78d4e 0x29ae1298ab88e2b)) (q (w 0x240a560c35914e9 0x19e44814ac38d06 0x2b1e33c88d0958b 0xcda37dc6fb0555) (w 0x183c2db4ac98c2e 0x1d6e3ad84749597 0xae21d2c3a50571 0x20fc1d4c3b10752))) (q (q (w 0x6842a44acd91fe 0x2b4632e858b159f 0x1c3638687d70d99 0x3a2569c7990e99) (w 0x1e643764ad583fe 0x2b6601c832695af 0xc9a56dc0310135 0x44c18d4add858e)) (q (w 0xefc3638a5295bf 0x1d463e087508d8f 0x44c5554ae18da2 0x2b8e05582cc9557) (w 0x139a572cae10309 0x184c4f647698ed2 0x1aa438b87e114a6 0x1aa60fb859f0f0a)))) (q (q (q (w 0xfba38bc3591571 0x1d43fa4ae78e6a 0xd644c44ae980f2 0x7dc0f6883e95d7) (w 0x2bbe309867095db 0x267c0c14af194a6 0x2bce4ee86cc933f 0x1a2c0044af589ce)) (q (w 0x1ccc1f8468b8d1a 0x1bc63e086f08d1b 0x269427f4af78da2 0x2a7e54f84fe95f3) (w 0x2b7a57dc3e10ced 0x17f454c4adf8d4e 0x2bf60a581829533 0x1cd4367c7cd0d9d))) (q (q (w 0x2c06185838c95ff 0xb7430583bb1565 0xc6a559c66d0ce2 0xcea581c1850e1a) (w 0x3f42754b0585f2 0x2c262ad8838960f 0x13fa585c6791169 0x144c5074b0d8c32)) (q (w 0xfc457f8182961f 0x2c4e03c81829623 0xa5a58ac10f0309 0x28ec53c4b17847a) (w 0x20f62ad883c9477 0x39258cc19d037d 0x19e44754b1b8156 0x14041ba859e963b))))))) (q (q (q (q (q (q (w 0x2b86570818286eb 0x2c5a58fc55b10ad 0x15b445a4b2180f2 0xc343184b23914e) (w 0x67407d4b2589b2 0x382594c129164f 0x1f8c3754b2b810e 0x2cbe0d081be965b)) (q (w 0x211a54aca95062d 0x13542834b318ab6 0x2cd62a9894a9667 0x1e0623a89d10f01) (w 0x29459545778aee 0xe1e1c383b293a3 0xfc2067c2e1019d 0x2a1427f4b3785e2))) (q (q (w 0xeac1d2433f867e 0x2a1616383b4874b 0xcf259cc9d70631 0x168a4f9c3ef13e6) (w 0x2a8c2344b3b8b02 0x2cfe20684f0967b 0x13b25a0c68112c9 0x5841a54b4389aa)) (q (w 0x2bdc0c24b4586c6 0x2d2603c8298968f 0x2d2e27f86150b95 0x1f9a5a6c0c501cd) (w 0x279c4c64b4f8f9a 0x1e6a5a8c6d313cf 0x2d4e3348a439486 0x1c5a5aac57d0a05)))) (q (q (q (w 0x140a56cc30515b2 0x24925abc4db0af2 0x2cb43b84b5982de 0x1e403988008ee3) (w 0xe9c1d782b896b7 0xc1c12e8324874f 0x1741a64b5d8562 0x2b4c2344b5f80b6)) (q (w 0x2d8e16481c496c3 0x2d9630386091409 0x11a25b3c6150b9d 0xc41944b699332) (w 0x173a5b5c1330332 0x1de430b878f0f56 0x1e6a19fc4ff067e 0x179c49b479b8f9a))) (q (q (w 0x1f864ef87e096db 0x1ea24efcb4f0f4d 0x2cb43d147a98f82 0x2cb62f3892a8f47) (w 0x174a52dc08f14b5 0x1f043ce4b4f8872 0x65c01781928f3b 0xc9c1c28a8496df)) (q (w 0x3141724a858652 0xe360cf838c96e3 0x2dce31f83d30691 0xcb25bac50f1665) (w 0x21525bbc02f0062 0x1d4c2354b798abe 0x4dc27647538f1e 0x1a6e34d800896f7))))) (q (q (q (q (w 0x11b25bec5790a09 0x10fc19f4b7f80ee 0x2e0e06281e49703 0xf625c2c0c101cd) (w 0xacc1da43d987be 0x2e2612b8328970f 0xc144c482df0699 0x2e362d385cc9717)) (q (w 0xca25c7c6431311 0xedc1a34add95ba 0x19f44c04b9184c2 0x1cee39e873a9727) (w 0xf741a382e103c9 0x2e5e1ec8988972b 0x173a5ccc0350389 0x29f25cdc43f0b4e))) (q (q (w 0x18fc5cb4a7d9716 0xf4c31f8988972f 0x2e7606384b287a7 0x37a3bcc9e70ef1) (w 0x18c24f3c05100aa 0x2c0a14b9f81f2 0x1641a44ba18022 0x1e9e3e687a69747)) (q (w 0x64a3e6c03309d9 0x19443374ba582c2 0x2ea61cf884e974f 0x108423a8a710e81) (w 0xc140b089da8843 0x2eae31285c294e3 0x2eb601a82c904b9 0x33a05bc037016d)))) (q (q (q (w 0x8ac5d640cf80aa 0xa161168284975b 0x198a188c22f0621 0x101c22f46638bfa) (w 0x116e203845a88bf 0x16b222ec40708b9 0x101421b45ad8816 0x142e28b850a886f)) (q (w 0x972143c22d050d 0x8ac12c425d8456 0x97e115825e84b3 0x2baa12dc22b04b5) (w 0xd4c1e94aeb8c72 0x29c61ab8a7087a7 0x9c2302c5f30c09 0x89413a4271844a))) (q (q (w 0x9ce112827284eb 0x134a181c2270605 0xff421144d38802 0x11261ff84488847) (w 0x107a306c5f50c19 0x17d4305441f87fa 0x16a62fb85a88c17 0x91a122c2230489)) (q (w 0x225c51c42478446 0x2b364338acc9473 0x2d1256cc35915b1 0x8444e84b458c72) (w 0x2a263218a8893a3 0x297a5aec2b716b9 0x17d45b24a5f890a 0x1a5e34b800896cb)))))) (q (q (q (q (q (w 0x22347c68f0011 0x1a9401540098d2a 0x1a5637b82aa8057 0xaaa352c6f90555) (w 0x1c2418142ab8dfa 0x1bde39183828607 0x11d21c1c7250705 0x1d6423a46f98eae)) (q (w 0x1c263ae84748dfb 0x12aa23ac75f08e9 0x1d9426944ab8ec2 0x1c8e3c985a889a7) (w 0x186a2d4c7950b51 0x1f2430d47258f8a 0x186e3e3861a8eaf 0xe0a37bc7e30ded))) (q (q (w 0x1f5c39243838fae 0x1ade3e086b68e4b 0x1b4a255c7c10955 0x1cf401546d38f1e) (w 0x1a563e786948057 0x1a3a37cc7cf0df1 0x1f44352468f8fa2 0x1bf63e886fc8d4b)) (q (w 0x1aea355c7cb0d55 0x1f2c36f46bb8f96 0x1b963e586e48dbf 0x1d1a39ec7cb0e81) (w 0x1f2c39147418f96 0x263dd80088e47 0x1ab2155c7bb0555 0x1e0c35946ad8f06)))) (q (q (q (w 0x1d0e3c187428d67 0x1a5a3a3c7830e91 0x1e0c38446978f06 0x1cb6397872c8e13) (w 0x1b62370c72f0dc1 0x1cbc37446d98e5e 0x1afe39786be8dd3 0x6a397c9210035)) (q (w 0x102400d447f88fe 0x1016202801a8813 0x6a3a4c86b0035 0xfec00d4759923e) (w 0x101e203801a87f7 0x6a205c40b0035 0x121400d447988f2 0x1d76450801a890b))) (q (q (w 0x6a3afc9170035 0x242c00d4761920e 0x1e0e477801a8ecb 0x6a3c7c9290035) (w 0x235c00d4793921e 0x1eee48d801a8f2b 0x6a3e0c81f0035 0x22f400d47c59226)) (q (w 0x1f263ff801a8f8f 0x121a00dc8430035 0x21bc24340198032 0x3e00784868f97) (w 0x1f2a00ac015090d 0x223c3974487911e 0x16b611885ac8e5f 0x1d623a4c2210e91))))) (q (q (q (q (w 0x21b41fd4759911a 0x8c6118840a87f7 0x1c8a205c2290b51 0x216c3ae45a98452) (w 0x1d76441875e8e47 0x1d923afc8730ec1 0x219c3c1476190ee 0x1e0e44b878e8ecb)) (q (w 0x1e523c7c87b0f25 0x221c3dd479390c6 0x1eee40987c08f2b 0x1f1a3e0c87f0f89) (w 0x1fcc3e447c590be 0x6e41b801a8f8f 0x297a3e4ca89068d 0x56c3b247cb8c3a))) (q (q (w 0x284c18b47cf82ca 0xbec38a47d1847a 0xc6411d87d785fa 0x1e643e847e3863e) (w 0x6449247d19432 0x1fce4bd800f002a 0x1ffe0b2815b0809 0x207e0b2815b1249)) (q (w 0x20de3f687210671 0xc9a421ca850691 0x18a432f8add076a 0xb042488a0490d7) (w 0x21be2dc85bb0be6 0x223e45f843f1191 0x140426784410d21 0x93419448a189fa)))) (q (q (q (w 0x136420248bd860a 0x23be27889cb11af 0xc5a483c9a9131d 0x279c1a6490b944a) (w 0xc92487c64502ee 0x2d7418389138072 0x246e39f841e922f 0x29a248fcbad0389)) (q (w 0xc62490c4cb0992 0x24a650c89dd1466 0x272e132826b0e29 0x245e1838917064d) (w 0x28b2509c1470d21 0x3c40cd4a258ad2 0x28b6084818481e3 0xe32519c2691719))) (q (q (w 0xcd414c4a5f860e 0xbfc38a4a698306 0x2a2614b8337047e 0x2d7611282230529) (w 0x2eb626e816d01f5 0x2ebe093819d0612 0x29a637a86d514d1 0x1b160ab80090d89)) (q (w 0x2ec603680650d35 0x1a6c17f81470671 0x8e413382630e02 0x2ece14d8299047e) (w 0x51c5dac3010671 0x2edc5d88bb2976f 0xd4c0ba89fe9763 0x27fe4748645060a)))))))) (q (q (q (q (q (q (q (w 0xa6419985b30e49 0x2ae2199c1830536 0x8cc19545b386a6 0x2435e4bb381fa) (w 0x9408f814b0013 0x6140c1829b176e 0x1bd436a872114d2 0x2ee624a80b88d7b)) (q (w 0x2eee3fd81ff107d 0x173a5dec13f0ec9 0x1bd45d84bbf84d2 0x4f42754bb18e42) (w 0x112e225858c9783 0x1fca2c6c13f09d5 0x1d925e1c58f0b12 0x2f1600780150032))) (q (q (w 0x2f1e03c841508d9 0x3a25e4c2670675 0x2e125e5c0a50116 0x2ac06f4b858102) (w 0x284e0a58a12979b 0x19a24f5c17313d5 0x10da5e7c5f30bf2 0x7142778495006e)) (q (w 0x14442754bd1827a 0x287e0b98a1e97a7 0x2f565e58b851249 0x2f4e09e84d517a5) (w 0x2f5e0b681731249 0x19ba5acc17716b1 0x6125ecc2d305aa 0xc141bd4bdb81fa)))) (q (q (q (w 0xa5a5eec32d0656 0x1b5403281830092 0x5d42844bdf8dea 0x2f8e119829697c3) (w 0xbd617a86950e05 0x1d8a381c0270b7d 0x130626087638df2 0x9c20f869b0e89)) (q (w 0xd4c1934be587fa 0x9c0c24be7860a 0xffc1fe8ab097d3 0x1b26364847497d7) (w 0x173a5f6c5f70b71 0x88c14b4bef8c2e 0x2408f4bf1844a 0x2fce1198bdc8013))) (q (q (w 0x2e32025c04b0b9d 0x6125fac2d505a2 0x172a5fbc06d0222 0x2fee2518bf9894e) (w 0x1d140c28079083d 0x2fa25fec69b0012 0x3b434d4be980da 0xa4411f81850306)) (q (w 0x12e024804a97ff 0xa5a600c5a70b6d 0x8fc3814c0380f2 0x19140ba83508e07) (w 0x17e42fa866c980b 0xeec32c8670980f 0x302e24985b69813 0x13ba606c5a70095))))) (q (q (q (q (w 0x1e42354c0f89aa 0x1b9c34c81569823 0x1a662dd85a704ea 0x15bc2cf849f0cd9) (w 0x2fb62f98bec9827 0x305630082bf0cd1 0x241260bc3bb07d9 0x2fac484884117a6)) (q (w 0x2b2e565866897d7 0x2260cc4b508d5 0xf42024c1b81da 0x2fa434c8296983b) (w 0x612000c00100da 0x199c1f6469980f2 0x29cc60a4335866a 0x2ecc0c24be98c02))) (q (q (w 0x2ece36a806517be 0xa5a57ec06515f9 0x1b414d4bdf804a 0x14442264c15847e) (w 0x12460d444d89aa 0x2d7414c8183030a 0x307e369817e96bb 0x23ca3a3c7470891)) (q (w 0x1bc414c4bbd977a 0x2bdc14d4c218da2 0x183c6094c23830a 0xa6c07e8bf2984b) (w 0x4f42774bf3830a 0x247c5ee4c2789aa 0x30a61db8670923f 0x2d7260ec22b1839)))) (q (q (q (w 0x1bd45f94b5d982a 0x2fce14481790daa 0x182a5e2c8ff1789 0x17dc2db4c2b8f72) (w 0x19643374c2d8be6 0x30c606380e4985f 0x30ce38487b30c09 0x60a61ac7bf0c15)) (q (w 0xe4c60b4c37869e 0xb9c17686fe982f 0x2411980009873 0x2fcc5d98bdd05ce) (w 0x1bd4144831302f2 0x614076874d0f32 0x63aa86d50306 0x11b425f81ff1015))) (q (q (w 0xa240bc891f0002 0x24044b689231122 0x309c20688e9060a 0x13ac288893900f2) (w 0x156c42a813d09aa 0x62a9894912ae 0x247e2cf8a6308d9 0x16440ba81ff1705)) (q (w 0x298e1ef82f11016 0x1cd436786ef16b9 0x298c4c04b5d87e2 0x156c42a88e91202) (w 0x1cec60b4a6392ae 0x11b450287551767 0x152c2ab85990ade 0x1cc44d9867097bb)))))) (q (q (q (q (q (w 0x28141dd8c1717e7 0x19445ee891f096a 0xb3c5ae82ed14c6 0x1e4000838f0752) (w 0x13ac20685111272 0x215426a813d184e 0x156c2ab854b1292 0x224444983130aa6)) (q (w 0x25b4491897b12f2 0x2f52000c90112ae 0x1ca41e44a6383fe 0xfbc52e82988793) (w 0x1c0c19a82968e53 0x60c0c28c1b047e 0x1b5437a879915fa 0x11b43aa874d0e76))) (q (q (w 0x309c49c840d00f2 0x16644a4885517a6 0x224418985530ab6 0xef439443359246) (w 0xcd44ab470384c6 0xcd6000890112da 0x1b3c0c181470335 0xfb439887350dee)) (q (w 0xe4c32a83b905fe 0x2d741ce86fe97bb 0x1b645ee8c390e06 0x247c25a870908ea) (w 0x303c49c840d00f2 0x252442a813d17a6 0x154c2ad85570a96 0x248c4bc88910626)))) (q (q (q (w 0x24044ab896d066a 0x30e45d840018002 0x11b436c875517ba 0x15bc2cc870908ea) (w 0x152c2ab855b077e 0x305c61c433580f2 0x12d439d86bd0e12 0xcd44f6891f0fda)) (q (w 0x2f4c42a4b5d80f2 0x2f4e2a9855b1292 0x1a22312c6250ced 0x5dc2844bdd8cd6) (w 0x11c2613c645089e 0x161c02787f3084a 0x18f422585030a12 0xfb261dc44f09aa))) (q (q (w 0x13542864c3d8e76 0x2fce5f983ec987f 0x31061a88261052d 0x103436a8bdb181d) (w 0x310e2cf891f0f22 0xfb2622cc091409 0x2b92623c6cf0e6a 0xf5c15c4ae581fa)) (q (w 0x312e57f81849893 0x2602626c6971871 0x8045e84c4f8cfe 0x252442a84d5075a) (w 0xa5a628c5530ab6 0x169c13485bb15ae 0x3156234844918a7 0x60008c5112ad))))) (q (q (q (q (w 0x2f9e1d6813d17cd 0xcf262bc269052d 0x2f4c4ab499f933e 0x12942e740018002) (w 0x2f4e13485a71466 0x314262cc6d515f9 0x24044058baf17aa 0x7b40fb81f510aa)) (q (w 0x64ab800103d2 0x2b625eac5531255 0x1f2c20386630712 0x140c318817702de) (w 0x135428986790a0e 0x243a3e5c3050c6e 0x2c0a181ff0156 0xf5c14382b90022))) (q (q (w 0x2bac5c58a7d069a 0x17642d687cb02ea 0x2d6c31b828902f2 0xc1403c893710e6) (w 0xe2448b414386b2 0x16b431885450cc6 0x18dc26a86790bb2 0x37c0558ab68713)) (q (w 0x72c0ed82b90aaa 0x5d45758b8b07ae 0xd640a183891256 0x18431b8289060a) (w 0x1e449b887316b6 0x76e09584ea8287 0x16c0ed858d0ebd 0x135428985070a06)))) (q (q (q (w 0x1e40008bd50c6e 0xfbc5db8c4c921f 0x1fb439d8721182e 0x24ec48bc3bf131a) (w 0x236448785650b22 0x19403680010286 0x241449a887111e2 0x16b43e5414380f2)) (q (w 0xc141ac83890bb2 0xe3c5f18ab8921f 0x1b3c378873507da 0x3f413081850da2) (w 0x2bac53e834d076e 0x24dc439863702ea 0x23c446c8359060a 0x243c2fd87ca926f))) (q (q (w 0x243e62583ee8f97 0xfb4119838f0e2d 0x1b3c3788735052e 0x29f407e81850da2) (w 0x98457583b7128e 0x2ade1828359069a 0x6145adcaf7052d 0x2ada5eac0fd0466)) (q (w 0x5d414487cb0aa6 0xd640ba8a370c6e 0x13b42068468989b 0x101c368813f0ea2) (w 0x5140b984390306 0x144c0ed85070a06 0x236a628c63709aa 0x218c6288c5b8aa6))))))) (q (q (q (q (q (q (w 0x40a18937189a 0x1bc45f18ac0926f 0x60c3b286d10272 0x5140bb816f04c2) (w 0xc1431b89890692 0x9845ea4be386b2 0x2b341a68a7d1572 0x20fc5f183dd02ea)) (q (w 0xc141ac88f30aaa 0x219c47f88d30f96 0x50c31b8289126e 0x17ec31847cb8002) (w 0x18dc26a83890bfa 0x2ada1c4c359060a 0x18dc479887702ea 0xe262a982890712))) (q (q (w 0x20f249bc00f086d 0x316c26a85131782 0x50c00087cb0712 0x24ec44b8c508713) (w 0x16ec1fe886e8f97 0xbfc131828b1826 0xfbc11386130c2e 0xefc19c833d144a)) (q (w 0x267436687990f96 0x1e2439a86cb1366 0x141c0a281830d9e 0x1f2e26a86370a26) (w 0x1f2c4418c511261 0x1c843d647cb8cf2 0x2ff25eac337156f 0x26743698bb715fa)))) (q (q (q (w 0x242443a86eb0de6 0x2a6e54d83ec97c7 0x2ff62b785690e11 0x19c448b8c590fd9) (w 0xe4c61c8bfd189b 0xa6414b85b51536 0x21d420c841117c6 0x19442ad8909128a)) (q (w 0x1d1c23445b5877e 0x1af43a78c3915fa 0x1f9c25a82ff0daa 0x19c43548a670fda) (w 0x251443a85b5066a 0xefc328855b1212 0x19bc38d8bb68e8f 0x1ef423a860b0d36))) (q (q (w 0x245c5fe856f0ad2 0x19441df84190822 0xfb433385be97c7 0x1f9411f873b0f32) (w 0xcd433889170fda 0x1d1c131826717c6 0xefc484894510ea 0x8fc62645bf8ca2)) (q (w 0x9a42da8c53066a 0x251443a86510b7e 0xa5a19ac3bf1212 0x1bd45d88afd17fe) (w 0xb9c38145b58daa 0x15bc2b4875a8b7f 0x1bd461c83328e07 0x1f9430c82ff0daa))))) (q (q (q (q (w 0x195c5128a670fda 0x1c0c35484b50eb6 0x10642088a130d2e 0xefc4cf814b028e) (w 0x1bd41768a888667 0x15643aa86bd0e42 0x51c2df84bb08da 0xccc1df899f0296)) (q (w 0x8fc3aa8c548ab3 0x11d43a08a130b6a 0x15bc2b485590e06 0xccc1df899f0296) (w 0x16ec11c8a888ab3 0x185c39086f50f32 0x19c453387ed0fca 0x1b1c15f8a048b6b))) (q (q (w 0x184c32c865714b2 0x1aa425a84bb0b6a 0x51c0a583330ab2 0x15662df83bf133e) (w 0x250433c83351295 0x418987cb1256 0x23c462888f28b6b 0x50c00085b510ce)) (q (w 0xbfc53345b58712 0x19e44be45bf8cb2 0x1af633c89268d53 0x16ea349c6930dd5) (w 0x154c2da46c795ae 0x135428984e88b6b 0x1f2e206892b0e8f 0xccc48bc5911295)))) (q (q (q (w 0x1d1c1fe8875128a 0x11a23e5c40d0f96 0x1b4428487510872 0x11e4544c18502e6) (w 0x13ac49b80fd027e 0x225c4bf85890b1e 0x1d1c0ed8a410b22 0xefc48b84d50a26)) (q (w 0x2b942754a418c6e 0x142449d84391562 0x245c26a85130b22 0x26cc5784ad78c6e) (w 0x25142ac4ae5933a 0x2fac587892b10ea 0xfb40c280fd036a 0x2b9439886cb0e96))) (q (q (w 0x29044cf814515ae 0x43e585650626 0xefc2c8896e836b 0x61457286ca8ab3) (w 0x16444b784eb01fa 0x250426a85130ab2 0x6d62b28001036a 0x245c3a3840d1481)) (q (w 0x16343c14559877e 0x144c0ed8ad702e6 0x16443a3840d09aa 0x4f452247cb949e) (w 0x245e28984d509d6 0x1d2c4cfc9b31319 0x182c3f686729483 0x5143dc81830daa)))))) (q (q (q (q (q (w 0x10e422485090e82 0x11245208ab08893 0x245c206891f096a 0x18dc26a85130e8e) (w 0x24aa224c5650002 0x1f2c1898449066a 0x9a42ac826304ce 0x6120dac001036a)) (q (w 0x144c27580fd16a2 0x1f2c0da894109aa 0x6d600085590aca 0x13ac07e8a891779) (w 0x23c431b8747081a 0x23cc26a851303b6 0xe240a18001036a 0x163c5e241438b6a))) (q (q (w 0x154c0a141b58b12 0xcd60ba89da8287 0xa641c4caf70305 0x8bc11583248893) (w 0x16d631483288ab3 0x50e00086830285 0x1d060a284390a19 0x1f2e0c2834f0b3d)) (q (w 0x23ca48bc13d161d 0x7dc57689170aa6 0x4f409f801a922f 0x434189169483) (w 0x267419c41438286 0x4ac20349178e62 0x26d626a89b49513 0x23eac7d507e1)))) (q (q (q (w 0x4ac5204ad78cf2 0x2b962a987609483 0x211a573c6cf15cd 0x17ec2d648478aa6) (w 0x267e4cf87308b5b 0xc9a576c2690e51 0x179c0a149139226 0x137420441438002)) (q (w 0x2d46328866c95e3 0x15da5d8c0ad0389 0x3140724bbd8a96 0x4f41d48326978b) (w 0x60c1308b5a97c7 0xf740a282330692 0x4f45f18a7d1582 0x19442ad8b5c96b7))) (q (q (w 0x7dc2a585570aa6 0x154c5ad893c96bb 0x21ec4aa855b1092 0x24b403c88f503ee) (w 0x23741ac83050c72 0x2d725adc0010286 0x25445ad82690666 0x21e400083130bb2)) (q (w 0x1e40fb8953121a 0x2b5c4ac894f125a 0x24f20a1c14311ea 0x30406f43338aa6) (w 0x50c2f3800095af 0x2fe2000c0010d06 0x10446054143887a 0x2d765fd859e96b7))))) (q (q (q (q (w 0x1a5c509826f0675 0x172a5f5c6ff0df6 0x2d745fcc49f0936 0x2fee3db860c96bb) (w 0x2ffe073802d01c9 0xd22626c2ef07e1 0x161c2814c5184ee 0x31561cd866898a7)) (q (w 0x19d633a838b0cc5 0x31660fa84bf0b3d 0x394073802d0171 0x5640af8722805b) (w 0xd3402881948173 0x317e30884fc98bb 0x141c02e81cb068d 0x662630c4d50a12))) (q (q (w 0x3140ee4c63810e 0x5a4517850898cb 0x31a6042840898cf 0x31ae28384ad08b9) (w 0x31b631b84dd0a12 0x814637c15f032d 0x170412e4c7180fa 0x13c0cc4c73807a)) (q (w 0x58c0c94c758326 0xca456e825c98ef 0x31ee05580e898f3 0x2d125b3cb671305) (w 0x1afc23a4c7d87ba 0x4b4043818e98ff 0x320e06280de9903 0x32160b581710e45)))) (q (q (q (w 0x1c8a643c4d50a11 0x2baa644c13f0256 0x2e8e18286391746 0xd1a645c43f0a01) (w 0x53434d4c8d84c2 0x1d6c23a88a10292 0x14044ea85ca991f 0x324e4ea85ce9923)) (q (w 0xd240a282610a02 0x13542744c958696 0x169c20a876a992f 0x326e2878a0e9933) (w 0x2d2e4cb8a291695 0x1f9a64ec74b08d5 0x19ba64fc46d0e9e 0xec45354ca193be))) (q (q (w 0x328e09c8b8894d7 0x6f2652c177190d 0x13fa0e4c1c903a2 0xbe418c4ca7829e) (w 0x307e60f87129953 0x32ae274803b09d5 0xcb419383091839 0x32be3408910995b)) (q (w 0x32c62b683bf1351 0x32ce09d842d09e1 0x79265ac63b0ced 0x14544d84cb7819a) (w 0x45418c49b189aa 0x32ee10381929973 0x32f620183ff177d 0x32da65fc43509dd))))))))) (q (q (q (q (q (q (q (q (w 0xff453d4cb78b06 0x1a9c3d04cc18806 0x141c25685089987 0x18dc2898506895b) (w 0x29261028a48998b 0x331e3e1870b0631 0x1c621b4c369064d 0x245c1f64cc98e4a)) (q (w 0x333617883ee9997 0x248a667c65113d9 0xbe43924cd18d02 0x33562f4889e99a7) (w 0x141a66bc5d91231 0x335a66cc50300b6 0x11a43a58a29197a 0x5cc22a8504997b))) (q (q (w 0x13542898cd899b7 0x14c2844cdd8c6e 0x33860b9850c99bf 0x1fac3418ccf11d9) (w 0xffc2b68a771506 0x1af648686bd0802 0x1a7a671c0750305 0x15b4667469f84d2)) (q (w 0x115622a850c99cb 0x27aa673c3cd07f1 0x57c0c74ce98b02 0x33b626c84ea99d7) (w 0xce2677c5830b45 0x4941fd4cf1877e 0x33d61cd831699e7 0x19ca67bc5531211)))) (q (q (q (w 0x4d46794cf99376 0x33ee2a9891099e7 0x210467ec131161d 0x24442a9855b1212) (w 0x244446a86bd19a2 0x2b407446bd99a2 0x2bce579818099a3 0xff41ff80791979)) (q (w 0x241435e881d11aa 0x1af64918cd50bce 0xfb22f7c2890bdd 0x145450748d583e2) (w 0x10ac64b4cbd826e 0x2aa626d8aa88857 0xd3264bc4db0a0d 0xd8c4914cff861a))) (q (q (w 0x65a681c6bd1a03 0x3172682c165010a 0x31840cb4c5d82ca 0x59431c8ca500a6) (w 0x341e322835098c3 0x1c9257dc63f15f5 0xbdc64a4315862a 0x263432883b70e4a)) (q (w 0x29dc3b98a830fd6 0xffc33c89270ada 0x1af431c84030802 0x1af4680892319ae) (w 0x14140e58196992b 0x19141438b5f00a2 0xb7c1a1851d02d2 0x13b46308cf28397))))) (q (q (q (q (w 0x147468186bd09aa 0x33dc64a890d1246 0x330466a4343995e 0xd0c4914c61922a) (w 0x325613e834c8687 0x64a66ac1370651 0xec0ca4cd78412 0x14c6334cf78066)) (q (w 0xc7a680c64500a2 0x11a43538061139e 0x1f4448287a10e9a 0x248c29485e718c2) (w 0x16bc1fe83ff047a 0x17a449149cf9a06 0x273e4e7889f18c3 0x2b7401e8c6104b9))) (q (q (w 0x22ec182813719aa 0x16bc1a186bd139e 0x191459949cf9a06 0x342634189229667) (w 0xe7c45d89f7142d 0xe3c27086bd0736 0x285c68488ec942f 0x248a4e7cd03139e)) (q (w 0x273e4e789150bbe 0x1ff250bc5650b45 0x2a84234820500ee 0x318444f8cc10f3e) (w 0x14a456081991176 0x24544828d031246 0x33cc21a8033085a 0x5940ad87ff183a)))) (q (q (q (w 0xff443683ff139e 0x33ea0b2c3430d7a 0x5960b289090d02 0x248a1a1c215031d) (w 0xf841a8416582ca 0xd54193479f8c7e 0xd541278a7490db 0x984536879e939f)) (q (w 0xe6c1f64c618b9e 0x33ee4d6833a99e7 0x2bc252fc3db14bd 0x1904282850708b2) (w 0x340e05681bc95e3 0x194452c859b14cd 0xa342344d09877e 0x11d2146cb9b087e))) (q (q (w 0x1132685c4930a7e 0xf14502444d8c82 0xb641384d0d8786 0xca2138c5cb0b9e) (w 0x343e1828359027a 0x344608381170d35 0x344e26c812b0d39 0x26740a789ad0671)) (q (w 0xe1415c4d15932e 0x345e0b08346870b 0xc6268cc0cf06ba 0x136c62947d78fae) (w 0x57c50a4c538c7a 0x64c0498532942b 0x89c67a4d1b831e 0x2a0c4c74cf58446)))))) (q (q (q (q (q (w 0x89c263856d0c36 0x88453e461b8452 0x20d268ec6391116 0x1a0443e4d1f8ab6) (w 0x93442c80011a43 0x5dc0b787491712 0xd641828ac110f2 0x2e6c4ea85009a47)) (q (w 0x179c4384d25887e 0x21f42b68d251a4f 0x186a694c2250d02 0x51468e461b8ca2) (w 0x1b4c0c2818301fa 0x216403c82970de6 0xd6411182250bd2 0x304c63f811e9a3b))) (q (q (w 0x1b543c287eb02fe 0x156c3bd89971506 0x1c00184fd0aae 0x19442b6888910d2) (w 0x21c2001c1f70a96 0x4f427585251a3a 0xc2628d1f03ee 0xe30d88750626)) (q (w 0xe7c43a8be31069 0x1fb439d83ed0aa6 0x2bac5c583b7131a 0x222c1108003028a) (w 0x15b41ac8639060a 0x3cc3a4400383ee 0x2003cad9064e 0xe2c5cf40038006)))) (q (q (q (w 0x9f415c87490b5a 0x222c110824904f6 0x5fa08fc639060a 0x157c43a438b988e) (w 0x2fc230dc749027e 0x17a442c80790712 0x514340887d03ee 0x19ec44a48699a4e)) (q (w 0x22140a288811a52 0x88444583a50502 0x2bde57b8bf09113 0x222412b816b0e91) (w 0x21a443280591a46 0x3cc30d42579582 0x21941d6883504ae 0x164003805910d2))) (q (q (w 0xd22003c359060a 0x18e4182800707a2 0x1e434886506b2 0x61202cc3cf18a1) (w 0x179c438807915ee 0x7ac07e85e910b2 0xea44328835150a 0x2e2c4458221074a)) (q (w 0x2bac1ac8639060a 0x93c08f4257800e 0x1cc178890e823f 0x8841298c488c37) (w 0xc1412b83251116 0x2bac1ac86391716 0xc44a4221800e 0x884340867910fa))))) (q (q (q (q (w 0xc941a6811f10b2 0xc1412b832715b2 0x2bac1ac86391716 0x1a0c4324003800e) (w 0x2042001c003000f 0x173a08fc00314e2 0x8861148225087e 0x105443a852916f5)) (q (w 0x1c942dd84c5081a 0x8a411182270f32 0x319c0e58aea84af 0x21e421c851d02d2) (w 0x95c3d282210b9e 0x177c2f3888110e2 0x18e411482250bd2 0x1944001881106b2))) (q (q (w 0x176408f8895110a 0x88c1128c028007 0xe0018890823f 0xd1a0e5c5111369) (w 0x8a613b822387ba 0x13f2434c21b01cd 0x1cc0c2488993ca 0x8861108d269117)) (q (w 0x19ba487c62f0651 0x27961df89b58e36 0x2bde33b86270a19 0x21c400082571021) (w 0x177c2f388591102 0x225432884f30bd2 0x19e444a8a530e32 0x894113800310c2)))) (q (q (q (w 0x19b212bc0071a42 0x2a32440c6510ada 0x19e444a86510ada 0xc4308227044a) (w 0x1a0443e825710f2 0x18143344003800e 0x294e1038ce684af 0x2242001c0031121)) (q (w 0x286467a88650d06 0x2172432c00310ba 0x2a3650c800319ea 0x1e942ec82211109) (w 0x21f2110c89110ca 0xc5a432c6810aa6 0x189c277488587ce 0x2cfe07e8b3e973f))) (q (q (w 0x304c24d861114ed 0x309c08f88708c23 0x4c409488110e92 0x218441a8b0f1956) (w 0x2a3468486ed0ab6 0x19e443e88950736 0x135411382250d02 0x21e443288750a26)) (q (w 0xe001885d0442 0x1c00185e910b1 0x1e10c8bca8007 0x2072001c0031121) (w 0x100c205411f82ca 0x88620185a882cb 0x3312112c3591745 0x145c674422789aa))))))) (q (q (q (q (q (q (w 0x10ae288842a8817 0x32922d4c3551179 0x86468147498c8a 0x20762f98d0a9023) (w 0x23ba41ac01118d9 0x144461d4859826e 0x186e0f9861a90bb 0x27a430c2bd17d1)) (q (w 0x76a04ec09d0016 0x254405409f89b2 0x169c53d41db9166 0x3b4025871490cb) (w 0xc6c18b82d306fe 0x1a9c53c833b052a 0x9a417c87210dea 0xafc18b47158006))) (q (q (w 0x1bd43538715052a 0xa5238ac26905f2 0x9a45fa82dd0d26 0x3b434b46939466) (w 0x16ec19d80270096 0x28643cc899d0636 0x1af417c86ed0dd6 0x9a411e85a7065e)) (q (w 0x7c18d48718006 0x1af417c86a70e2a 0x132c3ab4715865e 0x124434b841f0ca6) (w 0x16e4437802308c6 0x11c38a87a10b76 0x1d0c4388297052a 0x2f4c19786bd0dfe)))) (q (q (q (w 0x1a4c2d382690b9e 0x28cc2fa823d05f2 0x13443ab44cb8006 0x24843ab44d18cb6) (w 0x1d6c39e8655083e 0x246a329c0030922 0x13443ab868b0992 0xb0426586530cb6)) (q (w 0x16ec2dc84630922 0xcbc35e87150f42 0xa5451985f517a6 0x9a42e78297008e) (w 0xc6a231c0030b4e 0x19414b44c98486 0x286c18f44d184d6 0x196e2d686308ca7))) (q (q (w 0x1a4e4ce899719f5 0x10fc267814909fd 0xc6c66185ba8e2b 0x21be4d2898e8eaf) (w 0xe0419b487182fe 0x2b242e6438186fe 0x21e621f85ca90eb 0x3b45f2487d8b4e)) (q (w 0x224600181850306 0x13fa44ac14909f9 0x4fc54448ef887e 0x79c0fe81aa9437) (w 0x153c23a41ab83ca 0x544180833a9467 0x1a2c35c811894f7 0xaf412341198006))))) (q (q (q (q (w 0x2a260998c62848f 0x5760ae81230325 0x13aa546c1451a49 0x2e8e1938ac98c5e) (w 0x2f4e17c839b1a11 0x3132436c30510d9 0x245c1f54be583e6 0xe1248bc3bf05f2)) (q (w 0x6f40df82e30596 0x1412171c1e113fa 0x19b21c2c04f00a6 0x28124fec6570ae2) (w 0x2fa600185710ae6 0x167a315c62b09dd 0xc559448d891a 0x2d960018b649567))) (q (q (w 0x272a3f1c0030fc5 0xc34549cb8006 0x1a3e001868e8d17 0x1a6a490c0031241) (w 0xc348469b8006 0x1a5e00186968d23 0x1c0237fc0030dfd 0xc37d47018006)) (q (w 0x1a5600186948df7 0xaaa352c0030d49 0xc45042ab8006 0x1b1600186c49143) (w 0x28125f8c0031889 0xc61c4a058006 0xbd600182f497eb 0x306a004c0030011)))) (q (q (q (w 0xc5094c038006 0x2fae0018bea9427 0x343260dc003191d 0xc3eb4c278006) (w 0xe0018d108faf 0x255a61cc4b51409 0x209261dc8310a2a 0x30ee61d85130a52)) (q (w 0x311649e851d1045 0x311e090812d1249 0x1ee2624c6970dfd 0x1294220860b0d22) (w 0x28123dcc98314ee 0x3112626c4c105de 0x30f43f64c459876 0x318e34d8474987b))) (q (q (w 0xfb41f883b917e9 0xf144da8a7898cf 0x7124dac26d0c12 0xc6a0e1c1c3038e) (w 0x2d842db41c7847a 0x31b61ab8b8a96c3 0x158a599c1691665 0x27c263fc6f90efa)) (q (w 0xaac1e449f18d1e 0xf261aa8ab88557 0x2ae62b585670eb5 0x323e09983571711) (w 0x32e2652c3d90ced 0x103c6314cb98732 0x32563218c94998b 0x10b409a852709e1)))))) (q (q (q (q (q (w 0x33a609f84ee99cf 0xce25a7c261169d 0xa6a67ac2f9029e 0x18bc5bd4cfb847a) (w 0x4dc63a8327195a 0x32b622c8ce096f7 0x33860cb80f30331 0x602684c26914f1)) (q (w 0x59c3974d0b8226 0x602397cce1032e 0x4d43974ce18daa 0xb14265472f8332) (w 0xbe468483170786 0x1bac514899d1432 0x8f437687990b72 0x344614a8d0d8b4e))) (q (q (w 0x30d268ec14f0a01 0x133c3924c358e02 0x34860a884fc9a3f 0x101a691c1250325) (w 0x140201dc03b01ea 0x26f207ac56d1962 0xd7c68b49bd82c2 0x75e0eb81be9a2f)) (q (w 0x1c02693c175068d 0x260a694c391072e 0x34ae4cb89b31322 0x278c1f54d2d8e62) (w 0x181c001881c93c7 0x27b418c866904de 0x28644d18a790cde 0x1cc4399899d1366)))) (q (q (q (w 0x19441df82f907d6 0x4bc1da4d2f8736 0x3442698c3250652 0x272a688c269047a) (w 0x1ca2699c2fb05fa 0x251a69ac1f700f2 0xe745024d378aa6 0x10fc5b34d398726)) (q (w 0x34ee0fb83ee96cf 0x28a45f7cbef066d 0x349c4734d3d8e42 0x1432693c3b7077e) (w 0xc92517c175145e 0x1e414d4d3f8c46 0x350e08389f09a83 0xa1c142805d0e91))) (q (q (w 0x265c5148b669a8b 0x351e02e845c96cf 0x19ca6a2c5131a89 0xefc65889ad106e) (w 0x23ba339c56d029e 0x1a5c3734d49932e 0x1724533427184e2 0x15b465880f5135a)) (q (w 0x3d60a783bf0ce6 0x1eaa339c54b16c9 0x185443c46e78ea6 0x1f9c35187a71306) (w 0x24a23a9c56d1102 0x2b4c2324d4b8226 0x17a445845b78b6e 0x353630c89829163))))) (q (q (q (q (w 0x10642dd8ad31561 0x152c3ad8691047e 0x264c2ab814d0292 0x24742f8807903ee) (w 0x10dc0b08cf68be3 0x156c429813109e2 0x251c32485e708fa 0x239c2f8882f0aa6)) (q (w 0x15b43a986070d3e 0x258433c897f087e 0x17644b985a70d02 0x22c45b685df12d6) (w 0x64a23ec68311fe 0xbdc54a45f18262 0x13546a286311a4e 0xe6c11e8553128e))) (q (q (w 0x17f40fb8001119a 0x1a0c47f85fb056a 0x191c2ec88b10512 0x1a044b0867912fe) (w 0x11f44aa85df12d6 0x1cbc0fe8852856b 0x142422e80530ab6 0x179c24184d502c6)) (q (w 0x1a044b086490c8e 0x20bc23e89550bb2 0x1a044b08d37056a 0x11f662583f0856b) (w 0x120e4d489ad106d 0x14261df814f199e 0xc5a2fdc38f07d5 0x17f617c8d0913ae)))) (q (q (q (w 0xc5a15ac64b0569 0xefc5764647847a 0xfc452e829a8e5f 0x20de4f783ea905f) (w 0x139a429c05708b9 0x1bc50948b1882a 0x239e50986fa919b 0x318a47fc56d1a39)) (q (w 0xbec18b491d8202 0x255617f8336928f 0x25862b786070cd9 0x24a24b5c4391821) (w 0x168a4b9c113082a 0x31224bfc5810a1e 0x15c427d486190c2 0x1eba4d4c43f099a))) (q (q (w 0x172414b46958d2a 0x2bb634b8bf495a7 0x8e611c82ed0535 0x2ca2261c7630985) (w 0x1d8e26c830d02d6 0x2ca611f841d0b75 0x11b625d848f08d9 0x2cea5b6c3bb185d)) (q (w 0x99c3484c2f8a2e 0x133c3484cf78df6 0x5240a6869a9a3b 0x19541ca86689a4f) (w 0x353e0fb8cf29a6f 0x11926a8c4410d21 0x1a943714d538822 0xeec37f46e384e6)))))))) (q (q (q (q (q (q (q (w 0xcc2784d558782 0x356603e8a149aaf 0x2d9a6adc60f0b99 0x54c3484d5d84d2) (w 0xfac1458a789abf 0xb5c16e85cc8517 0x35861868b268b9b 0x33322f8c2130be1)) (q (w 0xad44bd4ccd83f2 0x1940a68180856b 0x6c60d883ea92f7 0x13fa6b1c1530d35) (w 0x3596693869b088e 0x2d42605c41b1815 0x359e2b984fb094a 0x19a203dc1f300f5))) (q (q (w 0xb4413a4d698c02 0xa5a6b5c2970536 0x195412b404d809a 0xefc33742578f5e) (w 0xa5c12382989adb 0x17e462a88fc848f 0xe6418f4d6f8be6 0x1a5c1814d71847a)) (q (w 0xe5c120831e8607 0x1ee023807a9ae7 0x5526b4c39d1ad1 0xd2a361c75b0d86) (w 0x193e30e864f1852 0xf2c1e7822d0571 0xf3e15a834b069a 0xa6a5efc01f17bd)))) (q (q (q (w 0x1f0a614c01f004a 0xc7a3e1c5f90bee 0x350a6bac235072e 0x11d26a1c11f022e) (w 0xb0414d46578cae 0x27c608f89f09aef 0x19c26bcc0c100bd 0x5926bdc65906fe)) (q (w 0x59621d843f0e12 0x64a6bec63f06a1 0x153c3ad4d7f86ba 0xe544a34d818aba) (w 0x27c607689f0928f 0x10fc23a86e904e9 0xb6c05f42758876 0x360e1b3832c8dd3))) (q (q (w 0xa5a023c0470099 0x11c27f80490086 0x8bc1168348808f 0x12462488604809b) (w 0x3616220806908d1 0x2ed26c3c2690ba1 0xad415c4bb582a2 0xf3615a83cc8573)) (q (w 0x29f23e4c2b50f91 0xad41d44a7d856a 0xe9615a83a48753 0xf621d3c2b5074d) (w 0xad45cb43d9856a 0x3e15a800e972f 0x6200ac2b50029 0xad449b4019856a))))) (q (q (q (q (w 0x2f8e15a8be2926f 0x294a171c2b505c5 0xad46524a53856a 0xd4c1b38818856b) (w 0xa5a652c3a5065a 0x3c3e24d89991a 0x36360b883469b17 0x32926c7c3bd0dfd)) (q (w 0x8043f84ca5849a 0x11925ddcbbb0416 0x215a6c8c4a3093a 0x9dc1d24d93875a) (w 0x6400a8d8a9b2b 0x365e0a281929b17 0x1c8a6ccc04308d5 0x16e26cdc00f0032))) (q (q (w 0xf8c15c4d9d8b4e 0xe441cb86fe9b3f 0x36861cf88388723 0xca26d1c44109fd) (w 0x16ea6d2c22f0456 0x45440b4da78b4e 0x19da555caab101e 0x36a631d867787c6)) (q (w 0x212a6d1c1531b45 0x1fc26d5c1fd0412 0x31426d6c1fd040a 0xc141d88acd07b2) (w 0x2832566c8670c7e 0x28361ef83d90752 0x36be04b852d0329 0x1f026d8c0630305)))) (q (q (q (w 0xf226d9c121025a 0xf5c15c4db5849e 0x9241e44db787ba 0xb8e0ce82e28793) (w 0x203c09381390f75 0x366e00a8d9a9b73 0x9ca64ac3051929 0x9ce53d8bb505ae)) (q (w 0x288253dc27b1b19 0x5841e74a219b6e 0xc1419689f90492 0x33ae0418cea9b77) (w 0x3312171c15905c5 0x5c43e04cc5882e 0x44434d4dbd82d6 0x5c1714dbf8206))) (q (q (w 0x370616e860a85c7 0x3f408a8dab031d 0x370e1618316822b 0x2ab66db8aad0571) (w 0x13ea6e2cbd907d5 0x21b25b4c43f16d2 0x14bc467886d8752 0x8540b08b950326)) (q (w 0x37262978b789b8f 0x210a66bc16119ad 0x372466b4843860a 0x217c56088929b93) (w 0x371c6e44dcb8456 0x58453e4dc79b96 0x258c46286391b93 0x31426e3cdcb1b8e)))))) (q (q (q (q (q (w 0xc9c56e83a91b6e 0x2492628c3050c72 0x26226e6c17102d6 0xcb412489f91b6e) (w 0x31446e68b950752 0x27545cd4dcf917a 0x1a044674dd191de 0x15941018dcf1ba7)) (q (w 0x20c26eac0fd1b96 0x1e526ebc855021a 0x9f43af875d1ba2 0x5140b8816b04c2) (w 0x29f442185ed049a 0x273c6eb86391582 0xf946e58dd51556 0x3f42b2856d1b8e))) (q (q (w 0x4344254843898e 0x258c462882718a2 0x3f46e58dc71086 0x21b2421c56d0aca) (w 0x18fc506834904ee 0x23ba436c3051302 0x14bc0c949d593aa 0x31444364a0d842a)) (q (w 0x371e56388ce9557 0x375a555cdcb1556 0x20ca6eac98114e2 0x29f451c8857021a) (w 0x93433c80fd065e 0x3f46ea86391582 0x372c4218aab1b8e 0x80c6e7484381fa)))) (q (q (q (w 0x26241d481d690af 0x28841d441d79716 0x37340eb89f915ba 0x372c10188bd10ae) (w 0x154c4b141d7860a 0x3f40ebc1d710af 0x63c2d08194917b 0x24e420a8b6900c2)) (q (w 0x58464a89751b5e 0x16864e7896d098e 0x375c2d0855512c5 0x3f442188bd10aa) (w 0x16866e58c508aab 0x5ac00d484381fa 0x934542855f044a 0x372c53e83051582))) (q (q (w 0x3f442183e50c72 0x15566e9801b8aaa 0x1554421c5531189 0x10a4238401b8036) (w 0x155640f8b968853 0x375c68b8d951b75 0x83c4808dcf07a2 0x36543b2420f81fa)) (q (w 0x5c46db816b0692 0x2b741268a7d060a 0x83c31c8ac1064e 0xc1407e85650ada) (w 0x9246e683ce841f 0xeb419689f91316 0x3f44808b79060a 0x2a0c3f58670917b))))) (q (q (q (q (w 0x5141a4898f076e 0xea453e82770ca2 0xd224e7c305064e 0x157c1db883f1b2a) (w 0x2a0c3f58305131a 0x273c53e8145131e 0x83c45e8639064e 0x83e07e8dcb060a)) (q (w 0x83e1078abb119d 0x43440f82771949 0x21546eb83d316e6 0xcbc4c0886d1202) (w 0x240a1e9c30501fa 0x21b60d683ad159a 0x2e5c08687cf1035 0xe92086c903107e))) (q (q (w 0x934436810d00b2 0x18e4560832715ba 0x16607e830507a6 0x233c468867b1171) (w 0x372c00d820f00b2 0xea41e4401b81fa 0xd1c02cc3dd1b6e 0x4e4492827b1b9a)) (q (w 0x2de444981d7024e 0x9dc02c8348821b 0x75e31c83050752 0x154c107c6810f81) (w 0x49c0eb80130793 0x17b43af41d78272 0xd2413e87951932 0x131c0b88db70eba)))) (q (q (q (w 0x92418282330c72 0x75c38b8db50ab2 0x6c2d081270272 0x8b402c401b821a) (w 0xc1400d8aeb069a 0x212a00dc10d0c72 0x4342af85530d02 0x1a1c4b1401b8036)) (q (w 0x4366e9884280b3 0x1a04462401b8036 0x233a1e9c55303af 0xd5446745a18d06) (w 0x6e00d835586c2 0x98413c8dd112e9 0x262c04683a90542 0x5640af8925049a))) (q (q (w 0x142213cc1451126 0x19ee4188537142e 0x13cc270820304f2 0x249213cc939098e) (w 0x24023e7c15902be 0x9e442a48438d0e 0x210c47485eb0abe 0x9e600d855312c6)) (q (w 0x2494184829f0651 0x4bc675818f011a 0x80c27984e10cf6 0x6c42b88e90bd6) (w 0x16213ccb7904f2 0x19ee480829f8aa6 0x2a6452f427984f2 0x9e45c9486d8572))))))) (q (q (q (q (q (q (w 0x22f633f890084f3 0x215a4c5cc93194d 0x160c3f9427984f2 0x28862c587f2939f) (w 0x28e62b68cb1131d 0x9e613c85e312d9 0x9e252fc1590f25 0x19e44b242798bd2)) (q (w 0x2aee34188f69557 0xcb2566c55f1095 0x2ae25b4c12f0752 0x1a044974b738d22) (w 0x60403d8ca6972f 0x53c3698a8302fe 0x3146670877a80f7 0xcfe223826f067d))) (q (q (w 0x2fa264ac6831035 0xe4c1ce8ca58aba 0x1ec38f8bb699c3 0x19e44bb407b8d36) (w 0x33ae22283748e3f 0x4320ebc1d7119d 0x18045f4410d84f2 0x345e29b85a284f3)) (q (w 0x2bca6cac4f309c2 0x10743b584e70042 0x11d43558dbf00f6 0xcfc2d3855d1b02) (w 0x365423084c7029e 0x15cc2b28b790406 0xefc0a789070ae2 0xd9448086bd1062)))) (q (q (q (w 0x6c474828906d6 0x19ba03dc10d06da 0x17744ba46ab85b2 0x25b4086836d00f6) (w 0x1ee086836d12c6 0x2604483c67d12c5 0x154c086807b06da 0x2b9e573818280f7)) (q (w 0x75c03dc5e300f5 0x2bce3a8846a83af 0x22e40a78a39158d 0xdac40b88cf06e6) (w 0x1ec45b8289021a 0x249200dc1d70036 0x164c510407b8246 0x333c3ba8a92821b))) (q (q (w 0x37120ebc5730876 0x111464843738782 0x6744924a218ae6 0x297e0af8a5e9473) (w 0x101a549cca11719 0x13e42e74b5f96be 0x32464218962971b 0x6fa55dc6811575)) (q (w 0x153c50241cf839e 0x1a543024ca18aba 0x36561ee83508d2b 0x6f26d7cc4b07d9) (w 0xf845a24db58342 0x111c2228c629b77 0x371601084689b7f 0x371e1378447153d))))) (q (q (q (q (w 0x372e1dc83bd1891 0x363a6e7c2f919e1 0x7fc06f4d8f8772 0x375651484629ba7) (w 0x2dfa6e3c1531b8d 0x1bd46ea4b7f897e 0x8f42dc87a10f2e 0x2aba6eac2f90b4e)) (q (w 0x7d44454aaf83ea 0x376e30b876a9bb3 0x11d2662c3fd1989 0x1c340c04ddd8ae2) (w 0x378606482b89bbf 0x24926f1c4990fe5 0x15ec4dc4de5810a 0x1324dcc1e503ba))) (q (q (w 0x1c3418f404d87a2 0x17642ed89389bcf 0x68405a87f29bd3 0x37926f5c1bf038a) (w 0x275c6844de5811e 0x275e17c83bf1972 0xfb465cc9ef15dd 0x32326f6c3bf14b2)) (q (w 0x212a646c2951b6e 0xeec5b24def83d6 0x367a6f8c6710cda 0x10fc34f43db87b6) (w 0x367e6db81e48d3f 0x167a3e4cdb70f91 0x5840cb4df38972 0x2e926fbc3631beb)))) (q (q (q (w 0x1dcc0234ba586c6 0x1940c140478dda 0x7dc03c87ca9bf3 0x37f617d8a049bf7) (w 0x11f26cac2811b29 0x125a23ec07903d6 0x8d418b4dff815a 0x32e665c8a969c03)) (q (w 0xc626cac6431b29 0x1ccc4d98a1915de 0xc62577c3eb0e62 0x380e17c83bf13c6) (w 0x2ee2702c07d1249 0x14545994bb9806e 0x323e1828c8e9667 0x25fa52fc16114bd))) (q (q (w 0x1004490497f8406 0x46608f81189243 0x28ba15ac63f0569 0xea44364a2f8c8a) (w 0x350e0898d4290db 0x10826d2cda514f9 0x100c0b2442187fa 0x29b63118a6c82cb)) (q (w 0xcfa6dfc3ff1b7d 0x18a4327433f82a6 0x9ce00282728c9f 0x9d2231c23d08c5) (w 0x301c55942758882 0x5962fb81649567 0x9d2171c12105c5 0x1a0446f427587fe)))))) (q (q (q (q (q (w 0x7cc03a81849c0f 0x28a437884629c13 0x38366df85ce9c17 0xd42707c0a51b99) (w 0x273a708c61d0c52 0x2e0c55649cf8af6 0x341403d4b839b6e 0x5841048cd716de)) (q (w 0x1d9a03dc52d06ae 0x173a3b3c76f1a7a 0x28f43654d05956e 0x34f60d081e0947b) (w 0xfb2709c23b0635 0x7dc4074cb99972 0x185c54f4e1583e2 0x2b9a4c5c14f1316))) (q (q (w 0x1bb2573c07303e6 0x6c41f74e178fa2 0x19de2c986768363 0xc146478add0aa9) (w 0x6422aac89306ae 0x1c6c19e4e19810e 0x2e061348b809c37 0x1ddc39087a917dd)) (q (w 0x36dc1a84bef8ef6 0x1e411e8b029c3b 0x269e4d3817e9607 0xbf40a48c1f0635) (w 0x133c0a489a6983f 0x387e26c8b26934f 0x35cc18f82430fad 0x38866aa83ec8487)))) (q (q (q (w 0x11440b880811af1 0xe427844518506 0x8bc116834c9af3 0x1f2632187c9045b) (w 0x388e052813b0389 0x7920e6c1cd01c1 0x389e2c18e25818e 0x312a714c0c701cd)) (q (w 0x2bcc3684c4b80c2 0x29410181cc95e7 0x34ee1758d3a839b 0x1f12715c2fb0631) (w 0x4a458c4e2d8252 0x38be09489249633 0xe5c18f82bd07e1 0x38c6178829a872f))) (q (q (w 0x121c00a80190809 0x13ba719c435085e 0x3c49b80190812 0x13ea49bc487002a) (w 0x30aa71ac3ff0802 0x140444488a1094a 0x19c22089929143 0x28941e087b89857)) (q (w 0x12d460d84cd13fa 0x5346fc47b98ada 0x30ae0a68c2a9bf3 0x222427e82dd1321) (w 0x100453b48a19142 0x1c6c26f43ff87fe 0x15b41df8dcf1962 0x265c4d988a09c6f))))) (q (q (q (q (w 0x38e60f98ce29143 0xfc41f683bb17e9 0x38f60d180189c77 0x38601b803301c1) (w 0x133427e4e3f886e 0x46a721c5711c83 0x1ae608f868b0d72 0x29e2690c4cf1a41)) (q (w 0x26e2722c3c504c6 0x12c42d149b98182 0xdc21a89371656 0x13ac26b84f10862) (w 0x54c5e44b2b8a46 0x1f4459f831e9793 0x278e4f18646967f 0x32a2723c2f90c8d))) (q (q (w 0xc62724c17f0e1a 0x1b2c50c8997135a 0x13ea4d6c17f0d9a 0x12ec6a94e4b8c2a) (w 0x7742a381e49aa7 0x1c2a2a3c0c51c52 0x53c5574e2996ce 0x202c03a89389c9b)) (q (w 0x13bc07b83109c9f 0x2f7c0e343118c62 0x36743d086f50d4e 0x9a417c823d1baa) (w 0x394630c8a769bab 0x1e5c35389970c8e 0x9845464e538f42 0x612546c3490696)))) (q (q (q (w 0x1e8c58b4af395e6 0x379c0c24e559736 0x395e1cc810b1bcf 0x3412570cae108d5) (w 0x2a7e54f833b0c2a 0xc7a4c5c98b0c32 0x9a45cd4cc39986 0x8fc20c85ba9a0b)) (q (w 0x396e0a78e489cb3 0x9a44c5c14f1315 0x9a421f898a9cbb 0x397e07981409317) (w 0xce259ccb3919e9 0x121c2044cf5984e 0x191c1308e28890f 0x36ec0b082f713b2))) (q (q (w 0x18644774dbb86c6 0x398602b81e49c53 0xb2731c70917e9 0xb9c1f74e65855a) (w 0x38c2734c3bd1ccf 0x13646344e3180ee 0x149c67384eb0322 0x57c0ac84049cd7)) (q (w 0x339c2938e6b09e2 0x7f40988e6a9cdb 0x399e1e08e669cd7 0xb607282cb0059) (w 0x37222acc55910bd 0x1c8a737c13706ae 0x39c60ff8bcb170a 0x63a5bdc36716f5)))))))))) (q (q (q (q (q (q (w 0x1b46934e7380fa 0x38d46908d629ceb 0x28b60368a2c9ac7 0x167a73bc06d1629) (w 0x18464d989970c22 0x399273cc2fd0235 0x1a8c53b4e65818a 0x304e609849b0fce)) (q (w 0x1cfa6e0cdc10cd9 0x21c3af473f8d16 0x39f61ab8da49cf7 0x1ae273fc4bb08e9) (w 0x1ffc0ca4e81804a 0x5446af47ff89e2 0x17d443e89709abf 0x1bf416c8bfa9d07))) (q (q (w 0x2fee741887d1736 0x11ac23280230845 0x3a1439e8ab89d0b 0x43c080869a9d0f) (w 0x2ac621f8ab09d13 0x13aa745cc2913e1 0x53c6e74e8d8262 0x2b4626b8ad09d1f)) (q (w 0xd42748ca031065 0x43c34b4e9382e2 0x53422385009d2b 0x225626788949d2f) (w 0x9c621f871504e1 0x21e24eac9d50b9d 0xf2c58049df93be 0xae11f802a8797)))) (q (q (q (w 0x1ae2141c2831d25 0x53c71b4b0181da 0x265c51482709d27 0x167c033806f0f0a) (w 0x11d2138c43f14ca 0x15360848d270a9a 0x265c4d98e590f71 0x3d46588c5e8f73)) (q (w 0x2a5262fc56d029e 0xbb45fa8d5505f6 0x7c40fc87f09963 0x22d41df889a8fe3) (w 0x1a363e8868c9d33 0x3a6e32c83c30ce1 0x10543ab86190ed5 0x1aa44bc4e9d847a))) (q (q (w 0x1e743ed8c548d53 0x17e42f9823d17da 0x2e2609f8b888fb7 0x30b25f6c68311f9) (w 0x1a044bc4c2d882a 0x3a860ba8b749d3f 0x251253ec14514f9 0x144c5f04ea38aa6)) (q (w 0x25e4751864509aa 0x5d41138ea297c3 0x1e9c2e54ea38aca 0x11644b88c070fce) (w 0x32ac2748129080a 0x214426a8513161e 0x22342a9855b128a 0x3a8c21c85f70bea))))) (q (q (q (q (w 0x3a7c4af897917c2 0x116647289530d52 0x1ae2354c26319ed 0x1a443ad8d810aa2) (w 0x19e45a0488d823e 0x2fe424e8e4a97c3 0x33de0fc859e97f3 0x43c3548a130675)) (q (w 0x2a4a725c2f90202 0xe32549c3c504da 0x6121c6c61d0c46 0x1741a840438086) (w 0x2c5c168829a9d3f 0x3002751c23d00f2 0x1e461b4ea5882a 0x60c00f817e986f))) (q (q (w 0xbb41ce882e9d4f 0xe4c5f4482f83ee 0x35c2cf4ea9873a 0x345436587850306) (w 0x155c23a4eab829e 0x1c04755856b1d5b 0xfbc1ce839305d6 0x318a755c54b07da)) (q (w 0x3a9c0c18557008a 0x1b3c5db833d0ad6 0x1cc439a899d1a2a 0x1160a7854b1d56) (w 0x24c04781590f8d 0x20040ac8e7a8f8f 0x6640c98c750f8e 0x318e71984e88f8f)))) (q (q (q (w 0xed268ac3a11c01 0x152c23a4e01834e 0x130617584c09cf7 0x140a64dc13d1935) (w 0x2a1a755c4070812 0x1eb437a86a7110a 0x9844608b9b047a 0x2d141a3898905ee)) (q (w 0x5841b18639076e 0xd8c43b8dc8910b 0x156c4fb48778c72 0x1a0449f831310ee) (w 0x372625f8a6490ef 0x1f9c32386a31a99 0x252c695898d0e16 0x21dc460839b1b76))) (q (q (w 0x22162ec8943110a 0x39e26a6c56d149d 0x35d468a82c11852 0x11d43d986bf0c0a) (w 0x31542a585570e12 0x1f4c375870b0ab6 0x2e446954c298ca2 0x1d4c3038c2916ce)) (q (w 0x242444286791296 0x23041b18179128a 0x17644a1816110ee 0x229243bca571a9a) (w 0x24fc59688770bd2 0x34043b048778d02 0x2cc2442cb6f032e 0x179c41a888503fa)))))) (q (q (q (q (w 0x584340893f06c6 0x21dc622893d0bb2 0x3964699483582f2 0x1c2c3cb82390c8e) (w 0x2fea43bc5a70dd6 0x28a45ad88ef0a86 0x1b2c24e8799132e 0x264c0c18ae10d9a)) (q (w 0x150e21f85a70b8a 0x169c43b8e530f71 0x264c0a48a650976 0x7dc2b6843f00f2) (w 0x51457588c10736 0x251448480791326 0x252c21f856d1282 0x20d441181f70cf2))) (q (q (w 0x250457588c11caa 0x15b40fb8993028a 0x17a4452843f00f2 0x19e44a5868311e6) (w 0x223dcc8351046 0x2ac42a680271a9e 0x1cc4365874b030a 0x5343dc83b71a56)) (q (w 0x264c25a84bb0292 0x1a0c47981f714ca 0x24242f488a500f2 0x252c21f856d128a) (w 0x2641a88230cf2 0x242a6c5d91285 0x1ee60f98b368013 0x2443bc681127d)))) (q (q (q (w 0x51407e8da48013 0x2ce2442c183030a 0x18544584b2d85f2 0xabc6984b399d3a) (w 0x2e4615b822b045e 0x5c3c98363146d 0x17f2614c013001a 0x5a461445fd877e)) (q (w 0x4c00680170f26 0x1c8c11e85fc9853 0x5c2ef85e90eba 0x17f61cd8013001a) (w 0x17f62fe85d9110d 0x217c5c8c36f1721 0x3400b87650bfa 0x30a433c88970026))) (q (q (w 0x342455b8d048bfb 0x30a42f4885a9853 0x297c1164d31877e 0x5c3c9863906c6) (w 0x21ca116c013001a 0x225c1168d310bce 0x1f142fe887b0eca 0x5c00680131722)) (w 0x1764449422d8cf2 0x8b6449822d110e 0x224c11685df1105 0x22d9026))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(1,15089819494550180372486),(3,1013420427614232709),(4,75264044941172009836642377),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,761166616981053492),(21,1072086601907026440054445768709),(22,7527122850374470475918),(29,7342691439533838475398),(33,10330320810210863775751),(34,17614238553303206038042358643775709201),(35,15348082927576656674823),(37,1612345298024325127),(38,1107991623554752675),(44,16644579424),(61,9150598480989296959641),(78,900812294652559497),(79,118761551470739),(91,108313439240333),(92,756688860172288040),(103,113260906021007),(112,887297097254158469),(120,1270064574820999191),(122,314473646016451012195346997273),(134,140204377366732),(138,455608181404255965173260918805),(140,15717068780756244143063044),(143,548888),(161,13208332681420103868489),(174,65289927187903518518485139),(178,30226798351064124178899015),(209,1126021967331434643),(213,549711270910478341008260219022),(216,11806208975237974040597),(218,1004420928095387712),(225,1004406081533935756),(227,11363649242107862130708),(228,1004389038701052044),(229,968391031363379333),(230,68007870329103000978653317),(231,7047503000858461921428),(235,38386604889082705694171191),(237,1117003217700716560),(263,1121476580557750368),(272,218259904036963),(273,828762948495523990),(274,1121500773102297223),(275,1121518367436087446),(276,828762948495548566),(278,12886237208),(280,124804368744580),(284,10920927390935567114248),(289,51177428023221085793878941840464576518),(290,10773348923201055662084),(291,732948758531360015135107252228),(299,117279824478516797411647532),(300,810742502202318980),(301,1026919682631073957),(302,1026915284316102788),(303,1026919682362613892),(312,1148621784530956310487363395436377960658239513),(313,93702598165064096694992915),(314,2150158273491089243907087965470759),(316,21103705478206154725143263955883868206),(321,9076838520244908998791),(322,1035927981531660455),(323,1035923583082487942),(325,6491138615640223706682639711019045),(326,7261914757906635710466344683380773),(335,16644579413),(341,38085074311363111413989420),(346,9408965499556786962594),(348,102266259734690),(369,999887088743817363),(378,32038895664264827462058000),(385,163425616602537183589726994436),(392,5071211535724414080147698201575604),(394,126035018141776923609833493),(409,117661972045910),(410,1148536114828992690),(415,3800421137435886804999),(417,68008866462291280396451976),(419,855785096552431766),(423,2892057),(426,101717107875892),(436,9187347846801680384148),(437,101715093651496),(440,101715093749800),(441,115464222261428487545389103),(442,29319919505397767626555414),(448,1396149423549374502),(449,126035017979635242799349786),(450,999917878961578119),(451,864795044384964763),(452,1337586683192983560),(453,19647332235236435579551764),(454,1112493574183149725),(456,14905446628856040955950),(459,96725429056282854917668884),(466,869298644079460514),(467,869298643609600157),(468,851279847053607069),(484,1121476580557750357),(485,9224241334949502181530),(486,106115691282594),(487,74356059178275094828253334),(489,136901277950004),(492,1148522920622260386),(493,140200551743650),(509,80273342496835),(511,1540300898059345987),(514,887298196832829572),(515,896305396087570564),(516,950348591616016516),(517,123709488177287),(527,11953868503918762827780),(528,262473514794756239832910438404),(529,11953940565911115702276),(532,7969916788280344510597),(533,125908511531209),(539,1026932878649892996),(548,14508622639543973983731720),(549,9408812373322977894601),(550,1040449725718405270),(552,1040442027123286151),(554,74357129229057803783684231),(556,7181353014),(557,1035945575865450695),(558,1035941177416278150),(559,1035945575865442438),(561,7261835529744121302002566739337220),(566,1477234009259450376),(570,15053020595190753755202),(572,923326993851793540),(574,180758892994059742028555821076),(575,932334193106534532),(577,115759333124481663594061846),(578,986377388634980484),(579,65894242622850078675615876),(582,1585320401457225760),(584,1639370194458026028),(597,128452427041132916653998094),(598,9076770979996205965462),(608,17614096561584327188257083269163917359),(609,262472305868950137102397882384),(612,11363649242107861958661),(613,886396201694690895436865437737),(616,10920936384940078211079),(617,15052948535398095282194),(623,115465033918152339079282710),(642,999917878962077846),(644,4685896380920317272089),(645,1013428127551529110),(661,119303454654488),(673,20937430271891785886033951411335774216),(675,5152286701149666038394332898271368),(678,136903425572948),(682,77078171616918101954863252),(684,103366442377268),(699,311992929939422362203222278210),(710,972894631594729605),(720,12953485364),(724,824258248953725061),(726,15436906723),(729,869298094457921700),(730,1130504673687797908),(731,32644723813294625893433412),(735,4685896367176019271718),(742,1612345298024652847),(759,1117019166727536681),(760,65289853441461269392728214),(765,1441255788969967664),(770,1639370194458083372),(773,1648378493358686254),(774,1648386740299874350),(776,1022644862607760090003017424928),(781,2398355975300804935697),(786,1148553160145223870),(789,124808865546388),(803,11363649245956354228265),(807,115461676867485035196833886),(809,1535760461839237140),(811,123315119627687931564097602),(813,9224480048822248685746),(817,139654822838458),(825,314470321470447065917869735980),(826,16846110911),(827,1148555360443424943),(829,16643694656),(837,1751936540138848260),(838,250084442072927238925756735520),(839,1769950938648330244),(840,1787965337157812228),(841,15237433991081509568534),(842,32947139744644019507281964),(843,1823994134176776196),(844,10330505466592283009044),(845,1842008532686258180),(846,7748447747163028619411),(847,314467903397401870129397424169),(848,31133308234815862091358230),(849,3449175),(850,1769972931565568044),(851,3547445),(852,2150098843603716459575852614696964),(853,14093884496541143916583),(854,3318029),(857,3318031),(859,3481873),(860,25388475337673277540712452),(861,3252501),(862,1491011),(863,3350805),(865,17614096554156082120619024945135108102),(866,25994340335139282386731012),(867,1337624621243465764),(868,10293760624173689438274),(871,3449113),(873,3514649),(874,3547417),(875,3219739),(876,3350811),(879,3252517),(880,3350821),(881,262474118076930293647676858374),(882,3252519),(883,1616836251590639624),(884,1216014784571498502),(887,3449129),(888,3481897),(890,3547433),(891,124826092160020613624643610),(892,14352044320389790793794),(893,1783483730447679532),(894,14499618272979467206722),(895,1819512527466643500),(896,1842030525603495980),(897,119688342092277903713206338),(900,14942340130748496445506),(902,2531609),(903,3121461),(906,12618036865012607426579),(907,1121499673590669476),(909,3137847),(911,136904633729126),(912,3547447),(913,756685010740740136),(914,1878068121400131634),(916,19647332181198188725927944),(918,3350847),(919,314467902216666120478404116488),(925,3547457),(926,3252549),(927,1463706163987136516),(928,9076798001593969074199),(929,3318085),(931,136903627808964),(932,7969961830873688367239),(935,3449161),(936,3481929),(937,4685968447312595968073),(939,30528992813381748808515604),(940,80273342496875),(941,14610298737421724516418),(942,1026900988382969956),(943,900800198816596040),(944,954843394345042004),(945,117110270566547),(946,864771401797632064),(947,12581143367518601535526),(948,1481731012152557588),(949,30528992889958886600376340),(950,3514709),(952,2810153),(954,3137879),(956,188574767759422),(960,12950091770787864870978),(961,1143994578694602878),(966,3514721),(967,963850593599782998),(969,819735405523927094),(970,1035908187637710950),(972,3416421),(973,3449189),(974,3481957),(975,1148518522240155798),(977,2941225),(979,3449191),(980,3481959),(988,11806208974137992618001),(989,684627416702812184),(992,1008886589873487968),(993,227056332455986),(994,810728206269186100),(995,65288783381669163500634128),(996,1040432681274671254),(997,29319919473846178935898120),(998,7969952822021810364549),(999,136349710737540),(1000,15385039458423552778281),(1002,1715907196182986784),(1003,51177427936563469212387987540404125700),(1005,481940689828356137),(1008,3137845),(1009,51177427936563469212387987541813526534),(1016,702640713217089569),(1017,136354073264332),(1023,4381527892462836323840895243845764),(1032,8301958157414907936913),(1038,1837528577726857282),(1039,1116993323170717828),(1047,29318849405068865364500488),(1050,1121512867729973332),(1051,1724914395572043824),(1054,100066027905078),(1057,16644841536),(1059,116558702321692),(1065,1035941177416278159),(1067,16644833365),(1068,65289853387405978967785604),(1070,9408956488511255027847),(1072,517288350515824395045102401120011823398916),(1074,13134545706772720951337),(1076,1013394038529835144),(1077,77078282130749907755303060),(1078,9408654724793481052317),(1079,1265563178176782358),(1080,28412966877236173258014740),(1082,108210298332287599078989862),(1083,136903425523796),(1084,13208364209366475923529),(1086,13208364209366677250121),(1088,1720444884026662999),(1090,693320777726945331002627792904),(1092,115465033918161135642271766),(1093,10330361346455935025169),(1094,262466865185996300688509943812),(1095,8486403092793753395252),(1096,5679282685921314877181950060199942),(1098,1540282755445891091),(1104,8376949633909195151592244694401028),(1112,12544240880419607224340),(1118,17114792000),(1126,119988581118654520838250505),(1130,11806353092076257116189),(1131,7859263343234412232836),(1139,2150098843603716468584700197396484),(1143,12618036865013211799574),(1151,103367843486942513972305945),(1155,17114792032),(1157,19647258416744840498020384),(1159,950360688592978068),(1161,846777897163571333),(1163,38385793119740276307787798),(1165,14315051745353585434628),(1166,17614096554156082120614521895129235460),(1167,29319919473868721810046984),(1168,32039670540121858879045636),(1170,136349240836228),(1172,15384967400829514850324),(1179,68916815457829984342179988),(1187,169328750534692),(1194,1396149973305188390),(1200,14093884496543895789647),(1205,12101960372664676982809),(1209,126034243319974085320417305),(1213,10330568516986596392967),(1215,123709488275613),(1217,12618036868861838114889),(1218,12618036870511105556559),(1219,828761848849604741),(1220,9076653869361651949718),(1221,3800421132487614603289),(1222,210015244501054),(1223,1540282755446382614),(1224,1720444882952806462),(1225,28412966809682178847457288),(1226,11363577188362450542617),(1227,3383639),(1228,2810185),(1229,31133308234815862963617800),(1230,3383607),(1231,176480139853886),(1232,18740379584583234373206036),(1233,3416445),(1234,2810137),(1235,3468379716618840866835),(1236,12618144960200965808201),(1237,9150274186628532019249),(1238,232759023736076107084845989908),(1239,138003206545556),(1240,140202162692249),(1241,3383679),(1242,4686022490505305563183),(1243,11363568183911840456729),(1244,4564012633351515192301978322608263),(1245,1724931989905735712),(1246,8302007711856162185352),(1247,7969862735735947444360),(1248,1612349146651205702),(1249,977380080823631924),(1250,119307279958088),(1251,119302649348120),(1252,119307280056392),(1253,2150190453584585897409895756611588),(1254,1544781406935744532),(1255,136354543165644),(1256,707149263868641413),(1257,8302007694811517321352),(1258,255045269985471699175778598934),(1259,314467902954580923272155963421),(1260,1148519072331514006),(1261,1148519072331612310),(1262,3416405),(1263,14130701413051953504329),(1264,2892097),(1265,250083535267882063511752671273),(1266,11474446838077608960055),(1267,752189108433027207),(1268,972894631594926281),(1269,999917878962102407),(1270,14093884496543291547703),(1271,3137857),(1272,1992356458997481521156),(1273,19647332212727234408218646),(1274,7010469897823791005838),(1275,689132662241525788),(1276,1112492474403037332),(1277,972894631259349140),(1278,1720444884026613847),(1279,1117010918041362486),(1280,1116976830227316788),(1281,9371635122109512581172),(1282,262470492037476332793191841836),(1283,846777897163399315),(1284,959370087072440467),(1285,7933005284632488460420),(1286,75263934134592488791523476),(1287,118761685950612),(1288,1724930340168548422),(1289,14647012062339038109700),(1290,7969700589106596216967),(1291,123709554950239),(1292,3416373),(1293,7859209291242790887558),(1294,25692699239112873404039188),(1295,9076770979996205916295),(1296,38387453520385335926317078),(1297,1724914395571945504),(1298,1720444883154198590),(1299,68010047053911997807755400),(1300,3383655),(1301,1607841698397339686),(1302,10330361346456203501573),(1303,8191322751510926254246),(1304,7010483406423381401742),(1305,15053020592441974685762),(1306,7932928714643804045462),(1307,968375085894385718),(1308,1116979029653635204),(1309,19647332235249081842450464),(1310,1265541735216627734),(1311,1715904446934171668),(1312,959366236432547868),(1313,3121509),(1314,109961632555080),(1315,136903559987286),(1316,7969898747490334834833),(1317,136903559659584),(1318,85772108308504),(1319,136903425769556),(1320,1121498015665127448),(1321,7121289990348446384281),(1322,1855518784765788192),(1323,136903425425472),(1324,38385793119740276106379296),(1325,65289410679057909577621637),(1326,2629929),(1328,274854729019115366590001463342),(1329,1117003219043762321),(1330,29319919473868721944264712),(1331,38387896201690914952200230),(1332,1072075116632156291904443719688),(1333,8449437548707872874653),(1334,140202632265907),(1335,1387141674270367780),(1336,140200014946457),(1337,1603349094557589540),(1338,828762948898160788),(1339,12618144956902162448454),(1340,1396149973036736550),(1341,855785096552456327),(1342,74355727132377067843387415),(1343,116558433886232),(1344,3121495),(1345,3514711),(1346,58035486826500206619754644),(1347,10920927384338698674214),(1348,65288783476248604302254213),(1349,11437553318590417379366),(1350,40877614983828106289944744062851145801),(1351,1531278304836354068),(1352,1860038328989663302),(1353,38387896273771052065546287),(1354,19647332235247982129479712),(1355,19647332235247982129446932),(1356,1148555905367113890),(1357,4501491978483175751712),(1358,4501491978482571673632),(1359,31133049903827740552118294),(1360,3514697),(1361,2695465),(1362,24181209932205710035435528),(1363,8191210138978240086161),(1364,1108005919353659542),(1365,136904231075936),(1366,549700692219197857197966205078),(1367,10330613552982870114321),(1368,99135717629532080812924953),(1369,945824577910268267328631742508),(1370,1261090910939324436),(1371,2941239),(1372,119687567288493311217205314),(1373,16710893632),(1374,136904499298368),(1375,136901411995702),(1376,1121496924677243028),(1377,139654687866944),(1378,136902083592256),(1379,136901278285876),(1380,118761551454356),(1381,14021128836867009577020),(1382,123155772080213),(1383,1126021967331868829),(1384,140202431127709),(1385,89464606292576719482421256),(1386,86321394712712),(1387,720655664368648327),(1388,1121499673590669445),(1389,7379454324941129851014),(1390,828761849185280148),(1391,15975263202941212065817),(1392,24181209932196912868540424),(1393,846771848708595857),(1394,954843394345042017),(1395,19647332181198187853430801),(1396,756683907134595081),(1397,1121500773102297238),(1398,2150098845719447346883892655210500),(1399,314465182133603519358027825172),(1400,69823657410009289765077124),(1401,24181209932196912868524040),(1402,1265558230038773780),(1403,77078097798434203052261526),(1404,1265559329550417942),(1405,140204511576247),(1406,10330424401798990340103),(1407,2629913),(1408,25388475337674377253666820),(1409,250085952787434856848778534932),(1410,1396146124611698710),(1411,118761551708181),(1412,92369446510632),(1413,136900472979496),(1414,1540278906014556182),(1415,136903627808916),(1416,19647258394216945212899336),(1417,10330505466592283009046),(1418,10330415389651463372805),(1419,10920927384338228887560),(1420,959370085461631123),(1421,779210707002597518),(1422,136901412503606),(1423,139648446742625),(1424,89464237222577360865640473),(1425,9371909852130196578344),(1426,9224480046622218576019),(1427,7748434238013413949587),(1428,13134536697925339521029),(1429,557137400357733892254931755141),(1430,26296424243129542303227924),(1431,986391683225854100),(1432,116558702321748),(1433,999917329071923353),(1434,139652204839009),(1435,11806208974137992675345),(1436,102762421292392473237463060),(1437,123709555400864),(1438,1337609226201628680),(1439,8458527441076799388097268620271652),(1440,139654687866976),(1441,972895731307806868),(1442,1121500773102272665),(1443,1337586683192967176),(1444,10920801280799883444249),(1445,15237506057473788264470),(1446,96218006036616),(1447,1108012517093335079),(1448,210015244632158),(1449,196271013724220),(1450,74357239914028594649227462),(1451,9076811514592278274246),(1452,1117010917370028164),(1453,1603336999258398793),(1454,108211847827261846859669536),(1455,609126650177158998776142250116),(1456,32644723813290777401393160),(1457,6936754985170774499476),(1458,314470321470415540720478142508),(1459,15237474527328594370598),(1460,55617266207344130883035289),(1461,65288783476258500376731781),(1462,1720444884026400827),(1463,7969822190145161576581),(1464,104465350049937),(1465,2150175607069896720337864199553028),(1466,9076811516241478590614),(1467,846777897163235461),(1468,16644276309),(1469,65289853441463470026653849),(1470,8302021240249378193558),(1471,12101501001654058950673),(1472,255041945254959779763485745174),(1473,549700692145365843807141281937),(1474,110511657197703),(1475,864795044049420444),(1476,8449568153646822473861),(1477,9076626847213997645974),(1478,108202661326193491427246103),(1479,8523251547150365401238),(1481,16644841598),(1482,8191183131675536392342),(1483,136902620217416),(1484,6936718953624775065733),(1485,13208332683068834390054),(1486,122059683840145),(1487,138003005079700),(1488,954848893111279751),(1489,7969952809929598738580),(1490,9187451426842921345172),(1491,210015244632126),(1492,1035913683047817277),(1493,138004078821540),(1494,968371786755506323),(1495,118209647976595),(1496,7564011834922329342097),(1497,1950128462002348064),(1498,1396163717401862163),(1499,1396149973036507155),(1500,108313439338637),(1501,88514981232656),(1502,311992930013231856496197337154),(1503,13208332681418425950249),(1504,972894631594729629),(1505,136354408882380),(1506,96218006036620),(1507,99135643833552435346219033),(1508,11437373169107428777991),(1509,905311496568971397),(1510,6383294111765278867592),(1511,25502244924),(1512,564565040962561218607280554141),(1513,4685909879623900373030),(1514,1616826354777866278),(1515,136353871487108),(1516,1720444884831576111),(1517,1261089811427696648),(1518,136354475802751),(1519,1333088032240345093),(1520,16711139424),(1521,64382089111547529435299997),(1522,11806208974138261053457),(1523,959372835784401053),(1524,2576128491667288936085707345477676),(1525,3456759802610970293228846808983953707041439748),(1526,16710983744),(1527,12654930343813439741990),(1528,519972560299795235629690440237428496515116),(1529,38387896201692564689485856),(1530,14905446628855839596585),(1531,10330559509787811454981),(1532,108211478892374324280942662),(1533,487322567291501352247799435107966036549698),(1534,122408425186410819356295234),(1535,87970662170757),(1536,1603340847884836932),(1537,207993875794555024665588318212),(1538,968378385771675814),(1539,210015244607582),(1540,1720444882952659003),(1541,1603336999258464333),(1542,1612345298225651719),(1543,118211795779732),(1544,12101424440460527869977),(1545,7139722654131183034273999306219552),(1546,10920927381589449711621),(1547,1441221704109482016),(1548,12101501004952929615880),(1549,465523892125557326400555437718122614956036),(1550,108312969494662),(1551,26296092093637178211598355),(1552,1265537886321950728),(1553,14508622630536774728974344),(1554,115465402853036562720612384),(1555,2576128490155799620174094440783916),(1556,255046176679795871702692831273),(1557,3468379739159299039239),(1558,1603340297994674249),(1559,123709488177312),(1560,113810192081036),(1561,269902968788186869195566759980),(1562,33551602663459632861003820),(1563,13023730101353877544982),(1564,17614238560735380151456110419145769004),(1565,119311306506264),(1566,1724914395572043808),(1567,9076798001594171441302),(1568,6004202366610951594332700040003592),(1569,4361245456561764187014485447483400),(1570,1121515609998917656),(1571,1116979029519540358),(1572,262463237744553761983627837444),(1573,1445730799080120340),(1574,144294679032498808326202026140991415001134),(1575,16644579454),(1576,1544748417559986184),(1577,1148538315999994054),(1578,1711434935858372661),(1579,10920936392636995239944),(1580,12986944728737324933137),(1581,116560447152182),(1582,609131788111892360949530787975),(1583,38387195238940657437827097),(1584,59488125434957518210386168877912178758),(1585,8449590689239293116622),(1586,7010550965915685666961),(1587,1000352269719158943043713048608),(1588,63778253305456582278062212),(1589,4990042280206309504225034221305990),(1590,9076622342514455814294),(1591,7969822190145161461895),(1592,972878684850626695),(1593,108313439436965),(1594,7969822190145161560199),(1595,7969961814928219381908),(1596,68915560935102388437680260),(1597,779210707002597512),(1598,1121496924476006553),(1599,262472305868963647901279993884),(1600,55616491367525793297211525),(1601,788217905451991176),(1602,824251100920053800),(1603,9076770979996407218326),(1604,7859128219301800099880),(1605,12618036868861838041110),(1606,6004048859930054122425796314603556),(1607,1031424932129742981),(1608,16643784768),(1609,1544791303614152742),(1610,136899398729752),(1611,9076798003793396162710),(1612,31133566480230643780583444),(1613,1013428127954018461),(1614,1855527031841275912),(1615,1724922642647515144),(1616,32039670517597262464794668),(1617,8449437547608159789189),(1618,2576128491667288976618103991812140),(1619,12617964804669589348377),(1620,1387141674270367764),(1621,118761551708293),(1622,9076838537839242788999),(1623,16710893635),(1624,67128589915620850930703460413957505056),(1625,972894630990553221),(1626,1148555359436914878),(1627,8301967182757513920662),(1628,314465182133603519358027694100),(1629,7969862735735947444372),(1630,118211795656857),(1631,1031441426750275717),(1632,1603336997177827369),(1633,1607818055877165076),(1634,262470492295739760873408970758),(1635,36875853429412795251048468),(1636,1400686560898859058),(1637,19647332235249081641074710),(1638,11806353092076256960529),(1639,1720444882952658999),(1640,923325895078453384),(1641,15385134050509878386741),(1642,7859141737249454194841),(1643,8302007711856162185364),(1644,9076798002144061571207),(1645,999917878962151559),(1646,1121518367436087431),(1647,74356907868128915443753095),(1648,2576128491667288976618104461697070),(1649,10330505461644010897425),(1650,14093884482798926438455),(1651,117111478493317),(1652,959382182505652357),(1653,255044968012293734397450125334),(1654,118761551200403),(1655,123709555335328),(1656,11437553318590417354774),(1657,1441187619047645216),(1658,421971238626555051005072979392653101989910),(1659,12986944728737795022865),(1660,38387453493361538668937248),(1661,10920927384338698674184),(1662,1121514519010713753),(1663,9076626847212990808211),(1664,65289927187904617560219783),(1665,7563885732483294199953),(1666,108202661339699891323461673),(1667,7932955736241568268438),(1668,11437445230550093045801),(1669,10330559516384411435016),(1670,89767428043307229095829545),(1671,9187437916045448609949),(1672,38387195256937462955900969),(1673,959366236768223379),(1674,1387137825644060713),(1675,614086269754220194849996669080),(1676,62266801009150399167463567),(1677,41210611658986026705897795244264685713),(1678,14647106653327127003140),(1679,15385134050510213890067),(1680,1540282755446136851),(1681,65289853400915678338400403),(1682,31133566520765789206003734),(1683,15089828501747556081668),(1684,15089914069593136472110),(1685,124826276812127629019258942),(1686,97020982960991158001016894),(1687,314467902954585432369475788848),(1689,2150190453584401461496005454520324),(1690,240182432915927719463038009369),(1691,208914457518133),(1692,262470492037476332793661726766),(1693,96717644530288697423372305),(1694,8191340761509778399382),(1695,1112492474403037348),(1696,10920801280799883427865),(1697,3136189716049103593478),(1698,75264118741675602070536359),(1699,1035941177416278183),(1700,15237474523479968129046),(1701,15384967400829514850329),(1703,11806353092076257058841),(1704,119989097659022580941733892),(1705,12101519029247312207942),(1706,14905541226988472623148),(1707,972894627433619589),(1708,7969700589106596290695),(1709,1612356293946564646),(1710,124825391327875845084078121),(1711,14647106643980540108804),(1712,7748456756011550802067),(1713,123625283051928447866822660),(1714,8296352310013454361379438493581316),(1715,14094852773211485651023),(1716,1711434935388610605),(1717,732949363068065805943653335046),(1718,14093884496544365289527),(1719,208920095055925),(1720,93091014645392451370721300),(1721,11363649248705133256724),(1722,11363487112520941248532),(1723,10920963408737201324040),(1724,972894630655074437),(1725,1720444882952626235),(1726,9408695262138332397718),(1727,65289115526649130328965268),(1728,1783483732259881026),(1729,7121289988698641997972),(1730,12101455965657785245703),(1731,13208364209364596613161),(1732,732917934022602877949127720968),(1733,981897982156111924),(1734,855785096552431751),(1735,14905446628856175190060),(1736,1477232909882040388),(1737,9371815288088531288092),(1738,1040432131183337622),(1739,7969822190145161560087),(1740,12101424440460527722503),(1741,981897982156013608),(1742,1603340847884836900),(1743,67102135271651103980306574),(1744,756690503667785768),(1745,12617964804669790674951),(1746,9076626847213997441172),(1747,1603338098971279396),(1748,1148555359436914863),(1749,88520954478620),(1750,88520953921552),(1751,19647332235236435579535368),(1752,10330320810210796642311),(1753,8264848494286016135264),(1754,986376289861664908),(1755,105015642783906),(1756,6678405983748827086872),(1758,1008906931979452512),(1759,262474421489161483201370275844),(1760,945896811412547758550583722047),(1761,11363685274753373192237),(1762,12101392913613734584325),(1763,3800421137435417001991),(1764,29319919442341872734969864),(1765,2150098845719631841347876782391300),(1766,136351724003460),(1767,11437553318590417379350),(1768,31133566489237843035340822),(1769,707144865620787336),(1770,3984960646211910934569),(1771,1116978479696093205),(1772,10330613552982870097937),(1773,30528513261094473547677716),(1774,1010197459362780702218998349890),(1775,1391626030229389320),(1776,837764099563708551),(1777,136354073247823),(1778,1117003218775326857),(1779,18135842811238431282331656),(1780,1892424),(1781,74961001721437225607209108),(1782,38386863053417298511839264),(1783,8264843959344669401113),(1784,63473212966837899587181743815665393708),(1785,12986944728737727643665),(1786,7969822202790015082632),(1787,9187451426842921345160),(1788,10330568516987066195975),(1789,240188780329932567419241570324),(1790,2150158270771006118239079124811820),(1791,112713096470673),(1792,7084400999202511085715),(1793,38385793119740276307787796),(1794,9150274191577006022788),(1795,136901412257846),(1796,10330505479785952739345),(1797,8621046651157975999391358970568708),(1798,59485103001838242485684987619474292740),(1799,9150409305613543809165),(1800,1130507972356915350),(1801,11363433067675876753413),(1802,702645111263600673),(1803,10957820880733260390441),(1804,65287897906426778783719557),(1805,1724912745834659862),(1806,74355690216365974753656982),(1807,7859114702455671259283),(1808,1000352270494106844473351045152),(1809,7859159740101682143365),(1810,8191286718314249896081),(1811,8301967182756507205777),(1812,12618036865012607639574),(1813,1387141674538803220),(1814,64381941429492603098791988),(1815,9150544413602230616196),(1816,10920801290145732263953),(1817,1031444175731146949),(1818,188022797295683),(1819,38386973832963681350492182),(1820,10330505479785952755729),(1821,1000352270494106844473351020576),(1822,9224371949235441213587),(1823,68916298890444174563352718),(1824,1540282755714834454),(1825,1540300897656692758),(1826,11437553313092724973609),(1827,11363649245956488470569),(1828,18135916674775919785852948),(1829,540419908405385789073630399235132445892629),(1830,84628386433217748785111057),(1831,1117002668414541833),(1832,12618144956902162350131),(1834,255046176679795866753950859272),(1835,19647000085756718019190792),(1836,13134536697924534214661),(1837,26296350433634148407255060),(1838,3800421130838347161625),(1839,6641530511650326749316),(1840,8191250689517230932103),(1841,2150158270771006118245676664365097),(1842,918830541989707921),(1843,11806488200064071442464),(1844,11806208971389616332832),(1845,7859218287996349653142),(1846,7859218287996550979732),(1847,9076757451603191283865),(1848,7416347808690099855400),(1849,55616491349509745386070151),(1850,123615875086324775648419849),(1851,10330415394599735599109),(1853,15053020599039044452418),(1854,9076622342512979394708),(1855,1010191112170163810792387452994),(1856,25388807397082652290990086),(1857,13208904643520984965193),(1858,812186592452325406393152118854),(1859,3657466508899914249398273591088798048700645442),(1860,15089733919008555704326),(1861,732876825526582012090662428678),(1862,972894631594533017),(1863,93696436884977388666396697),(1864,9371617095063800545304),(1865,38386973832963681350492185),(1866,122406174444903459155230726),(1867,12618036868861837647879),(1868,9371765736939972976680),(1869,1720444882952609847),(1870,30528992889953937791459348),(1871,74356280566225577106915463),(1872,9076811516241478590647),(1873,89464237222577361268318233),(1874,13134568225872584286281),(1875,1261025489527685125),(1876,2576128491667288936085707815362606),(1877,609133602681357510002217107588),(1878,15053020599039849775170)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749861,get4 s2749861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15d22fec49318fd 0x1e062a785758f02 0x2812409c6070ae9 0x12bc57b48738946) (w 0x8b243dc1e50c7a 0x1432441c8930d06 0x23340c2488788ba 0xcaa52fc17f119b)) (q (w 0x2ce257bc85f1482 0x382c3884b398226 0x31225c8c2f90e16 0x15fc5ba4d318202) (w 0xca409e83b48aff 0x8ac11782af0ab2 0x2bda157c85f056e 0x8bc1c7839b073e))) (q (q (w 0x1e7a115c22b0026 0x7cc445422f82ea 0x222e0ba8b828ab3 0x2bde17c839b1995) (w 0x353608181110d2d 0x342a6ddc51309d9 0x3141d34d0b80f2 0x394e28784e89c17)) (q (w 0x29062ad8a4109dd 0x2d8e2e182c716c5 0x185427a814f04e1 0x13d629484e884e3) (w 0x336273cc52309e1 0x4d42764cd98af2 0x3ac609b83269d5f 0x1e3a1a1c12f0685)))) (q (q (q (w 0x1a3a759c08700fa 0x20456b468f8202 0x2cde0fc8b369d6b 0x3ac275bc5a716b9) (w 0x3ae6294836f1592 0xb1c75dcc7309e1 0x13aa75cc5291d72 0x17a475c4ebd8a52)) (q (w 0x280e468894b1406 0x2fea75cc5611409 0x12ec36585671452 0x2b840c18993096a) (w 0x260275fc43f0b8a 0x4f458f4ec18bd2 0x3b0e2ec8980963f 0x240a762c5211d75))) (q (q (w 0x7b60fb81ed1b26 0xb1c0f68ec512c9 0x29f447541ed8646 0x24ec03c898b1d7e) (w 0x225c2ef85e712de 0x13544ac8965124e 0x31cc41984ed0c42 0x20cc0f68681116a)) (q (w 0x192416383210646 0x7b64c08ec312ee 0xc141ac8b1f064d 0x259421f8e5d11d6) (w 0x24ec28989590a42 0x264a190c8b50a4a 0x25da191c56b0876 0xc8641983210bb2))))) (q (q (q (q (w 0x2e8a44bc98b1275 0xc84468894b163e 0x280c76081ed0c96 0x2d044a5898111a2) (w 0x7ac72b41ed9302 0x192e1348b048643 0x97a501c03d1af1 0x26041898a030bbe)) (q (w 0x29bc386818284bf 0x192412f4a7d829e 0xe6c54a425f9302 0x9a421f8a9e8c93) (w 0x2a7e1778d8e952b 0x2c162b584b506e9 0x19c1378a3d0305 0xf401c8dba84df))) (q (q (w 0x17a412f403989aa 0x7b64a5898103da 0x60a12fc07918ad 0x2c5a51ec0670092) (w 0x2d521c4c0790712 0x1aa2229c64108a6 0x36c41794b1f872a 0x1a9434b8705029a)) (q (w 0xfc41f682d30dfe 0x2e8e28f85a296ab 0xb8a62bc19d0379 0xe1c0e242e383fa) (w 0x122c2114387837a 0xe7c0f783f098e7 0x364e2c48e329af3 0x28aa216c42d1d5d)))) (q (q (q (w 0x28ae2d3886504d2 0x191c51584191721 0x4c473c4a2b85f2 0xd8c29481929b63) (w 0xafc15e831e9b77 0x7ac0858a96857f 0x129c3374e5785f2 0x1244d9888d199e)) (q (w 0x15843988025020a 0xfb43248a971996 0x395c32882f914b2 0x235a082c39f077e) (w 0x31d40cc84eb0066 0x35c246bc2151b62 0x30dc2cf4a5981fa 0x156c4fb84ea986f))) (q (q (w 0x10bc2784d7189c2 0x5cc0b68eaa9caf 0x2c0a04af195e2 0x1c843d388749cbb) (w 0x39e63228ea090eb 0x1f9a750c2ff0d51 0x21d633787ed10ea 0x78a241c4831319)) (q (w 0x15143184eab8342 0x3de07980f70a0e 0x141e0ba86450a19 0x151603780670d21) (w 0x3abe0ba820103c1 0x382e1fc8e0b03c5 0x11275fc0c103bd 0x1354281404583ee)))))) (q (q (q (q (q (w 0x2812281c6370a26 0x163c6c54ec1930a 0x23c6344d8b8b12 0x3b16059849698d3) (w 0x2b5a6e0cdc10ce1 0x7fc4454ec780fa 0xc340b7834c9117 0x34743ad4ec98c8a)) (q (w 0x34762b686071306 0x355a3e6c1350f99 0x4c45134d57826a 0x1a046b888c4944f) (w 0x145626a8515119e 0x5cc0ff8cdf15ad 0x4a421b87c5092a 0x20ec6558b0f09d2))) (q (q (w 0x135462c855b0fee 0x231445f85650c6e 0x13aa3e2c515102e 0x226403c87f797b6) (w 0x1f143c886d50bd2 0x23140fb84d5117e 0x22e428a88170d02 0x13544f447c58b42)) (q (w 0x4ec71647c58f8a 0x1f163e28d8a97b7 0x283c5ed8cab1cbd 0x13543e28cdd044e) (w 0x3cc20345158a2a 0x101e2818cdd044e 0x13a4203842f1b15 0x217c28a8cab161e)))) (q (q (q (w 0x69c5d6450389aa 0x1f1610685a28a2b 0x35ec502839d078d 0x19443388b5105ba) (w 0x3972395c7090e56 0xec2a4485f8022 0x140c467403b89d2 0x15260fa8ce28a07)) (q (w 0x140e2818513119d 0x303a507c0c101c9 0x101c5874bad886a 0x101e26a85131956) (w 0x333266ec2190b45 0x268c5654cdf877e 0x124c3844acb8f32 0x19bc33485731aaa))) (q (q (w 0x26cc3ef89fd16a2 0x27f6328870b0d4e 0x2fe2347c10f0d1d 0x15b43084bf98936) (w 0xd4406781dc8c23 0x2fea671c30b033e 0x303468e4bfb8b8a 0x260c2808419099a)) (q (w 0x1a8c3d38b5b0b76 0x15b43f287e70f32 0x16ee3a9843f0b4e 0x133468e84191b89) (w 0x21f42808b5b0092 0x10fc2dd8b9b1306 0x1a8c3f287990ada 0x169c3f387a70e9e))))) (q (q (q (q (w 0x35c62a989c68b77 0x17146b88e830b75 0x35c63f387a7023e 0x125a20fc023083d) (w 0x3502054c4310152 0x190c1414a5d94ba 0x350612985c28507 0x1a426bcc2f11af1)) (q (w 0x1f1a516ca2d1bf2 0x57c7394d7b938e 0x371630c8da29b17 0x30e22bfc63d0afd) (w 0x30e6246859f0a96 0xe741f582c10cd1 0x181420c84649c5b 0x39762fa8709093e))) (q (q (w 0x397424f8d990d21 0x13ec26684cf140a 0x2fa43da8b510a02 0x265c37f87010df6) (w 0xb745a84d999366 0x14bc6fb42dd931a 0x194c2734e5d8412 0x39ce2c08e788ca7)) (q (w 0x14525edc13d17b5 0x834713430f861e 0x389e28f89e88a2b 0x30ba26dc4db19b1) (w 0x148c5134cd9841a 0x39e626b8ace944f 0x2bc243dc59310f5 0xf447574af18c82)))) (q (q (q (w 0x30d62fa8c349d07 0x2882231c2f908c5 0x7fc5c14a218c0e 0x3abe09b8ebc9707) (w 0x2b9a582c43b1609 0x40460f4ae785e2 0x2cae6738b2a983f 0x13024dcc1711371)) (q (w 0x5e46bd42a7854e 0x9be0a5826e8983 0x9c2153c2a71899 0x301c39542718802) (w 0xe9c0d283ca8803 0x36ac2d141a58cc2 0x95a1e5c5970a5a 0x17d437c8b651d52))) (q (q (w 0xe745f242578c12 0xc0c3e184748e57 0x5340a4814f1a4e 0x17cc2fc82a918aa) (w 0x3702154cd2708ea 0x195c3df84750ae2 0x17e61568b868607 0x221a32bc0b5092d)) (q (w 0x1efe322801102de 0x3ad23e1c1331b05 0x2ac0e04887815a 0xf541e683a7170f) (w 0x8c00f875697cb 0x343453782971722 0x8f42d382f904d2 0xefc61e8d6c8eaf))))))) (q (q (q (q (q (q (w 0x4a46764b9183d6 0x31363408938987b 0x35ee03681110301 0x184c1988e2d0d51) (w 0xce419e830105fe 0xcc619786bd077e 0x1aa62358c7308d1 0x162c639c1fd1a79)) (q (w 0x131c4e688ee9a7b 0x3ad626388b0939b 0x28640e3810f08c5 0x1c743d486f10e32) (w 0x342a75ec33b08c7 0x269626388ef134a 0x1da626387691561 0x342e2b885731989))) (q (q (w 0x3a743b7861715bd 0x2b7e089823d1672 0x369239fc73f0d51 0x376c50e4b3986b2) (w 0x1c8439d828a943b 0x1b543c886108517 0x176c22f4ddb8d96 0x1f343178b6a88bf)) (q (w 0x2dae1028d8a8f9b 0xe160cb85810709 0x130a51ac3051469 0x15946674d8b8aba) (w 0x362e2a78d8a9d3b 0x255a015c0a30055 0x39d40c240a38d02 0x15b416e4e7582fe)))) (q (q (q (w 0x246e37c891a9d97 0x3b362a985031181 0x142260cc43b1831 0xbfc6654ecf8ada) (w 0x2c3419c4ed18726 0x13c2586c99d132e 0x3b344624ed38862 0x1cec66f4ecd8d02)) (q (w 0x179c45f4cdf8fda 0x3b5e2ab87089dab 0x399c6b48d6717e1 0x1cec4d189971366) (w 0x19443c887870f0a 0x28145d987ec9db3 0x304c2cf4bb397e2 0x1f546b44c138ada))) (q (q (w 0x399a3eac39d05da 0x2ecc4c68edb93de 0x3b6460987091aaa 0x155c45d88cb0a96) (w 0x7dc32887d50ada 0x168445c8681118a 0x399c4f78eca9827 0x1ce43c686109db3)) (q (w 0x1b43fb4edd8e62 0x3b7460b86fb0d22 0x3b645d98ddb1bf2 0x304c26284cd099e) (w 0x19442b685570faa 0x230c0fb88bb1196 0x17a444c85531182 0x231476685a11172))))) (q (q (q (q (w 0x20ba3fbcac70d02 0x177c4634237846e 0xf4c46047f78fee 0x304e66f8ce49133) (w 0x22dc0b081fd1b75 0x176446485bb19ca 0x168445c88bb1196 0x3b344618ed51076)) (q (w 0x27dc4608681118a 0x154c56387f7102e 0x177c4638681118a 0x1fde34088c50ab6) (w 0x226266fc3bf11a9 0x299244cc7f70a52 0x2ecc76ac4b50876 0x26341db8a8c9767))) (q (q (w 0x3b3c2b685bb116e 0xf4c46085031186 0x1a0446288bb1196 0x205c45f85a11172) (w 0x231c2ec88c91132 0x2fea281c7f70c9a 0x17fc2db48c19452 0x16645704edf8976)) (q (w 0x1a6c2a28c2b1dc3 0x140c5634ee39a4e 0x35a45218c008a07 0x15b42dd8df10c02) (w 0x152c5638a438ca2 0x231445d88cb1dbe 0x169c2d088b90d02 0x230c44788bf118e)))) (q (q (q (w 0x223e2ec88c91d9a 0x37c468e8a811ad1 0x19442b685bb0ea6 0x20ec5ed8041158e) (w 0x232c2a5855b09de 0x168445c88c51176 0x140c31785d91192 0x1a0476685351186)) (q (w 0x104420688990fee 0x22fc463888f0832 0x3d440b45038bbe 0x232446186511132) (w 0x18d431b88b711a2 0x22e428186390c66 0x3d634088c50b42 0x3d423083d31385))) (q (q (w 0x12d42cf40f58fee 0x4b60968e1887a7 0x2634716857104ad 0x318212bc6070ca2) (w 0x3a9c6df45038c7e 0x3d446745358a02 0x16862ab86fc81eb 0xda22ddc4af10a5)) (q (w 0x255a1b4c3090246 0x1f3442c46338d06 0xe961d280f48c6b 0x196417f83c30705) (w 0x1fde6e28bc88cb3 0x7fc0f181b91789 0x188473e41e3818a 0x64c0488378902f)))))) (q (q (q (q (q (w 0x320c1d3483b8322 0x6e463283a690a7 0x1a044b6485983fe 0x31542538c32911f) (w 0x26cc3ef898d0cde 0x29ba44cc70b0d4e 0xe9a145c6a70516 0x21ac07a43d587aa)) (q (w 0x62c0c387cc90d7 0x62e1808ea0830f 0xc06182835719a9 0x23fa042c08518dd) (w 0x1cc17a47cd8b92 0x22e61348ebc916f 0xb047228381116d 0x118c3ab82970be6))) (q (q (w 0x8f46ea8d111a1a 0x34221c0c26905f2 0x1c0a231c2f908c6 0x154c45248b79426) (w 0x22fe5b28c349177 0x2b3a45cc2f91171 0x68c50548c38af6 0xa1a0d1c65d0b0e)) (q (w 0x2ae46f945879906 0x12c40ee465d88ea 0xd4c07a48c583c2 0x231e17e8d1e86a7) (w 0x14b4047845f0851 0xd1a214c4770016 0x27ea22fc051009e 0x39bc07a48c98a3e)))) (q (q (q (w 0x233e5f380f49197 0x30e13f80c305c9 0xc7a468c727078d 0x9443e148ff8586) (w 0x270e2a98b308f87 0x2342339c5570ce5 0x16c0f248d18d4a 0x2476087891c9503)) (q (w 0x1a9c3518e51062d 0x2b1e44087ed0fce 0x2b3e73383911c75 0x3a598c8351045) (w 0x184c62a44338866 0x1c3e3878c5497b7 0x3b8a004c0091255 0x2f9e08781011aa2))) (q (q (w 0xc621cec39d0e01 0x1a9c3ee8bdb97b6 0x1dbe1cd876f0eda 0x2cfe11e8a19167d) (w 0x3b642ab854b1765 0x2f9c73a4bb38ada 0x152c25a875b08ea 0x2c545b9859f091a)) (q (w 0x1d343c38df908da 0x307c03c8b3f0d9a 0x2c143ad448d847a 0x2dce080817d0a8a) (w 0x3632000c00101e9 0x157c49f4be787a2 0x24f261ac84b1803 0x1d43e540098012))))) (q (q (q (q (w 0x30e42368bfc98c3 0x20bc5678e6718cb 0xaac637c07903ee 0x1e444a38ea31a9e) (w 0x286437887510e72 0x1b3436886d30daa 0x353a686c079105e 0x347e2b6899f933e)) (q (w 0x644096807d0811 0x37e06380de9aa3 0x332a6e2c5671c81 0x3b4c0074e199b1e) (w 0x39061cd8ca89c77 0x1402728c3b91da1 0x357a737c1530882 0x19246658a97004a))) (q (q (w 0xe6c17c832f0d7a 0x39f6340894c9997 0x1af419c818b0679 0x1a0447b418b865e) (w 0xb9c4f186048673 0x1c2453087b30546 0x19bc29f8493094e 0x1fb45e78669199e)) (q (w 0x1af4328828b0fbe 0xa8e1cd82f9065e 0xcbc35e83a1163d 0x278e26b84ea8f67) (w 0x250258fc2051d8d 0xefc15149418aa6 0xbe411e86488547 0x2f3e09888388c93)))) (q (q (q (w 0xcc2539ca7318a9 0x1f4c36587211af6 0x329c586877b0e62 0xcc626383bf029e) (w 0x121a0c5cd7b0315 0x280c4874487801e 0x22722c6c58d027e 0x129c2ba4a039b42)) (q (w 0x1e062ae8780994f 0x2edc57e8bf71891 0x1c8436a8c171cce 0xefc19786bd0e76) (w 0x121e00a848695fb 0x21225dbc5131175 0x144c4964c498ab6 0x146c49e4d7b8a4a))) (q (q (w 0x132228dcd7b1256 0x43c0378b150e1a 0x52c13383888993 0x71c0bd833a84cf) (w 0x1bb43758a19133a 0x71e03c82f9162e 0x373a199c3331299 0x25321c4c65113ca)) (q (w 0x20bc6e549e58aa6 0x8f432482670202 0xcbc35e80791606 0x99e17c81f70992) (w 0x1a9c3ce87df14e5 0x19261cd83170e22 0x226439987df1c59 0x15742a78a190d4e)))))))) (q (q (q (q (q (q (q (w 0xe6c19786bd132a 0x1b8a44cc3bf0ca2 0x1b2c4ce833b05ae 0x1408089a102fe) (w 0x370c33446e385f2 0x1a044af49958742 0x32a472586fa94e7 0xbe419786bd1a2a)) (q (w 0xdb61b680f49607 0xbe408281b30631 0x194454e4b17873e 0x35ee1df8af6953b) (w 0x368617c83bf152d 0x2b6c05285870691 0x2b740b88c851b6e 0x176442d8ac11b4a))) (q (q (w 0x161e0ff83050c72 0xc921d6c3ad01e9 0x32ea192c2530756 0x4c44fd4adb82c6) (w 0x370e10b8cd09977 0x2812520ca4101e9 0x244c07a4dcb932a 0x392e2c98e249227)) (q (w 0x26a276c62709d9 0x2c6a313c0e717fe 0x16ec3134ea18b76 0x388c58c87228c4f) (w 0x30402980e69d4f 0x10c46da89369d7b 0x7fc0528c0f175a 0x7fc75e8626926f)))) (q (q (q (w 0x20e42ec846102f2 0x189e25f87f50ab6 0x3d25e7cbcf1029 0x4f407a4c9b9936) (w 0x2274501839b1d7b 0x35a421788aa9407 0x1fb433686730e8e 0x1764456889f0fbe)) (q (w 0x159465c83bb0ca2 0x368444d8175044e 0x135427580fd0736 0x3b1e341889d0a26) (w 0xacc2f086630cb5 0xbdc6838d451a8e 0xedc76386a70632 0x321c11385651972))) (q (q (w 0x17646d0889b02ea 0xe6c31b847b08ee 0x1a0c44e8679116a 0x144c26a84eb01fa) (w 0x7c40fb8bce8cb7 0x144c26a84eb0cb6 0x196e45d8683113a 0x13ac09ec13d1611)) (q (w 0x2edc07a88bb09aa 0x4f407a465b8cb6 0x2f3e29289fa827b 0x53c4c9806115a9) (w 0x20e4341889d03ee 0x35161ac858695ab 0x1fd40568ad51136 0x2f3c451843f18b2))))) (q (q (q (q (w 0x1764456855b1072 0x229c0bc813d01ea 0x226c31c8b3895ab 0x14d259cc145029e) (w 0x1e1436a8997112a 0x152c4578ad50f22 0x3d4244813d1672 0x22740fb85d9115a)) (q (w 0x2c8a29ac8a70d06 0x14d632d85350cf2 0x2b2466a8add1d75 0x205456ac52906d6) (w 0x14d609e80f50a6a 0x14043ad85451dc1 0x1224457889f160a 0x11a266ac715087e))) (q (q (w 0x379c36880290ea2 0x349c2a2810f162a 0x22bc44f84750eb6 0x9c26a3c39b0912) (w 0x33546a38985096a 0x10fc341889d03ee 0x22b45e788a30e2a 0x15ac1e942718bb2)) (q (w 0x9c62a5827087a7 0x33560bf8b730305 0xf4c66a81491a8d 0x1dec4cb86d50f0a) (w 0x228c21f854b04e2 0x1224457889f179e 0x22740fb85d9115a 0x39c43fa42718d06)))) (q (q (q (w 0x151434888a300d6 0x7fc56b4cd5913e 0x167c06b87f5015a 0x22bc44f8cd51572) (w 0x1840a480410912 0x844c282a89a8f 0xc6418f854b0c32 0x1ccc4cb8a191346)) (q (w 0x1bea154c39b0e62 0x1a9c18c82bf05f6 0xb4c6a38cd50f22 0x22b41548d4f07e2) (w 0x7dc2ad88390bb2 0x1224341889d0736 0x524020889f115e 0xbec1698ec0857f))) (q (q (w 0x152c6a783f10c32 0x265c39c8319072e 0x1b3436586d31432 0x6124c2c1f70736) (w 0x1c8c4c2817f057e 0x9c407e813b0252 0x227c0fb855b1072 0x12242ec88ad115e)) (q (w 0x1c8a138c683113a 0x4c471d8c3d142a 0x11ec23b855b1072 0xafe13888150a52) (w 0x15ac4604a1580c2 0x12fc234891f0e96 0x22ac3fa854b1486 0x1034217807d087e)))))) (q (q (q (q (q (w 0x30f427887231146 0x20e40988e3b179e 0x227c50a855b057e 0x11dc341889d115e) (w 0x1764456847b0912 0x229c13888150a52 0x30f405c8d50857f 0x1fd40988e3b09d6)) (q (w 0x7a40f881f91072 0x9c440a8529057e 0x1a0c44e885b0a6a 0x196c453847b08ee) (w 0x4be09780f484e3 0x2c22138c2711175 0xafe2a988a50262 0x89c25685891b35))) (q (q (w 0x3d2113c4d50c6e 0x5d4644889b1af6 0x7dc113814502e6 0x101a113c683113a) (w 0x89c45a885b0b22 0x154c4528271102a 0x2bac07a4227857e 0x79c0db81e488ef)) (q (w 0x79e2ab8984836f 0x22b4457889f027a 0x2294453889d0bb2 0x11ee34180fd0aa6) (w 0x14d6160870f072d 0x1a5c2228021158d 0x14d46aa8a050ce6 0x152c2ab82a907e2)))) (q (q (q (w 0x4f468f83bb0782 0x52433c88b50ca2 0x11ec0bf8185029a 0x229c2a988a51406) (w 0x176445688af113e 0x1a0c44e81f701fa 0x4f45db8226827b 0x22ea09ec2bf102a)) (q (w 0x226a113c13d161e 0x2e464288150a12 0x2e62b288a7116a 0x66215fc30901e9) (w 0xdac2948c750c6a 0x216c0f481f7102a 0xc2607a8683113a 0x3d223dc5c118f1))) (q (q (w 0x11ec48745c195aa 0x13ac31784f10b1a 0x317c2c988b488f7 0x366c23d83591136) (w 0x1a0c44e84eb09ae 0x170440a85d9115a 0x75402f463581ea 0x6fc753862703a2)) (q (w 0x161c5a682850752 0x20542ec885b03fe 0x19342ad88391146 0xdd44c9806115d2) (w 0x18d429288a3087e 0xc242e088151672 0x15942ec88ad01ea 0x26b45b9899283a3))))) (q (q (q (q (w 0x7dc4c28184850b 0x1a6c76a84748613 0x5246158309021e 0x7dc2a58557050a) (w 0x22d22c3c39b087e 0x12ac2c589971a3a 0x2f46cd87850f16 0xb4c24c84b507a6)) (q (w 0x353c1f886b10eb6 0x5f415480750a8a 0xa140a4858700de 0x7dc2a58c2b0aae) (w 0x14a44518815087e 0x22b4457889f0a4a 0x22741cd85650bb2 0x14d41f840758d06))) (q (q (w 0x349c08783090552 0x152c2ab8a0508ea 0x194468f83bb0782 0x22bc44f8593116a) (w 0x12641cd85d9115a 0x2f6341889d03ee 0x228c0208cb30e45 0x36fc23a82850d36)) (q (w 0x42c08785571072 0x2f42a589ad0202 0x22b4457889f03ee 0x22741cd85650bb2) (w 0x231a05ec4990d06 0x281412286550b4e 0x46c17e8317057a 0xaa623a86bf0dc2)))) (q (q (q (w 0x226c1e9c36318b9 0x74012872314de 0x22b4457889f0552 0x1a0c44e839b0bb2) (w 0x37f418c42a9902a 0xb4c15484ab872e 0x1cec35383ed07e2 0x156c2ab877b0ee6)) (q (w 0x22bc44f854b09fa 0xaa6341889d0736 0xfb41f882d30955 0x260c73588a28957) (w 0x227c255870b132e 0x1764456885b115e 0x15944538683113a 0x1ffa29ac4eb098a))) (q (q (w 0x226c6598c6906c6 0x28644c18ca91146 0x216c3988733132e 0x22741cd85d9115a) (w 0x13ac26c84c50d06 0x229c2ad88390a6a 0x1a0c44e839b0a96 0x3a6229ac5570aca)) (q (w 0xf4c44d8ccb0b26 0x1afc08d801d0e46 0x155c23a875b0ab6 0x5142a5853501da) (w 0x1594457889f0552 0x1884341889d09c2 0x2f440a84990c5e 0x229c27584c509b2))))))) (q (q (q (q (q (q (w 0x38405c8d5081db 0x7e441c87f50b26 0x205407681e903e2 0x13646cd84b1017a) (w 0x1d427884eb09ae 0x1a0c44e885b03a2 0x89c453813d04e2 0x34ac52a40759176)) (q (w 0x260c30c89948173 0x1ccc4cb8a191346 0x2ffc64240bd8e62 0x1fd40ff80c71706) (w 0xaec05e83f105de 0x227c24c87091aaa 0x155c2a5885b115e 0x2e4328855b1072))) (q (q (w 0x17644568683113a 0x2ba40a28aa6817b 0x14a440a8587050a 0x2f46cd89e30342) (w 0x2c8c05c83b71d32 0x22bc44f8679116a 0x155c2a58683113a 0x154c452855b1072)) (q (w 0x176445688a3087e 0x351457440b9914e 0x2c8c28489931136 0x10fc341889d116a) (w 0x229c2ec88ad1146 0x2ce405ec679102a 0x2e407a85c1102a 0x89c453807504e2)))) (q (q (q (w 0x22942ad8839027a 0x2c2a05cc5e70aa6 0x11ec1ac889b18be 0x3d42ec88ad0a4a) (w 0x22741cd85c1102a 0x2f42a988a50d06 0x3d42e088151672 0x1a0c44e80b90736)) (q (w 0x20e409e8227114e 0x2e62a988a50ab6 0x366c6ab803701bd 0x356427889e30e46) (w 0x1fd440a852905c6 0x2e40f481f903ee 0x154c2ad88a51072 0x1d41388683113a))) (q (q (w 0x2b6407a4037827a 0x148c09a8ed280eb 0x2f61b380f48173 0x37e0f5810b072d) (w 0xf3458d81d317c9 0x3b65bd80f481c3 0x3d209ec3b101e9 0x92407a41d184a2)) (q (w 0x9261b780f4844f 0x3d2128c32901e9 0x262407a4271930e 0xaa619380f4850b) (w 0x3d2193c35901e9 0x4dc07a43298756 0xcae19580f4826f 0x502196c32d01e9))))) (q (q (q (q (w 0x4e407a41418626 0x49e09380f48273 0x3d2091c12301e9 0x4cc07a412b8256) (w 0x4fe09f80f48267 0x3d21acc36501e9 0xd5c07a424d849a 0xc1618280f486af)) (q (w 0x3d2183c30701e9 0x94c07a424f849e 0xd96189837c84a7 0x9621b3c31306f1) (w 0xc4c12d42598626 0xdbe18983b284b7 0x3d21bcc71701e9 0xea407a437d9b4a))) (q (q (w 0xeae56080f48753 0x3d21d8cb7701e9 0x2b7407a43b394e2 0x14d654280f48963) (w 0x3d22c3cb8b01e9 0x2ebc07a458b93fe 0x16ce2d980f48b83 0x3d2313cbd101e9)) (q (w 0x2f8c07a409f813e 0x89611280f48c6b 0x3d2326ca6b01e9 0x1a7407a465b9946) (w 0x1ac668980f48d3b 0x3d20e5c1cb01e9 0x32f407a46bf94ea 0x1c5e68780f48e1f)))) (q (q (q (w 0x3d20aec15d01e9 0x286c07a47239512 0x1ffe67480f48feb 0x3d240acd3f01e9) (w 0x323c07a483998da 0x226e5c780f490b7 0x3d244ecdb901e9 0x281c07a486d90da)) (q (w 0x228e4fc80f4913f 0x3d2452cb6901e9 0x155407a407b80f6 0xc4618983108aab) (w 0x397a442c88501e9 0x360c07a48ab8626 0xd0e1a180f4915b 0x3d2457ceb101e9))) (q (q (w 0xc4c1c348b59d5e 0x22ee50480f4870f 0x217a460cd4101e9 0x2e2407a485f8626) (w 0x261651a80f4923f 0x3d22dac5b501e9 0x16a407a490f921e 0xc0618080f48b53)) (q (w 0x20ea40bc81701e9 0x1f0c07a43138626 0x61e0c380f48f87 0x3d21b4c36901e9) (w 0x2f0407a458d8b1a 0xc9619280f49077 0x252207ac47b01e9 0x329c4c6447b8a9a)))))) (q (q (q (q (q (w 0x125a2a6c6510cde 0x11aa213c0ad084e 0xc7a4c3c299169e 0x39144734989846a) (w 0x384a473c2f90676 0xf0c47349f9821e 0x239e11d823514f2 0x1c444ce86f104be)) (q (w 0xc1c31849ff8e16 0x135463143078cbe 0x148c46b465f8a1e 0x280e31e8c3e91af) (w 0xe7234cc6991271 0x32cc717439d8726 0x282607f89a6940f 0x285650c89a317b5))) (q (q (w 0x22aa50dc4d51c4d 0x135428b8b751956 0x5c01d8018946b 0x22ac0a0850b0a0a) (w 0x135428b861d1956 0x1a04492403b9436 0x142c5be80149487 0x325a227c44f0a2e)) (q (w 0x142c00c85790076 0x145c008809f01e6 0x32ac492403b9436 0x102c26a85170c6e) (w 0x72c52140f38076 0x16040798a350816 0x59c227403b8076 0x49444184e9080a)))) (q (q (q (w 0x135428b817919ce 0x25fc01d40f39436 0x135428b84eb01e6 0x158429f85748077) (w 0x72e178872e81e7 0x2efa205c5511025 0x113e51483370c2e 0x25842ab854b1865)) (q (w 0x942274c6510cd2 0x2f34405450b8c46 0x1cbe11a8d768a2f 0x1d343c38c1718dd) (w 0x204e59f892d0e66 0x110c2688aa30d51 0x1d0e03c87430d2e 0x1d0c5678cb114b9))) (q (q (w 0x1e46f3810f0202 0x26cc4d184e88e87 0x1812274c7310e66 0x30e250dcc550926) (w 0x1e346324a3597fa 0x286c3ec87dd0e9e 0x2b3c60b87010f6a 0x1d0c11a84e91cce)) (q (w 0xe6c32881f700f2 0x1d0e1348bd289d3 0x1b1460687a309a1 0x379c5898b150202) (w 0x13a403c823d1a1a 0xe6c0fb85530a36 0x177c4a7451b8e86 0x37dc0928eb28f47))))) (q (q (q (q (w 0x2cdc40182051b76 0x177c4a78b3f0e66 0x1ed61cd852902c2 0x8f428d85e71025) (w 0x7dc1cd890d12a6 0x154c49e87b5104a 0x229c3d1874311ba 0x17644ab451b92ae)) (q (w 0x21d228dc51b12a2 0x255a3d1c269077e 0x19e44ab47b58bd2 0xe6c51d47dd92b2) (w 0x253428d87dc9027 0x3d228dc7b50146 0x154c4fb893d188a 0x28c4a681790ab6))) (q (q (w 0x146c4ab82490f6a 0x28c31988f48147 0x3d621a87fe8147 0xaa228dc2bf1c3d) (w 0x4bc0cc4633857e 0x136426b84868f6b 0x16e02d8e9e890f 0x215226bc61f0c49)) (q (w 0x15b4627461f8ab6 0x2ae23eec9570c4b 0x276c47448a78aae 0x28b407f8e7491eb) (w 0x37e474449598d9e 0x1bc426849f79cea 0x28ee4fb869b0da2 0x26cc4cb856d1111)))) (q (q (q (w 0x13f40a783c69113 0x298418184cd0e5a 0x4f40e8832a8607 0x1cb6129832a83a3) (w 0x2f1252ac4bf19ed 0x2946184a5d815a 0x29c605e8ada94d7 0x22ca53ac6811165)) (q (w 0xde53a88a9006e 0x712454c1131c11 0x63a459c0a50272 0x2db253ac07d02ce) (w 0x2a166198695094e 0xb465ec82d11ab5 0xfc2544c35706f9 0x255a06ac0d501ae))) (q (q (w 0x25a206bc9391916 0x249249ac935185a 0x27460ee819d13a2 0x26744d986ab14f1) (w 0x1a0c47d46ab878a 0x1a5c5674a798bb2 0x244c4924aa39cee 0x224c11483a9113e)) (q (w 0x8a61aa8a7b060a 0x8a46e681390b51 0x22403f89248453 0x4ec49b45a9806e) (w 0x37c42b68c7e9227 0x194443e8d690c0e 0x24de5428df090fb 0x130c53dc73d1d09))))))))) (q (q (q (q (q (q (q (q (w 0x52c3454aa78eb6 0x371c110468b828e 0x153c3ad85b1111a 0x15746698a6f18aa) (w 0xe6c3288a191346 0x41c08b82f9098e 0x12f406984668443 0x1b6c3ad8cc503f6)) (q (w 0x27b46af857109f2 0xfb41f58dcf1b46 0x1c643a687730fca 0x45c08382210e66) (w 0x19442af84c70736 0x1242069c1d70aa6 0x22c42738c551c5a 0x1db439987df0f5e))) (q (q (w 0x1c4c50c86a70df2 0x34c654854f0aba 0x131c1cd865103ae 0x43c0368de681a7) (w 0x1bd42688aa2820f 0x97a08bc73b0daa 0x29c20fdc079168e 0x14744b142218266)) (q (w 0x2b6a110c0a30442 0x2f409982210a32 0x1a1449242218146 0x146405e821d02ba) (w 0x12f61d6832c8923 0x14741b483f702b9 0x88424887c112c6 0xaa20aec0a3017a)))) (q (q (q (w 0x93c01b42218c5a 0xda63418962849f 0x87428c81670709 0x28c0ae8369017a) (w 0x59e19487c282bb 0x18ca10ecab7177d 0x154c4a443298246 0x574051870f06d3)) (q (w 0xe161d6861e82bb 0x27ca0aec68302b9 0x31ec43643f784c6 0x174c4ba4491969a) (w 0x63c6b8805300a2 0x1f3c492896d0ce2 0xfe40b38253076e 0x224c45d80ed14a6))) (q (q (w 0x228c456820702f2 0x5742b680bd0442 0x258c1b489810ca2 0x2f6343867f0d06) (w 0x2f4343838512c5 0x2cc44a440bd8d06 0x216103808481db 0x2804343868310ad)) (q (w 0x270a05ec0bd0d06 0xda0aec137025e 0x17a401b40838106 0x8861348aa482cf) (w 0x235a18ecb070639 0x17ac01b43858262 0x16c62ec896289f3 0x24922e9c5e112b5))))) (q (q (q (q (w 0x320409785c114ea 0xbb438045eb82c6 0x34a41f683f10776 0x30451c46339cce) (w 0x2c02342c1e503c2 0x26cc2a646db804a 0x22b60188c828f87 0x209a46bc51f1965)) (q (w 0x202a4f6ce151bde 0xd3431c885503de 0x584182807d00a2 0x157c500405186ae) (w 0x1440c78e5d10aa 0x1460b0835703d2 0x397409981231249 0x27ce0b08357031e))) (q (q (w 0x11fc24286810fe5 0x8b4099812308f2 0x12c41da412382f2 0x249434e81a70652) (w 0x69e043852f07ca 0x12c41198db71b11 0x202a194c3050d7e 0x14bc42a81ef034e)) (q (w 0x27cc0918cd7102e 0x7a4182816100a2 0x36da028c3e506ae 0x48e182845f0962) (w 0xc46db850b0509 0x3584091892504e2 0x5845068343102e 0xf940bc822d06ae)))) (q (q (q (w 0x212a028c051025e 0x22943f8880503de 0x21c018850b1072 0xd5c0f48133031e) (w 0x1441f28179045a 0x35843e041a782c2 0x4bc0c788170246 0xed60bc822d06ae)) (q (w 0x258c23cc63906f9 0x11fe028816106ae 0x212c23f81371801 0x1441f281e9076a) (w 0x21520d3c1a702c2 0x69c0ae847903e2 0x27420f8c35702c2 0x202c09183dd018a))) (q (q (w 0x5e411683050c6a 0x7a40c781f907ca 0x5840d3815d08f2 0x346a091c1f106ae) (w 0x7c4091880b0bd6 0x69c0fc815d08f2 0x584028835703d2 0xec40e681ba80a3)) (q (w 0x7dc4024123814a 0x7e4413415d8fde 0x279c3e041a783e6 0x36dc09c81270156) (w 0x18e423b8479069a 0x6ee182887f12c6 0x36dc44e80ab13cd 0x18e423b8479069a)))))) (q (q (q (q (q (w 0x6ec0fb822d1062 0x6b40f483e5060a 0x6ee02881a702ba 0x94405288ad0751) (w 0x22743dd81cd8552 0x7c60d68305045a 0x21fc6de81390399 0x5c40b581f103ee)) (q (w 0xc140d3815d0376 0x57602881e907ca 0x69e06280a501c9 0x69c0ddc6811b99) (w 0x6ec09c8122834f 0x1a0444941238752 0x5740d381230377 0x1a04418412383d2))) (q (q (w 0x7360ae8051034f 0x7340f986811015 0x48e0ae8123039b 0x5720e6c1cd02b9) (w 0x2b456b41f18d02 0x36dc5c1845f139e 0xec644980c11636 0x230c5e280ad0fe5)) (q (w 0x8a430e8621050e 0xa1444d83470a2a 0x227c49242298762 0xf746db83a904e2) (w 0x7c444983b10452 0x7a40ae8123039a 0x21540f588308247 0x48c4f6868102bb)))) (q (q (q (w 0x2254348412380a2 0xc9c028815c839b 0x14441841f18246 0x22ca028c123064e) (w 0x8a63428b83027a 0xea445989e71249 0x8a44e780ad178a 0x702114c30506a2)) (q (w 0xea40558b1b03a6 0xae20e9c3dd1b6e 0x2c6c1c680ad178a 0x1a140608229139e) (w 0x74c45989251b9a 0x39405689ce8453 0xea41c6c1e3018a 0x67409381be876b))) (q (q (w 0x74c1da822908f3 0x3040ee41d39016 0xc9c0f481d28453 0x1440f981f10246) (w 0x258c09183271126 0x48c193805103ee 0x48e0dd840480a3 0x1f020ddc6831249)) (q (w 0x74e3b081230aa6 0xc7c17e8e9517e9 0x7dc115831d0d1a 0x1a9c43384d1128e) (w 0x8f43d086830dea 0x17a401b800110ca 0x1f0420683fb0eb2 0x1e54289875d0246))))) (q (q (q (q (w 0x224c0e984d50bb2 0x8b2091c4050f1e 0x101409181f18376 0x7c60f884048247) (w 0x8ae20285e71125 0x2194193804d055d 0x1d3443187990c72 0x17643ca8ab11316)) (q (w 0x74c3ae8405081a 0x1d7c49281f10246 0x101444981670456 0x336a026c9250bbe) (w 0xadc0d241238b1e 0x4b6108812c834b 0x2e120e9c2111901 0x7fc44341f18416))) (q (q (w 0x8b60b58d608457 0x61a15bc13b1c75 0x149c21641878312 0xc7626e87be8313) (w 0x1a521dac63907a5 0x86c59543d38be6 0x10b610689b8880b 0x3da23fc6091525)) (q (w 0x17d453040f781f2 0x13762f98c3281f3 0x3b522f4c3fd1235 0xf5442c45eb8ad6) (w 0xb4616a82d08be7 0x338a30ec39b1429 0x154c6c543d787ae 0xdce32883728d0b)))) (q (q (q (w 0x382a346c20b10a5 0xb0461946958416 0xdde1bb80368d3b 0x169c75286650629) (w 0x1d4414680370036 0x16bc49a87770f52 0x1e646d389cd08c2 0x105426388ef0ee6)) (q (w 0x89e11380368037 0xda146c5ed006d 0x175c01b43158bc6 0x17762ee80368baf) (w 0xda1b0c361006d 0xd6401b435b86b6 0x246048803686b3 0xda04ac095006d))) (q (q (w 0x23401b4097812e 0x2260448036811b 0xda03fc07f006d 0xd7c01b424d849a) (w 0xd561aa803686bf 0xda14ec29d006d 0x9f401b427784ee 0x92e125803684fb)) (q (w 0xda13dc27b006d 0xa8401b436d86da 0xa1e1448286806f 0x96212ec28904b9) (w 0xa2412d42598512 0x276144809c84b7 0x262150c28906f5 0xa2404d40998512))))))) (q (q (q (q (q (q (w 0xd9614483648137 0x1b8a144c28906cd 0x16445014147828e 0xdee0b3892486cf) (w 0x178e1828357115d 0x13420484f515c9 0x1a043e081791106 0x11c6a144f5924a)) (q (w 0x131c00d87d1143a 0xe6c3ab823d082a 0x17b61e48924808f 0x1d920ddc1bb0ec9) (w 0x1343a346e38d06 0x21822f6c5ed0ec2 0x3a8c67d89470092 0x12603c823d1642))) (q (q (w 0x1d9613e835b068d 0xd1c1fc8277074d 0xd6c0ba83d1146e 0x17b449247a1865e) (w 0x7cc3958e208f7f 0x34cc2ff86488fa3 0x20bc72a85eb08ea 0x307c51d80790a96)) (q (w 0x7dc1cd823d020e 0x1fbc2f3875e8fdf 0x1d641fd85df0eba 0x290c3e087bf0f1e) (w 0x1e540dd84f50f76 0x19720ddc1670bb2 0x1a6c38282f30aae 0x43c080868f0d22)))) (q (q (q (w 0x7dc1cd854b0486 0x2492169cd4f05a6 0x317c37141bb8376 0x17643ca86790f06) (w 0x83e10784f50f76 0xd24159828706f5 0x121431886750cc6 0x1a0c33c82af0812)) (q (w 0x1e4c1828639064e 0x8c41e48761041e 0x83e0dd89250bb2 0x249410785ed0f1d) (w 0x8c626c84ee841f 0x29410cc21901d1 0x604010831a855f 0x22407442b3821e))) (q (q (w 0x9ec10740a7814e 0x18a409c81d086f7 0x25e42ec897083a3 0x64414480968793) (w 0x33fc10743fb8326 0xd7c0468083053a 0x10c409d84ee853b 0x3c107448589aa)) (q (w 0x394a007c019002a 0x304143401589aa 0x15445fc8aa68033 0x265c514875108d6) (w 0x3f40c286cb0da2 0x248c4bc85970912 0x2a9a318c079087e 0x260c2358551093a))))) (q (q (q (q (w 0x1b2c36889970ea2 0x387224ec43f030a 0x60c14b814504c2 0x1aa43aa86d50dea) (w 0x42407f869b0e8a 0x13642048041093a 0x18c42778621098a 0x12241198259060a)) (q (w 0x25e42d784e10b2e 0x1e421f89231126 0x148c418898b11d2 0x255c4ba851f1272) (w 0x3fe290842f002a 0x21e4235849f154d 0x12745148751099a 0x3f40c286cb0da2))) (q (q (w 0x3fc2e185a50c56 0x2b4057815d10aa 0x165c24480a9092e 0x248c4bc85af09c2) (w 0x544ab8975087e 0x1e43438901085e 0x148c418851f1272 0x1cfa057c0d10a42)) (q (w 0x2d2414d826b0052 0x10fc35186ef0e2a 0x3fe3a78ab100f2 0x8c41078041017d) (w 0x1bfc75e80b30d66 0x35e4395839b10aa 0x1ee41f7837f05b6 0x128417881f312f2)))) (q (q (q (w 0x125c05080d901ba 0xbc407f87350d6a 0x1e4057880b03e6 0x20c449185af09c2) (w 0x544ab89750a46 0x240428f8939085e 0x175418a85210d0e 0x2be75e84bc802b)) (q (w 0x26a05fc90f09dd 0x117c107402f805e 0x20c10741099bea 0x3404090820e8463) (w 0x2dbc0b481970326 0xe041df84628243 0x40417e831a84b3 0x32cc0d18c528537))) (q (q (w 0x57c0ac820e8347 0x171c2e4850282b3 0xb6e33c896282bf 0x321a1bfca0b190d) (w 0x53c45c440998d6 0x127621a8b4288c7 0xcb210ec21d1a11 0x83a099c133049a)) (q (w 0xeaa250cb5f0e92 0x19ba01cc13f0072 0x135420444bd9446 0x13c0298c868813) (w 0xd2c16f828680a7 0xb7e186816f1d92 0x36ca281c12f1869 0x14860c981970106)))))) (q (q (q (q (q (w 0xdea2d2c2770571 0xdee4ed89d9061a 0x83a2e1c3bf01a5 0x7940ce819f1bc2) (w 0x1bd4543463183c2 0x341451583e70f5a 0xf9e21f82691852 0x197631c887f1195)) (q (w 0x1974281816106f9 0x2f7a281c2490c72 0x46400fc01f167a 0x54466284e70abe) (w 0x131c0eb8b81067e 0xefc5f789a90ece 0x201232ec269087e 0x7a410280610396))) (q (q (w 0x2a520e5c193032a 0x4dc0e581451c52 0x2fbc32e893f0a52 0x140c46f8269077e) (w 0x23dc0bc895f0492 0x24bc21f81670d06 0x25942ec895d0bce 0xa4435441cb8cf2)) (q (w 0xe443a281b114de 0x2f7c34b869b0d72 0x1cc46c386091c82 0x286437887510f52) (w 0x1c744ce815302a2 0x2a2c0698a950e32 0x9a41f383bf05f2 0x257421f895f1222)))) (q (q (q (w 0x122c26140d38bb2 0xa462ef895a8363 0xe460b381cb0c8e 0x140e341839b11ed) (w 0x27c21c8c1cb0722 0x374472a804100e2 0x31f41a68261050e 0x18e42ec895d02c2)) (q (w 0x72c06988df06c6 0x179c497867912ca 0x5e434188f702ce 0x177c4ad861905ee) (w 0xbb41358e8a8cbb 0x28a44fe85d11696 0x174638886f10e16 0x158c2728d850005))) (q (q (w 0x1be4319877d0366 0x124c2e8860708ea 0x1f7c4d4865118aa 0x1a9c4cb87510e66) (w 0xe4438587111432 0x257c48885030cba 0x34c2ec895d087e 0x24bc33c89650396)) (q (w 0x1a0c47b81670bce 0x124c12b400382f2 0x268c30e87e90cde 0x1e943d483b70e76) (w 0x272c2e78b450f5a 0xbf417d823d0476 0xc6418f82f70c2e 0x10fc4af89111aea))))) (q (q (q (q (w 0x34c46f85d912ba 0x5e40b385e7125e 0x19e44b286510006 0x72c34188f70736) (w 0x3ad40d7887c8367 0x13746aa82fb0dee 0x26cc514843f1b32 0x31541cd84930e12)) (q (w 0x6be4cb89a90ca2 0xaec11a82ed1919 0x181c0d78c1684af 0x124c12b89fd1b32) (w 0x1f7c1b98c5502c2 0x1bc43a8876d0e66 0x1c4c50c86a71366 0xe6c0d9870b0e22))) (q (q (w 0x257c43f89110ca2 0xd8c2ec895d087e 0x25940e580d311be 0x59c2f3892f0cf2) (w 0xc0bc868311ee 0x34e12786be8007 0x38aa001c00312c5 0x128c27e41af872a)) (q (w 0x363c4aa41b389fe 0xf4a0e5c2ed17ea 0x183c334424f8926 0xe4603f8ad684af) (w 0x1d8c5c1820f0156 0x18245d344a383fe 0x4043eb44e58782 0x377c18f4005800a)))) (q (q (q (w 0xbf46998e0c89fb 0x18042a78665198e 0x1c44514879d1b3a 0xc7c20d841d0e16) (w 0x131c2d3823d0ed6 0x111c57c897a8837 0x32cc1074447829a 0x173443945038182)) (q (w 0x2d9433789c116a2 0x16e22e6c6510b4e 0x18045a986010482 0x14ec28242418742) (w 0x303a2dcc45d1406 0x1e6475245d19c66 0x6606280188c67 0x186426689f91835))) (q (q (w 0x2340dd44cd9306 0x5dc4c2465d8106 0x2532331c35504f6 0x89c452466f8006) (w 0x1aa675083da8ceb 0x91612286df0f61 0x286a359ccd1001d 0x31c0074245848a)) (q (w 0x195417f83828d6b 0x1c1436b86a50336 0x4c107419b85e6 0x3842006c017001a) (w 0x19d4436401384f6 0x2243df401786d6 0x1a540dc83910d1a 0x18720dcc21707f2)))))))) (q (q (q (q (q (q (q (w 0x3a32ac1af07a6 0x19d61028d3d1c96 0x25c1b582150f69 0xd1401b46958a5a) (w 0x1a963378826868b 0xad235cc1ff18f5 0xb8414342b5855a 0xcd43148cb48d7f)) (q (w 0xc1e18382b88daf 0x1b7e09c8b990655 0x91a371c13d0e59 0x2f7c345817d0dba) (w 0x4265b7810882fb 0x1afa0e4c1c91b51 0x15741e9405580aa 0xbe468a468b8cd2))) (q (q (w 0xf4c12b8b5c8d7f 0xe6c5814257940a 0xef41dc86a70e42 0x1bde040820e8dbb) (w 0x1aca33ac1610ce9 0x37ca359ca6b010e 0xe6c14547058ad6 0x1e460c84cc8517)) (q (w 0x11560b98454899b 0x2240de819d0375 0x6ee66880ad00fe 0x3c10780ad0721) (w 0x2a0422e43919226 0x2eec668471d8b76 0x2eb2396c83f0ff6 0x137469b473f8276)))) (q (q (q (w 0x1b7414542a5854a 0xa6e14d80488517 0x17415a86d7050d 0x141c19a89d90c52) (w 0xc1a02ec3e102ea 0x31471985ab1182 0x14340f2887b0b76 0xad600684d50c7a)) (q (w 0xc1e0ff8a6b1225 0x5cc28686a90569 0x7fc183820f195a 0x2b442e084d50c7a) (w 0x4d427a42b5801a 0x334435a80e6860f 0x13d6048833583fe 0x1bf22d5c40d0cad))) (q (q (w 0x163c6cf453d8a7a 0x7fc0ba80c71636 0x191c1e946a9801a 0xc2c2d246b59a2a) (w 0xc2e1a583470576 0xe5a2d2c0290841 0xcd236bc73b0d4e 0x1ce425546dd80c2)) (q (w 0x1bf636686d31432 0x38240c286dd1015 0x12d43038cf88e93 0x35cc2d247598ade) (w 0x169650c8929063e 0x1eb43f68c2516b9 0x1b3c021475d8f22 0xe2c17e873502ae))))) (q (q (q (q (w 0x22c2021ca9707da 0x55e4ee89b31322 0xe2e25f84f51015 0x1d7e0ed83351015) (w 0x11643ac86c90085 0x393c25f8c428087 0x3da364c9391016 0x20c207bc00f0b5a)) (q (w 0x1d223acc9491362 0x1d32386ce410e1a 0x16dc23286650e4a 0x10f42e8896d0b4e) (w 0x134c2068499096a 0x1a4434d8c0f0eb6 0x1c3408080fd021e 0x23a417c826f15a2))) (q (q (w 0x155c491897909e6 0x7dc42a89490a96 0x156c3ac893912ea 0x12642dc44d38aa6) (w 0x40436285770082 0x1d242a48b1518b2 0x1d543a886d50f16 0x12fc607840d08ce)) (q (w 0x6dc0ff880b1c9e 0x141c21c85bb03ca 0x2b442c883e102ea 0x248c4bc859709e6) (w 0x7dc0bc898109aa 0x155c269832f1272 0x1d644a488550a96 0x6de2a9855b1302)))) (q (q (q (w 0x68c50389fb0fe5 0x1354288885d0896 0x17740db41a3801a 0x154c4a489810346) (w 0x3a320dbc55b10aa 0x13cc418844b9876 0x43c45b44d389aa 0xefc6d08d7b133e)) (q (w 0x83a2bbc1f70736 0x2f740db45b78ec6 0x6de0b3859707ca 0x341db830b1aa9) (w 0x342c8805c8617 0x95c11a882e80bb 0xee43c887ad0fbe 0x9a4409828b077a))) (q (q (w 0x99c4b685d512ea 0x13541cd805d11d2 0x5e41b281f700f2 0x1764bc892307ca) (w 0x83c5908bad12d9 0x4043628041147a 0x39dc589818501fa 0x248c27986ef0d9e)) (q (w 0xbb451a425780f2 0x305c1f88acf1cce 0x1d8c12b87350f12 0x1744c0857711d2) (w 0x248c4bc839b03ee 0xdfa02ec4d31272 0x1d5c47486450ec6 0x68c226898112ea)))))) (q (q (q (q (q (w 0x1444659896d17ae 0x252442a805d0bc2 0x219202ec00d0736 0x12aa0d1c23d1986) (w 0x286439c8969122a 0x12d436686d3047a 0x1e46fd81851bce 0x1f946f8426783ee)) (q (w 0x19442d38b3f0482 0x2414499893b1262 0x162407e8e3304ce 0x2c3c2b285910b1e) (w 0xe6c20387470a26 0x293a133c00d0bb2 0x155c2a582670aa6 0x45c3d6804a8517))) (q (q (w 0x41c58981010d8a 0xdfe2d38d0d1bce 0xa2c2bb84e9047a 0x2514484892b00f2) (w 0xe6c279826708f6 0x156c2ab854b00ba 0x179c0fb81b70aa6 0x156c2ab854b00ba)) (q (w 0x20aa133c1b70aa6 0x2132145c84f0262 0x364a226c8290262 0x68c22684ab8b1e) (w 0x2c3c20680fd0516 0x17641cd84070e8e 0x1d0c527444d801a 0x113423d80ed18b6)))) (q (q (q (w 0x155c2a5805d04ce 0x1760db85530ab6 0x6de5b581d3041d 0x5a428e83630241) (w 0x1a04255895a8243 0x1136340895c84cf 0x103407e82670346 0x17642038747161e)) (q (w 0x59c43b800d0736 0x1ee2269c05d04cf 0x174645485b995fe 0x209c4978adf0521) (w 0x16e62dc85588523 0xb7a148c5e70521 0x4631b85d90022 0xe5c122c4170489))) (q (q (w 0xa440b342df8e72 0x199662583ec8523 0xa4602e829109a5 0xefc545871b0a99) (w 0x9a4555891112be 0x13cc0fe812111be 0x1482090c5d912ba 0x14741bb81fd02c6)) (q (w 0x15742a782910242 0x48634084d300ba 0x1a9c66984e31c81 0x3da0b1c7ed0fca) (w 0x1024256842b084a 0x32ac42f88ab0282 0x13543a38513161e 0x2b3207bc6370bb2))))) (q (q (q (q (w 0x17409082670d02 0x50673988e88243 0x1744b1897f1291 0x117451742678242) (w 0x33641d886a9050e 0x80c2c08175172a 0x226440588e90baa 0x24e456f85d112da)) (q (w 0x1744b18203185e 0xe6c133883112f2 0xa4609083e506ca 0x1ae4053807f041d) (w 0x34354888b063a 0x169c0b1854c863b 0x15742a78899077e 0x160418e41638ca2))) (q (q (w 0x25cc16f431d8406 0x1b4c50c89a31a96 0x7cc4548de70d9a 0xe6c089880b1c9e) (w 0x58c47442df9272 0x25e42798975063a 0x80c61782df1246 0x1944148805d12c6)) (q (w 0x1774090883104ce 0x4844b18b930522 0x146459d416380ba 0x58c148c21504cf) (w 0x58e090805d12c6 0x157c08281411291 0x21544bc805d12c6 0x58c0ae812102c6)))) (q (q (q (w 0x1744b18b930242 0x16044b141418242 0x168a16fc12100ba 0x2ccc474810503d2) (w 0x50428c897905be 0x157c4a4805d12c6 0x2e4c090816310aa 0x17602e812112c6)) (q (w 0x1cb425f81f518c1 0x206c50f81b511e2 0x14c26a856511ee 0x3f42f686830c6e) (w 0x2c3c65580f7187a 0x14e02e8a5709aa 0x6b407b89c3127d 0x154c47b405380a6))) (q (q (w 0x174029868301ef 0x48607b88f280a7 0x1a9c3cc89a30091 0x1e1c08781010dea) (w 0x31643e58c370f22 0x1a0c0904049897e 0x17402985130283 0x101c02e814080a7)) (q (w 0x27fa029c00d00a6 0x1c6c4b0414184d2 0x6bc18d8a0511ce 0x19444da826905f2) (w 0xe8450241638d7e 0x26220dacca9035e 0x110c48e42df8742 0x7d4364431d887a))))))) (q (q (q (q (q (w 0x2c641ea81e086ef 0x34100816d033a 0x1c4c3698a5e8813 0x9bc4da8e89036a) (w 0x178449c85d712ea 0x25e449184750ca2 0xe84613442b85f2 0x33d2221ce491342)) (q (w 0x28644d1899d132a 0x15140c186cd0d96 0x132450984430202 0x83a22ec2f90ca2) (w 0x24e42888cb313d6 0x23a4215896d08ba 0x1c0c10087a10812 0x24042b2859b0ade))) (q (q (w 0x155c491897900ba 0x21542a989490a96 0x26ec4b0442b8ab6 0x233422144ad896a) (w 0x3a240da87130da6 0x26d425684750eb6 0x6d617c865104de 0xfd47118bd70c61)) (q (w 0x28141db82bb0372 0x248c4bc8e9b131a 0x6e600684090402 0x1a9c4d182a51b95) (w 0x25e40dc87ed0fca 0x6e617c86511246 0x2f5c10781a11d7d 0x6e424c89130722)))) (q (q (q (w 0x17842d782010812 0x19442ea8975136a 0x2f0c2558dfe8373 0x6d40fa880b0372) (w 0x178449c85d512ea 0x14120dcc92312f2 0x144465984091416 0x11743ad4391801a)) (q (w 0x1514509818287eb 0x265474d81470df6 0x1a9c4d189b30d56 0x1e443c387850daa) (w 0x6d41fa84b50b3e 0x51e17c86510992 0x388c05280890d19 0x6f20dac00d0402))) (q (q (w 0x4a40ce8b190be6 0x3aaa221c00d0402 0x370c19a83cd1786 0x83c060807f0a2e) (w 0x202c0da8bd70886 0x13e449c814703ea 0x25e410081b912da 0x1e820a3c00d1246)) (q (w 0x393c6e441b98402 0x2e1a221c9391016 0x23a210bc3af042e 0x258c4a481470372) (w 0x155c02e89010856 0x154c2ad88550a96 0x115438e414792c6 0x191428383d1195a))))) (q (q (w 0xb7c5028e4511d2 0x1b2c50c899d035e 0x10474481850d9a 0x1cfc49c820f00f2) (w 0x248c23a84d50bc2 0x6e6204820112f2 0x1a9c3cc801d0535 0x1d543a6820f0dea)) (q (w 0x7946088ae100ae 0xf440ba87d90872 0xfd447482570a0e 0x1354491897900f2) (w 0x57847a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412152194057900466201),(1,123155570753623),(2,51177427936563469212387987540739776516),(3,1013420427614232709),(4,75264044950195159594098772),(6,163),(7,14631420108),(8,9187446923794593243177),(9,9261121309546776682536),(10,1031448024290336973),(11,77075441197039722376364072),(12,1035919733248090153),(13,3800484190580992712726),(15,22065479058404618975485957),(21,4828476134962264234462901205556925385846882309),(22,7527122850374470475918),(23,7379382258549992243241),(27,828753601908244520),(28,9187446939737511731252),(29,123709488275657),(33,6378166823907943624414256058441896166421926288005196404695060),(34,2150175604651270268315717607825425),(35,2576121065840441993762247119642665),(36,1182076985717155261794675454998975750147809288),(37,1612345298024325127),(38,108311694327940),(40,100609676443681),(41,1121519466947215413),(42,126455045546025),(43,835849682982521976070288158583211116277841410500697971169543118389273),(44,16644579424),(45,9076694405056833142919),(46,14428938293),(58,1121499673590276148),(61,9150598480989296730164),(63,79723788034088),(65,84121834545192),(66,7969898769482849132679),(68,79723788017704),(70,84121834528808),(72,84122371432488),(74,110510650499112),(75,110511187370024),(76,7379346223155702169641),(77,7379382251952721133609),(78,900803498022608937),(79,118761551192116),(81,14362550358),(83,779210706197192744),(84,117111746863237),(87,7859182271294428389428),(91,108313439240333),(92,1013427027905290373),(94,12953264180),(95,7859195782093310427188),(97,855784546259574919),(103,113260906021007),(105,8449437548705657290792),(106,11806281034482084618249),(107,103372308125991632708026390),(111,96725429056282854917644313),(112,7121303489051895242897),(118,116560514154520),(120,1270064574820999191),(121,32040076422539074198847517),(122,1031441426750152756),(123,123158187909184),(124,33551455035463848864268334),(127,69952712613984679026650989721618292761),(130,38387305775272318627741725),(131,18135842833758628912242693),(132,534847527736942039470343110802),(134,140204377366732),(138,455608181404255965173260918805),(139,4828284216538635942648966024136528921958227986),(140,15717068780756244143063044),(143,548888),(144,123159530963008),(145,118761685901447),(147,86321663205428),(149,117107988783156),(150,7969700589106730508421),(151,86321931657268),(153,6936804518167793008680),(155,117108257234996),(156,86321663090740),(158,103915459944500),(159,117107988668468),(160,51344007465686460214930986561232511001),(161,13208332681420103868489),(163,74961665925795773141024793),(171,8458787381582317729345535205687316),(172,10268893316),(174,1116978479695929377),(175,7261734054629727131314445970366503),(177,28135322760236827222530643581542421561471674818580),(178,30226798351064124178899015),(179,2039848),(190,49183464248426962298819205536252354581),(195,7859002109165579575348),(196,959382182840967301),(197,51513264173823492832552645276297535510),(205,38091568484944134254295981725026645924534653435920),(209,31133566403657354145243156),(210,8080543201829485658269),(211,15100739608),(213,549711270910478341008260219022),(215,169328750534676),(216,262472305868950137101928120336),(217,1540278906820091926),(218,7859182256449746149416),(219,55616380669045303128768657),(220,1520406954963668359224601255326868885782703158678109028377),(221,61963351920499847349051432),(225,1004406081533935756),(227,250085952861235343942901571609),(228,631424986422453832832372605068),(229,1000349247404609903721594560550),(230,983027757818548724374880436228),(231,7047503000858461921428),(232,1130498624762978356),(233,6789108968389319204997),(235,38386604889082705694171191),(237,1117003217700716560),(241,8191210156571835474065),(243,46691283542408124866755894926242947092),(246,139649050722388),(248,110513871790215),(253,255037713018322819097787834388),(263,9798992004),(267,869289846375661713),(268,1013396237553074312),(270,31133455732201210788618281),(272,255039829302720546188015509512),(273,828762948495523990),(274,1121500773101920308),(275,95118829191208),(276,7010483408622471749767),(277,923348435066822791),(278,945856537599049875),(279,1148536114761842854),(280,689131016531509288),(283,29318849405068864626163717),(284,10920927390935567114248),(288,549494686453506093),(289,51177428023221085793878941840464576518),(290,517249470475213616668678894807685083234341),(291,732948758531360015135107252228),(292,136901614051380),(293,125905692565544),(294,90718635196456),(295,490947338857463852),(296,828760198978109492),(297,125905692565556),(300,38387195256937462955843609),(301,1026915284113858601),(302,1026915284114505769),(303,89464311009554755215458329),(307,123709487841433),(311,31132533327436932286980103),(312,828757449729155124),(313,93702598165064096694992915),(314,2150158273491089243907087965470759),(315,100617059360808),(316,21103705478206154725143263955883868206),(317,100616522227752),(318,127005875298344),(321,1040435979809603719),(322,9076653869361651695668),(323,1035923583015108649),(324,9150449853405432553513),(325,8486461622547485261848),(326,16711753768),(328,123709487816857),(334,9076622327119615172648),(335,16644579413),(336,9150449853405433364521),(337,4685932397622037225513),(338,940864656323144630477227778101),(339,17614096561584327188257083269163991089),(340,846777896961998900),(341,38085074311363111413989420),(343,1013396237553041541),(345,93097618525725993520513029),(346,5172581492572484710212749510189108),(347,8043753310768690602117),(348,102266259734690),(351,12013690932),(360,14094924830806597050415),(361,2157993202102520403308269294639156583245465056407657324550),(365,17114595424),(366,210015244501039),(367,1387137825308483604),(369,122056328028307),(378,32038895664264827462058000),(384,959367336950964276),(385,19184919452284423765732367536347693461026026544252730653130777),(386,12282388532),(387,959350843269857414),(388,144296839352532795393407993016485148786696),(389,67131003715517998240429095559614685224),(391,118210050556051),(392,5071211535724414080147698201575477),(393,41210449345230767934855319467030880309),(394,1876008),(398,17614360255191490793514664174337335317),(400,2398315440155648008200),(401,240186664672854735527751106568),(402,8449478081654073696308),(403,136901614297140),(404,6004048859929685133500027351932936),(405,846774597487591476),(406,846777896022474804),(408,2576128489249363482858006436454425),(409,123159665344598),(410,119857304707208),(412,136902083346496),(415,3800421137435886804999),(417,68008866462291280396353588),(418,57732997112666570104045608),(419,855785096552431766),(423,2892057),(425,106115288719412),(426,101717106917416),(427,101717107744820),(428,106115287646248),(429,106115288719400),(431,101717107744808),(432,136901614297128),(434,9150449853403419287593),(435,1148536116775272598),(436,16644735073),(437,101715093651496),(438,136901613223976),(439,864795044787617845),(440,101715093749800),(441,14094753694018206924847),(442,29319919505397767626555414),(443,5030569960305186219337291279835153),(444,1121499673590530100),(445,9408668240538688847912),(446,9076626847211917049908),(447,52250093308683648614436577326526231559695112621675022862749212680),(448,314467903544872230031234244633),(449,126035017979635242799349786),(450,8301994201055870820505),(451,58034785742125818446970933),(452,4685968426419056189462),(453,614084151735684356859524358184),(454,614086268573515963798251610257),(456,67103316047940848805191830),(459,96725429056282854917668884),(462,1842030526073380910),(466,869298643609600052),(467,869298643609600157),(468,851275997957562420),(469,1121496923536261172),(470,106115556941876),(472,5030594710340632617528804766785671),(473,140200014716980),(474,75263602088707107264299143),(484,876646),(485,1013431975439179804),(486,106115691282594),(487,74356059178275094828253334),(489,4021840609816753848364),(490,869299744127860893),(491,609128765908023778923515134096),(492,1148522920622260386),(493,140200551743650),(499,255046176679795873351960272937),(506,1416241616613598104186536539509344829717086233),(507,160950945486661509220533534742),(509,41210449367516711768229467078165430325),(511,1540300898059345987),(512,7748194933777994114737284500135990),(514,8301994184012500967557),(515,1121518367436087458),(516,8191322759757867229331),(517,21103746043025966528323441607641153565),(525,17614360282429496646496306924706144276),(527,11953868503918762827785),(528,262473514794756239832910438404),(529,11953940565911115702276),(531,1031437028099858577),(532,8301998716202987495557),(534,68009087940328049276493959),(537,1031444175261311109),(539,1026932878649892996),(545,614078711089628541882651115545),(547,31133049957863237821300743),(548,14508622639543973983731720),(549,7859258817643947933720),(550,136904633532512),(551,1022632168001088806074351689766),(552,1040442027123286151),(553,8523409190731657134287),(556,7181353014),(557,1035945575865450695),(559,855785096552194183),(561,31133566489222998286213145),(566,1477234009259450376),(570,15053020595190753755202),(571,1121500773102043188),(572,846764701413171252),(573,14227914836),(574,180758892994059742028555821076),(575,4686022490508392587311),(577,4685896380920115945494),(578,968391031631618181),(579,117112150016204),(582,19732647277627339952648167053411237651606610903065),(584,77074998466174753556201524),(590,8449581681490282053765),(592,40878142403239150834437712644406395012),(593,4503222349781740105710178051063848),(597,1031446924644491461),(598,314473646016451016044577366048),(600,828760199582089268),(606,38387896273750158727315488),(608,55616491349508641578876944),(609,262472305868950137102397882384),(613,886396201694690895436865437737),(614,255944746921214765512029718413402192626781014425149465),(616,10920936384940078211079),(619,140202968072382),(621,9076811514592278274183),(622,32946918338680239438708780),(623,115465033918152339079282710),(626,1720444883556638767),(628,1416241616946107974272941368923221269374378009),(630,1130522268021588116),(634,981871040698392616),(636,1646632),(638,18135842811234582790307848),(641,65289853477475222266454159),(643,999917328870719671),(644,4685896380920317272089),(645,1112490274037334068),(650,1013423728363749521),(653,7859020123015071555636),(661,119303454654488),(666,58035486826498555875852340),(670,14500127188533453094978),(673,20937430271891785886033951411335774216),(674,14647043593583743614985),(675,5152286701149666038394332898271368),(676,10330613570575056158737),(678,7748194937404992988558750296588350),(682,77078171616918100075774004),(684,10330469437794794242065),(698,262472306053458114634320543810),(699,2576128492271345972486854091907097),(703,1148541614467752086),(707,9076626847213594787892),(709,1117010918040322100),(710,972894629849505844),(720,14499618276828563226690),(722,4649849668572748553456938068550513805675044884),(724,1116972981668618280),(725,112711552966725),(726,15436906723),(728,15503982688),(729,869298094457782324),(730,1130504672546816052),(731,959367336481046660),(732,2398346968101550194705),(733,126457260597391),(735,4685896367176019271718),(736,118208037281844),(737,21103644583930785762257762267817222168),(742,520010942184133841243005992726611813154860),(745,123158792011872),(750,1892392),(753,959370087005102132),(756,262470492258846274375459053572),(757,3579060206902842753032),(759,1117019166727536681),(760,65289853441461269392728214),(761,58337644395335181254402189),(764,105565801275548),(765,1441255788969967664),(766,269902968640612919904559448092),(770,1639370194458083372),(773,1648378493358686254),(774,1648386740299874350),(776,124834577955048838641868832),(781,2398355975300804935697),(782,1878060422603907092),(783,16644276321),(786,1116998816970301527),(787,564565040962561218605871243316),(789,124808865546388),(792,549702807765550169408197017732),(793,15385071002865149583433),(794,64382089098034530724585524),(803,11363649245956354228265),(804,3984951619221312651300),(805,11437445226701668032534),(806,8449437548707335872564),(807,115461676867485035196833886),(809,25692699239116721896062996),(810,8458527406012896049263390790877204),(811,112713096601757),(812,15385156547615750807578),(813,8449437545957482864692),(814,689131016530862120),(815,8449622215536330580174),(817,968374534258720808),(818,41408107677786795868889108),(823,123159664861280),(825,38387490413872932180148268),(826,77076548127799228436258961),(827,1148555360443424943),(829,16643694656),(834,3911092594130207391760),(837,940871305784118908812641288236),(839,14499438108649850052614),(840,1787965337157812228),(841,15237433991081509568534),(842,8301940143016330559528),(843,1823994134176776196),(844,84633957858827069777190932),(845,1842008532686258180),(846,269902968788186869195566759985),(847,314467903397401870129397424169),(848,31133308234815862091358230),(849,3449175),(850,123159664394264),(851,3547445),(853,15237582629110666403887),(854,3318029),(856,959351393092788276),(857,8043501078399675408517),(858,6247252051825083146680399672229929),(859,3481873),(860,95118293082248),(861,3252501),(862,1491011),(863,1387138925357015081),(865,17614096554156082120619024945135108102),(867,1337624621243465764),(868,5030569960305186219337291279892505),(871,3449113),(873,3514649),(874,3547417),(875,15975173130948329078804),(876,3350811),(877,25388807397082652425232390),(878,119857304707081),(879,6936777500419930759220),(880,3350821),(881,8449410521610939695156),(882,3252519),(883,1616836251590639624),(884,1216014784571498502),(887,3449129),(888,3481897),(890,3547433),(891,905303799182205060),(892,14352044320389790793794),(893,1783483730447679532),(894,382494994515688989014953727337641728540692),(895,1819512527466643500),(896,1842030525603495980),(898,12986944724889436946449),(900,14942340130748496445506),(902,41210489823361225754312269371187339284),(903,118211795427380),(906,12618036865012607426579),(907,9187437916044307701812),(911,136904633729126),(912,3547447),(913,65288783381669163299807284),(914,1878068121400131634),(916,19647332181198188725927944),(917,1441187617906565137),(919,10920963413135516311560),(925,3547457),(926,3252549),(927,1031442526463303813),(928,9076798001593969074199),(929,38387195238928562138816553),(935,3449161),(936,3481929),(937,4685968447312595968073),(939,38387195256940211869229097),(941,14610298737421724516418),(942,15938558893469087686688),(943,9150566955790159380496),(945,117110270566547),(946,8523265061247782141992),(947,12581143367518601535526),(948,255041945365640247503338283028),(951,1535786850923749396),(952,2810153),(954,3137879),(956,188574767759422),(960,32040076422539074668707906),(966,3514721),(967,963850593599782998),(972,3416421),(973,3449189),(975,1148518522240155798),(977,38387896273771049649627177),(979,3449191),(980,3481959),(985,262461726476630302804435681284),(988,11806208974137992618001),(993,8376949635118194771701115086454846),(994,123709958062225),(995,65288783381669163500634128),(996,1040432681274671254),(997,29319919473846178935898120),(998,6936898554770341732061924385153049),(999,136349710737540),(1000,1000352270494106844473350889489),(1002,4501460453284643151904),(1005,481940689828356137),(1006,1117010368284860511),(1008,3137845),(1009,51177427936563469212387987541813526534),(1017,136354073264332),(1018,7859209280796557885492),(1019,103374594950229797806350343),(1023,959382182505259060),(1032,8301958157414907936913),(1034,1112492474402897972),(1035,7785350241959946649652),(1038,1837528577726857282),(1039,1116993323170717828),(1050,1121512867729973332),(1051,1724914395572043824),(1053,972894631594532916),(1054,100066027905078),(1057,16644841536),(1059,116558702321692),(1067,16644833365),(1069,1031424930250530868),(1070,9408956488511255027847),(1076,1013394038529835144),(1077,77078282130749906077515828),(1078,9408623198495906701364),(1079,1265563178176782358),(1080,28412966877236173258014740),(1082,38387896273771049448300582),(1083,136903425523796),(1088,1720444884026662999),(1090,693320777726945260084127801352),(1092,15237582622516415488022),(1093,67103315912816914985099409),(1094,262466865185996300688509943812),(1095,15302664292),(1096,5679282685921314877181950060199942),(1098,1540282755445891091),(1099,628933990896997336276363714585),(1103,846777895552704564),(1104,8376949633909195151592244694401028),(1105,1112492474402766900),(1107,14610298741271156154434),(1112,12544240880419607224340),(1113,6936696433976565342260),(1114,1121513419297726516),(1116,31133566345106709893292054),(1117,959370087072161844),(1118,17114792000),(1119,2576140869556192473976843096408108),(1121,1126023616599310493),(1122,932349587209011350),(1123,15385134050510213914643),(1124,1013427027905683604),(1125,9076757451601916141620),(1127,959372835784204340),(1128,32038895686787773938122796),(1130,11806353092076257116189),(1131,1013427027636887685),(1143,12618036865013211799574),(1146,9408956471466475569206),(1151,11363685274753373151252),(1155,17114792032),(1157,19647258416744840498020384),(1159,950360687451996212),(1163,38385793119740276307787798),(1166,2150158270771006118239077379776518),(1167,8449568153646620778548),(1168,32039670540121858879045636),(1170,136349240836228),(1172,15384967400829514850324),(1179,34894767854671321805733466409742792947035095285804),(1184,125358553464929),(1187,169328750534692),(1196,8539907198078586317027548869140505),(1200,14093884496543895789647),(1205,12101960372664676982809),(1209,126034243319974085320417305),(1213,10330568516986596392967),(1215,123709488275613),(1217,12618036868861838114889),(1219,54504352029560554816280067365386133512),(1221,3800421132487614603289),(1222,210015244501054),(1223,1540282755446382614),(1225,28412966809682178847457288),(1226,14020912671778255814701),(1227,3383639),(1228,2810185),(1229,31133308234815862963617800),(1230,3383607),(1231,38386973864488879211847705),(1233,3416445),(1234,255041945365640239257001074710),(1235,3468379716618840866835),(1236,12618144960200965808201),(1237,9150274186628532019249),(1238,232759023736076107084845989908),(1239,138003206545556),(1240,140202162692249),(1241,3383679),(1242,4686022490505305563183),(1243,11363568183911840456729),(1246,8302007711856162185352),(1247,7969862735735947444360),(1249,14228357217),(1250,119307279958088),(1251,119302649348120),(1252,119307280056392),(1253,2150190453584585897409895756611588),(1255,136354543165644),(1257,8302007694811517321352),(1258,255045269985471699175778598934),(1259,314467902954580923272155963421),(1261,1148519072331612310),(1262,3416405),(1263,14130701413051953504329),(1264,2892097),(1265,120411020501140),(1266,123159664312405),(1268,972894631594926281),(1270,1008892088639037473),(1271,3137857),(1274,7010469897823791005838),(1275,1012719580152844824450391343129),(1276,11363433067675876794373),(1280,1116976830227316788),(1282,262470492037476332793191841836),(1284,3468379716619109343251),(1287,87970662154375),(1288,1724930340168548422),(1289,14647012062339038109700),(1291,123709554950239),(1292,3416373),(1293,114861382642569566633762860),(1296,4685936919365754150934),(1298,1720444883154198590),(1299,8301994186211859808392),(1300,3383655),(1301,255046176163273525740431646761),(1302,8052809885368284702762095335383058),(1304,7010483406423381401742),(1305,15053020592441974685762),(1311,1715904446934171668),(1312,7859258839083149697076),(1314,109961632555080),(1315,136903559987286),(1316,7969898747490334834833),(1317,136903559659584),(1318,85772108308504),(1320,1121498015665127448),(1322,12986944728737325260817),(1323,136903425425472),(1324,93092785694959711948185629),(1325,65289410679057909577621637),(1326,923334141617086609),(1329,1117003219043762321),(1330,29319919473868721944264712),(1331,38387896201690914952200230),(1332,1072075116632156291904443719688),(1334,140202632265907),(1335,1387141674270367780),(1337,16710983776),(1339,12618144956902162448454),(1340,16710942784),(1341,983023526799527498958405967942),(1342,215419702752330945951726510088),(1343,116558433886232),(1345,3514711),(1346,4259615214474626482376950595803867541219426348),(1348,9076622327119615262772),(1350,40877614983828106289944744062851145801),(1351,1531278304836354068),(1352,1860038328989663302),(1354,31133049917338539434254358),(1356,1148555905367113890),(1357,4501491978483175751712),(1358,4685959419219667189792),(1359,122105418783589787157012497),(1360,3514697),(1361,3568500369119495685656052648375407914512433158),(1363,3657466508899893954608362630820915448084185104),(1364,1108005919353659542),(1366,549700692219197857197966205078),(1367,10330613552982870114321),(1368,99135717629532080812924953),(1369,945824577910268267328631742508),(1370,1261090910939324436),(1371,2941239),(1372,119687567288493311217205314),(1373,16710893632),(1374,136904499298368),(1375,136901411995702),(1377,139654687866944),(1378,136902083592256),(1379,314470019017586194080850157604),(1380,118761551454356),(1381,1878060425019949116),(1383,1000352270494106844472881258528),(1384,140202431127709),(1385,89464606292576719482421256),(1392,24181209932196912868540424),(1393,846771848708595857),(1395,2398355975300804952081),(1398,2150098845719447346883892655210500),(1399,314465182133603519358027825172),(1400,8523395679932774629508),(1401,24181209932196912868524040),(1402,1265558230038773780),(1403,2398355982999265476630),(1405,140204511576247),(1406,71947041400347215783554279340918439961),(1407,2629913),(1410,3579060206902842753046),(1414,15237402456538739040278),(1416,19647258394216945212899336),(1417,10330505466592283009046),(1418,10330415389651463372805),(1419,93091974060738466999083037),(1420,959370085461631123),(1421,779210707002597518),(1422,136901412503606),(1423,84122371457159),(1426,9224480046622218576019),(1427,7748434238013413949587),(1428,13134536697925339521029),(1430,26296424243129542303227924),(1431,986391683225854100),(1432,1121512867729408024),(1434,139652204839009),(1435,11806353092076122742801),(1439,126038486647587183983501353),(1440,139654687866976),(1446,96218006036616),(1448,210015244632158),(1450,239478005721006349672821270983615739864671376789094404),(1451,9076811514592278274246),(1452,1117010917370028164),(1453,1603336999258398793),(1454,108211847827261846859669536),(1456,32644723813290777401393160),(1457,69219341984059482428383380),(1459,15237474527328594370598),(1461,828746454008995975),(1464,104465350049937),(1466,9076811516241478590614),(1468,16644276309),(1471,12101501001654058950673),(1472,255041945254959779763485745174),(1473,67102135271651103778979985),(1478,108202661326193491427246103),(1480,314473646274561299195126587417),(1481,16644841598),(1483,136902620217416),(1485,13208332683068834390054),(1486,122059683840145),(1487,138003005079700),(1488,954848893111279751),(1489,1013431976244879520),(1490,9187451426842921345172),(1491,210015244632126),(1492,1035913683047817277),(1493,138004078821540),(1496,7564011834922329342097),(1497,172881056634390044761089434252482674163720),(1498,1396163717401862163),(1500,108313439338637),(1502,311992930013231856496197337154),(1505,136354408882380),(1506,96218006036620),(1507,99135643833552435346219033),(1508,11437373169107428777991),(1509,905311496568971397),(1514,1616826354777866278),(1515,136353871487108),(1518,136354475802751),(1519,1333088032240345093),(1520,16711139424),(1523,869295895434543239),(1524,2576128491667288936085707345477676),(1525,3456759802610970293228846808983953707041439748),(1526,16710983744),(1527,12654930343813439741990),(1528,519972560299795235629690440237428496515116),(1529,38387896201692564689485856),(1530,14905446628855839596585),(1531,10330559509787811454981),(1532,13209409044479287631951),(1533,59485508650031222213458178638443257922),(1535,87970662170757),(1536,123159530176541),(1537,207993875794555024665588318212),(1538,968378385771675814),(1539,210015244607582),(1540,1720444882952659003),(1541,1603336999258464333),(1543,118211795779732),(1544,12101424440460527869977),(1545,38386973832963681350393873),(1546,10920927381589449711621),(1547,1441221704109482016),(1548,12101501009351378804744),(1550,108312969494662),(1551,3209972179399069605907),(1552,1265537886321950728),(1553,14508622630536774728974344),(1555,2576128490155799620174094440783916),(1556,255046176679795871702692831273),(1557,3468379739159299039239),(1559,123709488177312),(1560,113810192081036),(1563,240188780329932554224498057238),(1564,58488181990143065556479070402932736032),(1566,118761551274131),(1568,6004202366610951594332700040003592),(1571,1116979029519540358),(1572,117658213949526),(1574,15101132872),(1575,16644579454),(1576,1544748417559986184),(1578,1711434935858372661),(1579,720662261975376012),(1580,12986944728737324933137),(1583,38387195238940657437827097),(1585,8449590689239293116622),(1587,1000352269719158943043713048608),(1592,972878684850626695),(1593,8191340761509577040022),(1594,7969822190145161560199),(1595,7969961814928219381908),(1608,16643784768),(1609,1544791303614152742),(1610,136899398729752),(1612,31133566480230643780583444),(1613,1013428127953821748),(1614,1855527031841275912),(1615,1724922642647515144),(1616,32039670517597262464794668),(1618,2576128491667288976618103991812140),(1621,118761551708293),(1622,9076838537839242788999),(1623,16710893635),(1625,972894630990553221),(1627,8301967182757513920662),(1628,314465182133603519358027694100),(1629,7969952819276588228761),(1631,1031441426750275717),(1632,1603336997177827369),(1636,1400686560898859058),(1638,11806353092076256960529),(1639,1720444882952658999),(1640,923325895078453384),(1643,8302007711856162185364),(1646,1013431976445845649),(1647,96718751479049958212427805),(1648,2576128491667288976618104461697070),(1650,14093884482798926438455),(1653,255044968012293734397450125334),(1654,118761551200403),(1655,123709555335328),(1656,11437553318590417354774),(1657,1441187619047645216),(1661,10920927384338698674184),(1662,1121514519010713753),(1665,7563885732483294199953),(1666,108202661339699891323461673),(1667,7932955736241568268438),(1669,2576128491667288976621953020477446),(1672,38387195256937462955900969),(1675,614086269754220194849996669080),(1676,62266801009150399167463567),(1680,1540282755446136851),(1681,65289853400915678338400403),(1682,31133566520765789206003734),(1683,15089828501747556081668),(1685,124826276812127629019258942),(1686,97020982960991158001016894),(1687,314467902954585432369475788848),(1688,17613609726801040847736056702350442500),(1690,240182432915927719463038009369),(1692,262470492037476332793661726766),(1693,96717644530288697423372305),(1697,3136189716049103593478),(1700,15237474523479968129046),(1702,14942245541958624911366),(1705,12101519029247312207942),(1706,14905541226988472623148),(1709,1612356293946564646),(1710,124825391327875845084078121),(1711,14647106643980540108804),(1713,123625283051928447866822660),(1714,8296352310013454361379438493581316),(1715,14094852773211485651023),(1716,1711434935388610605),(1717,732949363068065805943653335046),(1718,14093884496544365289527),(1719,208920095055925),(1720,948327659004252305221149712408),(1721,11363649248705133256724),(1722,11363487112520941248532),(1724,1441187617638162449),(1725,4685765758938131988502),(1726,9408695262138332397718),(1727,65289115526649130328965268),(1728,1783483732259881026),(1734,855785096552431751),(1735,14905446628856175190060),(1736,1477232909882040388),(1738,1040432131183337622),(1739,7969822190145161560087),(1740,37728668508698045875757978046645218429909000896556),(1742,1603340847884836900),(1744,38385793119740276307656724),(1747,1603338098971279396),(1749,88520954478620),(1750,88520953921552),(1751,19647332235236435579535368),(1752,1013427027301343385),(1754,986376289861664908),(1755,105015642783906),(1758,1008906931979452512),(1759,262474421489161483201370275844),(1760,115465919361883271307444302),(1762,1540284404982276118),(1766,136351724003460),(1769,707144865620787336),(1770,3984960646211910934569),(1771,1116978479696093205),(1772,10330613552982870097937),(1773,10367642179909597126688),(1774,1010197459362780702218998349890),(1777,136354073247823),(1778,1117003218775326857),(1779,18135842811238431282331656),(1780,1892424),(1781,74961001721437225607209108),(1782,38386863053417298511839264),(1784,63473212966837899587181743815665393708),(1786,7969822202790015082632),(1788,10330568516987066195975),(1792,7084400999202511085715),(1793,38385793119740276307787796),(1794,9150274191577006022788),(1795,136901412257846),(1799,9150409305613543809165),(1803,10957820880733260390441),(1804,8194355942810861777645007618179094),(1805,1724912745834659862),(1809,7859159740101682143365),(1810,8191286718314249896081),(1811,1013427028241260745),(1814,14020966714974589665325),(1816,10920801290145732263953),(1817,1031444175731146949),(1818,188022797295683),(1819,38386973832963681350492182),(1820,10330505479785952755729),(1822,9224371949235441213587),(1823,68916298890444174563352718),(1824,1387144423049437204),(1825,1540300897656692758),(1827,11363649245956488470569),(1830,84628386433217748785111057),(1831,1117002668414541833),(1832,292766415063351318),(1834,255046176679795866753950859272),(1835,1031443076219510932),(1836,13134536697924534214661),(1837,26296350433634148407255060),(1840,8191250689517230932103),(1841,2150158270771006118245676664365097),(1842,918830541989707921),(1843,11806488200064071442464),(1844,11806208971389616332832),(1846,7859218287996550979732),(1847,12617996332615961337863),(1849,123709488275639),(1852,1126021967331893405),(1853,15053020599039044452418),(1854,136903559741526),(1855,1010191112170163810792387452994),(1856,25388807397082652290990086),(1857,8191322748762079862938),(1859,3657466508899914249398273591088798048700645442),(1860,15089733919008555704326),(1863,93696436884977388666396697),(1864,9371617095063800545304),(1865,38386973832963681350492185),(1867,12618036868861837647879),(1869,1720444882952609847),(1870,1720497661725384759),(1876,2576128491667288936085707815362606),(1878,15053020599039849775170),(1882,12544240881519320178708),(1883,108211847827263496127111200),(1884,262470492037431292398066303005),(1886,117108525670452),(1889,17047543934),(1890,112713096470661),(1893,1720444883154165807),(1895,4685909891719199383577),(1899,14942340134597592465474),(1901,14130777953351474946080),(1902,11843381705806361255968),(1904,240189082303119525102703788040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14446598bd70721 0x6e44b680571272 0x166c2b782010812 0x17448085650b32) (w 0x154c4a4854b0aae 0x32b202bc55b10aa 0xf0c69841b98c82 0x299c35f816313f2)) (q (w 0x19441348141136a 0x3984283414185f2 0x8040568a0e82c7 0x95c1bb880a84af) (w 0x23a41e881631786 0x1042ea89750282 0x80426a892312f2 0x1cfc5eb85e11272))) (q (q (w 0x10242558c0e8283 0x1cfc0a0820f0252 0x30dc3a08a648283 0xa6e03c83f5096a) (w 0x388c1d383d516e1 0x7d40e3880b04c2 0x9644ba86410536 0x80426a892312f2)) (q (w 0x71e006814112da 0x68425784850fe5 0x5d42838e8303ca 0x13540e388e907a2) (w 0x144465941c78402 0x58a0e3c1c71272 0x25d41c088e907a2 0x71c5eb820f0372)))) (q (q (q (w 0x5044b6820109aa 0x25242ad885500ae 0x24042ab854b0aa6 0x2f1404e416380ba) (w 0xe9c1d7825b007e 0x10c415b81c30a22 0x163c100813b0166 0x12209dc00d0b12)) (q (w 0x27a2024c07303ea 0x202c02489390a22 0x2f0c09d820f04ae 0x1354491897902c6) (w 0x51c02b814112da 0x154c4a4855b10aa 0x240441885570a96 0x15e029896300ba))) (q (q (w 0x18b45e184950621 0x10240de86230c52 0x1d8c0ce830f01f6 0x80402b812902da) (w 0x156c42a805d1202 0x258c2a9894909aa 0x1744808c4f00a6 0x15f432f405380a6)) (q (w 0x1d444c340578af2 0x1a1c02941298de2 0x14c340805d1202 0x215426a844a80a7) (w 0x258c2a9855b1292 0x4ee029817909e6 0x4ee09d805d1085 0x4ec341855b11ed))))) (q (q (q (q (w 0x33f4090414180ba 0x1a0c02e8141107e 0x4ec34080530276 0x17613d834c80a7) (w 0x4ee1ca83a10df5 0x341a0a0cc310fe5 0x16ec283862f00aa 0x51e00682b880ab)) (q (w 0x2a620b1c00d0799 0x341d4416d801a 0x70e00683a48373 0xf620e3c00d074d) (w 0x3431a425b801a 0xae600687f48537 0x21b2187c00d1b6d 0x345564311801a))) (q (q (w 0xe060068b8286ef 0x222a1c8c00d1cd9 0x3457843a5801a 0xea600683da874f) (w 0x101a1e6c00d1195 0x342f943d5801a 0x38600680e087b3 0x12421c2c00d0709)) (q (w 0x3419443db801a 0xfd600686308653 0x5a203c00d0945 0x342504017801a) (w 0x10262c083a4801b 0x1972215c05503c9 0x74c492444b824a 0x5d421541d396d6)))) (q (q (q (w 0x99416882988857 0xb461cc847c84cb 0x250a22ac83511b5 0x183c533445d8aa6) (w 0xa8c471421d843a 0xd0400c81e4890b 0xd060cf81468033 0x124663180150fe5)) (q (w 0x8ac24ac9cf0f89 0x263416e88d08457 0x395a250c5711366 0x7d42214015802a) (w 0x3a244d644a39016 0x12be6158b0508ea 0xc22264c1e702fd 0x2ae423a85451d12))) (q (q (w 0x1082269c54b0ad6 0x1dcc0c080230366 0x1dbc30e84e70d9a 0x153c2ae84c70226) (w 0x231c5f541b388c2 0x3a6c4ca82b30b8e 0x268c32882f90676 0x14f439342b396a2)) (q (w 0x6bc03083c7066a 0x30c1a043c78302 0x2ffc6e68925118a 0x36d2061c0c71636) (w 0xfe43f98dcd07b2 0x2ac41ad81bb036a 0x3f406184f1081a 0xacc4748763078e)))))) (q (q (q (q (q (w 0x26344b0880b076e 0x8042ab8c591d96 0x1a9c3a887850fd6 0x2a0c42a87210daa) (w 0x1dec3b98777132e 0x15b429c80d70ab6 0x24044bc89230b2e 0x255c4ba86511062)) (q (w 0x240402c893900a6 0xace480867f1302 0xd062a4834f18b1 0x155c26f8ecb0605) (w 0x265c4d98889035e 0x60436686cb1432 0x171421d85dd00f2 0x1e42ee43038ada))) (q (q (w 0x14043bd86d50302 0x24e44bc89230606 0x255c4c0856d1062 0x1dd4721430380a6) (w 0x3a243db84751b82 0xd3e21d84410d1e 0x13c4206859d08cd 0x177403c8b13069e)) (q (w 0x2284365874b0aae 0x15b418180fd021e 0x25e449189810ca2 0x255c2e288311272) (w 0xacc02985970a72 0x240402c89010cfe 0xacc14f89488567 0x71c1fc42b39202)))) (q (q (q (w 0x155c26641c78402 0x1b4450c89970ea2 0x2492181c6cd0d96 0x95e15b87f304ae) (w 0x77406281a5028d 0x30c12b81a1042e 0x21541058763034b 0x26042b6855b0946)) (q (w 0x24e44ba843f0cfe 0x53c47483d1028a 0x24044ab88310566 0x77602985970a72) (w 0x85e25f81f50f95 0x1d8c10083d10349 0x278c6f18dc0834b 0x1a3c4d98e570f6e))) (q (q (w 0x85c4b6878501fa 0x19442b6804918b2 0x255c4bc89231302 0x19fc418807900a6) (w 0x156c42a81a51016 0x14e40ee85c50eca 0x5340a289390b2e 0xacc0a788e907a2)) (q (w 0x240402989571062 0x2522024c90100b2 0x13e4024c0490cf6 0x69445c896c834b) (w 0x23a40a780490bc2 0x25d402989571062 0x85e2308de883bb 0x11d20eec04903ba))))) (q (q (q (q (w 0x264c5638d270c0e 0x1cc2ab854b1b7e 0x95e2b6823d03ea 0xe5417484a11409) (w 0x379c61186cb1bb6 0xace03981f51bb2 0x26cc250875d0801 0x272c14b86eb0dea)) (q (w 0xacc0878257072a 0x7d40398c1f0aae 0x1944120856d047a 0x298c40542578b4e) (w 0x19fc4c082570567 0x25b42ad88550ec6 0x20c44bc89230bc2 0x77419780491202))) (q (q (w 0x694029895712ea 0x164024821706d2 0x251c4e540499202 0x1bc0f38b14834b) (w 0x11d42578d271d12 0x15b42568c2b0aae 0x7761cd81f70ca2 0x9bc7448b051d59)) (q (w 0x2b4417c870d029e 0x7dc2a581dd1302 0x25e402989571272 0x1242a989491246) (w 0x25d42ad88551062 0x95e0fb84c883cf 0x10d40268dcd0025 0x1d8c1f08afb09da)))) (q (q (q (w 0x18419a8e4e8027 0x25b42b28012809b 0x95c2a1899301fa 0x10fc0fb89791246) (w 0x2b44026893912ae 0x14e42a989491302 0x156c42a804900a6 0x134a009c83112c6)) (q (w 0x255c4bc89230aae 0x20c402480531272 0xba62d4833484df 0x5340a4826f0946) (w 0x79c47487630026 0x152c0ee898115a2 0x156c42a85531292 0x1244b189791246))) (q (q (w 0x255c4ba843f1062 0x363a009c93900a6 0x23a40a78af71dae 0x14c4ab89791246) (w 0x79e024883103ee 0x3b82009c5dd0025 0x9ba1a7c07903ee 0x10fc1a7814d0292)) (q (w 0x124029895712c6 0x9be49c80131062 0x299425d891d0611 0x152c2f5826f1856) (w 0x25e44918975087e 0x1e40fb805312ae 0x258c41889390026 0xbb4588426f8092))))))) (q (q (q (q (q (q (w 0x7dc47481e7029e 0x159c024839b1062 0x79e02989570ad6 0x12344b685d504dd) (w 0x25e40fb85531292 0x4c4ab85390736 0x12402989631272 0x13b2009c9231062)) (q (w 0x17544b6426f886a 0xdcc06f8eb88613 0x26cc1cd85710ae6 0x6bc36987390d96) (w 0x37e3668a190216 0x4c4bc89231726 0x20c4029895710aa 0x15843ad435b8092))) (q (q (w 0x15145c985710ae6 0xd6c0bf81850292 0x4c49c89791246 0x5744ab88550216) (w 0xd6e024883100a6 0x23a40a78d7b1725 0x4c418805312ae 0xb0438043c78092)) (q (w 0x305c160c3f1103a 0x26cc39c866909ca 0x1b3436586d31346 0xb2c1b743d98ca2) (w 0x39e46da8b2f0cc2 0x11061ee8cb68803 0xaec6aa881d1535 0x10043f9844106ee)))) (q (q (q (w 0x252434b84750912 0x4040a2814d1a4e 0x60c58a80fd0226 0xf944bc8923030a) (w 0x4c101839b1062 0x1243288565078e 0x14c4ab85730ae2 0x305c1b982c0891b)) (q (w 0x268c4d987390cd2 0x123436686cb0da6 0x25e449186510ae6 0x1241cd805312ae) (w 0x2d346e683768583 0x393c246c2af0d72 0x19f44c082c100c2 0x80c2b28831078e))) (q (q (w 0x66a1e3c01306b6 0x28644d18101132a 0xe2438c8b2d05aa 0x53c74783bf122e) (w 0x66e328839b05f2 0x25243b1840105d1 0xf9441880fd0226 0xdcc38042d58092)) (q (w 0x1ce40d7881d0586 0x1b4c50c861d1366 0x60427e86cd0d96 0x101c68b42e98736) (w 0x514053c381014e 0x66c47482d505d2 0x25e449185710ae6 0x6b42b2805312ae))))) (q (q (q (q (w 0x202c009835b0406 0x12441883c703e6 0x18424688e88713 0x26042b883890336) (w 0xf1c0f9880b0cfa 0x14c4ab89790406 0x159400980491062 0x6121adc35b035a)) (q (w 0x21540ae810b01be 0x1244ab89791246 0x24e41ad807900a6 0x262c15143899062) (w 0x19442fe8668878f 0xe1c7078380880f 0x2a404d448d87ca 0xcd406380c10fe6))) (q (q (w 0x2524200848d1636 0x15941f280fd0226 0xb040f9880b0406 0x23a400980790712) (w 0x12449c835b078e 0x2a602989571062 0xcc0d08ec50fe5 0x864017809b037a)) (q (w 0xbe58d80ab018e 0xba40a283810762 0x202c1e388e90152 0xe2410182c103e6) (w 0x255c4bc89230ae6 0x1e42b2801300a6 0xd6c1b288311272 0x4c5c9804907ca)))) (q (q (q (w 0x2a62ee89748067 0x28644cb89b71306 0x42c0c286cd0d96 0x24e44ab885502ba) (w 0xcc024883100a6 0xe5c121824e8583 0x1b4c50c861d0e72 0x93e1cd81850d9a)) (q (w 0x36406e849f0dd1 0x1cdc4d986b716a2 0x1bfc3e882ef0e62 0x19445f983bb0782) (w 0xb540dd89ce81b3 0xe1c05080d91016 0x1a5c35786ff0576 0x3f408781010d1e))) (q (q (w 0x2fcc1e083bb049e 0xf944bc89231856 0xb04101839b1272 0x142447486510026) (w 0x255c02488310066 0x16a415740a180a6 0x29a06cc16b1b9a 0xb0c12240a78406)) (q (w 0x18744948973063e 0x3761cd8a191346 0x260c6b380f916a1 0x1ccc3b987e506e6) (w 0x6ec07e80dc8377 0x6f44a484c70a9e 0x3942d481d50ec6 0x273c24480ad19a2)))))) (q (q (q (q (q (w 0x7cc40580d9014e 0x194428488e90142 0x14c49c89571246 0xcc024839b1062) (w 0x2e4c00982c10406 0xeec57640a18026 0x2fcc168823b014f 0x42c1908a091856)) (q (w 0x25e4491885502ba 0xcc1cd88311272 0x194402989570142 0x11cc30540dd8092) (w 0x108c2b18b511562 0x1f5430189b30e9e 0x355454e87310e6a 0x1d143bf8bf5159e))) (q (q (w 0x1a3c74486970f6e 0x93c089810f0202 0x30ac5f983c10776 0x1952072c6510736) (w 0xc7c24982dd047a 0x286430e89b305be 0x6ee1cd86cd0d96 0xa1a017c203005d)) (q (w 0x1f241a389cf14ba 0xec4017830f0702 0x6ec0c042458406 0x60407e81bc8303) (w 0x2945e28147033e 0x5140b88dcd005e 0x3940f9880b048a 0x23a406e81ad0406)))) (q (q (q (w 0x255c4bc89230a12 0x165c41880531272 0x2841b280330026 0x4c5c9804907ca) (w 0x35a418a896c805f 0x1a5c6aa86d70fbe 0x5740858a0917e6 0xe6c4bc892310aa)) (q (w 0x1e403780670066 0x255c4188939005e 0x19e024865100a6 0x364037c57b0701) (w 0x23a403383350d72 0x12402989570a12 0x24e403c80610066 0x4c418802f1c9e))) (q (q (w 0x17a2009c0131726 0x1b40d1848f0abe 0x176c27c896d12ea 0x15cc06f81850bc2) (w 0x255c4bc89230ae2 0x574009846100a6 0x215408580490732 0x156c483402f9062)) (q (w 0x215401789810067 0x1b342d28d54805f 0x19e08981851b5e 0x194a050c39b0df9) (w 0x5fc69380210046 0x44c1cd80670142 0x157423a8709098e 0x10745d5896c8043))))) (q (q (q (q (w 0x7043298e3d058e 0x11bc0ce823b0cae 0x3a46188a63012a 0x349c47483810156) (w 0x44c1cd8145029e 0x168c2ae8475098e 0x252401081f31016 0x258c2b282031746)) (q (w 0xbc2b885730ada 0x14c4ab801308c2 0x124418892312f2 0xc3c6e681e08047) (w 0x1ae415781a111d2 0x202c0d6875f0336 0x11842b8802103e6 0x15cc01182e900c2))) (q (q (w 0x80c5d189490226 0x255c2b689630aca 0x1240298013005e 0x19e49189791062) (w 0x1b434880eb14c5 0x8c174806700ca 0x360401081f31016 0x80c5d189490226)) (q (w 0x15b42b8857312c6 0x20c44ab89791246 0x4c017856508c2 0x282010c04900a6) (w 0x1a4445340238aae 0x5340a482b300d6 0x1d8c011818502fe 0x25e44918e5b11d2)))) (q (q (q (w 0x15ac2b381f70736 0x20c402485531292 0x4c0298957005e 0x1ef430685ca80cf) (w 0xfc43848dbf05d6 0x1b4c51487390aae 0x169c0fb839b0d96 0x3766938eac812b)) (q (w 0x17744ba80950306 0x7dc4bc89230ebe 0x2604568856b0ace 0x17844b689570042) (w 0xbc02485531292 0x404087801300a6 0xfc204ac83100ce 0x1ce42ab89471cc6))) (q (q (w 0xe6c36686d31432 0x276c3148afa81bf 0x79c06f8183028a 0x248c04a8365047a) (w 0x7dc2b283e512f2 0x844c0856b0ace 0x1242f0896d12ae 0x256009883100a6)) (q (w 0x18c06fce891d59 0x1d7c03280de80c7 0x2b44033809500c6 0x159c2b585531292) (w 0x20c44ab89791246 0x26040298013005e 0x845c9402f8042 0x13e2010c02f12c6)))))))) (q (q (q (q (q (q (q (w 0x286436987331546 0x17844b682430e26 0x248c4c08cb90782 0x5240a6801312f2) (w 0x840ae810b135a 0x255c02488550732 0x258c33e883100a6 0x35a445f402f8c3e)) (q (w 0x1e343ef8b510c22 0x1c2c38986a71366 0xf041dd85570486 0x248c4c0899f0ca2) (w 0x26b40a6854b12f2 0x255c1cd802103ee 0x1242f0896d00a6 0x8a031c0131062))) (q (q (w 0x152c3e581850972 0xb4c1f8402383ee 0x286439c87911ae6 0xe6c36686d30daa) (w 0x36fc548406783ee 0x18645aa85570e62 0x5242a58319035e 0x7dc4d6814d00ce)) (q (w 0x3542cf40678736 0x1c4c50c878d0e66 0x1ac0338974812b 0x25e401180951ae6) (w 0x18c568875f1246 0x14c4ab81f7005e 0x17844b680210736 0x4c41885531292)))) (q (q (q (w 0x9f43cf40678092 0x25418c806705ee 0x25e4491875f0046 0x51472d88e90026) (w 0x154c4a4806315a2 0x840fb89ad005e 0x14c4ab80490736 0x16e415940239062)) (q (w 0x252447487630046 0x255c0fb85531cb6 0xbc009883100a6 0x23fa011c0490736) (w 0xbbc3998a9d1432 0x1a4434b86fb0fa2 0x1ba031c39b00d6 0x19e405875f0d72))) (q (q (w 0xa1c37d82bb0f91 0x1b41a383b10d22 0x202c5a6806706ca 0x534127806100c6) (w 0x248c4d689a7028a 0x255c00983e512f2 0x258c017820300a6 0xedc6d088e90046)) (q (w 0x20c465c83bb0782 0x260402480210736 0x76c06c806680c7 0x235c2db40679016) (w 0xb9c353824280d7 0x193c577896d0fda 0x38f41db82c71756 0x67432b81e10382))))) (q (q (q (q (w 0x3a45318c3108de 0x248c1c085a30156 0x6ec4bd839b12f2 0xf9403383650406) (w 0x23a403181f31016 0x8402989570a12 0x4c017802312c6 0x1be02489811062)) (q (w 0x25d432985ab0f91 0x109c4b6841b047a 0x2524263806f139e 0x25e449183b100d6) (w 0xd9440582030736 0x260428488e900ce 0x18c0f9805312ae 0x8c4b180211062))) (q (q (w 0x1241f28013005e 0x19c0b58a6280cf 0x4c017850911d2 0x2604010805312ae) (w 0x20c403181f31016 0x8c48340638092 0x13e4009402380c6 0x1a5c6ed8df880c7)) (q (w 0x18c3ea8d55140a 0x152c2ab83c10776 0x248c0fb8651133e 0x43c010804912f2) (w 0x8c2f0896d0202 0x255c4c080131062 0x273c5d1402180a6 0x844b188c90406)))) (q (q (q (w 0x252407e802f0026 0x8641880230226 0x19e3dc8aff155d 0x298a035c6dd14f9) (w 0x2b4403588e90ec6 0x18c11e8021005e 0x44c4a485e112da 0x14c4ab80130046)) (q (w 0x20c402481f70736 0x51417b88f48047 0x1cc033890b14fa 0x8f4011880b05e2) (w 0x25b41f2806306ca 0xe6c01080130bc2 0x20c40fb805312ae 0x4e01089070092))) (q (q (w 0x26fc0cc81350f9d 0x6d43e74021840e 0x1d6c3008a7a8047 0x19a44c68961184e) (w 0x2a0c4d187510fd6 0x10fc06b87730eee 0x15b449c89791246 0x2a4328805312ae)) (q (w 0x155c011880b097e 0x13844c089390a96 0x4c40c7816111d2 0x81c33f855b10aa) (w 0xebc05b40238026 0x136458c84ef037a 0xbe32e8091033a 0x215410381310046)))))) (q (q (q (q (q (w 0x8e1b480130ab6 0x1264a489c50041 0x8c23080970aa6 0x8e480801306e2) (w 0x25244e285f110a9 0x18e00985530ab6 0x1c2c33485570d69 0x155c07c406b8fa6)) (q (w 0x22246e28501094a 0xf141e1806b132e 0x1be17c86510906 0x18944918095989e) (w 0xd7447482f9152a 0x14c4ab89390026 0x35602987dc816f 0x23a4037c6a100dd))) (q (q (w 0x2524098818f02c2 0x26042ad855310aa 0x255c49c80131246 0x4c103867f00a6) (w 0x327206bc0b701aa 0xa044ba843f16ce 0x98440584bf038e 0xf443b1834703a6)) (q (w 0x1bc474816101b3 0x154c42a89490262 0x4c49189810ab6 0x2dc06a80d700c2) (w 0x19fc49c805312ae 0x391c2f0896c80df 0x23a432587191432 0x25d4037801306ba)))) (q (q (q (w 0x23a42e28094816f 0x255c491835d016e 0x25606a801300a6 0x12404787cf00c5) (w 0x25423080130aa6 0x348c492404980de 0x84042808f0f9e 0x1240114021840e)) (q (w 0x19740c740239202 0x4c4017818e8093 0x154c2ad894910aa 0xdc4017c013040e) (w 0x240401181450026 0x10fc134821c80df 0x357464e408585f2 0x23e25f8077087e))) (q (q (w 0x1c943de87e51b81 0x10ec27b81650e12 0x1c2c4d98dc0812b 0x2543848e470f7a) (w 0x25d204ac2f90876 0x18046cc40b78baa 0x1d443ef8e9b0cd2 0x1c4435389b30d56)) (q (w 0x2dc4b68e470e16 0x23a44bc8923012a 0x14c4ab856d1272 0x1aa04ac9810ca2) (w 0x357404289b50786 0x216328856d05f2 0x2142a585570129 0xd7447489391302))))) (q (q (q (q (w 0x19fc02989570026 0x356480802300de 0x1d5c06bc21712e9 0xd7447485e112da) (w 0x240406a8c4f0026 0x284433640d580de 0x214197809481bf 0x24e44c085570a96)) (q (w 0x21633f805312ae 0x36204ac43f14c9 0x84c098818f00c2 0x154c2ad894910aa) (w 0x21447489810ada 0x1bc06a89391202 0x255c0098023028a 0x1be480867f00a6))) (q (q (w 0x8c0a280631201 0x8e037846101aa 0x1fcc05987cf07e9 0x309c24c85951bd6) (w 0x26044bc8923076e 0x9c2334063838a 0x8ec18d843b096a 0x1a9c3a78a0500e2)) (q (w 0x1fb43f382630f66 0x120c4c68a6702a2 0x248c2a5855700c6 0x194417c856d12f2) (w 0x4c459783a1072a 0xe3c00983a310aa 0x165c49c85531292 0x18e02989571302)))) (q (q (q (w 0x18a037c16307e9 0xd744748063840e 0x8c480801306e2 0x4c40e7802e810b) (w 0xfe44a483a310aa 0xe3c4808013040e 0xbe2a980850046 0x8c48080630025)) (q (w 0xf441fc402f805e 0xe8c42a80638426 0x4c042802f11d2 0x19fc011838f1202) (w 0x21627c802f9202 0x35c2658ab70c95 0x6741f988c481ab 0x3540a281911bca))) (q (q (w 0x844b68b2f0fe6 0x149c2f081311976 0x24041b480130426 0xe8c42a802f071e) (w 0x8c1ca83a1010a 0x23a41ae80628043 0xe8c42a838f0042 0x8600989010046)) (q (w 0x390418b81530db5 0x1fb42a986a71c6e 0xbe41cd8ce50ab6 0x2604010801302f2) (w 0x2352011c05312ae 0xc1a017c56d1a5a 0x2160608063824a 0x5840fe87630091))))))) (q (q (q (q (q (q (w 0x2524024c13106be 0x4c01188e90aa6 0x25206ac55b10aa 0x2cda06bc077097e) (w 0x381206cca5513c2 0x33440a040eb810e 0x4d600981311b6a 0x27d20a0c3dd0a8d)) (q (w 0xc3c0a380c1033e 0x4d405280ab124a 0x25243b180eb0282 0x202c6d681610aa6) (w 0x26042b6801301b2 0x255c49c802311d2 0x8406a859700a6 0x35a06ac55b10aa))) (q (q (w 0xe6c06a40d783f2 0x37940c840d58042 0x25244e287630262 0x5060fe816108c2) (w 0x4c2ad88550aa6 0x8e06a802311d2 0xe6c6798a9f07e1 0x133c477827281ab)) (q (w 0x29bc0128d5f0236 0x26744cb8a191c82 0x1b9406a87310e66 0xe6c55c87090d76) (w 0x3a02012c56b0ace 0x39045378d211cde 0x1e443c286a7132e 0x13d440580250b3e)))) (q (q (q (w 0x1384568838b0aae 0x4c0bc89791246 0x156c42a89390046 0x8402989570736) (w 0x1b6c70c402586d2 0x2f2435f8e4114de 0x1cc4399899d1432 0x3561cd82f918ce)) (q (w 0x248c2b3856b1dad 0x23a401284e101aa 0x4c0bc80210ab6 0x46e4bc805312ae) (w 0x5140568c5703a5 0x7f424c8b050fe6 0x152c4058ed70262 0x2b4406a811b01b2))) (q (q (w 0x5e44bc892309c2 0xa241cd89390026 0x255c2ad8855004a 0xf9447480530046) (w 0xda2012c3690042 0x8c00984f515a2 0x7e4405855b10aa 0x74a06ac021004a)) (q (w 0x4d208dc13105c6 0x7a40098087014a 0x215401081f91016 0x340c08640878ab6) (w 0x1f3c492811b033a 0x4c0988b6b010e 0x7a42ad88550046 0xa2401281f91016))))) (q (q (q (q (w 0xda401083e501aa 0x156c42a8049004b 0x2ec06d40498026 0x159439b81e50d6e) (w 0x12fc17880d9166e 0x2b409a40bb80ee 0x2ec405867501d6 0x7f41f081610ec6)) (q (w 0x941cd89390026 0x124011855b10aa 0x16da024c3690042 0x19d40568b1f010e) (w 0x2154012802307c2 0x1240fc880b0ab6 0x8e1b480130042 0x1f3c52d828909f1))) (q (q (w 0x187c09881fd07f6 0x8c293802107ca 0x39a010c3690026 0x5841028191010a) (w 0x13840a0861e804b 0xda401080230026 0x1f3a011cc910043 0xfd2024c193011a)) (q (w 0xc4a043cec50cae 0x148c0488869010a 0x7642d140858412 0x202c0488869010a) (w 0x19f44c0810503de 0xf9447489790412 0x844b185230046 0x273c2d140858026)))) (q (q (q (w 0x85429180b90123 0x289c61e865c8173 0x258c29180b90f9e 0x21442a80130042) (w 0x25242e18b92810b 0x25e44918939010a 0x258c009817912ae 0x23a401180530042)) (q (w 0x21674e83ca8047 0x37d2011c4f90045 0xd7c1048cd70896 0x8c01089630a46) (w 0x32644b640d58026 0xc3c01b82330496 0x63c623827b068e 0x157c6d5811510aa))) (q (q (w 0x2524263835f0042 0x8c2ee897501aa 0x24e402989570026 0x366009802302c2) (w 0x311c07d86210539 0x25242af8855033a 0x56c186808301aa 0x4c01180d90cba)) (q (w 0x14b404b89bc81ab 0x4c011835f01aa 0x3602011c02112c6 0x10fc11040d59abe) (w 0x3ee010805881b3 0x844b182090025 0x18c4d58e02821b 0x4340cb819301fa)))))) (q (q (q (q (q (w 0x3ec48082890732 0x148c474802310aa 0x436009802112c6 0x4c40c986870511) (w 0x148c011810d042a 0x436009802112c6 0x33c438c8a19162d 0x25e442a80fb1202)) (q (w 0xa241c2411585f2 0x4340a281150d0e 0x844b188e90046 0x84483410d8026) (w 0x4360868981022b 0x248c4c085c31085 0x24e4009817912f2 0x2524474802112c6))) (q (q (w 0x19f40298957021a 0x2522086c02112c6 0x4c291811b8abe 0x24da09ac02112c6) (w 0x139439785510ac2 0x1cd44d98b3f0dde 0x35e454e87310e66 0x3ec48082f103de)) (q (w 0x157c4a483a30ca2 0x25d409a89791246 0x8c03b88551302 0x920a0c80b1272) (w 0x4c086812501d6 0x49400a85ee824b 0x50409a8023092a 0x252442a802112c6)))) (q (q (q (w 0xc22092c8550abe 0x157c3998949167e 0x202c07d89011af2 0x3ee1d181350046) (w 0x31020a0c42d0505 0x18c0c88ac900c2 0x1f9433883b70282 0x25b411e8b3f0dda)) (q (w 0x190c2d185d50aca 0x25241d181610ca2 0x8c4c0810d0abe 0x49407d821b026a) (w 0x4c010896310aa 0x2cfc37640fb822a 0x10bc048411599f6 0x36c41cd811512da))) (q (q (w 0x24e403b82150a46 0x1a1c480802305e2 0x4c010896301f6 0xa941b9868a822b) (w 0x1cec4d1855d1366 0x1d543a6874b0a9e 0x63401f840d08d2 0x83c1a380b104aa)) (q (w 0x6ac0658c47050e 0xe6c3288077087e 0xac417184990902 0x11042c183770576) (w 0x11c4b6821502c2 0x258c07d86871202 0x2524009810d0042 0x24e40118975022a))))) (q (q (q (q (w 0x248c02989571302 0x26a426e8c54807f 0x1ccc4cb89a30aba 0xfc1db83eb0e62) (w 0x160c22083770576 0x11c17882150932 0x255c1cd86511246 0x3ec343890100a6)) (q (w 0x25240b0802112c6 0x24e40118975022a 0xfe08680131302 0x24a44cb8d4311dd) (w 0x24943a6874b0082 0x21c206843308d2 0x8541978c730fe6 0xe6c49c84c7087e))) (q (q (w 0x1a1c480805312ae 0x4340b0802112c6 0x21e07d801305c6 0x26a42728a8518a9) (w 0x26cc69589a30aba 0xaec3988733132e 0x19441db830f07d6 0x8d46f841258736)) (q (w 0x1bd43f58e310a9e 0x260c244877b1506 0x131c4918565139e 0x8c08a89490ca2) (w 0x240402989571272 0x4d601089630d0e 0x854043803f19dd 0x11c092896d00ee)))) (q (q (q (w 0x3ec343890105e2 0x844b1810d0026 0x248c4bc805312ae 0x8c08a8949026a) (w 0xfe4c089751272 0x5843b180eb144d 0x258c00980fb021a 0x2ac10c40478042)) (q (w 0x584171838101d6 0x19b424f8684810f 0x1d443f5840d08ca 0x2b43bb8a83092e) (w 0x21c2b289cf1306 0x248c0238949098e 0x3ec4c0865112f2 0x255c21f8013021a))) (q (q (w 0x202c49c897500a6 0xfe0108963007e 0xc2467d84151c2d 0xfc1cd81151292) (w 0x202c178893900ee 0x258c01186871202 0x75458d403f8042 0x2c7c6238811070e)) (q (w 0x1a1c04389cf015a 0x4c07d8215021a 0x19f40108963007e 0x42201fc02112c6) (w 0xf446bf8d191462 0x25b2023c16106ba 0x7bc082408794b2 0x215440589791086))))))))) (q (q (q (q (q (q (q (q (w 0x3ee4c0802112c6 0x2322082c52d0b45 0x157c4a485e1010e 0x7bc1f887331432) (w 0x160c023890105e2 0x3ec4748105139e 0x14b401182090746 0x844b18013007e)) (q (w 0xf2a023c8551016 0xfc0108963035a 0x34bc15140878026 0x178420d896c81f7) (w 0x248c07e85db12ea 0x8c029895712f2 0x24041cd8cbb1292 0x14b404389cf0d0e))) (q (q (w 0xfc0108963008e 0xf5c1b741058026 0x6f40df8621016a 0x6446f2819d045a) (w 0xbc407d88e9020a 0x1f3c4a486871202 0x273c2c184291976 0x8c4918053010e)) (q (w 0x85440589810a5a 0xfc0108963008e 0x18c4a440478026 0xa8c638819913ae) (w 0x8c34389010512 0xfc04989810a5a 0x844b180470436 0x21e42a88e90026)))) (q (q (q (w 0x21c2af80251291 0xfc049852d10aa 0x4c0108963008e 0x31c46238198804b) (w 0x6441158c46810f 0x1a1c043828902c2 0xfc049852d0046 0x844b180470436)) (q (w 0x258c33e80250026 0x8ec08340138042 0x8e05188248043 0x4c4012c1fd1749) (w 0x11e0b8820e807f 0x2542a589f71cfd 0x14c525408780f2 0x225c4bb40938026))) (q (q (w 0x3ee4d18406812b 0x257207fc0ff0e69 0x5ac107410588ba 0x41e1bd817106f6) (w 0x3122084c4551045 0x155c2bb410d80a6 0x4962b784ac822b 0x10c0508ab50615)) (q (w 0xe6c2ab854b0e12 0x19440fb8125022a 0x1cd43a7846a8087 0xcd2050c4bf0fa2) (w 0x4c604480a51b6a 0x1e3c050880303fe 0x1d6c74485450082 0x152c18e870908ea))))) (q (q (q (q (w 0x4343b1839b0aae 0x3f432881f7024a 0xd8449680430202 0x24c08a88dd0c72) (w 0x4c2ec8951127a 0xa34029890d12a6 0x14c0098e7d0026 0x10e0098053148e)) (q (w 0x253c27485e11259 0x17644a88953121a 0x24c02980130086 0x24b403c837e8143) (w 0x7dc1cd8953121a 0x39a086c23d0e86 0x140c0ff8bcb0dee 0x2cfc3998b371006))) (q (q (w 0x21243b1810d0a4a 0x1d0c46e80a10ab6 0x10c49e85d912a2 0x24c02980130736) (w 0x39f40298013148e 0xcca021c0530026 0x138402980130d02 0x1f3434940438086)) (q (w 0x24e2b689971112 0x772050c131041d 0x258415340e78a96 0x2a0c39d87eb07e2) (w 0x36fc1ba85010ef6 0x194412b810f0202 0xeec1cd85570a96 0x4a086c56d133e)))) (q (q (q (w 0x29e4009411582ce 0x1d442ce8c108263 0x50618c8711026b 0x1a44695870b13f1) (w 0xe541d0813b11a2 0x262c55f413b8282 0x10c08a80130262 0x22e42f088f88283)) (q (w 0x23c447d88d3029e 0x4c2ec81410d06 0x39a0a0c1150086 0x1af474988e311ca) (w 0x454242814082b7 0x381a0b2c0130bb2 0x17640ad81651316 0x4540a080430026))) (q (q (w 0x4c2ec848482b7 0x152c1e08bf082cb 0x155c12087ed0eba 0x307c08b8651133e) (w 0x1784470823d0b4e 0x15b462f88e511b2 0x59402186bd03ee 0x63608a814102b6)) (q (w 0x237c49782590ba5 0x56c0c681650d02 0x50600981150282 0x50400985d90e3d) (w 0x56c4c58b1c82b7 0x45402181410026 0x24ec2f0896e82cb 0x118c58e418d8cf2)))))) (q (q (q (q (q (w 0x5940a08043031a 0x5060ad81150026 0x11d434b8edd159d 0x12bc693814902b7) (w 0xe6c2ab854b0042 0x4540fb856d1856 0x4c2ec89711232 0x176422681310086)) (q (w 0x10410741318026 0x1d8c6aa8cb30d2e 0x845f987d5109e 0x7dc2b6855b183e) (w 0x8f41cd865112ba 0x14942f089670d02 0x4c4341893311f6 0x4542ec891912e2))) (q (q (w 0x10602180130282 0x324a0b2c6830025 0x18641a88a7704c2 0x4ea0c6c2f70c2e) (w 0x5ec0a681490c12 0xc0c3a98607010e 0x1dda09dc56d087e 0x1de209ac501026a)) (q (w 0x18640c68a77076e 0xcbc0a2813b031b 0x23b42b6843f0c72 0x1a9c0d2413b91fa) (w 0x8f42d38e550482 0x4d2080c1010ef6 0xc0c30380870276 0x59447688fd0ea6)))) (q (q (q (w 0x45400981410ada 0x21e0208043087e 0x4c04381650671 0xffc4cc8ab0810f) (w 0x277c603413587fa 0x39c09dc5f50bee 0x1c22073c56d026a 0x1ce45588acf0916)) (q (w 0x60c36886d30ea2 0x15c421f807915c2 0x29c6d741358ae6 0x42c1cc847d0042) (w 0x3ec39940a780f2 0x5240a68aa3014e 0x15c42b9813507b2 0x29a07dc39b01ce))) (q (q (w 0x30ac4c980e50292 0x39c21f807901f6 0x2ac40d88c10814f 0x15cc20387d90e9e) (w 0xf4a072c43f0ae2 0xdcc4c6872f0776 0x268c3f58c55091e 0x1dcc541873b0dea)) (q (w 0x10fc4cd85010ef6 0x28fa07dc6510736 0x26a44c184070c32 0xdcc3f1410b8736) (w 0x1a9c30e87eb0e5e 0x1dcc541873b0dea 0x2d4209ac39b0ef6 0x186430383190fc2))))) (q (q (q (q (w 0x5ec09a89830216 0xe6c0738079029a 0x43c080410b83d6 0x42c0c0850101f6) (w 0x29c0f581f301ca 0x1e4270839b0ca2 0x10404380e7087e 0x4a080c043022a)) (q (w 0x29cc080410f995e 0x45404380e7021e 0x21e02080430026 0x40634185e711e1) (w 0x56a087c013010e 0x5240a685571a4e 0xe6c086854b0042 0x10408a810d83ee))) (q (q (w 0x56e0878043010e 0x1dcc48a87991981 0x60648283ff0bc2 0x301c3f289a31add) (w 0x4542b6818102b6 0x4c04386830086 0x2a8c176800482b7 0x1cec3538e6707e2)) (q (w 0x11d42b084070fbe 0x15cc1ec8df913ee 0x161cd80210ae2 0x256a0c0c5e1172d) (w 0x1a5a0c0c1810d02 0x45c6aa877b1d2e 0x840028c1f17e6 0x3672002c6510736)))) (q (q (q (w 0x1e6c4a385cd0bfe 0x1f643538a291366 0x15cc20387df0fa6 0x90411e839b0ae2) (w 0x1a5a08bc6510b4e 0x26341f48d55182a 0x1dcc3f284d1112a 0x2e5c2928b3f0dda)) (q (w 0x138400281eb022e 0x90411e80430736 0x6042d38115021e 0x56c3288041010e) (w 0x60465787db0026 0x454043810f02b6 0x59409040058026 0x412020c597000a))) (q (q (w 0x4c2ec804101ce 0x165c00281150086 0x2514484810c810f 0x21c02085531286) (w 0x10c08a80130bb2 0x2aec0094041800a 0x42c07d40878082 0x29c0f581f301ca)) (q (w 0x242400485af0736 0x17640298943128a 0x10400281410026 0x1e40218461010e) (w 0x1a040824009822a 0x29e00280130bb2 0x131c68581351305 0x111c0a48a7307fa))))))) (q (q (q (q (q (q (w 0x44c09889a50ed2 0x4c03c8009098e 0x21c02081150086 0x1443b80128013) (w 0x111406f40058082 0x286a06fc5730c0e 0xe0435382bb0fbe 0x7411d8dbd063e)) (q (w 0x8d430240e58736 0x108469386530366 0x1be43d78475098e 0x44c1cd854f0aba) (w 0x13ec5698b5081cf 0x1c444cb89b30de2 0x39418f85650e16 0x2014073806d0476))) (q (q (w 0x106c2dc855f1096 0x37c2ae86f90f5e 0xe6c2a784c70ca2 0x4c5cb86810226) (w 0x45400480410282 0x10c0028087014e 0x1040098a73195e 0x4c0b28ac4800b)) (q (w 0x1438f4009800a 0x264a020c0130bb2 0x3740fb8079069e 0x17ac1cd854b0042) (w 0x7dc03c800512fa 0x10421f81150012 0x19e400940218086 0x15940af40218042)))) (q (q (q (w 0x38d42e585cf028a 0x1b544cb8a291626 0x2ac41f087550e96 0x841fe8403124e) (w 0x10c0fb8041087e 0x240028141022a 0x240028be08013 0x179c49d40098026)) (q (w 0x4c00280090043 0x29ba002c0130cf2 0x2617c83191d02 0xb141e183c505e9) (w 0x23c6ea8c291a22 0x29e421f8bed1456 0x14011856d0026 0x3254009404180a6))) (q (q (w 0xfc41f4043800a 0x1a0c02088d30ab6 0x2af201fc0130a52 0x2b0c021803f0bbe) (w 0x4540098a570026 0x152c4d98bf0807f 0x192432385ff0e16 0x14011856d023e)) (q (w 0x10611e839b00a6 0x90402082fb0ce5 0x1944002811f0b4e 0x35d2020c6070c12) (w 0x1374348806b01de 0x155c2a5875b054a 0x265c35389a30cd2 0x1a4038877b0ee6))))) (q (q (q (q (w 0x15b408f80fb0a02 0x181c30486510736 0x8c21f87530082 0x1b02021c053000a) (w 0x1a608f81550b42 0x1f4c03585570549 0x133c034826b16ce 0x15b408f89a914ee)) (q (w 0x1824328839b0d3e 0x10fc3a980410c0e 0x10c02980050046 0x1ac3f58c0880d3) (w 0x15b403489971506 0x1d4c30486510736 0x1a602980050046 0x18e40218145031a))) (q (q (w 0x20b421f869f1032 0x45400985d91056 0x14011856d007e 0xa2c012406b80a6) (w 0x1764242855b109e 0x14a4002803f022a 0x2e92012c01300d6 0x18e1028c7100c6)) (q (w 0x155c025854b0d85 0x181c53b87770f52 0x1d4c30b861905fa 0x1a7c09d804300d2) (w 0x45408f8025087e 0x14011856d007e 0x1a7c084402580a6 0x94021c5d91286)))) (q (q (q (w 0x8c01f81150026 0x3a1a012c053000a 0x1d442ab8d5d0b32 0x156c004870b0e22) (w 0xf9c54a815102a6 0x10fc4be811f05f2 0x8c00985d912ee 0x941cd8053000a)) (q (w 0x18a004c03f022a 0x2cdc40683630a52 0x177c4b78b3f0e66 0x14a41cd800911d6) (w 0xfc01288331296 0x19e40028013022a 0x33b410740098026 0xfe0208b50804b))) (q (q (w 0x1062ec85e71265 0x12e2ef85e71261 0x14011856d007d 0x1f9401087db00a6) (w 0xe6c020804b167e 0x244e380130202 0x4c33c8115000a 0x4243a1894a8013)) (q (w 0x4c2ec8943000a 0x45400488f30cf2 0x1a92004c0130d06 0x4c00480218d02) (w 0x842a98053000a 0x160098053000a 0x10aa004c2770691 0x163c71240138b02)))))) (q (q (q (q (q (w 0x7c45e5820e8043 0x155c73d403f8416 0x15ac5fc859e8083 0x121c461800e8097) (w 0x147c4648cef135e 0x18e0a4869080a7 0x2812029c20300a5 0x2b4427a404b8096)) (q (w 0x1ae2e48d6c80d3 0x21e2ae854f0a99 0x23e5978bb1001d 0x2941878229041d) (w 0x1d8c0d08db50156 0xe043158b62814b 0x29605285951c66 0x1f1a053c07d041d))) (q (q (w 0x5a454440ab9b5a 0x1bac030832881bb 0x9841028b67031e 0xd5c01783b7068e) (w 0x35c405885b103e 0x142b685d512ea 0x2ee4071821e805f 0x16c107809b0b82)) (q (w 0x12ac283842b00aa 0x5d432284d5086a 0x1560028305061e 0x20c2071c13f0939) (w 0x165c34440e5817a 0x1438740e78cd6 0x146a07dc0a301df 0x8cc1954101800a)))) (q (q (q (w 0x824048410585ee 0x148c09b8e570a46 0x3ec00280e70006 0xeb404740039062) (w 0x3940014091800a 0x1f41ed4003800a 0x1acc0ac8101041e 0x1456881fd026e)) (q (w 0x3961ce804080fb 0x39e002870f0045 0x12fc03b82f101b1 0x3ee4ce844e81b3) (w 0x364405807d0c3d 0x1405e89011302 0x13cc3378939016e 0x2604073867d0bc2))) (q (q (w 0xe4188003062a 0x2be0028359015d 0x38a073c60701e5 0x155c69c40e3800a) (w 0x1ce42728a2507da 0x49436586d31366 0xf9434440f38ca2 0x131441d410b8cd6)) (q (w 0x60c365899709fe 0x215475e89e3009a 0x7dc0bc84f30a72 0x4360028963029e) (w 0x2f7202bc05716e9 0x43e00283e51936 0x5143aa896b0a19 0xbc42248d3514d2))))) (q (q (q (q (w 0x164415a880b097e 0xc5449c807904d2 0x258c0fb85e109aa 0x260431e80031936) (w 0x43e05b8005021e 0x202c04880e10041 0x9c5508b7f0043 0x13840be8c030de6)) (q (w 0x326c4b1832f0d7a 0x21541008ebd04d2 0x386002814b028a 0xf0c61385691871) (w 0xa642ab8337057a 0x1bc43c882f704ca 0xcac4ce8a291366 0x8cc36586d10daa))) (q (q (w 0x1af409281fb030a 0x19441348079065e 0x7d40104113800a 0x25e40a280e10226) (w 0x258c10083ad1d7a 0x8600288551936 0x1bc419d810504bd 0x9a436586d1133a)) (q (w 0x2f5c03740e1800a 0x2f0c0638b1b17fe 0x15244058bb10122 0x3af4100802101c2) (w 0x21541d68c9b12c6 0x240405b8c4f000a 0x24e418a85af021e 0x862f0800310aa)))) (q (q (q (w 0x2a6a037c9570ab6 0x129c2b0853f0d3a 0xefc3d18ded0e52 0xcbc35e839f03d6) (w 0x25e4421865104d2 0x15fa070c93900f2 0x16bc070898117ae 0x842f083150006)) (q (w 0x1bc4b1850f01c6 0xae45ab402192ae 0x114c24884eb09b6 0x143c01089750c82) (w 0x255c26a806f12c6 0x262c05b4021800a 0xc0108939062a 0x156c02c40038bc2))) (q (q (w 0x191409b80dc8043 0x5dc1074059800a 0x143c02b80e302de 0x5c46be40578c8a) (w 0x1be002830504fe 0x116c047809d00bd 0x51c220827f0192 0x80c75e81bf033e)) (q (w 0x6da02fc00502e2 0x35c42a880b0202 0x178449c856d005e 0x216c40f85d512ea) (w 0xe3c4c0835701a6 0x155402c89570bc6 0x23a405e8901026e 0x335a017c0050006)))))))) (q (q (w 0xd5c01786a50a46 0xc474813700b2 0x42a017c0051062 0xc474895700ae) (w 0xab402a8c0e80b3 0xd9c02d82b9050e 0x17840ba83e1045e 0xbc0bc83050baa)) (w 0xc47480570c8a 0xc5402c8981000a 0x2ac3e512ae 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8412152194057900466201),(1,136354811519031),(2,53),(3,1013420427614232709),(4,74355948497810652570968104),(6,4990007617582904154594447344156804),(7,14631420108),(8,9187446923794593243177),(9,569520428081629025431142531113),(10,1031448024021835924),(11,9408623190248964653096),(12,4665503911648129457602633107906601),(13,3800484190580992712726),(15,22065479058404618975485957),(16,16644579357),(17,14362001432),(18,972894627433595012),(21,4828476134962264234462901205556925385846882309),(22,7527122850374470475918),(23,136354811519000),(25,17114791965),(27,828753601908244520),(28,9187446939737511731252),(29,123709488275657),(31,905329638510837905),(32,1837526928593633346),(33,41376521554107570337984927481060466712),(34,2150175604651270268315717607825425),(35,100615448576132),(36,614083548268930285513466781736),(37,267919560965798186947352193592849953868782248216854560),(38,9150566955240403443721),(40,100609676443681),(41,1013427027636887700),(42,1117018615964155969),(45,9076694405056833142919),(46,74355727132375417770532904),(47,2564891987522420041618644024435423757930127401),(49,119989097627472091896922116),(51,29318849472622859036835857),(52,9408798830634432864296),(53,945824577910272758283002896423),(55,1148522370866471047),(58,1121499673590276148),(61,9150598480989296730164),(62,1148535013505179793),(63,79723788034088),(65,84121834545192),(66,945854199507664091111586455580),(67,945824577319945430974585126974),(68,79723788017704),(70,84121834528808),(72,7600927841067885297809),(73,1022576859644963047723443101718),(74,628943060570866151695617171481),(75,110511187370024),(76,7379346223155702169641),(77,7379382251952721133609),(79,118761551192116),(80,48362825728837330718998568),(81,14362550358),(82,2832506376084213563665117738055215559895842961),(83,689131017068421252),(84,16643833896),(85,65288783350141212229337104),(87,959372834509135912),(91,16644874342),(92,9150598487584621666437),(93,31572410456839667178990388194562015249),(94,12953264180),(95,7859195782093310427188),(97,614080828407300668122662584465),(103,113260906021007),(106,262469585601375046052297760772),(107,255044968012293730548219977745),(108,255044967753976258722785468433),(111,4686022490507453284431),(114,32040113239455031963918382),(115,2576140874392818179726982618038301),(117,1116976830026489993),(118,116560514154520),(119,14430150809),(120,1270064574820999191),(121,46691709480439255545242908633820807200),(122,1031441426750152756),(123,123158187909184),(124,33551455035463848864268334),(125,124825391219775708923764774),(127,53337362666673230615353401468113985561),(128,959353042360238227),(131,1148519072331235368),(132,1121512861085384728),(134,41210611656506516270794468155938013209),(140,15717068780756244143063044),(141,16644735005),(143,548888),(144,123159530963008),(145,118761685901447),(146,38387896242242554662821920),(147,86321663205428),(148,8620633217875092708667089307901960),(149,117107988783156),(150,7969700589106730508421),(151,86321931657268),(153,6936804518167793008680),(155,117108257234996),(156,86321663090740),(158,103915459944500),(159,117107988668468),(161,13208332681420103868489),(163,12483674284),(171,8458787381582317729345535205687316),(172,10268893316),(174,1116978479695929377),(177,12953575596),(179,2039848),(182,140204578291884),(195,7859002109165579575348),(196,959382182840967301),(197,51513264173823492832552645276297535510),(211,15100739608),(220,103915527053364),(225,106115557081140),(228,631424986422453832832372605068),(229,1000349247404609903721594560550),(230,983027757818548724374880436228),(232,1130498624762978356),(235,38386604889082705694171191),(237,1117003217700716560),(241,8191210156571835474065),(246,139649050722388),(263,9798992004),(267,1892553),(273,828762948495523990),(274,1121500773101920308),(275,95118829191208),(278,945856537599049875),(280,689131016531509288),(283,29318849405068864626163717),(284,10920927390935567114248),(291,732948758531360015135107252228),(292,136901614051380),(294,90718635196456),(296,828760198978109492),(297,125905692565556),(301,140200551833772),(302,1026915284114505769),(307,123709487841433),(311,9261296968078413955205),(312,828757449729155124),(314,2150158273491089243907087965470759),(315,100617059360808),(316,21103705478206154725143263955883868206),(317,100616522227752),(321,1040435979809603719),(322,9076653869361651695668),(323,1035923583015108649),(328,123709487816857),(333,7859141735599918260276),(335,16644579413),(336,9150449853405433364521),(340,846777896961998900),(341,38085074311363111413989420),(343,1013396237553041541),(347,8043753310768690602117),(351,12013690932),(365,17114595424),(366,210015244501039),(369,122056328028307),(384,959367336950964276),(386,12282388532),(391,12819292332),(392,1148513574035103796),(394,1876008),(401,240186664672854735527751106568),(402,8449478081654073696308),(403,136901614297140),(405,846774597487591476),(406,846777896022474804),(408,2576128489249363482858006436454425),(410,119857304707208),(415,3800421137435886804999),(416,3579091728798478155793),(417,68008866462291280396353588),(418,57732997112666570104045608),(419,855785096552431766),(425,106115288719412),(426,101717106917416),(427,101717107744820),(428,106115287646248),(436,16644735073),(437,101715093651496),(438,136901613223976),(442,29319919505397767626555414),(443,67102135280663800793243798),(444,1121499673590530100),(446,9076626847211917049908),(449,126035017979635242799349786),(450,1013427026496037017),(453,614084151735684356859524358184),(454,614086268573515963798251610257),(456,959377232287178900),(462,1842030526073380910),(466,8191322743263783526545),(467,1040453574210543748),(468,17114325164),(469,1121496923536261172),(470,106115556941876),(473,140200014716980),(474,75263602088707107264299143),(484,876646),(485,1013431975439179804),(486,1108002618603675700),(487,74356059178275094828253334),(490,136904097587413),(492,46691709480439255471478450337119436832),(493,9408560139853645283380),(506,67102393526067036201074820),(507,160950945486661509220533534742),(514,8301994184012500967557),(515,63140905928275473594038324564838547484),(516,8302003207706040836241),(517,21103746043025966528323441607641153565),(527,11953868503918762827785),(532,8301998716202987495557),(533,569519521387264314459261501481),(539,1026932878649892996),(545,614078711089628541882651115545),(547,31133049957863237821300743),(552,1040442027123286151),(554,1121512865716142134),(556,7181353014),(559,855785096552194183),(566,1477234009259450376),(570,15053020595190753755202),(571,1121500773102043188),(572,846764701413171252),(573,14227914836),(574,180758892994059742028555821076),(575,4686022490508392587311),(577,4685896380920115945494),(579,117112150016204),(586,1117016417143193745),(600,828760199582089268),(606,38387896273750158727315488),(608,55616491349508641578876944),(609,262472305868950137102397882384),(619,140202968072382),(626,1720444883556638767),(636,1646632),(644,4685896380920317272089),(645,1112490274037334068),(650,1013423728363749521),(661,119303454654488),(666,58035486826498555875852340),(673,20937430271891785886033951411335774216),(678,7748194937404992988558750296588350),(684,10330469437794794242065),(698,262472306053458114634320543810),(707,9076626847213594787892),(709,1117010918040322100),(710,972894629849505844),(726,15436906723),(728,15503982688),(729,869298094457782324),(730,1130504672546816052),(732,2398346968101550194705),(735,4685896367176019271718),(736,118208037281844),(750,1892392),(757,3579060206902842753032),(764,105565801275548),(765,1441255788969967664),(781,2398355975300804935697),(783,16644276321),(787,564565040962561218605871243316),(793,15385071002865149583433),(806,8449437548707335872564),(812,15385156547615750807578),(813,8449437545957482864692),(817,968374534258720808),(818,41408107677786795868889108),(823,123159664861280),(825,38387490413872932180148268),(827,1148555360443424943),(840,1787965337157812228),(842,8301940143016330559528),(843,1823994134176776196),(844,84633957858827069777190932),(845,1842008532686258180),(847,314467903397401870129397424169),(849,3449175),(850,123159664394264),(854,3318029),(856,959351393092788276),(859,3481873),(861,3252501),(862,1491011),(867,1337624621243465764),(868,5030569960305186219337291279892505),(871,3449113),(873,3514649),(874,3547417),(876,3350811),(879,6936777500419930759220),(880,3350821),(881,8449410521610939695156),(882,3252519),(883,1616836251590639624),(887,3449129),(888,3481897),(890,3547433),(893,1783483730447679532),(895,1819512527466643500),(896,1842030525603495980),(898,12986944724889436946449),(900,14942340130748496445506),(906,12618036865012607426579),(907,9187437916044307701812),(912,3547447),(913,65288783381669163299807284),(916,19647332181198188725927944),(917,1441187617906565137),(925,3547457),(926,3252549),(935,3449161),(936,3481929),(937,4685968447312595968073),(941,14610298737421724516418),(945,117110270566547),(947,12581143367518601535526),(948,255041945365640247503338283028),(952,2810153),(960,32040076422539074668707906),(966,3514721),(972,3416421),(975,1148518522240155798),(977,38387896273771049649627177),(979,3449191),(988,11806208974137992618001),(993,8376949635118194771701115086454846),(999,136349710737540),(1000,1000352270494106844473350889489),(1002,4501460453284643151904),(1017,136354073264332),(1019,103374594950229797806350343),(1023,959382182505259060),(1032,8301958157414907936913),(1034,1112492474402897972),(1035,7785350241959946649652),(1038,1837528577726857282),(1039,1116993323170717828),(1051,1724914395572043824),(1053,972894631594532916),(1054,100066027905078),(1057,16644841536),(1059,116558702321692),(1067,16644833365),(1069,1031424930250530868),(1070,9408956488511255027847),(1077,77078282130749906077515828),(1079,1265563178176782358),(1080,28412966877236173258014740),(1082,38387896273771049448300582),(1088,1720444884026662999),(1090,693320777726945260084127801352),(1094,262466865185996300688509943812),(1095,15302664292),(1096,5679282685921314877181950060199942),(1098,1540282755445891091),(1103,846777895552704564),(1105,1112492474402766900),(1112,12544240880419607224340),(1113,6936696433976565342260),(1114,1121513419297726516),(1117,959370087072161844),(1118,17114792000),(1124,1013427027905683604),(1127,959372835784204340),(1155,17114792032),(1159,950360687451996212),(1167,8449568153646620778548),(1168,32039670540121858879045636),(1170,136349240836228),(1184,125358553464929),(1196,8539907198078586317027548869140505),(1215,123709488275613),(1221,3800421132487614603289),(1222,210015244501054),(1223,1540282755446382614),(1225,28412966809682178847457288),(1227,3383639),(1230,3383607),(1233,3416445),(1236,12618144960200965808201),(1237,9150274186628532019249),(1240,140202162692249),(1241,3383679),(1249,14228357217),(1251,119302649348120),(1252,119307280056392),(1255,136354543165644),(1257,8302007694811517321352),(1258,255045269985471699175778598934),(1262,3416405),(1265,120411020501140),(1266,123159664312405),(1270,1008892088639037473),(1271,3137857),(1280,1116976830227316788),(1282,262470492037476332793191841836),(1284,3468379716619109343251),(1289,14647012062339038109700),(1291,123709554950239),(1296,4685936919365754150934),(1299,8301994186211859808392),(1300,3383655),(1302,8052809885368284702762095335383058),(1305,15053020592441974685762),(1312,7859258839083149697076),(1314,109961632555080),(1316,7969898747490334834833),(1318,85772108308504),(1320,1121498015665127448),(1322,12986944728737325260817),(1329,1117003219043762321),(1331,38387896201690914952200230),(1334,140202632265907),(1343,116558433886232),(1345,3514711),(1350,40877614983828106289944744062851145801),(1351,1531278304836354068),(1354,31133049917338539434254358),(1357,4501491978483175751712),(1363,3657466508899893954608362630820915448084185104),(1364,1108005919353659542),(1367,10330613552982870114321),(1368,99135717629532080812924953),(1369,945824577910268267328631742508),(1378,136902083592256),(1380,118761551454356),(1381,1878060425019949116),(1384,140202431127709),(1392,24181209932196912868540424),(1393,846771848708595857),(1395,2398355975300804952081),(1401,24181209932196912868524040),(1402,1265558230038773780),(1405,140204511576247),(1406,71947041400347215783554279340918439961),(1414,15237402456538739040278),(1416,19647258394216945212899336),(1417,10330505466592283009046),(1426,9224480046622218576019),(1427,7748434238013413949587),(1428,13134536697925339521029),(1432,1121512867729408024),(1434,139652204839009),(1435,11806353092076122742801),(1440,139654687866976),(1452,1117010917370028164),(1453,1603336999258398793),(1454,108211847827261846859669536),(1456,32644723813290777401393160),(1468,16644276309),(1472,255041945254959779763485745174),(1478,108202661326193491427246103),(1480,314473646274561299195126587417),(1481,16644841598),(1485,13208332683068834390054),(1486,122059683840145),(1487,138003005079700),(1488,954848893111279751),(1491,210015244632126),(1492,1035913683047817277),(1496,7564011834922329342097),(1497,172881056634390044761089434252482674163720),(1498,1396163717401862163),(1502,311992930013231856496197337154),(1506,96218006036620),(1507,99135643833552435346219033),(1509,905311496568971397),(1514,1616826354777866278),(1515,136353871487108),(1518,136354475802751),(1519,1333088032240345093),(1523,869295895434543239),(1524,2576128491667288936085707345477676),(1527,12654930343813439741990),(1529,38387896201692564689485856),(1530,14905446628855839596585),(1531,10330559509787811454981),(1532,13209409044479287631951),(1533,59485508650031222213458178638443257922),(1535,87970662170757),(1536,123159530176541),(1537,207993875794555024665588318212),(1538,968378385771675814),(1541,1603336999258464333),(1545,38386973832963681350393873),(1546,10920927381589449711621),(1547,1441221704109482016),(1548,12101501009351378804744),(1550,108312969494662),(1552,1265537886321950728),(1557,3468379739159299039239),(1559,123709488177312),(1574,15101132872),(1576,1544748417559986184),(1594,7969822190145161560199),(1595,7969961814928219381908),(1615,1724922642647515144),(1616,32039670517597262464794668),(1618,2576128491667288976618103991812140),(1621,118761551708293),(1627,8301967182757513920662),(1631,1031441426750275717),(1636,1400686560898859058),(1638,11806353092076256960529),(1639,1720444882952658999),(1646,1013431976445845649),(1647,96718751479049958212427805),(1648,2576128491667288976618104461697070),(1650,14093884482798926438455),(1653,255044968012293734397450125334),(1656,11437553318590417354774),(1666,108202661339699891323461673),(1669,2576128491667288976621953020477446),(1675,614086269754220194849996669080),(1682,31133566520765789206003734),(1683,15089828501747556081668),(1693,96717644530288697423372305),(1700,15237474523479968129046),(1702,14942245541958624911366),(1705,12101519029247312207942),(1706,14905541226988472623148),(1709,1612356293946564646),(1710,124825391327875845084078121),(1711,14647106643980540108804),(1713,123625283051928447866822660),(1714,8296352310013454361379438493581316),(1715,14094852773211485651023),(1716,1711434935388610605),(1717,732949363068065805943653335046),(1718,14093884496544365289527),(1720,948327659004252305221149712408),(1724,1441187617638162449),(1728,1783483732259881026),(1734,855785096552431751),(1736,1477232909882040388),(1738,1040432131183337622),(1739,7969822190145161560087),(1747,1603338098971279396),(1750,88520953921552),(1751,19647332235236435579535368),(1758,1008906931979452512),(1766,136351724003460),(1769,707144865620787336),(1771,1116978479696093205),(1772,10330613552982870097937),(1773,10367642179909597126688),(1774,1010197459362780702218998349890),(1778,1117003218775326857),(1781,74961001721437225607209108),(1782,38386863053417298511839264),(1784,63473212966837899587181743815665393708),(1788,10330568516987066195975),(1792,7084400999202511085715),(1805,1724912745834659862),(1811,1013427028241260745),(1814,14020966714974589665325),(1820,10330505479785952755729),(1822,9224371949235441213587),(1823,68916298890444174563352718),(1830,84628386433217748785111057),(1831,1117002668414541833),(1832,292766415063351318),(1835,1031443076219510932),(1836,13134536697924534214661),(1842,918830541989707921),(1843,11806488200064071442464),(1844,11806208971389616332832),(1849,123709488275639),(1864,9371617095063800545304),(1876,2576128491667288936085707815362606),(1882,12544240881519320178708),(1883,108211847827263496127111200),(1886,117108525670452),(1889,17047543934),(1895,4685909891719199383577),(1901,14130777953351474946080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749861 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc941e7891f16b1 0x191402a890106a6 0xc474830512ae 0xc3c0614055800a) (w 0x3af43718101014a 0x110c42a814503fe 0x19ac2b6855b1326 0x165c02884f3060a)) (q (w 0x23a42ea8975087e 0xc5403c80550006 0x1401785e11272 0x19dc137892480af) (w 0x1d8c18887f300de 0x3af43718e5713c6 0x23a41f0863f060a 0x260430f80050006))) (q (q (w 0x13cc2cb853900ae 0x178402a802f02f2 0x17c36f892480af 0x141018763060a) (w 0xfd424380f480b3 0x3af400a8203196e 0x13146a4405f800a 0x60c21a87ff0d96)) (q (w 0x6e402f81451b9a 0x5418789cf00b2 0x25d41828ebd0dc6 0xc5403c81790baa) (w 0x178402a84f31272 0xc4748051005e 0x166002805712c6 0x35e202fc1a90fe5)))) (q (q (q (w 0x17a037c2f101fe 0x273c10681e10a2a 0x15c42b084c280bf 0x23e4c98ae10ae6) (w 0x17e187805f028d 0x3a42438cbf0135 0xb416580c1018e 0x399402f82530656)) (q (w 0x23a418285e1002a 0x83401781790006 0x104c5584015800a 0x1a5c4d48bf9154e) (w 0x2fd44cb8a290ea2 0x2bcc36586d10776 0x3f40c28daf08fa 0x5140a4814d002a))) (q (q (w 0xe7c037880b011e 0x13842d7805910aa 0xc5403c892312f2 0x24e402a843f005e) (w 0x1442ea89750bc2 0x15c4b1800311d2 0x15c4b18b93000a 0x233c0108854802b)) (q (w 0xc47480151202 0x20ea001c5df000a 0x130200ac00509aa 0x1a7c41082491b5a) (w 0x365c2414021800a 0x20ac40382490422 0x13840d68ebd0042 0x15b460983bf0bb2))))) (q (q (q (q (w 0x1a7c5224021800a 0x213c5d48cde805b 0x1fb439d8021005a 0x20ea010c5d919ca) (w 0x1a7c352402d800a 0xbe27989c71056 0x2a5430b861913a9 0x355202ac43f04d2)) (q (w 0x349c1ce8bf3046e 0x264c304870908ea 0x1d4c092854b0aae 0x10fc03c81f70ada) (w 0xa423440578ca2 0x1d2c3758071052e 0x141b588308053 0x17e001836880b3))) (q (q (w 0x1be00281ff07b5 0x83a02fc5df00bd 0x4bc1088c750e46 0x147463b408f800a) (w 0x204045820e8137 0x24fc34089488103 0x4f2045c05f0006 0x14128409d800a)) (q (w 0x30e0028270814b 0xaa2064c0050509 0x141a940d3800a 0x386002832a81bb) (w 0x3af2071c0050659 0x1409540e9800a 0x3fe002813e81eb 0x472082c005057d)))) (q (q (q (w 0x14182410b800a 0x44e0028252821f 0xde208ac0051401 0x1423b4117800a) (w 0x496002837c823b 0x6e2095c00514a1 0x141d54131800a 0x1d60028074826b)) (q (w 0xeca09dc0050385 0x14258413d800a 0x5060028534827f 0x162a0aac0050b0d) (w 0x142e0415b800a 0x596002886a82bf 0x189a0b4c0050b65 0x1404f416f800a))) (q (q (w 0x5de0028c02813f 0xa6a000c0050001 0x14112417d800a 0x636002864c8303) (w 0x1ac20cbc0050cb5 0x1438b419b800a 0x46600281188347 0x216a0d2c0051029)) (q (w 0x1412341a9800a 0x6be002889e8357 0x1ea0d8c0051145 0x14748407b800a) (w 0x6d600288848367 0x22d20dbc0050685 0x1452041b9800a 0x6f600288ba8377)))))) (q (q (q (q (q (w 0x16d20e0c0050799 0x1448741c3800a 0x73e0028300838f 0x61a0e9c005102d) (w 0x144674187800a 0x49e002812683ab 0xc9a0ecc00506ad 0x1412441dd800a)) (q (w 0x4be002812e83c3 0x163209bc005026d 0x141d641e7800a 0x4e6002813883d3) (w 0x142a0f5c0051165 0x141b641f1800a 0x2f600280bc83eb 0xd620fdc00506d5))) (q (q (w 0x141264205800a 0x82e0028478840f 0xd52028c00500a1 0x141134213800a) (w 0x4ce00281328433 0x5a10dc0050d29 0x1405f4017800a 0x8760028662817f)) (q (w 0x74201cc0050071 0x1436f41d1800a 0x87e0d38826800b 0x88602f85df12c5) (w 0x4bc0c8812d014d 0x1a041488b78814f 0x1d5437a8bde825b 0x11a4273855d111a)))) (q (q (q (w 0x5440c88d0b00c2 0x1d9c27d833f028a 0x10fc0eb805517de 0x9a434089791272) (w 0x4bc10a83bf098e 0x157400f888c842b 0x1d9c27d8d0b09ce 0x10fc0a9815117de)) (q (w 0x272406f8b8112f2 0x194426382690a5e 0x1a0410a8b78803f 0x8c1df85e1003e) (w 0x54e3408b92803f 0x54a07dc26901f5 0x884096805f003e 0x240200fc08b062a))) (q (q (w 0x2f4110801f0d02 0x35200fc05f043e 0x37c1df80fb0052 0x10fc26382690ca2) (w 0x16c44ae405580aa 0x382045c01f00be 0x1a0405b40d58466 0x1f3c593820e81f7)) (q (w 0x4b63118621025e 0x160c06584570965 0x22c00f80fa8197 0x1c840e583ea803f) (w 0xe742a687ed0e76 0x1824303870908ea 0x15742a783bf04d2 0x3ee35e87a30117))))) (q (q (q (q (w 0x21a0e5c9a31c59 0x4e410742159366 0x13cc02f80fa8273 0xc4a489790ca2) (w 0x3ee1108681062a 0x1f9439d81cb15f9 0x19441df854d0fda 0x2da0e5c54f0aba)) (q (w 0x2de110868101f6 0x2e4a07dc203185d 0x2de1108681016e 0x87e2b98ce107b1) (w 0x1424405856519b9 0x14dc5bc814f15ce 0xefc0bc894912ae 0xc542f08681044b))) (q (q (w 0x7c11080b70006 0x1a04421822102a6 0x224157401f8442 0x1a6c13581aa8113) (w 0x2de08881030dc2 0x7c46f868111d1 0x314438a401f80be 0x103c519869b1a4e)) (q (w 0x37c2238769082e 0x17e03c84c70ca2 0x131c05b87711ac9 0x28ca05bc1030222) (w 0x7a406941538aba 0x1b640788cf08357 0x11d417f83930cb2 0x2f546ad40f1940a)))) (q (q (q (w 0x62110c8750c26 0xc4a44019841a 0x4741db80f2841b 0x252c49f8175036a) (w 0x191402886790d02 0x242419784f308b2 0x24ac03c85d51286 0x2cc418a81dd0bca)) (q (w 0x3ce00f8003041a 0x89e0398c210ab1 0x4e07d82030025 0x494114c12f16f1) (w 0x19140d481d9103e 0x2b8a115c01f01e6 0xbc440583a50226 0x3ca089c315003e))) (q (q (w 0x44a117c9630aa6 0x21542c08409013a 0x8bc079801f0abe 0x44e18a82f11016) (w 0x181c4d987811319 0x44c1f784bd0e62 0xcbc279845900a2 0x25d4328892301e6)) (q (w 0x8bc2cb801f0baa 0x7c2ea80188227 0x4c6eb4019862a 0x6440582f1044e) (w 0x1604602834b04c2 0x8bc08983b702ea 0x7c32285d5021e 0xc54115883101e6))))))) (q (q (q (q (q (q (w 0x260433e822e8027 0x2e82009c5df0026 0x5541878287031a 0x3ce1db81808033) (w 0x492089c01312ad 0xc08e834d0032 0x18e418a85d5021e 0x279200cc01f03ba)) (q (w 0xc49e81130d02 0xc07641138026 0x4b409240ed803e 0x117c1a382870bf2) (w 0x34c09f818f061e 0x19bc40f82090452 0xc542ea810f0aa6 0x7640d4801307ca))) (q (q (w 0x3b60768831003e 0x54a096c8570419 0x16bc03c805f016e 0x194426380df062a) (w 0x17c2f0893880bf 0x25e42ea89751246 0x17e076820d0226 0x17c4c0867d0259)) (q (w 0x83c0cb89c280bf 0x1a040b8816b127e 0xcbc00184550032 0x7c02f81dd021e) (w 0x157c0cb884a816f 0x154c33780191b7a 0x774009810f0d02 0x4e05b801f00be)))) (q (q (q (w 0xc4a4829f1202 0x6434080f68033 0x1a0c001801311e6 0x68419a40038032) (w 0x5cc060807f03be 0x3a4050801383fe 0x3fc107401982be 0x81c052401f81ea)) (q (w 0x8c203fc0ff00bf 0xc3a050c18f011a 0x57c1a5820f0186 0x84c322810f02ea) (w 0x58c1fc40b7843a 0x864060c1e90402 0x38a057c205015e 0x3b610780ff040e))) (q (q (w 0x3b207ac0e90355 0x49c09c40ed837a 0x10745478b2881ef 0x3c05a82cc81ff) (w 0x6945eb81231552 0x14ec10c80c3041e 0x13e405780c102be 0x187c10280bd03d2)) (q (w 0x255c4b1800112c6 0xc5ee80bd1062 0x2d60018940815f 0x7a060c167015d) (w 0x44e092834d04f6 0x2fcc3f286670c65 0x2bc28980148247 0x4b60008a4c802b))))) (q (q (q (q (w 0x18dc08780390019 0x3bc096400d8a26 0xe600a80030182 0x784096c00114fd) (w 0xc05780390182 0x4bc0fe809a8273 0x3020a9c0af0137 0xe409c8153025a)) (q (w 0xe601c89c30006 0x26e05781e10135 0x257c488808b0441 0x22e1df8015127e) (w 0x77446f826911ee 0x2bc2ec803912ba 0x9a4045412d8182 0x2bc2ec803912ba))) (q (q (w 0xedc10a408b8182 0x5d40da811d0d96 0x2bc4af89110c6e 0x24bc060807900a2) (w 0x22c46f85e70273 0x24fc04d8827025a 0xe447b80af002a 0x212c0778c00802b)) (q (w 0x102a045c039002a 0x2a6c1108ded0bfe 0x9a41df8651073e 0x257c488895b0137) (w 0x212c05785d912ba 0x23dc045801513da 0x5600180c10072 0x342f38139127d)))) (q (q (q (w 0x5446f81dd0022 0x30447b808b104e 0x2bc34180af0072 0x28c0008824801b) (w 0xc006894d0182 0x46001896c801b 0x5610982770445 0xe6109827b1b19)) (q (w 0x2f72045c3dd02f9 0x154c08440a382ce 0x1c420c802a815f 0x1aec6af86ad0216) (w 0x54408f86fb0dfe 0xa3c60c80f08057 0xbfc1c183eb0a82 0x47c01583930b7e))) (q (q (w 0x1f9c3a787211826 0x268c3f6873b1c5a 0x19442b68ccf0fca 0xbdc06a402b877e) (w 0x98c0988a67052a 0x271c01582cf05ce 0x5142ab8101014e 0x1fb424182110dea)) (q (w 0x304c66783bf1016 0x1384418811512f2 0x15b44b6855b10aa 0x702015c0030ca2) (w 0x2c01e81bb0c42 0x7640e7813f04ba 0x45401588e9021e 0xc270800d1062)))))) (q (q (q (q (q (w 0x16f2015c0a31202 0x13ec03686151122 0x167c24d82330d22 0x38437d8df9112a) (w 0x1e64351878d140a 0xe3c1c986670daa 0x1f943f387eb0a96 0x13844c68bf30fda)) (q (w 0x7dc3ea856d0aae 0x74031403d8ca2 0x127c1078df906ea 0x2acc1418ddb094a) (w 0x248c440867312ea 0x23a408781f70faa 0x19442b6896d1d9e 0x11444ba40638006))) (q (q (w 0x7475b880b041e 0x167c34b80410972 0x1e9c3c68df9112a 0x1f9c3f586d50d46) (w 0x1c043b180630fda 0xedc1dd8d550df6 0x1f544bc8923007a 0x3b3c474810f03ee)) (q (w 0x25b42ad885501d2 0xc23086510ada 0xf676d82dc803b 0x7449c80791765) (w 0x25e44b687d5007a 0x19442b681f71246 0xac4808003001a 0x97200ec3690146)))) (q (q (q (w 0x179c00e402b827e 0x84294802e80c7 0x8627085d9001a 0x238c04780d70ff1) (w 0x13c2017c83d11b2 0x43c0e783b5183a 0x14a409b809f005e 0x79c12e402f8bb2)) (q (w 0x263409f8d7100db 0x203c1db80e90346 0x43c31c855b151a 0x20a441588191042) (w 0x18c010812b005e 0x1764051800d0ada 0x238a010c003003a 0x1af446c88e500ae))) (q (q (w 0x4fc036402f9d9e 0xc0ee810f026a 0x213c428805680c7 0x1b62ad88451082) (w 0x202440387fd00ad 0xd241708dd31002 0xd40188067076e 0xe3c12e814517e6)) (q (w 0x5f4069813f024a 0x77403680e90346 0x179c017810f0c72 0x342b6802103ee) (w 0x194400e85d90146 0x358c23a40218006 0x2a0c6a98e591352 0x1eac3a587971a4a))))) (q (q (q (q (w 0x15b46828d5d04d2 0x234a017c43f0b4e 0x1d4c303802f00c6 0x14a409b85e711e2) (w 0x176447d88fd11da 0x2a32017c00311f2 0x43c31c81dd0116 0x262c2ad88d3107e)) (q (w 0xbc40d85e711e2 0x15b401088f911f6 0x742ec80a3001a 0x4bc05540218006) (w 0x29fc42381e10a62 0x2bc2ad84611826 0x34051801d0042 0x1e3460b804a805f))) (q (q (w 0x1fac39d86a30f4e 0x152c6f887ed0fce 0x154c4a2890908f6 0x2d42ab87d5007a) (w 0x1944006856d03ee 0x154c021892a806b 0x28c0068035005e 0x840908021003a)) (q (w 0x8605e8830803b 0x13e407a85391591 0x13cc2ad885501d2 0x74102800d017a) (w 0x86010801c805f 0x25d472680930d95 0x82c01f82171016 0x21540f48201029e)))) (q (q (q (w 0x38fc27840358ab6 0x202c0488bb1018e 0xd429c89390682 0x215410081e901d2) (w 0x13cc010814f0ab6 0x3400e80bd0ada 0x187a010c003005e 0x7401088e903aa)) (q (w 0x7600e868306d2 0x26cc586806b0679 0x74352814f133a 0x861df800d09e6) (w 0x59c4c585e7125d 0x257400684f30d4a 0xd32017c01d0bb2 0x28a45cd82611b7a))) (q (q (w 0x43c00e895b001a 0x43c08940358006 0x43c00e807f1b7a 0x263201fc63903ba) (w 0xd341db8261171a 0x7740878145023a 0x10e4d98a290c72 0x60c03a838f07b1)) (q (w 0x10c51080350a02 0x244427986a5132e 0x7744ad85a712be 0x3421f863900a2) (w 0xc00e85d912ba 0xd436581b4806b 0xfc2f3892f00f2 0x237c0ee80510c72)))))))) (q (q (q (q (q (q (q (w 0x1a9447b8963005e 0xbe00e800d09e6 0x258a01ac56104f1 0xbe0178683003a) (w 0x24fc4af89111941 0x33c201fc01d005e 0x24fc32884c71992 0x13cc352814f005e)) (q (w 0x386a025c00d003a 0xbfc01f84e504da 0x1cc43e98e2d0096 0x23dc01083bf01be) (w 0x17644ae85a70d06 0x13cc352814f12c6 0x24fc328895b098e 0xc006801d005e))) (q (q (w 0x740b389628043 0xc3c0f18130807f 0x3f4402813f01a6 0x87c0c1817f00e6) (w 0x157c4c7884b0aca 0x265c4d984e50086 0x774087895f1222 0x8446f80510b4e)) (q (w 0x24fc27986a511ee 0x257401f800d005e 0x744ad89630bb2 0x399c65040438006) (w 0x1f540218731182e 0x23dc02880df007e 0x256c263895f1222 0x34017893f0ca2)))) (q (q (q (w 0x17644ae802111be 0x1a0c001801d12c6 0x223c006c01d12c6 0x2340ac401d8006) (w 0x824010c1930332 0x4dc006852303f6 0xfe0748052805f 0x5f43b180470029)) (q (w 0x32021c10f00fe 0x7ec1c240478d02 0x3410482668097 0x14e0068023034e) (w 0x4e0448013041d 0x13542c08cab074d 0x3ec5bc40578a1e 0xee006803b1292))) (q (q (w 0x153c2ae87c30d95 0x342cb818500c7 0x19e1df832f0d7a 0x36042a684b7193d) (w 0x342cb854f0aba 0x284c1df832f0d7a 0x202c72780670222 0x10544bc832f0d7a)) (q (w 0x4a033c9391292 0x38e2009c15f0b02 0x202c0f9806700c6 0x165c4bf89490026) (w 0x25e419786bd001a 0x4e1df803b1272 0x2e445f980e712e9 0x5744a4839f00ae))))) (q (q (q (q (w 0x165c0098b7910aa 0x1af43288179001a 0x740298979065e 0x165c0e54013877e) (w 0x18e19786bd001a 0x11a45e3849b1241 0x1e643a780ff1162 0x15343f287e713ba)) (q (w 0x342cb854f0aba 0x105403c832f0d7a 0x18c1df814b02f6 0x268c716818a80c7) (w 0x1f9439d87210daa 0x252403180870fda 0x1af4328800d0b2e 0x18e19783bf12f2))) (q (q (w 0x21540ae809b12e9 0x4c031897f00ae 0x1af40bc800d0b2e 0xec49c8979065e) (w 0x34421801d00a6 0x37c2009c00d0d02 0xee2a786510246 0x1a6436681570d95)) (q (w 0x2c410740579272 0xddc6f581c50196 0x3f44ba8d950262 0x43c49180570076) (w 0x19443ea800d0406 0xee2ae893900a2 0x15d46c882150e95 0x248c00685970076)))) (q (q (q (w 0x15742a78939082a 0x4c40f580ce8077 0x2814140820f0932 0x30140f2842b0506) (w 0xec1db83c10776 0x248c2c0854f0aba 0x39cc4a48175021e 0x2dc3ea820302be)) (q (w 0x3407d80510ca2 0x23a40ad890108b2 0x23a4739894916f2 0x340098681001a) (w 0x255a009c01d00a6 0x82009c013008e 0x861048523026e 0x3c2017c02f1061))) (q (q (w 0x1d3430087210a9e 0x1842348b610eaa 0x10fc00d8145036e 0x6b400685a708fe) (w 0x74328855d082a 0x8c201dc01303ae 0x4cc3e781b7035e 0xb8c107404783f6)) (q (w 0x51400a88e880a7 0x17744ba801b0076 0x86c62680470262 0x25e408f801d001a) (w 0x20c405e890103f6 0x2de4009802f1292 0x2fca017c02f1292 0xe7c7288a9b006a)))))) (q (q (q (q (q (w 0x25e4009885502ba 0x7432883bf1246 0x101c5ad8ea8806b 0x15c458687d30f2e) (w 0x24e42848a21087e 0x11fc01a81ad007e 0x5e400685970b4e 0x4c0a7892312f2)) (q (w 0x138400e8651077e 0x814480803b8152 0x11e017821311d2 0x2c3419e85c9174d) (w 0xbca02bc99d1366 0x1c241f587070fa2 0x1e5c6b48c0b1d52 0x11fc02b87310fa6))) (q (q (w 0xefc0a7801d0b4e 0x14242b885730ca2 0x252402bc0a90026 0x24044918979008e) (w 0xbc10988e9040a 0xee01d802e808f 0xe7c06980e910a9 0x38040cd4063871e)) (q (w 0x3b400f820f027e 0x199401b406780fe 0xc3c0a0821901fa 0x19c13d8039076e) (w 0x1fc03180431b9a 0xec474810f00a2 0xde017804707ca 0x2524491897900ad)))) (q (q (q (w 0x3732017c02f006e 0x6c407180c9040e 0x373201dc03901ee 0x3dc098801500be) (w 0x5608780390076 0x38c6e6805d01ed 0x86404e80c3034a 0x23a40878015061e)) (q (w 0xdc4a48b79005e 0x560068843008e 0x31d40c981870049 0x148c09b82090332) (w 0xde317816e805f 0xe6291813713a5 0x972017c1d9005d 0x71400280e10592))) (q (q (w 0x20da002c00301d2 0x144d5898d071e 0x168c3178a270aca 0x2e401687cf041e) (w 0x27c10480bd1202 0x1f3a016c00d0a46 0x202c0758039080a 0x19440068bf303de)) (q (w 0x2f4480839f026e 0x27c0168855142e 0x5400685230412 0x20c405e8901077e) (w 0xbc42fd820a805b 0x29240c8880b1bca 0xf2c4e784290f9e 0x4bc10480bd1202))))) (q (q (q (q (w 0x214480403990aa 0x24e44748831017a 0x1cec01c403b801a 0x24e4295803b0fda) (w 0xefc279800d0b2e 0x23a441880bd1202 0x83a01cc013002a 0x51c0588deb0196)) (q (w 0xb8c0df81c5033e 0xb3c098812f0412 0x35b42b2857101f2 0x21541df800d0ce2) (w 0x25d4328855d03ae 0x2f4480803900aa 0x25e4474802d1292 0x248c00980151062))) (q (q (w 0x4641318bde8077 0x3ad42a787f701e2 0x268c3518e2d176a 0x1cec39086f513ba) (w 0xec3f687e50fce 0x25e401c81d70aba 0xefc00e86511246 0x252441880bd1202)) (q (w 0x4c00a88e9005a 0x23a401689490abe 0xbe017800c805b 0x15c43a7827508d1) (w 0x12f433882d90e6a 0x7c201cc72907de 0x117c1a580990062 0x27bc01c4031821e)))) (q (q (q (w 0xbc401883b707de 0x184028832f1016 0x3ac1168b788063 0x63c20a855d0062) (w 0x5841148c4d03a6 0xbc4a4807b0412 0x2404328802d03b2 0x740068831017a)) (q (w 0xb64bc80150026 0x57401a82e707ed 0xdc0be402f877e 0x2fa018c0030262) (w 0x2ffc056843704ba 0xc415680c5178a 0xfc0748ae71016 0x38f2018c0030406))) (q (q (w 0x274408825d0386 0x298c093820b033a 0x2e740018203000e 0x142421c880b0aca) (w 0x2524112833115ce 0xefc150802f0062 0x54279800d07ca 0x23a40a7817912f2)) (q (w 0x12003c013005a 0x210a017c16f0c5e 0x292003c00d000e 0x36a015c0030056) (w 0x2fa4336849f0952 0x1adc2a8856108ea 0x35e439887371366 0x1c04328807305e2))))))) (q (q (q (q (q (q (w 0x7c310805a8063 0x23242128e2708e2 0x43c04f84950102 0xf041dd80311016) (w 0x25643ad4031876e 0x15c42ff8735103a 0x2fcc54d83ed0ae6 0xe7c00e86510026)) (q (w 0x19443ea8031006b 0x7428f803f10aa 0x248c4bc80150026 0x1a1c4808051005a) (w 0x5da018c007001a 0x1b3c60a8e391bf2 0x1ee42dc87350dde 0xe34405403785e2))) (q (q (w 0xe3c09883dd006e 0x248c42a8203000a 0x1a1c4808051021e 0x369c6b5400589c2) (w 0x8fc20c87990de2 0x28b434886cd0da2 0x1b9403c8a091856 0x60c0a48a2c806f)) (q (w 0x17fc2088acb0d9a 0xeec37d803717d2 0x141cf80350782 0x24e403c86510faa) (w 0x54009801d0062 0xcbc016892312f2 0x34343890100a2 0x359c6ee4005800e)))) (q (q (q (w 0x265c4d9855d131a 0x40c0a687310d36 0x186c57383ef0222 0x732018c4c705e2) (w 0x1a8c37d8bf71bf2 0x1fb43f383930daa 0x194401e898d17e6 0xde1058a62806b)) (q (w 0xdc09883dd03c5 0xc440580350aca 0x80c028892312f2 0x34343890116f2) (w 0xde43781828063 0x1a5c20e8af517ed 0x131c0a681491a9a 0x21c40328d4c8073))) (q (q (w 0x355401c8ca5006e 0x19443ea83c10776 0x345a01bc01d0026 0xdc01a80310aca) (w 0x19445bc87d50406 0x240402880051292 0xb40bc80070d0e 0x3400a89791246)) (q (w 0x1a0400984f3003a 0x1240cc4005801a 0x360fa8058800f 0x1f3c10381c70311) (w 0x7ec04b8527032a 0x2ef2009c4e1022a 0x140fc8a5516ba 0x20c40778368802b))))) (q (q (q (q (w 0x144c0890712ae 0x217400f84ea803b 0x26044ab851109aa 0xee41f6402d800a) (w 0xef469d40318726 0x241c0168368806b 0x50a016c0051302 0x104364843d0dce)) (q (w 0xd4380893912f2 0x25e406884bf0e56 0xc60fb80311272 0x6640581ff0031) (w 0x2b442c8804d0062 0x23a44c085a70d7a 0x74016801112ae 0x164400c401d800a))) (q (q (w 0x1ce4514878d002a 0x25e435e801d0e62 0x169c2ab89571302 0x1401689390022) (w 0x2604483861f06d2 0x4c4184015800a 0x4c42b89488027 0x4e00289810cfa)) (q (w 0x7f409781010141 0xdd42b28a6c8033 0x1a41c5880b03f2 0x2604568801707c6) (w 0x5143e7807f000a 0x3441889390032 0x165c0fe80070a66 0x24e421f800d09e6)))) (q (q (q (w 0x20c409780150026 0x20c2c28052800f 0x6c0a281b7011a 0x1c4b1804b1292) (w 0x344c080150022 0x1400989391062 0x20c40068020800f 0x1c42a855b12c6)) (q (w 0x1e00388550236 0x33aa006c3bd01c9 0x2b2a009c56b0972 0x1cf43998b11083e) (w 0x1d6c300872b05de 0x7dc0068557140a 0x53c0228013077a 0x76c037400d83ee))) (q (q (w 0x152c728800d1016 0x1af433e896303ee 0x53c4c089790022 0x118400a88e9000e) (w 0x2152006c00509c2 0x144c0800d0066 0x145c9400d86d2 0x36006801392c6)) (q (w 0x6b421f85970219 0x3449c801b1292 0x23a4003814f0022 0x144c08907002a) (w 0x21542ad8012800f 0x5945924007800e 0xf7c004400d841e 0x2631f8213021e)))))) (q (q (q (q (q (w 0x3631f801f0019 0x13c12d82190689 0x3413d834d0692 0x84c087807f02fa) (w 0x38a006c0090c7e 0x41a008c0f70262 0x1400389810426 0x81c0088b788027)) (q (w 0x84c00480130016 0x1c4c0800d1292 0x141f285c50b5a 0x1e0b380a90006) (w 0x22f2004c0051301 0x2b14005c009000e 0x2a003c005000e 0x2602003c0070d06))) (q (q (w 0x2e002893b0bce 0xe42006c6791291 0x3449c80e903fa 0x4e082802a8023) (w 0x258a008c0111061 0x2c00880158c3e 0x1ba008c00b0cf2 0x19f400840178102)) (q (w 0x19e441840118016 0x36006894a8033 0x6e00380030001 0x60c405806100dd) (w 0x76003814f1c9a 0xd439587051409 0x7dc2a58e510aae 0x1e443698739029e)))) (q (q (q (w 0x2f2c00940218daa 0x8440581ff14c6 0x7dc4bc80e9003a 0xa8430f80070cf2) (w 0x19e435e817907ca 0x1c008800b0036 0x6e33c88bc8027 0x19e447480130016)) (q (w 0x4e00582db0016 0x25d414985a70d8d 0x176c11f802704c2 0x37640a281770f3e) (w 0x25b40878df9155e 0x202c03981ad1246 0x1c33c8763002e 0xb5c149401d8006))) (q (q (w 0xe4c07082ab0466 0x333459b872b071e 0x1b4436986f10e72 0x202c03982f1003a) (w 0xcbc0748763002e 0x4400081f7021e 0x1c005867912f2 0x19e430f8003000a)) (q (w 0x6c16d80130016 0x19e449c40118016 0x2a008c00b0022 0x1400680110cfa) (w 0x4673480068017 0x26040f081c70371 0x140f688330366 0x476180948027))))) (q (q (q (q (w 0x23ac4b284610026 0x4e0018007000a 0x3f400f80f31b5d 0x260408b8135071e) (w 0x73c419807900a2 0x2f9a00bc007000a 0x29409d801f04fe 0x5c48180dd02d2)) (q (w 0x2c0f68013021e 0xea405d4013800a 0x1c0fc838f013a 0x1c001802e802f) (w 0x11843e78017003b 0x2e7c0e4401f83fa 0x10c40598131002e 0x3a4230800f003a))) (q (q (w 0x135c094400f95a2 0x27459b83a90e6e 0x3c2c9801d071e 0x3644ba863b003e) (w 0x8c03b84bf05e2 0x26c4405896311d2 0x118403e81fd0cf2 0x52007c019000e)) (q (w 0x16441ea40158cf2 0x2c0078014802f 0x4f400c400f8026 0xaa007c013001e) (w 0x3a40f380071592 0x5600385390542 0x8e423680111409 0x1b4c37887510e72)))) (q (q (q (w 0x152c1e489670da2 0x262c58983231ca2 0x7dc0008079029e 0x3962008c003000e) (w 0x2fec34887a50f32 0x152c0a4814d0eb6 0x169c2a185eb0aae 0x4447288e111c6)) (q (w 0x7dc27980150bb2 0x5e41f284610002 0x1400386bd00f2 0x4c00782db0006) (w 0x4441e40158016 0x4635e861f0bb2 0x5c4ae898b1299 0x4446f89630bb2))) (q (q (w 0x3c009800b002a 0x9840144011800e 0x1d6c3cf8a290d22 0x5140a4814d17f6) (w 0x10fc2a185570a96 0x248c4bc810f12ea 0x1c03c896d0bd6 0xb9200ac003000a)) (q (w 0x7440b680cd0502 0x9415b859315f6 0x43c14180e915a2 0x14e400a861f07c2) (w 0x13cc028817908c2 0x19e400180070002 0x2c007801105b6 0x6c00940018026))))))))) (q (q (w 0x1400640018002 0x1a044c040018002 0x433e80050002 0x2001c4e10003) (w 0x6004867d10ae 0x2d0400180051669 0x2001c001000a 0x30cf2)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h44 h46 h58 h59 h62 h64 h79 h116 h120 h122 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u128 (R u120 (R u116 Z2890 116) 120) 128)
  have u118 := (R u128 (R u120 (R u116 Z2896 116) 120) 128)
  have u104 := (R u128 (R u120 (R u116 Z2902 116) 120) 128)
  have u88 := (R u128 (R u120 (R u116 Z2903 116) 120) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749861 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3906,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u79 Z806 79),(R u37 (R u1 Z1677 1) 37),(R u62 Z2771 62)⟩,⟨⟨Z174,Z4001,Z174,Z174⟩,Z980,(R u101 Z1895 101),(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨Z462,(R Z4076 u60 60),Z462,Z462⟩,(R u57 Z1251 57),(R (R Z2195 u44 44) u59 59),Z3525⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4166 u60 60),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u21 Z1452 21),(R u79 Z2415 79),Z3752⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3928,(R u1 Z38 1),(R u1 Z38 1)⟩,Z830,Z1735,(R u121 Z2937 121)⟩,⟨⟨Z247,Z4021,Z247,Z247⟩,(R Z1036 u88 88),(R u37 Z1962 37),Z3335⟩,⟨⟨Z486,Z4094,Z486,Z486⟩,Z1325,Z2261,Z3579⟩,⟨(R u79 Z648 79),(R u62 Z1518 62),(R u128 Z2480 128),Z3783⟩⟩,⟨⟨⟨Z88,Z3947,Z88,Z88⟩,Z901,Z1774,(R u121 Z3039 121)⟩,⟨⟨(R u79 Z331 79),Z4039,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1080 21),(R Z2034 u56 56),Z3424⟩,⟨⟨Z506,Z4116,Z506,Z506⟩,Z1375,(R u46 (R u37 Z2285 37) 46),Z3635⟩,⟨(R Z721 u110 110),Z1562,(R u116 Z2583 116),Z3830⟩⟩,⟨⟨⟨Z141,Z3985,Z141,Z141⟩,Z936,Z1818,(R u121 Z3150 121)⟩,⟨⟨(R Z401 u104 104),Z4057,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u85 Z1167 85),Z2117,Z3496⟩,⟨⟨(R u79 Z544 79),Z4136,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1429,(R u62 (R u46 Z2349 46) 62),Z3684⟩,⟨(R u79 Z773 79),(R u79 Z1598 79),(R u120 (R u116 Z2685 116) 120),Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3912,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u79 Z810 79),(R u101 (R u65 Z1703 65) 101),Z2824⟩,⟨⟨Z179,Z4005,Z179,Z179⟩,Z989,Z1905,(R u128 (R Z3313 u126 126) 128)⟩,⟨⟨Z470,Z4081,Z470,Z470⟩,(R u121 Z1271 121),Z2220,Z3560⟩,⟨Z599,(R u85 Z1482 85),(R u79 Z2421 79),Z3760⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3932,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R u1 Z849 1) 21),Z1751,(R u121 Z2941 121)⟩,⟨⟨Z286,Z4025,Z286,Z286⟩,(R u21 Z1057 21),(R u37 Z1974 37),Z3341⟩,⟨⟨Z492,Z4102,Z492,Z492⟩,(R Z1338 u122 122),Z2265,Z3610⟩,⟨(R u79 Z660 79),Z1532,Z2511,Z3789⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3951,(R u1 Z102 1),(R u1 Z102 1)⟩,Z920,Z1791,(R u128 (R u116 Z3095 116) 128)⟩,⟨⟨(R u79 Z343 79),Z4043,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1108 85),(R u57 Z2070 57),Z3430⟩,⟨⟨Z516,(R Z4121 u60 60),Z516,Z516⟩,Z1389,(R Z2325 u110 110),Z3649⟩,⟨(R u79 Z757 79),(R Z1579 u15 15),Z2613,Z3841⟩⟩,⟨⟨⟨Z151,Z3989,Z151,Z151⟩,Z945,(R (R Z1842 u44 44) u52 52),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4062 u60 60),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,Z1188,(R (R Z2164 u110 110) u122 122),Z3506⟩,⟨⟨Z548,Z4142,Z548,Z548⟩,Z1433,Z2385,Z3708⟩,⟨Z777,Z1614,(R u120 (R u116 Z2691 116) 120),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3920,(R u65 Z25 65),(R u65 Z25 65)⟩,Z814,Z1724,(R u57 Z2924 57)⟩,⟨⟨Z184,(R Z4011 u60 60),Z184,Z184⟩,Z1001,(R u37 Z1911 37),Z3321⟩,⟨⟨Z474,Z4085,Z474,Z474⟩,Z1282,Z2251,Z3568⟩,⟨Z613,Z1501,(R u79 Z2427 79),Z3764⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3937 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R u65 Z875 65) 85),Z1756,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z290,Z4029,Z290,Z290⟩,(R u85 Z1062 85),(R u101 Z1999 101),Z3385⟩,⟨⟨Z498,Z4106,Z498,Z498⟩,Z1352,Z2269,Z3614⟩,⟨Z683,Z1543,Z2548,Z3813⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3955,(R u65 Z117 65),(R u65 Z117 65)⟩,Z926,Z1801,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z353,Z4049,Z353,Z353⟩,(R u21 Z1130 21),(R u57 Z2083 57),Z3436⟩,⟨⟨Z528,Z4126,Z528,Z528⟩,Z1393,(R u62 (R u46 Z2339 46) 62),Z3656⟩,⟨(R u79 Z763 79),(R u79 Z1585 79),(R (R Z2619 u52 52) u59 59),Z3868⟩⟩,⟨⟨⟨Z157,Z3993,Z157,Z157⟩,Z957,(R Z1866 u104 104),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4067,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1199,(R (R Z2169 u110 110) u122 122),Z3512⟩,⟨⟨(R u79 Z555 79),Z4148,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1437,Z2394,Z3716⟩,⟨Z793,(R (R Z1632 u28 28) u64 64),Z2700,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3924,(R u65 Z32 65),(R u65 Z32 65)⟩,Z818,Z1728,(R u57 Z2928 57)⟩,⟨⟨Z190,Z4017,Z190,Z190⟩,(R (R Z1014 u28 28) u52 52),Z1958,Z3326⟩,⟨⟨Z480,Z4089,Z480,Z480⟩,(R (R Z1311 u28 28) u58 58),Z2256,Z3574⟩,⟨Z617,Z1512,(R u46 Z2437 46),Z3776⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3943,(R u65 Z69 65),(R u65 Z69 65)⟩,Z896,Z1765,(R u121 Z3029 121)⟩,⟨⟨(R Z298 u69 69),Z4035,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 (R Z1075 u69 69) 85),Z2020,Z3412⟩,⟨⟨Z502,(R Z4111 u60 60),Z502,Z502⟩,(R (R Z1364 u28 28) u59 59),Z2274,Z3618⟩,⟨Z705,Z1554,(R (R Z2563 u52 52) u58 58),Z3821⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3981,(R u65 Z128 65),(R u65 Z128 65)⟩,Z930,Z1811,(R u57 Z3118 57)⟩,⟨⟨Z374,Z4053,Z374,Z374⟩,(R u21 Z1142 21),(R u121 Z2100 121),Z3449⟩,⟨⟨(R u79 Z539 79),Z4132,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1424,(R u46 Z2344 46),Z3663⟩,⟨(R u79 Z768 79),Z1592,(R u120 (R u116 Z2678 116) 120),Z3876⟩⟩,⟨⟨⟨Z161,Z3997,Z161,Z161⟩,Z969,(R u101 Z1890 101),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨(R u65 Z441 65),Z4071,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1239 57),Z2188,Z3519⟩,⟨⟨Z565,(R Z4156 u60 60),Z565,Z565⟩,Z1442,Z2409,Z3722⟩,⟨Z797,(R Z1653 u88 88),(R u37 (R u21 Z2720 21) 37),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3908,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u79 Z807 79),(R u37 (R u1 Z1678 1) 37),(R u62 Z2773 62)⟩,⟨⟨Z175,Z4002,Z175,Z175⟩,Z982,(R u101 Z1896 101),(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨Z463,Z4078,Z463,Z463⟩,Z1256,Z2217,Z3545⟩,⟨(R (R Z590 u28 28) u44 44),Z1470,(R u79 Z2417 79),Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3929,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R u1 Z836 1) 21),Z1737,(R u121 Z2938 121)⟩,⟨⟨(R Z271 u5 5),Z4022,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1044 21),(R u37 Z1969 37),Z3337⟩,⟨⟨Z488,(R Z4097 u60 60),Z488,Z488⟩,Z1331,Z2262,Z3589⟩,⟨Z651,(R u62 Z1519 62),(R (R Z2483 u104 104) u110 110),Z3784⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3948,(R u1 Z90 1),(R u1 Z90 1)⟩,Z903,Z1775,(R u121 Z3040 121)⟩,⟨⟨Z332,Z4040,Z332,Z332⟩,(R u21 Z1083 21),(R Z2035 u56 56),Z3425⟩,⟨⟨Z507,Z4117,Z507,Z507⟩,Z1378,(R u37 Z2287 37),Z3639⟩,⟨(R Z722 u110 110),Z1566,(R (R Z2592 u118 118) u122 122),Z3833⟩⟩,⟨⟨⟨Z146,Z3986,Z146,Z146⟩,Z941,Z1822,(R Z3155 u126 126)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4058,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R u85 Z1169 85),(R u46 Z2124 46),Z3500⟩,⟨⟨(R u79 Z545 79),(R Z4138 u60 60),(R u79 Z545 79),(R u79 Z545 79)⟩,Z1430,(R u46 Z2351 46),Z3689⟩,⟨(R u79 Z774 79),(R u79 Z1599 79),(R u120 (R u116 Z2686 116) 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3915 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u79 Z811 79),(R u101 (R u65 Z1704 65) 101),(R Z2829 u56 56)⟩,⟨⟨Z180,Z4006,Z180,Z180⟩,Z990,(R u37 Z1906 37),Z3317⟩,⟨⟨Z471,Z4082,Z471,Z471⟩,(R u121 Z1274 121),Z2221,Z3563⟩,⟨Z600,(R u85 Z1488 85),(R u79 Z2424 79),Z3761⟩⟩,⟨⟨⟨Z61,Z3933,Z61,Z61⟩,(R u85 (R u65 Z862 65) 85),Z1752,(R u121 Z2942 121)⟩,⟨⟨Z287,Z4026,Z287,Z287⟩,(R u21 (R Z1059 u5 5) 21),Z1983,Z3353⟩,⟨⟨Z495,Z4103,Z495,Z495⟩,(R Z1339 u122 122),Z2266,Z3611⟩,⟨(R Z669 u69 69),Z1537,(R u121 Z2516 121),Z3791⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3952,(R u1 Z103 1),(R u1 Z103 1)⟩,Z922,Z1796,(R u128 (R u116 Z3096 116) 128)⟩,⟨⟨(R u79 Z344 79),Z4044,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1110 85),(R u57 Z2074 57),Z3432⟩,⟨⟨Z520,Z4123,Z520,Z520⟩,Z1390,(R u62 (R u46 Z2332 46) 62),Z3652⟩,⟨(R u79 Z760 79),Z1580,(R (R Z2615 u52 52) u59 59),Z3854⟩⟩,⟨⟨⟨Z152,Z3990,Z152,Z152⟩,Z946,(R (R Z1843 u44 44) u52 52),Z3211⟩,⟨⟨Z406,Z4064,Z406,Z406⟩,Z1190,(R (R Z2166 u110 110) u122 122),Z3508⟩,⟨⟨(R u79 Z550 79),Z4143,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1434,Z2387,Z3712⟩,⟨Z789,(R (R Z1628 u28 28) u64 64),(R u120 (R u116 Z2692 116) 120),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3921,(R u65 Z26 65),(R u65 Z26 65)⟩,Z815,Z1725,(R u57 Z2925 57)⟩,⟨⟨Z185,(R Z4012 u60 60),Z185,Z185⟩,(R Z1010 u28 28),(R u46 (R u37 Z1913 37) 46),Z3322⟩,⟨⟨Z475,Z4086,Z475,Z475⟩,Z1288,Z2252,Z3569⟩,⟨Z614,(R u62 Z1504 62),(R u79 Z2428 79),Z3769⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3939,(R u65 Z65 65),(R u65 Z65 65)⟩,Z883,Z1757,(R u121 Z3026 121)⟩,⟨⟨Z291,(R Z4031 u60 60),Z291,Z291⟩,(R u85 Z1066 85),(R (R Z2009 u104 104) u119 119),Z3388⟩,⟨⟨Z499,Z4107,Z499,Z499⟩,Z1355,Z2270,Z3615⟩,⟨(R u46 Z684 46),(R Z1548 u126 126),Z2551,Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3956,(R u65 Z118 65),(R u65 Z118 65)⟩,Z927,Z1808,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z370,Z4050,Z370,Z370⟩,(R u21 Z1131 21),Z2086,Z3437⟩,⟨⟨Z532,Z4127,Z532,Z532⟩,Z1421,(R u62 (R u46 Z2341 46) 62),Z3658⟩,⟨(R u79 Z764 79),Z1586,(R Z2646 u119 119),Z3873⟩⟩,⟨⟨⟨Z158,Z3994,Z158,Z158⟩,Z959,(R u37 Z1879 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4068,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1205 u56 56),Z2170,Z3514⟩,⟨⟨(R u79 Z556 79),Z4149,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1438,Z2399,Z3718⟩,⟨Z794,(R u128 Z1639 128),(R u37 (R u21 Z2710 21) 37),Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3925,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z821,Z1729,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z191,Z4018,Z191,Z191⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1959 37),Z3327⟩,⟨⟨Z481,Z4090,Z481,Z481⟩,(R (R Z1312 u28 28) u58 58),Z2257,Z3575⟩,⟨(R (R Z640 u5 5) u15 15),(R u62 Z1513 62),(R u46 Z2439 46),Z3778⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3944,(R u65 Z70 65),(R u65 Z70 65)⟩,Z897,Z1770,(R u121 Z3036 121)⟩,⟨⟨Z300,Z4036,Z300,Z300⟩,Z1076,Z2022,Z3415⟩,⟨⟨Z503,Z4113,Z503,Z503⟩,(R (R Z1365 u28 28) u59 59),Z2275,Z3619⟩,⟨Z718,Z1557,(R (R Z2565 u52 52) u58 58),Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3982,(R u65 Z129 65),(R u65 Z129 65)⟩,Z931,Z1812,(R u57 Z3124 57)⟩,⟨⟨Z378,Z4054,Z378,Z378⟩,(R u21 Z1143 21),(R u121 Z2102 121),Z3471⟩,⟨⟨Z541,Z4133,Z541,Z541⟩,Z1425,(R u62 (R u46 Z2345 46) 62),Z3665⟩,⟨(R u79 Z770 79),(R u79 Z1595 79),(R u120 (R u116 Z2679 116) 120),Z3877⟩⟩,⟨⟨⟨Z164,Z3998,Z164,Z164⟩,Z970,(R u101 Z1891 101),(R u128 Z3297 128)⟩,⟨⟨Z455,Z4072,Z455,Z455⟩,(R u57 Z1242 57),(R (R Z2191 u44 44) u59 59),Z3521⟩,⟨⟨Z566,(R Z4157 u60 60),Z566,Z566⟩,Z1445,(R u79 Z2412 79),Z3724⟩,⟨(R Z799 u15 15),Z1659,(R u101 (R u85 Z2745 85) 101),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3909,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u79 Z808 79),(R u101 (R u65 Z1692 65) 101),(R Z2776 u56 56)⟩,⟨⟨Z176,Z4003,Z176,Z176⟩,Z984,(R u101 Z1898 101),(R u128 Z3309 128)⟩,⟨⟨Z465,Z4079,Z465,Z465⟩,(R u121 Z1265 121),Z2218,Z3546⟩,⟨(R (R Z591 u28 28) u44 44),(R u85 Z1475 85),(R u79 Z2418 79),Z3758⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3930,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R u1 Z842 1) 21),Z1749,(R u121 Z2939 121)⟩,⟨⟨Z284,Z4023,Z284,Z284⟩,(R u21 Z1046 21),(R u37 Z1970 37),Z3338⟩,⟨⟨Z489,(R Z4098 u60 60),Z489,Z489⟩,(R Z1336 u122 122),Z2263,Z3591⟩,⟨Z654,Z1527,Z2488,Z3786⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3949,(R u1 Z91 1),(R u1 Z91 1)⟩,Z906,Z1782,(R u121 Z3041 121)⟩,⟨⟨(R u79 Z334 79),Z4041,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1085 21),Z2064,Z3427⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,Z1384,(R u101 Z2316 101),Z3641⟩,⟨(R Z723 u110 110),Z1571,Z2594,Z3835⟩⟩,⟨⟨⟨Z149,Z3987,Z149,Z149⟩,Z943,(R (R Z1839 u44 44) u52 52),(R u62 (R u46 Z3166 46) 62)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4059,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,(R (R Z1180 u88 88) u119 119),(R u46 Z2135 46),Z3501⟩,⟨⟨Z546,Z4140,Z546,Z546⟩,Z1431,Z2382,Z3706⟩,⟨(R u79 Z775 79),Z1606,(R u116 Z2687 116),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3917,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u79 Z812 79),Z1712,(R Z2830 u56 56)⟩,⟨⟨Z181,Z4007,Z181,Z181⟩,Z992,(R u46 (R u37 Z1907 37) 46),Z3318⟩,⟨⟨Z472,Z4083,Z472,Z472⟩,(R u121 Z1277 121),Z2222,Z3564⟩,⟨Z611,Z1496,Z2425,Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3934,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R u65 Z868 65) 85),Z1753,(R u121 Z2943 121)⟩,⟨⟨Z288,Z4027,Z288,Z288⟩,(R u85 Z1060 85),(R u101 Z1995 101),Z3378⟩,⟨⟨Z496,Z4104,Z496,Z496⟩,(R Z1340 u122 122),Z2267,Z3612⟩,⟨Z671,Z1538,Z2537,Z3792⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3953,(R u1 Z104 1),(R u1 Z104 1)⟩,Z923,Z1799,(R u128 Z3097 128)⟩,⟨⟨(R u79 Z346 79),Z4045,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1128 u88 88) u118 118),(R u57 Z2076 57),Z3433⟩,⟨⟨Z521,Z4124,Z521,Z521⟩,Z1391,(R u46 Z2333 46),Z3653⟩,⟨(R u79 Z761 79),(R u79 Z1582 79),(R (R Z2616 u52 52) u59 59),Z3861⟩⟩,⟨⟨⟨Z155,Z3991,Z155,Z155⟩,Z954,(R (R Z1844 u44 44) u52 52),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4065,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1193,(R Z2167 u122 122),Z3509⟩,⟨⟨(R u79 Z551 79),(R Z4145 u60 60),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1435,Z2388,Z3713⟩,⟨Z790,(R (R Z1629 u28 28) u64 64),(R u116 Z2693 116),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3922,(R u65 Z27 65),(R u65 Z27 65)⟩,Z816,Z1726,(R u57 Z2926 57)⟩,⟨⟨Z186,Z4015,Z186,Z186⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1938 101),Z3323⟩,⟨⟨Z478,Z4087,Z478,Z478⟩,Z1296,Z2253,Z3570⟩,⟨Z615,(R u62 Z1507 62),Z2429,Z3773⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3941,(R u65 Z67 65),(R u65 Z67 65)⟩,Z894,Z1758,(R u121 Z3027 121)⟩,⟨⟨Z293,Z4033,Z293,Z293⟩,(R u85 Z1068 85),Z2016,Z3394⟩,⟨⟨Z500,Z4108,Z500,Z500⟩,Z1358,Z2271,Z3616⟩,⟨(R u46 Z690 46),(R Z1550 u126 126),Z2560,Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3958 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,Z928,Z1809,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z371,Z4051,Z371,Z371⟩,(R u21 Z1133 21),(R u121 Z2093 121),Z3439⟩,⟨⟨(R Z533 u15 15),Z4128,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1422,(R u46 Z2342 46),Z3660⟩,⟨(R u79 Z765 79),(R u79 Z1587 79),(R u120 (R u116 Z2674 116) 120),Z3874⟩⟩,⟨⟨⟨Z159,Z3995,Z159,Z159⟩,Z962,(R u37 (R Z1888 u5 5) 37),(R u128 Z3241 128)⟩,⟨⟨(R u65 Z437 65),Z4069,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1206 u56 56),Z2183,Z3515⟩,⟨⟨(R u79 Z557 79),(R Z4151 u60 60),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1439,(R Z2404 u15 15),Z3719⟩,⟨Z795,(R u128 Z1645 128),(R u37 (R u21 Z2716 21) 37),Z3900⟩⟩⟩,⟨⟨⟨⟨Z35,Z3926,Z35,Z35⟩,Z822,Z1732,(R u121 Z2935 121)⟩,⟨⟨Z192,Z4019,Z192,Z192⟩,(R u116 Z1025 116),(R u37 Z1960 37),Z3328⟩,⟨⟨Z482,Z4092,Z482,Z482⟩,(R Z1313 u58 58),Z2259,Z3577⟩,⟨(R u79 Z645 79),(R u62 Z1515 62),(R u46 Z2450 46),Z3780⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3945,(R u65 Z71 65),(R u65 Z71 65)⟩,Z898,Z1771,(R u121 Z3037 121)⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4037,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u21 Z1077 21),Z2024,Z3417⟩,⟨⟨Z504,Z4114,Z504,Z504⟩,(R (R Z1366 u28 28) u59 59),Z2276,Z3620⟩,⟨(R Z719 u110 110),Z1558,(R Z2566 u58 58),Z3824⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3983,(R u65 Z130 65),(R u65 Z130 65)⟩,Z932,Z1814,(R u121 Z3143 121)⟩,⟨⟨Z379,Z4055,Z379,Z379⟩,(R u21 Z1144 21),(R u121 Z2106 121),Z3488⟩,⟨⟨Z542,Z4134,Z542,Z542⟩,Z1426,(R u62 (R u46 Z2346 46) 62),Z3668⟩,⟨(R u79 Z771 79),(R u79 Z1596 79),(R u120 (R u116 Z2680 116) 120),Z3878⟩⟩,⟨⟨⟨Z172,Z3999,Z172,Z172⟩,Z971,(R u101 Z1892 101),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z459,Z4073,Z459,Z459⟩,(R u57 Z1245 57),(R (R Z2193 u44 44) u59 59),Z3522⟩,⟨⟨Z567,Z4160,Z567,Z567⟩,Z1446,Z2413,Z3742⟩,⟨(R u79 Z804 79),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2746 85) 101),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3911,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u79 Z809 79),(R u101 (R u65 Z1698 65) 101),Z2823⟩,⟨⟨Z178,Z4004,Z178,Z178⟩,Z985,(R u101 (R Z1904 u69 69) 101),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z469,Z4080,Z469,Z469⟩,(R u121 Z1268 121),Z2219,Z3550⟩,⟨Z596,(R u85 Z1481 85),Z2420,Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3931,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R u1 Z847 1) 21),Z1750,(R u121 Z2940 121)⟩,⟨⟨Z285,Z4024,Z285,Z285⟩,(R u21 Z1052 21),(R u37 Z1972 37),Z3339⟩,⟨⟨Z491,Z4101,Z491,Z491⟩,(R Z1337 u122 122),Z2264,Z3608⟩,⟨(R u79 Z656 79),Z1529,(R u57 Z2490 57),Z3787⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3950,(R u1 Z92 1),(R u1 Z92 1)⟩,Z908,Z1785,(R u128 (R u116 Z3083 116) 128)⟩,⟨⟨(R u79 Z335 79),Z4042,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1107 85),(R u57 Z2067 57),Z3428⟩,⟨⟨Z515,Z4119,Z515,Z515⟩,Z1388,(R u101 Z2317 101),Z3645⟩,⟨(R u79 Z754 79),(R Z1574 u15 15),Z2607,Z3840⟩⟩,⟨⟨⟨Z150,Z3988,Z150,Z150⟩,Z944,(R Z1840 u44 44),(R u62 (R u46 Z3178 46) 62)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4060,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,Z1187,(R (R Z2141 u44 44) u58 58),Z3505⟩,⟨⟨Z547,Z4141,Z547,Z547⟩,Z1432,Z2383,Z3707⟩,⟨(R u79 Z776 79),Z1608,(R u120 (R u116 Z2690 116) 120),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3918,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u79 Z813 79),Z1723,(R u57 Z2923 57)⟩,⟨⟨Z182,Z4008,Z182,Z182⟩,Z995,(R u46 (R u37 Z1910 37) 46),Z3319⟩,⟨⟨Z473,Z4084,Z473,Z473⟩,(R u121 Z1280 121),Z2250,Z3566⟩,⟨Z612,Z1500,(R u79 Z2426 79),Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3935,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R u65 Z873 65) 85),Z1755,(R u121 Z2944 121)⟩,⟨⟨Z289,Z4028,Z289,Z289⟩,(R u85 Z1061 85),(R u101 Z1997 101),Z3384⟩,⟨⟨Z497,Z4105,Z497,Z497⟩,Z1341,Z2268,Z3613⟩,⟨(R u46 Z675 46),Z1540,Z2541,Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3954,(R u65 Z116 65),(R u65 Z116 65)⟩,Z924,Z1800,Z3105⟩,⟨⟨(R Z349 u69 69),(R Z4047 u60 60),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1129,(R u57 Z2080 57),Z3434⟩,⟨⟨Z522,Z4125,Z522,Z522⟩,Z1392,(R u62 (R u46 Z2335 46) 62),Z3654⟩,⟨(R u79 Z762 79),Z1584,(R (R Z2618 u52 52) u59 59),Z3866⟩⟩,⟨⟨⟨Z156,Z3992,Z156,Z156⟩,Z956,Z1859,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4066,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1196,(R (R Z2168 u110 110) u122 122),Z3510⟩,⟨⟨Z554,Z4147,Z554,Z554⟩,Z1436,Z2390,Z3715⟩,⟨Z791,(R (R Z1631 u28 28) u64 64),(R u116 Z2697 116),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3923,(R u65 Z31 65),(R u65 Z31 65)⟩,Z817,Z1727,(R u57 Z2927 57)⟩,⟨⟨Z187,Z4016,Z187,Z187⟩,(R (R Z1013 u28 28) u52 52),(R (R (R Z1957 u104 104) u110 110) u118 118),Z3325⟩,⟨⟨Z479,Z4088,Z479,Z479⟩,(R (R Z1310 u28 28) u58 58),Z2254,Z3572⟩,⟨Z616,Z1511,Z2435,Z3775⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3942,(R u65 Z68 65),(R u65 Z68 65)⟩,Z895,Z1761,(R u121 Z3028 121)⟩,⟨⟨(R Z296 u69 69),Z4034,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1069 85),Z2018,Z3395⟩,⟨⟨Z501,Z4109,Z501,Z501⟩,(R (R Z1363 u28 28) u59 59),Z2273,Z3617⟩,⟨Z698,Z1553,(R (R Z2562 u52 52) u58 58),Z3820⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3960,(R u65 Z127 65),(R u65 Z127 65)⟩,Z929,Z1810,(R u57 Z3117 57)⟩,⟨⟨Z372,Z4052,Z372,Z372⟩,(R u21 Z1140 21),(R u121 Z2096 121),Z3443⟩,⟨⟨(R Z538 u15 15),(R Z4130 u60 60),(R Z538 u15 15),(R Z538 u15 15)⟩,Z1423,(R u62 (R u46 Z2343 46) 62),Z3661⟩,⟨(R u79 Z766 79),(R u79 Z1591 79),(R u116 Z2677 116),Z3875⟩⟩,⟨⟨⟨Z160,Z3996,Z160,Z160⟩,Z967,(R u101 Z1889 101),(R Z3263 u119 119)⟩,⟨⟨(R u65 Z440 65),Z4070,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,Z2185,Z3517⟩,⟨⟨Z558,Z4153,Z558,Z558⟩,Z1440,(R Z2408 u15 15),Z3721⟩,⟨Z796,(R u128 Z1648 128),(R u37 (R u21 Z2719 21) 37),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3927,(R u1 Z37 1),(R u1 Z37 1)⟩,Z829,Z1734,(R u121 Z2936 121)⟩,⟨⟨Z193,Z4020,Z193,Z193⟩,(R u116 Z1031 116),(R u37 Z1961 37),Z3333⟩,⟨⟨Z484,Z4093,Z484,Z484⟩,(R (R Z1314 u28 28) u58 58),Z2260,Z3578⟩,⟨(R u79 Z647 79),(R u62 Z1516 62),(R (R Z2460 u44 44) u64 64),Z3782⟩⟩,⟨⟨⟨Z87,Z3946,Z87,Z87⟩,Z899,Z1773,(R u121 Z3038 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4038,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1078 21),Z2029,Z3420⟩,⟨⟨Z505,Z4115,Z505,Z505⟩,(R Z1367 u59 59),(R u46 (R u37 Z2278 37) 46),Z3632⟩,⟨(R Z720 u110 110),Z1560,(R (R Z2567 u52 52) u58 58),Z3825⟩⟩,⟨⟨⟨Z139,Z3984,Z139,Z139⟩,Z933,Z1817,(R u121 Z3144 121)⟩,⟨⟨(R Z400 u88 88),Z4056,(R Z400 u88 88),(R Z400 u88 88)⟩,(R u85 Z1166 85),(R u121 Z2109 121),Z3491⟩,⟨⟨(R u79 Z543 79),Z4135,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1428,(R u62 (R u46 Z2348 46) 62),Z3670⟩,⟨(R u79 Z772 79),Z1597,(R u120 (R u116 Z2684 116) 120),Z3879⟩⟩,⟨⟨⟨Z173,Z4000,Z173,Z173⟩,Z979,(R u101 Z1894 101),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z460,Z4074,Z460,Z460⟩,(R u57 Z1248 57),(R (R Z2194 u44 44) u59 59),Z3524⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4161,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u21 Z1449 21),Z2414,Z3749⟩,⟨(R u79 Z805 79),(R u37 (R u1 Z1672 1) 37),(R u62 Z2770 62),Z3905⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
