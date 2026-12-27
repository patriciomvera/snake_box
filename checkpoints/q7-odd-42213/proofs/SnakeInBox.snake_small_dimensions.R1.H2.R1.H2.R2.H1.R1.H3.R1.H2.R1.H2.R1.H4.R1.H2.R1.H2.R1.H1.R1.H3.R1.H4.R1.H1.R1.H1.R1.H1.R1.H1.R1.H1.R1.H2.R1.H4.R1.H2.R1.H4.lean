import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046683768) (lf 57349) (lf 57349)) (lf 1433647) (lf 53331750412305) (lf 3219847)) (node (lf 11745222791) (lf 32988905898004) (lf 12913288357382577635406) (lf 3244363)) (node (lf 999887088542466190) (lf 1135011022429913260) (lf 15638257833) (lf 1335392)) (node (lf 100616656707719) (lf 11953940561512599404548) (lf 2007251) (lf 15772155968))) (node (node (lf 1089541) (lf 16040583343) (lf 50583239802948) (lf 3293463)) (node (lf 14161207443) (lf 30239925518358) (lf 1876069) (lf 3178861)) (node (lf 303139) (lf 12953575607) (lf 68726792429613) (lf 100066832859176)) (node (lf 468400752277372964) (lf 1630345) (lf 8523849851) (lf 983107))) (node (node (lf 4764803079) (lf 11879702673) (lf 8255135771) (lf 3162411)) (node (lf 1252030384766599174) (lf 12819341499) (lf 9003074085041038983332) (lf 3309947)) (node (lf 55528894275589) (lf 35738356162593) (lf 13503516619794991923246) (lf 12080144436)) (node (lf 368675) (lf 1794243) (lf 68727664902204) (lf 15301640278))) (node (node (lf 1122439) (lf 3691405331) (lf 68725987057741) (lf 3309887)) (node (lf 4093911067) (lf 68723839311925) (lf 9076870068535266394278) (lf 11274616867)) (node (lf 8412526040113556504708) (lf 9445602264933595480224) (lf 1153052362330144976) (lf 12214599734)) (node (lf 1417261) (lf 6376005711) (lf 69827176415294) (lf 15772450916)))) (node (node (node (lf 155655) (lf 4228243495) (lf 1712335) (lf 3293443)) (node (lf 2951623176328392572936) (lf 1098981675319574692) (lf 53332690051153) (lf 3293521)) (node (lf 999903581216882830) (lf 35738356211759) (lf 1908905) (lf 15436374118)) (node (lf 127005875364007) (lf 56630687948871) (lf 2023603) (lf 688195))) (node (node (lf 4630618117) (lf 26941189333009) (lf 52232641470487) (lf 3211553)) (node (lf 3556941843) (lf 1107989974220161174) (lf 57731139018789) (lf 3342701)) (node (lf 1351843) (lf 17114341567) (lf 16980484325) (lf 11274977320)) (node (lf 97318121824421) (lf 1044949476048404616) (lf 8523833403) (lf 17046683715))) (node (node (lf 10134560903) (lf 12953460909) (lf 14967070875) (lf 3309867)) (node (lf 1237127) (lf 12819325083) (lf 61029808365639) (lf 92368640737296)) (node (lf 99517413531813) (lf 35738289143840) (lf 16040911023) (lf 12080382004)) (node (lf 876591) (lf 6241787981) (lf 9445872513900345131228) (lf 983126))) (node (node (lf 11342520453) (lf 12148170899) (lf 6241820749) (lf 3195205)) (node (lf 6241624091) (lf 4094074925) (lf 9076870067985174806694) (lf 12214255651)) (node (lf 56628003282983) (lf 565315) (lf 1153052362061512880) (lf 15772074038)) (node (lf 4094009381) (lf 5302181903) (lf 9445881521099733975230) (lf 15435915366)))) (node (node (node (lf 1335429) (lf 7449468943) (lf 5839167571) (lf 3178761)) (node (lf 7674638256168252850312) (lf 1098981675319459988) (lf 436900847076114464) (lf 3318163)) (node (lf 6510092321) (lf 69823216672815) (lf 876643) (lf 1925283)) (node (lf 8486322024707295297670) (lf 12027736546106338197510) (lf 9224480056518695862450) (lf 786499))) (node (node (lf 10000343173) (lf 35737416605713) (lf 47834259308566) (lf 3309861)) (node (lf 5704425477) (lf 4228358203) (lf 468429893160960036) (lf 3309935)) (node (lf 1351717) (lf 12819292335) (lf 16980484269) (lf 126455112319016)) (node (lf 128104984289445) (lf 745551) (lf 16980598971) (lf 15301640276))) (node (node (lf 11208417415) (lf 11879653521) (lf 53332555817045) (lf 3309873)) (node (lf 12282159239) (lf 35738222026805) (lf 495453140528414790) (lf 9664380944)) (node (lf 125906229469349) (lf 106115691421873) (lf 140203773452463) (lf 15772057652)) (node (lf 1532077) (lf 5167947789) (lf 9335178535360133824700) (lf 15435874400))) (node (node (lf 1140957189) (lf 1482805) (lf 53332690034775) (lf 3162439)) (node (lf 4093812749) (lf 106115557187765) (lf 66527500754985) (lf 548899)) (node (lf 56628540203047) (lf 1614019) (lf 1007667) (lf 12885450816)) (node (lf 11879686309) (lf 4058707078566841466894) (lf 17249067261) (lf 139653412798566)))) (node (node (node (lf 1597575) (lf 12819226791) (lf 5839151123) (lf 3244303)) (node (lf 3422740499) (lf 30239992635415) (lf 1859683) (lf 3228003)) (node (lf 1581217) (lf 106115691405495) (lf 1925347) (lf 16912769148)) (node (lf 57727112241189) (lf 14027382981) (lf 17114783975) (lf 876611))) (node (node (lf 11074183301) (lf 106114751783081) (lf 6241869907) (lf 3227943)) (node (lf 12147925125) (lf 4228341787) (lf 9003074085041039229092) (lf 3187075)) (node (lf 55528894308389) (lf 9371810785588751548590) (lf 9298226494919463764140) (lf 138549740404776)) (node (lf 1044928033423917192) (lf 1679555) (lf 2072701) (lf 983124))) (node (node (lf 1122313) (lf 3691421747) (lf 6241869909) (lf 3326259)) (node (lf 1270064576834265106) (lf 68723570860085) (lf 495452590436827174) (lf 15771762704)) (node (lf 125905692565637) (lf 141300197728433) (lf 17248919761) (lf 105565330604086)) (node (lf 1925295) (lf 13758931085) (lf 69827243532351) (lf 16912449632))) (node (node (lf 112161729912964) (lf 32988906012708) (lf 69825498701903) (lf 3293511)) (node (lf 414364153214566412) (lf 139101174472885) (lf 15638257893) (lf 1335380)) (node (lf 88859811120685952352403462) (lf 1613893) (lf 67076786634802) (lf 12885688384)) (node (lf 11611185293) (lf 13893165199) (lf 141304291885248) (lf 16913358972))))) (node (node (node (node (node (lf 155653) (lf 139654889193596) (lf 155653) (lf 155653)) (lf 3288719399) (lf 53331750395921) (lf 3227907)) (node (lf 927837190414786694) (lf 99517816152213) (lf 17114587355) (lf 3293515)) (node (lf 999903581619568790) (lf 1564735) (lf 1908965) (lf 15301640227)) (node (lf 127005875314855) (lf 15369609413) (lf 2007219) (lf 12885884992))) (node (node (lf 1409359877) (lf 8781505959783715618958) (lf 50583239802900) (lf 3326231)) (node (lf 14161240211) (lf 34088551759894) (lf 59930162520133) (lf 3195245)) (node (lf 319523) (lf 140200686117047) (lf 68726792233005) (lf 105564391079976)) (node (lf 468396903785332744) (lf 1712325) (lf 8389615707) (lf 1597560))) (node (node (lf 2617434119) (lf 106114751766697) (lf 4501428942933745877018) (lf 3195179)) (node (lf 1252047976952643590) (lf 12685107379) (lf 1892455) (lf 3342715)) (node (lf 88253503491431971867082756) (lf 35738221944865) (lf 13503584176538449985582) (lf 13087703092)) (node (lf 483373) (lf 1925339) (lf 68727664771132) (lf 15435874390))) (node (node (lf 11342520455) (lf 92484965266054652776169490) (lf 6510321741) (lf 3326271)) (node (lf 1812111373) (lf 4362575917) (lf 8781695141208057757862) (lf 11275624488)) (node (lf 1368103) (lf 1153027620231053472) (lf 1153052362330144944) (lf 125356540198966)) (node (lf 3288703013) (lf 7449747535) (lf 69826371108926) (lf 15301804132)))) (node (node (node (lf 286727) (lf 7449468967) (lf 1712333) (lf 3318163)) (node (lf 2951695233922430500872) (lf 1098981675319574676) (lf 53332690051105) (lf 3342673)) (node (lf 1318945) (lf 69823350956087) (lf 1925227) (lf 876579)) (node (lf 127005875298439) (lf 56630151012359) (lf 2056419) (lf 1597524))) (node (node (lf 2483200005) (lf 35737416622097) (lf 52232641372183) (lf 3178789)) (node (lf 5704425491) (lf 1107986125593821334) (lf 59930162274341) (lf 3162479)) (node (lf 1368227) (lf 12819325111) (lf 15906676941) (lf 11274993704)) (node (lf 97318121824393) (lf 647245) (lf 114248139091603012690067514) (lf 17047249022))) (node (node (lf 11208302727) (lf 11879686289) (lf 14698569883) (lf 3326251)) (node (lf 1499287) (lf 16845889723) (lf 61029808365607) (lf 98965710602256)) (node (lf 95119098552453) (lf 292768064666468384) (lf 17114718415) (lf 125356405981236)) (node (lf 876603) (lf 7315529805) (lf 9445872513900345131196) (lf 16912449622))) (node (node (lf 11342585993) (lf 12550856883) (lf 8389369941) (lf 3227973)) (node (lf 4093911061) (lf 68723570810925) (lf 1908841) (lf 12215148598)) (node (lf 30239321546759) (lf 581699) (lf 1153051262549885104) (lf 12214796342)) (node (lf 7315234853) (lf 7449862223) (lf 9445881521099197104318) (lf 15772467302)))) (node (node (node (lf 1597573) (lf 11879702695) (lf 6107603027) (lf 3211529)) (node (lf 7674638256168252833928) (lf 1499191) (lf 53332622934048) (lf 3342687)) (node (lf 53330676293649) (lf 11732417495893935570990) (lf 1007723) (lf 983075)) (node (lf 1384489) (lf 15503843527) (lf 16980549861) (lf 1597536))) (node (node (lf 11074084997) (lf 35737416572945) (lf 51682885550102) (lf 3326245)) (node (lf 5704687637) (lf 4094124083) (lf 486444291670442020) (lf 3342703)) (node (lf 29140078370853) (lf 140200551833775) (lf 15906480301) (lf 11275165736)) (node (lf 792726454291169416) (lf 876623) (lf 17114816731) (lf 15435874388))) (node (node (lf 13355901063) (lf 12953460881) (lf 68725987057755) (lf 3227955)) (node (lf 1319061) (lf 4362575931) (lf 495453140528414758) (lf 9664462864)) (node (lf 125905424130181) (lf 106115691323553) (lf 16040960209) (lf 12080578612)) (node (lf 1925293) (lf 7315628109) (lf 9445872510601273245884) (lf 876640))) (node (node (lf 3020038157) (lf 33538661834773) (lf 69825498701915) (lf 3211591)) (node (lf 6241296397) (lf 139101174472891) (lf 66527500738601) (lf 1597475)) (node (lf 56628540137479) (lf 1630403) (lf 811091) (lf 13087801408)) (node (lf 12685025453) (lf 14027448519) (lf 141304359002305) (lf 983147)))) (node (node (node (lf 1335443) (lf 11745419407) (lf 14698569875) (lf 3211543)) (node (lf 3025491222364862709779) (lf 34638307581975) (lf 6913040483) (lf 3309923)) (node (lf 12953329809) (lf 12953575611) (lf 2056427) (lf 17046683683)) (node (lf 26940786663433) (lf 1630405) (lf 17114783927) (lf 1925187))) (node (node (lf 13221798021) (lf 11879702697) (lf 8255152219) (lf 3260711)) (node (lf 1237015) (lf 8254906427) (lf 8707908163813707907236) (lf 3195259)) (node (lf 55528088969221) (lf 1581121) (lf 1957999) (lf 139649252048936)) (node (lf 1044931881915957384) (lf 1925325) (lf 68727732019293) (lf 16912449620))) (node (node (lf 1188959098322862084) (lf 3959857203) (lf 53332555767885) (lf 3211583)) (node (lf 14698373275) (lf 8389107771) (lf 131407277777063) (lf 9664659472)) (node (lf 125906229436549) (lf 869299194305052832) (lf 17248919729) (lf 13087719478)) (node (lf 1532067) (lf 15906611405) (lf 69826438225983) (lf 17046683744))) (node (node (lf 1216014783430647814) (lf 32988906012692) (lf 69825364451415) (lf 3342663)) (node (lf 14966595735) (lf 139101174472877) (lf 128108608659625) (lf 704547)) (node (lf 100617059377319) (lf 55531042086981) (lf 2023669) (lf 125357211287616)) (node (lf 15906218149) (lf 16040845519) (lf 3162371) (lf 17046683755))))) (node (node (node (node (lf 286725) (lf 4228259887) (lf 1513262256791076940) (lf 3252619)) (node (lf 1187857) (lf 103915996881045) (lf 17114587343) (lf 3342667)) (node (lf 999903581619568782) (lf 35738356244535) (lf 15638241449) (lf 15302156388)) (node (lf 127004935774343) (lf 15369543813) (lf 2056439) (lf 138551351017536))) (node (node (lf 2483101701) (lf 1450033) (lf 46734747664404) (lf 3244315)) (node (lf 7748434236364146507923) (lf 855784546461073558) (lf 55531981545509) (lf 3244397)) (node (lf 417827) (lf 12953575599) (lf 13429720636300764741676) (lf 11274838056)) (node (lf 468400752277372936) (lf 14027366537) (lf 8389615675) (lf 16912449603))) (node (node (lf 4764917767) (lf 11879686313) (lf 14967087323) (lf 3244331)) (node (lf 1237139) (lf 12685107355) (lf 61029942616135) (lf 9663963152)) (node (lf 88255274378863047984037892) (lf 292768064666468384) (lf 17114718439) (lf 12080283700)) (node (lf 385059) (lf 1053962173398220994) (lf 563017030879117372) (lf 876630))) (node (node (lf 11342520453) (lf 12282405043) (lf 8389402717) (lf 3350935)) (node (lf 4093861909) (lf 68723839311917) (lf 9076843046387410583718) (lf 12080021539)) (node (lf 30239724216359) (lf 1153027620096835744) (lf 1071986469257216176) (lf 126456051843126)) (node (lf 4094042157) (lf 6375989319) (lf 9445881521099734106334) (lf 138553766936676)))) (node (node (node (lf 9518817198302440767492) (lf 4228243471) (lf 1712273) (lf 3326211)) (node (lf 2951695242168969052172) (lf 1098977826827436180) (lf 53332689952801) (lf 3211615)) (node (lf 4362346513) (lf 69823350956079) (lf 893035) (lf 1925155)) (node (lf 6715398561535624495238) (lf 56630687883271) (lf 2056371) (lf 704579))) (node (node (lf 4630683653) (lf 35737416605737) (lf 51682885648454) (lf 3195173)) (node (lf 46732801122323) (lf 1107989974220062870) (lf 486445941139456068) (lf 3211631)) (node (lf 1466531) (lf 140200551866551) (lf 15906676909) (lf 11275075624)) (node (lf 128104984289447) (lf 745549) (lf 17114833147) (lf 704596))) (node (node (lf 11208351879) (lf 106114751733905) (lf 16846119067) (lf 3178801)) (node (lf 12282159239) (lf 9224227824150620029082) (lf 56631493189671) (lf 13087408144)) (node (lf 125905692598437) (lf 35738289045536) (lf 17114718383) (lf 126455917625396)) (node (lf 10994736881380318609442) (lf 6241755205) (lf 9445872513900345000124) (lf 17046683734))) (node (node (lf 1187977) (lf 12282388627) (lf 14832845004) (lf 3293509)) (node (lf 6241394709) (lf 8389107765) (lf 66527500755045) (lf 12885426211)) (node (lf 56628540153895) (lf 680003) (lf 1007715) (lf 138550679928886)) (node (lf 7315365933) (lf 6375989263) (lf 9445881518900173848766) (lf 15436021862)))) (node (node (node (lf 1204359) (lf 12819243183) (lf 5704933395) (lf 3326217)) (node (lf 1543675923) (lf 34638307680295) (lf 53332622835744) (lf 3162467)) (node (lf 1297089473536073744) (lf 11732696719620923932718) (lf 1941739) (lf 1335416)) (node (lf 26940786663461) (lf 15503777927) (lf 16980549813) (lf 15302418532))) (node (node (lf 11074117765) (lf 11215841098488869093392) (lf 1794139) (lf 3162407)) (node (lf 46732801122309) (lf 8254890043) (lf 486445941139210276) (lf 3252619)) (node (lf 55528357437477) (lf 17114325175) (lf 139104127590605) (lf 15771959336)) (node (lf 1044931881915957412) (lf 876635) (lf 17114816699) (lf 876628))) (node (node (lf 13356032135) (lf 7084346957107568115856) (lf 6510321755) (lf 3277107)) (node (lf 87970997764232) (lf 68723839311931) (lf 468430992672604198) (lf 125353990062096)) (node (lf 99517413499013) (lf 141300197744817) (lf 16040960177) (lf 138550545711156)) (node (lf 1433763) (lf 14832771277) (lf 2089087) (lf 1925216))) (node (node (lf 95117487743109) (lf 29140480991253) (lf 53332690001999) (lf 3227975)) (node (lf 6241624085) (lf 139100906021045) (lf 1621353597059760168) (lf 1335363)) (node (lf 88858040197222780681601030) (lf 1728707) (lf 811059) (lf 12885590080)) (node (lf 15906250925) (lf 16040730831) (lf 17249067201) (lf 1925240)))) (node (node (node (lf 1597587) (lf 16040452263) (lf 119860928987282) (lf 3227927)) (node (lf 10134659219) (lf 34088551858214) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 12953329809) (lf 140200686117051) (lf 1941613) (lf 17046986878)) (node (lf 57727649128487) (lf 1712327) (lf 16577781943) (lf 1597547))) (node (node (lf 7231862348606289805445) (lf 106114751783057) (lf 6376087635) (lf 3309863)) (node (lf 47832446984211) (lf 8254873627) (lf 9003056068993060733092) (lf 3219847)) (node (lf 55528894341157) (lf 35738356260913) (lf 69826438291535) (lf 100067638165556)) (node (lf 1044931881915941000) (lf 1695939) (lf 68726792364093) (lf 17046683732))) (node (node (lf 9731907719) (lf 3557187603) (lf 68725987057749) (lf 3244351)) (node (lf 119859250946194) (lf 35738221977645) (lf 135805189808295) (lf 138548129792016)) (node (lf 6641602578041397330052) (lf 1153027620231151792) (lf 17248886961) (lf 12214501430)) (node (lf 1925307) (lf 15906480269) (lf 69827176546398) (lf 126459138850916))) (node (node (lf 9731956871) (lf 29140413874196) (lf 69825364418639) (lf 3162443)) (node (lf 12819030159) (lf 139100905971885) (lf 1908967) (lf 1335382)) (node (lf 96218610196615) (lf 55531042021381) (lf 2056437) (lf 126456722931776)) (node (lf 12684992653) (lf 14966972559) (lf 3187075) (lf 17047576702))))) (node (node (node (node (lf 548869) (lf 7449485359) (lf 1513254010252525584) (lf 3260675)) (node (lf 26940249612297) (lf 846776247694688404) (lf 139652943790286) (lf 3178833)) (node (lf 999903581619536014) (lf 69823350956091) (lf 15638241449) (lf 15435874339)) (node (lf 100617059360903) (lf 1630279) (lf 2023651) (lf 139650862661696))) (node (node (lf 4630585349) (lf 35737416622121) (lf 50583239688212) (lf 3277083)) (node (lf 1220629) (lf 1107989974220161190) (lf 59930430971973) (lf 3309933)) (node (lf 811043) (lf 140200686117039) (lf 13429788191944845393964) (lf 13087604776)) (node (lf 468400752277356552) (lf 1908873) (lf 8523833435) (lf 16913031292))) (node (node (lf 4765048839) (lf 106114751766673) (lf 16846135515) (lf 3260715)) (node (lf 12282159251) (lf 16845873339) (lf 57731273252903) (lf 10939924496)) (node (lf 88255274414894044026257412) (lf 35738289143856) (lf 16040911055) (lf 12080300084)) (node (lf 483375) (lf 5436448837) (lf 68726725247036) (lf 1925206))) (node (node (lf 1122437) (lf 12550840499) (lf 68725718556749) (lf 3178821)) (node (lf 6241345557) (lf 8389140541) (lf 9076870068535266164902) (lf 12080930868)) (node (lf 25841275035655) (lf 1597507) (lf 1153052362329948336) (lf 12214689846)) (node (lf 7315267629) (lf 7449731143) (lf 9445881521099734106302) (lf 139653278580836)))) (node (node (node (lf 1106053) (lf 7449600047) (lf 1728595) (lf 3350935)) (node (lf 7674638247921714299016) (lf 9002857884217955877012) (lf 53332622934096) (lf 3277151)) (node (lf 6509830161) (lf 69823216705591) (lf 909419) (lf 1335403)) (node (lf 8486285992611741450374) (lf 12027664488512300269574) (lf 1859763) (lf 1597526))) (node (node (lf 4630814725) (lf 26941055115281) (lf 51682885648406) (lf 3227941)) (node (lf 3556941829) (lf 9076653868811560468630) (lf 486445941139456036) (lf 3285391)) (node (lf 1859747) (lf 17114325179) (lf 16980484301) (lf 125355600674856)) (node (lf 97318121808009) (lf 876621) (lf 16980599003) (lf 786516))) (node (node (lf 13355835527) (lf 12953460905) (lf 1810525) (lf 3211569)) (node (lf 12282159251) (lf 1548349) (lf 61029808136231) (lf 9664364560)) (node (lf 99517145063557) (lf 35738154827808) (lf 140203773452495) (lf 12080472116)) (node (lf 1433773) (lf 7315497029) (lf 9445872513899808129212) (lf 15301640288))) (node (node (lf 1384585) (lf 12550824083) (lf 1826911) (lf 3342661)) (node (lf 6241624097) (lf 8389107757) (lf 57731273498665) (lf 12886237248)) (node (lf 56627600613383) (lf 811075) (lf 1007699) (lf 139650191573046)) (node (lf 3984766962290204639244) (lf 7449731087) (lf 9408965512754617893054) (lf 138553901154406)))) (node (node (node (lf 1335431) (lf 16040468655) (lf 6107619411) (lf 3211535)) (node (lf 3422724115) (lf 34638307680279) (lf 53332488618016) (lf 3195235)) (node (lf 1319057) (lf 11732696719070832541742) (lf 1958123) (lf 16912449571)) (node (lf 22542605918217) (lf 1035941177349128326) (lf 16443547829) (lf 15436636262))) (node (node (lf 13221601413) (lf 11215908654132681342992) (lf 6376104027) (lf 3211559)) (node (lf 12147925139) (lf 4228341811) (lf 9003074085041039229124) (lf 3162491)) (node (lf 29139809902597) (lf 17114325167) (lf 139104127590573) (lf 11275272232)) (node (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 16846119099) (lf 1925204))) (node (node (lf 7305658333200028598407) (lf 1466419) (lf 68725718605909) (lf 3309875)) (node (lf 1269787) (lf 4094124085) (lf 495453140528185382) (lf 126453501706256)) (node (lf 125906229502117) (lf 106115557105825) (lf 17248936113) (lf 139650057355316)) (node (lf 1532079) (lf 15906513101) (lf 69827243663423) (lf 983136))) (node (node (lf 112161729937549) (lf 33538661720085) (lf 69825498701911) (lf 3260743)) (node (lf 414364153214615564) (lf 106115557138605) (lf 15638257893) (lf 688163)) (node (lf 88859811084653856798556166) (lf 1859779) (lf 679987) (lf 12885606464)) (node (lf 12684992677) (lf 14966972615) (lf 17249050817) (lf 16912449643)))) (node (node (node (lf 873787397950718084) (lf 12819226767) (lf 51132995510293) (lf 3277079)) (node (lf 14161191059) (lf 34088551858198) (lf 15504023779) (lf 3342697)) (node (lf 1335331) (lf 106115691372719) (lf 68726792429645) (lf 98967321215016)) (node (lf 57727649128485) (lf 1908935) (lf 2056315) (lf 1925315))) (node (node (lf 1543577607) (lf 12953460911) (lf 8255168603) (lf 3326247)) (node (lf 47832446984199) (lf 4501284810151336230938) (lf 9003074083391570215076) (lf 3277179)) (node (lf 55528357404677) (lf 35738356260897) (lf 69826438291503) (lf 105565196386356)) (node (lf 385069) (lf 1925327) (lf 68727664902236) (lf 786518))) (node (node (lf 11342520455) (lf 3959873587) (lf 6510321749) (lf 3277119)) (node (lf 2214813717) (lf 4362575925) (lf 9076870068535266394310) (lf 139647641436176)) (node (lf 8412490009117514285188) (lf 1153027620231151776) (lf 17248690353) (lf 12214517814)) (node (lf 1053944579064430754) (lf 5436465223) (lf 69827176546366) (lf 15301697636))) (node (node (lf 11745239183) (lf 270245118056103956) (lf 12913288357932669026382) (lf 3195211)) (node (lf 855771900466610318) (lf 1135012671898730668) (lf 15638257833) (lf 786467)) (node (lf 127005338443943) (lf 11953868503918561476612) (lf 2007267) (lf 12885778496)) (node (lf 15906349229) (lf 1712209) (lf 3195139) (lf 16912449656))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10b22d5c5130b55 0xab2402c38908ea 0xa42152c2a50b12 0xaa2143c2870b06) (w 0x16842f042ad84ca 0x2026208842e900f 0x202e2df856f0841 0xc7618e832703bd)) (q (w 0xea2406c56f0bc1 0x15f42e7480f8a02 0x15fc26045cf8ba6 0x59414e44bb8976) (w 0x19140a281cd0622 0x180c2fe86050c56 0x1382260c00d0bf6 0xa7a2e9c5890b1e))) (q (q (w 0x15dc21748118ae2 0x205612c829e9027 0x7a40bc4110845 0xa2a40cc0c50192) (w 0x9ac06e481b8af6 0x1abc31d481d84da 0x1d54294874a8c77 0x1eec29487b0903f)) (q (w 0x208e2ca87fe9043 0xc6e18d832503bd 0x1732192c49b09a1 0x10b2412c5ad0be6) (w 0x1af433f48278822 0x1ec1db86171053 0x3fa003c0070002 0x1654412482b8652)))) (q (q (q (w 0xcdc0ef482d85f2 0x20c619a82a4905f 0x20ce2cd83350551 0x36241ac529096d) (w 0x177215ec441057a 0x20de21684418ade 0x172a415c1191055 0x1f840ef48398b5a)) (q (w 0x20ee094814902a2 0x1f3a41ec30b0bc1 0x186c060483f89da 0x210e30d80c29083) (w 0x9f2422c24303bd 0x14a42e7484784b2 0x182e30586209093 0xedc32486910d05))) (q (q (w 0x15340ef4621839a 0x1d4a426c5171097 0xfbc41b484f8b2a 0x93c1ae43ef87d2) (w 0x21462a68562906f 0x214e2ca82f90b99 0x215608c832906c5 0x192e0e6860f0c95)) (q (w 0xa9242bc59b0551 0xc741ae48598302 0x12c242dc2f90292 0x16c40ef485d8aea) (w 0x187635a861c90bf 0x188a430c2650515 0x218e06086238c1e 0x7a432c1f103bd))))) (q (q (q (q (w 0x12523d1c7150f46 0x1674273486788ee 0x5ec15248698306 0x21b619681de90d7) (w 0x21be094812b0371 0x1092438c51d0b9d 0x169c2f048738822 0x21de08c80d490eb)) (q (w 0xaaa43cc50910dd 0x19240e6487b8b36 0x14040c281ba8c93 0x21fe12281bc90fb) (w 0x220612181490379 0x2062441c24f06c5 0x2062442c6fd0f1e 0x158a40cc78b0df2))) (q (q (w 0x221e28481bd03f6 0x2226284824f0375 0x170a445c2df04f5 0x9ea446c46505da) (w 0x111c2c8488f84b2 0x22462d085c2888f 0x121a449c30b0539 0x16dc2c844498892)) (q (w 0x225617682788b6f 0xa7244bc5710b85 0x11dc21648998606 0xedc41486ac9137) (w 0x68244fc541113b 0x15c441e48a18262 0xb7c1a748a39126 0x229e2d685e4914b)))) (q (q (q (w 0x1914454c6b50c05 0xbf40ef48ab801a 0x22a434048ad85ea 0x68a454c3b7001a) (w 0x180442048af805e 0x9e2300c00d0bfe 0x1ad434048b184b2 0x22d6208889a9167)) (q (w 0x12da45bc113092d 0xb3c14545358a6a 0x22ee12c829c9173 0x183245ec1390961) (w 0x29c213460d8c1e 0x10842b984ac8c1f 0xcac0fb81de917f 0x994156828d0516))) (q (q (w 0x230e13585909183 0x77a462c1390341 0xc2c45d48c784d6 0x232e05984229193) (w 0x15c414e48cd88be 0x234617085c2919f 0x158c1f985330789 0x179a1f9c3730ad2)) (q (w 0x16d40ef4533866a 0x2356170834e91a7 0x16fa46bc3ff092d 0x117446848d98b42) (w 0x180c00648d18b42 0x15dc21146038c0a 0x864109835c8c0b 0x1816302827c91b7)))))) (q (q (q (q (q (w 0x158c2b483d70a71 0x23761bc84268a73 0x16fa46fc64b0d65 0x235c2b248e1879e) (w 0x62446382a891c7 0x99414448e58256 0x23a60bf81de91cf 0x239a455c8ab0399)) (q (w 0x15c413d48eb82ae 0x191632281cc91db 0x16fa477c5750539 0x16fa478c4230ade) (w 0x1a041db48f38ae2 0x23d617881de8d03 0x108447bc56f0b85 0x23ee22f842691f3))) (q (q (w 0xa2a47ec5290971 0x14dc25c48ff83ee 0x240e2b885e09203 0x17ee2fe85fb0019) (w 0x205a2fec45f0845 0x117c249490588be 0x242605d8432920f 0x11bc485c3350bdd)) (q (w 0x234e28d88d2921b 0x243e2d984830bdd 0x10c2488c5ad0bcd 0xc1c46f49138822) (w 0x17742f0820f0a82 0x245612c82a091bf 0x124a48bc4770865 0x225c13d491988ee)))) (q (q (q (w 0x22362d0888c9237 0x17ba48ec0bb020d 0x2cc482491f865e 0x248e06580d49243) (w 0x2472492c0bb01a9 0x9ea48ec43108de 0x29c21149278166 0x24ae22e85c29253)) (q (w 0x1a32496c233069d 0x120624083b71052 0x20a414c5b5123d 0x15bc216491f8436) (w 0x24c60888492925f 0x171a47ac2f711e9 0x28420e49338a3a 0x24de0988280926b))) (q (q (w 0x12ba49cc46b0b85 0x205a49dc27d0aea 0x24fe059893d88d6 0xf5e2b483d70ac5) (w 0x14643cf89350b21 0x23d249ac51b0786 0x25061b1835f047a 0x172c1af85370639)) (q (w 0xa2229bc5ad05f2 0x7d42e5858d03e2 0x251611f83629287 0x108a4a3c07f0121) (w 0x15440ef494988d6 0xbe43fc88f49297 0x253e053828a929b 0xd924a8c24903bd))))) (q (q (q (q (w 0x1af433449538492 0x24e62d089388cd3 0x744133815f0511 0x14c02a82aa92ab) (w 0x14f429f862092af 0x256e2b984d492b3 0x254a4aec23f11e9 0x92418d495385ee)) (q (w 0x63a4afc35f06ca 0xaa40958213019a 0xe1c2744961854e 0x136c15349638a76) (w 0xd8a26dc3230bce 0x23d418d89658426 0x91c18d496785ee 0x88a4b4c35f06ca))) (q (q (w 0xc6c11e807f80fe 0x25a417b88f512ce 0x259e05d82a88447 0x29c2e6858d0515) (w 0x25ae2108425089e 0xd9418c831f12a1 0x11ac210495186be 0x25be0c482a692db)) (q (w 0xa9a4adc95b0861 0xa1a4b8c59b0646 0x172a018c0310066 0x172c3fc49738a52) (w 0x219610a886492eb 0x21924bbc0a71291 0xd94145829104ce 0x251e1ac89468523)))) (q (q (q (w 0xa224bcc31d1289 0x17924bdc57f0b1e 0x163c146497d8a8a 0xf7403c497f8afe) (w 0x1836306800c87bb 0xaaa4c0c59909c1 0xc7c47a49838316 0x2424c2c36506c6)) (q (w 0xccc436498780fa 0x165c0ad828c90db 0x262e29d85e69313 0x99415682190555) (w 0x16142d881df131b 0x264624d84d2931f 0xab24c9c59d12dd 0x23fc14649958b3a))) (q (q (w 0x265e10982a491ff 0x13524ccc86d0559 0x2634460499b8936 0x26662cd89989183) (w 0x2676191859b0559 0x77a4cfc8d30bcd 0x25224d0c2fb05e6 0x75c18049a38166)) (q (w 0x16342f341d7839e 0xc7c4cb83628603 0x269619082a4932f 0x234a4d3c5a10bbd) (w 0x26a62f685e90a9a 0xe041db88b30cd5 0x99406588328cd7 0x20a441789a89167))))))) (q (q (q (q (q (q (w 0x2542417c5990a8a 0x12fa4a8c98512ba 0x17a24aec5c90b16 0x261646981df065e) (w 0xa442c685150b95 0xa4617c835f0516 0x17ae2f585850bd9 0xe5a2f6c04d123d)) (q (w 0xdd420e439786e6 0x636095818c86eb 0x63a0c8c12b0321 0x4a40af418f8256) (w 0x576094815c82bf 0x21920b0c12902c1 0x1434293441d8252 0x149628685248a4f))) (q (q (w 0x5d240dc5891035 0x48c0bc41758246 0x5de091817682f3 0xe02131c12504c5) (w 0xdac1c7438186d2 0xe461b58390871f 0x150a0a1c1210285 0xda41bf45438a1e)) (q (w 0x1506287854086ff 0x51224ec5110939 0x4840a341458242 0x2196031887c828f) (w 0x257243ec5931201 0xbf44a149018b26 0x221e1228886923f 0xfca472c59d11c9)))) (q (q (q (w 0x76c4aa43f383a6 0x250e08d896883b7 0x136a1f7c47d07dd 0x143c4ac44db8b36) (w 0x88e08d822292ab 0x14da42dc12910b5 0x16544b545378b26 0x130609084c092b3)) (q (w 0x32304c6090019 0x181c00645ff8bfe 0x181e32081cc801b 0x732320c6430399) (w 0x194c13141cd8c8e 0x191e32a82628c87 0x98a329c65704c5 0x19f41db42638cb2))) (q (q (w 0x195e33f83b68cab 0xeda32cc683076d 0x1a6424e43b78d0a 0x19fe34e849c8cfb) (w 0x1272341c6970939 0x1a5424e46858d36 0x1a5635f85aa893b 0x16aa34bc6c30b55)) (q (w 0x1b042d546998d76 0x16ae35b85aa8d37 0x19c231ac6b90c69 0x1ae435546718d72) (w 0x181e35c86068d3b 0x127232ac6b90ca9 0x1ae42d5449d8d72 0x18b635e862c8b57))))) (q (q (q (q (w 0x17fa351c6bd0d45 0x1af432045ff8d7a 0x195e35e86568c83 0x1a62341c6bd0d05) (w 0x1ad431746998d7a 0x18e635a86388c5f 0x190a33ac6b50ce9 0x1ad433e46438d6a)) (q (w 0x19de35786768cfb 0x732006c6af0019 0x1a4433641cd8d5e 0x19e634886788cdb) (w 0x1822344c6910d11 0x1a4432c46098d22 0x198e33286628cb3 0x18fa319c6650c65))) (q (q (w 0x199430a463f8cca 0x98e33282628c2b 0x7a332c79f003d 0xdc400f43bd877a) (w 0x1a46379801e86e3 0x7a355c79d003d 0xdcc00f436786ce 0xdde1bb801e86e7)) (q (w 0x7a1dcc3b9003d 0x1c9c00f43c18782 0x1ad63ca801e8d5f 0x7a35bc78b003d) (w 0x1e9c00f46b98ee6 0x1af63d5801e8d77 0x7a35fc78f003d 0x1e5c00f46c18eb6)))) (q (q (q (w 0x1bce3c9801e8d87 0x7a393c743003d 0x741e2401f8d9a 0x4e00983c4803b) (w 0x199200cc0190789 0x47c34843c58e22 0x1a4638786aa8ccb 0xdda1b3c6f506cd)) (q (w 0x49c33f4377825e 0x1a1609386848cff 0x1a0a24ec1270939 0x49c33e4683824e) (w 0x1aae37186ae8cfb 0x1ada357c7050d69 0x1bbc35c46b58df2 0x1ae638c86ba8d6f))) (q (q (w 0x1afa35dc71d0d79 0x1bac36046bd8dfa 0x1b0638486c28d7f 0x1c9a361c7010de5) (w 0x1b1c00f46cd8dce 0x1b1e2ca891e803f 0x14da375c8e50549 0x4e449d45378be6)) (q (w 0x171c28e84be8de7 0x4e442e8278897f 0x23fc019815e8deb 0x743d14711851a) (w 0x1c9e3fa80130032 0x1d0e06680c70f45 0x1d6e0c1859d09c9 0x12e4133852d05fd)))))) (q (q (q (q (q (w 0x165c4bf8287051a 0xa323b9c50502a2 0x215a3c5c15104d2 0x2cc212478f90da) (w 0x79c1e786208f27 0x1e5625784b10a1a 0x13fc3cbc5450ac5 0x1e7e0a7828c8f3b)) (q (w 0x3e23d3c59504ca 0xcb420e407180e2 0x174c0dd81b9054e 0x60c2cd854509fe) (w 0x14b40bf88d2865b 0x15143ce85e709c2 0x1eae282849f0b32 0xa2242ec18309c1))) (q (q (w 0x76c13388e58072 0x1b1c10a81df03b7 0x247e148836506be 0x22a620a84131151) (w 0x15cc14381310961 0x24ee2138421014e 0x173c2e681f510bd 0x217e2d685e883eb)) (q (w 0x247e17c8595123d 0xa2c01c81fb02bd 0x173c2e6858d0512 0x99c0ed828a83f7) (w 0x91c11e81de83b7 0x91e181835a847b 0x264243ac47310e9 0x4840d0495d82da)))) (q (q (q (w 0xf3c21349698246 0x26ae130829e92d7 0x10824d6c4a30af1 0x11cc24949af88a2) (w 0x1dba4d9c4511363 0x26c24dac3210652 0x7c40af49b188aa 0x1e61ec8078936f)) (q (w 0xf6624d816d09a9 0x4c00c801d0d6d 0x26ee0b582a09373 0x108a02ec05d130d) (w 0x26f62e88987889e 0xd6a4dfc32906c1 0x12bc38149c18642 0x125a4e1c121024e))) (q (q (w 0x17043fb49c588ba 0x197a4e3c50d0a26 0x27261588315039a 0x15e24e5c5130b7d) (w 0x16942e149cd84be 0x177a4e8c2db139f 0x10824e9c205040e 0x20e24eac36d06d2)) (q (w 0x143c2ef49d78be6 0x1a8429349d98a26 0x79c4edc50d0caa 0x80c46789d293bb) (w 0x17d44df48cf840a 0x8dc303864c937f 0x277e01684b48c9b 0x1a1e20386550d0d))))) (q (q (q (q (w 0x149a4f0c30f0539 0x97c4f049e383ce 0xdfc306866e93c3 0x1fa1bfc369005a) (w 0x17c4453407f8662 0xcd442f49e58a8a 0x12ba4f4c5f113cf 0x87445649eb8a22)) (q (w 0x26a24f6c12b0a2e 0x17d4191835d05ee 0x27c62ba84d493df 0x27ce10282030545) (w 0x272a4fac2050539 0x126c2bc49cb8a1a 0x48c09081a293ef 0x27ee0f285c693f3))) (q (q (w 0x27f628f837b117d 0x13524ffc2d5139d 0x80c4c84a01808a 0xbe41474a03840e) (w 0x281e24d84ae940b 0x28261f283eb09a1 0x282e2ca82f910c1 0xc52500c0431401)) (q (w 0x15142b44a0d8576 0x284624d84ac941f 0xa3a4efc13b13bd 0x239a509c595115a) (w 0x12d250ac59505f2 0x1aa225ac3cd07a6 0x285e28689e30c96 0x2866289850f0bb9)))) (q (q (q (w 0xc1c50dc5a90bc1 0x1dfc41687fa943b 0x17dc3c34a1f8fee 0x17d44014a218be2) (w 0x12b2510ca210f0a 0x15142f54a2387a6 0x289e24d8a00944b 0x1772514c40d0751)) (q (w 0x28ae23c849507c6 0xdc24f5c50d13d5 0xac0d14a2d8076 0x7400c86ae945f) (w 0xf3c1db4a318026 0x27ee0f389fa9467 0x173251ac5450bdd 0x28de2ca85ad0be2))) (q (q (w 0x253617c87191299 0x26e2516c1291459 0xf2c45f49b98f02 0x144425648bf878e) (w 0x16a42ef4a398a1a 0xbf429888389477 0xf2c4054a3d8b2a 0x1a9c2924a3f878e)) (q (w 0x1502520c1ed0cb2 0x168c2e14a438d66 0x13f42a284e0948b 0x89c1168648948f) (w 0x292e186834c9493 0x29362a4818909c1 0x26a2527c5f11479 0x166c19189ef0492)))))))) (q (q (q (q (q (q (q (w 0x6435e4a518bea 0x294e3e3801d0026 0x171a52ac32106b9 0x197c18b4a578a3e) (w 0x29661678890862f 0x17a252dc3090699 0x16b42f88a3d10da 0x297e169834894bb)) (q (w 0x110a530ca1d0c41 0x104c21040e581ca 0x8fc18e899e94c7 0x12c24cfc5f50492) (w 0x1ac42a04a658936 0x29a61e585be94cf 0x13bc4ae83e709a9 0xf5a535c16d0936))) (q (q (w 0x267c536c4fd0a8a 0x1c9a537c5f50a8a 0x172a538c4090816 0xc2c4034a738b62) (w 0x29de2a484e694eb 0x77c45685310b95 0x29ee00c8a2c94f3 0x170a53ec4650925)) (q (w 0x2a062328a7f85ce 0x2a0e23c84730cb1 0x26ba542c53b0bc5 0x117424949af8826) (w 0xf6627783d8950f 0x88c4a0822111e9 0x125a110c11b1286 0x250622d82238806)))) (q (q (q (w 0x250e124823f03bd 0x2a2628d85e50ff9 0x2a2e09681290511 0xc72544c5171511) (w 0x250c1ae4a3d947a 0x2a3e22e876c951b 0x24ee49d82cf11f1 0x632548c2e70691)) (q (w 0x2a4e27284df043a 0x2a5609181251125 0x682472c8e50515 0x16842ee4a9782da) (w 0x2a6e2a685e69533 0x2a762a683370bcd 0x2a324b7c33112dd 0xb941a74a8d83b6))) (q (q (w 0x2a862538420953f 0x77a551c9d50f11 0x159441482450476 0x28265048494954b) (w 0x1a9a552c5451549 0x2a9e29283810cda 0x2aa621181ed005a 0x202a555c4a714c5)) (q (w 0xa72405c51f06f6 0xa82556c30902e2 0xf7c2684aaf82e6 0x28265048ab187c6) (w 0x50a552c4ff1549 0x13f426f414383d6 0x14ec2694ab38a8a 0x170c2cf856d0bde))))) (q (q (q (q (w 0x2ade17085c0956b 0x241a55cc2f90515 0x16541484abb8222 0x164c29485c88523) (w 0x265c4d0835e957b 0x260a4cbc0cb0642 0x15144cf49838b3a 0x14ac2b5499f8b32)) (q (w 0x2b062f98910957f 0xd7a4cbc5f7132d 0x2152561c953063a 0x25fc25e4ac58bea) (w 0x2b261ff83a8958f 0x2b2e2fd86670701 0x63a566c5f50bd5 0xe42567c21b0b3a))) (q (q (w 0x55c25c4ad187ce 0x127c25c4ad38a5a 0x1544180897095ab 0xfbc1f843018312) (w 0x46c11e835a87df 0x8f6109818e8237 0xfc622984710925 0x2b5e17289fb069d)) (q (w 0x10f621b843d0845 0x2b6609181250539 0x24e256dc16d0541 0x11dc55d4add85ce) (w 0x2b862a685ea95bf 0x1e443c4845f1545 0x28d62cc8a349547 0x153c571c39309bd)))) (q (q (q (w 0x544143454f8b32 0x25f62cc897c95cb 0x2a42573c1110691 0xad44e64a918222) (w 0x2bae12c857895d3 0x2bb61b6836b0861 0x1382552c5991549 0x2cc4454aef8352)) (q (w 0x25ca579c25915e3 0xb1406e49738b26 0x2bde127885495eb 0x12142f54af98bea) (w 0xbec2e5454b8a96 0x2bf62cf857895f7 0xd1a57fc5ad1539 0x4641af4b018616))) (q (q (w 0x45c03580d49607 0x2c1e1858348960b 0x37253ac47714e9 0xd6a226c5b1089a) (w 0xc0c5704b098636 0x2c3606480d49617 0x642587c1510519 0x2c460de81b90476)) (q (w 0xd3a589c5b11285 0x14a45394b15821a 0x2c5e24f84bc94e7 0x158a58cc30b053d) (w 0x2bfa1fac56b07ea 0x11742104aff8be2 0x249e12c89269637 0xd1a58ec26d0555)))))) (q (q (q (q (q (w 0x17c42e44b1f8606 0x2c862c985ad0a52 0x242a591c20b0a85 0x58c26a4b258b36) (w 0x2ca619182a4964f 0xa92595c1830555 0x166c4f44b1f963e 0x2cb622785d093d3)) (q (w 0x994597c5970519 0x54405b828c9663 0xaec1a34b338b2e 0x2cde29684b8966b) (w 0x2cc259cc2bb0691 0x204c1504b3b82a2 0x4c00e86b4967b 0x1ad259fc7b70032))) (q (q (w 0x22aa5a0c0b70172 0x2ab41508305012a 0x99c1444b43853a 0xe2445a4b4582a2) (w 0x8e611c8844968f 0x21160bf823b0375 0x137a5a4c59d054d 0x10dc1db4b4b8b32)) (q (w 0x16744614b4d87a6 0x15142cc84e69187 0xc3c1888620969f 0xee01d815c96a3) (w 0xa140de82130371 0x82c0ba4b53915a 0x18325aac4d109aa 0x23e25abc0ad016a)))) (q (q (q (w 0xb040ef4b5988ba 0x17342e481ff16b7 0xac3068b4c96bb 0x9e42e1827b0b82) (w 0x2d8606582a496bf 0x3525b1c2eb0b85 0xbc3004b6580da 0x9ec140825904ba)) (q (w 0x26ec0a24601883e 0x1914304862f017e 0x7ac2e34b678c92 0x10c25b4c2eb04f2) (w 0x2dae05f82a1008e 0x19925b6c3df0721 0x11dc4044b6f84d2 0x2dce208857896e3))) (q (q (w 0x17c032878b0cc9 0x1b8459d87028f17 0x19925bac4f109da 0x26225bbc28b013a) (w 0xc843764b798172 0x2df60f981b296f7 0x16842bc84110df5 0x2dfe37b8125024e)) (q (w 0x18425c0c11114f9 0xf9c02d85430d3a 0x68c26984d50466 0x13f4383869d92d2) (w 0x48400580050246 0x2dfc27581c5024e 0x2e0c28486e09707 0x2dde4728b769707))))) (q (q (q (q (w 0x11bc08584930dfd 0x11ac4f785f512a2 0x1c3408f88f50426 0x9944b886f70b36) (w 0x2dfc38d8b830dda 0x236c26d818e92a3 0x2ddc2be85f512e2 0x9944b8805112a2)) (q (w 0x1c6c5c186ed133a 0x17d41ae495196fe 0x25440bd81ad11ea 0x2e0c376832312e2) (w 0x1c3408f8b7f0e36 0x1a8c309495184ca 0x12c41e7805b0a4e 0x8cc28187031386))) (q (q (w 0x1409189690346 0x70409381210016 0x13ac28486e112a2 0x117c40b86fa8383) (w 0x7043768a0b014e 0x1bfc37b89510e2e 0x33406386648383 0x6e4195841c8c27)) (q (w 0x60402f82a50376 0x1c3405b80b90cca 0x219c37f46a38382 0x3541d4810b07fe) (w 0x13541bc838700de 0x49c09081230962 0x1bec2cd871b0382 0x1c0c2ce870716ea)))) (q (q (q (w 0x1a8e38986a31676 0x1a8c30980b90f3d 0x2d6a351c2650af6 0x19414381bd03e6) (w 0x1e7e386811f029e 0xbfc0f9806f0379 0xa1c2ca88f50582 0x704386811f051a)) (q (w 0x99406582ad131a 0x160405242ff8d46 0x5240ef82c91182 0x47c3cf866505fe) (w 0xab44c681c10e1a 0x99406582ab0302 0x2e433240a58d46 0x60405282c9816e))) (q (q (w 0x99435180cb0556 0x5ec19882a4814b 0x1c5c49c86f685ff 0xb3c2cd871b1416) (w 0x1606132857b0516 0x8cc29d807f0d89 0x1bb44b484d3044a 0x1b8409381230b02)) (q (w 0x16743838b75014a 0xd41ee407f8e26 0x1b14206808f0aca 0x25a40d1823300b2) (w 0x86c10985810dda 0x7040908123043a 0xa340e780a50dc2 0x1c1c5ba82650af6))))))) (q (q (q (q (q (q (w 0xd603f87130b3a 0xd601a80cb1319 0x99403fc59d12dd 0x1641c38056811f) (w 0xa9410f81a309aa 0x2dc05c86130cca 0xd409381210246 0x1c4c047870709e2)) (q (w 0xb22047c0a50dc2 0xd601a808f030e 0x1bda047c5a10e35 0x16840c3c5790822) (w 0x49c09285450e36 0x4942cf8186839f 0x242c38d4187824e 0x15e421685a108de))) (q (q (w 0xe1c0c38591081e 0x49c09281cf09be 0x13c4383849f0b3a 0x13cc38185970df6) (w 0x1c4c0e080a50dc2 0x2cb4210418784ca 0x1bdc2d88411039f 0x12dc0ab837903be)) (q (w 0x1c5c45685290972 0x1c3408f86fb030e 0x127c0e08597006a 0x13c438384f30e06) (w 0x61e38980a50dc2 0x125c20983c70d0d 0x117c0888423084e 0xc8437682330dfe)))) (q (q (q (w 0x1c1c26a84d307ce 0x29c164818b0dee 0x25a438586f1024e 0x29437081870246) (w 0x86e15682650556 0xb9c14585950e2d 0x4743768349059e 0x8cc5bd421f8216)) (q (w 0x86c06a821f0d8a 0x25a413282ad0606 0x48409181a300b2 0x86e05286e1030e) (w 0x24f41ae85f70e2d 0x218405386f70642 0xd4386811f11ea 0x2943708969044a))) (q (q (w 0x86c0c386fb0af6 0x17e42948702806b 0x15a42b2851d140e 0x1bb411986c5081a) (w 0x1c1c269853b006a 0x49c10d859b0b3a 0x48c4b482250382 0x29437081870242)) (q (w 0x110421740358196 0x61e2978838814b 0x70601a8a950dd1 0x86e09281230541) (w 0x25fc4bd806f16a5 0x1c3408f85290972 0x87e38181510b2a 0x24421eec15710f9))))) (q (q (q (q (w 0x1a72207c5450b32 0x2c002812309e2 0x160e281270242 0x103424a81130d89) (w 0x14a44e1400b87fe 0x142400585610a3a 0x134c26a853b0856 0x87a005c1270246)) (q (w 0x1b8400584eb09da 0xa8437f86fb000a 0x48c01a86e90e26 0x93c546400b824a) (w 0x47c17c835d12e6 0x1bb2090c5950e1a 0x16b418181210016 0xd43748ad90e36))) (q (q (w 0x87e1818ad88017 0x1c6c0058707081e 0xd72005c0350dd2 0x1c3408f81211626) (w 0x2a54376821f05f2 0x2e00580350dd2 0x1c6a090c1490369 0x17dc00541c18382)) (q (w 0x1bb42f881c0843f 0x2dca005c00b043e 0x17720e0c127024a 0x205a10fc5a108ee) (w 0x29c37b844188ba 0x10a457e85ee8b03 0x10a6093812508de 0x184e0058a7d0e2d)))) (q (q (q (w 0x14ec2a284d90e0d 0x49c309842b0852 0x1c6c09281230542 0x1ba456c8303152a) (w 0x1c1a214c111006a 0x1c6c2148599000a 0xd43748713152a 0x1bdc2158906800b)) (q (w 0x44c38184ed09aa 0x2c1414686c502a2 0x49415080bb024e 0x1c1c2c4857b0246) (w 0x2a5438d84290b32 0x1ba438980050dc2 0x2c38b8581006a 0x29c49e86f6800b))) (q (q (w 0x136600587170853 0x1bfa2c0c5990bd1 0x1e2a002c6fb000a 0xc45b746138592) (w 0x6140bf88f50512 0x1c3408f81b5037a 0x29da332c0050dda 0x10a406a469d82fe)) (q (w 0x2ec4fc811900b2 0x1c5c01a86e90436 0x1b8400286ed0016 0x1c4c37084f30df6) (w 0x2112214c49f0e06 0xc6c1ad88f500de 0x524386811f0232 0x14376824f0cca)))))) (q (q (q (q (q (w 0x10a6214857f09fe 0x46403782c901a9 0x48c43282a10176 0x93c01a86e9024a) (w 0x23a164c0050dda 0x1bdc54981c10b32 0x136406a83a100c2 0x48c15080bb0232)) (q (w 0x1ba40058717024a 0x1bec00286ed006a 0x23e16484fd0852 0x4962fa85450a71) (w 0x2d12164c1191611 0x184a214c59705e2 0x14140de859700be 0x47c0a884290472))) (q (q (w 0x47e00286ed0e1a 0x1437684d910ed 0x27e402c86fb0176 0x13c401a86e90436) (w 0x23c383811f0dc2 0x25e447a40058e26 0x150a01acac312a6 0x7142d085a3113a)) (q (w 0x270c28f870b0de2 0x134c1f3800b0e2e 0x1c0c276812709aa 0x1c4c0478707000a) (w 0x70437b40058246 0x220a002c6fb000a 0x1174211400b8646 0x47e16f8278811f)))) (q (q (q (w 0x352091c2cf10e1 0x233437f412780de 0x1600286e50822 0x1bda0e0c54d1341) (w 0x15bc44d4005800a 0x275a0e2ca2b07be 0x1437d421b8a5e 0x13661b78684800b)) (q (w 0x19fa29cc36f0cf9 0xdbc24e461386de 0xdbe1b78682893b 0x266a207c5f1081d) (w 0x13b44c8466589da 0x19fe2768a268cfb 0x2112341c59314e5 0x14345a6468589fe))) (q (q (w 0x1b162cb8b448d47 0x281a34ec4ff0d39 0x119c40546e189da 0x1ba62f9885a8dcb) (w 0x29ba376c59b14b9 0x16540fd46f18b32 0xd62fa803483f7 0xc0237bc5f51479)) (q (w 0x2c403843018b3a 0x1bee2ca8a7880e3 0x139a37fc4ef12b9 0x2cca271c4e30b0e) (w 0xeec37844e784d2 0x1c0e23389fc8de3 0xc02383c3c9117d 0x119c51f43018666))))) (q (q (q (q (w 0x13c427987dc8667 0x1b5427686d68e17 0x1c3609c88468dab 0x1c4e228845b076d) (w 0x29ea38bc49b1179 0x13b438b471b803a 0x25450088aa8e2f 0x9f413c82050562)) (q (w 0x96445d82a10342 0x9e23c5c00502da 0x9643c581a103ca 0x8c13e478b82da) (w 0x68c55182590f16 0x4e424d816d09de 0x1e7e0a0827c8f17 0x1722405c0051595))) (q (q (w 0x1a243534845930e 0x219e2cd89e690b7 0x21c615882b30539 0x81c10288ef09a5) (w 0x16b42f985809157 0x22f63f08a308b03 0x22fe29882fd0b9d 0x1d543b688b31005)) (q (w 0x17c0c081b891df 0x2546279873a9217 0x254e32b868d08fd 0x108206ec0dd0211) (w 0x183440583b708ae 0x984150495d800a 0x23842104969817a 0x78c0a3496f88ce)))) (q (q (q (w 0x2636315814692f3 0x17ba4cdc4651121 0x31c36149c38aa2 0x32406286c293af) (w 0x252e28b894a93cf 0x64009801d003d 0x10c06149ef8db2 0x1772061c29f053a)) (q (w 0x177a4fcc5a708f6 0x19ec1c848119022 0x11ec23e862093fb 0xf242494a27800a) (w 0x1446f43c9892a 0x2556002895491bf 0x17ea3cac0050f29 0x1400645fb800a))) (q (q (w 0x17fe00285fe801b 0x1832454c0051151 0x14301460d800a 0x182600286088c07) (w 0x192a324c0050c91 0x14322464b800a 0x181e00286068c8b 0x732320c0050c81)) (q (w 0x1453041cd800a 0x188600286209457 0x1932518c0051491 0x141bf464d800a) (w 0x285e0028a1686ff 0x2d0a4e4c0051391 0x145a84a3d800a 0x18060028600947f))))))))) (q (q (q (q (q (q (q (q (w 0x2d5a524c00516bd 0x145b34a5d800a 0x17c0c081ba800b 0x182431e817694c3) (w 0x29ce304864894df 0x29de34382310c41 0x184253cc4950792 0x182431846118bf6)) (q (w 0x11f42f14a7b828a 0x2a3623b85e294fb 0x7400980190d85 0x102c2b04a958faa) (w 0x18341db4ac38a5e 0x28c256cc3df1597 0x2bf61a4834f060a 0x11b2584c5290ad5))) (q (q (w 0x2c4e2e585cf0b5e 0x2b02596c13904f9 0x147c31041c18382 0x170c2e385a50b46) (w 0x6ec01981b49667 0x23a609588e88067 0x9e413d802b14f5 0x21062ff884094f7)) (q (w 0x9e218bc1cd062d 0x11c43404b43827a 0x81c2a04b4588ea 0x1e3c0bd88c6969b) (w 0x2cc48d48c7854a 0x21b42f74b5188d6 0x2cae2ce8b2a96a7 0x13a25abc3210ed1)))) (q (q (q (w 0x93c39a4b5b8306 0x1fe25b3c4f316bf 0x1454227845d0b9e 0x2dd623b880696df) (w 0x2dde18183290ffa 0xe7425b857b09bd 0x2d9c3f085610746 0x146428a851709d6)) (q (w 0x4e425d87e0873b 0x58c1cd81a10262 0x145428b84e109be 0x2ddc3ea439b8a32) (w 0xe6c2bd85cb0ff2 0x13f428a851b0f8e 0xd44112824f0e6a 0xe6e1aa87f5073a))) (q (q (w 0x211a1cec59d10b9 0x2ec0cb80d5014e 0x16412c829f1176 0x217627b84e08747) (w 0x146428b81b115dd 0x138402a84de8363 0x13f4577c5190a2e 0x1384127818c96ef)) (q (w 0x14640ec851709fa 0xe7c2744b7b8526 0x2ddc5bd4b7f89c2 0x19d41c84b7796ae) (w 0x29c49e4b7b8d02 0xa2c3e387f91707 0x146c5bb857b0b96 0x1d441a883550a2a))))) (q (q (q (q (w 0x57a5bbc7b70736 0xa1a5c2c1d30362 0x14e42508b851706 0x11ec2bc896f0d02) (w 0x130c3cd850b0822 0x16842ef83eb001e 0xefc1dd8a53100e 0x1ff25c2c3030786)) (q (w 0x1edc5c28b878652 0x1fe41cd875104ae 0x146c1a885830b96 0x2ddc2c4851506aa) (w 0x6c40c68b7e970b 0x2e141e280b9050e 0x2ddc2c4826904ca 0x76428b839b0ea2))) (q (q (w 0x2a220d8c3510a32 0x2a54404846f08ee 0xe6e1e183bf0776 0x23962bd858911c9) (w 0x294c472839b0f6d 0xc405c80d50176 0x2a261e183bf0776 0x145428d85950b95)) (q (w 0x29c49e87b696ef 0x177c265829c970b 0xc0c5c385a10af2 0x1da414582570822) (w 0x6c43f58b8510c2 0xd545bb87f90f8e 0x5b414e44cb86a2 0x132e26587b6970f)))) (q (q (q (w 0x57c1cd81af1249 0x165c3db8b85050e 0x74c3e384cb0af6 0x2ddc3fc83531512) (w 0x6921a8c35506a2 0x9645c3435382da 0x2d7c1818b570737 0xd443a881b10fd6)) (q (w 0xd4605f8aca8363 0x125a265c4f116bd 0xefc54a810f08be 0xffc3db83c30776) (w 0x27bc28a85170ac2 0xeec1e183bf04a6 0x2a5c3b449ef8a06 0x109c05388611513))) (q (q (w 0x4c401d87b708ba 0x1fe425b84b906f2 0x17dc2ae8359152a 0x14540e9822513de) (w 0xf0c1df87350a32 0x27be3fa84cb0776 0x1174247847714a5 0x140c2b083ff152a)) (q (w 0xf0c1df83bb0a2e 0xa9c3b44b578a2a 0x2e1e0b1816d16bf 0x146c2f38b570ff9) (w 0x237425d4b578a2e 0x2e1c0d0813104ee 0x2a543fe845d1122 0x1fe45ab85f50aba)))))) (q (q (q (q (q (w 0x165c2c987510f6e 0x132c4f7857b0b06 0xefc1dd82250fea 0x1cd40d885150786) (w 0x2e144a644cb8fc2 0x4e43a88289051a 0x76411281a10262 0x1f1c3b4816d11bb)) (q (w 0x179c2bd85890b36 0x145c0d8873509de 0x27be2fa84cb0a36 0xeec1df83c314a5) (w 0x2b261c38ac896af 0x1edc2d4825f16e5 0x14fc1c686030c8a 0x4d44b4899109aa))) (q (q (w 0x142c0b681a10276 0x2dce277849b0f36 0x28541468b850ff1 0x24e43db4b8784ca) (w 0x57c47282cf129a 0x9944b0857b170e 0x74c1128b730ed2 0x128426181b103b2)) (q (w 0x27bc3fe87350996 0x58c5b0415f96ae 0x13bc0d882250342 0x1d4439a84cb0272) (w 0x1d4409c8a8902be 0x132c277822502be 0x179a0afc24f0e6a 0x15ec14644cb8b32)))) (q (q (q (w 0x18344fe48e58b12 0x27f63258a4293df 0x1fe40ec894d16ed 0x1f842bd84b89513) (w 0x58c098813909c2 0x145428b81a5034e 0xec25b4b578a32 0x14540e98b738972)) (q (w 0xa6c48b4b778a32 0xefc1dd83a3152a 0x1f1c12787350786 0x2ddc45e88dd070e) (w 0x16643b487fd0232 0x174c271857b0b3a 0x2d5c3e3827109c2 0xeec1df83c30a32))) (q (q (w 0x1fac12787350a2e 0xaa21d1c22502be 0x2bbc1e2818d018e 0x12ec2bd8583070a) (w 0x4c409c87e10972 0x8941d181630342 0x1cd40d8851503b2 0x14640af87eb049e)) (q (w 0x6344b389128747 0x138426f8aef070e 0x1edc5bb857b0b06 0x1f1c1d18b670fc2) (w 0x9c40d881d9049e 0x14640af87eb0fea 0x2b43db43a38a2e 0x57c27e87ea917b))))) (q (q (q (q (w 0x2f421743a38746 0x245e2cc8ac091bb 0x259e2ce80cb0559 0x1d440af87eb0362) (w 0x209c3db4ac18746 0x2d9e237838716af 0x146c2cc85ef1696 0x24725c3c5190a2e)) (q (w 0x17b43db88270822 0x2bbc1c3818d049a 0x4640ec84e109be 0x2b0428b83bf0a32) (w 0x24760d8815f0fd6 0x54029804f01b9 0x14402680dc809f 0x2dc57a4053802a))) (q (q (w 0x17b44728289020a 0x14c0c6824d0352 0xf0c1df81dd03b2 0x2b041d187510362) (w 0x3762c4857b0232 0x2a54082c8b50f6d 0xf0c06e84e3070e 0x1ff428b83bb077e)) (q (w 0x6c40af87eb170e 0x16643e38487123a 0xf0c1df851709c2 0x3760af87eb0a32) (w 0x37426e891d0f8d 0x3761cf815f0fd6 0x2532126c4cb0ff9 0x1fe21cfc2cf1272)))) (q (q (q (w 0x108c49e844f0ba2 0x10441cf828b014e 0x16242cc87fd0f8e 0x14540ec851b0af6) (w 0x165423685d089bb 0xf0c1dd851b0ff2 0x2e143e343bb8a2a 0xeee1d187510776)) (q (w 0xeec1ac839f0499 0x1d440d881d90a36 0x57c3f585170746 0xd5c14341b18f6e) (w 0x68409881b101aa 0x14402584eb0e6a 0x137c0b181ad031a 0x2b043a884dd09d2))) (q (q (w 0x14640ec85170746 0x3740af87eb044a 0x4143e340dd8f6e 0x1f54082c7fd070e) (w 0x145c28d890c82bf 0x93620887b68363 0x57c0d88b570f8d 0x145c2708aef031a)) (q (w 0x57e1c381d90a32 0x1f540af85990209 0x6342438052820b 0x138c5a5859d0672) (w 0xefc0ee851709be 0x3740ec85190786 0x13fc029c4fd020a 0x57e12886d8820b))))))) (q (q (q (q (q (q (w 0x20ec25c43398226 0x14540ee81d90fc2 0x145c1ce43578a32 0x4441a6439d8a32) (w 0xe743b4830b073f 0x1f5411281050ffa 0xe7602980dd0f02 0xe7a1d1c9030539)) (q (w 0xe742cc85ef0606 0x89428b851b0faa 0x17ba1cec0dd0f02 0xc0c18587fd0b32) (w 0x1ff21ddc5170a36 0x16745ad44dd9146 0x138a41dc5190a2e 0x1372082c517020a))) (q (q (w 0x4140b181ad1696 0x146428b883b0ed2 0x11bc02980dd0f02 0x2d9c3e34053873a) (w 0x1b62029c053073a 0xc2c1a68251021a 0x3743c08105844a 0x894086834c873b)) (q (w 0x57e0af80dd0f02 0x57c26ec30316c1 0x26f21cec39d0ed2 0xb9c3db87f90822) (w 0x145428d828b014e 0x3743c0883b859e 0xde42af83a89147 0x17ac0dc81310962)))) (q (q (q (w 0x10bc1c3846f00de 0x126c27685170862 0xc0c12680530fd6 0xe743fe87c706ae) (w 0x117c3ea424d8af6 0x1bc06a80a70846 0x1edc208824d0176 0x894451834f0216)) (q (w 0x3743c087c70b12 0x20ec1a3424d8af6 0x1624112824d1077 0x3743c0857b0f8e) (w 0x11fc2458b32849b 0x15e41c4843f0d2a 0x180c20c8431085e 0x126c3cd82a102e6))) (q (q (w 0x190434681cd0c8a 0xa6c51e41cd8a16 0x4f40a081cd017e 0xd3c13c827b060a) (w 0x8943cd850b068e 0x14c3f58259155a 0xb7c09ec0dd0f02 0x47a0e6c0dd0f02)) (q (w 0x7343f084b90262 0x1da4126875104b2 0xe743fe859b0f8e 0x1e0428c85150af6) (w 0x9645af411f81ba 0x736098827904ae 0x164c3db8b510ff1 0xd1c18181cd0972))))) (q (q (q (q (w 0x89428c851505be 0x73606e8781023e 0x93606e82df0f01 0x22da1cec79b13b5) (w 0x9442b086d907fe 0x3743c085150a2e 0x23965b087688d2b 0xc0c06e87810616)) (q (w 0x93409e88e4921b 0x1f1c0af8303121a 0xd3a09ec1cd0fc2 0x1e04112815f8222) (w 0xa9a0e6c7d501ba 0x165c1ab48e584ca 0x10ac15143578fc2 0x1fe248ec665121b))) (q (q (w 0x3743c0859505ce 0x24d415549bd8ea2 0x4c40dc493584ca 0x11bc24a87d4947b) (w 0xc2c19f87fd0bde 0x2b0628b851b0606 0x2ec06a82830371 0x8941a6829f0216)) (q (w 0x228c12b80dd0f02 0x7344de89350ed2 0x47c09e87510f8e 0xe1c20b842c8507) (w 0x17bc1d4865908de 0x19243fe83ff1562 0xc0c182830b1582 0xde41e781ed0506)))) (q (q (q (w 0x146c51e84b1095e 0x126c3cd850b0a2e 0x1da44518257155a 0x13b40e689bd126a) (w 0x1d4402987eb06ae 0x3743c0811f027a 0x18c1e2411f8f8e 0x228c134811f0062)) (q (w 0x1f1c0e689bd059e 0x12ba031c13d0ea2 0x1fd208fc1e903da 0xcd45b0406380c6) (w 0x73606582aa827b 0xa0e0b689f11125 0x1eda451c60d0cf5 0x1e0449ac7d515be))) (q (q (w 0x210a4dec7c701ba 0x4dc0d348438bfe 0x1846308805a93e3 0x256e1c680bf12b5) (w 0x1e6c3e389690c22 0x9402987eb010a 0x4f609e8768947b 0x8940d081a5147a)) (q (w 0x14c3f5873509e2 0x18c12a89bd0ffa 0x2b0606e81d903a6 0x1fac560816d0279) (w 0x26f43fe873500a6 0x682031c7f500c6 0x1da40b68353147a 0x954112859b027b)))))) (q (q (q (q (q (w 0x14c3f581d903a6 0x4f24dec0dd0326 0x9544de85e7066a 0x145c28d81d30326) (w 0x1fac06e822503b2 0x4f603184eb00a6 0x4f439a850900c5 0x16fa09ec0630aba)) (q (w 0xa220e9c5a308ae 0x25d212ac57b0b12 0x145428d82cf05c2 0x1e04112883a92eb) (w 0xc0c2bd87c701ba 0x20ee06582a50556 0x2c7a4dec0ad1081 0x32c0e6857b12ea))) (q (q (w 0x20ec3a882250aba 0x20ee06e878100c6 0x1ff441d81050ed1 0x41606e8781027a) (w 0xc2c141890d0745 0x140c3f0428382da 0x4141418734921b 0x18c275883b0ed2)) (q (w 0x3743c080530fd6 0x4163e3813d0ffa 0x20ee13c81391219 0x1da4132875112ea) (w 0x13ac39a855d0506 0x1e0402987eb00c6 0x1f1c09e87fd01ba 0x1424082858304ae)))) (q (q (q (w 0x6ac0c7406380c6 0x6a425c41058096 0x18c28c8515035a 0x6b40d484ba827b) (w 0x243609882788357 0x202c26a838b0cd5 0x2b41e7856d0b46 0x2d642e185c7005a)) (q (w 0x1e6c28582e11236 0x14c3f5806302c6 0x117406e87810942 0x12e21c5c7d50f6e) (w 0xd5c2cb87351142 0x58c11285190a2a 0x2dda28cc4a100c6 0xe2c3fc8593027a))) (q (q (w 0xe2e28185190ea2 0xde43fc82e116b1 0x4f40d587510b26 0xe2c278873506ae) (w 0x18c28a84a10a06 0x1f543db80530fd6 0x1a5209ec0dd0f02 0x1f543db855f16de)) (q (w 0xd3a0d5c3790752 0x1f54112824d0672 0x231439a80dd0f02 0x13b40318163044a) (w 0x14c3f5813d0fc2 0x76408281aa849b 0x4f43f08665070e 0x6b40b180530fd6))))) (q (q (q (q (w 0x21cc3e3410580c6 0xa1c05387b7020a 0x18c0d4824d0ea2 0x414167815e820b) (w 0x3743c087d5044a 0x3740888780820b 0x150c2ed84928353 0xac432586b30e26)) (q (w 0x6a41a7834d041e 0x41439a81a1026a 0x1edc112879b0a16 0x13b4332899107ce) (w 0x1f8406e87810faa 0x58c02987eb027a 0x1702029c7f500c6 0x4e413c40638b42))) (q (q (w 0x41623b848e81bb 0xd8a09ec4110841 0x58c33e41a98642 0x12c40a184ac8357) (w 0x6b6167899a8287 0x1a82126c25b04f1 0x8b40d343398c0e 0xdf42584357826a)) (q (w 0xe34332438b8276 0x17fc32744b182de 0x1a56105864a8a33 0x2286322816b0c05) (w 0x25d62d184370b7d 0x14ca51ec2cf0b9d 0x1ff42cd85170a36 0x1ff42cd81b08a67)))) (q (q (q (w 0x190431b41b188ee 0xc1c3244ac182ee 0x17b40834307861a 0x227644e8b4c95df) (w 0x25ba57ac67f1225 0xb3c1434b1f8822 0x2d6e2ce82ae96af 0xeda5afc0ed0691)) (q (w 0x14242b14b6787ce 0x125408986d896df 0x2dde3ea83ff081a 0x159a49ac9350ff9) (w 0x6b41234b8796ee 0x6b63ea8053100e 0x6b43fc85f71511 0x11dc49a87810232))) (q (q (w 0x15920d6c7d50ffa 0xb4308493596ee 0x9e414081a704ba 0x1e6c089833f0682) (w 0x8b450b4a898faa 0xc3454482df069e 0x1b841e784b1143a 0x140c3f087170272)) (q (w 0x2ddc2b284fd0fd6 0x145428b805308ee 0xe7250bc7f50faa 0x21d4402827905ba) (w 0xf3c50b880d1206 0x1f8409c87170dc2 0x159427e85030fd6 0x14c28a851716ee)))))))) (q (q (q (q (q (q (q (w 0x16e43ea84770fea 0x1cd40d687510ffa 0xe742fc8b86873b 0x11dc02985150a2e) (w 0xe7619d87d50ffa 0x145428b85091269 0x1f5423b893580a6 0xaa21cec7fd073a)) (q (w 0x1340c7859d103a 0x32c0838103054a 0x4641e181d90642 0x4cc45e8004903b) (w 0x223c13c802b0272 0x22f612c879b0a16 0x1fac002816d12d1 0xc4418788bc942f))) (q (q (w 0x17b402784e29513 0x13f42b2840d0106 0xefc0ee81d90a2e 0x13e02985150786) (w 0x4dc42380b10f6d 0x5b44ad89690c12 0x242408341dd8f36 0x1fac2a0804f07ce)) (q (w 0xf0c1df848703ba 0x19243ea821f08ee 0x1fe4175864b0d66 0x14c16783610bee) (w 0xe743c083030232 0x142c0d687511512 0x13e3fe830f0622 0x1fac1c384fd09c5)))) (q (q (q (w 0x20341cd81631136 0x20743b4804f1176 0xf0c1df84870a2e 0x1d443ea87fd08ee) (w 0x1cd41ce8781035a 0x224422e87b6809f 0xd8c16785f70ff2 0xc843ea805306b6)) (q (w 0x2ec57741dd8232 0x22ec150840d0606 0x222428481630aca 0x14541df851700de) (w 0x1da412c811900a6 0xf0c1df848703ba 0x13c0d687510ffa 0x2102027c39d0f02))) (q (q (w 0xa0412e8813005a 0x12c409c871704f2 0x13f428187eb0fc2 0x145428b8b770aca) (w 0x6c414980530f36 0x1fe417087f50faa 0x175429987350be2 0x1e0402788b30ea2)) (q (w 0x1f540d88781126a 0x13c2ea85330bea 0x6c60888496835b 0x159c2e483ff089e) (w 0x145c28d85950be2 0x1d4402780530a2a 0x2e043ea41dd8faa 0x940f58a72873b))))) (q (q (q (q (w 0x122c1a981a10b8e 0x1f543cd850b0682 0x1fac0b68309060a 0x171a1dfc46f0776) (w 0x196423084970796 0x256c4b483bf15fa 0x11c41dd87eb02da 0x142c1ce846f08ea)) (q (w 0x1f540d687690f36 0xe7457387d4873b 0xb9c39a81dd0ff2 0x2dba0eec1dd0ff2) (w 0x14c28a85170be2 0x6cc27f8190873b 0x3241e2814f037a 0xf0e08887d4877f))) (q (q (w 0x1ac58280c5077d 0x88a0ecc05303b2 0xc14310422388c2 0xd3c1a482050462) (w 0x6b43b4879b0a16 0x192c1158a5a8463 0xedc11882d505ca 0x24d423a84710446)) (q (w 0x2e141e181d90db2 0x1e040ee839d0ff2 0x13c3ea879b0a16 0x7663a881ad0ed2) (w 0x7640eec0531589 0xc2445e41d9809e 0x6b43b48347060a 0x2fc301422383b2)))) (q (q (q (w 0xe764b48b3d0463 0xe7445d83050c89 0x4dc0998227032a 0x1e6c28582790446) (w 0x7640d6876904b2 0x76439a878105be 0x158c167883a8447 0x145c08c85f5137e)) (q (w 0x1cd412c80530a2a 0x13c0d6876903b2 0xc241dd8a16873b 0xeee3cd850b060a) (w 0xeec1a381951175 0x9e409b81390266 0x15ec2e543bb84b2 0xb843fc85f10bca))) (q (q (w 0x11bc1dd83bf859e 0x1cd41ce87810446 0x13c28a85170a36 0x88e0ec81ad0ed2) (w 0x7743c0439d926a 0x256a0eec04f073a 0x2ccc0a2417382e6 0x188432284610c5e)) (q (w 0xe763ea879b0a16 0x78c5b4848b069d 0x17ac2f887f9073a 0x145c18183050612) (w 0xe763ea846f04b2 0x2fc05e85190469 0xa7c10181e30226 0xe741a383491176)))))) (q (q (q (q (q (w 0x1e6c13d82790056 0x6b43b48259009e 0x11d4111819303b2 0x1f543c081dd08e2) (w 0x145c28d8781077e 0x11bc0ec804f0a2a 0xca456641ad83ba 0x13c0ee846f035a)) (q (w 0x65413c404f8a2e 0x6b612c83471176 0x766061800d0c3d 0x23320eec10b120d) (w 0x12e2111caf10aee 0x58c45d42358b26 0x13c3e3439d8606 0x44422f88e2809f))) (q (q (w 0x13ac02985150a2e 0x180a1ddc7d5009e 0x117408243bf816a 0x17dc2fa87f90ffa) (w 0x145c2b2856307fe 0x13c27580530a2a 0xeec3c087c70faa 0x11c0d2404f8f6e)) (q (w 0xc1a029c3910082 0x69a1ddc34f05c6 0xd1a09dc0230276 0x10c21e1c34d01d6) (w 0x228c5b643c587ca 0xe0421b8a62890f 0x1082285c66f076e 0x15e228ac37b1446)))) (q (q (q (w 0x145e28981cb0c8e 0x264433283e70a85 0x1acc4f186e1032a 0x15e228cca030d52) (w 0xf9c54c451b8876 0x179623e842d0a67 0xe5a2f6c38d15e9 0xea404883f900fa)) (q (w 0xfe65b6842c872f 0x28ea323c335081d 0x1b66183847d169a 0x115c52247178c8a) (w 0xf7c22886808e6b 0x125421683c90926 0x1c1c24b47518822 0x25a42878aca8ed3))) (q (q (w 0x1dba3c0c16d0dfe 0x26d441287f1132a 0x1e6e2ca877905f2 0x5e23dbc2b70ca5) (w 0x1f1e0d181a70406 0x11f421880bb0f35 0x11c0d1479b87ca 0x1f8632d83148fab)) (q (w 0x194a2c0c3290b01 0x17723f5c1470386 0x17023fac5d10b3e 0x6fc0bc47f98b4a) (w 0x1f1c4bc8147034a 0x207617c89c08ffb 0x177a412c3c7092d 0x177a41dc5a9099e))))) (q (q (q (q (w 0x5ac4f748a38616 0x2bb418582830546 0x22f6208843107ca 0x5b41a989790345) (w 0x238e30489ef0c62 0x24263b6882d0edd 0x24d60d189790349 0x202a4dfc20f0629)) (q (w 0x20cc3ab4a17804e 0x144c55b877e9447 0xeec1a64a458a1a 0x296e50e8a310777) (w 0x4e4544c2df0501 0x2b3626785e2958b 0x2bb614081ed0a4d 0x2a6450c83e70c41))) (q (q (w 0xe243104aef86d6 0x2cce304865295eb 0x11f42d08b1f076d 0x10ec5b34b3d88f6) (w 0x182418385e10bc6 0x201c1078aee96cf 0x198c1894aef9532 0x299a5b7c20f076e)) (q (w 0xc1a533c3910cf2 0x3bc02d834706ae 0x18545188a5b021a 0x287455183b70cb2) (w 0x2e1609a81a096ef 0xc2c3b089950fa1 0xf9c1c48a7d0606 0xf3405d877916ee)))) (q (q (q (w 0x2024208842d008a 0x27dc1c84b7786fa 0x1a0430686750132 0x2a642d083e7076e) (w 0x2ddc3a449f7808a 0x1044212842308b2 0x154419b891096ef 0x6544c84b878b32)) (q (w 0x27764ee85430dc2 0x2e263b088b30fb5 0x2a8c1db860d017a 0xdf40228423079a) (w 0x22b25c5c411084a 0x16642f88a37153a 0x1f6c3ec87d10b5a 0x20245c583890e02))) (q (q (w 0x2ddc22c844f085a 0x1d2402784110846 0x17dc0fd4b77927a 0x1d2425087d905f2) (w 0x108c2278b77127a 0x1e044f74b778822 0x15e404c800d0a2e 0x144c1d983b50a22)) (q (w 0xf34551837d16ee 0x10b40228423084a 0x15e228bc8090822 0x10ec4fc83910992) (w 0x43402d443b8762 0x19ac1c48a5b0ffa 0x19c431986150876 0x199c337866d0c6a))))))) (q (q (q (q (q (q (w 0x2a8c40583810132 0x16e2168045079a 0x16a30ac5ad1579 0xf34551880b017a) (w 0x20243bc842d008a 0x2b343be405b8822 0xa9415583030b3a 0x138a31ac16304ca)) (q (w 0x5b43be84f9150a 0x1dec31a87590536 0x10b41c380bb0e7e 0x2bd231ac1630822) (w 0x191432181790876 0x178a0bcc6410c6e 0x5e4185828315a2 0x28741168a310cf2))) (q (q (w 0x69c0d182030c6a 0x16c0018027005e 0x10b402283cd1546 0x1d2202dc8090822) (w 0x202c05e81799712 0x10ee02283cd1546 0x2a8c340861d0181 0x182e30580c08c6b)) (q (w 0x18d41c487c70c7a 0x136231ac04508b2 0x13e45a7466f8cf2 0x5b43e787db0fa2) (w 0xbc0d181630c6a 0x202421d8003004e 0x10442168387079a 0x51c0d0405b80b6)))) (q (q (q (w 0xb5616a87f88877 0x285c0b688af1015 0x108c02d84248c6b 0x212202dc5170822) (w 0x1f3c3ec82f90bee 0x1f6a3fec44f0e92 0x1cf2457c909133a 0x22be45787571652)) (q (w 0x18c4484c66d0701 0x1f6441687da94b7 0x24f43fe4a858e92 0x145c208842300b6) (w 0x18345b3405b8fa6 0xe240b486208a2f 0x1ff65c2864482d3 0x19645bd86b113b9))) (q (q (w 0xad459a49dd844e 0x6542574acd8d36 0x97c15f829d0ada 0x65651883410686) (w 0x19241a382b50af1 0x59414d8299094a 0x149c0ca81a5034e 0xc060419586ae)) (q (w 0x2a8c389866b0c46 0xaa21abc451079a 0x117c02d4ad18646 0x263a02dc4110846) (w 0x62c272498f809e 0xc7c09581de95eb 0x13c15482ab0632 0x11642348aca966b))))) (q (q (q (q (w 0x8c5174b678162 0x2dde0588840945f 0x2e16011802b034d 0xc2c2f183e716cd) (w 0x10b402280951546 0x2e2650c88090822 0x28c25c5c46b0f09 0x11404a8b850c16)) (q (w 0x2a8c5bb460b9082 0x10b40228b77812a 0x15e25c6c8090822 0x2d3a5c7c5130a22) (w 0xe243094b4f89fa 0x15e45b38645026a 0xa6c34d8b8f0342 0xd141828309052e))) (q (q (w 0x116407a80ed0822 0x1824301860d08d6 0xd1602280950162 0x3d407687d315f9) (w 0x11404a80b10c12 0x2a8c4048411085a 0x2e4602d8779171a 0x107c17c85f712b1)) (q (w 0x2e4423587d90822 0x21024acc27100b6 0x2e562168b93808a 0x28c41e14b979546) (w 0x2e6650c8a1d0616 0x1de25cdc16d13dd 0x2543048b971732 0x2a8c4ac8421005a)))) (q (q (q (w 0x2024208842d008a 0x19125cbc27100b6 0x201c4e882ef041e 0x2e525ccc9391532) (w 0x2e5655188090822 0x19125ceca0b0ec1 0x1843614b9f8452 0x46416480d502aa)) (q (w 0xa2c13482871516 0x2e86027859505f2 0x2a2c14582671286 0x16c053859505f2) (w 0x2e5c40480bb04e2 0x2e643ec4b97809e 0x143446c87f69733 0x1143018b971732))) (q (q (w 0x254210842d005a 0x16c55184111012 0xa024acc95904e2 0x240a5cbc13305ba) (w 0x9f414081a7067a 0x26f2481c027005e 0x2e6655189bd816a 0x2e5c1e689030a2d)) (q (w 0x2a8c3054517884a 0x182e50e8095008a 0xf9c481c02d13dd 0xa0c5c485e30842) (w 0x1cfc04a860b0616 0x2564551805b0e9e 0x2024208842d008a 0x4cc0f282808c17)))))) (q (q (q (q (q (w 0xf9c2d383b69713 0x21025d1c5e30bc2 0x2e9e0228ba59546 0x211c5d4c1391015) (w 0x20242168045017a 0x10442118425079a 0x145c12e8af09757 0x10b40228aa30ef2)) (q (w 0x10442118a191012 0x145c059860a8a2f 0x25643a445178c16 0x4e457686f28c17) (w 0x211c09b8baa92b3 0x2eae190835e95db 0x69c5d6c08d0c21 0x96409984c0975f))) (q (q (w 0x1c0408c89969763 0x2a8c576804f0ec2 0x2ec609c8bb09767 0x145c30580b31765) (w 0x115c16c8aee8a2f 0x143c54c87f695df 0x1f1c22c81689767 0x80c5c486450c72)) (q (w 0x68c0d3825b02d3 0x11409b802704fa 0x10941e68809085a 0x1f625c4c4110846) (w 0x9f413d813315de 0xf345c48b9504ba 0x10b45518423084a 0x2a8c4de8bb30822)))) (q (q (q (w 0x2024208842d008a 0x26f40598aec937b 0x145e55185170c16 0x43c1ef83c7080d) (w 0x241c3458421091e 0x114551860d08be 0x202404a8411085a 0x178c1f3889c8c17)) (q (w 0x26bc14d816d08b6 0xac5c281a30842 0x2e343058023005a 0x10b44048aa300b6) (w 0x182e28b8a190822 0xac62d482b10bc1 0x145c20888cd0c15 0x151424f8b4a8a2f))) (q (q (w 0x166c568460b89ee 0x2a8c09b8ba8913b 0x16f429349af879a 0x1aa440586f3023e) (w 0x108c21283cd0c1a 0x2024208842d008a 0x16f613e85750502 0x9c0d18169034d)) (q (w 0x26bc13e825b0b7a 0x108c21283cd1546 0x2024208842d008a 0x16f632c84d882d3) (w 0xe242d584d90af1 0xe0433586670cda 0x4e44d1845905ae 0xc12e827d04f6))))) (q (q (q (q (w 0x10941e68aa302d2 0x1f4c208842d0846 0xaba0b4c51700b6 0x115c34045ab8b36) (w 0x8bc5cf49af88ce 0x14a428184ba845f 0x80c30881a2937b 0x2a8c3018645045e)) (q (w 0x93616c824c95a3 0x2bb62d282db0b89 0x8da15fc56d057d 0x2eb40d240898112) (w 0x2e2604a8ba495df 0x2bba0b4cb8d02d1 0x5943224aef9546 0xf344054b958342))) (q (q (w 0x211a5cfc423084a 0x2e7a5d2c0b5026e 0x2ea65d284110e1a 0x2eba106c20d00f5) (w 0xf3c2e34bad9546 0x180c4d7895d0842 0x2a8c0598ba8975f 0x3da5d4c0bf017a)) (q (w 0x238c06c8611021a 0x108440583ab075a 0x180c3128411068a 0x36655180bf017a) (w 0xf1c577810b01a9 0x5b402c84211016 0x27bc471807b16ce 0x29c208842d0176)))) (w 0x2fc05e86030c32 0x30ccaa31012 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,32039854985043496312889349),(5,9445881489759424290976),(6,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(24,103366240837765),(25,1044931881915957381),(26,9408893426019696132256),(29,887308094182588581),(39,235),(41,98531291680769657035685929),(45,415979288739577498482359214100),(46,936845490254913671),(49,69827377856572),(56,3394583748518380445701),(60,108313439215748),(63,127005875388591),(68,50512286591066231371096169223242743816),(71,563003285440184340),(82,572017632124526614),(97,10256777048639016419346),(108,51838616717325157286585064968639301489660259738623307137654292484),(110,454896551270432809),(114,36875705900513246224818197),(130,572010485164728400),(141,70729281746455554384216209),(143,468429893160902701),(144,8560104498502420471974),(145,1153060607592603709),(146,5172638441441696566927977390407852),(147,92919471194260),(157,3837377657284981858309),(158,50583374045252),(161,722988418740655753939327975428),(162,10773348923201055662084),(163,10773348927599370608644),(174,810742502202318980),(175,53330676514864),(176,1026919682631049348),(180,415979288813396001076315340841),(185,468430991934283783),(186,10846928735012546469894),(187,10847144907794660253702),(188,69275675443252),(195,9445881522748867059900),(198,819750800968704134),(199,1035923583082487942),(200,1035927981531652230),(202,20289824215074752521882960897784404058256556420679812979548168),(212,1153027619761291424),(213,752167665607172197),(214,2398355985748178935849),(216,53332488618049),(224,631425893670486598187381924002),(226,4685909891720273322016),(230,135252212596902),(231,626473226745202394264494555204),(233,68726725238869),(235,138551150149807),(236,212945636320753039272520499204),(237,9003038032051945513128),(238,88517196365909),(250,5192923329947815094563755007525026),(253,77380587534779238151790760),(262,1216014784571498502),(269,9408979022451773546684),(271,572025879535558743),(272,9445786914167115235473),(273,53332018733109),(279,14610298719827592028177),(280,119989097627488584571437060),(282,9335115478367811158180),(284,8633945523490613698722),(286,1035925232349929606),(291,869298093987987519),(294,68723436593188),(298,135802303979684),(305,15089697890763104739346),(321,38387232159450402621153321),(323,103366241058964),(328,77380587377131808972079252),(338,104465886920854),(342,1107989974220185750),(344,69825297096763),(350,155039394127890),(351,3652734582760696856602),(356,8633945524590058242210),(362,68726725025851),(383,100617059377302),(384,9445881510650816422063),(387,14905541226988472623148),(395,38085074311363111413989420),(397,1053948428495978658),(398,9408893426020367302818),(402,495453140528439366),(406,9408893446910551335048),(409,68725181653069),(412,1643872141999194156),(418,11510485159330681646481271029128947490873298575381),(424,17614096576439607659654618920056406020),(425,3837386668332997222408),(427,17614299425298978765985462970919084038),(435,80273342496835),(439,216060880781411),(440,887298196832829572),(441,896305396087570564),(442,14631461010),(443,124804368744580),(447,3099395315889445421062),(448,1459221259950268420),(453,3837377684775725506565),(455,1468220762757849094),(456,1468229558850871302),(459,574473699137772625688639185032),(461,463904850171043881),(462,105014568083509),(463,53330676531248),(465,572008833883758630),(475,15053020595190753755202),(476,923326993851793540),(477,14905541226988472500256),(478,932334193106534532),(479,119989023840511190087385094),(480,986377388634980484),(481,35738289045525),(482,427889798859579414),(484,53332622811168),(491,1153052362061488304),(492,463926291654434857),(494,9335097462319832539309),(503,38387453479846891496267846),(504,563003285842878496),(505,77380034150470326601253037),(506,1153051262549876912),(508,98531217857769513719308294),(519,140204712976574),(526,1053947328648847525),(532,1031430430090764457),(541,5922721126019523290836145675747332),(542,52232909922324),(544,563003285574426644),(547,74357940935342691024781490),(548,139652943691931),(550,139105066508434),(576,311992929939422362203222278210),(579,30830597092504843537399812),(590,213861857525859),(600,4464575992130506661895),(602,468429892825489444),(605,1062977070777794724),(607,604183958513249628683049336892),(608,1416241616446957777358985134688689933623803908),(613,9445881521099197178046),(620,222108194734179),(621,633902378359536635932738773170),(622,12282282047),(625,1071984270166769830),(627,125906229469331),(645,8275485591804860788177345702281220),(650,3837377684775725842509),(651,50779570365235191695974441),(652,67793183675686473214771921759121055785),(653,441403896880578610),(658,1639370194458083372),(659,1639378441399271468),(665,572025878461669447),(666,76473561146694288360972484),(667,631425893227742222419611631776),(668,218259904036963),(672,1648378493358686254),(673,1648386740299874350),(677,140754602811582),(679,1148545463832297679),(704,1148557008704356545),(725,9408695262138332397718),(731,74357940935341590908985522),(734,262474119626695511910847709250),(743,1153060608667254972),(745,1071984270166614182),(754,572025877991931983),(757,1153061708313116862),(758,4464575992130507022343),(765,1751936540138848260),(766,53332018872340),(767,1769950938648330244),(768,230282539526695494737429979142),(769,1787965337157812228),(770,414377898519330836),(771,1751958533056086060),(772,1823994134176776196),(773,140203236565190),(774,1842008532686258180),(775,81919790981188),(776,2435051291319650533380),(777,224307217989731),(778,1153061709319807196),(780,649855940501754958637390145488324177090560216517220335620),(782,3252503),(784,262470492037476332793191841836),(785,3350807),(790,3219749),(791,3252517),(793,3350821),(794,17282053281004062463399841271317151750),(796,3252519),(797,3285287),(799,3350823),(800,1769972931565568044),(801,14646976032994075500562),(802,1783483730447679532),(803,140204712976567),(804,1819512527466643500),(805,1842030525603495980),(806,32038895664264827462058000),(809,14905230450026009223186),(810,14352044320389790793794),(811,14499618272979467206722),(812,14942340130748496445506),(817,3350847),(818,544992186539229222),(820,3219781),(821,262473514794756239832709087236),(822,3318085),(823,179776997064803),(824,3187015),(826,3252551),(827,3285319),(828,3318087),(830,544996034964398118),(831,544992186538844167),(832,14610298737421724516418),(833,1153060608197230779),(834,127005338443912),(835,32039854998555396720312336),(836,3318097),(840,80273342496875),(842,15089936610131060293671),(843,15053110685878018850874),(844,14499708363666732302394),(845,14905536733288342437946),(846,1108012515215138985),(849,15053034108739421585474),(853,756685010740740136),(855,1026900988382969956),(858,80273342496852),(859,864771401797632064),(860,1134987379439861884),(861,1143994578694602878),(862,80273342496854),(863,819735405523927094),(864,1035908187637710950),(865,80273342496864),(866,1031427681311695017),(867,1153060604975915181),(870,810728206269186100),(874,8486529173794392449040),(876,549957119701172210641203032638279221911596),(880,544994935452770340),(882,68726255427661),(884,631425893227580086235621040293),(885,8634116662475879710870),(886,77078356106898277798420642),(888,1148544912331382946),(889,3984965149811403989012),(890,3837377668281373466665),(891,77078356106882335416688802),(893,633901773896631307477961785506),(895,495452590638030889),(897,563007134804648013),(899,468429892288651341),(901,1035953266741813289),(902,454893802491289620),(904,73752887527039391577047177),(905,123314344747336099095494722),(907,4505289598187145576770025466120169486176075820),(909,8634058124478226407589),(915,119860593524856),(922,68725584339004),(929,100615448461432),(936,980480551227332701892322541600),(941,8560329705973257527465),(948,31435797989182994966487072),(953,9298190443029546213524),(960,140213118500505720982149428001397092171780),(965,3911173669917072728105),(967,77077654900915705845399702),(969,46734747664437),(970,17282012711237326575327518455906025508),(971,9445881513402213130416),(973,344402312765242517258131465708996911431734),(974,9445881513402145570985),(975,454892702778163205),(977,80273342496888),(979,9334876759545986842757),(981,633902377658542324192136994978),(987,14905252968024146075666),(995,727940178934492589958258294790),(1002,3837242545447534395399),(1008,14462814842529937571886),(1013,8194816467083355486296141260275716),(1018,626471413061253009550160543838),(1020,68726724984891),(1022,8032096677770187802019807749283878),(1026,463924093772251215),(1027,69827377741886),(1028,51682885672982),(1029,30225949706249592599789572),(1030,69825297276990),(1031,8523332619641111781512),(1032,572017629976780822),(1033,51682885394454),(1034,34088551882774),(1035,50583374045204),(1036,10134519892),(1037,135802303979668),(1038,9334921796642577711264),(1039,1067452076055625780),(1040,130300450209876),(1041,134702322122872),(1042,436899746557763616),(1043,51682885673030),(1044,1148553160883421371),(1045,1148524018187550862),(1046,1148557007965921461),(1047,77380661348783180349800610),(1048,140200014823574),(1049,140200014921878),(1050,9335151507164830122180),(1051,1153027620231151785),(1052,9445881522748867313852),(1053,4685936904520669290535),(1054,572024229194113079),(1055,1026887242541228128),(1056,2435213424755130548228),(1057,3173137230899041058820),(1058,633901773896676370955582980116),(1059,30240126828564),(1060,1153060608197492924),(1061,9408915966558156980386),(1062,1148549309102653602),(1063,139104663568436),(1064,9445881513402212679855),(1065,9445872513898734166197),(1066,140754602696880),(1067,1148522370866495638),(1068,855784545856962695),(1069,2990417),(1070,9076870067985376362662),(1071,9445881522749001416894),(1072,1098981675453816980),(1073,1842001935952134150),(1074,127005405552775),(1075,1153061709319749815),(1076,8781695141206178586793),(1077,855784546259771542),(1078,9408893424920318804130),(1079,127554691555464),(1080,33539064520742),(1081,47834460618772),(1082,69825498669118),(1083,106112939622536),(1084,11342733448),(1085,1148518522240155798),(1086,9335097462319832473764),(1087,1044930232648499336),(1088,8560158544446727987336),(1089,1153027620230996128),(1090,10134519894),(1091,1153052358101770376),(1092,106114214838408),(1093,35737685082132),(1094,69827377766453),(1095,32989040254996),(1096,69827377725500),(1097,571992890495352870),(1098,68723033915428),(1099,68725651243059),(1100,105007051849766),(1101,572010484829143110),(1102,1148524020133937302),(1103,274854729019115366590001463342),(1104,17613609726801645310645872814238875652),(1105,572024230267854903),(1106,35737685065760),(1107,9445881522749001547998),(1108,262468981064678267941168398340),(1109,3837386668333064380454),(1110,9335106447525834768546),(1111,4462608007834487754805459173163060),(1112,32989040255012),(1113,17114259637),(1114,572010484829167686),(1115,436899746759057425),(1116,1098977826827305021),(1117,34088551882790),(1118,172880724286826282951558387770916390191108),(1119,1153060607593193645),(1120,609140252437304072374580330644),(1121,75566866777478066511241399),(1122,3837377660034230853670),(1123,631420149206578397316054794390),(1124,571992890495377446),(1125,50583239802933),(1126,53332018872373),(1127,69822679752751),(1128,4686035998007666155573),(1129,1148555905367113890),(1130,562985691106377760),(1131,114905475416096),(1132,69827377856604),(1133,1153027620096827559),(1134,423386199232012307),(1135,314473646127153998484904353836),(1136,563017029805252677),(1137,1159774876231773952154741563768845182663966724),(1138,1107989974220185766),(1139,1098981675453816996),(1140,8634116660276118233255),(1141,9003042535651304448173),(1142,67623992074260),(1143,1134976383651856436),(1144,563009333223923732),(1145,68726725247027),(1146,8633945525140149616802),(1147,68725651431484),(1148,563000536661000252),(1149,53332018757652),(1150,9335151507164830122148),(1151,1098977826827509908),(1152,77380587570812985120686244),(1153,252563344687448504474666156038),(1154,53332153114644),(1155,53332622876704),(1156,1824012829767278596),(1157,1044935730206638215),(1158,90713736257586),(1159,1148553160883396798),(1160,9445881522749001547966),(1161,47834460635158),(1162,30240126844950),(1163,9408979019154983493822),(1164,572010485164728352),(1165,563000534983155732),(1166,299612623073587295913683378214),(1167,5192923326925279062997258722361504),(1168,53332153114677),(1169,100616052572296),(1170,87970863448087),(1171,46733271162933),(1172,81919790981202),(1173,563017030140862524),(1174,292766963879641105),(1175,67626274054214),(1176,53332622934081),(1177,130300517253180),(1178,722988418703555085364703068164),(1179,90713736257556),(1180,69827377668156),(1181,54708505492010290301804612),(1182,68725315903508),(1183,68725315903541),(1184,436895898266763281),(1185,1053948428160475298),(1186,1153027620231045280),(1187,636364051456599911014700556424),(1188,68725181661204),(1189,9408915964908889538722),(1190,869298644079460476),(1191,1098981675319574549),(1192,9371702663459204046949),(1193,311992929976338370547801489474),(1194,314470321470415540720478142508),(1195,1107994922022486151),(1196,901257829137542566309928443924),(1197,3837386685925653004295),(1198,170158797759864816824706172686144343425028),(1199,9445786914167584997536),(1200,74357424264358147099336872),(1201,9076838540034976899143),(1202,9445602264932722991264),(1203,127006345191605),(1204,47832447107091),(1205,490942942623146004),(1206,68725181661252),(1207,563017029335531597),(1208,1148524020133937318),(1209,1153060609606852796),(1210,68726725271643),(1211,81922005573714),(1212,10773348927599706152964),(1213,124807187701924),(1214,1153061709118496990),(1215,124806717800596),(1216,9408911461862038323366),(1217,1040432131183132807),(1218,633902378211967181993612247202),(1219,121501739794452),(1220,1031423832416747653),(1221,9445881521099733713007),(1222,14315123789751604518916),(1223,76473819180408546650243222),(1224,495453140528439334),(1225,1040435979809603759),(1226,1040435979809628310),(1227,9335106449724992143520),(1228,77077654900917355112841366),(1229,69827377766460),(1230,1148524020133961878),(1231,9408893446911222489250),(1232,9335106449725394895010),(1233,68725181661237),(1234,106115154362518),(1235,69827377872958),(1236,77380661402821425928437922),(1237,34088551628819),(1238,4501496501875354673202),(1239,119688268305299409180672066),(1240,69825498669088),(1241,572010485097603104),(1242,106115690905654),(1243,1026918033095172228),(1244,981897982156210240),(1245,247725470047715335),(1246,139103590449316),(1247,11732696745459514335290),(1248,869298094457880736),(1249,77078245480481981489201327),(1250,563003285440167968),(1251,16912310332),(1252,38085074315869460290191404),(1253,8389484636),(1254,549493036112371767),(1255,68725651243067),(1256,8389361723),(1257,69827176046639),(1258,6174711875),(1259,824241753930367072),(1260,8523702334),(1261,37480722203628425615786028),(1262,772470551466147062361801227335474571053949476356023984134),(1263,3984965149810598518789),(1264,69822948237350),(1265,1639378441399271473),(1266,1148557009711063262),(1267,10134519904),(1268,140204712902839),(1269,58830852235300),(1270,1139542110049312935),(1271,30830486412040401280090116),(1272,3837161484502867968005),(1273,30239858483222),(1274,247725470584791078),(1275,1416267478904474738999285174506310595434962948),(1276,69826371084375),(1277,68725651152941),(1278,33551602663459632861003820),(1279,68725651284027),(1280,468430992672219143),(1281,468430992873758767),(1282,76473560971027511392895124),(1283,486445941273698340),(1284,3837386691975785865248),(1285,1139516820879220884),(1286,11732696752056584101934),(1287,9445881511203122577584),(1288,486445941273698372),(1289,626468388717372965990725599380),(1290,1139516820879220900),(1291,30225949706249592599814150),(1292,8523702366),(1293,69825297104955),(1294,69825297129531),(1295,8117382613242311696448),(1296,141295700901952),(1297,6752319076777224814644),(1298,1153061707843354814),(1299,2576128491667288936085707345477676),(1300,1044943978355630216),(1301,21103644601263457654040081686669410348),(1302,108312969494662),(1303,468396903785209861),(1304,14905446628855839596585),(1305,123314455468331288261861442),(1306,1148555359436914878),(1307,1148557007965880501),(1308,58830852235332),(1309,69826370846779),(1310,1153060608667254845),(1311,2576128490155799620174094440783916),(1312,269902968788186869195566759997),(1313,1837529677708247086),(1314,105561505751093),(1315,1148553160413692070),(1316,170161456337575601869779096912309474443270),(1317,571992890025566240),(1318,9076843046387410460847),(1319,140204712566957),(1320,9408839382824302059682),(1321,119860593524822),(1322,1153027620096893104),(1323,563005484933161020),(1324,103912372674652),(1325,1319609671501783044),(1326,15089819494550180372486),(1327,35738289135648),(1328,1044935730676441223),(1329,50583642480708),(1330,468430992873914404),(1331,4095636594411230838790),(1332,563017029805285453),(1333,463926292258414633),(1334,1153061707843215536),(1335,252559716987521837668862312452),(1336,14631444600),(1337,262463237744553761983627837444),(1338,4686035998007800373303),(1339,17614096561584327188230061121174118446),(1340,144295842370696156140246925981062556663840),(1341,2028404386586195586886435954900998),(1342,572017631654699070),(1343,68727664771137),(1344,68727664812097),(1345,122408425186410819356295234),(1346,8117436656437840052276),(1347,563003286044188704),(1348,35737684967444),(1349,134153036538019),(1350,572017632325853246),(1351,9297978721614351212598),(1352,68725986828350),(1353,609136625549358428175966994566),(1354,119860593524832),(1355,3837386668332997222436),(1356,69827377872990),(1357,9445881521099733713071),(1358,1153061709118619823),(1359,562985690770808864),(1360,4021863141561068068946),(1361,67),(1362,631420755293017883389604470946),(1363,4021840609817492029444),(1364,269901155104287026273338302525),(1365,4021863141561068118101),(1366,463906499438460975),(1367,463901001544548359),(1368,468430992672694351),(1369,1148553160413692102),(1370,42374132388109497791028127430919815206),(1371,563017030878896181),(1372,9335151485721131761812),(1373,53332622876737),(1374,1153060609606852828),(1375,9445777926760882086064),(1376,262474118076930293647676858374),(1377,1153060608801571021),(1378,454899300049428500),(1379,73753035317174659844440212),(1380,1044942874816946247),(1381,262470492037476332790507159556),(1382,122106156919098101251711024),(1383,9113515823514512384134),(1384,17614380458364770611592071022116913156),(1385,9003056068993060610221),(1386,9003074085041173471396),(1387,563000535318634528),(1388,2150158271677700505475193753354244),(1389,463901001544704022),(1390,69827377668161),(1391,572010484829167681),(1392,1153061707239112879),(1393,9076870068535266394319),(1394,1031427680908943508),(1395,53330676531260),(1396,441397847553171511),(1397,549493036112338997),(1398,68726725247035),(1399,141570757892725433503970415326413419757572),(1400,46733606690866),(1401,46733606707253),(1402,74357498236005667501957255),(1403,140754602696873),(1404,17114341545),(1405,77380587633871627314798765),(1406,122105418783588137889505312),(1407,140204713099439),(1408,571992890830938160),(1409,140750441922748),(1410,92918800089233),(1411,571992890830938144),(1412,9445872504003733618864),(1413,1153061707238989887),(1414,87970863448199),(1415,9003042531802678108308),(1416,70126183859670450447646854),(1417,9445872510601273114812),(1418,35738154827793),(1419,9003056070092773687460),(1420,571992890495352854),(1421,563003285440184388),(1422,1107986124788383891),(1423,563017029469773901),(1424,140204712960220),(1425,1648386740299874343),(1426,1148555359906676919),(1427,752158319288533062),(1428,1148524020133838998),(1429,1040432131183288470),(1430,454892702778335252),(1431,1031423832416878740),(1432,1031424932129833108),(1433,163425616602537183589726994436),(1434,9076667379610442629270),(1435,9003056068993060544676),(1436,553978492321488928),(1437,1031424932129874068),(1438,1010197460063806521014512951362),(1439,119860593524820),(1440,99515802632276),(1441,454896551270432813),(1442,119687567288493311217205314),(1443,4685936918815998386255),(1444,1040435979809603750),(1445,9408911461862038323398),(1446,1648378493358686257),(1447,140203236311206),(1448,68725181481013),(1449,5172633493308538258687149508755618),(1450,727940178971584252433408524294),(1451,99516809379901),(1452,563003285440069692),(1453,8523251546600273920150),(1454,5192923331761572821935160869372066),(1455,418870503634599957),(1456,12752183462),(1457,563017029805056045),(1458,87970997764241),(1459,262471398990104467993778077702),(1460,563000534513369133),(1461,391858251249369095),(1462,1468229559052197894),(1463,18445188599786478742658568088633950262),(1464,572010484829167638),(1465,604186074354943536044875022504),(1466,572025878663061566),(1467,382835656684118022),(1468,125906229543045),(1469,262474119257666047147430658054),(1470,6973648475517619568776),(1471,1108016365720846502),(1472,68725987065921),(1473,81922005590101),(1474,468400752277233669),(1475,1153061709319823535),(1476,243207025671061508),(1477,1135012665455452224),(1478,423386199433330709),(1479,7181320242),(1480,31904879601171940289759209321356754985),(1481,2619734925730520383492),(1482,8032096677768601368518669711515684),(1483,292763115857453076),(1484,3136189716049103593478),(1485,1582203756519714167225437116219396),(1486,9334921795540850835510),(1487,247613700556306142509884555268),(1488,76471679349086046831935584),(1489,1010197459362776192571587182654),(1490,382836208453361669),(1491,319785261900906500),(1492,3210116305033915342871),(1493,1153027620096893088),(1494,141570757892725432899507505519098832404484),(1495,170158797759864816824706127646849534836740),(1496,172881056005563541084963187352185109266436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113c312ca850ef1 0x18440d384ab0842 0x232542caa30822 0x2492046c0f301da) (w 0x20245d4805b014e 0x1bfa492c05902d2 0x183435989ef0a86 0xa7415d85789767)) (q (w 0x1d245d087d88577 0x3942e24ba18ef2 0x1e040d085a30956 0x2ed621689ef02da) (w 0x12ac0b28aed0c89 0x2ede0d381a5026a 0x1de45db805910ed 0x29c05d8bb50766))) (q (q (w 0x202405f80bd0c06 0x11ac21087031546 0x280c5d94bb58822 0x45407b4a0393de) (w 0xf440f480d8976f 0x202c0d08b8f0c8a 0xa6c14b8309060a 0x10441a283c30842)) (q (w 0x2a8c05f80bd0c06 0x5b40df843a81b3 0xebc1e889ef0c32 0x1044216880b0756) (w 0x2a8c05e86090c62 0x1d3a30cc809017e 0x70c34b4a1f943e 0x136414c81470af2)))) (q (q (q (w 0xfa41c48aef175a 0x3b450f8b6707be 0x108422780f308b2 0x104421680d90c32) (w 0x2f430486310c1a 0x36640480bf1546 0x238c21083ab1015 0xcec11986111722)) (q (w 0x36405f80bd1546 0x10442168ba900b6 0x116628b81691012 0x21c414e82b901ed) (w 0x1844043822f04be 0xf444f788e302da 0x180c20f880b0756 0x11645d040879546))) (q (q (w 0x29c05d80d9044a 0x145c4048ba900b6 0x168c07240d982d2 0x39623584110e6a) (w 0x2ebc0b682ef0875 0x202c04383ab00a6 0x36423584211396 0x10442168ba900b6)) (q (w 0x1824318860d0cf6 0x202405f8aa3017a 0x38c22140d982d2 0x84414e8aef0ae2) (w 0x1a2c5d98405041e 0x27bc37f816d0c1a 0x1e04492810b1546 0x2f405f89ef06a6))))) (q (q (q (q (w 0x2ea402d841f1546 0x5a44048411085a 0x38e06c837b0a2e 0x1ff2108c1350c89) (w 0xf0c14d8309060a 0x215411f894c8573 0x69c09887db050e 0x1de443b874900b2)) (q (w 0x38c1d982b91442 0x36430180a70176 0x2fc28b8ba900b6 0x2a8c0b48809017a) (w 0x191415f84ac81c7 0xa6c14c8135150a 0x2345778bad02ca 0xd145b383df07d2))) (q (q (w 0x3d407980e701da 0x180c07184211472 0x145c5d4805b01b2 0x2f405f8411085a) (w 0x23655181691012 0xb4c1a480df0329 0x8cc5188611060a 0x2a8c30686a90c12)) (q (w 0xdec50183b31742 0x16c06c80a70176 0x104421685171752 0x5a440480bd017e) (w 0x37e04682251546 0x3d40768afd1741 0x89406f84211472 0x182405380bb011a)))) (q (q (q (w 0x10445d4805b01b2 0x5a440480bd017e 0xae45da408d9546 0x2fc23589cb0c06) (w 0x37e40480bd1546 0x12ac071c8f30539 0x19345688165040a 0x37c4fd822f1462)) (q (w 0x11ac21089cb13a2 0x180c30480d9011a 0x16c05f80bd1546 0x5a440484111752) (w 0x20245d4805b0162 0x18543bd408d82d2 0x285c4f840d98f0a 0x248404640df9016))) (q (q (w 0x1d2c590875481cf 0x117c04640f38eae 0x1140168b8882d3 0x214c06c8786832b) (w 0x184206cca2101e6 0xf1c4718491021e 0x654551880b0756 0x1084216802d008a)) (q (w 0x2342088809012a 0x6560b480e700b6 0x97430686a912b1 0x284c3c242b986fa) (w 0xafe027873f0dde 0x19ec1a2cb6d091d 0xdf455180450c1a 0x25421681690842)))))) (q (q (q (q (q (w 0x2340ca80e700b6 0x86a1f4c8090822 0x15ec00b80191342 0x24442f583fd0106) (w 0x13c3aa83291056 0xff64a682868437 0x35c1fe821b0ead 0x95c2b882bf0886)) (q (w 0x184414e8131010a 0x14ec10781a10402 0x5b45d98353086a 0x201428c87810dfe) (w 0x145c5108ba707d2 0x23449880bb014e 0x10841be860d06f6 0x10b4022819502d2))) (q (q (w 0x202404a8aa30822 0x2b62042c0e700b6 0x1084247837d01ca 0x21422e86e51396) (w 0x202404a842d008a 0x6540468aa30822 0x1f3a02dc0e700b6 0x1f6422780859642)) (q (w 0x35e12d8a30811b 0x236208808d0845 0x39659089e90ec5 0x15142d5804d031d) (w 0x17a42f5858d0a9a 0x35c13e40e78b36 0xc000813701be 0x1fdc06fc6590cd6)))) (q (q (q (w 0x2a8c046847501ca 0xf34227843d08de 0x23620884250846 0x212416789371201) (w 0x11d406f41698a52 0xf3404687fb0fb6 0x10442118425087a 0xb04425408d9546)) (q (w 0x7dc2c389a9114e 0x140c4de84b70252 0x16b44b985290b26 0x63e2f880df809e) (w 0x32c19a80e7020d 0x16c059808c81cf 0x6564338760811b 0x68a10dc0410fa9))) (q (q (w 0x86c2188043007e 0x2340598ac48437 0x2bc406b8346811b 0x1f4c32c830705be) (w 0x108c2128b97079a 0x11dc23d847d0166 0x1044551808d00b6 0x35e0b487ce811b)) (q (w 0x3960b480e50fcd 0x1e143b6811901cd 0x113c1bc80e51006 0x11bc2088423084a) (w 0x1de2072c0b31442 0x1f6406b80e78bee 0x108c212844f06f2 0x104407284770166))))) (q (q (q (q (w 0x9f425a82b881af 0x2cc09c8423084a 0x23406b81390436 0x2362088aa300b6) (w 0xa9a06bc1950fb5 0x1de2072c12d0256 0x6920b4c7db0be6 0x2f404d405980b2)) (q (w 0x2dac5d280e9173e 0x1044211825904f6 0x10ac5cd82a08137 0x6564de877a81d3) (w 0x26a15cc5450995 0x26e0468aa30166 0x4e415fc0b3108d 0x1492046c08d0136))) (q (q (w 0x217204dc5c7079e 0xfa62cc849f0a8a 0xff62cd83230bd1 0x15e429285390d49) (w 0x10444d1808c880b 0x10ee0b684d6811b 0x30423f883b0861 0x1f1c32b868d0c36)) (q (w 0x68c55186590c7a 0x1c1a4808888b3 0xacc22c84890916 0x1edc0d381c3038e) (w 0xbc01380290ca6 0x194433383810006 0x10f455186590caa 0x10442118425079a)))) (q (q (q (w 0x9c31d87c6800f 0x304420861f005e 0xfac21884d10132 0x15d4551800707ca) (w 0x1faa003c411084a 0x86c48480298c62 0xf3400380090002 0x1e2088423084a)) (q (w 0x1d843bc8a150e91 0x1c02d40898fb2 0x117c3e94007811a 0x1fea159c4110846) (w 0xacc00344598dda 0xace1e68952800f 0x2af438e898f0edd 0x1f6a244c615117e))) (q (q (w 0x2ec3e784890be2 0xf94218874911de 0xace2278aa30566 0xeee119810d0775) (w 0x28c426783071475 0x69c0d18431045a 0xbc01380c10f8e 0x186c335863d0006)) (q (w 0x11f420886590cae 0xacc1e68aa300b6 0x10f40038b8f011a 0x1044211842500b6) (w 0x10c52d89348567 0x41f28431007e 0x1246000866b0913 0x2a8c5c783cd0cd5))))))) (q (q (q (q (q (q (w 0x1044212843d0846 0x1d8408c881c895b 0x69c11287790e92 0x1094256802f004e) (w 0x13456744ad8822 0xacc25687d8896b 0x10f421183cd0922 0x2340038b8f084a)) (q (w 0x12b62088aa300b6 0x1de426b8163115d 0x1d2447780bb0f36 0xf941f5847d0862) (w 0xf3424882b3095a 0x108c212843d089e 0x16c5518411171e 0x1e4828007011a))) (q (q (w 0x113c3e78b210fb5 0x12b606686b88567 0x23fc0948999018e 0x165c1328b311312) (w 0x1d543f2876d1006 0x11643b344d7809e 0x1f3a22cc04f0e1e 0x135c1bc85f101be)) (q (w 0xacc21087db014e 0x29c26b846f0822 0x1cfc2d683fc81bf 0x19aa1fec7570e7a) (w 0x145e01684d79546 0x2ccc59881310435 0x72c5c787df012e 0x12da0e5c0a71546)))) (q (q (q (w 0x161c25b45198b16 0x14a406585031182 0x165405387cf0e02 0x18563b0804f06f2) (w 0x86c30cc0ab16cd 0x1044132828d0262 0x1f4c2ca80a71546 0x104430a84210ec2)) (q (w 0x1f643a480df08fa 0x37e003808d00b6 0x11bc3ab89e90e79 0xf1c0d8461588ee) (w 0x10440e5861f8a2e 0xb420f847108ea 0x18c43b3861e8c63 0x18c62388475083e))) (q (q (w 0x18c431dc45f0841 0x1e1a318c6150822 0x1a2e50586519166 0xbe408c85f306bd) (w 0x1a2c3ac876f136a 0x11dc05386150c62 0x1cfc2f983fc8c2b 0x185447743fd8eae)) (q (w 0x16c00380df08ee 0x17642bc4007811a 0x1f7c1f487fa81bf 0x13dc25b46158fd2) (w 0x1fc424f85290c63 0x10ec2ca80850fce 0x254a042c3e507d6 0x26aa345c0850fa6))))) (q (q (q (q (w 0x1b6451846a5817a 0xbc01381a7045a 0x19641db86b10c1a 0x1a944ec847d0922) (w 0xde4345830b0506 0x287c04289528d17 0x37c35240859546 0x14a43bd40df84c2)) (q (w 0x1b662ca88530b92 0x68c1c882990861 0x15e4306802f004e 0x11f420884d901be) (w 0xbc01381a28f37 0x1b62013c9690c1a 0x1e6c2cf86d981ce 0xedc339802702da))) (q (q (w 0x104424886590cae 0x2143e9847d1546 0x113c21e87490d16 0x108c21283cd06f2) (w 0x2163ec8aa30822 0x1d2c3ab83e90e99 0x10602089348d17 0x104218479b82d6)) (q (w 0x18b42ff80bf02d6 0x1f1e0b683908083 0x199c3cd80270ce2 0xed428583810c66) (w 0xb455183b5875a 0x15d444c85ea8a17 0x5b421d84d50a76 0x25405f880a8c67)))) (q (q (q (w 0x10441d6850b0862 0xb4046805b1546 0x25a43e384308a17 0x10433b8009017a) (w 0x142c23f868d0d1e 0x23402d8aa30822 0x254405450b805a 0xeac1f284890862)) (q (w 0x1044016850b0ce3 0x23400380851546 0xacc210450b80b6 0x22f2159c4110a16) (w 0x177a285c30b0d4a 0x8b45a687170a26 0x180c30483c3044e 0x104356850b017e))) (q (q (w 0x11f45518411005a 0x1c5e141830b0d4a 0x108407ac0f516bd 0x214208830b0e2e) (w 0x1f560b183e88f8f 0x1a343f5c3b508fd 0x25a23fec4110082 0xacc3ec47d58faa)) (q (w 0x16c04680070f8e 0x2ac55187fc8567 0xeb440547c7805a 0x2fc020868d08fe) (w 0x10443e38431012a 0x1044338802d1546 0x18c2338c02d1546 0x207c2c98631893e)))))) (q (q (q (q (q (w 0xc723e3c74b0e9a 0x13c0ef431d809e 0xc6e027831a83bf 0x1baa374c04f0dd1) (w 0x13c47a46eb809e 0x14de02785368ffb 0x20ba415c04f12bd 0x13c20e482f809e)) (q (w 0x20ee027886c883b 0x22b2420c04f1341 0x13c4c24849809e 0x1e3e027878e9097) (w 0x4a196c04f0659 0x13c48f4013809e 0x7d602781f490a7 0x7200cc04f0031))) (q (q (w 0x13c376401d809e 0x1bee02786fa8ddb 0x88242ec04f1549 0x13c4a14221809e) (w 0xd6027803490db 0x267a37bc04f0ded 0x13c4cb4871809e 0x46e027811a90ef)) (q (w 0x8e244cc04f16b9 0x13c1644239809e 0x1c6e027871a8593 0x2d4a092c04f0249) (w 0x13c47448ad809e 0x70602781c0915f 0x1932027c04f118d 0x18bc4f9822f03c6)))) (q (q (q (w 0x86c3cd805304be 0x104339890316d6 0xe42326c02d0822 0x2406f84d90cf2) (w 0x10443e9864d01bf 0x19c4215847d1546 0x113c06c48bd810a 0x1f6c33885ad0842)) (q (w 0x1c04282b30822 0x64c02d808d0b72 0x2fc3e98b6681b3 0x2145518431012a) (w 0x16c06c847d011a 0x64c2dc80070842 0xa5440846718822 0x1ac42cf85410af2))) (q (q (w 0x19cc33c86d906de 0x2e141c881a313e6 0x8e00080230056 0x18bc4f981e30c89) (w 0x86c3cd805304be 0x1044f7867316d6 0x36423e8aa30046 0x10ac2088421089e)) (q (w 0x21415987d30ce2 0x16c04685b9000e 0x36423e80df0326 0x19c420885b9000e) (w 0x2343a4819300b6 0x278411740238326 0x2a8c30186110336 0x8bc0f28bb68057))))) (q (q (q (q (w 0x15e42d482bd15a2 0x25e401589350532 0x18ac00686270c06 0x7ba06fcaa30bf6) (w 0x1ec3248bad01d6 0x176414e8165032e 0x2a8c30485790b52 0x4c45028194832f)) (q (w 0x165412b82990342 0x3dc04581148337 0x13040b281e900f6 0x16a415e81a7034a) (w 0x37c0cd8579032e 0xedc1e383cf07a2 0x107c1bc80a70fa6 0x25400686270c1a))) (q (q (w 0x184c3e38aa3005a 0x10430686170c52 0x22f42188095017e 0x10440118379005a) (w 0x23400380851546 0x11f423d85b90566 0x8e0c9805b01b2 0x3a414e85db0875)) (q (w 0x65417c828f04ae 0x1f4c01581a10262 0x11f405382b30b2a 0x18ac49a837901b2) (w 0x25a4551895b0bf6 0x214016802302da 0x16e4003805b011a 0x64c04687490326)))) (q (q (q (w 0x10843e986188057 0x8c0b6895b0056 0x104404280d908fa 0x1c551808d00b6) (w 0xaea011c1930b72 0x66c2bc402b84be 0x18440158697045e 0x180c30685b9126a)) (q (w 0x1ee55185fb0c56 0x43c3088237034d 0x70c15a814701ee 0xa642bc8697057a) (w 0x18342dc807b02ca 0x17ec315800d0c4e 0xedc21883d11546 0x11d430689030c26))) (q (q (w 0x16c011847108ee 0x193c20f8379014e 0x16e4003802d0082 0x10440c98aa3011a) (w 0x2fc3268430801b 0x2a8c0468411001a 0x8c23a85b9000e 0x14da006c19300b6)) (q (w 0x1f7c3fd877f0232 0x8c23b800d0e1e 0x1d32006c19300b6 0x1ee39f87570b02) (w 0x198c045ca0d0af1 0xe44339867b06de 0x25a4352843102ca 0x3400480bd012e)))))))) (q (q (q (q (q (q (q (w 0x11bc046841100f6 0x11dc23a85b9000e 0x360c9805b0046 0x150c2ba820f0539) (w 0x3660b6843b09aa 0x21c151820d15dd 0x184408780d90856 0x11d41db83c707a2)) (q (w 0x16c011847108ee 0x10430b80270d66 0x17ec31589350822 0x234551896912b6) (w 0x16e4003802d02da 0xebc31a40878326 0x5b44b4895b010e 0x16e40038aa3001a))) (q (q (w 0x8c208863b0326 0x3601184110bfa 0x18340888825076d 0x14a043c02d1546) (w 0xa8c1e384970682 0x2fc0b584910862 0x10440208673010e 0x16e40038aa3011a)) (q (w 0x64c02d847108ea 0xb420f8023001a 0xdbc34c857881bf 0x3a4339839081d3) (w 0x25c3528431060a 0x104406f8009017a 0x11dc23a85b9000e 0x64c02d802308e2)))) (q (q (q (w 0x16644f240df801a 0x15e2074c7fb0fd2 0x28c434d834d052a 0x37c31d40f795d2) (w 0x8c23b80e90822 0x37e0c9805b08de 0x136457e80f7004d 0x116c38986590922)) (q (w 0x37c21184250916 0x2a8c046841101d2 0x11d42dc800708de 0x64c02d847108ee) (w 0x202a06fc023001a 0x4442108497078e 0x3de5518a2f08be 0x108c212845b0c69))) (q (q (w 0x5b44b4895b01ee 0x1c011800d01be 0x64c55184110b72 0x12f40948034801b) (w 0x127c2cb837909f2 0x25c04586a48047 0xb4013860d02ca 0x14e424880278cc6)) (q (w 0x11dc23a83b7168a 0x464011408b88e2 0x1f943c287ef1006 0x3ac24b40238eaa) (w 0xf3c01180df8b8e 0x11dc006808d078e 0x8e20f819300b6 0x22a07bc9cb0fed))))) (q (q (q (q (w 0x23402d84110046 0x107c07b81931546 0xf3c06f4023801a 0x1c28b808b878e) (w 0x11d400680f70046 0x107c0c9805b08e2 0x37e491876e8047 0x18ea08ac1eb028d)) (q (w 0x15e2011c4110046 0x199c336849d0052 0x86c004802d0702 0x144c21f85168053) (w 0x16c20884890052 0x15e2014c193011a 0xe0404b8667093a 0x104428b843f12ba))) (q (q (w 0x64c0038aa300b6 0x1d9a0a3c029005a 0xf120cac74f0396 0x16c01481471712) (w 0x64c046802d032a 0xfc49a40298822 0x14c2188043028f 0x10c20cbc21b12f2)) (q (w 0x65c5c4819b8722 0x1a34347862d0cee 0xeb41e788d908fe 0x16c20880290756) (w 0x107c0c98007011a 0xfa43844029805a 0x69e09587050e3a 0x1c4b680230051)))) (q (q (q (w 0x10c2014c1930822 0x104405f8491076a 0x64c551808d00b6 0x1cd40f685248397) (w 0x64c02d843f0b7e 0x72c30686a9076e 0x122440541cb9546 0x23420880ab0396)) (q (w 0xa40c9805b1546 0x107c4e5802d083e 0x72e011800d0fb2 0xdbc33b8197004d) (w 0x1a3434786930c5a 0x1ae2013c02d08fe 0x23643ec4197818a 0xeac1d683cf004e))) (q (q (w 0x23402d84110396 0x8c00681931546 0x22e2013c41f0052 0x1f7c2e282570b2e) (w 0x1434289874f171e 0x1044013896c8053 0x8e011800d0fb2 0x19aa013c5a51399)) (q (w 0x11c423a8aa30116 0xb422e819300b6 0x682045c4111636 0xd6c0e5c131044a) (w 0xa404541e5850e 0x29c046841108ba 0x75401a408b8326 0x46419481e5129a)))))) (q (q (q (q (q (w 0x1d543c2880302da 0x16c23b808b000e 0x29c0068193011a 0x19443ac41ef8046) (w 0x7941678734841b 0x202a0f2c119136a 0x16c4a981e502de 0x2ac05381931546)) (q (w 0x104423584210162 0x5bc0a3843083cb 0x51e31685ff071a 0x16c23f83ad03c9) (w 0x2ac05881470d1a 0x10440c9808d1546 0x12245c48430828f 0x8320b7c3ab07ca))) (q (q (w 0x5bc0f78023028e 0x234058846b0842 0x1d24208819300b6 0x51e0f78193011a) (w 0x11f42d08b1f0a2d 0x11ac210814708f6 0x51e0c9805b0822 0x36621d83eb01b1)) (q (w 0x7bc06c83e50fd5 0x2cf402086ad0d1a 0x11ac210805b0c1a 0x64c0468aa3145e) (w 0x8c0b6896912b6 0xa2011c411028e 0x234208802308d6 0x7bc3ec80a70326)))) (q (q (q (w 0xa649e8023801a 0x21206cc0130d99 0x104401480070bfa 0x8c0c9808d00b6) (w 0xaa425a8106800f 0x9940658321054a 0x11c423a861e8047 0xf3c248880a8053)) (q (w 0x65421087350b8e 0x2ac058846b05ce 0x2a8c046805b0822 0x682042c0070326) (w 0x28c408a83c30536 0x17ec30484310c56 0x15c423f8b6b07ca 0x1cd42e185c70d1a))) (q (q (w 0x11ac4e882e70082 0x16c20880ab0162 0x1c0c98aa3011a 0x272a020c0850116) (w 0x106020808b88d6 0x104042871712d9 0x64c046805b0822 0xc243244041800e)) (q (w 0x106020893c810b 0xf1c0558491010d 0x117c24b84230842 0x2a8c04684110222) (w 0x16c23884750fee 0x1c0c980410566 0x8a43434007801a 0x69401f8430801b))))) (q (q (q (q (w 0x3ac24b800d00a6 0x12ac31085c702ce 0x180c258821b026a 0x11d42388b450cea) (w 0x2340bc89d11546 0x2c4055819300b6 0x104421080070e06 0x236413189ac801b)) (q (w 0x274400685a1167a 0x23402d84110842 0x2ac00381931546 0x26b2006c4110846) (w 0x11ac00640418b76 0x2b445ca400d8116 0x128c2908027022b 0x4520a3caa30c06))) (q (q (w 0x171208acaa30c06 0x12bc08a856d05de 0x45610d814715da 0x1c0c25589750d01) (w 0x454551860300b6 0x10844a480ab0162 0x1c208819308d6 0x11ac2e34147801a)) (q (w 0x2bbc10280e282cf 0xfb40b380eb01e2 0x19140b2814707c2 0x4d402d8aa30c06) (w 0x45425584a5004e 0x64c4a480ab0162 0x3423584110842 0x23cc5b540f1800e)))) (q (q (q (w 0x2c408a84ab01e2 0x11ac4a484210156 0x36003800d0822 0x25242e280a716ad) (w 0x1d3c4f5813108d6 0x1044006850d0a26 0x360038193011a 0x3c620880ab0845)) (q (w 0x83409882f9050d 0x23bc30183fd0436 0x11bc5518477168a 0x1d245ce8778822b) (w 0x2220a3c11511de 0x1a04301821b0262 0x4540a3847b08fa 0x16c1be837b01e2))) (q (q (w 0x1c0c98aa3011a 0x104421180a7001a 0x66a078c4110842 0x45600480bd0f02) (w 0x4d402982050c91 0x12c4218825f0546 0x2fc5b5816b0436 0x196433a81150c06)) (q (w 0x51e23a8471168a 0x247203dc07b0ea9 0x1bfc0b6802b137e 0x2a2c42941678936) (w 0x5a417c859502df 0x1de403d81190fb2 0x11bc0c9841102ce 0x59e32e807b8942))))))) (q (q (q (q (q (q (w 0x814320865b00f5 0xa8c09a83e500a6 0x86c258843104be 0x180c05f8b6b02d6) (w 0x51c05581670cea 0x10841bd8aa306fa 0x3c400384110846 0x64c02d808d001a)) (q (w 0x4d41888a2680a7 0x5ac10d825f0546 0x1a0430180bf16d6 0x2ac029847b08fa) (w 0x108c210837d06f6 0x2a8c02d841101e2 0x26da029c0070326 0x1d84044881d0072))) (q (q (w 0x1d2408c87d9173a 0x23422f84a10ef2 0x14c00680070326 0x1ee22f80528073) (w 0x12c428a838b0f01 0x2a8c208849b14d6 0x2343124089800e 0x14c03d844f001a)) (q (w 0x343ec40f18326 0xa220b4c07b02cf 0x2dac10d82570262 0xdf408a860282d7) (w 0x19d40b58619084a 0x2a8c20884690d02 0x1c01c8053086e 0x64c02d80f108fa)))) (q (q (q (w 0x1d240b4859505f2 0x1de40c9807b011a 0x2b342bc403980f6 0x25c4ee8b7b0936) (w 0x19645c480870862 0xb4c59c40539546 0x1edc52f407b8d36 0x44403d85790c86)) (q (w 0x14c004821b094a 0xdf41bd8b450cb2 0x23420884230842 0x11d400680071546) (w 0x64c02d847108ee 0x51a004c45f0072 0x1044210837d06f6 0x64c0038aa300b6))) (q (q (w 0xdf40a340538012 0x64c551805b0822 0x14c22d8009000e 0x4ec4f189de80f7) (w 0x1a9c03d8425028e 0x24029845b0cb2 0x16c208847508e2 0x64c00680071546)) (q (w 0x2404681788013 0x45c36940538326 0x32c38883bb01aa 0x16540c9876104ca) (w 0x11f432c84a100f7 0x2a8c23d842106f6 0x108c05380530fb2 0x2400384110072))))) (q (q (q (q (w 0x1d240c9805b001a 0x3c60048193011a 0x174208ac00902cd 0x113442481df0a62) (w 0x41c08083310656 0x1b4c361811700fa 0x1ec1dd80b70172 0x1c0406584690cb2)) (q (w 0x2a8c2ca844f0ec2 0x2400384a108de 0x16c23e80f1086e 0x45401c80530326) (w 0x240c9808d0e92 0x1ee00e86b880a7 0x3c62f88a4f105d 0x16c23780890fa2))) (q (q (w 0x1d24380811500a6 0x243ed8193011a 0x12c45d986328203 0x20bc42487d10402) (w 0x17c45278a370277 0x51e3ed87011546 0x17c4527813b1071 0x2ac0a3846d07b6)) (q (w 0x165408083b1086a 0x23438087490fb6 0x2402d846f1546 0xdf4211811500a6) (w 0x1c20881930842 0x7400c86c08203 0x11bc078413b8026 0x1d243e887db0e02)))) (q (q (q (w 0x10dc044808d0012 0x16c02981150202 0xd4428540098326 0x1c551837d06f6) (w 0x1a9402d847d08f6 0x64c01c80090616 0x3d4212408980a6 0x2418580890842)) (q (w 0x26208803900a6 0x11bc07486ff08b1 0x1d3c287800700b6 0x243fb8193011a) (w 0x11dc3e94007801a 0x16c0048007001b 0x15343fe40078326 0x2ac1c686028013))) (q (q (w 0x108c34084310162 0x10c201cc4110e06 0x46401a4053870e 0x22600386e300b7) (w 0x2cc38f408d95f2 0x2daa078c00701d3 0x2be4078410184b2 0x10c2046c817011a)) (q (w 0xea43018387017e 0x42c24b83ff0156 0x1c8c0378aa30822 0x103403b40f1800e) (w 0xea414381fd0816 0x1adc1c3814f007a 0x2ec06280c90862 0x104410680f1024e)))))) (q (q (q (q (q (w 0x1c8c284806f014e 0x2cc39f403d800e 0xdec5a2803d00ef 0x2c6c220837906fa) (w 0x1de43c28aa30822 0x40452e403d811a 0x6f40a78757011b 0x32435d824f0a12)) (q (w 0x1bc06f80d5018a 0x11041bd80a7076e 0x104423a84711636 0x464003873b1546) (w 0xf440187870fb6 0x26004835c807b 0x2b1a06fc0a7102d 0x3c60a885050b2e))) (q (q (w 0x36208ac17b0ff9 0xc7206cc01d0032 0x51e1af83650486 0x59e282814d166d) (w 0x1cec211808901d1 0x1c12044c0070822 0x5a60968129165e 0x2220b5c0b30e91)) (q (w 0x2cc3ab419595f2 0x2c6c1bc80f10337 0x1f6c3f380a70822 0x25fc16784be834b) (w 0x6540d2880283cb 0x10442118089007a 0x165c0f282868113 0xcd4027419582a2)))) (q (q (q (w 0x1da0d2c0cb009f 0x1dec0538379032a 0x16342f441e58e46 0x166c06583351066) (w 0x10440f28b1a83df 0xf43bc8785000e 0xf620884230112 0xa2c37482670471)) (q (w 0x165417c8a8b050e 0x51c17982388113 0x1b9c08c814790aa 0x1bdc41b41e58be6) (w 0x17cc2ca82f91516 0x86e003872c841b 0x51a114c23906c5 0x2240b541478be6))) (q (q (w 0x22610d8423014e 0x108c053829101d1 0x1c20886e30232 0x23340f240e98be6) (w 0xf420880e9041a 0x22601e84110112 0x9a4064814f0d75 0x37c1458127050e)) (q (w 0x1c39d859505f2 0x108c0cd80df8232 0x22601e80890822 0x2b82074ca9d1095) (w 0x83642481e5866e 0x293c07485890516 0x2884074c5950b5a 0x1dc3c386ef0b72))))) (q (q (q (q (w 0x77a03bc817014e 0x11bc03b422f866e 0x212a01ec089007a 0xa1c2c4814915fe) (w 0x17ba03bc5950516 0x2262c68267109a 0x27ca046c4110119 0x1a941a68603017e)) (q (w 0x2b5c32442378612 0x243425d426393fe 0xa462e1851d0ae2 0x1c8414ac23704c5) (w 0x147442e429b8e72 0x19fc17387650b8e 0xea41c384311712 0x1d8c037850910f2))) (q (q (w 0xb41bc84110eda 0x25405f80868567 0x14241d483870862 0xa6c07882b300de) (w 0xb41bc80a70822 0xace5008b548537 0x2d1432c88b30535 0x1c1ff83c7091a)) (q (w 0x205c238847508de 0x6c4208842113aa 0x12ac0a2429b807a 0x9e45b4862f056b) (w 0x170c1e78571168a 0x1ce438f82e10b8e 0xd3c10283488577 0xd0617082bd84c6)))) (q (q (q (w 0x1d521a8c73d0eda 0xd44046823704c6 0x1044210802d13aa 0x2ad43a64263902e) (w 0x20c417381630306 0x166c3aa80cb066a 0x1964131822306a3 0xf1c2468b45076e)) (q (w 0xaec238847508de 0x10844ea8817005a 0x171a131c0070822 0x98c0d8436f85c2) (w 0xa520d8c03d0536 0x3c43f242638222 0xa6e2b88278852b 0x11d45a2865904c5))) (q (q (w 0x1f9a131c02d08e2 0x29c131837b032a 0x1044210837913aa 0xdba0cac8030e76) (w 0x6543ab808d1466 0x1c0d888030ede 0x27542088421102e 0x65601e847508e2)) (q (w 0x2ac01c867f010d 0x32c3f38b2b0fe2 0x23bc0d8873b1676 0x29c003827104ca) (w 0x27542088421102e 0xa4c01e847508e2 0x44c36f4263832a 0x1d5c0658341160a))))))))) (q (q (q (q (q (q (q (q (w 0x65405381b11006 0x205c01682630576 0xf4208842113aa 0xf3c1b74195800e) (w 0x65440187570cb2 0x10844ea82630362 0xf4208847508e2 0x6c60858126832b)) (q (w 0xb9c30482bd0436 0x10c405d8095017e 0x108401680a707ca 0x184a131c8170822) (w 0xb9c39a42bb8c96 0xf43b0826312a6 0x1f64131caa3032a 0xb9c2e342bd832a))) (q (q (w 0xd062088421079e 0xdec1bc80a7052a 0x1ce214ac4110842 0x1c15e82950682) (w 0x1ea14ac817007a 0x98a03dc0130032 0xd1a131c03d0682 0xaf613c8a7b03c6)) (q (w 0x1d521a0c4cd02ed 0xa5421182630166 0x22cc39d42638822 0xeae1318007052b) (w 0x1bc19680390fa1 0x6541f2842b13aa 0x1f4201cc2630756 0x2cac43d81630cca)))) (q (q (q (w 0x65401c84310176 0x98c20883ab04ca 0x1f9a01cc1950fb6 0xeac59d80391166) (w 0xe61318817014e 0xf401c843f14fd 0xcb614d85c28073 0xdbc17083ab8956)) (q (w 0x13e439843b18e92 0xfac09884d10976 0x15b44a9827907ca 0xf3c2e187350ae2) (w 0x1cbc1b782e10a3a 0xec41bc89d50e3e 0x65420884210072 0x1d5a1dac007007a))) (q (q (w 0xf401c846f06a2 0x512131c263076a 0x15c45b4827914b6 0xdbc17083cf0b86) (w 0xb401c83b104c6 0x1c20888170842 0x6543ec8195007a 0xc9459186648073)) (q (w 0x141429484ba828b 0xd3c0f18794832b 0x15d412f8621023e 0x2ac11b808716d6) (w 0xb400387210222 0x2d142388475102e 0x104401e842106f6 0x203c3b242639546))))) (q (q (q (q (w 0x3a21a8c387071a 0x140443783b18be2 0xd44218867f0eca 0x2ac24b808707fe) (w 0xde4053806f0222 0xd4620888170842 0xb3c0988795069d 0x15d412f828b051a)) (q (w 0x8dc0438b6b04ae 0xe42ca81110156 0x11d440b802d014e 0x10841bd8b4508e2) (w 0x8de5518411007a 0x98c11b83510edd 0x11c423a803908de 0xa42104237807a))) (q (q (w 0x8dc01e88170822 0x29c38083b08053 0x4b4094828c846f 0xd462ca80e904c7) (w 0xe423782370fb5 0xa620884230052 0xa540bd833116c1 0x29c14582631092)) (q (w 0x9942ca8007102e 0x270a014c0390052 0x1cf211bc599066e 0xe1c40742958446) (w 0x17b41ff84310e9a 0x21c24b806f017e 0x23408880ab0e3e 0x2a8c003837b076e)))) (q (q (q (w 0xa4211842106f2 0xf423884750822 0x21c111874a810f 0x63c01e8029052a) (w 0x10841bc803908de 0x5ac211403d8822 0xf601e84110052 0xa4043c19b0845)) (q (w 0xe44f4803d0822 0x1044014808708de 0x17c41068a368053 0xf622f80288073) (w 0x1f620b5c1270e59 0x11ac23787010072 0x83601e8029089e 0x1d22014c46b0051))) (q (q (w 0x2162106c20d007a 0x9140ef4295819a 0x14240db83b58476 0x11bc2f880d68777) (w 0x35e014803d0fb2 0x2bc43bc8119028d 0x1c043ec80d704b2 0x1c014803d0e5a)) (q (w 0xd042bc4029841a 0x165c0a888e681af 0xcc419581de841b 0xf401487da8657) (w 0xf608580348053 0x205c05381b10925 0x2d9408786c88683 0x29c39184930232)))))) (q (q (q (q (q (w 0x2ec22f84110846 0xf1601480071012 0xd0640480bb0681 0xa41e283d188be) (w 0x15ac10b8848878b 0x14bc2058ac30b96 0x12144dc42178b2a 0x15342b343ed8906)) (q (w 0xf5417a8849076a 0x16b429785c90b96 0x103436543d58b2a 0x15a1fec3a90226) (w 0x2e6202bc17d0102 0x10ee2168081808a 0xe765a7839d081d 0x14c40de81f70b9d))) (q (q (w 0x10fe2f88509048a 0xf160148abb0789 0x11063a48b3b0f9d 0x49a226c131095d) (w 0x1de408c8817014e 0x1f6222cc8090176 0x1de4227882d08d6 0xa41e2821b08b2)) (q (w 0x3a210dc3c50e92 0x108a074c423014e 0xa7222cc41116ee 0x116418483c30406) (w 0x15c440585210c8a 0x180c2e385c3079e 0x27fc04a80b105ce 0x11455184230842)))) (q (q (q (w 0x11ac4048411085a 0x120c2428a948787 0x1c042f8835107aa 0x1f6421180a706a3) (w 0xf0c00384110e5a 0x1d2401483c50436 0xd443964459878a 0x212451b4351800e)) (q (w 0x2e4361805f00ae 0x10b41c38351016e 0x1c043ec88090176 0x113c00384110e5a) (w 0xd46256876c80af 0xf1410d83c300ad 0x10fa02bc4590052 0x1d2210dc04f00de))) (q (q (w 0x1f6202bc3c500ae 0x1de408c81471346 0x1c04003872d0822 0x2ec380821a828f) (w 0x2cc211844f0ec2 0x1cb4208893f0fb2 0x15c1e28809000e 0xb745a1421b8052)) (q (w 0x51c579821a8787 0x2caa02bc057078a 0xb7c300414784da 0xf1618c81de8437) (w 0x37a21fc45d0681 0x1f6c21f880308be 0x1e1c003873b0052 0x1f6a06fc0570eae))))) (q (q (q (q (w 0x37e02b80df1242 0x2cac2c784ff0eb5 0x37c55d87da887f 0x2a1a014c0570052) (w 0x165455c4057821e 0x1aac13480570e72 0x354364806700c2 0x202405d811916ca)) (q (w 0x29c003871f08ee 0x1cb202bc0070e5a 0x1c8c0038057120a 0x1c6202bc029000e) (w 0x35a033c129142a 0xa7c15085d90622 0x15e426484d881af 0xac43fc82b70082))) (q (q (w 0x2dea020c5a10bba 0x2dba06fc5790992 0x10b42ee83e706d2 0xa5c06f42b78822) (w 0xf9c32c8041056e 0x10b42ee8369008a 0x20242338457084a 0x10442d08807102e)) (q (w 0xcac43540df8052 0x32c59a42b79092 0x994143881b0292 0x53c4f3816a88b3) (w 0x5ae08c8007050e 0x5ac234c2cf1271 0x5aa23fc02908ee 0x1f620b5c02908ee)))) (q (q (q (w 0x11fc0b5848985f2 0x24f40148477014e 0x141c11c81bc82d7 0x20aa23fc1510852) (w 0x4643ec848d81ce 0xbe40b5802908ee 0x5ac01484770fb2 0x25342ca8a8a8923)) (q (w 0x5ac24881d50e32 0x17c586416b80ae 0x11dc0b5877883ab 0x90c18d416b8052) (w 0x1d22121cb0306ca 0x5ae014847702d6 0xd6a1e2c31f0789 0x11a40d7c287035e))) (q (q (w 0x202418180bb01aa 0x5ac08c8029100e 0xc6c0d7449180ae 0x52409480bb01aa) (w 0x12442448809050e 0x15c0b5811907a2 0xf44380848c835f 0x6ca244c3d10fb2)) (q (w 0x1ae411c817d00be 0xbc44a682850e32 0x2e406f848905f2 0x4640d780a7016e) (w 0x1de206fc16b00ae 0x37c0b5805707a2 0x5ac1e8874881bf 0x90a02bc0df00ae))))))) (q (q (q (q (q (q (w 0x18fc52140df8bee 0x82c023816b82ee 0x10c440882a3099e 0xa4185847d0822) (w 0x2b7c02b4047800e 0x82c0b541af8052 0x178c1d183e7099e 0x10b402280070616)) (q (w 0x5ae01488090822 0x6be00381af0e59 0x128c2bc80970ca5 0x107c33589ff11b2) (w 0x104432c85a1005a 0x10444b685a1163e 0x15c551847d08f6 0x2d8204bc93d0052))) (q (q (w 0x21240bd81b38656 0x98c132886111fe 0x1f643b082858b2a 0xa423b80970547) (w 0x5241954097835e 0xf46424829511ce 0x12260c284fb0371 0xcc42ca801707a1)) (q (w 0x1d843ec86c3052a 0x2dc05c893d0663 0xa423b8097014e 0x6c41a44097835e) (w 0xdec3e78ae5059e 0x18341db86190842 0x2ec55184110162 0x3c43e741b1817e)))) (q (q (q (w 0xf341db860d06fa 0x6c440b842506f2 0x1a940d784770822 0x15c02380bf0616) (w 0x11ec23e8aa3012e 0x126459340f18052 0x122425e81b90fa2 0x1f3c2cb81510a0e)) (q (w 0xdf41bc86c300be 0x10941e683b70c1a 0x29c05b80b9102e 0x1a9421580bf01e2) (w 0x2a8c04b830b008e 0x104423b847b08fa 0x11e0d7802900ae 0x1c4a04bc20f0a81))) (q (q (w 0x11043b040f190c6 0xf460238b8c8363 0x11061b5845713ed 0xa8a142c2850fb1) (w 0x10b40d8837d0882 0xd2a0d8c3cd0822 0x14fc4aa8a79023e 0x264208fc49b0bc6)) (q (w 0x47c18685d702ea 0xd5c04c849b0af2 0x26622883cd0182 0xf7c30e863916f6) (w 0x49c08584950ea2 0x10941e681b108a2 0x287400383d1102e 0x10b4022836b0176))))) (q (q (q (q (w 0x15c02388090822 0xcc2060c1af0052 0x2e440b8adf08d6 0x6bc06080a7016e) (w 0x2c5a060c02900ae 0x5ac060411f82a2 0x1d22023c057008e 0x11c01480c188ee)) (q (w 0x1d245a380f082eb 0x1c7c3a0843f0e9a 0xe1c05d873d000e 0x109404a842d008a) (w 0x104401484211012 0x1d22078c04702ea 0x1c38f841f0682 0x14241fe8098835f))) (q (q (w 0x18fc0378045143a 0xde43a487130c46 0xe1c21f874d0712 0x205c3a088090176) (w 0x1cf4208842d035e 0x5d407880070e3e 0x2660148057008e 0x11c04c80c102d5)) (q (w 0x21da023c02900ae 0x1c043ec80578232 0x10443c940998ef2 0x274c1a340f1808e) (w 0x5d649f804682d7 0x183433585ed0fa1 0x95c12e802f1656 0xedc16f8af10502)))) (q (q (q (w 0x11c065809906d2 0x11f423d841f079a 0x205a0d7c02908ee 0x11c0ba81af0166) (w 0xa423b876101e2 0x7ac01782b481e3 0x5d617085c10502 0x1c23b80f10e59)) (q (w 0x180c4d740f18052 0x109421080ad016a 0x1040ba8312835f 0x195c32c862f0cb6) (w 0x2c7c20f8457135e 0xf9c0d7820f0b42 0x2a8c21680451532 0x2d453940418822))) (q (q (w 0x108c5b182b1015a 0x11410780411122 0x2a8c404842d1532 0x1c20885a1100e) (w 0x10607880470052 0x2e4a0bac69d1131 0x109421680ad016a 0x11c2088aa31012)) (q (w 0xda410d41af81e2 0x233404c41b1808a 0x202421681b10822 0x10407880470822) (w 0x117c3b04041835e 0x10ec40440418082 0x104208842301e2 0x13341c84041808e)))))) (q (q (q (q (q (w 0x18f42ec86790af2 0x10ac06b82a1053e 0xbc565409988fa 0x35e212827d079a) (w 0x180c32283111745 0xac401781e90c1a 0x2f405980d681e3 0x11ec23e80990862)) (q (w 0x10440808259000e 0x10402380291546 0x9ec1e680f08133 0x2a8c12c842504fa) (w 0x209c40480bd0166 0xa420881010132 0x10444658041008e 0x342ee4029808e))) (q (q (w 0x36014850f0a26 0x58c0c184d30fd1 0xa9a020c5110a1e 0x1ccc0208047866a) (w 0x343fd859b000e 0xa43a7876704ca 0x2ec02082aa8133 0x1c01487331012)) (q (w 0x3c6045802881af 0x10943ef80a7161d 0x113440541af9472 0x6c6053802d051a) (w 0x11bc3fd870f0071 0x6c440b821b889e 0x3c43fb8595035e 0x1ccc3cc83af0a1a)))) (q (q (q (w 0x95c006874f000e 0x1444289857904c2 0x6c620880990052 0x28e40d785970fbd) (w 0x108c424894e835f 0x16b42ca821b046e 0xe343f480f10fee 0x1c3c0d880bf0862)) (q (w 0x11bc04c800d0ff6 0x1444289857904ae 0x36014874f0822 0x1fdc3ef8595023d) (w 0x27bc280808b06fa 0x6bc26983790fd2 0x15e412b8299085a 0x104440480bd017e))) (q (q (w 0x144428783b30a26 0x1d3c04c800d0f32 0x3600380290e66 0x11dc3fd859b008d) (w 0x1c39980410fa6 0x15e412b82590ece 0x104400685110a26 0x166c3fd40078052)) (q (w 0x143c00385dd01ae 0x15e412c876704ae 0x3428884110a26 0xa143a440078052) (w 0x36053847715ba 0x1c014c8b31001 0x36003800d0ea6 0x32c09381dd0fad))))) (q (q (q (q (w 0x36053800d000e 0x1d4a020cadf0e91 0x45422c4047800e 0x29c3c1832116c2) (w 0x1c00687530e2a 0x22e22e8918801b 0x1e9c14384690ffd 0x23fc15b4099829e)) (q (w 0x252441187ff0516 0x26438a82650e86 0x95204cc0070822 0xaac195814916fa) (w 0x1e8c02f82950302 0x99406580b9016e 0x3404c80070e2a 0x1c3a980070052))) (q (q (w 0x31406487a2801b 0x2ec5b887d68053 0x15242704099800e 0x4644bb812681af) (w 0x104404c8add0f06 0x11ac49d4099800e 0x235c02983a881e3 0x104428480f106f2)) (q (w 0x1f5c037811108d6 0xdf40784053800e 0x171c28f8b450c06 0x44454382e708d6) (w 0x2fc05e8aa30fae 0x34003876b00a6 0xf638a803c801b 0x17d412780090bd5)))) (q (q (q (w 0x1c5401e849308de 0xca400387d708d6 0x264400800d0f06 0x1c3eb4009800e) (w 0x1c542f880e8801b 0x124c23b880108de 0x1c088845f0822 0x14e2418726807b)) (q (w 0x1c3ff803d0019 0xbe408c80de807b 0x243ff803d0f06 0x1dca004c0070e2a) (w 0xcec2dc841112ee 0x1e8a01ec0070fc6 0x2660ea80d500ca 0x16a01ec0090079))) (q (q (w 0x1f5c5b888010e2a 0x37e003803d0f06 0x17c074c5050379 0x139c04c80b90f46) (w 0x8e406f80bb0232 0x1c5401e87830852 0x1c00487e302a2 0x14a428284b8807b)) (q (w 0x5442cb897f0133 0x3c643e81de81bf 0x117c208892901bd 0xf43ff80070fae) (w 0x2600380090fc6 0x2124362897b01e1 0xf60dc81bd0426 0x37e0a8806f0a0e)))))))) (q (q (q (q (q (w 0x24ea078c0c50d7d 0x5cc306411f88ba 0x1ae20d7c805076e 0xf20d8c06500be) (w 0x77a01ec15110de 0xa2c14382670292 0x26004804683ab 0x264032805f06ed)) (q (w 0x5442738505007a 0x14ac1c184ba808f 0x14e242805283bb 0x15340dd82190bd5) (w 0x1dc17a8849076a 0xf54053805300ef 0x108c284806f0e2a 0x11b210dc45f0822))) (q (q (w 0x2c6212ac3db088a 0xc340b5428584b2 0x65e064819682d7 0x12f214ac53b09c5) (w 0x3c214cc57b0b0e 0x31435d40f18192 0xd1441342a38192 0x255c1b942a7968a)) (q (w 0xade1098190856b 0x2722123c2cf048d 0xce429243318412 0xd0649080088673) (w 0x6a21a2c3f9091d 0x6d20d4c24f0232 0x2b2a1a5c1290256 0xa521abc38d0712)))) (q (q (q (w 0xbc2124295870e 0x174a1d7c27d173e 0xece5a4826b1296 0xc1e8c45b0cd5) (w 0xebe1d784250846 0x29ca000c00107a1 0x20021e8c3050612 0xc1404243d595be)) (q (w 0x8a618d8228810b 0x46412182fb05e6 0x5342c7809887f3 0x164c06581a51066) (w 0xd061a0800c834b 0x2621fec0d703bd 0x4dc5d840998252 0x35411280588857))) (q (q (w 0x179c1fd885e80b3 0x46442943fb8b5a 0xa0409186f28877 0x10fe298831c8247) (w 0x110620785311075 0x20e2226c3f90e61 0x15a222cc40f087e 0x29c443684698a8e)) (q (w 0x1c542d785b10e4e 0x12e41c1803b15f6 0x127c2c98529096e 0x4645d5403b89f2) (w 0x248421d87528913 0x128400387150682 0x9c401d400d801a 0x1fb400687e30682))))) (q (q (q (q (w 0x1a0c0ef403b800e 0xd7c1b282150d8e 0x2c4a21dc2f90e2a 0x14a42c984b70706) (w 0xec3a982f9091b 0x343f1849f09f2 0x352006c0070fda 0x84c271403b80c2)) (q (w 0x362fb800c8923 0x158a24cc9210fad 0x21c42a2840f087e 0x1c5421d8852887f) (w 0x123624f848c8877 0x1c541fc81190875 0x12765b286da8877 0x12961c2815b0979))) (q (q (w 0x10ee3a985f70875 0xbec18d44ad8932 0xd1452e867a895f 0x137a1a2c4110846) (w 0x17342aa857b0afe 0xc0c2cf810b06c2 0xf7c53e85dd092a 0x11442e78b7b07ce)) (q (w 0x1141a2844f08b6 0x11dc44d8809070e 0xfd438d44b58822 0x12dc2d7886d0706) (w 0x13cc3e743f58972 0x158c29484bf8e5a 0x123425f44c189d6 0x164c47e448d89d6)))) (q (q (q (w 0x1b8c27987050993 0x13362758129025e 0x13ac55184b50919 0x130225ac00d095a) (w 0x21044368549119a 0x104426684b505e6 0xd9225ac4ad001a 0x134612784c18232)) (q (w 0xcc2b1852902c1 0x21044578549036a 0xd2c26882fb05e6 0x6ea019c271049e) (w 0x12d20b0c86f0472 0xce00684eb0066 0x25cc341858b07e9 0x1f421fac5290b26))) (w 0xce2088033119a 0x10fc25ac9510fcd 0x134627584cd07ea 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17614299425298978950484433854215503879),(2,1182075622925584638699248678375628351238979588),(3,66527433515093),(4,6235476935654773530676),(5,9445881489759424290976),(6,76471679011276489138823253),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,8191223664072585445536),(19,563003834994483255),(20,10134519928),(21,441397847418920998),(24,103366240837765),(25,5192923314530062777787816625217589),(26,1148524019999588512),(28,9408979010358152175778),(29,87970997764231),(30,9335097462316812542088),(32,6641399871522575228980),(35,1139544861512736937),(39,9408663730893022838934),(41,140202699489400),(43,139101174423714),(44,53500871151672242982952998),(45,140200686035106),(46,936845490254913671),(49,69827377856572),(51,869295345544487036),(56,3394583748518380445701),(59,42540468506034024875989613248339148936),(60,108313439215748),(61,1135026966690889852),(63,127005875388591),(64,3136266277794537988117),(66,14905446628856175190060),(67,9371756706652786171986),(68,631423777164660392066855305378),(69,4686035998007800537120),(70,123615875171906914477318165),(71,563003285440184340),(75,1648378493358686271),(76,9335151505515360886947),(77,110016861721360227189096492),(82,572017632124526614),(96,810717758291107892),(97,10256777048639016419346),(107,9076843046387410395302),(108,981897982156111924),(110,454896551270432809),(111,1139536611954204834),(113,4612172457768839995430),(114,135252682399907),(115,141304223498304),(116,1031421083033829512),(120,100065692647478),(121,8117378109642684268596),(122,51131653275669),(123,16912310364),(128,391858251249393671),(130,572010485164728400),(138,58337644489923968843964578),(141,7121298999747663904913),(143,54708505492010290637348932),(144,8560104498502420471974),(145,5192923322689463487414233655967764),(146,631425590922509368908993396908),(147,92919471194260),(157,1035947774888738918),(158,50583374045252),(161,722988418740655753939327975428),(162,906210194384796718875747663942),(163,1040432130579153043),(174,810742502202318980),(175,53330676514864),(176,8560158547195238596744),(179,1099004218327802025),(180,99516742271076),(181,572024227247915055),(183,5192923329947593612037680822288544),(185,468430991934283783),(186,348491185633619225716220577145691166810274),(187,10847144907794660253702),(188,69275675443252),(195,9445881522748867059900),(198,819750800968704134),(199,1148557008570138820),(200,1035927981531652230),(202,1139536612960837796),(203,138548599619708),(205,1144013269855019029),(210,9408979014203959746722),(211,89618654216292),(212,140750441865385),(213,752167665607172197),(214,2398355985748178935849),(215,1182081070102540199220044141508099173890801668),(216,1135000024628928636),(217,100616858026146),(224,77078356160925530878091426),(226,4685909891720273322016),(229,797227850733527078),(230,135252212596902),(231,626473226745202394264494555204),(233,68726725238869),(234,73751411787511295856885908),(235,138551150149807),(236,212945636320753039272520499204),(237,9003038032051945513128),(238,127558718431396),(239,102266259734690),(242,140754602934447),(247,140754602934455),(250,633901773675207329297907171490),(253,77380587534779238151790760),(262,1031427681043259561),(264,119687567306487366009823269),(267,77380587633865028164559010),(269,5192928284426099745624987273977941),(271,572025879535558743),(272,1153027619626958993),(273,53332018733109),(276,77378373736312819101745312),(279,1148522920823586978),(280,119989097627488584571437060),(282,9335115478367811158180),(283,1148555359436914863),(284,869296994543542434),(286,1035925232349929606),(289,9445602263832808669344),(291,869291495843684413),(294,68723436593188),(298,15906627805),(305,134152566628500),(321,38387232159450402621153321),(322,571992890495377430),(323,103366241058964),(328,574473396463276071850569334837),(330,1044962118283944007),(332,1112516666678870180),(333,67623992074276),(337,139648111247486),(338,104465886920854),(339,539061437393782748522743209248337298997254),(342,1107989974220185750),(344,69825297096763),(345,727940178971584252433408524311),(346,74356280534697629862477956),(347,1035927981732978822),(348,1153061709118496958),(349,32040297805993102333558828),(350,16616688747296235092697038377055305734),(351,46732935602212),(356,869298093988085922),(362,68726725025851),(383,100617059377302),(384,9445881510650816422063),(387,14905541226988472623148),(395,38085074311363111413989420),(397,106115691282594),(398,1148524020670759074),(402,495453140528439366),(405,105015642783906),(406,563000534983155748),(408,38085074315869460290175015),(409,68725181653069),(412,32947139744644019507281964),(416,761166618121920597),(418,2069045968353243100729199479398406),(421,127555161366691),(424,9297839136966555172918),(425,3837386668332997222408),(427,2150190460839210870385628521054212),(435,80273342496835),(439,563009333223759925),(440,887298196832829572),(441,896305396087570564),(442,14631461010),(443,124804368744580),(447,3099395315889445421062),(448,1459221259950268420),(453,3837377684775725506565),(455,1468220762757849094),(456,1468229558850871302),(459,574473699137772625688639185032),(461,463904850171043881),(462,9408979015304477073461),(463,53330676531248),(465,572008833883758630),(469,37782953708079374922121269),(471,1182075624587606478117804563396240571059306502),(472,9408979010355534774420),(473,631419546256333135290557579426),(474,102266461036706),(475,15053020595190753755202),(476,923326993851793540),(477,6862949995027451101320),(478,932334193106534532),(479,119989023840511190087385094),(480,986377388634980484),(481,454899300049502253),(482,869299743725289634),(484,53332622811168),(488,2150098845719631841347876782391300),(490,9371486474731889795137),(491,1153052362061488304),(492,463926291654434857),(494,9335097462319832539309),(500,140203236565158),(502,1148540514217754688),(503,38387453479846891496267846),(504,563003285842878496),(505,77380034150470326601253037),(506,77380587552798584799199394),(508,1153060605781156002),(509,9445881522749001294014),(510,609136625549358421578226122914),(514,302090316577803481804960055340),(519,140204712976574),(526,105015844151461),(532,1031430430090764457),(533,21103644531929143198848045331077283846),(541,139101173907508),(542,52232909922324),(543,77380661434352123629805730),(544,9408979018605227597986),(547,74357940935342691024781490),(548,139652943691931),(550,77380587543771592254079016),(556,633902378470266639970897199266),(564,9445777927860393730224),(575,8449478080004202184840),(576,311992929939422362203222278210),(579,30830597092504843537399812),(580,140750441906359),(582,633901773195447857194508034144),(584,8781695141206178537647),(588,65976536834101),(590,720658413684457488),(594,9003056068993060610181),(598,1139516816650592341),(599,1139516821416157346),(600,4464575992130506661895),(602,9371972902526926135401),(605,1062977070777794724),(607,1026913082138239072),(608,140750441906352),(612,1139538264443338916),(613,9445881521099197178046),(614,1139503075641204841),(616,5192923326017293403675979391377513),(619,32040223973969267557703684),(620,222108194734179),(621,633902378359536635932738773170),(622,12282282047),(625,1071984270166769830),(627,125906229469331),(651,32040223973969267557703701),(652,9261364533069216522436),(653,441403896880578610),(658,1639370194458083372),(659,1639378441399271468),(665,572025878461669447),(666,76473561146694288360972484),(673,1648386740299874350),(677,140754602811582),(679,1148545463832297679),(725,9408695262138332397718),(731,74357940935341590908985522),(734,262474119626695511910847709250),(754,572025877991931983),(757,1153061708313116862),(766,53332018872340),(767,1769950938648330244),(769,1787965337157812228),(770,414377898519330836),(771,1751958533056086060),(772,1823994134176776196),(773,140203236565190),(775,81919790981188),(778,747666814557536356),(784,262470492037476332793191841836),(785,3350807),(791,3252517),(792,1099008066954502340),(796,3252519),(797,53332018872388),(800,1769972931565568044),(802,1783483730447679532),(803,140204712976567),(804,1819512527466643500),(805,1842030525603495980),(810,14352044320389790793794),(811,14499618272979467206722),(812,14942340130748496445506),(818,544992186539229222),(820,3219781),(823,179776997064803),(827,3285319),(830,544996034964398118),(832,14610298737421724516418),(833,1153060608197230779),(834,127005338443912),(835,32039854998555396720312336),(836,3318097),(837,6641575533349660557364),(840,80273342496875),(842,15089936610131060293671),(843,15053110685878018850874),(849,15053034108739421585474),(850,47832917008403),(855,1026900988382969956),(858,80273342496852),(859,864771401797632064),(860,1134987379439861884),(861,1143994578694602878),(862,80273342496854),(863,819735405523927094),(864,1035908187637710950),(865,80273342496864),(870,810728206269186100),(874,8486529173794392449040),(880,544994935452770340),(882,68726255427661),(885,1040435979809554582),(886,9408979010355669147810),(888,1148544912331382946),(890,3837377668281373466665),(893,77380587633839737786450082),(895,495452590638030889),(897,563007134804648013),(899,468429892288651341),(901,1035953266741813289),(902,454893802491289620),(905,123314344747336099095494722),(922,68725584339004),(941,8560329705973257527465),(948,31435797989182994966487072),(965,3911173669917072728105),(967,9408663734191759048854),(970,17282012711237326575327518455906025508),(971,9445881513402213130416),(974,9445881513402145570985),(975,454892702778163205),(977,80273342496888),(981,633902377658542324192136994978),(1002,9408879935005714210835),(1008,14462814842529937571886),(1018,626471413061253009550160543838),(1022,869298644079460514),(1027,69827377741886),(1028,51682885672982),(1029,30225949706249592599789572),(1030,69825297276990),(1031,8523332619641111781512),(1033,51682885394454),(1034,34088551882774),(1036,10134519892),(1037,135802303979668),(1039,1067452076055625780),(1040,130300450209876),(1043,51682885673030),(1044,1148553160883421371),(1045,1153027620096721056),(1049,140200014921878),(1050,9335151507164830122180),(1051,1153027620231151785),(1052,9445881522748867313852),(1053,1148522920622260386),(1054,572024229194113079),(1055,1026887242541228128),(1056,1139516821281816738),(1057,3173137230899041058820),(1058,633901773896676370955582980116),(1059,30240126828564),(1060,1139514621721690274),(1063,139104663568436),(1064,9445881513402212679855),(1066,140754602696880),(1067,1148522370866495638),(1069,2990417),(1072,1098981675453816980),(1074,127005405552775),(1075,1153061709319749815),(1076,8781695141206178586793),(1077,855784546259771542),(1078,106115355779234),(1079,127554691555464),(1080,1148544911525945506),(1081,47834460618772),(1082,69825498669118),(1085,1148518522240155798),(1087,1044930232648499336),(1088,8560158544446727987336),(1089,1153027620230996128),(1090,10134519894),(1091,1153052358101770376),(1092,106114214838408),(1093,35737685082132),(1094,69827377766453),(1095,32989040254996),(1096,69827377725500),(1097,571992890495352870),(1098,68723033915428),(1099,68725651243059),(1100,633901773896676362166604251298),(1101,572010484829143110),(1102,1148524020133937302),(1103,274854729019115366590001463342),(1104,17613609726801645310645872814238875652),(1105,572024230267854903),(1106,35737685065760),(1107,9445881522749001547998),(1108,262468981064678267941168398340),(1109,3837386668333064380454),(1110,631424986976139917556459077794),(1111,1040433780048076967),(1112,32989040255012),(1113,17114259637),(1114,572010484829167686),(1115,436899746759057425),(1117,34088551882790),(1121,75566866777478066511241399),(1122,3837377660034230853670),(1124,571992890495377446),(1126,53332018872373),(1127,69822679752751),(1128,4686035998007666155573),(1129,1148555905367113890),(1130,562985691106377760),(1131,114905475416096),(1132,69827377856604),(1133,1153027620096827559),(1134,423386199232012307),(1135,314473646127153998484904353836),(1136,563017029805252677),(1138,1107989974220185766),(1139,1098981675453816996),(1141,9003042535651304448173),(1142,67623992074260),(1144,563009333223923732),(1145,68726725247027),(1147,68725651431484),(1148,563000536661000252),(1149,53332018757652),(1154,53332153114644),(1155,53332622876704),(1157,1044935730206638215),(1159,1148553160883396798),(1160,9445881522749001547966),(1161,47834460635158),(1162,30240126844950),(1163,9408979019154983493822),(1164,572010485164728352),(1165,563000534983155732),(1168,53332153114677),(1171,46733271162933),(1173,563017030140862524),(1174,292766963879641105),(1175,67626274054214),(1176,53332622934081),(1177,130300517253180),(1182,68725315903508),(1183,68725315903541),(1184,436895898266763281),(1186,1153027620231045280),(1187,636364051456599911014700556424),(1194,314470321470415540720478142508),(1200,74357424264358147099336872),(1201,9076838540034976899143),(1202,9445602264932722991264),(1203,127006345191605),(1204,47832447107091),(1205,490942942623146004),(1207,563017029335531597),(1208,1148524020133937318),(1209,1153060609606852796),(1211,81922005573714),(1213,124807187701924),(1214,1153061709118496990),(1215,124806717800596),(1216,9408911461862038323366),(1217,1040432131183132807),(1219,121501739794452),(1221,9445881521099733713007),(1222,14315123789751604518916),(1225,1040435979809603759),(1226,1040435979809628310),(1229,69827377766460),(1230,1148524020133961878),(1234,106115154362518),(1235,69827377872958),(1240,69825498669088),(1241,572010485097603104),(1243,1026918033095172228),(1244,981897982156210240),(1245,247725470047715335),(1248,869298094457880736),(1250,563003285440167968),(1251,16912310332),(1252,38085074315869460290191404),(1253,8389484636),(1255,68725651243067),(1256,8389361723),(1259,824241753930367072),(1261,37480722203628425615786028),(1268,140204712902839),(1270,1139542110049312935),(1273,30239858483222),(1274,247725470584791078),(1276,69826371084375),(1277,68725651152941),(1278,33551602663459632861003820),(1279,68725651284027),(1280,468430992672219143),(1283,486445941273698340),(1284,3837386691975785865248),(1287,9445881511203122577584),(1288,486445941273698372),(1292,8523702366),(1293,69825297104955),(1294,69825297129531),(1296,141295700901952),(1297,6752319076777224814644),(1298,1153061707843354814),(1299,2576128491667288936085707345477676),(1300,1044943978355630216),(1301,21103644601263457654040081686669410348),(1302,108312969494662),(1304,14905446628855839596585),(1306,1148555359436914878),(1307,1148557007965880501),(1310,1153060608667254845),(1311,2576128490155799620174094440783916),(1312,269902968788186869195566759997),(1314,105561505751093),(1315,1148553160413692070),(1316,170161456337575601869779096912309474443270),(1317,571992890025566240),(1318,9076843046387410460847),(1319,140204712566957),(1320,9408839382824302059682),(1321,119860593524822),(1322,1153027620096893104),(1323,563005484933161020),(1324,103912372674652),(1326,15089819494550180372486),(1328,1044935730676441223),(1329,50583642480708),(1330,468430992873914404),(1331,4095636594411230838790),(1332,563017029805285453),(1333,463926292258414633),(1334,1153061707843215536),(1335,252559716987521837668862312452),(1338,4686035998007800373303),(1339,17614096561584327188230061121174118446),(1341,2028404386586195586886435954900998),(1342,572017631654699070),(1344,68727664812097),(1345,122408425186410819356295234),(1348,35737684967444),(1349,134153036538019),(1350,572017632325853246),(1351,9297978721614351212598),(1352,68725986828350),(1353,609136625549358428175966994566),(1354,119860593524832),(1355,3837386668332997222436),(1356,69827377872990),(1357,9445881521099733713071),(1359,562985690770808864),(1360,4021863141561068068946),(1361,67),(1363,4021840609817492029444),(1364,269901155104287026273338302525),(1365,4021863141561068118101),(1366,463906499438460975),(1367,463901001544548359),(1368,468430992672694351),(1369,1148553160413692102),(1371,563017030878896181),(1373,53332622876737),(1374,1153060609606852828),(1375,9445777926760882086064),(1376,262474118076930293647676858374),(1377,1153060608801571021),(1380,1044942874816946247),(1385,9003056068993060610221),(1386,9003074085041173471396),(1387,563000535318634528),(1389,463901001544704022),(1390,69827377668161),(1391,572010484829167681),(1392,1153061707239112879),(1393,9076870068535266394319),(1395,53330676531260),(1397,549493036112338997),(1401,46733606707253),(1402,74357498236005667501957255),(1403,140754602696873),(1404,17114341545),(1407,140204713099439),(1408,571992890830938160),(1409,140750441922748),(1410,92918800089233),(1411,571992890830938144),(1412,9445872504003733618864),(1413,1153061707238989887),(1416,70126183859670450447646854),(1418,35738154827793),(1422,1107986124788383891),(1423,563017029469773901),(1424,140204712960220),(1426,1148555359906676919),(1428,1148524020133838998),(1429,1040432131183288470),(1430,454892702778335252),(1435,9003056068993060544676),(1439,119860593524820),(1440,99515802632276),(1444,1040435979809603750),(1445,9408911461862038323398),(1447,140203236311206),(1448,68725181481013),(1452,563003285440069692),(1453,8523251546600273920150),(1456,12752183462),(1457,563017029805056045),(1458,87970997764241),(1460,563000534513369133),(1461,391858251249369095),(1464,572010484829167638),(1465,604186074354943536044875022504),(1466,572025878663061566),(1468,125906229543045),(1469,262474119257666047147430658054),(1471,1108016365720846502),(1472,68725987065921),(1473,81922005590101),(1475,1153061709319823535),(1477,1135012665455452224),(1479,7181320242),(1483,292763115857453076),(1484,3136189716049103593478),(1490,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13cc2b185290fcd 0x10fc420873b0a92 0xbcc27584cd10da 0x142e2a8891689f7) (w 0xfe2268c4fb09a1 0x13ac27dc24f0696 0x1486037886e8a2b 0x134229bc55109c1)) (q (w 0x21b442845158a2a 0x14a44b982f31082 0x16b438484eb0e16 0x1fc4384844d0a73) (w 0x12b400680330a2a 0x1d2c279871e8067 0x113c48c848c8a2b 0x16540b781fb0216))) (q (q (w 0x13ac26683f50a2a 0x7ee01984ad001a 0x123643685490ac5 0x1b9c28a88410a52) (w 0x13ac0fd82f305f2 0x7ee01984ad001a 0x13ac127834b07f2 0x1c2a0fdc1fb001a)) (q (w 0x113438484eb07ea 0x7ec384874d05f2 0xce01984ad001a 0x13443f885390e61) (w 0x95612a883883f7 0x13ac01984fb03f5 0x121a006c4ad001a 0x123c04a80b1008a)))) (q (q (q (w 0x1044211889b1012 0x582019c45f08ee 0x17dc00641fb915e 0x13cc1fa87de801b) (w 0xfe2226c4eb0e1e 0x1c22687330e1e 0x11362fb800d0fe6 0x12320fdc06f03f5)) (q (w 0x13cc3ef85290bee 0xbcc42081fb0e66 0x1fa4387844d05f6 0x343f9800709d6) (w 0x1c34244876a801b 0x1fcc1a087370166 0x1d4c08c816e83f7 0xd040fd816f909e))) (q (q (w 0x1c541fa87e30fe6 0x140c0fd87e2889b 0x1134281816f089a 0x1f8a0b7c7f30682) (w 0x13ac38a84ef07ea 0x1cdc38a83f883f7 0x17dc006816f03f6 0x1b8c1fa872e82df)) (q (w 0x17dc00384eb09f6 0x5bc00384f109da 0x8742b1416f801a 0xfe4396416182c2) (w 0x148437141fb9242 0x13c427581fb043b 0x7ee00684ad000e 0x1bc420823902c1))))) (q (q (q (q (w 0x7ec373871f103e 0x5bc17c82f30b72 0x1c27684f109d6 0x362fb800d095a) (w 0x210417d831d0a15 0x5be28183f482c3 0x1c42384a910e5 0x158c2a4884083f7)) (q (w 0xfd6341886c8683 0x6ce0dd82450365 0x1cfc20888cd0ef1 0x22bc29b43f9801a) (w 0x14d2226c59903be 0x102423444878706 0x102c297856a88d3 0x16c41da84691372))) (q (q (w 0x1de2234c6ef0b5e 0x1c27687710066 0x25f2244c00d0f06 0x85c244878707da) (w 0x13b4391877d08d2 0x1c27586ef09e6 0x11a61fc800d0f06 0x26e42a484090ac1)) (q (w 0x25cc34185af03be 0x1242204c5290dde 0x15242b085630732 0x12dc1c184091092) (w 0x13c43be849f07ba 0x14a42ca84eb0dde 0x27b41d283ba8733 0xbd411d85630ad6)))) (q (q (q (w 0x12e42c589731092 0xe643918151032a 0x1bbc234877b0a52 0x343c1800709d6) (w 0x37a1ccc3f90b2a 0xca06fc7230dde 0x13c401943a589da 0x343c180070ee2)) (q (w 0x16e41cc8a2101ce 0x4f622f813c8813 0xe943bd446986f2 0x39c3c180070ee2) (w 0x342dc83991442 0x3420483f901be 0x77a06fcadf001b 0x17c41ea40e7865e))) (q (q (w 0x151c57143998fae 0xfe62778a06874b 0x32204c30b0735 0x1d4c05981391512) (w 0x16b442244898fc6 0xf5429485930822 0x7c425c448d801a 0x2cc246449196e6)) (q (w 0x122624487530fae 0x122214ac1630529 0xe6639b800d0732 0x77a117c32f045d) (w 0x12262c585b1149a 0x1f3a246c4f715a9 0xcac37544ad919a 0x108c000842489a3)))))) (q (q (q (q (q (w 0x10ac13c4001875e 0x13ee0998278875f 0x1272285c33f0925 0x112c1ba449d8176) (w 0x9ac46182cd0146 0xde01b80788147 0x3c203cc26516f1 0x140c0ee40f18196)) (q (w 0x266097809883bb 0x29321bac5970949 0x13f41d2444b8b3a 0xdb61b688a8874b) (w 0xd4a1b4c3691015 0x166c456435389e2 0x2e2fa800a894b 0x75221fc5f5087d))) (q (q (w 0x13cc0d041d59516 0x14d61b58b7a8a43 0x90a044c5890111 0xdac1ab42438232) (w 0x5c60b888aa86af 0x2621b5ca1911bd 0x164c02340998b26 0x14de1768b50808f)) (q (w 0x8a044c12d0111 0xcbc37d40238232 0x126624c87528a73 0x113c1bc85190ba1) (w 0x14fe28188348a33 0x15063eb83d50019 0x151e3eb8abb0019 0x11bc38a89870071)))) (q (q (q (w 0x12642a084110a8e 0x2e1c29c840e8073 0x2c1a24cc5f10b5a 0x14ec37f45398222) (w 0x152645983988a8f 0x13bc210837b035d 0x10d4222897d0fda 0x28dc41c83db08da)) (q (w 0x1fcc2ca85ad0822 0xe405580b10f42 0x2a5a0d7c5f108be 0xf62108c21109de) (w 0xac1088603071a 0x102c2978567044a 0x17ac0b6849b00a6 0x104424c83370fda))) (q (q (w 0x17c438a87a10fe6 0x6bc424854d0402 0xe405580b10e2a 0xe643f185490ed6) (w 0x17aa029c7370a82 0x158c2368215088a 0x2af42948503042e 0x16b44b988490a9a)) (q (w 0x14c38a81af8be2 0x14e3eb85410732 0xe2108c0b30e99 0x86a01cc7530166) (w 0x14c01c87d70be2 0xe63eb800d07aa 0x1cc2029c84903a9 0x756385872f09da))))) (q (q (q (q (w 0x104443985190845 0x85e01c800709d6 0x86e39684f10fa1 0xcde0038adf097d) (w 0xe3639d84f10fe1 0x178c5cc833f11d9 0xf7c1f384950bba 0x11dc217889b008a)) (q (w 0x114429a433f8822 0x10bc022834508b6 0x11dc44d833f0822 0xa542f143458822) (w 0xa5623b889b0746 0x12dc1bc819b10e5 0x127c01c800709d6 0xdaa1ccc5930a52))) (q (q (w 0x11dc44d87f507ce 0x17442cf800d0822 0xe942438a9486d7 0x73a1eac49f0b26) (w 0x20e7c5290b26 0x27e42ee85711732 0xcfc4048045098a 0x1c20884771136)) (q (w 0x11dc50c83448003 0x22642278930867f 0x2d3c5a582190afe 0x13ac208842d070e) (w 0x151420784cd001a 0x16b42f8897d08de 0x12fc01c800703aa 0xa521ecc039000e)))) (q (q (q (w 0xcdc00643db8616 0x1c1ec84b50072 0x1e5c1cc43378072 0xe400384eb0922) (w 0xcdc24f85290b26 0x212424481ce87b3 0x164c25b837907ba 0x127c225859d0a52)) (q (w 0xe642f883d8886b 0x6bc3ed4399866e 0xde41cc863b099a 0x13ac208849f096e) (w 0x14a42c98039000e 0xf1c1b44399866e 0x123c04a804507b3 0x63c237842f085a))) (q (q (w 0x108c210802d06f2 0x86c1c68b21089e 0xe400384110732 0xf5204ac3370942) (w 0x73c1b585850b5e 0x123426181e103ee 0x12dc1bc8421089e 0xcdc2948593093e)) (q (w 0x254208800709d6 0x130c019418f8072 0xc2c07a40339546 0x21cc21080330ec2) (w 0x10d404a84b706f2 0x164c24f818f16e6 0x3426683370a52 0x104401c800709d6))))))) (q (q (q (q (q (q (w 0x161c2c782a88067 0xcc56f821a81eb 0xe40068095000e 0x10441ed833e8067) (w 0x256551800709d6 0x1f6c32389210ead 0x66c0fd418f8c8e 0x66e3f387570ede)) (q (w 0x120c1da83f30899 0x15144be832f1696 0x73e2d685f1081e 0x16640e7812b09c1) (w 0x1c275819b0a8a 0x73e0c780330072 0xed40ef85310f39 0x17c42078aff065e))) (q (q (w 0x63c01980390336 0x63e0e7812f0b0e 0x66e3f384ed0fe1 0x4ec140852f1479) (w 0x113c25684ed0952 0x1c5cc88730846 0x166c19a83fb0526 0x10bc21680450906)) (q (w 0x10442f8886708de 0x13b43a6413b8072 0x8440fd41cf8e96 0x1c0e784ed0eca) (w 0x4ec25682118072 0x63c0e7819b0822 0x1f4209dc039000e 0x1bc0d9418f907e)))) (q (q (q (w 0x130c27580950e02 0x178a0d9c0070306 0x163c29d82af0606 0xe1c05d84e509c6) (w 0x11dc2ce889b085e 0x1c27584110e92 0x12ca0d9c1b30306 0x15b41bd84210d46)) (q (w 0x29f42ef8277076e 0x82c58089f90bc6 0x2d452e8a6f119e 0x23240fd81010d4a) (w 0x2543e987610616 0x25655184c30822 0x7ee39e83db0e91 0x2543e783db0ec5))) (q (q (w 0x1c275841103f6 0x4ec01981930366 0xd1204ac039001a 0x8443f487d10526) (w 0x2540e78aa309da 0xe4006813b000e 0x226c26388c88367 0x1f743ef87cf0002)) (q (w 0x6cc55180070822 0x4ec0038095039e 0x1f6a000c039001a 0x404c8921034a) (w 0x2bcc3b040958066 0x25600680951242 0x15aa04cc06f10fd 0x4ee1a7822511ae))))) (q (q (q (q (w 0x20e422782cf0222 0x1d5c07987490be2 0x13ac00685b9012a 0x164c2508039000e) (w 0x65204ac0010a52 0xb3c1bc82810262 0xcc2088217084a 0x10b2079c5290b26)) (q (w 0x2cc0794195898a 0x10404a40018002 0x1f6a000c001001a 0x5d2020c4110bfa) (w 0x108c216844f070e 0x42ca80330822 0x25f42378599081e 0x138204ac5ad0be2))) (q (q (w 0x254079c12b025e 0x13ac02085450b32 0x14a020c039000e 0x165438e806f0d0a) (w 0x10405380330002 0x14e2ca80528083 0x166407984990001 0x1c27580410a8a)) (q (w 0x1ac03b40418072 0x123c089846f0daa 0x15342b483ff092e 0x29c13180530476) (w 0x17c40c7845f0846 0x13ac20880410336 0xcc01c800d000e 0x203a020c0010b2a)))) (q (q (q (w 0x21941ca81f50abe 0x14c05c80b70d86 0x113c03786851092 0x1c0443983790846) (w 0x1654019841115be 0x3600680410002 0x98c029806f0d09 0x29c00085950066)) (q (w 0x37c0c7400d801a 0x340208039000e 0x60008033008e 0x4bc38e85451301) (w 0x4c1bb400d8256 0x1132019c019003a 0x2d2401cc58f04d6 0x48a020c1831076))) (q (q (w 0x4ac15540478272 0x89c5254053825a 0x167402984d080ef 0x25610a81de80a7) (w 0x37e1bb83730eb5 0x3ce16982e30c91 0x11ec20b85a70885 0xb5c17486488247)) (q (w 0x69612d827a82eb 0xc0c274858f1691 0x29440683870a76 0x2962ce842f0866) (w 0x11620d9c2f310d9 0x203414a416182c2 0x4cc00241f588ee 0x1655182590272)))))) (q (q (q (q (q (w 0x23720fdc417085d 0x59445d42118832 0x118c31042158622 0x96e4b1842c842f) (w 0x18220a3c0c7028d 0x96c2f142638152 0x2fc4dd425b901a 0xabe0c18b60852b)) (q (w 0x5d405480af0c11 0xb5e2c9848c82eb 0x1e7a174c25901b9 0x9741bf42f3815e) (w 0x96456d432f8502 0xcfe27e800c866f 0x10b21a2c06f1111 0x1124083436b8ae6))) (q (q (w 0xc740e0410781fe 0x12140f241c185f6 0xdfe194854a85f7 0x39e2a582fb01cd) (w 0x1ab437f8a6b0a85 0x84418783ae85f7 0x10aa1ccc259052a 0xe6413c82951436)) (q (w 0xe6650c82590422 0x77a07fc2c501fd 0x4741b142418482 0xf5606589a4875f) (w 0x1b9a1edc18b1691 0x3b414043fb9516 0xcbc37a40ed81de 0x46a077c13901ba)))) (q (q (q (w 0x71424a411b83a2 0x8b41a741c588ee 0x25c2ee42e385c6 0x10bc0228534812f) (w 0x46c375432f885a 0x1154249411b8642 0x2f4118441788e2 0x113c167813a817b)) (q (w 0xcd4157413b92e6 0xf6283803c8463 0x16b4294813b1641 0x1df4276877a8277) (w 0xc361868346855f 0x10d60c1859d11c9 0x110e2d4830f0bc1 0x50432082d104f1))) (q (q (w 0xf0c0bb8a6f0c6e 0x22ec352829f017e 0xfcc0ef414184b2 0x16cc2da844b09be) (w 0x151443884cb0b16 0x24b20bbc3230bea 0x13c426943f38226 0x2282222c5110a1e)) (q (w 0xf841b5444982ca 0x1540c6436b9562 0x2592228c4e109be 0x43a344598432) (w 0x435a44638e8a 0x1f2427987c0891b 0x459f44918e56 0x8b454f44a994a6))))) (q (q (q (q (w 0x182c02a83e8895b 0x12ce17584fa80ab 0x1d72262c22b0d0d 0x1dda263c75f0002) (w 0xb0c26d44cd800e 0xd7c0f981df11a6 0xb0e191830106c6 0x37a180c26b10d9)) (q (w 0x60c0dc890b00ca 0x43d740df828e 0x4ac09784e489b7 0xd2e127834a89d3) (w 0x19cc015c02b0c81 0x6821b6c38f06da 0x4d609a83f903ce 0x1ab4150825f0c81))) (q (q (w 0x1c1b685431402 0xe3e17088b086db 0x69a16bc52905ad 0x3c45ad43f9934e) (w 0x3c6181830b0d7e 0x1bf427dc0070d69 0x13f600b80110036 0x141e27584f30439)) (q (w 0x44096801b01e1 0xfe2078c12b002e 0x32096c4fd0a0e 0x13f4275812d01e2) (w 0x5c008801b0d6e 0x123437e412d8e12 0x14ec096871907f3 0x4b600b80110036)))) (q (q (q (w 0x4400d801709f5 0x7d4380448d89d6 0x1234270859d0d7e 0x5c008801b01e2) (w 0x1c2437e812f0256 0x1aec2cc8b7e81e3 0x4ac384812d01e2 0x4400d86b7025e)) (q (w 0x13c410e40f1802e 0x3c437c8007025b 0x4b2078c715091a 0x3c435e412d89d6) (w 0x3c600b801b0022 0x8762d685f112e5 0x96405680b503b1 0xefe05683be83b3))) (q (q (w 0x123605684150845 0x1af227dc25306b5 0x13f600b80110036 0x1be438a812d000d) (w 0xb3c47b412d89fa 0xfea27ec0a70846 0xfee37382f90b2a 0x9944ce805112e1)) (q (w 0x2dc05c86bc8a0f 0x31c06686bc8a23 0x17c03286bc8a33 0x9fe44b827e8a63) (w 0xd3a29ac45d1005 0x11222a0c1ed03ce 0xf84203454985b2 0xda2a5c4970926)))))))) (q (q (q (q (q (q (q (w 0x76c436403783f2 0x15361738b1483f3 0xcce22e8333092d 0x122e2f1848b0699) (w 0xeba2a8c25f0891 0x43c36582530642 0x1d5c3a4845d1232 0x13ac373859d02ee)) (q (w 0x13c43a680010eaa 0x299a1d7c753000e 0x201c05f83e70622 0x304404842d1532) (w 0x30600087550822 0x36419385b30bcd 0x153c5368545031a 0x1a2c2cc887100aa))) (q (q (w 0xebc39e80c10eae 0x1454278874d093e 0x1b9c00384eb09e6 0x3063a381930ea6) (w 0xfd206cc40b157d 0x123a1d7c23f1082 0x14ac31843f58802 0x15562fa897c8803)) (q (w 0xeba2b0ca01155d 0x145c21143af8bee 0x29c2fe45698842 0x25e04b85e08aeb) (w 0x15a620884710ad1 0x47608e82530125 0xc4a2c0c4630ea9 0x83c158862105ca)))) (q (q (q (w 0x19842d085e11532 0x17d451242b18cb2 0x49e08c81268627 0x1ad21b5c3df06d5) (w 0x2522c2c0cd018e 0x291a04ac2c103e6 0xaca0f9c57f0af6 0xace219842d0ae6)) (q (w 0x15ce2ce839515e9 0x2b4a223c41b088d 0x162627c8597093e 0xa2a20dc41b0b6d) (w 0x2652160c2650582 0x165c04f82c10142 0x218404e8994813f 0x27c2c882c70596))) (q (q (w 0x165c132849f0b3a 0x2861738774813f 0x127c0c48ad303bd 0xb0604f801b0b2e) (w 0xb04132809d0555 0x7fc147409d8b3a 0xff42cb81570972 0x6c04f82c1013a)) (q (w 0x276132849f0b3a 0x1af435d88b50d85 0x4400b809f8d6a 0x139402889828583) (w 0x16741ba82b5013e 0x2741608265093e 0xb0609482d6813f 0x162435c83c507b5))))) (q (q (q (q (w 0x9941ba809d00ce 0x87c3614067893e 0x13940c586bd0d76 0x127c2ce8375056a) (w 0x13a210fc09d04ca 0x167404f821f070e 0x87e1608718813f 0x21240ef84890145)) (q (w 0x165c132859d00fe 0x1fe24f83dd0656 0x162435c80d109a1 0x27c10f807f06ea) (w 0xdca03fc09d093e 0x137c095818b06ea 0x27424f859d09c2 0x1fa04fc545013b))) (q (q (w 0x13dc04f809d0a76 0xf143fe88ea80ff 0x3344c1409d8b2e 0x1ca4000872a813f) (w 0x1d4c00387468147 0x43e440cd8e8a 0x10dc44f40d18f72 0x17842ef820707d6)) (q (w 0xf4c2dc89c7068e 0xb8444885a1156e 0xad6135841c843f 0x1bc59582a50376) (w 0x37e0c1850101be 0x171c10283cb0c41 0x2b5c4ff834f0692 0x162c2da844c8583)))) (q (q (q (w 0x14a42818234858f 0x1702097c12f0252 0x79e172834703ce 0x8d6403820f1531) (w 0x121a165c5f506fd 0x140c06c42e58b26 0x27618f809c81b3 0x5ba0b0c5f302c1)) (q (w 0x166c0bb416f8bee 0xc7e28789fc82ef 0x4d208dc0cb0235 0x724262413589de) (w 0x2a8c0ec41c994ee 0xac650c82b083b3 0x1f92160c9cb0581 0x4821bac7ef09da))) (q (q (w 0x10d418c83c50472 0x66a090c34b0306 0xd2c0908323013a 0xa441b7431989d6) (w 0xa461708379083e 0x108421189cb0a2d 0xf6e28e863086ff 0x298a1eec3830801)) (q (w 0x115c39a81d31552 0x11421d6c411075a 0xfae2b284e10426 0xff658f85e506fd) (w 0x20ea0cac1951531 0xdfa200c32901e2 0x2aac1d6441d963e 0x74e003845703a6)))))) (q (q (q (q (q (w 0xdfc1d6caa111b1 0x1f942798738883f 0x2e3c2de85788847 0x18c0f588b0889b) (w 0x10dc2e141eb85d6 0x43d844378b46 0x682243c7c108af 0x11ac3d7448993ea)) (q (w 0xf8c18f44c588ca 0x2a642478955041e 0xe1425e44d1900e 0x2e414344e589f2) (w 0x13be00087b289d3 0x2a6228bc3e50a65 0x77a1f1c3e307c2 0x3d4435816782ce))) (q (q (w 0x163c13581668a67 0xaa4135853282cf 0x16cc1ee807a8a67 0xb3c493407b8afa) (w 0x10a411c81b48b17 0x160c299423982a2 0x200c56f87d88853 0x4c415f87548a67)) (q (w 0x93c03781bd08fe 0x1fbc1ba84f10e72 0x1ffc00384eb0e32 0xe641788754857f) (w 0xd7c1b182cf10da 0x220c39c87190f4a 0x13ac0fa83030232 0x1f643ff8477000e)))) (q (q (q (w 0x1d5215fc76d057e 0x1fbc033c067119a 0x6a439c842309e2 0x10442998785057e) (w 0x1ffc401800709d6 0x104403341a98fb2 0x6a42fc87d909d6 0x108c39c84f10fde)) (q (w 0xf62033c7ff000e 0x17f421081050162 0x2024108804508be 0x13cc033876d116a) (w 0x11dc00384110e72 0x1163ec87ff1006 0x202405d8575024d 0x11440184770822))) (q (q (w 0x1163ec81a90bf2 0x19e05389050fb1 0x242c53081f1009d 0xa4c38c86b906a2) (w 0x2bac55684d88353 0x1a5c322842106f6 0x180c3048713076e 0x2d452e82d105ba)) (q (w 0x1fdc42388b1015a 0x1d5408082590f4a 0xed40de81310292 0x11bc238882903be) (w 0x175427584110e32 0x1142a285990fb2 0x1c03783750d0a 0x2aec3ec42bf8ffe))))) (q (q (q (q (w 0xf1c26b43518f0a 0x108445b80b18162 0x2c1436e845f0bfa 0x19c20880bb0733) (w 0xafc25087f708e2 0x1e141a887d908ea 0x10443fb8398876b 0xafc250847100ce)) (q (w 0x1e143ec835108ea 0x54c3058b108733 0xe640cb80c900ca 0xafc1da8913070e) (w 0x13ac149835108ea 0x1ffc3c28045000e 0x10a41ba41978fb2 0x32c11883351066))) (q (q (w 0x262118c59b0e32 0x51c1ba409989d6 0x2640a5814d0352 0x8c43b6409989d6) (w 0x1143ff8007032e 0x93c0a981bc828f 0x31c1ba81b10352 0x1c6404c804f0082)) (q (w 0x75c46d404189d6 0x11fc2fa80510322 0x1c641ba806f068a 0xca43d540418082) (w 0x10438c824f0bea 0x1ffc0038045028e 0x1bc4438124809f 0x13c12785f50a8a)))) (q (q (q (w 0x1ffc00384eb0082 0x51c0938147008a 0x2c94228404180ce 0x10b4237807b046e) (w 0x127c305854f070e 0x13c43f785990a8a 0x11402087390846 0x10443ff800709d6)) (q (w 0x16cc24185e88083 0x13e23b8906808b 0x19e4588175108d 0x1eea03dc5f5141d) (w 0x3a204cc7cb0082 0x188c06140e9844a 0x104c20a83b7147e 0xccc2b441258aee))) (q (q (w 0x334279849308ea 0x1d1c3a2874f0ea6 0x118c2328754828f 0x124c07088908323) (w 0x38623b84530246 0x1aca091c4770469 0x92c12041978d2a 0x59e2c181668353)) (q (w 0x1d142d082e71255 0x6c62c087490eae 0x1d4c0c985150199 0x464190810683af) (w 0x20e39f80830196 0x32c02981fd0235 0x20c206806d023a 0x167437383a50896))))))) (q (q (q (q (q (q (w 0x127c2b981b10e7e 0x37a041c1d709f2 0x32c041871f0dce 0x9b4067887a8107) (w 0x2d3a067c1830106 0x37e0c18083072a 0x1b340a580690775 0x1b9c0e880cf01be)) (q (w 0x10cc3a340698306 0x1294434846f070e 0xe42d580bb058e 0x1a441d81830a02) (w 0x20c2a280830dce 0x1c7c27980cc8073 0x2c7a01cc0390ea6 0x11d42f785690b3e))) (q (q (w 0x104422e842d08de 0x182c1c387490e8a 0x20c2ce874f0a8a 0x1d2c23187550e8e) (w 0x17d406040398072 0x20c19a803880d3 0x6f401b83968073 0x45c20682510126)) (q (w 0x22c3a3403780de 0x1b2c08981671446 0x1d5417f8749006e 0x13c40e784630e3e) (w 0x1b9c06580cd09d6 0xde01c874d0ea6 0x125a01cc4771701 0x20e23282e70582)))) (q (q (q (w 0x123a01bc0370e89 0x1cfa060c46114d2 0x7ba067c0370232 0x1cfc23b87570bea) (w 0x17206fc46f006e 0xac202ec253081a 0x168406085c301c2 0x1d54149874107c6)) (q (w 0x1d12083c48f08c6 0x1d5c005871f00d2 0x1cfc0c880df020e 0x1d243a380cf006e) (w 0x25bc0e9832e8017 0x11dc27885a10bca 0x118c06680410822 0x1d3c03487570e8e))) (q (q (w 0x1d4c3a2871f0e92 0x11740888146806f 0x1d143a384630082 0x181a034c73f0e3e) (w 0xdc03440cd8612 0xeb433740378e92 0x2fc14b83910af2 0x65421785e5100e)) (q (w 0x1c2088477116a 0x16843a9800b0e7a 0x1d543a4874508ba 0x1592005c74708c6) (w 0x17d444140698a56 0x11741ef848e817f 0x118c3aa8745104e 0x20a067c74908ea))))) (q (q (q (q (w 0x1d140e980df8222 0x1d4c23187550e82 0x1cfa067c0cf0e92 0x1d5c01b80cf15f2) (w 0x1af2005c7470016 0x1f403a8b65016e 0xc6c048809301fa 0xde37e822106aa)) (q (w 0x1d627d89470ff9 0x1bf411083ff00da 0xffc368806d006e 0x123c3bb810b021e) (w 0x1efc22f8abb0926 0x88401b80748127 0x103408c806d0dfa 0x16541d781f8806f))) (q (q (w 0x130403ac24f05f2 0x33e37e82f90bee 0xd1207ec6fd0485 0x3f43fe811908b2) (w 0x296416440fd8dfa 0x1bf403785091102 0x11742fa87cd049e 0x1efc06780990f5a)) (q (w 0x59424440fd81fa 0x46e01a800a820f 0x3660ee81cb01b1 0x151424f84f708a1) (w 0xc044b0411d8b32 0x1ff4005414786c6 0x59620787c28297 0x23820b3c2f90015)))) (q (q (q (w 0x117c3dd4191879a 0x72e13085508363 0x73e23b85e5065d 0xd920e8c10f1231) (w 0x273a0ebc2f900ea 0xf3c55341f985b2 0xcb42e384ab03fb 0x15bc05a842116d2)) (q (w 0x96422e892b1236 0xbc2558aa68443 0x8c642388f1084e 0x11fa11ac3330a95) (w 0x45411c423780de 0x18e1768062822b 0x12602580490549 0x32c029824906b5))) (q (q (w 0xb0c0bb404b8642 0x90637d800a8473 0xd452880fb1339 0x3ee08a820c806b) (w 0xf2c203885b0a49 0x38406084d0822b 0x168444882ef05b6 0x55427440e188ca)) (q (w 0x201c123889082ab 0xf8c08781148487 0x236424784a103da 0xb3c127886d03b6) (w 0xab42bd88910486 0x2c19082a50256 0x45623281190926 0x11bc23b80fd0045)))))) (q (q (q (q (q (w 0x264065800b022a 0x45600387ae8047 0x86c08a4243897e 0x1a10dc24300fe) (w 0x48411b87af031e 0x1efc380821b0a12 0x8f2011c00b0046 0x4861ae883710e2)) (q (w 0x86e38080350fb5 0x190201ac12b0069 0x150c35686570a46 0x168c26984d507ce) (w 0x171c2e189d10ada 0xe3440187f108ca 0x5ec01a87fb0f52 0x1ff41e282011326))) (q (q (w 0x86c13281630256 0x2d8201ac2f7059e 0xd44b8871d078a 0x12d201ac26505ee) (w 0x80638e809d0632 0x1c740cd80fb0719 0x1fc25a40fb89d6 0x3ee10080fb086a)) (q (w 0x1ef407d80070f99 0x25c4072812081f7 0x166c19185f50a0e 0x994011803501f6) (w 0x1d452a40238016 0x8c1fd85f705f2 0x13bc3e140238016 0x1d626d87be806b)))) (q (q (q (w 0x6c008801707f1 0x106c00e405780ae 0x9ec2b88ab681cb 0x4161ff810481f7) (w 0x7ea041c4370105 0x80c0a0412188e2 0x76602181d88283 0xc2c14288c904fa)) (q (w 0x76414e41fb84b2 0x2d620ecc259053e 0xbac2a44201859e 0x8de13c821b9546) (w 0x86e05680b50435 0x2a8c0d6829507a1 0xb9c39c423d84b2 0xb9c3bb42438e46))) (q (q (w 0x1dd400087768493 0x39613780e48497 0x8de12c82370541 0x102066c3050199) (w 0x1a02129c001127a 0x2dac3018a7b0a3e 0x15bc2d180a9015e 0x2da42e1888f0b8e)) (q (w 0x2a054c25905da 0xf7c497405b80b6 0x2be17680a90b86 0x4020853700b5) (w 0x16e394872b0dc6 0x1cea130c87110a9 0x129c1bf405b80b6 0x9be2088b1f0b7e))))) (q (q (q (q (w 0x168458f81d3083d 0x6cc1af427b88ba 0x145c13d41b386c6 0x1c45a84110e72) (w 0x1cdc396872b0146 0xa6c55b427b80b6 0xd5c218428585c2 0xa6e170891a852f)) (q (w 0x124a134c2690015 0x133c44d42ad88a6 0x204a158ca8d101a 0x11ac07c42bf8176) (w 0x5260a4800a81f3 0x2a144c2890015 0xa2c005428d851a 0xb06178800a8517))) (q (q (w 0x2a161c2f70015 0xa1c005428f851e 0x2de05b800a850f 0x2a05cc0b90015) (w 0x165c00542c78b2a 0x53e0a7800a85b7 0x2a132c2650015 0xbd4005426784ce)) (q (w 0x5460a8800a85e3 0x2a0abc1570015 0x9c40ae415b82b6 0xbd617e800a82bb) (w 0x2a17bc8e70015 0x22cc00540318062 0xbf6424800a85f3 0x2a17fc97b0015)))) (q (q (q (w 0x76c005430192fe 0xc66376800a83b7 0x2a197ca4f0015 0x2d040054345946e) (w 0xd56273800a86a3 0x2a1aec81b0015 0x224005407980f2 0xd961d8800a8113)) (q (w 0x2a106c20d0015 0x1264005416982d2 0x6be0d7800a86eb 0x2a01ec03d0015) (w 0x1fc005437f92ce 0x21e138808680ff 0x2a04ec09d0015 0x24c005427189d2))) (q (q (w 0x75e0eb800a8127 0x2a067c0cf0015 0x3f400543978a22 0xde01b800a81fb) (w 0x2a0aac1550015 0x47c00543998b12 0xb6c09888948017 0x1f0a08fc4b70976)) (q (w 0x127c272411d823a 0x211c10d81a2875b 0x16602c83628347 0xca1d8c30f0855) (w 0x2a2019c4e107ae 0x2bc24740a988ca 0x170c28980a908ea 0x2a61768aa308ca))))))))) (q (q (q (q (q (q (q (q (w 0xc1a057c3010979 0x44432c8ae705c6 0xc1e1e48a2a8603 0x75a1daca650f61) (w 0x75e37c85f70232 0x8c2020c0010081 0x168422e84270322 0x23c44b582308323)) (q (w 0xa842b088428463 0x12da1ddc577082a 0xe0e1c1852b0a06 0x20aa1e2c45d0f7d) (w 0x6ce2fb81b3095e 0x158a1e3c0790a31 0x2d621e5c911012a 0x117414d82e10522))) (q (q (w 0x99456d875e879b 0x12421e8c72b04ae 0x47639584f1023a 0x22ea1ebc4eb0379) (w 0x2fa107c20b041e 0x1621ecc7cd0652 0x5b405389150176 0xb3c08e87c3111e)) (q (w 0xd8c1af823f10e2 0xca414986fd0bea 0xf643e687c90e56 0x1663e686fd0236) (w 0xa2a08ec21d0f99 0x9243e5423f84d2 0xf61aa8531007a 0x9243e582cf0439)))) (q (q (q (w 0x13c40d043d98676 0xa943e1813102c6 0xc2c3af837f05ee 0xb6c18183d90f9a) (w 0x2e444282cf0f92 0xf6608887be86ff 0xdfe1bf83df869a 0x924185811d0f95)) (q (w 0x18406a810b069a 0x9a4442875f0d7a 0xa1c145815b04ca 0xb3c19d82db06fe) (w 0x4760ad888480c3 0x1f41cb828701aa 0x103408b806d0122 0x18411282330da2))) (q (q (w 0xf43954061859e 0xd3a01ec33b00c2 0x54401e80e907b2 0x2212030c3550a62) (w 0xfa43e640e9801e 0xa843e1830b02c6 0x95c05d83d1053e 0x1d7c0748397051a)) (q (w 0xf1c08e82db00c2 0x35403e839681d3 0x45c206806d0122 0xd3c11282330da2) (w 0x3a4030872b007a 0xdc3bb403d87b2 0x29042e14061807a 0x33c3e585a111b2))))) (q (q (q (q (w 0x11e423984970806 0x1f14049845f021e 0x1284036c7bf0f1a 0x16403086d10f5a) (w 0x1f3203ec03d0eee 0x2741e3885700da 0x1eb425086fd04ca 0x184368803d0eee)) (q (w 0x1d7c08c807c80c3 0xf601e877700c2 0x16608c85d500b1 0x1d7c2cd8239028d) (w 0x46419480bf00b2 0x1663bb85f50dfa 0x20a030c48314a5 0x1cb4121849308ea))) (q (q (w 0x115410b406d8e56 0x20e44887da80fb 0x2a6a048c9330975 0x7241a7409d8bea) (w 0x3a618e85e6817f 0x1ce207dc2e101f5 0x1c8c088872500da 0x11dc070406d8e5a)) (q (w 0x47623982ac81c3 0x2e020a3c20f0bbd 0x168c24b80df07c2 0x83e23280df8b86) (w 0x178210bc2d10349 0x1cb4495845d0a16 0x1caa11cc7290b42 0x8e639482390082)))) (q (q (q (w 0x1ca411c827b0e45 0x16c55d87228473 0x8e639687290472 0x1b20f1c1e31161) (w 0x1cb423b845d00b6 0x1cac02080a30472 0x10c40a405b8e52 0x15c45b440439176)) (q (w 0x28e1bc83da80db 0xa3a0d9c1190365 0x104420e42398c1e 0xeac5ac42438082) (w 0x92622e82e106de 0xfba0a3c311028d 0x9ee1f1853d08fa 0x87a106c20d00b5))) (q (q (w 0x2a3c3ae428f8616 0x6c623281b0853f 0xa863de80010f99 0x1f32156c10f1389) (w 0x3f424842d180b2 0x11e41fa4311807a 0x4744678794863b 0x15e40e5810f0a42)) (q (w 0x16c18e8125004e 0xdc07e875f0da2 0x8c0f684a30956 0x2a8c2d0889111b2) (w 0xdf438183c50f8a 0x1f043e483110016 0xcec16887ad007a 0x9c06787ca804f)))))) (q (q (q (q (q (w 0x6f402d40278f7e 0x33e4368362806f 0x3f616381670515 0xa2a08ec26710d9) (w 0x16a092c57f0b1e 0x54402d41bd849e 0x4b6096870882a3 0x72e05b82690519)) (q (w 0x3f20aac2c302a9 0x9c207ec0b704d2 0x2dc11f415b82b6 0x59c4cd8098816f) (w 0x8fe40081ed859e 0x2dc4085810f0939 0xea045c8010116 0x13cc003403b8192))) (q (q (w 0xec087c6af0d6a 0xee013811900b6 0x4a40a4824f0591 0x474164424f850e) (w 0xec16d81570516 0xee12782870252 0x1c3d78b750f79 0x2704549830303aa)) (q (w 0x26dc1d083a706b6 0x31404c82db01aa 0xec00a80fd016e 0xd7414380270232) (w 0x1ef200ac24f024a 0x75400387af01c2 0x15742ab855b07d6 0x2a8c16380990abe)))) (q (q (q (w 0xee08c835f004e 0x32c01d81db10d9 0xc418d82c901aa 0x46400a815502b6) (w 0x4a4127812506ba 0x22c0134015850e 0x1f5c3dc843b0132 0x4a408d4015802a)) (q (w 0x5600a8119050e 0x2152018c33f0259 0x54160803110da 0x8fc3eb40318baa) (w 0x5a418d80ce8077 0x8a2045c00709e6 0x22c275805b0696 0xb0c013803b000e))) (q (q (w 0x46401880150582 0x52c18d89448063 0xb0c08c80310df2 0x7b400a4031802a) (w 0x1940a783d68117 0x1fec3de82a30012 0xd6401381270bea 0x47a004c0150062)) (q (w 0x127c2b883791266 0x12d41c6892b0842 0x26420882cf0076 0x17d4275802702ce) (w 0x22c00480150062 0x1c2fa803a8013 0x119401380310012 0x2600a81670132))))) (q (q (q (q (w 0xc400485f50f79 0x17d404140098116 0xc400487af08d6 0x540b38099059e) (w 0x5627880068013 0x9c0208b830011 0xee02f805a8063 0x1ef202fc265013d)) (q (w 0x17408d86cf03a2 0x1ebc0eb81b10232 0x9c01883510df2 0x2bdc02d40098012) (w 0xc60dc805a804f 0x1762fa870104c1 0x262041c1411175 0x1f6c3d7807515ba))) (q (q (w 0x14fa045c11105f2 0x1bf41b8409f8b26 0x1ad423486c2816f 0x13fc1a540b7816e) (w 0x31602d812d01e2 0x33e37c80410df9 0xef41dc83c10951 0x16a067c6b9019e)) (q (w 0x1043da40fd8a12 0x476097816e8237 0x10204ec3270139 0x464025411f963e) (w 0x49628683388097 0x102057c2db015d 0x143c44f412783a6 0x5064bb87b8825f)))) (q (q (q (w 0x5aa0a2c4ed0289 0x17c41e5414b8b42 0x55e1c4827a82ab 0x210a002c1370009) (w 0x91402d415b9546 0x5260a4805a82cf 0x16a0b4c50500b5 0x94402d416b89fe)) (q (w 0x6e611d805a82df 0x16a035c06b00b5 0x19402d406f80de 0x53e0a7805a80cb) (w 0x16a0bdc17b00b5 0x5fc02d417d82fa 0x6160c2805a82ff 0x16a0c1c18300b5))) (q (q (w 0x54c02d414d829a 0x6060c0805a82a7 0x16a0dac1b500b5 0x6dc02d41bb8376) (w 0x6360c9818c80b7 0x1020aec19302b9 0x236435d419384de 0x74628e88f2836f)) (q (w 0x74e16d81510979 0x28a20eac3cd0d6d 0x6d20ebc0fd00d6 0x4a4095812d02d6) (w 0x1b0c156801e8253 0x1bc1d481d707fe 0xdcc05b80cf09d6 0x2aca094c6b50252))))))) (q (q (q (q (q (q (w 0x1c35e412b8b32 0x76e35784ed025b 0xf3435b81bd0251 0x140c35e800709e2) (w 0x4a635a80cf03b6 0x76c0a880150d79 0x4ac36086b50252 0x1aba094c37706e6)) (q (w 0x13ac27684f103a6 0x4ac36080b7025a 0x3a20e9c37706e6 0x15f429685590aa6) (w 0x12ec14c83a90d6e 0x1abc03783cd097a 0x33c27584ed09e2 0xdcc09586c1016e))) (q (q (w 0x4b40e9812906ee 0xc8c58140e98d6a 0x41608286ba8253 0x2462095c2190319) (w 0x7c35d86bd0226 0x1adc05b81d701d2 0x2436180f106e6 0x7c22e86c2803f)) (q (w 0x1af200fc0cf0d6a 0x7c087c4a1021e 0x147430581b68227 0x13ac27884b70d82) (w 0x1af4361800708ba 0x7c08986af05b6 0x33c00480f106e6 0x7e35a8377016e)))) (q (q (q (w 0x7c35a81d5019d 0x1aec0d380e881e3 0x191405e86bc8227 0x85405a80ad046e) (w 0x12ec35f81910262 0xbac16c851d0096 0x44c44888d9059e 0x13ac27886c101e2)) (q (w 0x7c05b869106ce 0x33c35a845d0d5e 0x43c36186b5025a 0x3a408283a8803f) (w 0x11741b980b700de 0x1af400384eb019e 0x1b0c35a801f018a 0xdcc26f401f8f46))) (q (q (w 0x1aec1bb8545001a 0x3635d859902d6 0xda025c06f0061 0x6e40ef40b782ce) (w 0x11741b740c582ce 0x64009801e819f 0x163c12d4013803a 0x2ec15282ab0606)) (q (w 0x662ce8183014a 0x58c2c6898b0cf9 0xc8c2cd8b29113a 0xe540c284e2803b) (w 0x9e2fa8026814b 0x15ac2b3854701f9 0x3c6053888a81d3 0x2e605c814f050d))))) (q (q (q (q (w 0x41601b82b70061 0xa9415582b50375 0xa940bd81de821f 0x44e3c7883b04d6) (w 0xa3414480d301fd 0x5f402681df04ce 0x3fe29b804081a7 0x90a096c1150fad)) (q (w 0x1684093815708d6 0x1ebc03a87d909da 0x87a0abc7d7025a 0x1f440c1879109ba) (w 0x167413281cc82fb 0x6160ab87d10306 0x1f440d3c18307a9 0x55c0c2817d0ef2))) (q (q (w 0x2c720bec0750fb2 0xec032801f018e 0x87c1908778818f 0xaac1818265030b) (w 0x1d43ec8791054a 0x4520dbc7d10b3a 0x1fc3e781cd89e6 0x1f5c0ab87d102fa)) (q (w 0x1f5c0e6817c83a7 0x1b0c0ac83ac82fb 0x5f43e7858304da 0x32c0db818b00a6) (w 0x612029c1570fa2 0x32c02982a90606 0x55c3e8859d0f22 0x14e0e980750fb2)))) (q (q (q (w 0xc3c16c86a51491 0x56612c85a10886 0x97c32582e70295 0x79c23d844d076e) (w 0x243bc830b107a 0x55c25087d30f22 0x10442f285a1023e 0x1f6402987610f5e)) (q (w 0x56415d417d80ea 0x7ac0a3810115d6 0x1ebc20885e502fa 0x16843e987910942) (w 0x1f64029876102ae 0x289c04b415980ea 0x192c35985a10a3e 0x5643e787d300c6))) (q (q (w 0x1e442d0814703d6 0x1d8403a87d902ae 0x10443d7406380a6 0x1d43ec80630bca) (w 0x1a940218a4880c7 0x110c18782d908fa 0x1f4c3c8825900c6 0x1f6402987610b42)) (q (w 0x147c097406380ea 0x168445181c705aa 0x228c0a5831e812f 0xb9c18585a103ce) (w 0x20f423d847d012e 0x1f3c03180090ef2 0x55c029876102b2 0x1d43ec87910b42)))))) (q (q (q (q (q (w 0x13cc0c181f280a7 0xb6c00387cf031e 0x1f5c132828b0f5e 0x352031c0530fb6) (w 0x89c36980bb00d6 0xd1c085810d13e6 0xc2417380978692 0x1d43ec80630ec2)) (q (w 0x29c12987ae80c7 0x14c1498178821b 0x1d841848096825f 0x43403182cf025e) (w 0x2ab404182bc80c7 0x6b402183470d4a 0x6ea041c30904b2 0x44a04bc18302d6))) (q (q (w 0x5340a9818113ae 0x1f3c0b480370376 0x1ac04b87d10cfa 0x81c101822b0da6) (w 0x35204bc701044a 0x9b4078801f00ca 0xa94419818104ae 0xd1c08583030196)) (q (w 0x25e170809711aa 0x7742a7890f1529 0x13c43e8849f0a8a 0x14c3ed87d7022a) (w 0x4c4076832c81e3 0xc0c46a87cf01e2 0x1f643bc82e1068e 0x13cc46240ed80ea)))) (q (q (q (w 0x3b4275811481e3 0x89c1a3820901e2 0x20c3b0859b012e 0x1e443bc806305c2) (w 0x1f5c03a87d90fa6 0x1eba031c0530fb6 0x2403a87d9127e 0x211a031c0630107)) (q (w 0x1f82017c02f005a 0xb640d240978c82 0x10c41f2842e81db 0x534065811281e3) (w 0x60c0c7806f006e 0x6ea085c4eb0e02 0x4b4275810b018e 0x14c3ed87d70b36))) (q (q (w 0x108425385c6818f 0x1ebc26280070822 0xe3c0a887cf05ce 0x1d43ec80370262) (w 0x1bc04187790fae 0x31e063876101fa 0x1f64041854d0ef1 0x5bc11286d300ea)) (q (w 0x9d420240c7818e 0x234c252410b8266 0x1d84092818903c2 0x16ec085838f049a) (w 0xd1a085c7d10e02 0x4cc0cf8005062e 0x11bc085828505aa 0x23e41c38467085a))))) (q (q (q (q (w 0xa442a283e90c16 0x13cc27887cf0fa2 0x1c20880ad09d6 0x1f6c3e982e10f5e) (w 0x1de4063806300a6 0x1f5c03a87d90106 0x2a5410c890e8217 0x1541c1818d074a)) (q (w 0x15141f4807f093e 0x1f3c3e882db0b32 0x14c3ed84f309e2 0x1f5c08a87d7018e) (w 0x492085c10b00a7 0x246c076813907a6 0xb841408b9701f6 0x18c063810b00a6))) (q (q (w 0x1d43ec80830ef2 0x18e087803080a7 0x1f62041c49f013d 0x117c302409f80ea) (w 0x292063c1390166 0x372052c0fd0a8a 0x47200ec01d057e 0xebc27b85290682)) (q (w 0x5ac0bf80d681bb 0xc940cb814481af 0x16cc00940ed8cca 0x4400b801e81f7) (w 0x52417b40118036 0x1dd200bc2c705ea 0x14c3df401b899a 0x1d74003875e8217)))) (q (q (q (w 0x17c40b4813a821b 0xa1c1bc8200821f 0x2be0b48151015e 0x37a089c4390a35) (w 0x2863c484650142 0x117410684fd015d 0x4560228012815f 0x4b612483cd0ec5)) (q (w 0x4be12c8b690461 0x26209dc2230215 0x4ee09d824b0a6e 0x1eec3d88111021d) (w 0x6ec29d81aa828b 0x229418182251222 0x166c08882df15ce 0x2120a3c7bb0be2))) (q (q (w 0x2b9c44582f304c6 0x9640b983c305be 0x51407e81470eba 0x1ebc3d987890f6a) (w 0x444050414580de 0x1eb40a280a18eea 0x51609d87af0eea 0x219c0a3c46f1261)) (q (w 0xc0c022414b8be2 0x13242c3846d15ce 0x1d74458813103ba 0x2c84167844f0296) (w 0x52e3d785f1043a 0x52c0a9c0a10f75 0x13b43d887750f5e 0x4ec3d9814509d6)))))))) (q (q (q (q (q (q (q (w 0x2de0a480b68277 0x1c1c053843d0901 0x117c237849706ca 0x1bf42ea8a090126) (w 0x126c3df878d0f8a 0x1f0c003803d0f82 0x2b240764145800e 0x27fc24b8ad706f2)) (q (w 0x51404c845d0016 0x1f0424d81111412 0x4ec2ea806f007a 0x6c3df87c50f86) (w 0x8e2005c00701fa 0x12ec25c83790b1e 0x23a076c51d05b6 0x242047c45d11ee))) (q (q (w 0x1f02048c8f906f2 0x6e401b414589da 0xd40d781448293 0x242000c0110002) (w 0x3141338289059e 0x1bc08580370362 0xb6c0a880990022 0x44406f414589d6)) (q (w 0x5140c781b105ce 0x4ec00080991546 0xb1414440018016 0x13406281090112) (w 0xc401b8051045e 0x1bc08283ed016e 0xb6c0ee80af0022 0x1de43c282af02a2)))) (q (q (q (w 0x13ac09d80010496 0x44420b40018016 0x15041e789da8017 0x1363c486e1076a) (w 0xc437c881901a5 0x4c4082800f00de 0x115c24d8a09009a 0x54c2dc82c7021e)) (q (w 0x1be411781110016 0x1bc05b87ad0f66 0x1ebc3ba813b01fa 0x6bc0a9400f8002) (w 0x1ebc00784ed0f62 0x43d986f90276 0x3b2000c13b05f2 0x9c000400f859e))) (q (q (w 0x7c420083b28003 0x5ac037804b0376 0x55441c404b8306 0x15142cc85f10882) (w 0x5ac0c181f300a3 0xe741c980608113 0x229c56180890ebe 0x4402080990be2)) (q (w 0x40b585450b32 0x5ac025812c80c3 0x184170810b0442 0x1d62030c0010022) (w 0x403080110096 0x13d41bd82a68113 0x2341df867b0d3e 0x2240808421025e))))) (q (q (q (q (w 0x1ddc3c2841108ba 0x1dfc3bc801b0496 0x426180610ee2 0x167c237855480c3) (w 0x26422e85bf091e 0x158c21f83ff0a3a 0x15140b5805d00f6 0x400881bd0bea)) (q (w 0x5fc0dd405d80c2 0x262030c16b0372 0x402e801106ea 0x77c072800c80f7) (w 0xf741d680d70a9e 0x127c1cc815105b6 0x2940b585990baa 0x20a42378b80801b))) (q (q (w 0x1bc05b806103be 0x440b585450b32 0x22603d805d0002 0x124a046c46f1051) (w 0x241425385c701d6 0x2343bd845d027a 0x1840ef85990a8a 0x340b5806f016e)) (q (w 0x1ec04487770036 0x42c02e80010022 0x12a006c05d0012 0xca025c0010022) (w 0x120c45d816702c6 0x229c181822f090a 0x15142cc85f1081e 0x2a43dd403382d6)))) (q (q (q (w 0x1ebc00080110066 0x34025875d0f5a 0x12e1ba81528067 0x4019833b0f5e) (w 0x1dd202ec00d0022 0x34019805d0012 0xce2d2892a801b 0x7e4322405d85b2)) (q (w 0x1ee551848d0c06 0x22624f84f905c9 0x19e12c810700cd 0x15bc20c80c106ad) (w 0x48421784330042 0x863da80bb0b0a 0x1094596845b0701 0x2b420a848d04ba))) (q (q (w 0x59404c40038006 0x4418c84c6811b 0xb7c0af809e814b 0xb3c12a83448153) (w 0x17c416380a5069e 0x17540bc80990222 0x29602080590152 0x2a65b481fd019d)) (q (w 0x4a052c5370149 0xb6c48783930706 0x16642a2860b093e 0x13c427987650ec6) (w 0xbe4056c00d021a 0x1efa052c0a50606 0x199c00140af800e 0x68409980cd02b6)))))) (q (q (q (q (q (w 0xcdc0b6803f088a 0x492001cba506a6 0x33c5ac84b3079e 0x30617082590492) (w 0x2d62062c0cd1319 0xdb204dc45d0136 0x126c33281350716 0x3360b686ff14d6)) (q (w 0xa067c2e702bd 0xbec062400389e2 0x31618483050c82 0xc06281e902bd) (w 0xd4c0b681a1004a 0x10404687c509e2 0x29400683030baa 0x10402c4003819e))) (q (q (w 0xb40fe40258006 0x11740478b590b8e 0xda40758332811f 0x7f44b488f3052a) (w 0x3dc2ea808f0662 0x1c27985b908ba 0x34482813d005a 0xe442b88294811f)) (q (w 0xe040788431023e 0x19743348677017a 0x6fc18a865b0cbe 0x13cc016808f0386) (w 0x1044482813d09e2 0xc0128059000e 0x2940068aa30baa 0xe7c04f40038216)))) (q (q (q (w 0x96001834705ce 0x22ec02e848d0891 0x16e422e80f71546 0x316004877c814b) (w 0x33e1f480550255 0x1c00183df00b1 0x35e003805881a7 0x2b206fc2590965)) (q (w 0x8a056c763019e 0x13c43b2877d0a6e 0x8e02c8041001a 0x182c15c83f701f5) (w 0x1d8c2fa83130de2 0x167c0c940e58eb2 0x10b42378475146a 0x117409e860b070e))) (q (q (w 0x3940bb87790ef6 0x396208804109d6 0x39419a80cf0ec5 0x342798011024e) (w 0x94072c02300b2 0x25bc09240eb81a6 0x4743f740ed91e6 0x22c442382cf0436)) (q (w 0x1fa438588bb0332 0xc3be800909e2 0x3ac00680d309e2 0x58404c40f1804a) (w 0x211c3bd857f0436 0xfa430a84e11162 0x175445d81630332 0x13c427580030022))))) (q (q (q (q (w 0x3ac00680d309e6 0x3c42a28599004a 0x18c40e8829c81f7 0x41e1f482db02c6) (w 0x17d419482cb0229 0xde4083877b0de2 0x164020813d08ba 0x94078859901f6)) (q (w 0xc00880eb0216 0xe00680d309e6 0x8d2012c0cf0f81 0x1a24350809b0686) (w 0x11744ff86490c0e 0x1a24088854a8137 0x26c4ff86e51462 0x2aec237831881a7))) (q (q (w 0x3ae04c80110446 0xbe2078c00700b2 0x8b4078809b0492 0x4343df8233044e) (w 0x3400387c500b2 0x17c458440f18006 0x3ec04d87ee81f7 0x89c11686d7081a)) (q (w 0x8c3e887e90466 0x13ac27884f30e16 0xc112800d01e2 0x2b9c2378b0a8047) (w 0xb3c57982fd0126 0x17c40038011043a 0x1ab41dd802a81e3 0x1bfc24d85430716)))) (q (q (q (w 0x5b407887c114d6 0x27c3e187c50132 0xc2ea8227045a 0x1c00680231546) (w 0x25a015c00700b2 0x17405282050182 0x27ec2dc80f7174a 0x89c06940a588ba)) (q (w 0x27ec2dc80f70466 0x3400180c188ba 0x15dc12f80ec81a7 0x272401940ed8ae2) (w 0x5c4076829d012e 0x27ec2dc80f702da 0x1b94066403388ba 0x34c06281710066))) (q (q (w 0x175422e80f7014a 0x1efc2dc800d0006 0xae01180070056 0x26a019c0410f85) (w 0x11744fd8233044e 0xb40fe80e2812f 0x164482813d011e 0x1174016c9fb012e)) (q (w 0x67408587e90066 0x8c01584f109e6 0x142011c003001a 0x3ac086402b8b26) (w 0x762019c0d7013e 0xdd4174870d067a 0x23404c80cf090e 0x8c26180030022))))))) (q (q (q (w 0x340198293000e 0x30402c403381ae 0xcc0038003001a 0xac3e04033815e) (w 0x13ac008875f0132 0x232015c00d09e6 0xac14984c3004a 0xcc27980230082)) (q (w 0x1fc0564025801a 0x13cc2758023079a 0x8e012800d0066 0x13cc01187df012d) (w 0x9400680030066 0xb2011c03301ca 0x16e422e802301ee 0xcc0ce84f3004a))) (q (q (w 0xe085800d0006 0xc3d7833b02a6 0x961f986ce8047 0xc3ae89e90045) (w 0x13413981128047 0x126c09c804701de 0xdac59087b10962 0x124c24a83c9089e)) (q (w 0xc3dd85f1001a 0x1ecc17c846f0222 0x1d7401180a10006 0xcec00187af0f5a) (w 0x47 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,140203168571432),(1,17113751637),(2,2150150837085366486082543937691666),(3,66527433515093),(4,1581108),(5,53332421566529),(6,17113751592),(7,574473395282612384192801513524),(8,163),(9,14631420108),(10,544992185599828009),(11,1139511322648936488),(12,8523219990610918957096),(13,105561237291072),(14,2854842505497516498230491344073290666511605801),(15,9798992004),(16,453131695940289575386054582356),(17,9408875372033599873078),(18,5313099188576056737833),(19,17114341416),(20,10134519928),(23,37936842579973),(24,1044926384022028328),(26,16980426854),(27,1044931881580167208),(28,572025878663061569),(29,9195020328),(30,15368634420),(32,8322211925),(33,34088551882759),(34,1153061708849963198),(36,104465886683271),(37,77077544260974859107598388),(39,572010484829167648),(41,786519),(42,140203236565127),(43,16980123831),(45,8560081975006121230376),(46,563003285439995957),(47,127005875036212),(48,127005338173480),(49,74357498019799896817729576),(50,9195003944),(51,262474722835028543486132781062),(52,8781695140107338227888),(53,9731907624),(54,563017579560869933),(55,1122344),(56,3394583748518380445701),(58,2072672),(59,571992889958408224),(60,125906363392052),(61,2535563671553217339956758638018564),(62,262472608211071987804788867116),(63,127008962437172),(64,3136266277794537988117),(65,139103724937412),(66,14905446628856175190060),(67,9371513493580740706357),(68,139103724937421),(69,100609676443681),(72,70126146885093315647807548),(73,51682818564148),(74,105016045478050),(76,2064508),(78,1148555360443310255),(80,105561505669204),(81,1099005318040232005),(84,20771215915287851732636566486054748164),(88,262473514794787767779483754517),(91,1044930230432989224),(92,103363018915880),(94,14647106643980540108804),(95,17614096561584327188230061121308409888),(97,10256777048639016419346),(99,454916894383054889),(103,9408879935012694573097),(104,2072696),(108,9445764402760879775782),(110,9445872503453977682082),(111,562980193548214313),(112,572025878663061570),(115,1153061706232332450),(116,77379960255384544518905911),(121,1819512527936528430),(122,124807321936022),(124,4612068857383210876940),(126,1908776),(127,5839167541),(128,391858251249393671),(130,70126183859667699789512744),(133,96),(134,100063679152182),(141,8322375767),(143,67076048461901),(145,572025878663061551),(147,66526561099861),(148,1153061705292939447),(158,53332153114692),(160,81922005860434),(161,722988418740655753939327975428),(163,122602056810561),(164,1044931331824353320),(165,77078356097894920189648949),(166,125905692565544),(167,90718635196456),(168,125905154768936),(169,138551350796372),(174,774709854475821097),(180,15638241320),(181,15638257704),(185,468430991934283783),(186,32038969464754120205443078),(189,100617059360808),(192,100616522227752),(193,127005875298344),(195,9445881522748867059900),(198,819750800901324841),(200,314474552489400733494193520660),(202,38388006931717495716503634),(205,9371981942711529709673),(209,20771337627074517686963335886377615368),(211,127006546518056),(212,102266460979345),(214,2398355985748178935849),(215,1148557008569647156),(216,16912228445),(217,16980123810),(218,1044931881714614312),(221,1044931881714384936),(222,12953460776),(224,9408979023550479835298),(226,572010484829118496),(228,2150158271677774314969489882955825),(229,134151425646644),(231,2576175536713881281387383289954380),(236,3173222820734921252885),(239,102266259734690),(241,270246217769164845),(242,140754602934447),(245,572025875844210733),(247,140754602934455),(250,70126220505421030774784055),(253,38386567995586860485615652),(254,490947339595644932),(262,1031427681042202664),(263,4612122903879489126432),(264,51682885427219),(266,571987392802971689),(267,35738087759892),(271,38388006918186353922916405),(272,4612122914324514005045),(273,53332018733109),(279,140200551743650),(286,17614035674735994035076545214391926788),(288,77380587633839737316589620),(291,869291495843684413),(292,4612140935321771057205),(293,16980115520),(306,12282388532),(307,12550823988),(319,4612100382582011887636),(321,38387232159450402621153321),(325,1098981675118002228),(326,1098976176620339252),(327,38388006918186353922859061),(330,391843407506776071),(331,2150190460839210897409972111556612),(333,563000535318700052),(335,1135007168165814326),(336,17047724158),(338,104465886920854),(344,38387195238944507204976679),(345,727940178971566247381821734952),(355,16980549684),(356,869298093988085922),(357,17114456257),(363,139103724937380),(365,16443547700),(369,35737148137504),(376,139100906020916),(380,17114259508),(382,1139514621251829812),(383,124807187562548),(384,21103644608691097889752363336064270377),(387,172881056634407381060016889311419118747680),(390,571992890830880815),(405,105015642783906),(407,140204712501300),(411,463901001746030614),(424,81922609545268),(437,468430991934496847),(455,562985691240636452),(459,81922609561652),(461,463904850171043881),(465,572008833883758630),(466,135255434215631),(471,1139536612759576738),(472,21103644531930654356122563617545666566),(484,53332622811168),(486,70126146709437536547643445),(500,140203236565158),(504,563003285842878496),(510,2576175541549510750351607013744722),(516,4685936901221664596009),(519,140204712976574),(545,69825297080375),(547,74357940935342691024519315),(548,2150098843603716459575852614696964),(555,139103522553943),(579,16980410468),(581,38387453493360987906490416),(582,50583239565331),(596,139102852333772),(598,562985690569449504),(611,16980033590),(612,1139538264443338916),(613,9445881521099197178046),(631,139103656788055),(659,1639378441399271468),(666,9372080965826292457557),(667,8389304373),(668,572010483352567863),(697,1044962122311065735),(706,100615448461396),(709,103909553528885),(767,1769950938648330244),(773,140203236565190),(784,262470492037476332793191841836),(791,3252517),(796,3252519),(803,140204712976567),(810,14352044320389790793794),(812,14942340130748496445506),(832,14610298737421724516418),(888,1148544912331382946),(899,468429892288651341),(948,31435797989182994966487072),(965,3911173669917072728105),(1002,9408879935005714210835),(1028,51682885672982),(1040,130300450209876),(1082,69825498669118),(1090,10134519894),(1094,69827377766453),(1096,69827377725500),(1097,571992890495352870),(1102,1148524020133937302),(1112,32989040255012),(1114,572010484829167686),(1117,34088551882790),(1124,571992890495377446),(1128,4686035998007666155573),(1129,1148555905367113890),(1132,69827377856604),(1148,563000536661000252),(1149,53332018757652),(1154,53332153114644),(1159,1148553160883396798),(1162,30240126844950),(1168,53332153114677),(1173,563017030140862524),(1184,436895898266763281),(1240,69825498669088),(1241,572010485097603104),(1288,486445941273698372),(1294,69825297129531),(1302,108312969494662),(1306,1148555359436914878),(1314,105561505751093),(1323,563005484933161020),(1330,468430992873914404),(1338,4686035998007800373303),(1344,68727664812097),(1345,122408425186410819356295234),(1352,68725986828350),(1361,67),(1373,53332622876737),(1376,262474118076930293647676858374),(1390,69827377668161),(1392,1153061707239112879),(1395,53330676531260),(1408,571992890830938160),(1435,9003056068993060544676),(1456,12752183462),(1457,563017029805056045),(1458,87970997764241),(1472,68725987065921),(1477,1135012665455452224),(1490,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1e2c3d885030295 0xae00187b5001a 0xb340c380db0025 0xbf411780e704ce) (w 0xac19782c70482 0x442d685f103ca 0x54c00180230f66 0xb600187af0676)) (q (w 0xb3c17881a90049 0xb1c3d8818701d2 0x17c4297802b035e 0xc3d7800d0022) (w 0x121400981530816 0x1ecc011802d0906 0x8e00187af0676 0x1ebc011864702a5))) (q (q (w 0xc3ae833b0006 0xc0c16f81ac804b 0x1f5411e402b881e 0x37c09c81370f62) (w 0xac3dd838f05c2 0x8c00187b50f5a 0x44025800d004a 0x8c00187af0676)) (q (w 0x191c19d81528047 0x3401184f10f66 0x102c03440258006 0x634109890f0026) (w 0x16642758025019e 0xe4c02a83e90a8a 0x1ecc27987b10c16 0xc006802309e2)))) (q (q (q (w 0x12e2011c0030f5e 0x77c09881ff0a06 0x160c1358279013a 0x3d43d882570b1a) (w 0x17d4010801d113a 0xb3c0048323001a 0x8c3ba81c10f76 0x76001859b0022)) (q (w 0x4a400e846f03dd 0x1ebc01187750bea 0x7600187ad0f66 0x36c0988b3703bd) (w 0x40c2bd858700ce 0x4c241804515c2 0x36428182cb0232 0xcdc18187b10176))) (q (q (w 0x44004839b0f16 0x1dd42fa87890f6a 0x5b427880030046 0x1d743d68173001a) (w 0x343d984f1003a 0x1bc4009400d8006 0x132c2d980110596 0x8c3ba85f50652)) (q (w 0xe001800d0a8a 0x3608882e7041d 0x17fa009c0110365 0x76430d8427005e) (w 0x96455180430186 0x53401b401d891a 0x8e08c82468043 0x1ef2012cb8b0ee9))))) (q (q (q (q (w 0x44469402b8a6a 0xbe00882fc805b 0xcaa019c0110591 0x4411740458022) (w 0x12e00883ae808f 0x372026c0110129 0x5a401040118022 0x9e01387828043)) (q (w 0x14631085a51501 0xb8447c82490151 0x15622e829b016a 0x1663e480ff0f71) (w 0x19e13c817504f9 0x2b02028ca5700a1 0xd43f740438086 0x236263876c80d3))) (q (q (w 0x23e16e81e31601 0x10e18580431191 0x1f1204ac13105ad 0xc15040978236) (w 0x27600187bc8137 0x27e23a836b0929 0x652036c06d16c5 0x60c5b040a58822)) (q (w 0xa3c10f875f0606 0x7d2054c7c31546 0x69c3af40ad82d6 0x2a60548776815f) (w 0xc3de80550f0d 0x73a02ac05904b2 0x1ddc2088127023e 0x1542d0828f0eea)))) (q (q (q (w 0x2ee02c8a451546 0x10c112820b0915 0x74098821700b6 0x58c3d681fb03b2) (w 0xc2c047889303ea 0x26404b824b0542 0x42c037816b0176 0x16412c80030986)) (q (w 0x10e0098098803b 0x58c45880231175 0x6f401b81bb0262 0x7600e806f02d6) (w 0x643ac88d10eb9 0x8e0858477003a 0x60c2ce80cb00c5 0x74001876f00b7))) (q (q (w 0x18e0b5806f00b2 0x2a403180230131 0x8e03184c30132 0x5ac011805b098d) (w 0x2022011c01d00de 0x22d423b89050102 0x42c0d3875d00b7 0x2bc0318023003a)) (q (w 0xca00ec01d0046 0x8840de82cf0042 0x104085819b00aa 0x43de876f000e) (w 0x860378059003a 0xe8a011c10b111a 0xc2c23b80338562 0x1a4046824b00ea)))))) (q (q (q (q (q (w 0x8400e80230132 0x8401180428043 0x2cc176827e8043 0x1e1c0de80370262) (w 0x13ac0cd802b079a 0x1c020810b00de 0x7400087bd0136 0x16c3d9400180b2)) (q (w 0x1dd4052801a8047 0x282015c47700b2 0x8c01582e11256 0x16840108293003a) (w 0x2fa00ec10b0002 0xb7c0e284950792 0x11dc50e81111362 0x92c04b80011546))) (q (q (w 0x26403a801d0132 0x2234000401d803a 0x15c04c40018216 0x6010801d0002) (w 0x400ec5370f59 0x8e11187ac8043 0x92a000c10b0002 0x401080990026)) (q (w 0x4113830c8003 0x84400280668027 0x2a8c14a84770886 0x410a8259012e) (w 0x7ec04a8034800b 0xc15080010812 0xd82010c7ad00b2 0x1a41cd83030b16)))) (q (q (q (w 0x4642fb804b0022 0x26400080210496 0x31c24340118f5a 0x43400087ad0022) (w 0xa84002809900b2 0x42c08680030132 0x9dc0c8400580b2 0x1ec48a803f0346)) (q (w 0x854448848d0892 0x1f3422e805d174a 0xc55187c50f5a 0x434085800501be) (w 0x1ef2010c0590002 0x84003802b911a 0x164001810b000a 0x88c02b824a800b))) (q (q (w 0x1eb43e580050216 0x1f42494021803a 0x44400982e3038a 0x28743da8aa305be) (w 0x1ef4000810b08ee 0x16401080070006 0x1402b801a8027 0x16400380130f76)) (q (w 0x223408540058042 0x1c00280030f7a 0x19a002c0590042 0x7d414a82110762) (w 0x2a8c10a801108ee 0x13c4034809709d6 0x26404d8001000a 0x234085825900b2))))) (q (q (q (q (w 0x1ef2009c88d0023 0xc00e80131242 0x46085801100b2 0x42c091845d00f5) (w 0x2e9404c81eb0202 0x1f043f387630822 0x443d887df090e 0xc000800509e6)) (q (w 0x8c125401180b2 0x1742009c01100ae 0x7dc13685af088e 0xe140ae8a2d0952) (w 0x208404182d7074a 0x2242c984f30082 0x127c2b9859d0132 0x427880690022))) (q (q (w 0x8600284eb00b2 0x26401080130215 0x4a00ec01d0027 0x8602c80030056) (w 0x2d40fe88d9010d 0x1174482813d00da 0x13cc00e80210822 0x1640018001000a)) (q (w 0x42a009c10b0026 0x1ec43e087e700b6 0xc00882930026 0x164000800509e6) (w 0x1607983008003 0x122008c0010079 0x6040da8031009a 0x3c46c401382d2)))) (q (q (q (w 0x7c0328104801f 0x1ef41738090803b 0x8e00680988043 0x1dd4012800f1255) (w 0x1e0a007c0010b42 0x52401740258012 0x132400e82ff0076 0xb6c0e5816905ae)) (q (w 0x8200ec00102a2 0x7404c81b10072 0x44001815102d2 0x7d4277401d8002) (w 0xae18582830043 0x140c01584f10041 0x8653a80990616 0x10442d0812707f9))) (q (q (w 0x1d7404684c7053e 0x8a010c4a10042 0x2a8c00e80210136 0x2c4210401d8022) (w 0x10422e8411120a 0x1041f8845d092e 0x1045c084750222 0x443dc87f30942)) (q (w 0x544007401d803a 0x1e1c00d84eb0496 0x243ba80410006 0x28c3be400f8002) (w 0x3c278842111b2 0xc3c3801b05b6 0x1dd45c580410822 0x4400080090496))))))) (q (q (q (q (q (q (w 0x400e8025003a 0x76000828c801f 0xb1a010c0010515 0x416d40238002) (w 0xae0008264804b 0xba018c00105f1 0x403c402f8002 0xde0008142806b)) (q (w 0x24a01dc00100fd 0x41cb403d8002 0x10e0008350807f 0x22024c00102a1) (w 0x402f40098002 0x136000814e8097 0x72a02ac0010115 0x410640578002))) (q (q (w 0x16e00080b880b3 0x2da00bc001002d 0x3c08540018002 0x1760688098801f) (w 0x1f3202fc09d0f71 0x1f6a031c7c90006 0x15c00f40658006 0x3c0248025006a)) (q (w 0x3c02c80490026 0x1fc400a88008027 0x17c009800f0076 0x26404d805c802b) (w 0x7140058306803f 0xb8c3d7802588ee 0x1ed4008805500ee 0x2a8c02f800f0026)))) (q (q (q (w 0x12656e8040806b 0xd402480310029 0x6a008c011001e 0x243be878309e2) (w 0x44009800f0076 0x11e438381c8801f 0xb4c55d8497069a 0x21d422f81110a72)) (q (w 0x116c3b440118616 0x35405388fa8027 0x2214368806b022e 0x72402d837b1282) (w 0xd3424b82cf05a6 0x117c0888ae708f2 0x1f143c687c1007a 0x3c3df830b10ea))) (q (q (w 0x542798010802b 0x1ddc3e287c10f1a 0x3c3df87c90f5a 0xbc01f80208023) (w 0x114152817b0302 0x3404c8023002e 0x563c680cb0056 0xf423c8a830009)) (q (w 0x5427980770026 0x26cc3e287c10f1a 0x1d7c00787bf00aa 0x1eb43bb87c90022) (w 0xbbc03980f8800b 0x1600480048023 0x11dc125830b0065 0x12009c099000a))))) (q (q (q (q (w 0x4c00acaa301c2 0x1ecc18580ac8027 0x26400980050496 0x4e00a80050082) (w 0x2994508813f0a4d 0xe1c1d48379006e 0x18bc31c86a10566 0x1bc340865507fe)) (q (w 0x2c1e4849501fa 0x11dc276849b013e 0x23422b8055012e 0x1342c2400b801e) (w 0x167402182ab003a 0x2c034804b0306 0x2a8c04687750056 0x1ee404c80230082))) (q (q (w 0x2e00980050082 0x3c3bd84ed0035 0x5c00c877c802f 0x5e23b80390eb2) (w 0x1dac02a804f0f71 0x1400580170f06 0x1dc012400b8026 0x1ed43c4811105c6)) (q (w 0x1400580410eea 0x12005c009002a 0x1f9a002c00b00a6 0x1400787e30006) (w 0x4e002801e8017 0x1efc0098aa30019 0x13b4003805e802b 0x5e00280150016)))) (q (q (q (w 0x324014804d0209 0x6e20881408033 0x21200ec4751701 0xb9c05583490022) (w 0x196434080bd052e 0x1174208807114ae 0x74173811107e2 0x2d9407e80188023)) (q (w 0x6c00886db022e 0x2c0098aa30216 0x1bc3b587f30986 0x1400a805f002e) (w 0x4600280628017 0x17c001819b000d 0x1400784c30022 0x4c01888008027))) (q (q (w 0x1f32005c0050016 0x1402f4013800a 0x1040068064802b 0x2a8c0098015000a) (w 0x51c51a400d8006 0x184000802d008e 0x1ee400f845d00de 0x200400587ed02d6)) (q (w 0x343eb8005001a 0x400487868003 0x4013400b800a 0x2a42000c00b0006) (w 0x1c031400b8612 0x5440087e709e6 0x160078001000a 0x12b4005801d00a1)))))) (q (w 0x10417383f108ba 0x1fcc00080150222 0x3c00187e30f42 0x1dac3eb80110f06) (w 0x1401880050006 0x12 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h14 h15 h28 h44 h58 h59 h64 h76 h79 h92 h100 h108 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u108 (R u100 (R u76 Z2258 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2264 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2267 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2269 76) 100) 108)
  have u56 := (R u120 Z2859 120)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4166 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1129,Z2020,Z3320⟩,⟨(R u79 Z343 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2408 u15 15),Z3665⟩,⟨(R u79 Z772 79),(R Z1551 u78 78),(R u100 Z2683 100),(R Z4000 u112 112)⟩,⟨Z970,(R Z1735 u36 36),(R u121 Z2933 121),Z4074⟩⟩,⟨⟨Z35,(R u85 Z1170 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3428⟩,⟨(R u65 Z447 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2541,Z3810⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1585 79),Z2771,Z4018⟩,⟨(R (R Z1011 u28 28) u148 148),(R u108 (R u100 Z1853 100) 108),(R u57 Z3106 57),(R Z4097 u124 124)⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1218 120),(R u37 Z2296 37),Z3517⟩,⟨(R (R Z533 u12 12) u15 15),(R u85 Z1475 85),Z2593,Z3871⟩,⟨Z903,Z1614,(R Z2829 u56 56),Z4036⟩,⟨(R u21 Z1045 21),(R u101 Z1898 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4125 u107 107)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u57 Z1251 57),Z2343,Z3611⟩,⟨(R u14 Z674 14),Z1513,Z2642,Z3981⟩,⟨Z934,Z1656,(R u120 Z2906 120),(R Z4056 u112 112)⟩,⟨Z1076,(R u37 Z1960 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u21 Z1140 21),(R u120 (R u100 Z2043 100) 120),Z3325⟩,⟨(R Z375 u136 136),(R Z1336 u92 92),Z2437,Z3694⟩,⟨(R u79 Z776 79),Z1558,(R u120 (R u100 Z2692 100) 120),Z4004⟩,⟨Z980,Z1782,(R u121 Z2938 121),(R Z4081 u106 106)⟩⟩,⟨⟨(R u1 Z42 1),Z1188,Z2183,Z3470⟩,⟨(R u14 Z465 14),(R Z1390 u92 92),Z2557,Z3817⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z1589 79),(R u120 Z2790 120),(R Z4023 u106 106)⟩,⟨Z1016,(R u100 Z1867 100),(R u57 Z3118 57),Z4101⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1223 120),(R u101 Z2317 101),Z3524⟩,⟨(R u79 (R u76 Z543 76) 79),(R u85 Z1487 85),Z2606,Z3900⟩,⟨Z920,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2839 120),(R Z4041 u112 112)⟩,⟨(R u21 Z1052 21),(R u37 Z1907 37),Z3205,(R (R Z4130 u107 107) u124 124)⟩⟩,⟨⟨(R u100 Z183 100),(R u121 Z1271 121),(R u14 Z2347 14),Z3633⟩,⟨(R u14 Z681 14),(R u14 Z1517 14),Z2646,Z3985⟩,⟨Z943,(R u37 (R u1 Z1666 1) 37),(R u120 Z2910 120),Z4060⟩,⟨(R u21 Z1081 21),(R u37 Z1971 37),Z3260,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1145 21),(R u57 Z2067 57),Z3351⟩,⟨Z404,(R Z1340 u92 92),(R (R Z2457 u44 44) u176 176),Z3756⟩,⟨(R u14 Z793 14),Z1571,(R u37 (R u21 Z2719 21) 37),Z4008⟩,⟨Z988,(R Z1788 u36 36),(R u121 Z2945 121),(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z63 65),Z1196,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3495⟩,⟨(R u14 Z477 14),(R u21 Z1449 21),(R (R Z2565 u58 58) u178 178),Z3824⟩,⟨Z883,(R u79 Z1596 79),(R u120 Z2794 120),Z4027⟩,⟨Z1028,(R u37 Z1879 37),(R u121 Z3138 121),(R Z4116 u106 106)⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1227 120),Z2330,Z3550⟩,⟨(R u79 Z555 79),Z1501,(R (R Z2615 u59 59) u179 179),(R Z3908 u107 107)⟩,⟨Z924,Z1634,Z2850,Z4045⟩,⟨(R u85 Z1062 85),(R u37 Z1912 37),Z3209,(R Z4134 u112 112)⟩⟩,⟨⟨(R u14 Z258 14),Z1288,Z2383,Z3642⟩,⟨(R u14 Z688 14),Z1527,Z2656,Z3989⟩,⟨Z954,(R u101 (R u65 Z1692 65) 101),(R u57 Z2925 57),Z4065⟩,⟨(R u85 Z1103 85),(R Z1983 u167 167),(R u120 Z3292 120),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1166 85),(R u57 Z2080 57),Z3385⟩,⟨(R u1 Z420 1),Z1355,Z2488,Z3769⟩,⟨(R u79 (R u76 Z809 76) 79),Z1580,(R u101 (R u85 Z2745 85) 101),Z4014⟩,⟨Z993,(R u100 Z1845 100),(R u121 Z3036 121),Z4091⟩⟩,⟨⟨(R u65 Z69 65),Z1213,(R u37 Z2281 37),Z3501⟩,⟨(R u76 Z499 76),(R u21 Z1461 21),Z2589,Z3866⟩,⟨Z898,Z1601,Z2804,Z4032⟩,⟨(R Z1039 u92 92),(R u101 Z1890 101),Z3158,(R (R Z4121 u106 106) u124 124)⟩⟩,⟨⟨Z141,(R u57 Z1239 57),(R u14 Z2336 14),Z3561⟩,⟨(R (R Z644 u5 5) u15 15),Z1507,(R (R Z2620 u59 59) u179 179),Z3913⟩,⟨Z928,Z1647,(R u120 Z2899 120),Z4050⟩,⟨(R u85 Z1068 85),(R u101 Z1938 101),Z3227,(R Z4139 u112 112)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2390,Z3649⟩,⟨(R (R u14 Z697 14) u142 142),Z1539,(R u100 Z2676 100),(R Z3996 u106 106)⟩,⟨Z962,Z1712,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4070 u112 112)⟩,⟨(R u85 Z1108 85),(R u101 Z1997 101),(R (R Z3313 u112 112) u124 124),Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4167,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1130 21),Z2026,Z3321⟩,⟨(R Z349 u69 69),Z1322,(R u79 Z2424 79),Z3668⟩,⟨(R u79 Z773 79),Z1553,(R u120 (R u100 Z2685 100) 120),Z4001⟩,⟨Z971,(R u100 Z1750 100),(R u121 Z2934 121),(R Z4076 u124 124)⟩⟩,⟨⟨(R u1 Z37 1),Z1180,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3430⟩,⟨(R u65 Z450 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2547,Z3811⟩,⟨(R u21 (R u1 Z842 1) 21),Z1586,Z2773,Z4019⟩,⟨(R (R Z1013 u28 28) u148 148),(R u108 (R u100 Z1855 100) 108),(R u57 Z3111 57),(R Z4098 u124 124)⟩⟩,⟨⟨(R u1 Z102 1),Z1219,(R Z2299 u173 173),Z3519⟩,⟨(R (R Z534 u12 12) u15 15),(R u85 Z1478 85),Z2594,Z3872⟩,⟨Z904,Z1620,(R Z2830 u56 56),Z4037⟩,⟨(R u21 Z1046 21),(R u101 Z1901 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4126 u107 107)⟩⟩,⟨⟨(R u100 Z177 100),Z1256,(R u14 Z2344 14),Z3612⟩,⟨(R u14 Z676 14),(R u14 Z1514 14),Z2643,Z3982⟩,⟨Z936,(R Z1657 u92 92),(R u120 Z2907 120),Z4057⟩,⟨(R u21 Z1077 21),(R u37 Z1961 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z4145 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u21 Z1142 21),(R u120 (R u100 Z2049 100) 120),Z3326⟩,⟨(R Z376 u136 136),(R Z1337 u92 92),Z2439,Z3696⟩,⟨Z777,Z1560,Z2700,Z4005⟩,⟨Z982,Z1784,(R u121 Z2939 121),(R Z4082 u106 106)⟩⟩,⟨⟨(R u1 Z43 1),Z1190,Z2188,Z3488⟩,⟨(R u14 Z466 14),(R Z1391 u92 92),Z2560,Z3818⟩,⟨(R u85 (R u65 Z868 65) 85),(R u79 Z1591 79),(R u120 Z2791 120),(R Z4024 u107 107)⟩,⟨Z1021,(R u37 Z1873 37),Z3129,Z4102⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1224 120),(R u101 Z2320 101),Z3525⟩,⟨(R u79 (R u76 Z544 76) 79),(R u85 Z1488 85),Z2607,Z3901⟩,⟨Z921,(R (R Z1630 u64 64) u160 160),(R u120 Z2840 120),Z4042⟩,⟨(R u21 Z1057 21),(R u37 Z1908 37),Z3206,(R Z4131 u107 107)⟩⟩,⟨⟨(R u76 Z184 76),(R u121 Z1274 121),(R u14 Z2348 14),Z3635⟩,⟨(R u14 Z683 14),Z1518,Z2647,Z3986⟩,⟨Z944,(R u37 (R u1 Z1672 1) 37),(R u120 Z2911 120),(R Z4062 u124 124)⟩,⟨(R u21 Z1083 21),(R u37 Z1972 37),Z3261,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1156 85),(R u57 Z2070 57),Z3352⟩,⟨Z405,Z1341,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3757⟩,⟨Z797,(R Z1574 u15 15),(R u37 (R u21 Z2720 21) 37),(R Z4011 u124 124)⟩,⟨Z989,(R u100 Z1797 100),(R u121 Z2977 121),(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z64 65),Z1199,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3496⟩,⟨(R u14 Z478 14),(R u21 Z1452 21),(R (R Z2566 u58 58) u178 178),Z3825⟩,⟨Z894,Z1597,(R u120 Z2795 120),Z4028⟩,⟨(R Z1036 u92 92),(R u37 Z1880 37),(R u121 Z3143 121),(R Z4117 u106 106)⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1228 120),Z2332,Z3557⟩,⟨(R u108 (R u76 Z604 76) 108),(R u14 Z1503 14),(R (R Z2616 u59 59) u179 179),(R Z3909 u112 112)⟩,⟨Z925,Z1640,(R u120 Z2888 120),(R Z4047 u124 124)⟩,⟨(R u85 Z1064 85),(R u37 Z1913 37),Z3210,(R Z4135 u112 112)⟩⟩,⟨⟨(R u14 Z261 14),Z1294,Z2385,Z3644⟩,⟨(R u14 Z689 14),Z1530,Z2662,Z3990⟩,⟨Z956,(R u101 (R u65 Z1698 65) 101),(R u57 Z2926 57),Z4066⟩,⟨(R u85 Z1104 85),(R u101 Z1985 101),Z3294,(R Z4156 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1167 85),(R u121 Z2109 121),Z3424⟩,⟨(R Z429 u137 137),Z1358,(R u57 Z2490 57),Z3773⟩,⟨(R u79 Z811 79),(R u79 Z1582 79),(R u101 (R u85 Z2746 85) 101),Z4015⟩,⟨Z995,(R u108 (R u100 Z1846 100) 108),(R u121 Z3038 121),Z4092⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1215 120),(R u37 Z2284 37),Z3503⟩,⟨Z512,(R u21 Z1462 21),Z2590,Z3867⟩,⟨Z899,Z1606,Z2806,Z4033⟩,⟨(R Z1040 u92 92),(R u101 Z1892 101),Z3166,(R Z4122 u106 106)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u57 Z1242 57),Z2340,Z3608⟩,⟨(R u79 Z660 79),(R u14 Z1510 14),Z2627,(R Z3915 u124 124)⟩,⟨Z929,(R Z1653 u92 92),(R u120 Z2900 120),Z4052⟩,⟨(R u85 Z1069 85),(R u101 Z1939 101),Z3231,(R Z4140 u112 112)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2394,Z3651⟩,⟨(R u79 Z757 79),Z1541,Z2677,(R Z3997 u107 107)⟩,⟨Z967,Z1729,(R u121 Z2930 121),Z4071⟩,⟨(R u85 Z1109 85),(R u101 Z1998 101),Z3317,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1131 21),(R (R Z2032 u36 36) u56 56),Z3322⟩,⟨Z353,Z1331,(R u79 Z2428 79),Z3670⟩,⟨(R u79 Z774 79),Z1554,(R u120 Z2686 120),Z4002⟩,⟨Z972,(R u100 Z1754 100),(R u121 Z2935 121),Z4077⟩⟩,⟨⟨(R u1 Z38 1),Z1182,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3445⟩,⟨Z455,(R Z1388 u92 92),Z2551,Z3813⟩,⟨(R u21 (R u1 Z847 1) 21),(R u79 Z1587 79),(R Z2776 u56 56),Z4020⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z1857 100),(R u57 Z3112 57),Z4099⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1221 120),(R u101 Z2304 101),Z3521⟩,⟨(R u79 (R u76 Z539 76) 79),(R u85 Z1481 85),Z2600,Z3898⟩,⟨Z906,(R (R Z1627 u28 28) u160 160),(R u120 Z2837 120),(R Z4039 u106 106)⟩,⟨(R u21 Z1049 21),(R u101 (R Z1904 u69 69) 101),(R (R Z3183 u58 58) u190 190),(R Z4127 u107 107)⟩⟩,⟨⟨(R u76 Z181 76),(R u121 Z1265 121),(R u14 Z2345 14),Z3613⟩,⟨(R u14 Z677 14),Z1515,Z2644,Z3983⟩,⟨Z941,(R Z1658 u92 92),(R u120 Z2908 120),Z4058⟩,⟨(R u21 Z1078 21),(R u37 Z1969 37),Z3258,Z4146⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1143 21),(R u120 (R u100 Z2056 100) 120),Z3327⟩,⟨(R Z377 u136 136),(R Z1338 u92 92),Z2444,Z3752⟩,⟨(R u14 Z791 14),Z1562,(R u37 (R u21 Z2710 21) 37),Z4006⟩,⟨Z983,Z1785,(R u121 Z2941 121),(R Z4083 u107 107)⟩⟩,⟨⟨(R u1 Z44 1),Z1193,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3489⟩,⟨Z469,(R Z1392 u92 92),(R (R Z2562 u58 58) u178 178),Z3820⟩,⟨(R u85 (R u65 Z873 65) 85),Z1592,(R u120 Z2792 120),(R Z4025 u112 112)⟩,⟨Z1022,(R u37 Z1875 37),(R u121 Z3132 121),(R (R Z4114 u106 106) u107 107)⟩⟩,⟨⟨(R u65 Z126 65),Z1225,(R u101 Z2322 101),Z3545⟩,⟨(R u76 Z546 76),Z1496,Z2610,Z3905⟩,⟨Z922,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2841 120),Z4043⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1910 37),Z3207,(R Z4132 u107 107)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u121 Z1277 121),(R (R (R Z2377 u78 78) u106 106) u112 112),Z3639⟩,⟨(R u14 Z684 14),(R u14 Z1519 14),Z2649,Z3987⟩,⟨Z945,(R u37 (R u1 Z1677 1) 37),(R u57 Z2923 57),Z4063⟩,⟨(R u21 Z1085 21),(R u37 Z1973 37),Z3262,(R Z4151 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1157 85),(R u57 Z2074 57),Z3359⟩,⟨(R u1 Z408 1),Z1352,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3765⟩,⟨(R (R Z802 u12 12) u15 15),(R Z1577 u15 15),(R u101 (R u85 Z2736 85) 101),(R Z4012 u124 124)⟩,⟨Z990,(R u100 Z1801 100),(R u121 Z2979 121),Z4088⟩⟩,⟨⟨(R u65 Z67 65),(R Z1205 u56 56),Z2276,Z3498⟩,⟨Z479,(R u21 Z1456 21),(R (R Z2567 u58 58) u178 178),Z3854⟩,⟨Z896,(R u79 Z1598 79),Z2796,Z4029⟩,⟨(R Z1037 u92 92),(R u37 Z1885 37),(R u121 Z3144 121),(R Z4118 u106 106)⟩⟩,⟨⟨(R u65 Z130 65),Z1229,(R u14 Z2333 14),Z3559⟩,⟨(R (R u76 Z612 76) u92 92),Z1504,(R (R Z2618 u59 59) u179 179),Z3910⟩,⟨Z926,Z1641,(R u120 Z2889 120),Z4048⟩,⟨(R u85 Z1065 85),(R u101 Z1933 101),Z3211,(R Z4136 u112 112)⟩⟩,⟨⟨Z285,Z1296,Z2387,Z3645⟩,⟨(R u14 Z690 14),Z1533,(R (R Z2670 u36 36) u56 56),Z3991⟩,⟨Z957,(R u101 (R u65 Z1703 65) 101),(R u57 Z2927 57),(R Z4068 u106 106)⟩,⟨(R u85 Z1106 85),(R u101 Z1987 101),(R u120 Z3299 120),(R Z4157 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1168 85),(R (R Z2112 u106 106) u107 107),Z3425⟩,⟨(R u65 Z434 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2511,Z3774⟩,⟨(R u76 Z820 76),Z1583,Z2753,Z4016⟩,⟨Z996,(R u108 (R u100 Z1849 100) 108),(R u121 Z3040 121),Z4093⟩⟩,⟨⟨Z87,Z1216,(R u37 Z2287 37),Z3505⟩,⟨Z528,(R u21 Z1467 21),Z2591,Z3868⟩,⟨Z901,Z1608,Z2823,Z4034⟩,⟨(R Z1041 u92 92),(R u101 Z1894 101),Z3178,(R Z4123 u106 106)⟩⟩,⟨⟨(R u100 Z174 100),(R u57 Z1245 57),Z2341,Z3609⟩,⟨(R (R Z669 u69 69) u78 78),Z1511,Z2640,Z3916⟩,⟨Z930,(R Z1654 u92 92),(R u120 Z2903 120),(R Z4054 u106 106)⟩,⟨(R u85 Z1073 85),(R u101 Z1941 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4141⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2399,Z3661⟩,⟨(R u79 Z767 79),Z1544,(R u120 (R u100 Z2679 100) 120),(R Z3998 u107 107)⟩,⟨Z968,Z1732,(R u121 Z2931 121),Z4072⟩,⟨(R u85 Z1110 85),(R u101 Z1999 101),Z3318,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1133 21),(R (R Z2034 u36 36) u56 56),Z3323⟩,⟨Z370,(R Z1335 u92 92),(R (R Z2429 u107 107) u112 112),Z3689⟩,⟨(R u79 Z775 79),Z1557,(R u100 Z2689 100),Z4003⟩,⟨Z979,Z1765,(R u121 Z2936 121),Z4078⟩⟩,⟨⟨(R u1 Z39 1),Z1187,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3446⟩,⟨Z459,(R Z1389 u92 92),Z2553,Z3816⟩,⟨(R u21 (R u1 Z849 1) 21),Z1588,(R Z2777 u56 56),Z4021⟩,⟨(R (R Z1015 u28 28) u148 148),(R u108 (R u100 Z1864 100) 108),(R u57 Z3117 57),Z4100⟩⟩,⟨⟨(R u1 Z104 1),Z1222,(R u101 Z2310 101),Z3522⟩,⟨(R u76 Z541 76),(R u85 Z1482 85),Z2604,Z3899⟩,⟨Z908,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2838 120),(R Z4040 u107 107)⟩,⟨(R u21 Z1050 21),(R u37 Z1906 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4128 u107 107)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u121 Z1268 121),Z2346,Z3632⟩,⟨(R u14 Z678 14),(R u14 Z1516 14),Z2645,Z3984⟩,⟨Z942,Z1659,(R u120 Z2909 120),Z4059⟩,⟨(R u21 Z1080 21),(R u37 Z1970 37),Z3259,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1144 21),Z2064,Z3328⟩,⟨Z402,Z1339,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3754⟩,⟨(R u14 Z792 14),Z1566,(R u37 (R u21 Z2716 21) 37),Z4007⟩,⟨Z985,(R Z1787 u36 36),(R u121 Z2943 121),(R Z4084 u107 107)⟩⟩,⟨⟨(R u1 Z45 1),Z1194,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3491⟩,⟨(R u14 Z476 14),Z1393,(R (R Z2563 u58 58) u178 178),Z3823⟩,⟨(R u85 (R u65 Z875 65) 85),(R u79 Z1595 79),(R u120 Z2793 120),Z4026⟩,⟨Z1027,(R u37 Z1876 37),(R u121 Z3137 121),(R (R Z4115 u106 106) u112 112)⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1226 120),Z2329,Z3546⟩,⟨(R u79 Z550 79),Z1500,Z2613,(R Z3907 u106 106)⟩,⟨Z923,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2849,Z4044⟩,⟨(R u85 Z1060 85),(R u37 Z1911 37),Z3208,(R Z4133 u112 112)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u121 Z1280 121),Z2382,Z3641⟩,⟨(R u14 Z687 14),(R u14 Z1520 14),Z2651,Z3988⟩,⟨Z946,(R u37 (R u1 Z1678 1) 37),(R u57 Z2924 57),Z4064⟩,⟨(R Z1102 u150 150),(R u37 Z1974 37),Z3263,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1159 85),(R u57 Z2076 57),Z3384⟩,⟨(R u1 Z414 1),Z1353,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3767⟩,⟨(R u79 (R u76 Z808 76) 79),(R Z1579 u15 15),(R u101 (R u85 Z2742 85) 101),Z4013⟩,⟨Z992,(R Z1817 u107 107),(R u121 Z2981 121),Z4090⟩⟩,⟨⟨(R u65 Z68 65),(R Z1206 u56 56),(R u37 Z2278 37),Z3500⟩,⟨(R u76 Z488 76),(R u21 Z1458 21),Z2588,Z3865⟩,⟨Z897,(R u79 Z1599 79),Z2797,(R Z4031 u124 124)⟩,⟨Z1038,(R u37 (R Z1888 u5 5) 37),(R u121 Z3150 121),(R Z4119 u106 106)⟩⟩,⟨⟨Z139,Z1235,Z2335,Z3560⟩,⟨Z618,(R u14 Z1506 14),(R (R Z2619 u59 59) u179 179),Z3911⟩,⟨Z927,Z1646,(R u120 Z2894 120),Z4049⟩,⟨(R u85 Z1066 85),(R u101 Z1934 101),Z3226,(R (R Z4138 u112 112) u124 124)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z1305,Z2388,Z3647⟩,⟨(R (R u14 Z695 14) u142 142),Z1537,(R u120 Z2674 120),(R Z3995 u106 106)⟩,⟨Z959,(R u101 (R u65 Z1704 65) 101),(R u57 Z2928 57),(R Z4069 u107 107)⟩,⟨(R u85 Z1107 85),(R u101 Z1995 101),(R u120 Z3305 120),Z4158⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1169 85),Z2135,Z3427⟩,⟨(R u65 Z441 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2516 121),Z3800⟩,⟨Z830,Z1584,Z2770,Z4017⟩,⟨Z1002,(R u108 (R u100 Z1852 100) 108),Z3105,Z4094⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1217 120),(R u37 Z2290 37),Z3506⟩,⟨Z532,(R Z1470 u157 157),Z2592,Z3870⟩,⟨Z902,Z1609,Z2824,Z4035⟩,⟨(R u21 Z1044 21),(R u101 Z1896 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R Z4124 u107 107) u112 112)⟩⟩,⟨⟨(R u76 Z175 76),(R u57 Z1248 57),(R u14 Z2342 14),Z3610⟩,⟨(R u14 Z672 14),(R u14 Z1512 14),Z2641,Z3917⟩,⟨Z932,(R Z1655 u92 92),(R u120 Z2905 120),(R Z4055 u107 107)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1959 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4142⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1313 u58 58) u154 154),(R Z2406 u15 15),Z3663⟩,⟨(R u79 Z771 79),(R Z1550 u78 78),(R u120 Z2680 120),(R Z3999 u112 112)⟩,⟨Z969,(R Z1734 u36 36),(R u121 Z2932 121),Z4073⟩,⟨(R u85 Z1111 85),Z2011,Z3319,(R Z4165 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
