import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2755731 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277083) (lf 57349) (lf 57349)) (lf 6509830173) (lf 9298010295745849426076) (lf 123710025162959)) (node (node (lf 756683911430455428) (lf 3293533) (lf 756683911430455428) (lf 756683911430455428)) (lf 15503532199) (lf 745549) (lf 131407143297191)) (node (node (lf 29139004465157) (lf 105564391079976) (lf 29139004465157) (lf 29139004465157)) (lf 12819243183) (lf 5704933395) (lf 1007715)) (node (lf 972861642219094152) (lf 16577257623) (lf 8255168603) (lf 1144052860663316666))) (node (node (node (lf 4630814725) (lf 3162411) (lf 4630814725) (lf 4630814725)) (lf 87046201075363972785569808) (lf 17114325167) (lf 123710025212121)) (node (node (lf 5301739535) (lf 3309935) (lf 5301739535) (lf 5301739535)) (lf 97318121824421) (lf 7315496973) (lf 136904835899561)) (node (node (lf 99516071190661) (lf 136351522422836) (lf 99516071190661) (lf 99516071190661)) (lf 35737416605713) (lf 50583239802900) (lf 2056419)) (node (lf 1286173) (lf 4501284810151336230938) (lf 53332555767837) (lf 1139548161054572732))) (node (node (node (lf 2617319431) (lf 3244349) (lf 2617319431) (lf 2617319431)) (lf 55528357437477) (lf 106115557105825) (lf 59930162520133)) (node (node (lf 2951695242168969035784) (lf 123154966773776) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12483674284) (lf 6375989319) (lf 139104127590573)) (node (node (lf 47830433718279) (lf 1884262) (lf 47830433718279) (lf 47830433718279)) (lf 12953460905) (lf 51682885550102) (lf 16443416757)) (node (lf 86322065875085) (lf 35738221977645) (lf 123709890928845) (lf 1148553160883421374))) (node (node (node (lf 1122313) (lf 3162443) (lf 1122313) (lf 1122313)) (lf 125905692565637) (lf 116561924366468) (lf 9003056068993060733092)) (node (node (lf 10403111059) (lf 136349643374616) (lf 10403111059) (lf 10403111059)) (lf 12684992653) (lf 8781650092566125265038) (lf 131407143362735)) (node (node (lf 144128933447761928) (lf 139652339056726) (lf 144128933447761928) (lf 144128933447761928)) (lf 33538661834789) (lf 123709622509721) (lf 136905708339416)) (node (lf 6375612439) (lf 103916399665309) (lf 6510338139) (lf 3326217)))) (node (node (node (node (lf 1106053) (lf 3326241) (lf 1106053) (lf 1106053)) (lf 4362346513) (lf 4362592303) (lf 140202699579599)) (node (node (lf 24740957921293) (lf 3195235) (lf 24740957921293) (lf 24740957921293)) (lf 127005338427527) (lf 1794253) (lf 9076870068535266164902)) (node (node (lf 83417800140907063963435012) (lf 123156577386536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11745419407) (lf 14430150867) (lf 811059)) (node (lf 3959660571) (lf 135251876954262) (lf 16846151899) (lf 68727731888189))) (node (node (node (lf 11074084997) (lf 3309867) (lf 11074084997) (lf 11074084997)) (lf 106113677893777) (lf 35738356260897) (lf 123709890896033)) (node (node (lf 113809185431687) (lf 3219847) (lf 113809185431687) (lf 113809185431687)) (lf 1044931881915957412) (lf 14832738501) (lf 68726792429645)) (node (node (lf 117108525670533) (lf 116561118134336) (lf 117108525670533) (lf 117108525670533)) (lf 106114751783081) (lf 121510599237781) (lf 1859763)) (node (lf 51131384569883) (lf 16845873339) (lf 68725718556749) (lf 2089087))) (node (node (node (lf 2617434119) (lf 3277119) (lf 2617434119) (lf 2617434119)) (lf 55528894341157) (lf 869299194305052832) (lf 59930162274341)) (node (node (lf 7674638256168252850316) (lf 138548129792016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288702989) (lf 6375989263) (lf 69826438291535)) (node (node (lf 118207768879251) (lf 117661971955796) (lf 118207768879251) (lf 118207768879251)) (lf 1466419) (lf 119311441649815) (lf 2040055)) (node (lf 103914386137229) (lf 68723839311917) (lf 123709890863261) (lf 3195139))) (node (node (node (lf 13745036271621) (lf 3293515) (lf 13745036271621) (lf 13745036271621)) (lf 1026915284316102788) (lf 56630687948871) (lf 61029942616135)) (node (node (lf 1220629) (lf 98966515908636) (lf 1220629) (lf 1220629)) (lf 1433647) (lf 1513262256791076940) (lf 16040960177)) (node (node (lf 17593863929864) (lf 138553498501216) (lf 17593863929864) (lf 17593863929864)) (lf 32988906012708) (lf 136903762026649) (lf 8389615707)) (node (lf 4228046863) (lf 106115557138589) (lf 69825498701903) (lf 3162383)))) (node (node (node (node (lf 1089541) (lf 3260709) (lf 1089541) (lf 1089541)) (lf 53328528777241) (lf 8523341871) (lf 1843297)) (node (node (lf 95118293082253) (lf 3178861) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663461) (lf 5436448837) (lf 57731273498665)) (node (node (lf 99516071190675) (lf 139649252048936) (lf 99516071190675) (lf 99516071190675)) (lf 16040452239) (lf 14430134419) (lf 2056437)) (node (lf 102814874558611) (lf 4094124083) (lf 53332555817045) (lf 68727664771132))) (node (node (node (lf 13221601413) (lf 3244337) (lf 13221601413) (lf 13221601413)) (lf 123705863905425) (lf 35738289143856) (lf 1013431976714698912)) (node (node (lf 26939175854089) (lf 83572547584016) (lf 26939175854089) (lf 26939175854089)) (lf 1044931881915941000) (lf 14832738445) (lf 1639378441399271468)) (node (node (lf 7822122132367603810436) (lf 126456722931776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12953460911) (lf 9002984002601856041108) (lf 16712114405)) (node (lf 51129237020685) (lf 9224227824150620029082) (lf 105181121531399715726917660) (lf 69827176415294))) (node (node (node (lf 10134560903) (lf 3227973) (lf 10134560903) (lf 10134560903)) (lf 99517413531813) (lf 55531042086981) (lf 486445941139210276)) (node (node (lf 1812111379) (lf 98966247473176) (lf 1812111379) (lf 1812111379)) (lf 7315365933) (lf 14966989007) (lf 17114718439)) (node (node (lf 14429642899) (lf 136353669906516) (lf 14429642899) (lf 14429642899)) (lf 1378133375302656018) (lf 9076798002144061571222) (lf 16577781975)) (node (lf 8117414157133615939724) (lf 68723570810909) (lf 139103053717661) (lf 3285391))) (node (node (node (lf 9740061023700435124228) (lf 3244369) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 56628003282983) (lf 127008023109831) (lf 495453140528414790)) (node (node (lf 46731190509587) (lf 117658213859356) (lf 46731190509587) (lf 46731190509587)) (lf 7449485359) (lf 14027448465) (lf 15906709681)) (node (node (lf 119307817394327) (lf 138553766936676) (lf 119307817394327) (lf 119307817394327)) (lf 846776247694688404) (lf 1117012018962530456) (lf 8255135803)) (node (lf 423355958903881742) (lf 139101174472861) (lf 6376087639) (lf 3326223)))) (node (node (node (node (lf 1409392645) (lf 3211559) (lf 1409392645) (lf 1409392645)) (lf 35736342700049) (lf 12953575599) (lf 436900847076114464)) (node (node (lf 918828891648401540) (lf 3162479) (lf 918828891648401540) (lf 918828891648401540)) (lf 468400752277372964) (lf 7315497029) (lf 16712016103)) (node (node (lf 117110136283283) (lf 117659824472116) (lf 117110136283283) (lf 117110136283283)) (lf 26941189333009) (lf 51132995624981) (lf 2056439)) (node (lf 102265051635858) (lf 4228341787) (lf 51133398294557) (lf 139105067180221))) (node (node (node (lf 7231862348606289805445) (lf 3309875) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1008894837687255184) (lf 35738154827808) (lf 194620404039779)) (node (node (lf 44533509398537) (lf 105562780467216) (lf 44533509398537) (lf 44533509398537)) (lf 163831125229612) (lf 5436465223) (lf 16980484301)) (node (node (lf 1677910035) (lf 1736788) (lf 1677910035) (lf 1677910035)) (lf 11879686313) (lf 52232641372183) (lf 16980549845)) (node (lf 3394471143134332141580) (lf 68723839311931) (lf 123709890977949) (lf 1148555360443678942))) (node (node (node (lf 13355835527) (lf 3211591) (lf 13355835527) (lf 13355835527)) (lf 125906229469349) (lf 125908377247941) (lf 130307497435301)) (node (node (lf 5570224147) (lf 117657945423896) (lf 5570224147) (lf 5570224147)) (lf 15906250925) (lf 13893165199) (lf 17114718383)) (node (node (lf 18143619768341) (lf 125358687682646) (lf 18143619768341) (lf 18143619768341)) (lf 1532083) (lf 123709622509781) (lf 1121531563521933528)) (node (lf 4228128795) (lf 95509714816837451367415836) (lf 9298154428528259072156) (lf 3178761))) (node (node (node (lf 92918464454789) (lf 3178845) (lf 92918464454789) (lf 92918464454789)) (lf 11745435815) (lf 117661570228358) (lf 131407277777095)) (node (node (lf 46731190542357) (lf 136349911810076) (lf 46731190542357) (lf 46731190542357)) (lf 7449600047) (lf 15101206673) (lf 130857723297968)) (node (node (lf 119307817394313) (lf 139653412798566) (lf 119307817394313) (lf 119307817394313)) (lf 9002857884217955877012) (lf 6241869907) (lf 16980598971)) (node (lf 1318945) (lf 139100905906333) (lf 8523604055) (lf 3277077))))) (node (node (node (node (node (lf 155653) (lf 3293467) (lf 155653) (lf 155653)) (lf 2214797329) (lf 1564735) (lf 140202833862871)) (node (node (lf 756688309476966532) (lf 3342685) (lf 756688309476966532) (lf 756688309476966532)) (lf 127004935774343) (lf 745551) (lf 9076870068535266394310)) (node (node (lf 46731190509573) (lf 1376296) (lf 46731190509573) (lf 46731190509573)) (lf 11879702671) (lf 6107619411) (lf 1007699)) (node (lf 972865490711134344) (lf 104465551376534) (lf 4501428942933745877018) (lf 2072701))) (node (node (node (lf 2508919334607006007301) (lf 3195179) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 88521223381137) (lf 1144019871287689390) (lf 123710025212065)) (node (node (lf 3154239495) (lf 3342703) (lf 3154239495) (lf 3154239495)) (lf 92919941079177) (lf 14027432133) (lf 16712016041)) (node (node (lf 117108257235077) (lf 138550545711156) (lf 117108257235077) (lf 117108257235077)) (lf 35737416572945) (lf 46734747664404) (lf 2056403)) (node (lf 33537319477275) (lf 12819341499) (lf 68725987057741) (lf 1139548160517701820))) (node (node (node (lf 4764803079) (lf 3277117) (lf 4764803079) (lf 4764803079)) (lf 29139809902597) (lf 869299194305052832) (lf 59930162520101)) (node (node (lf 6493974569610265067656) (lf 125353990062096) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1417261) (lf 7449731143) (lf 130307497500845)) (node (node (lf 5838659603) (lf 2031736) (lf 5838659603) (lf 5838659603)) (lf 11879653521) (lf 122610110882003) (lf 17114800375)) (node (lf 103914654638229) (lf 35738221977629) (lf 139103322218709) (lf 9408965512754617893054))) (node (node (node (lf 13745036271623) (lf 3195211) (lf 13745036271623) (lf 13745036271623)) (lf 125906229436549) (lf 125358017388676) (lf 9003074083391570215076)) (node (node (lf 14161207443) (lf 138548666662936) (lf 14161207443) (lf 14161207443)) (lf 15906349229) (lf 1712209) (lf 1144045712428351662)) (node (node (lf 17593863946260) (lf 125359358771296) (lf 17593863946260) (lf 17593863946260)) (lf 33538661834773) (lf 136903762043033) (lf 136905574121688)) (node (lf 6375858209) (lf 139100906021045) (lf 53332690001999) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (lf 6509830161) (lf 69823350956079) (lf 1008928926708973774)) (node (node (lf 9887797121271134789636) (lf 3228003) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15503515783) (lf 1794255) (lf 9076870067985174806694)) (node (node (lf 83418980732527781374738436) (lf 125355600674856) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452263) (lf 14698586323) (lf 679987)) (node (lf 6107144219) (lf 135252682260630) (lf 14967070875) (lf 68726792364093))) (node (node (node (lf 13221568645) (lf 3326251) (lf 13221568645) (lf 13221568645)) (lf 123705863938193) (lf 35738356162593) (lf 1013431976714764496)) (node (node (lf 113261375774854) (lf 3277179) (lf 113261375774854) (lf 113261375774854)) (lf 8560081976655523119240) (lf 15906480325) (lf 68726792429613)) (node (node (lf 117110136348821) (lf 117660629778496) (lf 117110136348821) (lf 117110136348821)) (lf 97318524493969) (lf 9003002018649834406084) (lf 1728691)) (node (lf 33537319477269) (lf 12819325083) (lf 51132995575837) (lf 69826438225983))) (node (node (node (lf 4764917767) (lf 3350935) (lf 4764917767) (lf 4764917767)) (lf 55528894275589) (lf 106115624206496) (lf 486445941139456068)) (node (node (lf 7674638256168252833928) (lf 139647641436176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315267629) (lf 7449731087) (lf 69826438291503)) (node (node (lf 10268893319) (lf 123159530176596) (lf 10268893319) (lf 10268893319)) (lf 3959857203) (lf 122609976533143) (lf 17114783975)) (node (lf 6936696433977169445004) (lf 68723839311901) (lf 139103322218653) (lf 3227907))) (node (node (node (lf 22541666164741) (lf 3342667) (lf 22541666164741) (lf 22541666164741)) (lf 1026919682631049348) (lf 56630687883271) (lf 61029808365639)) (node (node (lf 15944596496403) (lf 105563585773596) (lf 15944596496403) (lf 15944596496403)) (lf 3288719399) (lf 1513254010252525584) (lf 16040927409)) (node (node (lf 88520954929301) (lf 139653010145376) (lf 88520954929301) (lf 88520954929301)) (lf 32988906012692) (lf 136904298930329) (lf 8389615675)) (node (lf 6375530511) (lf 139101174472885) (lf 6510338127) (lf 3244303)))) (node (node (node (node (lf 1409359877) (lf 3309861) (lf 1409359877) (lf 1409359877)) (lf 35736342732817) (lf 11732696719620923932718) (lf 53332690051153)) (node (node (lf 112710479126669) (lf 3195245) (lf 112710479126669) (lf 112710479126669)) (lf 22542605918217) (lf 6241787981) (lf 66527500754985)) (node (node (lf 117108257235091) (lf 105565196386356) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715618958) (lf 981902380739747986) (lf 2007267)) (node (lf 120407060603027) (lf 4094124059) (lf 68725987057755) (lf 563017030879117372))) (node (node (node (lf 11074183301) (lf 3260721) (lf 11074183301) (lf 11074183301)) (lf 123708011454617) (lf 35738289143840) (lf 1013431976446263456)) (node (node (lf 18143082815497) (lf 85771570872336) (lf 18143082815497) (lf 18143082815497)) (lf 385069) (lf 15906480269) (lf 16980484325)) (node (node (lf 7822230220957885309074) (lf 136352327729216) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11879702673) (lf 9003002017000365523092) (lf 16712114389)) (node (lf 51131384569877) (lf 1548349) (lf 105181121517887267174711324) (lf 69826371108926))) (node (node (node (lf 11208302727) (lf 3260741) (lf 11208302727) (lf 11208302727)) (lf 95119098552453) (lf 55531042021381) (lf 130307766132933)) (node (node (lf 3422724115) (lf 105563317338136) (lf 3422724115) (lf 3422724115)) (lf 3984766962290204639244) (lf 16040730831) (lf 16040911055)) (node (node (lf 14429642887) (lf 138552693194836) (lf 14429642887) (lf 14429642887)) (lf 1482931) (lf 9076770979996205891734) (lf 2023655)) (node (lf 8117414155484147122316) (lf 68723570745373) (lf 139103053652125) (lf 3293443))) (node (node (node (lf 84122371432583) (lf 3293521) (lf 84122371432583) (lf 84122371432583)) (lf 56627600613383) (lf 118211393151111) (lf 495453140528414758)) (node (node (lf 46732801122323) (lf 123155772080156) (lf 46732801122323) (lf 46732801122323)) (lf 4228243495) (lf 15101206733) (lf 15906513073)) (node (node (lf 119307280507017) (lf 139653278580836) (lf 119307280507017) (lf 119307280507017)) (lf 1098981675319574692) (lf 1117015867454570648) (lf 13946306041455445753914)) (node (lf 423372451980984342) (lf 103915996946589) (lf 8523604059) (lf 3178773)))) (node (node (node (node (lf 4630618117) (lf 3227943) (lf 4630618117) (lf 4630618117)) (lf 53328528744465) (lf 17114341567) (lf 53332622934048)) (node (node (lf 918828892453732493) (lf 3211631) (lf 918828892453732493) (lf 918828892453732493)) (lf 468396903785332744) (lf 5167947789) (lf 15638257833)) (node (node (lf 86321931657349) (lf 123157382692916) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622097) (lf 46734814781461) (lf 2023651)) (node (lf 119857237680274) (lf 8254906427) (lf 68725718605853) (lf 139104127525053))) (node (node (node (lf 1105927) (lf 3326259) (lf 1105927) (lf 1105927)) (lf 1008911880453062800) (lf 106115691421873) (lf 15504023779)) (node (node (lf 2951623176328392572936) (lf 1179664) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1433773) (lf 6376005711) (lf 16980484269)) (node (node (lf 47830433718291) (lf 1753174) (lf 47830433718291) (lf 47830433718291)) (lf 106114751766673) (lf 51682885648454) (lf 16980549813)) (node (lf 3394471143134332092428) (lf 33539064504349) (lf 139103053766869) (lf 1148555360443678910))) (node (node (node (lf 11208417415) (lf 3227975) (lf 11208417415) (lf 11208417415)) (lf 125905424130181) (lf 125907840311429) (lf 9003074085041039229124)) (node (node (lf 3025491222364862709779) (lf 123155503644696) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12684992677) (lf 16040845519) (lf 16040714415)) (node (node (lf 13745439023113) (lf 126458199326806) (lf 13745439023113) (lf 13745439023113)) (lf 1466515) (lf 136903762043093) (lf 136905708437736)) (node (lf 6375612443) (lf 106115557187765) (lf 1826911) (lf 3211529))) (node (node (node (lf 92919001325701) (lf 3195229) (lf 92919001325701) (lf 92919001325701)) (lf 96218610196615) (lf 126457663250566) (lf 131407277777063)) (node (node (lf 29138736029701) (lf 138548935098396) (lf 29138736029701) (lf 29138736029701)) (lf 7449468943) (lf 1008921229322190992) (lf 130857723101360)) (node (node (lf 720660063086346376) (lf 138555109113976) (lf 720660063086346376) (lf 720660063086346376)) (lf 1098981675319459988) (lf 8255152219) (lf 17114816731)) (node (lf 2214830105) (lf 7084401006900703232156) (lf 8523604047) (lf 3293461))))) (node (node (node (node (node (lf 155655) (lf 3326235) (lf 155655) (lf 155655)) (lf 4362346521) (lf 4362592315) (lf 140202833862863)) (node (node (lf 756688309946753158) (lf 3318163) (lf 756688309946753158) (lf 756688309946753158)) (lf 11745419399) (lf 181425459019852) (lf 9076870068535266394278)) (node (node (lf 46732801187861) (lf 116559507521576) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 5839151123) (lf 1007667)) (node (lf 972865490711117960) (lf 135252682358950) (lf 14967087323) (lf 68727732019293))) (node (node (node (lf 9463472261) (lf 3244331) (lf 9463472261) (lf 9463472261)) (lf 106113677893785) (lf 1581121) (lf 123710025179297)) (node (node (lf 9961593105863934074886) (lf 3252619) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 128104447402149) (lf 14832771277) (lf 1117020816129425576)) (node (node (lf 117110136316053) (lf 139650057355316) (lf 117110136316053) (lf 117110136316053)) (lf 11215841098488869093392) (lf 50583239688212) (lf 2056371)) (node (lf 33537051025429) (lf 12685107379) (lf 53332555702301) (lf 9335178535360133824700))) (node (node (node (lf 1543626759) (lf 3326269) (lf 1543626759) (lf 1543626759)) (lf 55528894308389) (lf 106115624304816) (lf 55531981545509)) (node (node (lf 7674566190327676371080) (lf 126453501706256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288703013) (lf 5302181903) (lf 1135037413527748780)) (node (node (lf 5838659591) (lf 2064508) (lf 5838659591) (lf 5838659591)) (lf 12953460881) (lf 122610110881991) (lf 16712130791)) (node (lf 121506840682645) (lf 68723839311925) (lf 123709890928797) (lf 3162371))) (node (node (node (lf 22541129293831) (lf 3244363) (lf 22541129293831) (lf 22541129293831)) (lf 810742502202318980) (lf 125358554259588) (lf 9003074085041038983332)) (node (node (lf 12013756563) (lf 139648178307096) (lf 12013756563) (lf 12013756563)) (lf 15906218125) (lf 53331750412305) (lf 16040960233)) (node (node (lf 13745371906056) (lf 126458870415456) (lf 13745371906056) (lf 13745371906056)) (lf 29140480991253) (lf 136904298930389) (lf 2056315)) (node (lf 1812127759) (lf 139100906021021) (lf 69825498701911) (lf 3260685)))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (lf 6510092321) (lf 8523358271) (lf 1144037465621479630)) (node (node (lf 86321394720901) (lf 3309923) (lf 86321394720901) (lf 86321394720901)) (lf 1035923583082487942) (lf 14631420108) (lf 1908841)) (node (node (lf 83418980840616371454885892) (lf 126455112319016) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819226767) (lf 14295916691) (lf 67076786634802)) (node (lf 6107389979) (lf 1107989973884518550) (lf 9224371956933029675162) (lf 68727664902236))) (node (node (node (lf 10000375941) (lf 3178801) (lf 10000375941) (lf 10000375941)) (lf 123708011454621) (lf 35738221944865) (lf 8302034753247350751392)) (node (node (lf 1187857) (lf 3309947) (lf 1187857) (lf 1187857)) (lf 1044928033423917192) (lf 13758931085) (lf 1639378441399468108)) (node (node (lf 117110136283269) (lf 123158187999296) (lf 117110136283269) (lf 117110136283269)) (lf 11879702697) (lf 8117540287063797563540) (lf 9224480056518695862450)) (node (lf 51129505521685) (lf 16845889723) (lf 68725718556701) (lf 69827176546398))) (node (node (node (lf 4765048839) (lf 3178821) (lf 4765048839) (lf 4765048839)) (lf 10773348923201055662084) (lf 106115489988768) (lf 486445941139456036)) (node (node (lf 1204243) (lf 85772107743256) (lf 1204243) (lf 1204243)) (lf 4094009381) (lf 4058707078566841466894) (lf 1648378493358686254)) (node (node (lf 118207768879239) (lf 125358553464916) (lf 118207768879239) (lf 118207768879239)) (lf 3557187603) (lf 9076798002144061571270) (lf 17114783959)) (node (lf 8117288054694580748428) (lf 33538661785629) (lf 139103053717709) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 3178833) (lf 22541666230281) (lf 22541666230281)) (lf 1368103) (lf 1468220762757849094) (lf 56631493189671)) (node (node (lf 29138736029715) (lf 1277980) (lf 29138736029715) (lf 29138736029715)) (lf 4228259887) (lf 15101206735) (lf 16040730801)) (node (node (lf 119307280507029) (lf 126459138850916) (lf 119307280507029) (lf 119307280507029)) (lf 29140413874196) (lf 1117015867454570708) (lf 8523833435)) (node (lf 6375858199) (lf 106115557073053) (lf 8523620447) (lf 3260687)))) (node (node (node (node (lf 2483101701) (lf 3326245) (lf 2483101701) (lf 2483101701)) (lf 53328528777233) (lf 12953575611) (lf 53332690051105)) (node (node (lf 112710479093893) (lf 3309933) (lf 112710479093893) (lf 112710479093893)) (lf 26940786663433) (lf 7315529805) (lf 66527500738601)) (node (node (lf 99516339626131) (lf 1474612) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 1744981) (lf 2007251)) (node (lf 120409073885339) (lf 8254890043) (lf 53332555816989) (lf 68726725247036))) (node (node (node (lf 13221666949) (lf 3162419) (lf 13221666949) (lf 13221666949)) (lf 123708011454609) (lf 292768064666468384) (lf 1013430876934635680)) (node (node (lf 44533509398541) (lf 92368640737296) (lf 44533509398541) (lf 44533509398541)) (lf 483373) (lf 8707854109071898083468) (lf 15906676941)) (node (node (lf 7822230220957885309060) (lf 138551351017536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106114751766697) (lf 9003002018649834291348) (lf 16712114357)) (node (lf 2213753419977885646860) (lf 35738222026805) (lf 123709890978005) (lf 140204578693311))) (node (node (node (lf 13355786375) (lf 3293509) (lf 13355786375) (lf 13355786375)) (lf 125905692598437) (lf 1459212463857246212) (lf 130307766132901)) (node (node (lf 5570207763) (lf 1245208) (lf 5570207763) (lf 5570207763)) (lf 11879686309) (lf 14966972615) (lf 16040911023)) (node (node (lf 963853893275631750) (lf 139652204838996) (lf 963853893275631750) (lf 963853893275631750)) (lf 12550840499) (lf 9076798002144061472918) (lf 2023639)) (node (lf 8117414157133615890572) (lf 95507501207548606221221916) (lf 9298167940976811344076) (lf 3326211))) (node (node (node (lf 92919001325703) (lf 3342673) (lf 92919001325703) (lf 92919001325703)) (lf 1324083581899038726) (lf 127007486173319) (lf 468430992672604198)) (node (node (lf 15944596496389) (lf 125354795368476) (lf 15944596496389) (lf 15944596496389)) (lf 3154436111) (lf 123709085556881) (lf 15638077617)) (node (node (lf 88520954912905) (lf 136354877866086) (lf 88520954912905) (lf 88520954912905)) (lf 1098981675319574676) (lf 1117015867454554264) (lf 17114833147)) (node (lf 423372451980984334) (lf 139100905971885) (lf 69825364418639) (lf 3195157)))) (node (node (node (node (lf 2483200005) (lf 3309863) (lf 2483200005) (lf 2483200005)) (lf 53330676293657) (lf 140200686117039) (lf 53332622835744)) (node (node (lf 918828892453707908) (lf 3244399) (lf 918828892453707908) (lf 918828892453707908)) (lf 468400752277372936) (lf 7315628109) (lf 16712016101)) (node (node (lf 99516339658901) (lf 125356405981236) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605737) (lf 51132995510293) (lf 2023635)) (node (lf 119859250954395) (lf 3959840795) (lf 53332555767885) (lf 1139548161054703836))) (node (node (node (lf 1006706695) (lf 3178813) (lf 1006706695) (lf 1006706695)) (lf 1351717) (lf 106115691421857) (lf 15436906723)) (node (node (lf 2951695233922430500872) (lf 116557896908816) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1532077) (lf 7449747535) (lf 15906480301)) (node (node (lf 1677910023) (lf 1835104) (lf 1677910023) (lf 1677910023)) (lf 12953460909) (lf 51682885648406) (lf 16443547861)) (node (lf 88521223397525) (lf 68723570860085) (lf 121510733455517) (lf 1148555360443547838))) (node (node (node (lf 13355901063) (lf 3293511) (lf 13355901063) (lf 13355901063)) (lf 99517413499013) (lf 125908377182341) (lf 9003074085041039229092)) (node (node (lf 10134659219) (lf 125354526933016) (lf 10134659219) (lf 10134659219)) (lf 11611185293) (lf 14966972559) (lf 140203773452495)) (node (node (lf 18143619751945) (lf 136353804124246) (lf 18143619751945) (lf 18143619751945)) (lf 12550824083) (lf 119311441764505) (lf 136905708437720)) (node (lf 2214780943) (lf 106115557187741) (lf 53332690034775) (lf 3227913))) (node (node (node (lf 92919001391241) (lf 3244381) (lf 92919001391241) (lf 92919001391241)) (lf 127005338443943) (lf 126458200121478) (lf 128108608413863)) (node (node (lf 46730922074117) (lf 139648446742556) (lf 46730922074117) (lf 46730922074117)) (lf 4058562945784431820814) (lf 5839167571) (lf 130857454665904)) (node (node (lf 7969714099905612644488) (lf 139654620758136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819259543) (lf 6241869851) (lf 17114816699)) (node (lf 2214830097) (lf 9298023808194401697964) (lf 123710025195735) (lf 3326229))))) (node (node (node (node (node (lf 141838207991812) (lf 3244321) (lf 141838207991812) (lf 141838207991812)) (lf 6509830169) (lf 69823350956091) (lf 140202699612375)) (node (node (lf 756688309946753156) (lf 3162467) (lf 756688309946753156) (lf 756688309946753156)) (lf 15503581351) (lf 1695949) (lf 9076843046387410583718)) (node (node (lf 46732801122309) (lf 117659019165736) (lf 46732801122309) (lf 46732801122309)) (lf 12819226791) (lf 12470404365078758055954) (lf 811091)) (node (lf 1946378259) (lf 135252682358934) (lf 14832853147) (lf 68727732019261))) (node (node (node (lf 10000343173) (lf 3260715) (lf 10000343173) (lf 10000343173)) (lf 123705863938201) (lf 35738356260913) (lf 123709890961569)) (node (node (lf 96216999387271) (lf 3187075) (lf 96216999387271) (lf 96216999387271)) (lf 792726454291169416) (lf 15906513101) (lf 1941613)) (node (node (lf 99516339626117) (lf 1572928) (lf 99516339626117) (lf 99516339626117)) (lf 11215908654132681342992) (lf 119311307530437) (lf 1859795)) (node (lf 51129237069845) (lf 12685107355) (lf 68725987057693) (lf 1139544861982818492))) (node (node (node (lf 4764852231) (lf 3244351) (lf 4764852231) (lf 4764852231)) (lf 55528088969221) (lf 106115624304800) (lf 59930430971973)) (node (node (lf 7674638247921714299016) (lf 136349106503696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094042157) (lf 7449862223) (lf 1957999)) (node (node (lf 10268893331) (lf 2080894) (lf 10268893331) (lf 10268893331)) (lf 7084346957107568115856) (lf 122610110881943) (lf 16712130775)) (node (lf 103914654638221) (lf 35738221912093) (lf 139103322218701) (lf 3187075))) (node (node (node (lf 22541666164743) (lf 3260747) (lf 22541666164743) (lf 22541666164743)) (lf 1026919682631073957) (lf 1630279) (lf 1892455)) (node (node (lf 7748434236364146507923) (lf 92369446043676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707709976289488437388) (lf 53331750395921) (lf 16040960209)) (node (node (lf 17593863946248) (lf 136354475212896) (lf 17593863946248) (lf 17593863946248)) (lf 33538661720085) (lf 123709622493337) (lf 8523849851)) (node (lf 4228079639) (lf 106115557138605) (lf 6510338135) (lf 3326221)))) (node (node (node (node (lf 9798992004) (lf 3227941) (lf 9798992004) (lf 9798992004)) (lf 35736342732825) (lf 8523341883) (lf 1144036915530088654)) (node (node (lf 95117487743109) (lf 3342691) (lf 95117487743109) (lf 95117487743109)) (lf 1384489) (lf 1679437) (lf 66527500755045)) (node (node (lf 86321931657363) (lf 138549740404776) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 14698602707) (lf 2023669)) (node (lf 10404369013426366930962) (lf 4228358203) (lf 1810525) (lf 68727664902204))) (node (node (node (lf 11074117765) (lf 3211569) (lf 11074117765) (lf 11074117765)) (lf 106113677861009) (lf 292768064666468384) (lf 1013431976714764448)) (node (node (lf 9346855575561) (lf 3342715) (lf 9346855575561) (lf 9346855575561)) (lf 1044931881915957384) (lf 15906611405) (lf 1639370194458083372)) (node (node (lf 6641530511650192507012) (lf 125357211287616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751783057) (lf 9003002018649834406036) (lf 16980582645)) (node (lf 51131384602653) (lf 12550824091) (lf 68725718491165) (lf 69827176546366))) (node (node (node (lf 9597689991) (lf 3195205) (lf 9597689991) (lf 9597689991)) (lf 10773348927599370608644) (lf 1613893) (lf 468429893160960036)) (node (node (lf 1543675923) (lf 92369177608216) (lf 1543675923) (lf 1543675923)) (lf 7315234853) (lf 14027448519) (lf 1648386740299874350)) (node (node (lf 14429659287) (lf 126458065109076) (lf 14429659287) (lf 14429659287)) (lf 3959840787) (lf 8191327264458147414166) (lf 2089207)) (node (lf 8117414157133615939732) (lf 68723570810925) (lf 121510330736797) (lf 3260675))) (node (node (node (lf 9739988966106397196292) (lf 3211601) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 25841275035655) (lf 1468229558850871302) (lf 61029808136231)) (node (node (lf 46730922074131) (lf 116558702215196) (lf 46730922074131) (lf 46730922074131)) (lf 3288719375) (lf 123709085573265) (lf 15906709713)) (node (node (lf 88520954929289) (lf 136354743648356) (lf 88520954929289) (lf 88520954929289)) (lf 32988905898004) (lf 1008925627905638552) (lf 8523833403)) (node (lf 279240770828025870) (lf 139101174472877) (lf 69825364451415) (lf 3293455)))) (node (node (node (node (lf 4630585349) (lf 3162407) (lf 4630585349) (lf 4630585349)) (lf 53330676293661) (lf 140200686117051) (lf 53332622934096)) (node (node (lf 112711552966797) (lf 3342701) (lf 112711552966797) (lf 112711552966797)) (lf 26940786647049) (lf 6241755205) (lf 15638257893)) (node (node (lf 117108525670547) (lf 116560312827956) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622121) (lf 51132995625029) (lf 2007219)) (node (lf 120409073868947) (lf 4228341811) (lf 68725718605909) (lf 139105067180253))) (node (node (node (lf 13221798021) (lf 3227955) (lf 13221798021) (lf 13221798021)) (lf 864779649611399312) (lf 35738289045536) (lf 6913040483)) (node (node (lf 26940249612297) (lf 98965710602256) (lf 26940249612297) (lf 26940249612297)) (lf 483375) (lf 1695823) (lf 15906676909)) (node (node (lf 1237015) (lf 139650862661696) (lf 1237015) (lf 1237015)) (lf 97318390276241) (lf 1761367) (lf 16980549861)) (node (lf 3394471143134332141588) (lf 35738222026781) (lf 139103322218715) (lf 140203773386943))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (lf 99517145063557) (lf 1459221259950268420) (lf 128108474179749)) (node (node (lf 3422740499) (lf 116558433779736) (lf 3422740499) (lf 3422740499)) (lf 12685025453) (lf 16040714439) (lf 17114718415)) (node (node (lf 1253401) (lf 123159664394326) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 9076798001593970114710) (lf 2039929)) (node (lf 2214813719) (lf 95509714830349899919622172) (lf 8265136760400524181660) (lf 3350935))) (node (node (node (lf 84122371432581) (lf 3162451) (lf 84122371432581) (lf 84122371432581)) (lf 1324114368627269638) (lf 127008023044231) (lf 495453140528185382)) (node (node (lf 29139004497941) (lf 126454307012636) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 14027432081) (lf 130857723298000)) (node (node (lf 119307817394325) (lf 138553901154406) (lf 119307817394325) (lf 119307817394325)) (lf 1098977826827436180) (lf 6376104027) (lf 16980599003)) (node (lf 423372451980951566) (lf 139100905971869) (lf 6376054863) (lf 3227925)))) (node (node (node (node (lf 4630683653) (lf 3326247) (lf 4630683653) (lf 4630683653)) (lf 53330676293649) (lf 17114325179) (lf 53332488618016)) (node (node (lf 3154255887) (lf 3285391) (lf 3154255887) (lf 3154255887)) (lf 468400752277356552) (lf 6241755149) (lf 15638241449)) (node (node (lf 117108525703317) (lf 126455917625396) (lf 117108525703317) (lf 117108525703317)) (lf 26941055115281) (lf 50583239802948) (lf 2023603)) (node (lf 119859250946194) (lf 8254873627) (lf 68725987057749) (lf 1139548161054703804))) (node (node (node (lf 1543577607) (lf 3195197) (lf 1543577607) (lf 1543577607)) (lf 29140078370853) (lf 106115691323553) (lf 1876069)) (node (node (lf 2951695242168969052172) (lf 117657408552976) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1532079) (lf 5436465167) (lf 139104127590605)) (node (node (lf 5838675991) (lf 1867876) (lf 5838675991) (lf 5838675991)) (lf 11879686289) (lf 47834259308566) (lf 16443547829)) (node (lf 103914654638235) (lf 68723570860061) (lf 139103053766813) (lf 1148555359906676926))) (node (node (node (lf 13356032135) (lf 3342663) (lf 13356032135) (lf 13356032135)) (lf 125906229502117) (lf 125358554316997) (lf 8707908163813707907236)) (node (node (lf 14161191059) (lf 126454038577176) (lf 14161191059) (lf 14161191059)) (lf 15906218149) (lf 16040714383) (lf 140203773452463)) (node (node (lf 144128933447761928) (lf 138552827412566) (lf 144128933447761928) (lf 144128933447761928)) (lf 1482805) (lf 136904298930391) (lf 1121531563521933528)) (node (lf 4228128791) (lf 139101174472891) (lf 69825498701915) (lf 3293449))) (node (node (node (lf 684626317392527492) (lf 3277149) (lf 684626317392527492) (lf 684626317392527492)) (lf 11342766215) (lf 647245) (lf 127008828350631)) (node (node (lf 46732801155093) (lf 98967321215016) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 6107603027) (lf 129757943038128)) (node (node (lf 972865490711134356) (lf 139654889193596) (lf 972865490711134356) (lf 972865490711134356)) (lf 12819161239) (lf 6376087635) (lf 16846119099)) (node (lf 4362346525) (lf 9298023808194401632412) (lf 140202833862875) (lf 3244315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x260623485e30a75 0xe0e1c1871f0715 0xdea1c5c0ff02c5 0xfcc1b8c3710e2e) (w 0xe1a12ec12704ba 0x95c1b8498386a6 0x1d9c3d84985824e 0x262627e853c930f)) (q (w 0x262e16d82dd0395 0x26363c687030a3d 0x105e20b841d0581 0x2624c7c7030f61) (w 0x1c443d14991895a 0x179c2a047a38f4e 0x264e07f836a8f4f 0xe324cac3e906e9))) (q (q (w 0xb0421087bb0616 0x265e3d183e507f2 0x197e32f87130cc9 0x199638f87290d09) (w 0x123404e80a9018d 0x1c7439187b8813b 0x1acc01a84629333 0x1ddc3ce852b0a5e)) (q (w 0x67a4cdc50b0e72 0x26760e681d5074e 0x14b24cfc70b0a79 0x14ba296c5350e2a) (w 0x1ce43ce85358e46 0x268e3ba879c9343 0x13f429049a58e72 0x444090800e934f)))) (q (q (q (w 0x26ae3b387909353 0x153e2a7871d0aa9 0x1e9a2aac0f706d5 0x1cbc4d147a7827e) (w 0x248c359891c9347 0x254c359894c935b 0x26c631b8670935f 0x250c4d9c5691271)) (q (w 0x24f24dbc8d5136b 0x23544dcc9430ad6 0x26f63ba87a09377 0x251a4dfc1250a5d) (w 0x1d824e0c75d0e86 0x218a3b1c7630e1e 0x1cec4de49c39152 0x1d624e3c3eb138b))) (q (q (w 0xfd43d049c98e66 0x159c49c49cb8eea 0x158449d49cd927a 0x1cbc3ae49cf927a) (w 0x274e38187ac93a3 0x1dd43cf49d58a76 0x26fe3a089be93af 0x258a3e8c7d10fd9)) (q (w 0x49447747ed8d1e 0x1c7c1ba49d991d2 0x277619a82c093b7 0x7424efc3410899) (w 0x49448a49e1812e 0x1d7a4f2c93913c7 0x4944a849e78e92 0x1acc3d149e99242))))) (q (q (q (q (w 0x1c5c392879e93d7 0x1cbc39c895093db 0x1cec39c891693df 0x20a4442886893e3) (w 0x1d724f9c2b9090a 0x250c49d89f58e8e 0x27e63a4875c93ef 0x250c4fdc7351229)) (q (w 0x27fe1ab837493fb 0x132c4ea4a018232 0xd0422244cb898a 0x280e128837093ab) (w 0x1e82502c6d90df1 0x1e82503c73b07d6 0x1f5c4154a098766 0x1c542a9482b8572))) (q (q (w 0x14242974a0b8ebe 0x283e3a78386941b 0x9fc1c14a118836 0x2856384864e9427) (w 0x285e1fb873b0f41 0x108450cc6bb0581 0x1de41604a1b883e 0x287e2018436943b)) (q (w 0x276408e811f122d 0x174439c852e93b3 0x288e1a983749443 0x1e8a512c2d50581) (w 0x28a62e98a278d72 0x28ae4a185631275 0x1a22516c775142d 0xfdc1ba4a2f8ea6)))) (q (q (q (w 0x28ce13c83829463 0x244a51ac41f0581 0x24a251bc91b0466 0x24b251cc94b0466) (w 0x1e8a51dc227044a 0x13f42914a3d8d4e 0x2906113817c947f 0xe22521c76d0f61)) (q (w 0x1632522c71d0e56 0x171c3154a478eee 0x1d3c1c44a4989e6 0x293638585229497) (w 0x1d72414c8290571 0x172c50b4a4f8e86 0x294e26b86e294a3 0x265c52ac7170f39))) (q (q (w 0x295e1a0844a932f 0x6ea52cc98f0a79 0x1d541c441bb8b4e 0xd4c39d8a3094b7) (w 0x52c0a3800e9463 0x8941f8844c94bb 0x169c1e8879094bf 0x298e2c7879094c3)) (q (w 0x3a532c45d0a61 0x29a608d8a67821e 0x1cb2535c11b0309 0x1c2c1b5477f8efe) (w 0x29be06e800e94db 0x226a538c20d0c35 0x1b344e1c4851386 0x29d6206843694e7)))))) (q (q (q (q (q (w 0x1dd43dc4a77841a 0x29ee45287ca94f3 0xb0253ec007104a 0x163c2994a7f87ea) (w 0x29fe1f18a7e9503 0x12140038a7b10c9 0x2a0e452886494f7 0xdda542c7010c99)) (q (w 0x179429d4a8786a6 0xb02545c4fd1513 0x193a546c3e507f2 0x17b430e4a8f848a) (w 0x1f563eb87d49523 0x192a3ebc35701cd 0x3a549c51f0e0e 0x1cb254ac127022a))) (q (q (w 0x113c32d4a9786b2 0x4544ff4a998a3e 0x2a6e122829893ff 0x28c254ec3590581) (w 0x1ddc3964a9f824e 0x2a8e08285209543 0x1cd43ad4aa58b42 0x2aa61e28790954f)) (q (w 0x10542234aab8ece 0x1ee42a28762955b 0x1d6a557c75b0e22 0x87430d4ab18e5e) (w 0x2ad635a865a9567 0x7e455bc3b30891 0x133c35e848c9573 0x1bda55dc6fd0df2)))) (q (q (q (w 0x15ba55ec6fd05b2 0x1d8c38887b90a8a 0x18443a285150eb6 0x1d6a2a2c6810cfa) (w 0x2afe55789490e66 0x2b06399855b0eb1 0x2b0e37b8abd0d89 0x1d6c3b187330add)) (q (w 0x18443a28537158b 0x1df41604ac78cfa 0x15145638abe9593 0x1516340867d0e8a) (w 0x1bf255fc3c50871 0x4dc0b34ac7899e 0x1d6c39989389597 0x2b3e33e8745159b))) (q (q (w 0x187a568c0f911d1 0x1a9c3c64ad389c6 0x1c0c2904ad58cba 0x1f343e5800695af) (w 0x25cc3988ad48f97 0x14823e6c23d048a 0x2b6607f8ad58e16 0xdb256dc7310cb5)) (q (w 0x1f3607f8ad90f9a 0x1f3256cc7310eb5 0x19fc33e891115ae 0x3fc2a282810b3e) (w 0x1d8a2a2cacf11aa 0x145433e86110ade 0x8a4226467f959e 0xbfc22247cd868a))))) (q (q (q (q (w 0x8a44764ad7860e 0x1be422684a709f6 0xb0256ec6110dfa 0x105456e8adf867a) (w 0x1c5c2a48ad7070e 0x1d14493875b0ec6 0xf141d986810cfa 0x167c3b3879107a2)) (q (w 0x19fc2388acf0a8a 0x19fe56a836c8a8b 0x1be437e84a70d89 0x2b562f6861a959f) (w 0x151456ec9fb0eb5 0x59a2a2c67d0e8a 0x143c3bf4ae180da 0x2b8e41588a28eff))) (q (q (w 0x1e32572c13702c5 0x2a741c34ae78932 0xd4c1b94ae9850e 0x2bb607f891495d7) (w 0x1eba577c27d0581 0x29f415c4af18806 0x2bce12f8aea94fb 0xf1407f870506d5)) (q (w 0x209415c4aa99552 0x1484381878c904b 0x2bde380864a95eb 0xb02432c8650909) (w 0xf841604af987b6 0x2bee47583e187e6 0x147c57ec7030f21 0x2c06359865c95ff)))) (q (q (q (w 0x23b2581ca4d06d9 0xcc1ba4b0581f2 0x2c2616d8374960f 0x2b42585c0ff06d9) (w 0x2441734ad181fe 0x2c3e360865c961b 0x1cbc33e87450eb5 0x87410888ea9623)) (q (w 0x2c5638287b09627 0x1f163e387c5000d 0x25123e3c0ff02d1 0x269a2a2c5451622) (w 0x4fc0b14b118b42 0x2c662d0861a962f 0x2c5a58dc2110c35 0x106c3dd4b1d840e))) (q (q (w 0x2c8609b8540963f 0x186a591c0f90a41 0x3a40b14b258bb6 0x2ca63ba87ba964f) (w 0x2b8a595c1f9162d 0x1ec417c86cd080e 0x11743304ae38f5a 0x2cbe2f2861a965b)) (q (w 0x11e2598c0fb02d1 0x2440644b3380be 0x2cde3828790966b 0x1d9c5304b3986d6) (w 0x2cf61a483869677 0x14b259fc33f0191 0x9141b74b4188ba 0x2d162f689869687))))))) (q (q (q (q (q (q (w 0xdac5a3c0e90a65 0x241c2f289109693 0x14341ad872c9697 0x2c460828b10969b) (w 0x254c4af8a8b12fd 0x1354388872f0f72 0x1d843ad856308f2 0x19f402f84670e8a)) (q (w 0x2722545c5450d02 0x158c3af4b4f8ad2 0x1d145a78a8a96a3 0x14ba545c5450cfa) (w 0x4141b54b538ba2 0x2d5e100861a96ab 0x15425acc1f90c35 0x179c5384b5b8a12))) (q (q (w 0x2d7e18480c296bb 0x10e25b0c3a707f9 0xf444754b638646 0x2d9e2f68a7096cb) (w 0xf9c57c4b698b3e 0x2dae16d83fe95f3 0x2b0a5b6c5e70c35 0x158c23c8487099e)) (q (w 0x1d143ad87610e62 0x1514340867d00be 0x11e22a2ca8b0f06 0x1c443dc876189aa) (w 0x18c2545c75b155e 0x2a2a557c58f03f2 0x1a0433e805f0e8a 0x113c296467d928e)))) (q (q (q (w 0x2dbe28485309517 0x2dc61e5820f0871 0x17e45b9c40d0f61 0x2dde2d6879096eb) (w 0xdb45bcc7090c99 0x2df62d689a696f7 0x129c37c4b7f820a 0xc240554b818dfa)) (q (w 0x1e7c32a83729707 0x1d8c3ae87190e3e 0x1a743ad46558e6a 0x27d62af89f4970b) (w 0x1e7c39282d506e5 0xcc42254b8785b2 0x2e2e2d685209713 0x2e360c4818b13e5))) (q (q (w 0x2e3e39985650eb9 0x2e463a286990eb5 0x2e4e15d82bd0845 0x2e56005800902a9) (w 0x15325cbc7170709 0xf741604b998c02 0x2e6e225844705ae 0xd4c583cb0715d5)) (q (w 0x143c2fe854c973b 0x5442888552973f 0x17244f04ba18eaa 0x2e8e0a8800e93c3) (w 0x2e9622682d506e1 0x2e9e37d867b0dfd 0x1d5420d86030f79 0x155c31285529753))))) (q (q (q (q (w 0x2eb603688ba9757 0xf761ee83ed0581 0x213a5d7c33d0899 0x2ec6437884f9152) (w 0xdca5bbc76716ed 0x2ece15e835504d2 0x2ed602e805f0711 0x2bac06e8033001d)) (q (w 0x27ca5dbc35306ea 0x1d8a5dcc6c90d96 0x14c0c14bbb8d32 0x6140148376977b) (w 0x10641ee4bbf8242 0x2ab25e0c44b089a 0xcf419882c107ba 0xcc457c4aad9782))) (q (q (w 0x2ebe1f38bae9787 0x18ca5e2c4ed0c65 0xa325e3c4ed0c02 0xe141c382ff0296) (w 0x1b1c233868a9793 0x2f3620189869797 0x106c3dd867b0709 0x9b409b83888cf7)) (q (w 0x60c013817e979f 0x1d7e398875e97a3 0xddc1ba83a316d5 0x2f4e2b58bba96d7) (w 0xdd25eac2ff0895 0x3a43d08bd78e4a 0x2f6628f85230b1e 0x113420a841915bd)))) (q (q (q (w 0xa1c1c24adf888e 0x2f7620a82c097b7 0x2f7e3a7841b0709 0x2d6a5f0c6270aa1) (w 0xa41b84be38ab2 0x1b1c3414be5804e 0x2fa6349894097cf 0x60a5f5c6b30f3d)) (q (w 0x17e44c34bed8ac2 0x28961808a2497df 0x11341ba837b06aa 0x2fc6092853086f7) (w 0x1eea5f9c5f91311 0x2fd63a5868b0e42 0xdca5fbc4171711 0x1ee25fcc7130e52))) (q (q (w 0xc143dd4bfb8da2 0x1a5fec4170896 0xc3c37d47d58faa 0xe125ffc3310896) (w 0x2c7a5eac41917aa 0xe2258fc7110e1e 0x106457c4c018516 0x108a601c44d0896)) (q (w 0x108451a4c058746 0x301e15f83fe946b 0x302639f826306ed 0x1eec605c30b0709) (w 0x30363a787750842 0xd4c4c183070711 0x1c643bc82c1181f 0x304e35386fa9823)))))) (q (q (q (q (q (w 0x2f6a60ac6370ce5 0x1d4c4c14bdb8ea6 0x260c6078c04982f 0x2c2658483769833) (w 0x306e13684030705 0xe1260ec3cb16ed 0xbfc1c14c1f8806 0x308e51a89829843)) (q (w 0x2dd2612c6370ce9 0x30641ba4c278ece 0x1d3c6114c2986a6 0x106c3a789829847) (w 0xd4c6068a7e9857 0x30be56487ba985b 0xe12618c73513f1 0x170c2974c3380b6))) (q (q (w 0xb0420c8b88986b 0xb025c4c3ef07be 0x2f9a61bc3ef07be 0x4145c54be788ce) (w 0xaec15f84009873 0x30dc1828b288803 0x30f639287ba9877 0x112a61fc63b0d05)) (q (w 0x14c2610c4191842 0x48c0c28c418056 0x1eba621c71d0e1e 0x1b645644c458ece) (w 0x23b2623c7c10f7a 0x2142624c9450796 0x2a0e22b84851506 0x2f0e6018bc315bd)))) (q (q (q (w 0x1e74601c7210cc5 0xfac1bd84469897 0x1efc38c87c086f7 0xbc16e82688f7f) (w 0x264601889908f83 0x2baa02bc0571705 0x1d244c14b838e6a 0x2b063a38ac0989b)) (q (w 0x2a9a543c735150d 0x4744ca4c4f8e92 0x272e39d89ca932b 0x2cb2587c737161d) (w 0x1d045f84b2d8e7a 0x2e5e3878b9697e3 0x2e1a625c7371895 0x1d4c5744b8787ea))) (q (q (w 0x132e2fa84ca95d3 0x19ea628c5a716ad 0x1dd44cb467b8e9e 0x2f6639d8bd8932f) (w 0x1a3e9c7d3000d 0x1f3c00347c98f92 0x1f3e41082b8800f 0xae2410c8230571)) (q (w 0x20dc1a842b9904e 0x209e41c83509047 0xd4241ac83506a1 0x218424243519076) (w 0x20e64318484906f 0x121241dc8670909 0x21ac242486190d2 0x141e43b8506890b))))) (q (q (q (q (w 0x18e2431c88b0c71 0x222431c4867911e 0x21ae446863890d3 0x1dca31cc8870c71) (w 0x22bc3b948779156 0x1dce4568772910f 0x205a3f4c8a70fd1 0x229c44c4817914e)) (q (w 0x1f3e45387ce9113 0x20da41ac8a71069 0x229c2834837914e 0x18e645386388a0f) (w 0x20323fac8a90fe9 0x22a441f480d9152 0x21ee454887a907f 0x1f22445c8a91125))) (q (q (w 0x22a441047c99152 0x20e645488389043 0x1f72434c8a910d1 0x22943fb47dd914a) (w 0x203e452880e8fef 0x214240dc8a51035 0x229442d4851914a 0x208e452882290b7)) (q (w 0x2042431c8a510c5 0x227c4294811913e 0x1f9644f87e490a7 0x1a419c89f1065) (w 0x227c15c4007913e 0x20ee44f883a8573 0x1fba3efc8850fbd 0x22143fd47ef910a)))) (q (q (q (w 0x200e44288028ff7 0x217242ac88510a9 0x2214439485d910a 0x2206442888090e7) (w 0x21823e9c8850fa5 0x212c3f84861910a 0x205642588148fe3 0x207a402c84b1009)) (q (w 0x212c3f0481f9096 0x1ff642587fc8fc3 0x1f9a422c84b1089 0x212c40447e79096) (w 0xd4642583509013 0x2e1a425c7351739 0x2ba41c148858e76 0x223e244899a911b))) (q (q (w 0x265a21dc43b1875 0x2404e48938e9e 0x22661228b7a813b 0xda244fc2450ca1) (w 0x23ea452c245142a 0x24fa453c3c3078a 0xd2c53e48a98d2a 0xdac12188ab869a)) (q (w 0xa413448ad86de 0xa043a98686915f 0x1de419c83fa932f 0x1acc3d1879d0dfe) (w 0x12324cdc69f0e6e 0x1e8250ac5ff0c0a 0xffc1ba4ae985c6 0xffe392877d1612)))))))) (q (q (q (q (q (q (q (w 0x10ca5bdca35141d 0xf0c21c4b87881a 0x44c091800e973b 0x314e1e18b869877) (w 0x193c165849913e5 0x17c44304c558c9a 0x95c1bb4c578bee 0x1cec62dc35318b3)) (q (w 0xffe38883fe98bb 0x18aa62fc27f001d 0x318e3028c6189da 0x1a12632c50d001d) (w 0x1e8a633c6d10502 0x10742254c698ba2 0x10ee61b843b18d7 0x111c197833b17b9))) (q (q (w 0x1064225433b889a 0xcec61b832f17bb 0x31be227853298db 0x1eba21dc43b088d) (w 0xecc21c4c718d8e 0xd54019837298e7 0xc041608bb39766 0xdec2268447110a)) (q (w 0xdc43e081d4910b 0x1934380878c98eb 0x140427f8a7a98ef 0x31ee07c816898f3) (w 0x1c1c1b8823d0c9d 0x31f6292851f01d2 0x155a63fc06718f1 0x29341b54c818bb6)))) (q (q (q (w 0x1e8416c8a1c9907 0x156c3ae4a1d8f46 0x29f2642c7470e66 0x1ef2643c27104e6) (w 0x1cec4424c898eea 0xb7c134488587d6 0x1c941b983750066 0xdd2645c7a30f42)) (q (w 0x110a5d9c3551766 0x177c5214c8d8806 0x323e39185529487 0x186a648c0f502d1) (w 0x1ac63f4c938bc2 0x168407c81690a42 0x32562c8851e98ff 0x164464bc5df0c35))) (q (q (w 0x326e13b82989933 0x2f3e14c8bcf02c5 0x28f264ec74d1911 0x16446494c9f8b1e) (w 0x328e09c81629943 0x163c30d4ca581de 0x32a6303848c994f 0xde2655c6410e19)) (q (w 0x32b61a980e9047a 0x210a657c7790f41 0x1fe2658c3d90572 0x165464b4cb3800e) (w 0x19341238454992f 0x3a45e74cb58c96 0xd4c5758375047a 0xdc2314bcf8eaa))))) (q (q (q (q (w 0x32e6096852e996f 0x148265dc0eb0fa5 0x103c3d84cbd8b1e 0x3f42298022997f) (w 0x59a011c24700d6 0x2a02660c067027a 0x67c0e84a8181d2 0x331641e83d49987)) (q (w 0x118a663c63704ed 0x1152256c4ad0062 0x332614f865100d6 0xefc665c76b0f21) (w 0x333e0a98ba2999b 0x334617682f10f5d 0x334e17682f10f65 0x59c14d80490f89))) (q (q (w 0x1b407e80ef0c92 0x13fc27585210a3e 0x224444a883710e6 0x186c24a84bb0d62) (w 0x328441b4cd58c3e 0x33662758cd790da 0x328466dc13d14f5 0x1aec20b8c9c99bb)) (q (w 0x3a45184cdf93ae 0x114466c806d02d2 0x3a40b44ce18976 0x339641c886e99c7) (w 0xa6a673c35306f1 0x33a603381670092 0x3e42f68cdf11f9 0x335c275806d02d2)))) (q (q (q (w 0x12ec2ed873b07d6 0x337e615897e99af 0xc9c358888b105d 0x33b6165849519d7) (w 0x33be41b88910d61 0x2a4a678c2cb092a 0x338630d861f19c2 0x33c44eb8c99128d)) (q (w 0x187c30d84bb0d4e 0x33842288cd699e7 0x187c1f58cf31526 0x335266bc73b0c36) (w 0xc8c66c4cd58596 0x12ec2288cd7124e 0x3354549861f0c36 0xa6a66ac207128a))) (q (q (w 0xb2c6774cd780d6 0x33ce36687ac99c3 0xb1462a87010c6e 0x20bc44d8327056a) (w 0x1f3c4164cf59072 0x7c3284cf7864e 0x339667284ea99f3 0x215a67dc2cb0d61)) (q (w 0x7c67ec4550faa 0x340600f816899ff 0xd4c39686d10c79 0x14243ba874d14f2) (w 0x1cec49c89471a07 0x24a468189369a0b 0x208c4124d038e76 0x176c6824d07872e)))))) (q (q (q (q (q (w 0x81c30d8cd50bda 0x341636687ae99ab 0x106c22283e7188d 0x342e38486749a13) (w 0x1e5266accd51289 0x11445494d0d858e 0x12ec66c4d0f8d52 0x332a66ccd0f0c3e)) (q (w 0x3bc66e4d118772 0x2d40b481670046 0x12ec6878cd900da 0x178467240238c3e) (w 0x336630f84bb016b 0x1aa42488af70f19 0x81c30f8cd919bb 0x2ec65d884ea99b3))) (q (q (w 0x432689c6430e19 0x331c3274cb39966 0x336c40e82470536 0x178409e8cff10c2) (w 0xc640b48167019e 0x8c66e8cd900da 0x3354103861f0976 0x331e103861a8047)) (q (w 0x12c33a40238046 0xbc41758c1499ab 0x1ac07e816899b3 0x345e31b864c9a2b) (w 0x1484292845118f1 0x346e57c83709a33 0x130468ec4c70ce1 0x34060358d009a3f)))) (q (q (q (w 0x5a40b380cf0fa9 0x24d2690c297048e 0xfa447d4d039a06 0xfac5114d2387d6) (w 0x12466a4d258e76 0x349e248845499ab 0x192a694c6d10df9 0x63c0fa4d2b8c6e)) (q (w 0x33e61238cf89a5b 0x225c3e28d2119ad 0x29fc1bc4cd79122 0xd4c68d89350e76) (w 0x348609c87c89a37 0x34be39d83eb15d5 0x346e0b480e91a35 0x29266fcd2f19bd))) (q (q (w 0xad420981f7097e 0x211c3f58831064e 0xc9c15a84129a63 0x1fa43e8882d1092) (w 0x7cc0f884bf014a 0x1ac69887cb01a2 0x1f46660816702c6 0x33ba3f4c41b0889)) (q (w 0x315432682b5093a 0x125c24e86509a63 0x3bc07585b29a67 0x20ec3e5887f1a6b) (w 0x3542834d3790ca 0x33aa28cc5190af2 0x18dc36645798596 0x1eb468384bd0e1a))))) (q (q (q (q (w 0x33c44485190f62 0x59c0b4882d0ede 0xb1414b832719ee 0x349a675ccd306be) (w 0x33d444d8591109e 0x34043d684bd0d9a 0x345c32686510e02 0x124c6698ced19d6)) (q (w 0x303c68d4ceb8c3a 0x1b40b381370eaa 0x1ec43808d3099db 0x9b41c684031486) (w 0x4dc676823d0536 0x33ac03684e502ce 0x17b466982070c3a 0x33ae011875506a6))) (q (q (w 0x192a676c1b10115 0x1e8265accb50a3a 0x338267ac3790e4a 0x226c6824d07893a) (w 0x1c044f98839080e 0x3416699864d1a2e 0x33ec68dc82b112d 0x16442ca810c9a63)) (q (w 0x32d438087ac9a73 0x215c69c89f3097a 0x34c415c882b0ff2 0x339c1d98433080e) (w 0x59c0b480e9019e 0xd7c11e8297048e 0x1874249831d062e 0x101c5214cb5843a)))) (q (q (q (w 0x2b8a69dcd311a0e 0x34ec3268d170e02 0x1c04698864c95c7 0x12f43d987ad080e) (w 0x187465a849315c6 0x874011873b0bda 0x2b8e675831d062e 0x32d6203876f0f61)) (q (w 0x2ea571cae31289 0x225c26487e719da 0x127467d8ce10af2 0x4f465947e78aee) (w 0x33c2ce85a519d7 0x33b42f58cda99db 0x91c0b38169019e 0x15dc30a835f052e))) (q (q (w 0x341c67c8cda9a77 0x2ea69ec0cf0aee 0x1f9e3f385790032 0x1f9a69fc51d19fd) (w 0x132469f86510596 0x59c0b480cf1a7a 0x328c3ea44c99a66 0x1f9e2bb84851a6e)) (q (w 0x13246a0c06b0bd6 0x34cc30a8ce90c26 0x350414d44c99a76 0x33a469984c905d6) (w 0xdc2264c6151a76 0x30b43d04d3b9a46 0x24dc6a0c73b0eea 0x7da6a1ccdf126a))))))) (q (q (q (q (q (q (w 0x192a6a2c2ed05de 0x2b2c6a14d47893a 0x1cec67a4d438b1e 0x352636887be99eb) (w 0x350e11e82971a85 0x288c6a5c74112a5 0x35364938d231a4a 0x35326a7c5910b2a)) (q (w 0x353c69b859d0b4a 0x58c035806701d2 0x21f42d94d4d82ce 0x34fc22a80eb10a2) (w 0x15e4328487d8a3a 0x11fc241887d1a8a 0x3534035806700da 0x251a2bcc16702c6))) (q (q (w 0x15e409b89271856 0x2b8c10384c91a86 0x34f40b444c98046 0x18dc66a457982ce) (w 0x8c2f5857895c7 0x15e6264821d052e 0x21bc3fa8d391071 0x142429947f589d6)) (q (w 0xc8c1af87f49a73 0x59c0b480cf048e 0x7d269ec21d052e 0x209420284330726) (w 0x12fc6a1ccc10f96 0x8c2bc861d1a7a 0x33c123831d062e 0x87414b816702d2)))) (q (q (q (w 0x59c0b48ced0992 0x8c1af8297048e 0x1f9a2bcc4c9043a 0x33ec32847e79a66) (w 0x21bc427888b08aa 0x18743fa84eb01de 0x58c6998ce90fce 0x34d23fac16700d6)) (q (w 0x33ec44a8cd71102 0x1fd4241887d0ca2 0x59c0b1806b052a 0x20e214acd3319d2) (w 0x33ec3288d270b22 0x13ac437884f1116 0x1f9e3f3861d1a66 0x350a3fac3b70369))) (q (q (w 0x187425f884f8272 0x33a418e87e70bd6 0x8741918317052a 0x205c13b429586be) (w 0x33ec31b87e79122 0x340414d86510c9e 0x33a4699829500d6 0xc5c10e80230af2)) (q (w 0x3640b242958992 0x190c38685070a32 0x33dc1cb838f0f1e 0x18541938987105a) (w 0x33442c9859f0436 0x33ca264c2c50ece 0xc9c05d861309ca 0x22243f288330116))))) (q (q (q (q (w 0x11457187f30ff2 0x5a40678cb3021a 0xa5c12384c902ce 0x169c2d1859f058a) (w 0x261a264c76719a2 0x20e441085e9081e 0xb2c31b82771032 0x32cc6808cf90c9e)) (q (w 0xa6c0b38169019e 0x1466674876719a2 0xc9c22a86ab0ca1 0x1eb22bcc82d109a) (w 0x190e2f4861d097a 0x21be35582c70f1d 0x20b4193806d0a31 0x13241038643106e))) (q (q (w 0x164c2d1859f06be 0x1d9c4378cd10b4e 0x43441b87f28993 0x91c0b38169019e) (w 0x101c2194519852e 0x34144f9878b10fb 0x132410e86430a32 0x164c2d1859f06be)) (q (w 0x1d9c4378cd10b4e 0x2ec27288368993 0x22263c28d128a33 0x222457bcaf70f1d) (w 0xadc41a83d508aa 0x21040458519064e 0x141c42987e51066 0x1fcc3fc87f7008a)))) (q (q (q (w 0x5a4067810d1966 0x168c1af820702ce 0xb142cf85a70b26 0x33aa022c247052e) (w 0x8740b38169019e 0xd7c14b8247008a 0x1872022c59f0b4e 0x17ac6a18507897e)) (q (w 0x146610e87d5090a 0x1c323f2c037001d 0x4e428c48338c6e 0x87467485930b46) (w 0x206420288208a33 0x18dc3c582770866 0x340414d864f0ca2 0x874674851900d6))) (q (q (w 0xee420284328a33 0x187425f81f099af 0x7c666b89f30bd6 0x58c0358cb301a2) (w 0x168c1af851902ce 0x33a42cf85a70b26 0x11418b831d043a 0x34b228cc023052a)) (q (w 0xadc1768ceb85de 0x200424285790bd6 0x4e400387d50f8a 0xc9c40d88309003) (w 0xbac31b82cb04ee 0x340414d864f0ca2 0x2ea400c80100d6 0x206441c84e50142)))))) (q (q (q (q (q (w 0x3404327863704ee 0x5a40678cb30032 0x200403683190536 0x1f4430e401986be) (w 0x1ac2bc88370bd6 0x7ba050c16700da 0x34405082ed05de 0x59c0b1806b1966)) (q (w 0xd7c1038ce90032 0x1aac542886e8033 0x11428c80188143 0x168c2c985a70992) (w 0x24fc01182950b3e 0x8e143838c8033 0x1e8c022c6bb04d1 0xa566978d250066))) (q (q (w 0x7414d44c987d6 0x3bc06c85208a33 0x1f461658d0c8af3 0x12fc6648247109d) (w 0x1f3c42681ed0c3a 0x10e421b838f13e6 0x200636887c2897f 0x12fe21b8409097d)) (q (w 0x32cc068840903e1 0x59c0b1806b00ce 0xf2421b835f097e 0x164c2d3878b0872) (w 0x215a0f8c4390b46 0x12fe6648277103e 0x213e123806b053d 0x1f4c1ec80eb1945)))) (q (q (q (w 0x21be3e78829107a 0xa646998d17097d 0x3304437824105a2 0x213c21c8437071e) (w 0x21be2048436897f 0x7c61af81f1097e 0x33a413b8d211031 0x194468b851d02c6)) (q (w 0x32c412082d10532 0x16842cf884f071e 0x10e421b840906be 0x23ba0f8c01903e2) (w 0xdc41bb83e90e82 0x58c14c80e9047a 0x260c1c2813704da 0x2d144a344bf86a6))) (q (q (w 0x12fc651c4030836 0x12fe2d389270eaa 0x260a664c73b1a95 0x34944934ce98eaa) (w 0x4b40074ced928a 0x4dc5938cec99e7 0x2be45e74ced99d2 0x249c6648ced0832)) (q (w 0x12fe0f88019097e 0x24da676c5db130d 0x9da680c935145a 0x1c043d986710822) (w 0x206432184bd0972 0x32943e587c910ca 0x8f414c8a910c26 0x1cec2c8859d19ce))))) (q (q (q (q (w 0x24d42d088eb07ee 0x184e033806b0b3e 0x100c498828b0719 0x12e438087b30ce2) (w 0x219430e8643097a 0x4dc09c87cb0bda 0x49c08a8163001e 0x1ac033861301d2)) (q (w 0xd4c3aa85910b3a 0x167c2d088eb1a02 0x32b414f46138b1e 0xfdc3098a9182d2) (w 0x6449a88eb0e76 0x2f3a309c5a10b3e 0x184c69189450e76 0x16842cf81f10032))) (q (q (w 0x2c0cf41f1897e 0x4ac29944bf83a6 0x100c3d846138a12 0x7c610381f0979f) (w 0x32b61c6805f0aad 0x21c2680c23d0ca1 0x346427580ef0f96 0x336a682c06700da)) (q (w 0xecc06787910ed2 0x3414548816902ce 0x343625d8d151a1e 0x2a4e24884951525) (w 0x10e447583f71269 0x34546828a910766 0x1f2c43884ea9a27 0x1404033887180da)))) (q (q (q (w 0x344c07c852102d2 0x186c25d8d0d1526 0x1e32686cd150c3e 0x219428f85810c92) (w 0x15e402487cb18f2 0x34140b3829f053a 0x32c22bcc4bb1a2a 0xa741c782f30482)) (q (w 0x31fc21c8437053e 0x12ec2bc89351a0a 0x345430f861b1526 0x32c609b8c2a98ff) (w 0x2d2682c33f0df5 0x337430d84bb00da 0x336a05ac1f10c3e 0x59c0b480cf0bc2))) (q (q (w 0x337430d84bb109e 0x7c400c80b50c3e 0x349c2488bb0816b 0x344e40d82769763) (w 0x193c17988250c6e 0x194416884370532 0x3a45d88ce7047a 0x7b4548816300da)) (q (w 0x10e421b84050766 0x330466484bb109e 0x187c00c85ed1a06 0x2d40f8861b0bb6) (w 0x7b60368ce4816b 0x7b40b3813919b5 0x12ec4278cdd0bc2 0x1eba548c61f0c36))))))))) (q (q (q (q (q (q (q (q (w 0x34bc4a24cdb8ede 0x7b424a8651047a 0x337a0f6c06d1762 0x59c14f8137047a) (w 0x2a442f685e103da 0x187c30d84bb109e 0x19462f0848483db 0x7c400c81ed0169)) (q (w 0x7b636b8a78816b 0x3492548ccb102cd 0x2a46548897f19c6 0xd7c686873b18fd) (w 0x31fe35d89d69763 0x2ec266ec73b07ea 0x2ec605a81f10032 0x2a446608ca510e1))) (q (q (w 0x12ec2bc85ed1a2a 0x6430f861b1526 0x665d880b503e2 0x6205acbb30581) (w 0x9b41c64019840e 0x6600c893e83e3 0x15e624884951319 0x21c643088950d5d)) (q (w 0x29f2548c8a30d99 0x2ec668a8cc1194a 0xc7418b8cdf99ae 0x340e2cf861a99cf) (w 0x1e4200cc8a90031 0x6449d4d0d8ed2 0x21f61dc887c8033 0x348618b831d1051)))) (q (q (q (w 0x1a12693c40b086d 0x3222696c6d5050e 0x34d666e874f146a 0x1d041f4812b1445) (w 0x342419e8c469a7b 0x176c684c74f0836 0x644a14d438c36 0x351639087c28033)) (q (w 0x1ef26a5cccf0aa1 0x1dd466e8d4d946a 0x35461db84329a9f 0x27ca6a9c26d0535) (w 0x6942c14d55996a 0x356627f851e9aaf 0x1eca05aca7f0169 0x1de43d24d5b881a))) (q (q (w 0x357e20b8c469abb 0xcf41988417185d 0x358636387ac985f 0x1cd41ba80e91a31) (w 0x17ac639893f06a6 0x1ac2cf8ce71a06 0x329c3d14c7380ce 0x212c13482df19cf)) (q (w 0x10ca6b1c73515d6 0x10346b18d658766 0x25146a789470bda 0x24e4493828f18e6) (w 0x2e4a639c747190a 0x313460780b519ba 0x340c4a2875d0a8e 0x24e42ed87470e6a))))) (q (q (q (q (w 0x2d61478c73190a 0x14bc29884a908c5 0x359e005811918e7 0x626b4c7790f3d) (w 0x54c14640b5816a 0x1efc4c183850db2 0x2b2c4c14d6b86a6 0x3a46b283749adb)) (q (w 0x9a45754d6f82d2 0x35ba6b8ca9f07ee 0x212c1344d6f8806 0x1a226b9c73515d6) (w 0x35946b94d758daa 0x35bc6b54d659726 0x100c6b64d6b86a6 0x1d1c6b64d6f8e8e))) (q (q (w 0x35ac6b78d651adb 0x1cd41478c4f0d32 0x1aec3cf4d658e8e 0x35be1608a7f1ad7) (w 0x33046528d150f95 0x6405a8d649983 0x28d456a89369acb 0x167c0b480e91612)) (q (w 0x2e4c6b84d7786a6 0x23ac6bb89351a9e 0x32144948d6d18f6 0x1d1c39a828f1aca) (w 0x1cb263dc019016a 0x151c31e8c4d0f6a 0x313c3ae86990a86 0x1ed61a987470e6a)))) (q (q (q (w 0x313460c8b931ae5 0xa3c3da87471596 0x14c4254848c9833 0x306463d4d4f8a5e) (w 0x325205ac0b50032 0x156c2974c1989fe 0x17b458c4c7b8a12 0x8a44a388ed192b)) (q (w 0x321449c8bc31a12 0x2b2c6744d65975a 0x358c68189449597 0x17b41478acb087a) (w 0x24e45e18d09128e 0x139c30f4acb990a 0x2d46b28aca9ac7 0x169c30d4acb8032))) (q (q (w 0xcf419882c09acb 0x1ed63da89469adb 0x626b8ccdd082d 0x4c23dacacb0f6a) (w 0x1aec00687a3038a 0x16243c0884b1446 0x105457c82c1051a 0x303c1c48bc30e5a)) (q (w 0x1a6431e8353189a 0xa3c0ab87350eb6 0x1d742a38543190a 0x1ed43d487350e8e) (w 0x81c00c80b51596 0xde43e081ca8033 0x71608c8cf2816b 0x2b0a2a1c7670f59)))))) (q (q (q (q (q (w 0x24c0ea45898dae 0x1ed636c87ba8f03 0x212e35c85cd1349 0x35ca565c7650f21) (w 0xf841ba4cf3985a 0x6449d4d778256 0x1e7c16f8b828033 0x1cd43ba8c2d19e6)) (q (w 0x35e63a1875899e7 0xdca5a2c4031689 0x1c7c3cf8b07008a 0xc6c43740458e32) (w 0x35f61e484389af7 0x118a6bfccd9086d 0x347c30e4d818956 0x360e026846c9a3f))) (q (q (w 0x1abc22b88551129 0x1484168801f1b0b 0x1aa4228898c9b0f 0x12f425c8670931b) (w 0x35fa68fcd1f1b13 0x9e41c24d7f8812 0x363635387949b17 0x319a6c7c6070a99)) (q (w 0x19f43424c678d36 0x19f63a187a90d06 0x11ea6c8c3c50f1d 0x19e633c8d9389ae) (w 0x17426a854b08f1 0x365e070819e9b2b 0x36663a385630eb9 0x14c26cdc2171631)))) (q (q (q (w 0xf9c5d24d9d8e66 0x1cec1bd4ba5882e 0x367e3a78b2886f7 0x1e826d0c5db0f61) (w 0x1acc3ce4da38c46 0x369e21183869b4b 0x15ac6d4c74913a1 0x36b62e1852c9b57)) (q (w 0x10ea6d7c7371b49 0x2b7a21dc41b0e9e 0x1d4c6004b899712 0x36c62c789aa9803) (w 0x2e6a6d9c56b0eb9 0x30ba5cdc41b1842 0x11ea6dac74b0da2 0x154c3008db780aa))) (q (q (w 0x1ad437f4db98aa2 0xe2402981809b77 0x36fe0a785509b7b 0x30dc22286e913ad) (w 0x3142374cb290db2 0xa141c14c518bda 0x370e35d87a29b83 0x154a6e2c0770309)) (q (w 0xf72522c14f148a 0x11ea5fec3ed17fa 0x37262a88dc789aa 0x105c2234dcb8aa6) (w 0x195c1344dcd975e 0x1440c24657806e 0x213422b4dcf82fe 0x2c241344dd18f8a))))) (q (q (q (q (w 0xdd26eac3771ba7 0xfb42214dd78e82 0x1adc12f865c9bb3 0x1a0c2a286849bb7) (w 0x8342f3861c8a8b 0x377e31d865c9bbb 0x154a605c30f1815 0x30cc6264de18a12)) (q (w 0x1ba2619c3530e92 0x30f45ef4c4d9ae2 0xa326f1c2870dbe 0x151c1c34de580b6) (w 0x1cc45c24de78f7a 0x13326f5c7431bd3 0x2f9406344cb8996 0x2b22266c30d04d2))) (q (q (w 0x28d43df87bd1816 0x195e584865697cb 0x1e8a506c5591419 0xecc56b4ded8b86) (w 0x31b611a8c6c9bdf 0x30226f8c3f315e5 0x54c6f04df3824e 0x164c2ee861a9beb)) (q (w 0xf243e884389bef 0x15dc2bf85209bf3 0x2f661f58bd88aff 0x113422383ab1449) (w 0x14ac01a852e9bf7 0x58a6ffc7331bfb 0x17946cd4e0181ee 0x38162f38b569c07)))) (q (q (q (w 0x18c24dfc567137d 0x1d2c4004e0789f2 0x382612c83709003 0x2672705c74b17f5) (w 0x18143df4095812a 0x2faa707c6d71c1b 0x1d442a94beb8e6e 0x384e1f887a29c23)) (q (w 0x1e8270ac34114bd 0x386639b8e1787e2 0x14ca6fdcdfb06e1 0x1dd45284e1b8cb2) (w 0x387e39c8c349c3b 0x46c0ea802502f9 0x154426a85529c43 0x1d1c2ad85509c47))) (q (q (w 0x154c26a860c9c4b 0x38a603e817a9c4f 0x14c629784a90a61 0xdd2715c323086d) (w 0x1a643ac4e2d8e6a 0x8b43184e2f8e8a 0x38ce10281669c63 0x38d62a6805d0aa1)) (q (w 0x10da239c4730a9d 0x156c71a4e37841a 0x1d6271cc7470a12 0x1d6271dc72f0e8e) (w 0x154a3acc7470abe 0x13cc31a4e3d80b6 0x19f6368867c9c7f 0x1ae42314e418e26))))))) (q (q (q (q (q (q (w 0x20b41924e438d66 0x1ce408f8b529c8b 0x2d662c78b5896a7 0x38d2723c7230f41) (w 0x3822724c7190e46 0xd0437f4e4b87d2 0xd5c28880e69c9b 0x18aa727c1490222)) (q (w 0x14342974e518c06 0xaa4183844a9ca7 0x1acc6b44307865a 0x395618086fa9ad3) (w 0x11ce300814d08e5 0x1632523c5fd148d 0x1efa72bc5ff0ef6 0x3a72cc4d109a6))) (q (q (w 0x1c8c3ce4e5b9c6a 0x128c253852b1cbb 0x1a8c3b144a78e72 0x39862878e349cbf) (w 0x398e399811f18f5 0x2faa732c3f713d5 0x197a733c77507ee 0x1b6c37c4e69847a)) (q (w 0x39b614786a49cd7 0x2992737c2170865 0x11ec2a64a658246 0x39ce10684329ce3) (w 0x154273ac4030719 0x1dd45d44e778a1e 0x36f60a58dbc9cf3 0x10e273dc22702fd)))) (q (q (q (w 0x1adc32f4e7d843e 0x3a063aa838c9cff 0x3a0e39b87751b49 0xe0a720ce410eb5) (w 0x1ce42954e858836 0x170c4d24e878b86 0x3a2e14083889d13 0x3a36092874106ed)) (q (w 0x1d5402980551489 0x3a3e244860c948b 0x2d6a748c749169d 0x7fc6294b5b8eaa) (w 0x3a560928d249d27 0x3a5e3a4856913a1 0x1e9274cc6991561 0x1cfc1bb4e9b8b1e))) (q (q (w 0x4441bb4e9d86a6 0x7b274fc73f04b2 0xe6c21841ed8c0a 0x64e0c980e69d43) (w 0x10ca74ec2591d39 0x13b42c44ea3878a 0x24c0e64589890e 0x158c3af4ea58b92)) (q (w 0xdca753c7550d3a 0x2772754c25906aa 0xcb437c49dd8652 0x3aae3d18a8d0daa) (w 0x3ab613e832d055d 0x1a0a757c7530709 0x15dc2424eb18e96 0x1d4c54b4eb3893a))))) (q (q (q (q (w 0x1b443a58688952f 0x27262b289c88d13 0x9d275ac03704c9 0x3ade338867505ee) (w 0x1ccc1a9812b06ed 0xb045468d5c9d73 0x3cc08387d49abb 0x2bfe2cf8afe9d77)) (q (w 0x1f5e28681190fad 0x291e2db850f148d 0xb026cfca351b3d 0x1e843ce82e30746) (w 0x3afe0fd8e009d7b 0x960178025054d 0x363a455c8ab06d5 0x1e426c7c74d0a1e))) (q (q (w 0x4fc29e4ec1879e 0x5fa762c4fd1d87 0x15842a74ec78ada 0xb3c3ca4ec9829e) (w 0x2f52765c3cf06d2 0x111c1ee8bfd0e4a 0xff25fec74f0836 0x11ba1fec2bb057e)) (q (w 0x21843b94ecd8972 0x3b462f289889d9f 0x179c769c20d1a05 0x17e42068a589dab) (w 0x3b660908c089daf 0x2e163a487351709 0x10ca76dc20502c5 0x157c6184edd8806)))) (q (q (q (w 0x3b8620c8d8a9dbf 0x36ca771c3cb0865 0x31626d9c7490e6a 0x308a62cc741025a) (w 0x7fc0b14ee59612 0x3ba60ff84329dcf 0x85c6b24eeb8796 0x3bbe3018ec89ddb)) (q (w 0xab2778c3b3170d 0x28ca013c257004e 0x4fc76b4ef38832 0x9fc07081549deb) (w 0x2e1a77bc3850762 0x1a9c3264ef9840a 0x3a6e74d851e9df7 0x2d5e2d085ed16ad))) (q (q (w 0x5a24e9c9d30a79 0x29140c14efd80da 0x3c0635c89d69dff 0x1d6a781c72b06ed) (w 0x97c5874f058d46 0x3c263a58b289e0f 0x242314f0b8da2 0x3c3e39a8d989e1b)) (q (w 0x1eb2788c4ab08c1 0x269a789c7670bca 0x1abc3c74f158b3e 0x35d613e8d749e2f) (w 0x3c6639f83db1d51 0x2be278dc1f91649 0x2ebe6e68baf17ee 0x5ea5fbc41b14ad)))))) (q (q (q (q (q (w 0x2db26e6c14b00ea 0x8a42244f1d840e 0x3c862cf85209e3f 0x11ba51ec3b31479) (w 0x214c4214f2390b2 0x1112421c3d708ae 0x1d243ad4f258766 0x3ca62e587a09e4f)) (q (w 0x2a2a795c7230a65 0x1b6461b4a8b81d2 0x170c7238c349e5b 0x18d2723c7390ace) (w 0x124c2d94f2f89a2 0x2ace2f28ab29e63 0x2a22799c2070c39 0x3cd632184b90e06))) (q (q (w 0x10e2720c6991c81 0x1a6433e4f37843a 0x3ce62af87628cfb 0x2ce24f3c6a313cd) (w 0xecc64f4f3b8b3e 0x1bfc26986e29e7b 0xdc2304f3f8df2 0x1ae427986fe9e83)) (q (w 0x8c427c86329e87 0x1ce42ac8c349e8b 0x1cf42564c358a12 0x14bc0ea852d095b) (w 0x171439e852e9e8f 0x3d2e39789d69e93 0x389263dc73318f5 0x1d2c7204e258a12)))) (q (q (q (w 0x184e3a086129c83 0x3052612c68f1849 0x1a3c5714f4d8d1e 0x15163a285449e9f) (w 0x37c2633c74b18cd 0x12942534df18e7e 0x35a639b8d68894f 0x32e26fac7551be9)) (q (w 0x1a6c7564cb98e82 0x3a961158ea49d5b 0x276a754c73f1d51 0x1a6c6ba49db8e1e) (w 0x223e2dd888e9aeb 0x345a1ffc77507fd 0x1d046b34f518d1e 0x26362d4898c9acf))) (q (q (w 0x35da6bdc2091af5 0x1c3c0224d778e82 0x322e39d8c8a808b 0x2ff26f1c7531bc5) (w 0x1cec6b74bfd844a 0x28616280a09adf 0x2f925cdc22d1735 0x84458c4be58e9e)) (q (w 0x3aae34d8eaa9ea7 0x2160428009010d 0x21e099800b0269 0x359a099c3571d3d) (w 0x16a468741358a1a 0x2a4e2498a929a1f 0x15e26b3c4211bc5 0x1cec62645798b52))))) (q (q (q (q (w 0x1a4c34a896c989b 0x3a7e1288d2e9bc7 0x3d562c8859d0909 0x32ea547c637151d) (w 0x172c73240f581ea 0x33d43918e1a9977 0x285a70dc7a10f46 0x174409583f717ae)) (q (w 0x2fa44814bd78e72 0x3d5e5d688d49ccb 0x1ee27acc68f151d 0x1c4438786dd0c0a) (w 0x3d76125836c9eb7 0x3d7e13980670535 0x23aa7b0c56b13f1 0x1a8c5584f638b96))) (q (q (w 0x3d9e31e872c9ecb 0x1e8a7b4c8731129 0x15944fc4f6b8956 0x195c7464f6d8e5e) (w 0x1d7438e871f17e2 0x3d0232bc569024a 0x4ec29f4bf18952 0x1a8c7934f6f8a0a)) (q (w 0x3dce2b8862e9ee3 0x3a7bac12114b9 0x1d3c3964f7780ea 0xfd43d14f798eea) (w 0x171c2464f7b8d76 0x3af46234f7d8b6e 0x17fc53c86d905c6 0x26f43ce86b9091a)))) (q (q (q (w 0x3dfe3ba81ed1efa 0x3d1630185611e89 0x14f27c0c04104e9 0x7a41d04f838276) (w 0x24420c6c771031a 0x11a453d4f858d2a 0x262429d813b1f0f 0x12142cb851e9f13)) (q (w 0x16a4573851e9f17 0x1f143f981089f1b 0x3e46162824e9f1f 0x3a326e2c1211b89) (w 0x374e09287411ba6 0x3e4e2b382330309 0x26aa7cac35318b1 0x118c2994f978b4e))) (q (q (w 0x17b42f389609f33 0x3e767ca8a5c9f37 0x1104153827b15f1 0x964007807502f6) (w 0x3e747ca81250266 0x3c13d83829f3f 0x5ec21e8f9515f2 0x3e6213dc1251f3a)) (q (w 0x1f5c0ce84890b0e 0x1d0413d8fa18a1a 0xfa41ed8f95024a 0x3e8213dcf9f1f3a) (w 0x9ec03a800f0e82 0xf6c1f48f9d1f3e 0x186a13dcf95024a 0x9ec51143db9f36)))))))) (q (q (q (q (q (q (q (w 0x259213dc1250e82 0x82c4594f9d8c6e 0x3cbc3174f9f8402 0x1d3430185569e5f) (w 0x13cc2e486309f43 0x3e962ac8e869f47 0x22627d3c28117bd 0x1542a74fa981fe)) (q (w 0x17bc3d64fab80a2 0x17e44e94fad8eda 0x17c429e4faf827e 0x217c2374fb1827e) (w 0x3ed61a589929f67 0x3ede38987270a65 0x186a719c13f1c65 0x182a7dcc61d0926))) (q (q (w 0x15744ae4fbb8b0a 0x15a446c4fbd91c2 0x235a7decfbd0ab6 0x21fa7dfc9490ac6) (w 0x3f0e7988fc19076 0x39ca306c5850c19 0x16ec7134e73881a 0x33c06881f29f8b)) (q (w 0x3f2619089f29f8f 0x1d245584fcb99ca 0x3f3e05281f49f9b 0x3ef63ab8fbd1f7d) (w 0x1ac27dfc6650711 0x18dc547864d0932 0x9e41604fd1848a 0x1c6439287790712)))) (q (q (q (w 0x74e0cf81d29fa7 0x1c47eac7c50fb1 0x9343e988129faf 0x20a43ff8cea9fb3) (w 0x60a675c7d30f96 0x9d27edc22300fa 0x29e213ac8251036 0x1cbc7b84fdd8e86)) (q (w 0x3f862fa87b29fbf 0x1c3468c857b1d9d 0x21dc2f287b29a33 0x12e453d48778e1a) (w 0x3f8e3a78c4c9d9f 0x14443aa81510aa1 0x12a62548f6a9fcb 0x1e7c3d187770bad))) (q (q (w 0x3f9e122836c9ed7 0xaa2796cf2d1651 0x29527f4c2af0052 0x3dc4774a558e4a) (w 0xb8c0ea4feb81fe 0x2bbc5174fed85ca 0x5347d5817c9fdf 0x1c740a783869f57)) (q (w 0x53c5ad4ff18e56 0xdac00e8fd896b7 0x81458b4fd986d2 0xaec15f83fa9fe7) (w 0x3fde09e87ca9feb 0x21927fcc0cf1f1d 0x1b327fdc5e30bba 0x9e454e4ffd85e2))))) (q (q (q (q (w 0x2ce27ffc38316f6 0x1f0a800c5ad020a 0xf0c5aa5003946a 0x3a2e3a98e8a96ab) (w 0x40163a0812d0a65 0x19fa761c5f91d85 0x15423c5007848a 0x402e34b8684a013)) (q (w 0x4036432885b08dd 0x3bfa807c14f0711 0x3740c24eff829a 0x1c542ab50118306) (w 0x3d5c1018168a027 0x405e1018166a02b 0x60a80cc0ff02c9 0x37941c3501b829e))) (q (q (w 0x48c7c94de5870a 0x407609181849f27 0x28ba80fc74b0f75 0x1f547d9502188ce) (w 0x408e3b3878c9f67 0x2c82548c82b1521 0x1a2c590c38d08ce 0x3ad432d50258ea6)) (q (w 0x16c5de50278cba 0x40a60ff8a74977b 0x40ae0a481130301 0x374a816c20514e9) (w 0x157c23c4dd386a6 0x3e962848fa4a05f 0x170c39c85091bf9 0x39d609b8e74a063)))) (q (q (q (w 0xe12819c1430fa9 0xb44326503586a6 0xd44ce5037859a 0x3fc7f950398062) (w 0xed41e0882aa077 0xd2c1a68c86a07b 0x41062cf8aa8a07f 0x39c2821c21d086d)) (q (w 0x90c14f50459c6a 0x3f567ea806ea08f 0x1e32824c2cd0871 0x3b12825c7690b2e) (w 0x53c1c1504d8bb6 0x414639a875ca09f 0x414e2a98db702f9 0x10e282acc870531))) (q (q (w 0x17c71e50578412 0x416602f847a9c7b 0x1e3a82dc0ff0a41 0x1d1c5a8505d8ece) (w 0x417e1e28e7296a3 0xdba830c5931771 0x118c2955063847a 0x419e07f8c82a0cb)) (q (w 0x31663958c5908c5 0xda2834c0730305 0x16423d506b848a 0x41b620d901e80b3) (w 0xdaa837c03304c9 0xd2c1b450718766 0x17a436487aca0e7 0x41de1e28ef8a0eb)))))) (q (q (q (q (q (w 0xa7a83cc66f0535 0x59283dc241063a 0x193a83ec13b01de 0x309283fc24708a6) (w 0x3be2840c27308d6 0x7432750838766 0x421e1c78c44a10b 0x42260b4806b0fa5)) (q (w 0x422e3b485770f19 0x42364c48159134d 0x423e09d81410fa9 0x3a8a848c06b0f95) (w 0x169c58d5093843a 0x102c20388289637 0x425e27e8f8ca12b 0x121284cc02b0a59))) (q (q (w 0x172c709509b8986 0x427e27c86faa13b 0x19ca850c3231739 0x12f44f950a38e02) (w 0x358e2d18d62a14b 0x429e17982f90ce5 0xda414c834903e1 0x42ae1008b18a153)) (q (w 0x27ca2a5c54b0d15 0x9aa856cd7b09ca 0x1cfc51150af8d3e 0x42ce653852ca163) (w 0x42d65aa870b1549 0x59285bc1070f95 0xa7285cc0670282 0x11bc02190bb809a)))) (q (q (q (w 0x10e41e39094a17b 0x43060258ff8a17f 0x430e27e89890a76 0x43160098247053d) (w 0x431e21b81ab0861 0xa640ae9049049d 0x11ac29f415d853a 0x3f82824d08f0faa)) (q (w 0x115c5418855212a 0xe5c1c88430a193 0xe742c150cb904e 0x11446a3851ea19b) (w 0x309426186ce9a8f 0x3d441488c15219f 0x336444b88a319f6 0x215c22b8f8aa1a3))) (q (q (w 0x434e36786729f17 0x34767c484691a39 0x305414c82411771 0x435626185429f13) (w 0x219286bc5f50a76 0x347627e87cb1a3a 0x436641d887f0b61 0x423c2bf88830b61)) (q (w 0x148c24b853f0a76 0x16c286dc4fd0a42 0x3b3429d50dd8906 0x14fc03390baa1bf) (w 0x343285dd08f0faa 0x16444324d0d8b2e 0x14ec7dc861b0972 0x187a870c4fd0c3a))))) (q (q (q (q (w 0x1212549cf551526 0x4fc29f84691f62 0x13f431b90491a8e 0x438e355878ea093) (w 0x13047d980431c65 0x412409f89890a7e 0x3fcc07780fd09fa 0x43962608fb2a093)) (q (w 0x209a873c0ef01fa 0x23aa866c705219a 0x209a874c8fd1856 0xbac13b50eb872e) (w 0x1232876c29b053e 0x24b2877c5b90b92 0x4c2878c8b91c0e 0x43ce6928d2f0066))) (q (q (w 0x1e0c87885b10342 0x232a878c58f0a2a 0x30ac87ac3e90676 0x43d447e50f7a1d2) (w 0x43dc0aa805b17be 0x43de684896aa1eb 0x76c06d834921e9 0x33427e853717e6)) (q (w 0x2e2c4a250f583f2 0x21e4878892721ea 0x13040fc8615106e 0x41f429f816300da) (w 0x15fc68e80cd0276 0x176c82481570a42 0x351c83f90811d8a 0x3472878c4fd0c6e)))) (q (q (q (w 0x351c87880ef1f62 0x13f431b908120fe 0x21e42608836a1e3 0x125c2bf85b121b6) (w 0x436e27e85210a46 0x58c87ad08f1ea9 0x13f429086150bc6 0x1f540338164a1f3)) (q (w 0x1423750fba11e 0x423c87d88590a7e 0x15fc2fb84851072 0x13f42908523092e) (w 0x43f627e852308a6 0x14fc87fc04d0535 0x43b2880c14100ce 0x1f2429f881902b6))) (q (q (w 0x3f427e910121ce 0x20d4662415b81de 0x19143c9870d0722 0x15dc2c0851f0c92) (w 0xe3c444878e906b 0x20a43668cdb21d6 0x439e120876719a2 0x16c2881d049124d)) (q (w 0x42ec43c889b21ce 0x121441b883910c2 0x3e427e85ef0bea 0x439e0ad80ef01fa) (w 0x439c28f86492045 0x439e687815b09fa 0xfa41f38be511f9 0x8f42ed835306e2))))))) (q (q (q (q (q (q (w 0x3a411e8d3b21ce 0xd7c87e80f902b6 0x1e343b583d4a1cf 0x121432488450f2a) (w 0x439c2cf85e30a3e 0x440c69d8d0f106a 0x3bc0ad823d0482 0x43c487e80e901f2)) (q (w 0x41241af84fd1d8a 0x1f84101807082b7 0x14fc0b184c1090a 0xec68e813b20fa) (w 0xfa41168c75152a 0x15fc82489010c7e 0x242429084970b1e 0x13f4291845321f2))) (q (q (w 0x20d631b815b1d8a 0x20e401d8f230a7d 0x31d42fb8a95027e 0x239c1f4822d106a) (w 0x2424264890f16fa 0x163c24b845321f2 0x13f429085230afe 0x41240ad89010c7e)) (q (w 0x37ec0e548359d8a 0xfa41b887c1045a 0x34245a54d1d8c7e 0x3e44738d1d1212) (w 0x3b142ed883501d2 0x56c82489010a6e 0x8b42e58f7282b7 0x2d2e43c85b0906b)))) (q (q (q (w 0x34763d287650f59 0x34ee4b98cbb12d5 0x22446fdc76b1e2d 0x3c8e2cb883713e6) (w 0x9da824c76b0f1d 0x3e44127829d0566 0x207c876507da1da 0x19bc261848521cf)) (q (w 0x43f609d8dd0a1e3 0x440e41b8f231695 0x594260806b1505 0x15fc24b813f0a7e) (w 0x56c27e85210a46 0xee46fd51059d8a 0x1f547c891009bf7 0x26f285dc8152176))) (q (q (w 0x24d449b873f07ee 0x7ba880c92f11d6 0x29420284330726 0x1c32883c3171a42) (w 0x432c1c7866d0ee6 0x441c21c843702ba 0x1fac3e98fb31026 0x38cc660806700da)) (q (w 0x12142d49101040a 0x3bc85d853f01f2 0x163c27e835f01fa 0x14fc26085770bf2) (w 0x56c882813f1d8a 0x204c83e510189fa 0x44263e487d31032 0x34ee4bf8d3b11f9))))) (q (q (q (q (w 0x321c3868df9110d 0x574865838f0cda 0x3ec48838439086e 0x81466087eb00da) (w 0x3ecc3e988132176 0x3f427e853f00ce 0x249c719835f01de 0x44140ad91010bf2)) (q (w 0x13f409f853f0982 0x106c223415d9d8a 0x258c4b983e9045a 0x3e4414e50bb91ea) (w 0x342447e51018536 0x442e1f48a22a20f 0x17e485d873f220e 0x179c07c80e90bb6))) (q (q (w 0x56c762910502ba 0x57600b8dd082b7 0x59426080171505 0x5c0b451058a7e) (w 0x148487c8615221b 0x441230ac4fd0a46 0x148c24b89890afe 0x240a87cc4fd0a42)) (q (w 0x1e2c1b7415b82b6 0x44467d48245221f 0xe243a9874f12f1 0x348485f8436a227) (w 0xdba88accb5217f 0x446612291178786 0x1ac288dc66f0f65 0x447e1b7911d85a2)))) (q (q (q (w 0x44862a184c313e5 0x4412891c46913e5 0x125c2bf90b921fa 0x43f627e85210a46) (w 0x40dc87d88970d61 0x1904585836f069a 0x125c48a8fa9048a 0x43f427e85210a46)) (q (w 0x3ea488889149f53 0x56c27e852121fa 0x1f4c4134fa99d8a 0x1d9c84b8484a1f7) (w 0x2bb287ec5ef0bea 0x43b20adcfa902b6 0x208426388190ce2 0xa6c14f82eb13e6))) (q (q (w 0x34540f0816495db 0x3b140ad80fd00d6 0x3ea62f38ec482b7 0x44161e0824906dd) (w 0x1ec43d9857b2135 0x44463e9909ba12a 0x150c4c382f92241 0x44960ad8902a243)) (q (w 0x249a893c2b307ad 0x4252894c57b16ea 0x6bc037843120f6 0x1f8469091150426) (w 0x6be65a848510c2 0x3f82895c3c921c5 0x130c3a989830806 0x13f429d84691262)))))) (q (q (q (q (q (w 0x4dc0a187d5090a 0x114c27e853b0096 0x20dc0d78b4aa25b 0x9dc1208298835f) (w 0x32d440e909b1a42 0x130c2068fe09697 0x449489681af835e 0x13f429d804b092e)) (q (w 0x11ba84dc4531312 0x1f5442d80d71066 0x1d9c261848510ca 0x244a896c04b0a86) (w 0x44a4896909b035e 0x12c2908497224a 0x148c22989890a76 0x387447141af89fa))) (q (q (w 0x234446d88e5119a 0x1f5486890ca9c3b 0x18dc38680d70fa6 0xbcc1ec8430a137) (w 0xa6413b82b70566 0x1914876806f0646 0x1c3441f881f0fc2 0x11bc06b885910be)) (q (w 0x426e025909b1f66 0x165c49384970a76 0x13f4241857b0b32 0x432e2298989224a) (w 0x2352894d0330909 0xa4460a512fa24a 0x338667086cf1ea2 0x12c29084972251)))) (q (q (q (w 0x44c627e852308a6 0x24dc899c9cb1845 0x29fc6455135926a 0x44cc4bc8753181e) (w 0x6a4690842ea267 0x16c40ff81f50312 0x1f4c3e2840310f2 0x25fc3a581431306)) (q (w 0x4dc89a913312ee 0x14ec02584970b1e 0x114c31f898909fa 0x44c423484c52196) (w 0x6bc29085232196 0x245427e853b1312 0x432e1f98c748353 0x23b46118227023a))) (q (q (w 0x18fc2c78137128e 0x2df449e89151312 0x14840d7912f0352 0x1ae424641a989fa) (w 0x18fc2648944835f 0x30ac4725131922a 0xfa463a513391a2 0x8cc8749137823a)) (q (w 0x28ec89b5139884a 0x2454212913911e6 0x2df42cb912d2266 0x4dc89281a92262) (w 0x125c2c7853b1312 0x148c229863f0a42 0x19ac38641a989fa 0x120c2bd8fad08de))))) (q (q (q (q (w 0x44c60a18dd0a25b 0x41e480651338096 0x44ee08e8a30a273 0x125c898513d91d6) (w 0x14ec4c491318096 0x446c498513f89fa 0xe0c1c484030ea6 0x4dc489826d06a6)) (q (w 0x448a8a0c4fd0a76 0x20944118277225a 0x348442e88211032 0xbac8a08cb5063a) (w 0x5c010829f0536 0x12c24b913f0006 0x208e4c484fd0a76 0x448e09b91351225))) (q (q (w 0x247269dca4b1a75 0x44b649189251d06 0x166438683491a75 0x10140fa4d3b8af6) (w 0x16c405281ff171a 0x12144f988790fe2 0x439c43347f1906e 0x7d2433c29b0cda)) (q (w 0x16c40ff84050312 0x43b440c887b1042 0x34ec3f884c508d2 0x12c09b84fd10ce) (w 0xc8c14d826d05d6 0x448c896829f063a 0x262489880170042 0x13f429d84970b1e)))) (q (q (q (w 0xd4c77241899046 0x24dc874873f023a 0x440a3f8c913125e 0x21ee2cb89f30772) (w 0x208269dc3b92091 0x43b440c888b1bf6 0xbac18e887b08d2 0x5c010829f0536)) (q (w 0x4dc3f89131092e 0x208c0c48b7d0096 0x13f429d85210a46 0x44940d488d51312) (w 0x205433691008313 0x35c2bd88570e1a 0x125c6e88a8308ae 0x308457c48238096))) (q (q (w 0x27aa445c233089a 0x222c4b1896907d6 0x8414f8315122a 0x163c09b88231117) (w 0x13f429d84691312 0x1c343358fac9047 0x57454180d70af6 0x125c2348823002e)) (q (w 0x262427e853b0096 0x205c40a907c9047 0x222c22b884d10ae 0x12c24b858f026e) (w 0x205e0a1815c902b 0x12c24b8823102a 0x20564c484fd0a76 0xe244bf8719140d)))))))))) (q (q (q (q (q (w 0x2492411c3531856 0x1f12411c8231d0a 0x847c8880b0286 0x205c025829d0536) (w 0x163c09b882304da 0x14ec40a804b092e 0x11ba40ac98909fa 0x2a0c42d802120f2)) (q (w 0x12c2a184c310ca 0x205e4c484fd0a76 0x42ec08e83e92161 0x23a2445c42521d2) (w 0x222c48d89251736 0x125c09b88171117 0x205e40a85971312 0x2a0c26185431115))) (q (q (w 0x2df42cb8817002e 0x449446a8189102a 0x14842918497026e 0x6a44c484fd0a76) (w 0x6a63ea91108313 0x3f8240ad13d1269 0x12e4261861d0856 0x205e65a831713e6)) (q (w 0x2e6e234827113e5 0x102c689cd131049 0x2e6c80684c31fc2 0x32d483d8817053a) (w 0x13f429d804b102a 0x16842cf85911312 0x205e18e88169bf7 0x1f8481b8e7d00dd)))) (q (q (q (w 0x11a47c48f551736 0x2d2a73ec5910c6e 0x102c03787e10fbe 0x130c30e8fe1043e) (w 0x205c73e900d0972 0x14ec0258815196a 0x167c2c8898909fa 0x125c48a8dfb0b42)) (q (w 0x228467047df88a6 0x1f8618b8861201a 0x37725a5d13b11f9 0x1f863f08ce18972) (w 0x426c3b983951d41 0x20543f08ce110c2 0x13f429d84970096 0x16842cf85911312))) (q (q (w 0x44bc48a87df08a6 0x205c53b4773a24a 0x234c3efc591092e 0x1f8473388e48fc3) (w 0x234446e88e3119a 0x13f429d85a10b3e 0x13f43ef853a8fc3 0x205e40a89128fbf)) (q (w 0x1f842d0859f0fbe 0x23ac73389368fbf 0x1f86489892f126a 0x377414f832309d5) (w 0x2a0c43680170042 0x21b62c88497106e 0x1dcc3ef87e119c2 0x167c27e853b224a))))) (q (q (q (q (w 0x18fc14a47738b42 0x163c46888e31a46 0x3d5214ac5a10b3e 0x23da3efc04b2066) (w 0x7e42019137182e 0x12e4261861d1fc2 0x14ec09b87df1302 0x18fc2d0858f09fa)) (q (w 0x1c5c16c8d1c8fc3 0x100c1c38443111a 0x130c48f8fe10ea6 0x14ec09b87df1302) (w 0xfc4112858f09fa 0x167c49185a111d2 0x262489282950fc2 0x238c7f188e4852b))) (q (q (w 0x89489b47df91a2 0x1c5c20d83868fc3 0x33861f887a10e1e 0x1f8447d89c711f9) (w 0x23a43ba8ce09bf7 0x1f7c6fd8923124a 0x449431f8453052a 0x167c4c4858f026e)) (q (w 0x14ea14ac7730b42 0x19bc8064ce1a266 0xe0c20187b30986 0x5c010829b04da) (w 0x14ec025813719c2 0x43a41a9899499c3 0x4dc6fd873f084a 0x16842cf89890b1e)))) (q (q (q (w 0x23a43ba8e18932b 0x26544918925123a 0x1dcc14a8ce10fbe 0x163c27e8989224a) (w 0x16842cf8591092e 0x13f429085230312 0xa5640a88d28313 0x3a3b9c28b0d0d)) (q (w 0x2f3c1c348158296 0xb024cac7190eca 0xe1c670c4150832 0x33d43538d009bf7) (w 0x16ac53d4cf58f46 0x146253dc1030b32 0x7414f45198026 0x11a44984d018026))) (q (q (w 0xa546148a7b0ea6 0x4dc39d878301d2 0x14ec0258189019e 0x44943d4898909fa) (w 0x4c00e91389c33 0x165c2a190c30986 0x386449a85ad0b52 0x14ec0258189224a)) (q (w 0x446a70cc98909fa 0x209440d90ed081a 0x340414d8317063a 0x399e0258013003a) (w 0x3fe40d681b3170d 0x449470c8cb51cce 0x13f429d804b0312 0x1b39312)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(12,8412530502476195242009),(17,9076838520244573429910),(18,792726454290980997),(19,8560104494653659848837),(34,9335165015761937146024),(43,13825794191),(44,126457663250575),(66,92369178460297),(67,954862087519273109),(74,544759511306622050728527675525),(78,4422080338314117699579800034803847),(80,563007134804353069),(90,40546078726349731936860903593536077972),(122,1823973793681547270),(153,1031423831812808851),(154,1026939476591943827),(173,50779349004302458756079641),(174,3689691126247949672454),(196,3407744426338527382975780057587732),(198,3357577669831729274895),(201,66196437058138960729112723),(212,21103401209868102256751613842127110148),(215,139104127500494),(217,2141117931408954658150798577292588212891844649),(221,37782510801541033137176588),(226,117110136283270),(233,544759510679549845812714553484),(246,1148557009711014095),(248,1107989973884387367),(302,99517413433477),(314,2140029502325107515398),(317,959372835650085017),(330,7084364944011037999128),(348,220455974060076),(387,8560158541147924627616),(413,106115489857681),(424,1842004136921817106),(440,103366241058964),(445,1139516820744831124),(449,12752044182),(453,382835107532316694),(493,1144031959606591520),(494,106115557081245),(496,103915996954781),(510,1135012671898681519),(511,9408969986663605567636),(512,1135011022027219100),(523,140200686117036),(541,140204712665248),(569,8302007728900203028615),(578,224306412503116),(595,1139529467276435661),(596,139101979844796),(598,134704470204557),(607,544759510679549845812714504325),(612,9335079442971306139816),(613,38387453479846891496267846),(614,2542568099300901199494519804879232591740412044),(643,436900846203305999),(652,468396903785209861),(662,990910679573102740),(664,9002984002601856114836),(666,9261364524272049627284),(673,69827377872990),(674,9187550532977523703905),(677,609138438938087863865838977175),(679,999917878962077846),(682,270245118056046617),(700,68725181653069),(703,52232909922324),(708,9408974512256620175567),(774,1144037465621504206),(777,8117535783463230546077),(778,3579096240098713477140),(796,213861857525859),(801,572024229395554336),(808,1837521980657090636),(810,9335174023512826806453),(811,75264635331574459700412569),(815,1062977070777794724),(818,1071984270166614182),(828,131407277514886),(829,9408965505607322312882),(830,140204444541154),(831,414377898519330836),(836,1148545463832068262),(884,9408979023553902420158),(940,1121530463204942039),(943,1121531562716602584),(944,122609909424262),(945,16712007896),(953,9076843046387410583687),(959,74357940935341591244529842),(960,66498484090639526938181777),(977,139104060407996),(979,53332152991769),(986,1148555360443285679),(991,140203706269886),(992,125355601207437),(994,213856219611140),(995,382835107532316680),(996,216055242866692),(997,218254266122244),(998,106115489833105),(999,213858904293420),(1000,68725651152941),(1001,222652312633348),(1002,224851335888900),(1003,959366236768223379),(1006,3252489),(1007,7121127828872801714200),(1008,68916889154720540321357977),(1010,108312969494662),(1011,1643869942170574854),(1012,140200686092464),(1014,8412724170455587283040),(1015,3318031),(1016,475415222032777015772987162652),(1018,19647221428669554555518988),(1019,3252501),(1021,3318037),(1022,3350805),(1024,1148555359436914878),(1025,3318043),(1026,3350811),(1028,3350817),(1030,3219749),(1031,3252517),(1032,3285285),(1034,84122774159492),(1035,7084238843221471821852),(1037,3252519),(1039,3350823),(1040,216057927548972),(1041,66498041269697066468081716),(1042,217707194990636),(1043,1819486138784964626),(1044,222105241501740),(1045,224854020571180),(1049,549495786166698034),(1050,5132063715993626837453504102244504),(1051,213861052039244),(1052,216060075294796),(1053,220458121805900),(1055,3219773),(1057,20605062363814303500275551198286938116),(1058,3350845),(1061,140204712829133),(1063,3837377657284981891077),(1064,3252549),(1065,3285317),(1066,3318085),(1069,3252551),(1070,3318087),(1072,222657145061452),(1073,218259904036963),(1074,217709342736460),(1075,257521754969624567618824372230),(1076,216060880781411),(1077,222108194734179),(1078,17281992426352749871578017646888099881),(1079,35737349513248),(1080,4021840617514677665836),(1081,3318097),(1083,544472392338743929706584993514618278592562),(1085,170157800757758147670517743929882518585372),(1086,572025876515348512),(1088,3318109),(1090,9335079428127093751968),(1091,15053110685878018850874),(1092,37782953708079925550268453),(1093,477891102111347776324932894748),(1094,127006345101462),(1095,139102919524565),(1097,9408979018054733373590),(1100,3984965149811403989012),(1103,3984965149812410720297),(1106,3837377668281373466665),(1107,1134992872366907445),(1108,125352446599209),(1109,18135842856281024290144260),(1110,18135842856281025699545094),(1111,1026915284316102793),(1216,463924093772251215),(1217,135252682383510),(1218,846776247090651269),(1219,69827377741886),(1220,51682885672982),(1221,6383316631413488566420),(1222,68726255427661),(1223,69825297276990),(1224,108313439240333),(1225,382838957232504857),(1226,1130501373072236638),(1227,1044962122311188649),(1228,140203706269907),(1229,626466878999079603339101806748),(1230,66498963579883003948712076),(1231,51682885394454),(1232,9335115471769868869780),(1233,1148557009912430812),(1234,1148557009039884501),(1235,50583374045204),(1236,99516071190662),(1237,69827377725500),(1238,1067452076055625780),(1239,1067469668241670228),(1240,495453140528439366),(1241,136903761535060),(1242,119307280253012),(1243,119305065365528),(1244,119307280253024),(1245,119305065463832),(1246,1148557009576755388),(1247,8302025742199402438809),(1248,136905573990526),(1249,201766424133708),(1250,1148557007965880501),(1251,1148557007965921461),(1252,1121531562716569813),(1253,1148557007965823149),(1254,119307280056404),(1255,119307280056406),(1256,139104933036248),(1257,572017632124526614),(1258,106115624304809),(1259,1148557009576886460),(1260,689132662241525788),(1261,135802303979668),(1262,106115355779241),(1263,106115489931424),(1264,68009641365164960433545370),(1265,117108257234996),(1266,84122639433780),(1267,136905573990569),(1268,9150274193224595308596),(1269,139103590645948),(1270,139104060145843),(1271,139104663568468),(1272,139104663273524),(1273,3320765255823988736044),(1274,136905574064343),(1275,134154915086422),(1276,16712106200),(1277,16712114228),(1278,16442654772),(1279,1098981675319402643),(1280,1098995419684708499),(1281,846776247359185044),(1282,1148547662922252463),(1283,1139548159443738805),(1284,1139548161054572605),(1285,75264709114048806460637334),(1286,9003024538847128756372),(1287,140200484683926),(1288,140200686010518),(1289,104464947265671),(1290,140202833862860),(1291,1139548159443640477),(1292,139104127238318),(1293,140204713025727),(1294,9335151500565008490670),(1295,105007722922016),(1296,9335025395928627650708),(1297,134153036538004),(1298,105015844151461),(1299,139102986543292),(1300,139101979771037),(1301,119307280253014),(1302,1148557007965823133),(1303,1071984270166769830),(1304,139100368904340),(1305,104465350074518),(1306,17114325164),(1307,6641553030194527731764),(1308,7822144650911939199040),(1309,725165861937872960),(1310,139102985756733),(1311,47834460618772),(1312,68010047053911997807755400),(1313,69825498669118),(1314,972895727280791687),(1315,1139534415481462938),(1316,1139534415682797773),(1317,140199679279254),(1318,46733808001044),(1319,140204444647640),(1320,1139548159779184797),(1321,1144045712428294318),(1322,139104060407987),(1323,106115624149152),(1324,572008835561537558),(1325,118209446723734),(1326,10268893316),(1327,1139516820409262233),(1328,563017030140600349),(1329,121504424476732),(1330,73752924578172770226217093),(1331,707149264137011332),(1332,86321931657350),(1333,7969714102104837128325),(1334,45633759518740),(1335,83023128215684),(1336,53332622934081),(1337,4095636601008770613294),(1338,69823350833184),(1339,69825498456112),(1340,1148557009711120606),(1341,28110661603829374198628358),(1342,2140029502323630850052),(1343,139100905971886),(1344,9002970490152766119957),(1345,3689754181594427990020),(1346,554002134774620196),(1347,136901345706132),(1348,572010484829143110),(1349,990910679572062229),(1350,139100905914525),(1351,3837386693623106936873),(1352,4095636594410358423596),(1353,1010190507854859483463891394592),(1354,99516339626118),(1355,9224471042172615540923),(1356,604186074354943536038968729682),(1357,3837377660034230853670),(1358,12013912236),(1359,139100368904325),(1360,76473634987712128990462130),(1361,414377900465627165),(1362,436895898602479645),(1363,136905708339381),(1364,4612100396326712680473),(1365,572025878327337013),(1366,12953321629),(1367,1013431975908450337),(1368,139104933036264),(1369,4685909894469454929945),(1370,9003056068993060806852),(1371,869299193499615293),(1372,869299193498804257),(1373,8781695134059420057773),(1374,130857454665901),(1375,562985691106377760),(1376,136904768676053),(1377,9298230997419579539660),(1378,9187586561774072807576),(1379,1071984268556165296),(1380,140204578291884),(1381,137997098647612),(1382,136905708339284),(1383,9298230997419579277484),(1384,810733700538114069),(1385,114905475416096),(1386,69825498677280),(1387,106115489980583),(1388,136905708339429),(1389,9187541525778134745284),(1390,136905708339252),(1391,12953551008),(1392,184665178586136593),(1393,468430992873545735),(1394,83015275585556),(1395,563017029805252677),(1396,9335178535360200933549),(1397,134153036538020),(1398,1159772156797833466235783947336243416435589126),(1399,1040433780048076967),(1400,105011884277870),(1401,1099004215777730733),(1402,563009333223923732),(1403,4612172464368527114300),(1404,106115557138606),(1405,7084401004151520624668),(1406,68725651431484),(1407,563003285440069692),(1408,9335151507164830122148),(1409,382843355278901268),(1410,85767611424789),(1411,1098981675319574661),(1412,1098977826827509908),(1413,382835108740366361),(1414,71333560125763489279221905),(1415,9335097462319832473764),(1416,436896998315434013),(1417,864776896871931929),(1418,69825297104947),(1419,47830903496724),(1420,436900846605959197),(1421,563003286043729945),(1422,53332152623124),(1423,140204176163009),(1424,74356280566222827522080855),(1425,414377900465430553),(1426,122602056810528),(1427,81915763957782),(1428,1148557009711120574),(1429,88516524711956),(1430,8560320698775009263749),(1431,572010485164728352),(1432,238708374114467845),(1433,117661570228391),(1434,62870636653085369849487502),(1435,68725651243059),(1436,563000534983155732),(1437,572025878662783005),(1438,135252682129459),(1439,7674624745369370738828),(1440,8449599696438547349637),(1441,454896551270359060),(1442,105011884302433),(1443,9003002017000365522965),(1444,604181237950603217833564741682),(1445,9372085499666247958556),(1446,9224480056518695886995),(1447,1121531562716471449),(1448,1121530463204860057),(1449,9335025395928627650713),(1450,382841706011574301),(1451,69825498619933),(1452,121506840191070),(1453,999917878962200729),(1454,53332488675393),(1455,53199193175658590463164552),(1456,9298023808193998979227),(1457,292766963879641105),(1458,7084252354570109820981),(1459,69825498677313),(1460,572025878663045185),(1461,623995531359238162279860240532),(1462,53332488675360),(1463,9002984003701568995476),(1464,562985690770677785),(1465,69827176415297),(1466,69827176357953),(1467,572025877857533981),(1468,486445941139071012),(1469,140199679328406),(1470,562997787881611284),(1471,562997787881807901),(1472,130857454641328),(1473,136901815607460),(1474,16711983285),(1475,69823350931488),(1476,16980123808),(1477,562996688168656916),(1478,2878034374362090676251),(1479,136905708282069),(1480,16712106215),(1481,139650863194285),(1482,117657945956485),(1483,16443228326),(1484,74357239914028594649227462),(1485,2089311044680134223620899460161575),(1486,292763116058705949),(1487,9076811514592278274246),(1488,118761685827731),(1489,118207634522244),(1490,9408708777335462297748),(1491,1062976519612530855),(1492,1148555359034204353),(1493,74357239909522245437104278),(1494,79167588868105),(1495,140200686035104),(1496,25691813696313195137073177),(1497,9003038032051945513128),(1498,135253286338695),(1499,1098981675319353478),(1500,38387490413869084560539692),(1501,16711999704),(1502,972869339471618183),(1503,73752444805181622010978437),(1504,106114684551325),(1505,12953493664),(1506,1013431976446255264),(1507,1013428677844263072),(1508,74357424264355398253084825),(1509,9076838540034976899143),(1510,105011884302430),(1511,105011884277854),(1512,972865490711134341),(1513,136904701649049),(1514,1107991623152033952),(1515,139102516584605),(1516,9334921795536622862404),(1517,127006345150639),(1518,106114684674208),(1519,140200686010534),(1520,609134509597110200597730304150),(1521,9076811516241478590614),(1522,140202632167596),(1523,9076843046387409870919),(1524,126451958226985),(1525,139105000005820),(1526,8302003195060381991048),(1527,69827377684542),(1528,121510263562405),(1529,69824827531286),(1530,9408911461310067622054),(1531,140200685936800),(1532,124807187701924),(1533,1148555360443621598),(1534,140200685838489),(1535,1062963874222170272),(1536,127005539614855),(1537,9261364533069014925476),(1538,1144019871287713966),(1539,9298023808193663434908),(1540,1031423832416747653),(1541,135255970693295),(1542,140204712542383),(1543,135252078354582),(1544,1139548706582134934),(1545,130855843790957),(1546,495453140528439334),(1547,127006345175190),(1548,53332421550148),(1549,10066845735),(1550,572025877857574941),(1551,135251876954175),(1552,106114617442454),(1553,140199880654998),(1554,544992186539229222),(1555,69827377684545),(1556,76775866442597092035838100),(1557,140200686035094),(1558,140204712632501),(1559,1148553160883183793),(1560,16711876789),(1561,136901949825159),(1562,1139534415213011092),(1563,139101174472878),(1564,562996688168853533),(1565,117108257235078),(1566,1148553160883159219),(1567,9076870068535266418886),(1568,73752444949314401467441285),(1569,9113664467040757555333),(1570,69827377872958),(1571,1148553159809417388),(1572,138548934615101),(1573,9335115476717939490980),(1574,1148557009710751925),(1575,16712007861),(1576,69827377766429),(1577,571992890360987677),(1578,2109620692289712716710386317246500),(1579,222657480679500),(1580,68916630981380948010377385),(1581,1098977826223325317),(1582,1139510222869659781),(1583,92919940923524),(1584,1013431976714764495),(1585,1148541614803321039),(1586,117112149426308),(1587,140203236540585),(1588,1139540462392541341),(1589,1148524019664150688),(1590,139103321989265),(1591,9003002017000365129797),(1592,131400163344446),(1593,73752887684684622807072900),(1594,564567155771003225575670390932),(1595,4612172464368527310884),(1596,3136320334185749331972),(1597,1121517267924459668),(1598,56826191711672146827321412),(1599,1148557009576493229),(1600,9076766473646993752159),(1601,382843355748802580),(1602,16711868629),(1603,31131979875570177766735876),(1604,1148557009710989502),(1605,9335079442970970595496),(1606,869298093987987519),(1607,9261373529272213880982),(1608,144131132672245765),(1609,53332488708128),(1610,572010484694515741),(1611,572010485097168925),(1612,572010485097603104),(1613,727940178934465571109608914950),(1614,1148557008100319422),(1615,139100838273117),(1616,53332421550112),(1617,106115690897505),(1618,46731391868947),(1619,121502545199136),(1620,1148540514956067020),(1621,4501496501875354673202),(1622,609133602644441519251971555463),(1623,1139544860908814523),(1624,140200686034967),(1625,25389360799403214108672004),(1626,69825297129531),(1627,125358017388709),(1628,8117540287063797440645),(1629,1139536614907093149),(1630,121501739794452),(1631,69827176415291),(1632,1787975784061992985),(1633,544759510679549847462585974924),(1634,117268165960611931365933084),(1635,53332622934041),(1636,134702322122836),(1637,68725651243067),(1638,68725651234845),(1639,14429642884),(1640,69827176046639),(1641,69825296998447),(1642,468430992672219143),(1643,68723839295520),(1644,468430992873758767),(1645,69826370846779),(1646,140204712566957),(1647,309510701893295798951851851801),(1648,12953575596),(1649,81915763957768),(1650,405368501919383568),(1651,9335115454169695895584),(1652,118210252152982),(1653,127961125034878453847724438508667156873220),(1654,122604070346814),(1655,4575283472122610548780),(1656,4575283472122811891761),(1657,9408979025202096021672),(1658,626464157735272228321751769156),(1659,2361444477154332344336),(1660,3984965149810598518789),(1661,1639378441399271473),(1662,3099395315889243996164),(1663,3099395315889445421062),(1664,468400752277233669),(1665,563003286044188704),(1666,1071986467646316689),(1667,4575283473772683313201),(1668,140202632290485),(1669,468430990793400358),(1670,68725584339004),(1671,563007134804648013),(1672,68725651284027),(1673,3763397025106856566790),(1674,382828510462550021),(1675,486445941273698340),(1676,11510708177673530382704159784512483238466725920772),(1677,200664764760108),(1678,626471413061253009550160543838),(1679,3837386691975785865248),(1680,1819489987478298665),(1681,869298644079050780),(1682,139101174407316),(1683,571992890025566240),(1684,1148545463832150192),(1685,486445941273698372),(1686,1108013067185963183),(1687,139101174407332),(1688,37480722140567033904218156),(1689,468429892825489444),(1690,140204712902837),(1691,2515249074903823188992562502352900),(1692,9003002018100078477460),(1693,68726725025851),(1694,117110941851805),(1695,3431436709216217350150),(1696,140204712886453),(1697,9408708771832266457120),(1698,9408947493957323702462),(1699,3837377684775725842509),(1700,140203236507838),(1701,9076798002144061571204),(1702,1148555360443547820),(1703,73752518749803148616515732),(1704,292768064599228445),(1705,752158315127275528),(1706,314465183056012789434441646124),(1707,302085782737004513073710735381),(1708,50583642480708),(1709,69826371108929),(1710,76473561164703735578198173),(1711,1148553159809441964),(1712,131400163344478),(1713,563003284902903825),(1714,563003286043754525),(1715,140203236270255),(1716,139103590383803),(1717,1139548161054310573),(1718,12953534641),(1719,1139548157161939118),(1720,1148557006153965749),(1721,9187505472788638302376),(1722,1108012515215138985),(1723,959366238379032733),(1724,1148554810553598168),(1725,4362461201),(1726,562985690770808864),(1727,3837386693622905561120),(1728,130307430326404),(1729,1468220762757849127),(1730,4021840609817492029444),(1731,269901155104287026273338302525),(1732,468430992672694351),(1733,1107989973884592297),(1734,130300517253180),(1735,1148538315999994054),(1736,563017030878896181),(1737,131407076188294),(1738,14966907031),(1739,119859250946199),(1740,136905573982361),(1741,436900846606229533),(1742,9187451443338951557268),(1743,140204713033900),(1744,122604070322238),(1745,76473782561664169179316385),(1746,1139548161054646492),(1747,76775866208406612676558998),(1748,16980582616),(1749,139104932864153),(1750,9335065929974743072916),(1751,139105000005852),(1752,121504558719036),(1753,136904298635417),(1754,140203236270257),(1755,126457663250569),(1756,609136020865042665328319053961),(1757,1044961021591658672),(1758,9076770959651415163015),(1759,9076798002144061571225),(1760,104465349918855),(1761,139102986404013),(1762,7969808679346279424133),(1763,126458804101254),(1764,609136020532996765652402487430),(1765,74357424381469331744276614),(1766,761196308224704647),(1767,972865490711117959),(1768,3689691126247949647876),(1769,8412674663849263308932),(1770,73752887527039391577047172),(1771,959370086871089300),(1772,7121298993149721706653),(1773,9003056068993060610221),(1774,53332153073729),(1775,9003074085041173471396),(1776,9076770979996407218326),(1777,1035953266741813289),(1778,9076834016644946051240),(1779,77078245480474284438044850),(1780,16712122597),(1781,17114800357),(1782,1139540463198052540),(1783,106114617499709),(1784,125906229502109),(1785,1031423832416821381),(1786,972895731307823239),(1787,563003285842878496),(1788,563000535318634528),(1789,1107991623152009366),(1790,9003002018649834406021),(1791,9187469459386929922181),(1792,238708374383042582),(1793,4685909891720541642781),(1794,53332488675357),(1795,1013431976714305681),(1796,1031427680908943508),(1797,140204511650014),(1798,1148548761964372158),(1799,140202833731774),(1800,8523368657784919343254),(1801,1139540462862344349),(1802,1139516819939500185),(1803,9335178535359059861661),(1805,626471412802998606266216390804),(1806,45943830283361617287807000),(1807,9335065929974743187604),(1808,544758906216522944908151144581),(1809,9076770979996205965462),(1810,1121518367436087446),(1811,5152341173534926822957440892027030),(1812,6235720156976914792593),(1813,292768063391268881),(1814,1121499673456427156),(1815,136905574113496),(1816,8302034753246813757597),(1817,47833118089224),(1818,9076798002144061571207),(1819,53330676531248),(1820,1121518367436087431),(1821,1139547610493419735),(1822,9076770979996205637767),(1823,1013430876934611104),(1824,17114800359),(1825,139104127328388),(1826,14314894102872073764880),(1827,9335065928323797557396),(1828,1130525566757953671),(1829,8449478080004202143892),(1830,1062977069368484009),(1831,968373436022988947),(1832,9408852908468806017232),(1833,9003002018649833898131),(1834,1071986467646464175),(1835,9408852908469007302810),(1836,140201759989950),(1837,74357129233564152391417988),(1838,1139544861982818515),(1839,16711876777),(1840,9076798003793396162695),(1841,9187469458837173674137),(1842,126455112474729),(1843,21103604036438507473359639847131848709),(1844,1062977070777794597),(1845,1062977069301235887),(1846,1117020816129425449),(1847,436884902144081949),(1848,609136020754362200886062203014),(1849,69825498456124),(1850,1107983376008601623),(1851,9076798003793396162710),(1852,1148557008301646017),(1853,8302007697010741919892),(1855,1044961020786090148),(1856,968378385436033174),(1857,140204712960220),(1858,140200685912214),(1859,9335065929974743187652),(1860,1148557009039925461),(1861,127005539770518),(1862,959366238378950809),(1863,1144037465621381325),(1864,136904768659609),(1865,69823350874141),(1866,1139527816666587289),(1867,139104932765849),(1868,139104933036263),(1869,626473226745202394264494555204),(1870,125906229469332),(1871,1139516820744937641),(1873,562985691710398496),(1874,8301958157414907936913),(1875,136904567349401),(1876,1031427681311695017),(1877,9335115477817450897565),(1878,127005338443912),(1879,127006345150630),(1880,9408911461862038323398),(1881,1837528577726980174),(1882,887308094182588581),(1883,88859885128367218314510342),(1884,1121513417351659677),(1885,1842018980395655174),(1886,9335178535359059845294),(1887,29139004497942),(1888,563017029805056045),(1889,69824827506713),(1890,51682885672985),(1891,614085967227608350223638904980),(1892,1013431976379072665),(1893,563000534513369133),(1894,1468229559052197894),(1895,27203819656181702929203204),(1896,572010484829167638),(1897,563003286044188737),(1898,563003285574426689),(1899,69824827367446),(1900,1031423832416788613),(1901,35735805804564),(1902,105007723020320),(1903,136904298913973),(1904,1107991623152033961),(1905,562985691710226461),(1907,292749920375586836),(1908,35738289143837),(1909,68723839320093),(1910,563003286044024861),(1911,1148541614467629209),(1912,103912372183072),(1913,106114617516182),(1914,69824827367449),(1915,41543364870936887066560756913188044951),(1916,69823350931481),(1917,1067410293070250020),(1918,184665178586120209),(1919,972895727750684807),(1920,1148557009576632508),(1921,1098994319703179412),(1922,136905708437673),(1923,9335097462319832539309),(1924,1148557009174192318),(1925,140204712976574),(1926,125358017388679),(1927,136903627546777),(1928,130306356584580),(1929,572025879535558743),(1930,563003285574426644),(1931,110016861820443817507520556),(1932,1031430430090764457),(1933,122606351818844),(1934,53332488675353),(1935,7121298999746992775313),(1936,563003285440184340),(1937,2535548816574977482903601574953004),(1938,106115624206397),(1939,16712106216),(1940,9335178535359395365021),(1941,9261364524271848161428),(1942,9408979023550479843517),(1943,1013430876934627488),(1944,105181121517887267174752284),(1945,53332622835737),(1946,4685909891720273322016),(1947,436884902009765913),(1948,136904768757975),(1949,4612122914324513988628),(1950,139095536541757),(1951,9372008966515296960686),(1952,116561924366501),(1953,1139538264174731440),(1954,1148541614467260561),(1955,544758907139085345617897300116),(1956,69219305180665321144688788),(1957,1148557009912430780),(1958,544996034964398118),(1959,544992186538844167),(1960,544994935452770340),(1961,436900846605934617),(1962,1837521980522930254),(1963,83572547723273),(1964,4464575992129231691817),(1965,1148552610657870031),(1966,454892702778163205),(1967,3837386660635610390535),(1968,136905574064281),(1969,9335065932722111774748),(1970,139104933036201),(1971,75566940623003356736667826),(1972,2990417),(1973,626471413061271037147977580700),(1974,139104932864213),(1975,47833453633555),(1976,16712106153),(1977,614086269754247217548077826200),(1978,99516071207061),(1979,761192459464155268),(1980,9408979022453182972082),(1981,139102986346669),(1982,139103322218702),(1983,1148557009711169761),(1984,1324083581899038729),(1985,423386199231766547),(1986,9371702663459204046949),(1987,255042852133805447216663412740),(1989,1010196854678464927274843602948),(1990,563017029335531597),(1991,15717068780756244143063044),(1993,8301994206003068993669),(1994,117110136447109),(1995,572025878662840349),(1996,604183656060510382628975837316),(1997,139652338819167),(1998,1035951066376331360),(1999,85771571437601),(2000,9408852905719624155286),(2001,1013431975707672733),(2002,1139534415213011140),(2003,1148544911525953705),(2004,53332153114649),(2005,67103352950413652806238343),(2007,69826371051545),(2008,50033618206745),(2009,3763487110841554223108),(2010,382838957635182617),(2011,1022438075987951764),(2012,53332622811168),(2013,1008928926910300366),(2014,1121515609998917656),(2015,9076870068535265902742),(2016,191870819483724),(2017,307037240588872628475169177628),(2018,345768926617067603884948835995023912353942),(2019,423372451980943379),(2020,222852783929048799819505975313),(2021,222853690697250030531020988462),(2022,16980582632),(2023,5476483349289677751891024563798022),(2024,901257829137551587253078556713),(2025,1139548705978130582),(2026,885524789128048197636),(2027,1475820599486753849348),(2028,247606143699950350403966746630),(2029,7969754634501483577489),(2030,1148557009912447198),(2031,16980582569),(2034,122060287959187),(2035,454892702778335252),(2036,1044931881915957381),(2037,954848886466486293),(2038,8744747577974843482260),(2039,71939646596761015184359593),(2040,118211661512857),(2041,47833118089236),(2042,864795044384989340),(2043,1787942797505085444),(2044,15717068780757343856017412),(2045,1783478785128718412),(2046,1648378493358686257),(2047,1148522370128224406),(2048,562996686692458525),(2049,9408965512754617893036),(2050,8117526774614708363397),(2051,3726656680787848798228),(2052,117661570228361),(2053,9076870067985376362662),(2054,3763541157889266212870),(2055,1108003717779865753),(2056,972865490711109768),(2057,9076901588234025877654),(2058,5608458739295711297553),(2059,13745371881480),(2060,382835107062530056),(2061,972895727750684808),(2062,7969952794534355206277),(2063,1148555359906750654),(2064,1071984270166507591),(2065,69827377856604),(2066,589329282504707858800415850583),(2067,604186074354943536044875022504),(2068,69823350833181),(2069,7969961830870668173448),(2070,69823350833177),(2071,9187491977934352736390),(2072,9335065929974877429893),(2074,135252682383526),(2075,468429893160902701),(2076,66498963746517840032841861),(2077,391859901187923993),(2078,1842007985816510510),(2079,31131795439656287464644612),(2080,4612122914324849532953),(2081,436884902143983641),(2082,74357424408491479600349390),(2083,3837161484502867968005),(2084,68726724984891),(2085,68726725238869),(2086,122601385664537),(2087,118210252030105),(2088,136905708208309),(2089,40878426359450087458638480498427609236),(2090,2109625631959061982451268512268292),(2091,35738154827793),(2092,126457663250599),(2093,414377900465627161),(2094,69827377856572),(2095,572025878662881333),(2096,2576175538225075449395465706487852),(2097,90713736257556),(2098,604183656060523895077528502404),(2099,382843355748802585),(2100,7969714099905612619911),(2101,454896551270432809),(2102,1148555359906750657),(2103,810742502202318997),(2104,103907406004244),(2105,32989308690468),(2106,572024229798355023),(2107,572025876515299353),(2111,3837377684775725506565),(2112,4464575992130506661895),(2113,103912372183065),(2114,3837377684774584492037),(2115,572025879535263803),(2116,122405252013124181435760646),(2117,68726725271643),(2118,3468402264857574121497),(2119,1842020078028251140),(2120,14646899455855209553926),(2121,4612122903329531928601),(2122,1819524072808636460),(2123,563017029469773901),(2124,8117540287059636330629),(2126,1139540463197888669),(2127,1071986468787191953),(2128,2398315442904628437009),(2129,554003234286264358),(2130,33551012273072582468943916),(2131,468430992672546863),(2132,4989943225051794797356529043709988),(2133,53332622876701),(2134,240187571441019951737509085201),(2135,8596993480850920480900),(2136,125906699329684),(2137,65289853454952273038524448),(2138,436895897461628957),(2139,14647097629632178044934),(2140,391835709247488007),(2142,98531291680769657035685929),(2143,122106193546838133239447581),(2144,21460351885657318893985796),(2145,232759024658408804971605827588),(2146,3837377657284981858309),(2147,292768063861006357),(2148,21103725745757153064187735750503399428),(2149,564567155512712779746717704340),(2150,1000283964893958988116212998162),(2151,906210194384828244073138995238),(2152,67793183675686473214771921759121055785),(2153,906210193757602914019672703014),(2154,572025878461669447),(2155,572025877991931983),(2156,37480242601799905253621788),(2157,2515256504055548257719871319736324),(2158,105181121531399714988720156),(2159,98531217857769513719308294),(2160,14610258207224705490976),(2161,563017030409093165),(2162,3763563672035219521540),(2165,1819488887564034066),(2166,88859885123832280323784710),(2167,123709890871453),(2168,18445148034966666791827868406056550406),(2169,76472380379406792505098386),(2170,240188478356786131135161884676),(2171,8265141250254175191136),(2172,3689740674640413638676),(2173,2140056527769685770244),(2174,15053115190025522962517),(2175,3837242545447534395399),(2176,722988418703555085364703068164),(2178,454899300049461268),(2179,8191223662971395751964),(2180,2109623168772852078073469579870212),(2181,1098984424098472084),(2182,310765968152494085),(2183,4612176961917619044372),(2185,801732003204415590),(2186,122106193677446370723889181),(2187,292763115253374996),(2188,3726535066004918345748),(2190,1639378441399271485),(2191,110016824868395679249367060),(2192,314474552378742798596153229356),(2194,6198651001501764984857),(2195,95509714830349899919646748),(2196,27204041026120535813177348),(2197,563017030409134125),(2198,8117378109642684268596),(2199,6198790622437203173461),(2202,66498004443762913459535936),(2205,139100368904345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755731,get4 s2755731 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755731 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x292c009801d1aa5 0x44d42d683532186 0x24dc4c481370b1e 0x39f61a98a4a9c33) (w 0x38763c18e1d1696 0x21ea750ce7d12fd 0x444c234866d20fe 0x3a842d4826d06a6)) (q (w 0xc5c18e826d1c3a 0x4c00e8d010536 0x14ec4c481372186 0x2fc0374e1d89fa) (w 0x101413b8d21053a 0x131423481f50812 0x1f6c40c8a7b0972 0x6c40d387c90fa6))) (q (q (w 0x33c70e8103035a 0x262427e853b0096 0x44940d98e19034f 0x2d2c47241b18312) (w 0x1dd450b88cc8367 0x4dc73e81b2942f 0x150a53dc1371d42 0x2d2e2d4859721e2)) (q (w 0x386614d804b11c6 0x348c47d90b10fc1 0x12c2c780e91696 0x4c00e8e190536) (w 0x14ec1af81892186 0x3494892898909fa 0xd7c0d8818901d2 0x13f428e8bd88fc3)))) (q (q (q (w 0x6c43f085ad128a 0x44520d8c35f0312 0x1f4c49387e183fe 0x3fe4067853b0096) (w 0x12c0d8851f003e 0x6244c484fd0a76 0x20925a5d12506be 0x33341e98bd985f2)) (q (w 0x348e5bb8543130e 0x349270cc3191049 0x2d2c1af818901d2 0x3b9669188e29c3b) (w 0x43b433785431289 0x408c4a24f898522 0x3e2414d91010c92 0x4dc119817b00c2))) (q (q (w 0x13f429d804b0a3e 0x1f445ec4f899312 0x25a42a18987199a 0x2ddc4a24bd99f12) (w 0xa7c11e83710766 0x4dc119817b00c2 0x3e2469189689f13 0x1f2440c835f17b2)) (q (w 0x1f2c77287d31026 0x262427e853b0096 0x12c7fc8b4b1c3a 0x33c28f853b003e) (w 0x3a489284fd1312 0x6c60d8835f0312 0x2d2e11f83c106dd 0xdbc14f84271629))))) (q (q (q (q (w 0x2f6600b802106da 0xf0414c82f71049 0x103421887b306ce 0x3cc3e587d31a42) (w 0x2f640d44d23820e 0x6a62918b4b092e 0x399c7fc87d30fc1 0x244c65a80cf0096)) (q (w 0x14ec0d891250312 0xdba3f0c98909fa 0x32fa5ecc23f058e 0x334c4124cbf8ede) (w 0x1db42424e1d97b2 0x399e3d987b10986 0xa7c384903702b9 0x209411f836d06de))) (q (q (w 0x32fc70e8e670822 0x1f2c2908523092e 0x13f429d804b0faa 0x27ac4974e1d9312) (w 0x1db426190d89dcb 0x115a7c4c7b10f66 0x2d547c4909510aa 0x8fc1d98ee51f23)) (q (w 0xd341b6836b048a 0x163c3c1853b1c3a 0x13f42908523092e 0x24bc1d989ea9dcb) (w 0x90c22981a906de 0x148c2c78ee50006 0x13f429d804b0a42 0x32d46914ee59312)))) (q (q (q (w 0x13f429d804b124e 0x1f863f08ee51312 0x22620d8c1b11229 0x3744691c245223e) (w 0x225c2908523092e 0x13f429d804b0faa 0x8cc56f4ee59312 0x227c79e88a49f5b)) (q (w 0xfc47d64f3d8a3e 0x8cc5c44fad91da 0x3f8e05f8fd49fc3 0x40ce3f08fe1225d) (w 0x114c1b6834d1dc9 0x41e627e8523048a 0x262412181431dc9 0x306c58a4ee58f06))) (q (q (w 0xdb41a6815d0536 0x12c09b90791dca 0x125c3c189890a76 0x306e27e85210a46) (w 0x4144798a3b1711 0x40cc21288db1836 0x1f8689287e10362 0x125c29d8f911269)) (q (w 0x306e27e85210a46 0x306c2cb83bd2241 0x8fc70e834d06d6 0x125c29d8243048a) (w 0x306e27e85210a46 0x24d42cb83cf2241 0xdbc1a6834b0352 0x14ec0258c1b06da)))))) (q (q (q (q (q (w 0x148429184971312 0x50c4c44c1b89fa 0x150c2cc83d69dcb 0x20f4876866f1736) (w 0x2f6441287cf1036 0xa6c14f834b05d6 0x90c00b836d06de 0x125c4c4853b0096)) (q (w 0x3e4627e85210a46 0x10947c88ee51c39 0x165c2c14c1b9836 0x3e340f384c310ca) (w 0x25143b389870a86 0x306c08380f30f96 0x262427e853b0096 0x244a0d8c7e10362))) (q (q (w 0x349446841e7852a 0x43ac2618860852b 0x1f863828b150f5a 0x20945cd881b21d9) (w 0x77c30e4c1b8536 0x19bc67287b31dcb 0x12e477250339302 0x207c41c8ee59cce)) (q (w 0xc7c81990ed1032 0x334c2ce8cbf1836 0x340414d851f1832 0x430c009801f003a) (w 0x13f429d804b2156 0x6c489281891312 0x30664c08a829073 0x40ce3b7838f0f61)))) (q (q (q (w 0x41ee2ce85912019 0x41ec26190c91085 0xd341b58c192066 0x12c121823f1c3a) (w 0x148c55289890a76 0x167c83c859d0b22 0x3872421c4fd0a42 0xdb41a681a91f22)) (q (w 0x14ec02585211086 0x3d520d4c98909fa 0x399a421c59d1dca 0x186c30b81df0922) (w 0x6a475d88430a3e 0x262427e853b0096 0x3ac20d4c1b11072 0x6c634b86d10c76))) (q (q (w 0x125c12182451ba1 0xa7a70ec04b1073 0x20946908d7b1faa 0x3b9602587cb0fa6) (w 0x1fbc241857d1f9d 0xc8c213842d1836 0xa6c14f82eb1a42 0xdbc1a58ee5002e)) (q (w 0x125c5a58e1d06da 0x1e2c3584e1d8096 0x225c6e88899206e 0x148429184970faa) (w 0x262427e853b0096 0x3e461b6870906de 0x20f42cc859707ad 0x2f6417587cf1836))))) (q (q (q (q (w 0x3e4400b829b053e 0x20e41b6836f0696 0x148429184971c3a 0x262427e853b0096) (w 0x21fc42984569073 0x18e27c8c4970b62 0x115c541884d08d2 0x125c7c887890e1a)) (q (w 0x1bc27480be9f23 0x50c41c5079853a 0x20e689281891312 0x10247ea8209085d) (w 0x1f2c6908825053a 0x10141d0507d8fa6 0x1c34435866d20fa 0x1f4c27e857b0afa))) (q (q (w 0x8fc122810701e6 0x41f284dc36706ca 0x3a0c4a3507d990e 0x2292864c93f2177) (w 0x1d3c1c650e7a23a 0x16a42cb8864a1d3 0x43c651a90e8a1d7 0x23d270cc31f1c31)) (q (w 0x23b2881c9630b96 0x41f2888c93d0b96 0xd2c1b18d2105a6 0x5ec46a51158fa6) (w 0x3d8e7b1892ca237 0x237447a8bfd125d 0xda41a48a4aa23b 0xa641368989026e)))) (q (q (q (w 0xbac7ea829aa23f 0x44863e588251c32 0x9da839c3bd20e5 0x20ce15b83951066) (w 0x2092891cfd521d9 0xa72898c4050812 0x7d404f82f51faa 0x10bc1db81a5104a)) (q (w 0x44ce3e5913103fe 0x44d63b583bf0f25 0x44de4938c2b1229 0xa64218840904ed) (w 0x44e61a583631a42 0x44f636790a30741 0xc5c69081d71f66 0x10c4219847f0522))) (q (q (w 0xd9c84d91310b62 0x1f4c3e5823f06ca 0x220c45180cf020e 0x426e082804b1d76) (w 0x10e286ec47f21b9 0x19b4104870d06c6 0x44fe14f82991faa 0x44c41da834b0741)) (q (w 0x15f489f831d1a42 0x45063e987cb0af6 0xf041da8d2120a9 0x127c24e911506d2) (w 0x3ecc3e991410b62 0x41427e909b21ba 0x12c0838ebb1106 0x41246905055819e))))))) (q (q (q (q (q (q (w 0x426e89886af0862 0x426c11f913906d1 0x34342d4848508d2 0x1f4c3e59055078a) (w 0x1f2440c8ebb112e 0x4156067804b020e 0x34cc1e283c10d61 0x4154122889f114a)) (q (w 0x12c75d88970a3a 0xa440eb913ca0ab 0x41f42188433056e 0x8fc1b283672262) (w 0x3b9283ec0cf0f96 0xda4772c3c1076a 0x126c7d9907d222a 0x41c6e8847f0932))) (q (q (w 0x12c75d88a3019e 0x44e4690913ea0fb 0x3b941b487050696 0x415428f907d048a) (w 0x1f2440c87d309fa 0x3b96067804b020e 0x415617982f503e9 0xa6417782ed03e9)) (q (w 0x104c7e7507da0aa 0x77c17e4fcfa0fa 0xa747ea809f20f2 0x7d284dc7c90fb6) (w 0x386417782ed0442 0x201c412909b05df 0x426e3e587e30116 0xa5c27480bb064d)))) (q (q (q (w 0x6341d081df20f2 0x19b4335909b056e 0x22c2bd857d0e1a 0x1f2c41887e30b62) (w 0x43747d987c90fb6 0x77c05f418d8096 0xa747ea809f05fa 0x1c3433582ef013f)) (q (w 0x221c6438825031e 0x12c3e588070ffe 0x75c7f1829c85df 0x1c341d0866d03ca) (w 0x77405e42fd8096 0x30405240bd8442 0x19cc14980bd03ea 0x1fac17e8701073e))) (q (q (w 0x12c7d987cb100e 0x19b414e40c1856e 0xe6c05f870d1faa 0x1b3c06081df03d2) (w 0x30615b804b1f66 0xe820eec2b721a5 0xe820ebc1df03ae 0x75c05d81e903ca)) (q (w 0xa5c0ee8701064e 0xbbc15b80c10522 0x120424f84930177 0x8fc1b28367031a) (w 0x1f2c41888a310ea 0x12c44190dd1f66 0x448414c40c1819e 0x1ab4169418d990e))))) (q (q (q (q (w 0x75a059c0b303af 0x3f5405981f5015e 0x8847e740af853e 0x104c05780b39c32) (w 0xd2c1b1818d0566 0x1f2c40387eb108e 0xe3c0fa40af9f66 0xa6405b80b11c32)) (q (w 0x1c34433866d1faa 0x15ec2be80af06d2 0x43747d987cb0b62 0x63405982d2815f) (w 0x211c1a58363031e 0x1f2c40387ff0fd6 0x1c3433682988167 0x75e1eb8887058e))) (q (q (w 0x2c605b80b103e9 0x219c3368fd50532 0xe541c783930e1a 0x2cc1b481d7016f) (w 0x2bc240849f093a 0x220c86e8fb30182 0x33c3e58841112e 0x2f482a40af8096)) (q (w 0x1f2c403809f0526 0xbb41108cea813f 0x63c412809f1c32 0xd94045870d0ed6) (w 0x201c3ff87e3047e 0x446a045c0cf0f96 0xa6413b905503f2 0x1f2c3ff818f1c32)))) (q (q (q (w 0x43b47ea8061026e 0x14ec02587c91032 0x22c839898909fa 0x12e4261846910d6) (w 0x2bc2d4859721d6 0x1f4c3e58ebb01d2 0x3b9402580cf020e 0x4144c484fd0a76)) (q (w 0xd9c3ca80ba8117 0x20c4451823f06ca 0x33c0258fb30f96 0x6341e781d6813f) (w 0xda405b87cb1082 0x126c7d9809f0166 0x11fc24084910932 0x3aec045851f1ba2))) (q (q (w 0x3b94067804b020e 0x4144c484fd0a76 0x3ecc3c590dc8117 0x147444f8a8f114a) (w 0x3aec4418107020a 0x447c8938276813f 0x43b47ea8e190532 0x3b944a382451082)) (q (w 0x41c3e587c91032 0x12c0d4808b020a 0x20e44c480cf0a76 0x447a057c4fd224a) (w 0x3d440c682d10596 0x22c0838947048a 0x33c29d804b0352 0x13f489288391312)))))) (q (q (q (q (q (w 0xd8c3c3870c8167 0x31dc70c8641223e 0x2cc87680af1faa 0x27c28f8947048a) (w 0x41c3e587c91032 0x14ec02581a90116 0x449441c8989019e 0x2c47ea409f89fa)) (q (w 0xe3c1c98a9b0536 0x27c1a583691066 0x1f2440c808b048a 0x33c0d49125020e) (w 0x13f429d804b1072 0x3544690408b9312 0x1f4c3e591332262 0xf1c21c409f83fe))) (q (q (w 0x7fc04f80af863a 0x14ec02580cf2186 0x245204fc98909fa 0x27c00f851f034e) (w 0x13f441c81a9224a 0x7f40fa409f8116 0x30547ea82f905f6 0x62c7d98c87053a)) (q (w 0x2c63e588250906 0x26244a38137226d 0x22e04f808b0352 0x148429184971ba1) (w 0x15ec1ca8886813f 0x2de24c87948167 0x25ac48d89c712d1 0x34343b48d568177)))) (q (q (q (w 0x21da05ec5ad09fa 0x214c1da84290c72 0x115c1b5861d109a 0xd344c084b90986) (w 0x14ec70e886d0006 0x16742c8898909fa 0x57482340c18a3a 0x306443541a79ba2)) (q (w 0x21141eb83950e1a 0xdb442b8855047e 0xc1a6845706d6 0xd2c1758c1a83af) (w 0x90c5ec836d0536 0x75c6e8815d034e 0x12c552851d0182 0x16444c484fd0a76))) (q (q (w 0x83487040c18b3a 0x33c08381a78f96 0x75e27e853b0096 0x13f406085231312) (w 0xa6483e827683bb 0x7961a58365031e 0x221c1cf839b03e9 0x21da0f2c1e50e1a)) (q (w 0xa7c13b8365056e 0x77c1058fd5053a 0x1f2c3ff800703ca 0x21ac06787c91032) (w 0x1f4c4c084c3098a 0x1e29d804b019e 0xd2c1b28e192245 0x7963e488190f96))))) (q (q (q (q (w 0xadc0fa820b064d 0x221c1cf839b056a 0x1f2c41881e50e1a 0x1c06787d310d6) (w 0x7747aa8981098a 0x30429181071d76 0x14ec0258aa50b22 0x24ba003c98909fa)) (q (w 0x124430b40c19712 0x147c06781071ba2 0x14ec02580070a42 0x6a4045898909fa) (w 0x12447c54007a24a 0x185c0838ebb0972 0x1c2cf85210a3e 0x13f44c4853b0096))) (q (q (w 0x29ec89640078116 0x4c00e829b04da 0x6a489289892186 0x22c2d0859f0b1e) (w 0x18620eec0070312 0x33c6e882010922 0x7c861804b003e 0x13f44c4851f0a76)) (q (w 0x1c0c4808b224a 0x7c860400783ba 0x13f44c4851f0a76 0x1f5444b8d2283bb) (w 0x167c0f2c453069a 0x1484291836d0b3a 0x12c0d341e9848a 0x69e4c484fd0a76)))) (q (q (q (w 0x167428e90e7113d 0x12c0f48ebb112e 0xa5e27e853b1312 0xad614f90d121d9) (w 0x24dc3a78a352151 0xb4e1128aac856f 0x43c4177c8e511fa 0x9b41b482b70692)) (q (w 0x3f4454d82c305a2 0x186476680b91ea2 0x4dc15a8fd50416 0x206444b885f048a) (w 0x2a940d4804b0f92 0x41c07981a71d76 0x14ec4c4804b03d2 0x22c14b851f08a2))) (q (q (w 0x2e600384fd224a 0x63424283bd1a19 0x185c35584b91d9a 0x2e42cf898d18ee) (w 0x41c75d80f310be 0x262429d804b03d2 0x22c89284fd048a 0x1f9c67d40b9800e)) (q (w 0xa6c31b82eb0096 0x74862907f19f2 0x16742d090c30026 0x624003808b224a) (w 0x13f429d89890172 0x22481b81b8834f 0x62c38687710162 0x13ac31b90d1219a)))))))) (q (q (q (q (q (q (q (w 0x186425c8ecd090a 0x21d442f87d30402 0x22c0d4804b0faa 0x147c22990c308a2) (w 0x13f429d8007034e 0x6244c480cf224a 0x2f476740898172 0x147c0ee861708a6)) (q (w 0x12c044859f131a 0x13f44c480cf0a76 0x624003808b224a 0x42ac0ee40078172) (w 0x90c88b85b08113 0x121441d87d510fe 0x22e2fb8143028a 0x7fc217834b1a41))) (q (q (w 0x16c420183c316aa 0x20ec3a7887f1912 0x14fc260894510c2 0x125c2bf85db0116) (w 0x179c27e85230a42 0xecc8318c4a8117 0x25cc058c6b313d6 0x163c227808b12fe)) (q (w 0x22e27e85210a46 0x1b643738a8d0f45 0x89c05cca790c62 0x237447a91030e9e) (w 0x41488840bd92c6 0x4142ed80bd1d06 0x1c04589450bce 0x1ddc2464189a24a)))) (q (q (q (w 0x3e8c318879d09da 0x25aa0d3c5cb044e 0x1cdc35981a71f36 0x23944bf897311fa) (w 0x14dc04581050312 0x22e00385db224a 0x22542f1888121b9 0x34cc3588cef0786)) (q (w 0x22642bf8b4b06de 0x62612284fd0a42 0x51429f804321fd 0x17c42428ebb034f) (w 0x11440d4c4fd0bee 0x251427e8f3d048a 0x22c00381890373 0x22c2fc80068117))) (q (q (w 0x258c119892e8117 0x251405888dd0182 0x148c2c785e7089e 0x4322060c4fd0a42) (w 0x6264a281052222 0x24da05ece830179 0x179c0c441e985de 0x792060c5f90182)) (q (w 0x1484291836d1a66 0x9140d381b9048a 0x4494003808b0182 0x106c644408b89fa) (w 0x19ca0c4c74f0183 0x2ff447d41b9990e 0x7964bf893511c6 0xdba14bd11d12e5))))) (q (q (q (q (w 0x1f5215ac23f079a 0xdb42298eb3069a 0x91429085231132 0x407a15bc4fd0bee) (w 0x17dc24242ef8da2 0xbf61a687d505f7 0x3e4429f85f72251 0x167c61c82fd06d6)) (q (w 0x148c2bf85210b52 0x225478b42fd89fa 0x1c141b0845710aa 0x21aa193c1a7047e) (w 0x12433b845710aa 0x2a0c386853f098e 0xc9c1b587891f22 0x16a42cf8c3905fa))) (q (q (w 0x13f4291857f0a42 0xbac60d8aec85fb 0xa7c384834b079e 0x5c1b6836f0536) (w 0x16a417e80010486 0x13f429085230afe 0x1e4c24c81a885fb 0xd941b187050a3a)) (q (w 0xe562d481a8864f 0x13f41b283270a3e 0x1264357432785fa 0x402a1cdc79506cb) (w 0xe7e3a5863b0da2 0xf5e3a7841b0f79 0x2fa241c3670f29 0x1bc29f82f503c2)))) (q (q (q (w 0x4484876846f0532 0xef41e78829031a 0x1f643e9848306d2 0x126c3e488190f8a) (w 0x115c23f84910932 0x41c75d885710be 0x147427e832701e6 0x1abc3ca418d85fa)) (q (w 0x41c22b8855112a 0x69c1b3823f0a3a 0x69c1b380b709fa 0xbf427e851d031a) (w 0x2de89280070116 0x3c8a0c6cebb05f5 0x10e217ac5a9062e 0xbd40f1c43103c6))) (q (q (w 0x7ba17dc5f705eb 0x63c18c82ed0442 0x218c386876b13e6 0x1342358047053a) (w 0x20140a2853f0086 0x13f487584851012 0x17dc2d485770b3e 0x8fc1b3818d05f6)) (q (w 0x147c2bb85a9072a 0xbf40798327016e 0x22c61c8007224a 0x6a415b40b789fa) (w 0x2dc1228d0f034e 0x22e045800709fa 0x292a05bc5f721d5 0x6a6469893714ba)))))) (q (q (q (q (q (w 0x6a43ef8a5d1045 0x8867b988da8353 0x6d40ff85f90351 0x20ec43f858f0b62) (w 0xe442f3829b04da 0x5c00d8827073a 0x115c00880030042 0xd244308837109a)) (q (w 0x148429184970afe 0x1c89285f709fa 0x50c06d41b58116 0x2e343fa40db830e) (w 0xa7c138831d1a42 0x5c00d90ed0536 0x7fc06d87d50042 0x218424290d9103a))) (q (q (w 0xa7a00dc5f7092e 0x6d400d4187859e 0x148429180070afe 0x2154409401b89fa) (w 0x12488082b788ae 0x4260853f007e 0x244a17dc0011506 0x1c7c1a989250182)) (q (w 0x3041a989228183 0x5c14d826d0352 0x36c3ea80110042 0x121486c85f90bb6) (w 0x125c17d801b0b1e 0x6d4291857f0a42 0x13f489280070116 0x1c2f380070bee)))) (q (q (q (w 0x30652e8c228037 0x1cfc1a98c091612 0x248c471897112fe 0x171c0f6848c81b7) (w 0x249489681a98b6e 0x6d6492874f1236 0xbee2fb801f1505 0x34d44a342fd8be2)) (q (w 0x3a406d83278bb6 0x36e07480db036a 0x196a0dac23d034d 0x17e406d43958e42) (w 0x6c0458007224a 0x196a00dc0070bce 0x7c7d940db8d2e 0x24dc119837a873b))) (q (q (w 0x111a1bdc8e512d6 0x2492241c233174a 0x18ec06d437b86f6 0xa3c3c1801a81b7) (w 0x1f441668c9a893f 0x20fc40f83d50566 0x14fc237885910be 0x179c00344c59ff2)) (q (w 0xfc88044e9851e 0x7ba024c53f0092 0x1e540d2c1a50356 0x42489a87cf05da) (w 0x202c40982c50ff6 0x11c0269101053a 0x69c0a2853f0086 0x386405f4047800a))))) (q (q (q (q (w 0x44243e591351faa 0x33c0f081eb1ff2 0x1dac2628794817f 0x34c42c88690e1a) (w 0x14fc1ce846f01e2 0x126424d8047017e 0x7c2fb82fd0922 0x6c00384fd0a3a)) (q (w 0x11e147815b0116 0x20dc40884c10091 0x408487f30ff2 0x37cc52e4049800a) (w 0x234c47583530fe2 0x3fe4806853e817f 0x4c00e90ec8357 0x17dc875881b0356))) (q (q (w 0x16b42bb85a90092 0x13f400d80470a3e 0xa3c003815b0116 0x112c1828af8808f) (w 0x24ba0d5c2330906 0x297450740bf817e 0xd4c39f8ed916d6 0x786469892f126e)) (q (w 0x24540f08d09128d 0x1c2ed815b0116 0x684074849f051e 0x78614780070bf2) (w 0x23ca0f5d10b11f9 0x23ca182c2250466 0x6ac3df439da216 0x23320d5c305174a)))) (q (q (q (w 0x7ac1ce81ab2216 0x6ae14b80bf0e7e 0xf5c22587251791 0x28dc492874f0836) (w 0x17e40d588d11226 0x176c045815b03c2 0x199c074828f000e 0x2fa023c4e9008e)) (q (w 0x11c0ad84fd1716 0x24d4147808b1226 0xa3c00385f9093e 0x7867ba888a817f) (w 0x23341a98df117c9 0xa5c0d581e111ca 0x24945fe88e88357 0x56c5be81ab11a2))) (q (q (w 0xa3c00385db0116 0x6c0238f15017e 0xa3c00385f9051e 0x1e5424c82fc808f) (w 0x13f42d683cb0a3e 0x2fe023828f000e 0x24fa0d5c1451ff1 0xecc48a80e92162)) (q (w 0x1c17e84990f2a 0x13f4147851f0116 0xbd418e81e283c3 0xa64336886a83c7) (w 0x1e24690824f0e1a 0x203c0f183b90792 0x14fc26090eb10c2 0x13f47c78ff901a6))))))) (q (q (q (q (q (q (w 0x15dc023815b0116 0x78e2d4828f000e 0xc5c18e85f710f5 0x1240f18d0103d7) (w 0x13f40f085770b52 0xa3c0ad808b000e 0x12605f84e9008e 0x15fc29185f71505)) (q (w 0x12429085a9000e 0xa7a05fc28f09fa 0x3c54010801703d6 0x14842d4852316fa) (w 0xa3c00380470092 0xa3c00d80bf09fa 0xa7401f853e8037 0x246c87b892c808f))) (q (q (w 0x14fc17690bc8093 0x28c8408145034a 0x21944f9885b0f96 0x69c87d870c8147) (w 0x160484586490c82 0x19240518794817f 0x21943e581a70482 0x22c05f85f7199a)) (q (w 0x40c078828f000e 0x13f428f801b1a1e 0x40dc1ea40a3999a 0x69666c8298817f) (w 0x6920f0cb9b13e6 0x78480641a59736 0x69c7fc853f0982 0x1e543b586490d56)))) (q (q (q (w 0x22c0038d0d0f22 0x114c687828f02b6 0x78600d84fd0a3e 0x18dc386876b017d) (w 0x42400280d3201a 0x6ac3fb88450a7e 0x3e3a0f1c865090a 0x19040d3870d01a6)) (q (w 0x7ae2c0908b0c92 0x7840f585f703c5 0xa3c003808b02b6 0x147c2298d0f0146) (w 0x13f4290801b09fa 0x1c3431b900c8147 0x14fc084800501a6 0x15dc43281ab0fee))) (q (q (w 0x20720d5c5f70f0a 0x41fc31b90ed18ae 0x6ac0008013003a 0x16a400384fd15ee) (w 0x56c045801b0b5a 0x6ae051851d051e 0x33c29f84c12019 0x1c2bb84fd000a)) (q (w 0x1e2c32586370b52 0x6c14780a30a3a 0x1fcc2fb883683c7 0x1e2c67c81e30212) (w 0x16a400385770356 0x56c045801b0b5a 0x31120d5c0a3051e 0x334414c82f705e6))))) (q (q (q (q (w 0x18dc87641e38ece 0x4009801d20fe 0x69441442978212 0x1e14355870d069e) (w 0x32aa0d2c6370c9a 0x1f3c66242f58f0a 0xbf6684891485ef 0x176c4a3839d924e)) (q (w 0xf56147808b000e 0x14fc3c786490349 0x1c341a780d7017e 0x421c41440bf8c6e) (w 0x9dc14c80a11ffa 0x1c343c7864503c6 0x403429f80d705ea 0x22843b38005017e))) (q (q (w 0xe441a840bf90c2 0x1914324870d0f1e 0x211405f87d5034e 0x17d43b390fd103e) (w 0x6ac291845307aa 0x28c2bb85ad0b52 0xa3c045800709fa 0x1bc14e40a38036)) (q (w 0x27cc3ee8d211af6 0x40345cd886510c2 0x33c29f84c100df 0x9bc02340bf800a) (w 0x20dc3e78d210982 0x4247c787f30ff6 0x114c1e481eb017e 0x269c28f8d1103c2)))) (q (q (q (w 0x22c003815b09fa 0x11e147801b1a1e 0xf8405fcc0b2005 0xddc1b8871107e6) (w 0x23cc3a78353023a 0x35e46d891b12d6 0x9043248d3b00dd 0x50c29f900d034a)) (q (w 0x17dc002857710c2 0x343c003815b09fa 0x114c0518047051e 0x34ec690406f8036) (w 0x69c29f8649217a 0x216c3e581452102 0x1bc2fb886510c2 0x6c68784fd08a6))) (q (q (w 0x1c05180470aee 0x2224325406f851e 0x21848068637034a 0x33c069853f0982) (w 0xa5a0d2c577000a 0x69405b87f71036 0x22c27e806f0a46 0x11c00d8d0f02b6)) (q (w 0x11e14780070146 0x431c14c82f31049 0x1aac0d391210f96 0x1e5407881030c92) (w 0xf2c6668b7d0a3e 0x56c27e80470b5a 0x11e14780a30036 0x1e52037c7050f1d)))))) (q (q (q (q (q (w 0x2ec49640a38b5a 0x11e0238944816f 0xdd48018c0b14fd 0xd4c3a787751612) (w 0xd4c5848be48177 0x148407480070bb6 0x69639d828f09fa 0x3c41bb81b50f95)) (q (w 0x21940d281b306a6 0x56c39d85f70be2 0x114c29080e9000e 0x13f4147851f08a2) (w 0x22c48a80470036 0xa3c00385f9051e 0x56e3a78d4c8037 0x251c0d2c7751396))) (q (q (w 0x176c00d858f008e 0x22c48a828f000e 0xa3c00385f9051e 0xf9c3888aea800f) (w 0xd4c5f283d704a2 0x3c423587ca8037 0x1484432853f0206 0x1bf2023c4fd1a1e)) (q (w 0x6c897408b8d8e 0x8b44ef40f191a6 0x2bec1b841ab87d2 0x1a220d9c0e901f2) (w 0x6cc29041b58d36 0x13f45f282bb04a2 0x176c0788d0906a6 0x2c8c88340f1a25e)))) (q (q (q (w 0x24dc47284fd0356 0x176c2f380f112d6 0x16e424640f1a25e 0x236c1108fa30dae) (w 0x244c82d88d28367 0x249482d88e483c3 0x237c1368c1483c7 0x1c943638fa717be)) (q (w 0x44bc20d83d70f7e 0xf720f5c4fd03c2 0x112c22382418652 0xa5e116826f8836) (w 0xd3e07f8ad11236 0x78c2f381eb0a42 0x13f489780f103c2 0x8cc02440f18bb6))) (q (q (w 0x239a0f5cbaf06be 0x243c47f8c3917fa 0xc121a8c00709fa 0x179c27e8a371872) (w 0xf5620d844a8723 0xd444a2839117ed 0x3c42f385db03d6 0x3a44d340f1928e)) (q (w 0x3c6078892683d7 0x3e44b18e4b11e5 0x357a1a8c0e911b6 0x38241bb83e70e3e) (w 0x23741c8c2590e7e 0x3e41c888f48907 0x3a42ed81ab0906 0x23f20d5d12f06a2))))) (q (q (q (q (w 0x25cc07c8e0907d2 0x3c40d580e911ca 0x5820d5c5e7225e 0x6ac290416180c2) (w 0x1adc20b41ab89fa 0xd0434f87bf0df2 0x233446d822d0366 0x145446e88d1020a)) (q (w 0x44bc2ed87570a6e 0x6ac27e81e30bce 0xcd420b41b381e2 0x6ca1a8c447089a) (w 0x78c89785e7069e 0x13f429084fd0356 0x6ce00389028357 0x2ebc119839112c5))) (q (q (w 0x78e07485db0bce 0xf5451b81050609 0x6cc0f183410bce 0x39fa0f1c0f10356) (w 0x3e6a1a7c69f04aa 0xc1c57c43918a6e 0x4140f4430784b2 0x8cc2268307124a)) (q (w 0xd0434f839112d6 0x3c40f1897302ae 0x13f429081ab0366 0x28d462340f1924e) (w 0x176c0c441ab8e9e 0x20d447e41e381e2 0x1484472851501f2 0x14dc0f1839112d6)))) (q (q (q (w 0x3c42ed875709fa 0xfac6b889d483d3 0x105c4ee844a860f 0xd461a883ef07be) (w 0x111c0e783ab13b9 0x23f41f885cb14be 0x55c074837b020a 0x2f721bdc96b0466)) (q (w 0x277c1ef8c3713ba 0xe441bd85208907 0x13f40f481e31222 0x23aa0f1c0f1000e) (w 0x234c07480f91462 0x234c30a84fd03c2 0x294459188ea83d3 0x234c0f081e9125a))) (q (q (w 0x78c49b877509fa 0x30b451141e981e2 0xe46074837b8e76 0x1e8c38786e714f1) (w 0x126e31887750f42 0x28ec24d83f902b5 0x244c08288eb1ec6 0x24b43ba85db0722)) (q (w 0x7a449b84fd0a42 0x3c60f185e701e2 0x3ffc16083591ded 0x37e4414415b8e9e) (w 0x192412641e39a22 0x10e4176843283d3 0xf143ca41e383c6 0x1f54021853e8723))))))))) (q (q (q (q (q (q (q (q (w 0x3bc84781670937 0xda224fc4fd043a 0x126c71944c58e0a 0x126e27e80ef027e) (w 0xda47ec82c50861 0xed41e0882889d3 0x17dc24d84848afb 0x13f428f801f01e2)) (q (w 0x9445f2457f934e 0x25cc3ca83b306e2 0x23542bf84510932 0x3a42ed912f1d3a) (w 0xd4c27e851f134e 0x3c12e8be48aff 0x23b406682271b9a 0xd4c1af80e90212))) (q (q (w 0x2fec4a0410982ae 0x4240d0804707fe 0x14e424287fd127a 0x179c21285db0982) (w 0x15fc0d9851f003e 0x3c44d380e909fa 0x30944a040478e9e 0x4dc7458a4b04da)) (q (w 0x6cc1a980470a7e 0x147c17d894709fa 0x24fa023c9a709fa 0x1e541d983750e7e) (w 0x3a402384510932 0xd4c27e851f134e 0x3fc48d40478be2 0x13143c8410991b6)))) (q (q (q (w 0xf142bfc64905f7 0x24522c0c9150722 0xadc12645b1808e 0x1e443828ecb06d2) (w 0x16c41c883c50932 0x147c00f80470b02 0x3c400384fd134e 0x1b6453f4047928a)) (q (w 0x1a7c359865e81e3 0x160631b864e856f 0x16c63ba874f017d 0x2342193c327008d) (w 0x185656888cd020a 0x186651a8a8d1b85 0x148430a81090b96 0x1d3c27e8c890842))) (q (q (w 0x190611388ec8c73 0x1e8c336c5bf0919 0x1b5c54686bb1452 0x1ab621088f3146a) (w 0x11444d8846b0319 0x1b444a09111017a 0x148428f81050be2 0x13f453c86c7122a)) (q (w 0x179c31c81570e9e 0x251c2ed8047064e 0x63607e849e808f 0x2ea193c5b114fd) (w 0x7ec0b140bb8e76 0x16c62298522893f 0x126a31cce071175 0x12424dcff301fa))))) (q (q (q (q (w 0x176c2d485f7090a 0x179c46d80470aee 0x2ec0748ff28093 0x236c0248969016e) (w 0x179c023858f0bb6 0x94412b80c08093 0x2bac1fa8326816f 0x35c2d689690e76)) (q (w 0x24240248157016e 0x179c02385db000e 0x37c4865404986a6 0x4741138be5016f) (w 0xd4c003912f11ce 0x28d405f815a8177 0x288c1b8871104a2 0x362a05fc74f06a6))) (q (q (w 0xce415340c1946a 0xe140288a3504a2 0xfcc06083e081af 0x2fe3a78353017e) (w 0x1d3c0aa827f01ad 0x3c13f838906a6 0x2ec05f8115024e 0x176c023858f0b5a)) (q (w 0x14dc1a9874f0092 0x121424d88ea817f 0x2ec00d80bf119a 0x15dc2d685a90bee) (w 0x176c023858f0092 0x28d41f08a028037 0x82445840bf8842 0xf844c2800e8183)))) (q (q (q (w 0x260c1c2814704f2 0x4743a78353017e 0x35e08e82271b9a 0x23b2193c27f1495) (w 0x2ec00d80d781ae 0x11c2c785db0b5a 0x6944a2401b8092 0x176c023858f0036)) (q (w 0x12603181668037 0x2e200dc01b1229 0x10c03840b98e9e 0x14fc0b2820308a6) (w 0x1f7409f816321f2 0x2ee27e852321d6 0xc6c190840513e5 0x6961e284390866))) (q (q (w 0x24f224dc14b1425 0xb02358c0470b3e 0x258a373c32d0672 0x163c86d84531d06) (w 0x1dae27e852312d2 0x1dac3b8c13f1d7d 0x11c2f388db0212 0x1dae358801b06be)) (q (w 0xd341b583b51a31 0x148c22986370f96 0x351c7058f9c8f0b 0x13f486c8775017a) (w 0x55c02385770b1e 0x179c35889690bee 0x27ca05ec5db0ed6 0x10cc1a582c50812)))))) (q (q (q (q (q (w 0x4145aa836f0872 0x24b43b5c1ff0786 0x17dc05e85ab0312 0x6c02385770bb6) (w 0x2f635885e712d2 0xa5e466829711a5 0x43e405d85b121b5 0x1c27e80ff027e)) (q (w 0x2f4308801b008e 0x10247e440bb8bee 0x335c21984391162 0xf1411081f90456) (w 0x1d5c29b85150b52 0x11c2bb858f0bb6 0xa5c46685f70c22 0x6c05e912f0176))) (q (q (w 0x322421086188443 0x23343a7822111c6 0x11c2c785db0176 0x238c0c488d28177) (w 0xa5e09f849e8443 0x237c3c2846b1361 0x1b1c7418e0b11ba 0x21943a7877514f2)) (q (w 0x17dc14b88e30442 0x2ec08285ad0b56 0x15dc2c785db09fa 0x240205dc01b008e) (w 0x23aa110c8e717fa 0x249a2d8c233044e 0x1c137c22104de 0xcd456446198b62)))) (q (q (q (w 0x277c1eb844b0802 0x186447586b18836 0x176c00d835f0f06 0x2ec2d880070442) (w 0x2e44754619817a 0x16c430c81e50312 0x2f4023858f0bb6 0x6920f2c0bb02ae)) (q (w 0x17dc31c82090b52 0x19042ed858f0aee 0x6c05e80bb03ca 0x2e44a241a5808e) (w 0x19042c785db034a 0x23b402380bd0176 0x7961198926834b 0x1daa05dc0bb017a))) (q (q (w 0x15dc05d80bd8bee 0x11c0d285ab0036 0x243c0c489008177 0x186635889348bef) (w 0x17dc30c8189124d 0x6841af85db000e 0x11c0d285ad0036 0x6942d580bd0176)) (q (w 0x6e00d80470aee 0x11e39f825915d5 0x277a00dc01b128d 0x120a05dc22d07e2) (w 0x4dc4c440bd8466 0x16ae3ef88d2834b 0x3c54681908d0111 0x186676285aa8113))))) (q (q (q (q (w 0x1862044ca710112 0x148a30cc0890b3e 0x13f40c6908f221a 0x234450b88e2831b) (w 0x187425c8f548c73 0x18e410e818d831a 0x168430c89890a76 0x13f4044858f0b3e)) (q (w 0xcd46ec40898036 0x4dc20d8fff0c33 0x340c4c4861503f2 0x18e61af912f1e2a) (w 0x1114194833502b5 0x6947ff415b8836 0x106c3ba815b07de 0x18e482d853711c6))) (q (q (w 0xd7c89784fd03c2 0x1dd41f8815a83c3 0xca646988e3119a 0xca231ccecd0c39) (w 0x167c89785371d8a 0x6c04481e10b42 0x8740c6905a83c3 0x7844c4853b11aa)) (q (w 0x22600d84fd0112 0x148430d821703b9 0x32c44c4418d89fa 0x78600388ff1202) (w 0x106c1a08f2d0889 0x1ac647d83298e9e 0x3b1a3b5c4d70f71 0x269c074861b03f2)))) (q (q (q (w 0x18443ab85370a2a 0x2ca426d860a8f13 0x28d47ff47939912 0x262409b87888fb3) (w 0x239c112843a8f13 0x18623f1c901121e 0x23ec20d87d9044a 0xd4411286b08c33)) (q (w 0x1f8c4c481370c32 0x1aec4494351800e 0x23ac0d287d90c33 0x16843f18351126a) (w 0x1c3c4858f0b3e 0x1c321a8c01b0112 0x3d743ea86450166 0x2ce291836d06d6))) (q (q (w 0x124425c887509d5 0x147c0c6821f1d76 0x12c30d89a70c2e 0x6364c484fd0a76) (w 0x1d3c08e80bf1305 0x243c47d89230923 0x239c89d88fe8c8b 0x1f8e51689148d63)) (q (w 0x1cec1fa825115d5 0x1ac43f188e91846 0x262400381370c8a 0x6342d0859f0b1e) (w 0x6c044815706a2 0x6342cf89448c8b 0x2240ab801b06a2 0x30541ac81f08d63))))))) (q (q (q (q (q (q (w 0x1b1c36c890d0582 0x242c51a8d9f1e16 0x7c63a78e830c32 0x239c2c78989026e) (w 0x1c0ab818d0b42 0x1ac4044801b06a2 0x12e43c2900c8c33 0x24fc10f861d21c2)) (q (w 0x15b47ed8e831176 0x1d5c29b851503ae 0x14ec02581370c22 0x167c2c8858f09fa) (w 0x63432289890b3a 0x2240ab801b06a2 0x1e8a0ebc6190d62 0x75c476461985b6))) (q (q (w 0x6c1a8818d0b42 0x234a044c08902ae 0x63609b8c2b027e 0x26240c6813f11a1) (w 0x30ac493418d8036 0x244a0ebc989026e 0x75c0f08a3717ee 0x63600d8089031a)) (q (w 0x269c4c4813f03b9 0x3e41bd88e283af 0x7864d380e903ae 0x237c0ff8cd90869) (w 0x209407c83cb11ba 0x3a2c16181d70806 0xd4c3ec8e9d1306 0x44bc0c68d110e9e)))) (q (q (q (w 0x14ec02587cb01d2 0x13f428f801f019e 0x6c4c48137134e 0x238a0ebc01b03c2) (w 0x2a5446641e1827e 0x4fc46680bf06a3 0xd4c4c1838904fe 0x4dc89785ad0e9e)) (q (w 0x272c0f044359312 0x262409b84350fb2 0x6c0eb858f225e 0x78676288d083af) (w 0x160a0ebc01b03ae 0x7fc0f144358ed2 0xf2c06781030fa6 0x14840ee84fd0a42))) (q (q (w 0x13f429d804b02ae 0x124447941039312 0x89c05b41dd9212 0x35c4738c23023a) (w 0xd4c19340d7800e 0x163c09b80d683c7 0xc5450f40d78b5a 0x1c06b81dc864f)) (q (w 0x40c2d68989026e 0x1cec4a240d7922a 0x4dc1a98c231612 0x75c06b898903d6) (w 0x245400d8089031a 0x303c75e89828207 0x1d3c3ba873b026e 0x776003890f1312))))) (q (q (q (q (w 0x63406b837b1289 0x7ae0eb801b0112 0x4846a08c5f1d41 0x262409b81eb0222) (w 0x35c081858f03ba 0x6c044818d03ae 0x8404f40d7922a 0x1e3c324809e8207)) (q (w 0x148c382834d0042 0x63627e836b06de 0x14841b680b30205 0x22449e40b38a46) (w 0xf0412483688113 0x3f641da88288207 0x7762ff81ae83af 0x6c0f5cec511a9))) (q (q (w 0x19161ad8e8a8923 0x112a137c5b104dd 0x23aa19ac41b066a 0x6943ec833504de) (w 0x30e400385b10442 0x22406b801b09fa 0x8cc21d42218922 0x249a137c901121e)) (q (w 0x262409b87d9066a 0x884003826f03ca 0x88624880890036 0x10e421983212261) (w 0x8c4459426f8412 0x38a445d4335844e 0x9bc48186b1866a 0x41c3e580e9026e)))) (q (q (q (w 0x30e41e2818d01e6 0x636025800709fa 0x243c47385cb03e1 0x35ec2be826e83e3) (w 0x172c7f6889284df 0x1f644a288ed0f0b 0x4dc00381f10c82 0x7c608280e9031a)) (q (w 0x1a6c36883390df1 0x13f40f8853a8fc7 0x1244110801b1312 0x22ea0f8c0d70112) (w 0x20a4898842f0636 0x1f4c3e5809f220a 0xd341a5836f0042 0x8c43208b550786))) (q (q (w 0x13f4291804b03f2 0x17fc0878cc28637 0x2e43c283f905ca 0xd241c3841f1126) (w 0x1f643a781430166 0x13f4290858f128a 0x2ce02588ed026e 0x21942348e8b1281)) (q (w 0xd341b780210f96 0x2d541e185990692 0x4dc18d81b30166 0x262429d818d0096) (w 0x125c04484910036 0x13f40f885230a42 0x1e2200dc0d70442 0x1a6c4cb40898b3e)))))) (q (q (q (q (q (w 0x251a059ce8b0e52 0x308461b401b8036 0xd4c74540b993be 0x6362fc801a81af) (w 0x7c6469829511c5 0x3ee484784b90909 0x56407e861d1932 0x8f477d42218bca)) (q (w 0xc6e09f88d4852b 0x10be00d85e503d5 0x25a2248c2811d5d 0x2be44ed45999a4a) (w 0x3a41c1898304f2 0x262409b89870806 0x349447d46418036 0x7c676281f08f0b))) (q (q (w 0x6cc0c6864101d2 0x1c34335886a8c83 0x40cc824839705ea 0x403217ac7670f5a) (w 0x50c3f0870d0cd6 0x14ec3d684c30096 0x26242d4859709fa 0xe5e00d8767134e)) (q (w 0x237c3cf86371df5 0x37446e80d71fa6 0x3a7c8798047047a 0x1cec1f580bb1a5e) (w 0x3b1428a88db11c6 0xe5c21781b303e2 0x234a0f8c18d0c82 0x7840c681f11d8a)))) (q (q (q (w 0x16843c241e1831a 0x22611287890112 0xecc09b89db1305 0x261c5bb8bf30806) (w 0x8cc04483050b32 0x7c62d088ec8113 0x126a182c2250f12 0x3c4b48e9f19c2)) (q (w 0x4440908397060a 0x6c119808901d2 0x2f0c0c681e10366 0xaba044c915124e) (w 0x1be20f0c2a7215e 0xc1648e89ad0d3e 0x2e1a1cbc753181d 0x28c447a442f83f2))) (q (q (w 0x3a7449f459992e2 0x1f5400f90848c83 0x130c3208d47090a 0x1034380876d0f66) (w 0x14ec02581b316ea 0x6344c480cf09fa 0x399a3c2c01b0112 0x114c20681430faa)) (q (w 0x13f429d804b0c82 0x1e144d38523092e 0x2240c6898909fa 0x36920d9c1b30036) (w 0x114c4a2893f0e76 0x50c3b28e670faa 0x12c6138b75081a 0x6c4c484fd0a76))))) (q (q (q (q (w 0x23b2320c4970b1e 0x190429147859c06 0x6340d980e9134e 0x22648a808909fa) (w 0x10c20d9c2cf06d1 0x148a320c7af1ffa 0x18c23f0c35f0212 0x334421847e789da)) (q (w 0xb3c01081e88fd7 0x7a61e2878f06de 0x3cc08387cb21d5 0x39a3f8c5230a3e) (w 0x3c476810f0322 0x28cc1c382c10e3a 0xf7456f449b8936 0x236c4668a33045a))) (q (q (w 0xd2400889270936 0x4fc0a1870d0faa 0x7a4414866b0586 0x203c42d82f508de) (w 0x43ac2cf8861090a 0x4dc201851d0b2e 0xbe461c8767212e 0x12c2a184c30fe2)) (q (w 0x29f20f4c4fd0a76 0x3b0481980f3020e 0xbe40f489ab0a42 0x262429d85430096) (w 0x1c27e8767130e 0x7a60c680890036 0x249a17ac26f0d61 0x1f2c17a89451f5a)))) (q (q (q (w 0x41c17ac04b0fa6 0x14ec07480f3020a 0x13f44c481370a46 0x126e0f4818d0112) (w 0x2e64a280b9124d 0x28ec111826f1181 0x1f2c3ea884311e6 0x41c0258ec70fa6)) (q (w 0x14ec07480f3020a 0x14544c481370a46 0x6c3ab84fd0a6e 0x126e24d818d0112) (w 0x11bc1e086cb03ad 0x1ecc7338d4709d2 0x2dd420687050e02 0x216443c88d321ba))) (q (q (w 0x1f143e987d50176 0x185402588e30f92 0x3fc0798105020e 0x13f44c485230a76) (w 0x2241af801b000e 0x184424d81e9031a 0x12c3ea88428177 0x148c29d80f3020e)) (q (w 0x22400d84fd1312 0x2ec3f041d7831a 0x22427e849b03ae 0x3a4c2068f888177) (w 0x13f429d8611092e 0x75c0f280b883af 0x22400d8989026e 0x2e605d81e9031a)))))))) (q (q (q (q (q (w 0x1a7c35987370729 0x6340f541d79b5e 0x9ac15440b98172 0x18744b241e59fd2) (w 0x42545dc87b28937 0x13a41e08e7289d3 0x13a624b90d910c2 0x13a2335c76d16e9)) (q (w 0xa0424d44e988d2 0x100c1b583830852 0x130c3d687b30e0a 0x19ac274900d0972) (w 0x125c28e8cb51d26 0x23b224dc04b026e 0x13a649389451c2a 0x13f42748aa51279))) (q (q (w 0x13f44c4853b0936 0x7a40c680890036 0xb0200dc0b90176 0x6c0f540b985be) (w 0xbd429d401b831a 0x7a40c68989026e 0x41c08280f301d2 0x22400d84fd0a42)) (q (w 0x1f2c3e9826e8177 0x88c51d804b1182 0x41c76388f30a76 0x4dc07480f3020a) (w 0x14544c489a70f12 0x13f404487570a6e 0x2ee00d818d0176 0x22400d905b11a9)))) (q (q (q (w 0x1c48180bb09fa 0xdac166824c800f 0x2261168aac8037 0x2ee4ef82411781) (w 0x63647c80f911c1 0x5fa0f4cbb50d0d 0x3af20f5c2270ad6 0xb5c51a42418842)) (q (w 0x9be3a78385054e 0x30a2166c0071285 0x88429d41a5834a 0x397a110c4fd1312) (w 0x37ec61442f58ad6 0x2ea24dc3531612 0xb4417b466b845a 0x2be2358c2f905ef))) (q (q (w 0x17e476247899dc2 0x1fc62cf8b2e8fc3 0x3dc23fac76516e9 0x4c23fbc2cd0e6a) (w 0x1fe606e80090296 0x1ff61ba8a7f16d5 0xaba3c4c3530f11 0x1fdc48a47ffa012)) (q (w 0x201612a8b0e8fef 0x18d2403c6d50d09 0x1b6c37d480989f2 0x29fc3cd832d1023) (w 0x1acc34f865c8f37 0x2fe458782c0903f 0xac417f8a7f1d52 0x1d0c7824823855a))))) (q (q (q (q (w 0x20c603d8f76904f 0x20ce08e83e106e1 0x3c42411c2591045 0x20e6330865d006a) (w 0x1e6a41dc30f1519 0x20c4411479b89da 0x175a099c1330d3e 0x1b6418248238b0a)) (q (w 0x1e0c1f28a8d0dce 0xf96613897c860b 0x199426b86e70ffd 0xa0474580b306b2) (w 0x20c660e88f88fff 0x14ea3f5c40b0fd5 0x11a42a0483f88ce 0x8464148418bea))) (q (q (w 0x211610f84ea9087 0x1d7a423cbb5001d 0xecc646475f8d42 0x216668d86ae90a7) (w 0x185a431c7cb2261 0x2e2c47c4867a1be 0x21ae613892690d3 0x2332436c6a115b1)) (q (w 0xf7422648758b5a 0x11ac7c34877844a 0x21fe2fc883e90f7 0xdac1b683c10499) (w 0x148422990f49107 0x1e8a443c4fd0a46 0x2a344de48899432 0x1c8440f488b8b96)))) (q (q (q (w 0x3f4a449c7371b5e 0x1acc3ce889304aa 0x28d43c948978e6e 0x243e40382c09143) (w 0x13b4491c4f30919 0x36bc4cd87771303 0x265e00a836e930b 0x11124cdcb2b0905)) (q (w 0x26b61a086bb19c2 0x1e8a0adc77502b5 0x90464449c7935a 0x272e54687a08483) (w 0x2872336c5d30cd9 0xfc479449db8602 0x1454308856e9407 0x26ec29b874913a2))) (w 0x284e3ab874913a2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(12,8412530502476195242009),(13,722987208043732520057752944644),(17,9076838520244573429910),(18,792726454290980997),(19,8560104494653659848837),(34,9335165015761937146024),(35,125906699329705),(36,144128933447737351),(43,13825794191),(44,126457663250575),(55,68726724984883),(66,92369178460297),(67,954862087519273109),(68,15101075613),(69,127557308907631),(74,544759511306622050728527675525),(78,4422080338314117699579800034803847),(79,30226281806164425760096260),(80,563007134804353069),(81,563009332753956893),(87,292758717542432797),(88,9335083946571133788180),(89,127006881947798),(90,40546078726349731936860903593536077972),(91,66497598579374392717058196),(92,130304611565733),(93,106114214789277),(94,1139534413736255641),(95,9408699764637844086932),(96,684626312559861784),(107,127005741097110),(109,1099008066954502340),(120,1148557009240957109),(122,1823973793681547270),(129,454899300049502253),(132,8264952076524132671509),(153,1139536611954204825),(154,1026939476591943827),(173,77078356016810342667853976),(174,3689691126247949672454),(176,617010742813704212),(195,4021858608821228085256),(196,140204712902849),(198,9150287705672744869909),(201,66196437058138960729112723),(210,5152341179578412056227439044124757),(211,3837314625581896466439),(212,1148557009711014109),(213,17114579116),(215,139104127500494),(216,140203236565190),(217,490925348289396781),(218,1148544911861424294),(220,2231322579063310783879495375011844),(221,37782510801541033137176588),(226,117110136283270),(233,544759510679549845812714553484),(235,1139536614571671721),(238,9408979018604825272526),(240,54408155911284314405404804),(241,1148517422124417159),(242,70126110063690805182537894),(243,7084108205846123741208),(244,74357498236005666159640711),(245,9187491944945446731924),(246,1148557009711014095),(248,85768417288277),(272,38386973864500975383027733),(288,77078356178969070069858524),(302,99517413433477),(311,77075994671426125643939976),(314,2140029502325107515398),(317,959372835650085017),(330,1067443828376248418),(331,47830702170132),(346,238715522013962260),(347,1139536612960837796),(348,220455974060076),(358,136346421878869),(361,12953297049),(375,140204511649982),(378,136904298537113),(379,32945590042491546430193692),(381,563000534983155748),(382,140202632290356),(386,631425891567314566208260177972),(387,1148557006153883817),(397,10201260055),(403,105015239254048),(404,140204712665257),(410,1013398437112283152),(413,106115489857681),(423,125907236135081),(424,6678405983748827086872),(434,1639370194458026028),(440,103366241058964),(445,140204712566932),(449,12752044182),(453,382835107532316694),(456,563009333223759925),(458,9261364533069216522436),(459,127005741146262),(461,110016861721360227189096492),(462,140202631233588),(463,140203236565158),(490,140200685994144),(491,140204511576257),(493,1144031959606591520),(494,106115557081245),(496,103915996954781),(498,9372062950879570616385),(510,1135012671898681519),(511,9408969986663605567636),(512,1135011022027219100),(523,140200686117036),(535,88519209394236),(538,4612109407376003186714),(541,140204712665248),(569,8302007728900203028615),(577,139101174309024),(578,224306412503116),(584,127006345150633),(589,9372054009105351884948),(591,15944596504596),(595,1139529467276435661),(596,139101979844796),(598,134704470204557),(607,544759510679549845812714504325),(610,67623992074276),(612,9335079442971306139816),(613,38387453479846891496267846),(614,2542568099300901199494519804879232591740412044),(628,761192457987162140),(643,436900846203305999),(652,468396903785209861),(662,990910679573102740),(664,9002984002601856114836),(666,9261364524272049627284),(673,69827377872990),(674,9187550532977523703905),(677,609138438938087863865838977175),(679,999917878962077846),(682,270245118056046617),(700,68725181653069),(702,1819489987679658030),(703,37782953708079374922121269),(704,468430992873914404),(708,9408974512256620175567),(716,8412530530516292370460),(725,5608377720134768689176),(728,1013398437112578076),(763,9408839369076446330920),(774,1144037465621504206),(777,8117535783463230546077),(778,810733705034899477),(780,1139540462862180517),(796,98531217871284160153518086),(800,906210496653136089734894305340),(801,572024229395554336),(802,127004935635091),(808,1837521980657090636),(810,9335174023512826806453),(811,75264635331574459700412569),(815,1062977070777794724),(818,1071984270166614182),(821,123708011520157),(822,139103053660317),(828,131407277514886),(829,9408965505607322312882),(830,140204444541154),(831,414377898519330836),(836,1148545463832068262),(854,77078356129417375983075356),(856,274855634311405921422960656412),(883,12483698857),(884,9408979023553902420158),(940,1121530463204942039),(943,1121531562515169449),(944,122609909424262),(945,16712007896),(949,9408965512753544028359),(952,47832312815641),(953,9076843046387410583687),(959,74357940935341591244529842),(960,66498484090639526938181777),(962,5755956161482209271873),(964,1107991623890280617),(969,77078356160942575187574974),(973,76472860120867794385805481),(977,139104060407996),(979,53332152991769),(986,1148555360443285679),(991,140203706269886),(992,125355601207437),(994,213856219611140),(995,382835107532316680),(996,216055242866692),(997,218254266122244),(998,106115489833105),(999,213858904293420),(1000,68725651152941),(1001,222652312633348),(1002,224851335888900),(1003,959366236768223379),(1004,140199276650646),(1006,3252489),(1007,7121127828872801714200),(1008,69824827531289),(1009,1148547662855119017),(1010,108312969494662),(1011,1013431976714690720),(1012,140200686092464),(1013,572024227247915055),(1014,8412724170455587283040),(1015,3318031),(1016,4686035998007800537120),(1018,137997232824385),(1019,761165517469425716),(1020,954848893044170887),(1021,3318037),(1022,604172774658078561908974387348),(1023,1044962121505644694),(1024,1148555359436914878),(1025,3318043),(1026,9335097462319832473769),(1027,9076843046387410395302),(1028,1013430876934242449),(1030,3219749),(1031,3252517),(1032,1062963875161702575),(1034,84122774159492),(1035,7084238843221471821852),(1037,3252519),(1039,9335151505515360886948),(1040,216057927548972),(1041,8265145769249046364316),(1042,217707194990636),(1043,140204444647593),(1044,222105241501740),(1045,224854020571180),(1048,74959156772283886418436161),(1049,815247201072816281),(1050,5132063715993626837453504102244504),(1051,213861052039244),(1052,73753035317191154599231637),(1053,1139542110183596189),(1055,109407715909714),(1056,572013783364001814),(1057,3136216737647807332357),(1058,101553347880813606199631905),(1059,1107994921686679684),(1061,140204712829133),(1063,3837377657284981891077),(1064,3252549),(1065,869291495843684413),(1066,3318085),(1068,4021840609816753848364),(1069,3252551),(1070,3318087),(1072,222657145061452),(1073,2398360480549229871108),(1074,217709342736460),(1075,807167736801559851526183862278),(1076,74959156763273936035790868),(1077,105561640116311),(1078,136905708314793),(1079,35737349513248),(1080,4021840617514677665836),(1081,3318097),(1082,5756068766866458976280),(1083,869291496783978649),(1085,31133160660864922755940356),(1086,572025876515348512),(1087,109409930502226),(1088,3318109),(1089,722987208486467894123423760388),(1090,9335079428127093751968),(1091,250093207596888787963529584660),(1092,1139531664621781166),(1093,9408979022453115568285),(1094,127006345101462),(1095,139102919524565),(1097,1139536614571450532),(1099,1139536614571450518),(1100,3984965149811403989012),(1103,3984965149812410720297),(1104,77078356160942575187574956),(1106,3837377668281373466665),(1107,1134992872366907445),(1108,125352446599209),(1109,18135842856281024290144260),(1110,18135842856281025699545094),(1111,1026915284316102793),(1159,74357498236005666696560806),(1169,123709689569486),(1216,15101280465),(1217,135252682383510),(1218,626466879183601087271725768860),(1219,69827377741886),(1220,51682885672982),(1221,6383316631413488566420),(1222,68726255427661),(1223,69825297276990),(1224,108313439240333),(1225,382838957232504857),(1226,1130501373072236638),(1227,270245116042616837),(1228,140203706269907),(1229,9334921788939686846484),(1230,66498963579883003948712076),(1231,51682885394454),(1232,9335115471769868869780),(1233,1148557009912430812),(1234,1148557009039884501),(1235,50583374045204),(1236,99516071190662),(1237,69827377725500),(1238,1139541010806177961),(1239,1067469668241670228),(1240,495453140528439366),(1241,136903761535060),(1242,119307280253012),(1243,119305065365528),(1244,119307280253024),(1245,119305065463832),(1246,1148557009576755388),(1247,8302025742199402438809),(1248,136905573990526),(1249,201766424133708),(1250,1148557007965880501),(1251,1139531664957341865),(1252,1121531562716569813),(1253,9335178535359059706013),(1254,119307280056404),(1255,119307280056406),(1256,139104933036248),(1257,572017632124526614),(1258,106115624304809),(1259,1148557009576886460),(1260,689132662241525788),(1261,9335151500565209907377),(1262,106115355779241),(1263,106115489931424),(1264,68009641365164960433545370),(1265,117108257234996),(1266,84122639433780),(1267,136905573990569),(1268,9150274193224595308596),(1269,139103590645948),(1270,139104060145843),(1271,139104663568468),(1272,139104663273524),(1273,3320765255823988736044),(1274,136905574064343),(1275,134154915086422),(1276,16712106200),(1277,16712114228),(1278,16442654772),(1279,1098981675319402643),(1280,1098995419684708499),(1281,9335178535359395405981),(1282,1148547662922252463),(1283,1139548159443738805),(1284,1139548161054572605),(1285,75264709114048806460637334),(1286,9003024538847128756372),(1287,140200484683926),(1288,140200686010518),(1289,9335173981172971249688),(1290,140202833862860),(1292,139104127238318),(1293,140204713025727),(1294,9335151500565008490670),(1295,105007722922016),(1296,9335025395928627650708),(1297,134153036538004),(1298,105015844151461),(1299,139102986543292),(1300,139101979771037),(1301,119307280253014),(1303,1071984270166769830),(1304,139100368904340),(1305,104465350074518),(1306,17114325164),(1307,6641553030194527731764),(1308,7822144650911939199040),(1309,725165861937872960),(1310,139102985756733),(1311,47834460618772),(1312,68010047053911997807755400),(1313,69825498669118),(1314,972895727280791687),(1315,1139534415481462938),(1316,1139534415682797773),(1318,46733808001044),(1319,140204444647640),(1321,1144045712428294318),(1322,139104060407987),(1323,106115624149152),(1324,572008835561537558),(1325,118209446723734),(1326,10268893316),(1327,1139516820409262233),(1328,563017030140600349),(1329,121504424476732),(1330,73752924578172770226217093),(1331,707149264137011332),(1332,86321931657350),(1333,7969714102104837128325),(1334,45633759518740),(1335,83023128215684),(1337,4095636601008770613294),(1338,69823350833184),(1339,69825498456112),(1340,1148557009711120606),(1342,2140029502323630850052),(1343,139100905971886),(1344,9002970490152766119957),(1346,554002134774620196),(1347,136901345706132),(1348,572010484829143110),(1349,990910679572062229),(1350,139100905914525),(1351,3837386693623106936873),(1352,4095636594410358423596),(1353,1010190507854859483463891394592),(1355,9224471042172615540923),(1356,604186074354943536038968729682),(1357,3837377660034230853670),(1358,12013912236),(1359,139100368904325),(1360,76473634987712128990462130),(1361,414377900465627165),(1362,436895898602479645),(1363,136905708339381),(1364,4612100396326712680473),(1365,572025878327337013),(1366,12953321629),(1367,1013431975908450337),(1368,139104933036264),(1369,4685909894469454929945),(1370,9003056068993060806852),(1371,869299193499615293),(1372,869299193498804257),(1373,8781695134059420057773),(1374,130857454665901),(1375,562985691106377760),(1376,136904768676053),(1377,9298230997419579539660),(1378,9187586561774072807576),(1379,1071984268556165296),(1380,140204578291884),(1381,137997098647612),(1382,136905708339284),(1383,9298230997419579277484),(1384,810733700538114069),(1385,114905475416096),(1386,69825498677280),(1387,106115489980583),(1389,9187541525778134745284),(1390,136905708339252),(1391,12953551008),(1392,184665178586136593),(1393,468430992873545735),(1394,83015275585556),(1395,563017029805252677),(1396,9335178535360200933549),(1397,134153036538020),(1399,1040433780048076967),(1400,105011884277870),(1401,1099004215777730733),(1402,563009333223923732),(1404,106115557138606),(1406,68725651431484),(1407,563003285440069692),(1408,9335151507164830122148),(1409,382843355278901268),(1410,85767611424789),(1411,1098981675319574661),(1412,1098977826827509908),(1413,382835108740366361),(1414,71333560125763489279221905),(1415,9335097462319832473764),(1416,436896998315434013),(1417,864776896871931929),(1418,69825297104947),(1419,47830903496724),(1420,436900846605959197),(1421,563003286043729945),(1422,53332152623124),(1423,140204176163009),(1424,74356280566222827522080855),(1426,122602056810528),(1427,81915763957782),(1428,1148557009711120574),(1429,88516524711956),(1430,8560320698775009263749),(1431,572010485164728352),(1432,238708374114467845),(1433,117661570228391),(1434,62870636653085369849487502),(1435,68725651243059),(1436,563000534983155732),(1437,572025878662783005),(1438,135252682129459),(1439,7674624745369370738828),(1440,8449599696438547349637),(1441,454896551270359060),(1442,105011884302433),(1443,9003002017000365522965),(1444,604181237950603217833564741682),(1445,292763115857453076),(1446,9224480056518695886995),(1447,1121531562716471449),(1448,1121530463204860057),(1449,9335025395928627650713),(1450,382841706011574301),(1451,69825498619933),(1452,121506840191070),(1453,999917878962200729),(1454,53332488675393),(1455,53199193175658590463164552),(1456,9298023808193998979227),(1457,292766963879641105),(1458,7084252354570109820981),(1459,69825498677313),(1460,572025878663045185),(1461,623995531359238162279860240532),(1462,53332488675360),(1463,9002984003701568995476),(1464,562985690770677785),(1465,69827176415297),(1466,69827176357953),(1468,486445941139071012),(1469,140199679328406),(1471,562997787881807901),(1472,130857454641328),(1473,136901815607460),(1474,16711983285),(1475,69823350931488),(1476,16980123808),(1477,562996688168656916),(1479,136905708282069),(1480,16712106215),(1481,139650863194285),(1482,117657945956485),(1483,16443228326),(1484,74357239914028594649227462),(1486,292763116058705949),(1487,9076811514592278274246),(1488,118761685827731),(1489,118207634522244),(1491,1062976519612530855),(1492,1148555359034204353),(1493,74357239909522245437104278),(1494,79167588868105),(1495,140200686035104),(1496,25691813696313195137073177),(1497,9003038032051945513128),(1498,135253286338695),(1499,1098981675319353478),(1500,38387490413869084560539692),(1501,16711999704),(1502,972869339471618183),(1503,73752444805181622010978437),(1505,12953493664),(1506,1013431976446255264),(1507,1013428677844263072),(1508,74357424264355398253084825),(1509,9076838540034976899143),(1510,105011884302430),(1511,105011884277854),(1512,972865490711134341),(1513,136904701649049),(1514,1107991623152033952),(1515,139102516584605),(1517,127006345150639),(1519,140200686010534),(1520,609134509597110200597730304150),(1521,9076811516241478590614),(1522,140202632167596),(1523,9076843046387409870919),(1524,126451958226985),(1525,139105000005820),(1526,8302003195060381991048),(1527,69827377684542),(1528,121510263562405),(1529,69824827531286),(1530,9408911461310067622054),(1531,140200685936800),(1535,1062963874222170272),(1536,127005539614855),(1537,9261364533069014925476),(1538,1144019871287713966),(1539,9298023808193663434908),(1540,1031423832416747653),(1541,135255970693295),(1542,140204712542383),(1543,135252078354582),(1544,1139548706582134934),(1545,130855843790957),(1546,495453140528439334),(1547,127006345175190),(1550,572025877857574941),(1551,135251876954175),(1553,140199880654998),(1554,544992186539229222),(1555,69827377684545),(1556,76775866442597092035838100),(1557,140200686035094),(1558,140204712632501),(1559,1148553160883183793),(1560,16711876789),(1561,136901949825159),(1562,1139534415213011092),(1563,139101174472878),(1565,117108257235078),(1566,1148553160883159219),(1567,9076870068535266418886),(1568,73752444949314401467441285),(1569,9113664467040757555333),(1570,69827377872958),(1571,1148553159809417388),(1572,138548934615101),(1573,9335115476717939490980),(1574,1148557009710751925),(1575,16712007861),(1576,69827377766429),(1577,571992890360987677),(1578,2109620692289712716710386317246500),(1580,68916630981380948010377385),(1581,1098977826223325317),(1582,1139510222869659781),(1584,1013431976714764495),(1585,1148541614803321039),(1586,117112149426308),(1587,140203236540585),(1588,1139540462392541341),(1589,1148524019664150688),(1590,139103321989265),(1591,9003002017000365129797),(1592,131400163344446),(1593,73752887684684622807072900),(1594,564567155771003225575670390932),(1595,4612172464368527310884),(1596,3136320334185749331972),(1597,1121517267924459668),(1598,56826191711672146827321412),(1599,1148557009576493229),(1600,9076766473646993752159),(1601,382843355748802580),(1602,16711868629),(1603,31131979875570177766735876),(1604,1148557009710989502),(1605,9335079442970970595496),(1607,9261373529272213880982),(1608,144131132672245765),(1609,53332488708128),(1610,572010484694515741),(1611,572010485097168925),(1612,572010485097603104),(1614,1148557008100319422),(1615,139100838273117),(1616,53332421550112),(1617,106115690897505),(1618,46731391868947),(1619,121502545199136),(1620,1148540514956067020),(1622,609133602644441519251971555463),(1623,1139544860908814523),(1625,25389360799403214108672004),(1626,69825297129531),(1627,125358017388709),(1628,8117540287063797440645),(1629,1139536614907093149),(1630,121501739794452),(1631,8523595835),(1632,1787975784061992985),(1635,53332622934041),(1636,134702322122836),(1637,68725651243067),(1638,68725651234845),(1639,14429642884),(1640,69827176046639),(1641,69825296998447),(1642,468430992672219143),(1643,68723839295520),(1644,468430992873758767),(1645,69826370846779),(1646,140204712566957),(1647,309510701893295798951851851801),(1648,12953575596),(1649,81915763957768),(1650,405368501919383568),(1651,9335115454169695895584),(1652,118210252152982),(1653,127961125034878453847724438508667156873220),(1654,122604070346814),(1656,4575283472122811891761),(1657,9408979025202096021672),(1658,626464157735272228321751769156),(1659,2361444477154332344336),(1662,3099395315889243996164),(1663,3099395315889445421062),(1664,468400752277233669),(1665,563003286044188704),(1666,1071986467646316689),(1667,4575283473772683313201),(1669,468430990793400358),(1670,68725584339004),(1672,68725651284027),(1673,3763397025106856566790),(1674,382828510462550021),(1675,486445941273698340),(1678,626471413061253009550160543838),(1679,3837386691975785865248),(1680,1819489987478298665),(1682,139101174407316),(1683,571992890025566240),(1684,1148545463832150192),(1685,486445941273698372),(1686,1108013067185963183),(1687,139101174407332),(1688,37480722140567033904218156),(1689,468429892825489444),(1690,140204712902837),(1691,2515249074903823188992562502352900),(1692,9003002018100078477460),(1694,117110941851805),(1695,3431436709216217350150),(1696,140204712886453),(1697,9408708771832266457120),(1698,9408947493957323702462),(1700,140203236507838),(1701,9076798002144061571204),(1703,73752518749803148616515732),(1705,752158315127275528),(1706,314465183056012789434441646124),(1708,50583642480708),(1709,69826371108929),(1710,76473561164703735578198173),(1711,1148553159809441964),(1712,131400163344478),(1713,563003284902903825),(1714,563003286043754525),(1715,140203236270255),(1716,139103590383803),(1717,1139548161054310573),(1718,12953534641),(1719,1139548157161939118),(1721,9187505472788638302376),(1722,1108012515215138985),(1723,959366238379032733),(1724,1148554810553598168),(1725,4362461201),(1726,562985690770808864),(1727,3837386693622905561120),(1728,130307430326404),(1729,1468220762757849127),(1730,4021840609817492029444),(1731,269901155104287026273338302525),(1732,468430992672694351),(1734,130300517253180),(1735,1148538315999994054),(1736,563017030878896181),(1737,131407076188294),(1738,14966907031),(1739,119859250946199),(1740,136905573982361),(1741,436900846606229533),(1742,9187451443338951557268),(1743,140204713033900),(1744,122604070322238),(1745,76473782561664169179316385),(1747,76775866208406612676558998),(1748,16980582616),(1749,139104932864153),(1750,9335065929974743072916),(1751,139105000005852),(1752,121504558719036),(1753,136904298635417),(1754,140203236270257),(1755,126457663250569),(1756,609136020865042665328319053961),(1757,1044961021591658672),(1758,9076770959651415163015),(1759,9076798002144061571225),(1760,104465349918855),(1761,139102986404013),(1762,7969808679346279424133),(1763,126458804101254),(1764,609136020532996765652402487430),(1765,74357424381469331744276614),(1766,761196308224704647),(1767,972865490711117959),(1769,8412674663849263308932),(1770,73752887527039391577047172),(1771,959370086871089300),(1773,9003056068993060610221),(1774,53332153073729),(1775,9003074085041173471396),(1776,9076770979996407218326),(1777,1035953266741813289),(1778,9076834016644946051240),(1779,77078245480474284438044850),(1780,16712122597),(1781,17114800357),(1782,1139540463198052540),(1783,106114617499709),(1785,1031423832416821381),(1786,972895731307823239),(1787,563003285842878496),(1788,563000535318634528),(1789,1107991623152009366),(1790,9003002018649834406021),(1791,9187469459386929922181),(1792,238708374383042582),(1793,4685909891720541642781),(1794,53332488675357),(1795,1013431976714305681),(1797,140204511650014),(1798,1148548761964372158),(1799,140202833731774),(1800,8523368657784919343254),(1801,1139540462862344349),(1803,9335178535359059861661),(1804,1783457341564592145),(1805,626471412802998606266216390804),(1807,9335065929974743187604),(1808,544758906216522944908151144581),(1809,9076770979996205965462),(1810,1121518367436087446),(1811,5152341173534926822957440892027030),(1813,292768063391268881),(1814,1121499673456427156),(1815,136905574113496),(1816,8302034753246813757597),(1817,47833118089224),(1818,9076798002144061571207),(1819,53330676531248),(1820,1121518367436087431),(1821,1139547610493419735),(1822,9076770979996205637767),(1823,1013430876934611104),(1824,17114800359),(1825,139104127328388),(1826,14314894102872073764880),(1827,9335065928323797557396),(1828,1130525566757953671),(1830,1062977069368484009),(1831,968373436022988947),(1832,9408852908468806017232),(1833,9003002018649833898131),(1834,1071986467646464175),(1835,9408852908469007302810),(1836,140201759989950),(1837,74357129233564152391417988),(1838,1139544861982818515),(1839,16711876777),(1840,9076798003793396162695),(1841,9187469458837173674137),(1842,126455112474729),(1844,1062977070777794597),(1845,1062977069301235887),(1846,1117020816129425449),(1847,436884902144081949),(1848,609136020754362200886062203014),(1849,69825498456124),(1850,1107983376008601623),(1851,9076798003793396162710),(1852,1148557008301646017),(1853,8302007697010741919892),(1854,140199880605846),(1856,968378385436033174),(1857,140204712960220),(1858,140200685912214),(1859,9335065929974743187652),(1860,1148557009039925461),(1861,127005539770518),(1862,959366238378950809),(1863,1144037465621381325),(1864,136904768659609),(1865,69823350874141),(1866,1139527816666587289),(1867,139104932765849),(1868,139104933036263),(1869,626473226745202394264494555204),(1870,125906229469332),(1871,1139516820744937641),(1873,562985691710398496),(1874,8301958157414907936913),(1875,136904567349401),(1877,9335115477817450897565),(1878,127005338443912),(1879,127006345150630),(1880,9408911461862038323398),(1882,887308094182588581),(1883,88859885128367218314510342),(1884,1121513417351659677),(1885,1842018980395655174),(1886,9335178535359059845294),(1888,563017029805056045),(1889,69824827506713),(1890,51682885672985),(1891,614085967227608350223638904980),(1892,1013431976379072665),(1893,563000534513369133),(1896,572010484829167638),(1897,563003286044188737),(1898,563003285574426689),(1899,69824827367446),(1900,1031423832416788613),(1901,35735805804564),(1902,105007723020320),(1903,136904298913973),(1905,562985691710226461),(1907,292749920375586836),(1908,35738289143837),(1909,68723839320093),(1910,563003286044024861),(1911,1148541614467629209),(1912,103912372183072),(1913,106114617516182),(1914,69824827367449),(1916,69823350931481),(1917,1067410293070250020),(1918,184665178586120209),(1919,972895727750684807),(1920,1148557009576632508),(1921,1098994319703179412),(1922,136905708437673),(1923,9335097462319832539309),(1924,1148557009174192318),(1925,140204712976574),(1926,125358017388679),(1927,136903627546777),(1929,572025879535558743),(1932,1031430430090764457),(1933,122606351818844),(1934,53332488675353),(1935,7121298999746992775313),(1936,563003285440184340),(1938,106115624206397),(1939,16712106216),(1941,9261364524271848161428),(1942,9408979023550479843517),(1943,1013430876934627488),(1944,105181121517887267174752284),(1945,53332622835737),(1946,4685909891720273322016),(1947,436884902009765913),(1948,136904768757975),(1949,4612122914324513988628),(1951,9372008966515296960686),(1952,116561924366501),(1953,1139538264174731440),(1954,1148541614467260561),(1955,544758907139085345617897300116),(1956,69219305180665321144688788),(1957,1148557009912430780),(1958,544996034964398118),(1959,544992186538844167),(1960,544994935452770340),(1961,436900846605934617),(1963,83572547723273),(1964,4464575992129231691817),(1965,1148552610657870031),(1966,454892702778163205),(1967,3837386660635610390535),(1968,136905574064281),(1970,139104933036201),(1971,75566940623003356736667826),(1972,2990417),(1973,626471413061271037147977580700),(1974,139104932864213),(1975,47833453633555),(1976,16712106153),(1980,9408979022453182972082),(1981,139102986346669),(1982,139103322218702),(1983,1148557009711169761),(1984,1324083581899038729),(1985,423386199231766547),(1986,9371702663459204046949),(1990,563017029335531597),(1993,8301994206003068993669),(1994,117110136447109),(1995,572025878662840349),(1996,604183656060510382628975837316),(1997,139652338819167),(1999,85771571437601),(2000,9408852905719624155286),(2001,1013431975707672733),(2002,1139534415213011140),(2004,53332153114649),(2005,67103352950413652806238343),(2007,69826371051545),(2008,50033618206745),(2009,3763487110841554223108),(2010,382838957635182617),(2011,1022438075987951764),(2012,53332622811168),(2013,1008928926910300366),(2014,1121515609998917656),(2015,9076870068535265902742),(2016,191870819483724),(2017,307037240588872628475169177628),(2018,345768926617067603884948835995023912353942),(2019,423372451980943379),(2021,222853690697250030531020988462),(2022,16980582632),(2027,1475820599486753849348),(2030,1148557009912447198),(2031,16980582569),(2032,139103321989273),(2034,122060287959187),(2035,454892702778335252),(2036,1044931881915957381),(2037,954848886466486293),(2038,8744747577974843482260),(2039,71939646596761015184359593),(2040,118211661512857),(2041,47833118089236),(2042,864795044384989340),(2043,1787942797505085444),(2045,1783478785128718412),(2048,562996686692458525),(2049,9408965512754617893036),(2050,8117526774614708363397),(2051,3726656680787848798228),(2052,117661570228361),(2054,3763541157889266212870),(2055,1108003717779865753),(2056,972865490711109768),(2057,9076901588234025877654),(2058,5608458739295711297553),(2059,13745371881480),(2060,382835107062530056),(2061,972895727750684808),(2062,7969952794534355206277),(2063,1148555359906750654),(2064,1071984270166507591),(2065,69827377856604),(2066,589329282504707858800415850583),(2067,604186074354943536044875022504),(2068,69823350833181),(2069,7969961830870668173448),(2070,69823350833177),(2071,9187491977934352736390),(2072,9335065929974877429893),(2073,69825297096763),(2074,135252682383526),(2075,468429893160902701),(2076,66498963746517840032841861),(2077,391859901187923993),(2078,1842007985816510510),(2079,31131795439656287464644612),(2080,4612122914324849532953),(2081,436884902143983641),(2082,74357424408491479600349390),(2085,68726725238869),(2086,122601385664537),(2087,118210252030105),(2088,136905708208309),(2089,40878426359450087458638480498427609236),(2091,35738154827793),(2092,126457663250599),(2094,69827377856572),(2095,572025878662881333),(2096,2576175538225075449395465706487852),(2098,604183656060523895077528502404),(2099,382843355748802585),(2100,7969714099905612619911),(2101,454896551270432809),(2102,1148555359906750657),(2103,810742502202318997),(2104,103907406004244),(2105,68723436593188),(2106,572024229798355023),(2107,572025876515299353),(2109,30831187487404843432730630),(2111,3837377684775725506565),(2112,4464575992130506661895),(2113,103912372183065),(2116,122405252013124181435760646),(2120,14646899455855209553926),(2121,4612122903329531928601),(2122,1819524072808636460),(2123,563017029469773901),(2124,8117540287059636330629),(2126,1139540463197888669),(2127,1071986468787191953),(2128,2398315442904628437009),(2129,554003234286264358),(2130,33551012273072582468943916),(2131,468430992672546863),(2133,53332622876701),(2134,240187571441019951737509085201),(2137,65289853454952273038524448),(2138,436895897461628957),(2139,14647097629632178044934),(2140,391835709247488007),(2141,139103590645886),(2143,122106193546838133239447581),(2151,906210194384828244073138995238),(2154,572025878461669447),(2155,572025877991931983),(2161,563017030409093165),(2162,3763563672035219521540),(2164,1148522370530853014),(2167,123709890871453),(2169,76472380379406792505098386),(2178,454899300049461268),(2183,4612176961917619044372),(2184,139103052759068),(2185,801732003204415590),(2187,292763115253374996),(2188,3726535066004918345748),(2197,563017030409134125),(2198,8117378109642684268596),(2200,217707664891948),(2205,139100368904345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755731 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b41f8822515bd 0x284e50984fd154a 0x1d5c50bc9bb1b51 0x30ba509c9271426) (w 0x136c64446eb8dd6 0x2452516c7750f76 0xfac48a4a4b9a4a 0x5dc6f4888494a3)) (q (w 0x27464e88a4b122a 0x1c645f580451229 0x3f7c46a8a5113a2 0x189c64549d19426) (w 0x249a509c3eb110a 0x86c57049d193a2 0x29c610d8efc9497 0xe2253dc56f0eb9))) (q (q (w 0x31b45d64a8381ba 0x29ee3978a7a952b 0x11256cc7e113a1 0x2b5c6f2404587d6) (w 0xad44564ae1870a 0x1ba620d86e8856b 0x10ee0c486250875 0x251a456c72f1405)) (q (w 0x14543ae8a7b0876 0x27440ab872f0a6e 0x127a21dc74915b2 0x28f444c449f81f2) (w 0x10ec49349d186de 0x280e35d84168877 0x123251ec7770f41 0xfbc2544a7b8b0a)))) (q (q (q (w 0x197401b8eb508c2 0x1cdc35986970cb6 0x10ec1664ad98c76 0x23847f08966859b) (w 0x2bde21d894295db 0x1b447858a030df1 0x12a42304a039b6a 0x3aec42f4afb84c6)) (q (w 0x219e27e852110ce 0x22a2591c7130d05 0x2c0256cc90315b2 0x145456c4b018e6e) (w 0x2b6657b835f059a 0xa04157816f0ffd 0xd0429b844d16ef 0x1be4359826a96fb))) (q (q (w 0x2bbc36a82a91fd2 0x2df41f783df186e 0x3aba577c35f0682 0x27741574b8d86b2) (w 0x1a345778ad89737 0x2b664a088d5059a 0x3c22577cf8512e5 0x1a345be4ba58dbe)) (q (w 0x30dc6b68a0496fb 0x378c3598beb07be 0x23fa502c7750d1a 0x24f25e0c91d0d2a) (w 0x7e42c78b2f0466 0x2f665e088851916 0x197432d8afb1229 0x2f6439b863b0d66))))) (q (q (q (q (w 0xb34346851511aa 0x1be257dcad915ee 0x30dc3598d6d0daa 0x2bec1ef83eb1782) (w 0x2b6457b82cd0d1a 0x277c5bb88d495f7 0xd04166868d0a6e 0x250456c8a5115f6)) (q (w 0x1a34501894695f7 0x25e4502890c9783 0xc1c48f4a059782 0x29445be430792f2) (w 0x2bec2d58a05060e 0x2bdc166878315b2 0x3dac25286fe859b 0xc1e39b86b313d6))) (q (q (w 0xc1c47a8b1912c5 0x11340fc82330bf2 0x1a3428a834114be 0x106c4b945ab800e) (w 0x11342228233060e 0x16ac28a834114be 0x1c34688d51206 0x2bdc00386930d1e)) (q (w 0x2a945764307859a 0x24841f888f909fa 0x16ae21d830707d6 0xfc43c184e911cd) (w 0x240c05e893c954b 0xc1c46a8aa51622 0xb342d580070d26 0x2f618383eb122a)))) (q (q (q (w 0x2fac2c787211531 0xb3639b86b313d6 0x2262183c7e10179 0x2e922d5c521193e) (w 0x2a6661b83ef082e 0xc1c4be904d0311 0x33820c4c43b017a 0xd3404f43079d3e)) (q (w 0x10ee3928994813f 0x1a4c14787e11409 0x14403f4995800e 0x251a552cfe9140b) (w 0x2b660ab853702b6 0x26543c185f71221 0x6243f08ec50bb6 0x1f8456c45f7817a))) (q (q (w 0x7922fbc5f7017a 0x32f40eb41e584f2 0x2b4427e8a3f089e 0x2774003868d03ca) (w 0xf7c1f78c371206 0x17dc4ca83eb07e2 0x2c205ec0bd0312 0xba415a41898b1e)) (q (w 0x17de6b48d6c856b 0x265612f8ce1088a 0x1ddc56cc6d30919 0xb542548beb0df2) (w 0x1974813865b05b6 0x24c439b86b30c76 0xa3c34a8693125e 0xe8c7574aed8d1a)))))) (q (q (q (q (q (w 0x249a57bc6e7074a 0x1aec3f140bd817a 0x275c35d8d9e8fc7 0x151436a82c095f7) (w 0x151635d87210ef2 0x1c843bc8d2d1111 0x3fcc05e48898f42 0x1aec16b86f89623)) (q (w 0xecc73980bc96fb 0x2f063a98fbe974b 0x5143e98d2114ed 0x41c7398ed1076a) (w 0xecc7394bd981e6 0x2fe617f86f897bb 0x1b9635d86e51b3d 0x3f344a38bfb9e96))) (q (q (w 0x2f6427e85aa97fb 0x3fc2d54bd9817a 0x2f6449e8dab11aa 0x13f47e6868d127e) (w 0x367a2d5c91517fa 0x2a341fc8bd98db2 0x23b40828b4297fb 0x24fc4a38bfd1833)) (q (w 0x1a4468b4c1b8766 0x306e60d85aa9843 0x2d0a185c30b17f1 0x26ec49f80ff0766) (w 0x1d2460d8ba50eba 0x16ae48a85ab0e5e 0x28d436b8a7b0f79 0x1e8435d86b91b3e)))) (q (q (q (w 0x29ee3a7877513ae 0xdb25d2c10506dd 0x16ac4a14bf9869a 0x409c16d865c8b57) (w 0x1cdc38c871b17d6 0x16ac6f4869d0d66 0x3a0c3a781a88b57 0x1ddc2df87a48353)) (q (w 0x240c2d589429837 0x30be69682c08b57 0x28ba61cc7210ef2 0x2a3414386d510fe) (w 0x19742548f4090ff 0x1cbc5f5872115b6 0x229256dc69d0d66 0x1a5c6ef4c578766))) (q (q (w 0x323636f8d9e98bf 0x5a264dc4e50c39 0x1e7264fc06d0432 0x59a2e9c6bf0ba6) (w 0x89c31a4cab80ce 0xe8c1fd4cb18ad6 0x1b0430c8b0e9987 0x2c3e111817a8c33)) (q (w 0x67a662c23f06d1 0x15745ad4cef8b16 0x33e61a98ed896b7 0x34fa67dc5592061) (w 0x1a445474d09892e 0x343e2ae902a951f 0x34b240fc737103d 0x1cdc2e94d178ea6))))) (q (q (q (q (w 0x34661658d308ba7 0x195a68dc5031f61 0x1d3c80146578e66 0x151634c85449a47) (w 0x1ffa696c6911535 0xaec0f247ff8d36 0x1cec1fb89fe83cb 0x576021815c93ff)) (q (w 0xc12698c3d12001 0x1d1474c430587ee 0x28d43608f4a9a77 0x30346f28cf3185a) (w 0x16ac4a383530e92 0x10ec3964d3f9a76 0x35cc16f8c1b0a26 0x2bac2f285370c7a))) (q (q (w 0x55c006813114fe 0x2f42128c290a2a 0xa3400487a90e5e 0x1d2460783530712) (w 0x8740b181371bd2 0x1e12289c0bd0e92 0x144c05e88d52276 0xfdc2e58c8a8a27)) (q (w 0x144c5888a168f0b 0x144e69f85ab1a76 0x285e4b28e0311ed 0x144a588c2df0f3d) (w 0x1de450c45139fbe 0x2a3450cc7a10f46 0x1c64392838c951b 0x144e28989429837)))) (q (q (q (w 0x163c22783950f49 0x44ec70188f8872b 0x29ec0788d9e8f4b 0x2e2078ccdd0e76) (w 0x30b41b989d71766 0x2e639d8353181a 0x6925f3cbe70f65 0x1cbc3a480bd084a)) (q (w 0x69607485371f36 0x4dc0d28bf312d5 0x2f42d584251852 0x1d24397851301d2) (w 0x144c11088e0834b 0x1e9405e42218bca 0x259c4be82210b56 0xf8c5d941a5834a))) (q (q (w 0x37ac67942218e76 0x69407885aa8f4b 0x69603b817c81e3 0x126c5848b9504d1) (w 0x14dc3a48353150e 0x16ac397851301d2 0x2c1658288d48a27 0x3c60788dab0a25)) (q (w 0x3c60788b850b55 0x144e75e83010df9 0x3c62d587a501e1 0x16ae47681051229) (w 0x3c67ef80f11285 0x2e1646f80f911ed 0xaba078c0f11285 0xf8c53f86e704f2))))))) (q (q (q (q (q (q (w 0x240a5d9c73b1446 0x1a3c4864bf39152 0x1482485cde31216 0x1a3427e8a3f072a) (w 0x219a1cac0f1000e 0x13f429e804b20f6 0x1acc39b8e9a90cf 0x176c41f8eb0981b)) (q (w 0x3c45f98006907f 0x29fc61c8c0c99e7 0x1cdc32d844f1e0e 0x18ec68b87530d66) (w 0x30e638c8806981b 0x130c3348867123d 0x1ca41c34d3f800e 0xb6c8134d478e36))) (q (q (w 0x39946a6c63b18be 0x354635987370d1a 0xb346a88c0d1cc9 0x1c34684fd19e6) (w 0x2f9c29d42cd81e2 0x219a5f3c40d0bf2 0x3e6c6ee853b0972 0x219e27e8537124a)) (q (w 0x1f8e78587e31469 0x382a433c86712d5 0x219c3ba86d1107e 0x1c34680bd09fa) (w 0x3eca41fc0f10cce 0x182c067801f096e 0x163c2c285210a3e 0x119c0258d751d7a)))) (q (q (q (w 0x382c2ed853d0a76 0x1c8438988671e16 0x13f429b883f0e36 0x20fe33382cd017a) (w 0x14ec23382810d11 0x251c3ba8e0b0bb6 0x3c4003868d09fa 0x1a3c4bc4689859a)) (q (w 0x1fb44b2486792e6 0x303634789408fdb 0x33ce49f80f1000e 0x100c3d946898d12) (w 0x28bc39486c7071a 0x14f423381370d0e 0x35462f287531512 0x14f439481371d15))) (q (q (w 0x1a3427e85f917ce 0x1a2416680070ea6 0x1ffa6abc0f1017a 0x355c6794d71826e) (w 0x13f43a98be699e7 0x2f441f80070d1a 0x20fe0788cf30c76 0x2f9e35985cb1d55)) (q (w 0x2f9c4c285c708c1 0x317c32d825b107e 0x1c34685150c76 0xb3407880bd084a) (w 0x20fe67986b30e6e 0x3a0c4c2c58f16b9 0x2f9e05e8cf3128e 0x2ff42c78aa311e5))))) (q (q (q (q (w 0x2f9c4b58e8313ae 0x33cc359873709fa 0xc5456986fe9547 0xecc47482170872) (w 0x246c4eb83050b1e 0x1e0c5518925225a 0x3c4003868d017a 0x33cc35987370c7e)) (q (w 0x34fc3d94305859a 0x13f42f28a89081a 0xada551c0f1017a 0xecc227836f047a) (w 0xb3427e83950a46 0x14ea1cac6b30e6e 0x17e43d98ad38cd2 0x13f45518965081a))) (q (q (w 0x20fc07880bd000e 0x2ff447b4305860a 0x51c3f2483f92f2 0x224c44b81d71b9a) (w 0x23542d585cb044e 0xb341ca80ff01d2 0xc1648a830519e6 0xe5646e868f11bd)) (q (w 0x1c34684fd1aa1 0x24f4166828101e2 0x12e444348978d12 0x5a4544861d02ba) (w 0x58c30d813b0b3a 0x179427e821d147e 0x285c34788f4910f 0x380c44383952276)))) (q (q (q (w 0x3c400387ed017a 0x3e434785988fdb 0xe560748395170a 0x1f452e823b1d8d) (w 0x31745188bb3072a 0x1e0c29b87ed01d2 0x109434687570a2a 0x1a2418282cd017a)) (q (w 0x2f60788007112e 0xd409880dd181d 0x11c74e83f714fe 0x96440f82b70e36) (w 0xb3428a80bd0266 0x32bc16040bd860a 0x24fa098c73b14fe 0x40247f74133981a))) (q (q (w 0xade15f86d51d5a 0x1c845f5879b0919 0x224c40f85b70b8e 0xc1405e8cf304b2) (w 0x1c4c3d040bd859a 0x2df453d42cd8e42 0xc1678586d1146a 0x34621cac3b3085d)) (q (w 0x9144e84599876a 0x1f4c5a590948d13 0x1ac0338bf92086 0x1fb609d81628f37) (w 0x44141b7824b1155 0x207e84a84328497 0x1e84443c5d111d9 0x9de02082769127)))))) (q (q (q (q (q (w 0x224e1d983c31125 0x1a5c3598d4d13d5 0x16ec2e6848c912f 0x45c2868a2093a3) (w 0x245c7b6891a8a1b 0x28c62e88e12942f 0x1bf251fca991379 0xcc2964a7b8daa)) (q (w 0x11241978a1c9547 0x1dd457489a4865f 0xed46904a1d8e72 0xdac2018b3c95d3) (w 0x130c7d94b3d8866 0x176c6538a1c96fb 0x1dd47858e0b146a 0x2ece10088cc970b))) (q (q (w 0x226258ecb1d11a9 0x3fcc4944be78d2a 0x32be7f9892698bb 0xd344cf90e50a7d) (w 0x2f449c4cf38e16 0x1c2422a864e9a7f 0x2c7658e893c9a9b 0x355e2e18739065d)) (q (w 0x355c49f86c119c1 0x9141d98ded1eae 0x1ac679836d06d6 0x42e4333813f02ca) (w 0x100c1974cf3922a 0x239c29e83f1131e 0x80c0fd85f9116a 0x28fc488813f02c6)))) (q (q (q (w 0x2cac2e1873919e6 0x22d66578d3f163a 0x276e22389db0899 0x2c5a45ac8b511a9) (w 0xc041604a3f843a 0x15162a287a08603 0x28fe4a58a3f1251 0x2acc47e4b1d817a)) (q (w 0x22242c785d111e6 0x1f8c3a983c31657 0x33ce2f28ca6995f 0x246c4928889043a) (w 0x39d42194d578ea6 0xd24595820f1dce 0x1d4c6ab8caf06d6 0x186a595c7e30502))) (q (q (w 0x17942c785d11626 0x2cac49689371112 0x2c763f18b1d0ea6 0x24b449b8a6d1aa1) (w 0x2c741d98ff31226 0x3c7258ec2810fc6 0x34643264b2b8b1e 0x28bc3328b20995f)) (q (w 0x263c3d684030d8e 0x1d4c2f28d510e06 0x2c7658e88b48e07 0x2f458e8739147d) (w 0x170c2e588ee947f 0x222c50e8c8c963b 0x40842a0488b8b86 0x24dc7d785f90d8e))))) (q (q (q (q (w 0x4fc3b888eb1116 0x2f47f989291226 0x28fe51f88b50502 0x2f451f873918b9) (w 0xedc1e38828947f 0x140c3b68582878f 0xf3441445838bde 0x128c23143bb8776)) (q (w 0x22d434d8a3e879b 0x56e54c815a8edb 0x1db645a899b0ed9 0x23324cdc0170c9d) (w 0x1ce4472888b03fe 0x381c10988b0947f 0x267c43f85db119a 0x22241d9836b0e16))) (q (q (w 0x1d4c0fc8a3f0d36 0x2f446b85c30e72 0x1a6c778888890ff 0x235c2e187390ea6) (w 0x1db4468887f017a 0x1f8c472487f916a 0x234c45a887f147f 0x1c145ba487f8eda)) (q (w 0x22241d9836b1533 0x1ce445a87530d36 0x1db446b85c311a2 0xd641c64b21817a) (w 0x222c50e83fb146a 0x4dc59088e5137a 0xa043a985c310fe 0x2f446b8739116a)))) (q (q (q (w 0x1c0a43fc76d11a6 0xdaa445c2810d36 0x222c51f4b218696 0x1db445a887f11b6) (w 0x1a2c3948eae90ff 0x263c23386c70806 0x1d4c29e854113a6 0x239414085f91117)) (q (w 0x21fc6b8853702b6 0x56e45a876d0a6e 0xf041b782c50871 0x1ce42e889ca8edb) (w 0x1d946b0902490ff 0x1d945e787210e4a 0x272e77a88ea916b 0xa7a51fcef51259))) (q (q (w 0x4dc4454bcf8646 0x11642464c5d850e 0x355e1438a8c9aa3 0x1ce46b0c13f1116) (w 0x3dc2fc89cb0b86 0x24a24e5ca3f02b6 0x2f44e58a3f9dea 0x1c0e14087029397)) (q (w 0x35826b8c21d0865 0x1ce42f288ed0ba2 0x35ce09f888a9ac3 0x272c0ad80f71ac1) (w 0x276a4e5c0bd147e 0x17e445a49db845a 0xfc42e88d570f42 0x3dc4e5873911da)))))))) (q (q (q (q (q (q (q (w 0x15c47974a3f82b6 0x7542c584b3091a 0x8b484e8835039e 0x15c647783f1163a) (w 0x2df241ac2811ae5 0x1c1c3d68a89034e 0x91434a864d0e02 0x2f43c186a7135e)) (q (w 0x2cac70949af8bca 0x179441a8905135e 0x28fc47785711296 0x3a433380bd0a6e) (w 0x56c07680fb01ee 0x338419745719396 0xfc40ea8fed1322 0xcbc1168572865f))) (q (q (w 0x1e8439185331442 0x23e41f885d11462 0x14dc2b889ef12a2 0x56c07b80e9017a) (w 0x19c5be432f9396 0x15c60b3854113a6 0x245241ac1411955 0xfc44ed432f865e)) (q (w 0xcbe69d832e935f 0x17441f885451461 0x101c69045458e5e 0x21fa4e5c4390866) (w 0x1dd42e88a1d191a 0x382c0f681dc93a7 0x1dd43a581dd9d12 0x288647e88f313b7)))) (q (q (q (w 0x251a51fc9d312d5 0x3dc5108a3f13b6 0x28a24edc32f02b6 0x17fc2468a2197fa) (w 0x1dd43a58e0b03da 0x276c4aa88ef1296 0x56c07b832f017a 0x10c25c8d3693b7)) (q (w 0x3c740b3861d1f72 0x4fc10387a71a36 0x3af251fc5371f36 0x1dd478584211656) (w 0x56c07d8783147e 0x33aa51fc73913b6 0x10dc0b38393007a 0x346c16189290866))) (q (q (w 0x4fc10381f303ee 0x100c2ed8a350836 0x25543ba8f0b1c16 0xcbc05e89db147e) (w 0x56c07680fb01ee 0x2f40ee8916807b 0xcbc492874b0eea 0x28746cf415b807a)) (q (w 0x249436880bd122e 0x246c595832f007a 0xfea01ec03d02b6 0xac062415b874e) (w 0x42a0eec4630062 0x2352085c7c50fe6 0x8345c2403d807a 0x7de5e5853a83e7))))) (q (q (q (q (w 0x3b5a197c1470c89 0x7dc3d94393826e 0x194c29941f7931e 0x3cbc44789228c8b) (w 0x194e2b385c30c6a 0xc5421c83b31111 0x1a6c32981f916ee 0x276e3a985c30e72)) (q (w 0x1e8251fce9311cd 0x2df65c383b30fea 0x42844654bcb83f2 0x89c5e588fd1222) (w 0x276c32981f90462 0x170c39c803d0a6e 0x222457b8b7693b7 0x1ce434d82810ca6))) (q (q (w 0x315a57bc7530b86 0x3a46d68e47089e 0x24044978aed0d12 0x170c39c8af7112e) (w 0x14dc4ed8fe10ace 0x314c47c49db807a 0x7e44ed897d1266 0xf432982270466)) (q (w 0x22940748c6e93b7 0x23ca576c7390d12 0x2a2c1b74b779d26 0x2a42545c245114a) (w 0xdfc22244c38986 0x1e8c45a843b0de2 0x10ee3a987a11112 0x2232378cce11119)))) (q (q (q (w 0x10f41f78c3718ba 0x22364ed893c9113 0x40a41918af711fd 0x23a411888b70a6e) (w 0x28dc01e8653044e 0x2234492891b0ca6 0x118c743488d807a 0x22342b48e2e91d3)) (q (w 0x41aa446c03d0e72 0x223469f49db9532 0x2bde39b8c5e9533 0x3702374c74f0dd1) (w 0x1d8a5e5cc37087a 0xd3467f46578cae 0x106c7964c5386de 0x1ba639c86e898af))) (q (q (w 0x380262ec6db0625 0x1cac1c24c5f827e 0x1c1c29d4c8d8e3a 0xfec1d28f789957) (w 0x142c7418a1d0c7a 0x1b5c6cf4ceb8b76 0x35862dd848d1a7f 0x2726b9c25106e5)) (q (w 0x15a44fc409d80aa 0x3c2c67587929aeb 0x274475e4ceb8e72 0x14dc5fe8ff519d6) (w 0x1ce43ba87430c22 0x1aec2dd88a09b17 0x14dc6c58f4b0f42 0x1d0c3ba86110e72)))))) (q (q (q (q (q (w 0x1aec16b86fa9143 0xfee5fe83fa9b17 0x1d0c51683a31b16 0x228436b8fdd09a2) (w 0x1e8443f8cea9143 0x1e4c59485bb0db2 0x362a3c9c7750e72 0x1afc246487f89a2)) (q (w 0x23543b888ec9653 0x1c946708ae099d7 0xfc470987a10d76 0x1d2467585d10a8a) (w 0x5a22a2ce970e72 0x174470b4ceb81ee 0x1ddc6a84da58e72 0x195a0ebcdaf03ae))) (q (q (w 0x195402246578ad2 0x8e232ac3eb0eba 0x35bc35d86ef099a 0xdc439287c10f3e) (w 0x35b429484451c5a 0x1141108c8b154e 0x195432b8bd7110a 0x194a022c73907d6)) (q (w 0x113c44f42218466 0x133639186a70a66 0x1c8c3848efb0f39 0x170c39c8aed20d6) (w 0x13343d04655848a 0x3a432a83b31bda 0x13362e187390d12 0x227e4548655927e)))) (q (q (q (w 0x239a576c7230a55 0x3a405848e78ee2 0x1bea058c7390a66 0x136e27687e709b6) (w 0x3706331906f0a65 0x13b437d86db186d 0x20426e6c3df1ada 0xf7e1ef8c371ada)) (q (w 0x20463a78a350f25 0x376629b8dd1943a 0x1d3c6cf887f14f1 0xe9c1fd487f8dae) (w 0x170c48883fb9cae 0x1d3c7bf4d9f8a16 0x1ce46cf84cd12e6 0x377e2ff8e0a9b3f))) (q (q (w 0x1e646cf8aef1216 0x1a942894d9f8d76 0x181436b874b0f7e 0x13b42e1873903da) (w 0x2bbc26689108a27 0x12342898aef92e6 0x144e3cc86b91b3e 0x144c2e189a515dd)) (q (w 0x1e662e190ba8a27 0x33746168d611389 0x2c1c1344aef9096 0x35861f583531a5e) (w 0x34940fd80e9162d 0x34960928374962f 0xfac39c8c6f19e9 0x3a32637ca070e46))))) (q (q (q (q (w 0x36b43958dd3006e 0x170c0928567137e 0x35062e18d4099eb 0x32dc1bb4d9f928e) (w 0x26846d6872b0d72 0x32de2e187391c3e 0x31fa50ccc371431 0x204639c881110fe)) (q (w 0x20143738e6b0581 0x1a7c35987210ef2 0x2e5450281e08dcf 0x31b467082791466) (w 0x26820f0c2bb0682 0x1f62402c88f035e 0x13cc31547d9943a 0x5ac3ec848d0c1e))) (q (q (w 0x159c329888f100a 0x17fc64447d98b86 0x28743a78a35091a 0x1f642e188e51096) (w 0x142c1fd47d98a6e 0x170c50e8739137a 0xfee4a3884b091a 0x66400581191f31)) (q (w 0x212c246850b1cae 0x4c415f8bd70e72 0x20164a385c31ef6 0x70c23e8f0d0a65) (w 0x3af41868cc309c2 0x1c743a587bf0fce 0x7b436b8a1d0c0a 0x170c39c8775137a)))) (q (q (q (w 0x14dc4a384ed090e 0x49462c8dac940b 0x31662e18567137e 0xc34270809d08f9) (w 0x18143df87e7046e 0x1b6c276848b090e 0x1a6c4a38f7b0262 0x4c419686db0dfa)) (q (w 0x31647bd84ed0a6e 0x121c2e18a0517ae 0x1ce46fe88e8813b 0x1b9c0eb430d8b86) (w 0x26fc5a9815a89c3 0x170c4de850b1cae 0x3cba0adc5670e72 0x330a373c5670466))) (q (q (w 0x134c72c8999137e 0x159c797862b044e 0x11d434548e98c0a 0x4ba144c6e10512) (w 0x3dc344447581ba 0x28161078cea8dc3 0x1bea372c6e51d11 0x39747434b538dc6)) (q (w 0x170c39c8d511652 0x31667bd81309653 0x41aa661c49908a9 0x246a675c3b318a6) (w 0x1ba44934dd395de 0x1a9c67589d69bc7 0x42047ac8f510932 0x24fc48180bd048a))))))) (q (q (q (q (q (q (w 0x174447b4ceb8e72 0x41ac1d983c30f42 0x275a6f8c739121a 0x142c353848d10fe) (w 0xd243848f790c9a 0x39944868df1048a 0x212c3ba87390c7a 0x7ce0f989089be3)) (q (w 0x242639c83b315f5 0x7c69081a70fa5 0xdbc385834b069a 0x1a54122906b114a) (w 0x100c484843103e6 0x33ac6f88f0b0da2 0x85c47a41f39bc6 0x258c4b68b8513a6))) (q (q (w 0x7ce6f18ceb03e6 0x7cc37480b91225 0xc540458c149213 0xecc61084390522) (w 0x163c4d287a10d4e 0x8346ee861b09c6 0x1a3c3ba87390bce 0x374c33386a51206)) (q (w 0x22e48481f30eae 0x247c37e86d90261 0x100c18a8f0b0d4a 0x1e841d984330872) (w 0x186c271858f143a 0x1ce42f3820d1bba 0x374c04587750eae 0x2472045c90903e6)))) (q (q (q (w 0x22e0f9808b0172 0x115205cc22f1711 0x341c42686891a02 0x186c68f88370b1e) (w 0x28c44768201192e 0x18dc05e8783124e 0x3d4424c86a70d1e 0x240c4a38f59048a)) (q (w 0x10ea0f9c5371f36 0x7e4444861b0b1e 0x251c4a089271712 0x7cc29b8f9b0e72) (w 0x7ce49f808b127a 0x29dc5218d1f19e1 0x3d44206820d1bba 0x18dc3478903048a))) (q (q (w 0x282221dc783128e 0x17446ab8e73116a 0x24342f28739147e 0x2dd43b28892909b) (w 0x251c426873913b6 0x24f40f9808b0876 0x2cac3ef41f3927e 0x24946b08e951ef6)) (q (w 0x10ee39c8783126e 0x4946378b591109 0x3dec59588ce8fbf 0x23fc4808d611d2a) (w 0x3c745d9484d8e72 0x1f7c7bd858f0c36 0x24544938d6117ae 0x179442686950e72))))) (q (q (q (q (w 0x24f404581f30876 0x16962d2861e8877 0x42fa3efc317086d 0x187479a8c9710c2) (w 0x32d447682171f72 0x24544a38bd70bca 0x10ec0f9808b1206 0x236c1d98d24909b)) (q (w 0x7fc1a98ef5170e 0x246c4b58bd711e6 0x22c39c843b109a 0xf1c21c408b83e6) (w 0x22e045893e83e7 0x1e4a21dc2911e99 0x213621285370e9e 0x2bbc6ec881113a1))) (q (q (w 0x1fb484448118a6e 0x34840f9488981ea 0x42040a0857083e7 0x7cc44480050002) (w 0x10ec62a4001996a 0x10e421984070f56 0xa4c61241f38c6e 0x58c0b48f510a72)) (q (w 0xf1c3d180f50d4e 0x17d484081f30766 0x1f7a000c0010bde 0x7fc47941f38816) (w 0x42ec2c78b6c878f 0x378c10088fc8877 0x10ee21d90bb0ba2 0x138c2788f9f0c39)))) (q (q (q (w 0x35444938a3107be 0x1ddc39186b30162 0x10ec2f28daf13d6 0x249c52889ea8163) (w 0x2ffc61b40b18162 0x17dc37d453983f2 0x2fac3b287ad0d8e 0x14e62f286b30a72)) (q (w 0x14e42b8c20111d5 0x186c30b84e30ba2 0x10ec2f280b10b1e 0x39cc4a340b18116) (w 0x26144f583b31d06 0x22e49e808b0162 0x3a0c4eb887f13a1 0xcce19982c08163))) (q (q (w 0x112a21dc5bb0919 0x2bb43d04539845e 0x1ce470d45ef8e72 0xae615c88488bef) (w 0x16ca045c6110115 0x314c45245b39f82 0x32423d5c24520d6 0x1ac59847df80d6)) (q (w 0x21fe79a861c9093 0x14ec29e804b2019 0x224e17082c09113 0x17762ee85950c35) (w 0x3532374c6e9128d 0x9241b783690202 0x21844f988510776 0x24fc2748c9710ca)))))) (q (q (q (q (q (w 0x163c50c82e9197e 0x1e0c43f861b1f72 0x42a080c425017a 0x33c00e804b0402) (w 0x29641b583690a76 0xecc2018b15131e 0x4040fc844d0896 0x55c39c80bd0dd2)) (q (w 0x9ec48a808b0682 0x10443d940cf8116 0x184442689728203 0x92c67f864a8217) (w 0x14ec0a181450e0e 0x42c7e584b90a82 0x2f43c184051a32 0x17747dc861d06be))) (q (q (w 0x10cc2018b9d05da 0x50e06789270786 0x92e31b8d1f106d 0x25cc0858a1d1469) (w 0x3cc412588788217 0xeee50789468497 0xd8466c8d191ea1 0xeec2018433086e)) (q (w 0x1c3409b83490696 0x92c281857b0a7a 0x186c05e87830c6e 0x2de2125c61d1f72) (w 0x10e408182490596 0x1024202857d0f9e 0x251a081c88110f2 0x40c21983b3137a)))) (q (q (q (w 0x1ce405e87831e62 0x186c2c7810b0c3a 0x33c493814306be 0x25e441f89bc8207) (w 0x14ec09b84670166 0x92c08185030a7a 0x249c04587390216 0x186c2c7835f019e)) (q (w 0x33c493820d0286 0x40e6e889248167 0x40c092837b128d 0x184429b861b0b1e) (w 0x33c49380b3041a 0x290c6698fca8167 0x40e65f840d14ee 0x21fc30e8fb9124e))) (q (q (w 0x249a059c0b3019e 0x33c059810b841a 0x23b403e8b0e8167 0x393449340cf9176) (w 0x50e271869f0d66 0x3a0c4a3887f0205 0x186c2c78fb90c3a 0x22c30e81430207)) (q (w 0x23452e40b38166 0xfc406781d51176 0x221c10588ed023e 0x8340fc89270402) (w 0x2ce2f3808b0166 0x33e07d80ed0fa9 0x150425c85951a6d 0x50e30e861b1f72))))) (q (q (q (q (w 0x50c7fd84e70b49 0x1f2c3e487db00e2 0x23520a1c01301d6 0x11a47e142018166) (w 0x3ee43b88d1b0f4e 0x1e0c05e861d0c36 0x2502124c9150402 0x2ce12480b3007a)) (q (w 0x10c0a185051965 0x58c29e85410026 0x179c059414382ce 0x50c09f82008167) (w 0xd7c14780bd0f06 0x2ce100808b0166 0x50e1f5830713a9 0x80410385e70165))) (q (q (w 0x13ea100c1330167 0x1be426981d70b9a 0x1acc1a08e4d0172 0x22c3088201124e) (w 0x123205cc0b30d1a 0x1be444784a709a6 0x249c35983411c9a 0x80434687570ae6)) (q (w 0x22c30885370172 0xd0449340b98166 0x1ffc0a5800f1fd2 0x75e19782810d1a) (w 0x92662c832d14f5 0xf40a18703126d 0x2cc346853703ae 0x2e604580b90fc6)))) (q (q (q (w 0x2c635987390161 0x251c2f2820d0205 0x2c605c82010162 0x2cc3468703128d) (w 0x22e04580b10fc6 0x2e32058c99702d1 0x24ba059cb9b082a 0x88451b8901099a)) (q (w 0x133446840b98ca6 0x2e605c88cf11ba 0x3702081c6551205 0x24f20ebcdcd1aa2) (w 0x5ac6d342018116 0x26847fa87190ef2 0x27ac6d78e8314aa 0x194c51d80b90d66))) (q (q (w 0x170c0ab82210ace 0x1c8c3bb81d68497 0x27ac6d783ef0e42 0x1ce405c88d30d66) (w 0x239a183c5c30116 0xd8648088ff0112 0xc1c1b0889f1229 0x8040458e650496)) (q (w 0x1ce41f781d68497 0x1c8c39089eb0d66 0x249c2e18daf0eee 0x26820ebc2010496) (w 0x3a346d68cb70cb2 0xd4c2e181250ace 0x1ce46b089268497 0x75c183c5c31ef6))))))))) (q (q (q (q (q (q (q (q (w 0xfac49343618402 0x170c0eb836113d6 0x144c4de41d78402 0x1ce447f8a3f1222) (w 0x89c21285c30eae 0x133446143618ca6 0x48c231437b916e 0x37b472385ef0d72)) (q (w 0xdec19184390766 0x7e42b385c306c2 0x24521b0c6530462 0x40e1008e650206) (w 0xdee6d787f50f31 0x75c10085c30206 0x40c12588d48207 0xba4000424b8402))) (q (q (w 0x24fc4768c59041e 0x240c1258d9f1282 0x40c5eb81d70b86 0x75c1bd8e650402) (w 0x312a000c2010b86 0x8844934103889e 0x286429b81e083af 0x234c0a185c30e72)) (q (w 0x92e100800103ae 0x7821bdc1e11431 0x28640ab85370286 0x170c39c80010496) (w 0x3ba20f0c9270402 0x2743ec424b8786 0x129e04e88048777 0x7e42e1873916f9)))) (q (q (q (w 0xeec46a81e10ca6 0x8040f084250002 0x1094408896a899b 0x3b43f644d38116) (w 0x134e77a84d289d3 0x109404e84a707f5 0x40f084cd09a6 0x2760f084cd1dea)) (q (w 0x7860a0846b0a81 0x36ba1fdc5051f05 0x1232235c5c309c2 0x1ce44de88e902b6) (w 0x3a2436086bf0b86 0x4235820082b7 0x2ccc3424001813a 0x22c05c409d8d06))) (q (q (w 0x804000803d02ae 0x41b0803c8173 0x10c205cc0b90402 0x75c01e43618816) (w 0xeea0ebc2010002 0x2a6410081570f52 0x401e808b0777 0x2e60eb84250172)) (q (w 0x8020ebc20119ea 0x802183c0b9060e 0x1034774440b9b3e 0x1fd43d083b3119a) (w 0x170c5eb81d70e72 0x102c77a80b90402 0xada0ebc0b9060e 0x1a6c62c824909da))))) (q (q (q (q (w 0xade2e182499ef6 0x170c00085370491 0x2e60eb80b90402 0x75e14087532069) (w 0x22c01e82210775 0x2e45f982010002 0x8040008537056e 0x225a05cc0b917e6)) (q (w 0x170c05c80010e72 0x123414481308443 0x4b435f86c1001e 0x1e8c38c87770232) (w 0x249c1f58a070bee 0x405c863b0442 0x2232098c2010b86 0x4045803d02b6))) (q (q (w 0xc2c61c408b8172 0x18ec6d786970d66 0x109404589eb14fe 0x170c05c80010262) (w 0x2e4100846b0402 0x3a44045c9430003 0x2e474b86a48173 0x24f42a289268173)) (q (w 0x4c648a80011286 0x22843c98a1b1e95 0x2c920adc7430a6e 0x15f473942018b1e) (w 0x3b407d87d30443 0x1744546868905d2 0x1a4439c8a0511da 0x2a3417482208493)))) (q (q (q (w 0x3b447687d30ba2 0x251c49e873901ee 0x1f4c2be881e8443 0x1e6c5fc8317063a) (w 0x914124806b0442 0x24f44a388d5043a 0x250c212815b106a 0x24f446a821d0002)) (q (w 0x2e449f89031282 0x250a05cc9150262 0x2e4098c0011eda 0x56e2948c588173) (w 0x30a2110c21102cd 0x56e39c8c0f02b6 0x18747dc884119c9 0x4dc110806d192e))) (q (q (w 0x17944fc874902b6 0x1ce402287a5128e 0x2f5c47682111206 0x44a1865711aa) (w 0x4c44a080b9127a 0x2d3c627803c808b 0x11404587450d32 0xcac5af82a6808b)) (q (w 0x88c04682571066 0x2aec16040b980fa 0x1dec3be8d170d06 0x1b446da901f0e42) (w 0x8ac318415b8836 0x9261ee84448443 0xa263aa85631415 0x302215bd0590705)))))) (q (q (q (q (q (w 0x38d433c4307825a 0x1c4438a87b90a9a 0x157c3018a4f0ec6 0x30b45fd432b8eaa) (w 0x15642a643bb989e 0x1cbc6cc440b8a12 0x129e10f8b6288d7 0x30fa266c5111b71)) (q (w 0x1c542a644d38da6 0xa86150844489c3 0x3a8a289c47b0aad 0x29b42904545881a) (w 0x1e9a2cac3b30af7 0xd0412445a590f6 0x12ec655424984f2 0x2ed423c45cd9b12))) (q (q (w 0x1a1c1c486d30a92 0x6fc0cc45498d0a 0x11ea2eec0e1074e 0x17740cc854f001a) (w 0x38d423d454f874e 0x1e8438790448bdf 0x53c73b454f8a9e 0x143c523854f0ea2)) (q (w 0x1ddc245862f044e 0x2e1c4b045f78b6e 0x2f42fb893a8c97 0x11ec68b82c08bef) (w 0x1aec377854d1c6a 0xb343d087a30e1e 0x143c5238195037e 0x1ddc315862f0916)))) (q (q (q (w 0x2f449d41bf8b6e 0x18bc11b81bf059b 0x16dc31584f90bee 0x10543798444837f) (w 0x3842ee81990f46 0x291c2a787511cee 0x18ac3bb848b0a1e 0x24ec2db862f045a)) (q (w 0x24e20dfc0bd037e 0x24ea0dfc1bf111e 0x6fc49c80010ab2 0x17de3b888ee8a9f) (w 0x194e10282031171 0x10f461b85dd1465 0x17c1c645dd938e 0x3c0a98cac8cab))) (q (q (w 0x1cdc22f82670072 0xe9c1d7809b0f42 0x12240cc82bd0756 0xe628787550eee) (w 0x8e67080230581 0x8c04dc3ef1b85 0x65c072855708f6 0x21401c800d01c2)) (q (w 0x8b404385dd0047 0x16dc503848b046a 0x143c3bb8755148e 0x17f40df85590ac2) (w 0x1d5424580228073 0x1ddc50380870a1e 0x15642b08a471c0e 0x120c2fe85b7037e))))) (q (q (q (q (w 0x1aec67084488047 0xfc484e81951ada 0x8e01c8a470046 0xe648b80bd1231) (w 0x2164ae80f113dd 0x401c85f711ad 0x17fc1eb40e5817a 0x656011893a81e3)) (q (w 0x65e47c8f6d11dd 0x99e4708f6d11ad 0x99c62f8a171241 0x16dc5038611032e) (w 0x2f411981f90eee 0x281c0ca80e5032a 0x8cc3bb80230b6e 0xb6467040e59712))) (q (q (w 0x6561f88a5f088e 0x120c07f8be7120d 0x1a9c05e895911b2 0x22b40428a070072) (w 0xfc43d08737032a 0x8b43bb8da50b6e 0x65e01180e5213a 0x242c48280e91131)) (q (w 0x162c01e8483039e 0x65c2a78949129a 0xe439b8085032a 0x8b46d287a10d4e) (w 0x39445683f1213a 0x1ddc2db8a070046 0xe624188848047 0x245c50b80011241)))) (q (q (q (w 0x170c0a1837a810b 0x277422240e58e72 0x23bc58b88d6832b 0x65e0988b89045a) (w 0x18440cb8e010109 0x4fc11688ef03f2 0x21609888d71712 0x4c669783eb1329)) (q (w 0x25240cbcfe521e5 0x132450985c30c46 0x21409880390f0a 0x91434a829a8073) (w 0x25444a6891700da 0x99e46b88bd120a 0x99c7d28d811bd9 0x37ec1c483ef04da))) (q (q (w 0xe43aa89f502a2 0x1b8216cc35b0016 0xdee4ae88f10d2a 0x25642e18f6d135e) (w 0x24644a488d9120e 0x31b401c808505b2 0xe24136826685b3 0x1cbc39c894902a2)) (q (w 0x2141ad82d90e1e 0xe22133cc6d0072 0x22f403686951aa6 0x2534482824511ae) (w 0x22470088ee85b3 0xb64101c1370406 0x27bc4f888d7117a 0x31b438787170e72))))))) (q (q (q (q (q (q (w 0x31b410188bc85b3 0x10f46b58ce08407 0x2e241c483830e4a 0x1a54101829b04da) (w 0x27d4036824512a2 0x24144a689170eaa 0x2144a488d7117a 0x80e16c8c6d0072)) (q (w 0x156467d812f1c3d 0xdec4ac43af8a12 0xebc48c88d9120e 0x80c2e18f6d135e) (w 0xe4042826705b2 0x80e30087e68073 0x33ec59486011a95 0x24ec3aa85090ab2))) (q (q (w 0x21401c89390046 0x1232042c0e50073 0xe1c300843d0952 0xebc1ad81511fca) (w 0x3e940a1866b0906 0x8c04287550ab2 0x5446fd40398072 0x2161a98e9f21e6)) (q (w 0x21201cc0391271 0x10540ce40858eaa 0x14440a8838701ce 0x271a072c75506b6) (w 0x416430085510c4e 0x67624187551756 0x1c8c38a89ad0f3d 0xe1c1c4843d033a)))) (q (q (q (w 0x67624187551d16 0x99e21e8a33186d 0x99c6d18be10f41 0x67439287170e56) (w 0x6520cec4830eaa 0x27720cac35906fa 0xa9a16cc4450762 0x10fc1bf82df02c2)) (q (w 0x7e43cf82d919c2 0x8c335819b0906 0xb9a0b0c195026e 0x960078253004a) (w 0x33841bf8a190f2e 0x1de44ee84450832 0x54c3358ad102c2 0xdfc4d6802482c3))) (q (q (w 0x1c4416c8ce1087e 0x66c241819502c2 0x54c011866b01ca 0xdac48a4025833a) (w 0x3fa403f82ae81cb 0xe141a480e480ff 0xecc21e8c3704f2 0x2140438ad1004a)) (q (w 0xe428a866b0906 0x428c3d740258eaa 0x9601288d4810b 0x94043c2cd0071) (w 0x39654a8168804b 0xa720b0c72f13e9 0x5844a14195990e 0x284c0cb4161810e))))) (q (q (q (q (w 0x21c01280390a2a 0x2b448038914832f 0x23720cdc903127e 0x234430a88cf200e) (w 0xe430081970336 0x172c2c78087004a 0x65e01185c7091a 0x132430a86891229)) (q (w 0x58401c8bf3032e 0x94481893f004a 0x80c514848c82c3 0x5841f8822d0046) (w 0x12320b0c087032e 0x65e84e86bf0046 0x7440e7802d0131 0x13bc26785571b2e))) (q (q (w 0x1de40cb86010c62 0x1e8435f86c10e46 0x8c1f8909d045a 0xb639b80870eaa) (w 0x13b435983df13d5 0x8f4081408782c2 0x1e8c1d9836f1906 0x21c30a848d0d7e)) (q (w 0x584098802d0046 0x58409889150072 0x185407289028047 0x58409880230b96) (w 0x4442012c039004a 0x8c308802503f6 0x1b480b402391aa 0xb63538be6804b)))) (q (q (q (w 0x29e2011cfe10045 0x17f40df40398e9a 0x26638784e0810f 0x3ac2072c719191d) (w 0x1efa081c6dd08e2 0x58a098c1b10ec2 0x35f2009c1670026 0x180c6444161863a)) (q (w 0x17c1cf41978e9a 0x1704295419b8362 0x67639e848d1aa2 0x15420dfc3cf1989) (w 0x1c6439187651b42 0x80e10a8d6483f7 0x31e210ac5930909 0x1494290803f002e))) (q (q (w 0x19d2129c16302d2 0x3d3c0b380410086 0x1d040958a0c85b3 0x21c524848c86f7) (w 0xebe003892a86fb 0x5de0b881770935 0xb0456483a50cf5 0x359c225844705ae)) (q (w 0x179c6b243a58836 0x111e1ac8d6c87bf 0x346222fcde50896 0x8645b14483880a) (w 0x3dc1e8836e8433 0x397a264c2450953 0x44a544e18abe 0x1824654454f817a)))))) (q (q (q (q (q (w 0x162e3598af68aaf 0x154a2eec6030071 0x1d540a78b5b1b8e 0x40fa2fbc55d0a12) (w 0x1dd45f5401f803e 0x189e26089f28c47 0x148232bc0f3216d 0x19e607986598a02)) (q (w 0x11ea33dc47b0815 0x2bf429044cf899e 0x19cc6c186708d7f 0x1b862e2852c8d83) (w 0x19ea374c60317c5 0xdea33dc48b0bfa 0x106c3df437b8b8a 0x1bbe301847b09ae))) (q (q (w 0x1f4a381c04102c9 0x3672077c0ef01fa 0xa8457547618ab6 0xa861a98789070a) (w 0x1b823c2c789008d 0x180471a46e18ace 0x1e5e2fe8e348f27 0x1bec362873d0c89)) (q (w 0x61c3c746458dfa 0x3a0c3c3d3063e 0x154471a814914ca 0x1c9c389871b0aba) (w 0x30ac02d8bde8293 0x52c0f1431f86a6 0x4960928dd683c7 0x41aa2a8c073001d)))) (q (q (q (w 0xc8c82b4727966e 0x13bc27a848c8f33 0x2f42cf897e8f37 0x134e23884d28f43) (w 0xaec16a82df1e7d 0xb7e34e8ac085ab 0x37a23d2c0371545 0x1ccc6ba47c98e92)) (q (w 0xdc01987608fb3 0x1ccc78240338a12 0x156c4f347618e92 0x1f8e54e8dfa8fb7) (w 0xa7c0fc83150899 0x11c45cc47f582d2 0x16d424648058ea2 0x1e9440fc5c11023))) (q (q (w 0x154c02882ae906f 0x1d4434d84770506 0x20fe2e08e3e8507 0x213616882cb0871) (w 0x214606e80e10395 0x7540cfc587033d 0x504024832490f3 0x20a441087d3105e)) (q (w 0x12621c843305da 0x187c30d84bb09d5 0x7345b081d490ff 0x14842278188839b) (w 0x17f473b41898a46 0x22161a082a89103 0x1b822dec5bd0a5d 0xb141b746e1823e))))) (q (q (q (q (w 0xac6324887858e 0x1b846e781850a5e 0x38aa446c2270b8a 0x44c421b48978412) (w 0x167c2bc861e913f 0x1ad434f86fe8af3 0x22b62d38e049143 0x25624485c90129)) (q (w 0xb02188c3110155 0x24097430f861e 0x22d623a8c72825f 0x260245bc22b0c69) (w 0x233e31786350bfa 0x1bfc37e82e3061d 0x20fc408430f8746 0x20462ac88cf178e))) (q (q (w 0x233e2f682071a05 0x1112468c4771be9 0x31ac43b48e7888e 0xd740734877844a) (w 0xd763a884d281cf 0x134e6a886b501b5 0x1d466c78e6108f5 0x36fa188c4df0621)) (q (w 0x66c23c44df8eaa 0x1d3c6af48e98362 0x24062f68d5a91ff 0x3a3a482c5ed1e65) (w 0xd1478f4907890e 0x1b5c30480389213 0xd7634b835c8073 0xe3c3c686b10a85)))) (q (q (q (w 0x1ac63b389871356 0x3842485c74d1abd 0x5441c4490d88ee 0x3c72489c75506b6) (w 0xd1484f49178b3e 0x246e0918c409233 0x290248ec1232131 0x241c231491f823e)) (q (w 0x38e45378e249243 0x26162f68cc6924b 0x1112097c00d025d 0x10da133cb8904ce) (w 0x1ad425a498f858e 0x1dd412049959aa2 0x37fc4928c7a8483 0x18b2492c5090ab6))) (q (q (w 0x1ce412049978456 0x2c08d8094934b 0xb6453e49ad844e 0x17324d7c63719b2) (w 0xb5c18045cd8972 0x36dc2a943018746 0x36541c649c79c46 0x1a6c1408665145e)) (q (w 0x5c22a49d18ea6 0x4e409e886288ab 0x274e09c8ff690c7 0x276e20484050f9d) (w 0x279e1a983a306e9 0x37c4f380e3182d 0x37460b40df8e7e 0x1cb41d483ad1446)))))))) (q (q (q (q (q (q (q (w 0xd4c31d875301be 0x376c16040df8e7e 0x37c39f863b050e 0x38c1a98a8281c7) (w 0xb8c1bc43a98ea6 0x279e39f825f0cba 0x37c07183a9121e 0x37e1a9863b0ea6)) (q (w 0x1cfc13188391811 0xea677a893481c7 0x18ec12f883913cd 0x7a2487c73f06a6) (w 0xd4c31d87530516 0x18ec07180df001e 0x1cfc6ed40e386a6 0x354455a848c83d3))) (q (q (w 0xe341d6872d0a16 0xd4c340847900ba 0x345c0f482c10e7e 0x1b4c3a980e30c76) (w 0x11e6131800e875b 0x2cb400746818516 0x1a0614586810da7 0x18ec06f83ad0d0e)) (q (w 0x1b4a1d6c75301c6 0x1a12369c00f04c6 0x38c06f863b0d02 0x1b4a071c3ad0ea6) (w 0x1dca1d6c63b01be 0x2b6223bc75308ee 0x1982340c00f08b6 0xb043bf868108f2)))) (q (q (q (w 0x1a1c3418287121e 0x37c39f83530ea6 0x18ec0718477075a 0x12343bf8c2e88f3) (w 0x3c131866108b6 0x1cfc1a98753121e 0x18ec23b83ad01be 0x37e071847908e2)) (q (w 0x37a071c50f1541 0x2be457940df8d2e 0x30021d6c73f19c2 0x54c60044798296) (w 0x2c245bd8c288cc3 0x106c221468186a6 0x1b4e10488c08d0f 0x1eea396cd510cb5))) (q (q (w 0x1cf439647739836 0x254405e895c8e5b 0x13fc2cb84348eff 0x131c2bb8a72921f) (w 0x10c43d887af05e2 0x26ac3b38d91093a 0xd6451249e7878a 0xbb424a89f293e3)) (q (w 0x344421c84330f2a 0xe3c17b49f59bf2 0x36c5f8858a85ef 0x12744e1438f8d66) (w 0x1d9c4d5878f0c82 0x131c3b387910aee 0x882320cc45130e 0x1d34374422189f2))))) (q (q (q (q (w 0x10c4165878e8dd3 0xbe42a149c38792 0x1d045004a05930e 0x281e1f38d729403) (w 0xa22078c77b01e1 0x143c3cb4289829e 0x1e5e2b3891e8a1f 0x56a1d6c4190759)) (q (w 0x2c04a415b8e9e 0xc3e180830e812b 0x4c248fc0ed17f1 0x388c82941318336) (w 0x15263a985488337 0xb6223ec6ef08f9 0x1a3c4d742d98d1e 0x31418180aa8ddf))) (q (q (w 0x1a9c73440c58196 0x113c28e839105f6 0x33842484303878a 0x26be2fc88888923) (w 0x34348258d871ab1 0x120627e84810b2e 0x38c2504c77b1bbd 0x1a9c82e4a0b8b72)) (q (w 0x2b4c2a14a0d8766 0x356250bc5f91427 0x165c82584810c8e 0xbfc3424481800e) (w 0xbfe3a587211592 0x1b4450489811579 0xac15845978d1a 0x95437f84f308c2)))) (q (q (q (w 0x4cc19c86b7069e 0xd3e34685971cca 0xf14023c0471229 0x118610484390766) (w 0x1b444e8813117e5 0x249c23088ba8263 0x228418a83410686 0x4cc4a2848d09e6)) (q (w 0x18142ff81311cca 0x2f429b81ab146a 0x4c628a8007069e 0x26ba06fc0df1229) (w 0x1d9c84b86670902 0x2514098894721ae 0x2502230c4fd017a 0x11844a38945142e))) (q (q (w 0x1c05e84fd0262 0x118615d8c068263 0x25922cbca8f12e5 0x2a9a4d7c963151e) (w 0x15dc3c849d18d46 0x2f44a645778ed2 0x25c35e84b4942f 0x2876162864c9437)) (q (w 0x1d5400681510a25 0x288e67083848a27 0x24cc49481311255 0x2eb411a833a945f) (w 0x235458286490fea 0x25023facc7d1206 0x1b1c5dc86f90d36 0x27541a084030f5e)))))) (q (q (q (q (q (w 0xf4c81186a70fea 0x1d9c4d583b3077e 0x14942288b8b09fe 0x2bd23fac1a1160a) (w 0x2c1429287f50c8e 0x12f454846478342 0x150c30b8bb905f2 0xf442aa47f5930e)) (q (w 0x28ce6d989148aab 0x28de3a686031c69 0x1d6251fc1171ca5 0x2c144d34a418d3a) (w 0x23b44d3c1a10b5a 0x163c11088ba94b3 0x2c240748521193e 0x3752532c3530356))) (q (q (w 0x58c24680e9012a 0x299431285ff0c0a 0x37ac39a83531862 0x2e3c49c84fd1206) (w 0x2996102813f0e86 0x245407f83c51685 0x24fc4d388ed14ca 0x2e3c49c81571bd6)) (q (w 0x29624d3c9030e86 0x55c4d389270112 0x25143a18b8f1272 0x2f4000894e934f) (w 0x13bc300862c94b3 0x2996276848c8c5b 0x1234536c60118c1 0x29de26090d494df)))) (q (q (q (w 0x12f625e84bb0a85 0x18ca53cc1531d01 0x26253dc62f094a 0xa345ef45ef8bde) (w 0x2a0e0a583a517aa 0xaa254ac1052231 0x1a7c12c8f1913ba 0x2a762008ad69533)) (q (w 0xd4c61581711505 0x2a0e3a48c4f1862 0x2efa550c21d02c5 0x26fa551c91b0e56) (w 0x211a553c50b0b6a 0x2ad61a981210222 0x296a55dc5eb10c1 0x1a5c4b84a5b86a6))) (q (q (w 0x2b4e2f5886495a3 0x2ca56bc68f1a55 0x12cc36240b38502 0x40dc82e42e585ca) (w 0x68c35846ab8d56 0x164c2c1861b1356 0x179450241a38bca 0x1ac620d8d488b07)) (q (w 0x44c244fccc1113d 0x4fc2a04ad99982 0x2bbe6058de495db 0x2902199c33f0665) (w 0x1c542f7433f8e62 0x29060f98bb08bdf 0x2bce243848b0ba9 0x35e257bc5a310c1))))) (q (q (q (q (w 0x417257dc7310d3a 0xbdc3c84afd909a 0x2cfa17bc7672046 0x18047644b0f8122) (w 0xe0a238c471162b 0x2b2454b4b17979a 0xc5c4124a978582 0xbc4851878c964b)) (q (w 0x35fc21b86af05d6 0x335c6fc89f30812 0x1c3244ac861112a 0x46c0d240d381a6) (w 0x27d64fa861e834b 0x19da594c5a70796 0x21ea33bc2eb05e2 0x12543c64b2b8026))) (q (q (w 0x2caa596c5a30c2e 0x81c3d3813f07f6 0x27747924b2b8bce 0xf5c3b2877d0f22) (w 0x8414f49dd8836 0x85c5944021802e 0x128e251852c9653 0x1624cbc5c5132d)) (q (w 0x42ac478405989b2 0x2cce4f58c8a9663 0x2be436c8d8d0df1 0x29744c14b3f8766) (w 0xb1c8524b5999f2 0x290c65f8fb90c3a 0x10dc5c3890119a6 0x2f12163c40d041a)))) (q (q (q (w 0x18143f349018c0a 0x112c2238bc88fcf 0x2d8657c8914888f 0x2d8e39c8f2b1b49) (w 0x2512573c49715cd 0x1e4c2464b6d8002 0x146465947938a1e 0x18ec34b81e896f3)) (q (w 0x2df62d0895283d3 0x2e1638a871d0d01 0x24ea50bc001142d 0x2e664a18b8d8002) (w 0x2452486c14d1219 0x5bc55143ff87fe 0x3a320b7c74102e6 0x435c4444aa386a6))) (q (q (w 0x5c424d48898bca 0x27445e187351506 0x1d244d980e90b56 0x2a0c0bb417185a6) (w 0x1d244e88bc30e6a 0x13f40b8852082ef 0x28ac05e89450b3e 0x5c64d987571372)) (q (w 0x2d0a4d9c5e5130d 0x16ac4a289fd07a2 0x36a44fc8c3111da 0x1d5c3ec893905a6) (w 0x1a7449f86a31206 0x240a0b8c1710ec6 0x1d1c4e88de90032 0x235449e856f0a6e))))))) (q (q (q (q (q (w 0x1f665e189148b57 0x3cea4e8c44f151d 0xd9429249fd81fe 0x28ae628894686cb) (w 0x23b2541c41b1bc9 0x24e44a28aad1a62 0x28aa5cdc7330e5e 0x10044a2845f0836)) (q (w 0x3dc45c48b9111da 0xd7c3a48aad15be 0x240a22fc7d91736 0x24fc72f84c98992) (w 0x251455688ed0f92 0x2dfc49d4a2b8046 0x23b449c8a2b0abe 0x8c5568b8f128a))) (q (q (w 0x117c46a893d0e92 0x251a22fc1710fb2 0x13841eb893b0fc2 0x1c4435187630c4a) (w 0x13867b887331272 0x106c1eb8547141d 0x24f45628ad5128e 0x1ccc49c85ad09c2)) (q (w 0x1d247b887110e2e 0x1386351876303f2 0x13862708fdf1289 0x1c643a38da50add) (w 0x251a2a3c7631562 0xf743f4862595aa 0x167c3a3886d03ca 0xd041af89390ade)))) (q (q (q (w 0x151c4a2893d0ec6 0x23b411687610d46 0x292a0f2c1f909c2 0x138611488bb027e) (w 0x13842a3c4c911d9 0x24f449d87c9127e 0x7944818565190a 0x1384698893889c3)) (q (w 0x1d8653888ba8e33 0x23b41168229127a 0x138449c80ff0e32 0x1f1a270c1e51206) (w 0xecc47687cd1eae 0x151a38cc9fd1a62 0x1c6449e4547845a 0x27e439989390a8e))) (q (q (w 0x13843b1869d127e 0x117c0f2890303f2 0x32f450c44e182e2 0xd2438583870832) (w 0xe2c09b8b0b01fe 0x11449d438b848a 0xe2c49c4547990a 0x1d243e4893f0a8e)) (q (w 0x240c27089450e5e 0x117c0fc817103ca 0x106c0ad8ae083cb 0x5c40f288d48717) (w 0x1146b2894483cb 0x34f43e48f7111da 0x7e42b2893d0bca 0x1f8449c40458e6a))))) (q (q (w 0x11646a8c31008a 0x2e540aa81191ba9 0x37ac1a98c2b063e 0x313441389a70ade) (w 0x14dc46a89470e86 0x5c422f80451382 0x1160f289150e6a 0x27dc76f8c850b55)) (q (w 0x11439a87571276 0x1160b881e5122a 0x36120f2c3bd1995 0x2b241d8445f8932) (w 0x6f41d8c2c10836 0x37b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102516093015),(3,66527433515093),(9,17593863946245),(12,8412530502476195242009),(13,722987208043732520057752944644),(15,255036504018761268568699232277),(16,468412297619251205),(17,16980385985),(18,22541666271249),(19,8560104494653659848837),(22,8744301682022133604372),(25,1121514519010779269),(28,140204712845519),(30,1139537711398584407),(34,2040001),(35,125906699231284),(36,14456672959355533238530143528209760260),(43,13825794191),(44,15436669071),(55,68726724984883),(63,70124191552762044587573382),(66,4685968447862754230310),(67,1139534415481471191),(68,15101075613),(69,139104865656919),(74,8301958159064376705157),(76,1103503968993730758),(77,139102986444973),(78,74357719601440902302318798),(79,247613700556247612757293187076),(80,563007134804353069),(81,563009332753956893),(87,292758717542432797),(88,2213847997219260760069),(89,1044962120096358536),(90,40546078726349731936860903593536077972),(91,66497598579374392717058196),(92,6678482549341814923397),(93,106114214789277),(94,16979255381),(95,9408699764637844086932),(96,684626312559861784),(98,62871743399174749788635270),(103,1842001386330562566),(105,549493036112060435),(107,127005741097110),(109,1099008066954502340),(111,15504023604),(113,76473634987712128990503090),(114,1130522268155822230),(115,7748474768760792842387),(119,1824004580007124998),(120,140202833830081),(122,1823973793681547270),(128,69826371108911),(129,9408884439714182652111),(132,8264952076524132671509),(133,12885696545),(146,959370086871089305),(151,810733705035423879),(152,123703179010133),(153,126459139006569),(154,1026939476591943827),(161,139101174407337),(164,8449631224934608576665),(173,140203303690433),(174,3689691127350883926025),(176,562985690569449504),(183,7859128211055597133957),(184,16711688345),(187,1121515617180360857),(195,309521885895968766771362668552),(196,9335083872346448502804),(198,9150287705672744869909),(201,66196437058138960729112723),(202,2109625631959061982451267304226820),(203,1148557008301646014),(205,4990042280206309504203040901742740),(206,69219305189674169868632270),(207,121508518387858),(209,38388006895682101157822516),(210,65287897924442826694860933),(211,3837314625581896466439),(212,140204712960225),(213,17114579116),(215,139104127500494),(216,140203236565190),(217,490925348289396781),(218,1148544911861424294),(220,2231322579063310783879495375011844),(221,37782510801541033137176588),(222,5172492350612421461391375919718549),(223,562979093835259945),(226,117110136283270),(230,5111711971772587458231506138464396),(233,544759510679549845812714553484),(235,127006345175209),(238,68916446482411162749247630),(240,463922444504342535),(241,1148517422124441735),(242,68725651234869),(243,7084108205846123741208),(244,127008962420909),(245,9187491944945446731924),(246,1148557009711014095),(248,85768417288277),(249,571992889958408224),(251,609136323133165828765366542398),(253,9261238420729274294334),(256,122610378350624),(257,563003286043729937),(266,15053106167432971141196),(268,292766963879583761),(272,1013431976714281105),(288,9408979023553902657756),(292,869299193029910685),(293,35738289086493),(297,27808430148951556166459412),(302,99517413433477),(307,9334921800490532806806),(311,77075994671426125643939976),(314,2140029502325107515398),(315,1324114368627269641),(317,959372835650085017),(321,69823436044574057783697543),(324,1121523864994103449),(330,1067443828376248418),(331,47830702170132),(336,9076897068689802043561),(346,52892718456142193724915718),(347,1035941177349095574),(348,175375997321260),(355,69825498693697),(358,16980295765),(361,12953297049),(362,1144041864137384101),(364,36573806527539157284364295),(367,136904567349461),(370,138554371768461),(375,140204511649982),(378,136904298537113),(379,314474552304838721562902642716),(381,563000534983155748),(382,140202632290356),(383,77078282337941882249027756),(384,12819341489),(385,574473393843658247406673633301),(386,1148557009576853735),(387,1031441424804364421),(389,129757942767783),(390,76472970819351584565772492),(391,127557309030589),(392,16040190086),(397,10201260055),(399,140200686035079),(403,105015239254048),(404,140204712665257),(405,140204444491991),(407,127004935659667),(409,12483698833),(410,1013398437112283152),(413,106115489857681),(415,136904567431383),(423,9408852904067873054825),(424,6678405983748827086872),(430,127008962699471),(432,571992890830880815),(434,110016271425549869557055508),(440,103366241058964),(445,1013428127954018461),(446,9335065933273479438542),(449,12752044182),(453,77078097843458104026874024),(455,9335151506615074267348),(456,563009333223759925),(457,83021651435585),(458,103914654392385),(459,127005741146262),(461,110016861721360227189096492),(462,140202631233588),(463,140203236565158),(466,1148546013587841184),(468,9298023774105379725337),(470,125907034955957),(471,7896071221203576725568),(472,77076142290419659933319322),(477,140204713124021),(483,1008892084880941089),(486,125358352932996),(490,140200685994144),(491,140204511576257),(493,1144031959606591520),(494,106115557081245),(495,563003285573992477),(496,103915996954781),(498,9372062950879570616385),(509,51682885181459),(510,1135012671898681519),(511,9408969986661927780404),(512,1135011022027219100),(517,9076811516241478590662),(523,140200686117036),(535,88519209394236),(538,4612109407376003186714),(541,1139532216055480524),(547,74357424277872793600917657),(554,1459212463857246217),(559,490947339595644932),(560,1135012671898640540),(565,139104932782233),(568,1040455223410811033),(569,8302007728900203028615),(570,6641530511650326749316),(571,1044962122311327879),(572,127005539639431),(574,9408875429214580908166),(576,563016479982411861),(577,37480722140570883134464046),(578,224306412503116),(584,1040437628741451945),(589,9372054009105351884948),(591,46731190542358),(593,8117540287063730528404),(595,436884902009708561),(596,562979092895604761),(598,134704470204557),(606,69827377635407),(607,544759510679549845812714504325),(609,4095636590562067726380),(610,67623992074276),(612,6198669014248724865049),(613,38387453479846891496267846),(614,609136020865042665324292497545),(615,126457864577158),(617,73752998423698609201070285),(621,8707876633667238756512),(623,999917878962176153),(628,391842306787057683),(643,436900846203305999),(646,1139529467276009619),(647,9076811514592278274183),(649,8486502191235264528531),(652,468396903785209861),(662,990910679573102740),(664,9002984002601856114836),(666,9261364524272049627284),(668,869299193499558033),(673,69827377872990),(674,572025876515299360),(676,8560329705974532554918),(677,609138438938087863865838977175),(679,1139533859148005463),(680,689131017068421252),(682,562979093835128857),(683,140202699579596),(696,864776896872185889),(699,68725852823612),(700,563003285440143392),(701,414377898989232148),(702,1819489987679658030),(703,37782953708079374922121269),(704,468430992873914404),(705,572025878663061551),(708,9408974512256620175567),(709,139103724937380),(714,851230912812589076),(715,76775201828336746610729001),(716,307042075775556673538286297134),(722,255044967864719779605126463492),(728,1013398437112578076),(729,37480131907821365579317276),(734,73752555643291296035217556),(742,468430991934496847),(745,1139548160047816861),(750,1148557009174143191),(759,74357977846845786507894990),(763,1035946126090641542),(774,1144037465621504206),(777,8117535783463230546077),(778,810733705034899477),(780,9335097462319832858797),(785,140204712960188),(786,139644487041056),(787,28715308972093318854197292),(790,68010194893611054184792209),(796,98531217871284160153518086),(800,4686036000755103023164),(801,572024229395554336),(802,41875509625468519428061993646308032660),(803,37388452334684501786300411019164033053),(805,9371909807048072069152),(808,1837521980657090636),(809,105562780213273),(810,9076694405056497369223),(811,1787975784867209222),(812,50583239294995),(815,1062977070777794724),(816,127008022872199),(818,1071984270166614182),(821,123708011520157),(822,139103053660317),(827,468430990793383983),(828,50583239565331),(829,74357424422003927749927046),(830,140204444541154),(831,414377898519330836),(832,9076897068139441995924),(835,1148524020469465248),(836,76472675126447617643716628),(853,4686036001857030864941),(854,77078356129417375983075356),(856,140203236507841),(863,563000536660934676),(864,98531513050719486512644174),(873,1008885487811174433),(880,1013427027301343385),(882,1148557008838598869),(883,8302025742199201210521),(884,1148541614467752086),(885,1148553160547639473),(887,20106662774517447867734071207283277828),(888,127006546428054),(897,175654130839355399),(915,4612140932571314167849),(918,71335183677961896652873934),(936,631423777459952433327488295118),(940,1121530463204942039),(943,1121531562515169449),(944,648571675406966804),(945,16712007896),(949,9408965512753544028359),(950,292763115857379348),(952,47832312815641),(953,9408947493954840215702),(959,1139547059529613432),(960,66498484090639526938181777),(962,1108011415368016041),(964,1107991623890280617),(969,74357239914028594649202823),(971,8301994186211859808392),(972,35738154770449),(973,123709689569425),(976,9371513496330056687701),(977,139104060407996),(978,990910679572848773),(979,53332152991769),(981,257522056647699677509469937670),(986,1148555360443285679),(991,140203706269886),(992,125355601207437),(994,213856219611140),(996,2040037),(997,218254266122244),(999,213858904293420),(1000,68725651152941),(1001,222652312633348),(1002,224851335888900),(1003,959366236768223379),(1004,12953321524),(1005,1121530462063993001),(1006,3252489),(1007,184665178854596613),(1008,69824827531289),(1009,1107991622883573910),(1010,108312969494662),(1011,1148541614803247264),(1012,140200686092464),(1013,572024227247915055),(1014,391830761445163027),(1015,3318031),(1016,4686035998007800537120),(1018,2576175533993503016831289418793004),(1019,761165517469425716),(1020,954848893044170887),(1021,3318037),(1022,604172774658078561908974387348),(1023,127007955689622),(1024,1148555359436914878),(1025,3318043),(1026,8523409190731657134287),(1027,9076843046387410395302),(1028,1013430876934242449),(1030,3219749),(1031,3252517),(1032,123709488275616),(1034,84122774159492),(1035,7084238843221471821852),(1037,3252519),(1039,123709890928846),(1040,216057927548972),(1041,8265145769249046364316),(1042,217707194990636),(1044,222105241501740),(1045,224854020571180),(1048,74959156772283886418436161),(1049,815247201072816281),(1050,391835709717291015),(1051,8302007727800624390277),(1052,73753035317191154599231637),(1053,1139542110183596189),(1055,1013428677710028960),(1056,572013783364001814),(1057,3136216737647807332357),(1058,101553347880813606199631905),(1059,1107994921686679684),(1060,238713322386694149),(1061,140204712829133),(1062,59927746158624),(1063,3837377657284981891077),(1064,6936696433976968110220),(1065,869291495843684413),(1066,3318085),(1068,4021840609816753848364),(1069,3252551),(1070,3318087),(1072,222657145061452),(1073,2398360480549699772420),(1074,217709342736460),(1075,9371981942711529709673),(1076,74959156763273936035790868),(1077,105561640116311),(1079,35737349513248),(1080,4021840617514677665836),(1081,3318097),(1082,5756068766866458976280),(1083,1148524019664003225),(1084,465521675725580317569332691084),(1085,31133160660864922755940356),(1086,572025876515348512),(1087,12396648917279309037584),(1088,9076811514592278274198),(1089,722987208486467894123423760388),(1090,1044941227764793508),(1091,29140346839060),(1092,314474552673922236670552981580),(1093,8523143429417253658646),(1094,73752777004220176993034388),(1095,139102919524565),(1097,103916332499085),(1098,2535558723117864623443701752406048),(1099,35738288988177),(1100,3984965149811403989012),(1103,25692071959737426325536793),(1104,1031438677635891369),(1106,3837377668281373466665),(1107,1134992872366907445),(1108,125352446599209),(1109,18135842856281024290144260),(1110,68725987008541),(1111,1026915284316102793),(1114,40546078795684046724044777734865608836),(1115,8302025743848535466129),(1127,572025878663045145),(1128,1040450275608535175),(1139,106115624304819),(1140,1148544913942167758),(1151,140202632290476),(1152,1148541614534811808),(1154,69825498578969),(1155,139653010940109),(1156,869299194304897169),(1157,1148539965200146604),(1158,8523368657784918974599),(1159,563001636575420442),(1161,14429765779),(1163,563003285574426649),(1164,1071986468787331217),(1165,73752444949314401802985605),(1166,8117540287059971874949),(1167,29139474259987),(1168,9371972933319761895556),(1169,123709689569486),(1170,1121518367771648213),(1216,15101280465),(1217,135252682383510),(1218,69825498677273),(1219,69827377741886),(1220,51682885672982),(1221,6383316631413488566420),(1222,68726255427661),(1223,292768064733552672),(1224,108313439240333),(1225,382838957232504857),(1226,567043036956522767729437548684),(1227,68010268680586249578455185),(1228,140203706269907),(1229,3837377684772436910085),(1230,66498963579883003948712076),(1231,51682885394454),(1232,9335115471769868869780),(1233,1148557009912430812),(1234,9408979023552426246357),(1236,99516071190662),(1237,69827377725500),(1238,1013422626637553797),(1239,69521647351997886754103337),(1240,495453140528439366),(1241,572025878663061566),(1242,119307280253012),(1243,119305065365528),(1244,119307280253024),(1245,119305065463832),(1246,1148557009576755388),(1247,8302025742199402438809),(1249,563017027993190445),(1250,1148557007965880501),(1251,74357424381469331744276617),(1252,1121531562716569813),(1253,14905541204448148529184),(1254,119307280056404),(1255,119307280056406),(1256,887265758219247657),(1257,218254736023556),(1258,106115624304809),(1259,1148557009576886460),(1260,689132662241525788),(1261,213859374194732),(1262,9408839382823362076764),(1263,106115489931424),(1264,68009641365164960433545370),(1265,117108257234996),(1266,84122639433780),(1267,4686036000755103023157),(1268,9150274193224595308596),(1269,139103590645948),(1270,139104060145843),(1271,139104663568468),(1272,105015374389413),(1273,3320765255823988736044),(1274,309514329667076999896604573728),(1276,16712106200),(1277,16712114228),(1278,4612122914324513988633),(1279,139100368904339),(1280,117110606307475),(1281,1148557008771539137),(1282,69827377741871),(1283,9002880402216092803241),(1284,140203236532443),(1285,8302034752697057943709),(1286,130304812507261),(1287,140200484683926),(1288,140200686010518),(1289,38388006931717495716503634),(1290,140202833862860),(1291,1139536058171293783),(1292,1139544860908855470),(1293,8117504253867792375965),(1294,3984965149814423953453),(1295,105007722922016),(1296,140204712763549),(1297,1107991623152009382),(1298,105015844151461),(1299,139102986543292),(1300,139101979771037),(1302,1148557009710866622),(1303,9150598488138068787264),(1304,1139540462392582301),(1305,136904298405940),(1306,17114325164),(1307,9408852906269715611783),(1308,7822144650911939199040),(1309,725165861937872960),(1310,1139544860909068476),(1311,9003002018649833971859),(1312,314462462050491363246976794649),(1313,69825498669118),(1314,972895727280791687),(1315,1139534415481462938),(1316,1139534415682797773),(1317,436871705521209361),(1318,46733808001044),(1319,140204444647640),(1320,139101174472756),(1321,1144045712428294318),(1322,139104060407987),(1323,106115624149152),(1324,1139537157682937943),(1325,118209648050326),(1326,10268893316),(1327,1139516820409262233),(1328,563017030140600349),(1329,121504424476732),(1330,123709689569484),(1331,707149264137011332),(1332,86321931657350),(1333,7969714102104837128325),(1334,1013430876934693071),(1335,8302025744948584440012),(1337,4095636601008770613294),(1338,69823350833184),(1339,69827377619015),(1340,968378385436033159),(1341,1013431976446238880),(1342,2140029502323630850052),(1343,139100905971886),(1344,9002970490152766119957),(1345,77078097834450904101011624),(1346,554002134774620196),(1347,136901345706132),(1348,572010484829143110),(1349,544758907138607916221928480809),(1350,1139544860908699805),(1351,463926291520200745),(1352,4095636594410358423596),(1353,1010190507854859483463891394592),(1354,3726625144595340927005),(1355,77078024051996352979517612),(1356,1031430429688012966),(1357,3837377660034230853670),(1358,9298028306845488439452),(1359,139100368904325),(1360,436884899660742676),(1361,117110136406169),(1362,574457377200226669261870989449),(1363,1013430326977274009),(1364,4612100396326712680473),(1365,572025878327337013),(1366,12953321629),(1367,1013431975908450337),(1369,4685909894469454929945),(1370,1107994921888063637),(1371,869299193499615293),(1372,869299193498804257),(1373,1824011181775077452),(1374,130857454665901),(1375,562985691106377760),(1376,136904768676053),(1377,9298230997419579539660),(1378,9187586561774072807576),(1379,1071984268556165296),(1380,140204578291884),(1381,137997098647612),(1382,136905708339284),(1383,9298230997419579277484),(1384,1135035214705164388),(1385,1783478785128742988),(1386,69825498677280),(1387,544994935452770372),(1388,25692072027291420736094233),(1389,1139547610292060348),(1390,136905708339252),(1391,12953551008),(1392,74357424277872794943242408),(1393,468430992873545735),(1394,83015275585556),(1395,68727664648261),(1396,14905261979071758606377),(1397,134153036538020),(1398,51682885550105),(1399,9076874571032630280360),(1400,105011884277870),(1401,1135030266232471759),(1402,563009333223923732),(1403,14942425702990713929806),(1404,106115557138606),(1405,140204444524760),(1406,4686035980413802225696),(1407,563003285440069692),(1408,1139538264443338916),(1409,382843355278901268),(1410,85772108210197),(1411,1098981675319574661),(1412,1098977826827509908),(1413,382835108740366361),(1414,71333560125763489279221905),(1415,7674624745370176069774),(1416,9335178535356912214181),(1417,864776896871931929),(1418,1013428127551504537),(1419,747680010039435358),(1420,436900846605959197),(1421,563003286043729945),(1422,1139534415614607388),(1423,140204176163009),(1424,32989308690452),(1425,9076901597031260020934),(1426,14610114072242869862441),(1427,81915763957782),(1428,4612122917074501115933),(1429,3800466177831884914713),(1430,563017030140936269),(1431,572010485164728352),(1432,7895909078422180773973),(1433,1139531664621740200),(1434,62870636653085369849487502),(1435,68725651243059),(1436,563000534983155732),(1437,572025878662783005),(1438,74354472222288771794862100),(1439,631419544854376080989760757852),(1440,8449599696438547349637),(1441,454896551270359060),(1442,105011884302433),(1443,9003002017000365522965),(1444,604181237950603217833564741682),(1445,292763115857453076),(1446,9224480056518695886995),(1447,1121531562716471449),(1448,1121530463204860057),(1449,76775497444674020832575662),(1450,382841706011574301),(1451,69825498619933),(1452,1108011415166689433),(1453,122060220833945),(1454,53332488675393),(1455,53199193175658590463164552),(1456,106115557081140),(1457,76472675617392213225611412),(1458,7084252354570109820981),(1459,69825498677313),(1460,572025878663045185),(1461,623995531359238162279860240532),(1462,117106310848599),(1463,9002984003701568995476),(1464,562985690770677785),(1465,69827176415297),(1466,69827176357953),(1467,8264843976389180268597),(1468,2109578588423922127133101053329414),(1469,140199679328406),(1470,9298113844446847803421),(1472,130857454641328),(1473,136901815607460),(1474,950365086639374484),(1475,69823350931488),(1476,16980123808),(1477,562996688168656916),(1478,139102583955577),(1479,136905708282069),(1480,16712106215),(1481,139650863194285),(1482,117657945956485),(1483,16443228326),(1484,139104865665237),(1486,292763116058705949),(1487,9076811514592278274246),(1488,118761685827731),(1489,118207634522244),(1490,382838957232390173),(1491,1062976519612530855),(1492,1148555359034204353),(1495,140200686035104),(1498,135253286338695),(1499,1098981675319353478),(1500,38387490413869084560539692),(1501,16711999704),(1502,972869339471618183),(1503,73752444805181622010978437),(1504,1071984270166507670),(1505,12953493664),(1507,1013428677844263072),(1508,74357424264355398253084825),(1509,9334921799939770204295),(1510,105011884302430),(1511,3837215523849770246152),(1512,972865490711134341),(1513,136904701649049),(1516,140204712517804),(1517,127006345150639),(1518,103912372445249),(1519,140200686010534),(1522,140202632167596),(1524,126451958226985),(1525,139105000005820),(1526,8302003195060381991048),(1527,69827377684542),(1529,125355600846953),(1530,9408911461310067622054),(1531,140200685936800),(1534,140204712632477),(1536,127005539614855),(1537,9261364533069014925476),(1538,1144019871287713966),(1540,1031423832416747653),(1542,126451958227045),(1543,135252078354582),(1544,1139548706582134934),(1545,130855843790957),(1547,127006345175190),(1548,5755839061293015670825),(1550,572025877857574941),(1551,135251876954175),(1552,486445391383175204),(1553,140199880654998),(1554,544992186539229222),(1555,69827377684545),(1556,76775866442597092035838100),(1558,140204712632501),(1560,16711876789),(1561,136901949825159),(1562,1139534415213011092),(1563,139101174472878),(1565,117108257235078),(1566,1148553160883159219),(1569,9113664467040757555333),(1570,69827377872958),(1571,1148553159809417388),(1572,138548934615101),(1574,1148557009710751925),(1575,16712007861),(1576,69827377766429),(1579,1148557009710751933),(1580,139102986346670),(1581,1098977826223325317),(1582,7637807827213723418766),(1584,1013431976714764495),(1585,1148541614803321039),(1587,140203236540585),(1588,1139540462392541341),(1592,131400163344446),(1594,564567155771003225575670390932),(1595,4612172464368527310884),(1597,1121517267924459668),(1599,1148557009576493229),(1600,9076766473646993752159),(1602,16711868629),(1603,31131979875570177766735876),(1606,14161526950),(1609,53332488708128),(1610,572010484694515741),(1612,572010485097603104),(1613,436900846203306001),(1614,1148557008100319422),(1615,292756517445337105),(1616,53332421550112),(1617,106115690897505),(1618,46731391868947),(1619,121502545199136),(1620,1148540514956067020),(1623,2515276312909971341079932716826660),(1624,9187491979583754051737),(1625,25389360799403214108672004),(1626,69825297129531),(1628,8117540287063797440645),(1629,1139536614907093149),(1631,8523595835),(1632,1787975784061992985),(1633,1459226208289464324),(1636,134702322122836),(1638,68725651234845),(1639,14429642884),(1640,69827176046639),(1642,468430992672219143),(1643,68723839295520),(1645,69826370846779),(1646,140204712566957),(1647,309510701893295798951851851801),(1648,12953575596),(1649,81915763957768),(1650,405368501919383568),(1651,9335115454169695895584),(1652,118210252152982),(1654,122604070346814),(1655,122608030015634),(1657,995365343147515936),(1659,2361444477154332344336),(1660,125906229338245),(1661,1139534415213011077),(1662,3099395315889243996164),(1664,468400752277233669),(1665,563003286044188704),(1666,1071986467646316689),(1668,418872699906048006),(1669,468430990793400358),(1671,968391028141875336),(1672,68725651284027),(1673,3763397025106856566790),(1674,382828510462550021),(1676,4575283464424686755886),(1677,6107619353),(1678,626471413061253009550160543838),(1679,3837386691975785865248),(1680,1819489987478298665),(1681,1148555359906676908),(1683,571992890025566240),(1684,1148545463832150192),(1686,3800484171886811750438),(1687,139101174407332),(1688,68725181423645),(1689,468429892825489444),(1690,140204712902837),(1692,9003002018100078477460),(1693,16980582631),(1694,117110941851805),(1695,140204712779948),(1696,1148557008301629621),(1697,9408708771832266457120),(1698,9408947493957323702462),(1699,15235268758),(1700,140203236507838),(1703,73752518749803148616515732),(1704,1031444175731146949),(1706,314465183056012789434441646124),(1710,76473561164703735578198173),(1711,1148553159809441964),(1713,563003284902903825),(1714,563003286043754525),(1716,139103590383803),(1717,1139548161054310573),(1718,12953534641),(1719,1139548157161939118),(1720,436884902144081945),(1722,136905573965977),(1723,959366238379032733),(1725,4362461201),(1727,3837386693622905561120),(1728,130307430326404),(1733,1139541561568633005),(1736,563017030878896181),(1737,131407076188294),(1738,14966907031),(1739,119859250946199),(1741,436900846606229533),(1746,1139548158973976733),(1749,139104932864153),(1750,9335065929974743072916),(1751,139105000005852),(1752,121504558719036),(1754,140203236270257),(1756,609136020865042665328319053961),(1757,1044961021591658672),(1758,9076770959651415163015),(1761,139102986404013),(1762,7969808679346279424133),(1764,609136020532996765652402487430),(1765,74357424381469331744276614),(1767,972865490711117959),(1774,53332153073729),(1776,9076770979996407218326),(1778,9076834016644946051240),(1779,77078245480474284438044850),(1780,16712122597),(1781,17114800357),(1782,1139540463198052540),(1783,106114617499709),(1785,1031423832416821381),(1786,972895731307823239),(1787,563003285842878496),(1789,1107991623152009366),(1790,9003002018649834406021),(1791,9187469459386929922181),(1792,238708374383042582),(1794,53332488675357),(1797,140204511650014),(1798,1148548761964372158),(1799,140202833731774),(1804,1783457341564592145),(1807,9335065929974743187604),(1808,544758906216522944908151144581),(1809,9076770979996205965462),(1811,5152341173534926822957440892027030),(1817,47833118089224),(1818,9076798002144061571207),(1819,53330676531248),(1820,1121518367436087431),(1821,1139547610493419735),(1822,9076770979996205637767),(1824,17114800359),(1825,139104127328388),(1826,14314894102872073764880),(1828,1130525566757953671),(1831,968373436022988947),(1832,9408852908468806017232),(1834,1071986467646464175),(1837,74357129233564152391417988),(1841,9187469458837173674137),(1842,126455112474729),(1846,1117020816129425449),(1847,436884902144081949),(1848,609136020754362200886062203014),(1849,69825498456124),(1852,1148557008301646017),(1853,8302007697010741919892),(1854,140199880605846),(1856,968378385436033174),(1857,140204712960220),(1858,140200685912214),(1862,959366238378950809),(1865,69823350874141),(1866,1139527816666587289),(1870,125906229469332),(1874,8301958157414907936913),(1875,136904567349401),(1879,127006345150630),(1883,88859885128367218314510342),(1884,1121513417351659677),(1888,563017029805056045),(1889,69824827506713),(1892,1013431976379072665),(1893,563000534513369133),(1897,563003286044188737),(1898,563003285574426689),(1901,35735805804564),(1902,105007723020320),(1903,136904298913973),(1905,562985691710226461),(1909,68723839320093),(1910,563003286044024861),(1911,1148541614467629209),(1913,106114617516182),(1914,69824827367449),(1916,69823350931481),(1919,972895727750684807),(1920,1148557009576632508),(1921,1098994319703179412),(1925,140204712976574),(1927,136903627546777),(1929,572025879535558743),(1933,122606351818844),(1935,7121298999746992775313),(1936,563003285440184340),(1939,16712106216),(1941,9261364524271848161428),(1943,1013430876934627488),(1947,436884902009765913),(1948,136904768757975),(1953,1139538264174731440),(1954,1148541614467260561),(1955,544758907139085345617897300116),(1956,69219305180665321144688788),(1958,544996034964398118),(1959,544992186538844167),(1960,544994935452770340),(1961,436900846605934617),(1963,83572547723273),(1964,4464575992129231691817),(1965,1148552610657870031),(1966,454892702778163205),(1967,3837386660635610390535),(1968,136905574064281),(1970,139104933036201),(1971,75566940623003356736667826),(1972,2990417),(1973,626471413061271037147977580700),(1974,139104932864213),(1975,47833453633555),(1981,139102986346669),(1982,139103322218702),(1984,1324083581899038729),(1990,563017029335531597),(1993,8301994206003068993669),(1994,117110136447109),(1995,572025878662840349),(1997,139652338819167),(1999,85771571437601),(2000,9408852905719624155286),(2001,1013431975707672733),(2002,1139534415213011140),(2004,53332153114649),(2005,67103352950413652806238343),(2007,69826371051545),(2009,3763487110841554223108),(2010,382838957635182617),(2011,1022438075987951764),(2012,53332622811168),(2013,1008928926910300366),(2014,1121515609998917656),(2018,345768926617067603884948835995023912353942),(2019,423372451980943379),(2027,1475820599486753849348),(2031,16980582569),(2034,122060287959187),(2035,454892702778335252),(2037,954848886466486293),(2040,118211661512857),(2041,47833118089236),(2042,864795044384989340),(2050,8117526774614708363397),(2055,1108003717779865753),(2056,972865490711109768),(2057,9076901588234025877654),(2058,5608458739295711297553),(2060,382835107062530056),(2061,972895727750684808),(2062,7969952794534355206277),(2063,1148555359906750654),(2065,69827377856604),(2067,604186074354943536044875022504),(2070,69823350833177),(2071,9187491977934352736390),(2073,69825297096763),(2076,66498963746517840032841861),(2077,391859901187923993),(2078,1842007985816510510),(2079,31131795439656287464644612),(2080,4612122914324849532953),(2081,436884902143983641),(2087,118210252030105),(2088,136905708208309),(2092,126457663250599),(2094,69827377856572),(2095,572025878662881333),(2096,2576175538225075449395465706487852),(2098,604183656060523895077528502404),(2099,382843355748802585),(2100,7969714099905612619911),(2101,454896551270432809),(2102,1148555359906750657),(2104,103907406004244),(2105,68723436593188),(2106,572024229798355023),(2107,572025876515299353),(2111,3837377684775725506565),(2113,103912372183065),(2120,14646899455855209553926),(2121,4612122903329531928601),(2122,1819524072808636460),(2129,554003234286264358),(2131,468430992672546863),(2134,240187571441019951737509085201),(2137,65289853454952273038524448),(2138,436895897461628957),(2151,906210194384828244073138995238),(2161,563017030409093165),(2164,1148522370530853014),(2167,123709890871453),(2178,454899300049461268),(2183,4612176961917619044372),(2185,801732003204415590),(2187,292763115253374996),(2188,3726535066004918345748),(2197,563017030409134125),(2200,217707664891948),(2205,139100368904345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755731 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15541e885a7166d 0x10c5958fb289c3 0x1e9c30e8fb90972 0x4c0b385e71bee) (w 0x17ac12944b9840e 0x3fc2cf8d030af2 0x180c0d54253840e 0xe0c54e87e28a8f)) (q (w 0x1556670875519d2 0x1b122b7c8e715c1 0xf4482e44af895e 0x1c6607f867e8b57) (w 0x1cd64b0813112a9 0x1f1e478813111dd 0x1f3602980510705 0x2d4a413c41b1c1d))) (q (q (w 0x338420c8d6d0d7a 0x253a20ac487082a 0x59a436c95b0262 0x235448188e79eae) (w 0x270635589f2934f 0x26ac4c3859b081e 0xba44a385f91082 0xa841d98af90e9e)) (q (w 0x1d045038ce113aa 0x18dc3b8891506a6 0xd04450893f0266 0x2354476813f134e) (w 0x7e4119822d046a 0x13cc2478023128a 0x3ec83848a19282 0x22ec43d83450d0e)))) (q (q (q (w 0x346c4cf83fb0a82 0x2fdc09f8903004a 0x24542ed860f11aa 0x20fc5e186310ace) (w 0x121c49d89411142 0x17042798489091e 0x1c8c5a388989143 0x1bec80f86a71b02)) (q (w 0x240c49f88a9163e 0x2fdc47486d11b6a 0x18c448a860f0836 0x13cc24484871786) (w 0xa0455249f78b82 0x1a6c3ff80b38166 0x235409f89a70682 0x27dc0fc8233046a))) (q (q (w 0xb024fbc93b1142 0x1bec3be82870d7a 0x1b446da901f0ee6 0x121c3078b950836) (w 0x159c3a984f30912 0x1704279883f0c62 0x269a307c8a113ee 0x2e5409f87738ffe)) (q (w 0x7e4119823511aa 0x24ec4fb88a10c1e 0x8d40fc87728c1f 0x24ec11988d5027e) (w 0x2be467089d48ee7 0x24541a98741140e 0x27023becef30ee2 0x210420785af0b36))))) (q (q (q (q (w 0x4cc31b89871356 0x251c2fc8a99127e 0x2be43a7838105d2 0x338422282a10766) (w 0x25041a98741140e 0x380448a42a18682 0x25144d3877d0542 0xa8646a813f0046)) (q (w 0x1dcc1a0869b0165 0x23b409f82a1134e 0x8cc116823511aa 0x3382059c93b03f2) (w 0xa04225888505b6 0xa861a0869b13be 0x100c20d8bef128d 0x6fc53b8a9085b7))) (q (q (w 0x3ebc502899f0a82 0x251c09f85f9197e 0x235415089030cce 0x251449d8bc3122a) (w 0x1232150c0b30046 0xa721c0c0f11c1e 0x6fc67b88252122 0x19bc3358903004a)) (q (w 0x7842a088ed0cd2 0x3ebc50283fb133e 0x4fc2fc8771197e 0x25040118945084a) (w 0xb6c1c089470542 0x24ec011894511aa 0x183c0598bc3122a 0x310c813906483c3)))) (q (q (q (w 0x2512150c70f0e36 0x37f216dc02305b6 0x1f8c52e8d951646 0x1bcc28582a1088e) (w 0x18bc24686ed0dea 0x14544e686e70c6a 0x22456f84010c22 0xcf452b8bc30046)) (q (w 0x251c3b38a630896 0x2b7c1d982db0702 0x24ec30780b303c2 0x1322059c023128a) (w 0x24fc0cc82bd0922 0x1c5c39e89150b1a 0x3c6fe8cb90e22 0x123433d85fd1fca))) (q (q (w 0x23b40118945103e 0x14242ac87550f26 0xc5407581948333 0x1bec0af8187199a) (w 0x39947ab90230d4e 0x250445d88d51206 0x1a9c2d541878ece 0xd047ca86fb122a)) (q (w 0x163c0088947030e 0x4dc007847d09ae 0x20147f2840b0c56 0x66427686011c46) (w 0x1d5401189450f26 0x8d40fc85090ab2 0x8b4476823311aa 0x304c2d541879022)))))) (q (q (q (q (q (w 0x1e2420089150dc6 0xd042438415088a 0x1a6c140807e832b 0x1d541a081950506) (w 0x32e46678ce880ff 0x261c20184c9122a 0x176c301894700fe 0x17040ce862b127e)) (q (w 0x61c243848909e6 0x8b411a88d511da 0x156428488110466 0x1fe01189450166) (w 0x191a059cd311229 0x13fc43841878b5a 0x914290852515ce 0x2bd43c8867f05a2))) (q (q (w 0x209c4a341958ece 0x1804318858f032a 0x8c4a284b709da 0x1fc49c81311276) (w 0xe020cacbc3122a 0x8b420d86031f46 0x67680a88ba8333 0x3e8c2468a0b09f2)) (q (w 0x240c11681e191aa 0x6760ce88d48507 0xd1448c8a0d0891 0x176c2a186c7033a) (w 0xa0e481822d0506 0x100c4c385db03c1 0x6540cc89470506 0x2f0c481891501fe)))) (q (q (q (w 0x8c4a2822d0cd6 0x24e446a81311276 0x34c44a2419580fe 0x6720ccc9390046) (w 0x66448a8bc3046a 0x61c4a341999206 0x1e143c4893f0fd2 0x24ec3aa8023128a)) (q (w 0x6641a080b30262 0x25140ca88ed160a 0x61e03f89390046 0x244c2798ba71b71) (w 0x123419e82e30a22 0x60c4408555001e 0x3bfc5e38adf17a2 0x8cc044814f0ac2))) (q (q (w 0x4c449d8755030e 0x1fe011807f1272 0xfbc1f380b31289 0x7e420d8624830f) (w 0x23b42d0844d088a 0x61e476833d030e 0x1a92059c0b311d9 0x1e2452e816b1812)) (q (w 0x251c3a78a11167e 0x2f0c0fc844115aa 0x23b42d080b306a6 0x315c64a89468167) (w 0x2f40fc893b0eaa 0x23b405989451712 0x1c3aa893a8167 0x2cc4ea8e650ade))))) (q (q (q (q (w 0x24ea059c18719c2 0x6562d0814f1c0a 0x65405981870de1 0x76448740b391da) (w 0x40cc30d8b2d0fea 0xb443b385ed130e 0x2ca0c3c59f2046 0x11403f893d05a6)) (q (w 0x65643c81ca8167 0x251a0ccc3a502b5 0x169c0cc81d99356 0x2ab456f88ed0766) (w 0x1fc49e8b89128a 0x261c6b589448333 0x1c9438b8403087a 0x1bc41458c010706))) (q (q (w 0x7862f68a5d001e 0x14240a7891b0301 0x48c39c8b990aba 0xa0e6288944845b) (w 0x23b40f0822d845a 0x176c10141e1844a 0x106c7858d49128a 0x89447681e1128e)) (q (w 0x25120f0c22f1176 0x100c5cc8f9b130e 0x28441c38d0f128e 0xd6c0a3832f0102) (w 0x8bc0f0800b001a 0x24f402287530332 0x666059893900fe 0x14240a78fc516b5)))) (q (q (q (w 0x2e6450c87550aba 0x17b44c389450e72 0x100c20d8419128e 0x2f2c6b541e1927a) (w 0xa143f18b3b128a 0x1c9438b835b001e 0x8b452e83870706 0xa0a116c22511da)) (q (w 0x23b411687551732 0x22b449d422d844a 0xa2e71e8e848507 0x1574284814f0bee) (w 0xa0c4a242a18e9e 0x8b44a382a11732 0x894476893d03c2 0x33e43528ace83c3))) (q (q (w 0xd4c1c38aef14ba 0x1d543a783da845b 0x10f422085a7045a 0x3a540928b09128a) (w 0x27941a9827b0e82 0x89447681e1122a 0x78649c893d03f2 0x251c47683b31f2d)) (q (w 0xd4c5d78d3d024a 0x251449c893d122a 0x1d3c541422d9712 0x68459d8401128e) (w 0x21ea13dc35f128a 0x3e6c2a0853d0a0a 0x29740a780111276 0x9144384283826e))))))) (q (q (q (q (q (q (w 0x9b414e829b058a 0xa0c0bd838300c2 0x240c4d585a30b26 0x8b43b3907520ba) (w 0x25144a389411cca 0x2cc0cc81e11712 0xa7603f893d008a 0x8b413d8aad11d9)) (q (w 0x11405981e11712 0x2b7c0cc807f127a 0x2cc0cc804503c2 0x2adc14e427b80fe) (w 0x2cec476811f168a 0x25141168939128e 0x11405981e11712 0x35b40cc807f127a))) (q (q (w 0x35b41ea827b06b2 0x6640f0827b06b2 0x8b6022807f0166 0x23b41418ef307b9) (w 0x26ac2d185a70b26 0x250422183b3128e 0x2e244a28bf70682 0x100c2f687b084f7)) (q (w 0x2fdc4a3876704f6 0x7845c48945045a 0x24f402280b30332 0x34f448a40b380fe) (w 0x7866b789148333 0x251435d83ef19cd 0x251c10385ed1946 0x2352116cce10836)))) (q (q (q (w 0x15ba13dc93d130a 0x3c2c141cc570652 0x8b413d89470e9e 0x24fa13dc8d5127a) (w 0x240c4f587a3005a 0x30dc15a88ec805b 0x240c01683b307e2 0xb41a08266805b)) (q (w 0x58c0b48137007e 0x2cca016c22d040e 0x12fa0a1c14307d6 0x1ddc3598d810062) (w 0x28c41f88b630ef2 0x3dc49c88ed1b4a 0x245401680e901fe 0x235413d858f0286))) (q (q (w 0x274c70c402d927a 0x914525829f20e6 0x23544818bf31eae 0x326a018c93f1176) (w 0x59c4e988650bd6 0x8a445d8f5704cf 0x164c2d188d503f2 0x9ee48185a711da)) (q (w 0xc414ec73d1a71 0xcf44c8852d0ae6 0x9ec22481d5068a 0x24e42c780e901f6) (w 0x25142d388ed0b3e 0x235411689d5005a 0x6744814031927a 0xc44848760833b))))) (q (q (q (q (w 0x235411689d51206 0xb44a285a711da 0x3d5c0b44031927a 0x240c5728ef284f7) (w 0x169c47683dd04f6 0x22ec10d802d128a 0xa9a13dc8d5127a 0x15cc667802b006e)) (q (w 0x2e5c646852f0a66 0xae19882491de6 0x240c49f8bf31149 0x168c10d82668493) (w 0x235407d88bb0b26 0x3a401589031eae 0x163c46a822d04f6 0xc41ee859f1272))) (q (q (w 0xb44a285a711da 0x2a462e402b927a 0x142c0078d51050a 0x117439e852f147e) (w 0x13c436d86448153 0xa1405383128437 0x64e1ad8192814f 0x1d9c82e907510e1)) (q (w 0xd244a08947037e 0x29c74086d50db2 0x35440c9800f050a 0x15cc2938ccf0436) (w 0x18fc22e84590152 0x2354116844f0492 0x24e42c985a30b1e 0xcc41f683b30b3e)))) (q (q (q (w 0x2ec481803107ba 0x169c476802b0452 0x114059802d128a 0x33da053c07f127a) (w 0x41cc033829f0142 0x24fc5f982450f56 0x34e42b940a19206 0x1cf42c780a70a5a)) (q (w 0x2b411480bb0142 0x23b41ee82e90056 0x168c01883b30b4e 0x167c49c842511aa) (w 0x2cc0168945127a 0x29f2050c04500fe 0xd2c121823f0076 0xdac1b7800f069a))) (q (q (w 0x28407481170252 0xac11480bb1206 0xc41d983dd05d2 0x169c476859f1272) (w 0x114059802d128a 0xdba015c07f127a 0xf3c82e8031859e 0x251c2ed88fe8077)) (q (w 0x81c15d89850c36 0x139c328861a8143 0x4f430f87d509ca 0x6747ab80ed02ce) (w 0x240c11689091176 0x2422053c8d5040e 0x8b4050819d07ba 0x3ec05340a991aa)))))) (q (q (q (q (q (w 0x24f405080a907ba 0xac05988d500fe 0x2fdc78d89dc8143 0x29c4c28946814f) (w 0xac27088ed0142 0x2cc016894511aa 0x2752015c07f127a 0x1bac22240a187d2)) (q (w 0x233c4a3874f0716 0x34f41f489390142 0x2861a9893d045a 0x350c4a385a71309) (w 0x28447682110b4e 0xb44a2802b122a 0x1fc49e80b311aa 0x13ac7b486ae8057))) (q (q (w 0x35429e402d892a 0x4fc10384b902c6 0x68c59687f48143 0x1d9c4d583d3077e) (w 0x214c4d540a78b4e 0x169c47740a9930e 0x16b435f40ad8b3e 0x2ee7dc85b28167)) (q (w 0x255a06aca5912b5 0x285c4ac41178a9e 0x160424c84548327 0x168c830419d9ea2) (w 0x6fe1da8fb48347 0x1f4c0f9857d1395 0x86e82f89468423 0x3642114c55f010d)))) (q (q (q (w 0xf141b4822d8e0a 0x99e27a86348493 0xdaa13dc3c91055 0x163c393422d845a) (w 0x10845ed42859516 0xad62e88c7a8543 0xdba00cc0191229 0x13b456142cf878a)) (q (w 0x1d14341902f090e 0x1c4c5dd86990f92 0x157c0aa42d19722 0x240058bd31776) (w 0x9141e88ba485b7 0xa042a48bba8627 0x1c4c38b867d1222 0xb3c49b43298d32))) (q (q (w 0x91447280ff008a 0x25144b9895514ba 0x1c4c39783290cfa 0xb6c3a289c90f92) (w 0x2e4434c8c4f122a 0x3fc14b88ec859f 0x24e461389270112 0x157c49d87571376)) (q (w 0x245469d8bbb128a 0x1a644e482cf189e 0xe1a14bc745127a 0x39044a3876715e2) (w 0xb4436389450e8a 0xa5c5c887171802 0x249a14bc93d1a76 0x167c4a380451556))))) (q (q (q (q (w 0x313c48a82971272 0x1c4c33e87330d32 0x24ea14bc72f128a 0x2e4201ec945007a) (w 0x172c45b4297852e 0xb4617186c4859f 0xb6e0be81a50aa1 0xca62da88051a9d)) (q (w 0x1ccc284855b0a55 0xcc636e8e0c865f 0x36421c0c50b0b79 0x1e94781438b950a) (w 0x23c21d2ccb9025a 0x99a1dfc92b0796 0x2f449542678456 0x11449343d39252))) (q (q (w 0xf3c0d9878e87b7 0x2643b585ee8367 0xfae30180998e22 0x18ac31982270bb1) (w 0x28fa1f7c48b090e 0x1d1c5cf43f18b8a 0x99e2e482668803 0x14aa1f4c3e91229)) (q (w 0xf9c1b944159aa2 0x2c1c48a444184be 0x18d4302881e888f 0x3d441444558c66) (w 0x12463888f2a8913 0x61e2cf81871355 0x4252163c5ed058d 0x179c050449595fa)))) (q (q (q (w 0xdee1bd89148143 0x1eea095c12b1229 0x245225cc6d91caa 0x47448a44bf9862) (w 0x13261e28b38823b 0x139e24586070ea1 0x186a1abc3571229 0x1c2c0d944eb8b26)) (q (w 0x13d63888c028367 0x1db2269c73d09a5 0x131227fc20f01ee 0x213421c8d91058a) (w 0xfcc48a42c58782 0x946128891487e7 0x24521b9c3731229 0x97448a437786ee))) (q (q (w 0x13164c1891484bb 0x24521bac3751229 0xde448a43e787ce 0xdc61b8891486f3) (w 0x2452093c1271229 0x44448a4115822a 0x46608c89148223 0x2452090c1211229)) (q (w 0x1cec48a412d825a 0x14ce3a089148a4f 0x24522a4c73f1229 0xd4c48a425784ae) (w 0xd561aa891486a7 0x24521f1c3e31229 0x97c48a425984b2 0x98e131891484bf)))))))) (q (q (q (q (q (q (q (w 0x9aa132c35f04c9 0xfdc48a426b86be 0xfd61fa891487ef 0x24522a7caeb1229) (w 0x2a7c48a45519706 0xf861f089148aab 0x24522b9ca871229 0x2dac48a458d9612)) (q (w 0x16d653f89148b67 0x24522decc291229 0x2edc48a45c1985a 0x17be61189148bb3) (w 0x2452307cc0f1229 0x302448a4625977e 0x191666489148c67 0x2452323cd2f1229))) (q (q (w 0x337448a46519a6a 0x19ae4e289148cd3 0x2452309c6131229 0x35dc48a4135826a) (w 0x7160e289148cdf 0x245233dcc4d1229 0x31d448a467d9866 0x2d605a89148d33)) (q (w 0x2452352c9bf1229 0x32e448a46bf9c9e 0x1b566f989148d8b 0x245236dcf0f1229) (w 0x9c48a46e79352 0x1bae7468914804f 0x24521fec35f07f9 0x3a7448a46ed8fae)))) (q (q (q (w 0x1bce75c89148de3 0x245237acf7b1229 0x371448a473b9976 0x1d067ca89148e7f) (w 0x24523a2d0051229 0xd7c7fa475199f2 0x1dae60889148ec3 0x24523b9d13b1229)) (q (w 0x126c48a477d9cfa 0x4261af81088937 0x18523c2cc171229 0xd4448a461586be) (w 0x35e06b891486a3 0x24521cbc3971229 0x2dc48a47898ffa 0x2fe05f8914816f))) (q (q (w 0x24523c9c8331229 0x350448a47b193fe 0x49609289148faf 0x24520ebc1d71229) (w 0x2e448a47f598b2 0xeee1dd89148173 0x73223ac35f08e9 0x78c48a41cd86be)) (q (w 0x1ff676f891483c7 0x22d23ffca011229 0xc7c48a482786be 0xeb61d68914863f) (w 0x4ba340c6811229 0xc1c48a412f86be 0x20ce5538914860f 0x245241fca5b1229))))) (q (q (q (q (w 0x2ad448a484198b6 0x214e5ac8914909b 0x2452438caa31229 0x5bc48a4879970a) (w 0x50e0a1891482df 0x245201ec35f0079 0x7a448a417782ee 0xd7e828891483d3)) (q (w 0x24521d2c3a51229 0x29347ae44418882 0x1c2c585445388a6 0x5e00b80150a46) (w 0x22164a88297129d 0xdba450c56109cd 0xdc2421c1071086 0x2fc0eb48ad847a))) (q (q (w 0x142439e841483af 0x159c44644158ab2 0x387c06e8e5a911b 0x180c3a6850919f6) (w 0x9ea45ac5590dd2 0x16e4110427b8772 0x48c5a045b98bfe 0x1f2c07a87ec916f)) (q (w 0x101c84a8825106a 0x39bc05781f30fbe 0x4841b840f5842e 0xb2e1658a1c8fdb) (w 0x1d343bd86070f71 0x33ec7218fa4919f 0x3ee443248ff9bda 0x56607d81590f96)))) (q (q (q (w 0x62487c0bd1289 0x53c43c491181be 0x1c7c1bb491589be 0x1f1c47c471f8e1e) (w 0x23e62f68f528f8f 0x1e446c8849d0d5d 0x5dc25f46af878a 0x246e5ee8ada82ef)) (q (w 0x13241e2830315fd 0x188c4ac43038b3e 0x260e16389568993 0x22fa4c8c1ff11e1) (w 0x27542b7499f8412 0x269e2e181168adf 0x12324d4ca350f75 0x17432a450b8a16))) (q (q (w 0x26ee38d8d448cab 0x2caa116c3c50459 0x40fc1b649bf9a36 0x179405349c18526) (w 0x125624a8432814f 0xc924e2c25f06f1 0xbb441689f309ca 0x3ee42758cd713b6)) (q (w 0x37741628abf0866 0x13962f383c5041a 0x32fa2efc5df09d5 0x12ec776482d8bda) (w 0x1e443b4861f1652 0x1ccc52747698b4e 0x1d0c12049cb8aca 0x136026827493ab)))))) (q (q (q (q (q (w 0xfda13ac3b51641 0x347438283b31326 0x420c4f543f78f5a 0x264e2b084de8f5b) (w 0x277607f910f0e31 0x1ce039814d02f5 0x157c200850f08f5 0x263c21944018e8e)) (q (w 0x263e082857a8a1f 0x4145aa870b0311 0x17cc2fd84848313 0x334417590a293bf) (w 0x2256106889493cb 0x100614b848b0801 0x22524fbc7051d95 0x15ea2f0c5e10bd6))) (q (q (w 0x15fc57f457b8786 0x15fe2cf83c50722 0x1e8a360c6cf0d81 0x172c2ee81971076) (w 0x114e08384528d9f 0x289a41dc78b0a49 0x297443c45c78b8e 0x21c44f186a50f4a)) (q (w 0x84642482108d4b 0x12f436485f50995 0x11e02389028997 0x23ea2fac59f15e9) (w 0x258243cc0ad16fa 0x257205ec955017a 0x5a244ac561184e 0x3d7c10849ff80d6)))) (q (q (q (w 0x121c24585d69403 0x281e7ef89028baf 0x25846d7876516e5 0x282e011892b0352) (w 0x282c4c8c5cb1321 0x282e2ed80231256 0x24aa506c31514e9 0x6a44b08023170e)) (q (w 0x282c3184a118766 0x267a318ca1109e6 0x18c424684db0666 0x24ac6d787770ef2) (w 0x264450886b30046 0xe54011892b1422 0x6a44b080231256 0x136e63886fa872b))) (q (q (w 0x13b40ff840d141a 0x172c7be876511e2 0x25841ca89eb17d6 0x8c49581a90d66) (w 0x9ec6688d268353 0x177c4308485092a 0x87e3b3821f1ac6 0x240a1cac2b11205)) (q (w 0x96448143418682 0x4441ab837684b3 0x7c60f88938892b 0x183a318c73f118d) (w 0x8bc8344777829e 0x1c443928374845f 0x267e2f3894a9323 0x126a3afc75f1205))))) (q (q (q (q (w 0x7f44604a0b8a66 0x250a0fecf9f11e6 0x1a0bbc1770056 0x1d44814a0d8d26) (w 0x1a8e351890280eb 0x223217ac2f51205 0x169c3ca488d823e 0x1d341454a1187a2)) (q (w 0x1bea145c00f029a 0x10fc5298a178d6e 0x60c1c18ce10832 0x183427d852b08c6) (w 0x38f46f08e23120e 0x8cc117828b1c6a 0x343c007814d0306 0x211c6f0422f8eaa))) (q (q (w 0x2434117870f0e2e 0x536687800f029a 0x2b1a117c2ad1205 0x6c436888e91b6a) (w 0x1c84705428b8d2e 0x1ac2156c6090206 0x53c11c44198c12 0x11141f6844b070e)) (q (w 0x8e635e86fb09ee 0x2a5c143854b21d1 0x1c8439187250472 0x36d43a587bb0e22) (w 0x1b444678419091a 0xa2c11cc41b0d62 0x1bec16884448833 0x45c6da848709a2)))) (q (q (q (w 0x8e4368841b1a92 0x182c14b89670832 0x106c3dd877b1a92 0x8e611c86d10e96) (w 0xb463dd83271701 0x17ba193c2450715 0xcf4173438b829e 0x105e20b84488833)) (q (w 0xa7a21fc4c71521 0x11261228a9b04ee 0x10cc27f82ed1155 0x5a40b18439007e) (w 0x2ca231c0f70786 0x9e41f040b381f2 0x65207cc353070a 0xaf41f9809110a2))) (q (q (w 0x23c40a78bec832b 0x7fc47788f30fee 0xac437587930d1a 0xd4c15d833704a2) (w 0x1f1a158c07d03f2 0x2e412b88f30ae6 0x7fc00781210e82 0xac41c585ef028e)) (q (w 0x2e646a81e3041a 0xdfc07c87c703f9 0x5ec2b9826f029e 0x95c3a0807b0fda) (w 0x1d3c0fc83530242 0x14cc3e3856c81f3 0x1a040bf80bf13f6 0x7f2137c74f098a))))))) (q (q (q (q (q (q (w 0x5fc05f826f0ac2 0x3c0a384c50222 0x1d3c0fc842501f2 0x235405c81ff03c6) (w 0x2fe318800e8173 0x297439f816f1179 0x3a07cc9d9030a 0x3e409888bf0e7e)) (q (w 0x52c0a784bf017e 0x53c49d40bf828e 0x27320f1c8d501f3 0x2fc0f189b90262) (w 0x7e410681ff0412 0x2d7c6f241e391aa 0x1dc51a8bc9070a 0x3c08e808d032a))) (q (q (w 0x51c0f188f31182 0x8243a783530296 0x83446a80b903fe 0x15ac3e3408d83f2) (w 0x4744f188f31dde 0x14c02f8bbd02f6 0x234307877d051a 0x83446a80b903fe)) (q (w 0x17e102874f03f2 0x26446cb82bd1351 0x1e4c1f087c10396 0x1d3c1a9811d0542) (w 0x278450a408d81be 0x107c3dc83f31b2e 0x1a2c5fa8721146a 0x2340aa805b00ba)))) (q (q (q (w 0x1d3c0fc86d11412 0x9c420405b80be 0x6d434d8713108e 0xa043a7835318ce) (w 0xdc2013c05f00b6 0x108451a83e11316 0x1b7430287c280b7 0x2d40e7871121de)) (q (w 0x3a9432980c080bb 0x1efc2ff8605091a 0x16c02e83e10dbe 0x3740a380e103ae) (w 0x7e42128353004e 0x9e02f80df0e9e 0x16e0ff82051199 0x8243e38567017d))) (q (q (w 0x17c14b81f903fe 0x2352013c02700b6 0x9c0a7805b840a 0x83410288da804f) (w 0x172046c14f00bb 0x107c0cf40b5804e 0x1f047dd81cb1002 0x1e4c4c8869915e6)) (q (w 0xa840eb83e10cde 0x2d40a38773023a 0x17c06f81f906a6 0xf1a046c027011a) (w 0x23401380b5841a 0x2cd410686d2804f 0x161c02b85d5094a 0x2dc512898b15e6))))) (q (q (q (q (w 0x1dcc08e866f0f26 0x35c0fc8353016a 0xaf43c2877d072e 0x17c013805b0bde) (w 0x1a047ad90ee80af 0x35c3a7811d016e 0x7fc3e3408d8bde 0x14cc05bc561016b)) (q (w 0xa5c3a7868102fe 0x9c02d8057011a 0x1b9c21281f900be 0xd4c02f805b08f2) (w 0x159c2b580b6804f 0x3c03b88b280af 0x6140a381ff0412 0x16e0fc817f1b9e))) (q (q (w 0xe2441f87490169 0x278c37387f9177a 0x7e41a9805700b6 0x231c09888bc80af) (w 0xa8c457405b917e 0xe242a487931726 0xd4c2de860f098a 0x2fbc39a408d823a)) (q (w 0x15842b3893b07ca 0x16e104805a816b 0x15842b381eb00fa 0x7e402b811d02fe) (w 0xf94732829e816f 0x240c05a893b0856 0x1d4c38f823d016e 0x7ac0bf8561011a)))) (q (q (q (w 0x47401381f9084a 0x18402b8773128a 0x1dc0b7805a811b 0x2340a78a3314ba) (w 0x1cd461389ce80b7 0x1dcc4a28611004e 0x6142b3817b029e 0x15c08e81f900b6)) (q (w 0x1dc44a897c80ef 0x251402d81850ad6 0x7e402b8773023a 0x309c4a24027804e) (w 0x9c106893c80af 0x243a013c20511aa 0x2b9c56b405b984e 0x405e40778d52))) (q (q (w 0x16140d7408d9dea 0x26f432889d7145a 0x1d3c33480b5946a 0x2d205bc527011a) (w 0x24ea05ac5270e9e 0x9c32540b7816e 0xfd42da8bd9011a 0x251a046c0b70766)) (q (w 0x2de1d98027170e 0xfd405b8bd90b69 0x2e630381ae816f 0xe451a8c9d13ae) (w 0x3a0205fc5270cd2 0x251a060c13704da 0x2fc49e80d7858e 0x62046c0b7011a)))))) (q (q (q (q (q (w 0x15dc27540b7951e 0x240c39987da817f 0x190c2ef8d5481bb 0x556378890281c3) (w 0x19aa0bdcf651205 0x5dc40b41858b1e 0x67e11181a4832b 0x134a0d2c7f1121d)) (q (w 0x1d3427341af890e 0x72e2a48440836b 0x27520ebc5330749 0x10743da41e38e5e) (w 0x7f6681890e83d7 0x288a104c737071d 0x1444289426f86a6 0xa8e3a688a08543))) (q (q (w 0x26a2158c7491b79 0x5dc48a43378e9e 0xe96240890e871f 0xfaa04cc70f0131) (w 0xbc44f243c78e9a 0xfae0bb86a487cb 0x1faa005c00b2071 0x88c16d441d8ece)) (q (w 0x10ae23484ca85b7 0x5a05bc63f016d 0x18dc16c401781fa 0xb6619c890281fb) (w 0x240a128c2511205 0x1a7c48143398d42 0x11a634d89028883 0x240a1a1c3431205)))) (q (q (q (w 0x1f4481432d865a 0x1ee03d890280fb 0x240a03cc0791205 0x9e4481425784ae) (w 0x9f613e890284f3 0x240a140c2811205 0x96c481425584aa 0xa96152890284b7)) (q (w 0x240a13fc27f1205 0xa9c48142a98552 0xabe1578902854f 0xa32155c2ab1205) (w 0xa3c134428d851e 0x996147826484d3 0x2021a3c28f068d 0xa3c0414081851e))) (q (q (w 0xa3e1d684c48107 0xaba23cc5931925 0x1cc45a844818682 0x13463a789468997) (w 0xe52269c27f001d 0x106c2b7417582ea 0x1d3c61e838489cf 0xbec540836e89ef)) (q (w 0x163c3828b4889ff 0x198c35387950f1e 0x13fe39e84ff047a 0xd7a092c3530249) (w 0x20ec833435f8e86 0x144e07f89dd0c92 0xdbc384878b0c99 0x11f4205436d86da))))) (q (q (q (q (w 0x69a23ec74d0c06 0x69e1b487ab0e16 0x187c25d857713e9 0x14ae489800e8977) (w 0x1ec29540298052 0x27e385809e8a57 0x125e291849708ad 0x152e7a780412031)) (q (w 0x118a2b7c755201d 0x83c07b83c30162 0x3bc32c87d28163 0x145c28d867e81df) (w 0xb0207bc2451eb2 0xe42107c2d9065a 0x9fc27b432d8b3e 0x118e1408bde8723))) (q (q (w 0x197a28bc55f14d9 0x249a28dc6b508b2 0x13c064457780fe 0xbc132404f8196) (w 0x32e33184b505ba 0x3e4a16ec11302fd 0x20540c1458580f6 0x51c16e4587a022)) (q (w 0x100c39481f685bb 0x222c09b83830712 0x3a0fbc7530502 0x24e22dec58700ea) (w 0x7412645d58002 0xef41a5907306d6 0x372a00ec80d1042 0x1d541c18ff11c7a)))) (q (q (q (w 0x48c51c45df829e 0x53c03d8bd10302 0x17be20689e68247 0xe0a302c0750299) (w 0xada305c27f02a6 0x1d542848de11c46 0x1d54266800e856f 0x53c0918eff0b0e)) (q (w 0x183e46b894b1472 0x299a318c07d0305 0x53c0c1817f148a 0x1a544278cfc8c93) (w 0x10c02581648c97 0x1a541e282848097 0x39e0c880e68ca7 0x11ec5da87170eb9))) (q (q (w 0x1d0c14b814f0aa6 0xce426541919c46 0x197e57d89628997 0x11662e784590a59) (w 0xe1215bc14f056d 0x36f42d98461051a 0x5dc3a78353024a 0x21c2230c53313c6)) (q (w 0x1f411d466384ae 0x378211dc18102fe 0x48c0a6466b9b92 0x48e2848515125a) (w 0x18120a6c45d16dd 0x83a302c0090a12 0x1a2e2b782af06b2 0x41622c3d01d0b0d))))))))) (q (q (q (q (q (q (q (q (w 0x15bc144869989aa 0xdc2144c29709be 0x3a26fc12104ae 0x15ca34dc8471bea) (w 0x38e2019c12d0066 0x14243a381531c4e 0x4a4007469f911e 0x19aa094c2b50a1a)) (q (w 0x1546f042b58a12 0xa04295450d80a2 0x1a863518b4e8cd7 0xe0c1c489f1055d) (w 0xe0c13c82c08d4b 0xd665bd8a3506b2 0xabe1408469055d 0x14f2358c3bd1641))) (q (q (w 0xda2260c53f0982 0x2b24691453d9a16 0x258c06f89648a7f 0x1e3a369c6950d26) (w 0x307447946dd8e02 0x1a96352822e8dbf 0xaa2375c6a31e4d 0x189a378c3850602)) (q (w 0x1ebc4d88543214e 0x189e3b386371772 0x404a152c2a505a9 0x175c7b5882308f6) (w 0xe2413f82810bee 0x1aec20c89ed0962 0xd042228ce10136 0x297a04dc14f0eaa)))) (q (q (q (w 0x9e413742d58682 0x25a2137c3e716c2 0x129425c408d811a 0x1ae4780879d0b6a) (w 0x236a20cc5270eea 0x24b4334808d0716 0x4462046c969022e 0x26bc8358f4d003e)) (q (w 0x7e1e1896512c6 0x3a0c0c485bb1295 0x6ac35682c3003e 0x233c64e8e0b0d8e) (w 0x7e3ba81170c0e 0x445c122818912c5 0x1234425894b020a 0x41608b8039003e))) (q (q (w 0x12340828a2111e5 0xe4496808d003e 0xaa200fc969022e 0x9441b9408d84a2) (w 0x242c04c872507ce 0x1d3436b86090f72 0x1b6413c84f6820b 0x2e8434c8fe48313)) (q (w 0x5e4295800f0717 0x26a0bcc07500f6 0x9e461b87e3054a 0x26e3aa814f05aa) (w 0x1c5c670843d1621 0xe2482782a70e4a 0x53c3aa81790136 0x201a04dc3411712))))) (q (q (q (q (w 0x3b6a13ec46904fa 0x26c42338fa1026e 0x24fc4a088d501fe 0xa9609985dd0d8e) (w 0x1bea16ac84d071d 0xd1e3718d8b068e 0x6aa1c7c0231251 0xdc13243e79b86)) (q (w 0x248a258c61904cb 0x15841518e5118c6 0x1adc16c86fe89ef 0x175e0d585bb8882) (w 0x1a6647d88a7131d 0x39c21f7c4ed07dd 0x1ab63a68603146e 0x1b446948abd05fd))) (q (q (w 0x98422d84f485ff 0x135c35642618d86 0x14242ac840b0f7e 0x285c736445b8c06) (w 0x1b0e27686d70dfa 0xd046948b8114c9 0x1bf63688a0908d2 0x1c2e27986bd0df5)) (q (w 0x3c0a986551f41 0x1af437f8e6d04c2 0xa8439187250a8e 0x13cc3a786031752) (w 0x3c420d8e0f091a 0xb742c285bc81e3 0x1972130c5670466 0x1ec00742dd84aa)))) (q (q (q (w 0x16161ad807580ea 0x1a0232ac2510a9d 0x16f237fc1470222 0x134a2dec3530c4a) (w 0x1bfc340877d0242 0x95c1bb41218e9e 0x9fc0a9883e8c4b 0x149c1fa86548e1f)) (q (w 0xebe1d7892887eb 0x153232acd1f13e5 0x1efc3918e491b26 0x29522a6c74d0f7a) (w 0x327450785db194e 0x186c82c8c808e3f 0x27b438a858f0ade 0x10cc1d9879f0f46))) (q (q (w 0xd6435d871f0806 0xe43a68775029e 0x186a38fc0071276 0x25141e2859f0976) (w 0x2d238fc71f0977 0x250205ac6690b82 0x167c2bc861b0bc2 0x1c7c05a89450b83)) (q (w 0x138c2eb45e1841a 0x23b46cd861f0bb6 0x3a0c311858f17fa 0x5ac2de45d78266) (w 0x55409086ff02da 0x2512090c74f0a92 0x48434685d70606 0x4862f0820d0266)))))) (q (q (q (q (q (w 0x5ae2468a2111d9 0x1c49d8039036a 0x4843ab8575216a 0x16f620c848c82db) (w 0x175e3a68039036a 0x1d5c2ba816d1276 0x12ea0b6c121000e 0x12ee0b6812100ba)) (q (w 0x12ec4a280270b81 0x176c623416d82da 0x23b42dd830f1b36 0xe424685d3094a) (w 0x1a343ba8e830c46 0x24ec0da874d0266 0x1a341818945121e 0xe6442c430f8266))) (q (q (w 0x6dc16484a105da 0x23b40dd84330872 0x9e407483e10bea 0x11c37881550766) (w 0x3034346802706a6 0x6de2cf813304b2 0xc3c3a685d7128a 0x6da0ddc7570aea)) (q (w 0x6ec16689450e9e 0x4842ba816d061e 0xb2c21c41218eae 0x249c090893882db) (w 0x2c447d4121927a 0xae420941b791c6 0xae676e83868377 0x100c367824b1199)))) (q (q (q (w 0x151c47181970d76 0x92e201824a8593 0x3a0c12087150549 0x7b41be8f7d0ac2) (w 0x484301874d128a 0x90609081311276 0xe435d8f7d0f45 0xb041d58a46854b)) (q (w 0x171c15286d9091a 0xa960cb85dd0072 0x29ec24642cb928a 0x158415183ef044e) (w 0x2ed423d42cd8c06 0x264c76483ef0e56 0x144c22f430f8ac2 0x3fc8338843045a))) (q (q (w 0x151c18782c311aa 0x1e0c09086030e9a 0x4c449d8241078a 0x19444a242418242) (w 0x9040908603061f 0x7e4624843286fb 0xfbc201848d14f6 0x158415182cd0a9a)) (q (w 0xdf43c181210c06 0x1af404b82e68547 0x1ef4128877b091a 0x1d343018e0f188e) (w 0x3a166c40307e6 0x9761b8825d022a 0x2cc21982cd11d9 0x97462442cd85b2))))) (q (q (q (q (w 0x9c12882cd0766 0x48446a85470e1e 0xa8c1be87830482 0x9761a785468483) (w 0x48409882411275 0xf72090c9271272 0x233420d84e70312 0x48601581208313)) (q (w 0x2092120c02311c5 0x4f44e98fd71af6 0xf9a151c017194a 0x2ff424686070b7e) (w 0xa8a166c0391442 0x58c07f876d037e 0xa8e10280ff02d2 0x1c2173c0391ef9))) (q (q (w 0xdbc0b18015027a 0x10c29e401582d2 0x1bbc0b3824d1f02 0x3b407d87d313a6) (w 0x1f74407881b002a 0xbb420291311052 0x1ac442c822c802b 0x203c12682488087)) (q (w 0xb1466b913110b2 0xc946b1804301f6 0x10cc176801d105e 0xf1410e82c51e6e) (w 0x217445186c0803b 0x35fc68f857d207a 0x2ff431140718c6e 0x25644788303128a)))) (q (q (q (w 0x243c2648944845b 0x3ada124c3b3078a 0x93631b80fd08da 0x38a181c3cb0165) (w 0x932071c48d06a6 0x2184432881d10b6 0x2d605a8944849b 0x180c3a682d51ddd)) (q (w 0x1f1c1df80a285ab 0x168c4fa40a38eae 0xdfc18082a6869f 0xdfe10388e286fb) (w 0x3a0a1cccfb9137d 0x19942b742098412 0x11a436888d50502 0xc144a243bf8242))) (q (q (w 0x1d2c14086850e26 0x24f2182c4690da2 0x4841df83052082 0xefe467848c860b) (w 0x24ea182c305124d 0x83c15743e7921e 0x3abc0a3841f00ea 0x11a414086651782)) (q (w 0x410446a83ef8da2 0xc1449e83e70242 0x40c4914305924e 0x180c705872105fe) (w 0xb6438541039412 0x1c843dc8337142a 0x1b443a582810d0a 0xc16090830508d2))))))) (q (q (q (q (q (q (w 0x1b4446782ad0919 0x1d942ed8e0a855b 0x25142cf878d0c2e 0x1be450184e30d4e) (w 0x1b4423482391a52 0x1bf418281210682 0xefa182c121060a 0xdda19bc0390832)) (q (w 0x9f441c82c106aa 0x18ec0f482590a92 0x1bc42a741e988d2 0x1a14007871304ae) (w 0xd4c14089130e1e 0x4843a586d108d2 0xc1405a427d860a 0x167c5ae893a816b))) (q (q (w 0x24f449380b504fa 0x9f61a98462816b 0x1b442348b810559 0xecc3f442ad8682) (w 0x2514353859f0f2a 0x11a411c867b0df2 0x1d2c05a83410da2 0x16f205ac3050242)) (q (w 0x1d2c0f441ed83da 0x7e40e880a283d3 0x4c43ab8a2f05a2 0xe8c27986f70d4e) (w 0x12bc17782e50756 0x2af417f86f7041e 0x162424684f31702 0x40c0f6894503d2)))) (q (q (q (w 0x1d2c36884691412 0x1bf405a83050242 0x28e49c8121016a 0x107c51a820f0119) (w 0x11a41a982811d5e 0x2d61fd8cb2811b 0x74621b8ae90865 0x2e720f4c05d113d)) (q (w 0x88c3c041ed83fe 0x8e632b88aa83ff 0x1f4c3b6913103a1 0x4e409e806b0f96) (w 0x4e6103816302d2 0x9c0a78a1f141d 0x20c06241d186a6 0x15241f989c48107))) (q (q (w 0xb462b082d4818b 0x9b437388ad0531 0xd4c26283850296 0x19e03387ca8297) (w 0x251216ac41b0a71 0x115a172c8ed059a 0xd342918fe70b3a 0xc07985010cf2)) (q (w 0x41c0108b028007 0x7b417240f38486 0x924038844885ff 0x24f4106843905fe) (w 0x44c440d84090f52 0xb92038c0a3121e 0x3c2c4b24249a16a 0x92411642e592d2))))) (q (q (q (q (w 0x1a4c34a82e5216a 0x243c20180710d1a 0x366c1ec40718146 0x109400f820d0872) (w 0x251432885db0146 0x10144ed883d00e2 0x24f4106843880e3 0x612124c3c1045b)) (q (w 0x83421c861b0766 0x176c0518425003e 0x1c412489450ca2 0x616311894480e3) (w 0x1d347858283124d 0x9264a2890f1276 0x922141c2cd11e9 0x44c2038c40300e2))) (q (q (w 0x8b2172c4090472 0x2aea116c071078a 0x20a42bc8ed308f2 0x102410684390792) (w 0x7a217fc071080a 0x74421c88db0792 0x1b4c0038957004e 0x1c4051822d05fe)) (q (w 0x237c16988f683a3 0x8fc22f41e99262 0x210c57f879505f6 0x117c292422d8b3e) (w 0xa6412183670bea 0xf3c1de81bb05e6 0x6ea11fc59f045a 0x1c9c83982f3079e)))) (q (q (q (w 0x167c11f82451536 0x56e0ad89268377 0x1a4c0ad825303d1 0x1ea469881bb0d1a) (w 0x11e456941bb8146 0x81c6608d030af2 0xbf478d87d8847f 0x94e0a784c48487)) (q (w 0x28c11f824311a6 0x6ec11fc74d0b3e 0xbcc13b41bb8806 0x90e1228a9b053e) (w 0x1c603881d10375 0x179c4c481df03f9 0x24b2038c0711276 0x74403881bb8056))) (q (q (w 0xe420c8ca880e3 0x21620e8c74d193a 0xe6c57f41df8932 0xd942fa42778b3e) (w 0x340429242f38b3e 0x16a442c40218042 0x251217fc7910f1e 0x24ec0388403032e)) (q (w 0x2352182c0710262 0x163c31585611982 0xbfc3c6842906ab 0x1014204913110b2) (w 0x1e421b2c4f3091e 0x28a1cdc439155e 0x12343b2830506ca 0x180c3a687bd0ef6)))))) (q (q (q (q (q (w 0xd9603884031c1e 0x321c28080d30cb1 0x237a069c6371e9a 0x8406943a39326) (w 0x44c41aa8cc10746 0x13cc1cd84290772 0x1b1c368848d06ca 0x1efc39187650ef6)) (q (w 0x28c3a686030f7a 0xc1420180711c1e 0x21b436381b88043 0x8e417787bb000a) (w 0x9c3b2870101e6 0x1d3c201843905fe 0x102420280a300e2 0x330446c4005a262))) (q (q (w 0xecc1e284290296 0x100c898800501a7 0x28c038874f0262 0x34e20180d2800b) (w 0x2a6c121827305c9 0x34c21c802708a6 0x1d3c05191311036 0x4c41828021000a)) (q (w 0xcf4078400580e2 0x28c3ab89350043 0x1c4002857681a7 0x3c60818be8800b) (w 0x311a079c25d1275 0x24ec0a5c74d0c06 0x4c407980050586 0x24f2002c40300e2)))) (q (q (q (w 0xf1401340719c6e 0x249c00280708373 0x106c49a40718056 0x90e20d89268473) (w 0x6e621b81b90861 0x82c35e8d051171 0x182424687b7146a 0x186c271841b0c0e)) (q (w 0x2512105c5db0c2e 0x90c124425d866e 0x23247a282c88493 0xecc1528897040a) (w 0x1c400284370862 0x9c21b42738146 0x1c49d800504e6 0x34a002c0050372))) (q (q (w 0x32740a587bf0da2 0x39e449340d38c06 0x6e411c80d28373 0x1d5c010892681a7) (w 0x1efc368814b0146 0x14003893b0c06 0x14493402180e2 0x2512002c0210836)) (q (w 0x28c45480218412 0x6e601589308297 0x28c349868d02b6 0x8e634981b88413) (w 0x1c4002813101e5 0x32741008e82800b 0x109400f8945041a 0x34440ef40718146))))) (q (q (q (q (w 0xf142cf832d15fe 0xc7418b863f127a 0x10cc1d9818481e7 0x7c0388403041a) (w 0x28c002842501e6 0x17ac28381f480e3 0x1c40e8894481e7 0x28d43348944830b)) (q (w 0x21fa0c2c071030a 0x224413b842d0af2 0x344441487cf10e6 0x337c46d41d18b3e) (w 0x7443a6885303bf 0xc8c31f8317063a 0x7d602f80050146 0x97c47983b31619))) (q (q (w 0x28d477184330d6e 0x230402f81f50806 0xc74038818503a2 0xc540518323062e) (w 0xa6a038c63f000a 0x195c0f48c8700ca 0x9dc07f810706ce 0x1f3c67b889105e6)) (q (w 0x1f4433c8d31104a 0x167c05181e5000a 0x1e4485181e880cb 0xa6a083c59f13fa) (w 0x3e3428f836702ba 0x428c33b87071e42 0xbac2cf86790ce6 0x3c7c498415d85e2)))) (q (q (q (w 0xecc0ae88c511ee 0xbac1788319020e 0x34c4002831500ca 0x57411641078146) (w 0x41c20d80651262 0x8fc032c0050146 0x41e03882490c7e 0x194083820b0739)) (q (w 0x1c4124863f0b3e 0x25c2038c0710376 0x114465741078506 0x41ac45287090696) (w 0x2a4c430415d848a 0x200c650818f01e6 0x42d410680038006 0x215c2be83b5084e))) (q (q (w 0x28c18b815d207a 0x3ce85a8107000a 0xe4293841901c5 0x28c00f80f3128a) (w 0x1094038863d0e9a 0x21cc106887e81c7 0x744688898d1a42 0xc7418b83230b3e)) (q (w 0x61628e836e81e7 0xf144d782450e4e 0x94c0ef418f92c6 0x28c18e83170e9a) (w 0xa320efc05f000a 0x474111877d00e6 0x23cc66f88db029e 0x77c20184211dc6)))))))) (q (q (q (q (q (q (q (w 0x3cc460818f00be 0xc8c18b831d01c6 0x17e03880050146 0x7a431b80f70e19) (w 0x19fc38c878706c6 0x1941228c7705f6 0x1962cf80a31a62 0x194038c243047d)) (q (w 0x24ec02f82490376 0x17e0518be9000e 0x188c19b86d90b69 0xc5c0e840658e9a) (w 0x1ce2cf87d10646 0x5aa010c02100bd 0x38e3688039119e 0xed421684270005))) (q (q (w 0x5742be8855207a 0x17c85a80e312e2 0x1405183170042 0x17c368874b04ba) (w 0x109400f80071276 0x56a001c0a30492 0x28c002800301e6 0x8b200fc05f0d2e)) (q (w 0x35242ed861b1572 0x862cf892f0836 0x23b446a82250d0d 0x9141d98719124e) (w 0xc5469880210e4e 0xc079859f00be 0x1c400f80a3000a 0x1405180f31276)))) (q (q (q (w 0x2292001c003000e 0xf141228727030a 0xe001893c803f 0x86001814b00bd) (w 0x14001869500e5 0xc10480210146 0x8840db4003927a 0x180c74188c909ee)) (q (w 0xb9c87786988043 0x1d5c36180210b1e 0x140518323062a 0x65a010c0030a8e) (w 0x844b881070496 0xc301830f0006 0x40c2ee8ad08043 0x8600180210da2))) (q (q (w 0x844ac81a91289 0xb2a010c0030262 0xc3c18b815d0766 0x180c01080050146) (w 0xc098893b0006 0x4c4069893a8043 0xb9c741405f8006 0x52c4bb886d12da)) (q (w 0x17c01086930d2a 0x882010c0030146 0x22ec36188ed21de 0x1418a80a30eae) (w 0xc8c02fc0030c06 0x8469880a3000a 0x2352038c0030a8e 0xc8c010805f0606))))) (q (q (q (q (w 0xb442a380050146 0x337a02fc0710006 0x26644c988dd040a 0x2352038c6030da2) (w 0x7c168802719be 0xc7418b802100e2 0x40c34b80050146 0x3c2002c05f0006)) (q (w 0xc05180050d1a 0x14098893a800b 0x24e400185770006 0x44c403381668007) (w 0x218a002c0ed10c6 0x1ac431401f9a02 0x29e2010c16902c6 0x33414c800f04da))) (q (q (w 0xde4086824f04c6 0x152421c83b31a02 0x17e074863f06a6 0x27cc42c86dd1a3d) (w 0x19c23f834e80cf 0x202c010805f084e 0x6431f89db0fe6 0x87423c84050a6e)) (q (w 0x1ac4e9405f8812 0x292033c16902c6 0x3f1c06881ef0bd6 0x4a035c10d13a6) (w 0x3d7c03585190182 0x19c0748379047a 0xd4c29b80190a92 0x19e41287ef0ff6)))) (q (q (q (w 0x84002c8490009 0x8340b0840300be 0x17e12281a68043 0x225c64f801f0049) (w 0xac494401f8646 0x1c62ae82b680d7 0x2692039c1c50d01 0x1d3442580390876)) (q (w 0x85c1e587688147 0x30625b848c814b 0x138447683dd1619 0x1b5c0a484fb11aa) (w 0x16ec37c865d0a36 0x4cc39e86b704aa 0x24f405189450d1a 0x357c15d83410006))) (q (q (w 0x28c4a240cd8e9a 0x7446a40d18006 0x358c32a40d38c7e 0x24fc00a8cd70c6e) (w 0x2fc069894111aa 0x10e421982ed058a 0xc5ad805d078a 0x169c565401581a2)) (q (w 0x234c0c483d707a2 0x106c1f6844480bb 0x249c47683411abe 0x34400a805d09c2) (w 0x24f40018b5b0e9a 0x17635b82dc802b 0x235449e9093124d 0x1a144dd8403128a)))))) (q (q (q (q (q (w 0x11a4069c2ad0502 0x28c3a680150da2 0x249a00ac00316b6 0x303406688d5003a) (w 0x2d6c0518945127a 0x34a00ec0150006 0x54346801d0da2 0xc5ad80a30e9a)) (q (w 0x3c0748624802b 0xd4c09b815102c6 0x14cc039401d8e1e 0x3c09686248147) (w 0xd4c38780a302a2 0xc00a82fd0a66 0x11a408140158e9a 0x23c03c80c68147))) (q (q (w 0x83c2dd8237104e 0x107c51a841b16b6 0x116c04c88110dd2 0x102c51b84cf00b2) (w 0x1ab463185c50e9a 0x1662ac85090146 0x16408281c507fd 0x1b5c63187b90b8a)) (q (w 0x156451b80a30d5a 0xc284874d002a 0x16639e814c802b 0x2fa44a080211ae1) (w 0x1e65ad88d50a2a 0x35c409c831d0009 0xf14002c21d1e6e 0xc5ad88d5124e)))) (q (q (q (w 0x338a047c0d1002a 0x25c48481d31eae 0x81c47683ed0b9e 0x123415088d509c2) (w 0x35243df877b0dae 0x357c20d83d7057a 0x543a680d1011e 0x23e49e800316b6)) (q (w 0x19c6904097861e 0x841d99043062e 0x145466b801f00f2 0x9c0b08be9014a) (w 0x2d6c46a89111282 0x4ac0628a350a6e 0x641a980a511da 0x2d6c00a88d50a6e))) (q (q (w 0x23c04b839d0006 0x39b42c4401f927a 0x37f43888e0a8043 0x15642848805103e) (w 0x11744dd84fe80cf 0x194c219893f0806 0x81403386ad09ae 0x1d342058015078a)) (q (w 0x28dc3748151001e 0x2d6c46a85590a12 0xc00f88b5128a 0x1c4440f8dfc80cf) (w 0x2ea420d847d0662 0x28dc3748151001e 0x8203cc5590a12 0x1b1402c881f0652))))) (q (q (q (q (w 0x249c0338533038a 0x22d40a8800f00f2 0x7c3748559146e 0xc2848757002a) (w 0x7e6a8829c802b 0x562010c3ef0bed 0x5a40b380ed027a 0x278c2984059840e)) (q (w 0x19e29985090aba 0x123403cc84b1289 0xc00a86090c0e 0x1c4425c83dc811f) (w 0x14b42988f470956 0xb5204bc11f044a 0x128c04b4099868a 0x3e7a04bc5cf023e))) (q (q (w 0x1d342ae80970132 0x181c24680030a12 0x3912051c0150c12 0x10e4219840913b6) (w 0xf1466b82c5215a 0x100c03840c788f2 0xf141f780030866 0x212c4a288d5124e)) (q (w 0x1824303848d0006 0x18140104071802a 0x1c446a80030aba 0x1164329893e8043) (w 0x35944764071823e 0x12342ed8071019b 0x157400a86090c0e 0x6bc45440718006)))) (q (q (q (w 0x1c449340d197d2 0xf145b24071811e 0x8403888d481a7 0x1d3404b80cc8043) (w 0x181c24685db0a12 0xc2ae80150c12 0x8646a8021011e 0x2352038c20d0ae1)) (q (w 0x86010810b0146 0xc010806711a9 0x543048607091a 0x187406380788043) (w 0x181c246848f0bb6 0x249c00a80030c12 0x141e2807880cf 0x181c24689270006))) (q (q (w 0x19c00a80210c12 0x19e2208dba800b 0x24fc31b8d1f0499 0x25144a0847900ce) (w 0x138c4258341055a 0x123c2ed85370c3a 0xc3048607091a 0x25e00a80050042)) (q (w 0x105c39481bd1f6d 0xf743968255094a 0x1ad428d806711da 0x4cc27086d91aa2) (w 0xd0415689451702 0xc04b868d1096 0x543048607091a 0xec2033c0050042))))))) (q (q (w 0x1ca40e481c103d6 0x286c06584b50e42 0x1cf46a886b5003e 0x181c246874d0006) (w 0x342200fc0150c12 0x41b204bc0b701fa 0x36d437d84ab0922 0x25c07489410da2)) (q (w 0x24fc122836d123e 0x23c27088ed003e 0x186c30e858f09c6 0x181c24685db0a6e) (w 0x8400180150c12 0xc0688067000a 0x543048607091a 0x580ce))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139102516093015),(1,17114497145),(2,9408807818038719455264),(3,66527433515093),(5,8117549285463603519621),(9,17593863946245),(10,140202632470649),(11,382835107062423557),(12,8412152194057900466201),(13,722987208043732520057752944644),(14,73752407776516208484155417),(16,1148536110600429592),(17,16980385985),(18,22541666271249),(19,4362502177),(20,968365190423847046),(21,1581177),(22,4021840612566875078672),(24,490925348289355796),(25,1121514519010517044),(28,140204712845519),(29,572025875709927444),(30,1040449171868319797),(33,309515235771033296773925142548),(34,2040001),(35,125906698272808),(36,14456672959355533238530143528209760260),(37,39034340671495),(38,2619698892536864374823),(39,7674638256168252833927),(43,138546988638273),(44,29319919518907465856131080),(45,69824827531329),(46,9003056068993060544552),(47,257522056758416179545309093929),(50,1148557008570081332),(53,116556353404992),(55,68726724984883),(56,105563586043937),(57,74357940876779948319227956),(58,84122438541352),(59,4612235524109293625421),(60,140202028408956),(61,84121834528808),(62,84122371432488),(63,15101075577),(64,648593671881523241),(65,4219251277218374272736782174945321),(66,4685968447862754230310),(67,1139534415481471191),(68,15101075613),(69,139104865656919),(70,140203235115048),(74,8301958159064376705157),(76,140200685805713),(77,628950013001575003377433255976),(78,74357719601440902302318798),(79,30226281675577079130800132),(80,68725987008537),(82,68725986828317),(83,38388006895679900590964765),(84,58337164770965571198763100),(86,954848891298914397),(87,292758717542432797),(88,35737684910105),(89,562996686692261913),(90,1906761929699453475424287401754628),(92,9408979018604690989262),(93,2515258979633616757054436358225948),(94,1144053407936053374),(95,563003285842657312),(96,14631403599),(98,8449410521610939695156),(103,1842001386330562566),(105,864776898751209525),(106,1139537163924217958),(107,17046446145),(109,1099008066954502340),(110,136903627808808),(111,15504023604),(112,21104030036372685446239567487525290016),(114,1130522268155822230),(115,7748474770410060284051),(119,14942277077601376845828),(122,314466089639638480371205775385),(124,10268893270),(126,4464575992126815543303),(128,69826371108911),(131,9408866416512734101532),(132,8264825944947502260245),(136,84122639949876),(138,86321663205428),(139,1139533865389334624),(140,117107988783156),(142,86321931657268),(144,1148544363044741160),(145,4543794606302567265630175340527656),(146,117110606078004),(147,86321663090740),(148,76473745542069733964357766),(149,117108525670452),(150,117107988668468),(151,702645114753835061),(152,123703179010133),(153,126459139006569),(154,1026939476591665204),(161,139102986444852),(170,125904013918248),(174,2515276312909491653673673451487273),(176,562985690569449504),(182,31435797993671749508898848),(183,7859002109165579575348),(184,16711688345),(186,70124191530241297738801192),(187,12953264180),(188,8486470636347233214504),(189,139104933036072),(195,69827377766485),(198,9150287705672744869909),(200,631424684744585930860884336790),(201,1139536064412590180),(202,689118917004001308),(204,117110941655092),(205,4990042280206309504203040901742740),(206,802221719300356454291347898377),(207,7969700589106730508421),(209,314474553005990655443782287404),(210,572010484829167648),(212,1139536614907363414),(213,17114579116),(216,140203236565190),(217,563017029201076269),(218,1148544363515281623),(220,126451958202432),(223,382841706414252057),(226,117107988676660),(229,1031430429486719028),(230,5111711971772292256281481385705525),(235,990910679572586548),(236,139646366089276),(238,68916446482411162749247630),(240,1139548157161881652),(241,1148557009912316124),(243,7084108205846123741208),(245,1148555360443310255),(246,35737685065757),(248,116558702321757),(249,571992889958408224),(251,1040401339219894312),(253,9261238420729274294334),(254,436900846740611104),(255,66498484090637877402304657),(257,563003286043729937),(264,314456416978594864540265103366),(266,15053106167432971141196),(268,292766963879583761),(269,1143983031338934325),(271,4686035998007196393489),(276,1139547610023682263),(279,1044926384022028328),(284,1035894441795649577),(285,554662426678361923099286470696),(288,1013416029232005144),(296,95118829191208),(297,1108003718585065524),(298,125905692565544),(299,90718635196456),(300,125905154768936),(301,125905155432488),(303,125905692565556),(304,1013427027099983912),(305,125905155432500),(306,887303695665373225),(307,1013428677172764817),(308,1026915284114505769),(309,1026915284114505781),(311,1107991623889223720),(314,35738087759892),(316,11745419304),(317,1842040971433844782),(318,1148544911524921384),(319,11208286248),(320,15503515688),(322,534854476883333206077973372969),(324,75264192533156598463742105),(325,1148544913942167745),(326,1035923583015108649),(327,1108011415367761972),(330,1067443828376248418),(331,2040039),(337,382841706011492377),(339,792724804889280552),(340,1044931881714614312),(341,8560081975006121230376),(343,127005405282344),(344,9187451424093672472711),(346,74357424381469331945603206),(348,9076599807466505994272),(354,562985691106353184),(355,8523620417),(358,140204712845469),(359,9335065929974407209105),(361,12953297049),(364,11879686184),(365,65287787225962336526418065),(367,136904567349461),(375,140204511649982),(378,136904298405928),(379,314474552304838721562902642716),(382,140202632290356),(384,12819341489),(385,562996687027806233),(387,1031441424602669108),(389,129757942767783),(390,76472970819351584565772492),(392,16040190086),(393,4612140928722553610269),(397,10201260055),(399,140200685658164),(403,37782916828106973918961705),(405,140204444491991),(407,1121517267924459716),(408,1148544913673674942),(409,12483698833),(410,1013398437112283152),(412,136904835899432),(413,106115489857681),(415,136904567431383),(416,12953460776),(417,11879456808),(419,345768926414258358594878222341092171448361),(424,5608481308422950846488),(425,1466420),(427,12013690932),(428,140199276494888),(430,127008962699471),(431,140204444418100),(432,571992890830880815),(440,103365100077108),(441,1098981675118133300),(442,1098981675118002228),(443,1098976176620339252),(445,1013428127953821748),(446,7047507506656709771304),(447,1134990677303369761),(448,9002997515050206601364),(449,12752044182),(453,1035946675980787859),(455,1139534415010627648),(456,1148548759614971944),(457,83021651435585),(458,1044931881580167208),(459,127005338288180),(460,3800466180030907809817),(463,140203236565158),(466,66526561099861),(468,9298023774105379725337),(470,125907034955828),(471,7896161332229927927872),(477,140204713123892),(483,9408942985959515554007),(486,125358352932996),(489,1139528367697559616),(490,140200685994144),(493,2039872),(494,106115557081245),(495,563003285573992477),(496,103915527053364),(497,139100906020916),(498,572014334193311791),(499,14362312789),(500,106115556941876),(501,8302025743848870977588),(503,140203235942440),(504,9003024536647970824339),(506,139099831173160),(507,42041784859015450743794292544598876185),(509,51682885181459),(510,1135012671898640437),(511,9408969986661927780404),(512,136904298946775),(522,69219305198682468769243342),(526,572025876515356719),(533,572025879065714767),(535,88519209394236),(538,4612109407376003186714),(543,4095636603756207259692),(544,15638241320),(547,1098981675117879348),(554,9408852906269581377696),(560,5172638440232180370398611113410601),(564,15638257704),(565,139104932782233),(568,1040455223410811033),(569,8302007728900203028615),(570,5756068781163868618805),(571,1044962122311327879),(572,68725987041312),(576,1044941227563221032),(577,37480722140570883134464046),(578,224306412503116),(580,17531121683041232512786438),(586,1098968479300739124),(587,97926681156481205154250756),(589,9372054009103271493684),(591,46731190542358),(595,436884902009708561),(596,562979092895604761),(598,134704470204557),(600,5132024103121443125865275728502825),(606,69827377635407),(607,16711876660),(608,47834259382294),(609,4095636590562067726380),(610,135252682129460),(613,1121522215726293032),(614,609136020865042665324292497545),(616,2023550),(617,91819019894824),(621,8707800048278948495422),(623,846760851511083048),(626,4612122915424361160744),(627,1148553160346312892),(628,391842306787057683),(629,563003286044237856),(634,1130533264211607716),(645,117112150016204),(646,9076770979996406718599),(647,35738289020960),(651,1121520017039089871),(653,1044961021927202980),(659,16980549684),(661,7932847633355085234216),(662,990910679573102740),(665,16443416628),(666,9261364524272049627284),(671,1148548761762775212),(673,69827377872990),(674,572025876515299360),(676,16443547700),(677,299612623073542241224168251399),(679,134153036398644),(680,136901815468084),(682,139098758094900),(683,140202699579596),(697,136900204724276),(699,15100485696),(701,3394583751268568899604),(702,1819489987679658030),(703,4612140935321771057205),(704,468430992873914404),(705,572025878663061551),(706,98416559464488),(707,972894628239057032),(709,139103724937380),(710,1098976177224319028),(714,851230912812589076),(715,76775201828336746610729001),(716,307042075775556673538286297134),(722,255044967864719779605126463492),(725,572025879400980509),(728,1013398437112578076),(729,623995531359238160629116338228),(730,139100905914420),(732,1148541614735728785),(733,125908041441320),(739,139103322087612),(742,468430991934496847),(746,139096341798996),(748,1098981673305948212),(751,1035946675980976281),(759,572025878998425653),(763,1035946126090641542),(773,118210251776040),(774,1144037465621504206),(775,4665489063924440137951943219019800),(777,8117535783463230349364),(778,702645110458195989),(780,9335097462319832858797),(787,2576175536109455283082613892792364),(790,68010194893611054184792209),(792,7969714099905612619816),(793,1031422181135917108),(796,98531217871284160153518086),(800,4686036000755103023164),(801,572024229395554336),(802,134698496589876),(803,139101174267956),(804,7969961801733878521988),(805,20106622167613720132766342092190531590),(809,534854476883409767271974215721),(815,9408960997058885222496),(816,127008022872199),(817,959350842195345448),(821,8523364120095532040232),(822,139103053660317),(823,959364588843016244),(830,136901949448244),(832,9076897068137361604660),(836,76472675126447617643716628),(837,8560257615390850482216),(845,74356907868130566590316676),(847,628950013702551278729628917895),(848,1121531561440911400),(849,16712015912),(850,9076843010648181899304),(853,4686036001857030864941),(855,110016861820443816769265708),(863,968358592548855860),(874,1031422181739896884),(877,136903627317300),(879,67705601854596109759586369),(880,1013427027301343385),(882,1148557008838598869),(883,84122639843380),(885,16712106024),(886,959351393092788276),(888,74357498046828092725690408),(889,1121513416210751540),(890,139102986281012),(895,9076897068137562923060),(897,175654130839355399),(901,1071980420131061933),(903,118206560108584),(915,4612140932571314167849),(925,1139536614906896436),(930,8117526774614707970100),(936,125904350126132),(940,1121530463204942039),(943,1121531562515169320),(944,864795044049289269),(945,16712007896),(949,1139548705977974836),(952,47832312815641),(953,139098758258740),(955,1108003717578432564),(959,1139547059529613432),(964,604172774658065048909860995124),(971,8301994186211859808392),(972,35738154770449),(973,123709689569425),(976,9371513496330056687701),(978,990910679572848773),(979,53332152991769),(981,257522056647699677509469937670),(982,9335083946566503374873),(984,139098758209588),(994,213856219611140),(995,9150598488138068492316),(996,2040037),(997,218254266122244),(998,12751806599),(999,213858904293420),(1001,222652312633348),(1002,224851335888900),(1003,1148557008301629492),(1004,12953321524),(1007,184665178854596613),(1008,69824827531289),(1010,108312969494662),(1011,1148541614803247264),(1018,139102986289204),(1022,136904298913844),(1023,117110606028852),(1028,1013430876934242449),(1032,123709488275616),(1039,123709890928846),(1040,216057927548972),(1042,217707194990636),(1044,222105241501740),(1045,224854020571180),(1046,8523620411),(1048,74959156772283886418436161),(1049,1013430326977044532),(1050,391835709717291015),(1051,8302007727800624390277),(1055,118208641286196),(1058,101553347880813606199631905),(1059,1107994921686679684),(1060,238713322386694149),(1062,1107994920008982580),(1066,3318085),(1068,4021840609816753848364),(1070,3318087),(1074,217709342736460),(1075,9371981942711529709673),(1076,74959156763273936035790868),(1077,105561640116311),(1079,35737349513248),(1080,117108995465268),(1081,3318097),(1082,5756068766866458976280),(1083,1148524019664003225),(1084,1135023664799686749),(1085,31133160660864922755940356),(1086,572025876515348512),(1088,9076811514592278274198),(1089,722987208486467894123423760388),(1090,116556286443604),(1091,29140346839060),(1092,314474552673922236670552981580),(1094,1099002018432000153),(1097,103916332499085),(1099,35738288988177),(1100,3984965149811403989012),(1107,1134992872366907445),(1108,125352446599209),(1115,8449599696438547390597),(1128,1040450275608535175),(1139,5608458739296181100566),(1140,1148544913942167758),(1148,572010484694491161),(1151,1139534415213011132),(1152,1148541614534811808),(1154,69825498578969),(1155,139653010940109),(1159,8322211925),(1161,14429765779),(1163,563003285574426649),(1164,1071986468787331217),(1165,76473745600614874080878657),(1166,8117540287059971874949),(1167,29139474259987),(1168,9371972933319761895556),(1169,123709689569486),(1170,1121518367771648213),(1216,15101280465),(1217,1008923972798693441),(1218,69825498677273),(1219,69827377741886),(1226,567043036956522767729437548684),(1227,68010268680586249578455185),(1229,3837377684772436910085),(1230,66498963579883003948712076),(1231,1008922871139590228),(1232,9335115471769868869780),(1233,1148557009912430812),(1235,9335047914476721348704),(1237,69827377725500),(1238,1013422626637553797),(1241,572025878663061566),(1242,119307280253012),(1243,119305065365528),(1246,1148557009576755388),(1248,255031667983396377978766172164),(1249,563017027993190445),(1251,74357424381469331744276617),(1252,1121531562716569813),(1253,140204444491989),(1254,119307280056404),(1255,119307280056406),(1256,887265758219247657),(1261,213859374194732),(1263,224308895670348),(1265,117108257234996),(1268,9150274193224595308596),(1269,139103590645948),(1271,139104663568468),(1273,3320765255823988736044),(1274,309514329667076999896604573728),(1275,563017579560869933),(1276,16712106200),(1277,16712114228),(1279,184665178586120197),(1280,21103604058719614348968641140684431378),(1282,69827377741871),(1283,16980582440),(1285,9372053992060841263156),(1286,544992185599828009),(1288,563009333559205917),(1289,38388006931717495716503634),(1300,139101979771037),(1303,9150598488138068787264),(1305,136904298405940),(1306,17114325164),(1309,725165861937872960),(1310,1139544860909068476),(1312,314462462050491363246976794649),(1313,69825498669118),(1314,972895727280791687),(1316,1139534415682797773),(1320,139101174472756),(1326,10268893316),(1328,563017030140600349),(1332,86321931657350),(1333,7969714102104837128325),(1335,8302025744948584440012),(1337,4095636601008770613294),(1338,69823350833184),(1339,69827377619015),(1348,572010484829143110),(1349,544758907138607916221928480809),(1350,1139544860908699805),(1351,463926291520200745),(1352,4095636594410358423596),(1354,3726625144595340927005),(1360,436884899660742676),(1364,4612100396326712680473),(1365,572025878327337013),(1369,4685909894469454929945),(1374,130857454665901),(1376,136904768676053),(1378,9187586561774072807576),(1382,136905708339284),(1386,69825498677280),(1388,25692072027291420736094233),(1389,1139547610292060348),(1390,136905708339252),(1393,468430992873545735),(1394,83015275585556),(1398,51682885550105),(1403,14942425702990713929806),(1405,140204444524760),(1408,1139538264443338916),(1410,85772108210197),(1413,382835108740366361),(1415,7674624745370176069774),(1417,864776896871931929),(1418,1013428127551504537),(1419,747680010039435358),(1420,436900846605959197),(1421,563003286043729945),(1422,1139534415614607388),(1426,14610114072242869862441),(1427,81915763957782),(1430,563017030140936269),(1431,572010485164728352),(1432,7895909078422180773973),(1434,62870636653085369849487502),(1437,572025878662783005),(1438,74354472222288771794862100),(1441,454896551270359060),(1445,292763115857453076),(1446,9224480056518695886995),(1448,1121530463204860057),(1450,382841706011574301),(1451,69825498619933),(1453,122060220833945),(1454,53332488675393),(1456,106115557081140),(1459,69825498677313),(1460,572025878663045185),(1462,117106310848599),(1464,562985690770677785),(1466,69827176357953),(1467,8264843976389180268597),(1468,2109578588423922127133101053329414),(1469,140199679328406),(1475,69823350931488),(1476,16980123808),(1477,562996688168656916),(1478,139102583955577),(1479,136905708282069),(1481,139650863194285),(1482,117657945956485),(1489,118207634522244),(1500,38387490413869084560539692),(1510,105011884302430),(1511,3837215523849770246152),(1512,972865490711134341),(1517,127006345150639),(1522,140202632167596),(1524,126451958226985),(1525,139105000005820),(1534,140204712632477),(1538,1144019871287713966),(1548,5755839061293015670825),(1551,135251876954175),(1552,486445391383175204),(1554,544992186539229222),(1555,69827377684545),(1562,1139534415213011092),(1565,117108257235078),(1570,69827377872958),(1572,138548934615101),(1584,1013431976714764495),(1588,1139540462392541341),(1597,1121517267924459668),(1599,1148557009576493229),(1602,16711868629),(1606,14161526950),(1612,572010485097603104),(1615,292756517445337105),(1618,46731391868947),(1624,9187491979583754051737),(1625,25389360799403214108672004),(1626,69825297129531),(1631,8523595835),(1632,1787975784061992985),(1633,1459226208289464324),(1639,14429642884),(1640,69827176046639),(1642,468430992672219143),(1643,68723839295520),(1645,69826370846779),(1648,12953575596),(1650,405368501919383568),(1654,122604070346814),(1655,122608030015634),(1657,995365343147515936),(1673,3763397025106856566790),(1674,382828510462550021),(1676,4575283464424686755886),(1677,6107619353),(1686,3800484171886811750438),(1688,68725181423645),(1689,468429892825489444),(1695,140204712779948),(1699,15235268758),(1704,1031444175731146949),(1710,76473561164703735578198173),(1716,139103590383803),(1722,136905573965977),(1725,4362461201),(1727,3837386693622905561120),(1728,130307430326404),(1736,563017030878896181),(1749,139104932864153),(1750,9335065929974743072916),(1751,139105000005852),(1752,121504558719036),(1774,53332153073729),(1779,77078245480474284438044850),(1780,16712122597),(1781,17114800357),(1783,106114617499709),(1787,563003285842878496),(1789,1107991623152009366),(1791,9187469459386929922181),(1792,238708374383042582),(1799,140202833731774),(1807,9335065929974743187604),(1808,544758906216522944908151144581),(1809,9076770979996205965462),(1817,47833118089224),(1821,1139547610493419735),(1832,9408852908468806017232),(1841,9187469458837173674137),(1846,1117020816129425449),(1847,436884902144081949),(1849,69825498456124),(1853,8302007697010741919892),(1865,69823350874141),(1875,136904567349401),(1879,127006345150630),(1883,88859885128367218314510342),(1888,563017029805056045),(1889,69824827506713),(1892,1013431976379072665),(1898,563003285574426689),(1909,68723839320093),(1910,563003286044024861),(1914,69824827367449),(1916,69823350931481),(1919,972895727750684807),(1929,572025879535558743),(1943,1013430876934627488),(1948,136904768757975),(1953,1139538264174731440),(1956,69219305180665321144688788),(1958,544996034964398118),(1960,544994935452770340),(1963,83572547723273),(1967,3837386660635610390535),(1968,136905574064281),(1971,75566940623003356736667826),(1974,139104932864213),(1975,47833453633555),(1982,139103322218702),(1990,563017029335531597),(1997,139652338819167),(2002,1139534415213011140),(2004,53332153114649),(2005,67103352950413652806238343),(2007,69826371051545),(2012,53332622811168),(2014,1121515609998917656),(2037,954848886466486293),(2041,47833118089236),(2061,972895727750684808),(2065,69827377856604),(2070,69823350833177),(2077,391859901187923993),(2080,4612122914324849532953),(2094,69827377856572),(2095,572025878662881333),(2098,604183656060523895077528502404),(2106,572024229798355023),(2107,572025876515299353),(2111,3837377684775725506565),(2113,103912372183065),(2121,4612122903329531928601),(2122,1819524072808636460),(2129,554003234286264358),(2137,65289853454952273038524448),(2151,906210194384828244073138995238),(2161,563017030409093165),(2167,123709890871453),(2178,454899300049461268),(2185,801732003204415590),(2188,3726535066004918345748),(2197,563017030409134125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755731 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d34387801d00e5 0x8410380050a66 0x249a00ec02b0006 0x2c6c03c401f8056) (w 0x186c2c7861311da 0x646a8848d0bb6 0x81c0028537003a 0x182400186070042)) (q (w 0x54301893d002a 0x1a2c4898074800b 0x9aa00ac4690502 0xb1c493401d8882) (w 0x19e00280d68043 0x144a34073803e 0x23e112844280f3 0x25e5dc810113e5))) (q (q (w 0x27ca051c02b0041 0xecc1e08a290182 0xba41d983b5147a 0x5ea05bce73151a) (w 0xacc04b40c18e8e 0x17a436487b2818f 0x33606089428197 0xe44d180b903c5)) (q (w 0x2e63518e3a8073 0x34623a812f0569 0x35e39883390eb5 0x1c5c84984031bcd) (w 0x1d1c37587630e22 0x167c06e89550d46 0x38c7de876281c7 0x167c4a186a30a6e)))) (q (q (q (w 0x336066894520be 0x18246a88a8f127d 0x417c4a08947036a 0xcbc227855b052e) (w 0x167c4a18939124a 0x2ea071c58f019a 0x87420680cb1486 0x1a7449040bb8bda)) (q (w 0xcbc2ad8dff1582 0x32e01c8509124a 0x16442d080b711ed 0xe44bc872f0b3a) (w 0x32c44282970b1e 0x38c308858f12ee 0x34b205bc943052e 0x32e68a81691382))) (q (q (w 0x32c18b8d191131 0x8741b783c1076a 0x2552065c691048a 0x25ca078c9530072) (w 0x113c34e8a8f020e 0x684078832f1582 0x68405d88d681e3 0x31ec4a980f108d6)) (q (w 0x196a079c58f01d2 0x36bc3908b0104ca 0x4064e8832e81ef 0x1a7c094410392a6) (w 0x163c3448102820b 0x1a44071894301e6 0x238a079c0b7019a 0x156c08240bb8176))))) (q (q (q (q (w 0x41448d894c820b 0x1ea40d086110176 0x38c4a180b701e2 0x2ee079858f019a) (w 0x254c4a6869d1c75 0x3cc05d85631cc6 0x2ee4a180e30b1e 0x156c63d8dff01a1)) (q (w 0x1d1c14b80d18a12 0x1de430c82c081e3 0x1a746d787610e42 0x3ce078894d15b6) (w 0xa5c07980d112a5 0xb7c4b840d18e8e 0x1094068846b12a6 0x163c07881f081e7))) (q (q (w 0x4142358102820b 0x3342c780bb01e6 0x2ee05b894301c6 0x1cbc34e86b301ed) (w 0x2a3415d893f01e7 0x3de4a2858f0e5e 0x2a3a065c0cb11a9 0x3dc2ce80cb0a3a)) (q (w 0x14540f8894508d6 0x38c4a180b70176 0x70c47f40b7819a 0x253405dcc351022) (w 0x40449c40cb92c6 0x2a3415d80f30196 0x1d644a540cb8e5e 0x1cbc06586a31582)))) (q (q (q (w 0x2dc2c782971282 0xf1477c88da8197 0xcfc77c88dc819b 0x25aa066c3c5019a) (w 0x180c4b940e38cbe 0x156c06680e3067e 0x249463d80e91686 0x1b414f40cd878a)) (q (w 0x123413388bd0646 0x253412286910802 0x235c19f855f0a2e 0x1b606688851296) (w 0x32c4066c4011245 0x398c4a580e38a2e 0x40679c894a81ef 0x3dc03686a301ba))) (q (q (w 0x163c065806d928a 0x3fc0af40cb816e 0x11ec072813711aa 0x71c25a84650012) (w 0x32c431a8f5703f2 0x28a427982670f3a 0x8a405c848d0d72 0x24f419f855f0a2e)) (q (w 0x2e614b872f0a2a 0x2e207bc25b0555 0x2e606580b70b1e 0xa22081c0b71279) (w 0x158c5a887150e2e 0x3fc64f41058d46 0x7e42a288cb11ca 0x13cc1338e510c6a)))))) (q (q (q (q (q (w 0x163c28b8401091a 0x32c05c89450abe 0x40c2c780e30206 0x157c35187628173) (w 0x2e608180b90197 0x1d8425a87791125 0x13cc2e3844f0f3a 0x3442468a8f0d72)) (q (w 0x1094114872f0a2e 0xcfc88c894c81a3 0x23bc46b8feb0196 0x1c2a071c0f11296) (w 0x1de416086e30666 0x171c3ce8761068e 0x145c24686b909e6 0x8a401c872f052e))) (q (q (w 0x10942c789450073 0x2d0c47a40f1927a 0x40e2d683c5067e 0x180c3158c610199) (w 0x40c07840cd8abe 0x24f4065893d0c2a 0x2e405b858f01c6 0x2a3c16f89628197)) (q (w 0x38e227829712ca 0xcbc07187470d41 0x109401c40e39296 0x13cc217863481e3) (w 0x145c200848d0207 0x38c07888a70ac6 0x113c6a8859681e3 0x249419786010bfa)))) (q (q (q (w 0xa5c078895512f2 0x38c17a80e3019a 0x1234453810281c7 0x163c28b84010072) (w 0xe649e8563084a 0x23f42d68dab1289 0x163c49e80cd0072 0x32c071893d05ea)) (q (w 0x250c05b858f0172 0x29240438a6e8073 0x2de1188630810f 0x2e6496859f1269) (w 0x24a201cc03907b5 0xe44a140b98172 0x17f430084148073 0x33643a88d68197))) (q (q (w 0x2b52071c00d1339 0x2462078c2070072 0xb8c02780c90622 0xcec2258ce105c2) (w 0x21a064c4f9046a 0x21e2ac85c30196 0x1d2065c343046d 0x43c03a41038226)) (q (w 0xb6a083c18302fe 0x11ca085c19b0a22 0x11c4877410d8ac2 0x44e07f857a821f) (w 0x250a094c2971281 0x2d9c4bf412f87b6 0x410448d89448273 0x251209ec9471272))))) (q (q (q (q (w 0x2d9c46d41499552 0x417c4a2414b91ca 0x1a742ad8e3b128e 0x5665558944829b) (w 0x156c71d814d12d6 0x4f40a6c69d067e 0x252c2ca8ada827b 0x252c0848149067e)) (q (w 0x52c19f814d027a 0x41044a24109867e 0x374060813d9272 0x2aa435181008293) (w 0x52406e80c1128a 0x2d9c79c88da81bb 0x37635180dd11ca 0x342078c0f1128d))) (q (q (w 0x14543c180bb0b86 0x250449e815901a3 0xe44a180dd052e 0x1b2080c0f1025e) (w 0x1b628a89430b8a 0x251403684a911f9 0x25ac4b980d1048a 0x42414b810112f2)) (q (w 0x4bc01c894301ba 0x2a54476406d81e2 0x157c49f84f9059e 0x3d5c5e788ba81a3) (w 0x24e4122869101a2 0xa5c4a0893d127e 0x251c0ac80dd0212 0xe44a180f100da)))) (q (q (q (w 0x23b2036c8d5025e 0x321416689390226 0xe44a1812f00da 0x250c0978c85027a) (w 0x157c1e3875c81a3 0x1d1c14b80d1127a 0x1b646a894300da 0x24483860d20c9)) (q (w 0x1ccc2fb8b5b1c46 0x158c3a382970a12 0x5c44934009829e 0x26753800881a3) (w 0x11ac068905f0271 0x1d1c5c740dd928e 0x16c40c140098012 0x24d438a89c70626))) (q (q (w 0x24bc0a78dab1ec2 0xa5c4968929067e 0x3c60b885630e8e 0x24078846b02b1) (w 0x264a3810501ba 0x53c4fc87150321 0x1b400485630e8e 0x14d2004c0391286)) (q (w 0x87470040398e22 0x3261a280c880db 0x20b45dc83cf21c5 0x26f206ec7671e26) (w 0x1a4450040f197fa 0x40610e80ed048a 0x27bc078c5d101e1 0x4261a08876820b))))))) (q (q (q (q (q (q (w 0xa041c485850d49 0x3da089c75308d2 0x145408240f78882 0x17c40c58434820b) (w 0x4f60a380748273 0x2aa0a3cc271265 0xb5c0488b35009e 0x13e0ea81cd07fa)) (q (w 0x1dfa048c50b0a5d 0xfc416d40ab8b86 0x774005873d14ba 0x89c243848b09ba) (w 0x47c3708567132e 0x8c403e85868017 0x35e3a480d680fb 0x24ea068c0d111a9))) (q (q (w 0x1d2456241498012 0x3b443d85408297 0x1d24566414d81f6 0x52481d89430d46) (w 0x309c0a44159825e 0x534550415b825e 0x179459785a309d6 0x57e7b6893c829b)) (q (w 0x251c0b5cdeb127d 0x5ee094894282e3 0x174463483f901e5 0x842079c6b31286) (w 0x3d20a0c13b0282 0x3cc47640f58786 0x532079c159127e 0x1a220a0c21d0282)))) (q (q (q (w 0x23b434881010ba2 0x4bc07a817b01e6 0x5044a2814902b2 0x4bc0a4817b02b2) (w 0x3cc0af894281e7 0x1a744e4893c81e7 0x2512080c93f01eb 0x24a2079c0f302b6)) (q (w 0x5244a180450fc2 0x3cc49c414181e6 0x3ce0a0814900b6 0x2a2a0a0c9950919) (w 0x2af451a414d8b8a 0x251a0adce0f0dae 0x168c2d2415f81e6 0x186c4248df702f7))) (q (q (w 0x13a44768105128a 0x55c18d85e700da 0x8740a4812902b2 0x1b64a1815f025e) (w 0x26f463f8d3f0cd9 0x1cbc3b888ef17fa 0x1b44a1815f0292 0x13a40bd861a820b)) (q (w 0x25146fb8849133e 0x184410e806d020a 0x250c094812f02b2 0x534476406d8292) (w 0x1b944a283c50ee2 0x251c49e85651392 0x5640a481010d22 0x1d240798129025e))))) (q (q (q (q (w 0x40ec49c806d1286 0x2354036c12f0292 0x250c39989f881e7 0x40649c806d136e) (w 0x15ac6588f2f1245 0x89c2b5862f0bfe 0x416113890121de 0x4a630d88450c2d)) (q (w 0x250a097c57f121d 0x243a036c06d01a2 0x404004893b0436 0x24f44a1806d02d6) (w 0x24ec080893d025e 0x251a097c06d0012 0x404487806d184e 0x4120a4c0091276))) (q (q (w 0x306449f41058ad6 0x243c03683c505ea 0x2bec004893b0202 0x4bc0a481050ad6) (w 0x1cc004c94301e6 0x35606a897680db 0x3ce47d800111e1 0xe82080c0231255)) (q (w 0xd2c65f840f03b6 0x254a082c767077a 0x134339412f871e 0x9e41c2404d8ce2) (w 0x406080895e8293 0xdaa041c0e30105 0x254041406f80de 0x1ca433040838126)))) (q (q (q (w 0x1204154802908ee 0xa614084690682 0x2564bf800512bd 0x164c25e82f914e5) (w 0x24145968543130e 0x38e3b385ed130a 0x53649b80051255 0x5664ab800512d5)) (q (w 0x12340afc093009d 0x255c0d4819282d7 0x14b4256852e82f7 0x1ba0c2c5090ab2) (w 0x37ea018c3cf0062 0x1be3aa815106b6 0x6263b381b31511 0x1cdc06d8f7d0961))) (q (q (w 0x18ec34b858b0d66 0x13b40ad40db86ba 0x5a20adc8e90d2e 0x255a0c5c163007e) (w 0x81443741018202 0x6460dc8008831f 0x24aa014c029124d 0x64400480290056)) (q (w 0x2ec15189388053 0x2c44a2893d11da 0xa601482c71276 0x24ec0c8c0790011) (w 0x23fa014c029032f 0xac004419ba106 0x20440658f42834f 0x1424346830d0176)))))) (q (q (q (q (q (w 0xf601e80d48177 0xa600480290a6e 0x32e163819b1279 0x814652818b0421) (w 0x32c49c80d581fe 0xa601481a7124e 0x251a065c2051481 0x251400480050052)) (q (w 0x22014c009007a 0x62e163803d803e 0x24ec0cdc90f1271 0x3cc0788960834f) (w 0x2405880010e72 0x3c400180bc81e3 0xf4004806d0316 0x249c011893c807b))) (q (q (w 0x27c00d8b0a8047 0x36424b401b81fe 0x204c3e2885501de 0x6e07f801b1016) (w 0x3fc025854b1849 0x4097409f8012 0x2f608b81010262 0x1b2c13884110109)) (q (w 0xc9481640858d26 0x11b2034c16900d2 0x3660268eb70d92 0x2084417820500d1) (w 0x1c0c33a406984ea 0xd343e9804b19aa 0x202c03488830e12 0x1a613a88290f9e)))) (q (q (q (w 0x1a603488872059 0x2064414885d01b1 0x1a401140d99042 0x30d43d6894c81df) (w 0x3bc074893d163a 0x3092077c0231d26 0x2b8c02581650082 0x14dc13a910501b2)) (q (w 0x10631b80090046 0x21542c08cc30c99 0x3be431b857d06ce 0x8c077804101f6) (w 0x40b2020c029007a 0x441406c404b87ca 0x6fc0348637013e 0x14dc025804101fe))) (q (q (w 0x106014803d0046 0x1040118ef51275 0x21c05d4041807a 0x24f449c804b8ab2) (w 0x10401e8023084a 0x5c01f801a80d3 0x81407f816302d2 0x1a3c01e802300d2)) (q (w 0x5e01480090082 0x6a400dc001034d 0x1a3c00b81170326 0xa401e80090082) (w 0x24e4043893e802f 0xfc4e88fa4807f 0x8c06a893d1272 0x27c48f87d28083))))) (q (q (q (q (w 0x1a6122863720fe 0x6a2043c5d51275 0x1040c981171dea 0x192a04fc0090046) (w 0x308424c87ab0b32 0x9145478f5f123e 0x1a4c0428023013e 0x1a40bd409f8012)) (q (w 0x3fc0df8b4b1052 0x10408b809f0262 0x8c00b8693010a 0x5e0048029007a) (w 0x8e0048079010d 0x1454014c003128d 0x5e00480170046 0x8e2f3837f0731))) (q (q (w 0x38c00bc0171289 0x10603c893a807b 0x1a647e800511e1 0x255201ec03d032d) (w 0x28400b40858006 0x18c067403d807a 0x1642428ce50076 0x20b423c85a3012e)) (q (w 0x81c4c285ed120a 0x5c01e876720ea 0x85201dc0090082 0x173430e403d8b46) (w 0x27dc76040598bc6 0x5c050803a80c7 0x27e2bb893c8077 0xec49e85770011)))) (q (q (q (w 0x335c16280488077 0x3b407d83c5040a 0xec7f980170076 0xec83b80168093) (w 0x2ee00480410077 0xc402140498092 0x1c9c24e805e8063 0x15dc1e28043864e)) (q (w 0x2ec00481310d2a 0x502067c0170092 0x17143f3848d0126 0x23b427c822b0b72) (w 0xf1410c80b11176 0x251c067893f0aee 0x4c40428049002e 0xee004803b0176))) (q (q (w 0xf1400486950085 0x1c9c699805e8087 0x1260048695048a 0xec00b80a11279) (w 0x284a00bc8d50176 0x5400b403b89fa 0x29aa00ac9411276 0x5c0838a5d00f6)) (q (w 0x5c1c9811280bf 0x34c6d84093802a 0x161c1178a3b0f4a 0x98452e893500f6) (w 0x2400082810226 0x11a400b893d0ace 0x44c09e84808163 0x28bc23482810177)))))))) (q (q (q (q (q (q (q (w 0x14dc3ab80930162 0x2400a8017127a 0x5c1f78946802b 0x60a00ac0150127) (w 0x2c600b817f0206 0x60200ac0151281 0x234461d814f0cd6 0xb1c04940cf8aba)) (q (w 0x7da069c667002a 0x5404980d58bca 0x33c49540938cce 0x33c23480ba819f) (w 0xa0400b80d30126 0x199c06a80148177 0x34e2f7892a819f 0x2d7206ac2c707a5))) (q (q (w 0x255449b89610f42 0x2ec33380150006 0x34c06780d98012 0x35406c8667128a) (w 0x2ec333801501b2 0x5c112805e819f 0x3e6c2b68b3101a7 0x1d5c06780931292)) (q (w 0xc33380150c22 0x5403980090176 0x2c200ac0090cce 0x24e00b8587027a) (w 0x249a058c0151281 0x30ec01c40bb89ca 0xe63a787bb0722 0x13438086370d5d)))) (q (q (q (w 0x224440f80390d8e 0x100c19089db1c1e 0x35ec66b84330872 0x1f404988bb03f2) (w 0x5c2b383c5128e 0xd646a3805c8073 0x383c40f88b714ba 0x242026c73d0ace)) (q (w 0x146c0ba862909da 0x28d412a82d90b76 0x251c39e8093009a 0x159c01c868d0266) (w 0x249c05880bb127a 0x25140048015002e 0x23b201cc0090002 0xf540fc804d87be))) (q (q (w 0x251c1a080170212 0x5c01c8261127a 0x24ec0048001128a 0x297202ec86b0073) (w 0xe0c49f817301ee 0xf742c9827901ba 0x89404780930152 0x100c59d8b2d11da)) (q (w 0x17941a087671366 0x98449e80170162 0x251400b803900ba 0xe649d80090002) (w 0x5401c8121128d 0x61c4a7405d8012 0x24a401d83ae80fb 0x1f482f85e50012))))) (q (q (q (q (w 0xee02e8039002a 0xec49e8c27145d 0x17401c80090eae 0x2401580390336) (w 0x4144e1882a8073 0x1d9c2068b8713be 0xe449d403b878a 0x103401d89868073)) (q (w 0xf146c889ab093a 0x47c7a4403b8ece 0xd04226405d8a12 0xe203ec9690466) (w 0x2e4c00e408f80da 0x9fc30582a70d4a 0x29d408d8a69062a 0x7e40bc8a3b0302))) (q (q (w 0x2400a800500be 0xe400b814f0eaa 0x9e4211401d811e 0x144448980e7070e) (w 0x273a048c75506b6 0x7404780170a6e 0x2ddc496401d8072 0x2a674988ec8127)) (q (w 0x2c6004808f013d 0x1d5400a84cd00e9 0x2ee01c8017029e 0x7600e80a90161) (w 0x6040fc80e91679 0x5c0a787552036 0x89c02f40b18072 0x2404781590ac2)))) (q (q (q (w 0x17e01c8537002e 0x1d44aa855d0161 0x5c1a4835b16aa 0xf0c0048039000a) (w 0x232c2b080b68163 0x10cc737821302b2 0xf0c05883870806 0x740a6805f00d2)) (q (w 0x1d5400480050a6e 0x7601c8017029e 0x183c04d8d3100f9 0x55c80d8123087a) (w 0x177c06988f3084a 0x5c00a8009000a 0x14aa02fc01d0072 0x17c52280750716))) (q (q (w 0xe400b8015011e 0x8cc05d901a802b 0x5400e8039002e 0x76039893c802b) (w 0xe400a80170ac2 0x7400440158012 0xe61638928803b 0x23040cf82230c91)) (q (w 0x53c2068093112e 0x1b44968015002e 0x5418b836080bf 0x14036896a80e7) (w 0x273a02fc05f0012 0x14dc00b805f00da 0xf34027808080bf 0x14347118185123a)))))) (q (q (q (q (q (w 0x1742e286e11c3e 0x15840be80150a12 0x1232027c017044e 0x89c2b0862d03fe) (w 0x1c546ae405d802e 0x154c15e82bf0966 0x3eac02a8cef091a 0x174040800d021a)) (q (w 0x172c71081d5039e 0x42c087805c801b 0x5420688971192 0x15840a787551102) (w 0xf141d98017044e 0x220400a83b3001a 0x15840a7817d0eaa 0x5aa006c017044e))) (q (q (w 0x1e6c085847121de 0x22043cc803b1192 0x89c2b0814f0eaa 0x17c0068073002e) (w 0x36bc4614055802a 0x1e0c00a88bd02ba 0x1e640fd84311012 0x13c1138561081a)) (q (w 0x1cc3aa8017029e 0x1542e58015001a 0x1922006c19100be 0x46c02f82270ac2) (w 0x52006c017001a 0xec47d404f8f32 0x15645380731d26 0x360c8800d0151)))) (q (q (q (w 0x15840be80810029 0x249a02ec017029e 0xb1c020400d801a 0x19e033800880bf) (w 0x1724534815f00b9 0x3a4c4768227135a 0x220406d848d09e6 0x53c3aa8067127a)) (q (w 0xd7429b8041002e 0x1a34454863b08ee 0x3400a800917d2 0x3402f89ce801b) (w 0x249c0048537002e 0x3bfc0648080801b 0x8cc2b08bd10306 0x53c0068015003a))) (q (q (w 0x7649d800d802e 0xee1e2841d0075 0x1760048b6d0039 0x2e2e284ef0015) (w 0x12dc2e688e91281 0x2d742498df719ca 0x129c0068ddd041a 0x741638947078a)) (q (w 0x2c3c29f405f802a 0x13c414384d509b2 0x1b44474839f0362 0x24f402f805c80cf) (w 0x54021893e80bf 0x17c004801d000e 0xc8c45d404380ba 0x14c1c684030862))))) (q (q (q (q (w 0x2c38e872b0f2e 0x35442978a5d001e 0x17141f8838108ba 0xf1400a811f0dc2) (w 0x5c021856700ba 0xf14027400b8e7a 0x15447e404f80ba 0xcd445984f908aa)) (q (w 0x74000800b009e 0x5c02185670012 0xf143cc88c28017 0x5c2b386530016) (w 0x10c02e80150012 0x11546138972809f 0x23d4113804f09f2 0x10c2b386530016))) (q (q (w 0x54004801d002e 0xb4c493400b80ba 0x2e476800b002e 0x2c00080a51289) (w 0xb2021c009003a 0x80c30b88c50b9a 0x2643de82ef0bb6 0x1d94493874f0836)) (q (w 0x29840248063128e 0xf442d38a111676 0x54003801700ba 0x10c004801d0016) (w 0x21f442c402d927a 0x16bc01881ad015e 0x542d589ab083a 0x428c4a0403187a2)))) (q (q (q (w 0xbbc3dd82910d8e 0x1abc382876506d2 0x102418e87cf1122 0x3bac0f684050806) (w 0x249c01889470e9e 0xb42b3828500fe 0x54005805d07a2 0x21a005c0170012)) (q (w 0x2c49c402d801a 0x2e004801d000e 0xb628a802d0011 0x119c25b81891521) (w 0x32fc3a98683013a 0x18ec349868d001a 0x1b1c2c185e517d2 0xb44a2801d1e26))) (q (q (w 0x7600a80090016 0x23b445d822300cd 0x249c1e280a5094e 0x2fa400e89470516) (w 0x2c0168945001a 0x22a400b80150012 0x5e00a80090016 0x251403f803b124d)) (q (w 0x2fa40ad8947005a 0x2c0068017127a 0x2c4548009002a 0x24f200bc0150012) (w 0xe943b38f8d1112 0x24e44a384fd0262 0x2c34981a71276 0x2400b8003002a))))))) (q (q (q (q (q (q (w 0x53c5054009801a 0x365c689448017 0x24f400080a30081 0x251428a863f007e) (w 0x35a2006c943001a 0x3200ac00907c6 0x166c09c400d8f92 0x4641bb40178a06)) (q (w 0x24ea00ec00906ae 0x24476893d06f6 0xc62d79022805b 0x235201dc00916f1) (w 0xfe004825910e2 0x243aa89e30015 0x24ec00288d50017 0x163c5bd81d88087))) (q (q (w 0x4941f5825f0766 0x34438875114ba 0x27d2024c00906a6 0x10cc4a3909515ee) (w 0xecc0b08059017e 0x2fa412f802716f6 0x1d4452e81251282 0x37c0bb8871124e)) (q (w 0x2354004800d06a6 0xfe021893d007e 0x184428a89cd0091 0x1f3201fc03f11aa) (w 0x9fc154822f0602 0x3c024c4410087 0xd4c1838549003a 0x13e0048259008e)))) (q (q (q (w 0x68402080210059 0x2e1a010c0090332 0x27c02080271892 0x294004800d0f06) (w 0x3401588ed124e 0x4c05a40218042 0x6ac18d85db1fe6 0x55c28a8ef5128e)) (q (w 0x4ac1a980c50342 0x13c0048027106a 0x6644938021007e 0x294476402d8012) (w 0x3fcc66b848880a7 0x23b402acb71062e 0x9c0068161106a 0xb400f8009009e))) (q (q (w 0x9ea00fc021007e 0x164c01e83b9018e 0x17b45b38b870b46 0x7e00f89428043) (w 0x41d400480270041 0x864b0895b0ece 0x8431f8c2702e1 0xa5c6f5869d1582)) (q (w 0x7c1ed800d003e 0x7c3a480f4801b 0x5dc495400d801a 0xdca00fc00911b2) (w 0x241bb40218012 0xf600484c4805b 0xdc201fc00906e9 0x24095404f8012))))) (q (q (q (q (w 0x176004811080b3 0x4b202fc0090231 0x244fd40638012 0x1b6004852680cf) (w 0x1522039c0090a65 0x241a940758012 0x206004826280fb 0x27a2043c00914a1)) (q (w 0x242a7408f8012 0x26600485508127 0xf8204dc0090aa9 0x242b9409d8012) (w 0x2a60048b608147 0x1632057c0090fb1 0x242d940b18012 0x2de00485b4816b))) (q (q (w 0x18ca05dc0090bb1 0x241ff40bf8012 0x31e0048644818b 0x782064c0090c8d) (w 0x2409a40cf8012 0x35600482fc81a7 0x6206cc0091965 0x2433740198012)) (q (w 0x376004867c81b7 0x1afa071c009088d 0x2436a40e78012 0x3be00486da81db) (w 0x1bca078c0090dd9 0x2437a40f38012 0x3de004873a81eb 0x1d4207dc0090e89)))) (q (q (q (w 0x243b540ff8012 0x40e00487728203 0x652082c00903cd 0x2424d41078012) (w 0x42e00483508213 0x1e22086c009072d 0x243d8410f8012 0x44e00487d68223)) (q (w 0xeea08bc0090fe9 0x2425f41198012 0x47e0048a328237 0x1ffa090c0090ff9) (w 0x2418f41238012 0x4b600483ac8257 0x712097c0090d01 0x2406f41358012))) (q (q (w 0x4e6004883e81bf 0x213209ec00905ed 0x2443841418012 0x56e0048adc82b3) (w 0x50a0aec00902dd 0x2405341438012 0x57e0048832814f 0x1b9a08ac0090229)) (q (w 0x240e541658012 0x476004811c82d7 0x75a0b7c00913c5 0x241f441718012) (w 0x49e004812682e7 0x5da0bac00904b1 0x2414741778012 0x5ee004825682f3)))))) (q (q (q (q (q (w 0xfaa013c009004d 0x24128417d8012 0x606004835e82ff 0x12520c1c0090eed) (w 0x2402341858012 0x5560048154808f 0x137a092c0090249 0x2437f41898012)) (q (w 0x64600483f48317 0x1c3a0cac00908c1 0x2413741978012 0xce00480328333) (w 0x1920cfc0090cc5 0x2413e40658012 0x236004808c834f 0x10fa004c00904a5))) (q (q (w 0x261c62283b90792 0x49c00741a98c82 0x1d1c2af875e824f 0x235408f89428357) (w 0x6be09088e0835b 0x25820d8c08512a1 0x236a0d9c95d0006 0x23920d5c1ab0996)) (q (w 0x24ca0dac8e10006 0x6345c5414d829a 0x13f41f381570f8e 0x1240b241b792ba) (w 0x11c0ba800d11ae 0x1104378416582aa 0x594487893b0eaa 0x1f44a280b704f2)))) (q (q (q (w 0x1bc20dcc04702ea 0x6ee22080b704f2 0x1f40b181370571 0x55407480470766) (w 0x1104580871b004e 0x6e60ba81b9128a 0x1d407f8185001d 0x26ac0da418582ea)) (q (w 0x61402383b3001a 0x2d9c47241bd832e 0x16b40de8deb0356 0x5540cb81850216) (w 0x6d2085c1b902ca 0x1a340d28043030a 0x1d5c0988007127a 0x24ec0238175001a))) (q (q (w 0x238402481848357 0x6ac06b804702ea 0x12601381650216 0x2144a580ad1355) (w 0x1842208394810b 0x5d421c831502d2 0x55407480470766 0x259a024c049004e)) (q (w 0x45400740ad922e 0x42e0aa807d01da 0xd0405482790551 0x3449484410153) (w 0x556024804702ea 0x1f40cc81bb1269 0x596024804702ea 0x1d544a280c91255))))) (q (q (q (q (w 0x1240ba890f02ca 0x2cc475416582aa 0x6640c2810b11a6 0x11c1d98755032e) (w 0x2ce0b281550092 0x234c0b2c02b11c1 0x6ae0d2893682d3 0x5a44998b130006)) (q (w 0x42c0c28155001a 0x24b4059892b0086 0x5d402384410152 0x37ac0d541698092) (w 0x24b40b488d31626 0x61408580a91256 0x11c0ba84410086 0x10e05981550092))) (q (q (w 0x110406b80a9145d 0x1240238175001a 0x33a021c0430166 0x15840c1884701ca) (w 0x1d407f8a5d0316 0x5600a875500fa 0x24f2023c00d1271 0x1e603c8049858e)) (q (w 0x1964bd806512f9 0x136a03cc04900f2 0x22c45f584f90eca 0x2e1c44b83150766) (w 0x1acc013840d14ea 0x2a621280150086 0x16dc26d879b1165 0x20944f5876f076e)))) (q (q (q (w 0x143c44b83150766 0x103453a8b871982 0x2a435980f7008e 0x2514021802703e6) (w 0x34014407980f2 0xa603c806500f2 0x19602381871279 0x1f407f88471d91)) (q (w 0x62c2018ced0eaa 0x1e63aa80750012 0x196212806511aa 0x19443e81611481) (w 0x1960218027008e 0x47421983cb00d1 0x2974004812f0806 0x9c212807501fe))) (q (q (w 0x2a629b80650eaa 0x330466b8b25086d 0x2a40da816115b2 0x340218027008e) (w 0xa64a1802900ca 0xa601487551bd1 0x37c4bc8a0d12f9 0x11e00681b10086)) (q (w 0x24e4014805b1275 0x3bd44a44065801a 0x2ce00189428153 0x3403281b3008e) (w 0x2382014c7c90052 0x10c06f88df141a 0x33e0bb88d680cb 0x35e014800d1252))))))))) (q (q (q (q (q (q (q (w 0x47408380711631 0x24b409785ed030e 0x1d40bb80ff14ba 0x1c646a80d70052) (w 0x5dc00a80791269 0x37bc4d540158052 0xe140a980cd051a 0x4b412081790112)) (q (w 0x34038801511a6 0xa402180df00fa 0xeba00ac93b0eaa 0x5dc49889330d26) (w 0x37c006853700ca 0x19606b80290086 0x340a681770369 0x19400a80650052))) (q (q (w 0x254c03f8084802b 0x3b407180c90766 0xf40a9800f0102 0x4b40b5806f0eaa) (w 0x1d4494894912a2 0x196014807d001a 0x23ac43286c907ed 0x2c647dc858f1982)) (q (w 0x26141038c990d66 0x1d449689350bda 0x37c49880430052 0x24b2038c02b0052) (w 0xa4038802b030e 0x21c43c8ad480e3 0x54c66780bb01da 0x4b43aa8207007a)))) (q (q (q (w 0x1c4499895d12ce 0xa403e800d00ea 0x15da01ec065002a 0x103c66d40658052) (w 0xf4032894280e3 0xa4006806a807b 0x19411c800680cb 0x196014804301be)) (q (w 0x1944a880ad07cd 0xf429b8015001a 0x254404481b680cb 0x14dc0328a2f00fe) (w 0x54014800d007a 0x19624f8068807b 0x7ac2ab86b509e9 0x10c06f828d01aa))) (q (q (w 0xd4040812d070a 0x5e40a9800f017e 0x1f40b5806f0eaa 0x3c076806512fa) (w 0x1bc0bc813702a6 0x6cc0a6875502d6 0x6c400a802900fa 0x21a201ac00d007a)) (q (w 0x4ac05d8173031a 0xc3a7893302f2 0xd4023890f09fa 0x3403a803d0362) (w 0x1f2400a81570052 0x18c0bd802c801b 0x17c097401580e6 0x65c00a8ccf001e))))) (q (q (q (q (w 0xa63aa807300fa 0x2c014801911a5 0x124494892d1256 0xb0201ac00d0f52) (w 0x39c02783ab02fe 0xf60c4800f00ba 0x10e088809b001d 0x11e206850f0195)) (q (w 0x11b4612405d996a 0x193c3ea829110be 0x1b34228863701fa 0x17cc44e886500e2) (w 0x329466080470bf6 0x11e0f98d15205a 0x17e0d081870209 0x17e02f8b5711d5))) (q (q (w 0x145402180b91309 0x23aa032c197125a 0x17c00c806511f2 0x3401a8049125a) (w 0xf6602803c806b 0xd601a89831255 0x3c031817b009d 0x45409340498246)) (q (w 0x250c015803480bf 0x4240bd8ba2806b 0x19c0cb805f0146 0x1ea401a80658e8e) (w 0x21e45b3406b9276 0xd43518ac107b6 0x192035c93b00d6 0x1b7c01a89570f52)))) (q (q (q (w 0x255c3518ac11296 0x1ac4968945006a 0x194060893a80cb 0x1a8c0ad4065806a) (w 0x1be01a874700d7 0x1940bb86a30295 0x1a6a032c06f006a 0x156c3a3807d0066)) (q (w 0x3401a855b01a6 0x1be0a781088067 0x1e42038c7a9023a 0x1d9c2cf80711892) (w 0x6446a846b128a 0x19403389271272 0x3401980350e8e 0x1965b489388067))) (q (q (w 0x24f401a80450065 0x14dc00d40339276 0x26d411d401b928a 0x23c081819f14ba) (w 0x243c00d88e112a2 0x24fa00dc033128a 0x21cc0944035801a 0x1aac59690950346)) (q (w 0x261c2a184070d92 0x1d9c2f2868f0c6e 0x4344a04071806a 0x1f40cf80db14ba) (w 0xa0405a8eae80eb 0x5bc03a88f700fa 0x1794776878300e6 0x17940fe894e80eb)))))) (q (q (q (q (q (w 0x1d42f2802703ee 0x24c2038c07111aa 0x1c4493407583ee 0x179413c8b1680e3) (w 0xe0c07884d280f3 0xb0406d810f074e 0x4940588a5d00f2 0x1f4039816f033e)) (q (w 0x1e40d2895080f3 0x1c4499802711c2 0xea200dc0330036 0x2a449440718002) (w 0x1c6487853700e2 0x9e413f80b70091 0x6c038894280f3 0x164c67240718066))) (q (q (w 0x190c559861d043e 0xcc2f2821d165a 0x3ea449440818ece 0x6c0408926810b) (w 0x281c4a2401b80e2 0x2f341c240718036 0x1f42f280db04f2 0x3bb447640818e92)) (q (w 0x249c2f28081010f 0x206038801b0066 0xca047c06501a1 0x27401f409b9366) (w 0x3741c2805f04f2 0x19c477809b0806 0x8740d2874900fa 0xcc04785e51dda)))) (q (q (q (w 0x204019808f010a 0x251200dc01b00e2 0x24d2038c0330116 0xe2040c9330002) (w 0xe6019890f00e2 0x2cb42c1816101c1 0xcc01385e50ece 0x1a9c1858c8c80e3)) (q (w 0x417401b80fb1cda 0x36c1d9826917b6 0x1f409281590162 0xbe4475813d0b1e) (w 0x261c05385430806 0x179403888d302de 0x1cc01c80330036 0xe401980a1001a))) (q (q (w 0x24cc34a83ae806f 0x1c4042c00d125e 0xcc29b8039006e 0x2c413440378036) (w 0x19c6ba88d48073 0x2e541344071806e 0x28c045c1090162 0x55c03385370f52)) (q (w 0x23e006874900fa 0x9a421983b30131 0x14a406e80f50806 0x23c08d8063026a) (w 0x1c44a2800d043a 0x249c01b801b0066 0xac43f290b280c7 0x34c03e802702b2))))) (q (q (q (q (w 0x2354006856902de 0x1c601b80330bca 0x3ca043c5e5010d 0x1d2404380590116) (w 0x1ea4038815700fa 0x19c00d80330a6e 0x249c0068063006e 0x6c032819a8037)) (q (w 0x6e01b83db0066 0x2e240a181f919e5 0xde019801b128a 0xdc050817702c9) (w 0x1aa019c0330036 0x11401940378e92 0x64c4b8401b8036 0x24f2019c00d12de))) (q (q (w 0x1304237401b8036 0x20d409d85051ede 0x50458a8f7c80c7 0x1ea40c1806f022e) (w 0x1963aa801b00da 0x1ae4a2893b11aa 0x17cc0d4807713e5 0x31144c38cd1098e)) (q (w 0x44ac43e840d14ea 0x9c037c0350ece 0x1944a2406b80d6 0x20c408e8e7a80cb) (w 0x1ea4005814f12a2 0x194077801b0ac2 0x6c035893b035e 0x1962bb801a8017)))) (q (q (q (w 0x3bc499406b8016 0x7c03581af02ee 0x172005c01b0016 0x3d9a00fc205008e) (w 0x54448981010502 0x644071800f0a22 0x1b403e8755032e 0xecc4a28047801a)) (q (w 0x24e202ec00b1df2 0xecc4a288ff003e 0xd4005801b1df2 0x2c14572401f80ba) (w 0x65c14080430272 0x12c0998939004e 0x6c00f8695128a 0x10940058157006a))) (q (q (w 0x814037401f801a 0x24ec032801f0016 0x18418a82ae8017 0x4dc0138167086e) (w 0xa041c284030712 0x3a00fc07d0ea6 0x65c02f8ccf0122 0x12e11580828087)) (q (w 0x6c090800b1285 0x60c01e400b9276 0x5dc0cb87550012 0x1e7c14a80928013) (w 0x31c3b287010766 0x309c5ba8b87128a 0xd400d8131004e 0x402b403d8016))))))) (q (q (q (q (q (q (w 0x249c00d81311272 0x17600588d502ee 0x36b44d081711b01 0x340b785670156) (w 0x24cc29b801b00ae 0x51a02bc8e102ee 0x2c48788e102ee 0x174005805712a2)) (q (w 0x17677a800a80af 0x14dc30880bd1289 0x346c65f809680c3 0x10ac355800b0bf2) (w 0xd43b3863700ee 0x281426140658016 0x17e47d78aed197e 0x1c1c355406b8016))) (q (q (w 0x2c0328ec300d6 0x17e403a4065806a 0x6c032868f00fe 0x18402e80350016) (w 0x15c005801b00ba 0x1ae77a893280bb 0xf202ec05d1285 0xf602e80350d2a)) (q (w 0x18c3e5803b13fd 0x20ac4128d1310be 0x18400d403b906a 0x23aa030c03d0016) (w 0xc2031c8cd02ee 0x223446940318d52 0x189a036c0730112 0xa6a037c6370d56)))) (q (q (q (w 0x1f4c68982471336 0x14140a286ab1052 0x29dc29d85410e0e 0x150c00b806f14e6) (w 0xc42fc8a05197e 0x18c01a800b0d2a 0xf402e801b00da 0x33c042401780c2)) (q (w 0x4c402e8537002e 0x5e01e800b0036 0x5c01a869500c9 0xb200bc05d00c2) (w 0x231a018c00d0072 0x1ac0578235004a 0x174005801b027e 0x24e200bc057002e))) (q (q (w 0x1d2400d8b8f00b6 0x5c1ed800b002e 0x5e0bd837c8017 0x239200dc1990091) (w 0x3d32012c8d9000a 0x9201ac00b219e 0x29741ac40258016 0x5bc00a80b112c2)) (q (w 0x2c03e80730052 0xc00481b28073 0x2c21280250072 0x3c0628b4c8013) (w 0x13440974039826a 0x5446a816f14ba 0xf6005807d00e6 0x6c40018867000d))))) (q (q (q (q (w 0x199c2128009007a 0xe12004c00b001a 0x64403c874f146a 0x2c03e809512c2) (w 0x4bc13f81348093 0x1d3c039807d0712 0x120a02bc00b12fe 0x193c21984390932)) (q (w 0xfc11e83b31ea2 0x4dc0b180e9005a 0x35fc024800100ae 0x9c01986370d1e) (w 0x109401480730012 0x10840a4402980fa 0x251a016c74f00fa 0x1cc01c40338016))) (q (q (w 0x2c9c05a40398e9e 0x9fc1c48385026e 0x1d3c01680db0072 0x5401487830066) (w 0x199c31e842500e6 0x34004802700fa 0x10cc13c8c1e8053 0x1f402383b3016e)) (q (w 0x5b201fc755004e 0x1f2c02788250766 0x335c021801102f6 0xc0c034805f194a) (w 0x3f46bf803f12fe 0x18dc0038961032e 0x6c4001897310ce 0x199c21280090052)))) (q (q (q (w 0x1e006800b004e 0x28d40bf837d0125 0x9fc1c4838500a2 0x1cc00a80db0072) (w 0x26016874f00fa 0xa003c0071285 0x460058979007a 0x297403d80170311)) (q (w 0xa048898eaf11aa 0x46005807d0022 0x18f44bc80090005 0x4400f800d0016) (w 0xdf2008c425000e 0x74010800f00a2 0x25d2007c07d00e6 0x1c008897d011a))) (q (q (w 0x3a003c0370016 0x3abc1c48a3502fe 0x1f400a874f0502 0x24095801a801f) (w 0x6c43a7800f0c7a 0x26005800d0066 0x69c0cc874f09cd 0x145400189330e9e)) (q (w 0xdc00380330012 0x1e01288e08007 0x4ba004c053124d 0x1cc0bb816f01f2) (w 0x30a003c0070e9e 0x36c18488bb0446 0x10e418a83230012 0x4941d98177004e)))))) (q (q (q (q (q (w 0x5bc0398031005e 0x249c001815900fa 0x1c49e8001128a 0x5dc097803102ba) (w 0x1cc0588a35070a 0xcc3a7893902de 0x23544a1800300fa 0x1d5c4db8180800f)) (q (w 0x1152003c033000e 0x260af82271302 0x20dc51a83310329 0x5f401880b1134e) (w 0x1cc002807d02b2 0x18444e6800902de 0x6b400180070066 0x1649c88d5000e))) (q (q (w 0x1e9a003c0a10101 0x55c2f380230c72 0x1f5442f8003106a 0xfec06c400981d6) (w 0x4fc2f38ff30026 0x3e001821d106a 0x340d080050032 0x35fc01a40118006)) (q (w 0x62009c0030d2a 0x340018005027e 0x4c149819c802b 0x58a009c0030d2a) (w 0x23ec3ef80150012 0x64000821d106a 0x3400180050022 0x64052800e8003)))) (q (q (q (w 0x40068003000a 0x640158757000e 0x60068003000a 0x20ac44d88570025) (w 0x63a003cd7f1042 0x335c003803b062e 0xc00281611c66 0x6000893c800f)) (q (w 0x1640188b95025d 0xc03e874300e6 0x14dc08c8945009a 0x1141ed821d0032) (w 0x55c49e80011286 0x340018033000a 0xc34a80068003 0x15400688f5000f))) (q (q (w 0xc0028161106a 0x140d08006800b 0x2514020809f004e 0x24fc4e581131286) (w 0x3401980010c22 0x1454000c9390016 0x140598032800b 0x235400c893c800b)) (q (w 0x14077800d0006 0x14019832b0a6e 0x24ec76a893c800f 0x249c000800707ce) (w 0x2e003893a8013 0x36004811f0009 0x2400287570359 0x2c006831a801f))))) (q (q (w 0x58c074804a8023 0x8ac27c87e7091a 0x2c2009c0030b72 0x18842908be501d2) (w 0x46c03e80670b1e 0x5600080050012 0x9c00a801311cd 0xc00584fd0012)) (q (w 0x2c145c540038002 0xcc008800311da 0x1c1f3800d001e 0x249c000800b09fa) (w 0x402280048003 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h64 h91 h92 h100 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2755731 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3446,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u15 Z781 15),Z1551,Z2413⟩,⟨⟨(R Z190 u100 100),Z3747,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u91 Z971 91),(R u37 Z1875 37),Z2639⟩,⟨⟨Z476,Z4019,Z476,Z476⟩,(R u85 Z1157 85),(R u57 Z2074 57),(R u57 Z2923 57)⟩,⟨(R Z615 u92 92),(R u91 Z1387 91),(R u37 Z2290 37),(R Z3155 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,(R u1 Z45 1),(R u1 Z45 1)⟩,Z803,(R u91 Z1597 91),Z2462⟩,⟨⟨(R u15 Z309 15),Z3824,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1016,(R u37 Z1915 37),Z2688⟩,⟨⟨Z499,Z4047,Z499,Z499⟩,Z1196,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨Z671,(R Z1470 u157 157),Z2342,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3601,(R u1 Z91 1),(R u1 Z91 1)⟩,Z896,Z1646,Z2547⟩,⟨⟨(R Z379 u136 136),Z3909,(R Z379 u136 136),(R Z379 u136 136)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1969 37),Z2797⟩,⟨⟨Z521,(R (R Z4107 u36 36) u100 100),Z521,Z521⟩,(R u120 Z1226 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2982 121)⟩,⟨Z702,Z1511,Z2366,(R Z3262 u128 128)⟩⟩,⟨⟨⟨Z141,Z3661,Z141,Z141⟩,Z928,(R (R Z1760 u97 97) u100 100),Z2591⟩,⟨⟨(R u65 Z443 65),Z3937,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1110 85),Z2009,Z2851⟩,⟨⟨(R (R Z587 u44 44) u140 140),Z4132,(R (R Z587 u44 44) u140 140),(R (R Z587 u44 44) u140 140)⟩,Z1293,Z2256,(R (R Z3103 u92 92) u128 128)⟩,⟨(R u15 Z731 15),Z1532,(R u15 Z2386 15),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3475,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u15 Z785 15),(R u15 Z1561 15),Z2425⟩,⟨⟨Z261,Z3767,Z261,Z261⟩,Z981,(R u101 Z1891 101),Z2645⟩,⟨⟨Z480,Z4025,Z480,Z480⟩,(R u85 Z1167 85),(R u121 Z2093 121),(R u57 Z2927 57)⟩,⟨(R u15 Z621 15),(R (R u91 Z1391 91) u92 92),(R u101 Z2316 101),Z3168⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3524,(R u65 Z64 65),(R u65 Z64 65)⟩,Z817,Z1609,Z2476⟩,⟨⟨Z333,Z3868,Z333,Z333⟩,(R Z1037 u92 92),(R u101 Z1936 101),Z2770⟩,⟨⟨Z503,Z4068,Z503,Z503⟩,Z1213,Z2156,(R u121 Z2943 121)⟩,⟨Z681,(R u85 Z1482 85),Z2346,Z3211⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3610,(R u1 Z102 1),(R u1 Z102 1)⟩,Z901,(R Z1656 u128 128),Z2560⟩,⟨⟨Z403,Z3916,Z403,Z403⟩,(R u21 Z1079 21),(R u37 Z1973 37),Z2823⟩,⟨⟨Z542,Z4114,Z542,Z542⟩,Z1235,Z2205,(R u121 (R u91 Z3029 91) 121)⟩,⟨Z714,Z1515,Z2370,Z3319⟩⟩,⟨⟨⟨Z152,Z3668,Z152,Z152⟩,(R Z932 u81 81),Z1782,Z2600⟩,⟨⟨Z459,Z3944,Z459,Z459⟩,Z1129,(R (R Z2032 u36 36) u56 56),(R u120 Z2889 120)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4139,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2265,(R u57 Z3111 57)⟩,⟨(R u15 Z741 15),Z1538,Z2390,Z3382⟩⟩⟩,⟨⟨⟨⟨Z35,Z3493,Z35,Z35⟩,Z790,(R u15 Z1573 15),Z2435⟩,⟨⟨Z287,Z3810,Z287,Z287⟩,Z990,(R u37 Z1906 37),Z2651⟩,⟨⟨Z488,Z4033,Z488,Z488⟩,(R u85 Z1171 85),(R u121 Z2106 121),(R u121 Z2931 121)⟩,⟨Z650,(R u21 Z1452 21),Z2330,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,(R u65 Z68 65),(R u65 Z68 65)⟩,Z821,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2485 u128 128)⟩,⟨⟨Z359,Z3895,Z359,Z359⟩,(R Z1041 u92 92),(R u101 Z1940 101),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z507,Z4072,Z507,Z507⟩,(R u120 Z1217 120),Z2167,(R u121 Z2974 121)⟩,⟨Z689,Z1496,Z2353,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R u65 Z116 65),(R u65 Z116 65)⟩,Z920,Z1729,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u1 Z411 1),Z3923,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1085 21),(R u101 Z1986 101),(R u120 Z2837 120)⟩,⟨⟨(R u91 Z554 91),Z4121,(R u91 Z554 91),(R u91 Z554 91)⟩,(R (R Z1256 u17 17) u27 27),Z2219,(R u121 Z3039 121)⟩,⟨Z721,Z1519,Z2374,Z3324⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3691,(R Z164 u36 36),(R Z164 u36 36)⟩,Z943,Z1808,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z466,Z3951,Z466,Z466⟩,(R u21 Z1133 21),(R u120 Z2047 120),(R u120 Z2898 120)⟩,⟨⟨Z598,Z4146,Z598,Z598⟩,(R Z1335 u92 92),(R Z2273 u100 100),(R u57 Z3124 57)⟩,⟨(R (R u15 Z746 15) u143 143),Z1542,(R u15 Z2395 15),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3500,(R u1 Z40 1),(R u1 Z40 1)⟩,Z794,(R u91 Z1584 91),(R (R Z2457 u44 44) u176 176)⟩,⟨⟨(R Z296 u69 69),Z3818,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1911 37),(R u120 Z2678 120)⟩,⟨⟨Z495,Z4040,Z495,Z495⟩,Z1188,Z2124,(R u121 Z2935 121)⟩,⟨(R (R Z665 u69 69) u79 79),(R u21 Z1461 21),Z2336,Z3193⟩⟩,⟨⟨⟨Z87,Z3560,Z87,Z87⟩,(R Z825 u79 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z372,Z3903,Z372,Z372⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1959 37),(R u120 Z2793 120)⟩,⟨⟨(R u15 Z513 15),(R (R Z4103 u36 36) u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,(R u120 Z1221 120),Z2188,(R u121 Z2978 121)⟩,⟨(R Z695 u142 142),Z1504,Z2359,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R u65 Z127 65),(R u65 Z127 65)⟩,Z924,Z1755,Z2586⟩,⟨⟨(R u1 Z421 1),Z3930,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1106 85),(R u101 Z1997 101),(R u120 Z2841 120)⟩,⟨⟨Z566,Z4125,Z566,Z566⟩,(R u121 (R u91 Z1274 91) 121),Z2250,(R Z3099 u128 128)⟩,⟨(R u15 Z727 15),Z1525,Z2380,Z3351⟩⟩,⟨⟨⟨Z179,Z3742,Z179,Z179⟩,(R u91 Z967 91),(R (R Z1813 u97 97) u100 100),Z2626⟩,⟨⟨Z472,Z3958,Z472,Z472⟩,(R u21 Z1144 21),(R u120 Z2057 120),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z609,Z4153,Z609,Z609⟩,Z1339,(R u37 Z2281 37),(R u121 Z3138 121)⟩,⟨Z777,Z1546,(R u15 Z2401 15),Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3447,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u15 Z782 15),Z1553,Z2414⟩,⟨⟨(R Z191 u100 100),Z3749,(R Z191 u100 100),(R Z191 u100 100)⟩,Z972,(R u37 Z1879 37),Z2641⟩,⟨⟨Z477,(R (R Z4022 u36 36) u100 100),Z477,Z477⟩,(R u85 Z1158 85),(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨(R Z616 u92 92),(R (R u91 Z1388 91) u92 92),(R Z2299 u173 173),Z3158⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3519,(R Z61 u130 130),(R Z61 u130 130)⟩,Z814,(R Z1603 u79 79),Z2465⟩,⟨⟨(R u15 Z317 15),Z3825,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1018,(R u101 Z1932 101),(R u120 Z2691 120)⟩,⟨⟨Z500,Z4048,Z500,Z500⟩,Z1199,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨Z674,(R u85 Z1475 85),Z2343,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3602,(R u1 Z92 1),(R u1 Z92 1)⟩,Z897,(R Z1653 u92 92),Z2548⟩,⟨⟨Z400,Z3910,Z400,Z400⟩,Z1076,(R u37 Z1970 37),Z2798⟩,⟨⟨(R u15 Z525 15),(R (R Z4111 u36 36) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,(R u120 Z1227 120),Z2197,(R u121 Z3026 121)⟩,⟨Z709,Z1512,Z2367,Z3263⟩⟩,⟨⟨⟨Z146,Z3663,Z146,Z146⟩,Z929,(R (R Z1761 u97 97) u100 100),Z2592⟩,⟨⟨(R u65 Z447 65),Z3938,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1111 85),Z2011,(R Z2858 u117 117)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4133,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,Z1294,Z2259,(R (R Z3104 u92 92) u128 128)⟩,⟨(R u15 Z734 15),Z1533,Z2387,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u15 Z786 15),Z1562,(R Z2430 u79 79)⟩,⟨⟨(R Z272 u5 5),Z3769,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u91 Z982 91),(R u101 Z1895 101),Z2646⟩,⟨⟨Z481,Z4026,Z481,Z481⟩,(R u85 Z1168 85),(R u121 Z2096 121),(R u57 Z2928 57)⟩,⟨(R u15 Z622 15),(R (R u91 Z1392 91) u92 92),(R u101 Z2317 101),Z3178⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3525,(R u65 Z65 65),(R u65 Z65 65)⟩,Z818,Z1614,(R Z2482 u128 128)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3870,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1038,(R u101 Z1937 101),Z2771⟩,⟨⟨Z504,Z4069,Z504,Z504⟩,Z1214,Z2164,(R u121 Z2944 121)⟩,⟨Z683,(R u85 Z1487 85),Z2347,Z3231⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,(R u1 Z103 1),(R u1 Z103 1)⟩,Z903,(R (R Z1657 u92 92) u128 128),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z405,Z3917,Z405,Z405⟩,(R u21 Z1080 21),(R u37 Z1974 37),Z2824⟩,⟨⟨(R u91 Z546 91),Z4115,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u57 Z1242 57),Z2214,(R u121 Z3036 121)⟩,⟨Z718,Z1516,Z2371,Z3321⟩⟩,⟨⟨⟨Z155,Z3670,Z155,Z155⟩,(R Z934 u81 81),Z1785,Z2606⟩,⟨⟨Z460,Z3946,Z460,Z460⟩,(R u21 Z1130 21),(R (R Z2034 u36 36) u56 56),(R u120 Z2892 120)⟩,⟨⟨Z592,Z4140,Z592,Z592⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2268,(R u57 Z3112 57)⟩,⟨(R u15 Z742 15),Z1539,(R u15 Z2391 15),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3495,(R u1 Z37 1),(R u1 Z37 1)⟩,Z791,(R Z1575 u27 27),Z2437⟩,⟨⟨Z288,Z3811,Z288,Z288⟩,Z992,(R u37 Z1907 37),Z2656⟩,⟨⟨Z489,Z4035,Z489,Z489⟩,Z1180,(R Z2112 u97 97),(R u121 Z2932 121)⟩,⟨Z651,(R u21 Z1455 21),Z2332,(R (R Z3183 u58 58) u190 190)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3548,(R u65 Z69 65),(R u65 Z69 65)⟩,Z822,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2486 u128 128)⟩,⟨⟨Z364,Z3896,Z364,Z364⟩,(R u21 Z1044 21),(R u101 Z1941 101),(R u120 Z2790 120)⟩,⟨⟨Z508,Z4076,Z508,Z508⟩,(R u120 Z1218 120),Z2168,(R u121 Z2975 121)⟩,⟨Z690,Z1500,Z2354,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,(R u65 Z117 65),(R u65 Z117 65)⟩,Z921,Z1732,Z2579⟩,⟨⟨(R u1 Z414 1),Z3925,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1102 u150 150),(R u101 Z1987 101),(R u120 Z2838 120)⟩,⟨⟨(R u91 Z558 91),Z4122,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u121 (R u91 Z1265 91) 121),Z2220,(R u121 (R u91 Z3040 91) 121)⟩,⟨Z722,Z1520,Z2375,Z3325⟩⟩,⟨⟨⟨Z172,Z3694,Z172,Z172⟩,Z946,Z1809,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z469,Z3952,Z469,Z469⟩,(R u21 Z1140 21),(R u120 Z2051 120),(R u120 Z2901 120)⟩,⟨⟨Z600,Z4147,Z600,Z600⟩,(R Z1336 u92 92),(R Z2274 u100 100),(R Z3129 u53 53)⟩,⟨(R (R u15 Z747 15) u143 143),Z1543,(R u15 Z2398 15),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3501,(R u1 Z42 1),(R u1 Z42 1)⟩,Z795,(R u91 Z1586 91),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z297 u69 69),Z3820,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1912 37),(R u120 Z2680 120)⟩,⟨⟨Z496,Z4041,Z496,Z496⟩,Z1190,Z2126,(R u121 Z2936 121)⟩,⟨(R (R Z666 u69 69) u79 79),(R u21 Z1462 21),Z2339,Z3204⟩⟩,⟨⟨⟨Z88,Z3561,Z88,Z88⟩,(R Z827 u79 79),Z1634,(R u121 Z2516 121)⟩,⟨⟨(R Z375 u136 136),(R (R Z3906 u36 36) u100 100),(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1060 85),(R u37 Z1960 37),(R u120 Z2794 120)⟩,⟨⟨Z516,(R (R Z4104 u36 36) u100 100),Z516,Z516⟩,Z1222,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2979 121)⟩,⟨(R Z697 u142 142),Z1506,Z2361,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3645,(R u65 Z128 65),(R u65 Z128 65)⟩,Z925,Z1757,Z2588⟩,⟨⟨(R Z429 u137 137),Z3931,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u85 Z1107 85),(R u101 Z1998 101),(R u120 Z2842 120)⟩,⟨⟨Z567,Z4126,Z567,Z567⟩,(R u121 (R u91 Z1277 91) 121),Z2252,(R (R Z3100 u92 92) u128 128)⟩,⟨(R u15 Z728 15),Z1527,Z2382,Z3352⟩⟩,⟨⟨⟨Z181,Z3743,Z181,Z181⟩,Z968,(R (R Z1814 u97 97) u100 100),Z2627⟩,⟨⟨Z473,Z3959,Z473,Z473⟩,(R u21 Z1145 21),(R Z2059 u100 100),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z612 u92 92),Z4165,(R Z612 u92 92),(R Z612 u92 92)⟩,(R Z1340 u92 92),(R u37 Z2284 37),(R u121 Z3143 121)⟩,⟨(R u15 Z778 15),Z1547,(R u15 Z2402 15),Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3449,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u15 Z783 15),(R u15 Z1556 15),Z2416⟩,⟨⟨(R Z192 u100 100),Z3756,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u91 Z979 91),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2642⟩,⟨⟨Z478,Z4023,Z478,Z478⟩,(R u85 Z1159 85),(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨(R Z617 u92 92),(R (R u91 Z1389 91) u92 92),(R u101 Z2304 101),Z3166⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3521,(R u65 Z62 65),(R u65 Z62 65)⟩,Z815,Z1606,Z2468⟩,⟨⟨(R Z323 u5 5),Z3854,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1019,(R u101 Z1933 101),(R Z2697 u100 100)⟩,⟨⟨Z501,Z4049,Z501,Z501⟩,(R Z1205 u56 56),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨Z677,(R u85 Z1478 85),Z2344,Z3209⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3604,(R u1 Z99 1),(R u1 Z99 1)⟩,Z898,(R (R Z1654 u92 92) u128 128),Z2551⟩,⟨⟨Z401,Z3911,Z401,Z401⟩,(R u21 Z1077 21),(R u37 Z1971 37),(R Z2804 u117 117)⟩,⟨⟨(R u15 Z530 15),(R (R Z4112 u36 36) u100 100),(R u15 Z530 15),(R u15 Z530 15)⟩,(R u120 Z1228 120),Z2201,(R u121 Z3027 121)⟩,⟨Z710,Z1513,Z2368,Z3317⟩⟩,⟨⟨⟨Z147,Z3665,Z147,Z147⟩,(R Z930 u81 81),(R (R Z1762 u97 97) u100 100),Z2593⟩,⟨⟨(R u65 Z449 65),Z3939,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1112 85),Z2020,(R u120 Z2886 120)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4134,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,Z1296,Z2261,Z3105⟩,⟨(R u15 Z735 15),Z1536,Z2388,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u15 Z787 15),(R u15 Z1563 15),(R Z2432 u79 79)⟩,⟨⟨Z284,Z3773,Z284,Z284⟩,(R Z985 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2647⟩,⟨⟨Z484,Z4027,Z484,Z484⟩,(R u85 Z1169 85),(R u121 Z2100 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u15 Z634 15),(R u91 Z1393 91),Z2325,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3545,(R u65 Z66 65),(R u65 Z66 65)⟩,Z819,Z1620,Z2483⟩,⟨⟨Z353,Z3871,Z353,Z353⟩,(R Z1039 u92 92),(R u101 Z1938 101),(R (R Z2774 u53 53) u56 56)⟩,⟨⟨Z505,Z4070,Z505,Z505⟩,(R u120 Z1215 120),Z2165,(R u121 Z2945 121)⟩,⟨Z684,(R u85 Z1488 85),Z2348,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z906 u17 17),(R (R Z1658 u92 92) u128 128),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z406,Z3918,Z406,Z406⟩,(R u21 Z1081 21),(R Z1983 u167 167),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z547,Z4116,Z547,Z547⟩,(R u57 Z1245 57),Z2217,(R u121 Z3037 121)⟩,⟨Z719,Z1517,Z2372,Z3322⟩⟩,⟨⟨⟨Z158,Z3689,Z158,Z158⟩,Z936,(R (R Z1787 u33 33) u36 36),Z2610⟩,⟨⟨Z462,(R (R Z3949 u36 36) u100 100),Z462,Z462⟩,(R u21 Z1131 21),(R u120 Z2045 120),(R u120 Z2895 120)⟩,⟨⟨Z595,Z4141,Z595,Z595⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2270 u100 100),(R u57 Z3117 57)⟩,⟨(R u15 Z743 15),Z1540,(R u15 Z2392 15),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3496,(R u1 Z38 1),(R u1 Z38 1)⟩,Z792,(R u91 Z1580 91),Z2439⟩,⟨⟨Z291,Z3816,Z291,Z291⟩,Z995,(R u37 Z1908 37),Z2662⟩,⟨⟨Z491,(R (R Z4038 u36 36) u100 100),Z491,Z491⟩,Z1182,Z2117,(R u121 Z2933 121)⟩,⟨Z654,(R u21 Z1456 21),Z2333,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3553,(R u65 Z70 65),(R u65 Z70 65)⟩,Z823,(R (R Z1630 u64 64) u160 160),(R Z2487 u128 128)⟩,⟨⟨Z369,Z3900,Z369,Z369⟩,(R u21 Z1046 21),Z1957,(R u120 Z2791 120)⟩,⟨⟨Z511,Z4077,Z511,Z511⟩,Z1219,Z2169,(R u121 Z2976 121)⟩,⟨(R Z692 u142 142),Z1501,Z2356,Z3253⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R u65 Z118 65),(R u65 Z118 65)⟩,Z922,(R (R Z1734 u33 33) u36 36),Z2580⟩,⟨⟨(R u1 Z415 1),(R (R Z3928 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1103 85),(R u101 Z1995 101),(R u120 Z2839 120)⟩,⟨⟨(R Z560 u79 79),Z4123,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u121 Z1268 121),Z2221,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z723,Z1521,Z2376,Z3327⟩⟩,⟨⟨⟨Z175,Z3696,Z175,Z175⟩,(R (R Z957 u17 17) u27 27),Z1810,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z470,Z3953,Z470,Z470⟩,(R u21 Z1141 21),Z2052,(R u120 Z2904 120)⟩,⟨⟨Z602,Z4151,Z602,Z602⟩,(R Z1337 u92 92),(R Z2275 u100 100),(R u121 Z3132 121)⟩,⟨(R (R u15 Z748 15) u143 143),Z1544,Z2399,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3505,(R u1 Z43 1),(R u1 Z43 1)⟩,Z796,Z1588,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z298 u69 69),Z3821,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1913 37),(R u120 Z2684 120)⟩,⟨⟨Z497,Z4042,Z497,Z497⟩,Z1193,Z2135,(R u121 Z2937 121)⟩,⟨(R (R Z668 u69 69) u79 79),(R u21 Z1464 21),Z2340,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3598,(R u1 Z89 1),(R u1 Z89 1)⟩,Z883,Z1635,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨(R Z376 u136 136),Z3907,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1062 85),(R u37 Z1961 37),(R u120 Z2795 120)⟩,⟨⟨(R u15 Z517 15),(R (R Z4105 u36 36) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,(R u120 Z1223 120),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2980 121)⟩,⟨Z698,Z1507,Z2362,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R u65 Z129 65),(R u65 Z129 65)⟩,Z926,Z1758,Z2589⟩,⟨⟨(R u65 Z434 65),Z3932,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1108 85),(R u101 Z1999 101),Z2849⟩,⟨⟨Z576,Z4130,Z576,Z576⟩,(R u121 Z1280 121),Z2253,(R (R Z3101 u92 92) u128 128)⟩,⟨(R u15 Z729 15),Z1529,Z2383,Z3353⟩⟩,⟨⟨⟨Z184,Z3745,Z184,Z184⟩,Z969,(R (R Z1815 u97 97) u100 100),Z2630⟩,⟨⟨Z474,Z3960,Z474,Z474⟩,(R Z1154 u151 151),(R u57 Z2067 57),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z613,Z4166,Z613,Z613⟩,(R u91 Z1379 91),(R u37 Z2285 37),(R u121 Z3144 121)⟩,⟨(R u15 Z779 15),Z1548,Z2409,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3471,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u15 Z784 15),Z1557,Z2420⟩,⟨⟨(R Z193 u100 100),Z3765,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u91 Z980 91),(R u101 Z1889 101),Z2644⟩,⟨⟨Z479,Z4024,Z479,Z479⟩,(R u85 Z1166 85),(R Z2086 u33 33),(R u57 Z2926 57)⟩,⟨(R u15 Z619 15),(R (R u91 Z1390 91) u92 92),(R u101 Z2311 101),Z3167⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3522,(R u65 Z63 65),(R u65 Z63 65)⟩,Z816,Z1608,Z2474⟩,⟨⟨Z332,Z3866,Z332,Z332⟩,(R Z1036 u92 92),(R u101 Z1934 101),Z2753⟩,⟨⟨Z502,(R (R Z4067 u36 36) u100 100),Z502,Z502⟩,(R Z1206 u56 56),Z2145,(R u121 Z2942 121)⟩,⟨Z678,(R u85 Z1481 85),Z2345,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3609,(R u1 Z101 1),(R u1 Z101 1)⟩,Z899,(R (R Z1655 u92 92) u128 128),Z2553⟩,⟨⟨Z402,Z3915,Z402,Z402⟩,(R u21 Z1078 21),(R u37 Z1972 37),Z2806⟩,⟨⟨(R u91 Z541 91),(R (R Z4113 u36 36) u100 100),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1229,Z2203,(R u121 Z3028 121)⟩,⟨Z711,Z1514,Z2369,Z3318⟩⟩,⟨⟨⟨Z149,Z3666,Z149,Z149⟩,(R Z931 u81 81),Z1765,Z2594⟩,⟨⟨Z455,Z3943,Z455,Z455⟩,Z1128,Z2026,(R u120 Z2888 120)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4138,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1305,Z2262,(R u57 Z3106 57)⟩,⟨(R u15 Z736 15),Z1537,(R u15 Z2389 15),Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3491,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z789,(R u15 Z1569 15),(R Z2434 u79 79)⟩,⟨⟨Z285,Z3774,Z285,Z285⟩,Z989,Z1905,Z2649⟩,⟨⟨Z486,Z4032,Z486,Z486⟩,(R u85 Z1170 85),(R u121 Z2102 121),(R u121 Z2930 121)⟩,⟨(R Z643 u5 5),(R u21 Z1449 21),Z2329,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,(R u65 Z67 65),(R u65 Z67 65)⟩,Z820,(R (R Z1627 u28 28) u160 160),(R Z2484 u128 128)⟩,⟨⟨Z354,Z3872,Z354,Z354⟩,(R Z1040 u92 92),(R u101 Z1939 101),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z506,Z4071,Z506,Z506⟩,Z1216,Z2166,(R u121 Z2973 121)⟩,⟨Z687,(R u85 Z1490 85),Z2349,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z908 u17 17),Z1712,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u1 Z408 1),Z3922,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1083 21),(R u101 Z1985 101),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R u91 Z548 91),Z4117,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u57 Z1254 57),Z2218,(R u121 (R u91 Z3038 91) 121)⟩,⟨Z720,Z1518,Z2373,Z3323⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3690,(R Z163 u36 36),(R Z163 u36 36)⟩,Z942,(R (R Z1788 u33 33) u36 36),Z2613⟩,⟨⟨Z463,Z3950,Z463,Z463⟩,(R u21 Z1132 21),Z2046,(R u120 Z2897 120)⟩,⟨⟨Z596,Z4145,Z596,Z596⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2271 u100 100),(R u57 Z3118 57)⟩,⟨(R (R u15 Z745 15) u143 143),Z1541,Z2394,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3498,(R u1 Z39 1),(R u1 Z39 1)⟩,Z793,Z1583,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z293,Z3817,Z293,Z293⟩,Z1001,(R u37 Z1910 37),(R u120 Z2674 120)⟩,⟨⟨Z492,Z4039,Z492,Z492⟩,Z1187,Z2122,(R u121 Z2934 121)⟩,⟨Z663,(R u21 Z1458 21),Z2335,Z3192⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3557,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z824 u79 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2490 57)⟩,⟨⟨Z370,Z3901,Z370,Z370⟩,(R u21 Z1050 21),Z1958,(R u120 Z2792 120)⟩,⟨⟨Z512,Z4078,Z512,Z512⟩,Z1220,Z2170,(R u121 Z2977 121)⟩,⟨(R Z694 u142 142),Z1503,Z2358,Z3257⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,Z923,(R (R Z1735 u33 33) u36 36),Z2583⟩,⟨⟨(R u1 Z420 1),Z3929,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1104 85),(R u101 Z1996 101),(R u120 Z2840 120)⟩,⟨⟨Z565,Z4124,Z565,Z565⟩,(R u121 Z1271 121),Z2222,Z3052⟩,⟨(R u15 Z725 15),Z1524,Z2377,Z3328⟩⟩,⟨⟨⟨Z178,Z3697,Z178,Z178⟩,(R (R Z962 u17 17) u27 27),Z1811,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z471,Z3954,Z471,Z471⟩,(R u21 Z1142 21),(R u120 Z2053 120),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z604,Z4152,Z604,Z604⟩,(R Z1338 u92 92),(R u37 Z2278 37),(R u121 Z3137 121)⟩,⟨(R (R u15 Z749 15) u143 143),Z1545,(R u15 Z2400 15),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3506,(R u1 Z44 1),(R u1 Z44 1)⟩,Z797,(R u91 Z1592 91),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u15 Z308 15),Z3823,(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1914 37),(R u120 Z2686 120)⟩,⟨⟨Z498,Z4043,Z498,Z498⟩,Z1194,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨(R (R Z670 u69 69) u79 79),(R u21 Z1467 21),Z2341,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3599,(R u1 Z90 1),(R u1 Z90 1)⟩,Z894,Z1640,Z2541⟩,⟨⟨(R Z377 u136 136),Z3908,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1066 85),(R u37 Z1962 37),Z2796⟩,⟨⟨(R u15 Z519 15),(R (R Z4106 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u120 Z1224 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2981 121)⟩,⟨Z700,Z1510,Z2365,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R u65 Z130 65),(R u65 Z130 65)⟩,Z927,(R (R Z1759 u97 97) u100 100),Z2590⟩,⟨⟨(R u65 Z441 65),Z3933,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1109 85),(R u101 Z2000 101),Z2850⟩,⟨⟨(R (R Z586 u28 28) u140 140),Z4131,(R (R Z586 u28 28) u140 140),(R (R Z586 u28 28) u140 140)⟩,Z1288,Z2255,(R Z3102 u92 92)⟩,⟨(R u15 Z730 15),Z1530,Z2385,Z3357⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3746,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u91 Z970 91),(R u37 Z1873 37),Z2636⟩,⟨⟨Z475,Z4017,Z475,Z475⟩,(R u85 Z1156 85),(R u57 Z2070 57),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z614 u92 92),Z4167,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u91 Z1384 91),(R u37 Z2287 37),(R u121 Z3150 121)⟩,⟨(R u15 Z780 15),Z1550,Z2411,Z3445⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
