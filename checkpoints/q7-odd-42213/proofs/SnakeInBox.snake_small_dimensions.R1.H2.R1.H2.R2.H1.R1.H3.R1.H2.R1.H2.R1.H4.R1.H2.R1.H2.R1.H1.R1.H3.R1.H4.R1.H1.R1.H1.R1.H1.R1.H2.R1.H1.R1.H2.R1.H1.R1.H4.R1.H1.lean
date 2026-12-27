import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2733475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126458199326806) (lf 57349) (lf 57349)) (lf 1026919682631049348) (lf 6241787981) (lf 140204511707326)) (node (lf 1155085) (lf 4228243471) (lf 16711885015) (lf 3391797)) (node (lf 10537312389) (lf 12685107379) (lf 1876069) (lf 3482023)) (node (lf 846764701413228692) (lf 9371810785588751548590) (lf 69826438094895) (lf 14362001443))) (node (node (node (lf 9463472261) (lf 16644866148) (lf 9463472261) (lf 9463472261)) (lf 100617059360903) (lf 14027448519) (lf 3350935)) (node (lf 113809185431687) (lf 35737416572945) (lf 68725718605853) (lf 3547567)) (node (lf 10268893319) (lf 68723839311917) (lf 1612345848116068390) (lf 85771570872336)) (node (lf 1318945) (lf 581699) (lf 16040927441) (lf 138549740404776))) (node (node (lf 10134560903) (lf 1044931881915957412) (lf 15101206735) (lf 3424537)) (node (lf 7674566190327676371080) (lf 12953460905) (lf 15101321435) (lf 3178833)) (node (lf 1261025489527685140) (lf 103915996946589) (lf 136904835916005) (lf 92369177608216)) (node (lf 12953329817) (lf 6912860231) (lf 137454121795762) (lf 117659958689846))) (node (node (lf 2751537157) (lf 11879686309) (lf 118761350267028) (lf 3457321)) (node (lf 29139004497941) (lf 99517749035156) (lf 53332690051153) (lf 3490145)) (node (lf 14698373275) (lf 106115691405495) (lf 1941613) (lf 98966515908636)) (node (lf 55528894308389) (lf 1477237857751449668) (lf 8389369917) (lf 14362001475)))) (node (node (node (node (lf 1204359) (lf 138552827412566) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 14027432133) (lf 70927023841377)) (node (lf 95118293082253) (lf 12819243183) (lf 16711950553) (lf 3424567)) (node (lf 1237015) (lf 16845889723) (lf 130307497435301) (lf 3219847)) (node (lf 10805797007) (lf 96718788228421268288176160) (lf 16040911055) (lf 1925155))) (node (node (node (lf 10000375941) (lf 16644882534) (lf 10000375941) (lf 10000375941)) (lf 819750800968704134) (lf 16040714439) (lf 3547567)) (node (lf 11745222791) (lf 97318524493969) (lf 68725718491165) (lf 3227975)) (node (lf 118207768879239) (lf 106115557187765) (lf 1071984270166999238) (lf 105562780467216)) (node (lf 35736342732817) (lf 1859779) (lf 130857723298000) (lf 12080144436))) (node (node (lf 13355835527) (lf 1044931881915941000) (lf 123709085556881) (lf 3293467)) (node (lf 7674638256168252833928) (lf 12282405043) (lf 140202833862863) (lf 3490135)) (node (lf 119307280507029) (lf 7084401006900703232156) (lf 136904835915945) (lf 10201096216)) (node (lf 15101075617) (lf 56630687883271) (lf 16712007896) (lf 12214689846))) (node (node (lf 2751668233) (lf 11611185293) (lf 188022797295686) (lf 3195179)) (node (lf 10182836931262867980292) (lf 34638307581975) (lf 12986944728738600452128) (lf 3359079)) (node (lf 51129505521685) (lf 12953575607) (lf 15906676941) (lf 123155772080156)) (node (lf 99517413531813) (lf 1477237857751433224) (lf 16980590780) (lf 15301640259)))) (node (node (node (node (lf 1089541) (lf 15033262176) (lf 1089541) (lf 1089541)) (lf 88858040197222780681601030) (lf 1062963875027648652) (lf 3162371)) (node (lf 112711552966797) (lf 12819226767) (lf 1117015867454570648) (lf 3277117)) (node (lf 47830433718279) (lf 1548349) (lf 1062975421309026468) (lf 3539325)) (node (lf 14966595727) (lf 106115557105825) (lf 16040714415) (lf 100066832859176))) (node (node (node (lf 13221666949) (lf 2031851) (lf 13221666949) (lf 13221666949)) (lf 1384489) (lf 16040714383) (lf 3440913)) (node (lf 1187857) (lf 11879702673) (lf 69825498701915) (lf 3490121)) (node (lf 118209782145171) (lf 139100906021045) (lf 1071983720075411622) (lf 125353990062096)) (node (lf 53328528744465) (lf 6778560517) (lf 130857454665904) (lf 126455917625396))) (node (node (lf 7305658333200028598407) (lf 1532079) (lf 1794259) (lf 3522845)) (node (lf 10403094675) (lf 12282388627) (lf 14967070935) (lf 3277149)) (node (lf 972865490711134344) (lf 1564735) (lf 16712016041) (lf 125354526933016)) (node (lf 123708011454609) (lf 127007486173319) (lf 16712007896) (lf 117660629778496))) (node (node (lf 84122371432581) (lf 15906218125) (lf 1540282755446259734) (lf 3326251)) (node (lf 10537312403) (lf 1396149973036613654) (lf 123709958062288) (lf 3539303)) (node (lf 85837127663781805736280076) (lf 17114341567) (lf 15906480301) (lf 138548935098396)) (node (lf 125905424130181) (lf 1794253) (lf 70927023726687) (lf 876611)))) (node (node (node (node (lf 2483134469) (lf 139653010145376) (lf 2483134469) (lf 2483134469)) (lf 127005338443943) (lf 7449747535) (lf 3252619)) (node (lf 1171471) (lf 35737416622121) (lf 14698569883) (lf 3440961)) (node (lf 10256777044238822162438) (lf 35738221977645) (lf 57731273252903) (lf 3473791)) (node (lf 999887088542466190) (lf 869299194305052832) (lf 9372022478413690945710) (lf 123156577386536))) (node (node (node (lf 1543577607) (lf 16913465468) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331929608) (lf 6510223437) (lf 3277077)) (node (lf 82209907429036952849072140) (lf 106114751766673) (lf 69825364451415) (lf 3244363)) (node (lf 118209782145159) (lf 139101174472885) (lf 7047274537) (lf 138548129792016)) (node (lf 10805813393) (lf 15369543813) (lf 2056371) (lf 139650057355316))) (node (node (lf 1677795335) (lf 4094042157) (lf 14161584277) (lf 3309863)) (node (lf 1220629) (lf 103915996995749) (lf 17114587351) (lf 3375457)) (node (lf 12550643867) (lf 69823350956087) (lf 1941739) (lf 138548666662936)) (node (lf 1351717) (lf 1035941177349128326) (lf 17114816731) (lf 15772155968))) (node (node (lf 684626317392527492) (lf 4228259887) (lf 972895731106496662) (lf 3244337)) (node (lf 10537345173) (lf 104465886920854) (lf 1013431976446263456) (lf 3211631)) (node (lf 103914386186381) (lf 12819292335) (lf 9298226494919463764140) (lf 12214255651)) (node (lf 810742502202318980) (lf 1794243) (lf 1720445434923434046) (lf 17046683715))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362173526) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 7315529805) (lf 140204511576254)) (node (lf 42333143965709) (lf 7449600047) (lf 14564384921) (lf 3424565)) (node (lf 12147990677) (lf 12685107355) (lf 13134568226422339960868) (lf 3252619)) (node (lf 846764701413228684) (lf 1581121) (lf 13503516619794991923246) (lf 15033172003))) (node (node (node (lf 10000343173) (lf 138553766936676) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 14966989007) (lf 3449251)) (node (lf 11745239183) (lf 11215841098488869093392) (lf 68725987057741) (lf 3178821)) (node (lf 12282175639) (lf 68723839311901) (lf 13208364209916567142438) (lf 92368640737296)) (node (lf 18143888220177) (lf 1614019) (lf 16040927409) (lf 139649252048936))) (node (node (lf 11208302727) (lf 8560081976655523119240) (lf 123709085573265) (lf 3473689)) (node (lf 7674638247921714299016) (lf 11879653521) (lf 123710025162959) (lf 3359063)) (node (lf 1261021641035644936) (lf 139100905971885) (lf 128108608659625) (lf 98966247473176)) (node (lf 15100813465) (lf 6912925767) (lf 1024101) (lf 123157516910646))) (node (node (lf 22541666230281) (lf 12685025453) (lf 14094467220) (lf 3506473)) (node (lf 29138736029701) (lf 846776247694688404) (lf 70925010329681) (lf 3514795)) (node (lf 981886983818403986) (lf 12953575611) (lf 13429720636300764741676) (lf 100066027552796)) (node (lf 55528088969221) (lf 1477224662940811272) (lf 14020102025498287898684) (lf 14362894422)))) (node (node (node (node (lf 1597575) (lf 139652339056726) (lf 1597575) (lf 1597575)) (lf 56627600613383) (lf 15906513101) (lf 70927023841345)) (node (lf 112710479126669) (lf 12819226791) (lf 15101272217) (lf 3473719)) (node (lf 30238247673875) (lf 12550824091) (lf 1062977070778040516) (lf 3375485)) (node (lf 12819112091) (lf 11806492703664705503264) (lf 16040911023) (lf 2031651))) (node (node (node (lf 11074117765) (lf 138553901154406) (lf 11074117765) (lf 11074117765)) (lf 1035923583082487942) (lf 13893165199) (lf 3383707)) (node (lf 13892706439) (lf 11879702697) (lf 12839492372788972978204) (lf 3375433)) (node (lf 118209782161559) (lf 106115557187741) (lf 1071984270166999206) (lf 9664225296)) (node (lf 53328528777233) (lf 1613893) (lf 130857723297968) (lf 117659824472116))) (node (node (lf 11208417415) (lf 10994736881380318609442) (lf 14027432081) (lf 3375389)) (node (lf 1543675923) (lf 12550840499) (lf 15101321423) (lf 3539287)) (node (lf 720660063086346376) (lf 9298023808194401697964) (lf 16712016101) (lf 13087473688)) (node (lf 88521223381137) (lf 98531217821735768159698950) (lf 2040040) (lf 16644489270))) (node (node (lf 84122371432583) (lf 15906218149) (lf 188022797295638) (lf 3244331)) (node (lf 99516071190675) (lf 170428463505446) (lf 12987084341976450695200) (lf 3424615)) (node (lf 51131384569877) (lf 140200686117047) (lf 15906676909) (lf 125354795368476)) (node (lf 125905692598437) (lf 12175328519692063703106) (lf 139105000063164) (lf 15302418532)))) (node (node (node (node (lf 1409359877) (lf 15772418144) (lf 1409359877) (lf 1409359877)) (lf 88859811084653856798556166) (lf 1695823) (lf 3187075)) (node (lf 774704907479523460) (lf 16040583343) (lf 1794139) (lf 3350935)) (node (lf 47832447000599) (lf 35738222026805) (lf 1062977070777794724) (lf 3359103)) (node (lf 14966546583) (lf 869299194305052832) (lf 140203773452495) (lf 105564391079976))) (node (node (node (lf 13221798021) (lf 16913358972) (lf 13221798021) (lf 13221798021)) (lf 26940786647049) (lf 8781650092566125265038) (lf 3457297)) (node (lf 44533509398537) (lf 106114751766697) (lf 53332690001999) (lf 3539273)) (node (lf 12282159239) (lf 139100906021021) (lf 1908841) (lf 126453501706256)) (node (lf 53330676293657) (lf 11953940561512599404548) (lf 129757943038128) (lf 12080472116))) (node (node (lf 1122313) (lf 128655344124076) (lf 1728659) (lf 3178789)) (node (lf 14161191059) (lf 1482805) (lf 17114587355) (lf 3293533)) (node (lf 1269787) (lf 35738356244535) (lf 1117020816129425576) (lf 126454038577176)) (node (lf 8265006124671490523280) (lf 127008023044231) (lf 17114833147) (lf 123158187999296))) (node (node (lf 92918464454789) (lf 8707709976289488437388) (lf 122610110881991) (lf 3457327)) (node (lf 12147925139) (lf 104465887019174) (lf 1013431976446263456) (lf 3342697)) (node (lf 85837127663781805736230924) (lf 12819325111) (lf 139104127590605) (lf 139648446742556)) (node (lf 99517413499013) (lf 1695939) (lf 70927023595583) (lf 2031683)))) (node (node (node (node (lf 2483200005) (lf 126459138850916) (lf 2483200005) (lf 2483200005)) (lf 100616656707719) (lf 5436465167) (lf 3260675)) (node (lf 1216014783430647814) (lf 35737416622097) (lf 1126021967331868826) (lf 3473729)) (node (lf 10268893331) (lf 35738221977629) (lf 61029808136231) (lf 3506559)) (node (lf 999903581619568790) (lf 106115624206496) (lf 16040960233) (lf 125355600674856))) (node (node (node (lf 2617319431) (lf 17047683198) (lf 2617319431) (lf 2617319431)) (lf 10920940892388331913224) (lf 5436448785) (lf 3277079)) (node (lf 82209907429036952849072136) (lf 12953460909) (lf 69825364418639) (lf 3260747)) (node (lf 1253401) (lf 106115557073053) (lf 7047258153) (lf 139647641436176)) (node (lf 12953329821) (lf 1026932878448541828) (lf 1859795) (lf 105565330604086))) (node (node (lf 13745036271621) (lf 3288702989) (lf 14564237461) (lf 3326247)) (node (lf 15944596496403) (lf 103915996881045) (lf 17114587343) (lf 3408225)) (node (lf 14698127515) (lf 69823350956079) (lf 1958123) (lf 139648178307096)) (node (lf 24741763391493) (lf 1035945575395639430) (lf 17114816699) (lf 16644571200))) (node (node (lf 756688309476966532) (lf 7449485359) (lf 999917878962077846) (lf 3309873)) (node (lf 10268876933) (lf 855784546461073558) (lf 123709555343520) (lf 3285391)) (node (lf 103914654638229) (lf 140200551833775) (lf 1957999) (lf 12885426211)) (node (lf 1026919682631073957) (lf 1053962173398220994) (lf 1720445434923302974) (lf 17047249022))))) (node (node (node (node (node (lf 1106053) (lf 15772336214) (lf 1106053) (lf 1106053)) (lf 56628003282983) (lf 6241755205) (lf 140203706269886)) (node (lf 86321394720901) (lf 91277957943850287122137102) (lf 136904298930391) (lf 3506485)) (node (lf 12147925125) (lf 16845873339) (lf 130307766132901) (lf 3449251)) (node (lf 846763051944411276) (lf 11806208975238779502624) (lf 13503584176538449985582) (lf 15301640227))) (node (node (node (lf 11074084997) (lf 139653278580836) (lf 11074084997) (lf 11074084997)) (lf 127005338427527) (lf 16040730831) (lf 3482023)) (node (lf 13892722831) (lf 11215908654132681342992) (lf 53332555702301) (lf 3227973)) (node (lf 14429659287) (lf 68723570810909) (lf 128108608413863) (lf 98965710602256)) (node (lf 35736342732825) (lf 1630403) (lf 15906709713) (lf 100067638165556))) (node (node (lf 13355786375) (lf 1044928033423917192) (lf 14027448465) (lf 3490073)) (node (lf 7674638256168252850316) (lf 12953460881) (lf 140202833862871) (lf 3424599)) (node (lf 1261025489527685128) (lf 139100905971869) (lf 16712016103) (lf 100065759117336)) (node (lf 12953329809) (lf 5839052807) (lf 1024053) (lf 125356540198966))) (node (node (lf 1677860873) (lf 15906250925) (lf 14497120404) (lf 3522857)) (node (lf 29139004465157) (lf 103366241058964) (lf 53332689952801) (lf 3539297)) (node (lf 1286173) (lf 140200686117051) (lf 13429788191944845393964) (lf 105563585773596)) (node (lf 55528894275589) (lf 1477237857080344584) (lf 16980590828) (lf 15033172035)))) (node (node (node (node (lf 1597587) (lf 125359358771296) (lf 1597587) (lf 1597587)) (lf 56628540203047) (lf 15906480325) (lf 70927023611969)) (node (lf 112711552868493) (lf 11745419407) (lf 16711884953) (lf 3506487)) (node (lf 47830433718291) (lf 16845856923) (lf 1062977070778040484) (lf 3391869)) (node (lf 10805764239) (lf 11806492703664571285536) (lf 17114718415) (lf 16912449571))) (node (node (node (lf 13221601413) (lf 139653412798566) (lf 13221601413) (lf 13221601413)) (lf 1035927981128999046) (lf 16040845519) (lf 3211535)) (node (lf 13892968591) (lf 106114751783057) (lf 1826911) (lf 3424585)) (node (lf 12282159251) (lf 139101174472891) (lf 1044962122311188646) (lf 117657408552976)) (node (lf 53330676293661) (lf 6778626117) (lf 1071986469257216176) (lf 123157382692916))) (node (node (lf 13355901063) (lf 1433773) (lf 15101206673) (lf 3391773)) (node (lf 1812127763) (lf 12148170899) (lf 17114603743) (lf 3359067)) (node (lf 972865490711134356) (lf 9298023808194401632412) (lf 15638241449) (lf 117657945423896)) (node (lf 123705863938193) (lf 127008023109831) (lf 2040024) (lf 138550679928886))) (node (node (lf 92918464454791) (lf 12684992653) (lf 188022327394326) (lf 3260715)) (node (lf 10268876947) (lf 170428463505430) (lf 12987084341976450596896) (lf 3457383)) (node (lf 85835946946058649289785356) (lf 12953575599) (lf 16980484301) (lf 126454307012636)) (node (lf 99517145063557) (lf 1695949) (lf 16980476092) (lf 15435874371)))) (node (node (node (node (lf 4630585349) (lf 16644833376) (lf 4630585349) (lf 4630585349)) (lf 100617059377319) (lf 5436465223) (lf 3195139)) (node (lf 918828891648401540) (lf 8781505959783715618958) (lf 1558297154291458074) (lf 3375425)) (node (lf 47832446984211) (lf 35738222026781) (lf 1892455) (lf 3383707)) (node (lf 12819062927) (lf 106115624304816) (lf 140203773452463) (lf 11274838056))) (node (node (node (lf 7231862348606289805445) (lf 17046683755) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929636) (lf 1712209) (lf 3522833)) (node (lf 82208726765350394861289480) (lf 97318390276241) (lf 69825498701911) (lf 3162443)) (node (lf 14429642887) (lf 106115557138605) (lf 7047274597) (lf 9664552976)) (node (lf 53330676293649) (lf 15369609413) (lf 2056419) (lf 16644472884))) (node (node (lf 13745036271623) (lf 1417261) (lf 14698602707) (lf 3211559)) (node (lf 14161240211) (lf 33538661720085) (lf 140202699579599) (lf 3342685)) (node (lf 1270064576834265106) (lf 69823350956091) (lf 893035) (lf 10201423896)) (node (lf 303139) (lf 1035945575865442498) (lf 16980599003) (lf 125357211287616))) (node (node (lf 92919001325701) (lf 1433647) (lf 999917878962176198) (lf 3178801)) (node (lf 86321931657349) (lf 104465887019158) (lf 123709958062240) (lf 3178861)) (node (lf 88521223397525) (lf 140200551866551) (lf 139104127590573) (lf 11274616867)) (node (lf 125906229502117) (lf 1794255) (lf 69826438225983) (lf 2031811)))) (node (node (node (node (lf 4630683653) (lf 15301697636) (lf 4630683653) (lf 4630683653)) (lf 127005875314855) (lf 6375989319) (lf 3293443)) (node (lf 9731956871) (lf 35737416605737) (lf 68725987057755) (lf 3506497)) (node (lf 100615582834835) (lf 68723839311925) (lf 1612349146718330950) (lf 3539327)) (node (lf 999903581619536014) (lf 106115489988768) (lf 16040960209) (lf 126455112319016))) (node (node (node (lf 2617434119) (lf 139654889193596) (lf 2617434119) (lf 2617434119)) (lf 128104984289445) (lf 6510223377) (lf 3375385)) (node (lf 82209907429036952849055752) (lf 11879686289) (lf 123710025195735) (lf 3293515)) (node (lf 13745439023113) (lf 139101174472877) (lf 1621353597059760168) (lf 85772107743256)) (node (lf 15100813469) (lf 1630279) (lf 1859763) (lf 12214362166))) (node (node (lf 22541666164741) (lf 7315267629) (lf 14497235140) (lf 3375401)) (node (lf 29138736029715) (lf 103366241173668) (lf 9371954918371161194702) (lf 3440993)) (node (lf 120407060603027) (lf 69823216705591) (lf 1925347) (lf 10469269532)) (node (lf 55528357437477) (lf 5436399625) (lf 16846119099) (lf 138551351017536))) (node (node (lf 756688309946753158) (lf 3154436111) (lf 999917328870719638) (lf 3326257)) (node (lf 12147957909) (lf 4228358203) (lf 15504023779) (lf 3309935)) (node (lf 103914386137229) (lf 17114325175) (lf 69826438291535) (lf 548899)) (node (lf 1026915284316102788) (lf 1679437) (lf 14093889002892771967038) (lf 123159664394326))))) (node (node (node (node (node (lf 1597573) (lf 16644751446) (lf 1597573) (lf 1597573)) (lf 30239321546759) (lf 7315497029) (lf 1148555359906676926)) (node (lf 112709673787525) (lf 11879702695) (lf 136903762043033) (lf 3359031)) (node (lf 6641530511650192507012) (lf 12819325083) (lf 128108474179749) (lf 3187075)) (node (lf 846764701413179532) (lf 11806492703664705601568) (lf 17114718439) (lf 15435874339))) (node (node (node (lf 13221568645) (lf 15435915366) (lf 13221568645) (lf 13221568645)) (lf 127005875298439) (lf 14966972615) (lf 3514795)) (node (lf 113811198713999) (lf 106114751783081) (lf 68725987057693) (lf 3342661)) (node (lf 100615582834823) (lf 95509714816837451367415836) (lf 131407143297191) (lf 100065222246416)) (node (lf 53328528777241) (lf 1728707) (lf 15906709681) (lf 105565196386356))) (node (node (lf 11208351879) (lf 1044931881915957384) (lf 15101206733) (lf 3522841)) (node (lf 7674638256168252850312) (lf 7084346957107568115856) (lf 15101321431) (lf 3473751)) (node (lf 1261025489527668744) (lf 139100905906333) (lf 15638257833) (lf 105563317338136)) (node (lf 15100813457) (lf 6912794631) (lf 827445) (lf 126456051843126))) (node (node (lf 2751602697) (lf 12684992677) (lf 1761367) (lf 3162411)) (node (lf 10182728842672787832836) (lf 1499191) (lf 12987084341976450695248) (lf 3539301)) (node (lf 33537051025429) (lf 106115691372719) (lf 16980484325) (lf 117658213859356)) (node (lf 88255274414894044026257412) (lf 1477237857751449608) (lf 139105000063164) (lf 15033983072)))) (node (node (node (node (lf 106662426886276) (lf 126458870415456) (lf 106662426886276) (lf 106662426886276)) (lf 56628540137479) (lf 13758931085) (lf 70926889394241)) (node (lf 112710479093893) (lf 16040452263) (lf 136904298930329) (lf 3522871)) (node (lf 30238247673863) (lf 9224227824150620029082) (lf 1044961022799544484) (lf 3416479)) (node (lf 14966595735) (lf 106115691421857) (lf 17114718383) (lf 98967321215016))) (node (node (node (lf 11074183301) (lf 2031723) (lf 11074183301) (lf 11074183301)) (lf 1035927981531652230) (lf 14966972559) (lf 3293455)) (node (lf 927837190414786694) (lf 12953460911) (lf 53332690034775) (lf 3457353)) (node (lf 14429642899) (lf 103916399665309) (lf 1071984270166769830) (lf 123154966773776)) (node (lf 35736342700049) (lf 5167947781) (lf 130857723101360) (lf 125356405981236))) (node (node (lf 13356032135) (lf 1532077) (lf 1761491) (lf 3440925)) (node (lf 10134659219) (lf 12550856883) (lf 140202699612375) (lf 3178845)) (node (lf 972861642219094152) (lf 9298010295745849426076) (lf 136904835899561) (lf 123155503644696)) (node (lf 123708011454621) (lf 118211393151111) (lf 16712007896) (lf 139650191573046))) (node (node (lf 92919001325703) (lf 15906349229) (lf 1540282755446259734) (lf 3309867)) (node (lf 99516339626131) (lf 170427993604118) (lf 12987084341976316379168) (lf 3506535)) (node (lf 85837127663781805736280084) (lf 140200686117039) (lf 16980484269) (lf 16644276252)) (node (lf 125906229469349) (lf 1679555) (lf 2089087) (lf 15436636262)))) (node (node (node (node (lf 1409392645) (lf 138553498501216) (lf 1409392645) (lf 1409392645)) (lf 96218610196615) (lf 6376005711) (lf 3227907)) (node (lf 918828892453707908) (lf 1450033) (lf 14967070875) (lf 3408193)) (node (lf 47832446984199) (lf 68723839311931) (lf 61029942616135) (lf 3441023)) (node (lf 855771900466610318) (lf 106115624304800) (lf 140203773255855) (lf 117659019165736))) (node (node (node (lf 1105927) (lf 17047576702) (lf 1105927) (lf 1105927)) (lf 10920940888539839889416) (lf 6510223439) (lf 3178773)) (node (lf 82209907356971112272592904) (lf 11879686313) (lf 69825498701903) (lf 3195211)) (node (lf 14429905047) (lf 106115557138589) (lf 57731273498665) (lf 16644177936)) (node (lf 10805813401) (lf 13758931077) (lf 2056403) (lf 138550545711156))) (node (node (lf 22541666164743) (lf 3288703013) (lf 14430134419) (lf 3227943)) (node (lf 7748434236364146507923) (lf 1387141674136010772) (lf 14967038159) (lf 3318163)) (node (lf 10537361555) (lf 35738356211759) (lf 909419) (lf 16644243480)) (node (lf 319523) (lf 963883583311200390) (lf 16980598971) (lf 126456722931776))) (node (node (lf 92919001391241) (lf 3288719399) (lf 999917878962176150) (lf 3211569)) (node (lf 99516339658901) (lf 100617260679318) (lf 123709957996704) (lf 3309933)) (node (lf 86322065875085) (lf 17114325179) (lf 130307497500845) (lf 12080021539)) (node (lf 125906229436549) (lf 1925327) (lf 1720445434923434078) (lf 16913031292)))) (node (node (node (node (lf 4630814725) (lf 15772450916) (lf 4630814725) (lf 4630814725)) (lf 127004935774343) (lf 7449862223) (lf 3326211)) (node (lf 96216999387271) (lf 35737416605713) (lf 53332555816989) (lf 3522881)) (node (lf 118207768879251) (lf 35738221912093) (lf 1612349146718330918) (lf 83572547584016)) (node (lf 999903581216882830) (lf 565315) (lf 16040960177) (lf 16644374568))) (node (node (lf 4764917767) (lf 792726454291169416) (lf 12396644407632502292496) (lf 3408153)) (node (lf 6493974569610265067656) (lf 106114751733905) (lf 140202833862875) (lf 3342667)) (node (lf 10330320810210796666888) (lf 139101174472861) (lf 15638257893) (lf 10200834072)) (node (lf 10805780625) (lf 5839118407) (lf 1728691) (lf 13087719478))) (node (node (lf 1677795333) (lf 7315365933) (lf 14497235092) (lf 3424553)) (node (lf 15944596496389) (lf 103366241173652) (lf 1843297) (lf 3473761)) (node (lf 14698111123) (lf 69823216672815) (lf 2056427) (lf 92369446043676)) (node (lf 29139809902597) (lf 7047094281) (lf 2072701) (lf 139650862661696))) (node (node (lf 756688309946753156) (lf 7449468967) (lf 15101272279) (lf 3375413)) (node (lf 99516339626117) (lf 12819341499) (lf 1053968771944571074) (lf 3342703)) (node (lf 720662262378037388) (lf 17114325167) (lf 69826438291503) (lf 1597475)) (node (lf 1026919682362613892) (lf 5436448837) (lf 140204511707358) (lf 125358687682646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17aa41fc3c308d1 0x1c1436e48418622 0x211627588438c82 0x94a423c2c905e9) (w 0x11ba1b2c36506de 0x51431e862b0d86 0x212e38a86c29093 0x1bb4290484d8d56)) (q (w 0x11bc312c6c70c4a 0x213e1e185390412 0x18f4428c7150d0d 0x1c3242ac2ed10a7) (w 0x174001470d8e1e 0x16f4295485780ae 0x25c05080c290b3 0xc41dd40a187f6))) (q (q (w 0x179422e845f0ace 0x18f242dc4510baa 0x217e235885d9096 0x218e0328861828a) (w 0x1b1431187170bf5 0x21962db845e8c47 0x174c2f248678bca 0x496092847690d3)) (q (w 0x11aa435c7150e25 0x70c0a8486d8c46 0xd8c1b6825282a3 0x1936387864c90df) (w 0x117a438c5d30bd1 0x7243ed487381fa 0x159c4344875902a 0x21e619c887090ef)))) (q (q (q (w 0x1c4c43dc7150db1 0x17a243fc4ed10fb 0x1a0a440c5d30686 0xdc430146838e0a) (w 0x1c04363488389b2 0xdf417a48858dda 0x21ee43d86c2910f 0x1b8c370488988d2)) (q (w 0x13b4445c69d0dc3 0x174c2f3488d8712 0x22461ac85fa911f 0x1a52449c7150d29) (w 0x225e175889590a2 0x94a44cc1b7032d 0x9f4175489b8566 0x3f43da427d8502))) (q (q (w 0x227e2b385ec913b 0x1af2450c5b90bcd 0x92c1f5866f0dae 0x3cc16682de9147) (w 0x229e1608394914b 0x19c2454c3390bd1 0x117a338c24b0c42 0x86c17c48ab889e)) (q (w 0xd142f448ad86d2 0x22c62eb8252915f 0x94a092c4d90249 0x1c3c34048b384c2) (w 0x1fd63fa800e916b 0xb7a45bc56d0bd9 0x85417c48b9868a 0xdd61ba82529177))))) (q (q (q (q (w 0x13d2389c8930e25 0x1c5437448938386 0x22fe2b385a8917b 0x13e2337c66f0495) (w 0x16ca460c1c3099a 0x11aa461c56f056e 0x1b64462c62b0d86 0x22e616488b8918f)) (q (w 0x1d4244ac895070d 0xd6417548c98b86 0x233634a83869197 0x22561ac889505d5) (w 0x233e32f87050d31 0x109c468c49709b9 0x1702469c19d032e 0x171c3a848d58bba))) (q (q (w 0x189c364846891af 0xd6425a82eb0d1a 0x1b1638286c48c4f 0x1b0e31586c308d1) (w 0x1b74356c7050d59 0x13b446dc3e711b3 0x237e2e985fe91bb 0xbac38b87050d11)) (q (w 0xa1c2d846898bf6 0x238e033871e91c3 0x94a472c7030c2d 0x1c1432f48e78686) (w 0xcc619888e68cbf 0xfac00188e50d71 0x239e16482e091cb 0x11a2292c5250b95)))) (q (q (q (w 0x56c24d48e9896a 0x23b61ac838a91d7 0xcce199834704a5 0x187a477c87d0bf5) (w 0x99c129461f8c42 0x211c17082df06e6 0xb3c2e046218592 0x1b2637186c891e3)) (q (w 0xb3c12948f38d1a 0x23de07f88b891eb 0xe5a47cc3590d11 0x222c1c348fb86c2) (w 0x13aa47fc4eb11fb 0x15a428548899112 0x16c413285a89203 0x241643d84ea9207))) (q (q (w 0x15e2483c4810b91 0x94a484c5a91206 0x23cc177490b8bb6 0x243e089846f121b) (w 0x1ac2488c4210b61 0xf9c33186b18dc6 0x18a432349138472 0xe6c19d886e8c8f)) (q (w 0xa48ac1bb073a 0x51a48bc6190c2e 0x102c2bc4845908a 0xf922bcc5ab0b62) (w 0x5640cd49198a76 0x247603181449237 0x246246ac45511a9 0xb2416e491980d2)))))) (q (q (q (q (q (w 0x19963148664923f 0xbac314c6290d1d 0x248610c82528d1f 0x13ba491c1f5123d) (w 0x19ac125492591b2 0x249e03483e48cd7 0x94a35cc6b907d5 0xcbc12949298652)) (q (w 0x134c475492b8682 0x159c286492d8bb2 0x1a04387863e925f 0x1c3e01782de8d03) (w 0x1aba498c26705bd 0x24ce32186af8e02 0x13ba49ac6990715 0x24e60a389379086))) (q (q (w 0x1d9249dc5750a19 0x51249ec1b3034e 0x1844001485390a6 0x243423646118c26) (w 0x198638086608c27 0x2174236493f8c86 0x250e0d384ea9283 0x512485c55f1215)) (q (w 0x215c0018945821e 0xe4a30bc6190c2e 0x1c143204393838a 0x502320c6990c33) (w 0x2414474485781b2 0x174c3004905896a 0x252602f8146928f 0x13aa4a5c4811155)))) (q (q (q (w 0xee4287494d8db2 0x254628485ac929f 0x254e1c686410289 0x51a4aac0690289) (w 0x14ec11b495781c6 0x1a1c177495983c2 0x55c0c0462b8c56 0x257604480c492b7)) (q (w 0x21ee237887b09d9 0x3124afc9330289 0xee42324961857a 0x259606c846292c7) (w 0x35a4b3c06912b1 0x25ae078896982ae 0x13ba4b6c3770c0d 0x12342e7496f9116))) (q (q (w 0x25ce38a865c92e3 0x56c0c046878d0e 0x25de227847692eb 0xc2e186830b0b81) (w 0x25b2186c3030695 0xa34057434b8bb6 0x25b6150838c815f 0xd32494c3351251)) (q (w 0x12242e4497984ce 0x25f6227846092f7 0x25fe19181a50719 0x8e24c0c93f028d) (w 0xab4494498380d2 0x172a4c2c39b072e 0x12142e649878a96 0x16e413082dc9313))))) (q (q (q (q (w 0xe6a4c5c2650bce 0x28c063498d855e 0x1c163828716931f 0x172a4c8c4890b99) (w 0x13f429649938a8a 0x130c23a49958a82 0xb24387891e932f 0x115425e84748e1f)) (q (w 0x266e09887f49333 0x2676195833b04a5 0x94a4cfc4cd0c05 0xaec1ce49a18576) (w 0xb2c0fe82dc9347 0xbc3fa49a5849e 0xb2416f891f019e 0x26a61348186934f))) (q (q (w 0x26ae2be857f1145 0x26724d6c03303f9 0x26be1cd839d06ce 0xabc129899d11f5) (w 0x24a247dc9af0576 0xcd44d149af855e 0x1bae38286ea9347 0xe5c1ce82bb10dd)) (q (w 0x1bb638086ec8e0b 0x1ba227cc44109f1 0xef429846e992e6 0x80c08482f692e7) (w 0x26ce2a085ce9363 0xb8416f82ff12f1 0x21bc143839a92f3 0x21ba4dac3351252)))) (q (q (q (w 0x26de1cb839d0572 0xab44dcc0a30529 0xcd449489b510de 0x16e416f49b5936e) (w 0xd841b389a09377 0xbca4d0c397073a 0xd8412949bd8446 0x27060ac830e937f)) (q (w 0x6024bbc47f12ed 0xa2445949c382b2 0x27161b2898c9167 0xb824e3c5870bfd) (w 0x187c00149c98b7a 0x272e03383e88c3f 0xe741cd83671251 0x148e1e18522939b))) (q (q (w 0xdd24e7c0a30339 0x9441a6437586f6 0x274e0fb82e093a3 0xdec300828f05e5) (w 0xa2c17b49d58ba6 0xb824ebc2c9108e 0x1a8434f49319262 0x27661ba88468d3f)) (q (w 0x14824edc02b030d 0x275c31049dd8786 0x277e15087368c43 0xcc24f0c36b108d) (w 0x18024f1c2c913aa 0x11c05f49e59216 0x34c2e049e78086 0x724437839a81a7))))))) (q (q (q (q (q (q (w 0x27ae02582f293d3 0xcb412983671319 0xcb4129498d867a 0x9441a749ed867a) (w 0x13f4294434f849a 0x27c61b482f893df 0x1814301858f1215 0x20ac191876c93e7)) (q (w 0x159c4d682e093eb 0x119443385bf0ade 0x26b607e848b10e6 0x26be4e689af1341) (w 0x17944e6c5b50a21 0x94c1bb860293ef 0x9a40fe49f99216 0x11c05749fb8056))) (q (q (w 0x156e2ad8598815f 0xf621eac3a507a9 0xea427f43d9874a 0xf5e1d283d68753) (w 0xf6a1ddc3a30775 0x15542b243db874a 0x158e2aa856289ff 0x84a108c1d70421)) (q (w 0xe7c1d9421383ae 0xf2e1d083ca8767 0x160a2b2c5570b09 0x7540f345838aae) (w 0x161609988ac83cf 0x262a2ccc53513b9 0x7144db48ad8686 0x216e1fc885a9317)))) (q (q (q (w 0x26aa4dbc60b1129 0x7144da49ab8aae 0x28600580a0936b 0xa30ec61d0005) (w 0x186c00146158c2a 0x186e333824a8007 0x92a333c6690495 0x19cc142424b8cda)) (q (w 0x19a635a83ea850b 0xfaa336c6b707d5 0x1af41f546738d76 0xfae35f83ea8d6b) (w 0x125638a86cd0929 0xa12319c7010c65 0x1b8c32242858e02 0x194635086508c8b))) (q (q (w 0x186a31ac6a10c69 0x1c1c334461b8e0e 0x185638486148cd3 0x19b2333c7090ccd) (w 0x1c0c32b466d8e12 0x1a8638186a48caf 0xa352c7030d51 0x1bec12540038df6)) (q (w 0x19ce37d86728497 0x1922317c6d70c5d 0x1b5c36946498dae 0x187636b861c8d53) (w 0x196a35ac6d70d69 0x1a4c33e465b8d26 0xfce1f9800e8cfb 0x3a1d3c3a7001d))))) (q (q (q (q (w 0x1dfc00743a38746 0xe961d2800e8d27 0x3a1f7c3ef001d 0x1fac00743f987f2) (w 0x1aee3fb800e8d6f 0x3a35ec7fb001d 0x1efc00746bf8fc6 0x1b4e3f7800e8d9b)) (q (w 0x3a36bc74b001d 0x341fd400f8fce 0x1e00383fa801b 0x216a005c00b07f5) (w 0x1405043fb87e2 0x2c00687f48143 0xe8a371c831000e 0x1fd237dc127023a))) (q (q (w 0x14b208ec127023a 0x18a41764701843a 0xadc1a447038e3a 0x17b42f285b30bae) (w 0x16a2383c54d0ace 0xb7a384c569088e 0x16e42ed8931069a 0x1d2e1e187b08e2b)) (q (w 0xb243bfc1ed05c1 0x1f8e22084f08f7f 0x119443984530745 0xab415c89be8fcf) (w 0xe6a3f5c39d072e 0x15ec2fc47ef86ce 0x1fee188838c8fef 0xb2c42dc02f05b9)))) (q (q (q (w 0x24941f449a5934a 0x26fe256847c924b 0x17b42f482651161 0x22c624085cc84cb) (w 0x7f24eec5d30c05 0xb7416f802f04d6 0x27f62f685e90b72 0x269616589a505bd)) (q (w 0x27fe15c82ad04a5 0x17ea500c10b122d 0x37c0a34a038962 0x281e104851e940b) (w 0x8e2504c2cb1381 0x8d2174c14505d2 0x23aa505c1d703aa 0x28362ea84d108aa))) (q (q (w 0x35e22b812f01ad 0x283e0778157059a 0xba6332864705d1 0x18ea508c1c50e61) (w 0xf408cc1190006 0x269e09c89a68c77 0x187a509c10f0c3d 0x13aa50ac05d00ae)) (q (w 0x42c1764a1790fa 0x78c103861f1433 0x286450a823b0472 0x4dc1b482f4840f) (w 0x13aa50ac7cb0592 0xdc43e74a1b8962 0x133c3714a1d86d2 0x3640ec82e2943f)))))) (q (q (q (q (q (w 0x288e2eb85e89443 0x92e193824b0d21 0x286a001c0030c71 0x9840fe4327893e) (w 0x1a4620780968c73 0x8e406d80df0c75 0x19943238147028a 0xb8c01983ba8c77)) (q (w 0x17b423185b9081a 0x286e22781030bd2 0x289608580db0281 0xfaa513c2090a41) (w 0x19941034a29840e 0x40c22f4a2b8c52 0x28be082845e945b 0x28c626b84d10dc5))) (q (q (w 0x17da519c0db0c39 0x2c35e47198e32 0xe6251ac837000e 0x22405f4a3786e2) (w 0x43c5004a39813a 0x51406f8a129403 0x2592509c147144a 0x1a41f481470756)) (q (w 0x21ac2fd4965889e 0x103c01683ba944b 0x103e081818708c6 0x28ee09781350fe9) (w 0x17e24cdc1391335 0x17f251ec27904f6 0x51a51fc27904f6 0xf411b4a4181b2)))) (q (q (q (w 0x19943238057028a 0x15bc43783989487 0x291e30d8674948b 0x1b023fbc7f70b5d) (w 0xb2416f46c18cd2 0x26e61bc89b89493 0x27ca525c37d13b9 0x29361b58395066a)) (q (w 0xbc233ec67d07d5 0x8da527c27904ee 0x3a2528c1d703aa 0x76417240038006) (w 0x107420f851c81d3 0x514065861e883b 0x8ce11981e3028e 0x19e220fc3391491))) (q (q (w 0x161c2d84679922e 0x2956034823694a7 0x247a52bc4370d71 0x36c2554a598672) (w 0x1ae433989170da2 0x291652285ec94b7 0x17da52ec5b90bd1 0x161c3024a5f8aae)) (q (w 0x298e227846294c3 0x17da532c06907cd 0x299e25b84ed0832 0xa534c355070d) (w 0xcc1d140038196 0x29b6034814694d7 0x103a537c43d07d1 0x29c622783450372))))) (q (q (q (q (w 0x15c5218a21028d 0x15c4a24a218c8e 0x6e00d8236928b 0x1c006800b0d6d) (w 0x29ce1d58a629487 0x29d60f1805d0475 0x5140a3803d0005 0x8ea505ca0b0472)) (q (w 0x3a253bc147127e 0x3a60a3823b01b2 0x29e6227810308c5 0x3a253dc13705f5) (w 0x94a074c6470cca 0x111406249a5934a 0xf342194a7d814a 0x135c05284450b12))) (q (q (w 0x27cc15d839894ff 0x158a540c3710376 0x160a541c6b50dee 0xc9c1f54a858dfe) (w 0x2a1e06580030c3e 0x29a2544c58f0661 0xa743374a69862e 0x88c2954a8b8532)) (q (w 0xaec4f94a8d8b16 0xe521b5c36b149a 0xda41ca4a4d86ce 0x13b446c83e8951f) (w 0x2896512869491b3 0x2a461c588cf0471 0x191c332863b1415 0x13bc49286e50762)))) (q (q (q (w 0x285c448463b80d2 0x2a4e2da86069417 0x224254ac3230edd 0x170c4104a9790fa) (w 0x2a6e079845e9533 0x174c44083750c05 0x2a7e34f8386953b 0x228c3598355062a)) (q (w 0x1dbc1de84a507ce 0x1e2c2278a7108fa 0x1cdc30687f3105e 0x1f6c1508299053a) (w 0x2a8603488210a76 0x3a634f87fb01d1 0xef43fdc44f08f9 0x2a8407486b307ce))) (q (q (w 0x1a4410853b09c2 0x12dc3ed860d095a 0x236c2774aa18962 0xf9406c8a7291b7) (w 0x1a6430c86ad028e 0x29c43b78315070e 0x236c21c88a306aa 0x1e2c227847d077a)) (q (w 0x208429d87f3105e 0xa7414c860d00d2 0x19ba551c2a10e6e 0xe341aa835b063e) (w 0xf45434aa58716 0x197c0a281470472 0x1dbc55286990c32 0x1ad41f28a710762)))))))) (q (q (q (q (q (q (q (w 0x10e435986e50e6e 0x18ec07483bd087a 0x2a842278aa308fa 0x183425b84b1026e) (w 0xb4c2568a9d1076 0x1fcc418882f0f16 0x14ec54c88390fb6 0x201c3e580691042)) (q (w 0x251c54488708c77 0x20c4543c88106ea 0x28941c34a899072 0x12ac54ec315144b) (w 0x19a445186cf06aa 0x2a8e10182369543 0x127c538ca710edd 0x100421b8aa1154f))) (q (q (w 0x191c5208a629553 0x13b446c86e50756 0x20bc3c58aa911b3 0x208429d88390fe6) (w 0xa6414e82a10e6e 0x1a4544883b0c1a 0xf452d4a418fb6 0x5140a38a750472)) (q (w 0x2a9434c86190cbe 0x19a435a86cf0956 0x2a9c334c0690a76 0x20e43f9882f0f16) (w 0x10dc39b860d1042 0x1b942768401087a 0x208429d8a4101d2 0x2a2441d860d00d2)))) (q (q (q (w 0xfc08c46cf8fb6 0x14ec49288db0762 0x191c0a281470196 0x290603484eb0dca) (w 0x296e45183550bf5 0x27ec0c281530929 0x20a20c2c34505c6 0xfc19882230a42)) (q (w 0xbec08c82031442 0x1fcc418878b06a2 0x4243e582c90a76 0x191c0a281470196) (w 0x59c24a40cb80d2 0x1a7c06f80cb070e 0x1a43238147117a 0x32c0c2876e8197))) (q (q (w 0x290421b843914b6 0x51c14c829d01b2 0x1b6432380e910d6 0x183436784eb0dca) (w 0xb2431d8a891076 0x20bc3c582310f96 0x20e43ed88070fe6 0x1a4410853b1532)) (q (w 0x59e19889a48197 0x1b8c0c2c56d0bc9 0x163c46f84cf09aa 0x20c42e9888102ce) (w 0x1a641c344959072 0x18ee50983150c32 0x29c425283eb1146 0xa8414c829d0e6e))))) (q (q (q (q (w 0x1f6c3f9882f0f16 0x101433446cf80d2 0x1b3c07486b307d2 0x1fcc417878b09c2) (w 0x1a4410853b1072 0x12dc3ed83590c1a 0x286430b46698962 0xeb431486470d72)) (q (w 0x13bc49286e50762 0x29c230bc0690a76 0xa7439b88a30c76 0x1a43c582a10532) (w 0x18ee3f9882f07d6 0x1a64428865f040d 0xfac31d838b0d2a 0x12c433486170872))) (q (q (w 0x1fcc417878b096e 0x1834410853b1072 0x2a8231dc7db06b2 0x1cdc553829d0532) (w 0x1fcc417878b0542 0x125441d860d1072 0x197c51446698462 0x1a5434c8a0310a2)) (q (w 0x19a4074838b0e3a 0x1e2c46c8401086e 0x208429d87f3105e 0x1f6c1ac860d00d2) (w 0x8c424a883b0c76 0x19a6435889081d3 0x183431d80e91415 0x8c406584951076)))) (q (q (q (w 0x32e54c87db100e 0x17f2074c641028d 0x1c4c2fe449590d6 0x175c2f5463b8716) (w 0x1c4e42882ec8d9f 0x8e24d2c36513e5 0x1abc1f44a0b8dd2 0xd944f24a218c86)) (q (w 0x20e24f2c2bb055e 0x32c41d8a9910f2 0x29061d883e49453 0x43c23e8917077a) (w 0x1b92538c1090216 0x14ec277861705d2 0x40c5244a7580d2 0x29c41774a89866e))) (q (q (w 0x18f432188510d5e 0x129435c83eb1426 0xa540dd82030ede 0xabc05685910732) (w 0x175443782530dc6 0x15b42b785b70bae 0x20bc3c585ed0bd2 0x1a429d87f31062)) (q (w 0x1a944a283ca94e3 0x1ae432388bd140e 0xeb437286d90bea 0x236c49284ef0c2e) (w 0x12c425b80690a76 0x1b8c2ea85e88797 0x22f45038829079a 0xf9c1f586ab07fa)))))) (q (q (q (q (q (w 0x11f43b783bd1426 0x20bc3c5844f1436 0x1a4410853b0fe6 0xec41d688e48c2f) (w 0x185c32186af07d2 0x1e2c084810b021e 0x208429d87f3105e 0x21540a2461780d2)) (q (w 0x17cc2f886170d4b 0x1fcc417878b0796 0x12c450a8a7100d2 0xce42568a29096e) (w 0x201c0658a991072 0x15bc2f643cb9042 0x284e0e28a4491cb 0xa5c1e5843d0e6e))) (q (q (w 0x2a6441c83391062 0xeb41f543cb8196 0x1984357820707d2 0x51431e864310a2) (w 0x29d42f985f10c2e 0x14ec3f9882f0f16 0x12dc25680691042 0x1c743fb42078962)) (q (w 0xd444378a2b0ade 0xfac16281c50732 0x138c21e84390e6e 0x29c41e58207086a) (w 0x12b425b84b1142a 0x1fcc418882f0f16 0x28a4410853b100e 0x32c54c88390672)))) (q (q (q (w 0x80c4d382f6840f 0x51c3218661046e 0x107c52c80d903b2 0x1dba1e5c3390592) (w 0x29c41cc849f0376 0x1b8c2098a3110de 0x94c15785d50ada 0x17a42eb85ed0ade)) (q (w 0x8da30bc8071062 0x1ab44b247f78412 0x13a437286dd0c8e 0xb1450949658a76) (w 0x185c4b2843d0e6e 0xce410383cb0f96 0x14ec0348a991072 0x32c40388211062))) (q (q (w 0x81e2e188388197 0x1b8a1e5c85305e1 0xb141c946178baa 0x25962bd85f690a7) (w 0x103a4d3c5890dc5 0x1dbc3ed8337089e 0x32c0d081a70366 0x285c2fd40cb900e)) (q (w 0x237c14989f89427 0x32a50ac88113ba 0x1c3c0fe4a179162 0x24fc11b4a1b923e) (w 0x29162b785e69453 0x29aa538c2530662 0x1c1dd4a758016 0x2a961ac82ec9543))))) (q (q (q (q (w 0x1ad2553c37f13e5 0x8da554c4b70962 0x199451589450466 0x12c435c42338c8e) (w 0x28043448a2b896e 0xf2c30683b1075a 0x1a3c3594aab86b2 0xd6429d843907d2)) (q (w 0x97c44a4aad9556 0x78c373850309fe 0xfac37b8a010466 0x12c45568aa91456) (w 0xf2c306853b096e 0xd643448aab06b2 0x3451a42338c1a 0xf34297425f906e))) (q (q (w 0x28a40a244ff8b12 0x125624a86d88a07 0x8ca373c48108b9 0x1c742fe42338b86) (w 0x28a644584ea906f 0x14dc1048a0b0a41 0x8e449f81449417 0x2aae2148606946b)) (q (w 0x26d44c282931251 0x13aa4c2c1c51316 0xabc12949b5894e 0x210c2764aad8576) (w 0xf4c23c4aaf828e 0x2ace2e188249563 0xe9255ac7130d29 0xd643894ab781e6)))) (q (q (q (w 0x20ce2e188329573 0xea249ac6191269 0x1a541c543a98aba 0x11822aec3591572) (w 0x8245484abb81e6 0x216e42d82de957b 0x1bc222bc457074d 0x16344844abf8c8e)) (q (w 0x2b0604581869213 0x2022561c58f0c01 0x2b1650b87ff0b86 0x32a563c56d10d1) (w 0x28c0624ac98b96 0xdfc3004acb8562 0x278c50d4acd8b1e 0x223c2cd86009437))) (q (q (w 0x2b34538833106ee 0x2b244028ac50ba6 0xde44de4ac5942e 0x40c49582de937b) (w 0x285c2e187fe959f 0xbcc3308aa295a3 0x59c0a283790c86 0x239c498810903b2)) (q (w 0x59e16482310c42 0x27f409989d70661 0x59c07981050d7e 0x8c43e08ad11012) (w 0x1a43e881b3100a 0x59e50b87ff0a76 0x20040b382090465 0x1e040658ac90a8a))))))) (q (q (q (q (q (q (w 0x1a40d988030fc2 0x1f44562880b0ffe 0x27405f40cb942e 0x179c135891e82cf) (w 0x8ce2e989e31436 0x27f2401c687046d 0x2b4440488058672 0x32e0658a170462)) (q (w 0xeea50bc06514dd 0x10742764a1b881a 0x291e52382a2883b 0x29be1ab820d05d5) (w 0x1874500820f05dd 0x1472551c66f0cd6 0x107420ac419082a 0x159637c8564883b))) (q (q (w 0x1be606380210189 0x14aa562c29f0719 0x1732292c5290a4a 0x1bd42b14487890e) (w 0x2b4621e84ec9593 0x8404b4ad38362 0x1792010c0c5018e 0x26344d040978ace)) (q (w 0x26862c389e4931b 0x53e17b8043029d 0x11da463c8c709d5 0x167c4474ad58256) (w 0x251c2c789ed072a 0x11dc21383d88b3f 0xd941cb4ad788f2 0x141c0fe4ad99346)))) (q (q (q (w 0x152c4b84adb8066 0x2b7e49881fc95bb 0x118a570c0890191 0x7d42864ae388a2) (w 0x13f42864ae58ad6 0x3d4038814a95cf 0x150427e850a81eb 0x28c14380be8a83)) (q (w 0x2bae227847895d3 0x27ae16489eb108d 0xbe2576c04b0455 0x27fc48a4aef8406) (w 0xcfc438432b8656 0x11bc442851c95e3 0xcae195898a95e7 0x22ca4c5c47f1155))) (q (q (w 0x248a57ac91f06c2 0x64c0bf49238682 0x12bc4634193831e 0x44c23648c7893a) (w 0x2be627e85c095ef 0x117a57dc48108ed 0x13ba57ec45d0062 0x15441244aff834e)) (q (w 0x2c0e0d981409603 0x15443f68a270f29 0x1bb41d085330a8a 0x1732363c6c70b96) (w 0xe8457b4b05891a 0x2c262c78604960f 0x13da439c48b10e5 0x2b40ce4b0b889a))))) (q (q (q (q (w 0x113c2418124961b 0x2c3e2648604824b 0xcfc2f64b118b1a 0x2c561d08a269627) (w 0x118a58bc567111d 0x132c5864b198772 0x2c6e2668604961b 0x2c762c684db0c09)) (q (w 0x1fa258fc44f15f9 0x2b32590c5c70a96 0x21740a04b238ba6 0x11dc213847890bb) (w 0x2c9642e846c88f3 0x91a238c85d08e1 0x2ad41c3485d8586 0x2c9e150838a956b))) (q (q (w 0xf92594c60b1121 0x1b2457b4b2b8d5e 0x152c2e44b2d8dde 0x1fb2598c485165f) (w 0x13423b4b338a8a 0x2c545994b3588ea 0x2c561f286ab117a 0x2cce22784811669)) (q (w 0x13ea59bc13508f9 0x6f427a4b39888e 0x2cf626584f09677 0x2cfe2b3856d0775) (w 0x189a5a0c0650289 0x82430946278412 0x2d1625a8b289687 0x117a5a3c3cf08f9)))) (q (q (q (w 0x2d26227848301f2 0x6025a5c1a5070d 0x117a5a6c1cf066e 0x159c3674b4f88a6) (w 0x12fc2ec849a96a3 0x11742db85e496a7 0x17425aac4090816 0x44c5524b578aa2)) (q (w 0x20de314883696b3 0x188a43fc87f0bf9 0x2d6e25a83590c1a 0x1d243de86c7160d) (w 0x22c06446c7960a 0xd1444f4b078896 0x1b1c48387e096bb 0x1b1c2998b148d8f))) (q (q (w 0x1ef41cf83a100d2 0x1b1a3decb050e92 0x1b1e3de87950aa2 0x1df63f8877d148d) (w 0x16aa363c6c70fe5 0x8c42a947958b22 0x1f860d683868f7b 0x11d23f8c58d0b61)) (q (w 0x7041cb4a4787b2 0x3f424188aa962b 0x2d7e22a84769157 0x274a093c127029d) (w 0x1fca0a7c0fb0592 0x87417b4b61960a 0x2d9607e82e096c7 0xbda5b3c37d05f5)))))) (q (q (q (q (q (w 0x11044844b698592 0xddc504490987da 0x94c485892b1413 0x115a5b5c2bd0562) (w 0x115e23d847707a6 0x16aa23bc2a71135 0x17b4199858b0556 0x864155824688f7)) (q (w 0xd741af88a29137 0x2dbe01981f896db 0x14345b8c50b04ce 0x159c44f85e50b6a) (w 0x148413f821096e7 0x13f438042118a3a 0xb2408182e096eb 0x94c19986ce96ef))) (q (q (w 0xc1e18381628d9f 0xbb25bcc375128d 0x2df64288b7b8226 0x179413782ff04a5) (w 0x8c11f4b7f8bd2 0xc1c0cc4b81805e 0xc1e2bb85108333 0x11aa2bbc54316e9)) (q (w 0x1e243104b75896a 0x1664442846e9707 0x293412948858786 0x27f411e85d704d6) (w 0x172c52c85e90bda 0x2e0a11ec7890672 0x51c0a280d90212 0x8dc526c6630c8a)))) (q (q (q (w 0x14cc2a8877500d2 0x6cc2e581d503ae 0xb7c06786929707 0xbcc10a83310e1e) (w 0xb243c4884713d6 0xea418480d2970b 0x86c10e82530d26 0x34e164878903d2)) (q (w 0x2e0e5c189910f05 0x8f43bd80fd0e7e 0x1e241bc833105be 0x294211ec9870592) (w 0x2e143ba8069149a 0x6942e58533047a 0x1d74091873f149b 0x211c20f88b90ef6))) (q (q (w 0x29343bd441f847a 0x1c3c47b83390eba 0x33c0a486930e7e 0x211c4f585cd083e) (w 0x4143494149847a 0x107e2e18784847b 0x294245cc1490f1a 0x4b434948f7927e)) (q (w 0x239c02588b903ee 0x22e4067823c9173 0x7d420f423d8096 0xd84494825305ba) (w 0x1e2411e82f306ce 0x1dec0a4878d0592 0x3cc4bc423d9706 0x1e2449488471256))))) (q (q (q (q (w 0xb2411e814913ae 0x1a4c0118b009173 0x25e417b821b1172 0x52449482c91256) (w 0xbfc129826704c6 0x1e2411e89d7108e 0x1a447b81468047 0x1dd42e585330d27)) (q (w 0x25e40d280d90046 0x24a4495877b0eba 0xb244eb81490f12 0x34a011c23d108e) (w 0x68434940d383de 0x2bd42e5839d0a66 0x34c3ba8b830ef6 0x1c3c16f82dd01b2))) (q (q (w 0x211c4eb82f70046 0x8e1648789047a 0x34e3c6854b083d 0x8c39f89710292) (w 0x526082877e8047 0xb7a11ec4b50bed 0x18c0a3441f81fa 0x8e011878a8d27)) (q (w 0x26b2343c6871195 0xb822e8c5d10aa2 0x17443c5475d8b7e 0x1dee26688928ba3) (w 0x1e022e8c48b0ba1 0x11aa3bfc2ef0226 0x14cc4bd4789895a 0x25ec3c5478d8f16)))) (q (q (q (w 0x21444c4877e9127 0x75c03482370cba 0x1cfc011877903aa 0x1dfe3c6878b0ba2) (w 0x1e362cc83c31659 0x26243c287870f02 0x1dfc3ba854f0a92 0x174439f878b1126)) (q (w 0x1746011877903ae 0x11aa3bfc5510b95 0x198452a4787921a 0x75c08982ef0d16) (w 0x14cc3bf877503aa 0x8e01187790b96 0x8e0118b050e7d 0x121c39f854b0195))) (q (q (w 0x1dfc3ba85d10f06 0x8e01187810b96 0x1e2a0eac587128d 0x12b430240238046) (w 0x16dc23e41d78af6 0xef44df45d18c0e 0x172c01180d28d17 0x34e21e84ee8047)) (q (w 0x51a39fc10908f9 0x271449447758346 0x1e2a3bccad91346 0x152c3c240238046) (w 0x14ac21483d68f03 0x1e162a289708f07 0x224e25a83c3121d 0x1dda45cc5b708c5))))))))) (q (q (q (q (q (q (q (q (w 0x172c3c080230b8e 0x1dde2c789ec8047 0x12aa3c0c42309f5 0xb3c4e048f78802) (w 0x8e011878a921b 0x16ac2d984250ab5 0x15b422385b28f17 0x24fe19f88b6921f)) (q (w 0x2bea3a4cb610e91 0x151c44d4979889e 0x1c562e987149137 0x24224c4c60b14d1) (w 0x182411e43f787ee 0x1f9e07e87e6847b 0x1fa23dc54708f5 0x281a03ec07d000a))) (q (q (w 0x114c54d407f8a6e 0x26b62a58b729213 0x26fe01180df1465 0x22ba4e0c00d14e9) (w 0x271608183451376 0x16ca471c06911c5 0x1f7a503c56f057a 0x1f6425684b5142a)) (q (w 0x22be2ea88ae9467 0x27f2526c8b10fa1 0x44c3dd89d70662 0x24f451988490212) (w 0x27143ec89910fa6 0x1f5c2a58a4d0786 0x15443c980690a8a 0x1f662e58b050e8e)))) (q (q (q (w 0x28ce1e1810d08d9 0x19e242fc85f0281 0x19e601182a30efa 0x147a3bec2fd05d5) (w 0xf0c28e451f84f6 0x29460898142949b 0x17b2521c81f1485 0x11aa52ac56f0686)) (q (w 0xf0c2364a69821a 0x2a6e4268af694eb 0x79a55bc105156d 0x2b7c5b241e784ae) (w 0x4244424ad981fa 0x2b7e54c8838910b 0x13d257ac5950c0d 0x111c27b47818f02))) (q (q (w 0x2c0623f845c95f7 0x228a562c1af1589 0x2cb601184b90976 0x13aa2ddc5bb08c5) (w 0x26aa5b0c4ed0802 0x8c30849ab8046 0x185601186148c23 0x245a30fc0230c3d)) (q (w 0x8c30e49178046 0x19be011866e8c3b 0x19aa338c0230ce1 0x8c30d466b8046) (w 0x199e01186668c37 0x296a08cc0230231 0x8c4514a5b8046 0x2a2e0118a8a9147))))) (q (q (q (q (w 0xa125c0230495 0x8c50040038046 0x2a8e0118aa29403 0x228a011c02316d9) (w 0x120c4034b6d886e 0x12343a64b738eae 0x2dce5b98b838902 0x2e1630e86590425)) (q (w 0x23dc339c6730da1 0x8742a1852a8da3 0x2c00748f789fa 0x204e409800d000e) (w 0x2a2a5c3c61f07d5 0x2e261c3838d06a6 0x251a4dac1ad1369 0x9412047778eee))) (q (q (w 0x16e42f24b8b848e 0x9c41378186971b 0x2486490852e84e3 0x35606a849902c5) (w 0x126612682510691 0x87e10f83d30a59 0xbe417a821511e9 0x2e3e082846291eb)) (q (w 0xc3e2da85bd061d 0xf5a4b9c20312e5 0x14fc2954b91808a 0x14ac02785289727) (w 0x2cde1e98b36972b 0x291a5cbc20905d5 0xbd2523cb33089e 0x2a12576c2f315da)))) (q (q (q (w 0x157c2f24a858ce2 0x2dbc28545598ab2 0x454235455f8a1a 0xc406883a496df) (w 0x6cc089855c8063 0x12d45ad846e81a3 0x2b661648ad88abb 0x20c2580c44f1601)) (q (w 0xc643384b998b96 0x212c41f4b9b8626 0x6cc0348a90973b 0xc5c19088a2973f) (w 0x2e8e2bf866a9743 0x267a5d2c10905f5 0xb541c6499f86fa 0xd6438185fc85ab))) (q (q (w 0x29d25d3c4b50226 0x187432c4ba99096 0x146c34442118422 0xd645d384b50aba) (w 0x76416b46598226 0x2eb61dd845c9757 0x8f438b86c5107d 0x28a41c6423d896a)) (q (w 0x28a6074838c8e2f 0xd6408987031651 0x207c2ac88329653 0x2af22accb990a96) (w 0x233c11d481f86b2 0xf6255ec38d1067 0xbc0fc4b998092 0x2ec61a88a02975f)))))) (q (q (q (q (q (w 0x17da2acc5591061 0x2992418c4b70afa 0x186c37a4bb3877a 0x2ed630e8a8a8deb) (w 0x7760ee829d0475 0x25aa21fc6c1087d 0x1b0622982d1025a 0x10e41f4840509dd)) (q (w 0x16430a867692d7 0xfa230ac2a300be 0x44430f4bb780d2 0x1341eb4bb9821a) (w 0x250e25389429777 0xee089803b05dd 0x195610986670ca9 0x2ef61ad83550cdd))) (q (q (w 0x258a5dfc3690735 0x6d45934bc18202 0x2f0e2668a4a964f 0x2ee430f83c908d9) (w 0x2f162668b0a88db 0x161c266837d0c09 0x8dc0f38238978f 0x2a0419d89f283cf)) (q (w 0x1d6443c875a8677 0x89c2964a818e86 0xd841b382529793 0x6a5e5c55905ea) (w 0x162c298401b8026 0x14fc2c389ee8a63 0x2de62ac8b78979b 0x7521bac55906e9)))) (q (q (q (w 0xa0404d4bcf86a2 0xc445d589f697a3 0x18025d5c567113e 0x161c5c94bd38b0e) (w 0x16d42854b9389fa 0x2f5e2ca88de97ab 0xe1a5ecc53f0a15 0x2f620b4c16b02d2)) (q (w 0x15641b2416b89fa 0x94e2ac825286cb 0x21ba050c5590141 0x1564310486f8ab2) (w 0x24562ac89148c43 0xcca2bcc5590af1 0x156449543338ab2 0x24a62ac89289257))) (q (q (w 0x1c124cec5591339 0x15644d747058ab2 0x22ce2ac88b2935f 0x27b24f4c55913d1) (w 0x156419849ed8ab2 0x27e62ac89f88663 0x27624f1c55913c5 0x156400349d98ab2)) (q (w 0x1fae2ac87ea800f 0x27fa132c55904c9 0x156400549ff8ab2 0x362ac800c8017) (w 0x279250ac5591429 0x156453849e58ab2 0x26962ac89a494e3 0x2b3a550c5591541))))) (q (q (q (q (w 0x15642cf4acf8ab2 0x26162ac89848b3f 0x8ca556c5591559 0x156454342338ab2) (w 0x1de62ac8778950f 0x26324d0c5591341 0x156447d498d8ab2 0xcae2ac832a91f7)) (q (w 0x11da5bfc55916fd 0x156423d44778ab2 0x2dae2ac8b6a88f7 0x2702367c5590d9d) (w 0x156447a49c18ab2 0x24862ac892091eb 0x8da2acc5590eed 0xd5c337477795de))) (q (q (w 0x1c00686cc95df 0xac42c589b88d9b 0x71c58549b98446 0x3400586d297b3) (w 0xcdc3b946d3800e 0x2f76084814c97b7 0xe6a4f9c37513e5 0xd8423b4bdf88ee)) (q (w 0x1fba5f0c39d072e 0x2f8419689ed08ee 0x2b3656689f88fdf 0x94a5f0c37f1611) (w 0x6640ce4be386fe 0xd2055c1210156 0xc643374199810a 0xdfc57a4be58626)))) (q (q (q (w 0x6dc0df872095eb 0x2fa605180be97cf 0x94a5f5c0550289 0x94a5f6c2ab056e) (w 0x6040448bef82b2 0x247a5f8c333030e 0xdcc1294bf383de 0x2a043a34bf586f2)) (q (w 0x2fde2b788689503 0x1cf407780ff0dad 0x134c26d881297f3 0x2fee2668a149027) (w 0x94a366c00b0d99 0x151c380436186c2 0x22a2380cb630b7a 0x22ea4ddc3391376))) (q (q (w 0x2ff61a1833117ea 0x2c541ce82b310dd 0xd861b383608567 0x2c560968133001d) (w 0x13da141c2830b05 0x246c12945838882 0x159c5ea491b97ea 0x9025eac0970a9a)) (q (w 0xe625ffcb8b0402 0x70c0a64c01955a 0x4b43fa414d8246 0x1e0c2964c038266) (w 0x1dfc3da47838a92 0x276608e89d8980b 0x172a603cb91048d 0x7ac49d4c098a92))))))) (q (q (q (q (q (q (w 0x46c09087f49277 0x30362c5852a9817 0x2826129890b1411 0x2bda069c1b501a5) (w 0x132c37146258c4a 0x30462658582981f 0x17b42ea856d0dc5 0x30562c885ae9827)) (q (w 0x11aa60bc4d30dc5 0x1fd25adc4b516b6 0x1b451c4c198086 0x159c2a6850c9473) (w 0x30762ba82529837 0x546037812102a1 0xb92247c48f16ad 0xbb260fc0f71256))) (q (q (w 0x30862e9860106a2 0xb9416581e904a5 0xad451c4c2385be 0x28e60898b5a856b) (w 0x181a49ac9350289 0x28840a245978b2e 0x7360e68b0a9443 0x27e2612c6af07cd)) (q (w 0x2ea431e49f9954e 0x2ea60848bfc954f 0x309e25f84c90dc5 0x305a431c8630e6d) (w 0x2fb46034c1789b6 0x1c0416788590852 0x2e1a380c21d16c6 0x2fd447a4859878a)))) (q (q (q (w 0x13bc445838c91eb 0x2e1e10182ee96c7 0x158a2a7c54f0b9d 0xf0c59545cf8dea) (w 0x2cae22086e28deb 0x1e0426084470dc5 0x30a627d8c0789ea 0xe1a615c37905f5)) (q (w 0x133459d40e981d2 0x30be0ad817e985b 0x17b4618c56f04a5 0x2bbe1a98aee9867) (w 0x30d62ca837f128d 0xcf4196886f17bd 0x185a159c1c10566 0x185e6088097088e))) (q (q (w 0x2f7e04b85b51835 0x25c2d985d717d9 0x185e2a685670c2e 0x223a60dc2a704c9) (w 0x30341294c378aea 0xbec2de82cf1873 0x111c4e04c3b97ea 0x1c1c5ea85d50882)) (q (w 0x20ea4e0c09717be 0x2f7e25684b51496 0x1b3261ec6291549 0x2fa366c4d309b6) (w 0x25942924c3f8372 0x3106144826492cb 0x14a410183bd0c25 0x10f44e546138a56))))) (q (q (q (q (w 0x27962d189e49397 0x174c300842d13b9 0x31163ec87a69887 0x1a4a48ec1b11239) (w 0xcb44ff46938362 0xda40e287eb0736 0x27fe2b783648fd7 0x179c1ca856f10dd)) (q (w 0x27fe4ff888e988f 0x94a624c84d08d1 0x11dc1234c4b8152 0xd942ca8946989b) (w 0xe622cac9ed067a 0x44c4364c1b9836 0x2ffe10a8bfe90db 0x2ab2340c68105ad))) (q (q (w 0xa844194b5196a2 0x14942c582529067 0x313e2b785b50bae 0x97e2c3858904bd) (w 0x16d42eb8a8d1865 0xac44c74c338bd2 0x30ec09983d6931f 0x6f41118c110a5e)) (q (w 0xa1c2d54c518666 0xbec14788e098a7 0x2de2470c25317ea 0x315619983470b1e) (w 0x292a629c28f18a5 0x166c5bc4c57982e 0x31660d2876896f3 0x157e2af82610a19)))) (q (q (q (w 0x14925bcc56f16f1 0xddc5f1425f84be 0x2f8e1e186268a4b 0x314262dc2030a5d) (w 0x314619983470b16 0x2b9a62ecbf50339 0x16d44b24ae78a7e 0x18c0d78a7692cb)) (q (w 0x317e13a88a294ef 0x175c60e4c618826 0x204e4098a4a983b 0x2aba525c0570289) (w 0xcca631c1b300d2 0x134c3694c65986a 0x319663285e88da7 0xccc2f48c1d0bd9))) (q (q (w 0x30ae1118c2a983b 0x28a603481a51451 0x1a42633c06b0fe9 0x11fc58f4691805a) (w 0x2f160e38bc4963f 0x26d2523c481148d 0x24ac50449b58c1e 0x313e2a28c4e9413)) (q (w 0x2aa409cbc31025 0x83428f40ab8012 0xcee1b8833a8a3f 0x2932380c5470e01) (w 0x6e415a4c698a6a 0x34630680d0856b 0x1962055c3f50155 0x2f5c5bf46598c1a)))))) (q (q (q (q (q (w 0x1a45284bd793ba 0x278c61b837494a3 0xb244ea8aed0466 0x2bb6315863c93ab) (w 0x29c261bc6cd1599 0x1084294437786ee 0x17b42eb8c3094e3 0x31ae1998c318bd2)) (q (w 0x31b60d78065028d 0xbea637c9930f61 0x13046074c718b72 0x31ce0848c3a981f) (w 0x15dc38084291775 0x2e2c601470191ee 0xcc45fe82150556 0x29b6536879e91ef))) (q (q (w 0x246e5fa89cf1235 0x174c61a837703a9 0x273e0d2814086ef 0x2eee0d681b30e79) (w 0x24d603181af1269 0x165e26d837f0b2d 0x2ff60ea828b1725 0xb240a7893113b1)) (q (w 0xbc640182f093b3 0x30a2221c44309ed 0x303c27b48038386 0x20dc5374c29837a) (w 0x2d0241bc3590afe 0x130427a4a6f8c8e 0x13f45b88ae698eb 0x31de0b0849a96e3)))) (q (q (q (w 0x1af263cc56708f5 0x288c1294c7b8266 0x2e444904a238662 0x226e128858b1136) (w 0xbea5c8c5b50bd1 0x171c4104c7d97ea 0x2032640c7b518ff 0x43442f4c838b8e)) (q (w 0x25a62298968990b 0x321e410897b1019 0x1192644c5d318c9 0x2dc444f4c8b805e) (w 0x2d3a646c53f0ace 0x171c3ea4b4f81e2 0x32462e387c4991f 0x16c22cac59510e1))) (q (q (w 0xed44d34c938b16 0x142c2af85ab07f6 0x13f429f85670922 0x31fa2afc46718fe) (w 0x32563da89a7991a 0x9961cc82ad04c9 0x61a64ac9931929 0x67264bc0850202)) (q (w 0x326e2658c99814a 0x2940ce8423018d 0x15cc1da85108847 0xe5c620839c8ae7) (w 0x2e2c13582009883 0x87463942018482 0x15dc49d83bd164a 0x20840d984fd0a86))))) (q (q (q (q (w 0x32542e3877f0fb6 0xa2614482528aef 0x32542bb877f1029 0x1f122bbcc95180a) (w 0xfac383861f03ca 0x13b41938435086e 0x1f243d286c716c2 0x17c33c41e58ec6)) (q (w 0x51c51f825706aa 0x21ac1c6838718da 0x1b9436c869f0c8e 0x1eec0d9823103ca) (w 0x174c5bf89dc83cb 0x1b3251fc7cf0e0f 0x174c61a8a3f030a 0x313c2f441858f9e))) (q (q (w 0x10d416185b30d9b 0x152456984ed0e4e 0x21ac4b285e8947f 0x15240d98a3f0db2) (w 0x11ec2b38c9092cb 0x7963d282d703ca 0x51c27683dd08d1 0x1a1442586450dc2)) (q (w 0x259418881e50cfe 0x4340888185096a 0x6120f2c7bb0366 0x50431e884b16ea) (w 0x1f0c3dd81b303ca 0x61664a85770f96 0x30cc62889c118fd 0x151c60487b508ce)))) (q (q (q (w 0x15de612864283cb 0x1f2c4b2c54912f5 0x61664a818503ca 0x11840138a6b047d) (w 0xb3c23b8b810922 0xbcc0968c030b7e 0x8742c2836913e2 0xcf45ff89ec804f)) (q (w 0x151c61982c10e02 0x30243e541e588ce 0x61664a818503ca 0x31ac161844d1925) (w 0xc5418f866e83cb 0x174c2668bd6847f 0x6143bf875688ef 0x3c44ad4185992a))) (q (q (w 0x1cdc0f2876e8b0b 0x44c4e7854712f6 0x25943ed41e5830a 0x50c03281e50e03) (w 0x1c020f2c1850226 0x79431e8851154a 0x184a0f2c1850226 0x17e4643857b09fa)) (q (w 0x205438e85490b8e 0x2a9458183590c52 0x44c46245498226 0x13402488d28c27) (w 0x13f44ca83510f06 0x1e1c3ea86230406 0x1f4c25a85c708d6 0x17bc23385490fb6)))))))) (q (q (q (q (q (q (q (w 0x12608981410342 0x212c5528b750fa5 0x794024863d10a2 0x20ea024c1850226) (w 0x151c4bd81e588ee 0x1da4644881888ef 0x152608989cf1606 0x2dec1a881d51075)) (q (w 0x1e0e3c489dc8e03 0x10141f147879032 0x10e410984ef078a 0x12cc33588a30cae) (w 0x95c1c64789895e 0x11aa462c31905ae 0x195c109803b0f12 0x44c17386c70cd6))) (q (q (w 0xec0ea88348077 0xbbc28a81b3118a 0xd5c1a983510226 0xd44089878716f6) (w 0x1abc34e86e516f6 0x191c45a88511096 0x18fc31e86430c8a 0x12423b82310a92)) (q (w 0x319449e403b830a 0x2f3c5bd42ef8ba6 0xbbc0a0863d10a2 0x11dc01d87d30fbe) (w 0xee0c281130092 0x18f44288aa50e01 0xbbe25a86128093 0x21d42e386171041)))) (q (q (q (w 0x11de60484df0706 0x1fd415a886f1835 0x1cdc19f8c970b0a 0x6840d381b10ede) (w 0x11dc40a81130282 0x184e177863c8a93 0x11de23b88150a92 0x11dc2a4c5951075)) (q (w 0xee0c2803b1812 0xee01d8c090f69 0x1e7c346864514a1 0x11dc55281e488ef) (w 0x12458141e58226 0x44c3ed81e5102a 0x12601d81851326 0x31041cd832d1559))) (q (q (w 0x2dec1a8887503cb 0x11de26f838308ee 0x18f44258b750a91 0xcac3b745498226) (w 0x50448e81a70e6e 0x1e7c23b88150a92 0x1240c2803b0226 0x1e045aa8a428657)) (q (w 0x171c0e48c7509f6 0xcac02484891366 0x9941a8886c88ef 0x69c391875f067e) (w 0x50c0a080650342 0x50e30984b50226 0x1e640a185950f45 0x9964d6880c8287))))) (q (q (q (q (w 0x2dd43c189ad1049 0x171c5bd835104ca 0x294431e88511096 0x61401d81130286) (w 0xee23b832b0092 0x12631e884b16e9 0xec3da851518dd 0x1d420a1c7570077)) (q (w 0x30240c2c5c7135a 0xee01d81430e86 0xed4005800d0745 0xe9c23141438772) (w 0x2c0038aa1001a 0x806155820084cb 0xfa41f383ad10b1 0x11a61d084688657))) (q (q (w 0xf1602c83c51091 0x11de05e86350dc9 0xf122a4c1111495 0x114447543c58222) (w 0x86410046138baa 0x151c63c8c6b08f6 0x11ee5958c288403 0x3843b78201134d)) (q (w 0x27a201dc03b0f6a 0x310419e832d155a 0x12d44a642018392 0xb5616a823a8c2f) (w 0xe921d0c3a111d1 0x264c01d465788a6 0xcfc3668b128077 0x1c060d78b408d9b)))) (q (q (q (w 0x2a2a3c1c63d0289 0x1e1e1c6838706aa 0x22da3c4c4510285 0x199416a483598aa) (w 0x12e423542d58d3e 0x184431b80e690b3 0x2fc2073c0130e92 0xc9c52b46378372)) (q (w 0x1d5a436cb6109da 0x1dfc0c248d38076 0xee469803b0e86 0x341d383a308b9) (w 0xfec223800b000e 0x70c24584fb0f02 0x1e1440a803b030b 0x21dc63f47818076))) (q (q (w 0x234e228845e8f0b 0x1ee2475cc170c09 0x114422e494d8c1a 0x2596576814092b7) (w 0x163c1bf856d11d5 0x2dfa1bfcc6b10d2 0x217a475c37b0ba6 0x217e08981a701c2)) (q (w 0x58a4cac84f0f3d 0x2a40ce8197092e 0x2bf422f80ed0746 0x10bc26e49a788ba) (w 0x114406a819b032e 0xacc4ca8109134e 0x21bc42f87570382 0xcf419689ed0ede)))))) (q (q (q (q (q (w 0x12d426f8467067e 0x217c3b749959076 0x31044d3c4b50376 0x1c124d9c2b30eae) (w 0x31fa4d3c757134e 0x1b2441f49c196a2 0xe641a88b970d1a 0x1e7c4d381c11382)) (q (w 0x20ec25a89951366 0x1aaa4cac8290f0a 0x2e7436c49a7973a 0x2e2c2cd88669367) (w 0x63460182951702 0xda43f782151176 0x6361968aad13da 0x51c3f7cb9d0c79))) (q (q (w 0x69c070806910cf 0x1e7c19f876f0eae 0x27060e0898c9177 0x6364e0818d1175) (w 0x63445dc89f18fd 0x12d441489950f96 0x1f2a0c6c7851076 0xacc013875710be)) (q (w 0x2dc2013c4df08ce 0xcaa159c5670a7e 0x13a41d883bf093e 0x19c21e89cb07ce) (w 0xacc63f432b8a76 0xb4c19f876f004e 0x9a159c83b096a 0x6ec6204027896a)))) (q (q (q (w 0xb4c26f855e90bf 0x157c0e08c408abf 0xacc42f876f004e 0x9e3c2883b031a) (w 0x63650e88530e75 0xace41d860d0fb5 0x672013c785004e 0x28c211819711a2)) (q (w 0x21bc556839a8847 0x31040e0833d065a 0x119c248855f8382 0x1c1a013c02709be) (w 0x2b1c60b870797c2 0x9c3c282b290bf 0x2e442988a22804f 0xb72298c33914aa))) (q (q (w 0x311c43785b903d2 0x229e19c82c1114e 0x22b64568b5103f9 0x26ea468c0650e6d) (w 0x304c454499581fa 0x11405048a98672 0x2b1c60b8a148143 0x270601387b51377)) (q (w 0x22b250ac113109d 0x29641648a8f10b6 0x14c2456c339114e 0x51431e862b0406) (w 0x44c222842111c6 0x21bc42988628a63 0x218e0d385af0ade 0x169c1de8c5b0c55))))) (q (q (q (q (w 0x24742f388490c7a 0x2ab439b85d700c6 0x16242988863058a 0x1f2c0898a151052) (w 0x26543ab81a7115a 0xce445484b50f3e 0x2704159883b114e 0x9c3da89c50ede)) (q (w 0xcf41b28558804f 0x27fa1b2c87100c7 0xc042e0406380c6 0x15bc13185ae8603) (w 0x15665be87828a63 0x2c12983a70601 0x134c1d4800d000e 0x174c4ee81d5163a))) (q (q (w 0x2fdc2f48b7f1646 0x2c8c56385d310ee 0x156603485588603 0xbcc17a82031109) (w 0x171c4c9881a8b4f 0x1e0e2e3881a8bcf 0x3840d380490281 0x44c2e388250ed6)) (q (w 0xcfc620486391ae 0x218e43188858376 0xf0c454c577028d 0x1e742998065087a) (w 0x1fac4c985cb0e46 0x1e443a080e1034e 0xf0c2bb47238ebe 0x1a4299843d0d26)))) (q (q (q (w 0x3843f585cb0e62 0x235c2e3876b0f8a 0x22142f388630e46 0x9a2bbc9ad160a) (w 0x27b442945e7960a 0xcac29787250b16 0x1b945b783510406 0x212c5be862b0d5e)) (q (w 0xef431e86430c8e 0x1a40d38849028a 0x1ec42a286cd0ec2 0x1ea43d98113142a) (w 0x10f44d38a648657 0x1fac3a585370e4a 0xcac3d2899318de 0x1ee425a85e70e86))) (q (q (w 0x26b42bb878f0f5e 0x1f52195c301004e 0x25622f3c8250c1a 0x179a315c5990dd2) (w 0x9c18085c7135a 0x1a040a345e78656 0x1a4e18d80e10d03 0xcac2f3894d0f4d)) (q (w 0x1e343ad432b8602 0x224c3a845e78f9e 0xf9a366c7c5104a 0x1dfc19546e992be) (w 0x17540a1432b804e 0x2d0a391c09717aa 0x2c143a0478d8786 0x2c14180875a90c7))))))) (q (q (q (q (q (q (w 0x15ec3148c209127 0x44c2378af30d96 0x25363cd85350786 0x25324acc4ad1599) (w 0x174c3c6895910ee 0x253644981131102 0x1b4a4acc9930f39 0x1b4e4ee81d51886)) (q (w 0x1b4c4afc35116f9 0x256403481450c7a 0x44c4e2893d158e 0x224c4a686d390f2) (w 0x14544ea8c3690f3 0x1f1a440c8810ba6 0x21e4440823306ee 0x1ba21bbcac710ee))) (q (q (w 0x1a442784e389c6 0x69c29c81130786 0x213e19589c50ee6 0x213c43cc9931059) (w 0x138c424484f804e 0x220652a8bf489c7 0x138c4a6c109108e 0x14cc4e28773034e)) (q (w 0x172c2a2882d0786 0x213c3e780690656 0x224c1bb87a3004e 0x2012271c0270656) (w 0x18343ecc7d9130e 0x1dfc195802709c6 0x320c3d64027804e 0x138e01388148657)))) (q (q (q (w 0x16ba427c5b708b9 0x11042c18959885a 0x14445d784629383 0x27b45568c1493ab) (w 0x27540a18441065a 0xcf42da85b70baa 0x159c40a85ed0bca 0x271a196c0271902)) (q (w 0x1104614433d897e 0x27540a183b513bb 0x24cc53649d58692 0x1d5c03480e107ca) (w 0x68421684f10916 0xeac22089c10a62 0x1dbc2b989f70dc6 0x27541a3826704c6))) (q (q (w 0x1ed441485390786 0x16dc2eb85d50f3e 0x25c44f8c8d0b6a 0xcb42718c810ace) (w 0x10b61048598865b 0xb2452c885b03f9 0x21d462045738672 0xcb401383390706)) (q (w 0x2b4265819e9267 0x200e24588029383 0x15661ac81130ab1 0x6943cf89d58f96) (w 0x20ec4e2876f0eae 0x27fe3ed88031376 0xa841c285f308d5 0x212c34e81c70e6e))))) (q (q (q (q (w 0x10d431e864509ee 0x1a429d8a21028a 0x31a42f8883e88d7 0x2464355884b117a) (w 0x42461588290786 0xb941888c0f08d6 0x1f6c0d283bb0066 0x1e7c41083ab0592)) (q (w 0x154c470446b8eae 0x111c1db8c031856 0x27143b7846308d6 0x20ec52a8a2304a2) (w 0x27fc16488031376 0x11ae19684e31266 0x10cc09989bd07b5 0x303c5fa80ad1382))) (q (q (w 0x24cc4ff82c908ce 0x110412889c501aa 0x17942b686e30b22 0x288c23584510b6e) (w 0x35619684e314aa 0x8845fa8c0305f1 0x35407981050fea 0x29544998a2313fe)) (q (w 0xb8206ac32d09c6 0x11042c885a915b6 0x11ae2db84630286 0x1bd22d4c4411679) (w 0x190c41483ab0a66 0x29b457389f70a1a 0x1a423580d905b6 0x1dbc3ab8a23034a)))) (q (q (q (w 0xce4439879f0fb6 0x2e342da85b70baa 0x3542b38097113e 0xcb44e284e314aa) (w 0xcb64f68c3081ab 0x22f423789b10b31 0x2c72235c3c31096 0x1e5412945f186e2)) (q (w 0x16d42eb893b17da 0x2d022f9c54d0ace 0x229c64041a38346 0x111c27846f581aa) (w 0x16fc0a483ba8f2b 0x122c43980fd08ca 0x10cc05083da8293 0x229e57e8bac8143))) (q (q (w 0x2b1c37184bf0e0d 0x44c63887ca897f 0xa4c1478af30212 0x151c414855b0786) (w 0x16bc2d9857b0a66 0x111c2f285d717da 0x1d5c2568c0f0ada 0x15bc1a449199006)) (q (w 0x126c2f285e90606 0x156a499c5d508a2 0x94c46185310a8e 0x17b42f284990bae) (w 0x24cc371856d088e 0x6f457d86e29187 0x12fc48c88c30c26 0x44c5d487ca9187)))))) (q (q (q (q (q (w 0x15ec41483c315e6 0x17b42d785330a8e 0x303c2b68447121e 0xaac4018757095a) (w 0x1bd44618a551446 0x1ba248cc0d509c6 0x23dc03287cb0226 0x10d422685a50e6e)) (q (w 0x44c1ac83ca9267 0x19410182150f96 0x6240c58737052a 0x24844144189838e) (w 0x20a20c5c3bd0786 0x62c49985351136 0x119c0c484f70b4a 0x295451182ab04a2))) (q (q (w 0x44c53786f08317 0x1f2c29a8a4d0e6e 0x13dc47b8829038e 0x15ec2ce859b0b16) (w 0x126c2f285e90316 0x295451185d508a2 0x62e4e2876f034a 0xeac2088b8f0125)) (q (w 0x19437786b107ca 0x20a439b83c3149a 0x151c2db857b038e 0x17942d784f70a66) (w 0x1b8c2b68447121e 0x288c15589190316 0x1d5c46189c514aa 0x208425f883b1006)))) (q (q (q (w 0x1bd406a84e30fb6 0xfb405380a08317 0x25040a240a187ea 0x2fd43e58113014f) (w 0x10cc1ed804d1382 0x1cdc03280ad0312 0x20ec26585830142 0x151c4148bfb0786)) (q (w 0xaac2c881a50b62 0x524511876f0eae 0x119c64089c514aa 0xfb437a80d50fb6) (w 0x286271818b0882 0x28404b85f30e45 0x82431240a181aa 0x8241e1862481ab))) (q (q (w 0x62606781068293 0x203440285c70f59 0x62e01380a10efe 0x203a1edcb050141) (w 0x7844c982f10412 0x1a92178c7990f5a 0xbc44e28769034a 0xf6c3a7811300d2)) (q (w 0x1e64180881906b2 0x9c3e9880d0142 0xbc6050818b0efe 0x29a195c0270655) (w 0x12fe08483db8786 0x15144eb81a5101e 0x29542e58a230ed2 0x1d3c034832b138a))))) (q (q (q (q (w 0x1f0c3bf8799160a 0x62c3e980a105e2 0xef457b418b804e 0x6940f0869285e3) (w 0x2844c3818a8657 0x14d44c9880e8317 0x62e0c580a1004e 0x9c0c589871019)) (q (w 0x286c42740278142 0x9a0c5c5ed0bd2 0x25ea013c0a11322 0x2c1d340a18a96) (w 0x14bc42582f089c7 0xf2c0a282030c7a 0x295451142f18226 0x151629c814889ef))) (q (q (w 0x166e12682b10041 0x16763b681a70ea5 0x288c5c48275047d 0x10dc24f86b514aa) (w 0x6b427684eb16c2 0x17ce11f8b888b4b 0x1a9621c84a509dd 0xd5c377c2990715)) (q (w 0x1d822f9c5f30deb 0x1c8e3a18885034e 0x82377c35b0ddd 0x118a010c0c504da) (w 0x94a062c9f705b6 0x89c179484f8562 0x3f409186209137 0x19ce33984aa9187)))) (q (q (q (w 0x2ee247bc06b0295 0x174502491980ba 0x24ce02e89569243 0x166a49dc86b14cd) (w 0xa741c6459b8146 0x2141dd4941863e 0x26c625a8b9c92af 0x1a8a141c2830bed)) (q (w 0xac421145f78c22 0x155c63488268d47 0x19b413f85649383 0x9fe4e08c690b32) (w 0xf9c1f080150765 0x38c06e861e802b 0x138e00384e28acb 0x142a336c12d18f5))) (q (q (w 0x249a205c40b0812 0x26fc11f49278786 0x24b6228892c9383 0x1b5a4fbc13305f5) (w 0x17c52049ff820a 0xf0c5198210940b 0x1bae3758a4c8423 0x2856425811314e9)) (q (w 0xf5a1c9c2bf0725 0x286e294852b009e 0x18723c0c0270f01 0x17aa4a4c9bf1292) (w 0x94427b440d881a 0x28fe28482e29447 0x323a4b8c9711901 0x2c142a94a418aee)))))))))) (q (q (q (q (q (w 0x171c3cd497192e2 0x18c25686029487 0x1d7c0d380e108e2 0x44c3c985d315e2) (w 0x1d043c983c30aee 0x25c43cc879f0f3a 0x14e40a488d680c7 0x18e4b880630f06)) (q (w 0x1ec43a185450f1d 0x18e4b880630aef 0x320c1808a4118fd 0x10f425a88dc8e83) (w 0x167c39287230f72 0x14e403483690fd6 0x1e3c3d3874b0f4a 0x1d043d887430f5a))) (q (q (w 0x18e4b8802700c6 0x8245f185e70d99 0x28e43a9459f85ce 0x167e521859f105a) (w 0x203c3cc85450e9d 0x25c403183010b3e 0x8422bbc9710aee 0x17c36c884b117a)) (q (w 0xf0c46e84ed00b2 0xa8c30d86748423 0xecc35583e48b3f 0x77c5dc86a7173a) (w 0x179e03485390786 0x5e41108c710bd1 0x1be4565819700f6 0xde405182b1131e)))) (q (q (q (w 0x1dac0bcc1b918d6 0x42439885e70d26 0x212421a8439087a 0x1fa441284b511ba) (w 0x6cc0348c910b8e 0x9c1e1853911ae 0xc046418a430f06 0x179e2bb897100c6)) (q (w 0x44402b83c91091 0xfac24f888880af 0x19d643380df1772 0x42439281790ec2) (w 0x10d421b8439087a 0x1ee425a88dd1092 0x1ea43d980270602 0x1e3c03481b30a6e))) (q (q (w 0x1eb43a587a50e86 0x15dc2f387b10f5e 0x1f6a031c97100c6 0x264463f41799322) (w 0x26443da457780c6 0x1e7a031c0630aee 0xd44466457790c6 0x9c235c5a708d6)) (q (w 0xc444e2876f035a 0x1f2c56c82c910b6 0x26ec41d84b50c4e 0x20843ab89950fb6) (w 0x18c2bb83c3102a 0xb2444085a68bcf 0x224c25a86270e8a 0x2c143ec874f0ea2))))) (q (q (q (q (w 0x18c1e185770bce 0x10e433a88488aef 0x1f2c5ef88dd086e 0x14dc03480d5034e) (w 0x20bc410879f0ede 0xf0c01388150fe6 0x179e2bb8063138a 0x1572313c3770f45)) (q (w 0xc444fe455d8226 0x1e44164846b0d9b 0x6cc31384b50aba 0xf0c01387990f36) (w 0x2afc2cc446b8fb2 0xbcc0848203028a 0x295427b8bf513ae 0xddc3e7855d8592))) (q (q (w 0xf0c29c80d500d2 0x1f2433a876286ef 0x10dc42480d50d8e 0x14e425a88dd0872) (w 0x157403481b30786 0x271401381b306ee 0x15721bbc06900c6 0xddc3b487c3034a)) (q (w 0x14e406a8069138a 0x1f642bb846b0786 0x21221bbc0630bce 0x8cc41284b5129a) (w 0xddc40687c50366 0x11ac29c806901aa 0x18c2bb85e70fb2 0x2d6c41643778786)))) (q (q (w 0x2c143a981130da6 0x424430446b9052 0x296a2aec0d90c42 0x7743778327086e) (w 0x21ac330869d0dca 0x190c32286470872 0x15740a38aaf0c7a 0x1f1c119882d096a)) (q (w 0x1fb401387d908d6 0x167440d853b104e 0x1a44e2876d101e 0x1e744148b050ea6) (w 0x119c37700c6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611138482535448580),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,1008886589873487968),(10,99143871166988698312605766),(13,10920940888539839766533),(16,515044718533180521813973803150),(17,2576128490155799620174094440783916),(19,16979599447),(24,896324638145159302),(29,9335092931777203798103),(36,1265581320789745686),(43,31133308234798268361678855),(49,9335088454567734870103),(62,92369178460297),(63,13208364209366676987945),(75,16980590821),(80,16711983329),(83,3210048738393241862152),(85,8191286701821307068551),(87,113260906021007),(98,76473265985267862752174261),(101,8412530502476195242009),(104,38386973832963681350451225),(105,12987084341976316256273),(106,31435871731111196889522201),(107,968371786755506323),(115,1033125766064871907334),(116,316932297389292586809755336712),(122,5903665252851260727429),(140,25994340335139282386731012),(142,1116993323170717828),(146,17114521753),(147,7969817696441138839687),(161,125908712800453),(164,3837386685925653028889),(166,1013428675696337044),(167,1031424932129742981),(168,1013428674756812935),(179,6493974569610130817159),(180,96718788354523707256053781),(181,129757876101316),(188,15101067328),(194,16980385945),(196,6641530511650326749316),(197,1139536064547356804),(198,9371815287535083896848),(201,1004389038701052044),(204,59243416400319521383055493),(209,1261023840260243473),(230,123709957578897),(234,140204712976574),(235,140200484135007),(238,89464348029149190027550728),(242,139101174481056),(243,6004316231099598000573751083728900),(256,16980385985),(259,16913465445),(264,1427389267286377063680457282958254460461383705),(265,10847144907794660253702),(271,8560329705974398263431),(281,9335088454570687660119),(286,4686036005155699957847),(287,14905446628856040898589),(293,307041168527758110209454997532),(297,12483674284),(303,75264192600716640725336190),(306,1026940575633997972),(312,1067448230181314708),(318,170427993677839),(319,59487618077575848663061454480952885314),(321,945896811449463764696139677759),(322,128452426897000134244352014),(324,105015844151468),(345,1144050657679908961),(346,779215654804922503),(362,71947061677799014206231724426407354376),(372,8782540868951955669640180626825224),(375,15237582615368918556697),(376,4827787959666002072814074915397640),(384,2089213),(387,8449626711987856973988),(389,124258908332187),(390,9298023808193998979227),(391,1022421581635739802),(403,106390195064580722116526109),(405,30527775260712291088408584),(406,16980123822),(408,139100905971886),(409,139100905914525),(413,140202632290461),(414,1148555359436939483),(421,140203706269883),(423,1135011022027219100),(432,106115691372716),(434,17114833089),(437,1148539963723669685),(442,140200551833772),(447,140204713115805),(457,869299194304995473),(464,1540300898059345987),(465,108311694327940),(466,109411205955716),(467,116008275722372),(468,15436906723),(473,1459221259950268420),(477,125358017388676),(482,423386195876323335),(485,18740379517029239962648584),(490,126458200178887),(491,117661570228358),(492,126457663250566),(493,3800421109945612812296),(501,15053020595190753755202),(503,112709740839044),(505,113809252466820),(507,9408974512256620175567),(508,120406322233476),(509,16980336856),(517,1044961022799651021),(518,1139548158437138620),(519,8412661156899544367261),(522,1612345848116158543),(526,886471458323293278057397870624),(527,103366241173657),(529,42207532655818064223487422742362464392),(534,13208332683068834242601),(543,262472305868950137102397882384),(545,1013431975841890449),(555,8523395679932774531204),(564,188022797295683),(566,1012738319093439244299231444996),(568,28412966809682178847457300),(571,106690655276233193636855816),(572,972895731106570390),(573,1117016417277411485),(579,16711868569),(583,136904298537113),(586,13023977846617617973310),(588,864795044384989340),(607,5571380628852807245832),(625,981900731069595794),(635,16980025518),(636,1013431976446255264),(639,1044962121573064870),(641,257503921063124843910433783816),(655,13208337187765825708079),(657,13208364209916567281702),(658,17114325164),(664,1139541561568633005),(672,1121526065091354820),(674,463918594066292761),(676,10330568516987066195975),(679,136904567357609),(684,38386604798997516859473945),(685,1144045712428351662),(687,16980123801),(689,1639370194458083372),(690,15089733919008555704326),(697,76472970675218252400263336),(700,9298230997419579277484),(705,123709957988512),(706,103364831715475),(714,140204712976577),(715,140204511453359),(716,1612345298226176038),(717,7674764365205163180177),(718,8486204919017993150497),(719,32038674262801896899411984),(722,32156604484907460803988972656903127223414632554525),(723,57430728741723228793978967),(724,15101264079),(733,15235317908),(743,32947139744644019507281964),(744,77077802650529023699435670),(760,17114456257),(761,8194885800189954724826600075165725),(763,1463706163987136516),(776,1751936540138848260),(777,139103120875677),(778,1338760365869130634451910846971913),(779,124524082358800159804678176),(780,3449113),(781,1751958533056086060),(782,1823994134176776196),(783,1842008532686258180),(784,100617461874836),(785,1544805049455853630),(786,31435871731111196889497625),(788,3547447),(789,31133566489221897969254408),(791,3318031),(793,3481873),(794,3547409),(795,1139506373773656209),(796,1026918033095172228),(797,316951037510537185169835950112),(800,2629913),(802,3514649),(803,3547417),(804,3318043),(806,3416349),(808,3547421),(810,262474118076930293647676858374),(811,116011832492164),(812,38387195238940657437827097),(813,3350823),(815,3449129),(816,3481897),(818,3547433),(819,1769972931565568044),(820,15237587135461690187831),(821,1783483730447679532),(822,1144014920800567422),(823,1819512527466643500),(824,1842030525603495980),(825,307041169708493860410606764060),(828,1176501089039917271056484411686916),(830,11252991316006586122306),(832,18135842811238431282331656),(833,3449141),(835,1337638912679927846),(836,4722938491703528972326),(837,968389378672681031),(839,238048428613670),(840,108313439338637),(841,19647000085756718019190792),(847,3547457),(848,3252549),(849,5152286701149666038394332898271368),(850,12987084341975309352989),(852,3318109),(854,3449161),(855,3481929),(856,3514697),(858,14942340130748496445506),(859,1026900988382969956),(860,14610298737421724516418),(861,1134987379439861884),(862,1143994578694602878),(863,963850593599782998),(864,12282208403),(865,227055460081734),(866,3449175),(867,1491011),(868,3514711),(870,1139536062198382653),(871,1139540459775164573),(872,2515281262251981717995589676318748),(875,684627416702812184),(880,3514721),(881,136354073264332),(883,136903627784388),(884,31435023104301719850500104),(885,1724939137402593367),(886,3481959),(887,96718788507646093580116000),(890,96718788228417419125006368),(892,7674638256168252850309),(893,887309742174822532),(896,1261043631469543441),(897,210560637919254),(898,12953551008),(899,17114833118),(900,1071984270032773325),(902,3416445),(903,103366375415941),(905,227053312335894),(906,9408969986663605567636),(907,316941969976585257892931043360),(908,1909596619272994910),(927,999917328870719511),(932,548888),(942,116010624778388),(954,10330307299411780313096),(955,732917933985560745725237952520),(956,140200686035104),(957,140202833805465),(958,1396149423549374502),(959,2039977),(960,1139537711398125655),(961,126459138850869),(962,140204713115701),(963,8194885800190729672730779431804960),(964,125908243038405),(965,9372008966515296960686),(966,463918594066292758),(970,123709958062285),(990,1117020816129425449),(991,824258248953725061),(1008,96718788372538105765789725),(1009,123709958062287),(1011,972877035583094916),(1015,154488296685655),(1016,1148545462288638128),(1018,136349240836228),(1019,89464348038150891455676424),(1021,122060220711062),(1025,16644841625),(1026,1139536063003795624),(1033,1148557006892097632),(1039,21270224056100978138143382098443239432),(1048,14093889002892302229583),(1049,97020134239597841040416776),(1050,1148557006959206557),(1051,38690312164585298844901423),(1055,188023401332823),(1056,139105000063037),(1057,2892057),(1058,316941969976585239748640145416),(1059,104465887043734),(1060,28412966809682178847457288),(1061,3383639),(1062,2810185),(1063,102266461061265),(1064,3383607),(1065,106115624304785),(1066,154485544902678),(1067,1261089811427696662),(1068,1540300897656692758),(1069,103366241173637),(1070,1044928033423761544),(1071,17114833144),(1072,3468379716618840883208),(1074,16846094484),(1076,17114833132),(1077,3383679),(1078,65803925516484858459704438238558289949),(1079,12953575596),(1080,17114833084),(1081,123709152469145),(1082,136350247157824),(1083,17114833125),(1084,139654687866982),(1085,316941969976562748141802356758),(1086,3137889),(1087,316951037510550711912844738592),(1089,140204511518913),(1090,16980123805),(1091,140200014921878),(1092,38689205319407381590360096),(1093,2892097),(1094,2596388618047743710802222395031584),(1095,140204713017532),(1096,14093889002891697987639),(1098,38690311993429820635922464),(1099,176475777458214),(1100,7010469897823791005838),(1101,1040435979809603719),(1102,136349710721076),(1103,16980418748),(1104,139104060145843),(1105,262470492037476332793191841836),(1106,12617949331),(1107,125358822801612),(1108,31435023104301719850483720),(1109,14429888665),(1110,139101174423733),(1111,139102919237789),(1112,2040023),(1113,105015844151461),(1114,3416373),(1115,16980222140),(1116,16845930644),(1117,139104865452085),(1118,3383655),(1119,1139541563179573456),(1120,1148541614534819993),(1121,12282405017),(1122,792374717153412948367394471956),(1123,38690238350585758451236886),(1124,125354527137816),(1125,1396185707835744294),(1127,2629929),(1128,136349105725449),(1129,14698610836),(1130,1017933926738911410),(1132,4361035008870816600212038983294984),(1133,316944085707450056183252254728),(1134,316944085707459063382506995720),(1135,140204713033950),(1136,70125372220953303258071190),(1137,83572547723273),(1138,16980082861),(1139,100617461989524),(1140,1540300898059345990),(1141,140204712648887),(1142,96718788507646094117044256),(1143,1589841045729558590),(1144,1126024165750956215),(1145,2810167),(1146,100616858050710),(1147,5903647236803349586055),(1148,4722938491703730298918),(1149,106115154313373),(1150,13023977812529536008224),(1151,316941969976585257893065359392),(1152,1044961022799618244),(1153,130857454665901),(1154,38690312137562603045568544),(1155,16712007895),(1156,14496997523),(1157,140204578291884),(1158,9224227824150620070045),(1159,1139538264174731440),(1160,1071984268556165296),(1161,31435023104310517017395208),(1162,12953452701),(1163,1787965337157812228),(1164,123615875086324775648419849),(1165,67102135271650004267352209),(1166,10330613552982870114321),(1167,103366375415972),(1168,10330361346456203501573),(1169,1031424932129906845),(1170,316944085707450056183118037000),(1171,99135754595085518851350553),(1172,106115557138606),(1173,103915996954781),(1174,17114554525),(1175,1139538264443338916),(1176,99517749108884),(1177,10330415394599735599109),(1178,316932297389238548562029232145),(1179,10367646683509560049696),(1180,316941969902744220258273493000),(1181,124834577959568931614744608),(1182,864776896871931929),(1183,139101979811997),(1184,96718788228411921164140573),(1185,106390195055573523063087129),(1186,10330424401798990340103),(1187,140204713033918),(1188,1002816059063645395572853194758),(1189,16711868564),(1191,1044961022799282309),(1192,71939646587759314225987749),(1193,316932297315451567319388700680),(1194,1261030437799796758),(1195,8412634140247971733645),(1196,1062972121566273712),(1197,14698610884),(1198,62870636653085369849487502),(1199,1860091655303389209),(1200,7674624745369370738828),(1201,125908578107525),(1202,2029313002487754702868),(1203,10920927384338228887577),(1204,801727055402270867),(1205,871608924296951023683682697224),(1206,96718788228420167501348881),(1207,11843386209406324178976),(1209,1071983720074371111),(1210,986391683225854100),(1211,123709958054038),(1212,136904097587350),(1213,16712007905),(1214,118761685811348),(1215,96718788498638894392385561),(1216,1337586683192967176),(1217,10920940892388331929625),(1218,12953493649),(1219,2040037),(1220,11806488233050628382752),(1221,15101255828),(1222,139101174423712),(1223,936844940499099784),(1224,2040033),(1225,2040039),(1226,139101174407321),(1227,8302007728900404797638),(1228,1013430327178879174),(1229,1117010917370028164),(1230,106115557081245),(1231,140204511600823),(1232,140203236270257),(1233,106115020202144),(1234,140202632290476),(1235,180876575752279),(1236,6936754985170774499476),(1237,314470321470415540720478142508),(1238,1139547610291798184),(1239,106115154485408),(1240,1860056472005386327),(1241,194070715285591),(1242,12987070831177568362525),(1243,38388006751549868504039456),(1244,127005875363985),(1245,140204713115829),(1246,127005875388591),(1247,14942159953224739758086),(1248,2150098845719558013830939430526982),(1249,846779545021554836),(1250,16980025501),(1251,140204511650014),(1252,124806717800596),(1253,12101532540045590077457),(1254,1130533264211607716),(1255,10330469431197724491796),(1256,9298023808193663434908),(1257,1031423832416747653),(1258,614073270296205925604101718041),(1259,100617462079638),(1260,77078171616918101954863252),(1261,6936718953624775065733),(1262,1117016416539213981),(1263,1116971876787560489),(1264,1148524020133961878),(1265,1148557005885464757),(1266,140203370487985),(1267,6494006103054195196039),(1268,123708011577516),(1269,104465887043719),(1270,139101174472878),(1271,1071984270167023814),(1272,106115154362518),(1273,140202632208556),(1274,9298194926832661831741),(1275,855784546461073543),(1276,17114579116),(1277,125355601207437),(1279,6678405983749633261592),(1280,14647012062339038109700),(1281,14093889002891899527230),(1282,12101532542244747419653),(1283,1139538263033618577),(1284,1148517422460141725),(1285,31133566412661804285370376),(1286,139102919516317),(1287,118209647976595),(1288,1026926828717899792),(1289,38690312137563702892675104),(1290,1860043276791767065),(1291,12101532540045589946385),(1292,1396149973036507155),(1293,8781695141208057888974),(1294,106115690905654),(1295,9408956492909435797708),(1296,31435023095294520595759112),(1297,16980074677),(1298,38690312124036959078678560),(1299,13208337187766832390185),(1300,316932297315451572267459485716),(1301,119688342092277903713206338),(1302,118761350144157),(1303,118761350144133),(1304,136354408882380),(1305,1540287703248216083),(1306,257506036793998641153001570312),(1307,1148524020469465248),(1309,136353871487108),(1310,1720445434922934319),(1311,71637304308265030409142420),(1314,139104999669933),(1315,1121522765952377038),(1316,103366375415956),(1319,1396146124343336982),(1321,1148545463832150192),(1322,16980025517),(1325,4259616578594857141790073091914923799635935276),(1326,16980082867),(1327,1720445434923409502),(1328,140203236507838),(1329,14430011540),(1330,12101532530699875459097),(1332,1540282755445891091),(1333,108312969494662),(1336,8781695141208057848015),(1337,14429618245),(1338,188023401275414),(1339,257511174986999933356833144849),(1340,118210654806173),(1341,968378385771675814),(1342,932341890627543180),(1343,127008023109777),(1344,5608377720134768689176),(1345,269902968788186869195566759980),(1346,33551602663459632861003820),(1347,140204712583349),(1348,106115154485405),(1349,14905446628855839596585),(1350,1044962122311065775),(1352,2596405940442917354560615908376584),(1353,1148548762098712766),(1354,1116978477883990077),(1355,13023977846616543993911),(1356,16644866173),(1357,1481732110858772505),(1358,316951036920110768772467654685),(1359,15975456864323064266784),(1361,421967749342159459622661945971799740268548),(1362,1396185707835744278),(1363,154488296628246),(1364,122408425186410819356295234),(1365,9408965499558397796542),(1366,12953534641),(1368,8523368657784918950023),(1369,139653278580861),(1370,38688024583653881769361430),(1371,109413554888838),(1372,1860056469454905366),(1373,972892981387763859),(1374,2596405940442843567584320935952392),(1375,2941209),(1376,7564011834922329342097),(1377,140204511314095),(1378,96718788228420167769726993),(1379,17114833101),(1380,1747456585514975276),(1381,936844940499099788),(1383,99517749117085),(1384,12987084341976450203665),(1385,12987084341976450146321),(1386,8191327264458147291289),(1387,8486475169637499846790),(1390,16711983257),(1391,16913465572),(1392,62870636653085369849487496),(1393,14698446996),(1394,1044961022799421613),(1395,129757876101284),(1396,6457112614906776092808),(1397,118761685827734),(1398,154485075001366),(1399,14905446628856175190060),(1402,1148555359436914863),(1403,1540278906014588953),(1404,1126026915805282482),(1405,123709957972128),(1406,14497235077),(1407,106390194929469983778119705),(1408,15101255876),(1409,10330613566177009647636),(1410,2039961),(1411,7563957791726800871560),(1412,140202632265903),(1413,123709957603473),(1414,8301967182757513920662),(1415,1148548761964372158),(1416,140202833731774),(1418,1008906931979452512),(1419,140204712960188),(1420,125908175454341),(1421,140203706294462),(1422,17114456254),(1423,15101255813),(1424,136904834572341),(1427,96718788372538105765634065),(1428,38388006882169101775986713),(1430,2576128491667288936085707345477676),(1431,16711983320),(1432,136904567431383),(1433,136904097587335),(1434,999917878962176135),(1435,1040453574143393927),(1436,123709555318944),(1437,123709958062237),(1439,139104127328388),(1440,1261025489527685137),(1442,115457101809195093984813111),(1443,8191322758109539254407),(1444,14429692057),(1445,96718788228421268288020505),(1446,8301904127413720400020),(1447,14496800915),(1448,1139536612759666865),(1449,1148541614736162970),(1451,16711876777),(1452,11437553330685716389913),(1453,4685909891719199383574),(1454,139103590326429),(1455,999919528296767638),(1456,12987084341976450572320),(1457,316941969902744238402564390944),(1458,99517749035161),(1459,1148518522240155798),(1460,100617462005910),(1461,1148517422661345425),(1462,2150175605558518084890695901233196),(1465,14563328024),(1467,100617461989533),(1468,1148557009107099831),(1473,136903760986136),(1474,252559716987521837668862312452),(1475,170435509936150),(1477,1044931881915957381),(1478,16980476083),(1479,115461875736709),(1481,140203236565158),(1482,1071984270166999175),(1484,126457663250575),(1485,15089914069593136472110),(1486,227056064118871),(1487,2596405950114434654996334838595609),(1488,2535563670948496279326200072478766),(1489,119688342114800850189107244),(1490,855784546461073431),(1491,316951037510550708063547351065),(1493,11364333886018043682836),(1496,14094172730220192997467),(1497,12101960385859286278169),(1498,2150098845719447346883892655210500),(1499,12101532530699741241369),(1500,15089828501747556081668),(1501,702645111263600673),(1502,14905541226988472623148),(1503,106115154444448),(1504,125908578181253),(1505,140204712927415),(1506,17114603665),(1507,140203236532407),(1508,8560329705973257527431),(1509,869295345343234198),(1510,140203236565190),(1512,1216014784571498502),(1513,140204511649982),(1516,15101313169),(1517,9371815288088531288092),(1518,972865490711117847),(1520,17114579119),(1521,38387195238940657437827113),(1522,14905446628856040955950),(1523,88520953921552),(1524,6494042131851214160008),(1525,10330320810210796642311),(1527,95669055627419),(1529,1031427681043259561),(1530,12819292332),(1531,17114833069),(1532,6678405983748827086872),(1533,140204712927413),(1534,1148557008704413871),(1536,869299194305134752),(1537,136351724003460),(1539,1117016417143234720),(1540,16711999657),(1541,136349710737540),(1542,1044962122311000230),(1543,136354543165644),(1544,15101190304),(1548,1116984526607818884),(1550,139103590269085),(1551,815247201072816281),(1553,846776247426293908),(1555,1148554259522642124),(1557,1040432131183337622),(1558,140202833805469),(1559,986376289861664908),(1564,8560329705972452130982),(1565,8560329682332012560534),(1566,1950128462002315286),(1567,6493961058811382956168),(1569,140204712779966),(1570,1139547607807819828),(1572,180875971715142),(1573,102266125279367),(1574,8560158547195238596744),(1577,129757942767783),(1578,1148557005885464733),(1579,1148557009845059767),(1580,8264843959344669401113),(1582,8191178622027588354190),(1583,433311053604868139712348897324),(1584,512560070679870683213390626860),(1585,316941969976531214696127340564),(1587,9150274191577006022788),(1588,1612349146651205719),(1589,16979968157),(1590,1261043631469527057),(1592,1130507972356915350),(1594,123709756735648),(1595,1126021967331868859),(1598,824256599887757462),(1599,16644866101),(1600,16644866228),(1601,125359358738485),(1602,3468379716618840866835),(1605,118760410488965),(1607,125357210992693),(1608,125356539822133),(1612,8191286718314249896081),(1613,8301967182756507205777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733475,get4 s2733475 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733475 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5a1bbc3551145 0x2382235c2331006 0x4244d38a65086a 0x295451185371092) (w 0x27143b781a50592 0x31a22aec3c300d2 0x1a7c45e838b0bea 0x254a2bbc6b30d56)) (q (w 0x1ad41f5823f1772 0x15dc49383ad0762 0x12e45ec87370542 0x6942ae84ad0976) (w 0x2a1c2b9883b0fb6 0x11ac03481490f96 0x9c52a84f704ea 0x154c41787f30466))) (q (q (w 0x14dc03189c50ede 0x2644414879f1042 0x44c43040638466 0x1d5c3e58069034e) (w 0x20ec25a8995115a 0x27143b7879f0b2a 0x296c1ee81dc8293 0x212c435865f11d2)) (q (w 0x2d8434a8699086e 0x2a5c2d2832709da 0x14ec01384f704ea 0x20bc3f984b5035a) (w 0x512119c9c50ede 0x30ac27b43b18092 0x1d5c03483b10212 0x8cc3e582c91186)))) (q (q (q (w 0x1f6c4dd81ad1076 0x1dbc3cf88210292 0x20540318c81138a 0x8ce4dc86368293) (w 0x5241d8c99300c5 0xe345ec89de8293 0x1914430869d095a 0xb246158109028a)) (q (w 0x1e7c4ea8069004e 0x1d5c3ed81a509ee 0x26ec41d89c50ede 0x1b3401388030076) (w 0x18c01388030076 0xec40281490762 0x52403180271006 0xd742fd40638762))) (q (q (w 0xf7608289d28763 0x172c4f18b79111d 0x113c23f847488d7 0x15762c489ee8aa7) (w 0x13b22b9c1431601 0xca45564577836a 0x268c38289e90653 0xee013803a8b2b)) (q (w 0xbea1c0c2930701 0x264440345a5809e 0x17d64c8876e8bcf 0x20ea313c9910ead) (w 0x7244c646759322 0x2e2c03c82468d9b 0x1c8e21485ae8da7 0x1c96210800b07b1))))) (q (q (q (q (w 0x1cc601386091071 0x4c609c81310745 0x4e0a280130281 0xf2610783c90c49) (w 0xa74190860f1579 0x182c55a47418366 0x13c5c9474386b2 0x50c22e474b979a)) (q (w 0x7dc4e4894e8ebf 0x1e3e181834c8ec3 0x11d23c8c1031315 0x23723c9c3a5074e) (w 0x6bc4b64799887a 0x1e9625c883e8f3b 0x51c08480d90c41 0x2a9c4e747a7828a))) (q (q (w 0x24a461147a981c2 0x1ec606587968f5b 0x17e23d9c56715cd 0x10c42e847d986b2) (w 0x2b42218c19d0856 0x10841ec41ab8356 0x1bb637687188ba3 0x25da38ccaa91779)) (q (w 0x4dc5b347e9898a 0x144413389a88fd7 0x70c055427184e2 0x12f459a40ab8996) (w 0x9341b7834c8fdb 0x16d4206480385fe 0x20160da896c881b 0x202a430c5c31079)))) (q (q (q (w 0xd8c1c94863942a 0x91c10b892904a6 0x19439d82bf0aa2 0x2c0c09f87df00a6) (w 0x202c08988630c7a 0x122440c81a70902 0xa3c4c286d2827f 0x1eb419c82a70af2)) (q (w 0x218c31e42a78aa2 0xb7c15387df1606 0x4fc35e80f3059a 0x1d6c08984891032) (w 0x218209fc4811016 0x1ee409f8773138a 0x261439d413f904a 0x154462642a7887a))) (q (q (w 0x14d402986250406 0x120440583c3104a 0xafe06c87ad04a2 0xa9c15f8a9b07cd) (w 0x122440c87b90fbe 0x202c1e188250a6a 0x22f413f42a78902 0x10dc21c863d095e)) (q (w 0x145437481451092 0x217213fc3c30a6a 0x14c032873b0aa2 0x6cc312820304fe) (w 0x1fe4089813f054e 0x14d424488190eb6 0x120440583c3104a 0x1f3c33688f4827f)))))) (q (q (q (q (q (w 0x302441d413f827e 0x7a45ab813f105a 0x2c143dc81ef03da 0x264c41d413f9076) (w 0x69c5ed87de854f 0x264440c42bf8366 0x9fc41242bf857e 0x1a43fc866d13a6)) (q (w 0x3543e786210212 0x202c41685390786 0xafc4c888191162 0x20ec16d82d9054e) (w 0x218213fc7a30eb6 0x2fd40fa88250292 0x1c3c45286bd13d6 0x14e41e180d50f9e))) (q (q (w 0x1e8c240880b0912 0x212206ac75b10f2 0x13ba15fc4b3077e 0x15721b1c4390946) (w 0x9ac3c54393879a 0x241a28ac24d04c2 0x3542e6455d8a96 0x1ee4582813f04fe)) (q (w 0x171441e40d59076 0xbc05081fe827f 0x141c0ff427f85a6 0x69434945078066) (w 0x25ec28384648af3 0x9fe24482d304fe 0x1a02336c0331915 0x7fa349c1b3063a)))) (q (q (q (w 0x20ec169866d165e 0x1b4e50e83948d7b 0x1a4c3b98c1d1079 0x151436987df0af2) (w 0x9ac1338541105a 0x7fc0fc824d04c2 0x76406c802f08b6 0x202c13f881905a6)) (q (w 0x1e8c3ad80690902 0x15042a58514805f 0x141c2e5426184d6 0x98616981f904c2) (w 0x302135c8330f39 0x6e4060c0a5088a 0x20b429c826b0e76 0x142c2b4800704be))) (q (q (w 0x1a423185bb08a2 0xc742a583b90eb6 0x15e43b988190c1e 0x20f212fc75b00d2) (w 0x94015825f135a 0xbc13f82d304c2 0x97e3d181d90fbe 0x9ac39d81b9030d)) (q (w 0x20f4133860f063a 0x27ec0a481fb0a76 0x15e43b9825f104a 0x206416981d90fbe) (w 0x1a4240880b04fe 0x97e01787a30eb6 0x20b421e85450319 0x20f4013803b09de))))) (q (q (q (q (w 0x1b9416b8311064a 0x51c31f8647116a 0x1a416980e1034e 0x152c480418d8eb6) (w 0x129c0c642618b76 0x9ae0dd8186831b 0x261c4fd81fb04ce 0x76441e818d0ee6)) (q (w 0x9fc40c87a305a6 0x97c01784811016 0xbc4c38148805f 0x9fc35e84811016) (w 0x2b740ff402f9076 0x13445af414985a6 0x10f44b78804831b 0x9c307883c83f7))) (q (q (w 0x1234336814884bf 0x20ea017c83b005e 0x10dc43d4149960a 0x2bb40a242678966) (w 0x2d5a107c059041e 0x1dfc017427f8912 0x1fda017c83b01aa 0xf40a240d580d2)) (q (w 0xf344cb403d80b2 0x141e2298aba864b 0x19dc0888beb0545 0x9e433786670c3a) (w 0x61a13cc38d070e 0xeca0bfc17f061a 0x6a41c6430d87fe 0x12f45af43b38646)))) (q (q (q (w 0x150626881428a2b 0x15e60d3806911b9 0x1eba33bc3b508c9 0xa4c12946938b86) (w 0x1dfc4c380628527 0x156a369c7b70d7b 0x24dc636470f94fa 0x4bc3c9473b887a)) (q (w 0x41a097c457026a 0x82444a4107800a 0x1b4c24087aa88af 0x9bc14946d38b9a) (w 0xa4e17f85b30b62 0xcea3c5c2c5177d 0x152c349433b89b2 0x17ea349c6d30b96))) (q (q (w 0xabc4ce46d38e06 0x1c0e48a81bb0e0a 0x1c1615789ed16a1 0x1e8e0a1856902d5) (w 0x245a3d5c13708f9 0xf5a3d6c05f00b2 0x51a3d7cbcd0e96 0x5e02d80b7002e)) (q (w 0x16e240844f08e9 0x2de1fa84bd148d 0xab40e280a30041 0x163426a88de855b) (w 0xe4e29f839287eb 0x139a141c2830bf5 0x282a23ac4b7086e 0x33c1d244e78542))))))) (q (q (q (q (q (q (w 0x16e02d8b3312f2 0x25da083c009020d 0x6c45a045fb8212 0x1ee6515886c8f6f) (w 0x298a06bc15f01ad 0x16c4a5415f8772 0x16e227848115fa 0x181a3fbc359164d)) (q (w 0x2dcc22f447388e6 0xbfc13182889067 0xf5c2138aaa84c7 0xedc04384108513) (w 0xc140798a4885ff 0xb2427e84530b82 0x88c5728252860b 0xbda111c30509fa))) (q (q (w 0x109e11182c9019e 0x7d4286826f05c5 0xc1411184271872 0x2a111c2c909fa) (w 0x170422881431202 0xf5c02682fb0612 0x2b9412982c90a4e 0x9be2c484fd151a)) (q (w 0xc1611381f70fe9 0xc26287894f0745 0x89c18485cb0609 0x13f4111826f0a5a) (w 0xe940fb830884df 0x13f42958529044e 0x1fd2113c26f0446 0x88c18481f70b96)))) (q (q (q (w 0xf4c5e4422389fa 0x14fc27e82270446 0x7d41a182e28447 0x9be0fa8306844f) (w 0x20e2182c1430a15 0xb3c45943078b8a 0xc2607989fe859f 0x1dd21d9c2a10765)) (q (w 0x152448b43d381c2 0x48447b44279242 0x13b424e8b6c8a4f 0x97a296cb6109d6) (w 0x3f4184425f8c1a 0x1dd60e38c9a8613 0x1fb23b0c1050ec1 0x18345d347ed88aa))) (q (q (w 0x10c626d8430907b 0xa4a42ec539124d 0x155c542429384c6 0x218e0dc891a90c3) (w 0x352133c3bf04cd 0xa8453b40d58a72 0x21e6150893490cf 0x2592062c0c50bd9)) (q (w 0x1004368487b8226 0x1b460d8873a8803 0x7ea107c10f041d 0x176419e41fb836a) (w 0x1cee1908ac4867b 0x16d448582870a55 0x223e12689d09103 0x224e04885710821))))) (q (q (q (q (w 0x60a461c4891859 0xdb4437899d0112 0x235e2628b34919b 0x1f8a27ac4c709e9) (w 0xccc2f547e38986 0xf9c18683e491bf 0x24ea2fbc5f7061b 0x238631e86470dca)) (q (w 0x180a47ac2a11521 0x21ca47bc5d909a6 0x173441c490188a2 0x24542468838922b) (w 0x246e34f8b26922b 0x2112293c1bf0a4d 0x24640a3484580d2 0x12d459449198282))) (q (q (w 0x24d618b8ab4924f 0x13ea427c2bd109d 0x1a7c3fb4937837a 0x246c37247f78e3a) (w 0x1a74370893a9237 0x76c3a0493b8d2a 0xc8c2538b6283b7 0x2d123a0c60f035a)) (q (w 0x1f823fbc60f0fee 0xefc46e494d86b2 0x12bc4444953886e 0x1ad437e8282895f) (w 0x258604489608dfb 0x2bfa303cc710c0d 0x10dc2764965894e 0x15ec101860692db)))) (q (q (q (w 0x186a303c51d0a42 0x1a4c3da461b86ae 0x1ed6021822e8d27 0xe6a215c42b1731) (w 0x1a4a194c3970652 0x13242c1439b8ef2 0x1de649486928b07 0x2b9219cc3390d25)) (q (w 0x110a494c4fd0a7e 0x171441144438996 0x18340d98ab492df 0x112c2b6841092e3) (w 0x25e631a86b292ef 0x2ac226ac4d5143d 0x1c5434949958252 0x265e1648b648e2b))) (q (q (w 0xa124d1ca011455 0x9f42bf820d0a3e 0x10bc0cb427d86be 0x26bc34942858336) (w 0x10c02082f886bf 0xdae1b58692885f 0xa5228fca890d25 0x270a04fc221013e)) (q (w 0x6ec1578aad133a 0x1d6648a8758855f 0x1e1a4cecb610ce5 0x1f723c3c6ef17ca) (w 0x12141fd49a78b8a 0x26be4c888169353 0x29a421349b98b8a 0x272c16a86b29377)))))) (q (q (q (q (q (w 0x2ac216ac067036a 0xc8433849c3826a 0xf3426b847c93a3 0x32e065869293ab) (w 0x1f12281c0690a05 0x170c3ea49df8b86 0xb3407982e293d3 0x27ee08989ce93df)) (q (w 0x1a742f1825d0719 0xc8431f86450e1a 0x24d61a989348643 0x6724fec86b0fb1) (w 0x164c58749ff838a 0x54e0a981708b27 0x114457c82d90bd5 0xbbc30b41718baa))) (q (q (w 0x16fc22c8a3e85b3 0x414336875c85df 0xc8c3b34459945e 0x1ec43fe46178fa2) (w 0x69419189b68ebb 0x18b6316809a8ecf 0x13aa3d8c73f0795 0x160443f4495892a)) (q (w 0x245c1d686b88fa3 0x28561b88a609417 0x1be230dc3530c35 0x134463b4a1d909e) (w 0x22c43cb445588aa 0xcde19b86928f2f 0x170c3cdc9870f35 0x1e840318796943f)))) (q (q (q (w 0x1e5e50f879b0a02 0x1e6e0fa833505b9 0x11823d0c85b0d25 0x1be403d44618b6e) (w 0x1142e8485b818e 0x10ac044895d017e 0x7141b681e4817f 0x112c06441e5865a)) (q (w 0xedc6178264943f 0x6e40428a6302be 0x1e463c8869284cb 0x5aa081c1030d25) (w 0x1e7a511c5670286 0x13644fc47978f2e 0x127624e84ae8f3f 0x1a4a257c4b312d9))) (q (q (w 0x211c34940f781ee 0x67c0ba819c908f 0xb36166869282eb 0x23124fcc37d11ed) (w 0x2332462c1a501c2 0x21bc15c895d032a 0xae61a08692832b 0x1a4a0f9c1f30d25)) (q (w 0xb7434941e983d2 0xb86170869285bb 0x1a4a16fc2df0d25 0x3f43494335866a) (w 0xb8e171869281fb 0x1a4a172c2e50d25 0x3bc34940ff81fe 0x3ae075869281df))))) (q (q (q (q (w 0x1a4a079c0f30d25 0x7b43494105820a 0xb26164869283db 0x1a4a1a0c2d30691) (w 0xcbc34942cb8596 0x7be0f78692865f 0x1a4a0fac1f50d25 0xb4c0fc41f783ee)) (q (w 0x7fe16981fe83f3 0x1a4a16dc2db0d25 0xd0c3494345868a 0xd2648f86928687) (w 0x1a4a310c6210d25 0x239c34948cd9256 0x247e4f0869291cf 0x1a4a495c9310d25))) (q (q (w 0x278c34943318662 0x25764eb86929263 0x1a4a4e9c9d30d25 0xb4c1a749c99392) (w 0x275e5168692869f 0x1a4a4f0ca0f0d25 0x1f9c34947bf8f7e 0x278e53c86928fcf)) (q (w 0x1a4a207c40f0d25 0x2b3c34949099212 0x26164c28692941f 0x1a4a4f5c9eb0d25) (w 0x2d3434949239246 0x21ce4398692945b 0x26b2455c8ab0d25 0x2ddc34949ad85a6)))) (q (q (q (w 0x28e65b58692945f 0x1a4a51fca550d25 0x22bc3494a4196ba 0x27164e28692915f) (w 0x1a4a521cab70d25 0x53c3494a47971e 0x12661698498829f 0x1a4a524cb690d25)) (q (w 0x28243494a4b97f2 0x29365f986929413 0x1a4a528cc1f0d25 0x27643494a5597f6) (w 0x107e20f869293b3 0x1a4a3c0c2d30f01 0x13dc34940c5818a 0x1e9e3d3869289ef))) (q (q (w 0x1a4a3b0c7610d25 0x11ac34945958b2a 0xee169803a88d7 0x5fa0c4c2d30311) (w 0x141c349417f85a6 0x229645286928a0f 0x1a4a111c2230d25 0x2b94349426f84de)) (q (w 0x89e113869294af 0x41a184c3090d25 0xf74349410785a6 0xf76480869285a7) (w 0x1a4a480c9970d25 0x27bc34943298652 0x22b64568692932f 0x1a4a494c9290d25)))))))) (q (q (q (q (q (q (q (w 0xbbc349417182e2 0x116622c869285df 0x1a4a3aec75d0d25 0x25cc1f346938f36) (w 0x1941e9479b8472 0x171c4d687fe87a7 0x16cc2048512935b 0x261c3ff44098ad2)) (q (w 0xb2c2e049ef8b8e 0xcbc17145c18bb6 0xab43bc432f8596 0x176e45e8a26855b) (w 0xd3440183910529 0x2cd43c9429584a2 0x113c58f845f019e 0x11fc067c7e9098a))) (q (q (w 0xc5e18b89d08723 0x258a3c9c209136d 0x18644dd480381f6 0x258e34a86991096) (w 0x258c3f089411779 0x18340d686b50d72 0x26de252849f096a 0x152448b89bf1909)) (q (w 0x24841aa8bbd0cd6 0x23843f089410dde 0x18340d689b71276 0x2d8452d4549896a) (w 0x238443586e5064e 0x1bbc4a0863d0c8e 0x36c64248e18c1a 0x8c443b8062936f)))) (q (q (q (w 0x1b9441d89b51072 0x258c213864711c2 0x23864db87f3105e 0x17fa4b1c1bd15f5) (w 0x2c022ffc5d9099e 0x26ee2f68b1f167e 0x2c0423c85150285 0x216a28ac44f08fe)) (q (w 0x2c14403485b889a 0x1bbc4a0837693a3 0xdde0d6860d0fc2 0x25a2513c3b9148d) (w 0x27bc3ae4969859a 0x201c4c3877f1322 0x16523aec9d10e9a 0x182448245958392))) (q (q (w 0x114c22884e2920b 0x13602685a489c7 0x16962b581f50a25 0x2462112c2251819) (w 0xb5a48cc42701b6 0x193445a816d0032 0x5b60fa82e28033 0x15da523caa30ca9)) (q (w 0x21453e4577887a 0xce444f4a599472 0x5c60b887b294b7 0x1b8a05bc993016d) (w 0x10945384a61897a 0x16dc4398756884b 0x2702533c77f0bd2 0x2d2c4768a3d00b2))))) (q (q (q (q (w 0x1a5438e89fb028a 0x1a3442886290c8a 0xd6408982e70d8e 0x1dbc1ac82ed034a) (w 0x44c41787db1076 0x21c440389c5004e 0x166533877f0402 0xd644c88a551075)) (q (w 0x2ae441d4a679696 0x1a54089899114aa 0x189c013831114ce 0x5e402c83450bea) (w 0xe9a02cc5e70402 0x21cc22c890902a2 0x1f6a02cc0590916 0x1ea43b7415184fe))) (q (q (w 0x1d5c22389370226 0x20a42d481850dc6 0x5e626f83fb0f02 0x11665638c2717c1) (w 0x11bc39b84ad17b1 0x1a3431e86c90e02 0x20ec1ac8b590e26 0xf0c3b78c6b08b2)) (q (w 0x1d5c41481130f52 0x9fc0bc848b0076 0x5e413f880682f3 0x166100815100b2) (w 0x16602c80630bcd 0x18820a8c56d0b5d 0x3f433684650df6 0x19a434a41799202)))) (q (q (q (w 0x18e03b806284ff 0x14cc29d821f0f2d 0x24cc30e8786843f 0x1cc03687f488b3) (w 0x404132446f8f2e 0x10fc350801484cb 0x29343cb40158d72 0x179e03388f48b53)) (q (w 0x17d6085810f0c21 0x1a0201fc03f0231 0x26b202ec0e300ba 0x260406a46118462) (w 0x261c065462780d2 0x1ff44e8874d0c22 0x28043dc46119322 0x51c0a086a500be))) (q (q (w 0x1e5a0a0c6450dc2 0x184630886698efe 0x201a336c60d1299 0x9243cb468d8c22) (w 0x1a860ec82dc8493 0x1e5a160c2c10f2d 0xb3417041ef83de 0xb2c45940eb81d6)) (q (w 0x1fd21cbc39d072e 0x282208fc11f0252 0x4a64c78a3915c2 0x107a1cec54f0f2d) (w 0xe5e0e082e5072e 0xe5c19a886f0651 0x1e5a0e0c0fd0382 0x15443cb406f80de)))))) (q (q (q (q (q (w 0xcd624787968653 0x16ba1cbc2091225 0x9143cb448f8ad6 0x1ebc4d08910848b) (w 0x153e29f8bcd0b0e 0x14aa2a8c9931029 0x19c2364c113170e 0xe1c1c68355053a)) (q (w 0x2002338c6ef1736 0x31643a746fb9326 0x2fd43bb477f9776 0xb24473892b03b2) (w 0x48c07e86208eef 0x1c7c0d9872e8f03 0x6bc0da874e8e5f 0xd2445989e69003))) (q (q (w 0x3bc4668089001e 0x25745fa837301fe 0xb24423862105ee 0x279c31c8348801f) (w 0x23344918089056a 0x25745fa80ff1496 0x6cc423862105ee 0x5940d082c9001e)) (q (w 0x3e3c088010e5e 0x23340128ae905e5 0xb7c170808517ea 0x292c36b82b59256) (w 0xad231cc1650592 0x18e40d98b1501fe 0x1cbc0078133025a 0x1e040d082c91002)))) (q (q (q (w 0x854143885a801f 0xde417980a30266 0xb2450742b58592 0x6843c0800f056a) (w 0x197445e8598856b 0x14dc1508203046a 0x7643a8879705e6 0x239c4e987bf17ea)) (q (w 0x1d3452586d71256 0x1d4c09b8133025a 0xb243ab871f1326 0x4b615a81650f02) (w 0x4b40d789910e6d 0x1882007c00f056a 0x1d5a007c00f0206 0x1dfa096c76f034a))) (q (q (w 0x1e04007812d1322 0x8d615e8272801f 0x3be0ab80ef0301 0x3d20cbc09d032d) (w 0x170c35b40f58396 0xad658287f484e7 0xfcc1fc86bd0dc5 0x1fd21f7c6bb07de)) (q (w 0x1afc1d183a70dce 0x9c30843a387de 0xfce2ee845487df 0x110a1fcc3ed0f45) (w 0xdbc5614443838e 0x11562aa85ce86df 0x25c229bc5551505 0x12cc4a9455586b2))))) (q (q (q (q (w 0x6607280188b9f 0x64a072c3370559 0x93414a42ad8202 0xb5615082d4852b) (w 0x1e5a15bc2b70f2d 0x15343cb41e983d2 0x150e2a187968a9b 0x1e5a2a3c5470f2d)) (q (w 0xaac3cb42c38586 0xaa615487968557 0x1e5a03bc0770f2d 0x1cc3cb407580ea) (w 0x1b6036879680e7 0x1e5a0f6c1ed0f2d 0x85c3cb4215842a 0x86610c8796842f))) (q (q (w 0x1e5a10ec21d0f2d 0x7c43cb41eb83d6 0x86e10d879683e3 0x1e5a120c2410f2d) (w 0x90c3cb4247848e 0x8b6118822c8487 0x8aa114c2310451 0x8c40fe422b8462)) (q (w 0x7e611881f883fb 0x1f20ffc23103fd 0x8c4163407d8462 0x1ee118807a858f) (w 0x1fea118c1b311c1 0x7bc287461189b2 0x18e62e283a28a1f 0x107a35bc28b0451)))) (q (q (q (w 0x153428746bb8592 0xe8c4c382728a1f 0xca448342738fea 0xe8e51e859e8653) (w 0x90a35ec45308c5 0x126a35fc2b703d6 0xb0c50f449b8bba 0x1b5e2a685ac8bbb)) (q (w 0x1b9e4178993104d 0x1d4a397c57d0a39 0x9223c0c993160a 0xaac1294797856e) (w 0x130c53047a3856e 0xedc08084628f7f 0x12143f147fb889e 0x15a41da85129003))) (q (q (w 0x211e16085b2904f 0x16ca42dc3f107f1 0x191463687370586 0x1f6c18e82d70d0a) (w 0x1a1606c84470eae 0x16ec2f28839108e 0x7640f783050b6a 0x14e422388270ad2)) (q (w 0xfb4299885b1052 0x122424583b507e2 0xb042a685b2908f 0x24a439c4470ad2) (w 0x22ce01581f90a3e 0x5f40bb830f1801 0x16ec0148093039e 0xa61b088b30a22))))))) (q (q (q (q (q (q (w 0x15ec1e98abf0a39 0x9b42d7876f0692 0xa415d809104d2 0x211c39b84470822) (w 0x21cc2a287cb0786 0x201c414848b0eae 0x15a424483b51602 0xbec1a7822a8053)) (q (w 0xd7c0c48399020e 0x14442de85bb058a 0x2460e886cd0916 0xd8404881f906bd) (w 0xbfc208808b011a 0x15a401481d10892 0x201c43985450f96 0x122c3ab83b51602))) (q (q (w 0x52014c4891052 0x5cc1f384a1082a 0x193445e86af0646 0x18fc31e86431072) (w 0x36416d8147116e 0x1fcc41784df07fa 0x52048c0690786 0x20fc1f384a1082e)) (q (w 0x193442586af02e6 0x51c31f863d0c86 0x80c63e40938786 0x19940a282370212) (w 0x1a9c18686b30c8e 0x24c06f80db0c3e 0xe9c41c80370646 0x22e423185e508a6)))) (q (q (q (w 0x7640fc82c90122 0x211c28084df07fa 0x1f6c1e187f3105e 0x15143e580690052) (w 0x201c414848b0eae 0x24624483b51602 0x36441c83230125 0x14444e685bb0bca)) (q (w 0x234096876f0122 0xbfc20880810116 0x211c28084df07fa 0x201c41487f3105e) (w 0xa43ed83b51602 0x1224245875700d2 0x17da046c4490162 0x260c11d820b003e))) (q (q (w 0xf0c362865f1466 0x246356885d00d2 0x26a046c5690119 0x18bc35e8273006e) (w 0x1dbc3378103011e 0x20e41d9873b063a 0xc4417e8281116e 0x6bc417879d0716)) (q (w 0x27344cf40938542 0x20ec26689f304d2 0x24c01388390c16 0x20405a80bd0836) (w 0x18c422385690822 0x6bc15080910d32 0x15143e5808d0e6e 0x1fcc423850100d2))))) (q (q (q (q (w 0x201c414848b0eae 0xa43ed83b51602 0x1a1441c408d8912 0x16ec0ec81ef0bca) (w 0x153418285130b6a 0x122c1f883ed0ad2 0x2340148489076a 0x12b408488628053)) (q (w 0x2bdc41f8a750f96 0x216c014408d8786 0x48408d82728053 0x26e28d86068127) (w 0x150c27e81f1129d 0x2d61dc897c8163 0x91a08dc44f15ad 0x48617c82f7059e))) (q (q (w 0x55c0ac8c4b04e5 0x239a0abc19b033a 0x2c1440a417383de 0x5f62d1860082ef) (w 0x7c614e8aef05d5 0x9120b3c06d02cd 0x15fc2fc41218242 0x1084391423b86b6)) (q (w 0xaee4ac847c8503 0x2b1c38384cf0015 0x7a412442cf87ea 0xb6e10b804304a6) (w 0x9aa17ec14314c5 0x297416e402d805a 0xa0415d426b8672 0x151c10c8c0c8577)))) (q (q (q (w 0x14c416385ae85bb 0x23944f942c78ab6 0xc3e01981f885ff 0x50c45384c70f29) (w 0xfec580844f0fc6 0xadc2d9434f88fe 0x1c221ccc54d0ad6 0x240c44043a78a7e)) (q (w 0x1f321f8c58714a6 0x1e2208c82b0a8a 0xb6c1204417842e 0x2c00382728837) (w 0x15c42d74007801a 0x72427a400b888e 0x11fc27a400d88fe 0x31d426580068393))) (q (q (w 0x7ac2b58ae68893 0x15d40f5850c88a7 0x1bc03a86388943 0xd22168c2d109eb) (w 0x4e4524451183d2 0xd0c28841398436 0x14465cd83ea8687 0x1a05fc0bf0a49)) (q (w 0x16943cf4513960e 0x1d4139451b8a9a 0xcbc155841b0492 0x3ac2a680f714a2) (w 0x15b4003407583de 0x2c4447b800681d7 0x106e052800681ef 0x102400384410fe1)))))) (q (q (q (q (q (w 0xbfa204c54d03de 0x20d462a8007099e 0x7a43cb42ff87ea 0x150e0bb874e8a63) (w 0xfd456385ff000d 0xaac10c82468ad3 0xa3411542478a8e 0x15d62e082528ae3)) (q (w 0x3fe07f89db05c5 0x23520b6c2b902d9 0x194c0f345a38596 0x6e00d85f5027a) (w 0x15c209ec19315e9 0xdf43e64047808e 0x2e4c3a586b68327 0x180c2ec800683cf))) (q (q (w 0x1d42262c4c51622 0x163c19845718382 0x1f522b4cb170ad2 0x1c428945718ae2) (w 0xd4458d451394b2 0xe9c00345a58af6 0x2d1a19ec587067a 0x19430a43a7826a)) (q (w 0x5d60ba81068b83 0x1c139808b02cd 0xee428d416784ca 0x7bc2a682428beb) (w 0x11f402580410bef 0x6e40b34041879e 0x59e04585dc8097 0x260cf800902c5)))) (q (q (q (w 0x13f449482190ae9 0x9bc2ba41639726 0x28c0a1800709fa 0x11f40ce84310856) (w 0x296413243cf889e 0x2fc1e744318372 0x9cc59b813508fa 0x113c51c81b90862)) (q (w 0xad205fc92d13c2 0x72c58340fb81f6 0x2c1c20d80c6826b 0x111400342b58372) (w 0xb0c58382b5079f 0x10c610a89ec8837 0x2944b084d718b9 0x15d60dc8137088a))) (q (q (w 0x10e4272867107d5 0x56414244e58962 0x106e0dc841a8bbb 0x9dc34745f980a6) (w 0x16042fe863b0e3a 0x1cda2c0c359096e 0x17e663681470bf2 0x12dc21b857d10fd)) (q (w 0x1b94378841c8afb 0x1b3c2da84a0883b 0xccc41085670bd6 0x164420580068943) (w 0x102e2d985ab0b6a 0x16ce3838ac709a9 0xc4c2fec0e30cf1 0xe2c2bb85f90632))))) (q (q (q (q (w 0x1a7c32386e1070e 0x1b4c38e871b0216 0x124c2588a03106e 0x17fe0d9820f06b2) (w 0x1806468873f1441 0x164436b84450e4a 0xaac5068a310dc6 0x20842a685670942)) (q (w 0x10041fe84050b8e 0x20a42be85ff0ce6 0x1fcc41781650bbe 0xe0c15981b3089e) (w 0x20ec1ac8b490eae 0x2e6c47e45ff8b66 0x10dc2c086d509da 0xd6433984ab096e))) (q (q (w 0xc4c13b85fc8b03 0xe2c2fc85770632 0x1a7c32386e1070e 0x1c7438d810b021e) (w 0x12c450186d30d12 0x17f61ac81b30926 0x1b8c53f83cd0c01 0x10e4300ca0d1462)) (q (w 0x17f42c083fd080a 0x20bc0b285df0bfe 0x20ec0d9844f0fe6 0x1d5c1c185b30566) (w 0xf0439745ff9692 0x4dc12a8c3a8783 0x180e4178387177a 0xc645cd8bbd0fa1)))) (q (q (q (w 0x151c301c21d0c06 0x1a7c45e83c11052 0x1aa427686e50db2 0x12ac25b84370daa) (w 0xf063f9882f0ce6 0x15dc18c83130b3d 0x1a7c37083870716 0x12c4501871d0e36)) (q (w 0xb0c2ba804a8b3f 0x10f446c404b8d82 0x12c2bac73711a2 0x20ec0d984930962) (w 0x1d5c1c185b30566 0x57c63f46079692 0x1b8c1d382730202 0x113c50686c11462))) (q (q (w 0x1f2c30383c107fa 0x6cc0b285df0bfe 0xacc41d8b490eae 0x20c21e0c3830b66) (w 0x12dc27686d910d6 0x180c41445ff886e 0x13b4372869f0bfe 0x12dc21b86d50d52)) (q (w 0x160433984ab0f96 0xf8a255c7f3105e 0xe1c28c86990d5a 0x28ea28cc359112a) (w 0x11f4497850b0066 0x234428c88410b6a 0x16442d684450e4a 0x208425085670556))))))))) (q (q (q (q (q (q (q (q (w 0x1d5c22788290a6a 0x14cc2d9883b1692 0x146650686e31462 0x13fc46882030f61) (w 0x1b8c28c8a7f079a 0x113c1ac8a0d1462 0xe0c2d982b31076 0x14cc5a487570366)) (q (w 0x164421085ac879b 0x4dc51886e308fa 0x12842b382ab141a 0x14cc22785351042) (w 0x13fc50686e28843 0x1f2c2108829043a 0xff42028439079a 0x10821e6c3c10a66))) (q (q (w 0x29ec2de830507da 0x9d410a859f06a2 0x14d441084a10ace 0x16cc159883b105e) (w 0x2d243ab81b30706 0x237a210c4930a66 0x9cc126821f0b6a 0x266c41086c11876)) (q (w 0x1b8c2b687fb07f2 0x1084414821d09fe 0x12ac24985fd0f96 0xacc1e08533079a) (w 0x177c1c185b31076 0x2d243ab81b302ca 0x50434e43c18652 0x17a21e6c1ad0cda)))) (q (q (q (w 0x1b5c2da855b0932 0xe0c63f854d060a 0x10841fc8c7e8843 0x15d42b6844b0586) (w 0x12b451884d109ae 0xacc2338b73035a 0x10863b785b30706 0xb0c15b81d318b9)) (q (w 0x31fc2b386d6856f 0x1eac1ec85d10852 0xd042f543d98f96 0xbf435f85d507e6) (w 0x11463f854d0ace 0xf6408383a70436 0x4dc26f842b056e 0x3841e687cb0f56))) (q (q (w 0x1fcc18d83830566 0x16cc41d844f105e 0x114c63f42b78ede 0x151c1a0c21d1876) (w 0x1f2c2108137056e 0x2dcc24180e1079a 0xc6c3f9882f08ce 0x16cc41d83830566)) (q (w 0x50c63f43a78ede 0x117451d818d08f2 0x113c1d3818d95fa 0x16f45fa82f4874f) (w 0x2084413830503d6 0x134426b856d0b8e 0x7ae09b85331462 0x4dc0f58341056d))))) (q (q (q (q (w 0x120c07083cd0f96 0x1fcc417846716e6 0xe0c15985330636 0x6343b785b31076) (w 0x265413941eb889e 0xe9a15bc44f01da 0x3aa0f5c3c103d6 0xfd44348707099e)) (q (w 0x624083811a81d7 0xc6c13f866c820f 0x62619481ea8237 0xc1a0f5c0f91065) (w 0x1b8a0c4c3290312 0x208213fc39307f2 0xf4139896702be 0x36406e8119006e))) (q (q (w 0x18644998955028e 0x1a43f984670cbe 0xbd626b8540807b 0x1b04276803d0db9) (w 0x160433987cb086e 0x1dbc0d987f3105e 0x20e42d982b31076 0xc161c181890b8a)) (q (w 0x112c06c8acb0c6d 0x15d434081b90116 0x9fc410853b03c2 0xe0c2d982b30366) (w 0x25da0f0ca0d00d2 0x6e40458ac108b6 0x14ec13f88208683 0x270c0188aea874f)))) (q (q (q (w 0xd04560818308ba 0xe9c2ba81b90116 0x1fec51d81e10622 0x113c0d98a0d1462) (w 0x16cc15988290ede 0x6242e28839095a 0x1c1c41c40318706 0xc441a041838b8a)) (q (w 0x1c13281e1025e 0xacc0d9857514fe 0x28341d383830e0e 0xff42028600825f) (w 0x12c427084b70ce6 0xe9c383883b025e 0x6244148031141a 0x113c0d987f3105e))) (q (q (w 0xc63b785c51072 0x4be34f864708b1 0xccc36781ff0469 0x112c4bb8acb05ea) (w 0x6e4132808b0ada 0xacc2ba84d71462 0x6cc1c184ad0b66 0x14e43b785c51072)) (q (w 0x1ea045c0310312 0x164415a8433008a 0x57c15880ad088a 0x116506863705fa) (w 0x2740ba886b1761 0x51c51d82730c7a 0x4ec06c810101e2 0x1160228c7e815b)))))) (q (q (q (q (q (w 0x2b463184390609 0x4ec2ba804501b2 0x1a43b788390366 0x60c159883b0a72) (w 0x171401883830116 0x11439b40ad8312 0x191c0a380d905aa 0x19cc2028bb70d66)) (q (w 0x2b425884e1096e 0x22c0c1883b0566 0x6241c180690a72 0x171441c87f3105e) (w 0xc43b781b30276 0x7643d988208063 0x6cc03486810656 0xdda022c0e10636))) (q (q (w 0x1a7441d82b3083a 0x51c32286470b66 0x20bc1c180690a72 0x11441481b30fe6) (w 0x129424f831b01c2 0x171441c81890062 0x2b5422b87ca8063 0x113c2d9883b05ea)) (q (w 0xc6c2e38821035a 0x11641c8b490ede 0x9cc02282cf0565 0x117415b80ed1052) (w 0x113c5b9883315fa 0x20e40c4838308ce 0xc601887570b8a 0x16d4497830f0a15)))) (q (q (q (w 0xc2022c567012e 0x2bf408340319162 0x264c22784811296 0x1162a580448117) (w 0x262c0e4817b1375 0x93402285c7101a 0x26e4018832918d6 0x213c00540ad8062)) (q (w 0xb1c2eb82530ab6 0x111c45b85e50932 0x264c40080070ada 0x22a005c9a901d6) (w 0x157440640eb815a 0xe0c00540f18b8e 0x3c419a80f11372 0x2e01880ad01d6))) (q (q (w 0x6f42c18963000d 0x3ae22781ea815b 0x2052078c07702cd 0x41e005803108fe) (w 0x1e541fd87e3000d 0x131c083830702bf 0x2e0058031102a 0xc604b85670815)) (q (w 0x11f2083c2a917d1 0x50c17a8a3b0502 0x25c5d585d50772 0x22d422785670e0a) (w 0x69c03481470c7e 0x1dbc0b3cc7f01c2 0x2c3ed8815110a 0xc20bac8b10eae))))) (q (q (q (q (w 0xb0404b854d0baa 0x2c3ed8031865a 0x5d6458817518fe 0x5ee3d68a010289) (w 0x62639b88d10f31 0x5d64588175060d 0x78625e84c30ae5 0x7ae33086af0f35)) (q (w 0x1f6c0ffc201060d 0x9960ba82358016 0x111c27d81cf0115 0x121440080b7000e) (w 0x2cc4647826502ea 0x2e005817504ca 0x11740a1811f08f1 0x16dc2ea8b7315fa))) (q (q (w 0x31fc09d8467012e 0x1dba045c00b1072 0x205404584a701d6 0x8d4005813b08ce) (w 0x2de2a58c8e8117 0x2e0058b050115 0x22e183803118fd 0x3ae17c84310729)) (q (w 0x1cdc468843d1271 0x5d653e86e2823f 0x60e41d84d90305 0xc6c3f9882f079a) (w 0x1d5c3b780e10fb6 0xacc2d98838846b 0x1f6c11a82658c1e 0x13ac3528718846b)))) (q (q (q (w 0x1a7437288c50fc2 0x18fc3228647116a 0xe8a140c31b0366 0x23143f0838d06aa) (w 0x193443586830d2e 0x3340b7864b0c9e 0x51c01c805f0232 0xc6c0d98281139e)) (q (w 0x1c1a01cc0e10da2 0x1b9441c84eb095a 0x17e00586470b8a 0x2c23380390305) (w 0x1f6c13287f3105e 0x1d5c045876f046a 0x10e42884039902a 0x23b4277847504ee))) (q (q (w 0x1b944658a03070e 0x191c428886b0d3a 0xd640d9863d0c8a 0x1b8421c84ee819b) (w 0x23fc500869d1456 0xd640d98ab5070e 0x10e462f863682df 0x13bc23a87370962)) (q (w 0x1fcc41780d309d6 0x28f40878a46846b 0x21ac4768aa51196 0x1b9436c869f0c52) (w 0x5bc18c8313046a 0x17e406c80e301ba 0x3342e28839141a 0x6cc3f9882f0016))))))) (q (q (q (q (q (q (w 0x99440a87db0306 0x12a0c1c8150fb6 0x47c183804b941a 0xf8a13bc1b30016) (w 0x191c35687b7007e 0x34c21e86e50dba 0x119c025873711a2 0xc1c53987cb0fe6)) (q (w 0x9dc06c80e301ba 0x1f2c40a87db0016 0x1d5c04580390306 0xacc17f8838807f) (w 0x60c3e5803f0c1e 0x1f6c40a87570072 0x7943ed40398116 0x171441d88390502))) (q (q (w 0x47c034814700be 0xe43f9882f0016 0x1d5c0708815034e 0x2214183403f8ede) (w 0x20ea025c7db007e 0x13bc2d9843709ca 0x171434e86e51072 0x21140a386450c8e)) (q (w 0x1fcc417800b00d2 0x20543ab804b0366 0xb41dd404b8072 0x24fc19f889f14c6) (w 0xb63ed80d9060e 0xc4c34e86e10469 0x5bc4a284590632 0x6cc3f9882f019a)))) (q (q (q (w 0x13bc23a84e480bf 0xf434c86dd09d6 0x20ec02f87cb0d82 0x1fcc417800b0b66) (w 0x37401683070366 0xfc02580d901c6 0x2e01c88150eae 0x1dbc3ed8167060d)) (q (w 0xb63ab88150072 0x2c016838304c9 0xcfc45d402d902a 0xb618387db005a) (w 0x183c15987851071 0x2c40a802d0706 0x16fc02382fa8017 0x2152016c42b0f56))) (q (q (w 0x7840af403986a2 0xc1c005803d88fe 0xb40ce400b98fe 0x2dcc227818c807f) (w 0x2e233800b0276 0x11e29380f50fe9 0x8e201fc137007d 0x1392025c205147a)) (q (w 0x1714415405f8c82 0x9043da82488117 0x211402f8146819b 0x24e421b80690366) (w 0x17e30680690366 0x1b8a005c8b10015 0x19da069c75f0052 0x6c40c440dd8052))))) (q (q (q (q (w 0x11c440340e38e6e 0x2b1c371411f8016 0x47c25a883b0be2 0x1dbc1fd80e1034e) (w 0x80444288150922 0x1f6c3ab800b100e 0xa1404f8bee823f 0x258437c8c030fea)) (q (w 0xc1a04fc445014a 0x201c41483c3023e 0xfb44ee411f8016 0x1edc4218ad282bf) (w 0x60e01d830682cf 0x47c0c6c00b100e 0xc1c16080ea823f 0x44c3e583690212))) (q (q (w 0x201c3ed8757023e 0xeac5d540eb8016 0x208445a86af10ba 0x51c2e3863f0c86) (w 0x22143b780e1034e 0x1a400588070fb6 0xc1c41480eb0eae 0x7fc40a40eb831a)) (q (w 0x21b2075c7db01d6 0x1fbc0a387ad1366 0x43407081b3096a 0x2b1c62b411f8f52) (w 0x1fcc013811f1076 0x1ea408987cb105e 0x2c403875701d6 0x85417c411f860e)))) (q (q (q (w 0x2f042508c0306f2 0x256a0c6c5010a9a 0xad40648b0712ae 0x8440dc843508de) (w 0x634410853501c6 0x201c01383c30fe6 0x2432071c7cb169e 0x1e8c19985d706e6)) (q (w 0x12d43e580e30556 0x38e0d988070cb2 0x20e4071837f1075 0x14c20d88d081c7) (w 0x12442e280e2831b 0x47c3b780eb0016 0x106a071c757102a 0x38c41441e188de))) (q (q (w 0x38e00588070306 0x10041f585651089 0x4bc36541838872 0x237408681830f4a) (w 0xf0c25a83c51092 0x6cc03485390b9e 0x60e62a8870825f 0x47c3b7812f1076)) (q (w 0xec41485450f96 0x20bc3f98839004e 0x1d5c00580eb100e 0x1182071c0e3102a) (w 0x1714071411f8772 0x18740aa801881c7 0x2ef425c83550c92 0x1a745e188c51076)))))) (q (q (q (q (q (w 0x18fc32287cb116a 0x3a40898111021a 0xc6c07087a907a6 0x20a4013882f0fe6) (w 0x6bc46888070076 0x2c2568bd90e6e 0x66075875701c6 0x1dbc309896308f5)) (q (w 0x20e425680e30032 0x556361863c8033 0x263c2ad8151181d 0x113422182c317b2) (w 0x51c39b8053038e 0x1f2c5e1815507a6 0x4b407087a90226 0x38c3ab80eb0ede))) (q (q (w 0x20e401d88290786 0x54600c800b100e 0x7fe60786130dc5 0x2b1c63486ed1075) (w 0x16bc2a6857b1042 0x7fc2b6890f088e 0x544635815f0556 0xec41480e3004e)) (q (w 0x6400588071072 0x3840aa814682a3 0x2c403876f025a 0x2082075c75701d6) (w 0x2ce45c680290b4e 0x57c1bc81ff0ada 0x1f2c0758c6b037a 0x640a880690a8a)))) (q (q (q (w 0x20e401d88290786 0x38c3ab800b100e 0x24b405640198b8a 0x2b61bc8b0c8077) (w 0x38e1be896301ed 0x2472075c3551769 0x620a8c79d0c82 0x171441c87db0abe)) (q (w 0x12d450a883a82ab 0x13d40a5415f895a 0x806211863683ff 0x8161e1853911b9) (w 0x28da108c86f02ad 0x12d408d4235855e 0x6d447e85768237 0xb5c07383e284cb))) (q (q (w 0xf0c5ce867f0d56 0x14f462483e081cf 0x23e4109865b0de6 0x39c414852f077a) (w 0x14042a6824303b2 0x114423183ab0776 0xe041458085086a 0x9d4083898f0836)) (q (w 0x3c403b820104a2 0x99439b82c30c6e 0xd6417384b50276 0x2d6c08b81150212) (w 0x1dbc0db883901f2 0x2c40384df0236 0x20ec0aa83830566 0xa6c32a40e78032))))) (q (q (q (q (w 0x18a45ce838b1196 0x15dc37286d90d3e 0x13d420d8737036a 0xc64189858512ea) (w 0xd6425a80e70622 0x6dc07c8b5b022e 0x201c417811b0ede 0x5541c182b30016)) (q (w 0x1eca073c0191076 0x3d4031824d03f2 0x6dc07c814b0c6e 0x1cdc48d857681e3) (w 0x39c5f1882901e2 0x2d6c084811b0ede 0x12d41c182b30032 0x20ec0aa8359100e))) (q (q (w 0x39e2e2800b1072 0x87417b82d10241 0x3b407d40f18a8e 0x31c0a5809d01db) (w 0x1cdc21a81bf00ee 0xe242bb84ed052e 0xacc5ce86950db2 0x31e41d84b50706)) (q (w 0x6fc03b80ed0295 0x2e7436c85770e6e 0x31c1a882f90436 0xc6c09180f11052) (w 0x5541c182b3035a 0x2c403883b096a 0x1de00c80e70f96 0x48c0db86c103fd)))) (q (q (q (w 0x6407387cb01f2 0x81203bc0770ede 0x201a063c067087a 0x3b641d800b1362) (w 0x1a9419384af07d5 0x6b434a86d90ce2 0x15dc445880481e3 0xc9c25786fc81eb)) (q (w 0x21ac0d684b50d4a 0xefc47440fb81e2 0x19c437f84b50506 0x1b9434f884b10d6) (w 0x20bc07880ed01f6 0xe0c15980770fe6 0x201c41d8155035a 0x1c463340ed8016))) (q (q (w 0xaf4583817481e3 0x6407c8c2f02fe 0x41e1bc86a281f7 0x3ee0aa838301f5) (w 0x94c04e81591131 0x21404487f517ea 0x3c4083863701f6 0x2f9c09180f90d82)) (q (w 0xacc00c80f50e6e 0x1f2c41d84b50706 0x137c005880701ce 0x3b43b7815500ee) (w 0x15dc150847681f7 0x204033843d036a 0x6dc11981870e6e 0x20ec25a83830566)))))))) (q (q (q (q (q (q (q (w 0xc4403b80e70f96 0xc7441c80f9100e 0x1dbc005815501f6 0x31a040c01901da) (w 0xde42114107836a 0x56431b80f1109e 0x48c0db85850302 0x20a4083873701f2)) (q (w 0xc4418e88390102 0x1dc076876f01f6 0xe0c15984df0032 0x201c41d84b502aa) (w 0x1de07387cb0016 0x1de03b885f060d 0x2060d684a71111 0x2fdc1d488f104a5))) (q (q (w 0x251c271858f10ee 0x2b1c2e981d51886 0x26405d40e791d6 0x12b434d819d0c66) (w 0x10f415080f5100a 0x301c460409980ce 0xc1a05dc1c30916 0x6403b8815030a)) (q (w 0x14e41e183968033 0x38e26680e280ef 0x1d4202ec1df00b9 0x27443a640ed960a) (w 0x3d64ce84ea81e3 0x3e6251843911b5 0x20b207dc6ab14c9 0x24434c411b8a8a)))) (q (q (q (w 0x6400589ee8123 0x1c0a182608243 0x48e4fc837d163a 0x620aac24d0199) (w 0x16d449741758cd2 0x22142ce417f812e 0x22143b1419d8fae 0x4ec0ce85450f76)) (q (w 0x13e4003419d834e 0x122459c8c750892 0x264c4c3878283ab 0x261c64841df8032) (w 0x48400c81df0a8a 0x152402f41ff82ea 0x75202fc0e10636 0xe3c5224201837a))) (q (q (w 0xbdc17c85b906c2 0x424508862b0406 0x26340d08849018e 0xf0c03481ff130e) (w 0x2c1f7812102ea 0xd1c02242058032 0x84e2b380190bda 0x10d43948a070089)) (q (w 0x1d9449e8579018e 0x5d429c854b0426 0x2c1f781210786 0x8146478019040a) (w 0x1160ef8121096a 0x12d4424810913e1 0x1a431582030786 0x23ec3c58720840b))))) (q (q (q (q (w 0x8140d081b1034e 0x7fc00c898712de 0x1144d3812102ea 0x261c641404583be) (w 0x81600c81ff0d9a 0x8143e980b712f5 0x1144dc80450032 0x17c09740458032)) (q (w 0x213442e405f8c1a 0x297a05bc39f0742 0x17a097c5570dd6 0x183405b812f0b8a) (w 0x1ad202fc539096a 0x1a7442e878707fe 0x51432186450d5e 0xf0c29c80690dd2))) (q (q (w 0x3a205bc4bb0972 0xc6c514805d01d6 0x1da2075c06901c2 0x5d42a5821312f6) (w 0x122459d412f8032 0x3ac097880d0ed6 0x12b405b810d0222 0x5d40ef804500be)) (q (w 0x6400583ef0242 0x2034100876a816f 0x212408680eb025e 0x1a41e180b7078a) (w 0x5d40ef804500be 0x6400583ef0242 0x112c003400b8b8e 0x171c0ea880c816f)))) (q (q (q (w 0x2c0d081a5025e 0x77c022805f0032 0x16aa005c12102ea 0xaf42b580890e1e) (w 0x2c4dc40eb849a 0x77c022805f0032 0x25ea005c12102ea 0x4be00c87e51642)) (q (w 0x20442e380a11039 0x11402f812f0016 0x77c090801902ea 0xc3423686a68017) (w 0x190c42586af1466 0x171c02e81470c7a 0x14e403480e1034e 0xd9441140458786))) (q (q (w 0x171c4c387d5104a 0x1762e2800b0032 0x27e40038ac70115 0x20b40ff837d163a) (w 0x17e00c89930016 0x4fa022c31b0089 0x209402287730426 0x17c0ba805d0016)) (q (w 0x11402e408b8242 0x116090817500be 0x224a070c8770ee1 0x40445481f9086a) (w 0x1c091882701b2 0x64c4fc8b1d0286 0xb9c2a580e10426 0x640ba806903fe)))))) (q (q (q (q (q (w 0x208c0c1876a81c3 0x6cc02281ff01c2 0x17c29c83c30b8a 0x22c090817500ba) (w 0x12b404d40458b8e 0x11a428e85210212 0x191c42588bd12aa 0x21741be86b30d56)) (q (w 0xf0c022839f0ff2 0x4840d9805f0a72 0x17400581ff02ea 0x20940508818808b) (w 0x26e4563881280bb 0x7fc005804500ba 0xdd2005c5c70032 0x116588858d1206))) (q (q (w 0x642e3898701d9 0x75c274400b8016 0x1abc45e86df18d2 0x129c21e83e70d56) (w 0x71439e88e30e3e 0x6841e185390e06 0x1b1c0d381408033 0x4c428a405d85ce)) (q (w 0x51a02fcb01163e 0x2022032c0650362 0xfe4003408b8d1a 0x28660880068137) (w 0xc9c554896d0d69 0x3b60d680e18d4a 0x178a080c30b0935 0x10e425183e1080e)))) (q (q (q (w 0x48e1c98a228243 0x11042c9804503cd 0x2e72022c7af0a7e 0x4be45e852303ae) (w 0x3262098cbf514f5 0x133401d413f89ae 0x13241f889c68077 0x1dea0a0c33d0882)) (q (w 0x1e2422f41758916 0x1774129418388ca 0x294222896117ea 0x25d456080068327) (w 0x2fd40cb827283af 0x56c6178089010a 0x16ec13840858d82 0x21426e814310c6))) (q (q (w 0x15344e4892e810b 0xdda044c00b03de 0x18820adc0ed047e 0x2c455412b8256) (w 0x2c1a285ea832f 0x77c1a282ee83bf 0x3f404441f98016 0x2e5453540898016)) (q (w 0x1b3c0db80ef0b16 0x2892077c00b068a 0xd6425a80270622 0xc5463041ff835a) (w 0x94c252849f063e 0x175c5098a250dc6 0x6b40ff85eb0baa 0x5ac1da80ef0ede))))) (q (q (q (q (w 0x14fc27e89290f66 0x12d409d87491052 0x1b9c01383590ace 0x3be005808917c6) (w 0x52c32e80530eed 0x53c08e81bf173a 0x20a408387370a72 0x41e00584b50446)) (q (w 0x3f458280ef0f96 0x2260058089004e 0x22458288771075 0x7e4055408993a2) (w 0x117c43288030fce 0x5dc245818308ca 0x22600580fd0112 0x65c0448c450fb5))) (q (q (w 0x22600581c1122a 0x94c055c00b0b45 0xe4c16e850f0286 0x3be00584fd1252) (w 0x2f34058865702c5 0x17da058c00b0e96 0x2c155821700da 0xb4c079827280db)) (q (w 0x2c164813902e6 0x275c2df82e2823b 0x53e0058103068a 0x2c2b381710245) (w 0x1a4406181d28247 0x1ec11589e1050e 0xb402685d104e6 0xee417a87ab007e)))) (q (q (q (w 0x4c45fa8137089e 0x298c016c00b0592 0x116c17a8b34807f 0x3cc0828273089e) (w 0x2c52d41638016 0x5c643281de82d7 0x20e20c1c00b04d5 0x2dcc1ce41d38aba)) (q (w 0x7e623380890eae 0x280c352817b0d71 0x37c43586190dc2 0x1a5434c869d01b6) (w 0x1dbc18887e1079a 0x16d42be81df0bd6 0x1534077892f1052 0x1f6c0d983590ace))) (q (q (w 0x47436381ef105e 0x12041ce41ff8016 0x20ec15981fe8403 0x47410087cb0ad2) (w 0x41405a411d8016 0x74c08e81f8816b 0x2052018c1d30062 0x804018803d807a)) (q (w 0x2dcc597403183a6 0x47623380890eae 0x76431389c11129 0x14e440f829905ca) (w 0x6cc10483cb021e 0x7e6005806906b2 0x36431388a10d41 0x7e600581b303f2))))))) (q (q (q (q (w 0xf3433688cf0035 0x27143b781f90622 0x140410483590796 0x6cc03487f3105e) (w 0x20ec2b3811d0fb6 0x20a429c85690566 0x2c01881d30246 0x278c0b6802c83f3)) (q (w 0x137c04481ff8206 0xb2401881d30246 0x80600581f90f96 0x224113802d08c5) (w 0x48c26f8031089e 0x7e43e582c903a6 0x1a940ad402d8016 0x1b9420e804b064e))) (q (q (w 0x191c43586610d3a 0x14e431e86430c8a 0x51c06c802c82b7 0x20a4100876f02b6) (w 0x15a4091883b0566 0x1a43f9882f03a6 0x4743ed81b30062 0x15740e9803d0016)) (q (w 0xb40b581d2805b 0x7bc2a6817e805b 0x5c2018c8390016 0x289201ec00b0206) (w 0x51c4a489c1177a 0x1a7c32389410dde 0x8c44db886d0dca 0x1fcc41784b5078a)))) (q (q (q (w 0x20a208ec1b300d2 0x1f2c198854517fa 0x47441d80e7162e 0x9c2b3803d0ede) (w 0x1d5c26f84910016 0x20e401688070112 0xe32091c0310fb6 0x14fc14b88290122)) (q (w 0x164445f85af0a66 0x175406281430882 0x13dc09683110b6e 0x159c520889f012e) (w 0x2243ab87f30a02 0x1f6c0168807004e 0x20e409188150062 0x261c41c816b0016))) (w 0x9240e88416805b 0x7243b08241019a 0x7bc077854d0582 0x18c00b032e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,19949194611138482535448580),(3,14631420108),(4,549711270910478342657527627911),(5,53),(6,15101255873),(7,100609676443681),(9,1261025489527685125),(10,446468079780833630004434696546447553740816),(11,693328631907169929454030012421),(12,2843607742372348159249092380466033415915118616),(13,402911604426740729721984663035303086448661),(16,515044718533180521813973803150),(17,2576128490155799620174094440783916),(19,16979599447),(20,125909182652621),(22,1876092),(23,17047003262),(24,8449622213885586489384),(28,154494201946134),(29,17114603677),(30,139104060375197),(31,38219950105277692025540163981030883369),(32,4645221509601186605065140856848424),(34,9408879935014976536617),(35,74959193782879369924067473),(36,1265581320789745686),(37,7748613367788507216164435339321352),(38,896320791733747847),(43,31133308234798268361678855),(44,1139536065151549495),(45,16711925975),(46,8701470671003929588611250070429716),(47,125909182636215),(49,9335079406134445023319),(50,1261061223655571473),(54,1031420531667165224),(55,84121834545192),(57,79723788017704),(58,1031410636598706216),(59,31133049948863736691630088),(61,684622468900487209),(62,83572548509737),(63,13208364209366676987945),(64,316950432568012044033965170717),(66,345764938486842473916870729496260443799697),(69,14362312790),(70,846825946618403321258921615385),(72,6510911005433887160925144526168089),(73,10268893316),(76,31572410456849037239536117108724465681),(77,127008962724046),(79,41210895595382668150459099492113334417),(80,123709689528480),(83,3210048738393241862152),(85,124259512541371),(86,8301967178909223223446),(87,113260906021007),(88,140203236565032),(90,1031443076353138740),(91,119860794867857),(93,140204377383065),(95,77077470609135694175674420),(96,932333093527847048),(99,316943783476004163571557859345),(101,8412152194057900466201),(102,70126183859674299409661992),(103,140202833805527),(104,38386973832963681350451225),(105,9150616508584295022798),(106,10920936392636995239961),(107,986406527840714899),(110,125909182554260),(112,8215247437956895607509912815665181),(113,140202833535133),(114,7674764375102713897012),(115,17114833079),(116,316932297389292586809755336712),(117,628943666141044521480444158097),(118,8215247437956895607509912815935517),(119,127008962699304),(120,14362001432),(121,10000425012),(122,479138842787895178671453060272098629648412),(123,140202833707198),(124,316950432826279966367222595592),(125,15200585535083080130585),(126,10268876852),(127,6936777500419930759220),(128,1017935576274976955),(129,10537312308),(130,10000310324),(131,337598160849010110827784760230514646327337),(140,25994340335139282386731012),(141,76775275615304244483399705),(142,5030354532742645155452972905504793),(143,1130529415048102021),(144,7708127776743644352674543021113404),(146,17114521753),(147,7969817696441138839687),(148,77076695566629534834950196),(149,968374535467466804),(150,1116978479695929377),(151,124830999570429164877701158),(152,968374537145385126),(154,7563957790077264994440),(156,968374534258720808),(158,631424986422453832832372605068),(159,7933032301282316173457),(160,1148545463832322273),(161,125908712800453),(164,17046904958),(166,1013428675696337044),(167,139102717771933),(168,316941968906529973233212637201),(169,85839452097665674579779596),(170,70126183859674299342553128),(171,67102393526067036201074820),(173,3133428946069060695427555203695940981783502856),(175,9150625498183242604631),(177,125908511400085),(179,4722803383712224559121),(180,96718788354523707256053781),(182,8449410521610939695156),(183,174245675508129184995157689775051839315972),(185,1031424929914322984),(186,17114603673),(187,15033639008),(188,118759537975348),(189,983009018435182895615164170244),(190,1148555359570870449),(193,16980123812),(194,16980385945),(196,5030394147126392041994400043368473),(197,1139536064547356804),(198,9150566931593051709449),(201,62568663457102344116945041),(202,7674714834405355135121),(203,1761433),(204,59243416400319521383055493),(206,5132019137151647744849389979705369),(209,1261023840260243473),(213,12987084341976450179089),(224,12953264180),(230,123709957578897),(234,16711950496),(235,7600905323069748445329),(237,2535558721303479567159450054754309),(238,89464348029149190027550728),(239,139105000063133),(240,9150566931600166232104),(242,16980123793),(243,9408879935012694573097),(244,95118829191208),(245,8620613410834464250672930269503496),(246,90718635196456),(247,125905154768936),(248,1000349247404609903721594560550),(249,95118829854772),(250,125905692565556),(251,125905155432500),(253,38689205310385337116467217),(254,1026915284114505769),(255,313097831262434853073225050356951808376873),(259,16913465445),(263,463901000336613383),(264,67102504206531478458384516),(266,100617059360808),(268,127005338427432),(269,100616522227752),(271,8523413693776159121509),(273,127008962437172),(274,1044962122311000199),(276,819750800901324841),(277,1035923583015108649),(278,1035927981061619753),(280,8052730660229118212312928069328921),(282,9408708775684785545364),(285,14093889002892301967407),(286,4686036005155699957847),(287,14905446628856040898589),(288,1044931881714614312),(290,1044926384022028328),(291,127005338173480),(292,1044931881580167208),(293,307041168527758110209454997532),(297,12483674284),(303,1143985230362370113),(305,12819341489),(307,4722803379867557822486),(311,8449626711987856973876),(313,9798992004),(316,1961803824876260653513014481622999430490919507541960572932),(318,1052357243690982083009507156015),(319,1117019716550607063),(324,9408965495159814340742),(329,127557309030589),(330,5172638442649035714316601402818702),(339,17047543934),(342,1004389038700986501),(345,1144050657679908961),(346,8043717261627418091656),(348,103915459944500),(349,71334556403085101264928918),(351,29319661214925547374821384),(352,12953460776),(353,11879456808),(356,12282388532),(357,12550823988),(358,12013690932),(361,125906027847732),(364,316951037030912844148290879513),(365,70124560519169264784408616),(367,103366039601204),(368,97867541938228),(369,846774597487591476),(370,103365100077108),(372,8782540868951955669640180626825224),(376,4827787959666002072814074915397640),(382,1031444175865364628),(384,2089213),(388,81922609283096),(395,15089999660526313381934),(400,84931761757411104486957088),(402,8523409190731657134287),(407,842263300809064500),(408,139100905914420),(411,106115556941876),(412,139101174472756),(413,140202162528413),(417,1139511322648936488),(418,139100905775156),(420,103366375276596),(421,140203706269883),(423,16980386007),(431,106115154313268),(433,12987084357369814687776),(437,1148539963723669556),(439,140204511338671),(456,17114603735),(457,127008962699471),(460,125908041441320),(461,140200685862964),(466,109411205955716),(472,14093889002891697938487),(473,96718788498638893922623505),(477,125358017388676),(482,423386195876323335),(484,3837386685925652897799),(485,18740379517029239962648584),(486,174245675508129177137102946271066123870228),(487,119860794851473),(490,126458200178887),(491,117661570228358),(493,3800421109945612812296),(494,123709756219444),(501,15053020595190753755202),(503,139104932774017),(507,9408974512256620175567),(516,77077470622648143599534120),(518,1139535514053419196),(519,8412661156898135056436),(520,76170812957718852141391897),(522,1612345848116158543),(527,103366039642164),(530,1044962122311278799),(531,8052809885368284702762095335383058),(533,15436669071),(534,13208332683068834242601),(535,104465886683271),(543,262472305868950137102397882384),(554,4021840609816753848364),(565,1148557009911996468),(569,77078245444445487419154622),(579,16711868569),(583,1071982619355644077),(586,316951037510550711913650044960),(590,38690238350585758451548192),(607,5571380628852807245832),(610,1148541614467678398),(618,1148554259388358860),(625,14161658060),(627,255046176052570540550318596104),(635,16979968052),(641,31433584114150981922660374),(643,118760410341428),(649,5172554243986944112202939708252212),(653,9408870920117192917032),(655,106115154288692),(658,17114325164),(659,84122572824711),(662,479138842808177588275104622598658365685792),(664,1044930230432989224),(667,32946918338680239438708780),(673,15033171992),(674,463918594066292761),(675,15638257704),(676,172881056634404904272801227475779668123673),(678,15638241320),(679,1148544913942167745),(680,15503982688),(681,123709958054086),(682,38386973733881740769042454),(684,38386604798997516859473945),(685,1144045712428351662),(689,1639370194458083372),(696,1026875694917255192),(698,5030569939448559319694338745958425),(699,12987084341976450474001),(714,15101075508),(715,140204511453359),(716,1612345298226176038),(717,7674764365205163180177),(718,8486204919017993150497),(722,140202832945215),(723,57430728741723228793978967),(724,1031427681042202664),(736,163422896224259110650868023305),(743,38689463587332463089942536),(744,126457864577158),(749,15237479035874883067945),(755,316944084526723306034395611153),(760,17114456257),(761,8194885800189954724826600075165725),(762,9408870920112965058600),(763,8449401510561984184360),(765,123709958053911),(767,4722938496653680304160),(776,140202162569366),(779,7896071240446439505981),(780,3449113),(781,14352044306644888641580),(782,1823994134176776196),(783,1842008532686258180),(784,100615381483572),(785,1544805049455853630),(786,31435871731111196889497625),(787,31131869181592187378540564),(788,3547447),(790,1765453937969848326),(791,3318031),(794,3547409),(797,316951037510537185169835950112),(802,3514649),(803,3547417),(808,3547421),(812,38387195238940657437827097),(816,3481897),(818,3547433),(819,1769972931565568044),(820,2039848),(821,1783483730447679532),(822,96718751479049958212427805),(825,307041169708493860410606764060),(826,17047494782),(827,125908578574484),(830,11252991316006586122306),(835,1337638912679927846),(837,968389378672681031),(838,16980295766),(841,1031430429486719028),(847,3547457),(850,12987084341975309352989),(854,3449161),(855,3481929),(856,3514697),(858,14942340130748496445506),(860,14610298737421724516418),(861,103366375186484),(864,12282208403),(867,1491011),(868,767594764003532546839159431193),(873,4722938491703528972310),(880,3514721),(881,136354073264332),(883,876646),(884,31435023104301719850500104),(887,96718788507646093580116000),(890,96718788228417419125006368),(892,7674638256168252850309),(893,136903559790678),(896,1261043631469543441),(897,1581213),(902,3416445),(905,227053312335894),(906,9408969986661927780404),(907,316941969976585257892931043360),(919,13208440771110232514630),(920,1116963634611494999),(925,96718788498638894191026193),(928,4612122911576070422557),(929,38388006751549868503990294),(932,548888),(933,140203236565127),(940,16912449560),(942,1753174),(944,127558717841460),(947,38388006751547118584045593),(954,1013423728363749521),(956,106115557081140),(958,1396149423549374502),(959,1008892088639037473),(960,16710942744),(966,463918594066292758),(967,9298023808193461977243),(968,123709487816756),(969,314474552710671593135073992736),(975,17114521772),(976,103366039478324),(977,12483698728),(978,1540300898462031959),(979,10331000868598607716360),(987,1261061223655587857),(988,65803925516484858459704428342953639965),(990,1117020816129425449),(991,1117016417613045964),(1004,14093889002892771729463),(1008,96718788372538105765789725),(1012,140202833797270),(1013,1148536114761842854),(1014,1013430327178879111),(1015,154488296685655),(1018,136349240836228),(1019,314474552489409746191140593681),(1026,96718788372538105631416337),(1043,127558718431396),(1054,38387453493357689371549721),(1058,316941969976585244696912273428),(1060,28412966809682178847457288),(1061,3383639),(1064,3383607),(1065,106115624304785),(1067,1261089811427696662),(1068,1540300897656692758),(1070,12101528030948404568089),(1071,17114833144),(1072,4095636594410358423596),(1075,31434469571377318393446417),(1077,3383679),(1079,12953575596),(1082,136350247157824),(1084,38688024583643434395549713),(1085,3209981187697835974676),(1086,3137889),(1087,316951037510550711912844738592),(1088,77078282337941882249027756),(1089,140204511518913),(1091,140200014921878),(1094,2596388618047743710802222395031584),(1095,1135012671898640540),(1096,14093889002891697987639),(1099,176475777458214),(1101,1040435979809603719),(1102,136349710721076),(1105,262470492037476332793191841836),(1106,12617670708),(1108,31435023104301719850483720),(1109,14429659188),(1110,139101174423604),(1111,139102919041076),(1112,2040023),(1115,16980222140),(1116,16845930644),(1118,3383655),(1121,140204444491933),(1123,38690238350585758451236886),(1124,125354527137816),(1126,103915527053364),(1127,2629929),(1128,136349105725449),(1129,14698610836),(1131,9408852906269715611783),(1133,316944085707450056183252254728),(1137,83572547723273),(1139,100616321007668),(1142,96718788507646094117044256),(1143,1589841045729558590),(1145,2810167),(1147,17114554558),(1151,316941969976585257893065359392),(1152,100616321048628),(1154,38388006895682650913685536),(1156,14496718900),(1157,140204578291884),(1159,1139538264174731440),(1163,1787965337157812228),(1164,8296488536912743199085680914571289),(1167,1148524020133707828),(1168,10330361346456203501573),(1170,316944085707450056183118037000),(1171,38388006895679900658098201),(1172,127008962355252),(1173,97868145918004),(1174,17114554525),(1176,1148557005885464628),(1178,38690238206452976041852950),(1181,11843386225899334131744),(1184,96718788228411921164140573),(1185,106390195055573523063087129),(1188,1002816059063645395572853194758),(1191,1044961022799282309),(1192,71939646587759314225987749),(1194,1261030437799796758),(1199,1860091655303389209),(1200,7674624745370176069774),(1202,106390195055573522123563033),(1204,707147614802567220),(1205,871608924296951023683682697224),(1209,1071983720074371111),(1210,986391683225854100),(1212,2695441),(1215,96718788498638894392385561),(1217,10920940892388331929625),(1218,12953198644),(1219,2040037),(1220,11806488233050628382752),(1223,936844940499099784),(1224,2040033),(1225,2040039),(1227,103365100068916),(1228,1013430327178879174),(1229,1117010917370028164),(1231,140204511600823),(1233,21103644608692608973194863281422131204),(1234,140202632290476),(1237,314470321470415540720478142508),(1239,138555176222816),(1242,12987070831177568362525),(1243,3468379716619109343251),(1246,127005875388591),(1247,14942159953224739758086),(1248,2150098845719558013830939430526982),(1250,16979828788),(1251,140204511650014),(1252,124805576818740),(1253,12101532540045590077457),(1254,1130533264211607716),(1256,14362550358),(1258,1040449725517127830),(1259,118761349947444),(1260,77078171616918100075774004),(1263,125356540403766),(1264,118208037281844),(1265,118210654609460),(1266,140203370487985),(1268,125357211492416),(1269,104465886666804),(1273,140202632208556),(1274,9298194926832661831741),(1275,855784546461073543),(1276,17114554551),(1277,84628017399257081986621460),(1278,15237587135462763929655),(1279,8191223667918795579534),(1280,14647012062339038109700),(1281,14093889002891899527230),(1282,12101532542244747419653),(1284,1148513574035103796),(1285,2150185509078721655943252760641540),(1286,139102919516317),(1287,97868213100596),(1291,12101532540045589946385),(1292,1396149973036507155),(1293,8781695141208057888974),(1294,7674683292164526555269),(1296,31435023095294520595759112),(1298,38690312124036959078678560),(1299,125908175331380),(1300,316932297315451572267459485716),(1301,119688342092277903713206338),(1302,8301904114219379490868),(1303,100616321081396),(1304,136354408882380),(1305,1540287703248216083),(1306,257506036793998641153001570312),(1308,1148515222295814196),(1309,136353871487108),(1310,1720445434922934319),(1311,16979959860),(1313,109411407282228),(1319,1396146124343336982),(1323,1044961022799355956),(1333,108312969494662),(1344,5608377720134768689176),(1349,14905446628855839596585),(1353,1148548762098712766),(1354,1116978477883990077),(1356,16644866173),(1358,316951036920110768772467654685),(1359,15975456864323064266784),(1369,139653278580861),(1370,38688024583653881769361430),(1372,1860056469454905366),(1376,7564011834922329342097),(1380,1747456585514975276),(1391,16913465572),(1393,14698446996),(1398,154485075001366),(1399,14905446628856175190060),(1409,10330613566177009647636),(1410,2039961),(1411,7563957791726800871560),(1412,140202632265903),(1413,123709957603473),(1414,8301967182757513920662),(1420,125908175454341),(1421,140203706294462),(1430,2576128491667288936085707345477676),(1435,1040453574143393927),(1436,123709555318944),(1442,115457101809195093984813111),(1449,1148541614736162970),(1456,12987084341976450572320),(1459,1148518522240155798),(1465,14563328024),(1473,136903760986136),(1474,252559716987521837668862312452),(1482,1071984270166999175),(1486,227056064118871),(1487,2596405950114434654996334838595609),(1488,2535563670948496279326200072478766),(1489,119688342114800850189107244),(1490,855784546461073431),(1497,12101960385859286278169),(1499,12101532530699741241369),(1500,15089828501747556081668),(1502,14905541226988472623148),(1506,17114603665),(1507,140203236532407),(1509,869295345343234198),(1510,140203236565190),(1512,1216014784571498502),(1513,140204511649982),(1516,15101313169),(1518,972865490711117847),(1520,17114579119),(1521,38387195238940657437827113),(1530,12819292332),(1537,136351724003460),(1541,136349710737540),(1542,1044962122311000230),(1543,136354543165644),(1548,1116984526607818884),(1555,1148554259522642124),(1566,1950128462002315286),(1567,6493961058811382956168),(1570,1139547607807819828),(1577,129757942767783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733475 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x153403a8a570699 0xb9417082cb0016 0xb42ef80fd1392 0x1d5c005807583de) (w 0x25e0e087568113 0x1e4a044c00b0112 0x2742062c323035a 0x2c4b44123832e)) (q (w 0x2c07e804702d7 0x42437089b50ede 0x1fdc369871b0e6e 0x182425a8359168a) (w 0x13ca023c7db005a 0x1c22081c3181e 0x122c07e867707ba 0x48c005804702ee))) (q (q (w 0x35a023c7570112 0x130404d4089859a 0xcdc0eb409b8996 0x25c02340d78016) (w 0x70403a40478016 0x4d41e740758016 0x5ac139806b0252 0x3f451c85130126)) (q (w 0x25e005892d036e 0x48e00588ab01e1 0x10f403382a100ed 0x82444b87e080ef) (w 0xf0c29c85da826b 0x250409088a282e3 0x5c434a870b0d56 0x12cc09a835706a6)))) (q (q (q (w 0xc8c0d68081093a 0x1dc39b80970ede 0xb9c36385390786 0x1f6c307883b105e) (w 0x253a090c00b0382 0x1c5209ac00b03ee 0x4d460587f502d6 0x1d2c0f3853f0512)) (q (w 0x48441484fd179a 0x70407e82e7005a 0x2c23381771076 0x1d441d81230176) (w 0x662023c757008e 0x1b413983b900e6 0xcbc0dc80eb04a6 0x15340f7810313c2))) (q (q (w 0x37c30f406d8016 0x3cc170407387d6 0x2c05a4075859a 0x1acc2f08a9e816b) (w 0xc00e8a17124a 0x1cdc468843d00ca 0x17bc17386c700da 0x1dbc1ac802d0c12)) (q (w 0x3bc41481b3041e 0x234205dc00b008e 0x2ec0a280eb80da 0x11c0d985ef01de) (w 0xd8c5d040bb8ede 0x9f4091ca03070e 0x22f4435869d0dca 0x190c322864710a2))))) (q (q (q (q (w 0xb9c36380bb0c7a 0x6cc2ff8359105e 0xb430480ef1052 0x199c31640bb808e) (w 0x262439d80170536 0x5e34f863511da 0x1c741f185170fb1 0xc00e80170d66)) (q (w 0x1cdc468843d00ca 0xb9c363810f00da 0x6cc2ff85ef105e 0xb430480ef1052) (w 0x2c05d876f008e 0x3bc0758046802f 0x5c0a240658bde 0x1dbc03280470366))) (q (q (w 0x1b9411d8122802f 0x1914323886b0d3a 0x19630485ff0c7a 0xc8c1e680df02dd) (w 0xd640328017094e 0x20bc17386c70366 0x18240778829008e 0x1e200bc815005a)) (q (w 0xa3451d8a3113fe 0x924128836d05b6 0xb0406682410ec2 0x4ec17380170fb6) (w 0x7bc2a68827008e 0x1b8a00bc00b01de 0x17d449687f50082 0x40c19787a313c2)))) (q (q (q (w 0x209c26a844f0ede 0x10600581ef0a9a 0x2bbc0cf825b02a5 0x19443f0897f06a2) (w 0x129c0d9860f0d3e 0x1e3c0cf406d8646 0x9542de852505c6 0x178c2b085630a1a)) (q (w 0x1b4372871106c6 0x10ac28d86f702c6 0x42c087847d1292 0x1b1c2ef85010212) (w 0x3bc227882f05ce 0x7bc2a6882709aa 0x11c0d9860f0706 0x10419184a702ca))) (q (q (w 0x265a036c00b005a 0x13c3fa822f111e 0x177c2fa8a3b08fa 0x1354077844f05ce) (w 0xe0c0f7854d104e 0x13e005802d02ca 0x14c46882c30bed 0x1b40a240798016)) (q (w 0x10402780790366 0xd5c22a404f808e 0x178c3f0836306a6 0xc84386869d0dca) (w 0x13c31f86450c8e 0x6cc02084a70646 0x11c01685010c1e 0xb040aa89a48083)))))) (q (q (q (q (q (w 0x20ec26a80410fb6 0x153441380ef002e 0x2c40a81ef05ce 0x1efc2fd8742802f) (w 0x4b40f7854d104e 0x1f6c19180470276 0x1dbc01682e70062 0x2c40380170f22)) (q (w 0x174414989968063 0x131446b85530fea 0x3bc3df80311076 0x113c0f7854d104e) (w 0x201c00b847f016a 0x63405340178016 0x12443b7810311a6 0x44c0d9813b08ce))) (q (q (w 0x228a018c00b102a 0x1e40a280f90642 0x1b1c3128203041a 0x231c49a882f05ce) (w 0x44c0d9860f04ce 0x9742f140418786 0x1b6c34f870d04f2 0x36c4b287410dca)) (q (w 0x5140098b0307be 0x6cc49a82e70d8e 0xc8c25381130c1e 0x178c1b185368027) (w 0x191c190870d0dca 0xc8c02080130c7e 0x20a41e18031094e 0xb9c36385010162)))) (q (q (q (w 0x231c493883b105e 0x6cc016860f04ce 0x205402380170226 0xc600580748027) (w 0x1d841248c190481 0x7bc018854d0582 0x4c020c7db0016 0xc444ba818c8027)) (q (w 0x1a5431e8387028a 0x44c1ac8713037a 0x20ea027c00b0206 0x20ea027c04f0076) (w 0x1b61a8835901ee 0x44c0278a951569 0x265c4ba81e0809f 0x23203ac00b0206))) (q (q (w 0x1d415c82ed11e6 0x4ec02781a1025a 0x1c4c31e87010e6e 0xb8a03ac00b0226) (w 0xb2c18181a110ae 0x94c2718b0b16a6 0x163c2c68c270812 0x182c1cc85b11076)) (q (w 0x1cdc161844d00ea 0xb4389863d0e02 0x1b402380170226 0x4c2a681ef104e) (w 0x2f6439b40758016 0x1b4c256804f035e 0x20a40a0883b0c16 0x1534413806d00ea))))) (q (q (q (q (w 0x5c08981ef005a 0x1040058013008e 0x94c11282728027 0xbf40c080ab02ba) (w 0x4d44948103066e 0x2c1c984fd0a7e 0x51c343801a802f 0x82429c80650796)) (q (w 0x6cc03482e70d8e 0xc2020c00b06b2 0x2e5462987f50a12 0x2b8c129858b181a) (w 0x14fc13f87610156 0x10441484fd1252 0x40c417802d0a02 0x11c0098791102a))) (q (q (w 0x2ecc23e40418016 0x2e7c17481090d66 0x1cdc21e82a1146a 0x82429c84d9017e) (w 0x183c227801300d2 0x1e4440a81b3005a 0x2c020883b008e 0x176423988d2809f)) (q (w 0x9fc5e6858703ce 0x10441d804f1052 0x2c081801305ce 0x35c0ca813e8083) (w 0x272c1f48737086a 0xc331801d0d62 0x1a417386c70036 0x14e41048791102a)))) (q (q (q (w 0x4243b781bb0206 0x14b200ec00b021e 0x95c1ae80230962 0x12c11c836305d6) (w 0x214443586610dca 0x51c31e86430c8e 0xb9c36385ff0c4e 0x182429c820900d2)) (q (w 0x4fc4b0886e8047 0x1cdc06b80a5088a 0x42400e80230362 0x20540dd8103105e) (w 0x76005876f0f22 0x842011c20915d9 0x11144b086f91476 0x2b0406b8a31014a))) (q (q (w 0x8c3db8737058a 0x205408181bb003a 0x2c3b783370f22 0x7419d883a803b) (w 0x6ec00b401d8ede 0x1043ed801d1052 0x1dbc009802d0a02 0x25242f94017808e)) (q (w 0xb9c36386950c7a 0xef42ed810f0216 0x14e40d381090c22 0x178c1b18ac8803b) (w 0xc8438686e50c36 0x5141e5863f0c8e 0xc8c062883b003a 0x69c034882f0c1e))))))) (q (q (q (q (q (q (w 0x250a00ec209094e 0x198c37083631456 0x51c490801b1402 0x69c03482e70d8e) (w 0x2c30485390412 0x10f433d82a48037 0x8e427780e104ae 0x1984372804b01aa)) (q (w 0x18f4321864710d6 0x69c03482e70d8e 0x512011c5390412 0x1a430480230036) (w 0x9ba00dc4a7034e 0x23dc00381430b6a 0xdc42f888830f3e 0x1f6c00d883b0016))) (q (q (w 0x20bc0168501003a 0x6e0098047002e 0x11f4521808904e5 0x4d42688a3b166e) (w 0x13f4227853f04fe 0x201c00d88290016 0x7610487668037 0x3600e800d0fb5)) (q (w 0x3441d8a3b0fd1 0x5c0098047005a 0x6c40a847f016a 0x290c4cc400d900e) (w 0xc94069845f0fda 0x205423f800d1052 0x2c403844f0036 0x10c1e8852e801b)))) (q (q (q (w 0x111415a401780f6 0x1f6c0b38737058a 0x44c4938609096a 0x141c44089508037) (w 0x10941d282890062 0x20ec3a58bcd03ce 0x162409a80170036 0xb9c01689290a7e)) (q (w 0x4c2a2882909fa 0x124433b88d3000e 0x4ec006846709be 0x6e0058103008e) (w 0xbc431e857b13f9 0x761ac8113028a 0x5c295898f0451 0x75a00bca1b172a))) (q (q (w 0x5c2c58589119a 0x21e40de8737089a 0xb9c01683590c16 0x4d408181130276) (w 0x11441d84fd0a7e 0x20a400d881508ce 0x4c023800d0a8a 0x162400340178016)) (q (w 0x11340e685b1092e 0x28b40c38095058a 0x5c3ed8337039e 0x13f4494853f026a) (w 0x11c00685451052 0x6c40a80dd0026 0x7200bc00b0206 0xb6200dc1a50c16))))) (q (q (q (q (w 0x760d384a70c12 0x94c27181010dc5 0x2144364858b0b12 0x26c49484fd0c7a) (w 0x1dbc29f801d102a 0x4c2a28829002e 0x2c0168047001a 0x113407288528047)) (q (w 0x44c01181a30e6e 0x24a4437801d102a 0x1dbc29f801b0fb6 0x342a28829002e) (w 0xb4023801300d2 0xa459c40238016 0x1a400d88750046 0x1dbc29f801d102a))) (q (q (w 0x4c2a28829002e 0x6e0168047001a 0x79c52187150511 0x20ec2a7874b179a) (w 0x20a423382e70036 0x4c023800d0a8a 0x4aa006c00b002e 0x10ba009c00b01fa)) (q (w 0x86c120824504c6 0x8844fb40178a9a 0x14200dc00b0592 0x2a41ea81d700fa) (w 0x56412980ad0442 0x4cc0de81030302 0x41c0b9401d8016 0x201c016883b0c16)))) (q (q (q (w 0x1f6c07e89d90026 0x2c00687cb0382 0x150c245814c8047 0x343e580fd0046) (w 0x1fd2011c00b0eae 0x16a401882d3002e 0x343e582c903de 0x7fc3b740178016)) (q (w 0xe0c00b813b0592 0x343e5805f0446 0x156a014c00b0046 0x15ac15e848f0576) (w 0xb24111822b0262 0x14142d740418016 0x4c4171828f0b62 0x104126888f0562))) (q (q (w 0xdc1e388db086a 0x36406d81190212 0x51c49089550e6e 0xc8c253815b03f6) (w 0x177c2f7802902ca 0x1a416487f3105e 0x88c41480170a72 0x3c1c18023089e)) (q (w 0x201c02f88150c1e 0x2c016800d0f96 0x8ac126803e8053 0x1fac308804d1486) (w 0xb24111813706fa 0x1f2c02f80230276 0xa441d800b001a 0xa61c18807002e)))))) (q (q (q (q (q (w 0x1a4c5e582d31335 0xb2440380290fb6 0xa6005800d0f96 0x2fd40c982b1013d) (w 0x40c0b6816b010a 0x15ec3b781090372 0x8f408e88490312 0x14e416485ef096a)) (q (w 0x183c26f800f08ce 0x88c41483c3005a 0x1a4014800d0f96 0xde0058023002e) (w 0x6c2cb811f0fe9 0x234c3608a090dc6 0xb24081816d0cee 0x2c00687cb06fa))) (q (q (w 0x1c3429b85e28037 0x129c48c863f0642 0x20ec00d876f0646 0x137c2488501006e) (w 0xfac35c813b08ce 0x1fcc1e180f9093a 0xb430785cf105e 0x1a411188290a72)) (q (w 0x3c0148023002e 0x6e005800d0f96 0xb2400e80ff0fe9 0x7600581bd0d82) (w 0x2c340ab84e3144d 0x2c08180dd037a 0x303c00e88cd097e 0x40c0b680dd17ea)))) (q (q (q (w 0x4ec11188290592 0xa4233801700d2 0x343e5800f0046 0x76005801b102a) (w 0xeca01bc1610dc5 0xfe29c82a10122 0x71c0cd8775006d 0x100c2f14037981e)) (q (w 0x12e421f870d0952 0x2124374863f0976 0xdc1294041828a 0x2c6403d403797ea) (w 0x27405280c909c6 0xaf4171802104da 0x3742cd803703ea 0x4ec00687cb0592))) (q (q (w 0x2c0e3844d0046 0x541d7885c8043 0x1abc30e87a5082a 0xd54545884b117a) (w 0x28a4454863d0c86 0x8406c814701d2 0x104084810d0222 0x1dbc191803f0e6e)) (q (w 0xb4280860b003a 0x14e403487f3105e 0xa41e18023002e 0x1f2c00782231052) (w 0x2c00d8815001a 0x27341da80f6802b 0x7d42b5899f06fa 0x5441d84cd13e6))))) (q (q (q (q (w 0x6c40a800d0f96 0x1cc42240158016 0x127407c8057136e 0x129c30484b50bfe) (w 0xf0c29c8069034e 0x7600585948037 0x20bc016801b102a 0xa401180170fe6)) (q (w 0x147c3b782231052 0x343e580150fb6 0x300c48f40178016 0x1f6c16980171076) (w 0x343e582c9002a 0xf0c482400d8016 0x275a00ac4a7034e 0x3200bc00b089e))) (q (q (w 0x2f74369400d930e 0x2f8c3a987330396 0xd6430589930206 0x6e00584b50fee) (w 0x2f8c3b689f50cd9 0x2d1438e869f0036 0x150a00dc9930bbe 0x2ef2010c75317c6)) (q (w 0x2ee418b8a2503b6 0x21242bf86b507d6 0x8f42ff849d01f2 0xf0c03481b3096a) (w 0xf92011c60b0a72 0x19740308237003e 0x1244aa401f8d56 0x6b407685f28053)))) (q (q (q (w 0x4a2016c69f0dc2 0x1ce201bc00b0372 0xae201fc00b130a 0x2c0f940418016) (w 0x11600582e08087 0xb8a023c00b05bd 0x2c17240498016 0x13600581028097)) (q (w 0x412027c00b01e5 0x2c16640518016 0x17e00582c880af 0xce2030c00b0595) (w 0x2c1a240658016 0x1ce005889c80db 0x233203ac00b0691 0x2c47340798016))) (q (q (w 0x216005877880fb 0xd7a044c00b123d 0x2c495408d8016 0x25600583308123) (w 0x278204dc00b1261 0x2c207409d8016 0x29e0058908813f 0xdaa054c00b0495)) (q (w 0x2c00140ab8016 0x2b600580ca8007 0x27aa058c00b141d 0x2c1cd40b58016) (w 0x2fe00587a08177 0x28e2062c00b145d 0x2c51f40cb8016 0x34e00588ae819b)))))))) (q (q (q (q (q (q (q (w 0x311206ac00b1389 0x2c31040d78016 0x3760058a8081b7 0x1e9a070c00b09ed) (w 0x2c23540e58016 0x3be005841e81d7 0xc22079c00b1149 0x2c4f140f78016)) (q (w 0x406005890081f3 0x147a081c00b1159 0x2c07e41058016 0x41e005833681fb) (w 0x7b2085c00b0381 0x2c007410d8016 0x4460058178801f 0x1aea08cc00b03d1))) (q (q (w 0x2c1a1411d8016 0x48e0058530823f 0x15c2094c00b0271 0x2c07f412b8016) (w 0x3fe0d485e68017 0x20e2098c545100d 0x15c1394133935e 0x4d637d880680af)) (q (w 0x2de0618445016d 0x8aa061c3510169 0x65c3ab4137911e 0x3454c413981e2) (w 0x16f45358048827f 0x12b42bd8529166e 0xf8c2bb87d9077a 0x113c35986e50e3a)))) (q (q (q (w 0xa0a0c43d0756 0xff40a383bb0022 0x1acc339810f0c8e 0x12c425b89251442) (w 0x1cdc2ba843d142e 0x27c0c683ab0372 0x113c0b28a0d01f2 0xe0068839105e)) (q (w 0x25240a280011401 0x28f411f85c10cd6 0x96431486471432 0xd641c3831511da) (w 0x3b451e823e8003 0x23b400086e50287 0x51e1ac81b3070e 0x8fc27589a3149d))) (q (q (w 0x3b435280df02d2 0x18a4076c6e100ba 0x1dbc0a3871d0e36 0x23b409f882f0006) (w 0xd640d983870622 0x9cc206821e8007 0x2e144ea8011000e 0x28643be8109021e)) (q (w 0x2a40a08629187a 0x6340dc87370536 0x27450680f9013e 0x20bc2278165009a) (w 0x14cc18882591072 0xd6441085351052 0x3b438d4011801a 0xe1c47686290002))))) (q (q (q (q (w 0x50a000c3590366 0x1dbc00086e50e3a 0x23b41c380030022 0x4fc1ac882f0366) (w 0x37c0bd87b88003 0xe370805d0d4a 0x10f42bb868b07c5 0x6e40a287370212)) (q (w 0x3e404f818d0756 0xc3b7806d141a 0x1ab430c86e11432 0x1a5434c869d10a2) (w 0xd6409f88390002 0x1b1c22787cb105e 0x6cc05685ef0566 0x1f6c403800d0272))) (q (q (w 0x34036809e8003 0x600088148007 0x4607980bf04e5 0x176027805104e5) (w 0x276028810d0089 0x266c139804f01b5 0x1d5c0568129013a 0x34000805f0026)) (q (w 0x86c04a80108003 0x47c5fa82f9042a 0x4403401380be 0x1545e84001902a) (w 0x512027c0bd0172 0x18f4276838b0166 0xd6455c88ef0d2a 0x21f41d840558366)))) (q (q (q (w 0xb041ca40a989da 0x46443740b380ca 0x12a059c1830166 0x3dc139804b821a) (w 0x14402540b981e6 0x7f2025c0f304e6 0x3456f40bd8066 0x2b400080b3017f)) (q (w 0x408588150eae 0x2ce3348001801a 0x1d32000c8b10001 0x1ff405989d1015a) (w 0x2082000c00d0002 0x25405c40b3801a 0x18c0df8527131e 0x13b42bb84350e6e))) (q (q (w 0x1f6c0d68b9d0db2 0x12d407e80d50ede 0x1d5c00680010e62 0x37e05985c30eb2) (w 0x406f86590fb5 0x94c03080ee81bf 0x151c1238123012a 0x218420983d680c3)) (q (w 0x8642c5829f0a5e 0x2a443f888d04ea 0x2e421e8311012a 0x184031806f0e6e) (w 0x20a40d683590a8e 0x119c06a876f0fb6 0x406f8731096a 0x170c3ac8757001a)))))) (q (q (q (q (q (w 0x106433e40618166 0x13b41518b6110b2 0x96413d88ef0c46 0xd640d9855500aa) (w 0x20bc3ed80d1107a 0xb9c3638731096a 0x15600080610226 0x17c04e8c030025)) (q (w 0x15441c80138f96 0x156334800d1532 0x202030c00d13bd 0x3440d876b0786) (w 0x15bc0fe40638b86 0x11942b780bc80df 0xf6006803d029e 0x77c024800b00dd))) (q (q (w 0x1b400185b70b7e 0x1c6a001c1b7001a 0x1dbc448871d005a 0x20bc39884b50006) (w 0x169a001c00100e6 0x17c57180b70522 0x208406387370562 0xb6006811d012a)) (q (w 0x9401689bd1051 0x2540fe80330056 0x3c08e81010122 0x1cc00187cb00be) (w 0x1d243ac87db0eae 0x43988055096a 0x109c35c4003801a 0xb60d98b6101ea)))) (q (q (q (w 0xa7418f85490e2d 0x2e8a019c1b3096a 0x1be47f8495062a 0x1ce1ad83550cd5) (w 0x26ac33582990c75 0x12942a4849f062a 0x12d403781b3096a 0xb2037c0330366)) (q (w 0x21ac30c86e11406 0x1a5434c869d1276 0x26dc54e866b0dde 0x1cc01981b3096a) (w 0x1cc425a82310066 0xf2016c82f0fe6 0xb43b7804d0922 0x409d84671072))) (q (q (w 0x4fc02a80030fb6 0xb604881fc8007 0x17c2d380cd17e9 0x1d443a98be30e8a) (w 0x425a8759160a 0x34001899300aa 0x6cc2ac8000807b 0x1a43f780e480e7)) (q (w 0x264c25a882b0f9a 0x2ef403740818366 0xcc0ad8949084e 0x1d8c03483c5136e) (w 0x12d436387c90f8e 0x140a019c1b30c1a 0x2541bc82f30406 0x36c02381d90212))))) (q (q (q (q (w 0x1be02f81b300fa 0x7f4512831100e9 0x17405a80cd06a2 0x172c299806f00a2) (w 0x264c25a80d50066 0x20400681b30c1a 0x154000803d00e6 0x35c3ee40338006)) (q (w 0x82019c0030066 0x264c000801b091a 0x49c53584648037 0x29c030805f0202) (w 0x6c464848d01fa 0x34019800300aa 0x1f2401187c68037 0x18a010c9270d8e))) (q (q (w 0x8a01ec609096a 0x30fc39a87330e56 0xd441798287051a 0x2894015802502a2) (w 0x36c18881fd0212 0x31405880470122 0x8402f803d009a 0x425a801b0366)) (q (w 0x1824001899300aa 0x27a2001c00d0066 0xe0198003001a 0x19402580050315) (w 0x214a00dc00d1072 0x255439b863d12be 0x3543b781a702ce 0x44c25a883900ca)))) (q (q (q (w 0x86398810b0eae 0x843e581031071 0x42c23384910036 0x3454c80010006) (w 0x6ac0f2871e8037 0x35439e8b9d0db2 0x42c25a846707de 0x170c3ac40218f02)) (q (w 0xe0c09580210047 0x1c0c2ce4021801a 0x42c33485450052 0x6c01081131326) (w 0x1f12014c0010006 0xce00688230206 0x67406381e50e4d 0xe0c25a87cd0f8e))) (q (q (w 0x20ac063803e807b 0x23408181a1096a 0x169a01ec993007a 0x20ac208805f06d2) (w 0x119c019803d07de 0x843348993096a 0xa400080030036 0x41400a876a8067)) (q (w 0x170c006881b0f8a 0xa401989930042 0xe00080030036 0x18f410689c113f5) (w 0x1c4c3128ab50792 0xd6408983c30a6a 0x20443f28543101a 0x264c407846707de))))))) (q (q (q (q (q (q (w 0x3540bb877f0ed2 0xc40b8001102a 0x82c5054015801a 0x1664397885d140a) (w 0x22f43578a330f4a 0x39431e86431096 0x19a429d80690786 0x20343bf80150f86)) (q (w 0x20443f281770a86 0x205406a8993101e 0x3400188170002 0x151408187c2802b) (w 0x150c00a87d30cd2 0x20544c9880f102e 0x20342e180030002 0x2644000c00d0006))) (q (q (w 0x282001c00d1042 0xd3c099401581a6 0x4cc346800109be 0xc2e1800109be) (w 0x1b445b80148037 0x862e18002802b 0x137c09980590025 0x8400684670002)) (q (w 0x6f400a40138036 0x12413481fc802b 0x3402681870016 0xa60c280008017) (w 0x1d5c01480210eb1 0x81c00680588043 0x1f2c23380030002 0x16fc00540298036)))) (q (q (q (w 0xb4022400b813e 0x80c5d2402d801a 0xde402f80ff10f2 0x1ec44d87bc8067) (w 0x166c4c786f9121e 0x11340e382b10146 0x341bc801500be 0x26fc0f18866807b)) (q (w 0xd543358bbd122e 0x7744678940807f 0x26dc1e2803e808f 0xfe001853b0036) (w 0x20c5db8979009d 0x12ec596843b075a 0x11c5de862f007e 0x1cdc150803306aa))) (q (q (w 0x5413a876f007a 0x20bc00d802701c2 0x1f6c007813b0fe6 0x14ec0148001003a) (w 0x4c01080690006 0x44c88003040e 0x1f6c08587568003 0xbcc09b80108007)) (q (w 0x4602f8993016a 0x20e4000885f1075 0x4e33480b30b86 0x41c02681bb0469) (w 0x4c00680ac802b 0x2ac0c780ba8037 0x9e3ed80890043 0x32c01b8b07079d))))) (q (q (q (q (w 0xab2014c92d0372 0x36c1bd8b090056 0x31402680b1005a 0x4a019c01300be) (w 0x5243ad40378dea 0xa9c08d403d8002 0x1f3c40c803d015a 0xf600680130002)) (q (w 0x36402e80c301d1 0x97c03a807d0622 0x1d6c034800f015a 0x4c00680010202) (w 0x1741b380b4807f 0x1f7c03a8045010a 0x206401e805f007e 0x9ca01ec001005e))) (q (q (w 0xc6038806b0062 0x1c403580570059 0x24c0a5403f8026 0xc6018804581fa) (w 0xd61db80870069 0x1c26985d9138d 0x2941a58a1c808f 0xd4023844509b6)) (q (w 0x161c07e803100e2 0x3f401f80448063 0x242c0be852e806b 0x112c4c780c90452) (w 0x142c383d7008e 0x10c06080130a4a 0xc401a80250056 0x1042928098804b)))) (q (q (q (w 0xae00981b50622 0x2e009800d0015 0xc60db8c0b0056 0x1e401588b90279) (w 0x1c00583b7011e 0x7aa003c92d009a 0x2014292869b1526 0x136c00583110082)) (q (w 0x20a42c38031000e 0xa84307853b00ee 0x1f2c0788067087a 0x49439b88151042) (w 0x1d6404b81b7160a 0x1e00680130602 0x2e0788b73002d 0x187402981f10471))) (q (q (w 0xa43148665003e 0x1bc445e8117022a 0x10b41e1878d0e3e 0x1d4c104800b00ee) (w 0x1d143ab853b1326 0x1c3a887550e9e 0x1e00680130e92 0x20a439b81bf0049)) (q (w 0x129c191812103f6 0x1f2c3b780f10c1e 0x1d645828125102a 0x2e00080130602) (w 0x232200bc4d900b5 0xc043ac80070016 0x2082003c00d007a 0x474582809b0046)))))) (q (q (q (q (q (w 0xdf4008400b801a 0x2c3ab80eb0066 0x4c1c1803d000e 0x25ac01b88a2800f) (w 0x1abc34e86e503ba 0x1914323853b0cc2 0x231c373881b0c86 0x15144aa82bf126a)) (q (w 0x6cc05680690226 0x277c00680130c1e 0x2b405f89930822 0x2e009800d0d8e) (w 0x5c40785450ff9 0x2c3e188151326 0x4c003803d0602 0x340738ade800f))) (q (q (w 0x2c01980108017 0x4c1be80e70706 0x62003c03d000e 0x2ec2e68b8306e2) (w 0x1e043a780dd0e8e 0xf40958003160a 0x340008013000e 0x21244b9887a8017)) (q (w 0x16dc22f81a701b2 0x57c5e9876f0b6a 0x20a41b880150b0e 0x4c43ed84910226) (w 0x6c233813b0f96 0x15143eb40178026 0x3ea00cc0130f76 0x1c9c1e1812f087a)))) (q (q (q (w 0xb406c887b0f8e 0xa54101822d000a 0xdbc5f085b90322 0x27941ca80850b1e) (w 0x540d081c50a66 0x6405d85cb06e2 0x6c18080171326 0x1d72002c01300d2)) (q (w 0x173440784810a8a 0x143e188150aa2 0x4c003803d0016 0x221c0108010800b) (w 0xcc009805f06fa 0x1c00280e7004e 0x121c41d4005807a 0x1e000875b1016))) (q (q (w 0x1d6400680011565 0x1f3c003846700b2 0x1e0068001000a 0x2e0788b73019d) (w 0x71c38f88e309cd 0x264c3a983c303aa 0x5d43a887450eae 0x4c00280070016)) (q (w 0x4043ad4007801a 0x442005c001005e 0x39c3ac88c90916 0x3400280070016) (w 0x1c4c88002800f 0x19d40024003800a 0x16941c240018002 0x198445e869b00fe))))) (q (q (q (w 0x1cb415089830cba 0x75430b81a1038e 0x22c29a82091186 0x201c3e081350ffe) (w 0x3400983910706 0x51401c8b1a800f 0x4ec414812d0b0e 0x1684278400b8226)) (q (w 0x1a741c283510c0a 0x51439986450542 0x7544fa81a1038e 0x2c4c984890b92) (w 0x151402c84cd0076 0x3400980690226 0x2c4c887ca8017 0x40018391000e))) (q (q (w 0x241154007800a 0xdf44fc8b67015e 0x2f14126824f01c6 0xfdc266810913e6) (w 0x1a441487bd07b6 0x4c4c880e700be 0xe444038bc7001a 0x1400080031322)) (w 0x1f6a000c007001e 0x140008991003a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h44 h58 h60 h79 h81 h92 h106 h110 h120 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4126,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z934 u81 81),(R u37 Z1907 37),(R (R Z3259 u123 123) u128 128)⟩,⟨Z247,(R u21 Z1143 21),(R u106 Z2252 106),Z3564⟩,⟨(R u106 Z503 106),(R u85 Z1478 85),Z2541,Z3830⟩,⟨(R Z720 u110 110),Z1601,Z2826,Z3997⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4145 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,Z979,(R u101 Z1985 101),Z3328⟩,⟨Z333,Z1199,Z2339,Z3620⟩,⟨(R u79 Z543 79),Z1515,(R (R Z2618 u49 49) u59 59),Z3896⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),(R u120 Z2891 120),Z4032⟩⟩,⟨⟨(R u65 Z116 65),(R Z1037 u92 92),(R u120 Z2045 120),Z3434⟩,⟨Z401,(R u120 Z1226 120),(R u79 Z2412 79),Z3689⟩,⟨(R (R Z588 u28 28) u44 44),Z1543,Z2675,Z3922⟩,⟨(R u79 Z809 79),(R u36 Z1771 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4055⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1103 85),(R (R u106 Z2167 106) u122 122),Z3512⟩,⟨Z471,(R (R Z1338 u92 92) u122 122),Z2437,Z3762⟩,⟨(R u79 Z660 79),Z1580,Z2753,Z3944⟩,⟨Z898,(R (R u36 Z1839 36) u44 44),(R u58 Z3177 58),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4131,(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,(R u101 Z1932 101),Z3267⟩,⟨Z287,(R u85 Z1157 85),(R u106 Z2261 106),Z3575⟩,⟨Z512,(R u85 Z1488 85),Z2586,Z3868⟩,⟨(R u79 Z752 79),Z1630,(R u120 Z2838 120),Z4006⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4151 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z983 u81 81),(R u101 Z1996 101),Z3339⟩,⟨(R u79 Z343 79),Z1214,Z2349,Z3645⟩,⟨Z547,Z1527,(R Z2641 u123 123),Z3903⟩,⟨Z791,(R u101 (R u65 Z1704 65) 101),(R (R u120 Z2906 120) u128 128),Z4036⟩⟩,⟨⟨(R u65 Z127 65),(R Z1041 u92 92),Z2052,Z3447⟩,⟨Z405,(R u121 Z1265 121),Z2416,Z3722⟩,⟨Z595,Z1547,Z2682,Z3926⟩,⟨(R u79 Z813 79),Z1785,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4059⟩⟩,⟨⟨(R u36 Z161 36),(R u85 Z1108 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3519⟩,⟨(R Z484 u42 42),Z1358,(R Z2457 u44 44),Z3784⟩,⟨Z684,(R u79 Z1585 79),(R u120 Z2791 120),Z3952⟩,⟨Z920,(R (R u36 Z1844 36) u44 44),(R (R (R Z3207 u110 110) u122 122) u128 128),Z4087⟩⟩⟩,⟨⟨⟨⟨Z35,Z4135,Z35,Z35⟩,Z957,(R Z1957 u110 110),Z3317⟩,⟨Z293,(R u85 Z1169 85),(R Z2274 u100 100),Z3602⟩,⟨Z521,Z1500,(R Z2592 u122 122),Z3879⟩,⟨(R u79 Z759 79),Z1646,(R u120 Z2842 120),Z4018⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4157 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,Z989,(R u101 Z2000 101),Z3394⟩,⟨Z353,(R u120 Z1218 120),Z2385,Z3658⟩,⟨Z554,Z1533,(R Z2646 u123 123),Z3910⟩,⟨Z795,(R u36 Z1728 36),(R (R u120 Z2910 120) u128 128),Z4043⟩⟩,⟨⟨Z139,(R u85 Z1066 85),(R u121 (R u106 Z2096 106) 121),Z3458⟩,⟨(R u65 Z437 65),(R u121 Z1277 121),(R u79 Z2421 79),Z3746⟩,⟨(R Z616 u92 92),Z1553,(R u120 Z2691 120),Z3932⟩,⟨Z823,Z1810,(R (R (R Z3104 u92 92) u122 122) u128 128),Z4069⟩⟩,⟨⟨Z178,(R u85 Z1112 85),(R (R Z2196 u41 41) u59 59),Z3525⟩,⟨(R u106 Z492 106),(R (R Z1366 u28 28) u59 59),(R (R Z2482 u110 110) u128 128),Z3792⟩,⟨Z695,(R u79 Z1589 79),(R u120 Z2795 120),Z3959⟩,⟨Z925,(R u101 Z1891 101),Z3219,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4140,(R u1 Z41 1),(R u1 Z41 1)⟩,Z969,(R u37 Z1961 37),Z3322⟩,⟨Z300,Z1187,(R u101 Z2320 101),Z3616⟩,⟨(R Z538 u15 15),Z1511,Z2604,Z3884⟩,⟨(R u79 Z772 79),(R Z1656 u128 128),Z2858,Z4025⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4165 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1014 u28 28),(R u36 Z2022 36),Z3417⟩,⟨Z377,Z1222,Z2394,Z3665⟩,⟨Z558,Z1539,(R u36 Z2657 36),Z3916⟩,⟨(R u79 Z805 79),(R u106 Z1758 106),(R u121 Z2941 121),Z4049⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1078 21),(R u106 Z2152 106),Z3505⟩,⟨Z459,Z1319,(R u79 Z2427 79),Z3758⟩,⟨(R u79 Z647 79),Z1560,(R u101 (R u85 Z2736 85) 101),Z3938⟩,⟨Z883,(R Z1814 u100 100),(R u121 Z3143 121),Z4074⟩⟩,⟨⟨(R Z189 u100 100),(R u21 Z1131 21),(R Z2220 u123 123),Z3547⟩,⟨(R u106 Z498 106),(R (R Z1392 u92 92) u123 123),(R Z2486 u128 128),Z3820⟩,⟨Z705,(R u79 Z1596 79),Z2804,Z3985⟩,⟨(R Z930 u81 81),(R u101 Z1898 101),(R (R Z3233 u59 59) u61 61),Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4127,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z936,(R u37 Z1908 37),(R (R Z3260 u123 123) u128 128)⟩,⟨Z262,(R u21 Z1144 21),(R u106 Z2253 106),Z3566⟩,⟨(R u106 Z504 106),(R u85 Z1481 85),(R Z2564 u49 49),Z3854⟩,⟨(R Z721 u110 110),Z1606,(R Z2829 u56 56),Z3999⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4146,(R u65 Z63 65),(R u65 Z63 65)⟩,Z980,(R u101 Z1986 101),Z3333⟩,⟨(R u79 Z334 79),(R Z1205 u56 56),Z2343,Z3632⟩,⟨(R u79 Z544 79),Z1516,(R Z2619 u59 59),Z3900⟩,⟨Z788,(R u101 (R u65 Z1692 65) 101),(R u120 Z2892 120),Z4033⟩⟩,⟨⟨(R u65 Z117 65),Z1038,Z2046,Z3436⟩,⟨Z402,(R u120 Z1227 120),Z2413,Z3716⟩,⟨(R (R Z589 u28 28) u44 44),Z1544,Z2677,Z3923⟩,⟨(R u79 Z810 79),(R u36 Z1773 36),(R u58 (R u57 Z2951 57) 58),Z4056⟩⟩,⟨⟨Z158,(R u85 Z1104 85),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3514⟩,⟨Z473,(R Z1339 u122 122),Z2443,Z3763⟩,⟨(R Z669 u69 69),(R u79 Z1582 79),(R Z2776 u56 56),Z3945⟩,⟨Z899,(R (R u36 Z1840 36) u44 44),(R Z3182 u61 61),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4132,(R u65 Z27 65),(R u65 Z27 65)⟩,Z946,(R u101 Z1934 101),Z3268⟩,⟨Z288,(R u85 Z1166 85),(R u106 Z2262 106),Z3577⟩,⟨Z515,(R u85 Z1490 85),(R Z2588 u122 122),Z3873⟩,⟨(R u79 Z753 79),(R Z1631 u28 28),(R u120 Z2839 120),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4152,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z985 u81 81),(R u101 Z1997 101),Z3341⟩,⟨(R u79 Z344 79),(R u120 Z1215 120),(R Z2354 u42 42),Z3652⟩,⟨Z548,Z1529,(R Z2642 u123 123),Z3904⟩,⟨Z792,Z1712,(R (R u120 Z2907 120) u128 128),Z4040⟩⟩,⟨⟨(R u65 Z128 65),(R u21 (R Z1059 u5 5) 21),(R u120 Z2053 120),Z3451⟩,⟨(R u1 Z408 1),(R u121 Z1268 121),(R u79 Z2417 79),Z3724⟩,⟨(R Z612 u92 92),Z1548,(R u120 Z2684 120),Z3927⟩,⟨Z814,Z1791,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z4062 u60 60)⟩⟩,⟨⟨Z172,(R u85 Z1109 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3521⟩,⟨Z488,(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2458 u44 44),Z3787⟩,⟨Z690,Z1586,(R u120 Z2792 120),Z3953⟩,⟨Z922,(R u37 (R Z1888 u5 5) 37),(R (R Z3209 u110 110) u122 122),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4136,(R u1 Z37 1),(R u1 Z37 1)⟩,Z959,Z1958,Z3318⟩,⟨(R Z294 u69 69),(R u85 Z1170 85),Z2276,Z3613⟩,⟨Z522,Z1501,(R Z2593 u122 122),Z3880⟩,⟨(R u79 Z763 79),(R Z1653 u92 92),Z2849,Z4019⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4159,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1001,Z2009,Z3395⟩,⟨Z372,Z1219,Z2387,Z3660⟩,⟨(R u79 Z555 79),Z1536,Z2647,Z3911⟩,⟨Z796,(R Z1737 u42 42),(R (R u120 Z2911 120) u128 128),Z4044⟩⟩,⟨⟨Z141,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u121 (R u106 Z2100 106) 121),Z3488⟩,⟨(R u65 Z441 65),Z1288,(R u79 Z2424 79),Z3747⟩,⟨Z618,Z1554,(R Z2697 u100 100),Z3933⟩,⟨Z829,Z1811,(R u121 Z3132 121),Z4070⟩⟩,⟨⟨Z179,Z1128,Z2201,Z3540⟩,⟨(R u106 Z495 106),(R (R Z1389 u92 92) u123 123),(R Z2483 u110 110),Z3800⟩,⟨Z697,(R u79 Z1591 79),Z2796,Z3960⟩,⟨Z926,(R u101 Z1894 101),Z3221,(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4141,(R u1 Z43 1),(R u1 Z43 1)⟩,Z970,(R u37 Z1962 37),Z3323⟩,⟨(R (R Z326 u5 5) u15 15),Z1190,(R Z2325 u110 110),Z3617⟩,⟨(R u79 Z539 79),Z1512,Z2613,Z3885⟩,⟨(R u79 Z773 79),(R (R Z1657 u92 92) u128 128),(R u120 Z2886 120),Z4026⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4166 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1015 u28 28),(R u36 Z2024 36),Z3427⟩,⟨Z378,(R u120 Z1223 120),Z2399,Z3666⟩,⟨Z565,Z1540,(R u36 Z2663 36),Z3917⟩,⟨(R u79 Z806 79),(R Z1761 u100 100),(R u121 Z2942 121),Z4050⟩⟩,⟨⟨Z152,(R u21 Z1079 21),(R u106 Z2158 106),Z3506⟩,⟨Z460,Z1331,(R u79 Z2428 79),Z3759⟩,⟨(R u79 Z648 79),Z1562,(R u101 (R u85 Z2742 85) 101),Z3939⟩,⟨Z895,(R Z1815 u100 100),(R u121 Z3144 121),(R Z4076 u60 60)⟩⟩,⟨⟨(R Z191 u100 100),(R u21 Z1133 21),(R Z2221 u123 123),Z3550⟩,⟨(R u106 Z500 106),(R Z1393 u123 123),(R (R Z2487 u110 110) u128 128),Z3823⟩,⟨Z709,Z1597,Z2806,Z3987⟩,⟨(R Z931 u81 81),(R u101 (R Z1904 u69 69) 101),(R (R Z3234 u59 59) u61 61),Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4128,(R u65 Z19 65),(R u65 Z19 65)⟩,Z943,(R u37 Z1910 37),(R (R Z3262 u123 123) u128 128)⟩,⟨Z284,Z1154,Z2255,Z3569⟩,⟨(R u106 Z505 106),(R u85 Z1482 85),Z2580,Z3861⟩,⟨(R Z722 u110 110),(R Z1627 u28 28),(R Z2830 u56 56),Z4001⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4147,(R u65 Z64 65),(R u65 Z64 65)⟩,Z981,(R u101 Z1987 101),Z3335⟩,⟨(R u79 Z335 79),(R Z1206 u56 56),Z2344,Z3635⟩,⟨(R u79 Z545 79),Z1519,Z2630,Z3901⟩,⟨Z789,(R u101 (R u65 Z1698 65) 101),(R u120 Z2897 120),Z4034⟩⟩,⟨⟨(R u65 Z118 65),(R Z1039 u92 92),(R u120 Z2047 120),Z3437⟩,⟨Z403,(R u120 Z1228 120),Z2414,Z3719⟩,⟨(R (R Z590 u28 28) u44 44),Z1545,(R u120 Z2678 120),Z3924⟩,⟨(R u79 Z811 79),(R u36 Z1774 36),(R u58 (R u57 Z2953 57) 58),Z4057⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1106 85),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3515⟩,⟨Z476,(R (R Z1340 u92 92) u122 122),Z2444,Z3764⟩,⟨Z671,Z1583,(R Z2777 u56 56),Z3946⟩,⟨Z903,(R (R u36 Z1842 36) u44 44),(R (R (R Z3205 u110 110) u122 122) u128 128),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4133,(R u65 Z32 65),(R u65 Z32 65)⟩,Z954,(R u101 Z1937 101),Z3274⟩,⟨Z289,(R u85 Z1167 85),(R u106 Z2265 106),Z3578⟩,⟨Z516,(R u85 Z1493 85),(R Z2589 u122 122),Z3874⟩,⟨(R u79 Z755 79),(R Z1632 u28 28),(R u120 Z2840 120),Z4013⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4153,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z986 u81 81),(R u101 Z1998 101),Z3384⟩,⟨(R u79 Z346 79),Z1216,Z2382,Z3654⟩,⟨(R u79 Z550 79),Z1530,(R Z2644 u123 123),Z3908⟩,⟨Z793,(R u36 Z1724 36),(R u120 Z2908 120),Z4041⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1060 85),(R u120 Z2057 120),Z3452⟩,⟨(R u1 Z417 1),(R u121 Z1271 121),(R u79 Z2418 79),Z3733⟩,⟨(R Z614 u92 92),Z1550,(R u120 Z2686 120),Z3930⟩,⟨Z818,Z1808,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4063⟩⟩,⟨⟨Z173,(R u85 Z1110 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3522⟩,⟨(R u106 Z489 106),(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2460 u44 44),Z3789⟩,⟨Z692,(R u79 Z1587 79),(R u120 Z2793 120),Z3954⟩,⟨Z923,(R u101 Z1889 101),(R (R (R Z3210 u110 110) u122 122) u128 128),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4138 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,Z967,(R u37 Z1959 37),Z3319⟩,⟨(R Z296 u69 69),Z1180,(R (R Z2299 u41 41) u61 61),Z3614⟩,⟨Z528,Z1503,Z2594,Z3881⟩,⟨(R u79 Z764 79),(R (R Z1654 u92 92) u128 128),Z2850,Z4020⟩⟩,⟨⟨⟨Z87,Z4160,Z87,Z87⟩,(R Z1011 u28 28),Z2011,Z3399⟩,⟨Z374,Z1220,Z2388,Z3661⟩,⟨(R u79 Z556 79),Z1537,(R u36 Z2650 36),Z3912⟩,⟨Z797,(R u106 Z1755 106),(R u121 Z2939 121),(R Z4047 u60 60)⟩⟩,⟨⟨Z146,Z1076,(R u121 Z2102 121),Z3500⟩,⟨(R u65 Z450 65),Z1305,Z2425,Z3749⟩,⟨(R (R Z644 u5 5) u15 15),Z1557,(R u37 (R u21 Z2710 21) 37),Z3934⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1812 u100 100),(R u121 Z3137 121),Z4071⟩⟩,⟨⟨Z181,Z1129,(R Z2217 u123 123),Z3545⟩,⟨Z496,(R (R Z1390 u92 92) u123 123),(R (R Z2484 u110 110) u128 128),Z3810⟩,⟨Z698,Z1592,Z2797,Z3981⟩,⟨Z927,(R u101 Z1895 101),Z3231,(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4142,(R u1 Z44 1),(R u1 Z44 1)⟩,Z971,(R u37 Z1969 37),Z3325⟩,⟨(R u79 Z331 79),Z1193,Z2332,Z3618⟩,⟨Z541,Z1513,(R (R Z2615 u49 49) u59 59),Z3886⟩,⟨(R u79 Z775 79),(R (R Z1658 u92 92) u128 128),(R u120 Z2888 120),Z4027⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4167,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1028,(R u36 Z2029 36),Z3432⟩,⟨Z379,(R u120 Z1224 120),Z2409,Z3668⟩,⟨Z567,Z1541,(R (R Z2669 u56 56) u60 60),Z3918⟩,⟨(R u79 Z807 79),Z1765,(R u121 Z2943 121),Z4051⟩⟩,⟨⟨Z155,(R u21 Z1080 21),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3508⟩,⟨Z462,(R (R Z1336 u92 92) u122 122),Z2429,Z3760⟩,⟨Z651,Z1566,(R u101 (R u85 Z2745 85) 101),Z3941⟩,⟨Z896,(R u36 Z1825 36),(R u121 Z3150 121),Z4077⟩⟩,⟨⟨(R Z192 u100 100),(R u21 Z1141 21),(R Z2222 u123 123),Z3551⟩,⟨(R u106 Z501 106),(R u21 Z1449 21),(R u121 Z2516 121),Z3824⟩,⟨Z714,(R u79 Z1598 79),Z2823,Z3989⟩,⟨(R Z932 u81 81),Z1905,(R Z3236 u59 59),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4130 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,Z944,(R u37 Z1911 37),(R Z3263 u123 123)⟩,⟨Z286,(R u85 Z1156 85),Z2259,Z3572⟩,⟨Z506,(R u85 Z1487 85),Z2583,Z3866⟩,⟨(R Z723 u110 110),(R Z1629 u28 28),(R u120 Z2837 120),Z4003⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4148,(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,(R u101 Z1995 101),Z3337⟩,⟨Z336,Z1213,Z2345,Z3641⟩,⟨Z546,Z1525,Z2639,Z3902⟩,⟨Z790,(R u101 (R u65 Z1703 65) 101),(R u120 Z2898 120),Z4035⟩⟩,⟨⟨(R u65 Z126 65),(R Z1040 u92 92),(R u120 Z2051 120),Z3439⟩,⟨Z404,Z1229,(R u79 Z2415 79),Z3721⟩,⟨(R (R Z591 u28 28) u44 44),Z1546,(R u120 Z2680 120),Z3925⟩,⟨(R u79 Z812 79),(R u36 Z1775 36),(R u58 (R u57 Z2955 57) 58),Z4058⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1107 85),Z2170,Z3517⟩,⟨(R Z481 u42 42),Z1341,(R Z2456 u44 44),Z3783⟩,⟨Z677,Z1584,(R u120 Z2790 120),Z3951⟩,⟨Z908,(R (R u36 Z1843 36) u44 44),(R (R Z3206 u122 122) u128 128),Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4134,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z956,(R u101 Z1938 101),Z3280⟩,⟨Z291,(R u85 Z1168 85),Z2268,Z3579⟩,⟨Z520,Z1496,(R Z2591 u122 122),Z3875⟩,⟨(R u79 Z757 79),Z1635,(R u120 Z2841 120),Z4017⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4156 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z988 u81 81),(R u101 Z1999 101),Z3388⟩,⟨(R Z349 u69 69),(R u120 Z1217 120),Z2383,Z3656⟩,⟨(R u79 Z551 79),Z1532,(R Z2645 u123 123),Z3909⟩,⟨Z794,(R u36 Z1725 36),(R (R u120 Z2909 120) u128 128),Z4042⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1062 85),(R u121 (R u106 Z2093 106) 121),Z3454⟩,⟨(R u65 Z434 65),(R u121 Z1274 121),Z2420,Z3742⟩,⟨(R Z615 u92 92),Z1551,Z2688,Z3931⟩,⟨Z819,Z1809,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4064⟩⟩,⟨⟨Z175,(R u85 Z1111 85),(R (R Z2195 u44 44) u59 59),Z3524⟩,⟨Z491,(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2461 u44 44),Z3791⟩,⟨Z694,Z1588,(R u120 Z2794 120),(R Z3958 u60 60)⟩,⟨Z924,(R u101 Z1890 101),Z3211,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4139,(R u1 Z40 1),(R u1 Z40 1)⟩,Z968,(R u37 Z1960 37),Z3321⟩,⟨(R Z298 u69 69),Z1182,(R u101 Z2317 101),Z3615⟩,⟨Z532,Z1504,Z2600,Z3883⟩,⟨(R u79 Z771 79),(R (R Z1655 u92 92) u128 128),Z2852,Z4024⟩⟩,⟨⟨⟨Z88,Z4161,Z88,Z88⟩,(R Z1013 u28 28),(R u36 Z2016 36),Z3412⟩,⟨Z375,(R u120 Z1221 120),Z2390,Z3663⟩,⟨(R u79 Z557 79),Z1538,Z2651,(R Z3915 u60 60)⟩,⟨(R u79 Z804 79),(R u106 Z1756 106),(R u121 Z2940 121),Z4048⟩⟩,⟨⟨Z149,(R u21 Z1077 21),(R u121 Z2106 121),Z3501⟩,⟨Z455,(R (R Z1309 u25 25) u28 28),(R u79 Z2426 79),Z3756⟩,⟨(R u79 Z645 79),Z1558,(R u37 (R u21 Z2716 21) 37),(R Z3937 u60 60)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1813 u100 100),(R u121 Z3138 121),Z4072⟩⟩,⟨⟨Z184,(R u21 Z1130 21),(R Z2219 u123 123),Z3546⟩,⟨Z497,(R (R Z1391 u92 92) u123 123),(R (R Z2485 u110 110) u128 128),Z3816⟩,⟨Z702,(R u79 Z1595 79),Z2798,Z3983⟩,⟨Z929,(R u101 Z1896 101),(R (R Z3232 u59 59) u61 61),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4143,(R u1 Z45 1),(R u1 Z45 1)⟩,Z972,(R u37 Z1972 37),Z3327⟩,⟨Z332,Z1196,Z2333,Z3619⟩,⟨Z542,Z1514,(R (R Z2616 u49 49) u59 59),Z3895⟩,⟨(R u79 Z776 79),(R u37 (R u1 Z1666 1) 37),(R u120 Z2889 120),(R Z4031 u60 60)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1036 u92 92),(R Z2035 u56 56),Z3433⟩,⟨Z400,Z1225,Z2411,Z3670⟩,⟨(R Z587 u44 44),Z1542,(R u120 Z2674 120),Z3920⟩,⟨(R u79 Z808 79),(R u36 Z1770 36),(R u121 Z2944 121),Z4052⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1085 21),(R (R (R u106 Z2166 106) u110 110) u122 122),Z3510⟩,⟨Z470,(R (R Z1337 u92 92) u122 122),Z2435,Z3761⟩,⟨(R u79 Z657 79),Z1571,(R u101 (R u85 Z2746 85) 101),Z3943⟩,⟨Z897,(R u36 Z1837 36),Z3158,Z4078⟩⟩,⟨⟨(R Z193 u100 100),(R u21 Z1142 21),(R u106 Z2250 106),Z3563⟩,⟨Z502,(R u85 Z1475 85),(R Z2537 u81 81),Z3825⟩,⟨(R Z719 u110 110),(R u79 Z1599 79),Z2824,Z3990⟩,⟨(R Z933 u81 81),(R u37 Z1906 37),(R (R Z3258 u123 123) u128 128),Z4125⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
