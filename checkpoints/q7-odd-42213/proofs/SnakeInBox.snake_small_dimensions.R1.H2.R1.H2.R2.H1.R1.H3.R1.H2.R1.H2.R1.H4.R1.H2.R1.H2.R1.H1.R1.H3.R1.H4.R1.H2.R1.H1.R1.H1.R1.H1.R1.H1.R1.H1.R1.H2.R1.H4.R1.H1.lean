import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2691592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 57349) (lf 57349)) (lf 2751782919) (lf 127008023044231) (lf 59930162274341)) (node (node (lf 79791760605869319544422404) (lf 3309923) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 3288719375) (lf 16040730831) (lf 68726792429613)) (node (node (lf 1220629) (lf 125354929586206) (lf 1220629) (lf 1220629)) (lf 29140413874196) (lf 50583239802948) (lf 2023669)) (node (node (lf 1302559) (lf 138553766936676) (lf 1302559) (lf 1302559)) (lf 1581121) (lf 139103322218709) (lf 9445872510601273245884))) (node (node (node (lf 4630814725) (lf 3244337) (lf 4630814725) (lf 4630814725)) (lf 22542605918217) (lf 114912455614601) (lf 61029808365607)) (node (node (lf 6198790635083801870468) (lf 83572547584016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416622121) (lf 44535388905489) (lf 1957999)) (node (node (lf 117110136283269) (lf 105565196386356) (lf 117110136283269) (lf 117110136283269)) (lf 12148088985) (lf 47834326425623) (lf 16980582645)) (node (lf 18144022437905) (lf 9445602264933595480224) (lf 52232909938719) (lf 141303419248833))) (node (node (node (lf 4764803079) (lf 3227975) (lf 4764803079) (lf 4764803079)) (lf 15637749897) (lf 1679437) (lf 136904835916005)) (node (node (lf 927837190414786694) (lf 92369177608216) (lf 927837190414786694) (lf 927837190414786694)) (lf 91882494649641645491191824) (lf 132505178595473) (lf 131407076245678)) (node (node (lf 5838659591) (lf 131954281152576) (lf 5838659591) (lf 5838659591)) (lf 12685107355) (lf 6376104027) (lf 17249018089)) (node (lf 123705863954585) (lf 125907840344261) (lf 1004422578034032798) (lf 3178761))) (node (node (node (lf 7305658333200028598407) (lf 3293523) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234853) (lf 14832738445) (lf 136905372803241)) (node (node (lf 1204243) (lf 1638472) (lf 1204243) (lf 1204243)) (lf 8855301943827497320616) (lf 6107603027) (lf 141303419347153)) (node (node (lf 18143619751945) (lf 136353669906516) (lf 18143619751945) (lf 18143619751945)) (lf 11658900734477227950124) (lf 53332555817045) (lf 68727664902236)) (node (lf 55528894275589) (lf 56629748359175) (lf 141302345375905) (lf 3293463)))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 1106053) (lf 1106053)) (lf 6912598055) (lf 1646665) (lf 59380406452260)) (node (node (lf 92919001325703) (lf 3309933) (lf 92919001325703) (lf 92919001325703)) (lf 495422350444249102) (lf 13893165199) (lf 13429788191944442740780)) (node (node (lf 29138736029701) (lf 138549069316126) (lf 29138736029701) (lf 29138736029701)) (lf 12685058213) (lf 121510330785989) (lf 2007219)) (node (node (lf 88521357615255) (lf 136355548954736) (lf 88521357615255) (lf 88521357615255)) (lf 4362567712) (lf 1135030266232520908) (lf 999518))) (node (node (node (lf 13221568645) (lf 3178813) (lf 13221568645) (lf 13221568645)) (lf 22542538801160) (lf 8560226109437932765320) (lf 56631426072614)) (node (node (lf 9961593105864873598982) (lf 98965710602256) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 62126769446959) (lf 53331750363153) (lf 7584210991)) (node (node (lf 1677910035) (lf 123157382692916) (lf 1677910035) (lf 1677910035)) (lf 16711688361) (lf 47834259308566) (lf 16980549861)) (node (lf 53328528793617) (lf 42336097181701) (lf 6376054815) (lf 1157561459784024256))) (node (node (node (lf 4765048839) (lf 3162443) (lf 4765048839) (lf 4765048839)) (lf 483375) (lf 6241755205) (lf 132506789404873)) (node (node (lf 44533509529617) (lf 116558433779736) (lf 44533509529617) (lf 44533509529617)) (lf 106114751783057) (lf 132506252353741) (lf 62129856716849)) (node (node (lf 87421443301511) (lf 117661166649416) (lf 87421443301511) (lf 87421443301511)) (lf 16845856923) (lf 6376087635) (lf 8389615707)) (node (lf 123705863905425) (lf 125908377247941) (lf 53332689952801) (lf 3260685))) (node (node (node (lf 40134925950983) (lf 3277149) (lf 40134925950983) (lf 40134925950983)) (lf 12685025453) (lf 5436465223) (lf 8855486620552901755048)) (node (node (lf 5570207763) (lf 1867876) (lf 5570207763) (lf 5570207763)) (lf 3557187603) (lf 12470404365078758055954) (lf 9445818464107210014896)) (node (node (lf 17593863946248) (lf 126458199326806) (lf 17593863946248) (lf 17593863946248)) (lf 139101174472885) (lf 68725987057749) (lf 68726725247036)) (node (lf 125905692598437) (lf 12027664488512367419398) (lf 9445746397716005126304) (lf 3244315)))) (node (node (node (node (lf 1089541) (lf 3162411) (lf 1089541) (lf 1089541)) (lf 127005338443943) (lf 43985364631620) (lf 9003074085041039229124)) (node (node (lf 92918464454789) (lf 3244399) (lf 92918464454789) (lf 92918464454789)) (lf 12819226791) (lf 8781650092566125265038) (lf 139104396091597)) (node (node (lf 10182836929063844724740) (lf 116559507521576) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 3422871575) (lf 1098999269653364932) (lf 2023603)) (node (lf 105014032031895) (lf 12953575601) (lf 53332690034719) (lf 141304224751841))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (lf 11879653543) (lf 647245) (lf 131407143297191)) (node (node (lf 96217938927759) (lf 117657408552976) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446957) (lf 101553901283135817486237712) (lf 13503521126143398363182)) (node (node (lf 1677910023) (lf 136351522422836) (lf 1677910023) (lf 1677910023)) (lf 136352328220840) (lf 135804653068439) (lf 16443547829)) (node (lf 53330676293657) (lf 55531042086981) (lf 123710025195679) (lf 3227907))) (node (node (node (lf 11208302727) (lf 3293515) (lf 11208302727) (lf 11208302727)) (lf 1532079) (lf 3984911095072614285324) (lf 128108608430249)) (node (node (lf 2951695242168969052172) (lf 126454038577176) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 97318390276241) (lf 123709085524113) (lf 62129789599792)) (node (node (lf 118208171532423) (lf 131954818023496) (lf 118208171532423) (lf 118208171532423)) (lf 68723839311931) (lf 16846135515) (lf 16980599003)) (node (lf 1008911880453030032) (lf 954875284611965060) (lf 53332622835744) (lf 3178773))) (node (node (node (lf 40133852209157) (lf 3244383) (lf 40133852209157) (lf 40133852209157)) (lf 11611185293) (lf 7449731143) (lf 1941613)) (node (node (lf 10134659219) (lf 2064508) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 14698602707) (lf 9445818463007429755056)) (node (node (lf 10268876937) (lf 125359358771296) (lf 10268876937) (lf 10268876937)) (lf 1135012671898730676) (lf 12839492374438441861204) (lf 141304224653533)) (node (lf 125906229436549) (lf 127007486189767) (lf 6913040483) (lf 3178785)))) (node (node (node (node (lf 1409392645) (lf 3309867) (lf 1409392645) (lf 1409392645)) (lf 126455112851590) (lf 43985364615176) (lf 9003074083391570215076)) (node (node (lf 110512261111941) (lf 3342703) (lf 110512261111941) (lf 110512261111941)) (lf 16040583343) (lf 62128917192783) (lf 139104127393965)) (node (node (lf 117110136283283) (lf 126455112319016) (lf 117110136283283) (lf 117110136283283)) (lf 311318) (lf 9003002017000365523092) (lf 1859795)) (node (lf 8191210140627843104918) (lf 12953559201) (lf 6510338127) (lf 141304224555201))) (node (node (node (lf 1105927) (lf 3260741) (lf 1105927) (lf 1105927)) (lf 97318121808009) (lf 1695949) (lf 9076843046387410583718)) (node (node (lf 113810124955783) (lf 131951059927056) (lf 113810124955783) (lf 113810124955783)) (lf 62126769446929) (lf 132505178595529) (lf 131407143362735)) (node (node (lf 5838659603) (lf 117660629778496) (lf 5838659603) (lf 5838659603)) (lf 1531963) (lf 1108003719927611542) (lf 16577781975)) (node (lf 10625756967207516225560) (lf 11953940561512800755716) (lf 122610245099679) (lf 3293443))) (node (node (node (lf 13355835527) (lf 3293521) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 14832738501) (lf 136904835899593)) (node (node (lf 7674638247921714299016) (lf 1294366) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833297) (lf 8855378520966094717072) (lf 141303419363537)) (node (node (lf 1253401) (lf 123159530176596) (lf 1253401) (lf 1253401)) (lf 68723839311917) (lf 14967070875) (lf 2072701)) (node (lf 29139809902597) (lf 47834058006599) (lf 141302345490641) (lf 3326229))) (node (node (node (lf 40134926016521) (lf 3342687) (lf 40134926016521) (lf 40134926016521)) (lf 15906218125) (lf 7449731087) (lf 68727060930637)) (node (node (lf 10403111059) (lf 109961766567966) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 1744981) (lf 811091)) (node (node (lf 120407194820755) (lf 138553498501216) (lf 120407194820755) (lf 120407194820755)) (lf 106115691307167) (lf 123709890978005) (lf 9445872513900345131196)) (node (lf 1368103) (lf 127007083520135) (lf 1876069) (lf 3293473))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 155653) (lf 155653)) (lf 6912548903) (lf 963883583378350214) (lf 59380406698052)) (node (node (lf 84122371432583) (lf 3342691) (lf 84122371432583) (lf 84122371432583)) (lf 7449485359) (lf 14027448463) (lf 13429788193594314358828)) (node (node (lf 29138736029715) (lf 126454441230366) (lf 29138736029715) (lf 29138736029715)) (lf 32988905898004) (lf 50583239802900) (lf 2056437)) (node (node (lf 18144022454295) (lf 131956831289446) (lf 18144022454295) (lf 18144022454295)) (lf 35738221944865) (lf 139103322218701) (lf 8255299679))) (node (node (node (lf 9463472261) (lf 3260721) (lf 9463472261) (lf 9463472261)) (lf 26940786663433) (lf 114912455598217) (lf 61029808136231)) (node (node (lf 7379454317793297612932) (lf 1179664) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 26941189333009) (lf 62128917192781) (lf 7584211047)) (node (node (lf 810731505810817156) (lf 109963242962996) (lf 810731505810817156) (lf 810731505810817156)) (lf 16711590057) (lf 52232641372183) (lf 16712114405)) (node (lf 35736342749209) (lf 1613893) (lf 6376087583) (lf 1157563659344281824))) (node (node (node (lf 1543626759) (lf 3260743) (lf 1543626759) (lf 1543626759)) (lf 8560081976655523119240) (lf 5436448837) (lf 128108608659657)) (node (node (lf 1187857) (lf 98966247473176) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 123709085556937) (lf 1974385)) (node (node (lf 84023517438318590189256710) (lf 136352327729216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16845873339) (lf 6241869907) (lf 1153058410315284712)) (node (lf 106113677910161) (lf 125908377215173) (lf 1843297) (lf 3326217))) (node (node (node (lf 1122313) (lf 3342675) (lf 1122313) (lf 1122313)) (lf 4094009357) (lf 15906480269) (lf 132506789159081)) (node (node (lf 1543675923) (lf 1736788) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 5704933395) (lf 141303419347121)) (node (node (lf 144128933447761928) (lf 138552693194836) (lf 144128933447761928) (lf 144128933447761928)) (lf 11658900736126696718380) (lf 68725987057755) (lf 68727664902204)) (node (lf 10773132750418941878276) (lf 56630687948871) (lf 1153045214564942032) (lf 3326231)))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 1204357) (lf 1204357)) (lf 6912532487) (lf 40136939708425) (lf 130307766132933)) (node (node (lf 110511187370119) (lf 3342701) (lf 110511187370119) (lf 110511187370119)) (lf 11879702695) (lf 16040845519) (lf 139104396091621)) (node (node (lf 46730922074117) (lf 98967321215016) (lf 46730922074117) (lf 46730922074117)) (lf 12685058197) (lf 121510330785941) (lf 2056439)) (node (node (lf 88521357615247) (lf 138554572243056) (lf 88521357615247) (lf 88521357615247)) (lf 4362469408) (lf 1826911) (lf 8188182622))) (node (node (node (lf 10000375941) (lf 3244349) (lf 10000375941) (lf 10000375941)) (lf 26391030841352) (lf 1044945627757707400) (lf 60480052314150)) (node (node (lf 87420906365063) (lf 105562780467216) (lf 87420906365063) (lf 87420906365063)) (lf 35737416605737) (lf 62127843385361) (lf 7449927759)) (node (node (lf 47830433718291) (lf 125356405981236) (lf 47830433718291) (lf 47830433718291)) (lf 16711688345) (lf 51682885550102) (lf 16980549845)) (node (lf 53330676293663) (lf 55531042054213) (lf 6375989279) (lf 3162371))) (node (node (node (lf 2582715319200744800263) (lf 3195211) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 163831125229612) (lf 7315497029) (lf 132506789404841)) (node (node (lf 1771031555610981269512) (lf 117657945423896) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 132504104607919) (lf 123709085556881) (lf 62129722499121)) (node (node (lf 118208171548823) (lf 123158724870216) (lf 118208171548823) (lf 118208171548823)) (lf 9224227824150620029082) (lf 6376087579) (lf 8389615675)) (node (lf 123708011454617) (lf 117111747289221) (lf 53332555735073) (lf 3211535))) (node (node (node (lf 13745036271621) (lf 3293533) (lf 13745036271621) (lf 13745036271621)) (lf 11879686285) (lf 6376005711) (lf 9150634525732254580904)) (node (node (lf 1812127763) (lf 1884262) (lf 1812127763) (lf 1812127763)) (lf 483379) (lf 14430150867) (lf 8892402629997261095088)) (node (node (lf 17593863929864) (lf 131955757547606) (lf 17593863929864) (lf 17593863929864)) (lf 139101174472877) (lf 68725987057741) (lf 141304224768237)) (node (lf 125906229469349) (lf 12027736546106405347334) (lf 1153045214564843680) (lf 3277083)))) (node (node (node (node (lf 1409359877) (lf 3195179) (lf 1409359877) (lf 1409359877)) (lf 127004935774343) (lf 360328107062231048) (lf 9003074085041039229092)) (node (node (lf 110510650499205) (lf 3260783) (lf 110510650499205) (lf 110510650499205)) (lf 11745419407) (lf 1712209) (lf 139104396091565)) (node (node (lf 10182981044251920580612) (lf 117659019165736) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 409638) (lf 990909030104334484) (lf 2056419)) (node (lf 105014032031887) (lf 12953575585) (lf 53332690001999) (lf 141304224751809))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (lf 11342766217) (lf 745549) (lf 9076870068535266394310)) (node (node (lf 113810124972175) (lf 123154966773776) (lf 113810124972175) (lf 113810124972175)) (lf 35737416572945) (lf 101553901350691461298487312) (lf 132507192058063)) (node (node (lf 47830433718279) (lf 138550545711156) (lf 47830433718279) (lf 47830433718279)) (lf 136352328220824) (lf 1108007568553951430) (lf 16443416757)) (node (lf 53330676293649) (lf 46734412128261) (lf 123710025162959) (lf 3252619))) (node (node (node (lf 13355786375) (lf 3342667) (lf 13355786375) (lf 13355786375)) (lf 12483674284) (lf 14027432133) (lf 136905372803301)) (node (node (lf 97317584773257) (lf 131951596797976) (lf 97317584773257) (lf 97317584773257)) (lf 132503030833321) (lf 132505178546321) (lf 62129655382064)) (node (node (lf 711652314142883974) (lf 136352864600136) (lf 711652314142883974) (lf 711652314142883974)) (lf 68723570860085) (lf 14832853147) (lf 16980598971)) (node (lf 1351717) (lf 1026932878649892996) (lf 53332488618016) (lf 3227925))) (node (node (node (lf 40134925950981) (lf 3277151) (lf 40134925950981) (lf 40134925950981)) (lf 15906218149) (lf 5302181903) (lf 68727060930661)) (node (node (lf 10403094675) (lf 92369580261406) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 14430134419) (lf 1007715)) (node (node (lf 720660063086346376) (lf 126458870415456) (lf 720660063086346376) (lf 720660063086346376)) (lf 1135012671898730668) (lf 12839492374438441861196) (lf 141304224522429)) (node (lf 810742502202318980) (lf 113812943986823) (lf 194620404039779) (lf 3211553)))) (node (node (node (node (lf 2483134469) (lf 3326251) (lf 2483134469) (lf 2483134469)) (lf 126455515504774) (lf 114912455614661) (lf 9003074085041038983332)) (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (lf 16040452239) (lf 53331750412305) (lf 1080994217999302828)) (node (node (lf 99516071190661) (lf 131952670539816) (lf 99516071190661) (lf 99516071190661)) (lf 12953493673) (lf 1098999269653250196) (lf 1859763)) (node (lf 8191210140627843104910) (lf 12953460897) (lf 53332689936415) (lf 141303956250849))) (node (node (node (lf 1006706695) (lf 3293509) (lf 1006706695) (lf 1006706695)) (lf 11342749833) (lf 1794253) (lf 9076870068535266164902)) (node (node (lf 113811198828687) (lf 138548129792016) (lf 113811198828687) (lf 113811198828687)) (lf 91880723694654925561987088) (lf 114912858284177) (lf 131957436235982)) (node (node (lf 2080563207) (lf 123158187999296) (lf 2080563207) (lf 2080563207)) (lf 4094124083) (lf 1108007568553853078) (lf 136356019618006)) (node (lf 10625756967207516225552) (lf 11953940565910847266820) (lf 122609976598687) (lf 3318163))) (node (node (node (lf 11208417415) (lf 3162451) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 15906480325) (lf 136904835899561)) (node (node (lf 7674638256168252850316) (lf 1376296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607913) (lf 8855446076609906966672) (lf 141303419347177)) (node (node (lf 18143619768341) (lf 125358553464916) (lf 18143619768341) (lf 18143619768341)) (lf 68723570810925) (lf 14698569883) (lf 68727732019293)) (node (lf 55528894308389) (lf 56630151028807) (lf 123710025113761) (lf 3211543))) (node (node (node (lf 40134926082057) (lf 3162467) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488437388) (lf 4058707078566841466894) (lf 68727060930605)) (node (node (lf 12013723795) (lf 116558836432926) (lf 12013723795) (lf 12013723795)) (lf 33538661720085) (lf 51132995625029) (lf 811059)) (node (node (lf 120409073901723) (lf 126459138850916) (lf 120409073901723) (lf 120409073901723)) (lf 105565935583406) (lf 139103322218715) (lf 9445872513900345000124)) (node (lf 3154452519) (lf 127008023109831) (lf 59930162520133) (lf 3326241))))) (node (node (node (node (node (lf 155655) (lf 3326245) (lf 155655) (lf 155655)) (lf 56627600613383) (lf 1035941177416278150) (lf 59380406698020)) (node (node (lf 92918464454791) (lf 3178861) (lf 92918464454791) (lf 92918464454791)) (lf 3154436111) (lf 14966972615) (lf 13429734148748914294828)) (node (node (lf 46730922074131) (lf 131951999451166) (lf 46730922074131) (lf 46730922074131)) (lf 12148170917) (lf 46734747664404) (lf 2007267)) (node (node (lf 52229017165847) (lf 136354877866086) (lf 52229017165847) (lf 52229017165847)) (lf 35738154827808) (lf 139103053717709) (lf 8188182622))) (node (node (node (lf 10000343173) (lf 3309873) (lf 10000343173) (lf 10000343173)) (lf 26940786647049) (lf 1044949476249747652) (lf 60480052543558)) (node (node (lf 1207006484530044932) (lf 86871082516496) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 62125695688745) (lf 53331750395921) (lf 62129856897071)) (node (node (lf 954846693886673028) (lf 116560312827956) (lf 954846693886673028) (lf 954846693886673028)) (lf 16711590041) (lf 51682885648454) (lf 16712114389)) (node (lf 53328528793625) (lf 46734412161093) (lf 6376054863) (lf 1157563659344281792))) (node (node (node (lf 2617434119) (lf 3293511) (lf 2617434119) (lf 2617434119)) (lf 385069) (lf 6241787981) (lf 128108608659625)) (node (node (lf 44532435656713) (lf 105563317338136) (lf 44532435656713) (lf 44532435656713)) (lf 97318524493969) (lf 132505178579145) (lf 62129856946257)) (node (node (lf 87421443301523) (lf 138551351017536) (lf 87421443301523) (lf 87421443301523)) (lf 12819325083) (lf 8255152219) (lf 2056315)) (node (lf 123705863954577) (lf 117111478853765) (lf 53332690051153) (lf 3178765))) (node (node (node (lf 22541666164743) (lf 3178845) (lf 22541666164743) (lf 22541666164743)) (lf 7315365933) (lf 8707854109071898083468) (lf 136904835670185)) (node (node (lf 1812111379) (lf 1753174) (lf 1812111379) (lf 1812111379)) (lf 434227) (lf 6107619411) (lf 132507057660081)) (node (node (lf 17593863946260) (lf 123159664394326) (lf 17593863946260) (lf 17593863946260)) (lf 139101174472891) (lf 68725718605909) (lf 68727664771132)) (node (lf 10773348923201055662084) (lf 56630687883271) (lf 1013431976714698912) (lf 3162395)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (lf 10847144907794660253702) (lf 44535120453641) (lf 128108474179749)) (node (node (lf 110512261111943) (lf 3162479) (lf 110512261111943) (lf 110512261111943)) (lf 11879702671) (lf 14966972559) (lf 132507057823949)) (node (node (lf 46732801155093) (lf 105564391079976) (lf 46732801155093) (lf 46732801155093)) (lf 12148056213) (lf 117112149942421) (lf 2023651)) (node (node (lf 105014166282395) (lf 138555109113976) (lf 105014166282395) (lf 105014166282395)) (lf 35738154827808) (lf 53332690034775) (lf 901214))) (node (node (node (lf 11074117765) (lf 3309885) (lf 11074117765) (lf 11074117765)) (lf 26391030824968) (lf 1044949476249747592) (lf 128108608413863)) (node (node (lf 96216999387271) (lf 109960827043856) (lf 96216999387271) (lf 96216999387271)) (lf 26941055115281) (lf 62128917192721) (lf 7449927727)) (node (node (lf 2080579607) (lf 126455917625396) (lf 2080579607) (lf 2080579607)) (lf 16711491737) (lf 118211661586583) (lf 16980549813)) (node (lf 35736342700049) (lf 46734143692805) (lf 105784551419033653416149022) (lf 3187075))) (node (node (node (lf 9597689991) (lf 3244363) (lf 9597689991) (lf 9597689991)) (lf 1433773) (lf 7315628109) (lf 136904835915977)) (node (node (lf 2951623176328392572936) (lf 123155503644696) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 132503030849681) (lf 132505178579089) (lf 62129789829200)) (node (node (lf 118207768879239) (lf 125357748158536) (lf 118207768879239) (lf 118207768879239)) (lf 1548349) (lf 14967087323) (lf 1007707)) (node (lf 123708011454609) (lf 125907840311429) (lf 53332622934096) (lf 3244303))) (node (node (node (lf 40133315338245) (lf 3342685) (lf 40133315338245) (lf 40133315338245)) (lf 15906250925) (lf 7449747535) (lf 9150666052579047833768)) (node (node (lf 3422740499) (lf 1966192) (lf 3422740499) (lf 3422740499)) (lf 417811) (lf 14698586323) (lf 9445818464107209818288)) (node (node (lf 10268893333) (lf 136353804124246) (lf 10268893333) (lf 10268893333)) (lf 139100905971885) (lf 68725718556749) (lf 141304224768221)) (node (lf 125905424130181) (lf 12027736550504854511622) (lf 1153045214430625952) (lf 3293467)))) (node (node (node (node (lf 2483101701) (lf 3244331) (lf 2483101701) (lf 2483101701)) (lf 127005338427527) (lf 40136872591368) (lf 8707908163813707907236)) (node (node (lf 92919001325701) (lf 3285391) (lf 92919001325701) (lf 92919001325701)) (lf 16040452263) (lf 53331750412361) (lf 139104127590605)) (node (node (lf 10182981059645083369476) (lf 123156577386536) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 409622) (lf 1098999269653364884) (lf 2056403)) (node (lf 7010483411371519295630) (lf 17248559295) (lf 6510338135) (lf 141304224686305))) (node (node (node (lf 13221798021) (lf 3195205) (lf 13221798021) (lf 13221798021)) (lf 15637749927) (lf 745551) (lf 9076870068535266394278)) (node (node (lf 113811198713999) (lf 125353990062096) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446953) (lf 101553901350691461298454544) (lf 132507192058031)) (node (node (lf 5838675991) (lf 109964048269376) (lf 5838675991) (lf 5838675991)) (lf 136351522816152) (lf 999917328870719638) (lf 16712130791)) (node (lf 10625612834976808763408) (lf 55531042021381) (lf 123710025162911) (lf 3260675))) (node (node (node (lf 10134610055) (lf 3211601) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 14832771277) (lf 132506789388489)) (node (node (lf 6493974569610265067656) (lf 136349643374616) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766673) (lf 132506252353681) (lf 141303419363565)) (node (node (lf 963853893275631750) (lf 138551887888456) (lf 963853893275631750) (lf 963853893275631750)) (lf 35738221977645) (lf 14967070931) (lf 16846119099)) (node (lf 29140078370853) (lf 1026937276964839556) (lf 141302345490653) (lf 3277077))) (node (node (node (lf 22541666230281) (lf 3293535) (lf 22541666230281) (lf 22541666230281)) (lf 12684992653) (lf 7449862223) (lf 62129722662989)) (node (node (lf 12013707411) (lf 98966650126366) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 14698569875) (lf 1007699)) (node (node (lf 1269787) (lf 131956428636256) (lf 1269787) (lf 1269787)) (lf 1135012671898681516) (lf 12839492372788973043788) (lf 139104127525053)) (node (lf 1026915284316102788) (lf 127008023060679) (lf 15504023779) (lf 3244321)))) (node (node (node (node (lf 2483200005) (lf 3178801) (lf 2483200005) (lf 2483200005)) (lf 1384489) (lf 110514274869385) (lf 1892455)) (node (node (lf 110512261177481) (lf 3187075) (lf 110512261177481) (lf 110512261177481)) (lf 8781505959783715618958) (lf 53331750395977) (lf 1135039063399170220)) (node (node (lf 117108257235077) (lf 136350717116456) (lf 117108257235077) (lf 117108257235077)) (lf 12953493657) (lf 1761367) (lf 1728691)) (node (lf 8191210140627843072142) (lf 17248559281) (lf 6510338079) (lf 141303956250817))) (node (node (node (lf 1543577607) (lf 3342661) (lf 1543577607) (lf 1543577607)) (lf 15637749925) (lf 1794255) (lf 9076870067985174806694)) (node (node (lf 783713206245908614) (lf 1245208) (lf 783713206245908614) (lf 783713206245908614)) (lf 91882494649641645491191848) (lf 132506252353743) (lf 131957436235950)) (node (node (lf 47830836371463) (lf 125357211287616) (lf 47830836371463) (lf 47830836371463)) (lf 8254890043) (lf 9076798001593970114710) (lf 2039929)) (node (lf 88521357598865) (lf 11953940565911115702276) (lf 1008928926708973774) (lf 3326211))) (node (node (node (lf 13355901063) (lf 3227987) (lf 13355901063) (lf 13355901063)) (lf 4094009381) (lf 13758931085) (lf 128108474212521)) (node (node (lf 7674638256168252850312) (lf 1474612) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030800529) (lf 1728595) (lf 132507057856721)) (node (node (lf 13745439023113) (lf 126458065109076) (lf 13745439023113) (lf 13745439023113)) (lf 11658630518499585720364) (lf 9224371956933029675162) (lf 68727731888189)) (node (lf 55528088969221) (lf 56630687899719) (lf 141302345474257) (lf 3227927))) (node (node (node (lf 79791760533807327459983364) (lf 3195235) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433647) (lf 14027448519) (lf 62129722466349)) (node (node (lf 14161240211) (lf 117658348077086) (lf 14161240211) (lf 14161240211)) (lf 32988906012708) (lf 51132995624981) (lf 679987)) (node (node (lf 102265185853586) (lf 131956697071716) (lf 102265185853586) (lf 102265185853586)) (lf 105565935583390) (lf 139103053766869) (lf 9445872513899808129212)) (node (lf 25841275035655) (lf 118211393151111) (lf 59930162520101) (lf 3178789))))) (node (node (node (node (node (lf 141838207991812) (lf 3211559) (lf 141838207991812) (lf 141838207991812)) (lf 3154436103) (lf 1035945575865442438) (lf 55531914428452)) (node (node (lf 110510650499207) (lf 3195245) (lf 110510650499207) (lf 110510650499207)) (lf 7449468967) (lf 16040714439) (lf 13429788193594314162220)) (node (node (lf 46732801122323) (lf 136350046027806) (lf 46732801122323) (lf 46732801122323)) (lf 12148170901) (lf 50583239688212) (lf 2007251)) (node (node (lf 423355959239458838) (lf 138553901154406) (lf 423355959239458838) (lf 423355959239458838)) (lf 4362567728) (lf 1008927827197329612) (lf 999534))) (node (node (node (lf 11074084997) (lf 3326257) (lf 11074084997) (lf 11074084997)) (lf 26391030841380) (lf 936859236700815496) (lf 60480052543526)) (node (node (lf 112161729912964) (lf 92368640737296) (lf 112161729912964) (lf 112161729912964)) (lf 35737416622097) (lf 62128917192777) (lf 7584211023)) (node (node (lf 1237015) (lf 117659824472116) (lf 1237015) (lf 1237015)) (lf 12953395353) (lf 51682885648406) (lf 16712114357)) (node (lf 35736342749201) (lf 55530505183301) (lf 52232641437727) (lf 1157563658807279808))) (node (node (node (lf 4764917767) (lf 3342663) (lf 4764917767) (lf 4764917767)) (lf 483373) (lf 7315529805) (lf 136905372803303)) (node (node (lf 44533509398537) (lf 109961363914776) (lf 44533509398537) (lf 44533509398537)) (lf 132503030849705) (lf 114912724066449) (lf 62129856946225)) (node (node (lf 118207768879251) (lf 116561655005256) (lf 118207768879251) (lf 118207768879251)) (lf 12550824091) (lf 6241869851) (lf 1024123)) (node (lf 123708011454623) (lf 125907571875973) (lf 53332690051105) (lf 3244301))) (node (node (node (lf 40133852209159) (lf 3244381) (lf 40133852209159) (lf 40133852209159)) (lf 11879686309) (lf 1695823) (lf 9150666052579048063144)) (node (node (lf 3422724115) (lf 1835104) (lf 3422724115) (lf 3422724115)) (lf 3959857203) (lf 5839151123) (lf 9445818464107210014928)) (node (node (lf 13745371906056) (lf 125358687682646) (lf 13745371906056) (lf 13745371906056)) (lf 139100906021045) (lf 53332555767885) (lf 563017030879117372)) (node (lf 10773348927599370608644) (lf 12027736550504854519879) (lf 1153045214564941984) (lf 3195163)))) (node (node (node (node (lf 9798992004) (lf 3326247) (lf 9798992004) (lf 9798992004)) (lf 96218610196615) (lf 44535120437257) (lf 130307497435301)) (node (node (lf 84122371432581) (lf 3211631) (lf 84122371432581) (lf 84122371432581)) (lf 16040468655) (lf 16040714383) (lf 132507057823917)) (node (node (lf 46732801122309) (lf 109962437656616) (lf 46732801122309) (lf 46732801122309)) (lf 9002857884217955877012) (lf 121510330671253) (lf 2023635)) (node (lf 88521357582479) (lf 12953575613) (lf 6510338139) (lf 141304224751857))) (node (node (node (lf 13221601413) (lf 3326269) (lf 13221601413) (lf 13221601413)) (lf 11342766245) (lf 1044949476249731208) (lf 127008828350631)) (node (node (lf 113809185431687) (lf 116557896908816) (lf 113809185431687) (lf 113809185431687)) (lf 62125695672361) (lf 101553310987325458780586000) (lf 7449731119)) (node (node (lf 47830836387863) (lf 131953475846196) (lf 47830836387863) (lf 47830836387863)) (lf 105565197238424) (lf 122609976533143) (lf 16443547861)) (node (lf 53328528744465) (lf 55530236715013) (lf 123710025195735) (lf 3195139))) (node (node (node (lf 10134560903) (lf 3260747) (lf 10134560903) (lf 10134560903)) (lf 1532077) (lf 6241755149) (lf 136904835915945)) (node (node (lf 2951695233922430500872) (lf 125354526933016) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 106114751766697) (lf 132506252353737) (lf 62129789829168)) (node (node (lf 118208171532435) (lf 126457259802696) (lf 118208171532435) (lf 118208171532435)) (lf 35738222026805) (lf 14832853203) (lf 1007675)) (node (lf 864779649745617040) (lf 125908377182341) (lf 53332622934048) (lf 3260687))) (node (node (node (lf 22541666164741) (lf 3211615) (lf 22541666164741) (lf 22541666164741)) (lf 12684992677) (lf 6375989319) (lf 9150666052578913616040)) (node (node (lf 5570224147) (lf 2031736) (lf 5570224147) (lf 5570224147)) (lf 3959840787) (lf 14295916691) (lf 9445818464106941382832)) (node (node (lf 10805780629) (lf 138552827412566) (lf 10805780629) (lf 10805780629)) (lf 864795044787683500) (lf 12839366271999406669900) (lf 139105067180253)) (node (lf 125906229502117) (lf 118211393167559) (lf 1859683) (lf 3326235)))) (node (node (node (node (lf 4630585349) (lf 3260715) (lf 4630585349) (lf 4630585349)) (lf 95668787273862) (lf 43985364631560) (lf 9003056068993060733092)) (node (node (lf 110511187370117) (lf 3309935) (lf 110511187370117) (lf 110511187370117)) (lf 12819226767) (lf 62127843434569) (lf 139104127590573)) (node (node (lf 117108257235091) (lf 125355600674856) (lf 117108257235091) (lf 117108257235091)) (lf 3355754518) (lf 1098995421161226388) (lf 2056371)) (node (lf 8191075032088930599054) (lf 12953559217) (lf 53332690001951) (lf 141304224686273))) (node (node (node (lf 7231862348606289805445) (lf 3227973) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879653541) (lf 181425459019852) (lf 8781695141208057757862)) (node (node (lf 96217938911367) (lf 126453501706256) (lf 96217938911367) (lf 96217938911367)) (lf 62125695639569) (lf 123709085573321) (lf 132507191861423)) (node (node (lf 2080563219) (lf 116561118134336) (lf 2080563219) (lf 2080563219)) (lf 136352328122520) (lf 1108007568553951382) (lf 16712130775)) (node (lf 10625756950164884619280) (lf 11953868503918762827780) (lf 123710025097375) (lf 3285391))) (node (node (node (lf 11208351879) (lf 3244369) (lf 11208351879) (lf 11208351879)) (lf 3288703013) (lf 15906513101) (lf 132506789388457)) (node (node (lf 7674566190327676371080) (lf 138548666662936) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607917) (lf 8855446076609906966728) (lf 132507192107217)) (node (node (lf 963857191810515078) (lf 117661971955796) (lf 963857191810515078) (lf 963857191810515078)) (lf 68723839311925) (lf 16846151899) (lf 138555311210682)) (node (lf 55528357437477) (lf 1630279) (lf 123710025212065) (lf 3293461))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 40133852274697) (lf 40133852274697)) (lf 15906349229) (lf 6375989263) (lf 62129722662957)) (node (node (lf 14161191059) (lf 105563719991326) (lf 14161191059) (lf 14161191059)) (lf 102266662445202) (lf 981902380739747986) (lf 1007667)) (node (node (lf 1270064574955216914) (lf 136354475212896) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 106115691405471) (lf 12839492374438441812044) (lf 9445872513900345131228)) (node (lf 1026919682631049348) (lf 118210990497927) (lf 15436906723) (lf 3277089)))) (node (node (node (node (lf 4630683653) (lf 3211569) (lf 4630683653) (lf 4630683653)) (lf 26940786663461) (lf 128107132035271) (lf 61029808365639)) (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 62127843418185) (lf 1135037413527748780)) (node (node (lf 117110136316053) (lf 138549740404776) (lf 117110136316053) (lf 117110136316053)) (lf 16711688373) (lf 52232641470487) (lf 9224480056518695862450)) (node (lf 1318945) (lf 17248559265) (lf 6376087639) (lf 141303956119745))) (node (node (node (lf 2617319431) (lf 3211591) (lf 2617319431) (lf 2617319431)) (lf 11879653513) (lf 14631420108) (lf 132506789404901)) (node (node (lf 927828394321764486) (lf 86871619387416) (lf 927828394321764486) (lf 927828394321764486)) (lf 91882494582086001678942224) (lf 123709085573265) (lf 131957436039342)) (node (node (lf 5838725143) (lf 126456722931776) (lf 5838725143) (lf 5838725143)) (lf 549472143847866394) (lf 1794139) (lf 17249018101)) (node (lf 106113677910169) (lf 117111747322053) (lf 1008928926708908190) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3277139) (lf 13356032135) (lf 13356032135)) (lf 3020201997) (lf 15906611405) (lf 136905372803273)) (node (node (lf 7674638256168252833928) (lf 1572928) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607889) (lf 5839167571) (lf 132507057856689)) (node (node (lf 18143619768329) (lf 131955623329876) (lf 18143619768329) (lf 18143619768329)) (lf 11658900736126696767532) (lf 1810525) (lf 68726792364093)) (node (lf 55528894341157) (lf 47833655336967) (lf 141302345474209) (lf 3277079))) (node (node (node (lf 79791760605864921497911300) (lf 3228003) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719399) (lf 14966989007) (lf 68726792429645)) (node (node (lf 7748434236364146507923) (lf 123155906297886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32988906012692) (lf 51132995510293) (lf 67076786634802)) (node (node (lf 119859250946194) (lf 136354743648356) (lf 119859250946194) (lf 119859250946194)) (lf 105565935485086) (lf 123709890928845) (lf 9335178535360133824700)) (node (lf 56628003282983) (lf 127007486173319) (lf 55531981545509) (lf 3195173))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14924c7c3dd0a49 0x1e224c8c3e30b26 0x137c29349938e8e 0x1d8437a8500932b) (w 0x266637a8788932f 0x25e0458097001d 0x1df63c087030ef9 0xb943c0c10d05fd)) (q (w 0x26761ee852a9337 0x264a4cfc10d02c9 0x1c1430d49a18b3a 0x7ec18946158c2a) (w 0x20540f2824b0c37 0x1ec43d687b30ffa 0x3024d1c0070f56 0x1c6c31a49a58536))) (q (q (w 0x4d40b249a78e22 0x26ae35187869353 0x10fc05380af01b1 0x1a2c01983d2935b) (w 0x1d443bb85110a2a 0x5f24d7c4ed0e56 0x1bdc18a49b181e6 0x10fa4dac7891367)) (q (w 0x149a4dbc5b70b62 0x1c1c28949b98dfa 0x1c5428a45138a36 0xc5228dc72b0eee) (w 0x26f609f89bb85ca 0x10124dfc4df0a05 0x270629a85370e72 0xc3a4e1c7470ec9)))) (q (q (q (w 0x52400749c58476 0x1c3c29d49c7828a 0x16cc1f785358a6a 0x27261e285168a77) (w 0x225440549cb8242 0x250c196890c9017 0x258c345895a939b 0x1cb44c649cf92be)) (q (w 0x1c2c3bb498d8e4e 0x25140e3890893a3 0xc7448649d392f2 0xde412949d58642) (w 0x47c28a437786ee 0x241c0e3894293af 0xcac4e649d992ee 0x277644f884a93b7))) (q (q (w 0x27344ed83271239 0x72c0df88fe939b 0x2786390874293bf 0x204a4f1c7250e85) (w 0x1be430349e5913e 0x27a632e861093cf 0x14e24f5c3f50c71 0xca446a49ed87ea)) (q (w 0x27364e688c1118a 0x14da4f7c7470f09 0x1bd43c249f18b6a 0x23124fac52513e7) (w 0x27de4ea88c10636 0x1e1a4fcc3bf0a21 0x1ccc4eb49fb8e8e 0x27f61fb853493af))))) (q (q (q (q (w 0x1f9a3dbc7b70f9d 0xcb446d47cf913e 0x238a4ffc8ef0fcf 0x50a500c8dd023e) (w 0xb3c1294a038fb6 0x281619388da859f 0xb941804a0791be 0x282e00a80131413)) (q (w 0x144a142c2850625 0x133c2f64a0d877e 0x284637b8786941f 0x1f82509c68b0ef9) (w 0x1c5c3bc47bb8f76 0x1cac4b047098e12 0xc9c48547e18e42 0x24924eac9d51242))) (q (q (w 0x214250ac72d0e56 0x92c21b881910ee 0x254c3938922942f 0x286e08c800e9433) (w 0x11e6239847913e9 0x1dea4fac3f7001d 0x287e3968a1d86d2 0x206e12587bf1035)) (q (w 0x1452510c7070a71 0x1bec3034a2389d6 0x289e3a98252944b 0x1e323eec89b0fb9) (w 0x114c2164a298d46 0x1efc3f14a2b8856 0x28b6348877c8fc7 0x2482517c3f70a71)))) (q (q (q (w 0x24e2518c9290396 0x1df2519c9650396 0x16d429a4a358ce2 0x28e63a68788946f) (w 0x157251dc6f70f11 0x160c2f14a3d8ea2 0x290637e8504947f 0x1b0240cc8190495)) (q (w 0x1e843774a43890e 0x291e22d86e6948b 0x1534524c459087d 0x17ac2f684851497) (w 0x293e350878c949b 0x3a528c9990a4d 0x2522529c14d028e 0x286a52ac3fb07e2))) (q (q (w 0xb9417f4a578242 0x10bc013830e94b3 0x144c2c2845506e6 0x13bc21f800f077e) (w 0x1c7a52dc71d09da 0x10fc1798a5d8aa2 0x14541e283bf001e 0x296e52b8a5b0a2e)) (q (w 0x47452fc117001d 0x298e04d817294c3 0x1452532c7470ec5 0x1d5a525c5171496) (w 0x270a533c2510aae 0xc944924a6986ae 0x15642de49259192 0x29ae0ce8195090a)))))) (q (q (q (q (q (w 0x10fa536c3c30c2d 0x1d5438f4a6f89da 0x9341288a5a94e3 0x16542924a5b842e) (w 0xc7c1918a5a94e7 0x3c40074a5b8e4a 0x29de128875694eb 0x29e621b89dd111d)) (q (w 0xe8c2084a7b8d62 0x29fe51d831294fb 0x6ac1c54a818b2a 0x2a1603c88a09507) (w 0x1a72543c89b0f61 0x2a26308861704e6 0x7ca545c36d04a5 0x157c28c4a8d8062))) (q (q (w 0x2a2e1b38a8a951f 0x10dc0038a871099 0x2a460108228950f 0xbf2549c3cf1511) (w 0x226c4264a9585ca 0x2a6634a8610952f 0xc4a54dc6950c25 0xb941894a9d8df6)) (q (w 0x65c1a2837a953f 0x1efc3de437b833a 0x1efe17980fe8f7b 0x1404550c6f90c05) (w 0x2a9635887869547 0x1492553c1db044d 0x1d1c3b04aa989be 0x2ab637c85049557)))) (q (q (q (w 0x1822557c7510e3d 0xeac49a4ab183b6 0x129c2e94ab3927a 0x1bbc13686e6956b) (w 0x2ae615a838a956f 0x2ade3738ab70d3d 0x2aee1458231042d 0x8aa55ec3570719)) (q (w 0x105a55fc07b056a 0x2b0e03d8ac1894e 0x18b4562c7350e85 0x2b2603d8416958f) (w 0x1654565c1350a55 0x2b3e33d8762959b 0xe32568c4a70ba1 0x238a569c6ef053e))) (q (q (w 0x174256acac70e4a 0x1ba44974ad7895a 0x140256cc6710ce6 0x1c9c46e4adb8756) (w 0x8c456c8aaa95bb 0x15a4318862d0646 0x2b6633887608463 0x1c8c1178adf8c26)) (q (w 0x18bc316892b0e8e 0x2a7a118c2310ad2 0xc8c1188ae183f2 0x2b8e1ab87648463) (w 0x1ecc40ac8150495 0x1a572c0070f62 0x2b7a3d8c7b30f62 0x1c8c30847b38e46))))) (q (q (q (q (w 0x2b9e37e850295bf 0x1ecc4b34ae98ad2 0x2ba418081d303b6 0x26fc317862d07ea) (w 0x141a574c5690e8e 0x2b9c1804aeb8756 0xa4414583a095cf 0x2bb603d88e08523)) (q (w 0x22f4086856915cd 0x1ec0b54aef95aa 0x85c148819f15e3 0x76c3d9894d127a) (w 0xd5c5748aef03a6 0x18b402f8765069a 0x43411885690c5e 0x236c3a38ad5117a))) (q (q (w 0x1a7a574cad50462 0x2bbe37486ef08ae 0x245c49e8abf12f9 0x2bd61d5841495e7) (w 0x2bcc126828b15dd 0x7e4495831f042e 0x2be6339876095ef 0x9341458aef1236)) (q (w 0x2bbe3ac8747042e 0x2bbc57dc07b0829 0x15a43ac8af70756 0x2bde127875695df) (w 0x2b1a57ec4930ddd 0x17c1eb8aef0e46 0x2b5411886310c5a 0x29ca118cae9117a)))) (q (q (q (w 0x28641fa892709be 0x18c61eb873d0e4e 0x254450cc1b11571 0x1d40b44aef926a) (w 0x16542ce88fc95ff 0x8c431887429603 0x18b439a8ad515d2 0x18c622983d08463)) (q (w 0x29c256ac1270631 0xd40f94ae989e2 0x248c1d5892a9607 0x2c1e1eb8afa960b) (w 0xc4a584c81b1131 0x227c3d74b0b8dfa 0x2c363588007111e 0x1e1c0988b0f8b32))) (q (q (w 0x41408583190f12 0x85c13e8b0b0a06 0x1d1c02f81f90c3a 0x1e9c36188bd0ad2) (w 0x8c42e187590702 0xe8c30b8b049617 0x8bc18986fd0a02 0x1cfc5718b0b0646)) (q (w 0x1d1c317862d03f2 0x1cfe118856907ea 0x236a585c44b0ec1 0x4042834b1195da) (w 0x2c5610882529627 0x2484339879d125d 0x4345044b179256 0xed41d6894c9633))))))) (q (q (q (q (q (q (w 0x15a458b87609637 0x4342b48506962f 0x254258bc747162e 0x2acc1d5879d15f2) (w 0x8c43a38569162e 0x1cfc1fa88e9117a 0x1ecc0e98ae6962f 0x242a3d9c747021a)) (q (w 0x1e74194892f1586 0x2c5c3d989231242 0x22f4317862d07ae 0x1cfc2b483f50462) (w 0x2b9e22d83d08f67 0x1c7c3ab8251042d 0xf4427982f30876 0x2b7c3098035001e))) (q (q (w 0x2b6258bc72300be 0x2c5a58ec7470ad2 0x1ecc58e861303d6 0x13e4317862d0e6a) (w 0x1ece391875907ea 0xd5c08686f705fd 0x129c2084ae395c6 0x140c37a8760962f)) (q (w 0x2c7e37b8760963b 0x237a590c6f30c05 0x67c0b54b238f3a 0x21364268436964b) (w 0x1042593c67311d1 0x23842538b298756 0x2c8c1eb88e911da 0x1ecc11883f50e7e)))) (q (q (q (w 0x1cfe37a87648463 0xd41e847b38a02 0x2cae13781f29647 0x2b1a596c3ab15f5) (w 0xad45534ac78e42 0x2cc60d885d0965f 0x24d44868ac31281 0x2cd6086816a9667)) (q (w 0x243c59bcab912a1 0x2ce403d82289673 0xf5c0e98b330362 0x1e4c3c7822f11b6) (w 0x22f40fc83f5158e 0x28e01380a29667 0x2bca55fcabf11b5 0x4341804af3965a))) (q (q (w 0x2ce6096899e965b 0xc8c59dcae111b9 0x2cfe0d888de967b 0x2ce25a0c10d11b9) (w 0x2afc46f4b43834a 0x2afe59e88bd03f2 0x2d1603d8077114d 0x1cd455f87930e85)) (q (w 0x184a55fc7210c5a 0xfd44704b478d2e 0x4b418c4abf957e 0x25443c787429693) (w 0x1c841fa862d0e6a 0x10fc54d8af29697 0x1d0c3c9878f1236 0x2b544e04af389e2))))) (q (q (q (q (w 0x17c0fc8a7f0b16 0x2d2c57983fb07ea 0x1c845998b3d157e 0x18b40fc873507ae) (w 0x270645e83fb0c5e 0x1a55fc5670a01 0x4c43d5c7ad0f56 0x2b565a189088f5b)) (q (w 0x8c611889c111e1 0x239426f83d714e5 0x4c40b442318462 0x2bce08081649383) (w 0x16542e74b33824e 0x2d2e084816a967b 0x85a5a6c4dd14e5 0x8c44714b4f80be))) (q (q (w 0x2d4e172831696a3 0x14525aac59511c9 0x10fa5abc1010abe 0x145422c8b598afa) (w 0x16145ac4b5b8a2e 0x3c019851116b3 0x13ac29b8b5b01e2 0x1c8402f873507f6)) (q (w 0x17425aac58b16aa 0xf5c5654b5b8d92 0x2d765aa83f511ca 0x238447684a71661) (w 0x1e4c5aa878f11be 0x22f45638b5116ba 0x1cd41f88a5a958f 0x18b6317862d00be)))) (q (q (q (w 0x3a317c029001d 0xc8c46d4a5b89de 0x2d561e7861696a3 0xdca5aec6fd0a51) (w 0x9441268ac7063e 0x49c59f816896bf 0x238429b831f00f6 0x1cd41fd84eb1496)) (q (w 0x17c52b8727117a 0x3a525c62d16a2 0x13bc1878b51806a 0x295c28a85130e3a) (w 0x16245af805f0e4e 0x10f421c85c3158e 0x17c3168a4b0806 0x292e03d81688c5b))) (q (q (w 0x17c191862d042d 0x14da118c23111c6 0x1d92316c1270b16 0x1f92563c2ff0dee) (w 0x165429547e5913a 0x2d861e7851296bf 0x2cea5b1c5951225 0x1d1c3b342318462)) (q (w 0x23b259dc6710ecf 0xc9446e4b65856a 0x23c2118c23116cf 0x23c06b4b698e42) (w 0x2db6581861096d7 0x8c25b7c4f1087d 0xb40f9423195c2 0x2dce29b88e496e3)))))) (q (q (q (q (q (w 0x204e44f88130495 0x238a5bacb090d61 0x13ac29b4b778ad2 0xd241a3871e96f3) (w 0x19ec1ad8762868f 0x2dee533871e8693 0x277621b89dd10dd 0xdca1a3c34702fd)) (q (w 0xdd21b9c24d04a2 0x17921b8c371049e 0x116c30943758b6a 0x2dfe013842e96fb) (w 0xe225c0c4eb0a2d 0x16a43c44b83833e 0x2e1e37d8604970b 0x1ec1154b898602))) (q (q (w 0xf742d4852a9717 0x14a437c8624971b 0x2e4605880dc971f 0x201a5c9c6a30f09) (w 0x18e24f2c24b13ca 0x2e5639a86410bea 0x14ca5cbc5b30a65 0x14e25ccc4f10b5e)) (q (w 0x1bcc3b04b9b89e6 0x22b25cfc603173b 0x189a5d0c07b00ea 0x227c41a4ba38be2) (w 0x121c35f483590aa 0x1aac3568a16974b 0x2ea637c8628974f 0x1a8c5d5c2030c55)))) (q (q (q (w 0x2ebe2d48992975b 0x1b3a5d8c6a30c49 0x1bcc3124bb38d46 0x2ede26185ec976b) (w 0x19c43bc4bb98b06 0x2ef62da85ea9777 0x2efe25e85b30bd5 0x18f25e0c6730ec5)) (q (w 0x19cc3044bc387ae 0x2f1e2558418978b 0x2c414e4bc980f2 0x2ea65d485289797) (w 0x1de25e6c3d70c51 0x14c31c4bcf8d16 0x2f4e08f851697a3 0x2f4a5eac63d0cd9))) (q (q (w 0x17b25ebc73309d6 0x133c3774bd988ae 0x118c0534bdb8caa 0x1ef63de800697bb) (w 0x18e25efc5af0a69 0x2f862fa863f0e72 0x14a25f1c0790831 0x2ac06e4be587ba)) (q (w 0x2fa61fc842c97cf 0x22e615a82b31171 0xf745f5c5f10c51 0x2fbe3a2877e97db) (w 0xf0c0fa4bf18ce2 0x22bc15b895e97e7 0x133c324842c97eb 0x254415b88ac97ef))))) (q (q (q (q (w 0x2fee25588a097f3 0x179a5fec5810a29 0xd941294bff8b16 0x17d43194c0186d6) (w 0x3016350863c9807 0x301e45582b71281 0x20da5fbc3f917ed 0x2a5e1dc8437152e)) (q (w 0x1ddc604c7130c31 0x3036513877a9817 0x303e4aa83ab1301 0xb6016827103e9) (w 0x278a4d2c48f1349 0x1ca454d4c118e6e 0x29b63978a6c9537 0x2d525a3c729168d))) (q (q (w 0x1ccc5e94b558e5e 0x276e39e89da97a7 0xc625c6c12f1719 0x1ca46054c13827e) (w 0x11e62d284789817 0x1a549c72f1525 0x1ebc00347b98f72 0x1e3da80068f5f)) (q (w 0x92a3dac8110495 0x212421b424b902e 0x205e42584369023 0x10da424c84f086d) (w 0x214c21b484b90a2 0x213e43084e8886f 0x13a2428c85d09d1 0x218c274485390be)))) (q (q (q (w 0x13a642d84e890bb 0x17ca42dc87f0be5 0x21f42f9485f9106 0x218e44085f290c3) (w 0x22322f9c87b0be5 0x22743da487b913a 0x204644e88108f6b 0x17ca274c89d09d1)) (q (w 0x227c3ff45f3913a 0x21f644f88868fff 0x205a3d7c89f0f5d 0x227c4304817913e) (w 0x1f4e44d87d290c3 0x2022400c89b1001 0x226c41b48099136 0x210644d8840906f))) (q (q (w 0x216a428c89b10a1 0x2254449485b9136 0x20e644a883890ff 0x208a3e4c8950f91) (w 0x22544214823912a 0x1e44a80069087 0x2122125c8950495 0x21dc3eb4849912a)) (q (w 0x1fb643b87ec8faf 0x20ea3fcc8770ff1 0x21dc422483b90ee 0x216643b8858908b) (w 0x21d2435c87710d5 0x21dc3dc487590ee 0x212e43b884a8f73 0x2012427c877109d)))))))) (q (q (q (q (q (q (q (w 0x20c43f748059062 0x203e418880e8fdf 0x1f623e1c8310f85 0x20c441747d99062) (w 0x1fee41887fa905f 0x26ba413c831104d 0x244d648318876 0x22060ed8b8890ef)) (q (w 0x220e0ed8a2505f9 0x3a443c08b17ed 0x224e277888d878a 0x1cac2c085150a26) (w 0x226e1ab88f0912b 0x227617482e715c9 0x133c32a83c3085d 0x26b65c382fc913f))) (q (q (w 0x1dea4d7c13f0629 0x1c545c3c69b04ee 0x1cac28a851308b6 0x10b25c4c5810a36) (w 0x285a60ac4cf0cc6 0x1814303825b0896 0x248c1ee892c982f 0x24bc351892c9833)) (q (w 0x30764de892e9837 0x237260fc2b90715 0x2e1c3bb4c2186ae 0x308e25e85e2970f) (w 0x1b4a52dca5b13ad 0x76c17e4c258956 0x30a61d18518984f 0x30ae5e086f7184d)))) (q (q (q (w 0x18f4616c6a10f0d 0xc52617c7130e8a 0x6c455a4c3185c6 0x30d641983b69867) (w 0x1814301881103ba 0x2e765ce8604986f 0x30e627184e1150d 0x237a61dc4a70831)) (q (w 0xeac61d4c3d86d2 0x30fe47188e11622 0x1a6a620c4a30ba5 0x162c29e4c4384e6) (w 0x311e52082fe988b 0x1df43bd826d144d 0xb541648252944f 0x8b403180de9893))) (q (q (w 0x312e10e81d3005a 0x305a626c1290f61 0x189a627c6fb05d6 0x31462f886a30406) (w 0x19ba629c6bf0c79 0x28e262ac63d07ea 0x128c21b4c578b1e 0x3ac0bb4c598932)) (q (w 0x316e33a86cc81d7 0x1e3262ec7150a71 0xc6262fc5c90d92 0x206a630c1670446) (w 0x1b2462c87870e9e 0x80c5d14c6398ae 0x16462c885ce98cb 0x26d2633c129150d))))) (q (q (q (q (w 0x1d143bd4c69825a 0x17bc62a863498d7 0x8740fc821f0c0a 0x31b61758ae498ab) (w 0x31be114831303ba 0x1b0c35086c718a9 0x2574638c73918ab 0x1812639c95b0406)) (q (w 0x4a437d8c6f044a 0x31cc18c83130262 0xabc152895b0d8e 0x1ed4414836098df) (w 0x24040e188b486c3 0x31d600387de98e7 0x140c63bc15b0629 0x56c618830e98f3))) (q (q (w 0x22243444c7b8202 0x112c2834c7d9096 0x1584270850298ff 0xd8c3a7833f02ee) (w 0x1c41688190fd6 0x59c09483110f72 0x77410081fb18f6 0x8b411581d303ae)) (q (w 0x694396875905f2 0x320e61c85009903 0x42c08281310f79 0x592642c16b02d2) (w 0x1ef2643c129020a 0x3214644c06f00ca 0x166421b4c8b990e 0x31642e985d10ace)))) (q (q (q (w 0x10da646cc571916 0x1b4c36886750d4e 0xbac0948314991f 0x8040fd881b0f7a) (w 0x8b411581dd03ae 0x324e17683149923 0x32246484c958252 0x15842804c89992a)) (q (w 0x15842c785ce9923 0x32662af8a34992f 0x1a6a2c8c5610b21 0x289c3bc8c9b88be) (w 0xb2616a82c90ea6 0x141216ac6fd0629 0x159c6204a279872 0x3276055800e9883))) (q (q (w 0x54464fc14f001d 0x46464e80dc9943 0x315c62c8c8e993b 0x1f52647c8e91912) (w 0x5440074ca3800e 0x329638882f30a6e 0xeda653c45d014d 0x32a6301860503ba)) (q (w 0x32ae40888650ae9 0x162c3c44cad8a82 0x32c629b8745195f 0x18a2659c121001d) (w 0x16743c64cb58406 0x32e61f98426996f 0x145265dc58513f1 0x16e421f4cbd8242)))))) (q (q (q (q (q (w 0x2ec2660c5bb197f 0x18043694bb18be2 0x1ec2538419045a 0x2fc65f887849987) (w 0x3154662c6f70625 0x313a62ac78d0f12 0x49c18c8315043e 0x313e2c585990a7a)) (q (w 0x1a9c3a78567142d 0x315c3c687890b9a 0x33261fa88ea998f 0x315c62882a5189e) (w 0x332c39c88ea9997 0xabc1528c5f198e 0x8043de4ccd98a2 0x10dc668c319199f))) (q (q (w 0x140c1d883b502b6 0x331c2e385990a02 0x317c26e8c9518ae 0x333615782a5199a) (w 0x1ec669c3ab0831 0x8746668c3e99ab 0x33361008316987f 0xc54085820118d9)) (q (w 0x318664a8c610632 0x2f9a61fcc3f11d1 0x19c43664be7810e 0xec41da8c3898db) (w 0x335e09885030a0e 0x238c6478c3f11c9 0x30fc64688e2987f 0xf5c56188e0987f)))) (q (q (q (w 0x173462b8c4f1996 0x23ac39c82a518be 0x4c46264ccb98a2 0x315266cc317189b) (w 0x23ac39c8ccb0b8e 0x23a447284eb18a2 0x2a3a62acc3f191e 0x5ac2e983a30202)) (q (w 0x2a3e03d84a70832 0x313c665ccc911c1 0x174c2a082a518a2 0x4844fa4cdb8ba2) (w 0x253428a85330232 0x157c2758a8f19b6 0x27d62e8858b0ba6 0xe8c0b582250c11))) (q (q (w 0x25ec28a85110202 0x1dfc33886cd0d46 0x27d4275870b0e72 0x318c39685d30abe) (w 0x27f24fac2af054a 0x4840b2800f024e 0x336e28a81010232 0x162c28a8b330a6d)) (q (w 0x13ac2e985d10abe 0x337635186cc9667 0x30fc64789f511c9 0x4b418a49f598aa) (w 0x2ccc39c893e98ab 0xabc1528c6318a2 0x24f449c8b3f056a 0x1cb461f89f506d2))))) (q (q (q (q (w 0x27f24facc8f056a 0x2cce00789fd82a2 0x171c2cc815b19ad 0xabc1528cc718c2) (w 0x1b1c3c34c3f98be 0x26042b487470ec2 0x31bc4fd4c3f987e 0x1b3261fcc3f12c6)) (q (w 0x256c3398c6318de 0xa9461f8c8d12c6 0x1d1c5e04c3f855e 0x317e414835c9783) (w 0x31be19e8c618f6a 0x1d2419e881b18b1 0x323e3b487610ba6 0x331e33985691739))) (q (q (w 0x30fa66bc21f0625 0x204462f4c3f93ea 0x12642518749067a 0x75c36987690ec2) (w 0x317e2b48cc70ce6 0x23c41c082f911d2 0x30da663cc3f13ea 0x264a61bc6f30e92)) (q (w 0x128c61b87610b8a 0x19cc66186d30932 0x331c4b1895b186f 0x24f2661cc3f13ea) (w 0x317a663c1b118be 0x23c466388e90716 0x6c41c54c5f85f2 0x330c62f8937198f)))) (q (q (q (w 0x1d8261fc9f5187e 0x264a62fc76918de 0x19cc62f8c6f8b8e 0xbe415a82a5055e) (w 0x31c44754cc391e2 0x32a417585f10626 0x204442588331032 0x13e42e886cd08ea)) (q (w 0x19cc64785630ad6 0x318a638c2a5055e 0x2a3c63882af054a 0x23c427587331986) (w 0x2a3e61f89f511d2 0x14d2517c151145d 0x1d2c3b24c638b76 0x23c461b88e898e3))) (q (q (w 0x27d461f84f9151e 0x1ccc4e549f591ca 0x2a3e3398aaa9397 0x162261bc7390a65) (w 0xa0c3c34c3f8a9a 0x330e141878c991f 0x1de437687451859 0xda466fc4d3185b)) (q (w 0x23b459f88a30f2e 0x1cb4338829f035e 0x8a402287aa99c3 0x42c082860102d2) (w 0x12c4281850100ea 0x2224408885909c2 0x111c2358687110a 0x23c2671c5d30b9e))))))) (q (q (q (q (q (q (w 0x102412d8ce319c2 0x1bdc37a8c7899c3 0x1e1c35086ec98f3 0xddc63c869319cb) (w 0x1e5c1b484d30742 0x23b459f88a311b2 0x31e60cf81a5035e 0x1940b480450451)) (q (w 0x322e645843699cf 0x2152674c46b192e 0x33b62588ceb902e 0x31e42e98ce90b9d) (w 0x338455183b1053e 0x207a63cc8f113ea 0x21f6160868710fa 0x330c670c25b088e))) (q (q (w 0xeac66a8aa30b92 0x33a60d781b111c2 0x33be40888850d0d 0x2b6a678c25b088e) (w 0x96c6788ce309c2 0x338e2e985cf08d6 0x338c55183ab11c1 0x31e64fa8c7919d2)) (q (w 0x337a671c06f0451 0x6bc47688a30f2e 0xe8266fc3690e5a 0x33ce3498ce986ee) (w 0x337c47688d90f2e 0x2cfc0d2819f06d2 0x105a67ac8f119bf 0x323c2e48c4f07ae)))) (q (q (q (w 0x1de438587450f12 0xe841bb8c570d26 0x23b446c84eb0f2e 0xda447188e11622) (w 0x6940cf829f043a 0x33ba627cb3f0e5a 0x33146474cf784b6 0x1241f64cf984fe)) (q (w 0x95c60b82290be2 0x20fc67c82c1048e 0x11bc2c78817103e 0x106420b83a719f7) (w 0x1ac43c24cfd8b92 0x340637985f119ff 0xb041238257182e 0x340e40b881f111e))) (q (q (w 0xb04682c7b51039 0x342600f86089a0f 0x127424a8c571a05 0x1ec67c8cfd0b9a) (w 0x6bc67a8c4f12aa 0x31e414f89f50362 0x182437d8cd6989f 0x33d62218cd78c06)) (q (w 0xe0467c8ce119da 0x1ce41fa853299fb 0x11ac2c78cfc9a07 0x96c3434d0b8812) (w 0x343e1f7843e9a1b 0x20f2688c2eb0625 0x344e00f83b70f7a 0x344c30481dd150d))))) (q (q (q (q (w 0x163c071813119de 0xab4252816b02d2 0x11ac68580751a2b 0x342e20485d30b9e) (w 0x345e10e8159066d 0x34660b48223062d 0x345a68dc01f02d5 0x313c63c89f51a16)) (q (w 0x1ef41d78afa9a17 0x38c098843719f6 0x33b403d816b02d2 0x33f267dc58f08d6) (w 0xe042358cfb093a 0x12a468a4cfb8b1e 0x174c2358cfb00ea 0x33c467a4cfb8b9e))) (q (q (w 0xebc5434ced99da 0x33c4071813119ae 0x1ec24e816b02d2 0x163c23589f519da) (w 0xacc254893499af 0x27d46858cfb19ae 0x313c2e985cf18f2 0x31e637d8628989f)) (q (w 0x19fc1608827086d 0x16643b08c8f04b2 0x335e3a389c30b1e 0x335a676c27f0631) (w 0x285a678c1b1035e 0x11ac6454cf586a2 0x1d8433f858f0ba6 0x323c67a4cfb8e8e)))) (q (q (q (w 0x1bfa67ac2590e8e 0x1e1c17586b10be2 0x214c4258897142e 0x5ac0b480e31092) (w 0x33ec67a8cd700ea 0x1d8464782590cfe 0x27d43a389c30b1e 0x1da266bc5d308d6)) (q (w 0xec45514cf584b2 0xd446384cfb8cfe 0x19fc2218b9e99fb 0x20d641a84b0973f) (w 0x335a651cca30229 0x264c62789f519e2 0x11c3144c4f989e 0xa0c13f8ba299af))) (q (q (w 0x1bc085816a99e3 0x34562f886049a17 0x140c28383b11871 0x347e23a86249a3b) (w 0x1bc68d4d2188de 0x5a407187bc9a37 0x348e11281dd02d6 0x335a692c36911e1)) (q (w 0x1ec44104cd7808a 0x1bec67086049043 0x5a468c8ced044a 0x34a622183b69a4f) (w 0x180a695c4471a19 0x7746844d2d8be2 0x1eac6918ce29a13 0xc3a671c8851116)))))) (q (q (q (q (q (w 0x34be4a2872d1516 0x34c6224844d0c11 0x1ec443481050ae9 0x21f2699c84d1092) (w 0x4a43d7487d84b6 0x5a440f8d358262 0x95c11281dd0582 0x346c6338d189a6f)) (q (w 0x33dc30286090df6 0x292633cce71a62 0x1f1405480cd089e 0x4a43d787ab0f96) (w 0x77469b81690262 0x16646338257044a 0x171c2e285410b3a 0x34d410f83188f8b))) (q (q (w 0x95c0ee82c1103e 0xedc1f68416903f 0x18143798788876f 0x6bc40f8d3110fa) (w 0x11b4358481f99f2 0x346c3d887851122 0x182467381290de6 0x34dc6938d150c0a)) (q (w 0x180a43eccf919c2 0x34ac6808ca909fe 0x348c671883d1132 0x319a654c445043e) (w 0x4c40948ca918ae 0x12a424d816902d6 0x207c2e8887d00ea 0x313c4fa8cf90f8a)))) (q (q (q (w 0x207e679877c8f8b 0x21f618787170ef5 0x345a633c72d06d2 0x223c5524ca98702) (w 0x181468a86f3102e 0x32a43e24ce19a62 0x32a640d888a8f8b 0xeda671c74f0f11)) (q (w 0x213441e88470ac2 0x180a1dbc7b10f7a 0x1cb443e4ce7889a 0x33ce399896290fb) (w 0x335a680c3f50c65 0x13ac28c4d178be2 0x346e33887769a33 0x3342e2849b19fd))) (q (q (w 0x1f2441180a50582 0x345c3e887d510f6 0x38c65181150086 0x774637816902d6) (w 0x15ac2b48257044a 0x1e123e4c747191e 0x1f562cc85d108da 0x21ee34082590ec5)) (q (w 0x1d411482031549 0x205c40e888f0582 0x1f2463787d51022 0x323c2b1856b05f2) (w 0x1f423e4c74710f6 0x38c08a887b9022 0x8940ee816902d6 0x33843af8388822b))))) (q (q (q (q (w 0x1f240d887d5022a 0x158c2b5856905f2 0x1bfa08ac747191e 0x1f263ad85fd8bfa) (w 0x328a637cb210ec5 0x1f3c0bb4ce181c6 0x313c08a87c499ff 0x7d208ac8e913ea)) (q (w 0x1944e047c58d26 0x349e00e8228989f 0x34d608280ef0a05 0x33d269bc59d0b9d) (w 0x1bc1164cf584b6 0x13ac4f64d3983ba 0x34f608a838a9a77 0x5a40b5804519c1))) (q (q (w 0x1ccc4714ce18456 0x33ce3968cf29a7f 0x14d46a0c58b1325 0x3c0b283f7024e) (w 0x272c28a81010232 0x1ec47088e309d6 0x157c17c8d3919c2 0x21dc0074d439a7e)) (q (w 0x145434987510232 0x1df43bd89cb1976 0x1e5c26982df09d6 0x238445188e311e2) (w 0x1d446f8d2511da 0xbe4670806300f6 0x1f526a2ccf31a72 0x31ae3cb884d18d6)))) (q (q (q (w 0x4544fa8d431a89 0x23b26a1cd3d0abe 0x1ec469288f118d6 0x31ae6858c87189e) (w 0x237c635872d11e1 0x350c2b485670ac2 0x31ae2af89f51a7a 0x13ac4e58c9d0a29)) (q (w 0x228c47184d305be 0x321e69f88ed11c2 0x3276031807b11b2 0x21c2758a1b0a29) (w 0x238445188e30126 0x257432489ea9437 0x1c14399895f128e 0x321c1018a1b0e02))) (q (q (w 0x1e3250dc1f911b2 0x80c64a83b708e2 0x12420c84490b8e 0x32741158a1b082e) (w 0x6940d785cb167e 0x4544fa855f033e 0xede08a8c6b1a72 0x23e43cb82df103d)) (q (w 0x207e4aa8951115a 0x1dec643c7450f11 0x23c447687971a7b 0x23c43968d439a4a) (w 0x171c1db8569167e 0xede4fa855f18d6 0x238447184eb19b5 0x31ae1db85cf0b16))))))))) (q (q (q (q (q (q (q (q (w 0x31ac03d8d3919c1 0x14d2635c11505f2 0x163c40b4cdb8b16 0x351e0e986089a8b) (w 0x215a635cd3f18d5 0x347425881050f62 0x2a8a69fc06500ea 0x336a6a4c443088e)) (q (w 0x2a40654cdb87ae 0x4b40fd80a50962 0x1ec43e387cd10ae 0x8ac69a81d7008a) (w 0x34fc6858169045a 0x174c2e78d4908d6 0x4544fa80a59a16 0x30e23e3cc6b076e))) (q (q (w 0x5a41158501008a 0x42c20c8d49092a 0x215e03d83ab02d6 0xedc08a8c6b0f8e) (w 0x327450d822a8f8f 0x17243c44a1b91be 0x1d1c3b086010832 0x1e1a635c07b045a)) (q (w 0x7ec0948789161e 0x1143bd87450406 0x1e5c633810102ce 0x74c69288f111da) (w 0x31ac679822b045a 0x6bc50d807b1a72 0x2cfc0cf81b1034a 0x27d408a83b70f8e)))) (q (q (q (w 0x2c3e16c86ec9437 0x352424a8049150d 0x335420a84e109c6 0xeac03d822b0a02) (w 0x34d62cc8788993b 0x58468e85030dea 0x31da69fcd3900ca 0x14046a5c5070dfa)) (q (w 0x8ac0fd8c5f0c02 0x317e69f822d03ae 0x347269fc1b105f2 0x320403281610b32) (w 0x3494478872d1a86 0x2cfc0d88d391a7e 0x4544fa87c71436 0x110c41a47c7876e))) (q (q (w 0x1ec67048359a52 0x12c46a288549437 0x338617c8ce09903 0xc4a640c46b1901) (w 0x180c30486fb0442 0x1d441a8c81088e 0x1e1a41acd3908d6 0x34e46704c818e9e)) (q (w 0x4b418b4835906a 0x174c41a85ce99c3 0x27d417c8d391436 0x162241ac3b7022a) (w 0x29250dc51708b2 0xedc08a89f510ae 0x1a8458740a5906a 0x215e59f80a4906b))))) (q (q (q (q (w 0xc3c22c8c3f1949 0x2c3e27587330a2e 0x3c1fb8087084d 0x312c58781190a1e) (w 0x228c1ce84d31396 0x13ac3d188d911c2 0x134c16f8ce4873b 0xe7447688e11146)) (q (w 0x1d643a387610ce2 0x228c16f8cde873b 0x1e8e47888ed11c2 0x6940cf85c3073a) (w 0x270c692439d835e 0x317c4714b0f869a 0xe743d181b105f2 0x12421cecb0f035e))) (q (q (w 0x2cc26086b307f6 0x5dc19f47a38b76 0xc443a28363187f 0x1de441487e9102a) (w 0x1a4c3d587b102ce 0xddc64a8c5718f6 0xb7c47887970742 0x6940d8819f05f2)) (q (w 0x7ec47681af1146 0x75c67988d90402 0x8b41158c6b03a6 0x2c3c1ce807b193a) (w 0x2940d288571a72 0x4544fa83b70f8e 0x110c2238996814b 0x212c4448684822b)))) (q (q (q (w 0xe721dbc265073b 0x29447447c7888e 0x215e33886f0814b 0x20624fac3510711) (w 0x2392587c2a10556 0x171420c40a5814a 0x19fc3b04c4b80f6 0xe2c15082ab142e)) (q (w 0x33f43a385990b1e 0x31ae6718a1698bf 0x1e2a64ec4e10a01 0xebc20a478b8e9e) (w 0x337e2f88606994b 0x5a2692c2030451 0x70c1d04d29825a 0x13742804d3985be))) (q (q (w 0x340e2758d029a7f 0x3626a1c6a10f09 0x14d20c7c0df031e 0x10b26a2c12707ae) (w 0x131421f4d4d87ea 0xf4a6a8c4b91a9f 0x354e28a851708b2 0x16226aac00b0232)) (q (w 0x1d4c3bc4d57887a 0x15a462f89929ab3 0x14cc02e81529ab7 0x49c0b44d5d8a6e) (w 0x1cdc27585371abf 0x145452485169ac3 0x16642c7884a9493 0x2c3c6b2c7891ac7)))))) (q (q (q (q (q (w 0xe9c115838906a2 0x312c62f4d678e8e 0x317e6b38c4b8f12 0x225c5524d678e8e) (w 0xe9c4c98d630b32 0x359c0fd8c4b0e8e 0x80c62f4aa58e8e 0x8a2552c747154a)) (q (w 0x312e6448c4f1a46 0x213262fc2a10715 0x2132644c5990b1e 0x3224598849518ae) (w 0xc641d783a7189a 0x312e62584369663 0x2cc4691c49d0831 0x29fc2cc858f1896))) (q (q (w 0x312e62681689663 0x315c42684950ba1 0xebc1d38c4b1912 0x21041f68afa9897) (w 0x80c69185991912 0x312e59882011896 0x1ad4129833906c1 0xa7c37886ef0d26)) (q (w 0x124c1c4838b04b2 0x191c62585d11a47 0x317c598820312ba 0x256c55289630f1e) (w 0x29417c8d61128e 0x358449b4b318d86 0x2cc657680a51662 0x174a625c4e11921)))) (q (q (q (w 0x322a648c567093a 0x315c20c8495093a 0x23a44708c8b8756 0x2cc65768b311acf) (w 0x13ac288855f0b9d 0x35ae2c58a7e9ad3 0x35b6524810102d5 0x2bec1eb8d5f0a71)) (q (w 0x13ac6b488e10746 0x162c05287370e4e 0x17443c78d229abf 0x2574552864712c6) (w 0x7ec17c8d5f128e 0x162c0528d6b0406 0x13ac6b64aa58d86 0x24044ad85b90b76))) (q (q (w 0x2943938d29154a 0x16e42dd8d6c954b 0x13ac69488f71a47 0x2945528727126e) (w 0x2bb46b38b3115da 0x2cc62f88cb4954b 0x25f46b08c8b12bd 0x30ea65acab9014a)) (q (w 0x32d44a089371566 0x2945778aed1ac2 0x348c4824cb5954a 0x1c9c4af84eb1a52) (w 0x2bb44be8c8b014a 0x2b4465a8aa515de 0x2a945778cb50b16 0x135e23e84d6954b))))) (q (q (q (q (w 0x94a576c4a50ba5 0x23aa577c2d70596 0xf5c29e4c8b8406 0x18e2691c127196b) (w 0x23b26afc53d0e32 0xc7c5524d61894e 0x19cc5514aa5814a 0x54446c4d678ad2)) (q (w 0xc7c59f4d699966 0x2a9655280a51adb 0x16746b7c99311e1 0x35c605288d90f1e) (w 0x237c6b9cab911d9 0x13ac4e54d719ae2 0x35de1fa85349aeb 0x14e42ac83bf1a1d))) (q (q (w 0x53c07f851716f2 0x3fe27582f30232 0x35e651583d50855 0x1cdc07f8d75001d) (w 0x1cdc2758a2f0e4e 0x18cc14a821681ff 0x356c4784a2f8c72 0x356e46f88e311d2)) (q (w 0x1e3c4718c8d11d9 0x10b207fc0ff1ab6 0x35c2646c08709a6 0x3fe0528aa501fe) (w 0x356e21680290849 0x10926b8c2031691 0xacc1c54d7b87aa 0x35fe08c85169afb)))) (q (q (q (w 0x24fa6c0c203044d 0x109a6c1c94118a2 0x1d1c4d54d85809e 0x360e6c1893c9b0f) (w 0x360a5ddc34d1775 0x1d0c32f864d1ae6 0x1c9c39b8aa501fe 0x15443ab40ff814a)) (q (w 0x2e8c10f86ce954b 0x13cc0074d838c0a 0x29418f80fe9b13 0x29647280a51ada) (w 0x23f207fc50f061d 0x1a8c6c14d6d825a 0x120435f4d838be2 0x363642383ec9b17))) (q (q (w 0x1254208846f0ba1 0x33c6678838a9b1f 0x14ca6c8c5490dfd 0x116c1e94d9387ae) (w 0x348669085d09b2b 0x22226cbc04907d1 0x366634283b91076 0xc5a6cdc2090625)) (q (w 0x1ee46268d9d8416 0x18926cfc819102a 0x34846d0c46d08d2 0x246048800e9a43) (w 0x36a6d1c3d70821 0x17426d2c0dd0046 0x9840f1459b8b36 0xed408585069b4f))))))) (q (q (q (q (q (q (w 0x36ae1ab87629b53 0x15fc6d6c579087d 0x121429784029b5f 0x2214342452f80ba) (w 0x12a42e84db18f6a 0x5041064db3835e 0x37401180a69b6b 0x12dc2f5402381b6)) (q (w 0x3026dcc5b71b6f 0x3060cc8197052e 0xdfa0ccc6a313dd 0x29a14bc37d04a2) (w 0x374135802b08c2 0x1214203437d81ae 0x1186392851686ff 0x3a6ddc6730d9d))) (q (q (w 0x1e543bb4dbd8116 0x37062c085129b7f 0x2e1a6e1c68b0eed 0x52c4f84dc58c16) (w 0x2f460288bd093e3 0x180a602cc050f19 0x12142024dc78ce2 0x162c4fe4dc98a6e)) (q (w 0x373609f89949b97 0x7d601a860d03e9 0xee2306c3c517e5 0x285a5f9c7ab1066) (w 0x1e2423886a90e9e 0x184a6e7c5250f1a 0x31126e8c68f03de 0x8c431a4c4589ba)))) (q (q (q (w 0x17d43094dd38c66 0x21ee24a887a9bab 0x375e32085f515bd 0x144a6ecc4eb0a71) (w 0x17d46e9460d8c1a 0x1e126edc7350c82 0x9846774ddd8d4e 0x4ac09987bc9bbf)) (q (w 0x11e623c847a9bc3 0x109223dc6a707b2 0x13ac2884de387ea 0x379e1e185109bcb) (w 0x1df26f4c077178d 0x133c3784deb8b02 0xd6467a838c9bdb 0x178c1cf85e49bdf))) (q (q (w 0x17aa6f8c5b3096e 0x15242814df3899e 0x4d42944df58a82 0x37e62fa871e9bef) (w 0x1d1c37f4dfb8e46 0x37fe3cf85e69bfb 0x380628880330a29 0x6c40b24e038e4a)) (q (w 0x381e0e085e69c0b 0x1452704c4cf0bc5 0xe22705c5370e02 0x13542f44e0d869a) (w 0xfc43194e0f8f2a 0x384e05d819c9c23 0x38562d984b70bc9 0x104270bc7391a01))))) (q (q (q (q (w 0x1ce429c4e198926 0x387613981f29c37 0x14624f6c73913d9 0xf0c28b4e1f8c1e) (w 0x384e2db8e129c43 0x35ea711c3f50855 0x133c3488d7b9ab6 0x1cac5fe4e259bda)) (q (w 0x38a625f85ea9c4f 0x38ae29b84850a71 0x298a716c7370a6d 0x16145114a63837a) (w 0x38c61728c549c5f 0x38ba719c64d1589 0x1c845fe4e2f8e42 0x145422c85169c6b))) (q (q (w 0x286e50d85149c6f 0x28aa71cc1ab0b9d 0x1bfa71dc3f50c9a 0x191c3a14e3d85ca) (w 0x19045624e3f8e6a 0x390e2bf85129c83 0x3916299805d0a6d 0x14d2723c45b0d35)) (q (w 0x392e0a88e4987fa 0x393639b84eb1c89 0x18cc10a848b0d7d 0x11fc5b74e4f8c72) (w 0x10b451585390a6a 0x2dbe028805b0e6e 0x1d0a728c1510a79 0x393c729c7370f36)))) (q (q (q (w 0x16c29c85350e0e 0x395639b84010c72 0x14e272bc68b0c25 0x2f446bc4e5980b6) (w 0x1d0c38287250e46 0x1cd4004864d07f2 0x124c2c585e29cb7 0x1c3c30587429cbb)) (q (w 0xf4a72fc51b1b82 0x2a02730c68b0d22 0x4d40b44a818406 0x39962ca89929cc7) (w 0x32ea710c72f1c41 0x399e2758cbb8e56 0x39a62ad85530a29 0x10aa11ec23d061d))) (q (q (w 0x1ca46e14e6b87f2 0x39b638a877a9b87 0x39be38587151c89 0x179a5eccbd90ef9) (w 0x27f2738c7990396 0x68c1c449fd8b6a 0x39d61e185129ce7 0x1a2c6ac4e77823e)) (q (w 0x39260a68e489ab3 0x185a73cc4ef1c41 0x16bc51e4e7b8bea 0x28763cc8a1c947b) (w 0x30da5e7c729179d 0x30de1fd84eb0b66 0x144473ec7150eed 0x39fe395845308ae)))))) (q (q (q (q (q (w 0x1702740c1cb0bd5 0xd645674e838382 0x3a1609a89ba959f 0x3a1e15c84ab0da1) (w 0x1b42744c2770d39 0x13cc4f64e8b856a 0x28bc5b786389d1b 0x2dbe32683f50e6e)) (q (w 0xf0c2124e8f8bea 0xfbc25c86551d23 0x3a5635b86e89d27 0x109a74bc3f10859) (w 0x53429a808b08fe 0x3a6e2cb85ce9d33 0x288a74ec4050a65 0xf0c6f24e9f823e))) (q (q (w 0x3a8e27885369d43 0x1842752c7190c21 0x1c1c38c86171c3a 0x3aa6267842e9d4f) (w 0x1b4a755c1171cf1 0x3abe3bf8ead8ce2 0x16fa758c7951425 0x1cac2884eb38a9a)) (q (w 0x10ec2df4eb58b02 0x3ae62af877e9d6f 0xf5275dc3570711 0x3af62128d5b08b6) (w 0x362275fc9b9062d 0x1ce429a85370802 0x3b0614786be9b13 0x14a2161c2c3059d)))) (q (q (q (w 0x14c20342cf89be 0x3b0e212842f090e 0x3b16019850f07a9 0x18d431b87390805) (w 0x34ee39c8d3a9d8f 0x184c56f826f1605 0x1a2c50987770e26 0x6ac4524b038f1e)) (q (w 0x43c3de4ec98366 0x15a43d94ecb820e 0x13bc08c87be9d9b 0x15ec2788a3c8f7f) (w 0xd161a2817e947b 0x3b3e25b84c3087d 0xbda768c13514a1 0xbfa769c0f5060e))) (q (q (w 0x1cbc750489d913a 0xd161a281969d43 0x27e276ac4ff14b1 0x33340f249f98afe) (w 0x20543dc88010282 0x9843b44ed79032 0x14a23b4c35b05fa 0x3b660a083170092)) (q (w 0x294276dc46907d5 0x16a45284edd8b2a 0x1812770c12f1dbf 0x21044484ee38ce2) (w 0x27ce4f985269dcb 0x149a773c07502d5 0x13ac7104ee98b2a 0x3bb61a6877e9dd7))))) (q (q (q (q (w 0x340254dc1f11535 0x112c2084d018bea 0x3bc642488529ddf 0x174a779c569137d) (w 0x49c29e4ef58952 0x18dc23e8ec69def 0x3be624384029d8f 0x18e274dc1a51d35)) (q (w 0x184277dc21307f2 0xd3451a4efd88ae 0x118c13c869a946b 0x3bfe2ca85cc88c7) (w 0x1f0e03f87c318b1 0x2ff2780c09f02e5 0x2ff639585811cda 0x1bfa736c47f0bd9))) (q (q (w 0x11142ba4f038e9a 0x11a437a8a729e0b 0x11143694f078faa 0xd3464c4f09889a) (w 0x3a360a38e8c9933 0x1ba437884810d81 0x1a4426486f09e17 0x2f662c18bd89e1b)) (q (w 0x3c3e0e484d50bd5 0x3b12788c4eb1c4d 0x1b2c6954ec588b2 0x3c4e3928a229a57) (w 0x3a7a716c4eb1c59 0x1cd46e94e9f8e66 0x379e3978de69ba7 0x356273fc4551cfd)))) (q (q (q (w 0x1cd46fd4d598e52 0x28763968a1c9bf7 0x20c265ec7331979 0x1ccc6aa48318afa) (w 0x33ee2b68cfa9aab 0x2c0a6b4c0f11ad1 0x1c2c6174b038e46 0x355e21c8d56985f)) (q (w 0x389223dc5a508f5 0x1c3431d4e258f2a 0x13bc6aa46378c6e 0x35262228d488c77) (w 0x2e7a581c6531605 0x15b408a4b9f888a 0x11ee24b847a822b 0x28225cdc0f11735))) (q (q (w 0x159c21b4d5583b6 0x1c5470f4f158ac2 0x387e3bd877d10fa 0x2a165d08a85118d) (w 0x220c56d8c991561 0x3c5e1018a9e9933 0x1bc278cc1e10601 0xc5a78dc69305b2)) (q (w 0x116c3be4f1d8406 0x2bf63508afc9e3f 0x3c8609a807b02cd 0x14a2791c4591645) (w 0x3c961ee84e70256 0xc4a793c821057d 0x2a743134f298676 0x1892795c283153b)))))))) (q (q (q (q (q (q (q (w 0x3cbe2f88f2d87ba 0x149420884dd1851 0x3cce09a81669e63 0xdb6349836d0ef9) (w 0x149409583e3150d 0x19d43014f35932a 0x3ce637c83a71e6f 0x2fcc21b85650a01)) (q (w 0xbb418b4f3b8f7a 0x2c2c2804f3d8272 0x1f440884f3f8ada 0x95c0f34f418f56) (w 0x3d0e09a8ebe83cf 0x228a7a2c13f1dbd 0x179a0d4c8d90352 0x5047a04e6d9cda))) (q (q (w 0x17327a3c1350272 0x1b427a4c5430a92 0x37727a5c27f050e 0x4344404ddd8dea) (w 0x1b4412d8c7c9e9b 0x15244294f4f8d9a 0x3d461ac876490a7 0xc5418980450285)) (q (w 0x13c02985349ea7 0x112c33b8a169eab 0x2e627abc6070c0a 0x1e127acc73907ea) (w 0x1e1a7adc74d0b3e 0x211c1f54f5d9366 0xecc2824f5f8f7a 0x167c2d28a169ec3)))) (q (q (q (w 0x3d9617387809ec7 0x3d9e26584bf087d 0x3da65c386970eed 0x173a7b5c1a302d1) (w 0x27827b6c5d1088a 0x257a4f0c7370f1e 0x149a7b7c9630f1e 0x20341064f71824e)) (q (w 0x21244344f738f72 0x190c6804f059e0a 0x3dd60d583889a03 0x29cc23883df1619) (w 0x76c4894f77931e 0x3b2c21b4f7992ce 0x1bac24780d89ef7 0x1baa7bec69304e2))) (q (q (w 0x1f027bfc27304ce 0x1ee44014f818f56 0x16943c64f8383ca 0x3e1e25386d09f0b) (w 0x1b9a7c4c5950f19 0x10427c5c691098a 0x189a7c6c49507b2 0x2a7a7c7c3170df6)) (q (w 0x116478f4f918412 0x3e4e0ed83009e3f 0x2fee4698bfb118d 0x238a7cac1a111b1) (w 0x3e6617f8f97821a 0x5fa7cdc1cb0bd9 0x15ba07ec0fd0ab6 0x151c2adc81110ca))))) (q (q (q (q (w 0x362420285348a8f 0xbfc00e8f829f3b 0x9b41d04f9f85fa 0xa1c54f426d84ee) (w 0x159450b89fb1f43 0x3e8e1ad83530ada 0x1a9c3c2846b0d99 0x16941ec85249f4b)) (q (w 0xf7c765885e9f4f 0x4bc0b24fa987ba 0x9441b7412f8346 0x77c17e4fab849a) (w 0x84c20086389f5b 0x38c7a04faf8e72 0x164c2c6884c9f63 0x3ed614186b09f67))) (q (q (w 0x3ede22f84570bc9 0x144a7dcc3a5150d 0x109a7ddc3c5023a 0x3ef61e28513004a) (w 0x18f25e1c1f91785 0x14c2014fbf842e 0x3f0e0ed822c9f83 0x3f1631a805f0c65)) (q (w 0x3f1e426884107d5 0xc4a728c4011ca1 0x1a8c7c34fc98c42 0x3f360a08a869f97) (w 0x1e1c4c985a3174d 0x3f460d785d29f9f 0x285a7e9c10d02cd 0x80c7a14fd58cf6)))) (q (q (q (w 0x3f5e101822a9e87 0x8aa7ecc3d70c6d 0xcc1e84fdb80ea 0x3f7e0e986129fbb) (w 0x3f8618b86fd1bed 0x1bfa5b6cb6d0c25 0x40452c4fe390b6 0x3f9e09c85269fcb)) (q (w 0x3fa602e805906f5 0x3fae01980f3001d 0xe1a7f6c1a30715 0xb546fb4fef853e) (w 0x13ac75a4ff1826a 0x1cac2758e009fe7 0x9744094ff58b02 0xbec2834ff7900e))) (q (q (w 0x3fee29183189ff3 0x9943024ffd97d6 0xd5440d4fff84ba 0x400e78a9001869e) (w 0x2a9a802c999131d 0x15a45714aa78406 0x3a767228e9c95c7 0x31e61018c790625)) (q (w 0x280e17687af1405 0x2ea203ecf8100f9 0x20525d4c3e50282 0x15943b04f819002) (w 0x3ff47a150078e92 0x1ec1164f438406 0x31e47fd8a7e9ffb 0x17c72c4ffb8406)))))) (q (q (q (q (q (w 0x402602f84049cb3 0x3452805c2fb0719 0x87c313500d83b6 0x40461ee8bb0a01f) (w 0x404e4c786f91e59 0x285a77fc4a71dfd 0x141280ac6770cea 0x40c6cf50178756)) (q (w 0x313440a50198212 0x40760948164a037 0x180a80fc7bd10b9 0x2a1a6d3c6071b4e) (w 0xb9c17e50218206 0x409642083eca047 0x1e12813cd111a0d 0xef2814c5990d56))) (q (q (w 0x311a815c7bd107a 0x3272816c10d0756 0x40c61d5902f8aca 0xf74272859f0a49) (w 0x75c155822ca067 0x33ae67584b2a06b 0x4ac81bc10502cd 0x7741da8606a073)) (q (w 0x8141f28beaa077 0x40fe2d28436a07b 0x127420c84490ba5 0x288e3958a22a083) (w 0x12741d38ce70ba5 0x41166268164a087 0xafc03880671041 0x11a46ee85249043)))) (q (q (q (w 0x412636289faa08f 0x1b42825c56d0ec1 0x1062826c46b0d4e 0x13442f2504f80f6) (w 0x414e10087b0a0a3 0xad41c35055902a 0x1d242a08760a0af 0x17442b18c58a0b3)) (q (w 0xd4c3b1505b8b9e 0x417e50b905d8e96 0xe1a830c6a91029 0x41961ac90638562) (w 0x419e368825b0d99 0x15ca834c1b11d75 0x1124835c84910d2 0x10401f8fe0a0db))) (q (q (w 0x11bc208506f826a 0x2794106507188d6 0x41ce5da89aa93cb 0x3cfa83ac13f1369) (w 0x1d3c4d5507789be 0x41ee0148512a0f3 0xc6283ec73916f1 0x1bcc313507f83f2)) (q (w 0x420e3518b932103 0xd7a842c46d142d 0x2bb2843c7b51052 0x5043d84aed8ad6) (w 0x422e1058ba8a113 0xe1c54f821f05f9 0x31d663a8f52a11b 0x1b4a847c3ad0a0d))))) (q (q (q (q (w 0x129c2e6509184ca 0x279e1d589e6a127 0x65a84ac1b31af9 0x43c3d8509780b2) (w 0xfac23886d0a133 0x4cc3d7883f1db6 0x137c4ca85250256 0x1940998166a137)) (q (w 0x427e024822aa13b 0x14a4850c3eb0082 0x205c21b883f1bc2 0x42966fa904d2147) (w 0x3ec2853c1ad183d 0x265429290a9808e 0x77411650ab89be 0x429484d50ad8026))) (q (q (w 0x137c28185050892 0x4296010822ca137 0x14a2857c1410f79 0x42c66f087bd07ca) (w 0x1402859c5411939 0x338a85ac3b119ce 0x1aac40c84370b3e 0x343468a821f1746)) (q (w 0xaac85887b91116 0x1bfa686d03d0542 0xf8c68f50b78a8a 0x137c85884371e6a) (w 0x285c3408d149a3f 0x2e9a79ac1ff0442 0x3cd45d1822703ae 0x17c43a386ff05de)))) (q (q (q (w 0x40e44ca852908de 0x137c2b28d1f0256 0x27ba5d1d03d0be2 0x16942928f3588e2) (w 0x11bc67b8d14a173 0x265429482251bea 0x1124686812b2072 0x137c28283b50a06)) (q (w 0x1d6c17786fe99ef 0x8942378d15182e 0x4ac81c89950a52 0x40f467b85651a3e) (w 0xed428184490be2 0x89615084df0a0a 0x37846fa886d0ae5 0x141422485290a4a))) (q (q (w 0x15ca177c4df0a06 0x11bc79a4c17886a 0x343676d852499ef 0x331c1128fb30ba2) (w 0x1ec428183ab0892 0x4cc0958de1108e 0x14141da81b102ca 0x264478a4d1f89be)) (q (w 0x378468f82b52136 0xeac28181b102ca 0x347e26f8505076a 0x428a79ac46f1021) (w 0x3cd443285731746 0xed41d585030892 0x37d468f84df0a0a 0x8947e34ba388de))))))) (q (q (q (q (q (q (w 0x140c22486c31746 0x37d426f85050756 0x40fa112c06508de 0x19484f4d1f9bc2) (w 0x40e66f087bd0a52 0x224440a8fb51901 0x42d43798786a07b 0x426e44c84371f6a)) (q (w 0x223c37d90b5102d 0x32043a786b1067e 0x426c3f7881b02ee 0x35242a08d32a137) (w 0x137c66a8adb07be 0xfaa699c46f0216 0x1ef442384372062 0x428e3408762a13f))) (q (q (w 0x2a1a85dc3b10a01 0x41bc7e382031e7a 0x37d422483ab076a 0x11bc28185051e66) (w 0x4d44ca84df1bee 0x34cc6a4909ea17b 0x42c2378f5f19aa 0x13442f44d33820a)) (q (w 0x42fe03a822ca13f 0x15cc1778f3510c9 0x140c28284491bea 0x1940b342ef89be) (w 0x430e6f087bd2183 0x14a4862c0490451 0xc62032c13300ca 0x3d0c69990c78402)))) (q (q (q (w 0x265426f8df7217a 0x1ef2699c8db026a 0xed48378437192a 0x14147998df50892) (w 0x137c6fb846f0a06 0x1d8a7a1c135132a 0x4d44ca506f8e96 0x2b242358436a17b)) (q (w 0x148c0958de117e6 0x1ec0378a96a193 0x4d4294816708de 0x140c2828df50892) (w 0x432e85e8d3309be 0x192866c29f0741 0x201481c87bd03ce 0x20160f8800e80cb))) (q (q (w 0x3fec18c82011ebd 0x11bc27f8445209e 0x41409a90bd0a52 0x10dc26f90cb0216) (w 0x4d4032852908de 0x34cc865810b020a 0x42f42a084df05f2 0x10dc1d28f5ea073)) (q (w 0x167c7fd83190402 0x433e26f852908de 0x41409a8065217a 0xbe469990cb0216) (w 0x19626f90390a02 0xc62609c2031825 0x79c1154d338406 0x19446d41e78452))))) (q (q (q (q (w 0x5c2058bf280cb 0x5c2058a96a073 0x102e294816708de 0x141422489951bea) (w 0xc62865c4df0a06 0xc0a868cf5d0c46 0x3d367a681db0ebe 0x24ba869c259210d)) (q (w 0x430c81f50d5856a 0x430e0ed8b2d05d2 0x102e84e90c90815 0x59c5d1822521a9) (w 0x3d344908d1f0a52 0x140c28284491bea 0x19485e82ef09be 0x11246fa840a844b))) (q (q (w 0xbbe26f85030a0a 0x1d40cf909f1151 0x1e6468f816702ca 0x162c4948933160a) (w 0x1414224855f1bea 0xbbc2fc84df0a06 0x14142248df52186 0x102e17784df0a06)) (q (w 0x8942058f4d11b9 0x19426f850305de 0x167c81f4225a17a 0x1d1c83b843685df) (w 0x892205c59f0b4a 0x2372112c0651682 0x9647b1406580ca 0x194596830305ce)))) (q (q (q (w 0x84114822d04fe 0x1bc28185050892 0x137c85e82250216 0x8962ca90bc80cb) (w 0x77c181406580ca 0x19446d4b0586aa 0x347e2a287889747 0x3e127a6c3592145)) (q (w 0x1ef421b8f8588e2 0x137c29280470272 0x347c4ca8449076a 0x347e26f85050a06) (w 0x109281fcdcd117d 0x206283bc649099e 0x1954378509d85d6 0x71c81f509f8d16))) (q (q (w 0x2344350863d0522 0x234c1298b930f0a 0x1d4c3be8a130d2e 0x1e6438587130e8a) (w 0x14941eb8369143a 0xc440f3429189be 0x293c31b503f8dfe 0x200c2a2903ea147)) (q (w 0x2114431503f90be 0x10d42a283eb0dfe 0x41be1a8906e886b 0xf741018a9117e5) (w 0xf645434a91a072 0x3e147e350bd875a 0x841148311086a 0x4e4548903917e6)))))) (q (q (q (q (q (w 0x40fa21ac449008e 0xeb485e87bd0f72 0x4e4548903909be 0x149421a8449008e) (w 0x140c282899509be 0x22f221acd1f09be 0x7fc50b4a919746 0xcf437f4d1f87c6)) (q (w 0x40e600b90a49f0b 0x22f481fc31d11b9 0x21f43388d46a14b 0x4c693487d8efa) (w 0x4c00e822c9a4f 0xaac5848fb4a187 0xa1c85590c3056a 0x3fec3c68a7f08e2))) (q (q (w 0x432667184df0a4a 0x435621a8ba311be 0x435e0e081c91149 0xa443cc887d119d) (w 0x35bc18e8369119a 0x13fc2af81011746 0xa4617c90d5086a 0x42a2151c2a31029)) (q (w 0x26542808525003e 0xbe421a8ba309be 0xd541c342918522 0x1ec43dc8815161e) (w 0x10d48648920a1ab 0x10da864c2911746 0x1e343c484710e9a 0x436e12d822ca1b3)))) (q (q (q (w 0x76c5f98a392179 0x149402381391412 0x140c2828449132a 0x76450450dd89be) (w 0x3c0a86ed0dd21bf 0xeac1d290bd1f52 0x43527d4c10709be 0x237c6718a9f03f6)) (q (w 0x265426f8525008e 0x43748648107021e 0x15ec21f50c9a192 0xa4614888dca1ab) (w 0x1f2870c6a90f19 0x964131822d01a2 0x1f43c5835e80fb 0x3b6c7af847108e6))) (q (q (w 0x3262068c7b11056 0x3c5c17e80d10756 0x11ce172875903b6 0xee42188f171ebd) (w 0x43c765883d1f52 0x268a3c5c2e5020e 0xe8264cc2e503aa 0x1a6c45a837705be)) (q (w 0x1d143bd87291202 0x15cc37f80790882 0x80c51c885f01a2 0x95412c822d044e) (w 0xbf41a6835f0efa 0x14042af8ce31932 0xb940dc84730f16 0x21b43fa882b1b9a))))) (q (q (q (q (w 0x41c76587b1108e 0x2a440e590dd021e 0x14940238ba30f32 0xe043ac899509be) (w 0x1862068c2912192 0x76c64c42918d2e 0x34606888e688e7 0x35ba3c5c0ab00c1)) (q (w 0x225c7da40d181a2 0x1d3c40d884b055e 0x1e343c490d908e2 0x312c66182030ace) (w 0x7486182290a02 0x10d48558013003e 0x34426f85251746 0x159c77f8f5e886b))) (q (q (w 0x43640fd84710d62 0x226478b8a9f0f1a 0x4e486e810f1d96 0x137c2928047086a) (w 0x10fa068c0d1132a 0x2a4625e84358992 0x204441c83d90771 0x11242b9886510d2)) (q (w 0x21a642588629073 0x17ca625c3d907ba 0xee454b883307c6 0x20e43ae86ff1896) (w 0x218c37f4c4b8892 0xabc15288149933 0x1a2622686889b9b 0x3b6e2b685651099)))) (q (q (q (w 0x1852151c2ad0545 0x408a156c68b0caa 0x10c460b4fa986a6 0x89c0fd8814982f) (w 0x14142248bf2a047 0x43c86f4bf38a06 0xd3c5879022a157 0x408e17282fd06aa)) (q (w 0x233449d831d1251 0xd8e1b1833ea193 0x42f2697cd2f1241 0x3b2a85ec3a507be) (w 0x42f421b8529027a 0x168408384df074a 0x70446c413d8b4e 0x431602090c48b43))) (q (q (w 0x14a4022803d0451 0x41b428250c5a18a 0xacc0db50dd8a06 0x437e17d83870712) (w 0x438e3ca87971275 0x41342a08f0920d5 0x3bb677682fe9e13 0x167c2d284df21b9)) (q (w 0x14a409c87aaa1cb 0x11242b9883910ca 0x140c2828df50b2a 0x137c1728ed92156) (w 0x26bc86f90229073 0x1eac3f887b10f72 0xb9476c8839020e 0x3d7a811d0ab09be)))))))))) (q (q (q (q (q (w 0x4f429483170406 0xb9426f813f0b4e 0x1d3c19f413d820e 0xb940ea82fb1346) (w 0x914054807c9347 0x217c37f833d06be 0x268c17e807d9e2e 0x5dc21b83a50886)) (q (w 0x4f40dc859f0b4a 0x1fc476584df05ca 0x1c3f587ab1052 0x4f608387af0f96) (w 0xc54291841100f9 0x6e40bb89a305fa 0x15cc60b84450b52 0x408c09e85010a82))) (q (q (w 0x20a43f88ecb10da 0x1f2c00387eb0f56 0x34441c81070f5e 0x137c1728ed92156) (w 0x1e06885951746 0x1f669885410ae5 0x1f428083b105dd 0x3b2c43681db09be)) (q (w 0x3ecc78a90ba80fb 0x3b2c3d8807d0b26 0x1c0ed8a09020e 0x137c17290ab1db2) (w 0x2e9c315400781a2 0x213450b885b03fe 0x18ac110841680fb 0x4f641e885f0772)))) (q (q (q (w 0x1052122cecb0815 0x4f2177c3df00d2 0x4e423584750f7a 0x312c37f852900fa) (w 0x15b40ea83530eba 0x28246fa82ff0ad2 0x3b6485585030a0a 0x34412284df05ca)) (q (w 0x137c1728ed9000e 0x4f60fd8a9e80fb 0xd4c1ad87b91032 0x76c50482fd020e) (w 0xb948558ed900fa 0x342003c4df000e 0x1a8c64c407d8b2a 0x20ec40142458f06))) (q (q (w 0x105c0f383b90ae7 0x11ac294803d008a 0x14a21dcc00108de 0xf7c03481e7008a) (w 0xee44258a971006 0x1c4c30843b98002 0x21b631f86109073 0x14a24d1c1391925)) (q (w 0x5c11483eb0622 0x1bfc3de8021075a 0x169426f88631346 0x8400b822890c7) (w 0x250254bcf3d0f7a 0x3d02625c8d3063a 0x3d7a649c2b52186 0x106264cc01f217a))))) (q (q (q (q (w 0x1040f34fb38026 0x14a285dc2012047 0x1ebc0a082012046 0x1a5c0f950238ffe) (w 0x268c66890cea1bf 0x433e00f8f4719a3 0x223c86182ab1025 0x7ec64986b11e82)) (q (w 0xc647ae82eb0402 0x6dc1c450e7862a 0x1d3c12583610fee 0xc4481e885b0dfe) (w 0x8a415082ab0566 0x3d1c009801d2186 0x3fec87381411926 0x439426f85a51346))) (q (q (w 0x2e8c06880070b52 0x21b62fa886c8fef 0x33b415182571a0d 0x42ec85082eb1002) (w 0x326485e8ed9218a 0x7c26f9023107e 0x148c2d2859f1346 0xbac4008dcc8547)) (q (w 0x20fc76c90bb2142 0x408c64c90bd1747 0xa8c4d1801f09be 0xa8e87285a50b3e) (w 0x2482649c4451f65 0x157c49488c31ce2 0x20bc1b1881a9933 0x1bfc3f6885f01d6)))) (q (q (w 0x1b341578783048a 0x23a47588c4a86c7 0x7ec18890c906c6 0x4c00e90c30452) (w 0x3d1c61e844d088a 0x162c2948c9920d6 0x1c87287f70b52 0x3442d2859f00ca)) (w 0x8743ac85010abe 0x36389be 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,756652571858739241),(17,62871669684270893737582734),(22,125355601207437),(50,756652571858640921),(62,756658069551357993),(72,761188611106349190),(75,110511187443849),(81,7379454324941129851014),(82,8412530502476195242009),(96,549707643026093256057979797638),(104,756656420283916329),(117,1270064574955216919),(126,14161494171),(127,604181540181999570305777287332),(138,68725181653069),(151,391848903789715476),(158,3557154857),(199,62870636590030026458628232),(204,68727060881502),(212,86871083065377),(243,88255274414892394825711620),(250,1049447026616762533),(274,53332153114649),(280,1121523314164293729),(286,73753072026006976002859156),(290,122105677245192745599516722),(293,220455974060076),(310,9445800424966601416864),(322,3355828239),(328,76473561133181838197891236),(331,12886466718),(337,1382785054131899671536611298467474221425917993),(342,9335137994714801275044),(353,106115355779241),(356,42540427918934314938566132191083241617),(359,47834460635158),(362,679958),(375,391853304319385607),(418,549711270947254738863902572686),(419,74357940935341041152909458),(420,563017031214342189),(432,4575067281746565644332),(433,5131702199718574491922517121859625),(438,9445872508950931742893),(440,138551351550132),(441,138551351550127),(442,8302025743298779676831),(443,106115691282591),(445,67102467322050530428240014),(446,66800826099900788803485832),(447,1035950524204638342),(462,33853944789827131569438764),(475,33853944789827131569438781),(476,16617276999079299553541270505456476167),(517,1837537373819953237),(538,1085491219885859022),(539,224306412503116),(560,1121513419298078868),(561,131957302001805),(569,17531379923951863141023748),(572,4058707082415199346758),(573,62128246087753),(619,8855446076609772716231),(628,14351972260597132320786),(649,120960574849172),(653,9445872506202152935572),(663,122608969900183),(666,122060220711062),(669,1013428127551529110),(675,3542193743102302847003),(685,3542193746401240399948),(697,2662693),(712,436899197338517535),(717,436893149621911583),(720,123705863905310),(761,213861857525859),(766,4501496501875354517541),(774,66498779297098099254927508),(778,1062977070777794724),(781,3355828265),(790,1108003719926767639),(791,108311694352518),(792,954878033391034500),(795,1071984270166769830),(797,1026937826452086931),(836,13429788191944442880044),(900,1153060608666992819),(927,68725651431484),(947,68726725247036),(948,563000534513369133),(958,1153060608667254972),(960,382838957232504857),(965,59847953106111429574983815),(977,8892371093253319286929),(981,213856219611140),(982,1751914000486121476),(983,216055242866692),(984,218254266122244),(985,563000536661000252),(986,213858904293420),(987,3285263),(988,222652312633348),(989,3318039),(990,224851335888900),(991,959366236768223379),(993,18777313057047181392524342728432074756),(994,76473450488747290592059524),(995,33853944789827131770781740),(996,37782953708079925550268453),(999,3219739),(1001,3252501),(1002,67076719501344),(1003,3318037),(1004,3350805),(1006,3252503),(1008,139104663568468),(1009,3350807),(1010,3186971),(1011,16711360552),(1015,3350811),(1019,415985333590077034011120115753),(1020,3318049),(1021,3350817),(1023,3219749),(1024,3252517),(1026,1031423831544316038),(1028,3252519),(1029,3285287),(1031,3350823),(1032,213861052039244),(1033,216057927548972),(1034,217707194990636),(1035,216060075294796),(1036,222105241501740),(1037,224854020571180),(1039,36557826843907597420134768808573517840),(1040,18610672678221916912980718385530798089),(1041,3285297),(1043,3350833),(1048,9445872508950864896200),(1050,77380144848943668064821359),(1051,3252549),(1052,9261364533069216522436),(1053,3318085),(1056,3252551),(1057,3285319),(1058,3318087),(1060,220458121805900),(1061,222657145061452),(1062,217709342736460),(1063,14942268070955837972498),(1064,14647120165776485146642),(1065,14757823148216879308818),(1067,9445818460806795624557),(1068,3318097),(1069,218259904036963),(1070,15052948535398095282194),(1071,224307217989731),(1072,216060880781411),(1073,4561052343572972203777973189725234651543707654),(1076,3763586205431351590988),(1077,3318109),(1078,9003096605238333579460),(1082,3318111),(1083,539804728798110070748749037703),(1085,10219933115482406223945),(1086,633901772789619494721535385668),(1087,3285359),(1088,486444288650321940),(1089,454900949786730537),(1091,8892371098750474723463),(1094,959377234770149510),(1097,959382732597141638),(1098,9335065928324669931654),(1101,138542827675701),(1102,18135842856281024290144260),(1103,8892362091552025682056),(1116,1080943079768596521),(1170,1121512861085368344),(1222,134702322122872),(1223,463922444504809545),(1224,463924093772251215),(1225,1024094),(1226,51682885672982),(1227,563009333223923780),(1228,770131),(1229,46733271146521),(1230,463922444504735766),(1231,382835107532316694),(1232,8389402655),(1233,712723),(1234,131401304367238),(1235,1071984270166614182),(1236,47830903496724),(1237,8188207207),(1238,486444289120182308),(1239,5838880799),(1240,102265185853589),(1241,1007638),(1242,770070),(1243,123710025072799),(1244,51682885394454),(1245,434198),(1246,5838905375),(1247,50583374045204),(1248,17593863831559),(1249,8389361724),(1250,73751411787513494880026761),(1251,87421443301508),(1252,9002970490153102114949),(1253,959382182841196677),(1254,65974992961560),(1255,8744711522236567945300),(1256,9445872512251077689564),(1257,9297884160865784561694),(1258,84116934918184),(1259,990909030104211609),(1260,9150310206077084893214),(1261,136899465838632),(1262,192970331111500),(1263,869283249036984350),(1264,1139547611097530583),(1265,1153058410315186389),(1266,30829748429675369062522886),(1267,454910297179234340),(1268,73753182891143743537709225),(1269,74357498236005668642955430),(1270,1040449725517078678),(1271,8389509214),(1272,9076811512392851906713),(1273,60479448473622),(1274,68723839295520),(1275,99510097608728),(1276,9003024534998502449353),(1277,1024110),(1278,1013428127148531847),(1279,10268639272),(1280,84122639433780),(1281,25993786824731230134648836),(1282,12953264168),(1283,10268180520),(1284,3557064724),(1285,3556843525),(1286,990909029768831124),(1287,9445818456959310438560),(1288,901171),(1289,9445872508951536042172),(1290,139104663273524),(1291,3320765255823988736044),(1292,508960088569225241),(1293,76171329655755785862004884),(1294,9335178524913699397813),(1295,9445872513898734166197),(1296,1108020212937572502),(1297,1139531666433941652),(1298,55529901023268),(1299,25692551701197325070286852),(1300,7584145502),(1301,1044947826982305928),(1302,9445872508950931939516),(1303,74357498236005667501834374),(1304,6641553030194527731764),(1305,7895931627206777421888),(1306,1153060607592603709),(1307,1013428126947205270),(1308,770139),(1309,770099),(1310,1139534415481462938),(1311,9445872500154973159629),(1312,46733808001044),(1313,131407076188334),(1314,72846562326919316090921136),(1315,77380144857964063808397509),(1316,9002993009801110864020),(1317,328785314934104086),(1318,9445746390018014355616),(1319,1957982),(1320,6308945942),(1321,118207768879236),(1322,1040445326731427912),(1323,117110136283270),(1324,4026966036),(1325,8117526758668903694468),(1326,74357940935342691024781490),(1327,959350843269759108),(1328,117108257235078),(1329,7416307274094698725521),(1330,8389492796),(1331,138555311251631),(1332,68725651284021),(1333,554661822473859659052858130574),(1334,8560320698775009566884),(1335,117112150016204),(1336,74357940935341590908985522),(1337,53332153090118),(1338,83023128215684),(1339,138555311210671),(1340,201766424133708),(1341,33854018585810625662386222),(1342,108307264643142),(1343,770086),(1344,56631359103017),(1345,53330676416543),(1346,900803498021822473),(1347,3320765255821304053764),(1348,623995533130310267332200071364),(1349,139100905971886),(1350,810742502202318997),(1351,68727060865116),(1352,132506252427473),(1353,623994323909329235074650570885),(1354,4026966052),(1355,15089828503397897388038),(1356,76473561146694288360972484),(1357,76473118411324069772697733),(1358,7382818854),(1359,434214),(1360,59380406575172),(1361,486444291267928132),(1362,138555311235258),(1363,463926290513526825),(1364,51682885673030),(1365,8389492828),(1366,54431530385428),(1367,76473634987712128990462130),(1368,486444289657053225),(1369,8412616123095850721344),(1370,508960090381426720),(1371,633901471333153050184327495884),(1372,62126769381408),(1373,11879637126),(1374,562985691106377760),(1375,436895898602676292),(1376,508960089106333704),(1377,4169401049959085973529),(1378,1153058410180968679),(1379,563000534983155732),(1380,360328107062009881),(1381,51682885550105),(1382,53332152991769),(1383,563017031214440493),(1384,508960090515644448),(1385,633898146676441610708996030496),(1386,76168156365348616037376025),(1387,508960090515308561),(1388,130300517498972),(1389,454914145604223049),(1390,16712114228),(1391,9187541525778134745284),(1392,1368117),(1393,4612122914324849532953),(1394,2140029502323630850052),(1395,1067469673342738564),(1396,74357940935341591244529842),(1397,454914145604149268),(1398,563003284902903825),(1399,132504104681649),(1400,328785314934104084),(1401,81915763957782),(1402,454910296508121096),(1403,138555311210669),(1404,563017031214735452),(1405,328801260268757017),(1406,9445818460804647608401),(1407,184665178586136593),(1408,117658348167263),(1409,76473745654667421699965096),(1410,454899300049461268),(1411,896256462584881177),(1412,201764276387884),(1413,563017029805252677),(1414,277332120254906584634660798468),(1415,1819489987478298665),(1416,109962437271561),(1417,81919790981188),(1418,1040433780048076967),(1419,508960089106333764),(1420,46732801245209),(1421,1026930671908069381),(1422,563009333223923732),(1423,68726725247027),(1424,67627213692996),(1425,954875284611965093),(1426,88512363921416),(1427,125352715100269),(1428,454910296977907782),(1429,851279296895164548),(1430,382835108740366361),(1431,4169419059958408093734),(1432,56631627399209),(1433,8191322753158515671172),(1434,382835107532316680),(1435,8855337914892839886880),(1436,382835107532365849),(1437,130300517253180),(1438,53332488675360),(1439,105559626096665),(1440,98961750958101),(1441,436895896656142361),(1442,756683907134595081),(1443,9335097462319832473764),(1444,2550390809),(1445,238708374114467845),(1446,116004987002950),(1447,109413085282471),(1448,108312969494662),(1449,3557081110),(1450,8560320698775009263749),(1451,1098995421160382485),(1452,139103053717710),(1453,4169464113549619372064),(1454,47833453846550),(1455,53332152991766),(1456,1031445275242299525),(1457,963862685744357416),(1458,131945757810729),(1459,16711360564),(1460,16712114300),(1461,62870046267194771252543621),(1462,604186074354943536044875022504),(1463,9187519004480523280552),(1464,810742502202318989),(1465,1108007568217915478),(1466,33854018585804027250196524),(1467,116556621946973),(1468,1108007568553975958),(1469,623996137740767002339090776239),(1470,73753035317191154129739940),(1471,8560226109437798293637),(1472,1098996520874180756),(1473,10805059644),(1474,8187994143),(1475,633901773896676373164203933900),(1476,77380587588826834210037908),(1477,328789163828887577),(1478,463918595274170393),(1479,495452589698629654),(1480,62870636662092569238446216),(1481,67077793439838),(1482,1121523316177813670),(1483,9076811512392852299974),(1484,1108009218089869510),(1485,1108003719121903763),(1486,563009333827960868),(1487,68726255394893),(1488,900799093062967305),(1489,35808050245562661294660660971947738698951367385092),(1490,131957435981998),(1491,4095641104608263618604),(1492,56630687612935),(1493,60480052314153),(1494,62129319755817),(1495,8389320735),(1496,62129320009798),(1497,62129655570480),(1498,67627347927110),(1499,9445746396615486808224),(1500,9445872500153832251552),(1501,9445872513900344090685),(1502,9445746393866908729503),(1503,9445818456958974943392),(1504,68727060865084),(1505,9076870067985173766183),(1506,563012082606833700),(1507,508946894630821896),(1508,508946894631018513),(1509,71938096822548198350643345),(1510,109408319979558),(1511,9445872513900143747260),(1512,9076843046387410083975),(1513,959382182505652377),(1514,41211057936378048911392574108870181030),(1515,968391031027835033),(1516,9445872500153832145056),(1517,77380144857962415681773744),(1518,130303671771268),(1519,1013430327111630998),(1520,8892371100950437871782),(1521,360328106927792145),(1522,463918595878494230),(1523,62871559003799854343397511),(1524,8560329696077853819015),(1525,56631627399206),(1526,463926292795432998),(1527,9335151509363249086587),(1528,76473561092628545058742366),(1529,247613700556333164107648778244),(1530,8855391997672062066729),(1531,8892371098750474584199),(1532,8855337954475728314409),(1533,8855337958878606925848),(1534,9445872500154369015956),(1535,1153045214430232671),(1536,139101174472878),(1537,9076870068535266418886),(1538,9076838540037124833374),(1539,8855301925678172479529),(1540,9261364533069014925476),(1541,77380587570812985120686244),(1542,77380587606836832189661356),(1543,9298185943824139460677),(1544,1153058409375523029),(1545,56630687637535),(1546,8892344063958369771656),(1547,1567320846489067599),(1548,8486403092793753395252),(1549,1080990366486618164),(1550,1080962874132324383),(1551,62126769307665),(1552,98964435640381),(1553,9445818456959444811983),(1554,508966136420106257),(1555,454896551270432809),(1556,9003002017000365129797),(1557,4612194980714644938793),(1558,633901773675301931280441508016),(1559,138004213055654),(1560,1466390),(1561,4169401060404647960601),(1562,14315051745353585434628),(1563,1040455223410860239),(1564,3136320334185749331972),(1565,508960089106317320),(1566,139100905971776),(1567,698235057715136902917244829714),(1568,508960089911697440),(1569,1080994217999302821),(1570,9076766467046702309459),(1571,382843355748802580),(1572,106115355779217),(1574,218254736023556),(1575,22542136057863),(1576,62129320009769),(1577,609139043400997661833436709030),(1578,3355697177),(1579,794715),(1580,1837530776884428881),(1581,508967237811044429),(1582,1130538760830238870),(1583,35737282355232),(1584,2361457992901419450412),(1585,968387732626989206),(1586,60480052568105),(1587,77380587498735597255950484),(1588,6308487193),(1589,3468393252709913182252),(1590,130299712094288),(1591,563009333827764284),(1592,68725651243067),(1593,8412584580857035210768),(1594,25993749931243082380001284),(1595,27490005491733),(1596,6912786473),(1597,73751411787505789170819093),(1598,37480722248671019093557292),(1599,490942942623146004),(1600,901179),(1601,27808430148951558582222852),(1602,1842018978986401800),(1603,2056286),(1604,217709812637772),(1605,15435374631),(1606,8892375589155761168519),(1607,8187682863),(1608,436895898267099168),(1609,3431441215018022117381),(1610,204819),(1611,53332421550112),(1613,1080994217999442092),(1614,50583642480708),(1615,968361341193601156),(1616,118208171532420),(1617,3099287203109908037636),(1618,454903699236519941),(1619,108313439215748),(1620,200664764760108),(1621,4575211414528975290444),(1622,4575220423377497473100),(1623,1826938),(1624,1130538760830337174),(1625,959366236432646278),(1626,9076798001593969721415),(1627,7382769695),(1628,7674777890300112208007),(1629,1139527817807634633),(1630,990909030104211589),(1631,1004420928229703839),(1632,122609976574111),(1633,6308634671),(1634,1007654),(1635,53330676416537),(1636,118210990497894),(1637,118210855485512),(1638,27490542338055),(1639,1841994790200295428),(1640,28715198332160172590546948),(1641,454910296977907720),(1642,3726625152843020312601),(1643,56631425687559),(1644,1787956542407122948),(1645,118207567093831),(1646,62129655570512),(1647,56631627382820),(1648,27490341085209),(1649,770107),(1650,9445818463005818880122),(1651,454917444675936324),(1652,77378373745322217581052063),(1653,33853465129440271045066768),(1654,3288719382),(1655,37480832969667857997201452),(1656,463926291318824992),(1657,134702322122836),(1658,68725651152941),(1659,8389255239),(1660,401455),(1661,68726255427661),(1662,68725651284027),(1663,1769964133593341970),(1664,9076870067985376272585),(1665,1040453574143418569),(1666,167679415926828),(1667,33852284393686771224117264),(1668,486444287844851717),(1669,382828510462550021),(1670,807167736690847856388574085126),(1671,981902929958609095),(1672,483366),(1673,25390246441303524251942918),(1674,59380540940324),(1675,56631627014151),(1676,9003002018100078477460),(1677,9445872513900345000045),(1678,30528771529027799841030148),(1679,2089311044680134223620899460161575),(1680,463924644199129120),(1681,9076798001593969074199),(1682,56627600588808),(1683,22542538678277),(1684,17594266624008),(1685,1639378441399312433),(1686,59380540940356),(1687,475422778704764485921533329460),(1688,55531578957860),(1689,6912548886),(1690,8188076111),(1691,53332488224799),(1692,77380144655278989489987729),(1693,1040449725718405270),(1694,9445872510600199241822),(1695,116004651442244),(1696,1826941),(1697,16040018014),(1698,122060219670551),(1699,90716957876292),(1700,55531042119757),(1701,3394583761165180215321),(1702,8560329699926614810760),(1703,1085487370991157449),(1704,132505782591689),(1705,73752887671172173986431108),(1706,55528894308372),(1707,138553499295951),(1708,9445872508951535780027),(1709,1044949476249747589),(1710,74357129229057800495366290),(1711,609136625549340423124380074134),(1712,131947905556553),(1713,222657614962764),(1714,222659292700748),(1715,4612194980717128228932),(1716,7933059317931674083358),(1717,1826854),(1718,963857187447447575),(1719,2064478),(1720,56627600547865),(1721,131945757745184),(1722,968391031363379333),(1723,1040453574143320214),(1724,70126110207819738898301060),(1725,70126110207823587592184006),(1726,35736879628305),(1727,9002970490152766840979),(1728,56628070391844),(1729,508966138433806377),(1730,7674750867053080666247),(1731,8389533799),(1732,1040453574142902404),(1733,131957436063918),(1734,15053002578593220976646),(1735,436892599463739424),(1736,549493036985049138),(1737,1108007568553951303),(1738,1067478469435760772),(1739,12027664488512367419431),(1740,277331515718200808123054522372),(1741,6912622639),(1742,56628204453895),(1743,255033179362054345897000714244),(1744,56631426162767),(1745,109406776270916),(1746,7674638256168252850309),(1747,88255311515560969450618884),(1748,454914145603756037),(1749,563017030878896181),(1750,1013431426489106636),(1751,123709890928846),(1752,33853944789819433645621292),(1753,436900845800595473),(1754,88859811269304740122779671),(1755,9445746397715132653728),(1756,9445746389468392456351),(1757,563012083211083824),(1758,905307647540011140),(1759,76473782561672966145056988),(1760,1139534415078654100),(1761,9445872513900143747292),(1762,42540427933790804778730351012907417797),(1763,130298906689604),(1764,609136020496080754009288392838),(1765,968384431474663519),(1766,1783487578738401321),(1767,34155622797370932303855660),(1768,73753367372096930460377261),(1769,9187550532977523703905),(1770,9003074085041173471396),(1771,1121526065091354820),(1772,1108003720128938134),(1773,1121527164602982497),(1774,62128715882575),(1775,37480832969667857997201445),(1776,1842020078028251140),(1777,8560329699926614810820),(1778,1098999269787607236),(1779,1031445275242807497),(1780,508946894630887441),(1781,9445872506202488479932),(1782,77380144848956865694474416),(1783,563000535318634528),(1784,8302025743298712903873),(1785,9445818456959444656288),(1786,52232909922324),(1787,47834259308569),(1788,75566940623003906559590578),(1789,9224493560170953719986),(1790,68726054076466),(1791,9187491980684071280800),(1792,1098999269653364869),(1793,1121517267790217349),(1794,436884899660742676),(1795,9445746397716004724889),(1796,9445818456959444811977),(1797,67103500524395383366008980),(1798,12684107808),(1799,76473450434700800018350225),(1800,74357719601440902302261449),(1801,68009715161149554038136982),(1802,8302025743298712903840),(1803,8781695141208057897161),(1804,114903864623172),(1805,1040449725517054102),(1806,1067452079008948356),(1807,5192923329947630627136762545610900),(1808,1031441426750709908),(1809,8560329699926145007752),(1810,5132046386948918436923737523142832),(1811,1139534415078768788),(1812,9445746397715132317841),(1813,1108003719927685270),(1814,1121518367436087446),(1815,9335174015816044224660),(1816,3557023769),(1817,1153058410180960457),(1818,9335174021313602404500),(1819,1098995421161300116),(1820,436900847075991583),(1821,9187518998432538239112),(1822,67076786634805),(1823,1153058410181042407),(1824,1153058410180960485),(1825,1013427027905642644),(1826,1108007568553951367),(1827,1080994217999245484),(1828,999917328669024391),(1829,999917328669073543),(1830,1121518367436087431),(1831,609139043437913678975786860679),(1832,74357461301979076927676551),(1833,9187577559523157352663),(1834,75264192600716641195188359),(1835,76473561187228334476247204),(1836,1108003719927357575),(1837,1153058409308299399),(1838,1153045214429700177),(1839,42540427931314924294277170498675302548),(1840,9335137999112780685444),(1841,47830903496712),(1842,8389402711),(1843,1139528917520589001),(1844,1098998719897100436),(1845,8560329692229227577479),(1846,1153045214430617760),(1847,138003609215111),(1848,9335065933273747693721),(1849,35738154688537),(1850,1031445275242733716),(1851,8449599694788474871961),(1852,1031441426146295955),(1853,9003056070092773687460),(1854,9445872510601273245907),(1855,1153060607123661005),(1856,9445746397715199697049),(1857,68010305583082145873928345),(1858,5838905369),(1859,508967235931873297),(1860,1135039063399170237),(1861,508967236401635369),(1862,1040449724912705683),(1863,9187519006129790722216),(1864,8560320691627848442054),(1865,8892362086054467592393),(1866,77380144848956864486310063),(1867,8560329696078257004680),(1868,64987400661665223802036359),(1869,436899747228540953),(1870,74357424408490929508958408),(1871,990910129817165977),(1872,1031445275377049801),(1873,1108007568822427798),(1874,9003074085041039106244),(1875,70126147096801536703266948),(1876,8892375602350102446216),(1877,1031441426146336915),(1878,130299711848496),(1879,626473226745130336672335659056),(1880,9335137994716412084412),(1881,1008928926910234782),(1882,1139534415078768836),(1883,1008928925903593630),(1884,9335178535360133562461),(1885,68723839246368),(1886,71637415128354257066598598),(1887,51682885287958),(1888,131957436039345),(1889,72241878047169870420320452),(1890,125359158239381),(1891,589329584920792349826102902918),(1892,711647912471830561),(1893,1842018980395655174),(1894,563003285440069692),(1895,123709689569481),(1896,6308945945),(1897,12483715221),(1898,418881499220639797),(1899,2028456379463271964571826162647044),(1900,47834259144711),(1901,1783494178157273166),(1902,6510272534),(1903,5838725142),(1904,5838725145),(1905,130298906689572),(1906,3006791),(1907,184665178586120209),(1908,53332153090070),(1909,1031442526463664276),(1910,626473226745202411854532853780),(1911,490936345016475718),(1912,27204004159657838140555282),(1913,563003285574426644),(1914,436899746289025041),(1915,9076798001593970114583),(1916,1076477972109123718),(1917,74357498236005667703169159),(1918,73753035317191154398240964),(1919,508960090381541449),(1920,7416352313939464470676),(1921,53882177339442),(1922,37480131907821365780660300),(1923,436896998047211552),(1924,4575301489820795904048),(1925,77380144848956866029813934),(1926,77380587593332632860598448),(1927,9445818456959444263057),(1928,1139534415213011092),(1929,1121517267924459668),(1930,1837521980522930254),(1931,6912647209),(1932,454892702778163205),(1933,77380587593332631719485585),(1934,56628204609558),(1935,1153060606586691772),(1936,391853302507315220),(1937,995412079304810661),(1938,463918595274121235),(1939,2271751207637107473949635981131780),(1940,4094124070),(1941,56628137549862),(1942,495452590436966473),(1943,495452590638293065),(1944,4949452701289053704875105606770758),(1945,47830433693704),(1946,1751952487889862727),(1947,508962289807368260),(1948,508962288800735305),(1949,20771215885574268217015515326938398724),(1950,5838782483),(1951,563017029335531597),(1952,1918569481602930360324),(1953,454911396824686612),(1954,712735),(1955,391841756427231236),(1956,53332421533776),(1957,62127776063527),(1958,563017030409134125),(1959,307043285955912527111399260236),(1960,563017029805154349),(1961,10256777042040268718098),(1962,122060220211335),(1963,279804977871408416812245041188),(1964,1040455223679312073),(1965,7382720599),(1966,901142),(1967,30830486416546749686530052),(1968,382851053470777349),(1969,3505273228957730586668),(1970,382838957635182617),(1971,123709689569425),(1972,633901773896676373163666931885),(1973,292751019887214600),(1974,53332622811168),(1975,9482747966750479745108),(1976,83019436843090),(1977,30829305680793252013326340),(1978,53330676514847),(1979,18611443528643608144297878235021197316),(1980,8412679160296561352741),(1981,27203967239144242988359686),(1982,42041724001879494541936253008205717640),(1983,8892402627796626940069),(1984,161082346160172),(1985,30224768984008543076139012),(1986,441397847553171506),(1987,508967237542551600),(1988,7382769751),(1989,77380587593335931865243849),(1990,436896997912944708),(1991,60480052051990),(1992,6912647215),(1993,454892702778335252),(1994,86863633391633),(1995,116551789518869),(1996,954796109908557849),(1997,9445746396615688069273),(1998,67103316016415098771914884),(1999,247606143699950350403966746630),(2000,7449518127),(2001,4612104899927212531765),(2002,67077793480783),(2003,47834259382345),(2004,68723436593188),(2005,105565801316527),(2006,454896551270432813),(2007,8560329705974398263431),(2008,1918569482702643314692),(2009,360328106927628293),(2010,13503521126143398363185),(2011,1067476821644779680),(2012,222854899623056136557652131844),(2013,990909029500002437),(2014,8117526773515532419205),(2015,609138438938087850119192182918),(2016,963883583378350217),(2017,454892702644117512),(2018,9076870068535266394247),(2019,30830929165428868883472390),(2020,61029808365618),(2021,508963389251854384),(2022,27204041026120535813275652),(2023,37783433332423693793853471),(2024,436899746758729745),(2025,382835107062530056),(2026,309519165997544756920166334510),(2027,56628070391816),(2028,1071984270166507591),(2029,216195324652494865),(2030,954875284611965077),(2031,9003074085041039228965),(2032,391851653038546966),(2033,14647264289761727758386),(2034,9999712309),(2035,51682885648403),(2036,67102725657540052303208583),(2037,108312298430598),(2038,35737349382169),(2039,11878801468),(2040,5839044633),(2041,1139534415213011140),(2042,1139534415213011077),(2043,1328595429071634469),(2044,3394583752918373408805),(2045,6912925737),(2046,328789163828871193),(2047,55531914371117),(2048,1842007985816510510),(2049,240188478282967622498522669102),(2050,56631157776457),(2051,68726725238869),(2052,1035941177416278183),(2053,2398315446753254703125),(2054,486445391383273513),(2055,4058747620857078947877),(2056,508963389520404553),(2057,495452590168531017),(2058,34156176249234388490338350),(2059,454910297112125460),(2060,255033179472752825838554259477),(2061,2140029502324100751364),(2062,17593863929875),(2063,27204004159657834113449988),(2064,222852783928994738480156295172),(2065,973051097233902054385039589380),(2066,14647174208971610841094),(2067,33852284353152725176074256),(2068,67077122302031),(2069,30226244885681618611650564),(2070,3726625148993857298457),(2071,68725584339012),(2072,563005484866117705),(2073,56630956449865),(2074,454899299512557576),(2075,382819713698390024),(2076,37936372719621),(2077,454917444138770437),(2079,12953264180),(2080,436891499951816712),(2081,3726683708984293662752),(2082,1787946645930016772),(2083,508958440778506319),(2084,68727060930641),(2085,563017030879060045),(2086,62128782958640),(2087,360328106927792153),(2088,8302034753246343725201),(2089,1787951594671849476),(2090,17531121683047830522052612),(2091,62126769537065),(2092,68726725271643),(2093,15053106176229332729888),(2094,68726724976693),(2095,309517654139239919536151314476),(2096,1783487582295244844),(2097,62126769537069),(2098,68727060570157),(2099,62129789599789),(2100,563003284097769497),(2101,4575224926977527496780),(2102,4575224926977527496773),(2103,68726725025851),(2104,52232104517700),(2105,62129789788230),(2106,6308945951),(2107,8892371098750475092164),(2108,7584145467),(2109,990909025943101573),(2110,1040453574143418518),(2111,1368086),(2112,67627347927078),(2113,62129319952422),(2114,33551012273072582468943916),(2115,4575080794195117850668),(2116,1787976882365546500),(2117,6912925703),(2118,292766964685094953),(2119,414377899861377029),(2120,508950742452011053),(2121,508960090515800137),(2122,53330676359185),(2123,67102725513416617487417479),(2124,14647097629632178044934),(2125,10231648936810477264425593746521496312278174384146),(2126,222104771739692),(2127,77380587593330982452273328),(2128,98531217785703672605704233),(2129,1044962120431878238),(2130,12952436760),(2131,62126769250321),(2132,2619671858843062804484),(2133,46732801286149),(2134,454889953395122181),(2135,1842020077893992452),(2136,123616465476733266517180420),(2137,52232909922372),(2138,454917444139106381),(2139,441403896880578610),(2140,68725315878991),(2141,88255274500466835261022212),(2143,216195324518277137),(2144,184661330094096391),(2145,26391030702085),(2146,391858250309730311),(2147,2751643655),(2149,3689740674640413638676),(2150,9445602264933595349041),(2151,28715198332160173328900117),(2152,6912794646),(2153,4575080794195117875246),(2154,1139534415615606988),(2155,1013398437112299536),(2156,224306680922183),(2157,490917101146767368),(2158,37480242588286357860892692),(2159,76473302878739515617616004),(2160,7584071727),(2161,1157564208629153856),(2162,4575224928076837855252),(2163,2068998917865562117347674115186706)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691592,get4 s2691592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3c3f6c2eb0dfd 0x20fc422881910c2 0x430c1f58ced055e 0x2e8c7af482f8002) (w 0x3d02417c82f2046 0xbbe177906b1926 0x211444b86b11eb9 0x486183eb19da)) (q (w 0x33b412b88149747 0x42ec85082eb1002 0x3d7c41f8ed9218a 0xbbc4178ba32046) (w 0x137c28085a50b3e 0x1d6487283630a46 0x87403280d1000e 0x3d1c29442ef9346))) (q (q (w 0x137c177801f0546 0x1d643fb800721ca 0x3d02151c21d01a2 0x80c79e8ba91a4e) (w 0x1c06890e50546 0xa8e10e875900ca 0xbbe79e8d270221 0x87406885950545)) (q (w 0xd8e1758f848547 0x102a03ec21d00f9 0x268c3de482f8f7a 0x167c2d283b9086e) (w 0x874068800709be 0xc744a24ba3803e 0x2aac625c93311ae 0x1940038ba30896)))) (q (q (q (w 0x2e8e27f82a3043a 0x3d8c3c382af1f69 0x1bfc7a082eb2186 0x8040fd88971346) (w 0x1f64177884b10b6 0x102c3a3856d1db6 0x1504032800709be 0x23c4177c21d01a2)) (q (w 0x137c5d185010546 0x2e8e10e80d10b4a 0x22fa3a5c74b0fd9 0x1fb64ef88cd038e) (w 0x3cf45d48d27105d 0x2e8c10e80d10406 0x87403280071896 0x80c43142a38546))) (q (q (w 0x212c1dc8a971082 0x1c26f840b1db6 0x87406885a50b3e 0x26fc282856d0e8e) (w 0x439415183b989be 0x87406882a30b2a 0x218e15a86d28547 0x433c7fd82ef0a01)) (q (w 0x1c06884df0b4a 0x1fda177c3b9043a 0x34415182ef0b2a 0xf429442a3843a) (w 0x39c37f42ef8456 0x2aac3ec85fb0222 0x14041da87470816 0x19400380d109be))))) (q (q (q (q (w 0x39e4df82a3043a 0xbba1dcc28713f5 0x1ed4587846f03fa 0x3d043e887d71022) (w 0x167c7e341fd8222 0x87441780d085df 0x1f5e15183b51346 0x1f5c3ecc141218d)) (q (w 0x137c4d7909a8faf 0x6e406647f78546 0x206468387f90373 0x1fc40dc82c0905f) (w 0x3ac3f587e51046 0x169c294882f067e 0x1fdc237846b08ee 0x648568d2703f6))) (q (q (w 0x1bec2f88f410026 0x1d6c34086730ebe 0x1c3048607218a 0x3442a0856900ca) (w 0x141407389a3043a 0x6e615184df0fae 0x4442948f350fa1 0x14140dc801d1e8e)) (q (w 0x39c2a089a30fae 0x19400380d109be 0x6e61518cfb043a 0x1fcc3e78c3f1025) (w 0xa841598389036e 0x1bec7a089af215a 0x1940038607218a 0x3442a085690372)))) (q (q (q (w 0x1f5c28289a3043a 0xa8c340875b09be 0x7f2160c0e70ebe 0xb0400e87c905d6) (w 0x33ec00380650d02 0x87406885410372 0x1f5c28280e71346 0x7f2160c2a309be)) (q (w 0x31bc684835106b2 0x268c3eb85050582 0x19426f80e70a82 0x33ec10e800701a2) (w 0xbba073c1b90546 0x3cf4294820308de 0x1626f80050272 0x169442687d90f61))) (q (q (w 0xed41d880050b3e 0x34426f8adb0a02 0x23c2002c2a3043a 0x1f447341b981ce) (w 0x7f43cc85e683fb 0x142af858b0372 0x1f406885a90fda 0x1646f821d00ca)) (q (w 0xed41d88fcd19a1 0x3442d2859f0546 0x34c20dcc21d1346 0x439c8358f47003a) (w 0x268c0dc85010a0a 0x1f42cf85a51ff6 0x1c06884df000a 0x39c151821d00ca)))))) (q (q (q (q (q (w 0x237c0e188a2800b 0x1963288424800f 0x236203ec2e51db1 0x184a068c8e7038e) (w 0x39e32b81e90d1e 0x6720dcc1bf11b1 0x7f60a480b9068a 0xe1a151c6451cf5)) (q (w 0xb0617e8f9f04ae 0xbbe1a783551031 0xd16466810d1251 0x228a23bc09f1829) (w 0x2d0445e45a7835a 0x16862d088e68eb7 0x1f3e46c81bd1145 0x228a3ebc6631bd9))) (q (q (w 0x137c6fb47d9983e 0x1fae6fb88bc8fcb 0x94a058c0b101a9 0x90c3f8c2c705a6) (w 0x268c3d847f78cc6 0x3d0c09a90ca905f 0x83c05b8060937f 0x83e137877c816f)) (q (w 0x277e26786630ddd 0x206254bc3551f59 0x6da5a0cf9f069e 0x132c21f4ba3819e) (w 0x30fe35286d09753 0x236a625c2a90715 0xeb420a4c93800a 0x334627f8bc49933)))) (q (q (q (w 0xb6c3318ec313bd 0x39ee18d88de9a13 0x39ec461875b137d 0x26fe00289d51926) (w 0x8324eac0110f79 0xac47844ed9850e 0x102c1d986b10a02 0x205c3d788131132)) (q (w 0x1241068807101e 0xc64311828705d6 0x137c2948f5d062a 0x268c2d2859f0b2a) (w 0x4c20a440b800a 0x3ee279ac3ad0a0a 0x127c7d94f3d875a 0xecc1f586b10a0a))) (q (q (w 0x205c3d788451132 0x834403880d101e 0x1d342388623050e 0x1e2409c878d14fe) (w 0x137c2928047000a 0x42c3de43b3932a 0x137c3f54f43820a 0x102e4df840b0a46)) (q (w 0x102a3f5c6a90f0d 0x1062205cc930642 0x217c78149bf888a 0x3d1e2f890b49e07) (w 0x102e46e840b0765 0x14127c2c5b7087d 0x3eb617c84df0eb6 0xe1a7d9c2f90eb5))))) (q (q (q (q (w 0x3ee63b187870d8e 0xe1a7e6c74706ae 0x17a2811c7871f6a 0x251281ec795097a) (w 0xe1a84dc7a10f2a 0x167c83650a1991e 0x1b3a836c5950b4a 0x1ec476d50ad8d52)) (q (w 0x14142808107021e 0x1a2c3948838a177 0x1b0241ccdc30cae 0x9740f250bd8972) (w 0x431e2918314a18b 0x111420850c985ca 0x1ef479e84372197 0x43242948f350272))) (q (q (w 0x167c20584df00fa 0x2e8c1c54f358b4a 0x2d025d1ccf9050a 0x8347a382c106aa) (w 0x1f0440380811746 0x1ee4222844f0fea 0x41ac3d887ab0f5e 0x2a7c28290bb021e)) (q (w 0x3e8c76a408185ca 0x167c4de808120da 0x431c29481390b4a 0x14172807d1e6a) (w 0x2382040c4df0816 0x404227c5a11e02 0x2a1a5a0c5c30feb 0x141418084490042)))) (q (q (q (w 0x49c09c8b411747 0x169479a90c70a52 0x137c03e82e50b3e 0x1e325a0c40b137a) (w 0x1ebc4038a9f1db2 0xf740028505021e 0x4e426f807d1552 0x3c0a002c40b132a)) (q (w 0xeb41d58f3d0f7a 0xb947d383dd000a 0x4e455484df00fa 0x1412002c40b132a) (w 0x43623fac5c30fea 0x112418080210f7a 0x143fa8ed589fe 0x2aa44ca81270272))) (q (q (w 0x137c03e82e51682 0x2e8a002c40b137a 0x431c29481390eb6 0xb9417c859f0b4a) (w 0x1fd620584df00fa 0x265409c8ed51f59 0xb9400287f51552 0x1620584df00fa)) (q (w 0x1fd646683271275 0x165486387e50102 0xecc002840b05ca 0x49c227875a800b) (w 0x169479e90c70a52 0xb9417c85950b3e 0x1f40808501137a 0x137c0028503020e))))))) (q (q (q (q (q (q (w 0x1664983b30816 0x18d203ecaef0741 0x7c61d4081974a 0x7a45a343b38026) (w 0x113e35a86348817 0x38e2554c1b31de9 0x13542f64b418b2e 0x324e2db903c9747)) (q (w 0x1bb271cc4570bd1 0x111c2084ed58d6e 0x3bd63ca8dc29db3 0x184a5dac6a31769) (w 0x2be2780c68b0cae 0x3a0c2f14f039642 0x10e421d84570bda 0x18d279acb870eee))) (q (q (w 0x323c8564f478d42 0x3eb67a184369f47 0x1e1c03886a91ee5 0x184c0198ae6a0db) (w 0x19e47ea40338c2e 0x3f560d788a295cf 0x425a7abc6f31ead 0xa1c3c3509780ba)) (q (w 0x43267a58f72a177 0x1852867c3d11511 0x161a872c68d0782 0x2c5422750e78a9a) (w 0x160c21f50e984a6 0x264a876c57b21d7 0xaa485650ef8b4a 0x43c60338166a15b)))) (q (q (q (w 0x10ac217847d080d 0x43d63508636a1e7 0x296287bc021188d 0x1c3430b50f986ae) (w 0x7e418b50fb8e02 0x43fe3538a16a1fb 0x44062b68565142d 0x2062881c5ff0a09)) (q (w 0x441e0da91058ff2 0x44260d784ad0ba5 0x17b2686cd0d0b99 0xcb445e510b8992) (w 0x42d685a906aa21b 0x10fa87ac3d721e9 0xd540f2510f8d2a 0x94a888c2ff0602))) (q (q (w 0x792168c2d1058a 0x128c6e74f819f02 0x445612e9086a227 0x2b5a88bc79111cd) (w 0x127c83551198366 0x3c0478683d4a237 0x356c212823b047e 0x374a780c4cf182a)) (q (w 0x3fdc1064d439a86 0x11ce0ec84729fef 0x22f288ec29f0459 0xf5c294511f8656) (w 0x123c1bd51218c66 0x237a891c6b90916 0xda446e5125a23e 0x3be677c8a2ea24f))))) (q (q (q (q (w 0x59257fc1af15fd 0xb246245129834a 0x1ec61d42c98742 0x44b60d78ee6a257) (w 0x149a897c2031d7d 0x76c58c5131826a 0x1a2c7ef8b18a267 0x44d618f88dc9fbf)) (q (w 0x220289bc6a11ba5 0x1d0a51ac303146a 0x71c47951398cb2 0x44f60878f18a277) (w 0x1e2435486a71ead 0x185a7abcce30f1a 0x437e394861121be 0x44fe1e381f10c2d))) (q (q (w 0x1bc28a0c05b0c71 0x2bbc1e0843f0972 0x395a8a1c6110ea2 0x1c4c8a14e578e52) (w 0x1a2c3948bcf1ab2 0xf1c0f682a2a287 0x451650388bc8547 0x450a8a3c0810c71)) (q (w 0x133c84f51438caa 0x1f61bb807ca13f 0x266a8a4c691087d 0x2bba8a5cb19218a) (w 0xf0454c514d9ab2 0x453e34886f09533 0x10fa8a8c6b504a5 0x1a4c129515387e2)))) (q (q (q (w 0x2e461668b90a2ab 0x1b9a708c6b31c21 0x3c5c47551578d6e 0x2db41378612a2b3) (w 0x1ca4385870d179e 0x456e329878f0d16 0x184a8aec00903e5 0x43d2133cb6d04ce)) (q (w 0x3c7c59150f583f2 0x2f3c3898adf0c26 0x194c345878f0e42 0x45863298742a2bf) (w 0x37528b1ca811251 0x1d146a14dd58c7e 0x16dc2f14d438e26 0xb828b3c4b722cb))) (q (q (w 0x37e06f80d7051a 0x2cba146c7b905dd 0x1aa487f516983f6 0x1ddc3898b6ca1ff) (w 0x1ee409e82eea2d7 0x179c5dc89b6a2db 0x3be28b7cdb921da 0x115c5c351718012)) (q (w 0x293c6ed51738eee 0x45d61e890de949f 0x83c5a351778016 0x9bc30c420f8d2e) (w 0x45e615a8f86968f 0x43b28bdc2a905dd 0x75417e517d897e 0x3d6c6408d1ea2ff)))))) (q (q (q (q (q (w 0x4606034822a9a3f 0x329a8c1c3ff0c71 0x1ce46804ca7805e 0x439632a90e49a03) (w 0x3c32720c7231c81 0x1c8c89c4f0d8f2a 0x46163cd8df2a273 0x427a89fc731227d)) (q (w 0x1924708509f8f2a 0x357e39c8d5e9c23 0x38920fec00d03f9 0x8247954e25a13e) (w 0xb6616c8f7c9e57 0x3c027bec46b208d 0x30e479d4f018f2a 0x7f621e81fc9e77))) (q (q (w 0x3c0216cc4c105b1 0x1e447194f018cc6 0xf0421f50478e42 0x2ffe0cf8bfea13f) (w 0x178a8c3c3251179 0x25c28c4c5b10af6 0x1cc543518b9502 0x2a044c14a87893e)) (q (w 0x1d4c8aa518d92ea 0x1bba8aac77b0efa 0x5aa8c7c4b90d6e 0x464e0d6919180ee) (w 0x46563a8857b1e69 0x10b431b84830d7d 0xfe41098061016e 0x465e045842c8907)))) (q (q (q (w 0x3d7e35386a31ebd 0x1ac28ccc2650d9d 0x2a1c20a4ee59dca 0x7641804a878822) (w 0x46763a68a16a337 0x2e528cfc1b11179 0x5a28d0c3f9042a 0x5ca8d1c075035a)) (q (w 0xbac40a408f811e 0x469e84089aaa34b 0x1e328d4c78f1c7d 0x29cc8d5ca7f21ea) (w 0x462421f51ad8b2a 0x18c620d8630a313 0x46be2bd85b10bcd 0x17d46ea826f16d9))) (q (q (w 0x46c61fc800e84df 0x30328d9c10f0519 0x1dea606c72d1516 0x3e7a8dac7130e0a) (w 0x26ea123c247069e 0x76c51a51b7824e 0x46e600288e2946b 0x2272174c2e90601)) (q (w 0x2c16582830303c2 0x278a8ddcb630ba1 0x39fc21f51bd8f22 0x46bc2f68e6d237f) (w 0x47065ec843ea35f 0x1dda8e1c751170d 0xc430651c58ea2 0x2b7c86f82730ee2))))) (q (q (q (q (w 0x18361e18a6d0e86 0x29b486f80311b81 0x471e2fa86430786 0x144a8e4c6b50ddd) (w 0xf3c5aa91cb8062 0x473e1a78b0ea39b 0x3162783cf070ba1 0x34362e68d0d09ca)) (q (w 0x45ee1c4917b0715 0x29b20cec0b30339 0x2e128e8c5f50c86 0x7b45aa51d38e8a) (w 0x160447151d58bea 0x2c161778b04a3af 0x78478c83af1449 0x476622983d2944b))) (q (q (w 0x1a4465d87151b7d 0x47763dc917aa3b7 0x3aba8efc0850f15 0xbfa757c34d0706) (w 0x41b479951e185ce 0x3fc41ef83191346 0x3fc2836c1351366 0x4d47ae86a11fb2)) (q (w 0x23728f1c13520fe 0x43d44f951e59d0a 0x2e524f9cacd1d7e 0x95c1c640818102) (w 0x27ca75fc3550606 0x29624f9c595026a 0x479445e51e786aa 0x47ae5dc843ea3d3)))) (q (q (q (w 0x170c45f87ed22dd 0x3d2c144516f8f32 0x1ed41428cf90d52 0x338c253835f1052) (w 0x26648d651ed8b2a 0x12429551ef8b2a 0x46ba8f8c141062e 0x16042e188bf0fda)) (q (w 0x233c51a88c0a35f 0x16048de8e410c9e 0x1446488c30f22 0x36d454f51f38e6a) (w 0x83c8b54db59376 0x11f47b384d8841f 0x120431e516b88a6 0x47de23e843ea3eb))) (q (q (w 0x383a8fcc2b90719 0x76c4d651fb838a 0x47f61e4843e935b 0x3b728ffc4dd0a4d) (w 0x8046515201826a 0x76c0ea8ed69947 0x1e447208b889daf 0x402e805822ca407)) (q (w 0x10bc28a83f91125 0x3a449c64d085a 0xa438c84ef17a2 0x193444985150a26) (w 0xd3456948938e6a 0x481619488de95a7 0x480e39091a92405 0x35a76bc2e51dad)))))))) (q (q (q (q (q (q (q (w 0x18ca903c02f0052 0x149a11ac63d046a 0x36d2904c59f09ca 0x44a6dac8151012) (w 0x4182089c7ab0fa2 0x127c36986d10cfa 0xbf233ec84d1b9a 0x3f9a3e8c113003a)) (q (w 0x38c0894fe789ce 0x26ec861814120c3 0x110421f520b856a 0x2dac24685e4a41b) (w 0xf2c0178f67087e 0x2dae28a84ed0a26 0x483e15a82b9114d 0x484690788b91235))) (q (q (w 0x182909c0690f71 0x1861ff863d091e 0x39c490ac5a911ed 0x1450052178b16) (w 0xf5c8ef5219a3d2 0x124c229841109b2 0xe8c20481fd0bca 0x28ec3a28eeca3bf)) (q (w 0x16c421f845b0f12 0x1cac8ef858b0b6e 0x3fa46294eed8b02 0x3ede7db877f1f56) (w 0x14941eb80b718a5 0x18421f8fb70b16 0x1c5426e871909da 0x1cac77685110e1e)))) (q (q (q (w 0x84c1c091e90b02 0x120a05bcf4511b2 0x2dc46c88e10ca2 0x5c40b7800f1e8a) (w 0x47a40808117023a 0x307205bc3810662 0x67c0e485a10fb2 0x1dfa241c09502e6)) (q (w 0x10fc0cf845b1c1a 0x84c044806102e6 0x16043958483001e 0x1c6438a870f1b82) (w 0x47a471384ed09de 0x1861c08331016e 0x451205bcf4511b1 0x120e8f48159043a))) (q (q (w 0x1364056c0ad01a9 0x471c6008397194e 0x46543bd8f691d6a 0x39fc21f875109da) (w 0xcc43cc85ed1cda 0x5c40b7800f0906 0x45c2c0872b0a3a 0x5c603091e9023a)) (q (w 0x13bc6e0862f02e5 0x3d1447b43979c4e 0x18be0e584838382 0x182c28d87990661) (w 0x2240458bd10cde 0x37042c08173072e 0xe5e71387190e1e 0x47a403081710c5e))))) (q (q (q (q (w 0xe5a0b8d21900c3 0x5c47a288f50382 0x2da030d1e900c2 0x45c08e800f0292) (w 0x120411a8330816f 0xf5c2f28453087e 0xe0429385290b16 0x160428e81570382)) (q (w 0x13743878dc1024e 0x389c27684ef0e32 0x10fa0b8d1e9016e 0x168211ac4530902) (w 0x149c2c585e51e8a 0x17402d863d046a 0x137438c84ed02e2 0x2dc7138dc10e1e))) (q (q (w 0x18409391e90b02 0x10fc0fc91f4816f 0x179422982e5062e 0x149c294858b07ae) (w 0x14740ab81c1024e 0x13743878dc10b02 0x389c27684ef0e32 0x52490b852682af)) (q (w 0x5b471384dd02ae 0x49c8f48581016e 0x3abc1c340b780c2 0x22a415c84ab0716) (w 0x38045b589230e2a 0x524007811d1f76 0x3d1447a81c1028a 0x389a0abc5810e56)))) (q (q (q (w 0x39fc21f84ed02da 0x28c43cc85ed1cda 0x2dc49781571242 0x1868f4858100c2) (w 0x2de50489a308e5 0x2dc0abc1411999 0x1ee412240b785ca 0xc544d182010a3e)) (q (w 0x2dc7948c8119c6 0xb945048d5503b2 0x1e2428f8244816f 0x1ee43a78c81062a) (w 0x5b6172815708e6 0x10d2030c06111cd 0x283c2f68e6d1062 0xae63ca858102e3))) (q (q (w 0xd343bd91d30b41 0x23621cbc19f0712 0xae40e082e5135e 0x30a2030d1e900c2) (w 0x1cac51a88830202 0xb943e88a588fb3 0x1d4c349807c8fa3 0x239a03ec77b0efa)) (q (w 0x3ad2030c8dd00c2 0x39fc38a888387a6 0x5bc32085ed1e6a 0x16043c89047023a) (w 0x46a439a9203237a 0x1844738c1d8e56 0x1447191e90a3a 0x314e3948dd480c3)))))) (q (q (q (q (q (w 0x309a666ce6d087d 0x3a947104eaf85ca 0x1cac34583c30caa 0x15f427685109d4b) (w 0xb9478e4eed8e56 0x1a2c31f826e9f6f 0x3fa609f852a84df 0x18628e3c1351f6d)) (q (w 0x2c6ca40ff81fe 0x477e76982f70a32 0x47d609f8135117d 0x1ddc7018d950a21) (w 0x197c3a152198e56 0x48763898bcea437 0xb948068bbb184d 0x2b2e1ee8aca9777))) (q (q (w 0x4866385870f2431 0x370c41c875123f9 0x487e18f88de9073 0x2ac2910c1cb0571) (w 0x19c428c8ab18746 0x3b8c6df52238e2a 0x1f6461387150df6 0x3b8e0ed85810e56)) (q (w 0xd346f592230ef5 0x1cac51a81011dc6 0x3b8e4748a358b02 0x5c62c0839902e1) (w 0x30647978afd1591 0x24ac485866b125a 0x1c542884afd9246 0x488e77188da9833)))) (q (q (q (w 0x12f481e848b0dd9 0x18645468518a44b 0x30045778ed4951b 0x80c5f64aef86ca) (w 0x23cc0e38c92a44f 0x27dc21f81351dbe 0x27de50f87510702 0x3d1445f87ed1925)) (q (w 0x1d4418e843f1dbf 0xda46f58691143e 0x67c57952298b02 0x2bce2c08a0f1c4e) (w 0x1cac63381f50a31 0x207a0faca1f0e2a 0x3c840b3819f00ea 0x21f240fc13502ca))) (q (q (w 0x1c541b4872b1852 0x2bcc40f487d943e 0x1b0c3ac81351e8a 0x48a443e81010b02) (w 0x1a444fb8a1f0e2a 0x207e2c083691bd6 0x27de0ee83af0c0d 0x94a614cc0122a9)) (q (w 0x1d4c20587f11d2a 0x3a5632b868b0e26 0x1cec32582110c6d 0x17bc17b84030e3e) (w 0xf4c301800b0012 0xbfc08085190746 0x36fc3bd8671069a 0x1cac21d875109da))))) (q (q (q (q (w 0x1bb28aac2510b02 0x455421f86910992 0x477a8aac2db13be 0xbdc00680f5112a) (w 0x1d442768dbf0e3e 0x231a8efc5810e56 0x3a14914c8d11e5e 0x477c21f8f0d0cc6)) (q (w 0x1a8435a85f70e76 0xb6c28e82e522aa 0x160461482512442 0x1cee46e88e90e56) (w 0x452641891490a35 0x22428aac581023e 0x380444151df9012 0x20e2441c5810e56))) (q (q (w 0x4d47f048399d2a 0x46fa74ac20307ba 0x1cac0e585ed232a 0x20c0564fe18b02) (w 0x72c7364083801e 0x8541ff863c815b 0x12dc2f151bf8d72 0x48b60788122a457)) (q (w 0x3f862c080ad1fc1 0x231a917c4c30bc5 0x2482918c32b17da 0x80c9189233946a) (w 0x24fa4e6c73d139a 0x2732918c8d12442 0x1cac8d49231243e 0x231418f91f2939b)))) (q (q (q (w 0x19a45c48101183a 0x48643a1851d139a 0x220a4e6c72b0b02 0x1dec34891f38e2a) (w 0x160439581711bd6 0x48d61cc85ec82e3 0x3c7a91bc77b22e6 0x220c2888e7f246a)) (q (w 0x1cac0b892370e2a 0x1c5475a41718b02 0x37ac3bd8d95246b 0x23ca91cc30b0242) (w 0x242a91dd00d137a 0x248a91dd23b244e 0x23ac91d890f201a 0x7040b7851b0ce2))) (q (q (w 0xe042c0832f0572 0x180a91dc72b2352 0x146c6e086710746 0x4bc479523d8b02) (w 0x1b7421f85e30b6e 0x4be41885810d22 0x39fc13486c10dd9 0x3eac441836f0872)) (q (w 0x37ac6df87150ea6 0x1cac91e8101025e 0x28d42f883810b02 0x46a42c092190e86) (w 0x1cac8d488eb0e56 0x459625e9164825f 0x73c014848d01b1 0x1b7c6ca8ca70bc6))))))) (q (q (q (q (q (q (w 0x370425e8e6d22ca 0x12362c091490a36 0x160436fc72b2471 0x12361b6848ca293) (w 0x1cac8b98e7f23e5 0x1c2c8de51658b02 0x16043298dc32473 0x1cac72f8e34a47b)) (q (w 0x182c91a4e5f8b02 0x16043958deb0ef6 0x443c73e8eb4a46b 0x39f62c0872b23fa) (w 0x1cac3bd92352471 0xdb460652358b02 0x48fe05c8490a473 0x3f9c08990d32185))) (q (q (w 0x55c2ca813d19c6 0xb34011524185ca 0x3a6c45e5243849a 0xa1c4fb8f769d37) (w 0x26643c68a7f0de6 0x236c2ca87891fce 0x40d24fbc8e10d86 0x223c3d7881300e6)) (q (w 0x29fc7d382870d62 0x3f9c0a089990f1a 0x3dde6719227136a 0x27de47489f711cd) (w 0xfaa74dce9b11b1 0x188c14384711dca 0x1e3451d831314e6 0x165476e81411332)))) (q (q (q (w 0x3b960d588d887d7 0x27dc20486c307d5 0xf7470c49f791ce 0xf0c8fe890f15de) (w 0x9bc54689190746 0x1c543a8836b06d2 0x1cac6e18a130e26 0x321c6e1426f8d16)) (q (w 0x338c2394e198b2a 0xb947f382fd02ae 0x2bbe5778b5888e7 0x1e14350914d0dd9) (w 0x1a2c5778bcf0e8a 0x9d40114aef8b2a 0x20d43c2503581b6 0x2f3c6ac874504a6))) (q (q (w 0x124c57788de906b 0x165470c855f0b9a 0x16543c44aef93ee 0x11ca923c745248b) (w 0x490c41a9249869a 0x2d6446c88a30166 0x124c0cf81b311b6 0x2d042ca85cd0b9e)) (q (w 0x38642c2855f0d16 0x13041669034906b 0x23644518a8b0176 0x6ac0d988dd16b2) (w 0x16142af8b3d033e 0x7bc92182529683 0x228c07f84c10166 0x6cc46e8b5911b2))))) (q (q (q (q (w 0x1c5c59e819f0356 0x2d045e78d590e26 0x38642af8585106a 0x27dc345872b15de) (w 0x26b4474483591ce 0x19c446d88dd069a 0x18cc10a8402935b 0x27de65d866f0c6a)) (q (w 0x10fc5c98c011232 0x2bbe28e891b121a 0x1f661a687d911d1 0x10fc60d89f71801) (w 0x1a8457787d91242 0x1d143a885950f0a 0x1ddc38587130e2a 0x1cf4395851d135a))) (q (q (w 0x23724d6c835187a 0x2e1c38a88db0fb2 0x26b461e872b0872 0x2d401147d9906a) (w 0xdac1b28c011892 0x124c49784ad1152 0x67c46f843f08e6 0xd342ca85cf0b9a)) (q (w 0x15f42c288db187a 0x1f6641a87d90abe 0x26b639592470ef5 0x9b434d49f78fb2) (w 0x110c6e7892e84db 0x2664302860303b6 0x2bbc889897c95df 0x1de4338869b04aa)))) (q (q (q (w 0x315c4cc87450de6 0x16542e685950f12 0x2bbe7ea88bc84ab 0x9e406d80b316b1) (w 0xddc3c487450ef2 0x3a6c57782c90722 0x17340cf8493063a 0x157c2c282550b9e)) (q (w 0x165446d872b13ee 0x95646f88350fb2 0xd3446d905711d9 0x34f2164c83504aa) (w 0x1cac2e787d98abe 0x49c76e49f78b2a 0x124c04d837d02e6 0x236447088bd0166))) (q (q (w 0x228c5ac8eff0b9a 0x6cc47689ad0abe 0x27dc0cf81b10356 0x20d412a82c90b2a) (w 0xb2661e88dc84ab 0x4922134c26905c1 0x1d1468d4b3d8b2a 0x236c59e82c89683)) (q (w 0x346e1f9843e967b 0x263a69ec4dd1ee1 0x38665c98dcf8dea 0x2da76ec83511d9) (w 0x2de2ca84732482 0x4332239cb3d13ed 0x19c434b86d306ee 0x129c77f855f0efa)))))) (q (q (q (q (q (w 0x1cac60c877a93ef 0xf5c5a68e209833 0x26c059842706fa 0x124c25688a7169b) (w 0x30642af8b590b9a 0x23cc4fb890f0786 0x229e0cf859520ea 0x1f662ca87d91dfd)) (q (w 0x143ac80b7114d 0xf0c60c48a782b2 0x2d324fbc31d1246 0x23d421f88a90786) (w 0x67c83a831d1246 0x12b424985850afa 0x27dc2ca855f0b9a 0x229e39588a70fb2))) (q (q (w 0x10fa4fbc2032105 0x3dc60078b4da37e 0x44727eacb3d1359 0x7bc214802300c6) (w 0x474432183f103a6 0x231c21f83c30166 0x27cc32188e08047 0x16544fb88eb0046)) (q (w 0x173474d8493033e 0x157c2be858515de 0x236c3ec91e91faa 0x20d439588ed114e) (w 0x11cc59e859504aa 0x10a659f88c48047 0x3e3a011c02311bd 0x346c21344738406)))) (q (q (q (w 0xd3482b88da8fb3 0x387a453c0231dba 0x34f47104aef8e56 0x2cc04d837d02e6) (w 0x22f446c88e10976 0x157c5ac88a31dfe 0x2ae40cf81b1135a 0x236c15a8a832232)) (q (w 0x8c4538edd0b2a 0x2d045d9402384aa 0x8c47340b39726 0x95635184728047) (w 0x32aa239c1011e41 0x1e5c46f48a79a62 0x2cf62e18023135b 0x5640028759016d))) (q (q (w 0x30ea05bc8ed207e 0x1ea21d7c073075e 0x170c011873d016e 0x285a05bcb3d11b6) (w 0x3f9c8574b41855e 0x346c4dc91f09a37 0x29ca4dccfe70f7a 0x26e40008fc71332)) (q (w 0x1e34353843718a2 0x34f659e88ec9a37 0x1d646558eff1a35 0x346e46d8d3d000a) (w 0xabc3a787b510c9 0x1b443c28575054a 0x346c24c86a70b9a 0x34f446d80050eb2))))) (q (q (q (q (w 0x22f427291309a37 0x4ac7af4e1f816e 0x1be45398527008e 0x11240ee904f0c06) (w 0x19d42e686cd114e 0x387c68d84310946 0x143ac8d3d117a 0x165447488db016e)) (q (w 0x236c7bb83ea8257 0x1cf43d4812b0d86 0x4ac1c085c30046 0x1742095c8e90b2a) (w 0x23aa218cb3d1ac2 0x23841e184250c86 0xf5c21888ed1726 0x3c14272874d0a4a))) (q (q (w 0x173c2e884931e0e 0x4ac59e80050eb2 0x16547b644318b2a 0x1e5c47644318862) (w 0x18542fa866c914f 0xe8c33881d30c32 0x1e45f186d3045a 0x29fa539c409056e)) (q (w 0x11243698c3b0446 0x173423d8cab089a 0x315c3ac8005094e 0x170c01188db114e) (w 0x8a59ec8df0b2a 0x27da453c5c3114e 0x190c4f94be38b2a 0x236c45e8be311d6)))) (q (q (q (w 0x4ac59e88e1114e 0x10c405b8429016e 0x10a60e98dd4816f 0x143ac8f071955) (w 0x151492244319eda 0x1654218c5cf0862 0x139c03487aa8a8b 0x21942928417002e)) (q (w 0x32ac2ba83d91f1a 0x18fc29091ac80d3 0x15d61ee88eb14a2 0x173403484490822) (w 0x4ac46d80050eb2 0x23ac214822c80d3 0x1492206c3dd081a 0x338c587840d1332))) (q (q (w 0x1a424a849d1096 0x1a2c46d80b70e56 0x15d429240698256 0x2384095806909ca) (w 0x22c16c843e80d3 0x3c0f988a31976 0x184408f811d0e32 0x19541568ea51dda)) (q (w 0x1a2c03483c31d56 0x15140d9812b0e56 0x8c39e87a9016e 0x467c05b83810b86) (w 0x8e2ca80b70a8a 0xc8447a4069864e 0x1e341438db4816f 0x338c3e88a9f06aa))))))))) (q (q (q (q (q (q (q (q (w 0x8348ef86b08257 0x504143898f1f4e 0x26d453f878d1332 0xab63618023043a) (w 0x237a16cc6c307d6 0x6ac46f43eb80d2 0xece1d98112881b 0x8c10e80050255)) (q (w 0xc8446e44299fce 0xf741ef84290a8b 0x17342af81591e62 0xb6439588ed094e) (w 0x2c122bac3eb0046 0x289421487b91b36 0x3c47482e50072 0x40408e81171402))) (q (q (w 0x147f383eb0aea 0xf144e343eb82b2 0x149c26e851711b2 0x238404f8173024e) (w 0x3432214c0230e56 0x2c147a58d9b0b96 0x26e43dc8a9f108e 0x23a417280391e32)) (q (w 0x47408b8a01001e 0x23b446f84290202 0x1a40028fe7081a 0xfac218819f05b2) (w 0x3f9c802812a80d3 0x47b2095c2e523e2 0xecc52c8a0904ba 0x564002875911da)))) (q (q (q (w 0xb948f882ad1fce 0x4aa156c0230a8a 0x8c0ac821d000a 0x4ae0118545055a) (w 0xf0c04f865d085d 0x174424988e1055b 0x12ec21f42d98046 0xab42638eed0767)) (q (w 0x6cc47088a30786 0x8c16c832711be 0x4222011c12b00d2 0x5c1de40698272) (w 0x3a5a095c4170822 0x1c6454c42d98976 0x8e2ca802287d7 0x103608481030f79))) (q (q (w 0x165476880231179 0x10a632e8a6c8047 0x1842218ceed087d 0x32ea293c45708a6) (w 0x10ac23e843f07d6 0x1cac04f82ad1dda 0xb1c8e443eb8786 0x3cc0914575a472)) (q (w 0x243451a893c914f 0x438c15c92211462 0x233c51a88c29373 0x26e687189b91182) (w 0x120e15c92210905 0x207e462881f119d 0x438c41a89b90906 0x488c57e44838046))))) (q (q (q (q (w 0x16043958c290596 0x1cf401190e3106a 0x48cc49e4a018906 0x438c41a8a01121a) (w 0x3c348f94a018046 0x29462c08a1f0596 0x243449f8e951269 0x120c500923914a2)) (q (w 0x8c87188350b02 0x245478b89289403 0x1cac1cb4a5192e6 0xae43ca85810046) (w 0x24ac9138922872f 0x233a57ec90b125a 0x2cf63ca88c1146a 0x294457e83971d0a))) (q (q (w 0xf7463c4afd8046 0x8c4b989151296 0x2ff40cf8ad297c7 0x47c15c84bd0d6e) (w 0x233a569c79522aa 0x231c46088d1244e 0x34361ee8ff09853 0x23aa68dc919121e)) (q (w 0x2b4c6148d1b1ff6 0x1e5491c8afd17c6 0x280457e8be30b02 0x162c8ff8af29403) (w 0x2b4e09a85811c12 0x8c87188351372 0x1d448c785c09373 0x2bce50f82cb038e)))) (q (q (q (w 0x24fc57ec20314fd 0x26e491c8af3121a 0x16045078e090b16 0x8c28e90e3106a) (w 0x26bc48048359402 0x2bce3ca8a3505ca 0x2bcc4968c1311e9 0x1e5450781c111b6)) (q (w 0x1e545694af38b02 0x2b4c59e88c295a7 0x29460118a5115e6 0x8c4b98ffb1229) (w 0x465c1f985c095e7 0x275c0e0889509da 0x382450784cf023e 0x2bcc19b87950b02))) (q (q (w 0x280441a838114a2 0x243241ac73d0a3a 0x564910923115fa 0x1e542c08e090b16) (w 0x1cf441a866b15e6 0x1e54011881e9403 0x26e45008ad3103f 0x2bcc39e88350cd6)) (q (w 0x47c7068bfc9373 0x283c19b8795033e 0x26e452883810b02 0x1e5439e88350cd6) (w 0x3c5c486483595e6 0x488415c8a312462 0x26e6579802302b2 0x230c9188f171181)))))) (q (q (q (q (q (w 0x24324dccaf31372 0x3a54481426f84de 0x3edc4904a0191f2 0x324c8fe4a31927e) (w 0x28c41b581c7151a 0x26e409a826f1402 0x1d443898deb1e8a 0x1a2c6df87151bce)) (q (w 0x1e5441a85810e56 0x3a54462426f95e6 0x275c486893f126a 0x1e546f5826f06d2) (w 0x1a2c6df87151bce 0x2bcc2c088350e56 0x489421a85e884df 0xe1c3c4829f0b16))) (q (q (w 0x37ac1a68389033e 0x36fc3a887450f2a 0x10d62c0872b0d16 0x9be1378af3106a) (w 0x239a41ac3dd15f5 0x16a46e749b98046 0x2d1c5464a01970a 0x294689d890c9463)) (q (w 0x2a362c0872b23b5 0x2bce48d9011122d 0x72c2f3858b1c31 0x2bf63cc891b0b02) (w 0x17bc2498c6d041d 0x3cb4528820f8bd2 0x38643518b8d0b16 0x1e645798afd1182)))) (q (q (q (w 0x2464487890d1236 0x1cf4137866d0e56 0x233a528cbe30b02 0x14747f088d32022) (w 0x2504808893c95e7 0x162c63985e895fb 0x12ac70c9011171a 0x2bcc564849311da)) (q (w 0x23842c083dd15fa 0x29445f1826f11d6 0xe8c26e8eb495e7 0x124c2c58411131e) (w 0x16040e585ed0bce 0x1fb4107498f87ba 0x1a8c2c585a91e5a 0x1cac4c788d31c32))) (q (q (w 0x4712107c5810046 0x39fc366843f0ce2 0x72c05685ed0926 0x83c4a888c70d46) (w 0x437a107c5810e56 0x17bc102843713aa 0x110c23d8f2d0c56 0x20d47928ac90746)) (q (w 0x1fb63518f5b07ba 0x23b43f691c71245 0x381c90b420f841e 0x27562c08e190b16) (w 0x24d44ea87ed1189 0x2bcc475820f1282 0x2f8c39e826f0cda 0x29f486f420f94a2))))) (q (q (q (q (w 0x7042f291cd0926 0x24f42f787ed118a 0x16a447b90111e5a 0x1a8c1ee8e190b16) (w 0x1e6449f8941126a 0x9bc3368a51041e 0x83e5f185810e7a 0x28743a289ab11d9)) (q (w 0x9bc5f1820f0b02 0x25ec239887c8bdf 0x275c468894f1232 0x2f8c2c08a1d0e2a) (w 0x19b42398aee8cdb 0x17bc48c894f11a2 0xda450e871513ae 0x83e1078be30b02))) (q (q (w 0x162c47b81c50bd1 0x12ac4558e19171a 0x27544628ac90926 0x24fc4a0893507ba) (w 0x1604137820f121a 0xf745d5420f97c6 0x24fc4a089350d46 0x9bc1078799121a)) (q (w 0x378441e420f97c6 0x246c5d8891688e7 0x17be13783dd1ff6 0x19d45d88d1f0c4d) (w 0x17c43518d830cee 0x243c4a8894d0cdb 0x26aa2f7c26f0bde 0x19de3518f2d0de6)))) (q (q (q (w 0x8481547ed9236 0x2e2c116849f040a 0x3c9403d88351592 0x474753420587ba) (w 0x9940db838c906b 0x111c21b8c7d0ff6 0x8147438f5b1d16 0xad423d86a31766)) (q (w 0x1d643f68a0111da 0x8162fc8023000a 0x12bc1c680c50459 0x31f442a826504c2) (w 0x3a2c2238f7d102e 0x1a8c15a8f5b1766 0x8144878951018b 0x8c3ac85ef0bf2))) (q (q (w 0x816475820f04de 0x234c107c7991fc1 0x236a257c51d1282 0x9bc47688e90cda) (w 0x2cc72e86d08bdf 0x14c21240b38d46 0x403c059466d885e 0x1a8c18182ff0df6)) (q (w 0x1cac60c834d0592 0x160473a81010786 0x1e6446f40b391da 0x23b2059c0b30fdb) (w 0x10240118759018a 0x26e42f780b30bf2 0x23ac102826f11b6 0x31691088de8167))))))) (q (q (q (q (q (q (w 0x8c39e8edf0e75 0x8c871831b0b02 0x26e405980c5118a 0x147410788de818b) (w 0x45ba102c0c51372 0xc6c461420f937a 0x23143519229041e 0x31410288cf11a6)) (q (w 0x2372062c0b31372 0x2cc74282058636 0x2e3a062c8df018a 0x83e35183dd026a) (w 0x40143c1851f0dfd 0x2f92137c5f11e5e 0xc4413742d585aa 0x3d72137cbed05aa))) (q (q (w 0xc6e5d8878d0a46 0x26bc2d045ef8d46 0x4746ca473b85ca 0xd346f58bfd1832) (w 0x67c3ca85810712 0x162c7f4483d8572 0x11dc70480b707ae 0xae40e0873b107a)) (q (w 0x2de2c080230f2a 0x23b45d885231451 0xc6a23bc0b71376 0x11dc190892f1836) (w 0x26e406280b3016e 0x7047a28900816f 0x148c31240c58572 0x1e1c3c6831b8de6)))) (q (q (q (w 0x3144be86a31eba 0x462205bc9b9016e 0x231c54684cf22ce 0x1e547a2826f117e) (w 0x234a062c8cf0b02 0x2dc46780c50bde 0x95c5d940b79372 0x9be8688ff0818b)) (q (w 0x1c46524477826a 0x2de23b80b68a47 0x4ce09983e50a55 0xf962c088391de9) (w 0x1fd2295c65d07d5 0xf922f7c0b30046 0xc9c49a473ba1c6 0x25443cc898e8feb))) (q (q (w 0x3cb43fa48399282 0x20e435187870de6 0x2cc05b873b0a56 0x16a48d747f58046) (w 0x231446987991452 0x8c2f7873b0fea 0xf922f7c0b70166 0xea43dc43e58f2a)) (q (w 0x124c1778f630822 0xf74802858b0bca 0x268c84582e51b36 0xc6c514473b86aa) (w 0x2544351831b9356 0x168416082470e76 0xb947a2908b1346 0x160410e80231376))))) (q (q (q (q (w 0xf942f785f90a56 0x91e05980b71372 0x234c351831b1375 0x2cc4dc83e5048e) (w 0xc844944247816e 0x8c0598247119a 0x19dc190892e8637 0x168419089228b43)) (q (w 0xc6c1f282470a56 0x10a2295c0b3016e 0x234a214cde70e32 0x7ac21488c70cee) (w 0x16041f2852b1186 0x2dc05982470636 0x2de11d842e8167 0x23ac059c4770165))) (q (q (w 0xc6e15b90be848f 0x1c741d18d47061d 0x1dfc4eb85130ce2 0x91a1f2c11f0e56) (w 0x3bea011c02300c2 0x10a638c870f0ca2 0x296c4e38bd102e5 0x18bc7a28b6b11ee)) (q (w 0x12bc3378bc91156 0x1cf439589350906 0x1c643878159048e 0x243408f8dc10746) (w 0x16044eb8715143a 0x225223bc9b90046 0x2a2c23b83bf169a 0x3704123893d07ca)))) (q (q (q (w 0x13b438c870f023e 0x16044eb8715143a 0x26e21f2c9b90046 0x17921cbc3e5072e) (w 0x45ac242834d1706 0xd4517843f061e 0x1c3c08f80090796 0x275c27687190e3a)) (q (w 0x149223bc73d0cde 0x67c2f2858b2356 0x1dfc229834d0712 0x1cac23b8d9507a6) (w 0x1c5408f8dc1048e 0x8c2c089d709ba 0xe5c33783e51372 0x384474143978e7a))) (q (q (w 0x16043ca82b91c12 0x1dfc621830e87cb 0x22545a68a8a88ef 0xe5c1df83e508ee) (w 0x1c5438e871909da 0x47c4eb8dc10e1e 0x1604123872b0a3a 0x91a1cbc9b90046)) (q (w 0x26e41cb881f23c6 0x7d446f43e58046 0x16043ca836d07ca 0xcda0fac0231372) (w 0xe041cb83e58e7a 0x22f20fac1f508ef 0x2c447994483872e 0x7d40808397117a)))))) (q (q (q (q (q (w 0x1a6c78f851883eb 0x28743be82730e2a 0x1cac3cc836918ce 0x478c24144af8b02) (w 0x1cf40fa866f048e 0x28748e9916e83eb 0x7d45698483918a 0x26e42c08023072e)) (q (w 0x12be25783368a33 0x28742f687511d9d 0x329a292c5810f32 0x37406b842704d6) (w 0x22ac1fc84d10156 0x1d4292800f11ee 0x26a4031819f11b6 0x40408c81211e66))) (q (q (w 0x91c39e8f45095e 0x160424185191372 0x26e40fa83970046 0x94491c41f588ee) (w 0x7d473d8022872f 0x1e54267857488ef 0xc2412144838ca2 0x1ad425e86371f82)) (q (w 0x1dec91c85750fe2 0xe5c58a864b0e56 0x12be3ca858106da 0x1c2c389844f1819) (w 0xe5c58a864b095e 0x14743ca858106da 0x7d401189b9048e 0xe5e1a68b8286db)))) (q (q (q (w 0x8c0fa83211179 0x226415886b08643 0x201c40783871026 0xa1c11e820d069a) (w 0x169402482e305d6 0x3fc418c83151eba 0x1cac09a91e3136a 0x87401182470c3a)) (q (w 0x126190847703ea 0x1874476906d11c1 0xdb419080490202 0x1260fa821d048e) (w 0x8f671384291129 0x12dc760830d0485 0x84c046842d0c6e 0x484007848307f2))) (q (q (w 0x19442c0823d0232 0x91c01181f50092 0x183c18740499372 0x2bba11ec77f03eb) (w 0x8c2c08c3d0fda 0x94a190c0491372 0x1d4434a86971ee2 0x28743be870b0ea6)) (q (w 0x1fb446f85f506d2 0x160419081190242 0x91c02489b90046 0x3c8df8a8a8643) (w 0x13b41e791fd047a 0x1c3c38a871d09de 0x1cac08f89d71b82 0x8c1f285810bea))))) (q (q (q (q (w 0x1244dc83210702 0x84c8c1423d848e 0x13bc276800f23fa 0x17d47138dc10e1e) (w 0xc8608f864523aa 0xc8432291e31179 0x12411e80231372 0xcac49a4023848e)) (q (w 0x8c477404992a6 0x24fc913893c847b 0x12411e832b13b6 0x2a044c240498046) (w 0x8c123c977123a 0x23ac913918a8643 0x2eec491436d91b6 0xf964a7894d121e))) (q (q (w 0xc844f1870b06da 0x386448d43218e56 0x147448a891916c6 0x463459789708853) (w 0x45b223bc2031502 0x2964241c22d00e6 0x482c15a81410272 0x25ec4c181db1376)) (q (w 0x458c496447788ee 0x248a214c42908ee 0x11de4a7890f1e2e 0xc84123878f0852) (w 0x1240ac8023000a 0x252c92383e48093 0x19a43c7872b06da 0x242a024c0490cd6)))) (q (q (q (w 0x24b446189231d2a 0xc862ca8e18848f 0x24644608b631595 0x3a14468436d8a3a) (w 0x23321b6c36d1502 0xdb44b989151d2a 0x124123804908ee 0x91e68282be8093)) (q (w 0x247448b923b1219 0xdb691087950046 0x8c4a189cd1279 0x1e5451a897e87cb) (w 0x10a491d88e88853 0x8c910836d07ca 0x17021b6c8bd0f2a 0x1c540e088830872))) (q (q (w 0x465479a85e30bda 0xf962c0872b22ca 0x25fc214d0111311 0xf94257c79108ef) (w 0x1d0a1f2c0230a3a 0x23543c88519a432 0x1cac1b6866907ca 0xdb602485810046)) (q (w 0x245c09781711219 0x4be3ca8023123a 0x12409787951dc5 0x8c23b412f86da) (w 0x12bc2c0872b0a32 0x124011812f0cd2 0xdb691d8668825f 0x48640b891bd127e)))))))) (q (q (q (q (q (q (w 0x4bc4c2897b0f22 0x4be02485810046 0x5c48de836d1269 0x254c4a687912432) (w 0x1242c08023025e 0x46f41b68920825f 0x24ac3c8921902e2 0x1242c0812f1262)) (q (w 0x461c11e40498046 0x2b3448a412f8092 0x23ac0978e9507ba 0x12348de412f91c2) (w 0xc7c8a492191712 0x1604024823d064a 0x10a44c24049825e 0x1e443ca895312fe))) (q (q (w 0x126011812f0092 0x278a097c1b102d1 0x1e3c02486470e6a 0x1804116436d847a) (w 0x129c15a8c3b10c6 0x10a60d988a287cb 0x309c0a081390905 0xad447089bb05ca)) (q (w 0x23b447488dd03b6 0x398a23bc36d11b6 0x28644a8848380f6 0xc9446d919f117a) (w 0x239c11e836d08ee 0x11de51c8f5686db 0x8f41b6921f23d1 0x123419588de891b)))) (q (q (q (w 0x47a21b6c36d047a 0x1e449019149183a 0x8f41b680490a3a 0x204c1a782fc8093) (w 0x8347b9880703c2 0x268c18a8141152e 0x359a0a0c2e5153e 0x194431c436d8756)) (q (w 0xeac303448d87ea 0x13ac29944af83b6 0x14ae3598c028a4b 0x3a2bac7070a65) (w 0x137429e45a19ab6 0x17be32686328b83 0x3dfa317c1090f61 0x93421c84c50d82))) (q (q (w 0x1cee00a82268cef 0x36aa3f6c1fb20a9 0x226c82b47f18ce2 0x1e6c47647f596ce) (w 0xcb446d87f511ce 0x16c42bc85e48feb 0x144c41a8510903f 0x226c7ba88d8906b)) (q (w 0x1a1241cc7f516ce 0x1fb466c483d8896 0x21f617281030212 0x225631a8b4f0c65) (w 0x2466380870d1511 0x62407c834102f9 0x9cc4d88036923b 0x1084007824f04f2))))) (q (q (q (q (w 0x14cc722869b0836 0x1dec3be87010e52 0xde07c8189123a 0x107c8b9913f001d) (w 0x1362490c4cf13fa 0x20c621d843d1062 0x20c42678de722e5 0xdba494c57b0ea2)) (q (w 0x1c343bd8f691242 0x5ec75185350e02 0x13c451e803702f2 0x179c0e387510876) (w 0x24862bd85e3099e 0x1f84495c4ed1251 0x17c46e3497792c2 0x25fc3bb89850756))) (q (q (w 0x3a8c77a87010e72 0x24840c4895309b2 0x25dc002896d147a 0x178c3a8843b087a) (w 0x24862bd85e7038a 0x136436e89e111c9 0x1c843bb843b087a 0x22c24a9c7510af6)) (q (w 0x1cdc49c896b183e 0x1c8426791732272 0x254e3a8857b12a6 0x1dc4ae83dd082d) (w 0x251c8d488c9115e 0x10ec21e84d91062 0x257a418c7210926 0x24a449b88af23f2)))) (q (q (q (w 0x133c8b991390e1e 0xd344a980051062 0x1d4449087210ef6 0x7040e385e3033e) (w 0x20c62bd85e7038a 0x14490c02311c5 0x24ae395892a9253 0x43ea4a9d1f912d5)) (q (w 0x106c20f8ea3100a 0x22c2402c9fd0a6a 0x45cc402893912a6 0x67c4188929099e) (w 0x5e41a685e3038a 0x71c0bd836f0312 0x1dec3bb82770bce 0x94a402c7510af6))) (q (q (w 0x14d439c9009053a 0x1b5c472843d1d46 0x62c40284d90dca 0x10f40bd8189031a) (w 0x71441889290876 0x1dec13b85e30bce 0x62e3a8857b0eee 0x24a40c58a3d11c9)) (q (w 0x6245b9418b9062 0x62c38087070aba 0x179c3a888311252 0xc241b7418b8af6) (w 0x45cc7b483410c2e 0x1c3420d841f0ef6 0xdc29b85350e02 0x1d4421d84f1147a)))))) (q (q (q (q (q (w 0x15ec2f385e3099e 0xdbe00288e4831b 0x28ca402c381031a 0x179c2e18e71031a) (w 0x4b40b2418d8af6 0x254e18188c31063 0x74c4a98a0911e9 0x1dec8b98617069a)) (q (w 0x1c04386841b083e 0x287c29b85350eb6 0x179c0cf81cf006e 0x28f42f184d1099e) (w 0x20140c6836f09e2 0x140c587510876 0x3420240378af6 0xd0448e817d0a6a))) (q (q (w 0x1dec3808e9c831b 0x41fc763418d831a 0x46d43be86dd0dae 0x3a8c7228127123a) (w 0x13c451e818d0e72 0x179c0e484d90316 0x15ec3a8843d0bc6 0x1447280370876)) (q (w 0x1ce46d185328daf 0x13c451e83ab031a 0x10f446388cb119e 0x140c585e30926) (w 0x179c3a88ef5006e 0x54a402c6d70af6 0x1ce47518e4501f2 0x10f42788a3d031a)))) (q (q (q (w 0x15ec2f3818b0ea2 0x252403b8cd291eb 0x201447a88b112ce 0x124c3a88ef509aa) (w 0x1b5c002857b0bc6 0x1ca434d46d7806e 0x1dec3be824f0d37 0x3a8c07c891d02fa)) (q (w 0x13c451e818d0e72 0x10f401b86d706de 0x15ec2f387510876 0xe643bd40378316) (w 0x1b5e7188930831b 0x724402c92b11c5 0x179c2f188f5123b 0x179a47ac0370af6))) (q (q (w 0xdc2bd85e3123a 0x15741b389b0923b 0x8c2768e27124e 0x255a493c57b0ea2) (w 0x249c47d88c91dc2 0x24743a88a150ef6 0xdc47a857b0316 0x3804453855c924f)) (q (w 0x238c39584ed1c4e 0x1d4448e892705f2 0x26c2453c0370af6 0x13b4713855d0682) (w 0xe1248ec57b0ea2 0x24dc32d8911056a 0x1b741cc917312be 0x179c0cf85e30e86))))) (q (q (q (q (w 0xe163bd834d0eee 0x5d42d4813f030d 0x25841c2870f0aba 0x1dec48e88fb12ae) (w 0x1d4447a88a70fc2 0x62c2bd85e7033e 0x13444024175806e 0x15ec2f18175006e)) (q (w 0x5a46918416806f 0x61e49088e482eb 0x62e0d681a31149 0x62c47b81a11155) (w 0x6861b5877c8317 0xfbc29943858d26 0x196e1cc877c8b53 0x1df4605836b16e1))) (q (q (w 0x130c1e0869508ca 0x16cc915436b8f32 0x1b7634a877c8d27 0x1f8623e8457087d) (w 0x1bb2402c3ab1a59 0x16cc2d448a7890e 0xf5c3508bd48b53 0x24762da85e891eb)) (q (w 0x243a490cf951145 0xdaa493cb45150a 0x1374281436b8b06 0x24c62d98db69257) (w 0x1ce429987190c79 0x25de38c853292a7 0x3d724c4c14d001d 0xadc368498f8d46)))) (q (q (q (w 0x95449649af8d46 0x2efc4dd890b125e 0x47dc29a812721da 0x15ec0e587990bd6) (w 0x16cc876492d8b06 0x41fc4a9492d925a 0x17ac29a8481024e 0x24b487685b307f6)) (q (w 0x23a2496c1cb0f32 0x309c22b84531816 0xbf40e988db087e 0x39b48e0834d05ca) (w 0x179c2d78f9b0f32 0x46724d8c7990396 0x338c3c486a704c2 0xadc612878d045a))) (q (q (w 0x1e4600892f04fa 0x22a42208bd90992 0x26c44858923087e 0x179c736858b0b5e) (w 0x1e640e5892d1f36 0x3e6c21f84cb1153 0x72c2f385af1cda 0x16cc21f490b8f32)) (w 0x1e640e585eb1247 0x496c57b0b06 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,712789),(3,88521356869648),(17,139102516093015),(22,125355601207437),(25,604184865318429938479321612437),(27,1153060607929073883),(36,9335079439123485098071),(48,1139537711398125655),(50,8523332621290513662121),(52,218258896773124),(62,5192923329948073348983536458399903),(64,5050929130352703849243490825650342),(65,435807790236709231395010084996),(71,5903647236803349586053),(72,761188611106349190),(75,110511187443849),(81,7379454324941129851014),(82,8412530502476195242009),(86,9445746396615620960409),(88,53199193144132843315757192),(89,9335088446317437706327),(91,8560226109437798326437),(96,549707643026093256057979797638),(98,508966138433347621),(104,106113677393950),(111,4868293345967529398097962876371080),(115,9003096601389706879145),(117,1270064574955216919),(126,14161494171),(127,40546241087151246373718810008516706468),(137,3099161102320341663748),(138,68725181653069),(149,97926681115946059326627910),(151,436884899660742664),(153,463922444504342535),(158,3557154857),(160,30831335034324838550716456),(171,47832111587335),(182,279804675233958490004753891332),(184,77380587534781988608737473),(186,4990022472863264430258459691393032),(195,139102583201876),(197,864777999537676313),(198,77380587633871626241056929),(199,62870636590030026458628232),(204,68727060881502),(206,67103020796430335752716433),(208,9445872506202152771757),(212,86871083065377),(220,106113677860894),(243,88255274414892394825711620),(250,604186376475573839181181763732),(254,8191286701821508395143),(258,12953395252),(263,508963388580765721),(274,53332153114649),(280,1121523314164293729),(282,131406270963909),(286,139104865656919),(290,122105677245192745599516722),(291,33852062992223840661471248),(293,220455974060076),(298,62129319518230),(307,604186074354943536044875063464),(308,8855301950424768430248),(310,633897844408075202315341512864),(311,56630687506454),(322,3355828239),(326,19647295310230786880356356),(328,76473561133181838197891236),(331,12886466718),(337,9003051565391755419781),(342,8449568166842304110745),(348,1139543211977121952),(352,247607655115492799819785846790),(353,106115355779241),(356,139100905013300),(359,47834460635158),(360,102266461036689),(362,56630687899670),(364,8560329695528098078856),(372,29139474219027),(375,1819489987679658030),(397,508929300297359377),(400,508963389251969097),(418,8264952076524132671509),(419,74357940935341041152909458),(420,563017031214342189),(432,4575067281746565644332),(433,53881573187643),(437,626466879183533538225990041768),(438,4612194980717128228937),(439,1753173),(440,138551351550132),(441,138551351550127),(442,8302025743298779676831),(443,106115691282591),(445,67102467322050530428240014),(446,66800826099900788803485832),(447,1035950524204638342),(450,9445872508950931841197),(459,12684894273),(462,33853944789827131569438764),(471,4169419077551936315397),(473,981899631423725713),(475,33853944789827131569438781),(476,8388993063),(498,34155881083305463906639880),(501,76473118411316922678583449),(517,9335097462319832473769),(518,1842001386330562566),(532,79171347292193),(536,1139527817539190980),(538,9335137994716412026945),(539,224306412503116),(551,74357830281905344559308966),(560,1121513419298078868),(561,131957302001805),(569,1463717709329129476),(571,62129185734692),(572,4058707082415199346758),(573,62128246087753),(577,391853302507372569),(582,74357461319993474833260710),(599,3726683702386955296809),(619,8855446076609772716231),(628,14351972260597132320786),(649,120960574849172),(652,5192923331459341358028704313942216),(653,9445872506202152935572),(657,454903699236659205),(658,1108007568553976006),(659,9003056068993060839629),(661,74357830281905344760897734),(663,122608969900183),(666,122060220711062),(669,1013428127551529110),(674,11342651444),(675,3542193743102302847003),(685,3542193746401240399948),(697,2662693),(698,1108020213407473862),(712,436899197338517535),(717,436893149621911583),(720,8560226109437932355718),(723,79169199546393),(724,9076811512392852299977),(736,9076798001593164415059),(759,75264709141078651300290758),(761,213861857525859),(766,4501496501875354517541),(774,344407132535435477895108587945753616744616),(778,1062977070777794724),(781,3355828265),(790,1108003719926767639),(791,14646953499050939400198),(792,954878033323925636),(795,1071984270166769830),(797,1026937826452086931),(813,9445872506202152771745),(822,1044949476249731207),(827,72846340956972236735357093),(830,119687825511375798970826793),(836,13429788191944442880044),(841,9445746396616157946057),(845,9335156015163040694444),(875,1116991671687700505),(878,9445872502353862172860),(879,5192923325111779774725656975679637),(900,1153060608666992819),(925,216195324652363781),(927,68725651431484),(933,68726054076475),(941,98966247743509),(947,68726725247036),(948,563000534513369133),(958,1153060608667254972),(960,382838957232504857),(965,59847953106111429574983815),(977,8892371093253319286929),(981,213856219611140),(982,1751914000486121476),(983,216055242866692),(984,218254266122244),(985,563000536661000252),(986,213858904293420),(987,3285263),(988,222652312633348),(989,3318039),(990,224851335888900),(991,959366236768223379),(993,18777313057047181392524342728432074756),(994,76473450488747290592059524),(995,33853944789827131770781740),(996,37782953708079925550268453),(999,88520953937936),(1000,3099323249499515797510),(1001,3252501),(1002,67076719501344),(1003,77380144848953015792959657),(1004,65894131933376791251583111),(1006,3252503),(1008,130306759336135),(1009,3350807),(1010,47834460635161),(1011,16711360552),(1013,8188207151),(1014,2140020493476518051844),(1015,3350811),(1016,1067421839351357493),(1018,9482761497892272996417),(1019,72845197060661489580671112),(1020,3318049),(1021,3350817),(1023,3219749),(1024,3252517),(1026,486445391383535689),(1028,3252519),(1029,3285287),(1031,3350823),(1032,213861052039244),(1033,216057927548972),(1034,217707194990636),(1035,216060075294796),(1036,222105241501740),(1037,224854020571180),(1039,8302021238599640678559),(1040,18610672678221916912980718385530798089),(1041,3285297),(1043,3350833),(1047,218258896633860),(1048,17594266624020),(1050,4949482416688356699595119812477081),(1051,3252549),(1052,9482761497892609007681),(1053,3318085),(1054,13429734148748914237484),(1056,3252551),(1057,3285319),(1058,3318087),(1060,220458121805900),(1061,222657145061452),(1062,217709342736460),(1063,14942268070955837972498),(1064,14647120165776485146642),(1065,14757823148216879308818),(1067,9445818460806795624557),(1068,3318097),(1069,218259904036963),(1070,15052948535398095282194),(1071,224307217989731),(1072,216060880781411),(1073,508966136890007593),(1076,3763586205431351590988),(1077,3318109),(1078,9003096605238333579460),(1082,3318111),(1083,539804728798110070748749037703),(1085,10219933115482406223945),(1086,119988027657779468155691029),(1087,3285359),(1088,486444288650321940),(1089,76472970819349935096955080),(1091,8892371098750474723463),(1094,959377234770149510),(1097,616567892562502540363203944596),(1098,74357719601440902301991080),(1101,138542827675701),(1102,18135842856281024290144260),(1103,8892362091552025682056),(1107,77380144848943670346965168),(1108,5132006767728693409591856546914448),(1116,1080943079768596521),(1146,41211057936376537495746527605822447687),(1157,5132006769240404117964699324448921),(1164,76171440408285519812329668),(1166,77379554481079565960872095),(1168,86871082541081),(1169,1013432526336352460),(1170,1121512861085368344),(1171,7379454317793766481929),(1172,16979533911),(1173,116004651442196),(1174,76472860120872193707483289),(1176,9445746393866841956512),(1193,8781690632659889864870),(1211,1108010317802823878),(1220,968358042658816132),(1222,134702322122872),(1223,7584145430),(1224,463924093772251215),(1225,1024094),(1226,51682885672982),(1227,563009333223923780),(1228,770131),(1229,46733271146521),(1230,463922444504735766),(1231,382835107532316694),(1232,8389402655),(1233,712723),(1234,131401304367238),(1235,1071984270166614182),(1236,47830903496724),(1237,8188207207),(1238,141304224686144),(1239,508963388110741521),(1241,1007638),(1242,770070),(1243,123710025072799),(1245,434198),(1246,5838905375),(1247,418877101442629640),(1248,17593863831559),(1249,8389361724),(1250,73751411787513494880026761),(1251,87421443301508),(1252,9002970490153102114949),(1253,959382182841196677),(1255,8744711522236567945300),(1256,9445872512251077689564),(1257,9297884160865784561694),(1259,990909030104211609),(1260,9150310206077084893214),(1262,192970331111500),(1263,77380144857960215047700649),(1264,1139547611097530583),(1265,1153058410315186389),(1266,30829748429675369062522886),(1267,454910297179234340),(1268,73753182891143743537709225),(1269,74357498236005668642955430),(1270,1040449725517078678),(1271,8389509214),(1272,9076811512392851906713),(1273,1044962113653235737),(1274,68723839295520),(1275,62129319952425),(1276,9003024534998502449353),(1277,1024110),(1278,1013428127148531847),(1279,10268639272),(1281,25993786824731230134648836),(1282,12953264168),(1283,10268180520),(1284,3557064724),(1285,3556843525),(1286,990909029768831124),(1287,9445818456959310438560),(1288,901171),(1289,9445872508951536042172),(1290,139104663273524),(1291,3320765255823988736044),(1292,508960088569225241),(1293,76171329655755785862004884),(1294,9335178524913699397813),(1295,9445872513898734166197),(1296,1108020212937572502),(1297,1139531666433941652),(1298,454903698095767557),(1299,25692551701197325070286852),(1300,7584145502),(1301,1044947826982305928),(1302,9445872508950931939516),(1303,74357498236005667501834374),(1304,332154806985943009991273135773550443397288),(1307,1013428126947205270),(1309,770099),(1310,1139534415481462938),(1311,9445872500154973159629),(1312,46733808001044),(1313,131407076188334),(1314,72846562326919316090921136),(1315,77380144857964063808397509),(1316,9002993009801110864020),(1317,328785314934104086),(1318,9445746390018014355616),(1319,1121523316176986206),(1321,118207768879236),(1322,1040445326731427912),(1323,117110136283270),(1324,4026966036),(1326,74357940935342691024781490),(1327,959350843269759108),(1328,117108257235078),(1329,7416307274094698725521),(1330,8389492796),(1331,138555311251631),(1332,68725651284021),(1333,554661822473859659052858130574),(1334,8560320698775009566884),(1335,117112150016204),(1336,74357940935341590908985522),(1337,41211017371556119126371890979502628881),(1338,83023128215684),(1339,138555311210671),(1340,201766424133708),(1341,33854018585810625662386222),(1343,770086),(1345,53330676416543),(1346,900803498021822473),(1347,2292135137996457148764911801876486),(1348,623995533130310267332200071364),(1349,139100905971886),(1350,9335137992516583399625),(1351,68727060865116),(1352,132506252427473),(1353,623994323909329235074650570885),(1354,4026966052),(1356,76473561146694288360972489),(1357,76473118411324069772697733),(1358,7382818854),(1359,434214),(1360,59380406575172),(1361,486444291267928132),(1362,138555311235258),(1363,463926290513526825),(1364,436899746289295377),(1365,8389492828),(1366,54431530385428),(1367,76473634987712128990462130),(1368,887268506998317097),(1369,8412616123095850721344),(1370,508960090381426720),(1371,633901471333153050184327495884),(1372,62126769381408),(1373,11879637126),(1374,562985691106377760),(1375,436895898602676292),(1376,508960089106333704),(1377,4169401049959085973529),(1378,1153058410180968679),(1379,563000534983155732),(1380,360328107062009881),(1382,53332152991769),(1383,563017031214440493),(1384,508960090515644448),(1386,76168156365348616037376025),(1387,508960090515308561),(1388,130300517498972),(1389,454914145604223049),(1390,16712114228),(1391,9187541525778134745284),(1392,1368117),(1393,4612122914324849532953),(1394,2140029502323630850052),(1395,37783101318059662709833774),(1396,74357940935341591244529842),(1397,454914145604149268),(1398,563003284902903825),(1400,328785314934104084),(1402,454910296508121096),(1403,138555311210669),(1404,563017031214735452),(1405,328801260268757017),(1407,436871705521209361),(1408,117658348167263),(1409,76473745654667421699965096),(1410,122105234316143551899140102),(1411,896256462584881177),(1412,201764276387884),(1413,563017029805252677),(1414,277332120254906584634660798468),(1415,1819489987478298665),(1417,81919790981188),(1418,1040433780048076967),(1419,508960089106333764),(1420,46732801245209),(1421,1026930671908069381),(1422,563009333223923732),(1423,68726725247027),(1424,67627213692996),(1425,954875284611965093),(1426,88512363921416),(1427,125352715100269),(1428,454910296977907782),(1429,851279296895164548),(1430,382835108740366361),(1432,56631627399209),(1433,8191322753158515671172),(1434,382835107532316680),(1435,8855337914892839886880),(1436,382835107532365849),(1437,130300517253180),(1439,105559626096665),(1440,279801652587471652243129090089),(1441,436895896656142361),(1442,756683907134595081),(1444,2550390809),(1445,238708374114467845),(1448,108312969494662),(1449,3557081110),(1450,8560320698775009263749),(1451,1098995421160382485),(1452,139103053717710),(1453,4169464113549619372064),(1454,47833453846550),(1455,53332152991766),(1456,1031445275242299525),(1457,963862685744357416),(1458,131945757810729),(1459,16711360564),(1460,16712114300),(1462,604186074354943536044875022504),(1463,9187519004480523280552),(1466,33854018585804027250196524),(1467,116556621946973),(1468,1108007568553975958),(1469,623996137740767002339090776239),(1470,73753035317191154129739940),(1471,8560226109437798293637),(1472,1098996520874180756),(1475,633901773896676373164203933900),(1476,77380587588826834210037908),(1477,328789163828887577),(1480,72845455265533977341075592),(1481,67077793439838),(1482,1121523316177813670),(1483,9076811512392852299974),(1484,1108009218089869510),(1485,1108003719121903763),(1486,563009333827960868),(1487,68726255394893),(1488,900799093062967305),(1489,9445818456959310102673),(1490,131957435981998),(1491,4095641104608263618604),(1492,1013429776953229457),(1493,60480052314153),(1494,62129319755817),(1495,8389320735),(1496,62129320009798),(1497,62129655570480),(1498,67627549253702),(1499,9445746396615486808224),(1500,9445872500153832251552),(1502,9445746393866908729503),(1503,9445818456958974943392),(1504,68727060865084),(1505,9076870067985173766183),(1506,563012082606833700),(1507,508946894630821896),(1508,508946894631018513),(1509,71938096822548198350643345),(1510,109408319979558),(1511,9445872513900143747260),(1512,9076843046387410083975),(1513,959382182505652377),(1515,968391031027835033),(1516,9445872500153832145056),(1517,77380144857962415681773744),(1518,130303671771268),(1519,1013430327111630998),(1520,8892371100950437871782),(1522,463918595878494230),(1523,62871559003799854343397511),(1524,8560329696077853819015),(1525,56631627399206),(1527,9335151509363249086587),(1528,76473561092628545058742366),(1529,247613700556333164107648778244),(1530,8855391997672062066729),(1531,8892371098750474584199),(1532,8855337954475728314409),(1533,8855337958878606925848),(1534,9445872500154369015956),(1535,1153045214429700129),(1536,139101174472878),(1538,9076838540037124833374),(1539,8855301925678172479529),(1540,9261364533069014925476),(1541,77380587570812985120686244),(1543,9298185943824139460677),(1544,1153058409375523029),(1546,8892344063958369771656),(1547,1567320846489067599),(1548,9445872497405590012092),(1552,98964435640381),(1553,9445818456959444811983),(1554,508966136420106257),(1555,454896551270432809),(1557,4612194980714644938793),(1558,633901773675301931280441508016),(1559,138004213055654),(1560,1466390),(1561,4169401060404647960601),(1562,14315051745353585434628),(1563,1040455223410860239),(1564,3136320334185749331972),(1565,508960089106317320),(1567,508963388110798895),(1568,508960089911697440),(1570,9076766467046702309459),(1571,382843355748802580),(1572,106115355779217),(1573,62126769430560),(1574,218254736023556),(1575,22542136057863),(1576,62129320009769),(1577,9335137998565105508516),(1578,3355697177),(1579,794715),(1580,1837530776884428881),(1581,508967237811044429),(1582,1130538760830238870),(1583,35737282355232),(1584,2361457992901419450412),(1585,968387732626989206),(1586,60480052568105),(1588,6308487193),(1589,3468393252709913182252),(1591,563009333827764284),(1592,68725651243067),(1593,8412584580857035210768),(1594,25993749931243082380001284),(1595,27490005491733),(1596,6912786473),(1597,73751411787505789170819093),(1598,37480722248671019093557292),(1599,490942942623146004),(1600,901179),(1601,27808430148951558582222852),(1602,1842018978986401800),(1603,2056286),(1604,217709812637772),(1605,15435374631),(1606,8892375589155761168519),(1607,8187682863),(1608,436895898267099168),(1610,204819),(1611,53332421550112),(1612,382846105198592005),(1613,1080994217999442092),(1614,50583642480708),(1615,968361341193601156),(1616,118208171532420),(1617,25389360857959905070563332),(1620,200664764760108),(1621,4575211414528975290444),(1622,4575220423377497473100),(1623,1826938),(1624,1130538760830337174),(1625,959366236432646278),(1626,9076798001593969721415),(1627,7382769695),(1628,7674777890300112208007),(1629,1139527817807634633),(1630,990909030104211589),(1631,1004420928229703839),(1632,122609976574111),(1633,6308634671),(1634,1007654),(1635,53330676416537),(1636,118210990497894),(1637,118210855485512),(1638,9445746396616359248032),(1639,1841994790200295428),(1640,37783101282032515427893269),(1642,3726625152843020312601),(1643,56631425687559),(1645,118207567093831),(1646,62129655570512),(1647,56631627382820),(1648,27490341085209),(1649,770107),(1650,9445818463005818880122),(1651,454917444675936324),(1652,77378373745322217581052063),(1653,33853465129440271045066768),(1654,3288719382),(1655,37480832969667857997201452),(1656,463926291318824992),(1657,134702322122836),(1658,68725651152941),(1659,8389255239),(1660,401455),(1661,68726255427661),(1662,68725651284027),(1663,1769964133593341970),(1664,1071983720276877513),(1665,1040453574143418569),(1667,33852284393686771224117264),(1668,42540184495352216030265569345459986601),(1669,382828510462550021),(1670,56630687899673),(1671,981902929958609095),(1672,483366),(1673,25390246441303524251942918),(1674,59380540940324),(1675,56631627014151),(1676,9003002018100078477460),(1678,30528771529027799841030148),(1680,463924644199129120),(1682,56627600588808),(1683,22542538678277),(1684,17594266624008),(1685,1639378441399312433),(1686,59380540940356),(1687,475422778704764485921533329460),(1688,55531578957860),(1689,6912548886),(1690,8188076111),(1691,53332488224799),(1692,77380144655278989489987729),(1693,1040449725718405270),(1695,116004651442244),(1696,1826941),(1697,9261387048868261929054),(1698,122060219670551),(1700,55531042119757),(1701,3394583761165180215321),(1702,8560329699926614810760),(1703,1085487370991157449),(1704,132505782591689),(1705,73752887671172173986431108),(1706,55528894308372),(1707,138553499295951),(1708,9445872508951535780027),(1709,1044949476249747589),(1710,74357129229057800495366290),(1711,70126220933327874010955926),(1713,222657614962764),(1714,222659292700748),(1716,7933059317931674083358),(1717,1826854),(1718,963857187447447575),(1719,2064478),(1720,56627600547865),(1721,131945757745184),(1722,968391031363379333),(1723,1040453574143320214),(1724,70126110207819738898301060),(1725,70126110207823587592184006),(1726,35736879628305),(1727,9002970490152766840979),(1728,56628070391844),(1730,7674750867053080666247),(1731,8389533799),(1732,1040453574142902404),(1733,131957436063918),(1734,15053002578593220976646),(1735,436892599463739424),(1736,549493036985049138),(1737,1108007568553951303),(1739,12027664488512367419431),(1740,277331515718200808123054522372),(1741,6912622639),(1742,56628204453895),(1743,255033179362054345897000714244),(1744,56631426162767),(1746,7674638256168252850309),(1747,88255311515560969450618884),(1748,454914145603756037),(1749,563017030878896181),(1750,1013431426489106636),(1751,123709890928846),(1752,33853944789819433645621292),(1753,436900845800595473),(1756,9445746389468392456351),(1757,563012083211083824),(1758,905307647540011140),(1759,76473782561672966145056988),(1761,9445872513900143747292),(1762,42540427933790804778730351012907417797),(1763,130298906689604),(1764,609136020496080754009288392838),(1765,968384431474663519),(1766,1783487578738401321),(1768,73753367372096930460377261),(1769,9187550532977523703905),(1770,9003096605238333579428),(1771,1121526065091354820),(1772,1108003720128938134),(1773,1121527164602982497),(1774,62128715882575),(1775,37480832969667857997201445),(1777,8560329699926614810820),(1778,1098999269787607236),(1779,1031445275242807497),(1780,508946894630887441),(1781,9445872506202488479932),(1782,77380144848956865694474416),(1783,563000535318634528),(1784,8302025743298712903873),(1785,9445818456959444656288),(1786,52232909922324),(1787,47834259308569),(1788,75566940623003906559590578),(1789,9224493560170953719986),(1790,68726054076466),(1791,9187491980684071280800),(1792,1098999269653364869),(1793,1121517267790217349),(1794,436884899660742676),(1796,9445818456959444811977),(1797,67103500524395383366008980),(1798,12684107808),(1799,76473450434700800018350225),(1800,9076883578784056991945),(1801,68009715161149554038136982),(1802,8302025743298712903840),(1803,8781695141208057897161),(1804,508963389050642505),(1805,1040449725517054102),(1806,1067452079008948356),(1808,1031441426750709908),(1809,8560329699926145007752),(1810,626470506219336877185846263984),(1811,1139534415078768788),(1812,9445746397715132317841),(1813,1108003719927685270),(1814,1121518367436087446),(1815,9335174015816044224660),(1816,3557023769),(1817,1153058410180960457),(1818,9335174021313602404500),(1819,1098995421161300116),(1820,77379997225459182223335584),(1821,9187518998432538239112),(1822,67076786634805),(1823,1153058410181042407),(1824,140754200355045),(1825,1013427027905642644),(1826,1108007568553951367),(1827,1080994217999245484),(1828,999917328669024391),(1829,999917328669073543),(1830,1121518367436087431),(1831,609139043437913678975786860679),(1832,74357461301979076927676551),(1833,9187577559523157352663),(1834,75264192600716641195188359),(1835,9335137996365948010660),(1836,1108003719927357575),(1837,1153058409308299399),(1839,77380587629359780612186260),(1840,9335137999112780685444),(1842,8389402711),(1843,1139528917520589001),(1844,1098998719897100436),(1845,8560329692229227577479),(1846,1153045214430617760),(1847,138003609215111),(1849,35738154688537),(1850,1031445275242733716),(1851,8449599694788474871961),(1852,1031441426146295955),(1854,77380587539285588571758798),(1855,1153060607123661005),(1856,9445746397715199697049),(1858,5838905369),(1860,1135039063399170237),(1861,508967236401635369),(1862,1040449724912705683),(1863,9187519006129790722216),(1864,8560320691627848442054),(1865,8892362086054467592393),(1866,463918595274252313),(1868,64987400661665223802036359),(1871,990910129817165977),(1872,1031445275377049801),(1873,1108007568822427798),(1874,9335137994715606622356),(1875,70126147096801536703266948),(1876,8892375602350102446216),(1877,1031441426146336915),(1878,130299711848496),(1879,55529364168745),(1880,9335137994716412084412),(1881,1008928926910234782),(1883,1008928925903593630),(1884,9335178535360133562461),(1885,68723839246368),(1886,71637415128354257066598598),(1887,292763115857379348),(1888,131957436039345),(1889,72241878047169870420320452),(1890,125359158239381),(1892,711647912471830561),(1893,1842018980395655174),(1894,563003285440069692),(1895,123709689569481),(1897,12483715221),(1898,77380144848943670346776751),(1899,215419098215602639894023913476),(1900,490934695480574020),(1901,1783494178157273166),(1906,86867928686625),(1907,184665178586120209),(1908,53332153090070),(1909,1031442526463664276),(1910,139102919499972),(1911,490936345016475718),(1912,27204004159657838140555282),(1913,563003285574426644),(1914,9335178533710396661980),(1915,9076798001593970114583),(1916,4990064567963310287404148496597126),(1918,73753035317191154398240964),(1920,5132053817309163456362007722770601),(1921,4612194984565687418948),(1924,4575301489820795904048),(1925,77380144848956866029813934),(1926,9335137996365679403184),(1927,9445818456959444263057),(1928,1139534415213011092),(1929,1121517267924459668),(1930,1837521980522930254),(1931,6912647209),(1932,454892702778163205),(1933,77380587593332631719485585),(1934,56628204609558),(1935,1153060606586691772),(1936,391853302507315220),(1937,995412079304810661),(1938,463918595274121235),(1939,2271751207637107473949635981131780),(1940,4094124070),(1941,6912614447),(1947,508962289807368260),(1948,508962288800735305),(1949,2535548814156867580247910194921476),(1950,27203967239142594794635270),(1951,563017029335531597),(1952,1918569481602930360324),(1953,1842018978516606982),(1954,712735),(1955,9076843046387410321519),(1956,53332421533776),(1957,62127776063527),(1958,563017030409134125),(1959,307043285955912527111399260236),(1960,563017029805154349),(1961,10256777042040268718098),(1962,122060220211335),(1964,1040455223679312073),(1966,901142),(1968,382851053470777349),(1969,3505273228957730586668),(1970,382838957635182617),(1971,123709689569425),(1973,292751019887214600),(1974,53332622811168),(1975,9482747966750479745108),(1977,30829305680793252013326340),(1980,8412679160296561352741),(1981,27203967239144242988359686),(1983,8892402627796626940069),(1984,30225285519868054475153412),(1985,30224768984008543076139012),(1986,1013432526336262303),(1987,508967237542551600),(1988,7382769751),(1989,77380587593335931865243849),(1992,6912647215),(1993,454892702778335252),(1994,86863633391633),(1995,116551789518869),(1996,954796109908557849),(1998,67103316016415098771914884),(1999,247606143699950350403966746630),(2000,7449518127),(2001,67077793480751),(2002,67077793480783),(2004,68723436593188),(2005,105565801316527),(2006,27203967239144241109311494),(2007,8560329705974398263431),(2008,1918569482702643314692),(2009,83568588398613),(2010,13503521126143398363185),(2012,563017031214440508),(2013,990909029500002437),(2014,8117526773515532419205),(2015,609138438938087850119192182918),(2017,454892702644117512),(2018,9076870068535266394247),(2020,61029808365618),(2021,508963389251854384),(2022,68727060570165),(2023,37783433332423693793853471),(2024,436899746758729745),(2025,382835107062530056),(2027,56628070391816),(2028,1071984270166507591),(2029,216195324652494865),(2030,954875284611965077),(2031,5132053817309384835312979542450201),(2033,14647264289761727758386),(2034,9999712309),(2035,6308945939),(2037,108312298430598),(2038,35737349382169),(2039,11878801468),(2040,5839044633),(2041,1139534415213011140),(2042,1139534415213011077),(2043,252558206272996199300352745478),(2044,3394583752918373408805),(2045,6912925737),(2046,328789163828871193),(2047,55531914371117),(2048,1842007985816510510),(2049,240188478282967622498522669102),(2050,56631157776457),(2051,68726725238869),(2053,19647000139804861551255560),(2054,486445391383273513),(2057,495452590168531017),(2058,34156176249234388490338350),(2059,454910297112125460),(2060,255033179472752825838554259477),(2061,2140029502324100751364),(2062,17593863929875),(2063,27204004159657834113449988),(2064,222852783928994738480156295172),(2065,110621214004751793209745468),(2066,14647174208971610841094),(2067,33852284353152725176074256),(2068,67077122302031),(2070,3726625148993857298457),(2071,68725584339012),(2072,563005484866117705),(2073,56630956449865),(2075,382819713698390024),(2076,37936372719621),(2077,454917444138770437),(2078,76473450434700800018735264),(2079,12953264180),(2080,436891499951816712),(2081,3726683708984293662752),(2082,1787946645930016772),(2083,1139547610426384585),(2084,68727060930641),(2085,563017030879060045),(2086,62128782958640),(2087,360328106927792153),(2088,8302034753246343725201),(2089,1787951594671849476),(2091,62126769537065),(2092,68726725271643),(2093,15053106176229332729888),(2094,68726724976693),(2095,309517654139239919536151314476),(2096,3099161103420054618116),(2097,62126769537069),(2098,68727060570157),(2099,62129789599789),(2100,563003284097769497),(2101,4575224926977527496780),(2103,68726725025851),(2104,52232104517700),(2105,62129789788230),(2107,8892371098750475092164),(2108,7584145467),(2109,990909025943101573),(2110,1040453574143418518),(2111,1368086),(2112,67627347927078),(2114,33551012273072582468943916),(2115,4575080794195117850668),(2117,6912925703),(2118,292766964685094953),(2119,414377899861377029),(2120,508950742452011053),(2121,508960090515800137),(2122,53330676359185),(2123,8191250673024489439367),(2124,14647097629632178044934),(2125,1157557610485874752),(2126,222104771739692),(2127,1031444175261343941),(2128,67074571862063),(2129,1044962120431878238),(2130,12952436760),(2131,62126769250321),(2132,2619671858843062804484),(2133,46732801286149),(2134,62129655259183),(2136,123616465476733266517180420),(2137,52232909922372),(2138,2515268884362967553689804870402126),(2139,441403896880578610),(2140,68725315878991),(2141,8187666471),(2142,8892407130296810021038),(2144,184661330094096391),(2145,26391030702085),(2146,10773348932546904498180),(2147,52232641372210),(2148,279805279438555332391464910852),(2149,418877101442646084),(2151,41875631369449486008200261808541991044),(2153,4575080794195117875246),(2154,1139534415615606988),(2155,1013398437112299536),(2156,224306680922183),(2157,490917101146767368),(2158,37480242588286357860892692),(2160,7584071727),(2161,1157564208629153856),(2162,1085493418036633764),(2163,1008928926910283980),(2164,609139345669368582630597296297),(2165,1139534415615705294),(2166,139103322218702),(2167,8389320783),(2168,328776518169952263),(2169,70126184003803232857030790),(2170,1044962114592628775),(2171,3136216737647807332357),(2172,68723839246356),(2173,1112516666678870180),(2174,11207589910),(2175,4169464109700120789036),(2176,37782363340203724858834988),(2177,3726688205987186515988),(2178,158883322904620),(2179,158473856150211718618959511568),(2180,508960090381033489),(2181,9445818456959310471328),(2182,16711491608),(2183,1139541013222342862),(2184,722987208486467894123423760388),(2186,4575080794195117850661),(2187,141304224751712),(2189,307043285439372167850207330377),(2191,16711688216),(2192,609138438975003871652071751702),(2193,72241841050086833722220694),(2194,16710631448),(2195,139101174472756),(2196,436866207963070484),(2197,4169401049958951755801),(2198,436871705521192977),(2199,463922444504473622),(2200,51682885648409),(2201,454910295165706265),(2202,16711688244),(2203,9187523510829667180641),(2204,1153058410315161801),(2206,454910295165779973),(2207,8560320698774204096645),(2208,74357498236005667501695111),(2209,77380587593330981982445756),(2210,4295295000),(2211,74357793388417197140197542),(2213,88255274563517779733061636),(2214,77380587593330981445533873),(2215,77380587593332631719747760),(2216,1085498917339480236),(2217,1040451374381867207),(2219,77380144848956864553672879),(2220,15435472937),(2221,76473745681695617137934504),(2222,810742502202318983),(2223,76473745654667421163258044),(2224,9445854497302812434661),(2226,633901773527669425848631042248),(2227,9445746396615621025951),(2228,4169419059958408142889),(2232,4990064567963310287404148496597125),(2233,633901773896676373164203933905),(2234,42041541452770861791971978035911262340),(2235,42041541452770861791971978035911262355),(2236,4169459609948582846505),(2237,1819516376227160096),(2238,1139534415615631505),(2239,270245118056177705),(2240,328789163828887559),(2242,9187564039927510933664),(2243,16711589912),(2248,328780366661976081),(2249,328798508603834385),(2252,508967235126427693),(2253,238718270792957957),(2255,83569393803297),(2256,9187519006128850985095),(2257,292756517445353489),(2258,217706725228588),(2259,62129789788198),(2260,1139547611298930919),(2264,1040442028197036164),(2265,210469453973824877519932899334),(2266,1153060608063275196),(2267,1237045),(2268,1736791),(2269,7895963121616769318944),(2271,9076838540037728886919),(2273,633901773675297423283573186764),(2275,463918593932075033),(2277,990909029164556421),(2278,8560320698775479427205),(2279,14905261979071758606377),(2280,1040457422299799716),(2282,8560329707623531487365),(2283,139103322218580),(2284,1026935627428962436),(2286,34154552719551230071848964),(2288,32989308690452),(2289,127558851682329),(2290,12080308249),(2291,35737685041172),(2292,12080840791),(2293,77380587521267340966174880),(2295,127558851764311),(2298,86871619854359),(2299,119860794851527),(2301,76473450434700800018342033),(2302,1031444175731146949),(2304,6510272537),(2306,16711491648),(2307,7674732831760427630725),(2308,6107619350),(2310,14631419981),(2311,756683909819277361),(2312,1080956279209861169),(2313,14942191485018731257860),(2314,864777996249784384),(2317,9445854497302812434633),(2318,9445872508951536099516),(2319,16711589952),(2323,463926292795433001),(2325,9445746397716005118153),(2326,810731505945059460),(2327,9445746397716005101769),(2330,77380587629359780612186300),(2331,5192923331761572848961158962184385),(2334,77380587629366377950486741),(2335,71939277558301698171330695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24b4485917d1151 0x16cc71448a99216 0xc7618e88a89217 0x2742454cbdf087d) (w 0x16bc01b492d8e02 0x15d63808574925f 0x47aa18ec3270639 0x72c18e8931125e)) (q (w 0x24bc21f431d8f32 0x14cc2da81529363 0x5924dcc73913da 0x29624e6d1d70eb6) (w 0x273446488c30eb6 0x1de41b4834d0b02 0x109c21683d50c16 0x15d47378f55024e))) (q (q (w 0x16cc29d8581033e 0x3b3c21f86931262 0x24bc18e8d0f001e 0x1b5c48343698f32) (w 0xe6478f469391aa 0x2ee4261804f084e 0x48da36bc3f70f32 0x1cdc32f85390e2a)) (q (w 0xc741b586930e42 0x1e645dc81c70b06 0xdac332869286d7 0x1e645dc81c7063a) (w 0x1c2c62e436b87ee 0x1a4c50e836a8d27 0x1dda1b5c58307ee 0x1dde349892d1442)))) (q (q (q (w 0xd340b58a591185 0x27b43ad87070ef6 0xdac39e866711c6 0x28745dc819f063a) (w 0x1a5475e86910d26 0x109c04680631cce 0x1e642c1877708b6 0x3c36b83f70986)) (q (w 0x1e644d8436986d2 0x1b5e004815286d7 0x14d429c85550b7d 0x1d6e353878c8aab) (w 0x4c0b248c38b32 0xd447b1492d82d2 0x33f440a49b186b2 0xa412149cd9bde))) (q (q (w 0x18ca4e8c1ed0c2e 0x275639a85f50c82 0x32c24edc35b22fd 0x10da500c70b0e2a) (w 0x5c61c4a218ac6 0x5ac2838503007a 0x1043144a3382ca 0x18a668b8169007e)) (q (w 0x2b9251acced0715 0x24b40b482eb007e 0x325451a83150632 0x1c4438e8532946b) (w 0x167c2d2855a9473 0x296e002893894a3 0xda539c4ab14e5 0x128c62d4a7d8b62))))) (q (q (q (q (w 0x2a5e32086169503 0x1852565c357070d 0xbfc0e986f70fe2 0x25623f8c3570606) (w 0x244a569c0050046 0x1be480b4aef814a 0x1e6c71f44af895e 0x185c70e8ade95e7)) (q (w 0x89a57ec6530e46 0x2c460eb8d1504b6 0x314a040c6410101 0x1a844fd4b2f8d16) (w 0x2d1e22490ca967b 0x16b25a6c44d0ab5 0xf6c20849dd93ba 0x1a5430c4b4f9b42))) (q (q (w 0x41c0878c7496d7 0x41c84c4b7185ca 0x82c1f0862a96e7 0x41c27185028c57) (w 0x2e162c58d929707 0x2eda5c6c47d0809 0x4342574b8f8afe 0xe9433c8996976f)) (q (w 0x189c6cb86249777 0x2f7e0e38bbc97ab 0x179a040c7350101 0x15e42f34be388aa) (w 0x26e2601c5af17db 0x19c455549b987ea 0x123639c848c981b 0x14ca609c7471f71)))) (q (q (q (w 0x52c51b4c1b8e6e 0x307633c8760946f 0x1ee25ddc56d1775 0x1afa60fc1050216) (w 0x30a631c8633052a 0x144261ec07b1fa5 0x15a42e64c438e66 0x316e3268a2e98a7)) (q (w 0x30a262ec6731101 0x1cd462d4c678e6a 0x182417d8c6e98b7 0x1732636c3ab202e) (w 0x7040fe4c6f8b1a 0x16cc72241fd8b6e 0x324e2d78e4498eb 0x27ba652cefd1511))) (q (q (w 0x145a653d04d0d4e 0x40c3d74cb1823a 0x19341f88d7a99a7 0x33b672f8b8899b3) (w 0x1c5422d8dc50e85 0x1454289851b0e1e 0x279c2804d058e56 0x345e1ec884a93cf)) (q (w 0x14aa68dc56b0ba5 0xd48e54d1f87f6 0x34f61e18ea69a47 0x351e329868d0c21) (w 0x3a8a69ecd3d1c41 0xad45654d618b72 0x359e0818f729597 0x47f26c1c24d0d7d)))))) (q (q (q (q (q (w 0x362429c854d090a 0x14ca6c9c73909d6 0x365639c86330916 0x365e243848b0a69) (w 0x18ba692c07b1a49 0x4504517462f8206 0x1ce41fd8b969b43 0x16bc2bc8e0a972f)) (q (w 0x1ccc6bf4da389d6 0x36d62bf910a9aff 0x36de132825b0719 0x35fa4e0c0671381) (w 0xd4c3f64d7f89de 0x276c08181091b83 0xb9418b8a09152a 0x173c23584b09b8b))) (q (q (w 0x110c1de44b18ba6 0x5c63cc81709b9f 0x3a8a6f0c4972235 0x17d454b4def8b5e) (w 0x16e48fe4a978e46 0x382e1fa90769c0f 0x10ba658c3c51961 0x46428a4e1d8dc2)) (q (w 0x278270fc73309de 0x95c1814e298cbe 0x69c6be4e5d84b2 0x15a408a85d29cc7) (w 0x39c60a38538822b 0x336273dc6591d21 0x17bc61484390902 0x390e1e48e4299b3)))) (q (q (q (w 0x3a0e2f384bd1b59 0x3a1e6da89b70bd6 0x4402748c79b0382 0x2f04353835106b2) (w 0x2e8a74bc2b51b76 0x343c29c4ba38392 0x3a763c7921a9d37 0x362275ac4cd229d)) (q (w 0x240914ca19942 0x1e342e3838a9d8f 0x3b762b38c389da3 0x179c2f685af1521) (w 0x2b9c2b787609dbf 0x2efc6da8dac8adf 0x6144ee4edf9dbe 0x1b9c16586c09dc3))) (q (q (w 0x3bee03884189dc7 0x486a77ec2eb0fd9 0x1c947194eff8e4a 0x3c1e15b8fda9e0b) (w 0x1bc2796c79d22c1 0x129c3664ee39dc6 0x3cc615786d29e5f 0x2aea799c6a113dd)) (q (w 0x3cd6319863500be 0xb2e1658c012299 0x3d429b85570e3d 0x3ec38f40f581e2) (w 0x145428b85511b26 0x1ce439784eb01ea 0x1ce468f45578bea 0x364e346886c9a3f))))) (q (q (q (q (w 0x1ec27abc00b0aad 0xf4a7adc07100ce 0x114c2118f5f8e5e 0x1492211c5130a2a) (w 0x2ac0cb4f698e72 0x33400c816a9ee3 0x1cdc292401980d6 0x3dd63519072819b)) (q (w 0x33bc34386af1951 0x230c35490148d0f 0x180c30382610d0e 0x1a1e66b8d9c8c0f) (w 0x298a165c7970595 0x6942e84a638296 0x33be1eb86249953 0x17d432182950c71))) (q (q (w 0x1aec35f873907ea 0x3dde2ce8c689b3b 0x2afa75bc4391d6d 0x18fc68f4abf874a) (w 0x3df623884109a3f 0x3e362cc84950f0a 0xfb27c7c3ed0829 0x3e6e20884190082)) (q (w 0x3e9e2cc84950b99 0x3eba13ac275014d 0x320a7d7c5f50c8a 0x3a47784c838216) (w 0x100470d4ef18a92 0x3ede0d883889c37 0x38b27dcc11d20f5 0xf4a53ace4d14ea)))) (q (q (q (w 0x15fc21f4e2d9d6e 0x182612e86089f83 0x3b1a7e3c7a11b69 0x3fac2ae4ec7801a) (w 0x1c0c2ae4fd38a22 0x3f6e12c838a9fab 0x3f860d88a351f6e 0x3c4a7f4c7250a21)) (q (w 0x3fae2758e0314ea 0x1afa804c4950b35 0x1914205500f8532 0x11741e8440b8bea) (w 0x2a8480b402f805e 0x2a5a22ec3ab0ce6 0x8cc11d8639083a 0x107639a85f50cb2))) (q (q (w 0x3a550c10919a5 0x545044cd3809e 0x3d1a808cb4b0212 0x249c0b34f4783f2) (w 0x40ae2cf8992924f 0x1a0e3da88850d05 0x15c62bb84330ae1 0x29722bbce11087d)) (q (w 0x13d45384a5d89ea 0x40d621f825314e3 0x7bc3098277061d 0x2c044f742778e62) (w 0x37463988dd0a0ab 0x3c0f88b55001d 0x2abe2788aaea0db 0x7c421f83cd16d5))))))) (q (q (q (q (q (q (w 0x16143bf4b6b8e62 0x41d60d188d8a0e7 0x232a83dc64511b5 0x238a841c8c9000a) (w 0x14489508986de 0x7bc14850999222 0x22e460342918e62 0x23fa603ca850456)) (q (w 0x1842857c8b3034e 0x25b285fc72f23fa 0x145a865c961000a 0x2e92866c4ed1d8e) (w 0xeac5514a7794ee 0x11d42a08a7a9547 0x1e243c382830d8e 0x1d1c6d5844d070e))) (q (q (w 0x242a141c3571386 0x1a640d050d1839a 0x21b47918b2e8343 0x113453c4f238d16) (w 0x1d1c4e187632046 0x11d43a387650a82 0x37e253cc9fb1326 0x56c1c44df98e5e)) (q (w 0x320e6418506a047 0x2c267da8cf91611 0x1ee455583a91db1 0x1ab45d38819168e) (w 0xe1c12d87628753 0x3f243a5425b86b2 0x167c1d4851f05d6 0xf744c989a305aa)))) (q (q (q (w 0x111c77742d5a116 0xc621d4cb471556 0xa4c10b4763826a 0x3b6631b849100ae) (w 0x4752777c7212351 0x187405946458c8a 0x2a663948a988167 0x397a7e4c57f245d)) (q (w 0x1e4491a4e5f8f22 0x17be39a85eea117 0x324a295c63f0a55 0x1c8c7964c9389e2) (w 0x351e3918d469e5b 0x39c2676c79119d9 0x1c8474e4e7189e6 0x41ce39590729d3b))) (q (q (w 0x224a86fc7972285 0xfec6ca48938e4a 0x2062fa80809b2b 0x3fa4f3c3ab13cd) (w 0x40c17440ff8e62 0x20d6397883485d3 0x1832493c159124d 0x1cbc518460d8e46)) (q (w 0x336639a8cd89463 0x24ca539c21d14e5 0x364a499c8d7021a 0xa2c44a510b8782) (w 0x28d2145c6eb0c6a 0x934360511386b2 0x291c55b51198d3e 0x446e25e8490948f))))) (q (q (q (q (w 0x2a52434c8690dfd 0x44761ad8a6504c2 0x204443287470add 0x21962b487648adf) (w 0x382c68f8f59213d 0x1d242a087649c17 0x259c002895aa13f 0x10dc7ad8c84a277)) (q (w 0x40728a0c5991912 0x1c403387bd1e86 0xac451a501d990a 0x296c49b51438716) (w 0x45262c58d8894b7 0x27aa19dc33b0629 0x27ae39c85f50c86 0x1e5c3458c09179d))) (q (q (w 0xffc2954c098e52 0x1cd42fa8d47087e 0x351e3ca8dea8a57 0x7c40f586310515) (w 0x37542fa87390c66 0xa2e398863f10da 0x59a318c6531ca5 0x2ef2037c06f0216)) (q (w 0x2a3a5f1c5b517c6 0x8c4ae4deb9d2e 0x130c202514d800a 0x10e42f18e6f0a66) (w 0x27ba8a7c7150e16 0x23c2235c46d08d6 0x1052059c8e30166 0x2fb2236c4171b9e)))) (q (q (q (w 0x16d44844bed8b62 0x1f5c2459118a2ab 0x305473d823f156e 0x1c944fc84cf1c7e) (w 0x446633089e30e1e 0x17aa8b0c65f1ca5 0x405a8b1c5e708aa 0x47dc5de516b821a)) (q (w 0x11646bd516d97c6 0x15e46f3516f884a 0x122c21f517d89da 0x1904517517f948e) (w 0x433a8c1c7190e1e 0x30a451784390012 0x45a417751898bea 0x462e2018a2ea2d3))) (q (q (w 0x44be09a8595225d 0x275a8c6cecf1ab5 0x3cf24ebc4ed0af2 0x141c28184e109c6) (w 0x46562da8ca0a31f 0x238a8cbd0110519 0x10fa8cec8e11a76 0x1dec3a88c2f14aa)) (q (w 0x28542e9855f168e 0x1b0c6208c590f52 0x226422083ed1f6a 0x20344078817108a) (w 0x34d40fc820d100e 0xd8419e8f291902 0xe0439e85c311e2 0x96462b9201069a)))))) (q (q (q (q (q (w 0x33e47f08131232e 0x6c47db8c950716 0x15ac3b048998c3a 0x34d45848a1715ce) (w 0x22643a389fb06a2 0x96462b8cf90c3a 0x23ac7db81b10716 0x405c2268c389133)) (q (w 0x363250ac3ab0a0e 0x1f8c7a94a559e86 0x1bf427084e3086e 0x10dc62c8d1a968f) (w 0x30be82d85930b1a 0x1a063408fff14c9 0x378a408c8111869 0x7fc3134c358c9a))) (q (q (w 0x19fc82546a58d4a 0xe9c5cf84189a37 0x2d765ae8314973f 0x30721e5c3cb0a25) (w 0xd444d886a72202 0xe1c3f587871326 0x1f5a60ec74720ca 0x116422f8ea9047e)) (q (w 0x18c639186308faf 0x34da6c6cc1f1031 0x29d46a94de38356 0x9c5364fe189d6) (w 0x3a2a753c7191d4e 0x412e2538ddb0d42 0x401a82dd01d086d 0x222e44584370d0a)))) (q (q (q (w 0x30328cbc72f1ba9 0x134c5f351a98abe 0xe9482742df85be 0x19ec7984be7893a) (w 0x46ae2c78ae69e63 0x2ca480b83d70b81 0x9e613c8bdc8b83 0x80c63c8d450631)) (q (w 0x385e4bb8e1697bb 0x39cc09681a32225 0x43c609890f0a227 0x7e44a951ada31e) (w 0x4b40d19142a35f 0x174412c9084a287 0x330c62b8ce31eda 0x6ac1c58389196e))) (q (q (w 0x27a43f0842aa10b 0x11bc31247e18cba 0x34262678d0893d3 0x1e1a224c4491615) (w 0x23c2585c203198a 0x4a46cf51bd8046 0x324c63a843ea383 0x47163d8867c98eb)) (q (w 0x3742408c01f1021 0x2f2a6e8c5f50c7e 0xbac19f4bcb8d6a 0xfd470b51c98e9e) (w 0x1e5451f4e178e72 0x2e4e5da8b92947f 0x386a1e5c57f0795 0xbb477e4bb5829a))))) (q (q (q (q (w 0x472e700800e9dfb 0x38cc1fa8705145d 0x1e7c194864d1cb6 0x1d468351d38e6e) (w 0x3ca41328229027a 0x341e8068eaf154e 0x2bf28eac5690a05 0xf0c7108a6d0062)) (q (w 0x471c89a4afd8cbe 0x42243ce8f0511d6 0x471e19488db11da 0x471c4898f1712d1) (w 0xca43ce90891e0a 0x341a8e3d13511da 0x23a4683c20303b6 0xa6485e51db8702))) (q (q (w 0xa661c886e90de2 0x42f639b8f2d23b5 0x42f44ae913312f5 0x1c145b78f2d1822) (w 0x1cdc32f879d0e86 0xca48e388db0652 0x3c2a85ec8ed226a 0xe441bb83790d1e)) (q (w 0x3c2e85e88e08723 0x255a85ecc4d1911 0x1c14392895d16de 0x1d0c39b8968a267) (w 0xe82899d1331c66 0x19c414f834d0532 0x23448068aa71d5e 0xca4460879d1e0a)))) (q (q (q (w 0x399447842998cbe 0x3cb439b915b1196 0xca489a88cf05f2 0x2a9e476832b1e16) (w 0xa6646382991191 0x3cb627c87372105 0x1d0c3908e6511ad 0x471e78b88d0a2b7)) (q (w 0x231c8ad88cb16de 0x3cb43a187051182 0x231c194865f0f3a 0xcac7858aa70532) (w 0x3aa214cc8ed226a 0x133c526837f00a6 0x109473d917e949b 0x197c7828581149a))) (q (q (w 0x461426785ed0a9a 0x3c2e71888fa954f 0x162c4ca843f1b72 0x1e7426785ed0a9a) (w 0x1e745538135230a 0x15fc4ca88e2954f 0x46142c58135154e 0x23943ce84cf0bda)) (q (w 0x3b8c22f8d0e932b 0x18c48e98c1122de 0x17b42a689951262 0x197c3ce84cf230a) (w 0x23b414c88bd11ce 0xa66470832b226a 0x245448982251221 0x197c3ce8742932b)))))))) (q (q (q (q (q (q (q (w 0x1cdc4724aa78e46 0x4d40cf899e9b73 0x2bf46dc8ee391c6 0xbe4553870d0e1e) (w 0x23947718298954f 0xa6455388e09b73 0x25ec0868f928533 0x2dbc28e91db2266)) (q (w 0x1e7439b87430e0a 0x23846dc82e50cbe 0x23aa553c8db0532 0xe0447488db1a0e) (w 0xa64553879d1e0a 0xcac45e832911c2 0x313214cc8ed226a 0x33e41444aa7a022))) (q (q (w 0x8c002895e9a0f 0x31c61a98c709b73 0x144a6e2c1db1b89 0x2ac62af875f1562) (w 0x141c01086011b31 0x2a7a6ccca09163a 0x15fc5064f2d840e 0x44ce1f98424941b)) (q (w 0x356a8add1010a05 0x12428bfc64907ea 0x41da8c2c3ef0b66 0x24840b4507787e2) (w 0x17ac2a685ec9243 0x477e3408a16a3b7 0xd6c53282610605 0x47b6012800ea3d7)))) (q (q (q (w 0x25a2655cf6d1955 0x2b4c4b2514da29a 0x47ce49488e4a3e3 0x1afa689c44b1a25) (w 0xf2434e51f98f3a 0x17d43918a970c26 0x443c85f51ff8c82 0x480e0f991fea21f)) (q (w 0x482e2008da11c35 0x1a7412686bf1129 0x1afc1268b6ca42f 0x184c0f88b6ca433) (w 0x10e4544869d07a2 0x18cc12682150806 0x486e2fa88950c6a 0x1afa810c1092041))) (q (q (w 0x10e422991f90de2 0x2db401a824d07a2 0x99e3918adf04ce 0x2cd2910c34f1ec9) (w 0x10fa911c07b0362 0x117c6eb4a7194e2 0x17d48e68a93079e 0x40c7cf445f8c82)) (q (w 0x13d46fd4a9385fe 0x489634e8b6c9f3f 0x10fa914c791125d 0xd5c46f43cd879a) (w 0x36ae37b8daaa45f 0x48c68f4879112c9 0x37ea919cbaf11f5 0x144b24af795ee))))) (q (q (q (q (w 0x48cc4ab523591c6 0x1d542a78dfaa467 0x1d566b1917a8a9f 0xf9291bcb97087d) (w 0x404558523980f6 0x22060ed8b9d1102 0x17b2558c88d0855 0x132e21f85830996)) (q (w 0x2e5c29a87191b41 0x386a5cec3fb0b66 0xd6440d4e1b82a2 0x36ae6d582fea477) (w 0xfd44f6871919b1 0x2edc4a452418c9a 0x42644b3908312ae 0x4916698855aa487))) (q (q (w 0x491e32683f519b1 0x49264708bb711d1 0x1ec2e88b85082d 0x2372925c4a7170b) (w 0x124471524d814a 0x124472524f800a 0x46ee25391baa4a3 0x22f491cd23911c1)) (q (w 0x27b2929c8e911be 0x492445e52558e32 0x492692488daa4af 0x49664798bb711f1) (w 0x2b8c0868ef31271 0x496e571924c9de7 0x266a92ec1270629 0x1b646c5525f86ae)))) (q (q (q (w 0xa540288d8b885a 0x49862fa8b9518b6 0x498e39087911589 0x49961df845500c9) (w 0x499e1798119061d 0x3eec2898121065d 0x1e763ce8e3ea4d3 0x49ae2bc8b971491)) (q (w 0x3c0a936cb3f1709 0x1c946f24f038ce6 0x49c62b185cca4df 0x502939c2350859) (w 0x38dc6d6527584fe 0x417e1a4905ea4ef 0xc0493cc04516e1 0x49ee17289bb153e))) (q (q (w 0x1e3287fc35521fd 0x49f635085330b16 0xb9418a92790625 0x1d4c17a8dfaa4f3) (w 0xc0409d91b2a4ff 0xb9493d89bb05fa 0x49fc58a89eaa367 0x102c00584f307a2)) (q (w 0xfd493e8636962b 0x7e46af527d8e6a 0x4a064dd8a9f024e 0x31b2941cdd311cd) (w 0x19cc781845d09fa 0x4a1672088e888bb 0x33b472086df065d 0x2bcc3c890470b02)))))) (q (q (q (q (q (w 0x2e9493046df8e4a 0x19042fa8735112a 0x1c9c1974ced9c82 0x1aa46f5528795e6) (w 0xc626f5c2b51b76 0x22aa77ec3151dfa 0x2562944c9411792 0x4a36024928b800a)) (q (w 0x104a846c2e52119 0x483c1c5441387da 0x17b20e4c19f0392 0x45ca907c58122ca) (w 0x179c2f6858b190e 0x228c73188d8990f 0x42241fd890b146e 0x321c2bd8583087e))) (q (q (w 0x23b40e4920f0fce 0x390477790470e42 0xd5c84641c98f22 0x239c0e488f11217) (w 0x1cf44ff910d117a 0x26246c44c87917a 0x1c9c57988ec9313 0x321e4738c8711ba)) (q (w 0x2f0448b87f51c81 0x23c419288dd06ae 0x321c19288dd1596 0x22f447381c911e2) (w 0x72688f88df221a 0x380c08b8bb5001d 0x3e4a3fac4eb1e26 0x2b2e17285150202)))) (q (q (q (w 0x3622643c35b1b81 0x318a4c4c989028e 0x16ec0664c638296 0x9349014dc187f6) (w 0x19cc4408c2aa23f 0x45ce36a87a69103 0x2fa25becb7d152d 0x49c83f4be997a2)) (q (w 0x2dba901c5390c6e 0x242c46d5255a4aa 0x4434892918711ba 0x4a3e024895aa30f) (w 0x1a8489291790391 0x16546508948a2f3 0x190451780090f1a 0x45e44a688f90bea))) (q (q (w 0x7248868735196e 0x45e6243848b0d42 0x7243c68c6316c5 0x443424386a1117a) (w 0x4a4465b88f2a523 0x1a840e4910d22f2 0x1654631896aa2f3 0x45e465b89050f1a)) (q (w 0x72435086b3090e 0x149475179917a 0x318c5418900a51f 0xad4947896707f6) (w 0x260448b8eef12fa 0x461c88691791bb6 0x45e645e81c9224a 0x1c8c1928eef2431))))) (q (q (q (q (w 0x360a90cc6410bea 0xc943918b6d1606 0x10fc34a8dd708b2 0x22f48c3910d11e2) (w 0x376c32085f522f2 0x1e9a581c1c911d2 0x121c21f8a992216 0x17d46ed8e4124c2)) (q (w 0x7242e1910d0e46 0x23a432691250702 0x2bf45444b039606 0x10ec1e184ed0c1a) (w 0x1cd419290890e46 0x17d458188bd221a 0x37ea306c8e90c82 0x1afc276825105ee))) (q (q (w 0x10f4777875122ea 0x2bf632085f50876 0xc9457e8f8912dd 0x376c35088bd230e) (w 0x462c004800d0392 0x23a42fa86410c1a 0x1cd48868b03087a 0x1fd48bb82f68c1b)) (q (w 0x2abc35f877104a2 0x10f439a8eef2432 0x17d43918b030876 0x443474781c91bb6) (w 0x18347208641064a 0xf42557c8e9117a 0x375c01a8b510aae 0x2abc3d386d50c26)))) (q (q (q (w 0x3a3c2788e412416 0x17d43208ddb0c1a 0x2c0c21d88e90e46 0x7242e1910d0e6a) (w 0x23c2306d1250702 0x484c8b44aafa30e 0x309c1168107021e 0x12be17281db095e)) (q (w 0x2bf648783ab1221 0x23b2581ccad0ba1 0x238a656caaf1dde 0x449415a8b67095e) (w 0x443446d860d195a 0x2a0c46c44af91c2 0x49c2c589b4995b 0xfec71580cd1b07))) (q (q (w 0x1fd4717857d087e 0x2abc39a84af09d6 0x13ac5da8a608feb 0x4942257c7f5095e) (w 0x443425790890bf2 0x12be45e8aaf0c1a 0x1fd6469919f1571 0x44940e488c19182)) (q (w 0x12bc39a8e9d221a 0x10fc2768aca9c5f 0x2374392860d16b2 0x10ba306ce2f064a) (w 0x18341df8acb898e 0x724214809b05b2 0x38bc257864d224a 0x443446d91251572))))))) (q (q (q (q (q (q (w 0x1cd42578e9d11da 0x236a16cd18711e2 0xad4656460da21a 0x23b492a814b195b) (w 0x3bbc197860d2112 0x443489283810392 0xbe455782d9095e 0x237419288c085b3)) (q (w 0x44945578eef05b2 0x239a0e4d10d0392 0x147474788db014a 0x38cc3c883230392) (w 0x2d6c7b742d98e4e 0x142ca8f89198e 0x3e7a257c7590392 0x10fc007875105e6))) (q (q (w 0x33b454c91a10d72 0xc8c2fa8ddb227e 0xb6491a864d1dde 0x23063938e330f22) (w 0x1449b81b1095d 0x426491a88c1014a 0xc8c0e4879105b2 0xb66393831f1c66)) (q (w 0x12be32689f30391 0x374488586b52069 0x316c17984870f4e 0xc7c3938735001e) (w 0x230632685f5227e 0x376c46083f924c1 0x170c2578913014a 0x193471983230392)))) (q (q (q (w 0x230646e82d90e4e 0x2abe326926113a9 0x238a5adc1fb1361 0xb6447882b5183a) (w 0x237c47688dd11ca 0xc8c46d88dd063e 0x1e6c4734e2f91ba 0x23043938e331c5e)) (q (w 0x35448bf48c191ba 0x53c2dc87a7001e 0x35044784d5182a2 0x2dbc38c85331c5f) (w 0xb64460873507ea 0x35b216cc8dd0646 0x3ccc31b48c1826a 0x3c1fc842d00a2))) (q (q (w 0x162c2ea85d91c3e 0x48441c545d99396 0x13440c588df1adb 0x1afc31b8051085a) (w 0xfe4006817d04a2 0x10b42f0837a9e67 0x16c028821500ae 0x2cf431b405787f2)) (q (w 0x157479980570bc3 0x10fc61485790e26 0xc8c2ec89f907f2 0xb64579904711e2) (w 0x19347198735063e 0x15e0e488dd0e4e 0x15c0078dad1c3d 0xb644e5872713f2))))) (q (q (q (q (w 0x2d410b405791ba 0x24f22ecc6370922 0x17626d6c941151e 0x28470f85d5167a) (w 0xc8c0e48159001e 0x1c9c82388f11c66 0xfc432684b7085a 0x3ccc02885e09e67)) (q (w 0x15c25b83f1085a 0x193482388f11396 0x224a02bc8dd05b2 0x193439a8be91966) (w 0x454a2f0c4ef0e32 0x2fa42f08c5b0afe 0x15c38c84ed1d9e 0x193446e83230e6a))) (q (q (w 0x16143d3405785b2 0xc8c62d83f1087e 0x1c64393831f1c66 0x2f4421545e189da) (w 0x2c042e7489387f2 0x24c0e889a506f6 0x3c0e48b3f02b2 0x5543268dd30d6a)) (q (w 0x10bc47381c902b2 0x17841f885bd1a9e 0x13bc284889318b6 0xc8c38c84ed09d6) (w 0x157c39a864d063e 0x7466bf800e8127 0xc8c577812716bd 0x154c3df88e70392)))) (q (q (q (w 0xefc1e1800f087e 0xfc41fa83f903a2 0x74604989cb07ae 0x49c09a925512c9) (w 0x10fc24592028b7b 0x2944898d030a9a 0x1cd432683230392 0x27cc6bf83c3077e)) (q (w 0x24c32681c911ce 0x49cc71145e183a2 0x3964027854d0c6e 0x244c00792551a06) (w 0xc8c0e48aaf014a 0x1cd44e587271c66 0x74404984af0c9a 0x237416c80570bc2))) (q (q (w 0x722049c05711ce 0xf1493441d18b7a 0x4d40808e04895f 0x8d431945bd8392) (w 0x1454289871909da 0x7242de80a4846b 0x8d418691d111b6 0x1cd43938323243e)) (q (w 0x3e2405242358c9a 0x1a8419181c911b6 0x39ec21680510c6e 0x3c473864d046a) (w 0xc8c18f84af1c3e 0x24c70f84af2362 0xc8c18f82d900ae 0x2bec4a5405791ba)))))) (q (q (q (q (q (w 0x2b345774093922a 0x144c1d183cf0126 0x3c65e812109d6 0x387c19181c907ae) (w 0x246c0d891ba846b 0x3ba216cc90d121e 0xb64257c0a5026a 0x25d45e088f085b3)) (q (w 0x1d0468282d912e2 0x28bc1a6831f0c8e 0x1c642759183061e 0x484691871d09ba) (w 0x1c9c0e48735197a 0x387c00782350646 0x2cfc4d48aee846b 0xf4c289810111ce))) (q (q (w 0x8d400483230392 0xb66275831f0c82 0x2e2c4c98b5b1781 0x25d494682b511e2) (w 0x24544a5896512e2 0x190432381c91276 0x244c5b191308b7b 0xb6422085bd095e)) (q (w 0xc8c0e484dd09d6 0x250216cc31f0c82 0x23b2257c90d24a6 0x16f646d815924a6) (w 0x33470d8e2d24dd 0xc7c2de40cd89d6 0x190432383230392 0x27cc57745bd91ce)))) (q (q (q (w 0x239c2f0c1c90646 0x8d400480cd0b7a 0x184c3b59172819b 0x1454183830d1bf6) (w 0x17d4393831f158a 0x1acc8fe852a8ed7 0x1c7428681f48a57 0x144c1868a9683eb)) (q (w 0xd9c0fa877e8f7f 0x143413b82530f4e 0x1c74276852b0f7e 0x2e5410a876b0e2a) (w 0xc7c06685f513aa 0x8d439385bd158a 0x7d68fe87be819b 0x7d41d185e10125))) (q (q (w 0x8d420083ff09da 0x72419180cd07ae 0x3c844b2409385b2 0x16f42f089151296) (w 0x24c2898101042b 0xc8c0e484ed03ea 0x8d4066840107fe 0xc8c10a81c88127)) (q (w 0x40411a80cd0802 0x7d639380930a2a 0x17d4320876b0c69 0x33402f809303ea) (w 0x47fa049c735046a 0x13b41268515061a 0xffc02f91fd0102 0x2bcc70f85f520da))))) (q (q (q (q (w 0x190493187bf0e4e 0xc1c57b91fe819b 0x7d63938515061a 0x2e8410ac2b70459) (w 0x35b448689411156 0x47fc0e9823590ee 0x1c74286827705c2 0x12042f2819f03ea)) (q (w 0x2754727843d237e 0x498c18f80cd1852 0x41b43df83c917a2 0x72439a85f50c82) (w 0x24c57983231c3e 0x1b7c71740cd8e4e 0x23920fac1c902b2 0x67c47088db0906))) (q (q (w 0x7d47f082d98bca 0x72418f80cd0e4e 0x15c00480930646 0xb640e441f591ba) (w 0x4d48d142d99a82 0x236c79088e48793 0x264c2c58fe111c2 0x7240ac86df11e2)) (q (w 0x476428981010012 0x334393800903ea 0x15c0498323063e 0xdcc10b40cd91ba) (w 0x1cd423e84810c7a 0x7d646e831f0646 0xb66478832305b1 0x14364b38bc112d5)))) (q (q (q (w 0xc3c21f81f505b1 0x1c6427684eb0796 0x32f40908d230e3a 0x1c9c70f80cd001e) (w 0x7240ac831f0dbe 0x237402b80930646 0x1a8483f863c8127 0x4d41ff87470f0e)) (q (w 0x1aa422089b0819b 0x3343c3843f11da 0x23943a388df1326 0x7d691f88d8819b) (w 0x122406b91931145 0x10fc51780a311c2 0xc3c01680cd11be 0x1c7438c84eb0a16))) (q (q (w 0xd342bf857902b2 0x2ebc35081f4819b 0x239421f83ff13f6 0x7d60908a75001e) (w 0xb6617190fd134d 0xd409a830f167a 0x49ac6a9846111ca 0x1cd43a080cd03ea)) (q (w 0x177c2ee857f0af2 0x1604478863b0baa 0x1c9c57981c90646 0xb6418740cd869a) (w 0x7d63938b510e82 0x18d406c81f9180d 0x1d0401680a31e6a 0x145c38e8719061e))))))))) (q (q (q (q (q (q (q (q (w 0x56439a848903ea 0x2bcc31d843f0646 0xb60e481350e4e 0xb4051c7411db1) (w 0x17542ee88e5167a 0xc8c2c088f111b6 0x10fc0668101069a 0x49aa0fac5790afe)) (q (w 0x2cf47e242d989d6 0x246a987410e32 0x33408082d903ea 0x160447887270e6a) (w 0x62c1c488de819b 0x2cf424880af0172 0x15fc2bc843f07fe 0x160447885d50bba))) (q (q (w 0x24d2057c0cd0392 0x22e41c340b9a512 0x1d042ec40b98172 0x2e490383230912) (w 0x3c09084610746 0xdcc13440b98c76 0x236c2488da5005a 0x3c21f81210646)) (q (w 0x7d63938af30c76 0x7d424480b51f7d 0x2d621f83230e6a 0x62c1c492151325) (w 0x1224016837306f6 0x2e438c80b50146 0xb642868155167a 0x2bc0078121087e)))) (q (q (q (w 0x56431d88db019a 0x1c9c57983230392 0x177c2ee857f0af2 0xb62c088f10baa) (w 0x22546fd82511549 0x1cd40078ef905e6 0x8d2051c6410bea 0x29c06f81d30316)) (q (w 0x2f440e482e123fe 0x2be39a86410bea 0x9dc17188c1062d 0x36840fc9123015e) (w 0x46fc7e283ff0102 0x143c8fe8b970146 0x190422f8a890a12 0x17742ef802d0bea))) (q (q (w 0x2bcc19181c90e6a 0x16042bf85790e4e 0x259c1e488b4805b 0x20454788ec8103) (w 0x29a040c4bf1b5a 0x28e06e80d704d6 0x2be6d688b90715 0x239405acbaf11b1)) (q (w 0x17ac0cf80af038a 0xc8c0e488db0102 0x1c9c72088f115e6 0x1604478855f1a82) (w 0x15e421f8c37005a 0x2592016c31f0afe 0x29446d408195de 0x243c91c8950815f))))) (q (q (q (q (w 0x2e64a58935129a 0x5642578c3311d9 0x157c0e480b911ce 0x2e6191831f005a) (w 0x184c28483051bf1 0x1cd43b687711bae 0x1e9c32085f50e4e 0xc7c01680b91c82)) (q (w 0x94c182854e8173 0x1ad436a8dd5217e 0x37442fa86470e4e 0x3346ed88e6819b) (w 0x27cc05740cd9aae 0x3bbc71f80cd11ce 0xb439380b90c8e 0xc8c0e480570126))) (q (q (w 0xdb448d402d91ba 0x243c4888917123e 0x3c0a049c51d014a 0x19044b8894b0756) (w 0x2e64ba88f112b2 0x36ec05c86a91d2d 0x25c449d88f1056a 0x24c4ac891512ea)) (q (w 0x24e32083230392 0x2e63a685410f11 0x25d44b88cd51bc2 0x3364ac89151296) (w 0x190419181c9015e 0x24e04987590a3a 0x24344878c331235 0x8045c540af922a)))) (q (q (q (w 0x335424f84971906 0x25d449d83ab056a 0x2bc05289591296 0x245a057c51d11ba) (w 0x2ba06bc971014a 0x35c01680570126 0x237419186410a3a 0x4bc49b40938392)) (q (w 0x37609a807b000a 0x37406fc005128d 0x20484c928b01bb 0x237419181c90126) (w 0x24e320802d00ae 0xf7c3d88edb15b5 0x42c082841507b2 0x137c03d8f210756))) (q (q (w 0x1ec476d850083eb 0xf7c790810b020a 0x137c03d841507b2 0x8d601691b8820b) (w 0x9a62f3819f1571 0x67c0c58ba90bd9 0x9a42da85af0716 0x9a613485b3056a)) (q (w 0x157c8758d3f172d 0x23c43c8922904d2 0x23b41d581c91bd6 0x238c47088e511d2) (w 0x8d446f864104d3 0x236c049802d00ae 0x433a049c8dd0646 0x8d62fa921b22e2)))))) (q (q (q (q (q (w 0x251a135d04b1271 0x25aa16cc949044a 0x3740e4808104d6 0x236c0e4923505b2) (w 0x23741918057005a 0x9ae01688e281bb 0x7ec08283a51ec5 0x415c5c5835906a2)) (q (w 0x264c19188db056a 0x724135926311e2 0x41604988dd01ba 0x25f468d8fad1e41) (w 0x1f941eb83df2312 0x43bc4c9859f020a 0xc8c02b88db0e6a 0x23c446e87270e8e))) (q (q (w 0xb404980dd24c6 0x24f2082c26b0392 0xc146fd41f583ea 0x29dc1d184f7152e) (w 0x3be421d8415001a 0x462490d823507ae 0x1cd408281f50bea 0x1ec06e926311e2)) (q (w 0x15c016809311b6 0x72446e87270646 0x3072082c8e504d6 0x25444a48947056a) (w 0x498c4788105126a 0xb402b88db01ba 0x37646e80930646 0x2a5a082cda10a69)))) (q (q (q (w 0x22ca0fac1f1079a 0x4bc48a89751792 0x29dc44a412f968a 0xbcc2798dfb14ce) (w 0x37bc0fa800f1f3a 0x395439a8323173a 0x94444a42358bea 0x10ec6fd8a770eae)) (q (w 0x17d400790cf05e6 0x9ae39a87272312 0x7d4309843b242d 0x8d4296826b03e2) (w 0x1e9c8c48b9d1caa 0x2b1419187350bea 0x147413442358e4e 0x8d419188db11be))) (q (q (w 0x15c3938ac50f4e 0x37446e8093005a 0x32243ad884c846b 0x448a485d084d3) (w 0x32547ad426b989a 0x9aa16cc1b102d2 0x129c13482d9024e 0x246c0d885670ac2)) (q (w 0x334052890d1222 0x237428e80d7015e 0x724016805711c2 0x1e443ac80dd0646) (w 0x8d446e8727158a 0x28644a540af8126 0x72449a890f12a2 0x315c8a0878c819b))))) (q (q (q (q (w 0x9ae0d88a4b0252 0x412c350895f1922 0x3340e48ddb0362 0x1c9c5628791015e) (w 0x23741918057005a 0x277216cc093046a 0xb6447342e18e9a 0x23743938ac50f22)) (q (w 0x4ba16cc093046a 0xa475180d9024e 0x3b0414d83a3005e 0x2e9454b84d716d6) (w 0x4140f88a9b07f6 0x32dc2c588f31942 0x24546ed86a10f1a 0x3740e4873505b2))) (q (q (w 0x1e4405780cd0bea 0x1c9c0498ac5046a 0x23741918057005a 0xb66278926c825f) (w 0xc161fd8da11b2d 0x32842c58b3f0ba1 0x23dc16c830516d6 0x376c25386a1196e)) (q (w 0x4bc49d890d1282 0x1e4405785f5019a 0x24c56280dd046a 0xc8c39381c90e6a) (w 0x237418f805711ba 0xf7c2cf8fac8127 0x1f944c990ef1a36 0x25c44ac89151e42)))) (q (q (q (w 0x2043a389f31296 0x412040c8dd11e2 0x162c58380af92ee 0x256448a89930756) (w 0x72439a894b11e2 0x173c2cc905a819b 0x6c42b48cfb18ae 0x24344878911123e)) (q (w 0x147406b80cd014a 0x4a1c01680570102 0x191c18f8eef02b2 0x237404983230392) (w 0x23cc13588fa8103 0x328422088f911ee 0x375c6ea81f107a2 0x376c2ce86a10daa))) (q (q (w 0x38fc19181c9063e 0x22ca052c58b0e4e 0xa4093818f2346 0x3a8c37086e3005e) (w 0x7c40fa8613152e 0x162c68f85f51942 0x4a1c052893b122a 0x191c18f81c902b2)) (q (w 0x1c9c71f83230e6a 0x23fc0968f6a819b 0x245449d807b019a 0x56494380a51296) (w 0x29619181c9063e 0xc7c0ac928711cd 0x29452783230392 0x3364f988e4814b))))))) (q (q (q (q (q (q (w 0x20405286470392 0x24c01688dd00ae 0x24c18f928711ce 0x23740e481590646) (w 0x19042fa8b7c805b 0x20677b831880af 0x32546278d0b15c9 0x2372049c9f518be)) (q (w 0x163493840a58646 0x3bf433d8b1e81af 0x1a9c57340dd862a 0x342c7a19044820b) (w 0x2794189412f989e 0x7d68f488e4831f 0x4c47b9827f0715 0x6c44dd8313192a))) (q (q (w 0x3c647bc83291272 0xb9430e8b2d1f26 0xbe48f48967021a 0x8d60e48159005a) (w 0xb40fac2f903e9 0x3e1a135c1c902b2 0x85a16cc27f050e 0x1ae45ca822f22ba)) (q (w 0x8be01682f9090e 0x443c27687511bf1 0x13bc93f42f785ee 0xc7e1298213001e) (w 0xdb647b8b43126d 0x24521b9c34f13c9 0x3d6c5a5437b976e 0x4a41e4c1310f62)))) (q (q (q (w 0x15842b3899f04d2 0x2d2a1e5c10d15d6 0x57c20c43cd80e2 0xb941e584a7062a) (w 0x24f455989410797 0x1abc3c643ff8812 0x322442688150923 0xf2609481b10792)) (q (w 0xf242b383a50a0d 0x267c62b834f06aa 0x43417281b105fe 0x2bf41e543c987fe) (w 0xf2e204891b122e 0x47721ffcbb71235 0x3dca257c1290262 0xb644dd8c950262))) (q (q (w 0x2b14327832e85b3 0xb417c81c902b2 0x37045ac44d78e42 0x236c7c981010a2a) (w 0x239446c832909d6 0x1c8417281a5167e 0x56401682f923d2 0x2e1416c41a58392)) (q (w 0xb6625383cd153e 0x23848ce8d831a05 0x1cd430e88ed05b2 0x3bbc47284eb034a) (w 0xb40ac82f923d2 0x132a0d2c8e30392 0x22ba16cc1cd21a2 0x24440ed82d90636))))) (q (q (q (q (w 0x498c3c8864f09ae 0x255c4af89592452 0x56401682f923d2 0xb660d28eef0392) (w 0x1e4c719817111cd 0x135a18dc5f90e42 0x69416c831b222e 0x3c2ab91fc834b)) (q (w 0x3ebc32282d9a4de 0x19046ca832f16b2 0x48c44b884eb0bea 0x7240ac84d70f22) (w 0x25c218dc02d05f2 0x1e4c7208e3302e2 0x4a1218dc7210636 0x8bc21843cd8f26))) (q (q (w 0x17d48e883c31532 0xbda117c40b0c82 0x1afc2018251001a 0x451a17bc5f51852) (w 0x1cd417b86b9063e 0x17d4777802d05f2 0x8bc322840b0c82 0x3ebc5ac82d8845f)) (q (w 0x191411784eb1b2a 0x17d43208ddb065e 0x56418d83cd11d2 0x8be01682f90392) (w 0x32dc2c58ca111f5 0x3b0411889d10f1a 0x255c39087351852 0xcbc2fa8eef23d2)))) (q (q (q (w 0x7240ac802d05f2 0x376c3508e410f26 0x256c320926312b2 0x4a0216cc1a5045e) (w 0x376c16c83fb0916 0x256c320926312b2 0x47a40d2822f12ae 0x7240ac802d05f2)) (q (w 0x2e5409390fc834b 0xb417283fb1b2e 0xb660e98b18845f 0x3c27c8b1500ae) (w 0x8c43908ec113a2 0x6946ed822f1852 0x3ebc2fa86410e6a 0xbe47208793065e))) (q (q (w 0x3bbc0e48159005a 0x8bc16c8a96845f 0x8be0e4802d034a 0x7e44f2827d228d) (w 0x4c454f82318c3a 0x479c3c0899f069e 0x87411789390362 0x19047208793065e)) (q (w 0x47a417287350bea 0x434777815905f2 0x8be0e481a5005a 0x8d611782350349) (w 0xca43c98e332485 0xb417c91e90e42 0x69427c81c902b2 0xec4626826885b3)))))) (q (q (q (q (q (w 0x3c6217bcc571636 0x159c283431b85ca 0xbdc18d8c4d04d2 0x267c62b810d129a) (w 0x3bbc92042698362 0x49c11a822f09f2 0xb40e481b1133e 0x9a44a842f7834a)) (q (w 0xb41c083c905ee 0x8bc0e481a51dde 0xabc0ea8ffc84d3 0xbde6448ce2855f) (w 0x20ac6448ce306bd 0xe941578c3d189a 0xf2c4cd912b075a 0xb447083c90652))) (q (q (w 0x69427c8eef0eb2 0xabe134822f0392 0x3c66080991455 0xdb470d8533029e) (w 0x1e4c38c832f0a72 0x1934719924707ea 0xb417c81590e6a 0x69427c8eef0e42)) (q (w 0x9a411a822f0392 0x25f419483fe846b 0x8d415789511282 0x69477781c9005a) (w 0x252a117c269045e 0x249a11ac97106f6 0x16cc8688535024e 0x24bc086843f07f6)))) (q (q (q (w 0xabe0e38be284d3 0x240218dce3124b1 0xabc18d831f9c62 0x390416c823504d2) (w 0x72401683290f26 0x239a0d2c22f034a 0x135c3c8822f845e 0x411c11741a5834a)) (q (w 0x8446c541a5834a 0x3a3c68089eb083a 0x8be720864d07ea 0x15c22b8b7f03e5) (w 0x9349128b6d0782 0xbe43d3832919da 0x1c8c32681a5005a 0x375a02bce410bea))) (q (q (w 0x1074720864d1c3a 0xbe4391879d065e 0x8d60e48159005a 0x9a620d86d913a9) (w 0x43a416cc2f514e1 0x8d41348be9001e 0x384419782a301ce 0x390402b879d2216)) (q (w 0x56439a87230bea 0x19340e4802d05f2 0x72406688e680af 0x239459f89a8819b) (w 0x19341fa80cc81cf 0x8cc36c842c819b 0xcbc06685ef0c72 0xbe40e481590f3a))))) (q (q (q (q (w 0x193439a8e33005a 0x3343268c66819b 0x9a60d287a6846b 0x65438f8b011a85) (w 0x1cd40788ed301e6 0x27cc71888fc8547 0x1454734854d0336 0x374c5d2829b0546)) (q (w 0x9a41ca839f11ce 0xf54066823507ea 0x193402b81c9005a 0x1cd416c800b1c66) (w 0x2972066c43f09ea 0x1cd47f485171da6 0x3e244ab423589ea 0x69447881c91de6))) (q (q (w 0x8cc7114269805a 0x9a2151c64d091a 0xa8c17ad235226e 0xbe40e48159065e) (w 0x2dea151c64d005a 0x5e4535819b01f6 0x1a848fc829b20aa 0x23c427a87351ba6)) (q (w 0x74416740fb834a 0xf5c07d895912ca 0xe541cf8cd916de 0x8d4151879d0652) (w 0x15c21f82d9019a 0x336719864d0e6a 0xa6c535905511e1 0x239c6e986a123f2)))) (q (q (q (w 0x30a45b783f902aa 0x1e741948395073e 0x1cd40d281c902b2 0x3ee0668e330c9a) (w 0x35ea0aac2692469 0x74632685ef0db2 0x1e9c0e883f505e9 0x3ec7198057034a)) (q (w 0x1b643d341d18c9a 0xf142179283034a 0x38cc1fc800f0132 0xbe407d832f019a) (w 0x7240ac864d005a 0x8cc558423583a2 0x74411a86390426 0x56406680fb065e))) (q (q (w 0x1cd401682f90392 0x2fa451740cd8c9a 0x1e9c2f783290902 0x38cc0668e1107e2) (w 0x33632681a50e6a 0x47e41948e5b145d 0x193439a8639052a 0xf5444940fb8bde)) (q (w 0x8cc31c41d18012 0x1c940e88a2f046b 0x193439a8057019a 0x14cc2dc8152852b) (w 0x2c21f815513da 0x120407d82951af2 0x5642f78d7b0d42 0x1c940e887070392)))))))) (q (q (q (q (q (q (w 0x1cd43268057019a 0x55632682f481f7 0x256409a84df2241 0x72439a8dd312ca) (w 0x25943f2895883a3 0x1a841c08268852b 0x18120e8c64d03a2 0x19cc0ed8df70df2)) (q (w 0x9a4194899484d3 0x256c0e889370532 0x23c414a8409044a 0x15c1eb83f5034a) (w 0x2c720e8c1c9005a 0x2b8c49c82990ce6 0x255c4b3810d0ad2 0x23c414a81d1044b))) (q (q (w 0x1c9407d83d707ea 0x6940e4802d019a 0x2592066c0570812 0x23c40e4802d044a) (w 0x3a1401640fb834a 0x102402b80fb0392 0x16e471888fe81f7 0x74601681c9087e)) (q (w 0x72421f85b91e15 0x16e456a4225805a 0x8942e68569087e 0x162c249847f03a2) (w 0x3ec1fa85331af6 0x6940e4802d0e6a 0x33438c80570c9a 0x122c87e863683a3)))) (q (q (q (w 0x49c326802d05ca 0x1cd41fa853313da 0x3c72c927c844b 0x15347898e0101e2) (w 0x27b42998225087e 0x1c64326873507ea 0x399447242698e0a 0x2204474429591ce)) (q (w 0xa5214dc02d11b6 0x33606681d104d2 0x23c20e8c1a511e1 0x39a066c1a5019a) (w 0x3fa4080926507ea 0x115461a42699c6e 0x16fa14ac3bf24de 0x8cc71d42a3993e))) (q (q (w 0x1c940aa82cf891a 0xbd619480cd0e0a 0x13bc71b810101cd 0xbd40e48099001e) (w 0xb3c0aa83bf1126 0x1cd432680cd0652 0x10bc26287a681cf 0xb3c0aa83bf01ce)) (q (w 0xca4066864d034a 0x9a2073c2f51c66 0xca406681c9077e 0x234151415585ea) (w 0x38ec4f685330132 0x1c640aa80fb07ea 0x33421d84390e6a 0x27456540e781ce))))) (q (q (q (q (w 0x22cc0d6838882ab 0xefc1ab815582aa 0x193401692351276 0x72407381d1019a) (w 0x9a606682cf0652 0x27b42998d511d6d 0x1c6406681a507ea 0x1c1419487351c66)) (q (w 0xefc0aa426984d2 0x24ec1ab826901f6 0x19340e480e70652 0x39e01681d1019a) (w 0x39c02b829b01f5 0x15e0e884090532 0x356c2498b770b99 0x162c2df814f001e))) (q (q (w 0x38ec0578295009e 0x1cd402b83f524aa 0x33421d84390c9a 0xcbc47380e703a2) (w 0xb417c815901ce 0x3a1447240578392 0x13ac112843e815f 0x33602b8f59052a)) (q (w 0x3364119871924f9 0x7240ac8af3065e 0x3346bc802d05f2 0x15c7ac918d045e) (w 0x39e326826b07ea 0x39c382823516dd 0x3d648c680cd1af2 0x1cd413583f5045e)))) (q (q (q (w 0x2392066c0570c9a 0x43462e40e79dc6 0x3ee4ab89671226 0xd34760900f0741) (w 0x4d426f899b2242 0xb407380fb11c6 0x474c0d288f10392 0xa643618f051c82)) (q (w 0x396c51783f10812 0x38cc38287350652 0x193402b80cd0f3e 0x33614c893480af) (w 0x13ac5cb8daf1fd5 0xb483481c881cf 0x23b207dc1d111be 0x23ca0aac7250f3a))) (q (q (w 0x8962538f931952 0x117c182911f23f1 0x17d43208ddb1c82 0x69401682f90e6a) (w 0x8be39283290f3a 0x386c480822511f1 0x4042758b9b001e 0x467456188da844b)) (q (w 0x8ce27c83d70a5e 0x162c1198e310449 0xb9439a8fe11aa6 0x13ac02b81c9005a) (w 0x8bc0aa87250652 0x157c54788e8844b 0x8bc0aa82251c06 0x20520aac1d109d6)))))) (q (q (q (q (q (w 0x495c46d422586b6 0xb40ac832911c6 0x8be0e4805702aa 0xb417c82670c25) (w 0x19042fa872300ae 0xca42b48ddb181a 0x238c117815503a2 0x492207dc0fb02aa)) (q (w 0xca401681c900ae 0x239c3cf8e4080af 0x38c446c405780ae 0x39e07385b502ab) (w 0x72402b88e711c6 0x39c0e44057805a 0x266c47140e7805a 0x237c1ab80e703a3))) (q (q (w 0x694478802d0392 0x239407d88e700ae 0x15c74281c880af 0x21f440a402d805a) (w 0x15e17289db14b2 0xb4073cd8711d5 0x259a07dc8ed11e2 0x25420d2c9010b6a)) (q (w 0x162c016894f1452 0x25ac51489688393 0x32ec5c3422f8b16 0x8d62c082339bce) (w 0x1411a8e851191 0x1c2c3878737045e 0xc8c196874311ba 0x1c843c881c90cca)))) (q (q (q (w 0x1b0207dc02d01f6 0x8fc0e789df0b6e 0x3eac1bf8c15013a 0x14543bd8a0f1d8e) (w 0x1a441ea41c98b02 0x2346df8dc31d52 0x293420385d70012 0x1c3c0e48f01090a)) (q (w 0x27843a1870b0e1a 0x1984196802d0e42 0x23120e4c79b0646 0xd349198abd1336) (w 0x1fdc121834b053e 0x724478832d0c1e 0x1c2c729832311ba 0x198475487430e22))) (q (q (w 0xa5c0468c1500be 0x3ec36182990f36 0x1bc411b8612845f 0x10fc2d88559045e) (w 0x1d0c38684cf07aa 0x23475480090f36 0x290a117c0fb0cc2 0x116c52386f1051e)) (q (w 0x3aa460a822f0782 0x1e6c330802d011a 0x1b0c14c81c9099e 0x162c4f7422f81f6) (w 0x1b0c14c81c911e2 0x8fc4ef86a101f6 0xb4117837f182a 0x3ec330879b1ca6))))) (q (q (q (q (w 0x305411f8bda845f 0x10e4242848b1af6 0x1f5c21f4235899e 0x8bc0cf85ed23b6) (w 0x19843cd8235099e 0x343c526422f81f6 0x17b48ed87d722de 0x1a7c6f64235899e)) (q (w 0x23c211bc28f049a 0x1b0c14c81c91d76 0x8d40cf832311ba 0x19843cd822f0e46) (w 0xa6446f802d01f6 0x3aa2117c0fb0d86 0x133c3778a47047e 0x8d411b86c0846b))) (q (q (w 0x12144fc808d113e 0x304488c870f06fe 0x724117872513c6 0xa643cd8661005a) (w 0x47920e4c0fb0d86 0x198460889490646 0x72419688c70f36 0x38c447c40fb81f6)) (q (w 0x237400289490b6a 0x251c19688c70646 0x10fa07dc1c901f6 0x160401b8fc92456) (w 0x23aa01bc8f10f22 0x53c29b41c9805a 0x497c886422f89e6 0x1cdc844423591e2)))) (q (q (q (w 0x8d439087910e86 0x29490288e10cca 0x29a446f423591c6 0x8de194855f014a) (w 0x8fe0cf90510b4d 0x8fc1c483231841 0x443411b832911be 0x8d401b80fb11c2)) (q (w 0x439201bc8e101f6 0x2de26283c1016e 0x34f207dd101151d 0x25c19290f30012) (w 0x3aac1e18659005a 0x8de39b8b98846b 0x15f43958fd30a29 0x1a6c3bd423f8ea2))) (q (w 0x16c10c42678efa 0x8668fe851080b7 0x470a134d097080d 0x19e4095426b8876) (w 0x15f4135412b8ce6 0x52b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,712789),(3,88521356869648),(12,2951623180726640427013),(17,139102516093015),(22,2040039),(23,116561655931021),(25,604184865318429938479321612437),(27,136904298537032),(36,9335079439123485098071),(43,37781145733483925388730393),(45,126455112851607),(48,1139537711398125655),(50,8523332621290513662121),(52,218258896773124),(55,382828509992763397),(62,5192923329948073348983536458399903),(64,9076798001593970114598),(65,435807790236709231395010084996),(71,5903647236803349586053),(72,761188611106349190),(73,37782068102207860119961625),(75,110511187443849),(81,62871669612198455084646532),(82,16711491636),(86,9445746396615620960409),(87,14361731097),(88,53199193144132843315757192),(89,558512881160347732),(90,10604224599),(91,8892375604549394178217),(92,761947),(96,549707643026093256057979797638),(98,508966138433347621),(102,1121506265894813760),(104,106113677393950),(107,563003285842878544),(110,4612194975765567291396),(111,116561655029832),(115,15436062833),(117,1270064574955216919),(122,609140252142318315476731732115),(125,309519165702374333741468598316),(126,14161494171),(127,4787215711312250152694669966196900),(130,37783101327077308130345006),(137,3099161102320341663748),(138,563003285440143392),(149,802222928558244474498941788230),(151,15091224628078475214873),(153,463922444504342535),(158,3557154857),(160,30831335034324838550716456),(170,10603634713),(171,47832111587335),(182,279804675233958490004753891332),(184,9335079445721427542209),(186,4990022472863264430258459691393032),(195,139102583201876),(197,864777999537676313),(198,77380587633871626241056929),(199,30829748447690867352076294),(204,68727060881502),(206,67103020796430335752716433),(208,9445872497405053116589),(210,8412728730129971986462),(212,86871083065377),(220,106113677860894),(228,2039910),(232,116552259510297),(243,88255274414892394825711620),(250,14362542133),(254,1013423726283399303),(258,12953395252),(263,508963388580765721),(266,508929300297293832),(268,73752924596189917716562126),(274,14610384289870383587374),(279,1108007568553533587),(280,40878629223165041525382561119007465478),(281,5192923331761572848956760110285001),(282,616563358463458155200527933588),(283,1121520016971980998),(286,139104865656919),(287,9335052420825128517766),(290,122105677245192745599516722),(291,33852062992223840661471248),(293,220455974060076),(298,62129319518230),(301,68727664549933),(307,633901773896658347768967299244),(308,569519521350397852855865434266),(309,77380587606847829990670555),(310,633897844408075202315341512864),(311,56630687506454),(314,112162870763652),(315,70126147164347284642439316),(316,15905955972),(321,68726322372661),(322,3355828239),(325,596759038729724023150615363765),(326,19647295310230786880356356),(328,9335083949869669720237),(330,77380587606847829990662357),(331,12886466718),(332,136902150586440),(342,8449568166842304110745),(343,9445746393866707673247),(348,1139543211977121952),(352,247607655115492799819785846790),(353,106115355779241),(356,139100905013300),(357,1139543212245393585),(360,102266461036689),(362,4612185974616713928748),(364,74357940935334443680751763),(367,72845197092181738700021895),(368,37178011155901248191430686),(372,29139474259987),(375,1819489987679658030),(379,217709812482107),(398,1139534415212847257),(399,1026907583170387993),(400,508963389251969097),(413,4094124054),(418,8264952076524132671509),(419,74357940935341041152909458),(420,563017031214342189),(432,4575067281746565644332),(433,53881573187643),(436,76472860093842898354847876),(437,9335065929424517562561),(439,1753173),(440,138551351550132),(441,2068966730215651793863039443591174),(442,8302025743298779676831),(443,106115691282591),(446,66800826099900788803485832),(447,1035950524204638342),(450,9445872508950931841197),(456,633898146455071686178689769631),(459,12684894273),(462,33853944789827131569438764),(468,68724644716614),(471,4169419077551936315397),(473,981899631423725713),(475,33853944789827131569438781),(476,8388993063),(498,34155881083305463906639880),(501,76473118411316922678583449),(518,1842001386330562566),(521,6612318096553315727870111797805062),(529,66498779337650835523969156),(532,79171347292193),(536,1139527817539190980),(538,9335137994716412026945),(539,224306412503116),(548,68727664648261),(551,74357830281905344559308966),(558,37783101282028116576337973),(560,1121513419298078868),(561,131957302001805),(565,8389271631),(566,97926681115942210632744964),(569,1463717709329129476),(571,62129185734692),(572,4058707082415199346758),(573,62128246087753),(577,391853302507372569),(584,6308880431),(599,34154552719551230541750276),(600,831929559901807477600748306448),(628,14351972260597132320786),(649,120960574849172),(652,5192923331459341358028704313942216),(653,9445872506202152935572),(657,454903699236659205),(658,1108007568553976006),(659,9003056068993060839629),(666,122060220711062),(669,1013428127551529110),(674,11342651444),(675,3542193743102302847003),(682,74357203016031898994720918),(685,3542193746401240399948),(695,2535581003922877761965156278419502),(696,1567320846489067604),(697,2662693),(698,134705074331846),(699,74357830277398995616235721),(712,436899197338517535),(717,436893149621911583),(720,8560226109437932355718),(723,79169199546393),(724,9076811512392852299977),(736,4990022472861050915551807011364884),(761,213861857525859),(766,4501496501875354517541),(771,2515293644070521430996967477510202),(772,486444289657118765),(774,16710434840),(778,1062977070777794724),(781,3355828265),(788,3800484196624749502471),(789,60480052338695),(790,1108003719926767639),(791,1787958190802116614),(792,1121528813736173783),(797,1026937826452086931),(813,9445872506202152771745),(822,1044949476249731207),(827,72846340956972236735357093),(830,119687825511375798970826793),(832,68726255534125),(833,37480832969673354212917292),(835,56631425908743),(836,13429788191944442880044),(841,138003139313814),(850,508963389318750249),(875,711652314142883973),(878,9445872502353862172860),(900,1153060608666992819),(925,216195324652363781),(927,68725651431484),(933,68726054076475),(938,34155733500347324243025952),(945,5838782489),(947,68726725247036),(948,563000534513369133),(955,77380587570808036982833302),(958,1153060608667254972),(960,382838957232504857),(965,59847953106111429574983815),(977,8892371093253319286929),(981,213856219611140),(982,1751914000486121476),(983,216055242866692),(984,218254266122244),(985,563000536661000252),(986,213858904293420),(987,3285263),(988,222652312633348),(989,3318039),(990,224851335888900),(993,18777313057047181392524342728432074756),(994,76473450488747290592059524),(995,33853944789827131770781740),(996,37782953708079925550268453),(999,88520953937936),(1000,3099323249499515797510),(1001,3252501),(1002,67076719501344),(1004,65894131933376791251583111),(1006,3252503),(1008,4949474988141352817614555041833096),(1009,3350807),(1011,16711360552),(1013,8188207151),(1014,2140020493476518051844),(1015,3350811),(1016,70126147029208501911461908),(1018,8855121755854621450264),(1020,3318049),(1021,3350817),(1023,3219749),(1024,3252517),(1026,486445391383535689),(1028,3252519),(1029,3285287),(1031,3350823),(1032,27203930345656096844718101),(1033,216057927548972),(1034,217707194990636),(1035,216060075294796),(1036,222105241501740),(1037,224854020571180),(1039,8302021238599640678559),(1040,18610672678221916912980718385530798089),(1041,3285297),(1043,3350833),(1047,218258896633860),(1048,17594266624020),(1050,574473397349116151990498689177),(1051,3252549),(1052,9482761497892609007681),(1053,3318085),(1054,13429734148748914237484),(1056,3252551),(1057,3285319),(1058,3318087),(1060,220458121805900),(1061,222657145061452),(1062,217709342736460),(1063,14942268070955837972498),(1064,14647120165776485146642),(1065,14757823148216879308818),(1067,9445818460806795624557),(1068,3318097),(1069,218259904036963),(1070,15052948535398095282194),(1071,224307217989731),(1072,216060880781411),(1073,508966136890007593),(1074,563017030140862524),(1076,302088200883787143912926838834),(1077,3318109),(1078,9003096605238333579460),(1082,3318111),(1083,539804728798110070748749037703),(1085,10219933115482406223945),(1086,119988027657779468155691029),(1087,3285359),(1088,7858875987482875699241),(1089,76472970819349935096955080),(1091,8892371098750474723463),(1093,1010196855121254340687550840876),(1094,959377234770149510),(1100,4464571486330379632665),(1101,138542827675701),(1102,18135842856281024290144260),(1103,8892362091552025682056),(1107,77380144848943670346965168),(1108,8302003220352572375190),(1120,117658347577367),(1121,7584096335),(1146,41211057936376537495746527605822447687),(1157,68723839246377),(1164,76171440408285519812329668),(1166,77379554481079565960872095),(1168,711647907639640072),(1169,1013432526336352460),(1170,1121512861085368344),(1172,16979533911),(1173,116004651442196),(1174,17593863946245),(1175,1153060607929049303),(1176,9445746393866841956512),(1177,9297969744653746610197),(1193,8781690632659889864870),(1220,1040453574142926980),(1222,134702322122872),(1223,7584145430),(1224,463924093772251215),(1225,1024094),(1227,563009333223923780),(1228,770131),(1229,46733271146521),(1230,463922444504735766),(1231,382835107532316694),(1232,8389402655),(1233,712723),(1236,47830903496724),(1237,8188207207),(1238,141304224686144),(1239,508963388110741521),(1241,1007638),(1242,770070),(1243,123710025072799),(1244,571996308160244828022447947910),(1245,434198),(1246,5838905375),(1247,418877101442629640),(1248,40134322102279),(1249,8389361724),(1250,73751411787513494880026761),(1251,87421443301508),(1252,9002970490153102114949),(1253,959382182841196677),(1254,14610384306913283522592),(1255,8744711522236567945300),(1257,9297884160865784561694),(1259,1013430326977274009),(1260,9150310206077084893214),(1261,562979093835259945),(1262,29017724957496355706208286),(1264,1139547611097530583),(1265,1153058410315186389),(1266,30829748429675369062522886),(1267,454914145604149284),(1268,495452590437032015),(1269,1040457422434017446),(1270,1040449725517078678),(1271,8389509214),(1272,9076811512392851906713),(1274,68723839295520),(1275,62129319952425),(1276,9003024534998502449353),(1277,1024110),(1278,1013428127148531847),(1279,10268639272),(1280,16846086294),(1281,25993786824731230134648836),(1282,12953264168),(1283,10268180520),(1284,3557064724),(1285,3556843525),(1286,1013427027905683604),(1287,9445818456959310438560),(1288,901171),(1289,9445872508951536042172),(1290,269901457077455982749745725444),(1291,3320765255823988736044),(1292,508960088569225241),(1293,76171329655755785862004884),(1294,9335178524913699397813),(1295,9445872513898734166197),(1296,15053106167432971141196),(1297,1139531666433941652),(1298,454903698095767557),(1299,25692551701197325070286852),(1300,7584145502),(1301,1044947826982305928),(1302,9445872508950931939516),(1304,39216871107069651019518920144669016232),(1305,27808430148951556166459412),(1306,292758167182581782),(1307,1013428126947205273),(1308,122060220711091),(1309,770099),(1310,1139534415481462938),(1311,9335137992517187403981),(1312,46733808001044),(1314,72846562326919316090921136),(1316,9002993009801110864020),(1317,328785314934104086),(1320,3542202755249963958348),(1321,118207768879236),(1322,252565763055637102942576877574),(1323,117110136283270),(1324,4026966036),(1325,117661972824128),(1327,959350843269759108),(1328,117108257235078),(1329,7933005262641651941521),(1330,8389492796),(1332,68725651284021),(1334,8560320698775009566884),(1335,117112150016204),(1337,614092012816013650552181563409),(1338,9187478466036428349572),(1340,563011532918104124),(1341,33854018585810625662386222),(1342,1153060607929049247),(1343,770086),(1344,508967237811183693),(1345,53330676416543),(1346,900803498021822473),(1347,2292135137996457148764911801876486),(1348,623995533130310267332200071364),(1349,139100905971886),(1350,9335137992516583399625),(1351,68727060865116),(1352,132506252427473),(1353,247606143699950350403966803974),(1354,4026966052),(1356,9335097462319832735945),(1358,7382818854),(1359,434214),(1360,1769943792292634630),(1361,486444291267928137),(1363,1787958191271911447),(1364,436899746289295377),(1365,8389492828),(1366,54431530385428),(1370,508960090381426720),(1371,633901471333153050184327495884),(1372,62126769381408),(1373,11879637126),(1375,436895898602676297),(1376,508960089106333704),(1377,4169401049959085973529),(1379,563000534983155732),(1380,360328107062009881),(1383,563017031214440493),(1384,508960090515644448),(1385,1139533859148005463),(1387,508960090515308561),(1388,130300517498972),(1389,454914145604223049),(1390,16712114228),(1391,9187541525778134745284),(1392,1368117),(1395,37783101318059662709833774),(1396,74357940935341591244529842),(1397,454914145604149268),(1398,563003284902903825),(1400,328785314934104084),(1402,454910296508121096),(1404,563017031214735452),(1405,328801260268757017),(1407,436871705521209361),(1409,307038449625372706996845379616),(1410,122105234316143551899140102),(1412,33854018585804027250221100),(1413,7382818857),(1414,277332120254906584634660798468),(1415,1819489987478298665),(1416,463926289976598566),(1417,81919790981188),(1419,508960089106333764),(1420,46732801245209),(1422,563009333223923732),(1424,67627213692996),(1425,954875284611965093),(1426,88512363921416),(1427,125352715100269),(1428,454910296977907782),(1429,851279296895164548),(1430,382835108740366361),(1431,1139543212379906212),(1432,56631627399209),(1433,8191322753158515671172),(1434,382835107532316680),(1435,8855337914892839886880),(1436,382835107532365849),(1437,130300517253180),(1438,1958013),(1439,105559626096665),(1440,279801652587471652243129090089),(1443,25995041442048713005711384),(1444,2550390809),(1446,4021822604766240997454),(1447,463924642991120452),(1449,3557081110),(1450,8560320698775009263749),(1451,1098995421160382485),(1452,139103053717710),(1454,5839044630),(1456,1031445275242299525),(1458,131945757810729),(1459,16711360564),(1460,16712114300),(1461,76473007717344430653874309),(1464,25995041306914332415795206),(1465,1787975784867209222),(1466,33854018585804027250196524),(1467,116556621946973),(1468,1108007568553975958),(1472,1098996520874180756),(1473,50583239565331),(1476,77380587588826834210037908),(1477,328789163828887577),(1478,1035942826683719814),(1479,9445746392767196111008),(1480,72845455265533977341075592),(1481,62129319952454),(1483,1040455223410835663),(1484,1108009218089869510),(1487,563005483926495240),(1489,9445818456959310045329),(1491,4095641104608263618604),(1493,60480052314153),(1494,62129319755817),(1495,8389320735),(1496,62129320009798),(1497,62129655570480),(1498,1040449725516685447),(1499,3726625148993387438105),(1500,9445872500153832251552),(1501,563012081533165641),(1502,9445746393866908729503),(1503,9445818456958974943392),(1504,68727060865084),(1505,9076870067985173766183),(1506,563012082606833700),(1507,508946894630821896),(1509,596756921412191515098672783505),(1510,109408319979558),(1511,9445872513900143747260),(1513,959382182505652377),(1514,98531513046213137300832328),(1515,968391031027835033),(1516,9445872500153832145056),(1518,122060219932713),(1519,9445746393866908999839),(1520,8892371100950437871782),(1521,9445746393866707402911),(1522,463918595878494230),(1523,3579051198604076458009),(1524,74357498236005668173193351),(1525,56631627399206),(1526,9445746396066267529375),(1527,9335151509363249086587),(1528,76473561092628545058742366),(1529,247613700556333164107648778244),(1530,8855391997672062066729),(1531,8892371098750474584199),(1532,8855337954475728314409),(1533,8855337958878606925848),(1534,9445872500154369015956),(1535,1153045214429700129),(1536,139101174472878),(1537,9445746396066402181280),(1538,9076838540037124833374),(1540,76473450452700903064961188),(1541,77380587570812985120686244),(1542,15905824860),(1543,9298185943824139460677),(1544,1153058409375523029),(1545,68727060570172),(1546,8892344063958369771656),(1547,1567320846489067599),(1548,9445872497405590012092),(1549,1121518367436062918),(1551,1824004580007124998),(1553,9445818456959444811983),(1554,508966136420106257),(1555,454896551270432809),(1557,4612194980714644938793),(1558,633901773675301931280441508016),(1559,15053106176229332672544),(1560,1466390),(1564,3136320334185749331972),(1565,508960089106317320),(1566,3136275284443231625238),(1567,508963388110798895),(1568,508960089911697440),(1569,990909030104334517),(1570,9076766467046702309459),(1571,382843355748802580),(1572,106115355779217),(1573,62126769430560),(1574,218254736023556),(1575,22542136057863),(1576,62129320009769),(1577,563003286044188752),(1578,3355697177),(1579,794715),(1580,1837530776884428881),(1583,35737282355232),(1584,2361457992901419450412),(1585,968387732626989209),(1586,60480052568105),(1588,6308487193),(1589,3468393252709913182252),(1590,37782916814587380084842549),(1591,436899747497435216),(1592,68725651234869),(1593,8412584580857035210768),(1594,9076811512392852275335),(1595,27490005491733),(1596,6912786473),(1597,73751411787505789170819093),(1598,37480722248671019093557292),(1599,490942942623146004),(1600,901179),(1601,27808430148951558582378502),(1602,1842018978986401800),(1603,37781182604447477131264004),(1604,217709812637772),(1605,15435374631),(1606,8892375589155761168519),(1607,8187682863),(1608,436895898267099168),(1609,1108009218089869447),(1610,204819),(1611,53332421550112),(1612,382846105198592005),(1613,1080994217999442092),(1614,50583642480708),(1615,968361341193601156),(1616,1040453574142976132),(1617,25389360857959905070563332),(1618,623995533130310267332200112324),(1619,68727060684848),(1621,307038449662306733038871625760),(1622,711630870041600041),(1623,1826938),(1624,9002970490153102155909),(1626,9076798001593969721415),(1627,7382769695),(1628,7674777890300112208007),(1630,990909030104211589),(1631,1004420928229703839),(1632,122609976574111),(1633,6308634671),(1634,1007654),(1635,53330676416537),(1636,118210990497894),(1637,118210855485512),(1638,9445746396616359248032),(1639,1841994790200295428),(1640,37783101282032515427893269),(1641,83022926913668),(1642,3726625152843020312601),(1643,56631425687559),(1645,118207567093831),(1646,62129655570512),(1647,56631627382820),(1648,27490341085209),(1649,770107),(1650,9445818463005818880122),(1651,454917444675936324),(1652,77378373745322217581052063),(1653,33853465129440271045066768),(1655,109408789782626),(1656,463926291318824992),(1657,134702322122836),(1658,68725651152941),(1659,8389255239),(1660,401455),(1661,68726255427661),(1662,68725651284027),(1663,1769964133593341970),(1664,1071983720276877513),(1665,1040453574143418569),(1667,60476293955598),(1668,5192893615155299808378178881724585),(1669,382828510462550021),(1670,56630687899673),(1671,981902929958609095),(1672,483366),(1673,32946327961800135946682374),(1674,59380540940324),(1675,14942268071505056833607),(1676,9003002018100078477460),(1677,563017030409297997),(1678,30528771529027799841030148),(1679,1085494519158989007),(1680,463924644199129120),(1682,463910896545333273),(1683,22542538678277),(1684,17594266624008),(1685,1639378441399312433),(1686,59380540940356),(1687,475422778704764485921533329460),(1688,55531578957860),(1689,6912548886),(1690,8188076111),(1691,53332488224799),(1692,77380144655278989489987729),(1693,1040449725718405270),(1694,574473397090807682966138028164),(1696,1826941),(1698,122060219670551),(1699,9335137998564702724284),(1700,55531042119757),(1701,3394583761165180215321),(1702,8560329699926614810760),(1706,55528894308372),(1707,138553499295951),(1708,9445872508951535780027),(1710,74357129229057800495366290),(1711,70126220933327874010955926),(1712,1108005919286091926),(1713,222657614962764),(1714,222659292700748),(1715,2068937015120757474300021983723524),(1716,7933059317931674083358),(1717,1826854),(1719,2064478),(1720,56627600547865),(1721,131945757745184),(1722,968391031363379333),(1723,1040453574143320214),(1725,70126110207823587592184006),(1726,35736879628305),(1727,117111143178387),(1728,56628070391844),(1730,7674750867053080666247),(1731,8389533799),(1732,1040453574142902404),(1734,25691813696313194063241222),(1735,436892599463739424),(1736,549493036985049138),(1737,9003096602489420095684),(1739,131406069620886),(1740,2535578526833688868117143112482836),(1741,6912622639),(1742,8855513641600037798089),(1743,255033179362054345897000714244),(1745,8302021239699487768724),(1747,88255311515560969450618884),(1748,454914145603756037),(1749,4612172442925298786324),(1752,33853944789819433645621292),(1753,436900845800595473),(1754,9445818456958840709280),(1755,59927746158624),(1756,1139542655241158743),(1758,905307647540011140),(1761,9445872513900143747292),(1762,4612140911129562128406),(1763,130298906689604),(1764,609136020496080754009288392838),(1765,968384431474663519),(1766,1783487578738401321),(1767,11953940565911451246596),(1768,1085494519158710445),(1772,1108003720128938134),(1774,62128715882575),(1775,37480832969667857997201445),(1776,37480869804610860333277257),(1777,53332488495135),(1778,1098999269787607236),(1779,1031445275242807497),(1780,508946894630887441),(1783,1108009218089869462),(1784,8302025743298712903873),(1785,9445818456959444656288),(1786,52232909922324),(1790,68726054076466),(1791,9187491980684071280800),(1792,1098999269653364869),(1793,1121517267790217349),(1794,436884899660742676),(1795,69219231389185426411004063),(1796,9445818456959444811977),(1797,8892371100951109099721),(1798,12684107808),(1799,76473450434700800018350225),(1800,9076883578784056991945),(1801,68009715161149554038136982),(1802,8302025743298712903840),(1803,8781695141207789461705),(1804,508963389050642505),(1805,1040449725516734599),(1807,120960574726291),(1808,1031441426750709908),(1810,626470506219336877185846263984),(1811,1139534415078768788),(1812,1139547611097391305),(1813,1108003719927685270),(1816,3557023769),(1818,9335174021313602404500),(1819,1098995421161300116),(1820,77379997225459182223335584),(1822,67076786634805),(1825,1031448024021835924),(1826,1108007568553951367),(1827,1080994217999245484),(1828,999917328669024391),(1829,999917328669073543),(1830,1121518367436087431),(1832,74357461301979076927676551),(1833,9187577559523157352663),(1835,9335137996365948010660),(1838,29140346839060),(1839,9335174023513430990996),(1840,9335137999112780685444),(1841,35736879620113),(1842,8389402711),(1843,1139528917520589001),(1845,8560329692229227577479),(1846,1153045214430617760),(1847,138003609215111),(1848,1108003719121936531),(1849,35738154688537),(1850,1031445275242733716),(1851,8449599694788474871961),(1852,1031441426146295955),(1854,77380587539285588571758798),(1855,1153060607123661005),(1856,9445746397715199697049),(1857,633898146196781231554717909152),(1858,5838905369),(1859,9445818456958840340639),(1860,1135039063399170237),(1861,508967236401635369),(1862,1040449724912705683),(1864,9187564039926906609817),(1865,8892362086054467592393),(1866,463918595274252313),(1868,64987400661665223802036359),(1869,74356981655105213906362518),(1870,1139547611433148617),(1871,990910129817165977),(1872,1031445275377049801),(1873,1108007568822427798),(1874,9335137994715606622356),(1875,4706086068968265568331064403099785),(1876,8892375602350102446216),(1877,1031441426146336915),(1878,130299711848496),(1879,55529364168745),(1880,9335137994716412084412),(1881,1008928926910234782),(1882,77380587593332631518183569),(1883,123160269267102),(1884,9335178535360133562461),(1885,68723839246368),(1886,71637415128354257066598598),(1887,292763115857379348),(1889,72241878047169870420320452),(1890,125359158239381),(1891,98966248267911),(1892,711647912471830561),(1893,1842018980395655174),(1894,563003285440069692),(1895,123709689569481),(1896,495449291566358576),(1898,77380144848943670346776751),(1899,215419098215602639894023913476),(1901,1783494178157273166),(1902,29319882602904070756810756),(1903,9445818456958974992544),(1904,237713202851810145945258303511),(1906,86867928686625),(1907,184665178586120209),(1909,1031442526463664276),(1910,139102919499972),(1912,28715161434176124608938005),(1914,9335178533710396661980),(1917,360328106927661061),(1918,24192007454724),(1919,9445854497302610878665),(1921,563012082607030340),(1923,508929300431577105),(1924,4575301489820795904048),(1925,954849988058718233),(1926,9335137996365679403184),(1927,9445818456959444263057),(1928,1139534415213011092),(1929,1121517267924459668),(1930,1837521980522930254),(1931,6912647209),(1932,454892702778163205),(1933,77380587593332631719485585),(1934,56628204609558),(1935,1153060606586691772),(1937,626471413245770012429454573768),(1938,463918595274121235),(1939,2271751207637107473949635981131780),(1940,4094124070),(1941,6912614447),(1942,3557154823),(1943,508967238280945737),(1944,563012081197359145),(1947,508962289807368260),(1948,508962288800735305),(1949,2535548814156867580247910194921476),(1950,27203967239142594794635270),(1951,563017029335531597),(1952,1918569481602930360324),(1953,1842018978516606982),(1954,712735),(1955,9076843046387409870887),(1956,53332421533776),(1957,62127776063527),(1958,563017030409134125),(1959,307043285955912527111399260236),(1960,563017029805154349),(1961,10256777042040268718098),(1962,122060220211335),(1963,8523427206779434082451),(1964,1040455223679312073),(1965,1787969185918369801),(1966,901142),(1967,9039863975001919627396),(1968,382851053470777349),(1969,3505273228957730586668),(1970,382838957635182617),(1971,123709689569425),(1972,1040453574143418566),(1974,53332622811168),(1975,9482747966750479745108),(1976,67101286662872519467475079),(1977,30829305680793252013326340),(1978,7584145478),(1979,6509813785),(1981,27203967239144242988359686),(1982,499943544405434436),(1983,8892402627796626940069),(1984,30225285519868054475153412),(1985,30224768984008543076139012),(1986,1013432526336262303),(1987,508967237542551600),(1989,77380587593335931865243849),(1990,549492486155345988),(1991,807167736395659413863899660294),(1992,6912647215),(1993,454892702778335252),(1994,86863633391633),(1995,116551789518869),(1996,954796109908557849),(1997,98531217821736868141146180),(2000,7449518127),(2001,67077793480751),(2002,67077793480783),(2003,53332488609865),(2004,68723436593188),(2008,1918569482702643314692),(2009,83568588398613),(2010,13503521126143398363185),(2011,53330676514841),(2012,990909026278645893),(2013,990909029500002437),(2014,8117526773515532419205),(2016,1013431426824708302),(2017,454892702644117512),(2018,9076870068535266394247),(2019,8892344070555909496992),(2020,9445746397715535339721),(2021,508963389251854384),(2022,68727060570165),(2023,37783433332423693793853471),(2024,436899746758729745),(2025,5071206582755589413970745469608070),(2026,9039904516195934159002),(2027,56628070391816),(2028,1071984270166507591),(2029,35738221912096),(2030,954875284611965077),(2031,5132053817309384835312979542450201),(2033,14647264289761727758386),(2034,9999712309),(2035,6308945939),(2036,1121517267790217412),(2037,1121518367771648213),(2038,35737349382169),(2039,11878801468),(2040,5839044633),(2041,1139534415213011140),(2042,1139534415213011077),(2043,252558206272996199300352745478),(2044,3394583752918373408805),(2045,6912925737),(2046,328789163828871193),(2047,55531914371117),(2048,1842007985816510510),(2049,240188478282967622498522669102),(2050,56631157776457),(2051,68726725238869),(2052,436892599463444511),(2053,19647000139804861551255560),(2054,486445391383273513),(2056,29139205824517),(2057,495452590168531017),(2058,34156176249234388490338350),(2059,454910297112125460),(2060,255033179472752825838554259477),(2061,2140029502324100751364),(2062,1842018981737922585),(2063,27204004159657834113449988),(2064,27203708975707365537128454),(2065,292766962805825557),(2066,14647174208971610841094),(2067,33852284353152725176074256),(2068,67077122302031),(2069,8389353559),(2070,3726625148993857298457),(2071,68725584339012),(2072,563005484866117705),(2073,56630956449865),(2075,382819713698390024),(2076,37936372719621),(2077,454917444138770437),(2078,76473450434700800018735264),(2079,12953264180),(2080,436891499951816712),(2081,3726683708984293662752),(2084,68727060930641),(2086,62128782958640),(2087,360328106927792153),(2089,1787951594671849476),(2091,62126769537065),(2092,68726725271643),(2094,68726724976693),(2095,2535603291982183741980529763196974),(2096,3099161103420054618116),(2097,62126769537069),(2098,68727060570157),(2099,62129789599789),(2100,563003284097769497),(2101,4575224926977527496780),(2102,70126147164364877029589126),(2103,68726725025851),(2104,52232104517700),(2105,9335178530960543686844),(2106,86865780940825),(2107,8892371098750877769924),(2108,7584145467),(2109,128108608659496),(2110,1040453574143418518),(2112,67627347927078),(2113,117661972496408),(2114,53332622712863),(2115,4575080794195117850668),(2116,1753300),(2117,9335174023513430991036),(2118,35738154868777),(2119,414377899861377029),(2120,508950742452011053),(2121,508960090515800137),(2122,53330676359185),(2125,1157557610485874752),(2126,222104771739692),(2127,68725852823612),(2128,67074571862063),(2129,1044962120431878238),(2130,12952436760),(2131,62126769250321),(2132,2619671858843062804484),(2133,46732801286149),(2134,62129655259183),(2135,8264852992934283845665),(2136,123616465476733266517180420),(2137,52232909922372),(2138,2515268884362967553689804870402126),(2139,441403896880578610),(2140,68725315878991),(2141,8187666471),(2142,3579096234047372976132),(2144,184661330094096391),(2145,26391030702085),(2146,10773348932546904498180),(2147,52232641372210),(2148,279805279438555332391464910852),(2149,136353804877944),(2150,73752555629771149290963079),(2152,9445746393866841890961),(2153,4575080794195117875246),(2154,1139534415615606988),(2155,1013398437112299536),(2156,224306680922183),(2157,490917101146767368),(2158,37480242588286357860892692),(2159,9335137994714801250492),(2160,7584071727),(2161,1157564208629153856),(2162,1085493418036633764),(2163,1008928926910283980),(2166,139103322218702),(2167,8389320783),(2168,40133852299271),(2169,70126184003803232857030790),(2170,1044962114592628775),(2171,3136216737647807332357),(2172,68723839246356),(2173,1112516666678870180),(2175,279807999890746490664421638197),(2177,3726688205987186515988),(2178,158883322904620),(2179,158473856150211718618959511568),(2180,508960090381033489),(2181,9003096602489420095689),(2184,722987208486467894123423760388),(2185,68723839066137),(2186,4575080794195117850661),(2189,72846562295392469364818062),(2190,8389042221),(2195,139101174472756),(2196,436866207963070484),(2198,436871705521192977),(2199,463924093771915289),(2201,8560226112736668975239),(2202,16711688244),(2204,1153058410315161801),(2205,125358688600164),(2206,454910295165779973),(2207,8560320698774204096645),(2209,62126769299481),(2210,4295295000),(2211,74357793388417197140197542),(2213,88255274563517779733061636),(2214,1139537163924217958),(2215,633901168695811224612172914893),(2216,1085498917339480236),(2218,9298172445675748294686),(2219,77380144848956864553672879),(2220,15435472937),(2221,309510702520629220342969499668),(2223,76473745654667421163258044),(2224,9187577559522687508681),(2225,1153045214564819104),(2226,633901773527669425848631042248),(2227,9445746396615621025951),(2229,3726625153942532038681),(2230,77379554472072366102151327),(2231,70126110248358183530209478),(2237,1819516376227160096),(2238,1031448024424554697),(2240,328789163828887559),(2242,71939388270291888180371598),(2246,8560302679977648242821),(2247,3394583758416736583686),(2248,328780366661976081),(2249,328798508603834385),(2250,1040455223410417796),(2251,8892393620049025999012),(2252,508967235126427693),(2253,238718270792957957),(2255,83569393803297),(2257,292756517445353489),(2258,217706725228588),(2259,62129789788198),(2260,15906611325),(2261,309519165997576291463540981806),(2262,3394583758416736624660),(2263,8781690632659889864743),(2265,212951378829067663806287773714),(2266,1153060608063275196),(2267,1237045),(2268,1736791),(2270,117106310848599),(2272,255033179362054345897000755204),(2274,2292135137996457094706871322853380),(2275,1035911480736030744),(2276,4027015194),(2277,9003002017000365113478),(2278,8560320698775479427205),(2279,14905261979071758606377),(2280,1040457422299799716),(2282,563003285440184340),(2283,139103322218580),(2287,309515538814257543411032080430),(2288,32989308690452),(2289,127558851682329),(2291,35737685041172),(2292,12080840791),(2293,68723033874452),(2294,81923415285894),(2295,127558851764311),(2296,1139533865389334624),(2297,16980295801),(2298,86871619854359),(2299,119860794851527),(2301,76473450434700800018342033),(2302,1031444175731146949),(2304,6510272537),(2308,6107619350),(2310,14631419981),(2311,633901773527669425848630968480),(2318,9445872508951536099516),(2320,382841706414252057),(2321,29319587400945798593454105),(2323,463926292795433001),(2324,1139547610023682263),(2325,9445746397716005118153),(2326,810731505945059460),(2327,105561505374261),(2331,8523409191831168762060),(2333,15089999637986056552494),(2334,77380587629366377950486741),(2338,30528919139015787901730852),(2341,4990005140187978568627219251593241),(2342,8412152194057900466201),(2343,1139536063473451095),(2349,564538440425052069116923682841),(2350,1237042),(2355,9002970478057132163219),(2362,252570296601189077407670534183),(2363,73752777026738178687090836),(2364,3173222815785440968725),(2365,3173222815785843671064),(2368,8560329703775375245365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2691592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6e24c85930b99 0x3632151c1851375 0x318a167c2090416 0x327c29a42f587de) (w 0xc6e1f78e98860b 0x1bec37c91031659 0xedc5554323821a 0x1d1c2b483a910ca)) (q (w 0x4212192c5990b1e 0x1cac68c436d8b3a 0xe561e1883486f7 0x23a1cfc4c9147d) (w 0xbcc46e408f837a 0xede2b185ce85e7 0xf263548c8f0da1 0xd4c1738bc11525))) (q (q (w 0xe121e5c7470692 0x4fc78e43858f2e 0xf361018762827f 0x10621f8c2611765) (w 0x34ea1fcc449093e 0xa1414443ff829a 0x47e08f88dc8807 0x48a187c30f11b9)) (q (w 0x46446e412385f2 0x46e08d88dc8233 0x2372185c30b11b9 0xc3446e41218242) (w 0x102e39688dc861b 0x237220dc73311b9 0x271446e441d8e62 0xc1e18388dc8877)))) (q (q (q (w 0x2372178c2f111b9 0x7ac46e436786ce 0x7be0f788dc83d7 0xcd20f8c1f111b9) (w 0xbe4197433585f2 0xcce17c8332865f 0x7ca198c2f90661 0xbe40fb41f385f2)) (q (w 0xdc617c837083ef 0x2372184c30911b9 0x2f4c46e445f931a 0x12365eb88dc88ff) (w 0x2372264ca8b11b9 0x33cc46e44cb98f6 0x137e31d88dc89af 0x237227ac9cb11b9))) (q (q (w 0x35a446e44f794ae 0x142e73b88dc8a13 0x2372286ca1f11b9 0x32f446e452b943a) (w 0x14be6ba88dc8a5b 0xd122a7ce9f11b9 0x44fc46e434585f2 0x156617c91e88aaf)) (q (w 0x18207fc0ff11b9 0xbe4518406185f2 0x164e17c922c8b1b 0x23722d8ce1f11b9) (w 0xbe459545bd9886 0x17566bf88dc8b7f 0x23722ecc2f91265 0x2dac46e45dda0da))))) (q (q (q (q (w 0x9de13b88dc8bc3 0x3b1a2f7c2f92199 0xa4446e460f85f2 0x18de4eb88dc8523) (w 0x3a9a145c28b11b9 0x499c46e463985f2 0x18f617c8d3c8c77 0xe52320cdd111b9)) (q (w 0x290478c42f985f2 0x1bf45964395876a 0x5e00b80150a0a 0x19164b0802d12b9) (w 0x2f52323c1312181 0x2772326c5f10d46 0x1d1c3c3899308ea 0x11ac67b84168c9f))) (q (q (w 0x1a7e62681668d37 0x1abe08790f70605 0x3b8235fcdf513b9 0x23d430a46d59bea) (w 0x1b4420b870503f2 0x8ac1d181d30ce2 0x85461284ab14e6 0x1cf415b8079178e)) (q (w 0x85610e84090d86 0x1b661158bc3082d 0x146236fc1092335 0x2f6466645198e42) (w 0x1447e47058f32 0x1cbc10c472391f6 0x1c64710421989d6 0x10bc02984f70bba)))) (q (q (q (w 0x48ea2eec5d5084a 0x46043dc472786a2 0x16fc30c472d8fda 0x14442898719023a) (w 0x1cc608e8b608c33 0x1cce7de8b991d9d 0x2e62392c72522c1 0x16ac80a47359992)) (q (w 0xbac51d87eb0c06 0x260c18a86f70df6 0x1e8419b474192f6 0x5343a08c151c12) (w 0xfdc4818535024e 0xe8c7e989fd1eaa 0x1c0438585110a2a 0x3d642d78feb0e6a))) (q (q (w 0x1cd675084eb0a7e 0x1548c286a11eb9 0x1c0428a80f1001e 0x16a41f781271f7a) (w 0x1d06275853b096e 0x26ec0938d4116f1 0xefc2de8e67130e 0x1d6e27589f90e02)) (q (w 0x1cd63a08735087d 0x334c21347418eb6 0x34ec1fa873301e2 0x28344fc87010e82) (w 0x13ac39a84c3077e 0xfdc6c28dd88e67 0xdd40e383328e6b 0x3c40078fbb02a6)))))) (q (q (q (q (q (w 0x1cd42de8fe9141a 0xefc27589f90e02 0x264c4c547418986 0x14e42c583d71726) (w 0x399c399874116f2 0x14e627589f90e02 0x11923a0cfbb14bd 0x94015842f0db6)) (q (w 0xae7e48b790b26 0xaa232ce671add 0x14e43a084650b16 0x27e42de87010e6a) (w 0x13ac26183bf141a 0x38047ea843e8057 0x16a45bc85930312 0x10fa0c4c02b09d6))) (q (q (w 0x38042c9853b1fa6 0xac27587010e16 0x11948db8b7888cb 0x27f427b89fd0b16) (w 0x3d5460a83368a73 0x13dc36dc7a107ee 0x1c962c587251c12 0x19d440b883f0c99)) (q (w 0x16ac2d1864d9a5a 0x1cd64c7897c8ceb 0x16ac2d1864d11d9 0x19344c789048c9b) (w 0x49c204851d0e6a 0x162c00783f70a6a 0x16f42d883a30e4a 0x1ccc75084eb0a5e)))) (q (q (q (w 0x3c40a9464d8a72 0x1934307846516f2 0x3a6a29cc58b0a72 0x193663a81531bde) (w 0x1c961fb853b1151 0x23c236dc6db1c11 0x391c3bf88ed0332 0x5f60be824f0682)) (q (w 0xa3c43b8df1039d 0x38548c286bd049a 0x5f42ae843f1d9e 0x14c402780550db6) (w 0x3804288800f0e4a 0x1934380870b0e6e 0x1ccc30e8ea109d6 0x3a8a0bec5390056))) (q (q (w 0x14ec21f85af08ca 0xac00685b101e2 0x13ac38091ca839f 0x93e0e7817d13fa) (w 0x23b2147c9fd09ed 0x6242f284cf1726 0x93c29283d7051e 0x14e40e7817d0b6a)) (q (w 0x31d4007417d8e66 0x3c0a687248313 0x5f40158fbb022e 0x31d4446851282fb) (w 0x13ac0be85150e02 0x3e42ae41cf8056 0x73c21f85af1d46 0x145438087030b52))))) (q (q (q (q (w 0xae275802b02fa 0x3f3a07cc1551179 0x23c20aac2eb0e8e 0x305421d834d1386) (w 0x53c2ba80f91472 0x3c42af8d0f0b66 0x15e421f853b028e 0x3e601585810afe)) (q (w 0x49c07c8d3311b5 0x15fc2bc843f0a76 0x10fc5cb88eb0056 0x13ac015857f0af2) (w 0x25ec547898281f3 0x3c0c4764147930e 0x361c4be417d8746 0x19d4514417d82fa))) (q (q (w 0x26040e7c9091316 0x3e40a383a302fa 0x53c2ba8eeb0a2e 0x14ec2d98b9701e2) (w 0x102428e843f1a1e 0x15e42c0855f09d6 0x47b207cc02b0afe 0x38840bec4271eaa)) (q (w 0x5f2127c4eb0786 0x27ec4c0417d8a1e 0x34b433988ec851f 0x102428e828f039e) (w 0x15d428b83a3049e 0x4614350814709d6 0xf1400789fd00aa 0x15d4127817d0a2e)))) (q (q (q (w 0x343c29d85b3172e 0x157c275843f1d9e 0xac2bf85790b02 0x2cf48c2414781f2) (w 0x145c1e2800f00aa 0xac2c0898702fa 0x14ec0a384cf01f2 0xfbc2d98575172e)) (q (w 0x319448f41cf89d6 0x13c60a828f13f6 0x3e4015858102a6 0xfbc29d81471d26) (w 0x27240074153839e 0xfbc2ba84eb02fa 0xac0a989fd02fb 0x16cc0a384cf01f2))) (q (q (w 0x446c02a817c82a7 0x3e401581530d42 0xfbc2d9853b099e 0x39240be4055828e) (w 0x3e401585b300aa 0x15fc21f8147099e 0x343a015c02b0af2 0x1a1202ac57b0b06)) (q (w 0x416444287b90a46 0xea45d387b51032 0xc54311820b05d6 0x32544fd86ad0632) (w 0x1e845ef40f99326 0x46e44ab4147899e 0x5f656e916082a7 0x116438b8fdd061d))))))) (q (q (q (q (q (q (w 0x284c5e790df1812 0x73e20e91270f2e 0x152442888710b59 0x3fca127c6ff0f12) (w 0xac6a38ff51cc2 0x1ec47b6884c851f 0x421a1a0c10902b6 0x15c422884b5035a)) (q (w 0x6c3418505082a 0x404478c8021002a 0x367c5d3885910d6 0x2964504825d1032) (w 0x1ab435586a305ca 0x1d3c3a687470dea 0xeec25a84508877 0x994065c46d0196))) (q (q (w 0x98e7ff825904c6 0x95c12f82610195 0x15c41318a9503be 0x219c42688330152) (w 0x1eac6cf87cb10aa 0x2a840ae815b0f62 0x1d3c21d810d0212 0x1a8c17287470e9a)) (q (w 0x33a065c6ad0d56 0x6ec15e8507088a 0x8400a801b0152 0x1edc3fd90012022) (w 0x21cc43c87af1046 0x27742d6825d10de 0x266c0868b2d09c2 0x32c37f824f0f12)))) (q (q (q (w 0x3c5c10586230c42 0x38c454f89bb1d0a 0x1ab435586a305ca 0x33e6ce8d008197) (w 0x15a428384491b31 0x31fc6cc424f8e8e 0x76c4f3425f963a 0x60e0c1831484c7)) (q (w 0xaf6100813b062d 0x18421ddc1d521b5 0xf061e0868d0caa 0x140c283844b168d) (w 0x11162d58b748877 0xafc05484a50031 0x20743e68c890f7a 0x66274885110ba))) (q (q (w 0x1184018827303e5 0x1c3438790fb15be 0x118615a8fca8153 0x2ffa232c3c92355) (w 0x3e8436845238abe 0xbb40a14531854a 0x31e41898319008e 0x20545ba87dd0406)) (q (w 0x157661c916a8a73 0x282466f81031a25 0xb942f88b2d0c0a 0x193601188e48c0b) (w 0x23b44758bad11b5 0x10bc32183d70caa 0x3aac04b83c3084e 0x11542c44675855a))))) (q (q (q (q (w 0x1af632c88ee8d0b 0x13b433a8ecf0d09 0x1bec352889c8db7 0xc0c17f81d503b2) (w 0x1a961528c3e83ab 0x1c0e3af8c6f15cd 0x285c45184410765 0x1c0c36980d7056e)) (q (w 0xd6c47289910d4a 0x124c26e81d506a6 0x239c47588db11da 0x1954321803911e2) (w 0x39d417c800f0202 0x3b3c27586db1f76 0xe675584ed0cea 0x1c641e1872f0fc1))) (q (q (w 0x19d4755809709da 0x10ac54c91f681af 0x186483941d58e32 0x1cbc21f8b5908ae) (w 0x22c217cc4ed0e2a 0x4534489896b135e 0x13ac47786198046 0x195432182f90976)) (q (w 0xf0c01c81d50cb2 0x13b433a8493012e 0x1a1201cc0d71d56 0x8d447788e50046) (w 0x35c01c850b023e 0x13b427586751d9e 0x136c30c8d568073 0x1b4a04bc49308aa)))) (q (q (q (w 0x12b415b86a50e06 0x236c47688a30536 0x23c4563835311d6 0xfcc5ac88e511ce) (w 0x25e2af8097084e 0x45f42bf8ecf0fb1 0x3c0458de70786 0x1cbc01c8cb11d56)) (q (w 0x75625d8cb881af 0x6f42e7859711b1 0x1641be41bd833e 0x1a948834235884e) (w 0xd6c47588db11da 0xa6e563835706a6 0xa6c48481491ee1 0x17342a685530b2e))) (q (q (w 0x8d424986850ba6 0x2d6447288e7037a 0x56404b80c303aa 0x25e045855f0202) (w 0x1a120a4c6431cd5 0x14d42138b590a9a 0x22c0a683f70636 0x7a40534097812e)) (q (w 0xd2c168824301aa 0xdc40b78197052e 0x154c2a8871b064e 0x16426d8a890a9a) (w 0x1154342805d00be 0xfac156842b1aae 0x388423f80970cba 0x3c06b808b0292)))))) (q (q (q (q (q (w 0x379c3978cb11d56 0x23ba04bc3c30072 0x20e446f40a7a272 0x65c05388ef0656) (w 0x24642a6855302de 0x17402c8b59087e 0x3c710841f08fa 0xf0c3978cb11d56)) (q (w 0xe46f38455012e 0x17435e842a80bb 0x3aac00780970116 0xf0c01c872f1962) (w 0x17435e842e80bb 0x3aac007808b012e 0xe43978cb10786 0x25e6de842e80bb))) (q (q (w 0x174c0cf82690351 0x154c1fb80a791ce 0x10fc0a4842b0a9a 0x1154249855f0116) (w 0x12e426984cf1bce 0x1cbc6588655012e 0xf0c01c805d1d56 0x3aac01c8cb1001e)) (q (w 0x3f4445140398e5e 0x133c26988e7117a 0xe41e184250926 0x282202ec55f0caa) (w 0x16242768e210202 0x101c8e8910b03a6 0x1cbc28e80231aae 0x2822045c5c300ba)))) (q (q (q (w 0x2aac338861503a6 0x195477581010abe 0xf0c7498b5911e2 0xf0c7338430812f) (w 0x25c47240d79d26 0x16048f8408b8116 0x52604588e6812f 0x177c0cb818b02d5)) (q (w 0x121c37787a10317 0x27411c84850912 0x164c0f980f3087e 0x9c13981010246) (w 0x1c3c87d86111c42 0xe41e1872f0e1a 0x15fc8be84cf0caa 0x34220dec89f00c6))) (q (q (w 0x9405042358f42 0x17ac31c81cd1c42 0xe41e1837f046a 0x1e8444f84cf0caa) (w 0x8e62fa8576846b 0x8ee7bf823b03e5 0x2740c58b250bd5 0x1bba0c5c063099e)) (q (w 0x36a069c5eb01a6 0x28406986e30bbe 0x8ec30a82790316 0x39e407980f10202) (w 0x3b0c1bf8039001e 0x8d41e18655099e 0x6f411c84070912 0x52444f917d0afe))))) (q (q (q (q (w 0x18e471040d380ba 0x36e1e18099004a 0x41dc11a87f11189 0x39e421f88d70202) (w 0x15fc06d800f01a6 0x25c0a4889f22fa 0x17432a80390786 0xac47340978116)) (q (w 0x22e045809701a7 0x18543708c1111dd 0xf0c0128031085e 0x23ba018ceeb0caa) (w 0xc6775803114ea 0x195433b80b703e5 0x4394217802721ca 0xc42a685890d0a))) (q (q (w 0xf0c01583f501ae 0xc6045805d0caa 0x3bfa045c08b11dd 0x102401b879b0152) (w 0x1b9a04bc6550786 0x25c6ab868b0f1e 0x43cc2038421090e 0x174018808b005a)) (q (w 0x1622018c6550786 0x1c6404683c1113e 0x17bc7108ea50c7a 0x1cbc01880090c1e) (w 0xc632a80390786 0x1c6427791cd0245 0x1cbc01885110a26 0xc632a80390786)))) (q (q (q (w 0x17621f84b92265 0xf0c01885d5001d 0x174262866c8117 0x155c38c84f480bb) (w 0xf0c02e808a812f 0x22e32a8031012e 0x45f421e8493014d 0x19b426985530abe)) (q (w 0x3c3868e450bea 0x15342ea8655012e 0x13b41e180310b7a 0x6a445940a78116) (w 0x5ac0cf81971f2a 0x4048be8039117a 0x16f42a684d30aa6 0x18c2768e210cda))) (q (q (w 0x29c215804d009e 0x195404b808b001e 0x1361e180310baa 0x3884026830d14d9) (w 0x1954018808b09da 0x13659d86148063 0x22e3b991570991 0x75204bcf45120d)) (q (w 0x4640074087810e 0x1ef2053ceeb0a5e 0x163c1db40a98082 0x35e2ce8ce2816f) (w 0x36e6d9858b02e9 0xe1a079c34f23c1 0x52615886cf04ca 0x2a520bac4a718a5)))))))) (q (q (q (q (q (q (q (w 0x43493c418b84ae 0x8dc6498404832f 0x3d2c84041bd8e6e 0x10420eac6a30792) (w 0xe220f9c3a5093a 0x453c8fb42359fb6 0x8de38a85330bc6 0x204c379883f17a9)) (q (w 0x6f211ccc810f0e 0x27ea0dec02d087a 0x81c630423b8d5a 0x81e098833b0632) (w 0x9a654f80451375 0x9ce28384431465 0x3ea13ccb13061d 0x2b3c83790ad1f4a))) (q (q (w 0xa5e1eb8af481f7 0x213214dc4a71bc1 0x43c1ca42ad9f1a 0x1bcc6e3877e85a3) (w 0x99430442f98e8a 0xd2e7fc89e6864f 0xdc620c846915e9 0x15ec8c78467087d)) (q (w 0xcd21bec55f0b06 0x160c516437f8e7a 0xae414a843e872b 0x2ee42c08039015a) (w 0xa5684487990396 0xdbc14a872b02a5 0x236c8e39134852b 0x8c46a802d006e)))) (q (q (q (w 0x102414a88cb2106 0x1c542eb8532806f 0xa563bc877d0e16 0xde01b831d1179) (w 0x13c4dc800b0141 0xede1fa87150d26 0x18c1db8b350a55 0xfd403288e3084e)) (q (w 0x130c015803702b2 0x7340cf845b0b06 0xa72032c7991772 0x94c02d804f017e) (w 0xe4c3bd87530d26 0x199c39083990736 0x109c12081cd0f32 0x684157802b1d7a))) (q (q (w 0x2ee4261858308b6 0x1a4421c86bb0f32 0x240a02dc69500ca 0xabc01b8b9318d2) (w 0x1942c5869111da 0x160c2f1805b07ae 0x28202dc7990986 0xf5400684270482)) (q (w 0x3af43cc90d106d2 0xac1b584b707de 0x2e00586d680cb 0x3e5c216806302c5) (w 0x10b205fc2050cba 0x2fc05084270c16 0x2c1b48065001a 0x43445ef8127033e))))) (q (q (q (q (w 0xfbc25b853b1262 0x5643cc805b06d6 0xa52006c02b006e 0x16cc49885750732) (w 0x16e006879907de 0xdac2c1865b1771 0x363cc800d00b6 0x23044da405ba112)) (q (w 0x10fc91591670b16 0x14343a8800d006e 0x16048938c19077e 0xda02dc05b0f32) (w 0x3602d800d015e 0x71c460819f02c9 0x16cc4608164806f 0x160473681c7033e))) (q (q (w 0x164c29a405b8f32 0x11f401b8ff500cb 0x39b4056805b0bc6 0xde08087990b02) (w 0x63202dc23d11c9 0x39b401b85150e2a 0xde3cc85810e56 0x5c473683992115)) (q (w 0x192050c5810f32 0x13ac2f1851508fa 0x8c46585b31fea 0x2b401b80a111aa) (w 0x343cc85810e56 0x19618e9088806f 0x251a050c8bd006e 0xca400288db1d2a)))) (q (q (q (w 0xdc00690cb11ca 0x2fd45c540ad8142 0x24ac60d40af8406 0x2f7c6ff847d0abe) (w 0x2fe08685b3038e 0x2bc05f8ce111b1 0x2be10190d105ca 0x80c0578bf90455)) (q (w 0xca486888db150a 0xdc00687990c62 0x2b447780a102b2 0x25fc05f831e815b) (w 0x1e64056913b12b6 0x240a056c0a1006e 0xb44b48e31017e 0x23bc00280a10f32))) (q (q (w 0x2b601b80ad0c8a 0x384c0cd814f02fd 0xe841b28c010176 0x2be2d9843d0f32) (w 0x2edc05dc32911b5 0xca478b88da817f 0x23bc47080bf0c8a 0x28401b800d015a)) (q (w 0xde01b88e2815b 0x2ba05fc10d06f9 0x1a5c3a983770586 0x2fc3be877b066a) (w 0x1e6417f834d21e2 0xdbc39e815905ca 0x28401b810d015a 0x2292056c8d90e52)))))) (q (q (q (q (q (w 0x67c0e681c72322 0x28401b810d015a 0x180c8788a14815b 0xeac504832303c2) (w 0x1572057c10d1202 0xc8c0f0834b19ce 0xeb47b940bf8756 0x37a435480cb043e)) (q (w 0x1b343698a9f192a 0x124c25f8671116a 0x40f42f4877d12fa 0x43c405f91ad0abe) (w 0x170c17f8a09069a 0x16cc08682e50f32 0x28405680af038e 0x38c401b836f08ce))) (q (q (w 0xde00688e10142 0x1c543a891fd0b19 0x1a2c7588ef50e26 0x239487691b90092) (w 0x432a050c037001a 0x16e050832900b6 0x17b2050c037087d 0x2842c186910cb6)) (q (w 0x16c47792291522 0x3ecc464405b8f32 0xd3452c80a19f2e 0x1e642c186910efa) (w 0x232453e8f0a815b 0xc8c30140af887e 0x38c447c89010756 0x1df475886710197)))) (q (q (q (w 0x266c1a6800d0f32 0x33a20bfc03721aa 0xe143be85e90dca 0x5fc0e385b521aa) (w 0xdc3cc899b069a 0x2b4057836f117a 0x2b603280370f32 0x1e646018fc7087d)) (q (w 0x8c472828f0732 0x16e01b805b015a 0x7d44978e7d02e1 0x2b601b800d0f32) (w 0x19a20b8cb3912c1 0xca43a183990dba 0x1e6401687210e6e 0x5c44ec417f8b06))) (q (q (w 0x170c0bf8171833e 0x5fe02d800d0702 0x5fc21f81bd02e1 0xdc00683810b86) (w 0x2c202877682e3 0x114c60585bf0012 0x160c5ec86950bda 0xca43a1843f0cd2)) (q (w 0xb439087372452 0xdc006879911de 0x5c6056817100b6 0x1e6491482af087d) (w 0x354029809082ff 0x9b40c881930a7a 0x5ec62484f108c6 0x5fc477405382f2))))) (q (q (q (q (w 0x24645e803702e2 0x19c4301869511d1 0x1e64283855f0efa 0x141437c899b069a) (w 0x14c1bf40d5821a 0x37a448088b518e6 0x1a5c380897d1c62 0x28f43a882670ef6)) (q (w 0x180c06a843f0b5e 0x157c37c877d0ce2 0xdc3cc85070a0a 0x4344cd834d00b6) (w 0xcd206ac091117a 0x71c2f484d900a6 0x1a5c3808e311202 0x1d443be82670ef6))) (q (q (w 0x10fc2bd85af147a 0x1cf402d80370f32 0x3445e899b069a 0x71c2f440918122) (w 0x115c71881a51202 0x2442c1877d0d2a 0x266c1a6851d0f32 0x38e43be4091917a)) (q (w 0x14c26c41718b06 0x9ac3be85e90e02 0x5c421f857b147a 0x14e3cc81c70b6a) (w 0x23e2065c5f90195 0x32c3008e3101aa 0x17e47c988db00a6 0x2c644cd834d0122)))) (q (q (q (w 0x16c01b82e5021a 0x742029c8bd001a 0x71c2da8171069a 0x14c0578e3111f6) (w 0x2b401b8799117a 0x14c0a9836f00a7 0x1d443824053815a 0x72c3cc872b0ef6)) (q (w 0xc741b790ed02a6 0x14a048c03700a6 0x45c041406580ca 0x9d45378c491c4e) (w 0x17b43988e7f09b2 0xd946008065241e 0x14c0e590ed0122 0x343cc803700b6))) (q (q (w 0x1c12029d03f006f 0x16042868751224e 0x19601b81c70f32 0x25a041c0370409) (w 0x239401180492116 0xdc893800d0106 0x622024c8e300ca 0x3fcc7fa8f1f0b62)) (q (w 0x143438587150092 0x449c3cc88e30b02 0x2e5c11b4049806e 0x19638a870b0b66) (w 0x10fc22b8caf0bc5 0x1e643be850d0e8a 0x14340328037224e 0x1963cc892f006e))))))) (q (q (q (q (q (q (w 0x160c3cc892f1245 0x2f3c335408380ca 0x14dc6cb870b0dde 0x2f3c3e287788123) (w 0x1dbc4538532812f 0x8141cd80970e16 0x13cc2059127061e 0xe6c04840ad85e6)) (q (w 0x2b40788205224e 0xdc89a84f3172e 0x20c21f8bbf097a 0x3449780650b06) (w 0x81404b40918f32 0x39bc1fe8a39061e 0x449c0488125001e 0x12427c80370816))) (q (q (w 0x1942c18083087e 0x2460298799125e 0x1bb434582050cd5 0x365c1fd839b0dde) (w 0x2efc048800b0a6a 0x34041843f097a 0x24bc01b913500a6 0x2e03285830f32)) (q (w 0x71c041cbbf087d 0x160c3cc892f0016 0x7c4474400b80ca 0x404470830f19aa) (w 0xeac467409182ce 0x228404bc41914e6 0x244056c8c711a6 0x49c0a7800f150a)))) (q (q (q (w 0x11f446d8a390a6a 0x2f7c72582050926 0xdc89a840b224e 0x16cc00680530092) (w 0x24bc005843f21a2 0x2463cc80650b06 0x14d409389210159 0x2b6542849308fa)) (q (w 0x234c4508bfb012d 0x25e542840b118e 0x25c0b4812d11b1 0x2b42f5819f150a) (w 0x14c205800d11b6 0x16cc01b91350092 0x24bc005843f21a2 0x2443cc80650b06))) (q (q (w 0x2062005c037040a 0x3494475400d8e5a 0x13e40059088806f 0x386446940498092) (w 0x67c47589a90b16 0x459490781010bc6 0xcb428c86611712 0x1604204802d0f22)) (q (w 0x14e84488e511de 0x40b458c8b4f017d 0xb942f886870756 0x2461348f7280cb) (w 0x2392029d1f300a5 0x14e0298409249e 0x25e3bc8c9b0ef5 0x11e2056d0bb153d))))) (q (q (q (q (w 0x2be23586ab0b4a 0x2e0205fc6a3234d 0x192470b4025804a 0x3565ab87648197) (w 0x106420880130151 0x4c0208f408153 0x1eb2009c4190822 0x1ff418a80f18252)) (q (w 0x2ddc4784117a296 0x54e1728116824b 0x25220b8c99312c5 0xc248af417980a6) (w 0x10e421e858682f7 0x124706893882ff 0x34b4708914c8313 0x1c2c3a883a3087e))) (q (q (w 0x46d43bd8c190ce2 0x2a340cf81891a8e 0x259c0298949141e 0x10d43ca872b0b02) (w 0xe2a0c4c0491272 0x10dc1c48727191e 0x1d1c0d98aed016e 0x6360f588da816f)) (q (w 0x252a0c8c1a911cd 0x236a0c9c9590062 0xc8447040898112 0x35606a8a588337) (w 0x1720d0c03911d1 0x3a02ec57d1d8a 0x148454341a99d1a 0x20cc5a984971b9e)))) (q (q (q (w 0x3b5c3d58c870a62 0xb940ab81d903b6 0x6ce1a984e509ce 0x7c1fc8d170829) (w 0x186c089881900e6 0x1f441a981b31412 0x55c37a84e709ca 0x212a089c2e513b6)) (q (w 0xf6424f86ff0e92 0x105420c8bc510be 0x1cc693801f0406 0x2be482c92448367) (w 0x1d1c37f885f0ce6 0x3f9c2948be508de 0x206c0d987b100d2 0x186c7d488151032))) (q (q (w 0xb944ed81571412 0x205442d8dfc80d3 0x2a7a0abc1db05ca 0x8fc68741b3a4ea) (w 0x7461fb84eb1cce 0x7ae62f90010711 0x2dd211bc2d704f5 0x8fe3c3823d88ea)) (q (w 0xb82120c6f71476 0x19e466e4267888e 0x9b600e906084d7 0x41d445e427584d2) (w 0xa568cf88e684f7 0x16b214ecec9215d 0x112469642af8866 0xe8c81742c38cfe)))))) (q (q (q (q (q (w 0x157c8248aaa85af 0xbce0cf84930bd2 0x3c0e88ff51295 0x7462758e450a66) (w 0x463a18fc7950729 0x23ea190d27904d2 0x2854402432986da 0xd2e33188da865b)) (q (w 0x238a1b2c41b0c75 0x16ec725436989ee 0xdf681f88de86d7 0xb7a059c0050165) (w 0x1ca479142df8386 0xe4e0158e2486ff 0x41207ac0f701e9 0xd5c6d540f78d52))) (q (q (w 0xe563a390a0820b 0x2ba045c7750115 0x42c00b40af87c6 0xe660868b70802f) (w 0x236a1cdc5f10c51 0xb4c46d43b78cc2 0xb6e16d88da85a7 0x236a1e0c66511b5)) (q (w 0x197446d43d98cae 0xfae32588da87c7 0x236a1f7c65111b5 0xb7446d4205840a) (w 0xb1e16388da85bb 0x236a162c2c511b5 0x27c46d409d813a 0x25604a88da813f)))) (q (q (q (w 0x236a042c08511b5 0x84446d408d811a 0x84e10988da8423 0x236a0f4c1e911b5) (w 0x26446d41ed83da 0xfce2a288da8133 0x236a052c0a511b5 0x87410b42438486)) (q (w 0xcde10e8336842f 0xcd21fec21d0cdd 0x8741974335843a 0x87610e8330865f) (w 0x181a198c6c314e5 0x338c3c686f3157e 0x101e1d587891332 0x39cc20fc2591469))) (q (q (w 0x108609681a31fda 0x107e1c5841f0711 0xeee1ad83bb14c9 0x109e20e818d0c2d) (w 0x24da217c09f0855 0xe649e89350072 0x4a219c3d9084d 0x774074811110f6)) (q (w 0x279c8188aeb15b6 0x3a667d85690756 0x7766aa815b1b89 0x902123cc8f048d) (w 0xc5418c82eb050e 0x33c43d889cc8483 0x3d3412044358736 0x8aa120c7470f0e))))) (q (q (q (q (w 0x353221cd0c31946 0xf6c196443d899e 0x115e00b8c9888a7 0x285a231c41b061d) (w 0x15ac2cc85c50792 0xcac49f43c98e8e 0x94a234c02d11a2 0x792163c2d3058e)) (q (w 0x1ed40a187fd0006 0xbbc1a783550f76 0xc5410582ff0602 0x82e1728313032e) (w 0xb4e0b9821d013d 0x67c2f58df31719 0x162c72285751d76 0x1c1c56e8b691326))) (q (q (w 0x1cdc01683b71ca6 0x6f421f44798f36 0x1e6c8b18bbf1be6 0x255c2da88fa88fb) (w 0x24244e9891c88ff 0x740f244858b86 0xb9c7d482ff090f 0x12263ff881306a6)) (q (w 0x162c3798cef0a69 0x26ec5148787024e 0xd5483144ad8d46 0x12045f485a0896f) (w 0x340432185f51b3a 0x256225cc3f50e72 0x12ee080810d1dd6 0x2d52261cdc91bb1)))) (q (q (q (w 0x7b683d85f503da 0x13e1fb804f1bb1 0x3152262c3cf1701 0x3ee47af44db9422) (w 0x3adc75985150a26 0x28a466d8f7489cb 0x13c674684b889db 0x46a27ac3cf0919)) (q (w 0x2792285c173043a 0x4dc146450d850e 0x80c6b58bdc8a33 0x36413881f68a53) (w 0xb7402c805f0486 0x16600484d3191a 0x17e4f0832f076d 0x9206cc4eb0985))) (q (q (w 0x110c67540258052 0x9c616a89fa83ef 0xb02221cc1314f1 0xe1c4d18d9b0366) (w 0x6ce172908d04d2 0x130e010801f1411 0x4782034c11300d1 0x20dc1de452b86a6)) (q (w 0xa7614e838a8a6f 0x2c3a2a2c1850711 0x44140db45519a22 0x2e9c3c341b786a2) (w 0x165409945538e8e 0x337c5a78dde8267 0x3e0a2bac5f1100a 0x8442274577875a))))))))) (q (q (q (q (q (q (q (q (w 0x449c3bc444f87d6 0x3c34591457b8816 0x1c4c16386111cae 0x1a2c5098dc30686) (w 0x308a1a1c3d90e52 0xa4c05e45838b66 0x3c3c7248a3712a6 0x2f62d983fb2236)) (q (w 0x395a149c049126d 0x1a2c1454587a43a 0xf640c686148b13 0x3a046da8e828b1b) (w 0x2fb404145978396 0x3e12041c1c717c6 0x1a3c8cb45a197da 0x15e476745b183d2))) (q (q (w 0x184a2bcc5eb0bce 0x16f6394869703d2 0x2260448095001d 0xeac1688b4f0659) (w 0xb946cd820b0be2 0x13fc0544095832e 0x9648484107820e 0xa8e15185d2865b)) (q (w 0x54270829b0831 0x130c50485070a0a 0x3afc8e0410f821e 0x150e2a190b68b7f) (w 0xc62151c2a30b99 0x2f1a167c15b059e 0x282c61d406d80da 0x1da412f45d58986)))) (q (q (q (w 0x12642cd425f85ca 0x166e425917a8933 0x12662c88c410932 0xdd22efcaa702c9) (w 0x6ac24c45e39d9e 0x17a62718e3c8933 0x9e21d8c3b11e6d 0x185430983a30e36)) (q (w 0x17be3388279883a 0x181e2b4873f23a9 0x1363d983a30099 0x3e022f7c34d0bdd) (w 0x2964504852b06b6 0x9a412c83728c13 0x6ac541827f0712 0xf1c0d4427f953e))) (q (q (w 0x84c1fa83ef085e 0x129c86441a993d6 0xeac22e43738baa 0x125c92e85c0878f) (w 0x141478c8f391872 0x25541728c0f1302 0x17e40878152885f 0x262c4aa90f1085e)) (q (w 0x265a217c8d70bb2 0x184c30b86710746 0x11762fa818d083a 0x10dc64280c70715) (w 0x31e25281b10936 0x1e2a22ed07b08b9 0x1004109808502a2 0x54622d8e88810b))))) (q (q (q (q (w 0x212c1c591cf0711 0x25442c88c912012 0x2422109c4990356 0x12664a288d70842) (w 0x1d2a24dcb731139 0x3b2c27e881510be 0x1ec224dca590936 0x1d7440a885b0bd2)) (q (w 0x100a24dc49b06a6 0xb940fd8fa1054a 0x1ec463888148807 0x76c66844a59706) (w 0x100c252849b1aaa 0xb944ed90ab057a 0x2e2c0948c868807 0x1464846449b987a))) (q (q (w 0xaf454f81fb1376 0x31346e644fd85ca 0x2a6224dcc3d0936 0x2ba228cc5f50c86) (w 0xff487a459185e2 0x8545c58ac90da2 0x85639e82b70956 0x423a047c14b011d)) (q (w 0x138c37f42b7a186 0x11c474543fd85da 0x170603d8497082e 0x3c40ae87fd03cd) (w 0x1cec11545d99a4e 0x3b3441e87668bd3 0x38c18b460b8ad2 0x7c766431785da)))) (q (q (q (w 0xb944ed401f8c0e 0x1d9413287608c23 0x186681f88ce84cb 0x174c25884951115) (w 0x22143058383022a 0x20643da881b10b2 0x381208ac56919fa 0x182e3dc8c1f0252)) (q (w 0x33d415982a10229 0x38c77e41158ad2 0xe0c303801f0222 0x216492d80e90962) (w 0x20642fc8cfb0fa6 0xa8408a8cfd102a 0x15a467a80050566 0x3a630c893c803f))) (q (q (w 0x41ca088c69f1029 0x40422d8a59069a 0x1cac2c28e370a22 0x366c2df8e048567) (w 0x2082258c1b105ca 0xd3c258451180ee 0x12c60d8901114b2 0x325454f826906e5)) (q (w 0x16fe58185d28b0b 0x2d4a303c42111fd 0x1cbc2624619989a 0x1ec8058af0898b) (w 0x13ac08f8e368c37 0x3b9446f46298836 0x11542c984228c73 0x34ec21584250132)))))) (q (q (q (q (q (w 0xefe1df84eb07ea 0x108e648875511bd 0x114a212cad111c6 0xeac5d8806d07c2) (w 0x3e1c8338f4f0576 0x209c08386a303aa 0x129c6488f1511d6 0x10941c0859911c6)) (q (w 0xaee2538ad10ba6 0x238c5688a050845 0x4002211c8bd11da 0x10961c4838b1e56) (w 0x296480b83ad2189 0x174c0838f9b1412 0x108e21188e088a7 0x20047ad90c505d1))) (q (q (w 0x5c2cc8c890aba 0x103c51342e980ce 0x174222ac5d1092a 0xf485e8ad70f86) (w 0x310464b816b002e 0x251c4a8810d133e 0xfec751843e802f 0x150415d85350e72)) (q (w 0x2ad45688b770b16 0x23b47cb8165024e 0xff200bc423002e 0x13ec22944238c42) (w 0x129c30e8f9b0ba6 0x238c56885990a3a 0x10dc40088410576 0x1664644858f16ee)))) (q (q (q (w 0x23b42538ad10ba6 0x5e47080170882 0xa9c88886f7048d 0xbbc1d683ab0716) (w 0x3afc1c48f9b069e 0x325c21b8107084a 0x832153c5d31922 0x32047a982690846)) (q (w 0xd7c124874f1e52 0xb945048a5904ba 0x31ac661838a8577 0x95c51d82fc8847) (w 0x12542118355071a 0x108e6488c970ba2 0x1096504911514b1 0x2de4fa80b7048d))) (q (q (w 0x91e3d880e32221 0x5ac64882e914b1 0xaea174c455021a 0x174c08382a716ee) (w 0x200c21b859d0d86 0x1f7c425882d101a 0x21042c785991092 0xc82083cc911912)) (q (w 0x17142cc859d0a3a 0x5e00b851d020e 0x5e00b84232289 0x1c40338c9105d1) (w 0x238c00b8f9702d6 0x130421f401791c2 0xe0c756877c80cf 0x3fdc52c4107869a))))) (q (q (q (q (w 0x1e340cb80951f42 0xc5493d8a9f008a 0x1e3204acce305ca 0xaee21282a79f42) (w 0x109462b82691ef5 0x130c3d742e99342 0x3d4c0cb87db0a0e 0xc865c182e504d2)) (q (w 0x10641d683ab02a5 0xb942e5831502be 0x141c57585768707 0x338c15d44239706) (w 0x3e6a15dc5c70ad2 0xc04422885f0bfe 0x38c406880f0dfe 0x1a8c1b9820d01de))) (q (q (w 0x3d2c172874f1902 0x3204351858486e7 0x2542e3832088a7 0x14740d581b111c2) (w 0x108a04ad145002e 0x23841c190f104ba 0x2547cb899b165a 0x5e471801705ca)) (q (w 0x7a411b802f0c29 0x11940ba40958d1e 0x421a0bac747094e 0x2fc479741ab9902) (w 0x8de3fd843683d3 0x16642e381eb1e29 0x43642e5841683d7 0x88410f90010716)))) (q (q (q (w 0x2a7c0f5927b211a 0x159c28e8213027a 0x11c463e4213a446 0x87c5608f870da6) (w 0x10941968f290442 0x129c2988a591412 0x13fc24a8f7c843f 0x32dc06b842505d2)) (q (w 0x21a21c1c5670ad2 0x1f5478b82691872 0xb9421282bb0e9e 0x159c2b085692156) (w 0xe9410f42bb827a 0x173413185071bea 0x129c1518197094e 0x2aac6388174843f))) (q (q (w 0xba20bacfa7043e 0x3e9c06b82a3093a 0x87e6aa82ba81af 0x4f484682690519) (w 0x23ac59788e884c7 0x49ec78b840703a6 0x488c10984fd03d6 0x7ae2b090ab0a3a)) (q (w 0x7ac10f8383032d 0x14740928b77027a 0x5d447641eb802e 0x5d68558b8304c6) (w 0x35c1348197231d 0x2e0c1318fa7027a 0x5c28e81eb2156 0xa947c340d791c2))))))) (q (q (q (q (q (q (w 0x43fc3c641eb8d52 0x3c52109c0f30712 0x15842cd421fa03a 0x84a151c1b10ace) (w 0x159c2b082a30b32 0x5aa109c1b1021a 0xd540d888151eb6 0x87c2cc84908547)) (q (w 0x3cc17287810546 0x6c44cf8129021a 0x1664355878c8547 0x1adc293843e854b) (w 0xaee37886e90e26 0x38a447082a31179 0x22f2151c7e711c6 0xa8c47687e70426))) (q (q (w 0x2782109c8ef11c6 0x17dc07a42a3876e 0x38ac7338ea1087e 0x164c307812301b2) (w 0x3c4c70187e709d6 0x1cdc390821309d6 0x3662af88ef005a 0x3c4a07ad07b0c25)) (q (w 0x157c09283571fca 0x36447888ef01b2 0x48e2dd8e0681b3 0x3f7a109c2b51505) (w 0x23ba174c5f50c7e 0x3c5c06c43838392 0x194c4f040d98706 0xede1c0832e8707)))) (q (q (q (w 0xa8c47684ad11d5 0xa8e1db802d11e2 0x11e4203cd8711d9 0x239c1db82a311d6) (w 0x456206cc02d01b2 0xede3f382a3805a 0x160c21f40d981b2 0xe7e3ca839f125e)) (q (w 0x251206cc0d911dd 0xaea22ac93b0ad2 0x2c215dcdc30d16 0xa8c05d40b1858a) (w 0x44e206cc0d911be 0x15a44af42c58e6e 0xf8481044659316 0x364477447187b6))) (q (q (w 0xaee3a882ba81b3 0x86223cc7391ca1 0x3bea10cc5af0b66 0xf6c2d64491875a) (w 0x237c05d88ee892b 0x13063d08ede8177 0xa161428f4b1a0d 0x3134112c3530449)) (q (w 0x12be25789ba89f7 0x1d8427083a50739 0x10fa27ec5030a0e 0x8641cf45279ac2) (w 0x343c1c945318b02 0xe4e3ca892f1e1a 0x131202ac05522dd 0x1acc05e4577823a))))) (q (q (q (q (w 0x4ec09b87b0817b 0x160e1a98ae68277 0x164e80e8c57086d 0xb9464a92211b3d) (w 0x7fc795822a8b37 0x25641a28aea8b9b 0x23bc25681c8868b 0x86453a41c991da)) (q (w 0x8622e8cff50b02 0x28da2ffc5b31f82 0x2402307c1c122da 0x29a4478463b9982) (w 0x192e117800e8c7b 0x163c6b18c5904d5 0x23bc15180ba8ca3 0x195e706915e8177))) (q (q (w 0x23bc0e4838100bd 0x36431e405f8176 0x237a02fc0bb00be 0x23c205dc4090532) (w 0x242c4c340d99c52 0x23bc1db805e8393 0x2e3c4db857880bf 0x17d439780f4876f)) (q (w 0x15e6196908681eb 0x66e476819b11d5 0x278c385870f0465 0x183447742338e42) (w 0xb44758f170c1b 0x17c472920111de 0x239232dc8e70c7b 0x83e01688eb041e)))) (q (q (q (w 0x83c47083c10465 0x1e4447689ff117a 0x4224472800523ae 0x23bc02f82a311e2) (w 0x101c475420f8cb6 0x83e10788ef005a 0x21e7768087087d 0x2962119ccab0b9d)) (q (w 0x163c2cc905f0b06 0x1d1c7c884a704d6 0x20dc09542a38332 0x163c644847119ba) (w 0xa8c0cc84a704d6 0x264046800e8257 0x266172813e811b 0x23da09fc05f11c9))) (q (q (w 0x3c7404c91f50656 0xcac45f409985ca 0x2e4410d426b91ee 0x3a1409f421b8486) (w 0x370c3898e56827f 0xaee15d8dc28547 0xcba195ce9511d5 0x71474342998532)) (q (w 0x252c3cd89e2865f 0x3bfa1e0c0310ca6 0xf044a689710f36 0x11c609f860c8783) (w 0x160e4638031119d 0x23bc10786c30531 0x23bc01681c88533 0x1e6c91e41c99e2e)))))) (q (q (q (q (q (w 0x83c47880530c1b 0x14e02f88e711de 0x3a1c0e081c71189 0x4fc47284690132) (w 0x83c477879b00be 0x11c402987590392 0x25ea029c63d11ce 0x4034477802d1d5e)) (q (w 0x1c3c338834d0782 0x5bc713851b17fa 0xa642c0860d0572 0x239c107879b11e2) (w 0x9aa04cc47111de 0x4fc47788e51e8a 0x1d640e4413f80be 0xa64748813f08e2))) (q (q (w 0x83c47784710132 0x238c029863d11ce 0x14e02f88e5000a 0xab202fc58511d9) (w 0x158c3e4860110a2 0x270c53287470ad6 0x239a04cca9505ca 0x266202fc8bd00be)) (q (w 0x834794413f90a6 0x1ebc1af88070492 0xc5407881291052 0x279430c40f184ba) (w 0xd4c056822502df 0x3c6412e80f10e8e 0x72617290f10602 0xa120b7c16f1029)))) (q (q (q (w 0x212a107c2e51f42 0x20642b585631f4a 0x1d1c1a98a8f0ce6 0xa1613489e484d7) (w 0x367a14cd02305fd 0x129c22986a320ce 0x40c54a801d1b36 0x1fa2156c2e505fe)) (q (w 0x163c4dd8177189a 0x3ddc3a78ce3067e 0xbfc0818a95003a 0xab4476417785ca) (w 0x129c2298578855b 0x4ae1728d9b0256 0xae662690411911 0xab427c812b11d9))) (q (q (w 0x5c1b789568257 0x4ae2048d0d0256 0x27043dc82ef1f6d 0x366c0d881090206) (w 0x4ae172812b0962 0x40c6cf82610189 0xb9454a82ff003a 0xb946cd8424803b)) (q (w 0x1a8c4fd86a31902 0xb946cd88150c5e 0x3163518c810c56 0x239a130c2592331) (w 0x66202fc05f0256 0x17c45e412b8ca2 0x1bfc7a484e880bf 0x7960f287fd0be6))))) (q (q (q (q (w 0xab635385990f09 0x1c603880211875 0x1ec52582b915a1 0x13ac92e853c8573) (w 0x162c2e3817511c6 0xae41728ac307ae 0xdec7cb41758baa 0x338c2af84250202)) (q (w 0x23ac39c81752126 0x7ac03d8c3b0746 0x24a447280531252 0x5d602f88f100a6) (w 0x14da02bc17700ad 0x15c1a982250936 0x5d43a383f903ba 0x1ec61d85d50572))) (q (q (w 0x238a0bac05f03d6 0x5d447640d781ae 0x6c45b2861a82eb 0x17c78b805f02ea) (w 0x261a02fc8bd11ce 0x19344784175a29a 0x5946b38b5283bb 0x24242da8b79024e)) (q (w 0x261c718820f0e72 0x5964e090110016 0x24241ba881f1f81 0x22ec7188b97039a) (w 0x736275800b130e 0xc060808f1111e1 0x59424984ab0399 0x237c80884ae82cb)))) (q (q (q (w 0x49745bc416582ca 0x38c439c89090b6a 0x237c172800b130e 0x10640af89ba8017) (w 0x17c4788ff30746 0x438467189e4839b 0x162c878831323ce 0x160478885e50202)) (q (w 0x73424982e511e2 0x5940cf805f0016 0x7244cd400b80be 0x43c149810d02a6) (w 0x455421741658526 0x261c4b18e310e72 0x59602f840902ca 0xec47a584970ab9))) (q (q (w 0x5bc08b8a9f0646 0x266c08790f106aa 0x238c910810d05ca 0x2e472800b02ca) (w 0x43e029873d0669 0x2a08bc0491271 0xf5c6ec400b821e 0x59c57d812702cb)) (q (w 0x3c447f981010746 0x98a0e6c73900f6 0x5ba131c9bb0252 0x270480880ad0796) (w 0x6ea191c7470692 0x5bc3fc84c300da 0x447429590f11032 0xb9463b8747015a)))))))) (q (q (q (q (q (q (q (w 0x43c41ad816e80db 0x38c4036433594b2 0xc8c005406d8506 0x2c02f85c300da) (w 0x1c040b28afa80db 0x13ac28985150746 0x15fc91b88ea82cb 0x3e5c2758da302ca)) (q (w 0x2bc40b48101024e 0x14ac088416580f6 0xb9436f8c770223 0x1d1c3f583490647) (w 0x1b402f816500f6 0x28a2005c8e50016 0x1fac24b849f05c2 0xfc4181406d83aa))) (q (q (w 0x98418081659cba 0x3e5c0b241d58d46 0x258a0b2c26103aa 0x3e0418141d58526) (w 0x1d3424a42939eca 0x21d435187871eea 0x1a8c640878d1032 0x26ea036c5c300da)) (q (w 0x59403642e182b6 0x2c02f88e50d46 0x1b608b896e80bf 0x31202fce3100bd) (w 0x17c3a383491f9a 0x6ea005c5590016 0x11cc236405f846e 0x1bd480b40c582ba)))) (q (q (q (w 0x2e00588ec822f 0xc8a0aec479001d 0x6144c94165827a 0x154a11bc16b02ce) (w 0xf7481983a923d6 0x1da42a943018a56 0x42c42ad86fd18e2 0xea418084370212)) (q (w 0x3c941ee80af2066 0x2e00588bc815f 0x1bfc18a85210829 0x182442d84c3002a) (w 0x29641128a0905ca 0x1d3424f8ee08647 0x83c62582a7209a 0x33fa19fccf90fd6))) (q (q (w 0xe240c180e50a96 0x4724671880714b2 0xcfc4f2820d069e 0xc4c18a84b704d2) (w 0x2a443c40e585ca 0x42cc4ee85ad093e 0xff47a940a9a0e2 0x296411287dd10b6)) (q (w 0xf1c09e82e50e8e 0x44c0ab41838806 0x4f43088a090a56 0x4e490488688227) (w 0x19e40ec816d09ce 0x1d1c1728a65152a 0x1a617d80688273 0x44c0348c2b0271))))) (q (q (q (q (w 0x2cbc4b8406988f6 0x3c40d78f1912f2 0x2964172807702d6 0x44e50481d321e2) (w 0xddc2be80671e35 0x1cac0e18d3900fa 0x12a406d40678f2e 0x13ac39c807d835e)) (q (w 0x36e03b88e511ce 0x30041c782111795 0xb6c3cb8eb500ce 0x228c47888d907d6) (w 0x2c4758e3101b6 0x36e8c9811280cf 0x19c46f889911cd 0x5c4b4406780a6))) (q (q (w 0x5c4ab411392e6 0x5c458413992b2 0x2cbc4b341579166 0x102400b81c912de) (w 0xd142af838482db 0x2cbc69c897106ee 0x5b44bc88ff21c6 0x434089800b0702)) (q (w 0xccc1a684090272 0x2c6406d81d302ae 0x44c09c810d1336 0x102439e8e3100ce) (w 0x2422033c0530016 0x1e8402d88e50106 0x2c14788f081b7 0x26ec1a682988227)))) (q (q (q (w 0xb9406d88df0226 0x2c03388e51c62 0x357c03182968227 0x49c0fc89810486) (w 0xddc18a8a9f012a 0x16d41a681d30742 0x24244e9899b1632 0x1e8416d805b03aa)) (q (w 0xb942e184090702 0x44c475833307d6 0x2c39e8e3111ca 0xba2033c06700a6) (w 0xdfc1a140958e52 0x77402941138f2a 0x19e2ac806682af 0x2bec0fc83d717c1))) (q (q (w 0x21b40e983a30452 0x1ec394868b165e 0x19e087806682db 0x1d1c3ea86b113f5) (w 0x40c2e581e4821f 0x296454a89c30212 0x76688e82e50e8e 0x4fc00181030669)) (q (w 0x894125885b0dfe 0x223c08781d906a6 0x2b488e82e50912 0x2a842ef41d98e8e) (w 0x43c4e0888f1122 0x2620f2c747015a 0x266094815b0392 0x26ea0e4c4f903b1)))))) (q (q (q (q (q (w 0x13e40e481e50132 0x43c421140998506 0x4e40868b190ad2 0x26688e84090132) (w 0x338c33f85410c9d 0xcd20e4d05d18e2 0x26447341d9944a 0x26600586c300ce)) (q (w 0x1ec1dd816503c9 0x264033800b0d86 0xee4115409991ce 0x3b7a0b2c747191e) (w 0x170c46f87a101a2 0x115c23583ec83cb 0x2840a990f10922 0x122441f806711c6))) (q (q (w 0x19c3a380ad223a 0x72405081d88423 0x2b471885c30422 0x79403380990e8e) (w 0x19c04c82831c62 0x4420e4c8e50016 0x79417286df0142 0x239471881650776)) (q (w 0x1ec04c80670016 0x19c0e4890b0392 0x2d3463840679d0a 0x1dc03e4099a0ba) (w 0x2d6415d86c080ef 0x1a2c37486f10902 0xbda03ec72b07b2 0x173a0b2c4250bbe)))) (q (q (q (w 0x1ec421b8c890a86 0x410c0b28103081a 0x1a1c6cd90111a42 0xd8a0b2c2e50be2) (w 0x72664a8c57203e 0xb9421282ff144a 0x17c4343816505c2 0x23c43cb807d11d2)) (q (w 0x13e41728d9b0c3a 0x102400b88df05b6 0x239c47280670016 0x5961ec858680fb) (w 0xd341ec83910741 0x258c032899b1302 0x16c06d890913a6 0x426c2e1861d1c62))) (q (q (w 0x1f4033800b05b6 0x1f62c0839e80cb 0x5da032c06511bd 0xb9480c40db86a6) (w 0x172c6d88aaa83b3 0x130c78c8419093a 0x177c4dd8c4d02be 0xb946cd881503b2)) (q (w 0x150a108c0db223a 0x416455589ef0c3e 0xf6c250884b1b62 0x130c78c84150832) (w 0x177c626815f0376 0x206440a89bb0ff2 0x44741728d9b0a56 0x1aac2a342979c62))))) (q (q (q (q (w 0x31c464091c9089a 0x4340ec835320ba 0x366c88e8211052e 0x19c00586c305ca) (w 0x16ac04c406580ca 0x2661a98ce3213e 0x188c25982af0f19 0x130c20c841507b6)) (q (w 0x367c42c88751eb6 0xd3c17784b1102a 0x296454f8c9504ba 0xb946cd8e311412) (w 0x16d48fd4211a326 0xa5e2d3827b11e2 0x1b0c033821100c9 0xe6c23642118016))) (q (q (w 0x20ec3dc8f5b07c2 0xa3414c42af902a 0xb946cd831504d2 0x2062146c1030212) (w 0x3cac1c54299855e 0x84214cc34f0532 0x1960338065051a 0x8461728d9b2381)) (q (w 0x25e2157c5952009 0x46f40ea42bb95a6 0xc0415782bb8576 0xd02157c053000a) (w 0x4cc809899d0d56 0x4ce8198f250b2a 0x4cc05782bb00a5 0x2ca057c005055e)))) (q (q (q (w 0xe22059c0530602 0x3145f242998532 0x95c17e8d150dfa 0xa641aa8db7071a) (w 0xf7400281091e4a 0x105c2d281f6818b 0x56c0b0899d082a 0x2cc09980c5035a)) (q (w 0xf743619033015e 0x2e033800b00ca 0x2e0058f1700cd 0x22f2032c8530dfd) (w 0xe9c6b2400b8016 0x19e25487470832 0x2be52c825d1411 0x26ec3c48545032d))) (q (q (w 0xd540c583868167 0x2054134882e818b 0x2824295832303c2 0x1e22099c747015a) (w 0x216c37f83150a3e 0x2b4172852b102a 0x9d418a418b8e8e 0xaca0fbc2e51f52)) (q (w 0x13ac29888831402 0x9a4059826c84eb 0x1d1c4dd90f9152a 0x1e403340b386ae) (w 0x1fcc447810f036a 0x4f44d088131032 0x2962033c1db1f52 0x421c03cca95090e))))))) (q (w 0xd8a087c8151002 0x171c4308507109e 0x130c0848807101a 0x9a47b9820d2022) (w 0x5dc2c78c95153e 0x76e08781b599c6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,712789),(3,88521356869648),(5,10201145397),(6,180756776931144553109288796164),(9,24181209923200708662960146),(11,7933054824773782511656),(12,46078999218356088625605892805489175582062193586891177290706862086),(14,34155954703640325389664281),(15,309518863323345470347270299689),(17,139102516093015),(18,1098996520873697413),(21,123709488275657),(22,2040039),(23,116561655931021),(24,132506520821961),(25,604184865318429938479321612437),(27,1035868049221386265),(28,7084238830028674629696),(36,16980385985),(38,70126146885093315647807548),(39,9076766475296462413959),(41,983093),(42,5132024102819174781986969403130057),(43,37782510801552579150290969),(44,4888635187574468950867056771113000),(45,1139543211976958005),(46,5132046386948918418909888769073287),(47,237711691251768726194019876880),(48,1139537705760907317),(50,990388907281792193805437779986),(51,170159794721466093333458625621912528953368),(52,20771479598993308596880029865782616088),(54,1013427572224737344),(55,382828509992763397),(56,4169401049956871249925),(59,74356870952060642312527889),(60,10773348931998021156904),(62,9335137992517187461333),(64,9076798001593970114598),(65,77380144799407923139190943),(66,8523364123394603802664),(67,76472417322445533625852039),(68,84122438541352),(69,626470506219318860588716105780),(70,110510717607976),(71,7932816108158431928453),(72,30829563962232432876470276),(73,37782068102207860119961625),(74,76473450461726237012697113),(75,633901773896676373164203671724),(76,4612118410175063695391),(78,110510650499112),(79,110511187370024),(80,116558433525781),(81,62871669612198455084646532),(82,16710533160),(83,8449577176790337634356),(84,18777292787018489770746233109503713298),(86,8187715631),(87,3557138452),(88,52896408282395678191190056),(89,562997236783816728),(90,10604224599),(91,20771662165438844146949379631884861472),(92,761947),(93,136902687457344),(94,77380144826435018595885209),(95,7584145446),(96,549707643026093256057979797638),(98,4362510381),(99,29319771922438528115613713),(101,8892402627247810994377),(102,1121506265894813760),(103,8855477612803018834121),(104,106113677393950),(105,118211795820640),(106,73752334255292429338378293),(107,968390481539768373),(108,1121528812796452988),(109,563003283695116313),(110,4612194975765567291396),(111,116561655029832),(114,279805280029058327027881779240),(115,15436062833),(116,1026875694917255192),(117,1270064574955216919),(120,20605102898920531492524622034671550468),(121,35738087759892),(122,8707903660213207859240),(123,4612194986215491715130),(124,37783064397540569395699734),(125,37783433377477285139619905),(126,14161494171),(127,4787215711312250152694669764755508),(130,563009331411722260),(131,633901772789281669218575032353),(135,307039355249709153257706061864),(136,309501029785753589471466553348),(137,626470506182461410584500437032),(138,309518863434079988981044748329),(139,553998285208625172),(140,117107988783156),(141,84122639835188),(143,117108257234996),(144,117107988668468),(145,8449613206687674048671),(146,138552692973661),(149,15054367190723140051041),(151,15091224628078475214873),(153,309515840639807502507007344660),(156,67707668218673696745103400),(157,218255138676740),(158,3557154857),(159,1801487135586017298),(160,30831335034324838550716456),(163,8892344071655152689311),(164,62129789476909),(168,1135039063399112893),(169,3689731649849979510788),(170,4612149930973871833119),(171,117662039375925),(174,69823657405502941157277828),(178,77380587593330981109792808),(182,626470506182461405077612863513),(183,2068949396636991895883501287817220),(184,138552692949076),(186,1035945570361876582),(187,436882153163628569),(188,9335079445721494650966),(189,626472924403035514169409708084),(190,9187564039927041171508),(191,123160135106767),(193,20771479598990286208494466406184845332),(195,139102583201876),(196,76473450434696401501757526),(197,37782695449155993508085780),(198,125905154768936),(199,30829748447690867352076294),(200,123155906691105),(201,8892362090994417172552),(203,387356300755058709),(204,68727060881502),(205,1080990367828680791),(206,67103020796430335752716433),(208,117111478493284),(210,8412728730129971986462),(212,8523427204579470811176),(213,4575287961427445661740),(217,391848905736101935),(218,2069053396899951690674553145851929),(219,20771134706411903997629874393642631184),(220,106113677860894),(222,1121520016971981000),(228,1987916327520489514791086057373700),(230,626467483646488388125866663961),(231,76473450452709699157786676),(232,626472017007631478547913900104),(234,1013426472713093184),(236,31131979916105323527741461),(237,168797003678212882282268278666265215959065),(238,117662039375993),(242,8892344071655956938782),(243,88255274414892394825711620),(244,5132053810960900446376362290954313),(245,508960089106145321),(246,1040457422299242536),(247,125905692565556),(248,125905155432500),(249,436895898267099206),(250,14362542133),(251,4612064353235237011477),(254,1013423726283399303),(258,12952436776),(259,2361457989602347524103),(261,17115838899642535859746574432794296344),(263,62127776112687),(264,31131979916104222741028868),(265,508960088569225247),(266,40878629220679788398141245636590379025),(267,95668719894569),(268,8449622218285445210325),(269,2687555616678966775267504647654770465882292264),(270,136352327180329),(271,29319882602901321642410009),(274,1783494176009527342),(279,1108007568553533587),(280,40878629223165041525382561119007465478),(281,37480279499791652702765088),(282,4362444832),(283,562966997529427976),(284,33249260456033940211613740),(285,8389451823),(286,33854018585813373099032620),(287,36876370028338093454901292),(288,4612190477667524943894),(289,8560081975006121230376),(290,122105677245192745599516722),(291,65968862002038371337840084454058541060),(293,220455974060076),(295,309518863323345474195628064788),(298,62129319518230),(301,68727664549933),(303,37783064348007572443668500),(304,62129789444141),(305,292763115588886532),(306,68727664771117),(307,304566196434990797671465861150),(308,434183),(309,309519165702428367590812663852),(310,3099219650765100589062),(311,56630687506454),(312,563006584109211692),(313,27808430162463454560198676),(314,626470505961037424707327148085),(315,70126147164345635039248436),(316,584377824689692690899568074804),(317,86871619674145),(319,3763572675938288467999),(321,68726322372661),(322,30829748461201666234187815),(325,596759038729724023150615363636),(326,463906499304038421),(327,9335137992516717682876),(328,9335083949869669654580),(329,16617074100696583481937785751116873732),(330,123155503390753),(331,4888617853996583856666609325449241),(333,4575301488171192819785),(334,1008893187613794352),(337,77380587593332633129156772),(338,6913007695),(339,6308667439),(342,67077793390671),(345,9335178518315958640693),(347,3394583755666279964677),(348,34155733401248888772567044),(350,27490542411783),(352,247607655115492799819785846790),(353,563017030543646797),(354,1153058409174196425),(355,132503634845736),(356,139100905013300),(357,1139543212245393585),(359,31132976062802201730555925),(360,55531041890309),(361,614079015092254635833548767285),(362,4612185974616713928748),(363,108310284689493),(364,74357940935334443680751763),(365,132504104607784),(366,132503030603816),(367,8892235973166648926343),(375,1819489987679658030),(376,12550823988),(377,77379554490037280816373793),(378,968387732828315801),(380,76473561092628545931092036),(386,8191322751509248131204),(387,12013707316),(388,12684927028),(389,12684795956),(390,11074183220),(391,9002857882567748780084),(395,2550308883),(397,7933032307332046069895),(398,1139534415212847257),(399,1139543211977056444),(400,3394588265863312556056),(402,309518863434079994479945261126),(403,55529901105197),(404,954849988931387457),(405,1035875747950305305),(406,62127776178221),(407,9445818456958840332433),(408,74962403858601421067067409),(409,136352327991349),(411,136352327991337),(413,4094124054),(419,74357940935341041152909458),(421,132506789158952),(432,4575067281746565644332),(433,53881573187643),(434,959370085729984564),(435,139100906020916),(436,81922609545268),(437,118211392823431),(438,6510092319),(440,3726625152293264719880),(441,1260124147566169272217440840783960966800007174),(443,106115691282591),(446,10268180532),(447,76473450461726246140805320),(449,1139547611097506007),(457,76473450466227646342176944),(458,68723839303727),(459,12684894273),(460,3173222815785440944134),(462,33853944789827131569438764),(468,68724644716614),(471,4169419077551936315397),(473,981899631423725713),(475,9445746392766927339679),(479,4706091021332959424652918833717288),(484,309519165554845425396550680620),(486,56630687637529),(492,132506789388328),(497,128108474212392),(498,34155881083305463906639880),(501,132506789404712),(503,128108608430120),(505,10268082216),(508,4612235519709502054408),(510,67076786659347),(511,8523364153085175996551),(513,37783101286531714861309983),(515,16107151463),(517,16980549684),(518,1842001386330562566),(521,6612318096553315727870111797805062),(525,16443416628),(526,16443547700),(527,35736275591190),(528,4362330137),(530,4575080792545514864660),(531,8560320698773867495464),(532,79171347292193),(536,1139527817539190980),(537,8892362092100639424552),(538,2535556246633323030260554492166148),(539,224306412503116),(540,25389360889486201973784584),(541,269898737031286865928363638804),(542,72846340961486832418758792),(545,68726322372668),(546,277332120254983152427275223071),(548,68727664648261),(551,9076883578784056729640),(554,9298167925025503092800),(558,69823915254531130474790952),(559,134698496884788),(560,4169428084751191253033),(561,7859159749997756579892),(562,9298239993615932465245),(571,62129185734692),(572,8523395679382683246727),(574,9187564039927511048352),(575,8302039252440206442526),(577,391853302507372569),(578,5192920848324822349292646183731230),(582,968391031027605556),(584,382849953690755077),(588,1135012669818077308),(594,309512818251381413798393987076),(598,118205084131381),(604,8855477612803018793106),(605,567044245771607813137906212885),(608,8892344071655957995680),(609,4630945797),(610,1031442526463230085),(612,139100905914420),(613,73751411710883022854365205),(619,134698496589876),(621,7382229017),(623,1026937826451808308),(626,37222907386745191705872268229082251401),(630,118207567241319),(632,8855477612803018793113),(634,8449577176787116400692),(635,117107988676660),(637,37781182604450224970850308),(638,20771662165439751357913012605045538836),(644,7933059301438864654366),(645,614076293828537355352895692841),(646,33551454891329966674599942),(648,2271810629665761341916591599796233),(652,1139537714687353033),(657,1153045206041075745),(658,1108007568553976006),(659,9076766471448373223574),(660,14429249577),(661,68723436593172),(662,990909030103818292),(663,968391031362986036),(664,9335137994716412043477),(666,122060220711062),(668,18611443501404090506667751865548259352),(669,1013428127551529110),(679,990910129816936500),(680,1819489986874253350),(682,74357203016031898994720918),(683,8560320698774203703348),(684,10201260085),(685,3542193746401240399948),(695,2535581003922877761965156278419502),(696,1567320846489067604),(697,2662693),(698,2515296120555173560501327949799492),(699,1031442526463271045),(701,9445872513899807907892),(705,8892289993818228981784),(708,626470506440724837014913581108),(710,8892393618947298459688),(712,74357940935341591244529716),(713,29319587423469845386362905),(715,77380144799411771429888153),(717,255041340164770593153394876420),(720,77379554494589265062920351),(723,79169199546393),(724,9076811512392852299977),(728,8892371100950303449128),(734,9335097462319832473640),(735,37480279454750158468251680),(736,4169319985165457760281),(742,56628003282952),(744,76473745600622026812989589),(746,508960089106194437),(748,30225064136417872282050581),(750,70126147105815334437290036),(751,1787958191271911444),(752,76473007717344430653481012),(753,68010194902618253036880031),(756,26391030841349),(759,574473395282612384192801513524),(761,213861857525859),(766,4501496501875354517541),(767,8449622218285310992597),(770,31133566421667903223046150),(771,1008893184392568857),(773,122407318287173207724179460),(775,9445746395516645925017),(776,68723033874473),(778,1062977070777794724),(788,968391031631585332),(790,1108003719926767639),(792,1121528813736173783),(795,1013430326977044532),(796,105563720261665),(797,8412719718539650170910),(800,1085494519158644788),(802,116556286443604),(803,22541666254855),(805,9076798001590547038340),(807,4612118413475410706462),(811,626472924403035514169408888864),(830,119687825511375798970826793),(832,68726255534125),(833,37480832969673354212917292),(835,56631425908743),(836,13429788191944442880044),(845,68724778934280),(855,46733271146501),(863,237713202704231689755954495508),(874,1947346556553066002480779428552724),(876,4990062091780815136696132941717512),(879,238718270792998917),(900,1153060608666992819),(913,117661972545566),(915,1842040971433844782),(933,68726054076475),(977,8892371093253319286929),(983,216055242866692),(984,218254266122244),(986,213858904293420),(988,222652312633348),(989,3318039),(995,33853944789827131770781740),(999,88520953937936),(1002,67076719501344),(1009,3350807),(1013,8188207151),(1015,3350811),(1018,8855121755854621450264),(1020,3318049),(1021,3350817),(1024,3252517),(1028,3252519),(1029,3285287),(1032,27203930345656096844718101),(1034,217707194990636),(1036,222105241501740),(1037,224854020571180),(1048,17594266624020),(1056,3252551),(1057,3285319),(1060,220458121805900),(1061,222657145061452),(1062,217709342736460),(1065,14757823148216879308818),(1067,9445818460806795624557),(1068,3318097),(1069,218259904036963),(1071,224307217989731),(1072,216060880781411),(1073,508966136890007593),(1074,563017030140862524),(1077,3318109),(1078,9003096605238333579460),(1082,3318111),(1086,119988027657779468155691029),(1087,3285359),(1088,7858875987482875699241),(1091,8892371098750474723463),(1094,959377234770149510),(1100,4464571486330379632665),(1101,138542827675701),(1121,7584096335),(1170,1121512861085368344),(1172,16979533911),(1174,17593863946245),(1175,1153060607929049303),(1220,1040453574142926980),(1223,7584145430),(1225,1024094),(1228,770131),(1229,46733271146521),(1232,8389402655),(1233,712723),(1237,8188207207),(1238,141304224686144),(1241,1007638),(1245,434198),(1246,5838905375),(1247,418877101442629640),(1248,40134322102279),(1249,8389361724),(1251,87421443301508),(1255,8744711522236567945300),(1257,9297884160865784561694),(1262,29017724957496355706208286),(1267,454914145604149284),(1268,495452590437032015),(1269,1040457422434017446),(1270,1040449725517078678),(1271,8389509214),(1272,9076811512392851906713),(1274,68723839295520),(1275,62129319952425),(1276,9003024534998502449353),(1277,1024110),(1280,16846086294),(1281,25993786824731230134648836),(1282,12953264168),(1283,10268180520),(1284,3557064724),(1289,9445872508951536042172),(1290,269901457077455982749745725444),(1291,3320765255823988736044),(1292,508960088569225241),(1293,76171329655755785862004884),(1296,15053106167432971141196),(1297,1139531666433941652),(1300,7584145502),(1301,1044947826982305928),(1307,1013428126947205273),(1314,72846562326919316090921136),(1316,9002993009801110864020),(1317,328785314934104086),(1320,3542202755249963958348),(1321,118207768879236),(1322,252565763055637102942576877574),(1324,4026966036),(1325,117661972824128),(1328,117108257235078),(1329,7933005262641651941521),(1330,8389492796),(1340,563011532918104124),(1341,33854018585810625662386222),(1343,770086),(1344,508967237811183693),(1345,53330676416543),(1351,68727060865116),(1352,132506252427473),(1358,7382818854),(1359,434214),(1361,486444291267928137),(1364,436899746289295377),(1365,8389492828),(1366,54431530385428),(1371,633901471333153050184327495884),(1372,62126769381408),(1373,11879637126),(1376,508960089106333704),(1377,4169401049959085973529),(1388,130300517498972),(1389,454914145604223049),(1390,16712114228),(1392,1368117),(1395,37783101318059662709833774),(1397,454914145604149268),(1400,328785314934104084),(1402,454910296508121096),(1405,328801260268757017),(1407,436871705521209361),(1410,122105234316143551899140102),(1412,33854018585804027250221100),(1413,7382818857),(1414,277332120254906584634660798468),(1415,1819489987478298665),(1416,463926289976598566),(1419,508960089106333764),(1420,46732801245209),(1424,67627213692996),(1427,125352715100269),(1428,454910296977907782),(1431,1139543212379906212),(1432,56631627399209),(1433,8191322753158515671172),(1435,8855337914892839886880),(1438,1958013),(1439,105559626096665),(1440,279801652587471652243129090089),(1444,2550390809),(1449,3557081110),(1452,139103053717710),(1454,5839044630),(1459,16711360564),(1466,33854018585804027250196524),(1467,116556621946973),(1468,1108007568553975958),(1472,1098996520874180756),(1477,328789163828887577),(1483,1040455223410835663),(1487,563005483926495240),(1489,9445818456959310045329),(1493,60480052314153),(1495,8389320735),(1498,1040449725516685447),(1501,563012081533165641),(1502,9445746393866908729503),(1510,109408319979558),(1511,9445872513900143747260),(1514,98531513046213137300832328),(1518,122060219932713),(1519,9445746393866908999839),(1523,3579051198604076458009),(1525,56631627399206),(1527,9335151509363249086587),(1529,247613700556333164107648778244),(1531,8892371098750474584199),(1538,9076838540037124833374),(1542,15905824860),(1543,9298185943824139460677),(1545,68727060570172),(1547,1567320846489067599),(1551,1824004580007124998),(1555,454896551270432809),(1558,633901773675301931280441508016),(1559,15053106176229332672544),(1560,1466390),(1564,3136320334185749331972),(1565,508960089106317320),(1570,9076766467046702309459),(1571,382843355748802580),(1573,62126769430560),(1574,218254736023556),(1575,22542136057863),(1576,62129320009769),(1578,3355697177),(1579,794715),(1580,1837530776884428881),(1583,35737282355232),(1584,2361457992901419450412),(1585,968387732626989209),(1586,60480052568105),(1588,6308487193),(1590,37782916814587380084842549),(1596,6912786473),(1598,37480722248671019093557292),(1600,901179),(1601,27808430148951558582378502),(1602,1842018978986401800),(1604,217709812637772),(1605,15435374631),(1607,8187682863),(1608,436895898267099168),(1610,204819),(1611,53332421550112),(1614,50583642480708),(1615,968361341193601156),(1616,1040453574142976132),(1618,623995533130310267332200112324),(1619,68727060684848),(1622,711630870041600041),(1624,9002970490153102155909),(1626,9076798001593969721415),(1627,7382769695),(1631,1004420928229703839),(1632,122609976574111),(1634,1007654),(1635,53330676416537),(1637,118210855485512),(1639,1841994790200295428),(1642,3726625152843020312601),(1643,56631425687559),(1649,770107),(1650,9445818463005818880122),(1653,33853465129440271045066768),(1660,401455),(1661,68726255427661),(1662,68725651284027),(1664,1071983720276877513),(1665,1040453574143418569),(1669,382828510462550021),(1670,56630687899673),(1671,981902929958609095),(1676,9003002018100078477460),(1677,563017030409297997),(1678,30528771529027799841030148),(1679,1085494519158989007),(1680,463924644199129120),(1682,463910896545333273),(1683,22542538678277),(1684,17594266624008),(1685,1639378441399312433),(1687,475422778704764485921533329460),(1688,55531578957860),(1689,6912548886),(1690,8188076111),(1691,53332488224799),(1693,1040449725718405270),(1696,1826941),(1698,122060219670551),(1700,55531042119757),(1701,3394583761165180215321),(1702,8560329699926614810760),(1706,55528894308372),(1707,138553499295951),(1708,9445872508951535780027),(1710,74357129229057800495366290),(1712,1108005919286091926),(1713,222657614962764),(1720,56627600547865),(1721,131945757745184),(1723,1040453574143320214),(1725,70126110207823587592184006),(1726,35736879628305),(1728,56628070391844),(1731,8389533799),(1732,1040453574142902404),(1735,436892599463739424),(1736,549493036985049138),(1737,9003096602489420095684),(1741,6912622639),(1747,88255311515560969450618884),(1748,454914145603756037),(1756,1139542655241158743),(1762,4612140911129562128406),(1765,968384431474663519),(1772,1108003720128938134),(1774,62128715882575),(1775,37480832969667857997201445),(1777,53332488495135),(1778,1098999269787607236),(1780,508946894630887441),(1783,1108009218089869462),(1786,52232909922324),(1796,9445818456959444811977),(1797,8892371100951109099721),(1798,12684107808),(1799,76473450434700800018350225),(1805,1040449725516734599),(1813,1108003719927685270),(1816,3557023769),(1818,9335174021313602404500),(1819,1098995421161300116),(1822,67076786634805),(1825,1031448024021835924),(1830,1121518367436087431),(1835,9335137996365948010660),(1839,9335174023513430990996),(1841,35736879620113),(1842,8389402711),(1843,1139528917520589001),(1848,1108003719121936531),(1849,35738154688537),(1858,5838905369),(1862,1040449724912705683),(1866,463918595274252313),(1870,1139547611433148617),(1872,1031445275377049801),(1876,8892375602350102446216),(1879,55529364168745),(1881,1008928926910234782),(1883,123160269267102),(1884,9335178535360133562461),(1895,123709689569481),(1896,495449291566358576),(1898,77380144848943670346776751),(1901,1783494178157273166),(1902,29319882602904070756810756),(1903,9445818456958974992544),(1907,184665178586120209),(1909,1031442526463664276),(1910,139102919499972),(1912,28715161434176124608938005),(1918,24192007454724),(1919,9445854497302610878665),(1923,508929300431577105),(1924,4575301489820795904048),(1926,9335137996365679403184),(1928,1139534415213011092),(1930,1837521980522930254),(1931,6912647209),(1932,454892702778163205),(1939,2271751207637107473949635981131780),(1940,4094124070),(1941,6912614447),(1942,3557154823),(1943,508967238280945737),(1944,563012081197359145),(1949,2535548814156867580247910194921476),(1950,27203967239142594794635270),(1951,563017029335531597),(1953,1842018978516606982),(1954,712735),(1955,9076843046387409870887),(1957,62127776063527),(1958,563017030409134125),(1959,307043285955912527111399260236),(1960,563017029805154349),(1961,10256777042040268718098),(1963,8523427206779434082451),(1964,1040455223679312073),(1966,901142),(1968,382851053470777349),(1969,3505273228957730586668),(1971,123709689569425),(1972,1040453574143418566),(1975,9482747966750479745108),(1977,30829305680793252013326340),(1978,7584145478),(1979,6509813785),(1989,77380587593335931865243849),(1991,807167736395659413863899660294),(1996,954796109908557849),(1997,98531217821736868141146180),(2001,67077793480751),(2002,67077793480783),(2003,53332488609865),(2008,1918569482702643314692),(2010,13503521126143398363185),(2011,53330676514841),(2017,454892702644117512),(2018,9076870068535266394247),(2019,8892344070555909496992),(2027,56628070391816),(2028,1071984270166507591),(2033,14647264289761727758386),(2038,35737349382169),(2039,11878801468),(2040,5839044633),(2045,6912925737),(2046,328789163828871193),(2047,55531914371117),(2048,1842007985816510510),(2049,240188478282967622498522669102),(2051,68726725238869),(2056,29139205824517),(2061,2140029502324100751364),(2066,14647174208971610841094),(2067,33852284353152725176074256),(2068,67077122302031),(2069,8389353559),(2072,563005484866117705),(2075,382819713698390024),(2076,37936372719621),(2077,454917444138770437),(2079,12953264180),(2080,436891499951816712),(2081,3726683708984293662752),(2086,62128782958640),(2087,360328106927792153),(2089,1787951594671849476),(2091,62126769537065),(2092,68726725271643),(2098,68727060570157),(2100,563003284097769497),(2101,4575224926977527496780),(2108,7584145467),(2109,128108608659496),(2110,1040453574143418518),(2115,4575080794195117850668),(2116,1753300),(2117,9335174023513430991036),(2121,508960090515800137),(2122,53330676359185),(2125,1157557610485874752),(2126,222104771739692),(2129,1044962120431878238),(2130,12952436760),(2131,62126769250321),(2132,2619671858843062804484),(2133,46732801286149),(2134,62129655259183),(2137,52232909922372),(2138,2515268884362967553689804870402126),(2140,68725315878991),(2142,3579096234047372976132),(2145,26391030702085),(2147,52232641372210),(2153,4575080794195117875246),(2155,1013398437112299536),(2158,37480242588286357860892692),(2159,9335137994714801250492),(2160,7584071727),(2161,1157564208629153856),(2163,1008928926910283980),(2166,139103322218702),(2167,8389320783),(2180,508960090381033489),(2181,9003096602489420095689),(2185,68723839066137),(2186,4575080794195117850661),(2190,8389042221),(2195,139101174472756),(2196,436866207963070484),(2198,436871705521192977),(2199,463924093771915289),(2202,16711688244),(2206,454910295165779973),(2209,62126769299481),(2211,74357793388417197140197542),(2216,1085498917339480236),(2221,309510702520629220342969499668),(2224,9187577559522687508681),(2225,1153045214564819104),(2238,1031448024424554697),(2246,8560302679977648242821),(2247,3394583758416736583686),(2250,1040455223410417796),(2257,292756517445353489),(2258,217706725228588),(2260,15906611325),(2263,8781690632659889864743),(2265,212951378829067663806287773714),(2267,1237045),(2268,1736791),(2270,117106310848599),(2274,2292135137996457094706871322853380),(2276,4027015194),(2287,309515538814257543411032080430),(2289,127558851682329),(2293,68723033874452),(2295,127558851764311),(2296,1139533865389334624),(2297,16980295801),(2299,119860794851527),(2302,1031444175731146949),(2304,6510272537),(2308,6107619350),(2310,14631419981),(2320,382841706414252057),(2323,463926292795433001),(2327,105561505374261),(2341,4990005140187978568627219251593241),(2342,8412152194057900466201),(2363,73752777026738178687090836),(2365,3173222815785843671064),(2368,8560329703775375245365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2691592 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfc2d684e110a5 0x2034405886110ea 0x2a7c134820d100e 0x32047188475192a) (w 0x43c3a782e719c6 0x128c63e410f83b6 0x83c3a685990d9e 0x1aa405682a719f2)) (q (w 0x111c4ee41db821e 0x38c410786cf209a 0x1d343c686a919f2 0x1aa40ed82998fd6) (w 0x9a4078410f821e 0xb945048a591e32 0x2460488a9e83b7 0x76c081c1090206))) (q (q (w 0x17f417e4109821e 0x1b60368964855f 0xbfa15dc1d512b1 0x212c37b882d06be) (w 0x92446187eb18ae 0xa22124c6a91502 0xa22021c0450086 0x10c0b4803f0076)) (q (w 0x12a01dc5bf1a56 0x17247a586d10502 0xf9c01d816102b6 0x180c444840d1082) (w 0x1bcc4258437109a 0x1fac62b878d1022 0x4343548a811186 0x42435482990492)))) (q (q (q (w 0x2a7a01dc00b021e 0x3b3c6a64043850a 0x239468188e0808b 0x40c07980428097) (w 0x1fac66382668213 0x43847f686d1209a 0x42415490ad0d52 0xac4ae403b8076)) (q (w 0x1092084c94f02ea 0x23a2087c1db036a 0x43c79680f103c2 0x282452c81d3165e) (w 0x23ac081810f85ca 0x12a081c03b11da 0x2c08182a70b16 0x284087404b91d6))) (q (q (w 0xec47588ed0096 0x51c481404b91e2 0x40e4a7893f12e6 0x25c2087c1e511cd) (w 0x3c4168893d00b6 0x2c6404a83150262 0xb9408782bb1336 0x2f7a02dce310206)) (q (w 0x2514484909b099e 0x38c402d895512f2 0x2c476804b00da 0x1cf4199403b8076) (w 0xee01d838100a6 0x12e4a8802b12bd 0x141428385c71331 0x4340a984c32022))))) (q (q (q (q (w 0x7e44f5863a80b7 0x10fa04ace3116a6 0x340c2dd85b9077e 0x7e42c590a281e3) (w 0xea081ca9f2502 0x2c470403b8ab2 0xfbc07888d8821f 0x23ac0578e310142)) (q (w 0xee0fa810f0076 0x54e17286df04c5 0x2546719087184d 0x340c73381270b16) (w 0x25609e82e51a76 0x2fca0b0cae113d5 0x49c0948ce3188a 0x5844ad8315210e))) (q (q (w 0x2c6aa864705fe 0x1b7c09e83f50e72 0x254050809505ca 0x54c087803b11d6) (w 0x16ec46c403b8076 0x2846818a2316b2 0x2bc0808e3111c2 0xee01d88eb0016)) (q (w 0xeca04ac5bb0339 0xec478410f898e 0x9840d5403b83ea 0x366c3518c81003a) (w 0x724212401d85ca 0xbec0bb415394b2 0x77c0f0815303b2 0x366c2f886870c0a)))) (q (q (q (w 0xc427c88e905ca 0xec470801d11da 0x3b7468e41538016 0x188437f88e905a2) (w 0x3ca41348d3521be 0x10941a681ab0e9e 0x2847cc88df015e 0xec1728d9b11c6)) (q (w 0x23840a9801d11da 0x14c494803b0016 0xe241a78210803b 0x6c480889bb018a) (w 0x252200ec03b003a 0x1244a540df81be 0x34e0698153926a 0x5943d782d112e1))) (q (q (w 0x438c1a5839310de 0x23b41638df50b5a 0x1a8c355833919c6 0x6ac88a81310252) (w 0x366c1a681d3062a 0x38c44cd8b19015e 0x43428e815305ca 0x752057c0d30576)) (q (w 0x47c403680050046 0x2be02980af00db 0x34e35681ff1539 0x1e22057cf17015d) (w 0x114421b874d1b22 0xb943558621096a 0x1bcc4f44161953e 0x5de3c382390f1a)))))) (q (q (q (q (q (w 0x1a0c0b081ad2021 0x6c2b881770d46 0x216443584c31e32 0x3cc17790010f72) (w 0x29646cd8c9504d2 0xb94062828d1412 0x25c200dc0af0a3a 0x6a0b0c94b0976)) (q (w 0x6e005803b003a 0x2f542d6884110e1 0x1bcc3a6862508de 0x3cac3c3878d1fda) (w 0x16b44cc419d8d5a 0x1aac43a850509c2 0x166c0bb88190042 0x67471880c51632))) (q (q (w 0x6c0ced221021a 0x2c00e80af0a3a 0x61c029401b8076 0x61c002819c830f) (w 0xec00e80af0036 0xac471401b8016 0x6e00d88f0803b 0x239401dc3ef01e1)) (q (w 0xfc5a940af91d6 0x14ac0b78111189a 0x3f8a01fca59044a 0xfc0018f19027e) (w 0x47ac29582250496 0x1d1c0568a5905ca 0x3c4135805a81e3 0x1d1c0568a5923d6)))) (q (q (q (w 0x2c8f580f1049e 0xf24555405b8036 0x27ec4c98c5701ee 0x238405788d881e3) (w 0x268402d80a10016 0x44202dce850036 0x17c478c868700fe 0x1fe88e82e51b36)) (q (w 0x27416f84d30435 0x24dc47d88af05b6 0xd2c03f88e90062 0x67c0d788ed049e) (w 0x1f042ef812b03a6 0x205440d88191412 0x268430e81d90f6a 0x36c88e82e51b36))) (q (q (w 0x2c00d805b11c2 0x288202dc01b20d2 0x2b401f407f8ad6 0xeda01fd1eb0e8e) (w 0x463465040a1838e 0x20241068a9e815f 0x2b401f88150002 0x6c29591eb0e8e)) (q (w 0x24dc0a388fa807f 0x259401d89588257 0x23ea01dc97311fe 0x3d641fa847f015e) (w 0x23ac1f788e50056 0x16c00588e10076 0x4aa01dc03f021a 0xfe47388e10056))))) (q (q (q (q (w 0x4fe2b2856d0c9d 0x23b4472803f04be 0xac0b0416f9b0e 0xec6c3801a82c3) (w 0x23b401f88e4830f 0xec0b7810d030e 0x3a1402d801b0016 0xfe01588e48077)) (q (w 0x291201dce310075 0xfc471416f85b6 0x2384742810d030f 0x67602d88e70016) (w 0xc0c30083950525 0x1abc8f58105188e 0x61c470410586ae 0x6740058e85020a))) (q (q (w 0x16c473801b0076 0x2c01f88e08077 0x16e43e8224807f 0x4160888221153d) (w 0x42ac05681119632 0x1d1c471810d23d6 0xfe00d803b007e 0x47ac855813d0221)) (q (w 0x13ec757410d821a 0x44617286df1b8a 0x15e02b80db00b5 0x447409e81051411) (w 0x259202dc2e50dbe 0x44402d805702c2 0x256202bd11d027a 0x21f402d4105821a)))) (q (q (q (w 0x447408280db102a 0xec0058057027a 0x2c470801b007e 0x16946ee90b88017) (w 0x22f4742800a8037 0x16ec1b583048017 0x15f45ac83c51a1e 0x1cac2758a230a2e)) (q (w 0x3d641fa80ae8077 0x15e2da83ef007f 0x223202dc0c502ed 0xd2c0468ea917ee) (w 0x12e427985a8811b 0x2a057c739019e 0x390c16c40db940a 0x94c5da8a61001e))) (q (q (w 0x1cbc0f685b109d6 0x1ce42fa844f1a3e 0x281414188de820b 0x44c478410d8016) (w 0x3202082c00b020a 0x7e411886350d42 0x4460628a9f04d2 0x4144c5831d1282)) (q (w 0x41639c85f50016 0x44e1f5809f0879 0xc7c786834d1fdd 0x37bc21f88f102c3) (w 0x26ec081812707f6 0x61e1f587390506 0x6764c9862d1375 0x2b6c636875f055d))))))) (q (q (q (q (q (q (w 0x67426e84eb126e 0x36c49e893505ca 0x2c08987390e8e 0x6ae06d89448227) (w 0x2c0d5831d11bd 0x112089c1870226 0x23b2022c09f07de 0x239c47588e50226)) (q (w 0x1167ac80448227 0x23ac02280e511c1 0x396472800b0226 0x2a089c0110275) (w 0x3945034187940e 0x412072c8e70016 0x2c83d81a9021a 0x41647588e501ca))) (q (q (w 0x17d439c907b0221 0x1ff41128078821b 0x137471e85f310b6 0x1d1c056911d033a) (w 0x43446f40798e72 0x39408286c311ca 0x43618e88f0820b 0x3942fc8079020a)) (q (w 0x239c475800b11ca 0x2340a282d280f3 0x2c0e080530e7a 0x50444d81b2811b) (w 0x14c01182831302 0x23447b40e580f2 0x2c4438a0514c2 0x3f1c2d08596811b)))) (q (q (q (w 0xea2082c1cb0f42 0xb944c98f63218e 0x7dc88e8747015a 0x140ac89350266) (w 0x23403c911d0016 0x39406d8945175e 0x14c03c802311ce 0x184478408d91da)) (q (w 0x296a030c0790506 0x234030c061140a 0x23603c800b0a3a 0x124c2c581c10bd5) (w 0x2a7c7a590e11212 0xa0c4c081411e8a 0x1b0c39e83810f4a 0x1e447380530046))) (q (q (w 0x422404681870016 0xb02046c0790a3a 0xb9413489a31136 0x23403c80230bf2) (w 0x48bc06a40e580a6 0x5cc04484ef01ab 0x7044e3818b0202 0x1d1c5d788f7223a)) (q (w 0x8c2fc80db128a 0x2340f6872f00a6 0x394005807911ce 0x1e4005851d00c2) (w 0x23613f806191d6 0x56417e826d05fd 0x41f40ab40db8016 0x10c143878d0b16))))) (q (q (q (q (w 0xc4c13480db069e 0x18744dd8127018a 0x187414182e509f2 0xa0c49c40e5830e) (w 0x44630e80611cca 0x2cbc056811712cd 0x49ec07981d30086 0x47bc13481390732)) (q (w 0x37c52d836d018a 0x5641f5811111e2 0x187403085c30016 0x438404840ad81ca) (w 0x36e42ca89a30baa 0x285a048c05300c2 0x230c1b98567041e 0x4e44b58321094e))) (q (q (w 0xc4c1348c570122 0x37c1b680c51376 0x2b452d811111e2 0x170c172800b02b2) (w 0x246072861d00c2 0x10c14f82871da1 0xc840e980f30486 0x7e44ab927b032e)) (q (w 0x234062831323de 0x24404f83ef14b6 0x1874030800b02b2 0x40a021c2e501ca) (w 0x10c00b83ef07ea 0x2814072861d00c2 0xbd429340438016 0x46f402940618296)))) (q (q (q (w 0x264c2268a50811b 0x237c1ab8a651386 0x2c5028e6509f2 0x23c2046c8e5011a) (w 0x23484440919252 0x2c0ac80b2811b 0x23428e88df015b 0x157c55487ce8167)) (q (w 0x37e005851502e6 0x29841e9836b0861 0x13ac20480df023a 0x37e00588d90e56) (w 0x8cc00780590851 0x1aac3c18cb10696 0x1bfc06f805b11c2 0x22412385f90be2))) (q (q (w 0x3d4c070800301de 0x205447687bb1002 0x23ac6cd84ad05de 0xd3c478872b0566) (w 0x315c09380db1402 0xb9406289bb04d2 0x5641b684eb09f2 0x147402188df0016)) (q (w 0x352001c0b3011a 0x13ac0ce87470e02 0xa3c256894080b3 0x3c440808a59069a) (w 0x16649d8059128a 0x226046851d0159 0x26ec093827511d9 0x12b447388f10056)))))) (q (q (q (q (q (w 0x224046851d00f2 0x1474001807900b2 0x400c52c4003811a 0x1aac47181970642) (w 0x2c0ac8d9b00b6 0x147417280170812 0xc1b688eb011a 0x10fa00bc8df0086)) (q (w 0x1e541a5892f1f16 0xb7414e404391da 0x25d41a58243053e 0x16429d804280b3) (w 0x23c447191b303a6 0x27c0bb84ad0d42 0xc00581590812 0x1e41728d9b018a))) (q (q (w 0x7e4093851d002e 0x26ec09b8181153e 0x188c3c34043811a 0x5428284150dea) (w 0xbbc17d87b90986 0xe1c0d38f2680b3 0x9a406286af0712 0x2382044c9bb026e)) (q (w 0x9a454f808900b2 0x4dc00581592366 0x1e41728d9b1376 0xe22044c08d0a3a) (w 0x28a402d818500b2 0x238c8d980890d46 0x2c0ac81370086 0x366c54f89bb0006)))) (q (q (q (w 0x147400b807905ca 0x4372021c08d04d2 0xff43a68321182e 0x2c143dc886b09c6) (w 0x65c10585f1227a 0x366c134804311c6 0xc005815905ca 0x23428e801700f2)) (q (w 0x193a001c0b311be 0x281400140178aca 0x43447340038016 0x1cf410e40438016) (w 0x236202cc00300a6 0x13b4475405b86da 0x23ac78b800280f3 0xc6c68083d48113))) (q (q (w 0x36242aa8eb70916 0x1ce4004814d07fe 0x1c64602408d87ea 0x49c6bb89ed0b16) (w 0x1ce454f89bb03f2 0x399c01d409f87ea 0x27e04f80888077 0x13940b940ad81ae)) (q (w 0x298439c8e2b20fa 0x23c2059c4eb176a 0x41f475985150e56 0x2ed453087391c56) (w 0x46dc005808909d6 0x434c7e140c58b86 0x1cac39789811d5e 0x162c0318e3719c6))))) (q (q (q (q (w 0x38ac83e8173087e 0x3140a581bf1ac2 0xc02c8381027a 0x13ac5da8a610e72) (w 0x19a031c00b0112 0x15dc48080679102 0x23e40dc80b314a6 0xe0400181591342)) (q (w 0x2c30e809f00b2 0x18c30880890b86 0x19c66540b38006 0xe04001815911d2) (w 0x38dc397800b00b2 0x35847158dd9087e 0x18c30880b30296 0x298439c861d0006))) (q (q (w 0x2c04484eb176a 0x18c021805880c7 0x2246a0907c80c7 0x318a031d1b700c6) (w 0x18c056406787f6 0x10e02c8043015b 0x12942d5813b1db5 0xaf4059c9931376)) (q (w 0x256447f813d2156 0x316001861105ca 0x241415e813d0165 0xc855861105ca) (w 0x179c2af84a48167 0x236409e858b057a 0x42ac05987a11326 0xc30882e511c6)))) (q (q (q (w 0x10c06280590396 0x2ce0058063015a 0x26ec4c481130cf9 0x162c2d585a30132) (w 0x27c4a388fb02e2 0x10c3ac80890006 0x2cc0058063015a 0x23e40cb81828133)) (q (w 0x147400581590806 0x2cc044861d013e 0x26602180030132 0x27ec0cb84750d7d) (w 0x19c21f409f9326 0x2c0a587391ac2 0x2cc220809e8167 0x10c04c818111c6))) (q (q (w 0x22428e8063015a 0x14e02981dd0087 0x3994031c04311c9 0x23b408288d88113) (w 0x26f404488e70016 0x684470409980c6 0x27c1388068813f 0x220430884f902b2)) (q (w 0x22404c800b0006 0x422402c805300c6 0x2e1f980038086 0x23aa021c58b17b9) (w 0x16600580538a52 0x2ed41fd8e71001d 0x1a8c58540638e72 0x2d64031805880d3)))))))) (q (q (q (q (q (q (q (w 0x13ac27a88f10a9e 0xc5b340598006 0x1eba04cc8ef0113 0x14e43ed82ab0bd2) (w 0xf8417580ed0286 0x31e435683130632 0x27e58586ab0406 0x16604c805903b9)) (q (w 0x94c04cc0030b21 0x347c227843323fa 0x107439c85f50c82 0x41e41b040ad8006) (w 0x2ce0018fb71132 0xf0c3218ca50bb9 0x31600185f5083a 0x33a06ac0030409))) (q (q (w 0x35e0158ea11aae 0x1a8c7ae812709d9 0x37e02c88bc81b7 0xc3bf850f08c5) (w 0xb2414a838881c3 0x1c6c070834d0a62 0x16341ec8e570e26 0xc20e818d0d16)) (q (w 0x3cac05988ec81c3 0x6c444c8cc7046a 0x3b606d88ea81cb 0xda447688d91c36) (w 0x108407288e71e22 0x39600184eb09f2 0x37c478805901c2 0xc10288de81c3)))) (q (q (q (w 0x8c47280e101df 0x1a8c65b402391e2 0x12e41b588d1117e 0x234c466811916b2) (w 0xac7758ea1014e 0x1642fc88c70b06 0x2382070c00311e2 0x44b445240f38062)) (q (w 0x4045ac808706d6 0x399c75083c3014e 0x44a2081c0031dd6 0x3bac0818101025a) (w 0x95485e89f68207 0xf3c091815c820b 0x40c470410d89d6 0x25423c8c9e8207))) (q (q (w 0x64477341118b76 0x2d64043836b1166 0x3a841e180a70202 0xc0158eeb1cce) (w 0x42439c81d0810f 0x160406d81190432 0x21c4a8894b1e22 0x13e407080f30206)) (q (w 0x21e001802311e2 0xd1a04fc36d013d 0x176206dc1950b72 0x6c45788a4b1916) (w 0x74c01b40e18006 0x2f3c384871301fe 0x237c3cb91271426 0xc34585f901c2))))) (q (q (q (q (w 0x21c01180df02da 0x6c46b9403791e2 0x3cbc225810481ff 0x23b43518c3b00e2) (w 0x118a081c07b1a4a 0x2540f881271862 0x107468c8b590222 0x36a04ac00309d6)) (q (w 0xda429e80ab8156 0xddc04a81190a12 0x70c1eb83a30522 0x23644518ac31876) (w 0x1ce42fa807711da 0x237c164810311d6 0x13e420e8f7701fe 0xdc001807b09d6))) (q (q (w 0x8c04380df11e2 0xdc29888e6806f 0x1e4476407791e2 0x239c78881cd0a12) (w 0x32d203cc0030842 0x48c0868afb029e 0x25639c84eb0746 0x3c09380ab08f1)) (q (w 0x40408c812102ce 0x2ae001873909d6 0x1e446f804911cd 0x8c04380df11e2) (w 0x8e0ee8077006e 0x10aa01bc0030149 0x29c1fb8659009e 0x13e00187370786)))) (q (q (q (w 0x131203bc03711dd 0x8c03b40798242 0xb423088d0810f 0x3fe2e88f1081b7) (w 0xe0c46980db119a 0x2354462804f118e 0x21c478802300b2 0x8e01188ee81b7)) (q (w 0xe0c0278b371269 0x40c92588ec8207 0xe0c2758737167e 0xa5455c89748207) (w 0xe0c08180ff1276 0x23c402c80db0046 0x44d401140db810e 0xa8a06dc00301b6))) (q (q (w 0xc0c6879507b2 0x397c185908a81ff 0x48044a541038006 0xc1b38d588213) (w 0x44e74a89728223 0x237c14a84830211 0xc0818031226a 0x4d457f88b68213)) (q (w 0x19642ee8eed021e 0xb4897894f0786 0x43e08188e70006 0x44c01684090335) (w 0x1640438109021e 0x36c47280df005a 0x8e47880230206 0x16600183f31179)))))) (q (q (q (q (q (w 0xf8c8be8ecf0bb9 0x23aa043c0030786 0x36e4c9858b17ba 0x3c7ab806323f9) (w 0x13d424684eb176a 0x239401180db0006 0x3994011406380b2 0xb8c0e9846281b7)) (q (w 0x2dd40fd8313044e 0x96c1a683511612 0x1d1c4fd8ffb14f2 0x119c36180df8006) (w 0x47c7218637087e 0x1b4a081c0030046 0xe1c179835115ce 0x167c35482b50716))) (q (q (w 0x264c4fd80df0b16 0x119c3ac81030f4a 0x47c7218637087e 0xc01180db11ce) (w 0xf7416a8baa8207 0xea455d8fd88213 0x1acc31f839d0dd6 0x19c4084893f2056)) (q (w 0x157c555826503fa 0x1d1c36184bd0bca 0x16dc0e0802308ce 0x17e401c8f4511ee) (w 0x390c31b843f09f2 0x22aa084c003023e 0x25042f58331097e 0x7042db81090f4a)))) (q (q (q (w 0x40c01c8f4511ee 0x239c31b8e43087e 0x17e408f806301b6 0x8c3ac84f9083a) (w 0xe645e800300b2 0xe4031c0032149 0x3d40a886168073 0x8c3ac841d20f6)) (q (w 0x427206dc003031a 0x40e18c831503f6 0x331c0d8825b016d 0x35449a41098e8e) (w 0x4361b2810c821f 0xe4011810911bd 0x1d1c8148003040a 0x23aa084c8e70046))) (q (q (w 0x2502089c109015a 0xe4089889901aa 0x2b44ba41138212 0x2394084811312e6) (w 0x34d405b8cc6815b 0x2de3a381b104b6 0x36c213810d11ed 0x23ac2fa80d520f6)) (q (w 0x6347bb8d871132 0x239c00186c30046 0x2b601c80ad11ca 0x64c68691e312e5) (w 0x13e4732897507b2 0x36e05680390046 0x312c61787270711 0x35401188df0362))))) (q (q (q (q (w 0x239c06d8039015a 0x3cc025896a815b 0x4164327404b89f2 0xf5c30983a90ce2) (w 0x23945bc85350e1a 0x96c2c580f9024e 0x10743a384211326 0x8c02585c3031a)) (q (w 0x169a025c00307b2 0x239446c88eb010a 0xc4c171846306d2 0x2dd458482870716) (w 0x12c53c834d06a2 0x96c210818d09f2 0x264c3a3878708ea 0x237c47680030046))) (q (q (w 0x1e2025c039015a 0x81402540798006 0x188c4a7404b8006 0x1e1c8f18b5d0632) (w 0xf64042c1350e8e 0x254206dc0230062 0x143206dc0db010e 0x96c18c82eb07be)) (q (w 0x34343c3831516ba 0x36c084c1350e8e 0x12c06a88df0046 0x23aa025c0ad0072) (w 0x16b482c867101ea 0x1fac39386a710f2 0x264c3c391431b0e 0x8c0c687471826)))) (q (q (q (w 0x36e07785c30006 0x263c042907b129d 0x36c04381350212 0x81449a40858046) (w 0x2160018085010e 0x3434475907b23c5 0x2b402580db010a 0x264a025c8ef0072)) (q (w 0x1d1c62f89f5047e 0x12c1c08336810b 0x253a043c03902b2 0x3cc47640ad9a66) (w 0x21fc430806481b7 0x27ec4c986b1111e 0x7ec032c7470d36 0x38c2ec83110406))) (q (q (w 0xc03d8af102d2 0x173412b902681e7 0x1ec1018d251fae 0x79c2b983bc81eb) (w 0x32482780210892 0x80c6928fd701ea 0x86001874700f6 0x8c06d80f311d6)) (q (w 0x192064c5f909f2 0x38c2ec81fb0622 0x13e42fc8af102d2 0x187406d807b0046) (w 0x3462032c0030192 0x254055886d2352 0x2cfc45188d906ee 0x17d403d8023083a))))))) (q (q (q (q (q (q (w 0xc0d7819f0c82 0x239a04acf7711ca 0x25447288df0982 0x36c0648065033e) (w 0x8601080f280cb 0x25ca032c06511d9 0x4b46c380ad0056 0x29c6e58198812b)) (q (w 0x252c4b988ff014f 0x253a055c0030046 0x254055802b1b0e 0x2ae6c38968812b) (w 0x238447580a711b1 0x25400180231eee 0x25601180650156 0x19436180d711c1))) (q (q (w 0x2560118759012a 0x2392053c0792329 0xe40258087012a 0x34940388104812b) (w 0x8c073806480e3 0x2ae01c804b010e 0x264c10390251911 0x206a056c0031386)) (q (w 0x2b42e3807f19c6 0x492c2538ac31e62 0x1d1c1fc87eb0d36 0x168c5a0407f80f6) (w 0x8dc64a843905d6 0x1d1c3f58c551326 0x29c46c40ad8006 0x1ce403f80ad11ce)))) (q (q (q (w 0xfe434d84f909d6 0x8c032807b0e8e 0x25405588e50c3a 0x19601c804b010e) (w 0x1fe2ad8449137d 0xe742238449209d 0x1fc3a38aab04ca 0x36c03d869b1cca)) (q (w 0x48243a384f90bf2 0x238204ac023026a 0x1b0c3ac88eb018a 0x29e01183cd012a) (w 0x5a41fc8e6500bd 0x6c053807b0662 0x1d1c7a29209012a 0x4d4043804b083a))) (q (q (w 0xc011803900ca 0xe642581028037 0x192a025cae710c5 0x26842c588bf1c9a) (w 0xc5b387371326 0x8c3188b67119a 0x17e001801b00f2 0x2d9c46889ab11a5)) (q (w 0xb4011874700be 0x17e47280030036 0x17e447080e111cd 0x6c01b804f005a) (w 0x8bc13d8d7280cb 0x6f42ff8e4d001e 0x1cdc0ac80650c62 0x6c03c8037009e))))) (q (q (q (q (w 0x6a027c05f11ca 0x237a02fc003014a 0xc00d8065a26a 0x2d9c45e404f809e) (w 0x3a5447040798006 0x13c03c88eb010f 0x6c018805f005a 0xc420380228063)) (q (w 0x6e00d802d11d6 0xc20e8eb904f1 0xc62f78aaa8047 0x1192026c003009a) (w 0x13e3ac89c31826 0x3a021c0431325 0x3a342ab8061011a 0x10742fa87392216))) (q (q (w 0x2572007c0030caa 0x1954026405f8086 0x74c6c088ea811b 0x17c08a8569011a) (w 0x3c361801b0bf2 0x27c4ae405f8b86 0x40a429c408d928e 0x1d1c585823b1ea2)) (q (w 0x7c541856919fa 0x6c36188f1011a 0x42a477e40958006 0xd64192843b014f) (w 0x264c5558fa7056e 0x2a0c04a894f0886 0x17e40468569003e 0xc00d88f10d86)))) (q (q (q (w 0xa2c2e38c0c811b 0x1e1c12d86a1010a 0x1b0c00d87471326 0x23c404680030c3a) (w 0x17e02c88f100be 0x167429a814b11f5 0x31e41eb8a7f0b16 0x8a046c95d0406)) (q (w 0x298c500830d0616 0x14a448188b70296 0x234001836d212a 0x3c32a868b0036) (w 0x2fbc3c3400f8b86 0x50c3f188468047 0x187c1768cd707d2 0x31e418983190d56))) (q (q (w 0x2361018b0b013e 0x2561b686c311d6 0x2cbc35083090045 0x107404a837f0b12) (w 0x3c001801b0d16 0x232007c05900be 0x3c472402386da 0x13c4029400f917a)) (q (w 0x17e00780590fea 0x2aac4fd8cfd01ed 0x17c472408d8ad2 0xc9405384fc80bf) (w 0x119408a8951056e 0x96c1a880f112be 0x1d1c4c9804f1a6a 0xc00d88f10bf2)))))) (q (q (q (q (q (w 0x25600d88e2809f 0xcec15b90a90875 0x31f41b0855f03e6 0x7ac431832d020e) (w 0xc15a8759094e 0x415c461838b013f 0x25447088ed056a 0x13c2e187a90bf2)) (q (w 0x16402f8c5706da 0x2192007c00f0702 0xc1be40318062 0x3e45e800f009f) (w 0x27dc2cc85c51e9d 0xc5c3d7405f8d46 0xfa4281883f1a4e 0x189c2cc80470df2))) (q (q (w 0x80c4fb82551756 0x6c8dc40478d46 0x1f547da400f801e 0x154419e8c810406) (w 0x6c41c58389161e 0x1a8c15f40a7912e 0x2094642820d00d6 0x358c78a88090f62)) (q (w 0x320479487d51912 0x159c1b0833d19c6 0x1ae00182590ad2 0x307c62c8825057d) (w 0x166413980c71e86 0x4c403585cf0ba6 0xe2464a8cf904b2 0x6c41c58c97083e)))) (q (q (q (w 0x29a055c09500d7 0x182c0d8838b056a 0x2540558c4f1a16 0x492053c00f0362) (w 0x163c3e340ab8036 0x3163ea85cf0ba6 0x31e47881cf11bd 0x6c05380950ad2)) (q (w 0xc2064c003031a 0x32406380030e8e 0x29c04a818d07b2 0x284a018c0030036) (w 0x157c05582c9135a 0x3cfa055c003014e 0x34d41ce844b1a96 0x99455580c518ae))) (q (q (w 0x1b0c2fc88f10e8e 0x316055800f012a 0x10da063c0a711bd 0x1bb47a186b7241a) (w 0x313c3ea849304e6 0x14ca064cc970ba6 0x22942c584cd23ee 0xde43c48ce50e46)) (q (w 0x449c0cf81af0742 0x1d443a287150e16 0x32400187970af6 0x15ec12987450ea2) (w 0xb2c3cb81ef0222 0x31434580c7039e 0x2547bb80310156 0xc6001801b001e))))) (q (q (q (q (w 0x320c3d8903908b9 0x81c426893f0d8e 0x325462b8d8713f6 0x1d1c33d8679055a) (w 0x25144a089c31556 0x35400185c308aa 0x3c0538031012a 0x320c81c87b08157)) (q (w 0x23b433c86c7109a 0x315c4fd8d35040e 0x270c5558265192a 0x29c4788b770e8e) (w 0x6c00780950062 0x2132055c0030156 0x119c7a740c5825e 0x17e468080cf0d42))) (q (q (w 0x7a43538f3c818f 0x191c0b385c70252 0x413c24884ff0572 0x15842af807b094e) (w 0x172c0628c588193 0x23ac06780c708ce 0x239406488e100be 0x15842b382c911da)) (q (w 0x143ac841d0bf2 0x14410b405f8006 0x120435c85570146 0x27ac28c8643091e) (w 0x23ac2fa8d01019e 0x14472804711c2 0x46bc0f340478006 0x3d3c40088eb0d42)))) (q (q (q (w 0x163c64483d700e2 0x3e9c5f384910b16 0x1ec25390931582 0x23944518007008e) (w 0x236400287590bf2 0x17c47691091eee 0xc404a80ab01de 0x1e001800f014e)) (q (w 0xd340018ad904f1 0x1d1c0c681b10712 0xd64049400f8006 0x11e0d880318712) (w 0x6c47d38c910b25 0x17e001892480a3 0x32fa038c079000d 0x4804472409386d6))) (q (q (w 0x28e00d8f6f058a 0x28c00280d911c9 0x202051c071000e 0x255c1e88009080a) (w 0x1c640bf845921ce 0x18541018e950e1a 0x5ec0528e570546 0x273c7b7894712c6)) (q (w 0xb42e185f90c8a 0xc00d86530e7a 0x1440d8821e8013 0xb432b8987054a) (w 0x2447081b10036 0x28c001913511be 0x3a004c00700e2 0x11c04a86530ad2))))))))) (q (q (q (q (q (q (q (q (w 0x44d2007c8df012a 0x3c00440478006 0x23b40038071008e 0xc50c80a48013) (w 0x26003800900e2 0x24003800300c9 0x1ad42c491f2800f 0x23c43ca811104a6)) (q (w 0x2600186410036 0x462007c003061d 0xc08d40518006 0x1c6001830a80cb) (w 0x78a040c00306b9 0xc56e40a38006 0x29e001840a814b 0x1072055c0030835))) (q (q (w 0xc18340c58006 0x32600182f0818f 0x117a067c00306cd 0xc24640d78006) (w 0x36e00184c881b3 0x135a070c0030995 0xc26f40e78006 0x3ce001836081e3)) (q (w 0x14b207ac0032499 0xc29741038006 0x41e001854e820b 0x34ba084c0031f61) (w 0xc630410d8006 0x45600185e08227 0x9da08bc0031b4d 0xc27b41198006)))) (q (q (q (w 0x476001828a8237 0x47a090c0030c81 0xc0be411f8006 0x22e001808a8247) (w 0x632092c003084d 0xc81f41338006 0x4e0018012826f 0x1762074c00301d1)) (q (w 0xc31441398006 0xe001801e827b 0x422200fc00711cd 0x16429481418036) (w 0x2600488ea8287 0x6c09091510239 0x5140048984828b 0x1e5447281110c62))) (q (q (w 0x2647880050d16 0x27ec1a883590479 0x85a088ca791326 0x18d47e2811104fa) (w 0x18fc39c89fb0d42 0x2400588eb0bea 0x51604a8143003e 0x10fc18c81271bdd)) (q (w 0x47431a868d03f2 0x347c39c89fb0d42 0x51449f85f50c7e 0x4dc0a180090036) (w 0x14472801f012a 0x2647688bd012a 0x1bf4175813922b5 0x44a0a1c3130632))))) (q (q (q (q (w 0x8a413e8f2904ba 0x19c40fc821714ca 0x6c08e8fc50c6a 0x47639c863f0bea) (w 0x59487684bd0115 0xf64099879501fe 0x132045c01f11e2 0x6c4718421027e)) (q (w 0x4cc28e8009000e 0xcda026c08b07b2 0x1340ac83810c62 0x1360a08009003e) (w 0x12447b408b81de 0x3442f640ef9212 0x382c02940d18abe 0x4372029c08b003e))) (q (q (w 0x1aac09c86fd1bea 0x1e1c18c8a7f0626 0xaec2fc8203198a 0x24003801b009a) (w 0x7ec2d58b0c81ff 0x1bc7ae8c950402 0x4fe0968b4918d2 0x24fc4a2816d1269)) (q (w 0x53602488f0828b 0x13400f80ff028a 0x3fe00480530116 0x6c2fc8021128d) (w 0x173412b81428043 0x1ec692869b1fae 0x17e401088e10406 0x22c029851d009a)))) (q (q (q (w 0x2772010c0ff0012 0x10fc2208d9305ae 0x1ad44f782530132 0x238204cc11d0d42) (w 0x31404c405380a6 0x4842fa851d000e 0x1ec34d87391a3e 0x25409f88eb00a6)) (q (w 0x13404580ff0042 0x2647681410012 0x8667181850675 0x8b40fd825d01e5) (w 0xbac8e2404d8456 0x1bc64a820108ea 0x31a462a84db0b46 0x1402029c12d1692))) (q (q (w 0xe9444286cd0d12 0x82450b87b5093e 0x2fc37a874d07b6 0x32040a489ab1eea) (w 0x53446f408b8d46 0x8240458176812b 0x361c05f814911c6 0x24351801b0bf2)) (q (w 0x1ebc7a18f608117 0x27742d6886f10f2 0x1bd43a6862508de 0x325451481310de6) (w 0x1a8c26d8f5d0f0e 0x25604a801e8133 0x22045c51d0116 0x22e475808b1b0e)))))) (q (q (q (q (q (w 0x47243f780eb0629 0x285c21b82eb06a2 0x94c064800e817f 0x23e40e280b101b6) (w 0x16f48538421115a 0x7c004893512aa 0xf44014802f0066 0x314099861308b6)) (q (w 0x2d22075c01b024a 0x277207fc4db1e8e 0x10fc53f849f0a7e 0xf5c1fd81f90822) (w 0x1a8435386330c6a 0x406a08ec7390a3a 0x4740a48f5d1902 0x324086411da15a))) (q (q (w 0x7142de80b104a6 0x47407789451156 0x1c0758de901fe 0x354019873900b2) (w 0x4401783a30ce2 0x184c22d83d10052 0x2bc00d80c50266 0x49400486c3003e)) (q (w 0xbe04585f520f6 0x451c17181f90625 0x1d6434e824d0232 0x184c092845b005e) (w 0x1ce4057907b0066 0x314099808b0bea 0x7c00486c30036 0x32846b08114805f)))) (q (q (q (w 0x17d40a585b500ce 0x2bc47040338e72 0x24361801f015f 0x140405c829a8163) (w 0xcb424f840f1872 0x32635486a701e6 0x3ae7ae81850f19 0x80403980c911c5)) (q (w 0x3cc12e8227045a 0xe2c01080eb0d52 0x2415a801b20ae 0x2c604580b1005e) (w 0x7c045803311b1 0xce47880b1117a 0x2c60fd8cc50fd5 0x32600486c3015d))) (q (q (w 0x338c0708f09231d 0x1704026820103a6 0x32403d8b8b1ffa 0x415c1c5834d11c6) (w 0x7c003801b018a 0x22c0198009056a 0x54c4aa4033805e 0xc641fe9052809b)) (q (w 0x32642d813b1366 0x307a019c0330129 0x1fe40dd8af11382 0x3860949036812b) (w 0x2436180af11d5 0x1cc81c841281d7 0xbb4075800d0002 0x218c07b85490dfe))))) (q (q (q (q (w 0x1c9c179884710be 0x415c832838b06a2 0x264c65386a90b16 0x17e439e89fb0f4a) (w 0x1d6400f851d0d86 0xbc4d582b50702 0x3600480330e8e 0x179c07b855f0ec1)) (q (w 0x27ec4c9858b0b46 0xb447740eb8e8e 0x3600680f78116 0x27ec4c986a70d7d) (w 0x914188813881ff 0x15942a4809501ba 0x264c07f864f0216 0x3cea04acbbb13f6))) (q (q (w 0x1bc37e82011e7e 0x31545a48c950b56 0x1be3a38993025a 0x1b0c00f80af0115) (w 0x1b1c36c40af8012 0x193c35090590d8a 0x1d1c1fc89fb1326 0xfe434d80ad01ff)) (q (w 0x24dc09b88c900f6 0x1d1c28e80070036 0x17d40178033001a 0x2bc004808b0e72) (w 0x1cc1d68f8e8037 0x213442080c90002 0x1ce4c985ab0b46 0x2ef40a58d611ecd)))) (q (q (q (w 0x435c3d288f71156 0x2eec03988bd026e 0x1cf439c851d0c3a 0x3fa064c6c30eb2) (w 0x2eec03980c900f6 0x1ce4057801b0662 0x1cf4045861d0bea 0x147400380c50bf2)) (q (w 0x24019801f005e 0x11c4c24007801a 0x1c07b4009927e 0x268448140078282) (w 0x14a4005400d8a52 0x157c69b89028037 0x173a00fc639020e 0x1ce41fd85250b16))) (q (q (w 0x2d6431c855f003e 0x240200dc01b020e 0x7e0038de30482 0x49c00f89a111ed) (w 0x342a6861d20fa 0x157c00d88f11436 0x2ac08f81070016 0xdb445f400d89d6)) (q (w 0x239c472800d118a 0x24dc1948958801b 0x3ddc47b400d801a 0x24ea00dc00d00b6) (w 0x36006801b0c0e 0x23aa00dc1051665 0x7e0a584eb13da 0x1f3c285402f91c2))))))) (q (q (q (q (q (q (w 0x7c1e99095004a 0x36409e814b0086 0x6044788059066e 0x3a00fc0070156) (w 0x23c38884291c1a 0x2d641e98e2b006a 0x36409e814b0076 0x13ac055811f020e)) (q (w 0x24c00d4025800e 0xec73380510236 0x7c01288bc8037 0x192404d8a2a803f) (w 0xce39c806107ea 0x7e472801f11c5 0x41f41eb8b31127d 0x52c66085350016))) (q (q (w 0x24dc49c88c5027a 0x7e003801f127a 0x1c07a80b711e1 0x3bc41b1401b8036) (w 0x41042f88d2119c6 0x144444c80f302d6 0x96405b898112aa 0x331c1c48c9519f2)) (q (w 0xd600381b101ea 0x338c1b1884910a5 0x3cc2f89043054a 0x315c44c88e911c2) (w 0xe2c11a8c9519f2 0x1c0d880f51f6e 0x23bc00d80350eb2 0x6200dc00d003e)))) (q (q (q (w 0x6600381b101ea 0x641b185f11131 0x3cc3a78ce30faa 0x33e462b813104b2) (w 0x331c20f8389192a 0x6e00d88e28033 0x25b44b380b70031 0x60407a81b10036)) (q (w 0x237c003800d003e 0x18e41c5400d91ce 0x3445e800b056a 0x23c46c3802e8033) (w 0x3445e8019004a 0x162c7b489028033 0x424c230814b07ae 0xa40cf8173162e))) (q (q (w 0x129c1e982130ba6 0x157c1d180190812 0x41c06c813d0016 0x1c00688bd023e) (w 0x2cc6c388988033 0x6c41c582b10552 0x1c006801901ea 0x239c47288e311de)) (q (w 0x29ec640400d91be 0xbe43c4401981e6 0x6e053855f0b8e 0x138c4cc85c90025) (w 0x23a200fcadb15d6 0x15d400c4025800e 0x8d46488d8f19f2 0xeac62b838b0712))))) (q (q (q (q (w 0x8ac01e81088033 0x10ec0fd90c30632 0x1d8400181111a6a 0x8c1b687470ad2) (w 0x228c01988ea8007 0xd3411183868053 0x172c00d8a7f0832 0xeac00c801f0b8e)) (q (w 0x4254014802511c2 0xc45e88ed11e2 0x164006805b0046 0x40c467d864e8007) (w 0x35244218f9a8033 0x11d42d6906b10e6 0x2e417c87890f0e 0x6e05383ab0abe))) (q (q (w 0x439a001c00311cd 0x25c3bd87790d32 0x10246658a010a6a 0x7e003814b014e) (w 0x8e003809f1299 0x285477e80e30025 0x218c1968b290082 0x129c1f283af0756)) (q (w 0x32b400f802311c2 0x2341c5834d11e2 0x2c15a905700d2 0xdb436187a909f2) (w 0x3462b80031186 0x1aa001c8e7117a 0xc473800701ea 0x188c52a4003801a)))) (q (q (q (w 0x5ac1b88f291902 0x33e428880f315ea 0xe2c1c482351382 0x237a006c3ab192a) (w 0x354001c8e50006 0xc07a80628027 0x7e07a88bc8007 0x239c00380030025)) (q (w 0x1bec67d91de8007 0x168c2d58c5505d6 0x4b47ae828718d2 0x1d2c04040139692) (w 0x42cc62685fb1056 0x264c3278efd0a92 0x270c6d4876104ca 0x8e67d80130e8e))) (q (q (w 0x333a014cd71027d 0x6ec03a8f0701c2 0x10dc42687fb025e 0xed4556903a805f) (w 0xd601b80028067 0xd40038089003d 0x2342001c8e70006 0x7e00388cf18a2)) (q (w 0x23ba01ace650005 0xd601a80030122 0x1c2c038805d0ef5 0x234c3c7865f1d3a) (w 0x1c052811f0236 0x480403c80348077 0x3822001c8e70006 0x1e54267834b00aa)))))) (q (q (q (q (q (w 0xc7a01ac00700fa 0x10fc54885ed072e 0x3cfc36a4051a1da 0xc4c18c815b0dfa) (w 0x170c67c82870716 0x1e1c4c984750006 0x43bc06f40558e8e 0xa3c1cb8ede80b7)) (q (w 0x10fa02ec7950312 0x2e8c451406182c2 0x398c47580bd21da 0x183c48140638f2a) (w 0x1ac05e805080d7 0x23b43ca892f00c6 0x383a028c0030a52 0x18e0e287a321da))) (q (q (w 0x23c402c80511179 0x29c616405191ca 0x285a035c0030f2a 0x168c08880738586) (w 0x27ec4c98c8f08ea 0x1d1c7a689f50716 0xf45014075804a 0x8ac1138313002a)) (q (w 0x90415081fb030a 0x10c4c98111010a 0x9402887471e9a 0x55200ac8e50016) (w 0x61412083150586 0x264c3a38f4d00ea 0x5445e403d804a 0x1dd425e8ed4802b)))) (q (q (q (w 0xb3406d879521da 0x54027404381b6 0x133c1a5816e802b 0x13ac0788d5c80a3) (w 0x5445e4075800e 0xd601a88f0802b 0x16cc2d780611211 0xc1a580350b6a)) (q (w 0x23c2030c0150842 0x1aa02ec00300ba 0x135416e8aa30ce2 0xa5c2d3855f0086) (w 0x238c47888e1001a 0x564001806100ba 0x1112006c025002a 0x31a462f82ab0676))) (q (q (w 0x4b47f684db1ce6 0x192401f40438346 0xfe24c89870b6a 0x19241fa81611af5) (w 0x1c00184cf0056 0x564294803f11d6 0xc0068381002a 0x10e6b88042807f)) (q (w 0x1f40e685b511f1 0xc29488eb11e2 0x2c4462691a480bb 0x34c81d83130632) (w 0x35f2030c5f10406 0x2e464e406b835a 0x1e61b88d4919d6 0x2554607807b19aa))))) (q (q (q (q (w 0x1c01280030b86 0x22b42da80628103 0xeac03c406391f2 0x204031807b19aa) (w 0x238c03088eb00d6 0x3401f804300ba 0x9400a80030b86 0x1d2c1678434801b)) (q (w 0x138405c85f10216 0x33ec05f81110d7e 0x11d400185c300aa 0x96c4fd803d1326) (w 0x540128c950e8e 0x14d41888bcc807f 0x3e42a481270dfe 0x8ec16188e1017e))) (q (q (w 0x264c23a858b0be2 0x1d1c12d89fb007a 0xfc471802b004a 0x41f201ec003002a) (w 0xf412088eb024e 0x264c2c5803f11c6 0xa006c00d004a 0x162c01a401d803a)) (q (w 0xa6001802918d2 0x3bc01ac14711bd 0x3400a81d50052 0x2572014c0030056) (w 0x162c02880cb0a52 0x24dc26d89930d42 0xf6001802b0256 0x34416d88571555)))) (q (q (q (w 0x237c00185c30f42 0xfe00184cf0696 0x23dc3d080d10045 0xfc00184cf0b86) (w 0xa01ec03d0026 0x54014803d006a 0x45a014c025001a 0x1ee45c088030746)) (q (w 0x325437d810100f6 0x3154418892d02d2 0x1f201ac9c1025a 0xd407789d30b6a) (w 0xaec0738edf033e 0xd6001909b0b86 0x16ac2d190b515b5 0x315463486fb0dfa))) (q (q (w 0x377a01ec0030b86 0x157c55189e7193a 0xdc42498d49090a 0x12406a807b19aa) (w 0xd41d5803d11be 0xc2e1909b009a 0xa4012800d002a 0x1a040398b74806b)) (q (w 0x168c14386fb05d6 0x264c5a48c550b56 0xf63a3802509b6 0x237c3d0808311c5) (w 0x3401a803d11b2 0x43a01fc003002a 0xf400185c30032 0x8a00cc025002a)))))))) (q (q (q (q (q (w 0xf400185c3002e 0x64012801519f6 0x340148035007e 0x40a006c8ed11ca) (w 0x32845cb811b24ee 0x13ac05585b508f2 0x35c8b08336802f 0x6600188f10092)) (q (w 0x2384011c07b1a51 0x56403b81a30032 0xc646a28bea8033 0x23bc01688eb0406) (w 0x1dc00c88d90b6a 0xc0068015004a 0xc478804911be 0x34477401991ca))) (q (q (w 0x145408081628053 0xd627580ab025a 0x5447c8d71129d 0x35c447d403d805a) (w 0xc447b403f8c8a 0x5401e803f0046 0x23da006c047001a 0x238403d80350716)) (q (w 0x94436086ed053e 0x116c063871f0eae 0x175c21f8a491bca 0x3b7c03a85b30bb6) (w 0x540ac800d09d6 0x11c39b80190eb2 0x6f43cd8037014a 0xb42fb80030246)))) (q (q (q (w 0x237a006c0070052 0x540ac800d04f6 0x228a006c029008e 0x67c0e288df1afa) (w 0xdc00685b508fa 0x23940018029008e 0xfac8f1400d91da 0xc647f8862302ea)) (q (w 0x5628e81351eba 0x3409a826f0481 0x237c0068015004a 0x23c200ac05901aa) (w 0x6628e85c300da 0x3200ac01511dd 0x16c00640238122 0x8c1c08337023e))) (q (q (w 0x3428e9089002a 0x3400c80028047 0x13c45e40198046 0x32018c0230053) (w 0x1a6c01c4035816a 0x284470807b173e 0xd400188df0f42 0x3401281352412)) (q (w 0x156c37c90b8806b 0x75c13286811a62 0xc00285c3006a 0x9409a92090e8e) (w 0x640189089001a 0x54006851d0046 0x6601b801591de 0x2ada011c03b1c69))))) (q (q (q (w 0x27e401188f1167a 0x133c32f8eff0e1e 0xc00a879b014a 0x489c4684023800e) (w 0x9401188e10112 0x6400a802d001a 0x34002805e8047 0x1dea011c023002a)) (q (w 0x29471a858100e2 0x1a8463288ea8063 0x1c3c4fc8031156e 0x133c32f8eff0e16) (w 0x1e6c052802d004a 0x1c00180150032 0xb4043894e8063 0x22dc1978902806b))) (q (q (w 0xd474a91a31e8a 0xc3cd802d026a 0x6400a800d0062 0x46e400640318046) (w 0x5405d80318062 0x334016832a806b 0x6400a800d006a 0x3647680310046)) (q (w 0x61418a401580d2 0x75c7ff84770df6 0x2c482b802101e6 0x9400682b50716) (w 0xcc8bd0016 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(1,224),(2,712789),(3,229),(4,126451891093568),(5,1253416),(6,112),(7,1098981675118133396),(9,563005484463022105),(10,843817),(11,1040455223410860191),(12,68174083252248),(13,344396994697162031697688831345993544441886),(14,14430052436),(15,1035911484762562584),(18,100),(20,524312),(21,123709488275657),(22,2040039),(23,153823582409840942188106696883258974740484),(25,454910294360227845),(27,2039848),(34,8523409190180961329192),(35,2040001),(37,2535581002109120070632992527466537),(41,4169347006761611288601),(43,8523409190180961378344),(50,10268876933),(51,1040449725315408025),(55,37782621594617457116700697),(59,983080),(63,2535603286843695606299443153412104),(68,2039961),(71,7932816108158431928453),(72,8322490455),(74,1393950399155309482116245933286474775343079440),(76,4169428084202308018201),(78,110510650499112),(81,1315075283132653572),(83,2072821),(84,18777292787018489770746233109503713298),(86,2535581000295657545214358720815112),(96,549707643026093256057979797638),(103,16980091067),(106,1581096),(110,4612194975765567291396),(114,5132043905930351275565203174260761),(116,125351036977176),(117,77379554210814103919214623),(118,15436800113),(125,37783433377477285139619905),(126,14161494171),(137,288263915149049900),(166,15101075580),(188,9335079445721494650966),(199,30829748447690867352076294),(210,8412728730129971986462),(219,20771134706411903997629874393642631184),(266,40878629220679788398141245636590379025),(377,77379554490037280816373793),(403,55529901105197),(411,136352327991337),(413,4094124054),(503,128108608430120),(508,4612235519709502054408),(528,4362330137),(545,68726322372668),(548,68727664648261),(584,382849953690755077),(645,614076293828537355352895692841),(657,1153045206041075745),(660,14429249577),(666,122060220711062),(695,2535581003922877761965156278419502),(753,68010194902618253036880031),(845,68724778934280),(915,1842040971433844782),(986,213858904293420),(1073,508966136890007593),(1225,1024094),(1228,770131),(1249,8389361724),(1272,9076811512392851906713),(1277,1024110),(1307,1013428126947205273),(1330,8389492796),(1351,68727060865116),(1365,8389492828),(1424,67627213692996),(1427,125352715100269),(1545,68727060570172),(1576,62129320009769),(1610,204819),(1616,1040453574142976132),(1619,68727060684848),(1677,563017030409297997),(1688,55531578957860),(1731,8389533799),(1895,123709689569481),(1964,1040455223679312073),(1969,3505273228957730586668),(1977,30829305680793252013326340),(2001,67077793480751),(2002,67077793480783),(2051,68726725238869),(2091,62126769537065),(2092,68726725271643),(2131,62126769250321),(2185,68723839066137),(2225,1153045214564819104),(2308,6107619350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2691592 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x2362010c00702f1 0xfd451b40198032 0x2c00a88eb11ca 0x3f2011c8bd0006) (w 0x1c74013800f019e 0x194047850b0182 0x1ce4650840113e2 0x28dc00a88eb00ce)) (q (w 0xe040e0800b0296 0x22f400185b5014e 0x23c400180230042 0x114475400f8032) (w 0x3b3c29f85ac8033 0xe2c0cf85eb01d6 0x1c9c43c8019056a 0x1a9c2c58c1306a2))) (q (q (w 0x361c4fd89930d52 0x1e94001800d0b86 0xe0400686c30eb2 0x270c29183888033) (w 0x2392010c0031326 0x232200cc00f0032 0x233c015867301f6 0x3400180191196)) (q (w 0x66003800f0e8e 0x24044bd806709b1 0x218c0db86730186 0xbcc2f5916301d6) (w 0x2c15a838b033e 0x1aa41a883590b16 0x361c4fd80211326 0xc00686c30b86)))) (q (q (q (w 0x1b0c3ac87a5000e 0x3c4728381001a 0x23aa005c8bd0032 0x224005400f802a) (w 0x5400f8036802b 0x2e005802d001a 0x2741fa83ef0859 0x3400180ed09a2)) (q (w 0x15c21088a4802b 0x429c00180ed002a 0x1b0c0724015801a 0x2644754019801a) (w 0xc2e1801911c6 0x266200fc00b001a 0x6c28385010152 0xc2e18421069a))) (q (q (w 0x6e1d5800b001a 0x1040af8f730631 0x325424884110832 0x2c843c340218756) (w 0xaa401086c90d96 0xeac00d8389070e 0x187400c88e311c2 0x32544788015003e)) (q (w 0xcdc006800b004a 0x23bc1c0800b02b2 0x16b45939058802b 0x110c39388792226) (w 0x264c4fd86a90d4e 0x3400185c31b0e 0x2e00380150016 0x2c016800f006d))))) (q (q (q (q (w 0x5646f800b91ca 0x663da87fd0145 0x6e001814d0029 0x37200ac0d50029) (w 0x49c2f180110abe 0x240429a81c71942 0xfd44ad806f034a 0x34204802b1eb2)) (q (w 0x2c074893d0036 0x1c294897b0006 0x5c05689008023 0x1ec1fc869b12b6) (w 0x6c006894d0e8e 0x1c001800b01d2 0x5c0298094802f 0x1ce4008894d042a))) (q (q (w 0x170c074852912f6 0x2c00686c30006 0x4600380150036 0xca00bc00b0051) (w 0x4c803802f0216 0x2c00185c31a36 0x6c3a386731f4a 0x41644c94013801a)) (q (w 0x74470807b00fe 0x3e9400185c30026 0x5c54787470ce6 0x3400d80150022) (w 0x25fc023893c8023 0xdc4a14007800e 0x11c47740138016 0x4e0088013002b)))) (q (q (q (w 0x250c0168c510011 0x4c00a800d000e 0x1e472800b0022 0x40c740098122) (w 0x34c430180190df6 0xd643548f630892 0x29944fd899306a2 0x1d1c00386731556)) (q (w 0x94004800d1b0e 0xd44179804a8003 0x162c2cf90570716 0x27ec4c98ca70d52) (w 0x1c0018001056a 0x3436183810f4a 0x639e80090eb2 0x15bc0898449064d))) (q (q (w 0x3e9400180050b86 0x2433987471f46 0x482419d800d000e 0x19cc5328001026a) (w 0xa40038009001a 0x1dc000c001004a 0x600088ee8007 0xc000802d001d)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h27 h28 h31 h44 h52 h58 h59 h63 h64 h78 h92 h108 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2691592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u27 Z944 27),Z1811,Z2560⟩,⟨⟨Z165,Z3773,Z165,Z165⟩,(R u21 Z1132 21),(R u101 Z1987 101),Z2771⟩,⟨⟨Z459,Z3973,Z459,Z459⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2930 121)⟩,⟨⟨Z724,Z4146,Z724,Z724⟩,Z1606,Z2367,Z3210⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,(R u1 Z45 1),(R u1 Z45 1)⟩,Z992,Z1851,Z2607⟩,⟨⟨Z188,Z3895,Z188,Z188⟩,Z1187,Z2024,Z2806⟩,⟨⟨Z505,Z4035,Z505,Z505⟩,(R u92 Z1434 92),Z2185,(R u121 Z2973 121)⟩,⟨Z782,Z1656,Z2395,Z3310⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1035 92),Z1905,Z2675⟩,⟨⟨(R Z349 u69 69),Z3922,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1206,Z2047,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R u27 Z532 27),Z4075,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u85 Z1481 85),(R u37 Z2278 37),(R u92 Z3096 92)⟩,⟨Z810,Z1750,(R Z2434 u127 127),Z3351⟩⟩,⟨⟨⟨Z139,Z3704,Z139,Z139⟩,(R u21 Z1083 21),(R u101 Z1940 101),Z2691⟩,⟨⟨Z406,(R (R Z3949 u14 14) u78 78),Z406,Z406⟩,Z1230,(R u57 Z2070 57),Z2899⟩,⟨⟨Z576,Z4121,Z576,Z576⟩,(R Z1525 u14 14),Z2330,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z903,Z1775,Z2481,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z954 27),Z1818,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z175,Z3816,Z175,Z175⟩,(R (R Z1154 u31 31) u151 151),(R u101 Z1997 101),(R Z2778 u53 53)⟩,⟨⟨Z473,Z3979,Z473,Z473⟩,(R u92 Z1325 92),Z2148,(R u121 Z2934 121)⟩,⟨⟨Z751,Z4162,Z751,Z751⟩,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R Z2379 u78 78),(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3598,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1867,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z326 u5 5),Z3901,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1191,Z2029,(R u63 Z2815 63)⟩,⟨⟨(R u27 Z515 27),Z4041,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u92 Z1438 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2977 121)⟩,⟨Z786,Z1725,(R u63 Z2401 63),(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1050 21),(R u37 Z1910 37),Z2679⟩,⟨⟨Z373,Z3929,Z373,Z373⟩,Z1216,Z2051,Z2869⟩,⟨⟨Z543,Z4104,Z543,Z543⟩,(R u85 Z1493 85),(R u37 Z2287 37),(R u57 Z3111 57)⟩,⟨Z821,Z1755,Z2444,Z3376⟩⟩,⟨⟨⟨Z151,Z3746,Z151,Z151⟩,(R u85 Z1104 85),(R u37 Z1959 37),Z2696⟩,⟨⟨(R u1 Z415 1),(R (R Z3953 u14 14) u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1245 57),(R Z2086 u33 33),Z2907⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4126,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1539,Z2341,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z922,(R Z1787 u33 33),Z2485,Z3445⟩⟩⟩,⟨⟨⟨⟨Z35,Z3517,Z35,Z35⟩,Z969,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2588⟩,⟨⟨Z179,Z3821,Z179,Z179⟩,(R u85 Z1166 85),Z2009,Z2793⟩,⟨⟨(R Z480 u14 14),Z4023,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u27 Z1355 27),(R Z2164 u108 108),(R u121 Z2938 121)⟩,⟨Z762,(R u92 Z1637 92),Z2386,Z3302⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1020 92),(R u37 Z1873 37),Z2639⟩,⟨⟨Z334,Z3908,Z334,Z334⟩,Z1197,Z2034,(R Z2829 u53 53)⟩,⟨⟨(R u27 Z520 27),Z4047,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u92 (R Z1442 u91 91) 92),Z2215,(R u121 Z2981 121)⟩,⟨Z796,Z1729,Z2412,Z3321⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1066 85),(R Z1931 u166 166),Z2683⟩,⟨⟨(R Z377 u136 136),Z3933,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1220,Z2055,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z556,Z4110,Z556,Z556⟩,Z1504,(R u101 Z2310 101),(R u121 Z3137 121)⟩,⟨(R Z829 u78 78),(R Z1760 u97 97),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3412⟩⟩,⟨⟨⟨Z156,Z3753,Z156,Z156⟩,(R u85 Z1108 85),(R u37 Z1970 37),Z2753⟩,⟨⟨(R u65 Z434 65),(R (R Z3959 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1268 121),(R u121 Z2102 121),Z2911⟩,⟨⟨(R u92 Z605 92),Z4133,(R u92 Z605 92),(R u92 Z605 92)⟩,(R Z1549 u78 78),(R Z2352 u14 14),Z3198⟩,⟨Z929,Z1797,(R u57 Z2490 57),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3524,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z986 u81 81) u91 91),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2592⟩,⟨⟨Z183,Z3825,Z183,Z183⟩,(R u85 Z1170 85),Z2019,Z2799⟩,⟨⟨Z495,Z4027,Z495,Z495⟩,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2168,(R u121 Z2942 121)⟩,⟨Z773,(R u92 Z1644 92),(R u63 Z2390 63),Z3306⟩⟩,⟨⟨⟨Z88,Z3637,Z88,Z88⟩,Z1027,(R u101 Z1889 101),Z2644⟩,⟨⟨Z344,Z3914,Z344,Z344⟩,Z1202,Z2043,Z2851⟩,⟨⟨(R u27 Z528 27),Z4069,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1447,(R Z2220 u108 108),(R u121 Z3039 121)⟩,⟨(R Z800 u14 14),(R Z1735 u33 33),Z2421,Z3325⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3694,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1078 21),(R u101 Z1936 101),Z2687⟩,⟨⟨Z402,(R (R Z3940 u14 14) u78 78),Z402,Z402⟩,Z1224,Z2060,Z2893⟩,⟨⟨Z565,Z4115,Z565,Z565⟩,Z1515,(R u101 Z2317 101),Z3158⟩,⟨Z897,Z1770,Z2469,Z3420⟩⟩,⟨⟨⟨Z160,Z3757,Z160,Z160⟩,(R u85 Z1112 85),(R u37 Z1974 37),Z2767⟩,⟨⟨(R u65 Z443 65),Z3969,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,Z2117,(R u57 Z2926 57)⟩,⟨⟨Z657,Z4139,Z657,Z657⟩,Z1587,Z2356,Z3206⟩,⟨Z936,Z1801,Z2541,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u27 Z945 27),(R Z1813 u97 97),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z172,Z3774,Z172,Z172⟩,(R u21 Z1133 21),(R u101 Z1988 101),(R Z2775 u53 53)⟩,⟨⟨Z462,Z3974,Z462,Z462⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2931 121)⟩,⟨⟨Z725,Z4150,Z725,Z725⟩,Z1620,Z2369,(R u63 Z3225 63)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3548,(R u65 Z62 65),(R u65 Z62 65)⟩,Z995,Z1857,Z2613⟩,⟨⟨Z191,(R (R Z3896 u14 14) u78 78),Z191,Z191⟩,Z1188,Z2025,(R u63 Z2811 63)⟩,⟨⟨(R Z506 u78 78),Z4038,(R Z506 u78 78),(R Z506 u78 78)⟩,(R u92 Z1435 92),Z2188,(R u121 Z2974 121)⟩,⟨Z783,Z1712,(R u63 Z2398 63),(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3647,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1038,(R u37 Z1906 37),Z2676⟩,⟨⟨Z353,Z3923,Z353,Z353⟩,Z1213,Z2048,Z2859⟩,⟨⟨Z534,Z4076,Z534,Z534⟩,(R u85 Z1482 85),(R u37 Z2281 37),(R Z3099 u108 108)⟩,⟨Z811,Z1752,Z2435,Z3359⟩⟩,⟨⟨⟨Z141,Z3706,Z141,Z141⟩,(R u21 Z1084 21),(R u101 Z1941 101),Z2692⟩,⟨⟨(R u1 Z408 1),(R (R Z3950 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1235,(R u57 Z2074 57),Z2900⟩,⟨⟨(R (R Z586 u28 28) u140 140),Z4122,(R (R Z586 u28 28) u140 140),(R (R Z586 u28 28) u140 140)⟩,(R Z1526 u14 14),Z2332,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z904 u17 17),Z1782,(R Z2482 u108 108),Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z956 27),Z1822,Z2579⟩,⟨⟨Z176,Z3817,Z176,Z176⟩,(R u85 Z1156 85),(R u101 Z1998 101),Z2790⟩,⟨⟨Z474,Z4017,Z474,Z474⟩,(R u92 Z1326 92),Z2150,(R u121 Z2935 121)⟩,⟨⟨Z752,Z4163,Z752,Z752⟩,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2382,(R (R (R u63 (R Z3235 u31 31) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3601,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1868 u108 108),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z331,Z3903,Z331,Z331⟩,Z1193,Z2030,(R u63 Z2823 63)⟩,⟨⟨Z516,Z4042,Z516,Z516⟩,(R u92 Z1439 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2978 121)⟩,⟨Z787,Z1726,(R u63 Z2402 63),Z3317⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3663,(R Z113 u131 131),(R Z113 u131 131)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1911 37),Z2680⟩,⟨⟨(R Z374 u136 136),Z3930,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1217,Z2052,Z2875⟩,⟨⟨Z545,Z4105,Z545,Z545⟩,Z1496,(R u37 Z2291 37),(R u57 Z3112 57)⟩,⟨Z822,Z1756,Z2450,Z3384⟩⟩,⟨⟨⟨Z152,Z3747,Z152,Z152⟩,(R u85 Z1105 85),(R u37 Z1960 37),Z2697⟩,⟨⟨(R u1 Z417 1),(R (R Z3954 u14 14) u78 78),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 (R u27 Z1248 27) 57),(R u121 Z2093 121),Z2908⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4129,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1541,Z2343,Z3186⟩,⟨Z924,(R Z1788 u33 33),(R Z2486 u108 108),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3519,(R u1 Z37 1),(R u1 Z37 1)⟩,Z972,(R (R Z1841 u52 52) u164 164),Z2589⟩,⟨⟨Z180,Z3822,Z180,Z180⟩,(R u85 Z1167 85),Z2011,Z2794⟩,⟨⟨(R Z481 u14 14),Z4024,(R Z481 u14 14),(R Z481 u14 14)⟩,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R Z2165 u108 108),(R u121 Z2939 121)⟩,⟨Z764,(R u92 Z1638 92),Z2387,Z3303⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1023 92),(R u37 Z1875 37),Z2641⟩,⟨⟨Z335,Z3909,Z335,Z335⟩,Z1199,Z2035,Z2838⟩,⟨⟨Z521,Z4048,Z521,Z521⟩,(R u92 (R Z1443 u91 91) 92),(R Z2217 u108 108),(R u121 Z2982 121)⟩,⟨Z797,Z1730,Z2413,Z3322⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1932 101),Z2684⟩,⟨⟨Z396,Z3936,Z396,Z396⟩,Z1221,Z2056,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z559 u91 91),Z4111,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1507,(R u101 Z2311 101),(R u121 Z3138 121)⟩,⟨Z883,(R Z1761 u97 97),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3415⟩⟩,⟨⟨⟨Z157,Z3754,Z157,Z157⟩,(R u85 Z1109 85),(R u37 Z1971 37),Z2764⟩,⟨⟨(R u65 Z437 65),Z3963,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R u57 Z2923 57)⟩,⟨⟨(R Z613 u108 108),Z4134,(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1550 u78 78),(R Z2353 u14 14),Z3200⟩,⟨(R Z930 u81 81),Z1798,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3525,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z988 u81 81) u91 91),Z1845,Z2593⟩,⟨⟨Z185,Z3854,Z185,Z185⟩,(R u85 Z1171 85),Z2020,(R Z2802 u117 117)⟩,⟨⟨Z499,Z4030,Z499,Z499⟩,(R u92 Z1431 92),(R Z2169 u108 108),(R u121 Z2943 121)⟩,⟨Z774,(R u92 Z1649 92),Z2391,Z3307⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u92 Z1029 92),(R u101 Z1891 101),Z2645⟩,⟨⟨Z346,Z3916,Z346,Z346⟩,Z1203,Z2044,(R (R Z2853 u117 117) u127 127)⟩,⟨⟨(R u27 Z529 27),Z4070,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u21 Z1452 21),(R Z2221 u108 108),(R (R Z3050 u91 91) u127 127)⟩,⟨(R Z801 u14 14),(R Z1736 u33 33),Z2426,Z3326⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1080 21),(R u101 Z1937 101),Z2688⟩,⟨⟨Z403,(R (R Z3943 u14 14) u78 78),Z403,Z403⟩,Z1226,Z2061,Z2896⟩,⟨⟨Z566,Z4116,Z566,Z566⟩,Z1518,(R u101 Z2320 101),Z3166⟩,⟨Z898,Z1771,Z2470,Z3424⟩⟩,⟨⟨⟨Z161,Z3765,Z161,Z161⟩,Z1128,(R Z1983 u167 167),Z2768⟩,⟨⟨(R u65 Z446 65),Z3970,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1305,Z2122,(R u57 Z2927 57)⟩,⟨⟨Z660,Z4141,Z660,Z660⟩,(R (R Z1601 u91 91) u127 127),Z2358,Z3207⟩,⟨(R u27 Z941 27),Z1808,Z2547,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R u1 Z9 1),(R u1 Z9 1)⟩,Z946,(R Z1814 u97 97),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z173,Z3810,Z173,Z173⟩,(R u21 Z1141 21),(R u101 Z1995 101),(R Z2776 u53 53)⟩,⟨⟨Z463,Z3977,Z463,Z463⟩,(R u92 Z1316 92),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2932 121)⟩,⟨⟨Z731,Z4151,Z731,Z731⟩,(R (R (R Z1627 u28 28) u31 31) u160 160),Z2372,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3550,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1001,(R Z1865 u108 108),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z3897,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1189,Z2026,Z2813⟩,⟨⟨(R Z507 u78 78),Z4039,(R Z507 u78 78),(R Z507 u78 78)⟩,(R u92 Z1436 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2975 121)⟩,⟨Z784,Z1723,(R u63 Z2399 63),(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3649,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1044 21),(R u37 Z1907 37),Z2677⟩,⟨⟨Z371,Z3925,Z371,Z371⟩,Z1214,Z2049,Z2862⟩,⟨⟨Z539,Z4077,Z539,Z539⟩,(R u85 Z1487 85),(R u37 Z2284 37),Z3105⟩,⟨Z812,Z1753,Z2437,Z3372⟩⟩,⟨⟨⟨Z149,Z3742,Z149,Z149⟩,(R u21 Z1085 21),Z1957,Z2693⟩,⟨⟨(R u1 Z411 1),(R (R Z3951 u14 14) u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 (R u27 Z1239 27) 57),(R u57 Z2076 57),Z2901⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4124,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,Z1530,Z2335,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z906 u17 17),Z1785,(R Z2483 u108 108),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z959 u17 17),Z1825,Z2583⟩,⟨⟨Z177,Z3818,Z177,Z177⟩,(R u85 Z1158 85),(R u101 Z1999 101),Z2791⟩,⟨⟨Z475,Z4019,Z475,Z475⟩,(R u92 Z1328 92),Z2152,(R u121 Z2936 121)⟩,⟨⟨Z753,Z4165,Z753,Z753⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2383,(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3603,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z1869 u108 108),Z2630⟩,⟨⟨Z332,Z3906,Z332,Z332⟩,Z1194,Z2031,(R u63 Z2824 63)⟩,⟨⟨(R u27 Z518 27),Z4043,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u92 Z1440 92),Z2211,(R u121 Z2979 121)⟩,⟨Z794,Z1727,Z2404,Z3318⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1060 85),(R u37 Z1913 37),Z2681⟩,⟨⟨(R Z375 u136 136),Z3931,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1218,Z2053,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z547,Z4106,Z547,Z547⟩,Z1500,(R u101 Z2304 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z823,Z1757,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3385⟩⟩,⟨⟨⟨Z154,Z3749,Z154,Z154⟩,(R u85 Z1106 85),(R u37 Z1961 37),Z2698⟩,⟨⟨(R u1 Z420 1),(R (R Z3957 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 (R u27 Z1251 27) 57),(R u121 Z2096 121),Z2909⟩,⟨⟨(R u92 Z594 92),Z4130,(R u92 Z594 92),(R u92 Z594 92)⟩,Z1544,Z2346,Z3187⟩,⟨Z925,(R Z1791 u33 33),(R Z2487 u108 108),Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3521,(R u1 Z38 1),(R u1 Z38 1)⟩,Z981,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2590⟩,⟨⟨Z181,Z3823,Z181,Z181⟩,(R u85 Z1168 85),Z2016,Z2796⟩,⟨⟨(R Z484 u14 14),Z4025,(R Z484 u14 14),(R Z484 u14 14)⟩,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R Z2166 u108 108),(R u121 Z2940 121)⟩,⟨Z771,(R u92 Z1639 92),(R u63 Z2388 63),Z3304⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1024 92),(R u37 Z1879 37),Z2642⟩,⟨⟨Z336,Z3910,Z336,Z336⟩,Z1200,Z2036,Z2839⟩,⟨⟨(R u27 Z522 27),Z4067,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u92 (R Z1444 u91 91) 92),(R Z2218 u108 108),(R u121 Z3027 121)⟩,⟨(R Z798 u14 14),Z1732,Z2415,Z3323⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3690,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,(R u101 Z1933 101),Z2685⟩,⟨⟨Z400,Z3937,Z400,Z400⟩,Z1222,Z2057,Z2887⟩,⟨⟨(R Z562 u91 91),Z4112,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1511,(R u101 Z2313 101),(R u121 Z3150 121)⟩,⟨Z894,(R Z1763 u97 97),Z2464,Z3417⟩⟩,⟨⟨⟨Z158,Z3755,Z158,Z158⟩,(R u85 Z1110 85),(R u37 Z1972 37),Z2765⟩,⟨⟨(R u65 Z440 65),Z3964,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1280 121),(R u121 Z2109 121),(R u57 Z2924 57)⟩,⟨⟨Z618,Z4137,Z618,Z618⟩,(R Z1552 u78 78),(R Z2354 u14 14),Z3204⟩,⟨(R Z932 u81 81),Z1799,(R u121 Z2516 121),Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3545,(R u1 Z43 1),(R u1 Z43 1)⟩,Z989,Z1848,Z2594⟩,⟨⟨Z186,Z3866,Z186,Z186⟩,Z1180,Z2022,(R Z2803 u117 117)⟩,⟨⟨Z500,Z4031,Z500,Z500⟩,(R u92 Z1432 92),Z2170,(R u121 Z2944 121)⟩,⟨Z775,(R u92 Z1650 92),(R u63 Z2392 63),Z3308⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u92 Z1030 92),(R u101 Z1895 101),Z2646⟩,⟨⟨(R Z347 u69 69),(R (R Z3918 u14 14) u78 78),(R Z347 u69 69),(R Z347 u69 69)⟩,Z1204,Z2045,(R (R Z2854 u117 117) u127 127)⟩,⟨⟨Z530,Z4071,Z530,Z530⟩,(R u21 Z1456 21),Z2222,Z3052⟩,⟨Z808,(R Z1737 u33 33),(R Z2429 u127 127),Z3327⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3701,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1081 21),(R u101 Z1938 101),Z2689⟩,⟨⟨Z404,(R (R Z3944 u14 14) u78 78),Z404,Z404⟩,Z1227,Z2064,Z2897⟩,⟨⟨Z567,Z4117,Z567,Z567⟩,(R Z1521 u14 14),Z2325,Z3168⟩,⟨Z899,Z1773,Z2475,Z3425⟩⟩,⟨⟨⟨Z163,Z3767,Z163,Z163⟩,Z1129,(R u101 Z1985 101),Z2769⟩,⟨⟨(R u65 Z450 65),Z3971,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2124,(R u57 Z2928 57)⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z4144,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,(R (R Z1602 u91 91) u127 127),Z2361,Z3208⟩,⟨Z942,Z1809,Z2548,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3500,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u27 Z953 27),(R Z1817 u97 97),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z174,Z3811,Z174,Z174⟩,(R u21 Z1142 21),(R u101 Z1996 101),(R Z2777 u53 53)⟩,⟨⟨Z469,Z3978,Z469,Z469⟩,(R u92 Z1317 92),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2933 121)⟩,⟨⟨(R (R Z747 u31 31) u143 143),Z4152,(R (R Z747 u31 31) u143 143),(R (R Z747 u31 31) u143 143)⟩,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R Z2377 u78 78),(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3551,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z1866 u108 108),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3900,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1190,Z2028,(R u63 Z2814 63)⟩,⟨⟨Z512,Z4040,Z512,Z512⟩,(R u92 Z1437 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2976 121)⟩,⟨Z785,Z1724,Z2400,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1046 21),(R u37 Z1908 37),Z2678⟩,⟨⟨Z372,Z3928,Z372,Z372⟩,Z1215,Z2050,Z2863⟩,⟨⟨Z542,Z4103,Z542,Z542⟩,(R u85 Z1490 85),(R u37 Z2285 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z813,Z1754,Z2439,Z3375⟩⟩,⟨⟨⟨Z150,Z3745,Z150,Z150⟩,(R u85 Z1103 85),Z1958,Z2695⟩,⟨⟨(R u1 Z414 1),(R (R Z3952 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1242 57),(R u57 Z2080 57),Z2906⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4125,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,Z1533,Z2340,(R (R Z3182 u64 64) u190 190)⟩,⟨(R Z908 u17 17),(R Z1786 u33 33),(R Z2484 u108 108),Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3506,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z968,Z1831,Z2586⟩,⟨⟨Z178,Z3820,Z178,Z178⟩,(R u85 Z1159 85),(R u101 Z2000 101),Z2792⟩,⟨⟨Z479,Z4022,Z479,Z479⟩,Z1339,Z2161,(R u121 Z2937 121)⟩,⟨Z755,(R u92 Z1633 92),(R u63 Z2385 63),Z3301⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3604,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1017 92),(R Z1870 u108 108),Z2636⟩,⟨⟨Z333,Z3907,Z333,Z333⟩,Z1195,Z2033,(R u63 Z2826 63)⟩,⟨⟨Z519,Z4046,Z519,Z519⟩,(R u92 (R Z1441 u91 91) 92),Z2214,(R u121 Z2980 121)⟩,⟨Z795,Z1728,Z2409,Z3319⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1062 85),(R u37 Z1914 37),Z2682⟩,⟨⟨(R Z376 u136 136),Z3932,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1219,Z2054,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z551,Z4107,Z551,Z551⟩,Z1501,(R u101 Z2307 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z824 u78 78),Z1758,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3386⟩⟩,⟨⟨⟨Z155,Z3752,Z155,Z155⟩,(R u85 Z1107 85),(R u37 Z1969 37),Z2699⟩,⟨⟨(R u1 Z421 1),(R (R Z3958 u14 14) u78 78),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u57 Z1254 57),(R u121 Z2100 121),Z2910⟩,⟨⟨(R u92 Z603 92),Z4131,(R u92 Z603 92),(R u92 Z603 92)⟩,(R Z1547 u78 78),(R Z2351 u14 14),Z3192⟩,⟨Z927,Z1796,Z2488,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3522,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z983 u81 81) u91 91),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2591⟩,⟨⟨Z182,Z3824,Z182,Z182⟩,(R u85 Z1169 85),Z2017,Z2797⟩,⟨⟨Z489,Z4026,Z489,Z489⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2167 u108 108),(R u121 Z2941 121)⟩,⟨Z772,(R u92 Z1643 92),Z2389,Z3305⟩⟩,⟨⟨⟨Z87,Z3635,Z87,Z87⟩,(R u92 Z1026 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2643⟩,⟨⟨Z343,Z3911,Z343,Z343⟩,Z1201,Z2042,Z2842⟩,⟨⟨(R u27 Z524 27),Z4068,(R u27 Z524 27),(R u27 Z524 27)⟩,(R u92 (R Z1445 u91 91) 92),(R Z2219 u108 108),(R u121 Z3028 121)⟩,⟨(R Z799 u14 14),(R Z1734 u33 33),Z2417,Z3324⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1077 21),(R u101 Z1934 101),Z2686⟩,⟨⟨Z401,Z3938,Z401,Z401⟩,Z1223,Z2058,Z2888⟩,⟨⟨(R Z564 u91 91),Z4114,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1513,(R u101 Z2316 101),(R (R Z3155 u117 117) u127 127)⟩,⟨Z896,Z1765,Z2465,Z3418⟩⟩,⟨⟨⟨Z159,Z3756,Z159,Z159⟩,(R u85 Z1111 85),(R u37 Z1973 37),Z2766⟩,⟨⟨(R u65 Z441 65),Z3966,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1282 u81 81) u91 91),(R Z2112 u97 97),(R u57 Z2925 57)⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z4138,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,Z1582,(R Z2355 u14 14),Z3205⟩,⟨(R Z934 u81 81),Z1800,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3546,(R u1 Z44 1),(R u1 Z44 1)⟩,Z990,Z1850,Z2606⟩,⟨⟨Z187,Z3868,Z187,Z187⟩,Z1182,Z2023,(R Z2804 u117 117)⟩,⟨⟨Z501,Z4032,Z501,Z501⟩,(R u92 Z1433 92),Z2183,(R u121 Z2945 121)⟩,⟨Z777,(R u92 Z1651 92),(R u63 Z2394 63),Z3309⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u92 Z1032 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2674⟩,⟨⟨(R Z348 u69 69),Z3919,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1205,Z2046,(R (R Z2856 u117 117) u127 127)⟩,⟨⟨(R u27 Z531 27),Z4072,(R u27 Z531 27),(R u27 Z531 27)⟩,(R (R Z1470 u31 31) u157 157),Z2276,(R u92 Z3091 92)⟩,⟨Z809,Z1749,(R Z2432 u127 127),Z3328⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1082 21),(R u101 Z1939 101),Z2690⟩,⟨⟨Z405,(R (R Z3946 u14 14) u78 78),Z405,Z405⟩,Z1228,(R u57 Z2067 57),Z2898⟩,⟨⟨Z570,Z4120,Z570,Z570⟩,(R Z1524 u14 14),Z2329,Z3178⟩,⟨Z901,Z1774,Z2477,Z3427⟩⟩,⟨⟨⟨Z164,Z3769,Z164,Z164⟩,(R u21 Z1130 21),(R u101 Z1986 101),Z2770⟩,⟨⟨Z455,Z3972,Z455,Z455⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2135,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4145,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R (R Z1604 u91 91) u127 127),Z2366,Z3209⟩,⟨Z943,Z1810,Z2551,Z3489⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
