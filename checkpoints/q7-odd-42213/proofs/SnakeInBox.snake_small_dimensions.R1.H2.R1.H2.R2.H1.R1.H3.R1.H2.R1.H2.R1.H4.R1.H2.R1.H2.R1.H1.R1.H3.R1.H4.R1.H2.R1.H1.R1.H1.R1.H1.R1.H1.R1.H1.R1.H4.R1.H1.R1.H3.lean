import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2691860 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126458065109076) (lf 57349) (lf 57349)) (lf 16040468655) (lf 51132995510293) (lf 3187075)) (node (lf 1207006482650996740) (lf 8254906427) (lf 14832853205) (lf 3244349)) (node (lf 1261025489527685140) (lf 117111747322053) (lf 1612349146650951718) (lf 3514795)) (node (lf 10773348923201055662084) (lf 15906513101) (lf 1657386792661942320) (lf 109960827043856))) (node (node (node (lf 11074117765) (lf 131956697071716) (lf 11074117765) (lf 11074117765)) (lf 35737416572945) (lf 118761685827734) (lf 3178765)) (node (lf 7674638256168252850316) (lf 16980091067) (lf 6510338135) (lf 3342661)) (node (lf 14698111123) (lf 56630687883271) (lf 136905372803301) (lf 3539303)) (node (lf 95668787273862) (lf 100949364644900102929432590) (lf 2040021) (lf 126454038577176))) (node (node (lf 11208417415) (lf 132503030800529) (lf 119311307448473) (lf 3227941)) (node (lf 29138736029701) (lf 1581121) (lf 53332689952801) (lf 3342667)) (node (lf 10551816850932691550222) (lf 40136939708425) (lf 68727060930605) (lf 3506545)) (node (lf 483373) (lf 62128917192777) (lf 1153058409375531192) (lf 136351522422836))) (node (node (lf 40134926082057) (lf 846777897163456660) (lf 14832853147) (lf 3309867)) (node (lf 1237015) (lf 9445602264933595545776) (lf 59930162520133) (lf 3473751)) (node (lf 12953329817) (lf 745551) (lf 7584210991) (lf 3416479)) (node (lf 12684992677) (lf 123709085556881) (lf 210014909087838) (lf 125357211287616)))) (node (node (node (node (lf 1204357) (lf 123159664394326) (lf 1204357) (lf 1204357)) (lf 16040583343) (lf 12544200348022960848916) (lf 3260675)) (node (lf 13758505101) (lf 12819325083) (lf 139103322218701) (lf 3350935)) (node (lf 101715631349911) (lf 125907571875973) (lf 130857454854310) (lf 3309923)) (node (lf 125906229436549) (lf 15906611405) (lf 9445818464107209818288) (lf 125353990062096))) (node (node (node (lf 1006706695) (lf 138554572243056) (lf 1006706695) (lf 1006706695)) (lf 91880723694654925561987088) (lf 136903762043093) (lf 3375385)) (node (lf 1543675923) (lf 16980123837) (lf 6376087639) (lf 3293511)) (node (lf 12684796045) (lf 118211393167559) (lf 136905372803273) (lf 3342701)) (node (lf 26940786647049) (lf 14027448463) (lf 2072757) (lf 98967321215016))) (node (node (lf 13745036271623) (lf 3557187603) (lf 136903761928345) (lf 3211559)) (node (lf 10182836929063844724740) (lf 35738221944865) (lf 12986944728738600452128) (lf 3211601)) (node (lf 10551960982613844475918) (lf 1477220814650114056) (lf 13429734148748914294828) (lf 3252619)) (node (lf 1532077) (lf 101553310987325458780586000) (lf 1007707) (lf 1736788))) (node (node (lf 92918464454791) (lf 101716973658265) (lf 68725987057755) (lf 3211569)) (node (lf 5838675991) (lf 9445602263833815416992) (lf 1603340847750594628) (lf 3391835)) (node (lf 15101075617) (lf 1794255) (lf 13503521126143398363182) (lf 3539325)) (node (lf 15906218125) (lf 132505178546321) (lf 141304224751857) (lf 138551351017536)))) (node (node (node (node (lf 2483101701) (lf 136353804124246) (lf 2483101701) (lf 2483101701)) (lf 62125695688745) (lf 1540282755446358086) (lf 3416479)) (node (lf 113809185431687) (lf 68723570860085) (lf 16980353229) (lf 3473729)) (node (lf 6789122479188201341064) (lf 1630279) (lf 136904835916005) (lf 3424613)) (node (lf 1368103) (lf 6376005711) (lf 1007699) (lf 98966247473176))) (node (node (lf 1543626759) (lf 132503030849705) (lf 123709622509721) (lf 3490073)) (node (lf 5570224147) (lf 4362592315) (lf 778327) (lf 3424585)) (node (lf 990895282853150860) (lf 127007083520135) (lf 8855486620552901755048) (lf 3285391)) (node (lf 1333091880732508168) (lf 16040845519) (lf 2039929) (lf 1474612))) (node (node (lf 13745036271621) (lf 33538661834773) (lf 6376104027) (lf 3375401)) (node (lf 117108257235091) (lf 1441187619047604256) (lf 8302034753247350751392) (lf 3391829)) (node (lf 6509830169) (lf 114912455614601) (lf 139104396091597) (lf 3449251)) (node (lf 4094042157) (lf 132505178595529) (lf 68726792364093) (lf 1884262))) (node (node (lf 84122371432581) (lf 136902151184553) (lf 68725987057741) (lf 3375413)) (node (lf 118207768879251) (lf 55531042054213) (lf 1062977070777794724) (lf 3293533)) (node (lf 1351717) (lf 6241787981) (lf 131957436039342) (lf 3441023)) (node (lf 7449485359) (lf 5839167571) (lf 141304224686273) (lf 125357748158536)))) (node (node (node (node (lf 4630814725) (lf 131956428636256) (lf 4630814725) (lf 4630814725)) (lf 26941055115281) (lf 122609976533143) (lf 3547567)) (node (lf 44533509398543) (lf 68723570810925) (lf 6510338139) (lf 3178821)) (node (lf 7969822190145161576584) (lf 56630687899719) (lf 132506789404841) (lf 3359079)) (node (lf 1324083581899038726) (lf 7449731143) (lf 679987) (lf 116558433779736))) (node (node (lf 9597689991) (lf 132503030833321) (lf 123709622493385) (lf 3359007)) (node (lf 1220629) (lf 532543) (lf 123160269373646) (lf 3195211)) (node (lf 6375612439) (lf 963883583378350214) (lf 68727060930661) (lf 3408241)) (node (lf 8560118005452542083208) (lf 62128917192783) (lf 3080313) (lf 117659824472116))) (node (node (lf 40134925950981) (lf 1387141674136125460) (lf 6376087635) (lf 3522857)) (node (lf 14295441557) (lf 141300197728441) (lf 9445746396616225063072) (lf 3539285)) (node (lf 35736342700049) (lf 8560262138234951729288) (lf 7584211047) (lf 3187075)) (node (lf 7315365933) (lf 123709085556937) (lf 14020088513050138345532) (lf 109964048269376))) (node (node (lf 110511187435657) (lf 1116998273120764072) (lf 12839492372788973043788) (lf 3506485)) (node (lf 117657945956486) (lf 55531042021381) (lf 61029808136231) (lf 3408225)) (node (lf 55528894308389) (lf 7315628109) (lf 62129856946225) (lf 83572547584016)) (node (lf 7449468943) (lf 5839151123) (lf 141303956119745) (lf 138551887888456))))) (node (node (node (node (node (lf 155653) (lf 131955623329876) (lf 155653) (lf 155653)) (lf 12819226791) (lf 1531274456545771588) (lf 3195139)) (node (lf 9731940485) (lf 94905178124558541550665754) (lf 16980353243) (lf 3277117)) (node (lf 1261021641035644936) (lf 125907840344261) (lf 128108608413863) (lf 3539297)) (node (lf 10773348927599370608644) (lf 14832738501) (lf 1657386792527724592) (lf 116557896908816))) (node (node (node (lf 13221601413) (lf 138553766936676) (lf 13221601413) (lf 13221601413)) (lf 62126769446953) (lf 122060220711062) (lf 3522833)) (node (lf 7674638256168252850312) (lf 12953559221) (lf 6510338127) (lf 3162439)) (node (lf 119859250946194) (lf 12027664488512367419398) (lf 132506789388489) (lf 3178861)) (node (lf 1384489) (lf 14027448519) (lf 2039989) (lf 131951596797976))) (node (node (lf 13355901063) (lf 132504104607889) (lf 136904298930377) (lf 3309861)) (node (lf 46730922074117) (lf 35738356260913) (lf 1585320401457348688) (lf 3359055)) (node (lf 10551960966120767406094) (lf 44535120453641) (lf 62129722466349) (lf 3539313)) (node (lf 483375) (lf 53331750363153) (lf 1024123) (lf 138550545711156))) (node (node (lf 79790579942186610048679940) (lf 106115288703145) (lf 122060556427418) (lf 3326251)) (node (lf 1677910035) (lf 9445602264933595545760) (lf 59930162520101) (lf 3490135)) (node (lf 15100813465) (lf 181425459019852) (lf 7449927759) (lf 3441021)) (node (lf 11611185293) (lf 132505178579089) (lf 210014909087806) (lf 126456722931776)))) (node (node (node (node (lf 1204359) (lf 125358687682646) (lf 1204359) (lf 1204359)) (lf 8781505959783715618958) (lf 1531274456545656852) (lf 3293443)) (node (lf 13758472325) (lf 1548349) (lf 15101305037) (lf 3375425)) (node (lf 101715094462601) (lf 1026937276964864197) (lf 1071984270166769830) (lf 3342691)) (node (lf 1026919682631073957) (lf 15906480269) (lf 9445818464106941382832) (lf 126453501706256))) (node (node (lf 1543577607) (lf 91882494582086001678942224) (lf 119311441764505) (lf 3408153)) (node (lf 5570207763) (lf 12685058221) (lf 6376087639) (lf 3342663)) (node (lf 846764701211852940) (lf 127007486189767) (lf 136905372803241) (lf 3162479)) (node (lf 10920688686960707141640) (lf 14966972615) (lf 1876181) (lf 1376296))) (node (node (lf 22541666164743) (lf 1378133375302656018) (lf 9150593986187843240136) (lf 3227943)) (node (lf 10182981044251920580612) (lf 1441187619047702576) (lf 1585320401457250336) (lf 3293521)) (node (lf 1318945) (lf 1477224663142154248) (lf 13429788193594314162220) (lf 3375481)) (node (lf 1532079) (lf 101553901283135817486237712) (lf 1007675) (lf 1753174))) (node (node (lf 92919001325703) (lf 136901614280873) (lf 68725718605909) (lf 3309873)) (node (lf 47830433718279) (lf 1613893) (lf 1603340847750594596) (lf 3178845)) (node (lf 106113677861009) (lf 14631420108) (lf 132507192058063) (lf 3359103)) (node (lf 1433647) (lf 132506252353681) (lf 141304224751841) (lf 116561655005256)))) (node (node (node (node (lf 4630585349) (lf 138552827412566) (lf 4630585349) (lf 4630585349)) (lf 35737416622097) (lf 1540282755446358038) (lf 3449251)) (node (lf 113811198713999) (lf 35738221977645) (lf 9298167940976811344076) (lf 3506497)) (node (lf 7969714099905612644488) (lf 47834058006599) (lf 128108608659657) (lf 3457381)) (node (lf 25841275035655) (lf 7449747535) (lf 1007667) (lf 1245208))) (node (node (lf 2617434119) (lf 106114751783057) (lf 136903762043081) (lf 3522841)) (node (lf 10134659219) (lf 4362592315) (lf 778319) (lf 3457353)) (node (lf 4228128795) (lf 127008023109831) (lf 9150634525732254580904) (lf 3309935)) (node (lf 1333091880732491784) (lf 1712209) (lf 3080313) (lf 105565196386356))) (node (node (lf 40133315338245) (lf 29140480991253) (lf 6241869907) (lf 3408169)) (node (lf 14295408787) (lf 1441187618913386528) (lf 9445746397716005191840) (lf 3424597)) (node (lf 4362346513) (lf 119311039013001) (lf 1080994217999302828) (lf 3473785)) (node (lf 7315267629) (lf 114912858284177) (lf 1711436586065690716) (lf 1966192))) (node (node (lf 92919001325701) (lf 136902151184537) (lf 68725718556749) (lf 3391797)) (node (lf 118207768879239) (lf 46734143692805) (lf 1892455) (lf 3342685)) (node (lf 29140078370853) (lf 7315529805) (lf 131407076245678) (lf 3473791)) (node (lf 4228243495) (lf 6107603027) (lf 141304224555201) (lf 126457259802696)))) (node (node (node (node (lf 10000343173) (lf 136354475212896) (lf 10000343173) (lf 10000343173)) (lf 62125695672361) (lf 122060287959238) (lf 3383707)) (node (lf 82209907356971112272592904) (lf 11658630518499585720364) (lf 6510338139) (lf 3227973)) (node (lf 7969822190145161560200) (lf 47833655336967) (lf 136904835915977) (lf 3408231)) (node (lf 1324114368627269638) (lf 5302181903) (lf 1666398938913718322) (lf 117657945423896))) (node (node (lf 10134560903) (lf 106114751766673) (lf 136904298930389) (lf 3522847)) (node (lf 29138736029715) (lf 516155) (lf 1843297) (lf 3244363)) (node (lf 6375858209) (lf 1035941177416278150) (lf 62129722662989) (lf 3441009)) (node (lf 8560118009301034123400) (lf 53331750395977) (lf 3080313) (lf 123157382692916))) (node (node (lf 22541666230281) (lf 1387137825643986964) (lf 6376087579) (lf 3162411)) (node (lf 99516071190661) (lf 106115288670369) (lf 6913040483) (lf 3359063)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 62129856897103) (lf 3219847)) (node (lf 90673421238059478307602444) (lf 132505178579145) (lf 14020088513050138345532) (lf 116561118134336))) (node (node (lf 110512261177481) (lf 1531963) (lf 123709890978005) (lf 3522869)) (node (lf 1253401) (lf 11953868503918762827780) (lf 1612349146651181126) (lf 3440993)) (node (lf 55528088969221) (lf 6241755149) (lf 62129856716849) (lf 98965710602256)) (node (lf 11879702695) (lf 12470404365078758055954) (lf 141303419248833) (lf 117661971955796))))) (node (node (node (node (node (lf 141838207991812) (lf 136353669906516) (lf 141838207991812) (lf 141838207991812)) (lf 11745419407) (lf 1531274456545771540) (lf 3227907)) (node (lf 95117487743109) (lf 12819341499) (lf 123709890928845) (lf 3309885)) (node (lf 1261025489527685128) (lf 125908377215173) (lf 131407143297191) (lf 3162467)) (node (lf 99517145063557) (lf 15906480325) (lf 9445818464107210014928) (lf 117657408552976))) (node (node (node (lf 7231862348606289805445) (lf 131956831289446) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62125695639569) (lf 123709622509781) (lf 3178773)) (node (lf 7674638256168252833928) (lf 139101174472885) (lf 6510338127) (lf 3211591)) (node (lf 10805797013) (lf 12027736546106405347334) (lf 136904835899593) (lf 3195245)) (node (lf 26940786663461) (lf 14966989007) (lf 2072805) (lf 136349643374616))) (node (node (lf 13356032135) (lf 8855301943827497320616) (lf 123709622395033) (lf 3326245)) (node (lf 46732801155093) (lf 35738356260897) (lf 12986944728738600452128) (lf 3457359)) (node (lf 10551960982613844508694) (lf 44535120437257) (lf 68726792429645) (lf 3359091)) (node (lf 163831125229612) (lf 62127843385361) (lf 8389615707) (lf 1572928))) (node (node (lf 79791760605864921497911300) (lf 106115288703129) (lf 1810525) (lf 3522861)) (node (lf 47830433718291) (lf 9445602264933595480224) (lf 55531981545509) (lf 3539287)) (node (lf 12953329809) (lf 1695949) (lf 7449927727) (lf 3473789)) (node (lf 15906218149) (lf 132506252353737) (lf 210014908956734) (lf 131954281152576)))) (node (node (node (node (lf 9798992004) (lf 126458199326806) (lf 9798992004) (lf 9798992004)) (lf 1450033) (lf 990910679573102740) (lf 3326211)) (node (lf 918828891648401540) (lf 35738222026805) (lf 16980386013) (lf 3408193)) (node (lf 119309428072601) (lf 1026932878649892996) (lf 127558852591782) (lf 3375461)) (node (lf 1026915284316102788) (lf 1695823) (lf 9445818463007429755056) (lf 131951059927056))) (node (node (lf 2617319431) (lf 91882494649641645491191824) (lf 123709622509769) (lf 3424537)) (node (lf 1812127763) (lf 16980091053) (lf 778331) (lf 3375433)) (node (lf 990879889287708812) (lf 127008023060679) (lf 132506789159081) (lf 3211631)) (node (lf 1333091880732508196) (lf 16040714439) (lf 1876149) (lf 105564391079976))) (node (node (lf 40133852209159) (lf 1482805) (lf 8265118743802991411352) (lf 3309863)) (node (lf 10268876947) (lf 1441187619047702560) (lf 1585320401323032608) (lf 3277139)) (node (lf 2214797329) (lf 1477224663142137864) (lf 13429788191944442740780) (lf 3408249)) (node (lf 12483674284) (lf 101553901350691461298487312) (lf 2072701) (lf 1835104))) (node (node (lf 110511187370119) (lf 136901614280857) (lf 53332555767885) (lf 3326257)) (node (lf 5838659603) (lf 46734412161093) (lf 1603336999258325028) (lf 3244381)) (node (lf 123705863905425) (lf 1679437) (lf 132507192058031) (lf 3383707)) (node (lf 3288719399) (lf 8855446076609906966728) (lf 141304224751809) (lf 117661166649416)))) (node (node (node (node (lf 2483200005) (lf 125359358771296) (lf 2483200005) (lf 2483200005)) (lf 62126769446959) (lf 1540278906820018198) (lf 3482023)) (node (lf 113261375774854) (lf 68723839311925) (lf 1826911) (lf 3522881)) (node (lf 7969822190145161576596) (lf 56630151028807) (lf 136905372803303) (lf 3506533)) (node (lf 56628003282983) (lf 5436465167) (lf 811091) (lf 105563317338136))) (node (node (lf 4764917767) (lf 132504104607919) (lf 119311441666201) (lf 3293467)) (node (lf 10403111059) (lf 4362592303) (lf 123710025195735) (lf 3490121)) (node (lf 6375612443) (lf 118211393151111) (lf 9150666052578913616040) (lf 3342703)) (node (lf 97318121808009) (lf 53331750412361) (lf 3080313) (lf 109963242962996))) (node (node (lf 22541666164741) (lf 33538661720085) (lf 8255152219) (lf 3457321)) (node (lf 10268876933) (lf 141300197744829) (lf 9445746397716005126304) (lf 3473749)) (node (lf 6509830161) (lf 8560262142083443769540) (lf 1135037413527748780) (lf 3506553)) (node (lf 4094009381) (lf 132506252353743) (lf 1711436586065690684) (lf 2031736))) (node (node (lf 110511187370117) (lf 136901614182553) (lf 12839366271999406669900) (lf 3424565)) (node (lf 83573018345606) (lf 55530236715013) (lf 61029808365639) (lf 3318163)) (node (lf 55528357437477) (lf 6241755205) (lf 1974385) (lf 3506559)) (node (lf 7449468967) (lf 5704933395) (lf 141303956250849) (lf 131954818023496)))) (node (node (node (node (lf 11074084997) (lf 138553498501216) (lf 11074084997) (lf 11074084997)) (lf 35737416605713) (lf 999917878962077846) (lf 3178761)) (node (lf 6493974569610265067656) (lf 11658900736126696767532) (lf 53332690001999) (lf 3260741)) (node (lf 1270064576834265106) (lf 56629748359175) (lf 136904835915945) (lf 3424615)) (node (lf 127005338443943) (lf 7449862223) (lf 2072825) (lf 123155503644696))) (node (node (lf 11208302727) (lf 106114751733905) (lf 123709622493337) (lf 3178789)) (node (lf 46730922074131) (lf 516143) (lf 53332690051153) (lf 3260747)) (node (lf 4228079639) (lf 1646665) (lf 62129722662957) (lf 3457393)) (node (lf 8560118009301034107016) (lf 62127843418185) (lf 3080313) (lf 125356405981236))) (node (node (lf 40133852274697) (lf 11363464594523139899412) (lf 104576584825608357357961242) (lf 3195179)) (node (lf 117108257235077) (lf 141300197695665) (lf 194620404039779) (lf 3408215)) (node (lf 53330676293657) (lf 8560262142083443753096) (lf 62129856897071) (lf 3375485)) (node (lf 12685025453) (lf 114912724066449) (lf 1711436585126035516) (lf 117660629778496))) (node (node (lf 110512261243017) (lf 4228358203) (lf 139103322218715) (lf 3522875)) (node (lf 18143619768341) (lf 11953940561512800755716) (lf 1612349146651181094) (lf 3473761)) (node (lf 55528894341157) (lf 14027432133) (lf 1657386792662171728) (lf 1179664)) (node (lf 12819243183) (lf 1744981) (lf 1157563658807279808) (lf 123159530176596))))) (node (node (node (node (node (lf 1106053) (lf 138552693194836) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 1531270608053633044) (lf 3252619)) (node (lf 11611021453) (lf 12685107355) (lf 15101305045) (lf 3326269)) (node (lf 1261025489527668744) (lf 117111478853765) (lf 130857454854342) (lf 3228003)) (node (lf 125906229469349) (lf 13758931085) (lf 9445818464107210014896) (lf 123154966773776))) (node (node (node (lf 1105927) (lf 138553901154406) (lf 1105927) (lf 1105927)) (lf 62126769446929) (lf 119311441764553) (lf 3326229)) (node (lf 1204243) (lf 12953559213) (lf 794719) (lf 3227975)) (node (lf 12684894363) (lf 12027736550504854511622) (lf 136904835899561) (lf 3309933)) (node (lf 22542605918217) (lf 16040730831) (lf 2072789) (lf 138548666662936))) (node (node (lf 1122313) (lf 3959857203) (lf 136904298930329) (lf 3162407)) (node (lf 46732801122309) (lf 35738356162593) (lf 1585320401457348640) (lf 3178833)) (node (lf 10551960982613844508686) (lf 1477224663142154308) (lf 68726792429613) (lf 3391859)) (node (lf 1433773) (lf 62128917192721) (lf 8389615675) (lf 1638472))) (node (node (lf 84122371432583) (lf 136902151184565) (lf 53332555817045) (lf 3178801)) (node (lf 1677910023) (lf 9445602264933327044768) (lf 59930162274341) (lf 3359067)) (node (lf 15100813457) (lf 1794253) (lf 7449731119) (lf 3506557)) (node (lf 15906349229) (lf 123709085524113) (lf 210014103650366) (lf 136352327729216)))) (node (node (node (node (lf 1409359877) (lf 131955757547606) (lf 1409359877) (lf 1409359877)) (lf 35737416622121) (lf 1761367) (lf 3350935)) (node (lf 1171471) (lf 68723839311931) (lf 14832804045) (lf 3440961)) (node (lf 119309428007049) (lf 1026937276964839556) (lf 132506789404901) (lf 3391845)) (node (lf 1026919682631049348) (lf 5436465223) (lf 1007715) (lf 138548129792016))) (node (node (lf 4764803079) (lf 106114751783081) (lf 136904298930391) (lf 3473689)) (node (lf 3422740499) (lf 1564735) (lf 6376054863) (lf 3408201)) (node (lf 990895282853200020) (lf 118210990497927) (lf 136904835670185) (lf 3244399)) (node (lf 1333088032240467976) (lf 13893165199) (lf 1745077) (lf 117659019165736))) (node (node (lf 40134925950983) (lf 33538661834789) (lf 1794139) (lf 3326247)) (node (lf 99516071190675) (lf 11806208975238779502624) (lf 9445746397716005191888) (lf 3375445)) (node (lf 4362346521) (lf 114912455614661) (lf 139104396091621) (lf 3424633)) (node (lf 3288703013) (lf 123709085573321) (lf 68727732019293) (lf 1867876))) (node (node (lf 110512261111943) (lf 106115288604825) (lf 68725987057749) (lf 3227955)) (node (lf 5838659591) (lf 55530505183301) (lf 1603340847750348836) (lf 3277149)) (node (lf 123708011454617) (lf 5436448837) (lf 131957436235982) (lf 3408255)) (node (lf 4228259887) (lf 8855378520966094717072) (lf 141304224686305) (lf 123158724870216)))) (node (node (node (node (lf 4630683653) (lf 126458870415456) (lf 4630683653) (lf 4630683653)) (lf 35737416605737) (lf 1540282755446259734) (lf 3514795)) (node (lf 26939175854089) (lf 68723839311917) (lf 53332690034775) (lf 3547567)) (node (lf 7969822186296669536392) (lf 43435608825863) (lf 132506789404873) (lf 3539301)) (node (lf 56627600613383) (lf 6375989319) (lf 811059) (lf 109961363914776))) (node (node (lf 4765048839) (lf 106114751766697) (lf 136903762043033) (lf 3326235)) (node (lf 84672462880915) (lf 4362592303) (lf 123710025162959) (lf 3162443)) (node (lf 4228128791) (lf 127008023044231) (lf 1941613) (lf 3375473)) (node (lf 8560118009301034123428) (lf 62127843434569) (lf 3080313) (lf 116560312827956))) (node (node (lf 40133852209157) (lf 1387141674136125476) (lf 6241869851) (lf 3506473)) (node (lf 12147957909) (lf 106115691389105) (lf 9445746397715736690848) (lf 3490133)) (node (lf 6510092321) (lf 7969930299079227113608) (lf 1957999) (lf 3539321)) (node (lf 7315234853) (lf 123709085573265) (lf 1711436586065559612) (lf 2064508))) (node (node (lf 92919001391241) (lf 864792845361676440) (lf 12839492374438441861196) (lf 3473717)) (node (lf 117657945956498) (lf 55531042086981) (lf 56631493189671) (lf 3375457)) (node (lf 29139809902597) (lf 7315497029) (lf 62129856946257) (lf 3539327)) (node (lf 7449600047) (lf 6107619411) (lf 141303956250817) (lf 136352864600136)))) (node (node (node (node (lf 13221568645) (lf 126459138850916) (lf 13221568645) (lf 13221568645)) (lf 62126769446957) (lf 122060287959190) (lf 3211529)) (node (lf 7674566190327676371080) (lf 12953559227) (lf 6510338135) (lf 3293509)) (node (lf 12550627475) (lf 56630687948871) (lf 128108608430249) (lf 3457383)) (node (lf 127004935774343) (lf 7449731087) (lf 2040037) (lf 125354526933016))) (node (node (lf 13355786375) (lf 132504104607913) (lf 136903762026697) (lf 3195173)) (node (lf 46732801122323) (lf 12819316910) (lf 53332690051105) (lf 3293515)) (node (lf 6375858199) (lf 44535120453701) (lf 68727060930637) (lf 3482023)) (node (lf 385069) (lf 62128917192781) (lf 17249018041) (lf 131953475846196))) (node (node (lf 40134926016521) (lf 1387141674136010772) (lf 14967087323) (lf 3244331)) (node (lf 14295408773) (lf 7121298999747529801888) (lf 1876069) (lf 3424599)) (node (lf 10805780625) (lf 647245) (lf 7584211023) (lf 3391869)) (node (lf 15906250925) (lf 132506252353741) (lf 1153060608667254972) (lf 123158187999296))) (node (node (lf 7379454317793297612932) (lf 4228341811) (lf 15101305051) (lf 3178813)) (node (lf 18143619751945) (lf 11953940565911115702276) (lf 1612345298024710182) (lf 3490145)) (node (lf 55528894275589) (lf 14832771277) (lf 1657386792662171696) (lf 105562780467216)) (node (lf 11879702671) (lf 51132995624981) (lf 3162371) (lf 125358553464916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1042415c3190821 0x1bea416c31f093a 0x1792417c62d0ea2 0xfc420948318b86) (w 0x174c2c884029067 0x18543b186d5106b 0x13bc38887130c26 0x179230ac53905e2)) (q (w 0x1d8438748378b22 0x105a41dc7391073 0x20f6314861b0db6 0x2106250883f820a) (w 0x1b6a421c0c504b1 0x211e35688458eda 0x1be4424c7610ebd 0x213626385d31097))) (q (q (w 0x178a427c54508e2 0xa1c09148518ab2 0x18a2091c12d0262 0x1664209412d908a) (w 0x214e069800c850f 0x1daa42ac3f10809 0x21663ae88578eda 0x170c25885d70bca)) (q (w 0x12dc194841c90b7 0x217e424873890bb 0x1eb2430c57d0ba6 0x179a3f3c7e704ea) (w 0x1eb2431c61b0ed6 0x13ea3d6c26904ca 0x111c3f7486589b6 0x11143fb48678892)))) (q (q (q (w 0x1e72433c8671036 0x219c3d287970886 0x1dac3b6874a8f4b 0x1d3c2dc48678b6e) (w 0x21ae37d88698c26 0x21b636d876d0d9d 0x1f9a437c7610d19 0x1ae23f3c5c104e6)) (q (w 0x1db437b48718eb6 0x132c43ac76b10e7 0x186c3a2859a90ef 0x186c3b585e48e8b) (w 0x1d4433a48798d16 0x1fbc21a880890f7 0x10c422287ec90fb 0x1cfc370487d90fa))) (q (q (w 0x14bc2e0487f8e3e 0x220e3ea87c71103 0x1b42442c59509d9 0x222637c88878ec2) (w 0x1f14445c26f0f55 0x1b6a447c793111b 0x2246208887390e6 0x19c2431c8630ded)) (q (w 0xcb428646718c36 0x225638086fe9127 0x226626588978d26 0x108244dc86f0ce5) (w 0x170c2f0489d865a 0x22863a886d2913f 0x1b5c30b867904b5 0x22962c885e09147))))) (q (q (q (q (w 0x1d6433f48a78822 0x22ae43b85e49153 0x1844456c74d0b71 0x1f7a457c4070da2) (w 0x178a458c7d9088a 0x11043e448b38b86 0x1db434548b58f8e 0x21a6434868e916f)) (q (w 0x1a2c16848b985a2 0x97a45dc76b0c36 0x170243dc68f10f6 0x11243e048bd8a52) (w 0xc0420647c18f6a 0x23061f284d8917f 0x1c64461c76d0e6d 0x231e2c784ec918b))) (q (q (w 0x161a464c54f0bbd 0x9bc3d448cb847e 0x1ce2137c7ad0f66 0x21ac26547ad8ec2) (w 0x198437a86be90d7 0x1ed2466c1c506c6 0x229a467c7f70b46 0x198a1cdc39b073e)) (q (w 0x1d321cfc1c50c1e 0x13b2331c6730ec2 0x127c26548a78b2e 0x234e2ac85e691a3) (w 0x1206240848f06d5 0x23563d882690f55 0xdf61ac837d06b5 0x177a46bc7610ce5)))) (q (q (q (w 0x236e24888d98aa2 0x204246ec8a3080d 0x1fb246fc4350892 0x1fde46f87f7086e) (w 0x237e389873f0da9 0x1daa470c4ed080e 0x22ec2f348b7916e 0x238e38086d69177)) (q (w 0x23963dd816f0f65 0x1f7a473c23f0379 0x177a474c16302c2 0x1d443a748eb8a6e) (w 0x221c3a648ed8d1e 0x1c663b6871891df 0x1792478c5c90bc9 0x33400648f38b26))) (q (q (w 0x23de241836a91eb 0x71247cc599080d 0x230c3b546618cc2 0xafa47dc5811187) (w 0x178a47ec2850406 0x67c0dd48ff9186 0xeb42b949018a3e 0x117c1c1836a9207)) (q (w 0xe0e26b84d90756 0x96a090c12108c5 0x35c08d49058b26 0x7942c3490782c2) (w 0x6ea0dec52d037a 0xba2484c52d047e 0x1d8a485c1610552 0x123c45f490d8ea2)))))) (q (q (q (q (q (w 0x243e068800c891f 0x35447a491181ba 0x244e2e185d691eb 0x2456106814b05a5) (w 0x1ec248bc5c30ba9 0x1d7a48cc79304da 0x246e166886f90de 0x104248ec0d50235)) (q (w 0x186c36d891f893e 0x248e2cc82589243 0x127c492c157098d 0x249e3af86110df2) (w 0x1cb61b188710e59 0x1d4436f48718ad2 0x1044495c7711253 0x55c15c82d0925b))) (q (q (w 0x24c63a886b0925f 0x1d2430249338df6 0x24de002865f126b 0xd8c00289350d75) (w 0x212e42585d6926b 0x13aa49cc7490d75 0x2484367493b8b1e 0x1b443b086ae9243)) (q (w 0x24fe25384ca927b 0xa8615082ad0399 0x13b2156c49111ed 0x21d42f2449182f2) (w 0x55c25388aa91ef 0x183c30648ab8572 0x183e2ca84e88c1b 0x1844368870f0806)))) (q (q (q (w 0x1dd444a84c28e1f 0x174c2bb85e09283 0x1bdc3ae87710986 0x1b6c36f861b0c26) (w 0x1c0437149438822 0x25160bc81ac8dc7 0x131c2eb82c51061 0x184c37b875d0ee2)) (q (w 0x104436d86df0c36 0xb1623785c307e2 0x18524a3c1fb0341 0x170c2e9494982f2) (w 0x25362ca84069297 0xb324a7c17909dd 0x131a4a8c4c7112e 0x14e43e948919122))) (q (q (w 0x226c16649538f9e 0x212c263489b84b2 0x162c0ef85849097 0x17520efc5850aaa) (w 0x3a442049558a82 0x1c0435a484182a2 0x6c41a5865712af 0x18ca4acc2230782)) (q (w 0x1da408386338c32 0x25762d087c892b7 0x132a4afc0610695 0xcb43e34961878e) (w 0xfc417887cb12c7 0x254a4b2c4050816 0x161c3df48cb9196 0x100a4b3c5370a72))))) (q (q (q (q (w 0x168c3d8496985e2 0x25b6450876292d7 0x1b5c2eb85910809 0x19e430986170ec6) (w 0x238c4b2496f8cea 0x175c4b8c7cf0ece 0x170c062846f052a 0x25964b287ce92e7)) (q (w 0x124b8c0c512e1 0x1f12302c6070c0a 0x25c42e985371196 0x141428185c312e6) (w 0x168c3d8859f08de 0x184c36984048c0f 0x175c12c87630b32 0x251c2c348cb92de))) (q (q (w 0x247c3e54947808a 0x1014367861b0db6 0x25c623783110b32 0x5c4278891f1015) (w 0x174c12d85370a72 0x185c36d87630cf2 0x1b4c36b861b0c26 0x170c23784050d9e)) (q (w 0x25d62cf880a92e7 0x5e44ba49778a72 0x184c33a825b12eb 0xfc44bb85d30ec6) (w 0x25ce2e1846f12e6 0x24861f889210809 0xbac4a38973101d 0x1b5c2e9840b0a6e)))) (q (q (q (w 0x19e430986170ec6 0x25c44ba825b0cea 0x24842828503065a 0x19d623785c30622) (w 0xb942e9814b12b5 0x7ec2c382770a6e 0x7ec17046d78406 0x166420249478406)) (q (w 0x1b444b8c25b12b7 0x6440d749738ce6 0x80c0fd82e492ef 0x1e040b281a112f3) (w 0x25dc02d80610fb2 0x1144b986110ca6 0x170c46582950516 0x181c062867508de))) (q (q (w 0x20824b9c95d0f26 0xbac29b83c109e2 0x1bec20585d3099a 0x184430986d10ebe) (w 0x1b5c083862b0c5a 0x25e40a5846f00c2 0x1fc43f081a1128e 0x25cc0b881790b3e)) (q (w 0x232c14582950cea 0x11bc2828503008a 0x1e4c062824d0c0e 0x181c3d585c312ba) (w 0x1552278c79312ba 0x19d62c3858b0702 0x6c236bc4a7098d 0x195c2e98967041a))))))) (q (q (q (q (q (q (w 0x1ad430886170ebe 0x170c17883490d5e 0x167c3d487bd00c2 0x140c0c883110b46) (w 0x2574303846f0a0a 0x6ba30bc4f10f26 0x131c2e980ff09ce 0x1b3c37b875d0806)) (q (w 0x247c36d861b0ca2 0x1ee41f8849f1242 0x1ea43de832d0b86 0x16c42d1859f119e) (w 0x185c23781910622 0x1e4c4ae860709e2 0x181e030834889e3 0x185e3da82f10f79))) (q (q (w 0x194606282951195 0x4023d4c39f0e69 0xbc43e348cf81c2 0xddc2e949478f9e) (w 0x196630c865892cf 0x170c23786510f61 0x6740e649738b46 0x25ce4b9879292ef)) (q (w 0x1ecc29c85f70f7d 0xf041a547bd8f7a 0x186630c867a92f3 0x254c30987630ba5) (w 0x1f144b285f70da6 0x24de49b81c48da7 0x11bc2e180c50da5 0x184435783468da7)))) (q (q (q (w 0x174c3df875f0782 0x1ecc3de86170bee 0x167c36987bd8f6a 0x11bc19685c30622) (w 0x1ef623787bc8da7 0x13c43c989730da5 0x1b4e2fb87c489e3 0x25962c9896f04b1)) (q (w 0x19463288295018a 0x101232fc65f0389 0x13a24b9c5d312da 0x1aec1b1497b8b1e) (w 0x13c62d184f08d77 0x175a4bec86f0bb9 0x1b443af84030b22 0x1cfc39e497f8c22))) (q (q (w 0x13342c186fd0e7b 0x260617883468dfb 0x88c4a249838782 0x1b4447c825a930b) (w 0xd1a308c6110ce6 0x31412d467392ae 0x1ace39f86b2930f 0x1e024c4c93d080d)) (q (w 0x4c24c5c3c1078e 0x54449f498d8106 0x2646443862a931f 0x124c9c46d0805) (w 0x1f5a2ffc6010bfe 0x13c627886018b3a 0x18bc32ac73f0ca9 0x265e1f8891e932b))))) (q (q (q (q (w 0x248623780c51241 0x1ecc162c49f0589 0x266e30c89869333 0x267620289910201) (w 0x15a414d88a90e55 0x9f40fb83930aee 0x174c41885e103b2 0x1d743b884c30bae)) (q (w 0x1b7c30d86130dee 0x127c162891f0db6 0x11bc27983110b86 0x1f2c188892107e2) (w 0xa6e3c984f10fae 0xa6a278c7510c59 0x127c448429b8b3a 0x15a415987a88c27))) (q (q (w 0x186e2f085e503ee 0x131a14dc29b0f91 0x304083462d893e 0x22460bc81ae8e57) (w 0x175a14dc5a10535 0x21cc26548a98b26 0xb324cfc4171243 0x18444849a18572)) (q (w 0x17662e185d89347 0x274051808907d9 0x265c1e08920934b 0x127c3e487c70fa6) (w 0x1e1402f89589243 0x1ebc3fb880f0fba 0x1ad44c187c6934f 0x1f4c4c286570e02)))) (q (q (q (w 0x55c49046578f9e 0x212a35ac7cb0622 0x258a490c29502ae 0x265c26187cb0782) (w 0x1d7c3b086dd0df2 0x17dc4a987d30ba6 0xc4425389210f8a 0x18043e485c308de)) (q (w 0x174a490c5a10b3e 0x1ea42b449838a72 0xa441c981f70f53 0x178441881d90aee) (w 0x1dc42e985d70986 0x1db43a8875d0dee 0x170c4cb86db0dbe 0x175236fc49f08de))) (q (q (w 0x130a4c2c5410532 0x11c088499790e6 0x105c4bc80b901c2 0x1b4436d86b110aa) (w 0x1bec3b0876d0ea2 0xf0426186f90dee 0x25e649484108df7 0x112413a807d0235)) (q (w 0x26ae11082d29353 0x1dd436888370805 0x1bfc37c87010ec2 0x129c15c8157098e) (w 0x168c237859f0c2e 0x1b442cf87bc8da3 0x1b462d183110b86 0x168c36885a10f6d)))))) (q (q (q (q (q (w 0x1b464908601065a 0xb1237fc7671305 0x16843db86010622 0x1ef649086d10f72) (w 0x1efc2e1849f1285 0xfc43de87b30bee 0xc443dc87b708de 0x168436889210c02)) (q (w 0x185440546d18b46 0x1f7230ac7f7101e 0xc4435a87b30dbe 0x1edc35a87da8f6f) (w 0xa7c15381cc8d6b 0xb8c14482be853f 0xa7c47a8161025e 0xe8c24981df0d6a))) (q (q (w 0x112419c836506d2 0x16842e0859f086e 0x13cc0d082750b46 0x12ec2828503008a) (w 0x1b4430085cd0536 0x1efc0a586fa825f 0x127c36f86130f82 0x1eba144c46f07e2)) (q (w 0xa243dc861512ea 0x10dc18885b109e6 0x230c2bf428988de 0x158410882a78bc2) (w 0x124e36f8998857f 0x43408780a3134e 0x10dc2d8826d04e6 0x167c2d18288821b)))) (q (q (q (w 0xce41d1858b021a 0xc4427984370892 0x1f644a487e4821b 0x1ec2087c7b30fc2) (w 0x1eac237810f0cae 0x19d424987cb065a 0x17042d182730b3e 0xc442798191021a)) (q (w 0x1144ae82050b9a 0x4bc0e381fb033a 0x140c282829b0da2 0xbac20640458c02) (w 0x43e3b6870c821b 0x4be25882b90bc9 0x96c102c59709d5 0x1d4433d871104db))) (q (q (w 0xa263b487630d2e 0x6c214dc96d0bad 0x23fc2bf449380c2 0xc6425884168a07) (w 0xa6e14d84048a0b 0x178230ac5590bc1 0x1d443b8465791f6 0x1ad6357834c8cf7)) (q (w 0x1754368c90d0e21 0x106a37dc4ef0dbf 0x12d420d470d896e 0x1ede2c785d28f5f) (w 0x1ef6419886d0809 0x9823e0c16905d1 0x159446647f782e2 0x1d4439d480b8ac6))))) (q (q (q (q (w 0x23ee2ac84fa8e77 0x13ea47fc5590afd 0xf6426c49218b1e 0x1d4438849438912) (w 0x176c36884ea8e23 0x13a22edc54702ea 0x19c43b546d191be 0x19ee33d871c8ce3)) (q (w 0x1c7a32bc5c30cad 0x12dc26b471f8e7e 0x122c26c476b87aa 0x12d423f84d291bf) (w 0x25d603a891c9293 0x1bea4ccc5390ba9 0x1c4a37dc2f10a72 0x14542e047138e7e))) (q (q (w 0x1cec35849a78bea 0x175c486874e8d63 0x26b62e1890d8b66 0x105c4d7c8450e95) (w 0x104a4d8c3190b66 0x26ce1f885b3135e 0x9824dac8671061 0x1fda00ec01b003a)) (q (w 0x23bc20247f78172 0x26de1f888ef8b66 0x26e640185591001 0x1b6a4ddc4b11369) (w 0xbc420a84ed021e 0x1432087c4db0632 0x26bc2d946db807e 0x26fe2ac8656937b)))) (q (q (q (w 0x27062e9885f0b05 0xd324e1c4b11365 0xe0426c49c5878a 0x183630680048703) (w 0x27024e3c4b50839 0x17c1a649c18b86 0xa2c15782e29393 0x26ee15789ba9397)) (q (w 0x13f242dc2b910b5 0xcc41ad49cd89b6 0x1cee39d874e939f 0x15fa3a7c9890691) (w 0x1e323afc75f0f5a 0x1a523d6c2230442 0x1ddc16786958d2e 0x27461e285829313))) (q (q (w 0x13fa4e9c3eb0149 0x24ac20949d589b6 0x24ae2e184b1025e 0x8943d149d781c2) (w 0x89440149d98ef2 0x145c1ad49db8f06 0x2c07b49dd87ca 0x19ec2f340f781f2)) (q (w 0x19ee3a8871c81f3 0x1ef238ec3b30b05 0x12c44bc475187e2 0x170c37d47bd8ee2) (w 0x18ee34b863a8df7 0x27724bcc4431179 0x170c09749df8662 0x278e15c88b893c3)))))))) (q (q (q (q (q (q (q (w 0xbf41b189390d35 0x1fe417888229273 0x279e258883093cb 0x8601081e30319) (w 0x25e20c6c42d10b9 0x99448341e38bea 0x1be037890090bb 0x14123f3c5b10fcd)) (q (w 0x8e40de450581d2 0xe6e257839a837b 0x12305c60b0009 0x182400246038c06) (w 0x182632d81c4800b 0x76a0e2c65d0389 0x19bc12541db8cca 0xa0e33e82828497))) (q (q (w 0xd8a32dc6b706c5 0x1af41b1465d8d72 0x19be35f83628ccb 0xe821b1c6c106c5) (w 0x1b141d0467d8d86 0xfee36683fa8743 0x117235bc6e708b9 0x1c1c26e445d8dd2)) (q (w 0x1af638584dc8d73 0x137235fc70909b9 0x1d1c2cd44dd8e0a 0x18e63b686388b37) (w 0x1ada33ec76d0cf9 0x1d8422e46b78eda 0x166e3b0859a88bb 0x18c21d0c73f0741)))) (q (q (q (w 0x1a5c31146318e02 0x76e34b81da8c47 0x191a141c6970505 0x1d6435146478eb2) (w 0x18263ac86088d2f 0x137232dc7590cb5 0x1d6c31f44dd8eb2 0x1a8e3ad87248c7f)) (q (w 0x712301c75b0c05 0x1d6c32e41c58eb6 0x19063a486408cbb 0x1a6a325c7490c95) (w 0x1d24353469b8e92 0x92e3a4824a8d4f 0x1a7235cc7490d71 0x1cc4002469d8e62))) (q (q (w 0x19963988664800b 0x1a7a31ac6f50c69 0x1bd4354469f8dea 0x1b0637a86ca8d53) (w 0x182a361c6f50de1 0x1bd4337460b8dea 0x191634486448cdf 0x193a31bc6890c6d)) (q (w 0x1a24313464f8d12 0x1a1e34486868c4f 0x9b2336c6890cd9 0x21a4169426d82f2) (w 0x5e445382568d13 0x1b2e03689de8d8b 0x1b361248247126d 0x1b9e12f825902ee))))) (q (q (q (q (w 0x1b1646b88390d89 0x1864388820504ad 0x14e42ea87690ec6 0x198c12c46e982f2) (w 0x23b416646638b6a 0x1bd615c86f18b6e 0x1c06113853913a1 0xfe4382c31b0c09)) (q (w 0x133a383c413082e 0x1cec2c1470987aa 0x1c4c275470b8b66 0x95c2c787258cee) (w 0x164c29c81790dd2 0x1a6417d46e98dd2 0x13ac274865b02f6 0x11bc23883c10772))) (q (q (w 0x17742c1858f0b8a 0x20e4424873d1332 0x14e4169868d0d22 0x8409846918446) (w 0x1edc275402184c2 0x24d2398c8391092 0x102a39dc3f507e6 0x13b239fc1071322)) (q (w 0x2e42ca826102e2 0x221c41c840b0806 0x108e24a84228e8f 0x235c44388f904b1) (w 0x1d664b288ca8e93 0x1d6e0ca8197126d 0x8ce11d82330399 0x23c23b0c2af05bd)))) (q (q (q (w 0xefc1b1476d8932 0x14ec2be47b78772 0x232e24d84c690d3 0x1df23a1c6330e85) (w 0x1c9c2a648ed82ca 0xfcc20249018cde 0x259643a84c6920f 0x25e623384990eda)) (q (w 0x2f44c8c0e70c19 0x274608381050186 0x277e05e80e30201 0x16f432ac6550ea5) (w 0x233e0a588ce8b7b 0x232a4f4c4670805 0x66c0d648cb88ce 0x119447544e589ca))) (q (q (w 0x215c41b840491d7 0x131c37c86f7110e 0x27b6270874493d7 0x27be32d86eb08f1) (w 0x23ea4f8c6b10699 0xbc41a648fb89b6 0xefc26649f380c2 0x27de15d85e493eb)) (q (w 0x4124fcc5cb094e 0x15f24fdc04b01ce 0x11bc26649fd8ab2 0x28062e1899893ff) (w 0x280e29c846f0e61 0xe1e1c380230619 0x16ec3aa8895127d 0x281615a82d0927f)))))) (q (q (q (q (q (w 0x1b5a503c5c70bad 0x21244a54a09912a 0x283629c894a9417 0x283e0f781f10bc5) (w 0x28460f781f10bcd 0x2254509c1510dad 0x285e2dd8755142b 0x1c8e32d87230a95)) (q (w 0x28262dd8a090ea9 0x8b450cc6090ccd 0x287632d86c69437 0xcb420d4a1f8796) (w 0x288e0e9854a9443 0xbec512c60d0d41 0x1c3a514c017144f 0x281a515c54505ee))) (q (q (w 0xd427f4a2d851e 0x1540618106945f 0x28ce38987529463 0x101420582f70e75) (w 0xe5c1ce84fa946b 0x28be0198a2e946f 0x41451cc6330ead 0x136c2744a3b8b72)) (q (w 0x1f142f887d2947b 0xde42774a3f8fae 0x16a43eb4a4186ea 0x29161cf87289487) (w 0x172c2f24a239446 0xde42744a478566 0x292e51c85ba9493 0x28ba526c32d0a0d)))) (q (q (q (w 0xe4c2f04a4f89b6 0x1752528c4a30996 0xb32529c54703a2 0x138c3a24a558566) (w 0x25ec2ea4a578b9e 0x296e26d874494b3 0x295252ec5af0f91 0x24ec5294a55851e)) (q (w 0x1540d9493b8a8e 0x1a545024a5382f6 0x26d252fc5bb0eae 0x18c40804a61894e) (w 0x292e52581008c63 0x6ca2dec5bd0361 0x6ca32ac5bb0caa 0x1d52531c107132a))) (q (q (w 0x163c5284a6592ae 0x29742378a4294a3 0x299e09f810094bb 0x1df2504ca5d1411) (w 0x15a252ec7d30486 0x5445044a698e5e 0x29ae2e585e29413 0x232c4fd89df1269)) (q (w 0x1c9c2a44a6d9462 0x277c49b4a6f8cde 0x1982538ca3113f6 0x1f52539c20f042e) (w 0x24cc1a64a099412 0x1a5416649338996 0x29de0cb84fe94eb 0x233243cc8790599))))) (q (q (q (q (w 0xfcc2014a79948e 0x13c434782cc94f7 0x109e2138a2089e3 0xb82347c5570bc1) (w 0x12e2170c28b055e 0xcb41ad4a7d86ca 0xdaa540c51714ff 0x244a1edc3d107b6)) (q (w 0x2594418491b9236 0x106c02180f492cb 0x277c51886049507 0x170c42549fb93f6) (w 0x12643374a31894e 0x126435d4a858946 0xfcc4f44a878946 0x225e44b84c693d3))) (q (q (w 0x26560d889950209 0x131a544c13f0209 0x11bc3eb4a8b88de 0x28262d18a08951b) (w 0x1d1e3a3828b12fd 0x2a3e23785390e1d 0x13a2548c32906d5 0x25f41694a9386de)) (q (w 0x21be43782d292fb 0xd6254ac3d306b5 0x6821bec37d061e 0x6862868507040e) (w 0x2a5e1ad801f06a9 0x22ea54cc30f06a9 0x101245dc2b9094e 0xd5a54dc4c71112)))) (q (q (q (w 0x6942bf4a9d8076 0x17820d2c4eb139a 0x20c254fc4c710ea 0x15640d2487590ea) (w 0x84c50241a589b6 0xbbc2a284e88427 0x2816188841a85df 0xc8a51bca370995)) (q (w 0x1a7c3934aa1806e 0xe3c27d4aa385fa 0x28de51b8aa58726 0x102a252c4a50995) (w 0x2432553c2f90186 0xa542ea4aa98b22 0x2ab623d836a9557 0x10c1d584190671))) (q (q (w 0x2abe44a87548833 0x2ac629485f70b81 0x135a45ec43f1179 0x170c1534ab3879e) (w 0x170c28142a78ab2 0x1b400645038a72 0x45408c80cf156b 0x1d406d811a956f)) (q (w 0x2aee39e857c9573 0x1d1e17887471159 0xf161e289f10e01 0x104a01ec03d0db5) (w 0x131c37b86db908a 0x21ae1e0886a93e3 0x2af606a80710235 0x108420f83ab0675))))))) (q (q (q (q (q (q (w 0xae425388d2957f 0x45401d811a9583 0x212c2c889f09587 0x17fc34c82fc958b) (w 0x15842e588cc958f 0x10442f385e50732 0x32564c84510ae 0x1142844acb81aa)) (q (w 0x55c46840458a0e 0x20ac436896891a3 0x1bdc2c886da959b 0x162236dc4cb1156) (w 0x131a455c5370766 0x144402248f791ee 0x394075860c8a23 0x1aec1b18707159f))) (q (q (w 0xe6e1cd867c95a3 0x215c422855f0626 0x21fe43f84fa8cfb 0x1aea55dc5371575) (w 0x230c2be4ad38c82 0x2b562ac86151187 0x270a4e2c05d1389 0xf942c649c381d2)) (q (w 0x2b66178840a95af 0x27c256dc4db09d5 0x2b76234849707ee 0x2b7e2e188670bc5) (w 0x19e2570c3e509ad 0xa5437446318c62 0x2b962fc84d295c7 0x134a573c0731239)))) (q (q (q (w 0x5544b04ae982c6 0xf9421684ce95d7 0x37c183840c95db 0x16d451984e895df) (w 0x2bc60b384d09467 0x61e134818704c1 0x278a045c08b0245 0x2bd61108af382a6)) (q (w 0x29962db8a650691 0x242a57bc2a90bbd 0x58408d4af9847e 0x2a6654b8a9895f7) (w 0x2b5c1f2842d0aa2 0x2bfe1eb84d695fb 0x1082580c6190e2d 0x452581c41f0756))) (q (q (w 0x2c16139844702de 0x1702583c22105a1 0x2c2622382730bf2 0x107a585c14f05a1) (w 0x1072586c41b0086 0x10cc2104335866a 0x20ec2be4b0f8082 0xf41be483b89d2)) (q (w 0x146c19885a10b3e 0x56c4b04331800e 0xe061c085de92c3 0xb32588c55915bd) (w 0x58c26c4b13829e 0x12dc0798334962b 0x2c5e05c8112866b 0xd5a58cc4b508c5))))) (q (q (q (q (w 0x5bc26b4b1b80ea 0x255614b8954963b 0xcb40d08b0f0a19 0x21dc2f34b0f8a36) (w 0x2c8604480a4963f 0xc141aa43e387c6 0x14ce0d18532860b 0xd7253ec36714f9)) (q (w 0x1b408c4b2387ca 0x2c962f788c880db 0x12e2593c2530b35 0x215c0974b2988be) (w 0x170c2d9874b1657 0x111403e8118965b 0x2cc614a82cc965f 0xd5454b8385061d))) (q (q (w 0xe161008570861f 0x2cce0ce82310375 0x2cd623785c31099 0x13ec27f81f50331) (w 0x28ce29c8a32966f 0x2ce623785c3153d 0x2cee15485f10bbd 0x2cf605f80c70c19)) (q (w 0x2c6259fc46f12fd 0xf641b54b1988fa 0x1b3412c4b41879e 0x2d0e14c85d68d9b) (w 0x2d161e181550995 0xa6412b81d70bb9 0xc925a3c84911ae 0x219c41b4b49871e)))) (q (q (q (w 0x12c415c89bd0826 0x43e1f8810e937b 0x2102278c4f10201 0x13aa420c0610632) (w 0x28e40834b4b8a72 0x3a44de4a398b6e 0xfac0b680a2937b 0x2d3e4528412969b)) (q (w 0x41a5a8c16505bd 0xddc1a34b5380b6 0x2d5e33283fa96ab 0x185207cc0f909f9) (w 0x5bc1734b59892a 0x170c24f85e096b7 0x2156237885496bb 0x18b25afc55716b9))) (q (q (w 0x1114460462d82a2 0x44403e844a9183 0x11b44fa4b61822a 0xbf434e868296c7) (w 0x127c2614683853a 0x43605c810c8d3b 0x13625b2c07d0225 0xdc423c4b67874a)) (q (w 0x2b5c48a84d888f3 0x23ae14588ea922b 0x15ca5b4c0f11139 0x2dae2c3858d074e) (w 0x15462a883df0b19 0x236a1c0c4890701 0x16ac1c348db8552 0x2da21c3c131081a)))))) (q (q (q (q (q (w 0x17c446d4b69886a 0x1b2e22286ca91b7 0x28aa599c5191665 0x2c55f4a2b88e6) (w 0x84e0a98212957f 0x24ea45dc1571175 0x12bc33e493b839e 0x1b6e24f86da8cfb)) (q (w 0x19f257ec5ef15f9 0x11b41b1467d876e 0x136c2484b6d88ce 0x2c9e593840696df) (w 0x1b144b488eb129d 0x16e43a688871072 0x2dce0bf825a96e3 0x2dd60cb804b035d))) (q (q (w 0x10525bbc3e709b1 0x2de618c83f901ca 0x2dee12d8b0109d9 0x4b6080812d1065) (w 0x6625bec31909f5 0x5a426c4b7f805a 0xf9421c84871703 0x2abc2664b838bf6)) (q (w 0xc6420a4aaf8b66 0xd8c2358402970b 0x100a5c3c60d158e 0x2124443847312ce) (w 0x17fc31280c89713 0x2e2e0e781828193 0x33e07880cf0229 0x2e3621e816f0235)))) (q (q (q (w 0x2e3e1e383c30fe9 0x20ca5b3cb6709a5 0x21ce23784c310e6 0x2e460f681f50b01) (w 0x24025c9c83904d9 0x2e562be858103a6 0xfea43bc8770c29 0xfc20e43fb88b2)) (q (w 0x14f4466403b8076 0x107627684eb06ee 0x17825cbc32d0f5d 0x2d3a5ccc5c90952) (w 0x104a5cdc0e90962 0xc92255c0e90956 0x12bc4664b9d8d56 0x19cc3aa4b9f8952))) (q (q (w 0x1a5416546738b6e 0x91c4214ba18ed2 0xf841eb836a9087 0x132c1b884c687af) (w 0x2e961d9858c9747 0x2c4a5d3c3b51199 0x55c44d4b138572 0x2ea615c84a711e6)) (q (w 0x2eae23c86650ddd 0x4740a28031028d 0x1bac23c80bf167a 0xe4c1b1865b0c6e) (w 0x18e426384cb1746 0x51634988950d16 0x13fa23cc5131499 0x8744664639863a))))) (q (q (q (q (w 0x1a4e2658ba3143e 0x172c5d481450599 0x55c418876d0bca 0x51625382b90bce) (w 0x51453aca750eed 0x18725d4c1570572 0x190a032c0650bfe 0x66230ec1810c16)) (q (w 0x179a5d6c65f0c96 0xf042c04baf895e 0x125c2338a9a9763 0x2ed603581189767) (w 0xd42cd82510191 0x20cc00b84e10152 0x100c2eb85d30822 0x221c4248929080a))) (q (q (w 0x170c5ae876f0ee2 0xd1a270c49f07e2 0x1f025dbc3b50626 0x59417247c1853e) (w 0x2eee0bc825a9773 0x2ef60b7843109b1 0x2efe0f481e70261 0x44a4bbc9770a15)) (q (w 0x11d25e0c0f30076 0x1872375c65b0dd6 0x187612b8259002a 0x1c411980850139) (w 0x2ae61328ab88467 0x157c2f083910af9 0x1d4c39e874b10ae 0x12bc18984109787)))) (q (q (q (w 0xc6c59e86bc978b 0x3a40964bc78632 0x3225e5c14f1793 0x125c35d40c98152) (w 0x7c42b44bcd893a 0x2f461768934979f 0x10325e9c46f1249 0x2f5618380dd0882)) (q (w 0x2f5e25880e90825 0x1d3430c888712e1 0x127c41849718eae 0x2f662d9874b10ae) (w 0x6ca5edc03f0671 0x1a9c1924bdd82f2 0x33408a4bdf8d76 0x464059811a97c3))) (q (q (w 0x1740a681068167 0x2f962e1885097c7 0x15642814be790ae 0x20c4256880a97d3) (w 0x3140814beb8bc6 0x2fbe2a088cc97db 0xd1a5f8c0dd1719 0x18345ce4bf38632)) (q (w 0x2fd629c857e973b 0x13525fbc14f13c5 0x110c19c44d5890e 0xae45854bf9885e) (w 0x7540ec84ea9617 0xa34149839e97f7 0x91c124875a97fb 0x3006237865097ff))))))))) (q (q (q (q (q (q (q (q (w 0x2dba601c605150d 0x11ac2e94c0585e2 0x38458b4c078b8a 0x2c5e1f88833080a) (w 0x30260a780e9107d 0x2332605c0610365 0xa545d44c0d8aba 0x3046234880a981f)) (q (w 0x19ec415859516f9 0x127c5ae87711252 0x30561e0869c9827 0x26642bf82c310a1) (w 0x1c7c42487370ee6 0x156429c871b0e32 0xae42f34c178b86 0x306e2cc882a9833))) (q (q (w 0xb4a60ec0d90229 0x14ec4664897912e 0x25b44b44c1f8a7a 0x24b430a4c218ba6) (w 0x23ee60b88fa925b 0x2df260bc3bd0b05 0x24b43b885950cf6 0x308e18c85590c2a)) (q (w 0xb2a612c17904ad 0x2d2a613cbe5116e 0x101a5a5c4db02f2 0x2ec49a4c2985e2) (w 0x30b640585e09857 0x1782617c24704ad 0x1d22618c4a30ac6 0x2c4a619c0c505e2)))) (q (q (q (w 0x1d5c34a8c35852a 0x24ec49b4c378b6e 0xbc42358a7a9873 0xfdc25484109877) (w 0x13e40d74c3d8632 0x5d410b81b2987f 0x287650e83cc9883 0x174a621c2b314d5)) (q (w 0x157c2c04c4588e6 0xf9c2684c478722 0x312e0f981b09893 0x31362e284510ba5) (w 0x313e2e382910ba9 0x158432f4c51919a 0x315614585de98a7 0x185262bc1d11199))) (q (q (w 0x87c1654c598b86 0x16040e9857c98b7 0x5745984c5d8f6e 0x199437784769663) (w 0x1332630c37518bf 0xdc42be4c6388da 0x1d34424853f0ba6 0x1982632c7530e7a)) (q (w 0x2142633c2b70566 0xfc45c44c699242 0x7e00f840c98d7 0x2bda636c39906c5) (w 0x66257bc5f3091a 0x8c0984c6f8c9e 0x31c62c784fc8047 0x2332639c5590c2a))))) (q (q (q (q (w 0x19fc14e4c758726 0x7dc27e4c778c12 0x7642c14c7983e6 0x30760b08c1c98f7) (w 0x25a4442c2f11109 0x31fe063860498fb 0x320602580eb0205 0xc9401780370361)) (q (w 0x321601a80c89907 0x21141f889b30822 0x1392643c5b90e96 0x17245cc87450ac2) (w 0x180c32e864f015e 0x215c64186a50d56 0x182c63344e5806a 0x183419084149907))) (q (q (w 0x319c5d74c89959e 0x322e17e89390d3e 0x292617b8a490805 0x227a646c4550e89) (w 0x12bc2088c8f8732 0x324e1b084769923 0x1aea64ac397191d 0x2e8c263838f08ce)) (q (w 0x325e1f884cb0822 0x1d1264cc5470ba9 0x7b40cd4c9b8b92 0x6ca64ec1af0366) (w 0xabc56f4c9f80b6 0x328e01b81ae9943 0x66a652c5c70ba9 0x2e2c0c181b1037e)))) (q (q (q (w 0x193c64e4183993a 0x329e27c839906c6 0x182c32486430305 0x2e2c0d84ca98c06) (w 0xd045634b8b835e 0x18545ce4cab8026 0x32be27c85e6995b 0x2332658c4f91939)) (q (w 0x2332659c89f0732 0x193c6584cb5863e 0x2e560d78363172a 0x32c6149817d04bd) (w 0x17942f3845518d9 0x32ca636c60b18ce 0x32ce44f89b503ee 0x1fa265bc46b0532))) (q (q (w 0x11ac59587b30b52 0x32e62dc874b08aa 0x230264cc2971931 0xae45d74cbb8bde) (w 0x215c3e28c5f0732 0x1d2c422841106ea 0xc9265ec3f10b72 0x183435380af14b6)) (q (w 0x170c1cc83630d76 0x296e01a8857113e 0x10141ba8cb9197a 0x26cc3a588450822) (w 0x221c20382f105f2 0x32e61f885b90e9a 0x32f628b83e506a9 0x27942228ab9156d)))))) (q (q (q (q (q (w 0x1f34132816f0b52 0x279626f89b301c2 0x16041cc855909c9 0x1cf43ab86591366) (w 0x1d2c42284110ea6 0xbc417c83f10b72 0xecc1f3877b044a 0x32ec2f987bf09b2)) (q (w 0x185c3e188e5088a 0x270c3c989e50f76 0x82272c2c109be 0x8613280d70546) (w 0x32e4272846b14b5 0x1d2c42284111366 0xbe4202837508ca 0x1d34443840705e2))) (q (q (w 0x1d12272c3f10b72 0x11545cc832509ea 0x11dc1b0c85706c2 0x1a6434d86970dda) (w 0xdd456382fd015e 0x185e4228411006a 0x1aec31e864b0305 0x148c2c646978cb6)) (q (w 0x13e40cd477b8a9e 0x193c0c149e5835a 0xd0418c869694b7 0xc640c14ab78626) (w 0x193c32289390682 0x30fc5ef4ab986c6 0x2ae417980130032 0x32e6235889f0732)))) (q (q (q (w 0x296a65fc0ed158d 0x137626e86bd0c7a 0x2cac22a8ab70c2d 0x2114208803506ea) (w 0x1d5c32c89b30f8a 0x185e1f885b90e96 0x92c0cd83611969 0x1aa40e286490cbe)) (q (w 0x1f14523821714e6 0x640d981af03da 0x185c00182f30026 0xdd442b87570cb2) (w 0x1d2c4228411006a 0x32e44d983f10b72 0xdd442b87570cb2 0x1d2c4228411006a))) (q (q (w 0x92e4d983f10b72 0x13743a284550d2d 0x24d21b0cca9015e 0x101a26ec2f30626) (w 0x1d3444384050496 0x92e27283f10b72 0x1d1432284f71715 0xbf405784550d42)) (q (w 0xd41ba8ac71272 0xba415287d68c2f 0x17cc2fd88288d2f 0x1a5e132816f0d2e) (w 0x206415285f11191 0xa9634b8815103a 0x6cc5ca82250791 0x239465d87be8d2f))))) (q (q (q (q (w 0xa943dd87b50f86 0x196c3638697054b 0x6bc10684f91732 0x196430b80190366) (w 0x1d4c39e88570eae 0x26cc01a837508ca 0x104418f83190582 0xfc42dc874b108a)) (q (w 0x1d1427a8b988c2f 0x32ac49c80af08aa 0xc6418f86170026 0x104401a837510ae) (w 0xfc42dc874b108a 0x19140c140af9366 0xbf434c86a10c8e 0x86c2a6857c8307))) (q (q (w 0xc945a48399054a 0x192432686a30d52 0x640d98c9d041a 0xd820c1c2c10306) (w 0xfc40c182f30626 0x1cf43ab86590e96 0xdd423285b90ea6 0x3b46554183806a)) (q (w 0xd41ba80af0306 0x16e43a588450822 0xc92057c9b307e2 0x1a9c1798019187e) (w 0x227c1cc86bb1572 0xd442b87570cb2 0x16e43a588450822 0x11ac1ba89b307e2)))) (q (q (q (w 0x323c49c4183815e 0x11ac0c180130682 0x270c3c9824b015e 0x1014203837510ae) (w 0x2114208874d110e 0x13941f885b90e96 0x60e3068c6c815f 0xe6426582c7175d)) (q (w 0x291c10788cd071e 0xc7c0ca88cc8497 0x92e10b824a854b 0xbcc189834106c1) (w 0xdd442283f11056 0x92c49742c7806a 0x119c3aa88950d2a 0xfc4422841106ea))) (q (q (w 0x16e43ab874b10ae 0x3b4306424b8f8a 0x821b0c03516da 0xd841c784cb0296) (w 0x11941f888450822 0x270c3c987b109be 0x16e43a58755112a 0x58401043619366)) (q (w 0x92c17c83608043 0x104401a8cbe86c3 0x13960b082de88ab 0x179c1cc84f917bd) (w 0x6bc10684e5055e 0x115400980190366 0xd43c982a304ca 0x211442b87b10822))))))) (q (q (q (q (q (q (w 0x270c1258361058e 0x10443ab86591366 0xfc42dc874b108a 0x101c057846706ea) (w 0x16e43a68887080a 0x18345b640af87e2 0x3c00a81b28497 0x327415c8cae858f)) (q (w 0x83c10b865f0c96 0x3c00a82c7035e 0x291c1b0c0c9006a 0x196405789c30f8a) (w 0x104401a88570eae 0xfc42dc874b108a 0x99448544559366 0x13963e687930be6))) (q (q (w 0x227a30bc6491939 0x1f5c239846b194e 0x3c00a81af006a 0x104412680af190e) (w 0x1d2c42b83f1108a 0x26cc2dc87570cb2 0xb1c10684e51386 0x115405789c3190e)) (q (w 0x16e43ab8659049a 0xd044588b1688ab 0x1d344438403008e 0xfc43a588450822) (w 0x104400b8c8489cb 0x1d2c44388450806 0xfc42dc89b30e9a 0x115412680af1386)))) (q (q (q (w 0x5cc149825e88ab 0x191e07681828c8b 0x97c0d982c311e5 0x1a5e009801904b6) (w 0x101c1ba86450c8e 0x221c3ab86190cb2 0x104401a88570e9a 0xfc42dc874b108a)) (q (w 0x197a323c7911366 0x95414981ad03ea 0x29cc15c82cb0bce 0x31c05f86050c16) (w 0x1a8c32384048d47 0x221c3ab86590d2a 0x211420880350e9a 0x291c3c889b307e2))) (q (q (w 0x191e2dc874b10ae 0x19141ba86970305 0x191c3ca4183880e 0xd82323c4551386) (w 0x2bc3d98a47006a 0x1d5c32c84551386 0x1d2c422841110ae 0xd864d983f10b72)) (q (w 0x1a5e0b981d104bd 0x197a35ec5cb13ed 0xd8a363c6971422 0x17941cc87918b92) (w 0x2fec65547b38bce 0x96c12f81b30b2e 0x1ecc15e865f02e6 0x6ca363c6bd0d8e))))) (q (q (q (q (w 0x196436347b583a6 0x215c41c87570c32 0x221c202840706ea 0xd430686050e9a) (w 0x16e43a588450822 0x1eca363c9b307e2 0xb0e10782c3073e 0x179c2e4839918bd)) (q (w 0x66c0d847c38bca 0x192c17e83410632 0xadc633865f0d3e 0xb0e52382c30f86) (w 0x22c64d980ed0d8d 0x1f9432586151939 0x7440f68b250cbe 0x1f842c982470516))) (q (q (w 0x97c0d981af0fbe 0xbe4009818304b6 0x1194458800302ee 0x186432c8405080e) (w 0xd43a688870eae 0x26cc1f888450822 0xe2dc874b10ae 0x179c59285610fc9)) (q (w 0x197c0f582bd0542 0x12340bc81730fc2 0x1b140ec829c83d7 0x23ca472c83909de) (w 0xa7432f8257057a 0x153c2c449358d02 0x1dfc3f283eb0bde 0x279410682190436)))) (q (q (q (w 0x1f922a7c1bf0aae 0x95c2be828b164a 0x11dc2c9837906e2 0x24d42a78b990bc2) (w 0x1af40f588e50fc2 0x186432c874d0802 0xd43a9873d0eae 0x26cc1f888450822)) (q (w 0x16e43a588570b9a 0x1f922a7c48d0d02 0xc6410d87d91976 0x7ac49a8c9d0366) (w 0x12342a784e50d7a 0x1d5c30c865911d2 0xfc44228411006a 0x1d2c42b85cd1366))) (q (q (w 0x291c35141eb8b72 0x196434a81eb09cb 0x1bcc30288570eae 0x2fc3018649167a) (w 0x1d2c4228411006a 0x31c4d983f10b72 0x2f1c64d41eb8006 0xfc417882ed09ba)) (q (w 0x13943ef454f817e 0x191c1b0800303d6 0x215c3ab86590d2a 0x1d2c4228411006a) (w 0xe4d983f10b72 0x11141f2852306a9 0xd8622a87b083d7 0x1f4a22ac9c30f25)))))) (q (q (q (q (q (w 0x66a272c7cf164a 0x71427286490c2a 0x91c14581d103da 0x97c0d981af0b26) (w 0x5dc17c801304b6 0x1d5c30c86591162 0x2114208803510ae 0x119420389b30e96)) (q (w 0x1d3444383f1080a 0x11144a345238b72 0xd8a2c4c16f0226 0x6bc18f84f91732) (w 0xbdc2c48047193a 0x1d2c42b87570cb2 0x1b122c4c4df0b72 0x1624201894f11d6))) (q (q (w 0x20e444383f102f2 0x16262f985b90e9a 0x191e154848d09c9 0xdbc1bb8b9d13fa) (w 0x31c2a782fd06be 0x1a0659e86a1017e 0x179a272c2a909c9 0x1af432f82bd0ac2)) (q (w 0x1a04201846509ca 0x1d34443817304a6 0x162430287530e7a 0x31c301864910ae) (w 0xd405c8b3d017e 0x16e43a588450822 0x1a8e4d980e107e2 0x23961a083191939)))) (q (q (q (w 0xbf4323835f1959 0x1964340859311ca 0x1a843a9873d0eae 0x180c32488570b12) (w 0x2e459e80bf018e 0x1d2c4228411006a 0x26cc07083f10b72 0x2e641bc84768c8f)) (q (w 0x6b40cd84f911fe 0x1af449a81bf0436 0x191c201846509ca 0x196407085890d46) (w 0x1d3444387570c32 0x17343a9873d10ae 0x1bcc30280b90582 0x31c3018649167a))) (q (q (w 0x1d2c4228411006a 0x2fc4d983f10b72 0xbc45b844778a46 0xc23b845489cb) (w 0x924363400386c2 0x18640bc82f904b6 0x221c1f884070eae 0x1f3223bc5b90e9a)) (q (w 0xb0c3f440038006 0x211420880350cb2 0x101420383751366 0x215c3a6888707e2) (w 0x1d5c30c82590e96 0xa4465942c38b72 0x92412c82c308d6 0x5dc0bc81730d8e))))) (q (q (q (q (w 0x211420887570c32 0xfc4202840706ea 0x1d2c42b874d110e 0x32dc3f442c38b72) (w 0x97c12482470306 0x186432c82c304b6 0x104401a88570eae 0xdd44d9874b108a)) (q (w 0x221c1f88405080e 0xa72161c5b90e9a 0x19fc64e84f9113e 0x1a5c32f86090c96) (w 0x6bc0d9824703da 0x5dc009825b04be 0x215c3ab86190cb2 0x1d2c4228411006a))) (q (q (w 0x221c1f884071366 0x22c4291c5b90e9a 0x1172161c2c30582 0x4f41cc86bb08d6) (w 0x170c4da889f1712 0x31c05f86050fae 0x104401a874d0586 0x215c4d983f1108a)) (q (w 0xc1b085b90e96 0xa943258c9c8007 0x132a152c1af0cbe 0x287c2f382c3826e) (w 0xd86416882b09f2 0xb0e3d9838f0585 0x3274324864f0cba 0xa9410d821906c2)))) (q (q (q (w 0x27a4508846d0d7a 0x5416381af0806 0x1964643800f002e 0x22543a688870eae) (w 0x104401a88570eaa 0xfc42d9874b108a 0xc4e180af1366 0x20b44158938802f)) (q (w 0x172c13e85e4815f 0x319c0fa85e68433 0xd04508829d0362 0x2f7c33788cd0d0e) (w 0x11bc236846716da 0x322c34142a58432 0x86415283990626 0x1b1c1248259015e))) (q (q (w 0x186432c817702e6 0x211420880350eae 0x11b423384071366 0xfc4202846f08ee) (w 0x1d2c42b874d110e 0x148c36340af8b66 0x2bc12d82490306 0x1d5c30c8659080a)) (q (w 0xd442b874d110e 0x16cc3a588450822 0x2db2057c9b307e2 0x1eca0c1c46d0586) (w 0x131c261813706de 0x2bc59e81830806 0x1d5444a874d110e 0x2114208803510ae)))))))) (q (q (q (q (q (q (q (w 0x26cc1f885b30e96 0x1afa001c003002e 0xc4c18c80178cde 0x60e0b188c0815f) (w 0x197a152c2a90f89 0x1aea161c21b0422 0x30ba163c47308d6 0xad432f43418522)) (q (w 0x7ac3ec43618562 0x1f7c3ca87e50fc2 0xd7e1af8c9283d7 0xc641b1864f0335) (w 0xdd4563419b8626 0x98223bc405080e 0xc6c26e452384ca 0xbc65144dd85da))) (q (q (w 0xa20ac0ef082a 0x17c43ef40038962 0x17bc3e945898bde 0x3c1a646478f9a) (w 0x68c001467f86e2 0x1a0611185828007 0x1e743dd80210fbd 0x1a0e2e789ec8043)) (q (w 0x2e1234bc0c511dd 0x14b459146a390da 0xac1a546c780fa 0x22c6062879290db) (w 0x28bc59b48c18f62 0x23ae041802491cb 0x1772273c4e70301 0x164c12b45dd852a)))) (q (q (q (w 0x1e0603b878091df 0x198249ac44516c9 0x1eea49cc28d0526 0x175a3ddc79d018a) (w 0x111436349c391de 0x279626d84ec8d8f 0x1efe3d180c50f7d 0x13ba4f6c0c50f3d)) (q (w 0x111408b49f78a72 0x12408249fd80fa 0x1d5444a892494b7 0x52c5b049258b76) (w 0x2e444a84c7156f 0xff42d989b70eaa 0x2ae625d85b1081e 0x57c26583c70efd))) (q (q (w 0x38455c4ac78296 0x55c64b4ab99366 0xd405480c70c0a 0x117258bc3f10822) (w 0xecc1a6445d8b8a 0x1dc2d687889657 0xb3410e83608f13 0x84c49c81530d12)) (q (w 0xd8600187aa843b 0x2e8c567838f06c5 0x3f406184cb1196 0x3a43c94b49893e) (w 0x13d435f4b659366 0x329413f86830e8a 0x170c42b85e10432 0x2be057874484ff))))) (q (q (q (q (w 0xb7a341c16108a9 0x4441518261036a 0x26d44d982af01c2 0xc13784b10d06) (w 0x35c521836108aa 0x6d63d887c508aa 0x1832137c2f317a1 0x178a22ac0bd0186)) (q (w 0xdc41a646838ac2 0x32433f87c28d7f 0xae42e4826f0806 0x215c3a68887025e) (w 0x104401a875512ae 0x2f144d980a9165a 0x16cc3a5884507e2 0x19fe0da84b101f6))) (q (q (w 0xf0c09788c70f11 0x52c00780151266 0x2d840648401022e 0x19fc25d89250896) (w 0x20e42d8840f07fa 0xd407088570e9a 0x3ec25889b30822 0xfc419e836104d2)) (q (w 0x6d42d9874b108a 0x170c23580ae822f 0xae43e140af87e2 0x2adc265444b93c2) (w 0xdd419f844b0976 0xff408b89b7080e 0x1d3444385b1081e 0x10443aa889510ae)))) (q (q (q (w 0x16cc3a5884507e2 0x6d425889b301c2 0x45e06b836104d2 0x9a43e689fd0f8d) (w 0x45c07083610897 0x1f3a33fc4b11366 0x61e167828b030e 0x163c0a384ed0132)) (q (w 0x4bc15c811d0796 0x2f7c31b86c91582 0x132c1c78b6d0cba 0x324200814b002a) (w 0x2494236846716c2 0xff4054867f0976 0x18ec34a85b1081e 0x22543a688390eae))) (q (q (w 0x38442b8a470eaa 0x21141f88411006a 0x12c44d985b30e96 0xd8413480fb036a) (w 0x3842254099822e 0x1a4c5fd82ce8193 0x136c2f385651016 0x15943498186825f)) (q (w 0x2b0415c85e7025e 0x52c265838f17be 0x32425d846716c2 0x2644db840706ea) (w 0x1a542d8840f07fa 0x1d3441c88870eae 0x215c5238755112a 0xfc4208803501c2)))))) (q (q (q (q (q (w 0x26cc2d9874b108a 0xd8413481b50962 0x2cbc3e34099822e 0x26606b80988193) (w 0x2640da89bd0f25 0x221c26d8a488133 0x172462f41179072 0x1ec2097c31f0c2a)) (q (w 0x75c12b40998132 0x178c5e782ca830f 0x9a646088ae836b 0xb3e2fd85ef0fd1) (w 0x2ba1b0ca0f0595 0x2be17884dd0492 0x97c0eb801909cd 0x15fa225c2950baa))) (q (q (w 0x181416344e78ac2 0x101c20180bf018e 0x58406487cc8cff 0x223c2a381eb0f26) (w 0x316414c80e90baa 0x9fc192844b0cc2 0x19bc05786410d4e 0x100423582c708de)) (q (w 0x170c635884901c2 0x19fc17581f70622 0xd442b889f0732 0xfc444388450822) (w 0x2fc0638936815f 0x26b42028b430432 0x227c01a81f7015e 0x212442288570822)))) (q (q (q (w 0x1d343a58619110e 0x26d42d989b30eae 0x26400183f10b86 0xd343c040af8962) (w 0x18c0b183710222 0x3ec15c821d0f66 0x1d2c42b87570d2a 0x27f42d9875512ae)) (q (w 0xe2c5df808c8193 0x1f141528af70262 0x444064807300ee 0x1afa046c16308ca) (w 0xae410e87b300c6 0x24d43e3808d111a 0x181430681630c3e 0x31c01a86030c16))) (q (q (w 0x101c20880b9017e 0x221c422885712ae 0x1d2c3aa80e10d2a 0x16cc4d987570e9a) (w 0x12c404c800307e2 0x18e05787d701f6 0x223c3e2816116c1 0x22542038b170172)) (q (w 0x1d540708887108a 0x16cc4d9874d0e96 0xff407d80630f9a 0xc2d883f1081e) (w 0xfc413484b10132 0x179a031c099049a 0x512046cc671016 0x317c337808d0526))))) (q (q (q (q (w 0x2342046c31f06ea 0x2360468bdf071e 0x18c19e85a5128d 0x32064c0af0fae) (w 0x4bc3e84145976a 0x104418883590a3e 0x16cc3a5884510ae 0x12ec22286c70fa6)) (q (w 0xbac05784b107e2 0x1f1c03e806306ea 0x291c046412f8192 0x23601a846706ea) (w 0x1f5c51f8af90fa5 0xe1428541eb8f8a 0x147c037819f071a 0xc443e387d117be))) (q (q (w 0x2db40f98c6e80df 0x1bc18f88d318e6 0x33400681eb0aea 0x1f140b08b6101aa) (w 0x104401a808d111a 0x211438c8857112a 0x26cc3a5875501c2 0x4bc3e684670b66)) (q (w 0xfc420783fd0192 0x12c404c80030b62 0x2d940318375015e 0x4f435b40638962) (w 0x153c13787b30b26 0x2fc20182ed178a 0x104401a8b3d10ae 0x1be1f88405108a)))) (q (q (q (w 0x1e1c302860b0439 0x10440af88e9006a 0x31c34a884516c2 0x1d2c07080b9017e) (w 0x26cc4db8ab90eae 0x16c420783fd0b66 0x15ca046c3f10132 0x58c49a40af87a2)) (q (w 0x234492888c8193 0x1bc3e380c90f9a 0x1d2c07080b9110e 0x16cc4d989b70e9a) (w 0x1a5c3c984b10006 0x1eac1f8809900c6 0x7540c040038006 0xdc41a3406384b2))) (q (q (w 0x236221888080df 0x2660b184470229 0x1042064c3f113ad 0x1b8c44a88331692) (w 0x3a4495412f87e2 0xbc402e83c4827b 0x8763de89e083d7 0x1f52134c85f1331)) (q (w 0x15b4284427f8006 0xe2e23f836a870b 0x27c21e2c3e106d5 0x1362225c4a102ae) (w 0x187e2f7854f87d6 0x1a4e1f886a312d1 0x248234bc15113e1 0x17d42e046a38ab2))))))) (q (q (q (q (q (q (w 0x260a35fc52b0d6f 0x2f9c3ae46c792f6 0x14262ab85088f13 0x1a3a3d9c88912d1) (w 0x168c13f468f893e 0x1f442ac8c128f7b 0x1f5c3e387cd0fa6 0x217e50784e68f87)) (q (w 0x4be4b9812f0ecd 0xdaa444c53f17dd 0x231e23f88af8916 0x1bfa368c6d10805) (w 0x100c36888e30b1e 0x128434b46ff8a72 0x1ef63de87b08d2f 0x3220ec58f0839))) (q (q (w 0x111c35f48d18166 0x1b4617886d09243 0xdaa492c4491101 0x2c9a499c47d0912) (w 0x2e1408786dd110e 0x43e26d82f107e2 0x139a1b0c2b706c1 0x13408144e7842a)) (q (w 0x2b3c1b1493581d6 0x33406a8144926f 0x111c13a809902c6 0x51409e8792828b) (w 0x1f5c13f80c907e2 0x147429787f2827b 0x266660787bc828b 0x2b324d9c6af1301)))) (q (q (q (w 0x211c41949b787e2 0x18145b68bcd176e 0x11b405f80c7167a 0xc641f8821c908f) (w 0x275e2cb8258843b 0x27f61a4802d09fd 0x1f5c4cc813d0f99 0x1f342fc87c4827b)) (q (w 0x23324ccc13d04fe 0x178435e82bd0abe 0x21243ba898513ce 0x1b74371847308d6) (w 0x31425888330ea2 0x11ac4664ab78b86 0x3a455b4ab988e6 0x1d861458760956f))) (q (q (w 0x152237fc2f10dfd 0x4f43e24a45948a 0xf044cb882a827b 0x2d742bb85d2932f) (w 0x1b8c42487750b86 0x129c41988730dba 0x1e02560c46f01c2 0x2e723c0c1111352)) (q (w 0x184c59c88770abe 0x1e045c7815501de 0x170c23783f11352 0x2e405f80c702c2) (w 0x2d742bb89728c27 0x130c23783f10b86 0x1b3c44388570df2 0x2b043e94877880a))))) (q (q (q (q (w 0x266413f813d0bee 0xf041e387809583 0x27c443980b90296 0x1e0623783f10ea2) (w 0x1bdc288885716bd 0x1bfc60a87c30f9e 0x11bc25d83f1067a 0x11bc1f888768a23)) (q (w 0x1e0428886130f87 0x17dc3de849f04e2 0x1e4c4cc827f027a 0x4f42fb87d31582) (w 0x21fa288c7d704fe 0x308c18c882b0b1e 0x1e0624f87c28c27 0x1f0e0ad83c70999))) (q (q (w 0x101444386f90c59 0x18b606283f108de 0x26643de85110fae 0xc4c26e867e8a23) (w 0x11ac44389290822 0x3b4077876f0ee2 0x24ac4f084b110b6 0x1a4c2e784e889bb)) (q (w 0x20e426d82f1021e 0x43e1f88b850dba 0x22aa2e7c3df09b1 0x2d742e984c30aae) (w 0x248233fc5c3093e 0x110c570469384ea 0xc3e1878ad690e7 0x249243bc51d0b81)))) (q (q (q (w 0x127c3a8487f84ea 0x147458487929157 0x249610486749243 0x24863e889210f99) (w 0x46405c80470e9d 0x1e4c223816f160a 0xc64178827107e2 0x1f34490810f01c2)) (q (w 0x1d3e0be88cc821f 0xc08787a51105 0x4f413885110f7a 0x11bc37f410f84fe) (w 0x19fe11f867e8f4b 0x220e0b0829f05d1 0x19fa490c5371749 0x221c37c88e30ece))) (q (q (w 0x11bc4b486cf10ae 0x4f428887d307e2 0x19fe1f8810f0f4a 0x155c270c46f09c1) (w 0x1fcc495c0450f4b 0x1e824b4c14510fe 0x5160a289691256 0x1382495c87f0f8d)) (q (w 0xd4c0de44e18ab2 0x8fc3d2858b0cea 0x1e5c440852f09be 0x9c433f810f1256) (w 0x6f613f8511027a 0x24ac0de84e10f45 0x1444087867f028a 0x71c492410f84fe)))))) (q (q (q (q (q (w 0x5160b487c105ce 0x14ac11f85c1089a 0x137c138840f07fa 0x1f4a0dec33d01f6) (w 0x4f428881bd156e 0x6f63de810f04fe 0x14ac11f81450fdd 0x2343e6414584e2)) (q (w 0x4f41388511028a 0x5160de84df04fe 0x20620dec1bd0f8d 0x5140de808d156e) (w 0x9fc09e82710a22 0x43c31687bd021e 0x167c3e7410f8f7a 0x43e087827f027b))) (q (q (w 0x5163e6808d0f8d 0x1f5a0dec56d1105 0x544096410f821e 0xe540fc8a7889bf) (w 0x18ec3ba81490bce 0x20cc1b886e50dc6 0x127c1f886db0896 0x7e615c815712f2)) (q (w 0x96412d82930301 0x101c6308404872b 0x2ea414981f88897 0xd34017834683f3) (w 0xae446944e1908e 0x3142588bca8a23 0x7560ea8c768c5b 0x17ac3e6467f84fa)))) (q (q (q (w 0x127c36dc10f04fe 0x1ef40fc86da8f4b 0x305420084e083f3 0x2b1c4d487d90782) (w 0x1bdc0fc87950fca 0x20cc37088450d66 0x43c13f85e90bda 0x1ef405c87a50db6)) (q (w 0x158410a88ba89c3 0xa4c146860b0cc2 0x17a43e98ba901de 0x2fc36d810f04fe) (w 0x1f1427087bd018e 0x1386087827f0bda 0x9fc2f681f90f89 0x240427341f9821e))) (q (q (w 0xee4306839f05f2 0x1cdc20384cb0f6e 0x11b456486cf0dee 0x2ecc4f58293051a) (w 0x2ea415c80ef01da 0x17343de83f102ae 0x1f4c3d286db021e 0x1384087827f0bd2)) (q (w 0x9fc2f687c503f2 0x1f143de862d021e 0x7e613f810f0bda 0x135a270c6930fa5) (w 0x156430944e7888e 0x9fc2ce810e8bdb 0x9fe2ce827e821f 0x1012309c5a50f9d))))) (q (q (q (q (w 0x130a36dc1791146 0xf0c4e447a58f66 0x170422487c68f67 0x1f3c29087d28f7b) (w 0x1f1c29287ce908f 0x228e06b87b09107 0x137e06280e909bd 0x238245dc15b16a5)) (q (w 0xf9c3be48d38b2e 0x25a613387b0924b 0x1b5430c871304d9 0x110c3e3426d8db2) (w 0x157c20e49998f9a 0x1af42f385e50ac2 0x106020850c883b 0x31ca4d4c6f90985))) (q (q (w 0x26724e4c71910ae 0xf943bd4ab781d2 0x11de12484768ef7 0x161a560c59d0fa9) (w 0x23ca0fdc20703f6 0x7fc1224ac7916e 0x105204fc0a5013e 0x4120ffc6530dba)) (q (w 0x111c58a42458096 0x2b3610a89389593 0x95a570c55b1819 0x3544c64af982e6) (w 0x2b1e563889a931b 0x2e5a582c04f0361 0x17bc2a84b15885a 0x21ce2fa88728aa3)))) (q (q (q (w 0x288a3bdc5ef0ef5 0xfdc2554a2383a6 0x2c5e2538aea8957 0x2eca3bdc77b15f9) (w 0xc6c0cd4afd87ee 0x2c9e39d8b868337 0x1a5a119c16b0465 0x1254439469781d2)) (q (w 0x11242e04b2f8296 0x2d8613a87929693 0x2d960ac805d020d 0x220e3e288831611) (w 0x96a5b8c1d90afd 0x2b1c1664b8782ee 0x21466388850958f 0x2e2e10f8215073d))) (q (q (w 0x15b45998bdb12ed 0xae456341cb8396 0x394318825a92ef 0x20f408046318492) (w 0x97c0bf86cc907b 0x235c5c94ac79962 0x2e4e2b6858a9667 0x2e725cac0611471)) (w 0x2b341684b978732 0x2e666338acd859a 0x160a5cec1771939 0x5d2c1d7039e)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(2,220453289377796),(11,3763586205431351590988),(14,846777897163235461),(15,8117540287059636330629),(16,564568365877355874538238672920),(17,8117454704923626340485),(29,999917878961578119),(30,127558852092039),(32,1044962120431755399),(34,1121527164670107745),(49,6247705145132758223095811149037572),(50,21762140573662811898560516),(54,65289410679057909309161607),(55,12101482989454908506180),(69,66498963782546636447826053),(70,9445854485755054194857),(76,9187491959788853706900),(79,4868293345967529398097962876371080),(87,8892407130296810021038),(89,7969822190145161552008),(100,680112269048848449),(103,65289927187903518518485139),(123,14362542231),(124,4058747620860099018790),(134,990910679572062229),(135,11342110805),(139,15385048483766427336781),(144,122060556427411),(145,8117549265121833009292),(150,28412966877236173258014740),(151,518611098849665753642605985491889563516953),(158,2039908),(162,9445854463212917620808),(193,9445818456959310438553),(195,11363685274753373192237),(198,1013428127551529110),(205,27204041017111690512547879),(208,1044962120431894662),(210,911232080909486138256526188585),(218,63478060952963170955203656505872597052),(222,633898146713330587018437460121),(226,216057927548972),(229,40047699464041621140919992578110488745),(234,4575080794195117850661),(237,130870204740245898366582796),(239,633901471333153050184327495884),(241,1121528813467541688),(245,309519165702374330993159118865),(252,141298586280021),(253,9445818463007429484711),(255,15348082927576656674823),(258,1603340847750209572),(265,175926222905361),(268,210013029638203),(270,4612149937023467724865),(281,58337533764408135539343493),(290,10330361346455935041543),(293,29319882602901317951209476),(308,13614260143428863828028),(310,12581165902558564524052),(311,27203967239142594794635270),(319,16979255381),(321,130870721258093759498174490),(323,1540282755446104086),(324,14056905428455328612372),(333,37783433282889047305846804),(335,12953559214),(336,16980091054),(338,16980090944),(339,4612194984565821653040),(342,16980353230),(351,4501514520122959978537),(353,1783487578738401321),(354,4612122915425703477313),(355,1783494178157273166),(359,1157557610485874752),(368,9445602261634254364733),(375,13134644785966536564809),(386,70126147119328882568274118),(391,348489191426497603892315798599155198771376),(408,1121523315305422983),(410,8302007728900203028615),(416,1387177408666705956),(431,1567320846489067599),(432,14094753691269427855407),(433,224306412503116),(446,574473094970082794893887996036),(448,77380587521266241387331744),(449,77379554463061318557016224),(450,1085495069048692902),(451,66498890031621131545608340),(453,123709890871500),(458,6247705145133200958469876819853316),(461,8377581055865370199753447348756550),(463,224854020571180),(464,128452427041132916653998094),(482,1013429776953229457),(491,123709689569425),(493,132505782591689),(497,8892253978219376681096),(509,14757823148216879308818),(522,103374078441400680801665031),(524,122608969900183),(526,945893788581395307923289653284),(529,118210788769887),(531,1040453574143418569),(549,841836706956646873289265365012),(554,1842018978516606982),(558,126035128804232467466305562),(571,56494218272293882079840806851290644484),(572,1071983720276877513),(576,14832804046),(583,972894631259349140),(584,13134536697924198768681),(585,10920801280799883444249),(594,1585320400517718048),(597,188022595969049),(618,9445746397715535364256),(622,309511307094237514745936052277),(623,3579091736499086336025),(624,1121520013616029808),(626,5192923292768438699446070352977961),(627,77380439947316950446899353),(632,19647332235236435579551764),(641,4612194985665198800944),(642,1540287703248609305),(644,127558852329583),(648,1720437186975481921),(657,7121289988698641997972),(665,9150634525732254580777),(679,77380144799410672119316625),(680,9335137996365679403184),(708,1157564208629153856),(717,1878068121400131634),(734,544961945942671368),(743,77380144799410672119685280),(748,1711436585126035516),(749,309521885785527021148983107625),(750,14020088505352482988085),(758,4169428083102863474761),(767,213856219611140),(768,2039932),(769,216055242866692),(770,218254266122244),(771,12101392913613734617113),(772,213858904293420),(773,222652312633348),(774,224851335888900),(775,1603340847750471748),(776,15384967400829044949012),(777,2072676),(778,1720442135448969310),(779,118485651254114999571906566),(780,3547445),(781,945823066384058867567972327468),(782,6247229764068414440926157362839558),(783,76473450434699700238286993),(785,3547409),(787,3350805),(790,391859901187923993),(792,26296092093637178211598355),(793,3547417),(794,3318043),(795,3350811),(796,13208332681418627137543),(797,3547423),(799,3219749),(800,3252517),(802,11363487112520941248532),(803,141304223629408),(805,3252519),(807,3350823),(808,4612100396326712680473),(810,544961945942654984),(811,4612194985664729186352),(812,3547433),(813,213861052039244),(814,216060075294796),(815,217707194990636),(816,222105241501740),(817,544968543817842708),(818,220458121805900),(822,3350833),(823,222657145061452),(824,3137845),(825,544979540276461636),(826,633901471333153050184327233708),(829,3449191),(830,1860048774350102601),(831,4575080795294830805029),(832,13577312604387119996969),(833,1720442135448633391),(835,3350845),(836,544971293066657824),(839,1720506457483124823),(840,309519165702428369790305640480),(841,1121528813467279513),(842,3547457),(843,436899747228958745),(845,3252549),(846,1585320401323090000),(847,3318085),(849,1612356294147891270),(851,3252551),(852,3318087),(856,3023177),(857,3481929),(858,1873541430350741512),(859,9187564043776003080376),(860,218259904036963),(861,217709342736460),(862,25636356155),(863,9187564039927108141225),(864,3318097),(865,3318109),(866,15385039458423552778281),(867,940942028867029695485570678852),(869,8892371098750474723463),(870,762589200042650530362150666244),(872,32644723813301223768604745),(873,141303956250688),(875,193520556802080),(877,250091696365813768841123405844),(879,1607853794636169276),(881,3514711),(883,762589200042650530363560067078),(884,4612194980714644938793),(885,3542193746401240399948),(888,544971293200973856),(890,66524816048160),(893,37783101282028116576272420),(894,34156139337732942207516704),(895,37783101282031965672456265),(896,111225787599526599590420497),(898,14647106647829904506884),(899,119998505593084561550655492),(900,77380144799411771899838671),(901,544997684567212080),(902,1013428677844263110),(903,15385071001765033975876),(904,3449189),(905,3481957),(908,3383655),(910,1657439569421631536),(911,3481959),(913,37480832969667857997201452),(914,1391671665264181284),(917,10330415389651463372805),(918,201766424133708),(920,15385147566807594008612),(925,3136320334185749331972),(926,3481969),(927,27808430103891370167140360),(929,3023129),(930,1860053722890649650),(931,455616642962588512646844817481),(932,15384967400829514850324),(935,250091091644622525645818544165),(936,3468402264857574031380),(940,4612100396326377136148),(941,31131979875570177766735876),(943,1715933587817988144),(944,7121271971551084273725),(949,77380144799408473029337248),(950,210013231210558),(957,5132046386948807711423298992128176),(960,4612194978517433884692),(964,1715940185089040446),(968,224308627095628),(978,250093207855174734044971270217),(980,33854018585804027250196524),(982,1080943079768596521),(983,1013430327178879174),(985,12101501001654058950673),(986,10920963408737201324040),(987,1837530776884428881),(989,8264952076524132671509),(990,9445854489602203787336),(991,8855247886883912065045),(992,9445746381770670342318),(993,12987016787981905371153),(1011,77380439978838845611835432),(1019,846777897162416149),(1029,4095641104608263618604),(1045,12618036868861838114889),(1046,12618036870511105556559),(1047,2892057),(1048,210015110283326),(1049,1540282755446382614),(1050,114860497212369227316109380),(1051,210013029818430),(1052,3416421),(1053,34156213174253781957345348),(1054,28412966809682178847457300),(1055,28412966809682178847457288),(1056,3800466176181677662233),(1057,11363577188362718978073),(1058,3383639),(1059,136904834941028),(1060,3416445),(1061,37783433305411993916112928),(1062,37783433354953239219109920),(1063,37783433323428041827393568),(1064,115465624150921100168511526),(1065,117107988676740),(1066,12544348973408069525524),(1067,3383679),(1068,3137917),(1069,563000536795193404),(1070,972883634532065416),(1071,14094969864054763257903),(1072,37783433377478385121067088),(1073,194071185047614),(1074,1612349146651205702),(1075,3137657),(1076,13577312605488041033805),(1077,4464621025928227135520),(1078,12101424440460527722503),(1079,1715907196182986784),(1080,33854018585810625662386222),(1081,9187564039927510933664),(1082,194072191680574),(1083,9445854489054595711145),(1084,4501428928088392564768),(1085,1445688469291827220),(1086,977365238222078024),(1087,1153058407294771353),(1088,9445854480807251869865),(1089,9187491942742866067520),(1090,13134536690778379984932),(1091,3416405),(1092,37783101318059662709833774),(1093,106115288473640),(1094,101715093749800),(1095,101709120864280),(1096,10920927384338228887560),(1097,1044962121573015718),(1098,3514721),(1099,29319919527907518755242016),(1100,1445708813008764960),(1101,19647332235247982129446932),(1102,1040450275608436886),(1103,210015110414430),(1104,3449173),(1105,10268876852),(1106,210014103650387),(1107,1603336997244919844),(1108,1711436584052031539),(1109,3579082729299831341076),(1110,3407993),(1111,123709890969806),(1112,83568588398613),(1113,210015110414398),(1114,119307279958088),(1115,3137857),(1116,544971293200875552),(1117,10330613552982870097937),(1118,9445854494551952662712),(1119,8117540287063462060180),(1120,98966247743509),(1121,1724940787072729168),(1122,3023207),(1123,15101305038),(1124,9445872508951536042172),(1125,1585320401255964704),(1126,3320765255823988736044),(1127,1261096416483418132),(1128,65288783381669162695835780),(1129,30528513261094473547677716),(1130,101715093651496),(1131,3416373),(1132,9445872508950931939516),(1133,139104395829441),(1134,25692699239112873404039188),(1135,9445746394416664912032),(1136,30528992889958886600376340),(1137,3514709),(1138,108209708004949294739423255),(1139,72846340790327503502999688),(1140,88520954478656),(1141,7231862348606625349765),(1142,12953329680),(1143,1387176309222187044),(1144,210013029883966),(1145,210013029646387),(1146,10268876934),(1147,4501442454832206561312),(1148,1531270607113969684),(1149,4612194981816908169281),(1150,12819341479),(1151,1657386792527913008),(1152,37480722248671019093557292),(1153,131407076188334),(1154,1387176308752285716),(1155,1531274456948449300),(1156,72845197092194933510815880),(1157,9445872482560236716185),(1158,563017031751532604),(1159,959350843269759108),(1160,117108257235078),(1161,208915598639164),(1162,3568467720956407339791542307979041972538581052),(1163,208915598770236),(1164,136901613223960),(1165,4612100385331395133472),(1166,7969822190145161461893),(1167,1540284404713799750),(1168,9445818460804647592017),(1169,1387154318989631508),(1170,123709085523984),(1171,1715924790516834369),(1172,3449175),(1173,1153058405147156552),(1174,36876406926329292692013126),(1175,175928370536496),(1176,3449161),(1177,139103322218702),(1178,10330568534578782437383),(1179,27204041026120535947534340),(1180,1819489987679658030),(1181,14021128846212858257453),(1182,2793801),(1183,66526963695648),(1184,1724931989905834064),(1185,77380587521266241387438240),(1186,10920927384338698674214),(1187,125357748035653),(1188,9445746396066469306528),(1189,208915598770268),(1190,1531278304836354068),(1191,13134568224770857803817),(1192,29319919527907518889558048),(1193,131956697178221),(1194,14020088513050473668653),(1195,3514697),(1196,279803768023161519357078847496),(1197,1531274456545517588),(1198,2039892),(1199,12101424440460527869977),(1200,12987016787982039588881),(1201,127008023044168),(1202,4612122919274463871008),(1203,14020088513049064480837),(1204,136902151184436),(1205,2039860),(1206,3121493),(1207,11400650838089163833364),(1208,13909259409475521249300),(1209,37783433354950489835978772),(1210,7969898764533436194949),(1211,3468280652822080651284),(1212,436899197338763296),(1213,1603349094557589572),(1214,37782916774043986845630496),(1215,15385147558010427047996),(1216,12101519022650443767878),(1217,14020088513050473963612),(1218,14020088513050473570349),(1219,11363577184513824161817),(1220,14130498728526183006240),(1221,900799097895395409),(1222,8117414157133347430533),(1223,193520556703769),(1224,1841985993033531396),(1225,12544222866021097775172),(1226,14508622639543973983731720),(1227,279805582297442758076450619465),(1228,136903761068104),(1229,15975263202941212065817),(1230,27808430166941764950343700),(1231,29319919505397767626555414),(1232,175926223011872),(1233,89464237222577360865640473),(1234,4868332964281059952614886513688712),(1235,9187564043226247266488),(1236,1873550777609060432),(1237,11806208974137992675345),(1238,68727597662268),(1239,3088727),(1240,4464575988282216226838),(1241,15348145979623324852294),(1242,68727597678654),(1243,31133566520768538924982345),(1244,1080990368634101844),(1245,105011750051927),(1246,66526292484121),(1247,4612194981816438489136),(1248,4612194984565083340848),(1249,114859316620739711664037924),(1250,12101573059248096747537),(1251,8302021240249378193558),(1252,1860048775423967270),(1253,9445602261633180622909),(1254,1612349146651205670),(1255,70126220906302428157116551),(1256,15090697706921468829704),(1257,72846082459336082153635976),(1258,1612345298226036774),(1259,1387163115082653716),(1260,8855121781692070961176),(1261,8855391997672062066729),(1262,72846304040972138493558920),(1263,1261054627055607827),(1264,210015110225985),(1265,66524815949856),(1266,1603338098971279396),(1267,210015110225982),(1268,1531277205727518788),(1269,29319919527918514005606420),(1270,8412399899736201928725),(1271,4575211414528975290444),(1272,29319919527919614859411478),(1273,99135643833552435346219033),(1274,12987016787981905797152),(1275,13134644792563807584292),(1276,25636380731),(1277,14647975849153043628057),(1278,886464203846011348504621383687),(1279,12987070831176964505632),(1280,1711436585461653564),(1281,126035128889805808591347748),(1282,122060287959111),(1283,1711436584052031547),(1284,12147499033),(1285,229256563884124),(1286,1711436585461653596),(1287,210014908588079),(1288,210013029539887),(1289,193520556802073),(1290,235851754471449),(1291,66526963793945),(1292,167679415926828),(1293,33852284393686771224117264),(1294,33853465129440271045066768),(1295,33853243727977340482420752),(1296,1040453574210543817),(1297,37480832969660160073408558),(1298,178671847522308),(1299,25390246441303524050518020),(1300,25390246441303524251942918),(1301,1878069770868924493),(1302,1711436584052072507),(1303,1612345298024325127),(1304,563003285909766176),(1305,4612231016111485501508),(1306,841829755485587614731245502468),(1307,108211847827261846859669536),(1308,544953148775759880),(1309,544953148775776264),(1310,1603340847884836932),(1311,141295566585920),(1312,1603336998922854436),(1313,1482876),(1314,33853944789819433645621292),(1315,210013029670971),(1316,107606942186589563183054925),(1317,544953148775776276),(1318,1071984270166909129),(1319,1612345298225651719),(1320,14094897793815267631136),(1321,10920927381589449711621),(1322,1441220604597854240),(1323,1022576255403432186992226877477),(1324,114861087508179586625601596),(1325,10330320810210796642311),(1326,106114751266832),(1327,544971292261343264),(1328,68727597703230),(1329,14508622630536774728974344),(1330,544975691784421384),(1331,10330604557878713065492),(1332,14610325770565971460142),(1333,210014103388219),(1334,7140101456226975225653219201122329),(1335,33853944789827131569438764),(1336,693272113813509267138646638617),(1337,1819489987478298665),(1338,1724914395572043808),(1339,13208332681418425835527),(1340,945814603091556729632995000364),(1341,1531274456948449348),(1342,15034212557),(1343,70126220906306276918108296),(1344,72846304000439192561197192),(1345,8191327264454254715026),(1346,222657614962764),(1347,217709812637772),(1348,10330604557878713065480),(1349,12987070831177568526368),(1350,138544975421525),(1351,126035128889805808591347780),(1352,981902929958609095),(1353,13134568224772871299149),(1354,70125667463443971732283528),(1355,8560262142083443769477),(1356,574473094970082798742581878982),(1357,29319919527918515347783700),(1358,65289669010057028514799751),(1359,4501501003276764282912),(1360,12027664488512367419431),(1361,13466573575556983988228),(1362,1612345298024800335),(1363,12544240884268098854917),(1364,563016480049487932),(1365,14020088513050138124341),(1366,1013431426489106636),(1367,544988887400448032),(1368,9187564034978299257016),(1369,77379554490087314904653984),(1370,905307647540011140),(1371,27808503967456346931142676),(1372,37782363340203724858834988),(1373,1914160141344555088),(1374,7969822190145161535621),(1375,8486475169636828758163),(1376,2072696),(1377,7969822190145161560199),(1378,309514329740872988338164072470),(1379,762601591975086493424551100422),(1380,9445854485756329459865),(1381,84122639941766),(1382,122113314206227216940310560),(1383,1842020078028251140),(1384,6936816844380297962602180143947780),(1385,161084493905996),(1386,4501514520123564343376),(1387,77380144848956865694474416),(1388,12544240884268099248148),(1389,1603340847884836900),(1390,4612122917624860639254),(1391,68727597809726),(1392,34156250045217882449068076),(1393,4612194980714980483113),(1394,75263934305763913476087968),(1395,7969822195093433688197),(1396,9445746397716005191833),(1397,1585329197751713809),(1398,77380144799411771899830473),(1399,990910679573143685),(1400,8302034753247350751377),(1401,66524815949841),(1402,66524815892497),(1403,139104060448961),(1404,11363464594523139973161),(1405,7969862735735947427976),(1406,3579078225700204052500),(1407,77379554490087314904318097),(1408,2924853),(1409,118761685901462),(1410,10920801280799883444231),(1411,11806208975237504303121),(1412,1121523865665151129),(1413,175926222913561),(1414,122060287959175),(1415,1121523315238314152),(1416,563016481458937918),(1417,175926223011865),(1418,1040455223679312073),(1419,193521630584849),(1420,1139534415481462938),(1421,65289669010057028514816133),(1422,77379554490087314971697305),(1423,4058720597062372016160),(1424,7674768869354546274440),(1425,72846340934460285912645768),(1426,9335137994716412084412),(1427,56494725369673081465992047972109565956),(1428,123160269398222),(1429,1477295581642129416),(1430,68727597621313),(1431,9187564039926100779041),(1432,96718677692073663508422681),(1433,15385071001762416369684),(1434,4612172460519766794272),(1435,108209708004949294739423238),(1436,4612181467719021535264),(1437,1139543212715376833),(1438,1842018980395655174),(1439,15385147560759206117436),(1440,123709689569481),(1441,14020088513049064284205),(1442,1585320401457192977),(1443,15385147558008279416877),(1444,9445854489603344892057),(1445,107599010140683813456879657),(1446,72846082459332233862955144),(1447,14094852763866106617878),(1448,7121298999747529801873),(1449,10330361346455935025169),(1450,12101555048698482335814),(1451,27204004159657838140555282),(1452,1720497661390233703),(1453,77379554359468630516039833),(1454,1720443784515035223),(1455,1720506457684451415),(1456,136901614182424),(1457,12987016787981436035104),(1458,10330505479785952739345),(1459,9445746396616225054880),(1460,1040449724912705683),(1461,77380144848956866029813934),(1462,1837521980522930254),(1463,13134545706772720951337),(1464,13577312605485356417069),(1465,11363649242107861958661),(1466,10920936384940078211079),(1467,77379554481080115246923921),(1468,12618036865012607426579),(1469,30528992813381748808515604),(1470,13208364209366475923529),(1471,1324083581899038729),(1472,9445746396616225063105),(1473,1085491219550249153),(1474,12618036865013211799574),(1475,11363433067675876753413),(1476,15385147574503101579341),(1477,1842034374364053553),(1478,68009936535594184767340680),(1479,1080973868241920017),(1480,1657386790648406055),(1481,77380144830941916288123055),(1482,4464440851152645595156),(1483,33551454954395203388096516),(1484,122113314206227216336257056),(1485,1720563081526566937),(1486,732949363068061302342146899973),(1487,3505273228957730586668),(1488,1715907196317302832),(1489,1585320401457225760),(1490,1657386790648389669),(1491,240187571441019956135555612716),(1492,53330676514869),(1493,37480131907821365780660300),(1494,2140029502325107515398),(1496,13577312605487772540976),(1498,65288783422205408773849223),(1500,9445602264933595480209),(1501,11363649242107862130708),(1502,77379554481079565961142425),(1504,67103352950413652806238343),(1505,1697924137312157775),(1506,1540278906820091977),(1508,3468379745756368805908),(1510,1783478785128718412),(1513,12987070831177568526401),(1514,990909029500002437),(1515,188022327492633),(1516,563016480385065022),(1517,963883583378350217),(1518,10920927384338698674184),(1519,30830929165428868883472390),(1520,7969822190145161576595),(1521,1261048029516038161),(1522,1720443784716410942),(1523,1860055373164896318),(1524,4612194981816908103728),(1525,945823973447362953716993310764),(1526,10330559516384411435016),(1528,68009936535594184767242373),(1529,12101528030949210136644),(1530,13577366650333441073200),(1531,66524815949849),(1532,9187491977934352736390),(1533,1603336999258267693),(1534,1842007985816510510),(1535,31131795439656287464644612),(1536,4612122914324849532953),(1537,3579096234046903074820),(1538,107598198429891477224464425),(1539,1711436585126027349),(1540,3468379737512246190088),(1541,10920801280799883427865),(1543,68725986828341),(1544,309518561313305554164793163820),(1547,13577312604386918735920),(1548,210014103650369),(1549,12618036868861838041139),(1550,7969952812678377578646),(1551,34156176249234388490338350),(1552,309521886043794948981476966473),(1553,4501514517374181236809),(1554,11363649245956354228265),(1555,37783101291024319976538160),(1556,12544240880419607224340),(1557,222852783928994738480156295172),(1558,945823066051981443245023903788),(1560,1720442134777831503),(1561,126034243319974085320417305),(1562,1441220604597805081),(1563,563016478237302809),(1564,63145550647117941295935112918241165316),(1565,12544348975607361216585),(1566,1540287703517159497),(1568,10920927390935567114248),(1569,210014103412795),(1570,14020088513050138288205),(1571,1657386791655301168),(1572,68010268698602296885641361),(1573,10920756244804012417032),(1574,1711436585126060123),(1575,1711436585125765173),(1576,7707625167041774001019491640000556),(1577,1783487582295244844),(1578,1153060608667254845),(1579,27203708975711765798461486),(1580,1720443784716410974),(1581,11806425149670295044141),(1582,123324010913297663592710189),(1583,4575224926977527496780),(1584,4575224926977527496773),(1585,12986944723789992796192),(1586,13909408048608216727629),(1587,222105711403052),(1588,115465624150921100168577086),(1592,1612356293946564646),(1594,33551012273072582468943916),(1595,4575080794195117850668),(1596,1612345298024652847),(1597,13577312588992682000429),(1598,107606942186586264648097828),(1599,14647097629632178044934),(1600,10330568516986596392967),(1601,2398360480549229871108),(1604,1012738319093439253095324467204),(1606,15237452008780970213426),(1608,14094852772111974023247),(1610,210015110160455),(1612,14020088513049668362285),(1615,10920688686960572833809),(1616,105011750051950),(1617,10920792269752002215943),(1618,1711436585125773371),(1624,11363649248705133256724),(1630,72846304040972138493558980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691860,get4 s2691860 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691860 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9fc5d7c5a70f91 0x7f60fe81cc9767 0x7325dbc21f18cd 0x24e45634bbf83c2) (w 0xb345db82d2978f 0x97c0be86cc976f 0x2dcc17a88a69797 0x54443548a782fe)) (q (w 0x2edc0df8938979f 0x91c12c41bf9732 0x2ede1f3835c9733 0xa4c12f81cf05a5) (w 0x1c1c1cc8a6897a3 0x20fa534c417169e 0x185a18dc04d0636 0x3fc1a646178c06))) (q (q (w 0x2fbe34c82fe81ff 0xc6a122c0eb0489 0x7dc41b431b81d6 0x215c5348b4f0826) (w 0xacc5394a69908a 0xdaa539c2d3059a 0xfdc2094b4f8242 0x18940654c0d8952)) (q (w 0x150c62946258bfe 0xb0c1de85830b02 0x3bc38342c38d76 0x2a431245438c0a) (w 0x304e1ef836a8c4b 0x436362810d04bd 0x28a260ac27f0f91 0x1042617c25f0492)))) (q (q (q (w 0x7b450d4c3f8b2a 0x31ae21f888098a7 0x97a636c2eb129d 0x21142824b019602) (w 0xf3e1e784ce8a0b 0xbea604c4b11811 0x83c16842fb86ee 0x31be2d487b085a3)) (q (w 0x692168c2b705a1 0x1d2c38c874d1072 0x17b20d2c7530e7a 0x150a2f6cc230b22) (w 0x1b12076c70701da 0x150e0bc8c25185e 0x1caa383c055159d 0x7dc2b4472b80aa))) (q (q (w 0xd45ef4c238bc2 0x1f4a5efc4110826 0x3642064c2f8782 0xf4c1b54c738882) (w 0x2ad41ab43d387ba 0x2ad615e85e687bb 0xd2c1a3801305fd 0x321434d8bcc990b)) (q (w 0x30405d860c990f 0x13d627a859a9917 0x26c2647c3190c0d 0x3122649c7c70962) (w 0x14143a54c4982ce 0x89464f45058b72 0x325e15b82ca844b 0x107264dc49f0bd9))))) (q (q (q (q (w 0xbc4547441d91e2 0x2dec2cc88e091e3 0x141a470c17905e2 0x1a54589456b8ad6) (w 0x2aac14a8a8f8ed2 0x2b960b48ae4993b 0x314533c13b14cd 0x219e433889e993f)) (q (w 0x402491c9230809 0x146c2834ca7818a 0x2a941c88c3e9953 0x7940928024954b) (w 0xd3c1a8800d03d2 0x169420d8b0d0aa6 0x2d605a81270bbe 0x49640782270e15))) (q (q (w 0x49405ac0b5083d 0x118c09385df0a6e 0xf9413f83b306ce 0x49623e84d3099e) (w 0x1f720f2c47d15d1 0x9fc23e84d302d2 0x7a405a8b1883d3 0xf942698367024a)) (q (w 0x1d4a05ac47d099e 0x49c2d985df1576 0x1e2c2ac83b309a6 0x133c1f283e70f1a) (w 0x2d43c28b19162a 0x9fc23e84cf07ce 0x496586833a816b 0x1ee402e80c51471)))) (q (q (q (w 0x49e3c2879b0fda 0x11f40908a83083d 0x48413f81268243 0x2d4269814b0b52) (w 0x11f426783eb03ca 0x49c0b383ee824f 0x133c1b38369016a 0x204205ac47d09a6)) (q (w 0x2d413f81210b3a 0x2ebc23e84d302c6 0xd8c0718990816b 0x53c0a6877e8243) (w 0x79629b8af6824f 0x6ca0f4c3290835 0x5e4030889103da 0xd4625b83ce869f))) (q (q (w 0x178a1e7c2f11479 0x1c945dd43e798e2 0x12dc21681e887df 0x118e54b800c83d3) (w 0x2aca23ec2bd0d05 0x250a2a9c42d096e 0x12341a845df82d2 0xaa41c0836a86a3)) (q (w 0x10c426984b516ce 0x1c2e24685f302de 0x2d2392c4b715fd 0xd441b540b5896a) (w 0x177c2f9842d016a 0x6321a8c42d0be6 0x179a2efc553119e 0x28d23bfc4a30abe)))))) (q (q (q (q (q (w 0x2a9c08081070056 0x1e6e14c8af88f0b 0x414016802f09fd 0x19c42f147b9949e) (w 0x204660a87ca8fbb 0x22461cf87290a99 0x269a434c3bf10d1 0x88c61348cf888e)) (q (w 0x5a414f82e29287 0x26460ac89aa85c7 0x1ff24d3c42f0d7d 0x239a4d5c27f0b4e) (w 0x165461448e78a56 0x14a45a44a3591c2 0x1be1ba806e9507 0x245a54bc3790dd5))) (q (q (w 0x2a9e2d9874d1092 0x31fa559c3971199 0xfd42024abb817e 0x281257cc0bf15d3) (w 0x4ec5574a05892a 0x17dc5414aaf8986 0x2f9c3454a8384e6 0x11bc47889a895ff)) (q (w 0x286650c82289633 0x28d258cc3c11631 0x14fc41a4a35818a 0x2a8427d483585da) (w 0x282c3a64aa189fa 0x8145b94a0b8b76 0x8160bf88d71072 0x2362fc82710119)))) (q (q (q (w 0x15642e182690afd 0x11ec26942698a72 0x564169447b896a 0x5645a94b49844e) (w 0x2d9e016810296a7 0x175a5f3c42f0835 0x11cc41a4c1588d6 0x2f4061860a906b)) (q (w 0x141c1038570817b 0x1a9c5504c278a1a 0x1845f64c3f8d76 0x2f3e2538bce98ff) (w 0x23c61e088f11365 0x30a4277825514b1 0xbc444388391092 0x198c2c9890c9367))) (q (q (w 0x32b625b8b0c9957 0x2fca586c4b51619 0x2fce1f88403127a 0x311e623855f113d) (w 0x174c2c8858f0da1 0x32be05d86028da3 0x32ce28d832b1531 0x9742c985990535)) (q (w 0x22a4612429b92de 0x270a454c8d71092 0x100a4b7c8d71092 0x270e4438839110a) (w 0xeec65ac4710999 0x32e6199856a996f 0x59405283a90139 0x12741da899e813b))))) (q (q (q (q (w 0x141c1d8841a82cb 0x10602081a08a0f 0x2dea386c3330e19 0x12142e7499f89b6) (w 0x7640e986888b9f 0x32ee1b782fe96f7 0x107a4cfc179133d 0x17d42674cbf896a)) (q (w 0xcb465e4cc187aa 0x7440e7825e997b 0x2c1e0a98b069987 0x32ca182c5250609) (w 0x32a46138365074e 0xdfe1bf836a8a4b 0x9a613489cb17d1 0xa2c15787890ba9))) (q (q (w 0x9a410682e905ce 0xe2a134c5c30a72 0x22a1c5c3df07aa 0xf3a045c3670916) (w 0x246a3c4c7630e22 0x1654610491b8572 0x260c3b1871109d2 0x2fa62af8ab89397)) (q (w 0x32a607980f10019 0x732662c0430019 0x172430a4cc78412 0x1a9c32e8a871993) (w 0x28dc61f46a78d4a 0xf546094a8796c6 0x5ec0618a62987f 0x136425a83d682f7)))) (q (q (q (w 0x1c944574ccb89a6 0x1c960b38ccb08fe 0x1a0261fc4b5187d 0x9c443b46818d62) (w 0x21de0b482688d63 0x16342c581e7198d 0x11d42e941e7850a 0x1bbc15e82bb1112)) (q (w 0x12cc25685c30cca 0x161411a85728ccb 0x23fc0e78ada8ae7 0x15c1a646ef8a7a) (w 0x333628a8044998f 0x333e23783f11535 0x2202668c29f05c9 0x15cc2c64cd38866))) (q (q (w 0x1a9e3538aa08ae7 0x1b4266ac71910ae 0xfc434b46d18f12 0x110c28d85c08d2f) (w 0x2b7c09f889e8f13 0x26264c48830827f 0x181266bc4a710d5 0xc3266cc057009a)) (q (w 0x21d4264430d8b56 0x13260ab84a70572 0x31a243ac69b1909 0x31a62ac871910ae) (w 0x13ea60cc4a71831 0x32162ca841b0622 0xcb428982070a19 0x2a1a103c56f0ae2))))))) (q (q (q (q (q (q (w 0x25ec2f2450d9196 0x15c61218bb88adf 0x32e24bdc2ed1325 0x308c2f249938a1e) (w 0x17841cc8346950f 0xc9a5dcc4a3076a 0x308e1a3834d005e 0x32e625183b50985)) (q (w 0x2ae22c80ab16ad 0x108222cc2af1369 0x11bc34b4337866e 0x7e06e801e8d2f) (w 0x233206ec45b0239 0x90c052445b8936 0x23142be424382d6 0x37e06f88528937))) (q (q (w 0x2962462c3b50949 0x22a52cc8391092 0x22e0b1800901aa 0xbc429c860f1851) (w 0x32ba66dc839110e 0xe3c5524caf8182 0xa140ee81fc871f 0x15fc0c8850883bb)) (q (w 0x165447241918362 0x1c6442284170822 0x38c0738c8283fb 0x38c07386048a13) (w 0x29960308a64954b 0x3282641c14f1471 0x11ac22e4ca18aae 0x1144438445d87e6)))) (q (q (q (w 0x178c0f88579073a 0x1d5c34a82cb0bca 0x2aac1bc874b10ae 0x212414a89130b86) (w 0xde439645798e9a 0x170c4d685d5036a 0x1a542e185d708a2 0x215c3a688490eae)) (q (w 0x26d41ce85b50e96 0x11a45d341b595be 0x1cb65d184c70996 0xa5c16581d30ba9) (w 0x152417a83468597 0xbd6337867d0726 0x1bc4a5837316a9 0x1d544ab874d1092))) (q (q (w 0x21b43024b558b66 0xfe446682f50726 0x227c20b841107ee 0xe7c32f8b9f0e52) (w 0xbd642b88450cc2 0x21b641881f7113d 0x26320e4c1c90465 0x9c4473423382be)) (q (w 0x143e287856a91cf 0x32f2182c43f0609 0xccc283456b885a 0x7760ee81e68a0f) (w 0x32ca0f3c0f30019 0xc4c0b2498d86ca 0x270e17889c282cb 0x18c20e5c1c70395))))) (q (q (q (q (w 0xdc45d546318176 0x5ee02a817a86e3 0xd6a2a1c8d70a85 0x166a222c07d088a) (w 0x12a45434017802e 0x12a63c8873506c6 0x264c58a830306d5 0x11442eb43038ad6)) (q (w 0x22dc58944518b8a 0x17d42a7456b93c2 0x3f449484128a9f 0x156430a8a9f0ee2) (w 0xeec6314413893e 0x24005807e8f23 0x15dc1c987a88017 0x227c261880b03ee))) (q (q (w 0x144c449407f936a 0x21e615c88789127 0xe461c98391113d 0xd8a4c9c2950d11) (w 0x7dc2804ba78d0e 0x32ec1a441f383e6 0x49420d4bab8696 0x318e1f88c28824b)) (q (w 0x238436c85971335 0x266e0628179146a 0x2c8a512ca251755 0x234c46e43838706) (w 0xce619c81a091a7 0x9ba46ec0c51791 0x102c20283f307ea 0x3cc21a806c946b)))) (q (q (q (w 0x19743b38c0680db 0xc9c61486a511c6 0xedc01984f90e76 0x40c5298607077a) (w 0x1ce42c184930afe 0x88c31586530d5e 0x1841788cdb0a72 0x11ac2398a1c8927)) (q (w 0x40438381069793 0xa5c2a3897c8e0f 0x1edc65a497d842e 0x32ce4c182fc9853) (w 0x245a65ac0d90235 0x212441c854717f6 0x32f624f886c9977 0xf1e1e381550999))) (q (q (w 0x227a266cae116f9 0x2e2442b8c99173e 0x1cdc15b82b31092 0x170c5fa85030e72) (w 0x2e84652450387e2 0x265239bc28f0566 0x2cc66241938326 0x13f24cac11912ea)) (q (w 0x30822aec55d032a 0x27ea570c54508e6 0x25b45064b7d829a 0x55c25388f692db) (w 0x281447848f78572 0xb445384a059632 0x85c4378c9894e3 0xfc4201486f852e)))))) (q (q (q (q (q (w 0x15246034ba188de 0x105a652c72906c6 0x326430d4cc581d2 0x1aec66c89d099bb) (w 0x1e4446289df06c6 0x26bc5c249d19196 0xdcc2e949af8b66 0x27421b9c4710986)) (q (w 0xe7c65249d182a2 0x4c00c8654994b 0x1740a68a3a99bf 0x16040e98a1899c3) (w 0x1cec2034a198afa 0x132c0e88c748e77 0x28443b686bd1746 0x215c44a89a11832))) (q (q (w 0x1d5c3a587550d2a 0x1db615c81571172 0xdaa4b3c37512cd 0x2e524d0cb0d195a) (w 0x109423d4c1982a2 0x23343418a6e88f7 0x31d641885e3073a 0x25cc44385771351)) (q (w 0x18522bbc46f080a 0x3cc19b46a38d46 0x26a66488bde866f 0x2a0e3e38a830fa5) (w 0x1f225efc2a30f61 0x1f5c3e687cb0d2e 0x10cc21f87930b52 0x99c3e38ab10886)))) (q (q (q (w 0x16a654187b10fa6 0x146c198832d0341 0x334a198c443011a 0x11bc202469784e2) (w 0x221c37c8a12995b 0x239c1018bbe99a7 0xa140ee83531212 0x8fc44082e705d2)) (q (w 0x77629485f704e2 0x1f2c25384df0f91 0x2ac421985f7117a 0xfa45af858a8407) (w 0x1eac45d877d14ba 0x1b64367863310ae 0x17dc3e580c510aa 0x1f5a142c1dd0a52))) (q (q (w 0x16843e482851022 0x174a142c5a90fa6 0x82405743538512 0x2be16b85870b1a) (w 0x29740ad805b14c5 0x14dc05782e5041a 0x170c3ac828b06a6 0x1f5c062817908de)) (q (w 0x32b2057c7c90f9e 0x238c06289870b32 0x1c543e487d70c32 0x8260bc8adb0e2e) (w 0x167c2d0859d015d 0x80c29485f7161e 0x77414287ab03ba 0x1e4c3e387d30b52))))) (q (q (q (q (w 0x9540d540af9506 0xdac1c485728357 0x14a42fb85530662 0x776439845f07ca) (w 0x1f24246830503bd 0x162c52e814d11ba 0x237c1b583b10756 0x125422f81dd0f96)) (q (w 0x26641f2887309b2 0x1e4c29485f70f9a 0x16a43e980af1506 0x7760628750815f) (w 0x27aa057c0af0f8d 0xfc455b4203894e 0x52c142c0c508de 0x12c409642d78f92))) (q (q (w 0x4b6074814b018a 0xb5c09681690ff9 0x16743eb87cb015e 0x22ec41789fe825b) (w 0x16341d983e90efa 0x5a43e682090a6e 0x1f243eb87d1018a 0x14a42fb814b0f9e)) (q (w 0x2c3c2198ab105b6 0x2bc3e3859d025a 0x4b62d087ab0b3e 0x1f2c0a282850f91) (w 0x1a5c63582710296 0x2bc30085f704e2 0x2a0c3c987c7025a 0x4b63e980af92d6)))) (q (q (q (w 0x51614885c71219 0x11942e88c6d0819 0x2da419683dc8413 0x121445f4285886a) (w 0xb6e561800c85af 0xb9626b845f09b1 0x2bb2182c0c512e1 0x10e416b4331896a)) (q (w 0x1fc099845c85af 0x26d410c84c706e6 0x1d2c42b85c3094e 0x252c0ec8755112a) (w 0x11bc2d9874d1092 0x4ce0eb825e80ff 0x23321a9c299122e 0x26b21d5c2bb057a))) (q (q (w 0x10121d8c9b50ec2 0x11c460843dd914a 0x117642b8b5c8873 0x30aa22fc5c31939) (w 0x24f420544858182 0x137e146884289af 0xb46168893914e5 0x1be22b9c76f16b9)) (q (w 0x21522c3c4c712de 0xeb45fc458d818a 0x15ae14a856a875b 0x23022d4c863098d) (w 0x22ac58c81f91256 0x127c2d087c908de 0x1f343e9859f0f9e 0x2b620fcc5a30fae)))))))) (q (q (q (q (q (q (q (w 0x1f1c460846f12da 0x10a421984370f92 0x167c3e781f90f96 0x168c3eb87cd0fa6) (w 0x171e08787ca83f3 0xfc437f46978f92 0x1f1c3e5875188de 0x168422484370f92)) (q (w 0x1e4c07481f88ec3 0x167c3e787d70ec2 0x108a417c7cd0fa6 0x1f244788b190622) (w 0x1f3c41787cb0852 0x1f4c3e687d70b3e 0x25ca211c1f901c2 0x11bc2e18b3501fa))) (q (q (w 0x1f243e583f1093e 0x108c3e3843f0866 0x14e40fc87610f26 0x1f4c2cf87cf0fae) (w 0x1a5a0fcc59d0f9a 0x7e60fc843b085e 0x141c5028963184d 0x1d7442b8b5d0f96)) (q (w 0x1f242378557141a 0x17e42d087cd008a 0x14742ce86b10fae 0x7e43e9859f0f9e) (w 0x1e4c2fe887e8847 0x1f142d187b11802 0x16743eb87cd0846 0x167450287d68853)))) (q (q (q (w 0x1f1c08787cb0a0f 0x1f4c2cf87cf0852 0x10a64ae87cd03f2 0x1a5e4608947080d) (w 0x171a358c935158d 0x16843e48525065a 0x14962cf81f90a3a 0x67c2e3cae70019)) (q (w 0x1dc0b681b90166 0x1c042ca877d0d2e 0x2284388873d09d2 0x28040b887630eca) (w 0x14e414a86fb128e 0x16843eb87b10f92 0x1f1c28e859d0b46 0xf12059c59f0f9e))) (q (q (w 0x59c38684d91292 0x194408784650f96 0x1f5c3e481eb0efa 0x1f3c2d0859d0b7e) (w 0x9ac3d88b610b3e 0x251c307869682db 0x1c341b5426b8f9e 0x1f1c0b680b2878b)) (q (w 0x108c3e284290a4a 0x822059c7d303f2 0x20e43988b330172 0x169c3eb416d82f2) (w 0x8261f084d883f3 0x24643e28ae30c01 0x2cc3d580fb04e6 0x108e2cf87cf0fa6))))) (q (q (q (q (w 0x266c3d881eb1485 0x10bc39241eb8f26 0x1f340f5877d0f96 0x25a43e287b11412) (w 0x1eac3e387931336 0x2c04f44298f9e 0x122c09882ab0246 0xdac0b383e10112)) (q (w 0x181c1d986808017 0x1ebc25a831109a2 0x59c386800b08fe 0x1f5c29c84930172) (w 0x7ac3be84290bd6 0x28243e287cd085e 0x251c4cd87b112d2 0x1f4c05987ab0f8e))) (q (q (w 0x16843e4859f0f9e 0x2c3c3e584230f26 0x1632005c0b30f96 0x99c4b488c104da) (w 0x27e3c9827f0fae 0xfc44ce8afd126d 0x48e13f87d708de 0x7ae2e284971099)) (q (w 0x2b3c22a804b0325 0x48c0f587b7119a 0x1bf414783bf0772 0x5744be869102f6) (w 0x1e4c04f87c50446 0x9fc3eb846f0a72 0x246457187c4813f 0x1df2091c0fb04e6)))) (q (q (q (w 0x5a4112846516ee 0x9b432985f9080a 0x2ccc13b87c71332 0x9340bc899b018a) (w 0x1eac09187930a72 0x294c040417b8f9a 0x1da40ac865903b6 0xa5c4aa886f02ea)) (q (w 0x158432d88cd0c42 0x170c28187370abe 0x11ac23985390446 0x1042040c27f0fae) (w 0x11c1888c41173e 0xbac17b835d06aa 0x196442288a10806 0xecc3b4875d0ec6))) (q (q (w 0x270450687370ac2 0x1f1c4cc851b0a06 0x1f3c29c83f10dfe 0x9fc3eb82230b3e) (w 0x5ec4b487c50102 0xfc40918793013e 0x1f24005827f0fae 0x1f4c2cf87cf0b42)) (q (w 0x25aa005c0b30f56 0x18042cf87cf15c6 0x2712040c7ab0f8a 0x266c4b5409f8d5e) (w 0x1e22091c7cf0f56 0x127c09741758bf2 0x1f2c1f885c3141a 0x5d43e6846f161e)))))) (q (q (q (q (q (w 0x1f5c29c81230f8e 0x1f4c05980810b3a 0x206005859f0f9e 0x155c0bc8a030ae5) (w 0x146c2d180450f62 0xfc423786ff0f8e 0x167c3e7827f0fae 0x2b244ab8b2a808b)) (q (w 0x1bfc4a784650e2a 0x5d402387c7128e 0x23a43e2811b0bf2 0x14e41f887b115c6) (w 0x167c3e7827f0fae 0x2e402287cd088e 0x2cc3d5800b0b46 0x48e04087930fa6))) (q (q (w 0x1f1463181750f8d 0x168c3d88ae304da 0x14e402287cd0246 0x2cc3d5827f0fae) (w 0x2c2cf87cf0fa6 0x83438e8ac8808b 0xa2c20482e908ca 0x18645dd825f0b32)) (q (w 0x1ce438b816f0bf2 0x2ccc136894f0f8a 0x48e29c817915c6 0x25aa097c1530ef9) (w 0x16743eb87ab0246 0x22c1e241238f9e 0x3c42fc800d1292 0x23a404c87c51586)))) (q (q (q (w 0x2e42d187b115c6 0x12ec2ce87d70246 0x10dc3d587d30f9e 0x2c3c4a380810f26) (w 0x2cc00580450f96 0x3cc565400b8b3e 0x1f3204cc11b0232 0x10dc3e3800b0a0e)) (q (w 0x1e4c02287cb161e 0x1f3c3e980b30102 0x1f62005c95d0b3e 0x1163f087db1336) (w 0x2060bc88d70219 0x20604084651151 0x19dc389846f18f9 0x24ba059c67911c6))) (q (q (w 0x4360ab84a71132 0x266c091ca090f61 0x23842ca88d282eb 0x1b3c2bb845c82f7) (w 0x127c1f8858d018a 0x21ec4c841938b86 0xf540ef41db818a 0x1e520f5cbf906ca)) (q (w 0xeb40f54045808a 0x266c05741eb8bea 0x68c2ba879304ee 0xf941c140af8f62) (w 0x139c1c584d2844b 0x42c08482250832 0x6840f585c1015e 0x167c3e787c90b46))))) (q (q (q (q (w 0x2c28a85f50b42 0x18042e681a3000e 0xae40a784f08343 0x1a4c07a41eb852a) (w 0x2400581a10f56 0x2bc3d54009800e 0x9da0d0c27104ce 0x7ac3e2410f821e)) (q (w 0x1ec446087d70342 0x10bc2d1859d0b82 0x1f24070879301ee 0x2c28a85f50b42) (w 0x3de2cf87cf0f9a 0xce420c83d509cd 0x10c006822501e2 0x233c08581090082))) (q (q (w 0x145407b8693088e 0x1f34004800b0bea 0x119429b89148013 0x1a343b489131556) (w 0x170c1f288d70c32 0x53c4bb4041852a 0x324459e84a88087 0xb9445784d881ef)) (q (w 0x1ec42b587ca8213 0x1f5c2d187c5113a 0xcf42ce8443025a 0x1f3400580090aea) (w 0x1f2408787ca8217 0xa5424a8042821f 0x10bc2ce87d7083e 0x1f143d888c1021e)))) (q (q (q (w 0x16843e480fb0342 0x1f3400580090f9e 0xd84358410f8b3e 0x170c3d887c5052a) (w 0xf540e587c083d7 0x15b43e041cb847e 0x7ac11f81cb0b16 0x1a54319861910ae)) (q (w 0x1f2c63186d90d9e 0x43c2ce89a70fae 0x1ec4460899b0f56 0x1f1c07d859f0f9e) (w 0x17d42d087c90216 0x168c3e6800b0a2a 0x1dbc0ff80f68217 0x234c3628ae10dba))) (q (q (w 0xfc42e1817905e2 0x26344638ac881ef 0x17d42d0859f07ca 0x2c0858793088e) (w 0x122c564410f8f9a 0x1c3465f836b07be 0x43c3e380f70f96 0x1ec43e287d7052a)) (q (w 0x168c58487ab0b3a 0x42c3c98693088e 0x168400487cf0f92 0x167c27987cd0bea) (w 0x2600585150aea 0x165c3b187110921 0x2cc14a82571226 0x1ec413981790f8a))))))) (q (q (q (q (q (q (w 0x14542e085a3015e 0xbc4004846f0016 0x1612057c59f0f9e 0x1b3c29b88570d1e) (w 0x11bc1f884031842 0x3de2e187c905e2 0x1f2c21b81750f25 0xecc3d2410b8f9e)) (q (w 0x42c1f8849f01ee 0x1f3c0058515015e 0x243e4846f0b3e 0xa540598256815f) (w 0x16642d187b102f2 0xa544b540b38f9e 0x100c47187670bae 0x2bc2fb87c50166))) (q (q (w 0x24237800b0b86 0x167c3e787c905e2 0x303c4b540af8b42 0x8fc0de8ccc8167) (w 0x2d8405987c50bee 0x1eac004800b0f26 0x334c20540af815e 0x1f2423782f1018a)) (q (w 0x1f3c2d185a10f62 0x2be00480af0b3e 0xd9c54c83b30991 0x2ce3e4846f065a) (w 0x2cc1ed898d0971 0x2425d85150b3e 0x10cc2ba812d0f8a 0x2c05787c70f96)))) (q (q (q (w 0x10cc196841b0b42 0x2ce05787c70f96 0xb141b583010f91 0xd741ad83110656) (w 0x1d9c6488cdc81ef 0x1b3c471884510ae 0x170c23783f10806 0xbac4ae810b893e)) (q (w 0x167c3e784f306aa 0x4b43e280b307b6 0x2405787c70aea 0x214a087c00b0a2a) (w 0xdac3e4848f0036 0xc4401f832b058a 0x1f1428a80f7021e 0x240598575025a))) (q (q (w 0x2c05787c707b6 0x3940758b968037 0x5744f882f91672 0x11bc1f882c50216) (w 0x10fc22487c90f26 0x127c09687c50f8e 0x211442b89a8807f 0x2a641d9869d0dee)) (q (w 0xb14085831105ee 0x1f3c3e4846f07e2 0xd9c2d0849f0f8e 0x13cc01f801b089e) (w 0x1f142cf87cf0a2a 0x2c2ba80af025a 0x2630080b30012 0x2e178817902f5))))) (q (q (q (q (w 0x6e30d831305e9 0x20c201fc3990f51 0x1e9a057cb31116e 0x21543eb40b3981e) (w 0x212436340e584fe 0x3142075c5391072 0xffc4d940f7930a 0x3ae29c80eb19b6)) (q (w 0x2962010c4650041 0x107a085c53905e2 0x14e44e5410f83ce 0x107a0bac5c305e2) (w 0x1aba087c10f01e2 0xb6a0bdc7b31386 0x35c15180cf003a 0x273a06bc16110ba))) (q (q (w 0xf04086403d807a 0x59c104410d8446 0x72e0b38cca837b 0x1fda0f3c3e115e1) (w 0x42c66d89f70516 0x1e32085c2f11072 0x157c44441eb971e 0x826146889a83ff)) (q (w 0x2fba112c93309b1 0x61c2ea42678cb6 0x216450041878532 0x2343e242a398b2) (w 0x155456b408d8f8e 0x77c4818201038e 0x9a20efc3e51532 0x20ea100c5f902de)))) (q (q (q (w 0x11141ac83b305d6 0x14e447d831100fa 0x14bc09e855909b6 0xaae3e387d70886) (w 0xaac162c0090fa1 0x236046859d0f26 0x13843d18b610d7d 0x2363e38443011a)) (q (w 0xaae15c8aff1625 0xfcc46642db9042 0x1d741df8cd485eb 0x156429c898310c2) (w 0x1d9a189c5c309b6 0x2ae45064339942a 0x126c35343559092 0x30c41898471097a))) (q (q (w 0x14e42e184db18b2 0xfc420987808627 0xc4a1aec5c308de 0x167c29843138ab2) (w 0x6f21b3c0090b82 0x12d41b541bd8916 0xe2e4a08c588707 0x1ec21ccc6850539)) (q (w 0x216450643ad8b5e 0x164454f43138626 0x15c0608102878b 0x11bc03f89ac87b7) (w 0x1584508858080ff 0x1d5c31989d087c3 0x129c3b64403912a 0x3302209c5bb0823)))))) (q (q (q (q (q (w 0xa543ac4419896e 0x1714234884a8847 0x10fe2cc81868853 0x1602222c88712f5) (w 0x1ec222ac561141e 0x75c47f426584ca 0x2aac0e788ee83af 0x11761498b7b05a6)) (q (w 0x123e4b383bd0699 0x1ec2130c2610f61 0x16b43d840db81b6 0x98e13187b08927) (w 0x1ec20c2c1850f61 0x93413b41898312 0x9e6126827884ef 0x62a0c7c24d031d))) (q (q (w 0x743d8418b849a 0x33e06787b0803b 0x1eea24dc7470f61 0x9343df44a9849a) (w 0x132629187b08973 0x1ec2126c24d04d5 0x42c3d840d781ae 0xbe447c8b728217)) (q (w 0x101c2cc898684d7 0x2002009c0130022 0x1d3a270c8050012 0x20e4443841d1492) (w 0x17942c788370e9a 0x215c2f385610abe 0x217c07b44e78e96 0x170c29c8bc3180e)))) (q (q (q (w 0x1d2c42b874d1092 0xeaa07bc7530e7a 0x3da1d5c4b3095a 0x215c62340f79456) (w 0x13a63a9873d0e96 0x13c609b81391061 0x140e09c81371369 0x2e1a283c17304bd)) (q (w 0x283c62b45158182 0x2f0c2bf8c4d04fa 0x1cf43a68849154e 0x215c44f8adf0ea6) (w 0x170c2da8c650e96 0x14762168a7e8a37 0x89e15c82271311 0xa161968b1b0509))) (q (q (w 0x146a291caef10a5 0x2a7421045258a72 0x148c16b4531865e 0x10b41ec83010a62) (w 0x32fc548842085af 0x3d621689a101ea 0x10b40c689c706d5 0x34400680f3065e)) (q (w 0x3d20c6c2d717aa 0x34e16b818d01a6 0x7a40068383169d 0x103418382d71342) (w 0x2faa069c42d01a6 0x121c06940f58b86 0x6b40e9891681a7 0x1aea0c6c1730532))))) (q (q (q (q (w 0x30407e86051746 0x6b613f87d681fb 0x74e46b88871245 0x8920f4c1730f69) (w 0x1a1c39442258ed6 0x1ea213fc54b053a 0xde42a442d78966 0x14e423786d08603)) (q (w 0xe0e2378313065f 0x68c2fb852b0fcd 0x228c08d43d98582 0x313c0bc83008a47) (w 0x1d5c30c81c10682 0x1752180c74d1092 0x14c612c87d70b26 0x5dc2cb855d0d99))) (q (q (w 0x152612f825902e6 0x322a2a5c0e90f95 0x96a122c707048a 0xdaa0d3c1a717fe) (w 0xbc30645558b9e 0x126423484c68abb 0x278415c8a748ae7 0x161601b8bac8aef)) (q (w 0x15f22c6c28d1731 0x2c3419d45a3876e 0x31c219dc42f0f5e 0x1c642ac84551722) (w 0x1d4c39e874b10ae 0x12b4259836288ab 0x163c3528aa08b5b 0x16be53585e3038a)))) (q (q (q (w 0x16fe50781ed18e1 0xcee00483690675 0x6041f982ed15a5 0xc14202840b0032) (w 0x663a68887018a 0x32121f9c593168d 0x17ae2ac859116b2 0x1d5438c88950a19)) (q (w 0x9aa286c5590e96 0x163c5dc426b818e 0x13b627784ed0e46 0x181e64a83910ce5) (w 0x2362307c5d10815 0x61413044898912 0x182c168418584c6 0x287443a42618e56))) (q (q (w 0x12bc1cd42d18d76 0x215c42283910ac6 0x1c6442b88508737 0x171460a461b8ab2) (w 0x1cb4462845a8b8b 0x15243ad863888b7 0x165c123824902ee 0x15722a4c25904be)) (q (w 0x3e1a68347001e 0x1f222aec46510b5 0x252c3eb4621951a 0x1f2400187ca8c73) (w 0xfc414a84dc8cb7 0x19645ba826089bb 0x2a6a339c6950c66 0x230c2f143c5878a))))))))) (q (q (q (q (q (q (q (q (w 0x19e60798c1c8cef 0x1a0606d826515f5 0x1a0400ecbdf0039 0x8424d468184ca) (w 0x13240c28189102a 0x36c13282c101f6 0x206c63787d717be 0x1ff4340887d086e)) (q (w 0x46a010c3ad0f96 0x840b78431003a 0x763e5826501b6 0x9940b780cf0019) (w 0x1f2c00e87cd0862 0x99421b80d6803b 0x17ec11a82e88043 0x10c44518ac2819f))) (q (q (w 0x99400e87cd02de 0x1fc3e4401d8f96 0x7aa00ec01d075a 0x30bc3e340d79316) (w 0x61663787d681b7 0x5ea00ec7d5003a 0x8400e417b85e2 0xf1c3be401d8f96)) (q (w 0x103c32d40218f9a 0x741d687d50313 0x1ac3d5401d92d6 0x1a4c60287aa80d7) (w 0x1dd462c87d3108e 0x20ac36e86e31072 0x243e883f10962 0x7ae584801d0f8e)))) (q (q (q (w 0x2a0c3e882691105 0x2416081eb067a 0x7ae0b087cd04e6 0x8d60048c9b0fa1) (w 0x174c5a18cbd1489 0x21245c4877513f2 0x26dc41586dd0dc6 0x170c23783f10fa2)) (q (w 0x2400e8235093e 0x8211ac7c703d6 0x1e441988450dee 0x2e408a811b01c2) (w 0x11bc25d849f0f02 0xcf454182730892 0x860b081eb046a 0x21243508cb31741))) (q (q (w 0x1dbc1df8b3d110e 0x24b430a838b0642 0x170c23783f11936 0x1f443c080c7093e) (w 0x329203cc01d0012 0x2d0c65c8cbd0432 0x2e2437b87750bae 0x1b7442286e31092)) (q (w 0x170c24f891f136e 0x1e454188250632 0xfc400e800908de 0x17e43e680210bee) (w 0x3c45f040218042 0x7ae1c187cc80f3 0x167c3e887cf0402 0x9cc0108a830012))))) (q (q (q (q (w 0x2941d480948403 0x5ac0e3823b0392 0xf7c5de41c780e2 0x1dac0e4c36b0916) (w 0xcf43e6816f0676 0x1f2c21b85f70402 0x15d442342358042 0xa2c3b285d68477)) (q (w 0x30140b582e90e26 0x5ec3e8877d14ba 0x8d4237823b02f2 0x17dc1ec85c10f56) (w 0x7400482730aea 0x80401087cb086e 0x7ac3e8416b8b86 0x68c1b385f90fa6))) (q (q (w 0x1f2c21b82730012 0x5ac100833d0042 0x240788abe82f7 0x3cc5da41eb886e) (w 0x10dc139816f0b8e 0x843e5833d03d6 0x1f34100817b0f56 0x843e58437140a)) (q (w 0x860b587d30402 0x240b5c59f103d 0x1804010813c82f7 0x1f3a010c5a10f92) (w 0x1ba43d542018b56 0x6e43d5408d811a 0x8d65b4800c8373 0x2fea11dc27d14d5)))) (q (q (q (w 0x75463b825b0b2e 0x9ce2568c1e84cb 0x274052846106fd 0xb6416e81310256) (w 0x54312409d8106 0x4c62f784888257 0x129213ec5a71021 0xa4c5fe88cd0f6e)) (q (w 0x1dd44f342d982ae 0xabc0748b850dc6 0x1f5c1f880090fa2 0x1e4c3e588110f92) (w 0x111c21789990876 0x26ec3e542dd8976 0xb743ea827d0fae 0xd9e20987c485bb))) (q (q (w 0x79a1bfc52d0f55 0x2a2c0d641e78916 0xea666781ac8707 0xa120c9c1930359) (w 0x1c0e34285886a 0x71e069877a800f 0x7fa0f8c1f10b7d 0x76413f41ff8ac2)) (q (w 0xf1e2378bc884ff 0x89a1b0c5c306c1 0xc7c1cd415382a6 0x4e0618012844f) (w 0x202061c4db0f71 0x9d43d5416d82da 0xe6e29587aa84eb 0x1eaa11bc2370f55)))))) (q (q (q (q (q (w 0x8bc3d542398472 0x8f611e87aa845f 0x1eaa11fc23f0f55 0x14bc3d543d98a4e) (w 0x118628c87aa8893 0x1eaa244c51f0f55 0x98c3d5427184e2 0x90612087aa84c7)) (q (w 0x1eaa118c2310f55 0x1ec3d5407780ee 0x1f603e87aa80f7 0x1eaa039c0730f55) (w 0x6743d5406980d2 0x67e0cf87aa833b 0x1eaa0dbc1b70f55 0x68c0c541bb8376))) (q (q (w 0x122e0d185348317 0x9e213bc1a304ed 0x7a448b41a38346 0x38c66c42798532) (w 0x10d403e83588937 0x16e4040874c8993 0x2cfc12a8ad88a33 0xbc423788871386)) (q (w 0xe6c22386b68a3f 0x183c619452784ea 0x221c06282f1079e 0xcc61c452b9072) (w 0x268c1a78bdd0682 0x314a1a7c06102f2 0x6ce0d981af1276 0x95c2a185990829)))) (q (q (q (w 0x9040b389d2882b 0x4412d452d8106 0x11da297c0c10206 0xdd417e44778b32) (w 0xb45f64535880e 0x12cc22545bf949e 0x112e2c885c90bce 0x2f605e8ae90c15)) (q (w 0x171e096859d0fd1 0x10142cc859507dd 0x2192136c17904da 0x843f143ef8ac6) (w 0x732307c0090f42 0x177211cc2390462 0x14e417e45dd88de 0x10bc20c42fd8a7e))) (q (q (w 0x156e2ad85a28833 0xe605280390141 0x11d4114853f182d 0xe7c30486f30cce) (w 0x168e0398bf08143 0x1f1a312c9850cbd 0x3a4143852f01da 0x21143ab86190c66)) (q (w 0x170c4c2886d0cbe 0x12c435e874d1092 0x1e4c2db874b10ae 0x1a165d987d68d03) (w 0x14c05046818d02 0x402c8b9c80a7 0x189202cc64b01da 0x12c402c82c30b92))))) (q (q (q (q (w 0x1f3421e8c1c8143 0x3034070813710d6 0x14c24746258962 0x222433785d306e6) (w 0x1f1432f80ed0c4a 0x27844c28661111a 0x279c43680a10b86 0x1af43e4827d0fae)) (q (w 0x255c44a873d0962 0x212442288570cfa 0x1d2c3aa87530cb2 0x103c2d987570e9a) (w 0x14e3e380030d02 0x2863fc85a70fd5 0xc2ac88670bda 0x602029c0530962))) (q (q (w 0x91c1a08259002a 0x5631f81c50522 0x15e2076c53902d9 0x319433245798572) (w 0x21242ac8b1118b2 0x16d43a588570e9a 0xa4c62d45d38b86 0xe9c01e84628bdb)) (q (w 0xcb423c8513040e 0x2ffc0198616807b 0x2eec45381030492 0x20e430c863302f2) (w 0x19644d180610e9a 0x294c51342078eae 0x92412d43a79816 0xd408144638176)))) (q (q (q (w 0xf441ab4035805e 0x146614a85188a27 0x2da30bc0ed1159 0x16ac3fe40b7823e) (w 0xaec2c2411f818a 0x13ec27e8be510be 0x156438d87390ede 0x17ac3a246258b86)) (q (w 0xc3231fc71910ae 0x29f4594840d003e 0xc364458678803f 0x6ec0dc8237031d) (w 0xf65b4803c8373 0x8de0bc8b011809 0x45408c806b11e9 0x19e61b78a1c8ccb))) (q (q (w 0x8445fa81f51289 0x1e042800683eb 0x22ca042c2911731 0x336233ec2b70aca) (w 0x31e4559468196f2 0x202c2f18865113e 0x13aa343c5c309b6 0x151c36f854702fa)) (q (w 0x222c485468f8532 0x7840c74691847e 0x5e444284e4831f 0x11840ce838483c3) (w 0x139625b8708870b 0x1f3c29b8c551865 0x221c41c85a5049a 0x1f1c3c985b90e9a))))))) (q (q (q (q (q (q (w 0x222c0b782e88d27 0x1a764458b5a8d2f 0x2c72353c16919a1 0xf5455646b1887a) (w 0x5bc35885cf09a6 0x11ec2aa43d5887a 0x2b4223dc4250ed6 0x20ac2cc83f70a2a)) (q (w 0x1dac4a481c887ef 0x23f434e41c982de 0x8fc4458697036e 0xe241b5455588c2) (w 0x10b42a982e509b2 0xe26039800c85cb 0x182c566406b80d6 0x27443fd45cf8a12))) (q (q (w 0x2e2c1b1469d8fda 0x2fc200800e8d63 0x1ade0e88c7a801f 0x13f2229c4531919) (w 0x2441b546bf929a 0xe601c80a30112 0x15c28443d787ae 0x1a2451c8a4b043e)) (q (w 0x28ea10fc14f0de2 0x30432f850919b2 0xac415a845d0176 0x186434a814f043e) (w 0x16d43a688490eae 0x100e2018754843f 0x247200ccab90031 0xee4252450982c2)))) (q (q (q (w 0xb6435882d2894b 0x19bc56682b50562 0x1d5c34a8b63094a 0xac63aa88951196) (w 0x197a15ac0131549 0x39c55280650426 0x2f4426f801313be 0x55c1584065818a)) (q (w 0x30c1918b368563 0x14fc2ec42d989b6 0x14fe16385c50d76 0x1e9a291c1630a45) (w 0x232c090468982a2 0x18cc0a88ca7094a 0x1ac63aa88950eae 0x1ac2363c23d16a1))) (q (q (w 0x8bc17146b18026 0x8d2117c16905ce 0xcb424484c90612 0x3aa171c893033e) (w 0x2f8c3be40eb85e2 0x8c40ce81ba85cf 0x87c37841bb88c2 0x2c1210fc295029e)) (q (w 0x30143e74197832e 0x13c18b834a8463 0x51432f404f876e 0x1df20a2caf90c0a) (w 0x27a2184c1a3157a 0x764480854d1546 0x16045d8857f0772 0x2d8c2528a6c862f))))) (q (q (q (q (w 0x32dc22d44c982a2 0x183461486ba88b7 0x292c02580bb0c0a 0x1d5c319872b020a) (w 0x1d5444a8573094a 0x11c44fa454d8b76 0x15cc090854c8b03 0x1d5c319872b094a)) (q (w 0x16ec3aa88950b02 0x743c9412182a2 0xddc522401d8f8a 0x11bc2ee8b3f145a) (w 0x281a2a6c2951092 0x7bc22d46cf8522 0x10560bc841488b7 0x15c30589390d99))) (q (q (w 0x292c51c80e701c6 0x1d5c30c869517a2 0x38c2e746d18b76 0x186434a8bd11496) (w 0x39c02b85bb0eae 0x1d5c3198a4b020e 0x33641a440e38b76 0x7045378c4e8b9f)) (q (w 0x39c1a78a248db3 0x2e5439581050176 0x1d5c30c86590c66 0x255c3a688491072) (w 0xd3e03085bb0eaa 0x3f2313c6270d41 0x41c08280bb01ce 0x10443f240fd82a2)))) (q (q (q (w 0x1bc62dd8cd70dbf 0x5240a380ad0239 0x2694047c2af011e 0x18dc03b823d0d8e) (w 0x1e44265836301ae 0x225425389f9118a 0x1d2c3aa863b10ae 0x20a42dc82a90eae)) (q (w 0xda425d8cd71006 0x1bc40b0888b089e 0x335c03f8802815b 0x335c3d140ad815a) (w 0x33405b40ad815a 0x20c00680b781e2 0x2940498087039a 0x1f9411e80390146))) (q (q (w 0x35c03b815f0822 0x225425384cb0766 0x73208ec5b90eaa 0x24c043800d016e) (w 0xe405180a50466 0x1e8a01cc23d0552 0x2b41b58cd7023a 0x1b1c04780a2810f)) (q (w 0x1f6444582a9047a 0x11bc3fc89f90562 0x57c31b84a7098e 0x24fc06b87b700ee) (w 0x1d5c31d84bb07da 0x232c3fa874b10ae 0x23e2d98755112a 0x1fe40df80390fb1)))))) (q (q (q (q (q (w 0x129c263846508de 0xecc06b807702be 0xda41c6866f127e 0x2d8c3ab8695011e) (w 0x1d5444a88cb0fea 0x21c3f587970b66 0x1cea043cbcf0073 0x132c1da808f868a)) (q (w 0x21c4e888028127 0x1d5444a87570c66 0x28e2043c0390b76 0x1fd40628b630d62) (w 0x221c3ab86190fd6 0x16ec3aa88950e9a 0xe601c8087015b 0x57c052823d0dbd))) (q (q (w 0xecc06b80770112 0x1d5444a84a70996 0xe466b87a30b72 0x200a05bcbcf010f) (w 0x21c2dd80b70806 0x8f40df87d8810f 0x2240af866f014a 0xecc06b83b900ee)) (q (w 0x225446584a70996 0x16cc3ab87550d2a 0x1fac3fa80ad0f2e 0xe601c836d010e) (w 0x22e2043c5f10d21 0x215c53c8c671422 0x22633785b30e96 0x165c543831d13f9)))) (q (q (q (w 0x10040e782570b26 0xa4c5e882d3167a 0x1d5c30c86950112 0x255c3a588570e32) (w 0x19bc3998363098e 0x1e4446584cb076a 0x2262d98755112a 0x4440948a3f05d1)) (q (w 0x1dc12180831952 0x8fc0b080870f1e 0x1f14056c5751116 0x1d5444a84cb0766) (w 0xbc42b740b78b66 0x15c429b879f055e 0x17c41548b3b1192 0x2dc3ca87790f4e))) (q (q (w 0xed423283c70112 0x129c26584c70786 0x1d3441c80390aea 0x1d5444a874b10ae) (w 0x4a408840898b66 0x20c41578ca90d8e 0x1f6c4458087100e 0x90405280830822)) (q (w 0xf0c3c1807702be 0x1e6425384cb0766 0x1d5442b88950112 0xe601c85b30e96) (w 0x15c02684a70125 0x221c06287911472 0x16ec3aa88950e9a 0xe63e380390f92))))) (q (q (q (q (w 0x139c309407782ae 0x27e43be86c7055e 0x1f5c15287d3162e 0x22543a588570f8a) (w 0x119c23785b90eaa 0x1dc4478039097e 0x1f1404386208113 0x2b2043c08900ee)) (q (w 0x36c3e2823f0762 0x129c26183b30786 0x1d5444a814b111e 0x1dc01c80870b72) (w 0x210a03bc7c70f26 0x215c1f040878432 0x2263a9873d0e96 0x1f2401c815100ed))) (q (q (w 0x1de2d287d68073 0x1f5a049c23b18ed 0x2db2052c5a500fe 0x270c007858f1772) (w 0x251c0bc800b0922 0x215c1e088390f9e 0x255c052874d0e96 0x2e01c85bb0eaa)) (q (w 0x27a436281d909d9 0xbc44e18a4109de 0x2c410851f02f2 0x215c3a68839110e) (w 0x16ec3aa89570e96 0x2e3e380a50072 0x1dc51f81e10f9d 0x104c03f85750fae)))) (q (q (q (w 0xe42dd874d1072 0x2ad4466400b8016 0x2c3e3400f9016 0x96433f825a8017) (w 0x1a7c17f8bb8815b 0x3094393817714de 0x313c14883010682 0x1d5c30c81c1048e)) (q (w 0x1d2c42b874d1092 0x11c42e1875512ae 0x91c10440b788d2 0x36e16287d481af) (w 0x128c1da8563163d 0x1ddc5288a368223 0x1a9208ec7030e42 0xdaa094c327195e))) (q (q (w 0x1f5a0a3ca91152a 0x57e5608149981e 0x208a086c10d0fe5 0x166446941c18b56) (w 0x1f320e6c179133e 0x10c3cf41cf81a6 0x17d4198833a83c3 0x17d45648c130413)) (q (w 0xa540f0423b8832 0x10c3d141e1892a 0xa8c02187a08487 0x125414a81e10486) (w 0x7860af87cc8087 0xa9c32b83b71111 0x170c43c42438ab2 0x13640a58495052a)))))))) (q (q (q (q (q (q (q (w 0x8241b583df099e 0x1194151c4190bea 0x31243c642a7885e 0x1e8c11b81db0fea) (w 0x5e457188250972 0xae44a141db852a 0x31d2154c7a3046f 0xac6345854110ae)) (q (w 0x31402181db05b5 0x2092021c2950552 0x167c021881f15c6 0x1194153842f0012) (w 0x7844ae859d0fae 0xa5411b87d28087 0x119411d80090fa2 0x7842ce87d70086))) (q (q (w 0x76e21782a28087 0x215c46b813301e9 0x2c4c06b868b0d1a 0x1e8c0a782b908be) (w 0x1e4a099c2950972 0x4ce14a81330556 0x2c4c06b85390561 0x3140a782b908be)) (q (w 0x170c09987a1104a 0x35e0ed82950012 0x1f44ba806d11a1 0x7ac035809880db) (w 0x35c0b1827500da 0x11cc0f0842f0086 0x25742ce87d708d6 0x134a021c7d508ca)))) (q (q (q (w 0x1702036c225187e 0x2662fb839b04e2 0x16842ce86210f99 0x4ce2ac867681af) (w 0xd2a0edc2990a0d 0xc541d08229012e 0x18244668667076e 0x24c43b985590486)) (q (w 0x1d7a04bcc590ee2 0x7862a089851986 0x221c33d81990d7d 0x1dbc3b8800105e6) (w 0xaec12e85e30302 0x190432582470522 0x11ac2e182c7119a 0xaec3ee419988e6))) (q (q (w 0x11ac2e188cd0332 0x21404b419988e6 0x31643bb861903c2 0x121204bc5c30ab2) (w 0x17020f0c315063a 0x1f520f5c4330892 0x1d0c53340d781ae 0x4ce2ac81330afa)) (q (w 0xaf4341867104bd 0x17442a081990302 0x156406285c30266 0x4ce25982c70c82) (w 0x7b430c89d701f1 0x195c2e88777057a 0x4cc56a8c59012e 0x11ac06285c30ab2))))) (q (q (q (q (w 0x17442be409788e6 0x1abc4ab87490e82 0x25c1798057069a 0x331a04bc0c50ab2) (w 0xafc55c40f985e6 0x2142a485d10ab6 0x186433d873d03b6 0x18543bb87710ee6)) (q (w 0x15845f441338b86 0xbc429586b48333 0x133c1d1812483db 0x496217800917ce) (w 0x138440182690ffd 0x336c178809e844b 0x24412817b0f16 0x25e04b8820813f))) (q (q (w 0x9a40f6805d0f19 0x167c062809f012e 0x21dc3cf405d84e2 0x1f1a04bc7a10f46) (w 0xecc112809700ba 0xdac0de816909b2 0x1f5c19d8125096e 0x16742d0859f03d6)) (q (w 0x2402185f904e2 0x119406b87d5085e 0x195a02ec0430f8a 0x25e40189b913b6) (w 0x3143e881330f8d 0x27644df409f8fa6 0x25c04f87a10f46 0x12541d98b410b42)))) (q (q (q (w 0x2b940e584d91292 0x17e42ce87d702d2 0x11943ea842f0012 0x10c3e280d700ba) (w 0xdac1ef8b8080bb 0x10bc23284190412 0x35c3ea805d0bea 0x243a02ec0430f8a)) (q (w 0x25e218830d0b46 0x72204fc5fb08f5 0x1f1206bc4310bf6 0x1743ea81258042) (w 0xa6432f40438086 0xae4101405d8522 0x2eea099c0c502ba 0x5ee46b888712b6))) (q (q (w 0x3e20deca1b0361 0x11ea07cc2f309ae 0x2a3c48941c982d2 0x154454881c68397) (w 0x71e21685ef016a 0x1aa0e5c2950395 0x1ac28440d181a2 0x1ae33280f11952)) (q (w 0x1be42b284451199 0xa4c14681110b22 0x23dc4bc84c70b52 0x55c2538ba90572) (w 0x7b621883348223 0xd9428783d11531 0x129c1e242038a2e 0x2084104c1510ab2)))))) (q (q (q (q (q (w 0x8964f6879f103e 0x6c211dc0c50411 0x300a121c19503e2 0x257c26283f5063a) (w 0x221c3598703080a 0xbb4315862f0c66 0x3e4030873f020e 0x28d42ca8a7681f3)) (q (w 0xed44438719080a 0x3e419f862b0c52 0x544030873f020e 0x2aec424853e81f3) (w 0x6c418e83150ca6 0x6c6111829512b2 0x2b6212ec3110841 0x2f92134c7fd0952))) (q (q (w 0x244c3ae88570572 0xa9e2d087d48547 0x1f5c3e481750279 0xa9c3ea8ac10086) (w 0x2124312413d8fa6 0x4f43e341758d1e 0xaa618987fe827b 0x136c506863f0eb9)) (q (w 0xce450642ab8b86 0x243078827103e 0x1e9c11d88068563 0x283429c81748477) (w 0x170c112817589b6 0xac411d82a90012 0x168419e840f0b3e 0x170c0ba42258b3a)))) (q (q (q (w 0x167c40b881d102a 0x5d6004859d044a 0x1f1413885f903d5 0x4cc3e4417582ea) (w 0x5d42d087930f9a 0x4ce02187d5027a 0xbac3be807b176d 0x31412c85990812)) (q (w 0x1da430c86951692 0xa5448987631142 0x1f24224859d0fae 0x5d409980d30f26) (w 0x4f43ea84330086 0x2ffc36d41338fa6 0x14f417c89cd0bd6 0x9b40e6871b0ede))) (q (q (w 0xb142ac87c902f6 0x1f220bac4330f9e 0x167c0ba81cd818a 0x5d63c987d30b42) (w 0x8963e283510f99 0x4f43ea804302e9 0x93c14441338266 0x2834046853904a2)) (q (w 0x1f4c30787e10556 0x234151881e82eb 0x5d43e982950012 0x3ec19e85fd0c02) (w 0x16740f5859f0042 0x8da046c2750866 0x1f4c3008175852a 0x4cc092808d058a))))) (q (q (q (q (w 0x23602187d5027a 0x209a099cac10fad 0x131209ec0090b3a 0x1c4c37c83cf1242) (w 0x1a2425386d5110e 0x208c40380c515b2 0x17dc2ce87930b42 0x4f43e2839b047e)) (q (w 0x259209ec5750b8e 0x5442538a3105c2 0x8fc2fb879303d7 0x167c09e87c504e2) (w 0x4f602187d5011a 0x14dc0db81fb16d5 0x1c4c4f283cf02e2 0x1ff413482f10daa))) (q (q (w 0x16842178815102e 0x8fc04c812d0bee 0xe6c2ba800904e2 0x10c2cf813d0f8a) (w 0x3e209ec7d5011a 0x1e4c3e887c91162 0x16842ba812d0012 0x1f54046813d0086)) (q (w 0x1f342fb81c881f3 0x1f244cd87ce836f 0x6dc2ba812d03f7 0x7ea0dbc7930a42) (w 0x16842ba812d0b3e 0x17040d0879e846f 0x1e743cc842f0b3e 0x3e40db85a1046e)))) (q (q (q (w 0x4f404687d50bee 0x167c2d0804481f3 0x11609e87d501f2 0x1f5a07cc111100d) (w 0x167405941118396 0x1f5c32887c88167 0x1f543c985a10b3a 0x1f52022c0450086)) (q (w 0x4b43e2413d92ba 0x1f5404685750343 0x10c0888045067a 0x1e52088c7d50b3a) (w 0x15d419e812d0166 0x246c59788308167 0x215c059879d0572 0x170c14a85d70eba))) (q (q (w 0x10c08887950f4e 0x11419e812d0b3a 0x1163ea808d0aea 0x303c41380f90ff1) (w 0x4942d381488167 0x49400480b281f3 0x1f32059c59d01f2 0x2ce05980f98a4e)) (q (w 0xb143e3859f0461 0x244c3b187110f92 0x4942ce87d7052a 0x492059c0b30b42) (w 0x3e4088c59d0292 0x176c15c80f481f3 0x5e426d876f0682 0x1f3c02088a906da))))))) (q (q (q (q (q (w 0x167c2fa85c303be 0x3e43e687d101a6 0x4443eb8125052a 0x14a42ce84370012) (w 0x1f5404680450166 0x24a45eb40418086 0x24b2021cc590ee2 0x10a022c31f095e)) (q (w 0x328a021c3f10962 0x296a046c3250096 0x2e4c35340b382b6 0x21461640f98bf6) (w 0x1b8c30c877503b6 0x2f5c239846b0dca 0x3a42e184b103ba 0x1752088c0c507e2))) (q (q (w 0x5262e18913152e 0x2fca0dbc4411969 0x5e42a641cb84de 0x161c37c81ef042e) (w 0x11bc1c18951112e 0xbf20edc1ad052a 0x25fc2ff85dd0d32 0x2fc06380ef1092)) (q (w 0x2f4c1d48ac50df2 0x6b414a846f02ae 0x1e6401087da81df 0x77e02087ca83bb) (w 0x1043e581ad0279 0x8c664d87cc83df 0x183a11bc3191811 0x843ec423b9936)))) (q (q (q (w 0x1e4a010c23b0f2e 0x9c4117423b824a 0x8ec3ea422f8bf2 0x8c611882c48477) (w 0x8c43f7835d0fd5 0xa9c0f787d5058a 0x1d443f9423183be 0x1f2a127c8171002)) (q (w 0x10411887cd0042 0x93c0b540218faa 0x7bc15387d50012 0x17720b5c0410f96) (w 0x238c0c087670a82 0x11bc14a80e50536 0x15042c784cc81cb 0x1c7c2ee85d70d9e))) (q (q (w 0xa5436e86e11092 0x125c1e08bf305da 0x93e23783f1132e 0x1c642eb858f11c9) (w 0xd2c35786ad1092 0x2cf41278b850056 0xd8c320864b01ca 0xbcc24b849d179a)) (q (w 0x11bc5f9899705da 0xc641e087c907e2 0x17f43de40e5852a 0x1fc43cb83d904ea) (w 0xa9c2e687d501ca 0x1f340f780210582 0x5ac02082310f96 0xa9c19787c881cb))))) (q (w 0x249c2ee423183de 0x14e411887eb08de 0x84153816b01ca 0x1043e587cd03de) (w 0x1cb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,220453289377796),(3,869289846107152517),(4,2040039),(5,64987585124560023428177973),(7,945817323322278859434092871724),(9,102770058244427991996243973),(10,973113962778555630047434473512),(11,8458066892923630353929916713107506),(12,4203860627723557076679684549769874286827601945),(13,20741886032354194630731101682587171039418024587218496315047980),(14,4295393304),(15,4543811937765348954583649670561929),(16,8265042130925634715701),(17,8117454704923626340485),(26,1261046930004410375),(28,64987585124560023427915816),(29,999917878961578119),(30,72544072604082880648913049),(31,33854018585800178959499308),(32,14429388853),(33,4612194981815968768025),(34,4501514517373711433807),(39,12101573062546967306247),(41,900786453511594037),(44,8052963453100858569074884066320425),(46,1783494176009527342),(49,6247705145132758223095811149037572),(50,31060478331787852662162706775622972074795865399305),(52,79723788034088),(53,65289927228437564432261160),(54,633901773564549400448590340256),(55,1477231810236194886),(57,84121834528808),(59,1876092),(60,7969961814928219381907),(61,110510650499112),(62,110511187370024),(63,68727597703253),(64,1032507282617142320124358205481),(66,1387177408666705940),(67,115463779390931589445099545),(68,1697919188234534959),(69,123708816695429),(70,6612798422124187919876295431061529),(71,56493914026245098212345798353209049092),(73,115456991061158513630101548),(75,557138005300407681316436484136),(76,1121528812863496232),(78,636359517689497831742335156357),(79,8892344071655957995680),(80,109959484964936),(82,125902202347605),(85,28715161434176124608938005),(86,762608543261669300194037317652),(87,37782510954681564624494617),(89,10330613544186575724551),(90,9445872500154771898583),(91,62642404879892505651918477671822434345),(94,122416283436329223074136068),(97,108209191496116877589159943),(100,680112269048848449),(103,72846082535912671599255712),(104,959350843269783592),(105,123709488275657),(107,1085491219684401305),(109,983142),(110,1270067325613334546),(111,14295408774),(113,299615644354983537676352954388),(114,72543814219008676116996136),(117,126035128889805807785943093),(118,1032507282617142326724179435561),(119,279803768798001342643742187573),(122,115457027923128060794585132),(123,126044426102868751072010293),(124,596757225156500127325644898480),(126,7140101456227307321090841818374152),(127,99134869016251544262352917),(132,9445746394416664920224),(133,1032497607963904402924228911156),(134,69520613834433500862226473),(135,999917878961709188),(136,37782732284096246259720217),(139,15385048483766427336781),(142,1945611670383091744),(143,8449617644855620739093),(144,37783396483983087184977945),(145,6509985817),(146,16711360576),(147,105562780213273),(148,252565762797351150817646911494),(149,3099219650765100589062),(150,136902150586440),(151,9664208929),(152,1139543211977056444),(153,1015928),(158,983124),(159,1720443785253339159),(162,56494725421668678994313165067526389764),(163,574470072655547270769302184072),(164,114852564981803246873591868),(169,4612194976866689843217),(175,65977207758901),(178,3579060206902842753046),(182,1032507282617142323975400366121),(186,4612194981814492110889),(189,126034243351505879311917076),(193,9445818456959310438553),(194,1015860),(195,114859316620756203868667949),(196,14228070487),(197,1026915284113858601),(198,114858873898860501151326246),(199,1026924629963341877),(200,7464659664773292103512009442926600),(201,4169401057656674099225),(203,10920936402533069692935),(204,37783101327068511701778476),(205,27204041017111690512547879),(206,127005338427432),(207,127004801294376),(208,136896714440768),(209,1116998273119723561),(210,13909353997715435724841),(211,6247237189592697886953732162265092),(213,732878941331265312973060743176),(214,8322211925),(216,1393950399653790260465685886068777158160064520),(217,4237626198995285235835198611802949880532566024),(218,37783396479482237142155324),(219,7859218300091178885256),(220,4706083587042561617658412886564904),(221,8892371076208741384232),(222,49183707632391352434740066340059611144),(223,14906410425564845744160),(224,138552760303716),(226,216057927548972),(227,76473450466227646342176944),(228,9445818456958974992577),(229,17115676650269832161567410101285961734),(230,116551789518869),(231,118211795820640),(233,15384998935372755279892),(234,4575080794195117850661),(235,13577312601636193280037),(237,2271870064389575328509739653210144),(238,1121512861085466648),(239,8053768245),(240,255042851727963566798520131605),(241,1121528813467541688),(242,139103321989229),(243,1013431976446238865),(244,10920963413135516311560),(245,633883637574105627991550427161),(246,1013428127551135879),(247,8322482229),(248,1720571877149515823),(249,1612345296145604655),(250,911213334036886345598858813481),(252,1745020),(253,8412670100868289601561),(254,124832438024648248009474088),(255,4612194986215491715130),(256,1744996),(257,72846304000437543226646726),(258,15385071001762416197637),(259,933437317691585346394453647380),(260,34155954870292205447356436),(265,175926222905361),(268,210013029638203),(270,4612149937023467724865),(271,37783396483969893850849305),(274,1139528916714389568),(275,1860055372493676623),(279,1121520015226945576),(281,990895282383364229),(282,8523364146484884848772),(283,3800421132488285560840),(284,132503634845736),(285,8053587992),(286,106114751537192),(287,132504104607784),(288,132503030603816),(289,115465624975075979928346632),(290,123622995624119417853706265),(293,29319882602901317951209476),(294,881516075078474100315188273205),(295,56993185900284306806964950145759191093),(302,118761685434439),(304,6491064339237534456891779808641030),(305,106115287646248),(306,59156893101626338539887560399002124308),(307,30226466282644251840389124),(309,12545173134338767101957),(311,27203967239142594794635270),(312,136902151184424),(313,34156176249237137269407790),(314,136901614051368),(315,864792843481686057),(316,114858873898860501151326216),(318,2072790),(319,37480832969660160476160058),(321,130870721258093759498174490),(322,8523364150336397279385),(323,1540282755446104086),(335,12953559214),(336,16980091054),(338,16980090944),(339,1745016),(342,16980353230),(346,983027161250836366261900992521),(353,980559736458795251114854268969),(354,2039910),(355,1783494178157273166),(357,114859759342613973703311405),(359,1157557610485874752),(360,446469076620690924942808319312926490542096),(363,33854018585813373099032620),(364,3992277167598254620922107251150669480942895129),(366,123709622501567),(369,8523427204579470811176),(370,77379997225455333127299232),(371,1261087065400090644),(375,13134644785966536564809),(378,25692736177649662017519660),(381,11953981098307493601284),(385,8892371100951109099721),(386,13909259409475521249305),(388,5030572429836928538147326251048976),(391,348489191426497603892315798599155198771376),(395,4103799921153973253681326387725545456299016196),(397,3468379739159299039239),(411,1040450275608043655),(416,1387177408666705956),(423,2535600807336101616843019987976217),(424,1139534415212912833),(425,14020912673427523215380),(426,8458074323888448941119745254866988),(431,1567320846489067599),(432,14094753692918695297071),(433,224306412503116),(435,12885893217),(440,4575211414528975315022),(441,114860939934234693262360653),(446,574473094970082794893887996036),(447,132506789158952),(448,77380587521266241387331744),(450,132506654728232),(451,66498890031621131545608340),(452,689131016531525672),(453,37783101291041914310328400),(455,13209409044479287631951),(456,210015110176847),(458,6247705145133200958469876819853316),(460,14905527693099577851948),(463,224854020571180),(467,402911105641748519751984099627510366617606),(469,52231903109164),(470,1744948),(489,119860794826897),(490,77380144799411771429888153),(491,68010120926460533521055879),(493,10330505473188882989061),(494,115464960054614850911510548),(497,8892253978219376681096),(499,14094924821460748320806),(503,1612345298226110534),(505,15385147575053326917677),(507,465557455315002485479525575704118275940377),(509,14757823148216879308818),(520,207266062803009),(521,8120967233),(522,4650170931352864449880342329170961495587463209),(526,115465550363939856924000292),(529,4612100396326712680468),(531,1040453574143418569),(532,4612122919274396745760),(540,37783027504065619404734508),(543,114859316620756205881958445),(548,136904835670056),(549,7748722305302890963079159634968596),(552,1711436584253612092),(553,1860040528415645746),(554,1697919188838514735),(556,105011750051934),(557,7139717694814353968346341965135904),(558,7708108024104677745792057365340192),(560,132506789404712),(561,1387137824704372755),(571,6896266878941755256873348539400196),(572,1071983720276877513),(573,9445818456958974992544),(574,210014909112367),(576,14832804046),(578,27203708975707365537128454),(580,128108608430120),(581,9150666052578913615913),(583,940933566386332928225162371080),(585,1876020),(589,1787969185918410761),(594,1585329197751590944),(597,188022595969049),(612,106395802811728734634450969),(618,9445746397715535364256),(622,4612077878329112797237),(623,11363577191111498047513),(626,77380144799410672119767247),(627,7646748225554403584296184862687285),(628,1697925786579361840),(632,210015109783575),(634,126035018200335265584177202),(641,68727597178903),(642,544992185599729689),(644,7969862735735947329669),(646,7646748226159014099581837817479200),(648,1720437186975481921),(649,72845750557576887375790216),(650,11363433067675876794373),(652,534854476883409767271974215721),(653,563016481458995308),(654,70126220946838673564442760),(657,8302007711854148780084),(658,563016481458995301),(661,1032479775496354295908254785561),(662,8892344033167883149352),(663,93097618525725993520513029),(664,114859317192705660433113108),(665,9150634525732254580777),(666,6896821480613601838174692549230596),(673,8458014894000928654900112006651910),(677,14361501719),(679,75264524615085071063580817),(681,9445746393866841956512),(682,633898146418155660239978045480),(686,995364242964619324),(693,562997786539630617),(696,9445818439365111021713),(697,1585335794821455904),(699,562997786539687968),(700,1697925785841049653),(704,12987070839973862809632),(706,2619698892536864374823),(708,1157564208629153856),(710,1387144423317872660),(717,1878068121400131634),(721,68009936535594184767217704),(726,27381194828),(727,63477898173745781884998598458960363564),(734,544961945942671368),(735,7261795915662864304941758050148359),(738,1711436583985127484),(743,119997988989665559324074002),(745,4612231016111619702868),(748,1711436585126035516),(751,693323801554271511112816205844),(758,11806425149670294986797),(767,213856219611140),(769,216055242866692),(770,218254266122244),(771,14093875488793274425412),(772,213858904293420),(773,222652312633348),(774,224851335888900),(775,136896043286552),(776,15384967400829044949012),(777,2072676),(778,1720442135448969310),(779,534854476883409773871459901481),(780,3547445),(781,1860048775423705126),(782,6247229764068414440926157362839558),(783,76473450434699700238286993),(785,3547409),(787,2662677),(790,391859901187923993),(792,3209972179399069605907),(793,3547417),(794,3318043),(796,208924121595996),(797,3547423),(800,3252517),(802,11363487112520941248532),(803,141304223629408),(805,3252519),(807,3350823),(810,544961945942654984),(812,3547433),(813,14363033721),(814,216060075294796),(815,217707194990636),(816,222105241501740),(817,544968543817842708),(818,7969822190145161576488),(822,3350833),(823,222657145061452),(825,8782538393676266190182704407060498),(826,633901471333153050184327233708),(828,33853465129440271045009424),(830,1720443784045010991),(832,119998505633616958197014537),(833,1720442135448633391),(834,1015895),(835,7748766871445798781374069129822252),(839,4612235513113841410093),(841,633901772789673521972333158453),(842,3547457),(843,77379554359467530467352616),(845,3252549),(846,871594420360442074197576564761),(847,3318085),(849,14094924823110016024646),(852,3318087),(859,1657386790648520749),(860,218259904036963),(861,217709342736460),(862,25636356155),(864,3318097),(865,3318109),(869,8892371098750474723463),(870,762589200042650530362150666244),(871,1711436584052023349),(872,299603554801585439161433923604),(873,141303956250688),(875,193520556802080),(876,7707625168251068809559891589423157),(883,762589200042650530363560067078),(884,4612194980714644938793),(885,3542193746401240399948),(887,13578406981846893895725),(890,66524816048160),(898,14647106647829904506884),(901,1139534415212847257),(903,15385071001765033975876),(908,3383655),(918,7139717694815128776633433838682144),(926,3481969),(941,31131979875570177766735876),(959,1720437186572705854),(960,4612194978517433884692),(962,6896712542192339286123809593303060),(973,11363757328498919055401),(980,33854018585804027250196524),(982,1080943079768596521),(987,1837530776884428881),(992,9445746381770670342318),(993,12987016787981905371153),(1029,4095641104608263618604),(1046,12618036870511105556559),(1048,210015110283326),(1050,114860497212371975625351241),(1052,3416421),(1054,28412966809682178847457300),(1055,28412966809682178847457288),(1056,3800466176181677662233),(1058,3383639),(1060,3416445),(1063,37783433323428041827393568),(1067,3383679),(1071,14094969864054763257903),(1075,68727597809758),(1076,13577312605488041173069),(1078,210015110283311),(1080,33854018585810625662386222),(1091,3416405),(1093,106115288473640),(1095,101709120864280),(1096,37480722248663321169739820),(1098,3514721),(1103,210015110414430),(1105,10268876852),(1108,126035128835757662777286697),(1114,119307279958088),(1117,10330613552982870097937),(1118,9445854494551952662712),(1125,1585320401255964704),(1126,3320765255823988736044),(1130,101715093651496),(1133,139104395829441),(1141,7231862348606625349765),(1142,12953329680),(1145,210013029646387),(1154,1387176308752285716),(1155,1531274456948449300),(1158,563017031751532604),(1160,117108257235078),(1163,208915598770236),(1167,1540284404713799750),(1170,123709085523984),(1174,36876406926329292692013126),(1180,1819489987679658030),(1187,125357748035653),(1193,131956697178221),(1195,3514697),(1199,12101424440460527869977),(1200,12987016787982039588881),(1203,1711436586065436741),(1205,2039860),(1207,15385147558008749203492),(1216,12101519022650443767878),(1217,14020088513050473963612),(1218,14020088513050473570349),(1219,11363577184513824161817),(1223,193520556703769),(1224,11806208974137992618001),(1225,4612230989719984799776),(1226,65289410746625098329038984),(1227,279805582297442758076450619465),(1233,89464237222577360865640473),(1237,139103254085719),(1238,68727597662268),(1239,4464575984433589985302),(1240,4464575988282216226838),(1242,68727597678654),(1244,1080990368634101844),(1246,66526292484121),(1249,15385039471619370197028),(1252,1860048775423967270),(1258,1612345298226036774),(1262,72846304040972138493558920),(1263,1261054627055607827),(1265,66524815949856),(1266,1603338098971279396),(1267,210015110225982),(1271,4575211414528975290444),(1273,99135643833552435346219033),(1276,25636380731),(1277,14647975849153043628057),(1280,1711436585461653564),(1285,68727597793372),(1286,1711436585461653596),(1287,210014908588079),(1289,193520556802073),(1291,66526963793945),(1292,7464206541841105018671076584259600),(1293,33852284393686771224117264),(1294,33853465129440271045066768),(1295,33853243727977340482420752),(1296,1040453574210543817),(1297,37480832969660160073408558),(1300,25390246441303524251942918),(1301,1878069770868924493),(1302,1711436584052072507),(1303,1612345298024325127),(1305,4612231016111485501508),(1307,108211847827261846859669536),(1308,544953148775759880),(1309,544953148775776264),(1310,1603340847884836932),(1312,1603336998922854436),(1314,33853944789819433645621292),(1315,210013029670971),(1317,544953148775776276),(1318,1071984270166909129),(1319,1612345298225651719),(1322,1441220604597854240),(1323,1022576255403432186992226877477),(1326,106114751266832),(1327,544971292261343264),(1328,68727597703230),(1330,4464440867097980248089),(1332,1022572326136232493918944673796),(1333,210014103388219),(1336,6491064345282606353390486520332313),(1340,945814603091556729632995000364),(1341,1531274456948449348),(1344,72846304000439192561197192),(1346,222657614962764),(1347,115465919339359775612452942),(1348,10330604557878713065480),(1352,981902929958609095),(1353,13134568224772871299149),(1355,4021822604766240997454),(1362,218254736023556),(1363,68727597793340),(1364,563016480049487932),(1365,14020088513050138124341),(1367,12987052816778924785727),(1370,210014103650351),(1372,37782363340203724858834988),(1373,1787975784867209222),(1376,2072696),(1377,7969822190145161560199),(1389,1603340847884836900),(1390,4612122917624860639254),(1391,68727597809726),(1397,1585329197751713809),(1401,66524815949841),(1402,66524815892497),(1403,139104060448961),(1404,1531274456545533971),(1409,118761685901462),(1411,1441187619047546897),(1413,175926222913561),(1414,1013430327178879111),(1416,563016481458937918),(1417,175926223011865),(1418,1040455223679312073),(1424,7674768869354546274440),(1425,72846340934460285912645768),(1426,9335137994716412084412),(1427,56494725369673081465992047972109565956),(1428,123160269398222),(1430,68727597621313),(1433,15385071001762416369684),(1435,108209708004949294739423238),(1437,1139543212715376833),(1438,1842018980395655174),(1440,123709689569481),(1441,14020088513049064284205),(1442,1585320401457192977),(1443,15385147558008279416877),(1445,107599010140683813456879657),(1446,72846082459332233862955144),(1449,10330469437794794242065),(1450,563016479042773062),(1451,27204004159657838140555282),(1454,1720443784515035223),(1457,12987016787981436035104),(1458,10330505479785952739345),(1459,10330352335408188260359),(1460,1040449724912705683),(1462,1837521980522930254),(1463,13134545706772720951337),(1464,13577312605485356417069),(1465,11363649242107861958661),(1466,10920936384940078211079),(1468,12618036865012607426579),(1470,14647975849153043570705),(1471,1324083581899038729),(1473,1085491219550249153),(1474,12618036865013211799574),(1478,68009936535594184767340680),(1482,4464440851152645595156),(1485,1720563081526566937),(1487,3505273228957730586668),(1490,1657386790648389669),(1491,174278633439308),(1493,812186592452325402544458235908),(1494,2140029502325107515398),(1495,2072660),(1501,11363649242107862130708),(1504,67103352950413652806238343),(1505,1697924137312157775),(1506,1540278906820091977),(1507,1000348642757232654570198564870),(1509,762601591790587523640028348420),(1511,544997683828957209),(1514,990909029500002437),(1515,188022327492633),(1516,563016480385065022),(1517,963883583378350217),(1518,10920927384338698674184),(1519,12953559092),(1531,66524815949849),(1533,1603336999258267693),(1539,1711436585126027349),(1541,10920801280799883427865),(1548,4464548955136492511252),(1549,12618036868861838041139),(1551,34156176249234388490338350),(1553,812187196989031197201966637124),(1554,11363649245956354228265),(1555,1080991469421576390),(1560,1720442134777831503),(1562,1441220604597805081),(1563,563016478237302809),(1565,12544348975607361216585),(1566,1540287703517159497),(1569,210014103412795),(1570,14020088513050138288205),(1573,10920756244804012417032),(1575,1711436585125765173),(1580,1720443784716410974),(1582,123324010913297663592710189),(1583,4575224926977527496780),(1584,4575224926977527496773),(1586,13909408048608216727629),(1588,1860048775423770686),(1590,13134969048988199067689),(1592,1612356293946564646),(1593,990909029500354713),(1594,63473172402020505893931246749171007532),(1595,4575080794195117850668),(1599,84627943648308485461057558),(1600,10330568516986596392967),(1601,544971290717618184),(1603,54500376308330998775789920149679185990),(1604,1012738319093439253095324467204),(1605,1842001386330562566),(1607,99135717629532080812924953),(1609,900786452840505366),(1610,210015110160455),(1611,1441187618913386543),(1612,14020088513049668362285),(1615,10330604569975421575193),(1616,131404458336377),(1620,118207768879236),(1621,4612231004563861577748),(1623,1769943792292634630),(1624,11363649248705133256724),(1627,12987070831176427577376),(1629,1878069770869030957),(1630,1720443783642538031),(1633,1387137825576951828),(1634,1540282755446259737),(1636,1720437186975481947),(1644,1787969185918369801),(1647,544973491284549637),(1648,544975688764145681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691860 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4363ea80090219 0x72c01580330361 0x20b45c280bf092e 0x11bc1278423132e) (w 0x1f2c1e0813d07e2 0x43608681ef0082 0x1fac077c49f01dd 0x1f343e580e5021a)) (q (w 0x8615380410042 0x20340f7846f0411 0xa9c3fd80c50012 0x10440487d50082) (w 0xa9c0c987c881cb 0x10c40b410d81ca 0x39408687fd0012 0x39615381ef0faa))) (q (q (w 0x221c4248a0d164d 0x24b43b783bf0642 0x2d7405f80c70716 0x15643c0849f008a) (w 0x183c23783f10b86 0x1043e582a703ba 0x1f343ea81ef067a 0x4f2022c02101ca)) (q (w 0x1043e687cb01de 0x1f4c010833d008a 0x1f5402182c48043 0x10e0f7813d03be) (w 0x32433240458476 0x1e84223816304ea 0x8743e340c98012 0x77c021813d0192)))) (q (q (q (w 0x1f540f78021008a 0x54c492835a8087 0x9d403e84b1132a 0x110c14a879302c6) (w 0x77c021856b0892 0x7bc02280210faa 0x840ba82c48043 0x1f4c0f787d5008a)) (q (w 0x2b7423884848043 0x7ac18d8165107a 0x127c18c80e902a2 0x8fc13887cd0fa2) (w 0x1f5401081df0012 0x842ba81a10f8a 0x1f5436981330faa 0x10ec3e440098042))) (q (q (w 0x1f1401087d50132 0xb7411740098012 0xff407d8099089a 0x15d4096833d0082) (w 0x243e280210faa 0x2609e81df0c5a 0x77c004884101b5 0x842ba87d50342)) (q (w 0x184258883e8087 0x24020854b0632 0x121c2a7404583be 0x52c21d814d0efa) (w 0x26408887c88133 0x1f5c06d87cd008a 0x77c00480211582 0x1f7a022c0430faa))))) (q (q (q (q (w 0x4b43ec827703c6 0x15d43ea8043008a 0x10e00480fb0042 0x77c030823701b5) (w 0x29e2022c0090086 0x1ddc08e8429056e 0x170c057884f0d1e 0x1f5c3188673052a)) (q (w 0x1f3c2f4817909b6 0x1f1c3e485ab117a 0x15d40ae849f03b6 0x36c3ea81df0042) (w 0x3ec1608277008a 0x1f1a04cc0090086 0x11404c87cd03c6 0x2402182c104ee))) (q (q (w 0x263ea802101f6 0x1e4a021c3610dcd 0x1f5409280098012 0x26625e8c86808b) (w 0x4f40d684dd0089 0x112057c0410f96 0x1f1a064c7cd02be 0x15740c140af815e)) (q (w 0x4f40d68045052a 0x17d405780410f96 0x1f5400480210192 0x8601b8baa8013) (w 0x1782020c1d116e1 0x22022c55f0946 0xd2a057c7d3179e 0x28ea064c31d009a)))) (q (q (q (w 0x2ec32f8cd9154a 0x17b414682150182 0xae437a89e301c6 0x242d987570d2a) (w 0x38e64f85d281b7 0x2be3c980af0f99 0x172428a8aa50585 0x179447986bd0abe)) (q (w 0x39609b81390bce 0x157c09440ef98fe 0x43609f834f01ce 0x1a7c3058021035d) (w 0x1b3c486866104aa 0x1d3442487570cb2 0x242dc875512ae 0x84462586828043))) (q (q (w 0x186431980ee8223 0x1d2c42b87530e7a 0x3be00485b90eae 0x47635b8ba504bd) (w 0x215c04380890cbd 0x1cf4062811d0e96 0x21e3ab86190ea6 0x12cc256826f1845)) (q (w 0x2a9430686ab010e 0x292c3aa895713be 0x3140838057009a 0x242d987570c66) (w 0xedc1de808e810f 0x41c0268057010e 0x1d5c31987c9018a 0x242d9874d110e)))))) (q (q (q (q (q (w 0x794126408783f2 0x221c19e87c90b4a 0x242d9874d1072 0x53c05787c50fae) (w 0x2a9a043c1f9010e 0xe1c14585ab12a6 0x23e05c8089890e 0x41c080849b0cbd)) (q (w 0x47630c8633010a 0x47405c81690111 0xcf42e1847d130a 0x215c3a688490eae) (w 0x109400485b30e96 0x1f1410f80088113 0x1a41eb40898112 0x254c2984069961a))) (q (q (w 0x37c1c3828b0b56 0x17343be823d00d2 0x240478487084a 0x1d3442487570c32) (w 0xcf43e2814d084a 0x2240a580090b66 0x1a63e58089029e 0x1d5c23e81cd0239)) (q (w 0x2bc034874b10ae 0x212404385c3130a 0x22600485b30e9a 0x19a411484e90031) (w 0x3140758085002a 0x170c4c287570c32 0x242d9874d1092 0x215c0a6847d0f92)))) (q (q (q (w 0x2bc04480690e96 0x242d980870b86 0x299200ac089029e 0x121c20682eb04ba) (w 0x3140864019884a 0x1d5c3198b95020a 0x242d9874b10ae 0x94c229406980c2)) (q (w 0x2eac01b8475035e 0x1a6c35c86050d86 0x19643a5865f0cc2 0x16cc3aa89570eae) (w 0x22605d80610012 0x1af415d81350505 0x215c3ab8291048e 0x82047c5c30e96))) (q (q (w 0x212424789850112 0x1d544ab80610e9a 0x8605d80090b66 0x2f7401b857b12bd) (w 0x12b443380211346 0xe7c302804f06c6 0x40c05d808f0cbe 0x123c07780e507b6)) (q (w 0x12ec2e18111130a 0x186432c8633015e 0x215c3a688490eae 0x1cf43aa89570e96) (w 0x18400485b30ea6 0x5600a808700d2 0x41c02680570d99 0x97a010c6190c66))))) (q (q (q (q (w 0x702026ccc303ae 0x1d3441c86ef0b4e 0x242d987530e7a 0xd0c0f0810680d3) (w 0xef42c785c909f6 0x1d5c319845508fa 0x16cc3a588570e32 0x82043c5590012)) (q (w 0x7e43e48093018a 0x16cc3a588570eae 0x21c00480db0ab2 0x1a40e6804c8043) (w 0x1d5c30c80210082 0x242d987530e7a 0x13f2010c0150ab2 0x91c034c4fb0b0a))) (q (q (w 0x21e04982590b2e 0x198c044c66f0731 0xedc1de85930b92 0x21c0e1845508fa) (w 0x1d2c42b87190c32 0x242d987570ab2 0x106020804c81b7 0x1cf43ab861901b6)) (q (w 0x156400485b30ea6 0x36e0fc87c8809b 0x840a7804d018a 0x38c5884021802a) (w 0x1d5c3198c590012 0x242d9874b10ae 0x2bc25d8021009b 0x643e54021802a)))) (q (q (q (w 0x2e406280e10f92 0x1d5c3198b95020a 0x6603080090b66 0x1d5c30c80930dcd) (w 0x10206fc74b10ae 0x31fc06d40418ab2 0x1864319801901ca 0x1cf43a588570eae)) (q (w 0x2bc00485b30ea6 0x2bc25d804d0042 0xcf40294015802a 0xd2200ac009002a) (w 0x6613386bb0e0a 0x8606285a71005 0x40a00ac0150fa5 0x1b42026c1070a06))) (q (q (w 0x7cc56f40af83e2 0x2d541a9880b119a 0x1c644228227187a 0x38e00480850632) (w 0x16643678b470d0d 0x1a0464486eb0032 0x38c35d83630182 0x18641138c3d16aa)) (q (w 0x1c643a688490eae 0xc643aa895710ae 0x16cc3a5884516f2 0x543c940198012) (w 0x38e22585e2802b 0x1af42f285c909cd 0x39615c874b10ae 0x157c0cc89071199))))))) (q (q (q (q (q (q (w 0x2141cf85ad10ce 0x91c00b40ef8012 0x215c4da8c750966 0x219a00bc5c30012) (w 0x5c15d83ab0332 0x26b455385c507fe 0x2442485c3130a 0x13c17a859a802f)) (q (w 0x1741288abb0d72 0x11f407780170522 0x1d2c42b87570c32 0x170c4c2875512ae) (w 0x3ac4438849106a 0x5e00485b90e9a 0x1f2c3eb85a70071 0x13e004833d0f9a))) (q (q (w 0x11942d289470815 0x169c3e480c50d26 0x13c25d87d70c8e 0x221c00a8575067a) (w 0x1a1400485bb0e9a 0x13c2d381fa809f 0x29a2027c7d70b4a 0x7dc43840eb87b6)) (q (w 0x227c41884690722 0x129c509898f06e6 0x215c3a688490b86 0x16dc3aa88950e96) (w 0x2d5c52b410d8012 0xa642a389168223 0x15d408687cc824b 0x1f22094c04f002a)))) (q (q (q (w 0x328407c400b8016 0xb9a07cc5fb0b16 0x1f2406280f907d6 0x17ec11f816908f6) (w 0x242db87570c66 0x15e43e2412d88c2 0x543e587d1025a 0x4a400485b7009e)) (q (w 0x17ec23d87c8825b 0x1343e28169018a 0x18cc02780150f96 0x2409485b70eae) (w 0x1a5461a812d00c2 0x2402785b70eae 0x3a425880ea809f 0x16dc3ab86330e96))) (q (q (w 0x2a5c36740eb8012 0x3ac0274129989e 0x6ca027c0150aea 0xe434e40eb82f2) (w 0x1d5444a81f90012 0x242d987570c66 0x1a4a096c7cd067a 0xcf42d387c9091a)) (q (w 0x1f5c00a82cf0012 0x32dc007412d825a 0x30c40a884a70ae6 0x1d5444a81338b86) (w 0xd4c042874b10ae 0x1d5c30c874d1092 0x4b402781358b66 0x259c07f41378012))))) (q (q (q (q (w 0x1b6207fc3bb196e 0x313c36784690222 0x173a088c2470682 0x11a40f086bb04ce) (w 0x215c61881251686 0x2ec06080c50e96 0x255c44a85c301fe 0x16cc3a688490eaa)) (q (w 0x186408881330012 0x1d2c42b8c310eae 0x170c07f80bb018a 0x21243aa8957112a) (w 0x3fe00485b30e9a 0x15d4027812d026e 0xaf456f4111802a 0xe441e641338aca))) (q (q (w 0xc740648ce116aa 0x197c360860b154a 0x255c3a588570cc2 0x2409985b30eaa) (w 0x114425981288193 0x1f32094c2910d7a 0x14ac3e441118222 0x52c231847b0302)) (q (w 0x15c2fd811d19b2 0x197c3208633009a 0x21241a980850266 0x16cc3ab86190e9a) (w 0x7243e441378012 0x1f2c2fd8137018a 0x4b402780150222 0x4d609a80088223)))) (q (q (q (w 0xbbc1b5844f0d0d 0x340c0809109b6 0x29c23183e30146 0x336412083eb0a5a) (w 0x15c0a581270c82 0x13408e865f008e 0xd4c09a87df0266 0x1d5c30c8633010a)) (q (w 0x1c643a688491072 0x242d9874b10ae 0x1f8409280c880af 0x3fc3ed85ab0252) (w 0x15c06280c10176 0x212400a85750222 0x16cc3a588570e9a 0x15e0968009009e))) (q (q (w 0x198a048c4130011 0x28e004828d048e 0x1c640a780af17ed 0x242d9874b10ae) (w 0x2eaa053c04f00ae 0x182c66c831d0186 0x2eaa057c65f0d3e 0x30e34f860b063a)) (q (w 0x1d5c31980af0cc1 0x1d544ab874b0e32 0x7c452f40af8b66 0x1d2c42b8719015e) (w 0x2c4c14680090b66 0x16cc3ab8695029e 0x2ec06080c50012 0x3fe1498b128193)))))) (q (q (q (q (q (w 0x16cc3ab86950192 0x13c02b80a70012 0x29e4d5881c80af 0x22064c27d0fad) (w 0x15e02780570a0a 0x4460b98cc31815 0x86208ecc190011 0x49e5ca8c770272)) (q (w 0xc7437386330206 0x18412186190222 0x19643a5871910ae 0x53c00485b30eae) (w 0x28ba094c009172a 0x2437386630b2e 0x215c1218127025b 0x18cc08186590222))) (q (q (w 0x18643a5871900c2 0x49e00485b30eae 0x2eac1e6835f15f1 0x1b0c0cb8cdf0c0a) (w 0xb2432f869f0d82 0x49c5b280a31272 0x4a44af8a6506de 0x1d544ab874d110e)) (q (w 0x4b408e8207172a 0x196408888570486 0x1c6403086330206 0x16cc3ab86190e96) (w 0x184319804d0012 0x15d400485b30eae 0x28e02b804f002a 0x18412189f9015d)))) (q (q (q (w 0x215c3ab86590e32 0x44600485b30e96 0x166a08ec75b0379 0x13e427b85e107f6) (w 0x14334822d0b7a 0x3143a6831d195e 0x90c08e85cb048e 0x2ec3a5871910ae)) (q (w 0x1d5c32c80610182 0x65a093c0090b66 0x1a842ff866d045a 0x8646128bab0d32) (w 0x91c093895f0982 0x1864088815b023a 0x304062875512ae 0x215c03082430176))) (q (q (w 0x1d5c32c874b0e32 0x13d2088c0090b66 0xaec35e8a6b07f6 0x172c123831d000a) (w 0x1af464585ac800b 0x257c532836f01ce 0x1d3408280af000a 0x3143aa89570c66)) (q (w 0x18412180bb0182 0x19643a5871910ae 0x1600485b30eae 0x1d6c33089a30185) (w 0x1d544ab87570cb2 0x31403080090b66 0x2992057c0bb0182 0x12b4259895f0cf2))))) (q (q (q (q (w 0x140a686bd024e 0x15d4088875512ae 0x215c0308243015e 0x1d5c32c874b0e32) (w 0x2a22002c0090b66 0x13e42f185e10276 0x95c35085931756 0x6bc56d81d11916)) (q (w 0x5cc0f48c0b16ea 0x20e430c8633000a 0x3143aa89570e9a 0x1d2c42b80610182) (w 0x242d987570cb2 0x30e1468b12800b 0x2bc0b982171815 0x1a5412180050186))) (q (q (w 0x215c38c87570cb2 0x18400485b30e96 0x15c02780150146 0xb3c26a87c8800b) (w 0x914053814b02b2 0x127c1b18019143a 0xc3198575187a 0xdbc1fb84950766)) (q (w 0xe3c3ab8619191e 0x21143aa895712be 0x16cc3a587190632 0x13c02b80050012) (w 0x6a002c793002a 0x562e18857173e 0x26200cc4db0d1d 0x26c44d78aa900de)))) (q (q (q (w 0x1d544ab80030632 0x306a00dc0090b66 0x32ac12c804f8132 0x1d5c30c80030632) (w 0x1d544ab874b108a 0x25ba02bc0090b66 0xc64095861d009e 0x1d5c30c874d0006)) (q (w 0x1d544ab874b108a 0x15c05480090b66 0xddc2ec406f8036 0x2661dd8471068e) (w 0x28e2e1843f123d 0xc1138c3d0291 0x1d2c422874d1092 0x29e14a80090b66))) (q (q (w 0x1d3442480b70d9d 0x105a057c0090b6a 0x1cb43d48c950a06 0x32f424f8b5d015e) (w 0x1d2c42b88450006 0x242d98755112a 0xacc1bc8014816f 0x6d448b89ad06c2)) (q (w 0x2bc330401590ae 0x1d2c42b8003197a 0x2332057c0090b66 0xb4436c805f0486) (w 0x1a1a061c00916aa 0x2bc06181790682 0x30f41138b550cde 0x1d5c30c86590006)))))))) (q (q (q (q (q (q (q (w 0x1c64422874d1092 0x1d544ab874b10ae 0x2be18c80090b66 0x9e4051805f05a1) (w 0x89c5aa80af0032 0x196400185c3187a 0x1d3442487570c32 0x1d544ab874b108a)) (q (w 0x6618c80090b66 0x1f443e584790f9d 0x15fc2ab805f8f8e 0x224454289610452) (w 0x1d4c39e8755112a 0x19a433080090b76 0xefc4c740af838a 0x16ec3aa8895015e))) (q (q (w 0x1d2c42b89f90012 0x1f2a057c0090b76 0x1f1c3eb87cd06a2 0x2ad2057c0af0187) (w 0x1d2c42b8111894e 0x2bc2b080090b76 0x1edc2c140af8186 0x39c080411d983e)) (q (w 0x97c0bf86cd02a2 0x1d5c30c863318ee 0x27e4093c0090b76 0x16ec057874b10ae) (w 0xc404d41298012 0x1f0c02480b306f6 0x1edc08e822902b6 0x1d5c3118633119a)))) (q (q (q (w 0x1d4c39e8755112a 0x714334839f0b76 0x115c01481428063 0x54450980e7020a) (w 0x198430580310932 0x22543ab863b0c66 0x27e4018c5bb0eaa 0x157c09480c10176)) (q (w 0x14057874b10ae 0x49a04dc0090b76 0x1d5c30c8259048e 0x15fa059c0090b76) (w 0x166c3e1822909c6 0x2a1405589ef0cd6 0x172c12b85e10932 0x21a43a68031048e))) (q (q (w 0x30406287530e7a 0x225404980b30176 0x215c3ab86190eaa 0xc600485bb0e96) (w 0x1144b082811431 0xc425183b90efe 0x22543a588570136 0x16ec3a9873d0eaa)) (q (w 0xc600280af0012 0x2dcc102827311e5 0x215c3a687570c32 0x26e00485bb0e96) (w 0x18cc080802b1471 0x412055c5bb0eae 0xa655281410052 0xc601880050185))))) (q (q (q (q (w 0x20e429d8a930af9 0x2ce3a9873d0e9a 0x186412c84b30111 0x22600485bb0eae) (w 0x2843e484270fa1 0x12540598089018a 0x164c2c785c90bce 0x158423e82bd0f96)) (q (w 0x1405780310386 0x242dd874b10ae 0x2d0428e40318f8a 0xae404d8aa48113) (w 0x1634319810100be 0x242dd87570c32 0x26e0a7855f0aae 0x2a942f180111209))) (q (q (w 0x18cc0808a390572 0x1d2c42b87570c32 0x26c0a780090b76 0x1d5c30c858d0cbe) (w 0xa2008c0090b76 0x197c20e802981ba 0x2c4c15c828d04aa 0x6fc31a860b00be)) (q (w 0x1d5c31d86330d2a 0x1d2c42b874d1072 0x4406080bb0b76 0x179a02fc14f0012) (w 0x18ec31982b90052 0x215c2ab8c430eae 0x53c00485bb0e96 0x198432f86350c16)))) (q (q (q (w 0x2ec02f85571886 0x1d2c42b80110182 0x22008c0090b76 0xc4008821517ee) (w 0xad432f4011800a 0x5444fc81011472 0x221c3ab86190c66 0x16ec3a588570e9a)) (q (w 0x92a014c0c50012 0x28e405585670026 0x54450989df0222 0x1d5c30c86330052) (w 0x1d2c42b874d110e 0x3142dd8755112a 0xc3a014c0db0012 0x1f14181823f059e))) (q (q (w 0x1f3421680d307ca 0x1f4423087c7065a 0x143e980290f96 0x11c64140298022) (w 0x8458a8b410a3a 0x20a440788190912 0x28e2010c0090fea 0x3140a7810100ca)) (q (w 0x1a543fc85a70fd6 0x221c3ab86190c66 0xc600485bb0e9a 0x2fdc10681c70f99) (w 0xc43eb84610012 0x2443e887cb0042 0x460148011000a 0x179c08885930159)))))) (q (q (q (q (q (w 0x293425385570bc2 0x1d2c42b87570c32 0x4634280108043 0x82014c0050f8d) (w 0x1f4400485b70912 0x5a45a082e48043 0x1f1458a8af70be6 0x7343e880210f9a)) (q (w 0x1d5c34a85a701fe 0x2400880290b6e 0x8613e80118fae 0x4401086851025) (w 0x8601981aa8023 0x3143a6817b0c25 0xe4c088865e8063 0x263c26489fb143e))) (q (q (w 0x11b4233815113f2 0x1f2406288bb0062 0x215c3ab8633000a 0x16dc3aa88950e96) (w 0x1145d340318012 0x892019c467053a 0x1044018c5a70062 0x242db80290022)) (q (w 0x187c1118802808b 0x10b424681671616 0x29c202fc7fd0f06 0x163402f8065829e) (w 0x169c30c869516a6 0x242db87570c66 0x41401082608137 0x16c0ac82211322)))) (q (q (q (w 0x26c06280bb00be 0xa401885a7008a 0x1d5c34a86330cb2 0x8600480110b6e) (w 0xa615c8b0700bd 0x97c0ec8b330f9d 0x169c3e480c50b4a 0x1d5c3a6861902e6)) (q (w 0x8400880090b6e 0x191403240118fae 0xdd4019402189be 0x184412f8593048e) (w 0x18643a6825b060a 0x16dc3a588570eae 0x322018c0c50012 0x10404340118022))) (q (q (w 0x215c38c87570c32 0x15643a9873d0e96 0x129466483708067 0x54450984a7131e) (w 0x193c35282d8808b 0x1e142368b6d0cba 0x184c26d88cb146e 0x1d3444387570c66)) (q (w 0x1d5444a874b0e32 0x54406280090b6e 0x442d380050f92 0xff4022405f8d0a) (w 0x1d5444a874b10ae 0x19600480110b6e 0x2eec0f882471435 0x28a41d38bfb1176))))) (q (q (q (q (w 0x118c56d83770a86 0x5e45b784db16ea 0x18cc03285ab0f9e 0x20e43ab86190cb2) (w 0x1d2c42b87190e9a 0x4402f83fd0b6e 0x112032c009000a 0x1d5444a874b10ae)) (q (w 0x11600480110b6e 0x165c0d483170cc5 0x18cc2868b63020e 0x22543a688870eae) (w 0x16dc3a9873d0eaa 0x5e406285590012 0xefc18b408782ee 0x221c049821108aa))) (q (q (w 0x1cf43a588570e9a 0x185204dc5590ea6 0x198c0e98593097e 0x5e40bb80870136) (w 0x11406280410062 0x1d2c42b87570c32 0x16dc3a687530e7a 0x4402f840f0012)) (q (w 0x91c13f4031800a 0x2eec599825f05ee 0x314309817916de 0x1d5c30c80310f92) (w 0x242db874d1072 0x324008805f00ca 0x73c3e340318122 0x11dc0318986808b)))) (q (q (q (w 0x2c429a405f818a 0x190c2ff869f017a 0x17e062805f0c7a 0xfbc1cb8ab503a9) (w 0x114c63085cb1016 0x101c08b859b02fa 0x2c42318af904b2 0x1d5c30c80c50492)) (q (w 0x215c38c874d110e 0x136c00485b70e96 0xd7c25983dc80c7 0x1bb435282d90ac6) (w 0x182c30286030c9a 0x2ac009805f00c6 0x18cc0628101020e 0x1d3444387570c32))) (q (q (w 0x16dc3a588570e32 0x16fc4ea40638012 0x1e1a032c0c5006a 0x8e40e3858b07d2) (w 0x24c132855704f6 0x16241bf8bcb17f6 0x18643e380330fa6 0x215c3a688390eae)) (q (w 0x38a019c4db0e96 0x1940198565057a 0x18c0a6861304d6 0x186431980c5081e) (w 0x1c643a688870eae 0x1f242db874b10ae 0xce13e8009008a 0x15940ca82bd07cd))))))) (q (q (q (q (q (q (w 0x97c123826480c7 0x31430981791776 0x186413e80450f92 0x18c3a688390eae) (w 0x16d43a5871910ae 0x8aa019c0090066 0x14415c8b0b0c36 0x158c1914045820e)) (q (w 0x112028c069166e 0x1a540008bad029e 0x16340e286690c66 0x16d43a587570c32) (w 0x2d9c27f40458012 0x9243058035145e 0x18f402283950b2e 0x1c6431986610c12))) (q (q (w 0x1d5c30c858d0e96 0x2fda022c0090b6a 0x1d5c30c80451986 0x142022c0090b6a) (w 0x71432486610d52 0x18e022803280a3 0x16ba034c11f1029 0x26e428884b30526)) (q (w 0x2c4c1458b251006 0x12342d387ff0572 0x1a54279806300d2 0x1d2c42b87190eae) (w 0xcc20780090b6a 0x40c01689d480c7 0x1c643ab8633006a 0x32c40288a4f0e96)))) (q (q (q (w 0x1c643ab86190b1a 0xcc2da874b081e 0x13aa016c4db0012 0x95434f89e505f6) (w 0x30458984db1272 0x1d5c34a8063005a 0x242da874d1072 0x1400880310066)) (q (w 0x1c640f88bf6805b 0x242da874b10ae 0x1466588050806b 0x137c02284db00ca) (w 0x103c01a802d018a 0x18cc00280310066 0x1d2c38c87570c32 0xb600480110b6a))) (q (q (w 0x1d5c30c858d00a1 0x242da874b0e32 0x169c3fd405189b6 0x18e0048033137a) (w 0xd4022806500a1 0xb40318003018a 0x1d5c3a586330e32 0xc401980090b6a)) (q (w 0x17a016c0050022 0x40408380130056 0x34c0144035818a 0x1d5c34a87cd0f8e) (w 0xa601980090b6a 0x18cc34a86190041 0xcc3ab8029018a 0xb406480090b6a))))) (q (q (q (q (w 0x4600280110062 0x15940ca8c710bc1 0x186402080de8043 0x15643a9873d0eae) (w 0x4600887d68053 0x26142c085731199 0x5444fc84a508fa 0x1d3442485c3021a)) (q (w 0x1d5444a874b10ae 0xb600480110b6e 0x8f403d83d31641 0xd4c0248c8a8063) (w 0x3c07e8363143e 0x27e42b9847118b2 0x54450b84a7131e 0x186431985c31862))) (q (q (w 0x215c3a688490eae 0x16dc3aa88950e96 0x14008802d0012 0x1d5c30c8352805b) (w 0x14ba019c74d1092 0xfcc5a14041850e 0x3dc3a640459092 0x259c2a28a3c8093)) (q (w 0x1f2c06987c880a3 0x1ec018814680bf 0x1f443be8489162a 0x5343e287cb085a) (w 0x186444380350296 0x1d5c3a680490c66 0x1f343e3805f0b6e 0x1401680110012)))) (q (q (q (w 0x8fc07c87d08063 0x1f341bf83e50f8a 0x1401887d30f8e 0xc601680110012) (w 0x215c4c283ab0c29 0x1d343a58c651092 0x242ac8b110b6a 0x13c451c40358b86)) (q (w 0x27540c040498206 0xd6c17583110c22 0x11c0098b7f1646 0x221c06283e506fe) (w 0x197c320864b0092 0x1c6442b842d010a 0x1f2c09986330c32 0xcc3ab874d0e96))) (q (q (w 0x1f1c02f80c50b6e 0xc401a87d30f9a 0xb40088009000a 0x28cc100865a8027) (w 0x23341908967150e 0x198464a87350c16 0x33140208187073e 0x16541fc82bb057a)) (q (w 0x2f5c4f384b10b32 0x1864074840f0b86 0x18cc42b874d1092 0x1d2c42284ab0eae) (w 0x4400980090b6e 0xb661b80088027 0x1402009c0110026 0x51455c8c950ac6)))))) (q (q (q (q (q (w 0x2a043f18133034e 0x13402380550096 0x221c3198033085a 0x1d2c42b87190e9a) (w 0x16dc3ab8619010a 0xc61f28009018a 0x17ec2ef81690211 0x10b43e983e50062)) (q (w 0x16dc3ab8633018a 0x11cc05e40318012 0x198407780550096 0x214018847d009a) (w 0x18cc30c888710ae 0xcc3ab874d0e96 0x1f2c02f80c50b6e 0x170c0048013005a))) (q (q (w 0xb600287c70022 0x129c50f805b01f9 0x11c43ab863308d2 0x22544c78391142e) (w 0x16dc3a588570eaa 0x243e681210012 0x440168013000a 0xc614a8042805b)) (q (w 0x7fc0468255122d 0x1cd41908c81150e 0xe7c64a86a90c16 0xaf4662879b0cc2) (w 0x10414383f90576 0x279c25884ab1736 0x18cc2e180e917ae 0x21243ab86190cb2)))) (q (q (q (w 0x1d2c42b88450e9a 0x22019c0090b6e 0x1401940418cb6 0x1601680130022) (w 0x19644548a410829 0x1d3441c87570c32 0x5e42db874b108a 0x154c08440118012)) (q (w 0x143c9401382d2 0x1394098836a800b 0x17bc05a848d0542 0xce1208b4c805b) (w 0x1552021c16f013d 0x17ec2d18697031e 0xe140164049847e 0x15e400284310fae))) (q (q (w 0x12016c0090b6a 0x1f12025c7c501ae 0x12a026c7d70e16 0x1224044402d805a) (w 0xb43e9404b80fa 0xb63e687d10f96 0x20e44e18a4118bd 0x12e58a804a80ab)) (q (w 0x1df459e8213178d 0x23ac35586a9005e 0xc2c4c08c23069a 0x22c06a83b302e2) (w 0x43c268805500e6 0x39424a84b3095a 0x12343e487c7128e 0x1f5c3e785a702c6))))) (q (q (q (q (w 0x1d5c30c86950862 0x15e43aa89570e9a 0x12c01680090b6a 0xbe00287cb0fa2) (w 0xd543e48097070d 0x313c42f84650516 0x5bc4c18a011786 0x223c3e287cf12a6)) (q (w 0x14025843101f6 0x1cf43a588570aea 0x21242e189850ea6 0x12e00485b50e9a) (w 0x13202ac88b00d5 0x1f2c002802f0096 0x168c006404b805a 0x19944dc80f101e6))) (q (q (w 0xa4414c856106aa 0x2a9c28d874d1786 0x2421885750b6a 0x14e42e1888b02de) (w 0x1f8c002870b104e 0xb4017804b103e 0x16d2016c7cd0f96 0x1da017c0090af2)) (q (w 0x12e00485b50af2 0x223c3e2816f00d5 0x16e002843101f6 0x16a02ac0550009) (w 0x1f3401687cb0096 0x15dc019812e805b 0x27741958385012a 0x1421e807d0d96)))) (q (q (q (w 0x49400a4033852a 0xa5401987cf0f8e 0x255c3ab86950e96 0x16d43a688490eaa) (w 0x1f5c004802d0f9a 0x103c32d87d30b4e 0x1f1200ac009005a 0x3ec44787cd0092)) (q (w 0x5432d87d3000a 0x56004802d081e 0xbe2d3802f0fad 0x2e34488819f0371) (w 0x1f424487c50b46 0x3ec004888f00a6 0xb401780050f9a 0xb400187c9002a))) (q (q (w 0x14c3e940038012 0xe2d58002802b 0x46200ac0150011 0xbe002811501a2) (w 0xb420780030081 0x13cc04880038fa2 0x95c09582588067 0x107a024c00501f6)) (q (w 0x5840db404b8856 0x16e01987c480a7 0x127c004845905bd 0xcc44784f30006) (w 0x140b0823f01f6 0xb542c5405f80b6 0x2f6c1d783a30416 0x6ec2b6819d0a16))))))))) (q (q (q (q (q (q (q (w 0x223c207805f053e 0x118400280fb0066 0x5600a805b047e 0x223c00a807d00a5) (w 0x16c00280fb0066 0x15200ac5a70fae 0x543e5405582c2 0x16e2158054802b)) (q (w 0x1401987c5002a 0x22019c041002b 0x222c284404186ce 0x1224196837d0082) (w 0xe421a82e300fa 0x13cc00180150066 0xb3200ac0050012 0x295422e899308b6))) (q (q (w 0x1864424889502ae 0x1d5c3a687550d2a 0x5400187f30b6e 0x32a019c2950012) (w 0x40158bab0c4e 0x13c02240018152 0x15c000806f0092 0x3ec18c801b0132)) (q (w 0x21243ab8619000a 0x255c3a588450e9a 0x600485b70eaa 0x89c2a38c3d1199) (w 0x2aac52387c70002 0xdcc3e282950066 0x211442b8895197a 0x1d343a587551092)))) (q (q (q (w 0x241fe849f0b6e 0x29c3e340018b86 0x1f5c00080030f8a 0x30f432e40018b4e) (w 0x2d540fe88450c92 0x219c18c874b0ac6 0x127c3e887c70b66 0x324a00ac0150012)) (q (w 0x5bc21e802f01c2 0x2400a80030f9a 0x1f5c00280011116 0x2cb43e240018b4e) (w 0x222c02940038012 0x14000807d0006 0x240c487cb0192 0x23c165839e8003))) (q (q (w 0x170c15c86f50b5a 0x1d5c34a82950012 0x1f2a001c74d1092 0xc4da40018002) (w 0x2aac4d683790572 0x21242e1867d052a 0x1d2c42b802d0e9a 0x24000840f0b6a)) (q (w 0x1f4c323806c8007 0xecc22a40158f9a 0x310c24a858509a2 0x1444634861b0bda) (w 0x12340b180150ab2 0xb43ab86950572 0x103c2da874b10ae 0x43e684310012))))) (q (q (q (q (w 0x1f1402087d7000a 0x10400187c4802b 0x10d402a4003802a 0x1200ac001000a) (w 0xe200dc00100aa 0x4004801500b6 0x6a00ac003000a 0xc00a87cd0862)) (q (w 0x2ca2000c001000a 0xc1c5ea8357074a 0x1f32001c32d084e 0x83c64b40158082) (w 0x432286e70002 0x1457a83088037 0x3400480010b62 0x68c08a8ac301e2))) (q (q (w 0x10c400480010b62 0xae002801502c6 0x1eb40048af30ef9 0xdac3eb83810bde) (w 0x464033803b096a 0x58c21885b10346 0x6c14580f303da 0x191400680270062)) (q (w 0x18643a588570d2a 0x2400085b50eae 0x2e400280cd01aa 0x563e280150056) (w 0x108200dc0750469 0x2943e4402781e6 0x32a2015c5ab0012 0xf44581835700ea)))) (q (q (q (w 0x10d463984810652 0x2a44289402d800a 0x195424182ad008e 0x1f5c51188db1676) (w 0x5401687c900fe 0x27e42ba8005086a 0x42da874b10ae 0xbac1bb85370012)) (q (w 0x5e45b78adb0042 0x20e401587cf094e 0x1d2c42b87190e9a 0x8600480010b6a) (w 0x2fc59e8c5d0eb5 0x1d4c39e8029018e 0x15640888001006a 0x272438c86a3006e))) (q (q (w 0x215c25386150b92 0xd43eb8baf0e96 0xb0401087d313f2 0x16d43a58857002a) (w 0x863e687d10012 0x9e1968435004d 0x80c1ac82ad0045 0xe3460f40238a2e)) (q (w 0xaf41758a7b0e1e 0x62c0128465055a 0x1c0418233083a 0x2bac3e7877d02f2) (w 0x35401187d3007a 0x1fc3eb82a502c2 0x1f343e484a713f2 0x20e444380150582)))))) (q (q (q (q (q (w 0x22543a588570e9a 0xcb400085b50eaa 0x6c5b4800d0006 0x2421a8021004e) (w 0x5406b8003800a 0xd43e8400d800a 0x1c2c3eb800d0fa6 0x6e00a80050006)) (q (w 0xa143e7895318d9 0xb04026800d007a 0x20e40028435002a 0x2400085b50e9a) (w 0xc00d8b151682 0xc00580088007 0x1f5c3e685a70017 0x541608005009a))) (q (q (w 0x10e45228638801b 0x54160827901d6 0x173441c87570cb2 0x1f4409989f9006a) (w 0x2d143a58857113e 0x1d5444a84a706e6 0x42da874d1092 0x1f1c004800d0b86)) (q (w 0x14cc33a401b8006 0x32a42d5809d000e 0x6c02381130236 0x3642ab877d14ba) (w 0x129c44f8b4502c2 0x215c00a85b1000a 0x16d43aa88950e96 0x1f4c2e680030f8e)))) (q (q (q (w 0x24000800d006a 0x10c3e640078fa2 0x1f4c00a8005000e 0x1e3e8800d006a) (w 0x1400580d70f99 0x10ac003401b802a 0x3401a87d30036 0x44a003c7d1000a)) (q (w 0x2444581804b003e 0x15c200fc42b066e 0x185c04087d30516 0x1c43e7811b013a) (w 0x36400f8ca90b56 0x10ac157877d11da 0x2c53084a7168a 0x1d3400a80050976))) (q (q (w 0x42da8755112a 0xc3e38009000e 0x27c00d400b801a 0x56002801502de) (w 0x1d3400dc0ed0401 0x3400480010b6a 0x543e980050862 0x7c00b87c8803f)) (q (w 0x2c3e680150fa6 0x1f1c00384f30002 0x324001c00d0006 0x1f1428c8200800f) (w 0x1402087cd087a 0x2e00380090002 0x6345a184690335 0x400c80b70146))))) (q (q (q (q (w 0x21243ab86190cb2 0x32f42e188450e9a 0xf2a006c74b10ae 0x1b5c360839102aa) (w 0xd042e88661155e 0x5e4008812502da 0xdcc0068201116a 0x1f3465e8bd9093e)) (q (w 0x21243ab8619000a 0x22543a588570e9a 0x2400085b50eaa 0x170c00187cb07fa) (w 0x16645e2400d800e 0x1cbc32f85690f36 0x186432c801900b2 0x227c43688450eae))) (q (q (w 0x1d2c42b88310576 0x4600480010b6a 0x12540088b830f8d 0x1400685fb07aa) (w 0xc3e5800b000e 0x16402e400b8fa6 0x2d2c37481f5116a 0x196425082010c2e)) (q (w 0x21143a688390eae 0x16d43a9873d0e96 0x1f2c00383fd0002 0x2400287cd0016) (w 0x10f400d400d8006 0x14003800b001a 0x2400085b50e9a 0x24001865a8003)))) (q (q (q (w 0xe24980018002 0x612002c0010759 0x44b540078002 0x2e000801c8013) (w 0x1f22006c4130fa9 0x45ef4011800a 0x5e0008122802b 0x42a00cc0011145)) (q (w 0x446a401b8002 0x7e0008262803b 0xb5a000c0010a45 0x26d456f828f052e) (w 0x8443304021836a 0x243ea40238436 0x1f3400687c4804b 0xb0400b800a801b))) (q (q (w 0x3600487cd001a 0x62200bc0030f9d 0x1e41c44027800a 0x640b180011782) (w 0x26d424a8431003a 0x6003800d0572 0x12b401080511199 0x2b7c4da8a0f073a)) (q (w 0x215c41c82b913c6 0x1d5c34a8a550e96 0x16d43a688491932 0x196a00cc0170b86) (w 0x106a000c0050002 0x151407a87d10666 0x11fc5058a2d06d6 0xfac0f384d108ca))))))) (q (q (q (q (q (w 0x26d40b184950efa 0x1d5c34a82b9160e 0x212464c874b10ae 0x5c2e185b50e9a) (w 0x1c3e9800d0862 0x1e4c002865b0002 0x62000c00b004a 0x660038001029e)) (q (w 0x2df450e401d8f8a 0x30ec4f986070d76 0x5406787c08043 0x8fc00f85fb02d2) (w 0x4a00ac01d001a 0x342fd83e5085a 0x1f1c17880208027 0x28ac00e80150026))) (q (q (w 0x215c4ab8011000e 0x1d2c3aa8633110e 0x12ec2da87570e9a 0x1f2c00b8001001a) (w 0x3112000c0250fa6 0x1af400740138a8a 0x215c42284b10956 0x32ec00085b70e96)) (q (w 0x20e426d8051044e 0x1d2c2e1874d1092 0x3e00080170b6e 0x331435e886d007d) (w 0x5600084b11736 0x2f5c00a85951975 0x215c422874d001e 0x5c00085b70e96)))) (q (q (q (w 0x63428000801f 0x400780190015 0x1f22000c0090faa 0x157c14782971572) (w 0x146c55380050ac2 0x15d43ea89531416 0x2400180070002 0x15642928016801f)) (q (w 0x1f1200ac0070002 0x12dc6134019801e 0x15d4244832d1442 0x1f44006842d0002) (w 0x1f1c00d8010803b 0x5c2da874d003a 0x400a8019003e 0x3c0054011800e))) (q (q (w 0xf2401185828017 0x134424a8b7d0d7a 0xcf42168b151682 0x3e000800d0976) (w 0x1844f9857b0321 0x1b24007848b0f8e 0x301c163865d0cde 0x140b487c90026)) (q (w 0x15d4006851b0fa2 0x1d5c32c86330b62 0x1d544ab874b10ae 0x2f0c0d287530e7a) (w 0x283423285c30a72 0x1c2dc874d1092 0x5c00580190002 0x1f2c01280030022))))) (w 0x487d5004e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h27 h28 h44 h52 h58 h59 h63 h64 h78 h91 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2691860 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4117,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1159 85),Z2135,Z3318⟩,⟨(R (R Z269 u5 5) u14 14),(R u21 Z1462 21),(R u78 Z2362 78),Z3601⟩,⟨(R (R Z588 u28 28) u44 44),Z1749,(R (R Z2619 u52 52) u59 59),Z3763⟩,⟨(R Z906 u17 17),(R u101 Z1934 101),(R (R Z2884 u52 52) u64 64),Z3906⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4144,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1199,(R (R Z2220 u105 105) u123 123),Z3372⟩,⟨Z403,(R u78 Z1536 78),(R u15 Z2389 15),Z3641⟩,⟨(R u78 Z651 78),Z1785,Z2684,Z3792⟩,⟨(R (R Z983 u81 81) u91 91),Z1983,(R u122 (R u121 Z2975 121) 122),Z3933⟩⟩,⟨⟨(R u65 Z128 65),Z1227,Z2264,Z3491⟩,⟨Z473,Z1606,Z2444,Z3670⟩,⟨(R u15 Z745 15),Z1822,Z2768,Z3831⟩,⟨(R u21 Z1046 21),Z2028,(R Z3103 u123 123),Z4047⟩⟩,⟨⟨Z161,(R Z1335 u89 89),(R u101 Z2311 101),Z3524⟩,⟨Z512,Z1654,Z2547,Z3721⟩,⟨(R u78 Z815 78),(R u37 Z1879 37),(R u63 Z2815 63),Z3875⟩,⟨(R u85 Z1107 85),Z2052,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4124,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1170 85),(R Z2142 u58 58),Z3323⟩,⟨(R u78 Z288 78),(R u85 Z1487 85),Z2369,Z3613⟩,⟨Z597,Z1754,(R (R Z2642 u113 113) u123 123),Z3773⟩,⟨Z929,(R u101 Z1939 101),Z2909,Z3910⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4163,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1203,Z2252,Z3432⟩,⟨(R u1 Z408 1),(R u78 Z1542 78),(R u63 Z2394 63),Z3649⟩,⟨(R u78 Z714 78),Z1796,Z2690,Z3817⟩,⟨Z1001,(R u101 Z1988 101),(R u122 (R u121 Z2979 121) 122),Z4017⟩⟩,⟨⟨Z146,(R u57 Z1245 57),Z2269,Z3500⟩,⟨(R Z480 u14 14),Z1620,(R Z2459 u64 64),Z3690⟩,⟨(R u15 Z749 15),(R (R Z1842 u44 44) u52 52),(R Z2776 u53 53),Z3854⟩,⟨(R u85 Z1062 85),Z2033,(R u63 (R u57 Z3117 57) 63),(R (R Z4054 u27 27) u91 91)⟩⟩,⟨⟨Z173,Z1434,Z2332,Z3546⟩,⟨(R u15 Z519 15),Z1658,(R (R Z2562 u52 52) u58 58),Z3735⟩,⟨(R u78 Z819 78),(R u101 Z1895 101),(R Z2829 u53 53),Z3879⟩,⟨(R u85 Z1112 85),Z2056,Z3301,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4130,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1189,(R (R Z2191 u44 44) u59 59),Z3331⟩,⟨Z333,Z1507,(R u78 Z2375 78),Z3617⟩,⟨Z612,Z1765,Z2675,Z3778⟩,⟨Z936,(R u37 Z1960 37),(R u57 Z2924 57),Z3923⟩⟩,⟨⟨(R u1 Z99 1),Z1215,Z2256,Z3437⟩,⟨(R u1 Z421 1),(R u15 Z1556 15),(R u63 (R u15 Z2401 15) 63),Z3654⟩,⟨(R u78 Z723 78),Z1801,Z2696,Z3823⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1998 101),Z3052,(R (R Z4034 u27 27) u91 91)⟩⟩,⟨⟨Z152,Z1294,(R u37 Z2278 37),Z3508⟩,⟨Z489,(R (R Z1631 u28 28) u64 64),Z2483,Z3708⟩,⟨(R u15 Z784 15),Z1851,Z2793,Z3861⟩,⟨(R u21 Z1078 21),Z2043,Z3178,(R (R Z4058 u27 27) u91 91)⟩⟩,⟨⟨Z178,Z1438,Z2343,Z3563⟩,⟨Z542,Z1726,(R Z2590 u113 113),Z3747⟩,⟨Z883,(R u37 Z1907 37),(R (R Z2856 u117 117) u127 127),Z3883⟩,⟨(R u21 Z1133 21),(R u57 Z2067 57),Z3305,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4137,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1194,Z2214,Z3339⟩,⟨Z363,Z1518,(R u63 Z2385 63),Z3632⟩,⟨Z616,Z1773,Z2680,Z3784⟩,⟨(R (R Z957 u17 17) u27 27),(R u37 Z1970 37),(R u57 Z2928 57),Z3929⟩⟩,⟨⟨(R u65 Z115 65),Z1221,Z2260,Z3460⟩,⟨Z459,(R u63 (R u15 Z1563 15) 63),(R (R Z2432 u79 79) u127 127),Z3663⟩,⟨(R u15 Z731 15),(R Z1813 u97 97),Z2764,Z3827⟩,⟨Z1039,Z2019,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4040⟩⟩,⟨⟨Z157,(R (R Z1311 u28 28) u58 58),(R u37 Z2287 37),Z3515⟩,⟨(R u78 Z498 78),Z1645,Z2487,Z3715⟩,⟨Z794,Z1868,(R u63 Z2811 63),Z3866⟩,⟨(R u21 Z1085 21),Z2048,(R Z3182 u64 64),Z4067⟩⟩,⟨⟨Z185,(R Z1442 u91 91),(R Z2354 u14 14),Z3569⟩,⟨(R (R Z563 u79 79) u91 91),Z1732,Z2613,Z3759⟩,⟨Z898,(R u37 Z1913 37),Z2863,Z3895⟩,⟨(R u21 Z1145 21),(R u57 Z2080 57),Z3309,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4120,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1166 85),(R (R Z2138 u44 44) u58 58),Z3319⟩,⟨(R u78 Z284 78),Z1470,(R u78 Z2365 78),Z3602⟩,⟨(R (R Z589 u28 28) u44 44),Z1750,Z2630,Z3764⟩,⟨(R Z908 u17 17),(R u101 Z1936 101),(R (R Z2885 u52 52) u64 64),Z3907⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4146,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1200,(R (R Z2222 u105 105) u123 123),Z3399⟩,⟨Z404,(R u78 Z1538 78),(R u63 Z2390 63),Z3642⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1787 u33 33),Z2685,Z3810⟩,⟨Z989,(R u101 Z1985 101),(R u122 (R u121 Z2976 121) 122),Z3936⟩⟩,⟨⟨(R u65 Z129 65),Z1228,Z2266,Z3495⟩,⟨Z474,Z1608,(R (R Z2456 u44 44) u64 64),Z3680⟩,⟨(R u15 Z746 15),Z1825,Z2769,Z3832⟩,⟨(R u21 Z1050 21),Z2029,(R u63 (R u57 Z3106 57) 63),Z4048⟩⟩,⟨⟨Z162,Z1431,(R (R Z2325 u105 105) u125 125),Z3525⟩,⟨(R u15 Z513 15),Z1655,Z2548,Z3722⟩,⟨(R u78 Z816 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u63 Z2823 63),Z3876⟩,⟨(R u85 Z1108 85),Z2053,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4125,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1180,(R (R Z2143 u44 44) u58 58),Z3325⟩,⟨(R u78 Z291 78),Z1500,(R u78 Z2370 78),Z3614⟩,⟨Z599,(R Z1759 u97 97),(R Z2643 u113 113),Z3774⟩,⟨(R Z931 u81 81),(R u101 Z1941 101),Z2910,Z3911⟩⟩,⟨⟨(R u1 Z90 1),Z1205,Z2253,Z3433⟩,⟨(R u1 Z415 1),(R u78 Z1543 78),(R u15 Z2395 15),Z3651⟩,⟨(R u78 Z718 78),Z1797,Z2691,Z3818⟩,⟨(R Z1010 u28 28),(R u101 Z1995 101),(R u122 (R u121 Z2980 121) 122),(R (R Z4018 u27 27) u91 91)⟩⟩,⟨⟨Z149,(R (R Z1256 u17 17) u27 27),Z2270,Z3501⟩,⟨(R Z481 u14 14),(R (R Z1628 u28 28) u64 64),(R (R Z2460 u44 44) u64 64),Z3694⟩,⟨Z777,(R (R Z1843 u44 44) u52 52),(R Z2777 u53 53),Z3858⟩,⟨(R u85 Z1066 85),Z2034,(R u63 (R u57 Z3118 57) 63),(R (R Z4055 u27 27) u91 91)⟩⟩,⟨⟨Z175,Z1435,Z2335,Z3550⟩,⟨Z521,Z1712,(R (R Z2563 u52 52) u58 58),Z3742⟩,⟨Z820,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2838,Z3880⟩,⟨Z1129,Z2057,Z3302,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4131,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1190,(R (R Z2193 u44 44) u59 59),Z3333⟩,⟨Z336,Z1511,Z2376,Z3618⟩,⟨Z613,Z1770,Z2676,Z3780⟩,⟨Z942,(R u37 Z1961 37),(R u57 Z2925 57),(R (R Z3924 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z102 1),Z1216,Z2257,Z3439⟩,⟨(R u65 Z434 65),(R u63 Z1557 63),(R u63 (R u15 Z2402 15) 63),Z3656⟩,⟨(R u15 Z727 15),Z1808,Z2697,Z3824⟩,⟨(R (R Z1015 u28 28) u52 52),Z2011,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4035⟩⟩,⟨⟨Z154,Z1296,(R u37 Z2281 37),Z3509⟩,⟨(R u78 Z492 78),(R (R Z1632 u28 28) u64 64),Z2484,Z3710⟩,⟨(R u15 Z785 15),Z1862,(R Z2802 u117 117),Z3862⟩,⟨(R u21 Z1080 21),Z2044,(R (R Z3179 u58 58) u64 64),(R (R Z4061 u27 27) u91 91)⟩⟩,⟨⟨Z181,Z1439,Z2346,Z3564⟩,⟨Z547,Z1727,Z2594,Z3749⟩,⟨Z894,(R u37 Z1908 37),(R (R Z2858 u117 117) u127 127),Z3884⟩,⟨(R u21 Z1140 21),(R u57 Z2070 57),Z3306,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4138,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1195,(R (R Z2217 u105 105) u123 123),Z3341⟩,⟨Z375,(R Z1521 u14 14),(R u15 Z2386 15),Z3635⟩,⟨Z617,Z1774,Z2681,Z3786⟩,⟨(R (R Z962 u17 17) u27 27),(R u37 Z1971 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3930⟩⟩,⟨⟨(R u65 Z116 65),Z1222,Z2261,Z3467⟩,⟨Z462,(R u63 (R u15 Z1569 15) 63),Z2435,Z3665⟩,⟨(R u15 Z734 15),(R Z1814 u97 97),Z2765,Z3828⟩,⟨Z1040,Z2022,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4041⟩⟩,⟨⟨Z158,(R (R Z1312 u28 28) u58 58),(R u37 Z2291 37),Z3517⟩,⟨Z499,Z1649,(R u57 Z2490 57),Z3716⟩,⟨Z795,Z1869,Z2812,Z3868⟩,⟨Z1102,Z2049,(R Z3183 u58 58),Z4068⟩⟩,⟨⟨Z186,Z1447,Z2356,Z3570⟩,⟨Z565,(R Z1734 u33 33),(R (R Z2615 u52 52) u59 59),Z3760⟩,⟨Z899,(R u37 Z1914 37),Z2869,Z3901⟩,⟨(R u85 Z1156 85),(R Z2086 u33 33),Z3310,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4121,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1167 85),(R (R Z2140 u44 44) u58 58),Z3321⟩,⟨Z285,(R u85 Z1475 85),Z2366,Z3603⟩,⟨(R (R Z590 u28 28) u44 44),Z1752,Z2639,Z3765⟩,⟨Z923,(R u101 Z1937 101),Z2906,Z3908⟩⟩,⟨⟨⟨Z87,Z4150,Z87,Z87⟩,Z1201,Z2250,Z3412⟩,⟨Z405,Z1539,(R u15 Z2391 15),Z3644⟩,⟨(R u78 Z698 78),(R Z1788 u33 33),Z2687,Z3811⟩,⟨Z990,(R u101 Z1986 101),(R u122 (R u121 Z2977 121) 122),Z3937⟩⟩,⟨⟨(R u65 Z130 65),Z1230,Z2267,Z3496⟩,⟨Z475,Z1609,(R Z2457 u44 44),Z3684⟩,⟨(R u15 Z747 15),Z1831,Z2770,Z3833⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2030,(R u57 Z3111 57),(R (R Z4050 u27 27) u91 91)⟩⟩,⟨⟨Z164,Z1432,Z2329,Z3534⟩,⟨Z516,Z1656,Z2551,Z3724⟩,⟨(R u78 Z817 78),(R u101 Z1889 101),(R u63 Z2824 63),Z3877⟩,⟨(R u85 Z1109 85),Z2054,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4126,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1182,(R Z2165 u105 105),Z3327⟩,⟨(R Z296 u69 69),Z1501,(R u78 Z2371 78),Z3615⟩,⟨Z610,(R Z1761 u97 97),(R (R Z2644 u113 113) u123 123),Z3775⟩,⟨(R Z932 u81 81),Z1958,Z2911,Z3914⟩⟩,⟨⟨(R u1 Z91 1),Z1206,Z2254,Z3434⟩,⟨(R u1 Z417 1),(R u78 Z1546 78),(R u63 (R u15 Z2398 15) 63),Z3652⟩,⟨(R u78 Z719 78),Z1799,Z2692,Z3820⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1996 101),(R u122 (R u121 Z2981 121) 122),Z4019⟩⟩,⟨⟨Z150,Z1288,Z2271,Z3505⟩,⟨(R u78 Z486 78),(R (R Z1629 u28 28) u64 64),(R (R Z2461 u44 44) u64 64),Z3703⟩,⟨(R u15 Z782 15),(R (R Z1844 u44 44) u52 52),(R Z2778 u53 53),Z3859⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2035,Z3158,(R (R Z4056 u27 27) u91 91)⟩⟩,⟨⟨Z176,Z1436,Z2340,Z3551⟩,⟨(R u15 Z525 15),Z1723,(R (R Z2565 u52 52) u58 58),Z3745⟩,⟨Z821,Z1905,Z2839,Z3881⟩,⟨(R u21 Z1130 21),Z2058,Z3303,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4133,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1191,(R (R Z2194 u44 44) u59 59),Z3335⟩,⟨(R (R Z352 u69 69) u79 79),Z1513,Z2382,Z3619⟩,⟨Z614,Z1771,Z2678,Z3782⟩,⟨Z943,(R u37 Z1962 37),(R u57 Z2926 57),Z3925⟩⟩,⟨⟨(R u1 Z103 1),Z1217,Z2258,Z3447⟩,⟨(R u65 Z443 65),(R u15 Z1561 15),Z2409,Z3658⟩,⟨(R u15 Z728 15),Z1809,Z2699,Z3825⟩,⟨Z1027,Z2016,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4038⟩⟩,⟨⟨Z155,Z1305,(R u37 Z2284 37),Z3512⟩,⟨(R u78 Z496 78),Z1636,Z2485,Z3712⟩,⟨(R u15 Z786 15),Z1865,(R Z2804 u117 117),Z3863⟩,⟨(R u21 Z1081 21),Z2045,(R (R Z3180 u58 58) u64 64),(R (R Z4062 u27 27) u91 91)⟩⟩,⟨⟨Z182,Z1440,(R Z2351 u14 14),Z3566⟩,⟨(R (R Z559 u79 79) u91 91),Z1728,Z2606,Z3756⟩,⟨Z896,(R u37 Z1910 37),Z2859,Z3885⟩,⟨(R u21 Z1142 21),(R u57 Z2074 57),Z3307,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4139,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1196,(R Z2218 u105 105),Z3351⟩,⟨Z400,(R Z1524 u14 14),Z2387,Z3637⟩,⟨(R (R Z643 u5 5) u14 14),Z1775,Z2682,Z3787⟩,⟨Z969,(R u37 Z1972 37),(R u122 (R u121 Z2973 121) 122),Z3931⟩⟩,⟨⟨(R u65 Z117 65),Z1225,Z2262,Z3488⟩,⟨Z463,(R u63 (R u15 Z1573 15) 63),Z2437,Z3666⟩,⟨(R u15 Z736 15),Z1818,Z2766,Z3829⟩,⟨Z1041,Z2023,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4042⟩⟩,⟨⟨Z159,(R Z1313 u58 58),Z2299,Z3519⟩,⟨Z500,Z1650,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3718⟩,⟨Z796,Z1870,Z2813,Z3873⟩,⟨(R u85 Z1104 85),Z2050,(R (R Z3184 u58 58) u64 64),Z4069⟩⟩,⟨⟨Z187,(R u21 Z1449 21),Z2358,Z3596⟩,⟨Z566,(R Z1735 u33 33),(R (R Z2616 u52 52) u59 59),Z3761⟩,⟨Z901,(R u101 Z1932 101),(R (R Z2880 u52 52) u64 64),(R (R Z3902 u27 27) u91 91)⟩,⟨(R u85 Z1157 85),Z2117,(R Z3314 u127 127),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4122,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1168 85),(R (R Z2141 u44 44) u58 58),Z3322⟩,⟨(R u78 Z287 78),(R u85 Z1481 85),(R u78 Z2368 78),Z3604⟩,⟨(R (R Z591 u28 28) u44 44),Z1753,(R (R Z2641 u113 113) u123 123),Z3769⟩,⟨Z924,(R u101 Z1938 101),Z2907,Z3909⟩⟩,⟨⟨⟨Z88,Z4152,Z88,Z88⟩,Z1202,Z2251,Z3420⟩,⟨Z406,(R u78 Z1540 78),(R u63 (R u15 Z2392 15) 63),Z3645⟩,⟨(R u78 Z700 78),(R Z1791 u33 33),Z2688,Z3816⟩,⟨Z992,(R u101 Z1987 101),(R u122 (R u121 Z2978 121) 122),Z3938⟩⟩,⟨⟨Z141,(R u57 Z1242 57),Z2268,Z3498⟩,⟨Z479,Z1614,(R (R Z2458 u44 44) u64 64),Z3689⟩,⟨(R u15 Z748 15),(R (R Z1839 u44 44) u52 52),Z2771,Z3835⟩,⟨(R u85 Z1060 85),Z2031,(R u57 Z3112 57),(R (R Z4053 u27 27) u91 91)⟩⟩,⟨⟨Z172,Z1433,Z2330,Z3545⟩,⟨(R u15 Z517 15),Z1657,Z2560,Z3733⟩,⟨(R u78 Z818 78),(R u101 Z1891 101),(R u63 Z2826 63),Z3878⟩,⟨(R u85 Z1111 85),Z2055,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4129,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1187,Z2170,Z3328⟩,⟨Z300,Z1504,(R u78 Z2373 78),Z3616⟩,⟨Z611,(R Z1763 u97 97),Z2674,Z3776⟩,⟨(R Z934 u81 81),(R u37 Z1959 37),(R u57 Z2923 57),Z3916⟩⟩,⟨⟨(R u1 Z92 1),Z1213,Z2255,Z3436⟩,⟨(R u1 Z420 1),Z1553,(R u63 Z2399 63),Z3653⟩,⟨(R u78 Z720 78),Z1800,Z2693,Z3821⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1997 101),(R u122 (R u121 Z2982 121) 122),Z4024⟩⟩,⟨⟨Z151,Z1293,Z2276,Z3506⟩,⟨Z488,(R Z1630 u64 64),Z2482,Z3707⟩,⟨(R u15 Z783 15),Z1845,Z2790,Z3860⟩,⟨(R u21 Z1077 21),Z2042,Z3166,(R (R Z4057 u27 27) u91 91)⟩⟩,⟨⟨Z177,Z1437,Z2341,Z3557⟩,⟨(R u15 Z530 15),Z1724,(R (R Z2567 u52 52) u58 58),Z3746⟩,⟨Z822,(R u37 Z1906 37),(R (R Z2853 u117 117) u127 127),Z3882⟩,⟨(R u21 Z1131 21),Z2060,Z3304,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4134,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1193,(R (R Z2195 u44 44) u59 59),Z3337⟩,⟨Z359,Z1515,Z2383,Z3620⟩,⟨Z615,Z1772,Z2679,Z3783⟩,⟨Z946,(R u37 Z1969 37),(R u57 Z2927 57),Z3928⟩⟩,⟨⟨(R u1 Z104 1),Z1219,Z2259,Z3449⟩,⟨(R (R Z455 u89 89) u105 105),(R u63 Z1562 63),Z2413,Z3661⟩,⟨(R u15 Z730 15),Z1811,Z2753,Z3826⟩,⟨Z1037,Z2017,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4039⟩⟩,⟨⟨Z156,(R (R Z1310 u28 28) u58 58),(R u37 Z2285 37),Z3514⟩,⟨(R u78 Z497 78),Z1637,Z2486,Z3713⟩,⟨(R u15 Z787 15),Z1866,Z2806,Z3864⟩,⟨(R u21 Z1083 21),Z2046,(R (R Z3181 u58 58) u64 64),(R (R Z4063 u27 27) u91 91)⟩⟩,⟨⟨Z184,(R Z1441 u91 91),(R Z2353 u14 14),Z3568⟩,⟨(R (R Z561 u79 79) u91 91),Z1729,Z2610,Z3758⟩,⟨Z897,(R u37 Z1911 37),Z2862,Z3886⟩,⟨(R u21 Z1144 21),(R u57 Z2076 57),Z3308,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4141,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1197,(R (R Z2219 u105 105) u123 123),Z3352⟩,⟨Z401,(R u78 Z1529 78),(R u63 Z2388 63),Z3639⟩,⟨(R u78 Z650 78),Z1782,Z2683,Z3789⟩,⟨Z972,(R u37 Z1974 37),(R u122 (R u121 Z2974 121) 122),Z3932⟩⟩,⟨⟨(R u65 Z118 65),Z1226,Z2263,Z3489⟩,⟨Z469,(R (R (R Z1605 u79 79) u91 91) u127 127),Z2439,Z3668⟩,⟨(R u15 Z743 15),Z1819,Z2767,Z3830⟩,⟨(R u21 Z1044 21),Z2025,(R u122 Z3091 122),Z4046⟩⟩,⟨⟨Z160,(R (R Z1314 u28 28) u58 58),(R u101 Z2304 101),Z3521⟩,⟨(R u78 Z503 78),Z1653,Z2541,Z3719⟩,⟨(R u78 Z814 78),(R u37 Z1873 37),(R u63 Z2814 63),Z3874⟩,⟨(R u85 Z1106 85),Z2051,(R Z3208 u125 125),Z4070⟩⟩,⟨⟨Z191,(R u21 Z1458 21),(R u78 Z2359 78),Z3598⟩,⟨Z576,(R Z1737 u33 33),(R (R Z2618 u52 52) u59 59),Z3762⟩,⟨Z903,(R u101 Z1933 101),(R (R Z2881 u52 52) u64 64),Z3903⟩,⟨(R u85 Z1158 85),Z2124,Z3317,Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
