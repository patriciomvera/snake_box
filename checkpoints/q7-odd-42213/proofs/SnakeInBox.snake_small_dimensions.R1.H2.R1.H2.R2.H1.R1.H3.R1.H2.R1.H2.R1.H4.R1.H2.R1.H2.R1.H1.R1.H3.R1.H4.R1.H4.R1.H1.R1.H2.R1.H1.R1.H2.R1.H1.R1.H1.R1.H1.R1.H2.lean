import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 132504104607913) (lf 51682885648406) (lf 3350935)) (node (lf 3422724115) (lf 4362592315) (lf 53332690001999) (lf 3211631)) (node (lf 6509830173) (lf 56629748359175) (lf 128108608659625) (lf 123157516910646)) (node (lf 8560118009301034123400) (lf 4058707078566841466894) (lf 1007733) (lf 8560118009301034123400))) (node (node (lf 10000343173) (lf 522446697188851732) (lf 6376087635) (lf 3162407)) (node (lf 10182836931262867980292) (lf 140200686117051) (lf 140202833862863) (lf 1474612)) (node (lf 29140078370853) (lf 40136939708425) (lf 62129722466349) (lf 125357748158536)) (node (lf 11611185293) (lf 44535388905489) (lf 8389566549) (lf 11611185293))) (node (node (lf 10134560903) (lf 855785096552431766) (lf 68725987057741) (lf 3227973)) (node (lf 5838921751) (lf 869299194305052832) (lf 8302034753247350751392) (lf 109961632350236)) (node (lf 125906229436549) (lf 647245) (lf 1957999) (lf 131956697071716)) (node (lf 12819243183) (lf 132506252353741) (lf 8523833403) (lf 12819243183))) (node (node (lf 900799099506311300) (lf 106115557187765) (lf 123709890928845) (lf 3211601)) (node (lf 103914654638235) (lf 117111747322053) (lf 129757943210180) (lf 138549740404776)) (node (lf 100617059377319) (lf 3984911095072614285324) (lf 1144046262788341934) (lf 100617059377319)) (node (lf 62126769446957) (lf 522468140014780484) (lf 139104060407996) (lf 62126769446957)))) (node (node (node (lf 1106053) (lf 3691421747) (lf 14967038103) (lf 3326217)) (node (lf 3025491222364862709779) (lf 69823350956087) (lf 6510338127) (lf 3342703)) (node (lf 35736342732817) (lf 12027736546106405347334) (lf 132506789388489) (lf 138550679928886)) (node (lf 163831125229612) (lf 16040714439) (lf 1007715) (lf 163831125229612))) (node (node (lf 11074183301) (lf 101167217803412) (lf 14967070875) (lf 3326247)) (node (lf 117110136283283) (lf 1144019321196298414) (lf 53332690051105) (lf 1736788)) (node (lf 55528088969221) (lf 43985364615176) (lf 13429734148748914294828) (lf 139651399532616)) (node (lf 15906218125) (lf 62128917192777) (lf 7852433461) (lf 15906218125))) (node (node (lf 13355901063) (lf 106115288703145) (lf 51132995575837) (lf 3162439)) (node (lf 1946378259) (lf 46734412161093) (lf 1013430876934635680) (lf 126454307012636)) (node (lf 1368103) (lf 1695949) (lf 69826572574799) (lf 138553901154406)) (node (lf 16040452239) (lf 132506252353681) (lf 68727732019293) (lf 16040452239))) (node (node (lf 5301739535) (lf 139100906021021) (lf 123709890863261) (lf 3178845)) (node (lf 6375612443) (lf 125907571875973) (lf 1062977070777794724) (lf 109963242962996)) (node (lf 1035927981531652230) (lf 15906480325) (lf 62129789829200) (lf 1035927981531652230)) (node (lf 62126769446929) (lf 121510599237781) (lf 69827176546398) (lf 62126769446929)))) (node (node (node (lf 1409359877) (lf 3691405331) (lf 123709622509769) (lf 3326229)) (node (lf 1220629) (lf 4228341815) (lf 8523604059) (lf 3342715)) (node (lf 10625756967207516209168) (lf 127008023060679) (lf 1049465172316979368) (lf 117660629778496)) (node (lf 12483674284) (lf 8781650092566125265038) (lf 811059) (lf 12483674284))) (node (node (lf 1543577607) (lf 34638307680295) (lf 68725987057755) (lf 3309867)) (node (lf 117110136283269) (lf 35738289045536) (lf 436900847076114464) (lf 1884262)) (node (lf 10773132750418941878276) (lf 128107668906181) (lf 132507057823917) (lf 139652204838996)) (node (lf 3288719375) (lf 101553901283135817486237712) (lf 1892567) (lf 3288719375))) (node (node (lf 40134925950981) (lf 4228341811) (lf 105181121531399715726917660) (lf 3342663)) (node (lf 102265051635858) (lf 46734143692805) (lf 59930162520133) (lf 100066832859176)) (node (lf 30239321546759) (lf 1679437) (lf 13503521126143398363182) (lf 139654889193596)) (node (lf 62125695688745) (lf 5704933395) (lf 68727664967772) (lf 62125695688745))) (node (node (lf 26940249612297) (lf 106115557073053) (lf 139103053717661) (lf 3318163)) (node (lf 4228079639) (lf 1026932878649892996) (lf 56631493189671) (lf 126455917625396)) (node (lf 26940786663433) (lf 5436465223) (lf 132507192107241) (lf 26940786663433)) (node (lf 132503030849705) (lf 118761551593620) (lf 140203706269886) (lf 132503030849705)))) (node (node (node (lf 2483200005) (lf 29140480991253) (lf 123159866687688) (lf 3227941)) (node (lf 29139004465157) (lf 69823216672815) (lf 8523604047) (lf 98965710602256)) (node (lf 123708011454609) (lf 1035945575462789254) (lf 62129722662989) (lf 131954281152576)) (node (lf 7315234853) (lf 62128917192783) (lf 958565) (lf 7315234853))) (node (node (lf 2617434119) (lf 34088551858198) (lf 68725718605853) (lf 3326257)) (node (lf 5838659603) (lf 106115288670369) (lf 123710025212065) (lf 92369446043676)) (node (lf 99517145063557) (lf 8560226109437932765320) (lf 139104127590573) (lf 125359358771296)) (node (lf 7449468967) (lf 132506252353743) (lf 8523849851) (lf 7449468967))) (node (node (lf 110510650499207) (lf 549473243359494170) (lf 123709890977949) (lf 3260747)) (node (lf 51129505521685) (lf 55531042021381) (lf 522476937181675556) (lf 123156577386536)) (node (lf 56628540137479) (lf 6241755205) (lf 140203907735759) (lf 56628540137479)) (node (lf 35737416605737) (lf 12470404365078758055954) (lf 139104127525053) (lf 35737416605737))) (node (node (lf 7674638256168252850312) (lf 139100905971869) (lf 1826911) (lf 3178861)) (node (lf 279240770828025870) (lf 56630151028807) (lf 56631426072614) (lf 105565330604086)) (node (lf 26391030824968) (lf 7449731143) (lf 1085498367919587504) (lf 26391030824968)) (node (lf 132503030833321) (lf 52232641470487) (lf 3227907) (lf 132503030833321))))) (node (node (node (node (lf 155653) (lf 132503030800529) (lf 47834259308566) (lf 3178761)) (node (lf 1812127763) (lf 69823350956091) (lf 69825498701911) (lf 3244399)) (node (lf 4362346513) (lf 56630687948871) (lf 132506789404873) (lf 125356540198966)) (node (lf 8560118009301034107016) (lf 14027448519) (lf 958563) (lf 8560118009301034107016))) (node (node (lf 11074084997) (lf 63775231475732) (lf 8255168603) (lf 3211559)) (node (lf 10182981046450943836164) (lf 106115691372719) (lf 1008928926708973774) (lf 1490998)) (node (lf 55528357437477) (lf 43985364631620) (lf 68726792429645) (lf 126457259802696)) (node (lf 15906218149) (lf 62128917192781) (lf 8389566517) (lf 15906218149))) (node (node (lf 11208302727) (lf 106115288719541) (lf 53332555702301) (lf 3260741)) (node (lf 47832446984199) (lf 869299194036617376) (lf 1013431976714764448) (lf 116558702215196)) (node (lf 810742502202318980) (lf 745549) (lf 69826572574823) (lf 138553766936676)) (node (lf 16040468655) (lf 132506252353737) (lf 8255135803) (lf 16040468655))) (node (node (lf 24740957921293) (lf 106115557187741) (lf 139103322218709) (lf 3293521)) (node (lf 8117414157133615890572) (lf 125907840344261) (lf 129757943210148) (lf 139649252048936)) (node (lf 96218610196615) (lf 14027432133) (lf 1080995317645164718) (lf 96218610196615)) (node (lf 35737416572945) (lf 522468140014780436) (lf 139104060407996) (lf 35737416572945)))) (node (node (node (lf 1204357) (lf 3959857203) (lf 999917878962077846) (lf 3178773)) (node (lf 10134659219) (lf 4362592303) (lf 8523620447) (lf 3252619)) (node (lf 53328528777233) (lf 12027736550504854511622) (lf 132506789388457) (lf 139650191573046)) (node (lf 1433773) (lf 16040845519) (lf 1007699) (lf 1433773))) (node (node (lf 13221666949) (lf 103366241058964) (lf 122060556427418) (lf 3162411)) (node (lf 99516339626117) (lf 1581121) (lf 53332689952801) (lf 1753174)) (node (lf 29140078338053) (lf 114912455614661) (lf 13429788193594314162220) (lf 117661971955796)) (node (lf 1433647) (lf 53331750363153) (lf 2089191) (lf 1433647))) (node (node (lf 13356032135) (lf 101717040857256) (lf 68725718556701) (lf 3211591)) (node (lf 3959660571) (lf 55530505183301) (lf 6913040483) (lf 131951865233436)) (node (lf 30239724216359) (lf 1794253) (lf 69826572574767) (lf 139653412798566)) (node (lf 1450033) (lf 8855378520966094717072) (lf 68727329366109) (lf 1450033))) (node (node (lf 113809185431687) (lf 106115557138605) (lf 139103322218653) (lf 3244381)) (node (lf 4228128791) (lf 125908377247941) (lf 1892455) (lf 117659824472116)) (node (lf 1384489) (lf 15906611405) (lf 62129789829168) (lf 1384489)) (node (lf 91882494582086001678942224) (lf 121510330671253) (lf 69827176546366) (lf 91882494582086001678942224)))) (node (node (node (lf 2483101701) (lf 3959840787) (lf 123709622493385) (lf 3326235)) (node (lf 29139004465171) (lf 69823216705591) (lf 69825364418639) (lf 1179664)) (node (lf 106113677893777) (lf 118210990497927) (lf 1080992019110232232) (lf 123158187999296)) (node (lf 1417261) (lf 1712209) (lf 679987) (lf 1417261))) (node (node (lf 2617319431) (lf 34638307680279) (lf 53332555816989) (lf 3326251)) (node (lf 810733704834072708) (lf 4362469408) (lf 53332622934048) (lf 1966192)) (node (lf 10773348923201055662084) (lf 128107668971721) (lf 139104396091597) (lf 123159664394326)) (node (lf 7449485359) (lf 101553901350691461298487312) (lf 1892535) (lf 7449485359))) (node (node (lf 40134926016521) (lf 4228341787) (lf 105181121517887267174711324) (lf 3162443)) (node (lf 1286173) (lf 55530236715013) (lf 59930162520101) (lf 105564391079976)) (node (lf 56628540153895) (lf 5436448837) (lf 13503584177088541343790) (lf 56628540153895)) (node (lf 35737416622097) (lf 6107619411) (lf 68727664902236) (lf 35737416622097))) (node (node (lf 2951695242168969052172) (lf 139101174472877) (lf 139103053652125) (lf 3162467)) (node (lf 6375563287) (lf 1026937276964839556) (lf 61029808136231) (lf 131953475846196)) (node (lf 26391030841380) (lf 6376005711) (lf 132507057856689) (lf 26391030841380)) (node (lf 106114751783057) (lf 120960574849172) (lf 3162371) (lf 106114751783057)))) (node (node (node (lf 4630683653) (lf 29140413874196) (lf 1794139) (lf 3260709)) (node (lf 46731190509573) (lf 8523341879) (lf 123710025195735) (lf 125353990062096)) (node (lf 105563922071696) (lf 1035945575865442438) (lf 62129722662957) (lf 139650862661696)) (node (lf 486415151055273996) (lf 62127843434513) (lf 958549) (lf 486415151055273996))) (node (node (lf 4764917767) (lf 30239925518358) (lf 53332555767885) (lf 3309875)) (node (lf 47832446984211) (lf 7121298999747529801888) (lf 123709890961617) (lf 98966515908636)) (node (lf 125906229469349) (lf 8560262138234951729288) (lf 1080994217999302828) (lf 126458870415456)) (node (lf 4228243471) (lf 123709085573265) (lf 8389615707) (lf 4228243471))) (node (node (lf 110512261111943) (lf 12819341499) (lf 139103053766869) (lf 3293515)) (node (lf 144131132739452940) (lf 11953868503918762827780) (lf 522473088689405988) (lf 125355600674856)) (node (lf 10846928735012546469894) (lf 7315497029) (lf 140203907735727) (lf 10846928735012546469894)) (node (lf 26941055115281) (lf 1744981) (lf 16980476124) (lf 26941055115281))) (node (node (lf 7674638256168252833928) (lf 139100905906333) (lf 53332690034775) (lf 3244397)) (node (lf 423372451980984334) (lf 43435608825863) (lf 60480052314150) (lf 109963377180726)) (node (lf 101716168319113) (lf 5302181903) (lf 1085498367919390896) (lf 101716168319113)) (node (lf 106114751766673) (lf 47834326425623) (lf 3252619) (lf 106114751766673))))) (node (node (node (node (lf 155655) (lf 132504104607889) (lf 51682885550102) (lf 3211529)) (node (lf 3422740499) (lf 35738356211759) (lf 6510338135) (lf 3285391)) (node (lf 6509830161) (lf 56630687883271) (lf 132506789404841) (lf 126456051843126)) (node (lf 385069) (lf 14966989007) (lf 958547) (lf 385069))) (node (node (lf 13221568645) (lf 103366442524836) (lf 4501428942933745877018) (lf 3227943)) (node (lf 99516339626131) (lf 140200686117047) (lf 1843297) (lf 1572928)) (node (lf 29139809902597) (lf 40136872591368) (lf 68726792429613) (lf 131954818023496)) (node (lf 12684992653) (lf 53331750395921) (lf 7852564565) (lf 12684992653))) (node (node (lf 13355786375) (lf 101717107974313) (lf 68725987057693) (lf 3293509)) (node (lf 100065692762246) (lf 869298094524989600) (lf 1013431976714698912) (lf 123155772080156)) (node (lf 1026915284316102788) (lf 745551) (lf 62129856897103) (lf 139653278580836)) (node (lf 16040452263) (lf 123709085524113) (lf 13946306041455445753914) (lf 16040452263))) (node (node (lf 42333143965709) (lf 139101174472891) (lf 123709890928797) (lf 3342673)) (node (lf 2214813719) (lf 125908377215173) (lf 127558718357668) (lf 100067638165556)) (node (lf 100616656707719) (lf 15906513101) (lf 1974385) (lf 100616656707719)) (node (lf 62126769446953) (lf 522464291522641940) (lf 2089087) (lf 62126769446953)))) (node (node (node (lf 1204359) (lf 3557187603) (lf 123709622509781) (lf 3227925)) (node (lf 10403094675) (lf 69823350956079) (lf 69825364451415) (lf 3187075)) (node (lf 53330676293661) (lf 118211393167559) (lf 128108474212521) (lf 109964048269376)) (node (lf 1532077) (lf 14966972559) (lf 1007667) (lf 1532077))) (node (node (lf 13221798021) (lf 846777897163456660) (lf 1810525) (lf 3195179)) (node (lf 117108525670533) (lf 4362584112) (lf 53332555735073) (lf 1835104)) (node (lf 55528894341157) (lf 128107132035271) (lf 13429788191944442740780) (lf 123159530176596)) (node (lf 3288719399) (lf 62127843385361) (lf 2089175) (lf 3288719399))) (node (node (lf 1122313) (lf 105565532897448) (lf 68725718491165) (lf 3227975)) (node (lf 6107144219) (lf 42336097181701) (lf 194620404039779) (lf 139648446742556)) (node (lf 25841275035655) (lf 1794255) (lf 69826438291535) (lf 138554572243056)) (node (lf 35737416622121) (lf 5839167571) (lf 563017031416119388) (lf 35737416622121))) (node (node (lf 113811198713999) (lf 106115557138589) (lf 139103053717709) (lf 3277149)) (node (lf 6375612439) (lf 125908377182341) (lf 61029808365639) (lf 123157382692916)) (node (lf 26940786663461) (lf 15906480269) (lf 62129789599792) (lf 26940786663461)) (node (lf 91882494649641645491191824) (lf 120960776315076) (lf 69827176415294) (lf 91882494649641645491191824)))) (node (node (node (lf 4630585349) (lf 11289668611578937106450) (lf 123159866687700) (lf 3326241)) (node (lf 46731190509587) (lf 8523341883) (lf 6376054863) (lf 85771570872336)) (node (lf 123705863938193) (lf 127007083520135) (lf 1941613) (lf 125357211287616)) (node (lf 3288703013) (lf 53331750412361) (lf 549502932790951986) (lf 3288703013))) (node (node (lf 4764803079) (lf 34638307581975) (lf 68725718605909) (lf 3178801)) (node (lf 1237015) (lf 106115557171361) (lf 53332622835744) (lf 2064508)) (node (lf 10773348927599370608644) (lf 8560262142083443769540) (lf 139104396091565) (lf 138552827412566)) (node (lf 4228243495) (lf 123709085573321) (lf 1761463) (lf 4228243495))) (node (node (lf 9740061023700435124228) (lf 8254906427) (lf 123709890978005) (lf 3195211)) (node (lf 18143888236565) (lf 55531042086981) (lf 59930162274341) (lf 109962437656616)) (node (lf 56627600613383) (lf 6241787981) (lf 13503584176538181550126) (lf 56627600613383)) (node (lf 62126769446959) (lf 5839151123) (lf 563017031416119388) (lf 62126769446959))) (node (node (lf 7674638247921714299016) (lf 139101174472861) (lf 8265136760400524181660) (lf 3228003)) (node (lf 6375858199) (lf 1630279) (lf 60480052543558) (lf 138550545711156)) (node (lf 22542538801160) (lf 7449747535) (lf 132507057660081) (lf 22542538801160)) (node (lf 132504104607919) (lf 990910679573102740) (lf 3187075) (lf 132504104607919)))) (node (node (node (lf 4630814725) (lf 63775231590436) (lf 6376104027) (lf 3309861)) (node (lf 46732801187861) (lf 8523341871) (lf 140202833862875) (lf 1277980)) (node (lf 123156108116112) (lf 1646665) (lf 68727060930637) (lf 116561655005256)) (node (lf 15906250925) (lf 53331750395977) (lf 958517) (lf 15906250925))) (node (node (lf 4765048839) (lf 34088551759894) (lf 68725987057749) (lf 3350935)) (node (lf 3691175943) (lf 869299194305118384) (lf 123709890961569) (lf 100066027552796)) (node (lf 125905424130181) (lf 8560262142083443769480) (lf 1135039063399170220) (lf 139653010145376)) (node (lf 7449600047) (lf 123709085556937) (lf 8389615675) (lf 7449600047))) (node (node (lf 110512261111941) (lf 12685107355) (lf 121510733455517) (lf 3342667)) (node (lf 414348759850500108) (lf 11953940561512800755716) (lf 522476937181429796) (lf 126455112319016)) (node (lf 10847144907794660253702) (lf 5167947789) (lf 132507191861423) (lf 10847144907794660253702)) (node (lf 62125695672361) (lf 51132995624981) (lf 16980476092) (lf 62125695672361))) (node (node (lf 1543675923) (lf 1564735) (lf 69825498701915) (lf 3309933)) (node (lf 1318945) (lf 56630687899719) (lf 132506789404901) (lf 116560447045686)) (node (lf 6789194545579406164104) (lf 7449862223) (lf 1085498367650955440) (lf 6789194545579406164104)) (node (lf 132504104607917) (lf 52232641372183) (lf 3293443) (lf 132504104607917))))) (node (node (node (node (lf 141838207991812) (lf 8855234388183685070992) (lf 423386199232135190) (lf 3227913)) (node (lf 5570224147) (lf 4362592311) (lf 69825498701903) (lf 3309935)) (node (lf 6510092321) (lf 12027664488512367419398) (lf 128108608430249) (lf 131953610063926)) (node (lf 483373) (lf 16040730831) (lf 958515) (lf 483373))) (node (node (lf 11074117765) (lf 103366442524820) (lf 14967087323) (lf 3309863)) (node (lf 117108525670547) (lf 140200686117039) (lf 53332690051153) (lf 1638472)) (node (lf 55528894308389) (lf 43985364631560) (lf 68726792233005) (lf 138551887888456)) (node (lf 15906349229) (lf 62127843418129) (lf 7852564533) (lf 15906349229))) (node (node (lf 10134610055) (lf 106115288719529) (lf 68725718556749) (lf 3342661)) (node (lf 117657878806662) (lf 1613893) (lf 1013431976446263456) (lf 125354795368476)) (node (lf 1026919682631049348) (lf 181425459019852) (lf 62129856897071) (lf 131956831289446)) (node (lf 12819226767) (lf 132505178546321) (lf 2072701) (lf 12819226767))) (node (node (lf 918828892453707908) (lf 139100906021045) (lf 139103322218701) (lf 3227987)) (node (lf 4228128795) (lf 117111478853765) (lf 129757741613220) (lf 105565196386356)) (node (lf 127005875314855) (lf 14832738501) (lf 62129722499121) (lf 127005875314855)) (node (lf 62125695639569) (lf 522468140014665748) (lf 69826438225983) (lf 62125695639569)))) (node (node (node (lf 9798992004) (lf 3959873587) (lf 119311441764553) (lf 3277077)) (node (lf 10403111059) (lf 8523358271) (lf 6376087639) (lf 3219847)) (node (lf 53330676293649) (lf 113812943986823) (lf 132506789159081) (lf 116561118134336)) (node (lf 1532079) (lf 16040714383) (lf 811091) (lf 1532079))) (node (node (lf 1105927) (lf 1499191) (lf 53332555817045) (lf 3244331)) (node (lf 117110136348821) (lf 4362584096) (lf 53332622934096) (lf 1867876)) (node (lf 55528894275589) (lf 119311039013061) (lf 139104396091621) (lf 138552693194836)) (node (lf 4228259887) (lf 62128917192721) (lf 2089143) (lf 4228259887))) (node (node (lf 40134925950983) (lf 1531963) (lf 105180088500219139439820828) (lf 3293511)) (node (lf 10404369013426366930962) (lf 55531042054213) (lf 1876069) (lf 98967321215016)) (node (lf 56628003282983) (lf 14631420108) (lf 69826438291503) (lf 139654083887216)) (node (lf 26941189333009) (lf 6107603027) (lf 68727664967788) (lf 26941189333009))) (node (node (lf 113261375774854) (lf 139101174472885) (lf 121510330736797) (lf 3342685)) (node (lf 6375858209) (lf 954875284611965060) (lf 61029808365607) (lf 125356405981236)) (node (lf 22542605918217) (lf 1695823) (lf 62129655382064) (lf 22542605918217)) (node (lf 106114751783081) (lf 120960776315028) (lf 69826371108926) (lf 106114751783081)))) (node (node (node (lf 4630618117) (lf 1482805) (lf 119311374647496) (lf 3178789)) (node (lf 46732801122323) (lf 4228309039) (lf 8523604055) (lf 92368640737296)) (node (lf 123708011454621) (lf 1035941177416278150) (lf 68727060930661) (lf 126456722931776)) (node (lf 7315267629) (lf 62127843434569) (lf 1024117) (lf 7315267629))) (node (node (lf 4764852231) (lf 34088551858214) (lf 51133398294557) (lf 3244337)) (node (lf 3691175955) (lf 106115557105825) (lf 53332488618016) (lf 2080894)) (node (lf 99517413531813) (lf 7969930299079227113608) (lf 139104127590605) (lf 139652339056726)) (node (lf 3154436111) (lf 132505178595529) (lf 139653413519542) (lf 3154436111))) (node (node (lf 9740205138888510980100) (lf 3959840795) (lf 139103322218715) (lf 3244363)) (node (lf 51129237069845) (lf 46734412128261) (lf 522476937181675588) (lf 117659019165736)) (node (lf 56628540203047) (lf 7315529805) (lf 132507192058031) (lf 56628540203047)) (node (lf 62125695688721) (lf 6107586579) (lf 68727262249052) (lf 62125695688721))) (node (node (lf 7674638256168252850316) (lf 139100905971885) (lf 9298167940976811278492) (lf 3342691)) (node (lf 6375858191) (lf 47834058006599) (lf 60480052543526) (lf 139650057355316)) (node (lf 26391030841352) (lf 6375989319) (lf 1085498367919587536) (lf 26391030841352)) (node (lf 106114751766697) (lf 1761367) (lf 3195139) (lf 106114751766697)))) (node (node (node (lf 9463472261) (lf 63775231590420) (lf 8255152219) (lf 3326245)) (node (lf 46732801122309) (lf 106115691405495) (lf 123710025162959) (lf 1376296)) (node (lf 1351717) (lf 44535120453701) (lf 68727060930605) (lf 123158724870216)) (node (lf 12684992677) (lf 62127843418185) (lf 8389566565) (lf 12684992677))) (node (node (lf 9597689991) (lf 279253416822489110) (lf 53332555767837) (lf 3178821)) (node (lf 5838659591) (lf 869299194305118368) (lf 1013431976714764496) (lf 105563585773596)) (node (lf 125906229502117) (lf 8560262142083443753096) (lf 1135037413527748780) (lf 126459138850916)) (node (lf 4058562945784431820814) (lf 132505178579145) (lf 8523833435) (lf 4058562945784431820814))) (node (node (lf 110512261177481) (lf 104466222637210) (lf 139103053766813) (lf 3178833)) (node (lf 88521223397525) (lf 11953940565911115702276) (lf 130307766132933) (lf 131952670539816)) (node (lf 10847144912193109417990) (lf 7315628109) (lf 140203773255855) (lf 10847144912193109417990)) (node (lf 35737416605713) (lf 51132995510293) (lf 16980345020) (lf 35737416605713))) (node (node (lf 1812111379) (lf 35738356244535) (lf 6510338139) (lf 3342701)) (node (lf 4362346525) (lf 47833655336967) (lf 128108608659657) (lf 117659958689846)) (node (lf 8560118009301034123428) (lf 7449731087) (lf 1085497268139327664) (lf 8560118009301034123428)) (node (lf 106114751733905) (lf 51682885648454) (lf 3326211) (lf 106114751733905))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fc3a9c287055d 0x1d5e17e83fe8eab 0x1d66181848107fd 0xa6c3adc5b90bd9) (w 0x1d7e1e684008ebb 0xa8615082a70321 0x8ea3b0c58b0bd9 0x10123b1c4f90b22)) (q (w 0x122c3ae476585fa 0x1da62a185ea8ecf 0xd3c033806b00e9 0x14bc01582f080d7) (w 0x1d62ed83ed07de 0x37e06f808d01a1 0x17b43b5c58d0471 0x1dbe2c984008edb))) (q (q (w 0x3043b8c2090471 0x1dd61e683e28ee7 0x89a3bbc5b90ba1 0x100a0bdc22b02f6) (w 0xc3420547798182 0xb9c1f8477b893e 0x176c35a477d8162 0x1e0629786ae8eff)) (q (w 0x176a3c1c4cb09e9 0x1e043bf47858a5e 0x19523bfc6b50d66 0x9bc2ef47818d1e) (w 0x1a943c4c6b50f0f 0x1e362c784da8f17 0x1a8c34f82470d49 0x1e462d886aa8f1f)))) (q (q (q (w 0x16e42f447938d62 0x1e5e10482208f2b 0xffc3ccc58b0bd1 0xf9e2cd83e68f37) (w 0x1e7634f82490d49 0x17aa3cfc2e107d9 0xa242f647a18b72 0x1e960fb81908f47)) (q (w 0x443cbc59d0f2d 0x6dc11b47a78026 0xb841fa41bb8376 0x1eae10082c48f53) (w 0x86e11185870435 0x196a111c52f0bc5 0x6241a386310ce2 0x1ebe05482268f5b))) (q (q (w 0xdfe1bd837f0f35 0x18ca3cdc2010579 0x136a319c1890c02 0x9e42ef47b18b22) (w 0xcec1b1833c8f67 0x1ede29985e28f6b 0x9e411347b988e6 0x1ef60b082408f77)) (q (w 0x17b23dfc43d0d69 0x119c25f47c18b7e 0x1f162c983e48f87 0x17ba318c6310311) (w 0x11ac3d947c78a86 0x132c2a184f48f93 0x14d40fc857e8f97 0x1f3e3b084008f9b))))) (q (q (q (q (w 0x1f4628782010301 0x175a3e9c4450ba1 0x3f415947d58a2e 0x1f6614482368faf) (w 0x87a3edc2e509c9 0x1e0434047dd8b26 0x1f7e2a88781868e 0x41c3f0c28f0561)) (q (w 0x1f9602986928fc7 0x18bc3f3c68b0bf1 0x68c29e47e9800e 0x6423f5c4e109ca) (w 0x195a3f6c26704ee 0x1f9e1a380070fce 0x8723f7c441095d 0x1a2c32b47f18412))) (q (q (w 0x1fd62c484d88fe7 0x8da3fbc48307fd 0x9ec0c847f98412 0x18042ff427b84d2) (w 0xf842c784d68bff 0x1fee05282268c03 0x17323fec12702e5 0xa243fc47ff8b72)) (q (w 0x10fc04e83e29003 0x49c26d48038b52 0x201e14f82be900b 0x202638185170e0d) (w 0x15da405c3cd07fd 0x15dc29f857d033a 0x203e28f85ce901b 0x12d2408c1cb0565)))) (q (q (q (w 0xb3c1f04813875e 0x17ec2fc8006902b 0x15f41b2853e8bf3 0x18cc34445fb8af2) (w 0x20661ad85cc902f 0x62240dc3a9064d 0xea419147e98fd2 0x18be3178188903b)) (q (w 0x135a40fc591046d 0x195c1a348218b12 0x208e13081908caf 0xf84412c58b0ba1) (w 0x20a62c685ec904f 0x17ce2fa85f3000d 0x8f22fac43f0965 0xbb4272482b850e))) (q (q (w 0x20b62c9840285db 0x167c417c5170b99 0x20ce2c685d09063 0x1b8a41ac09107e5) (w 0x87a36bc6d70906 0x2441f14837813a 0x20ee08084b29073 0x208a41ec58b07fd)) (q (w 0xb1c1fa482384d6 0x2106011833e907f 0x210e24b828f0bd9 0x884422c59109b1) (w 0x21262c784f4908f 0x7cc411484b8806 0xa82426c2c3057e 0x213e15f82c503f6)))))) (q (q (q (q (q (w 0x17a2428c19d0bb9 0x112c1f148538a86 0x32c06687ac90ab 0xa7c151819090af) (w 0x2c00480c690b3 0x98c1388190818f 0x216e2d283e484c7 0x174242ec4cb09ed)) (q (w 0x168442fc5b90896 0x6340a2822490c3 0x219608b82c490c7 0x219e2a6854f0f59) (w 0x1d72434c58f09f1 0x164c203486b892e 0x21be0fa82c290db 0xb0c16282a304c5))) (q (q (w 0x644131880690e3 0x201e43881fd03ea 0x1322439c58909e9 0x21de2338875877a) (w 0x21e62cf85250ba9 0x21ee1dc849f098d 0xfd243ec5170b9d 0x7f40c8487f885a)) (q (w 0xafc162829f0546 0x132c17e84f89103 0x22162cb87769107 0x642443c8690805) (w 0x125c3ad4889853e 0x223616384da9117 0x223e01080230459 0x224617e886907fd)))) (q (q (q (w 0x112c1e6859707c5 0x225629785dc9127 0x215244bc2fd0805 0x150c3ca48998b36) (w 0x227624b875e9137 0x227e28483c30af9 0x102a2ffc5ff000d 0x14c19448a18936)) (q (w 0x22961d6856e9147 0x8a2453c2fd09f5 0x9f412048a98282 0x150c2b548ab8292) (w 0x9e01380e2915b 0x1782457c4cb09f1 0x16e442148b18a2a 0x1a4c0f386b29167))) (q (q (w 0x22de1d68692916b 0x64245cc46307dd 0x215245dc27304ca 0x217a42ac5a9013a) (w 0x1fcc320485f8b46 0x22f616e87f3868e 0x22fe13581fd0589 0x20123bdc4110ef5)) (q (w 0x30441548058b4e 0x214613b88509057 0x20ea1bfc49306fd 0x17f400348c1888a) (w 0x1e2fb80068bfb 0x6222fbc62b0311 0x18ec10a41898c5a 0x18ae3298346842b))))) (q (q (q (q (w 0xd1a316c655068d 0x196c1a3463b8cb2 0xd1e32e83468ca7 0x13321ecc66707b1) (w 0x19dc26646558cea 0x133633984cc8cb3 0x18822e2c6910b89 0x1a3432446218d1a)) (q (w 0x17de34685f68c93 0x1332315c68d0c55 0x1a3c00344cd8d1a 0x6263478188800f) (w 0x181a316c68f0c59 0x1a2c30646078d16 0x186634586188c1b 0x1902312c68b0c49))) (q (q (w 0x1a2c32646418d16 0xf6634583d88c9b 0x186a32ac68b0ca9 0x1a14321461b8d0a) (w 0x18ee342863a8c87 0x193a322c6710c89 0x19c4331464f8ce2 0x17f633885fc8cb7)) (q (w 0x187a329c6710ca5 0x18f4309461f8c7a 0x18a631e86288c27 0x1842304c63d0c11) (w 0x18f430a46118c7a 0x18e631e86388c2b 0x1aa03ac34b00e9 0x49c423406b8012)))) (q (q (q (w 0x197614387728c7b 0x872331c12709b9 0xd3a333c1270f62 0x82c3f446718942) (w 0x86c10f8125041a 0x199e2d386668ce7 0xa1c33ac0c10471 0x1a162cf887c8cef)) (q (w 0x177a338c49d0ce1 0x1dca345c53b034e 0x82410f468d8536 0x1a4614782ae8d1f) (w 0x1ec61e1850f0679 0x10141ea82ff0bf1 0xe841b048478802 0x148c22682cb00ca))) (q (q (w 0x125424786528743 0x230e0f482b090fb 0x176a462c1390451 0x16643a1468b8d16) (w 0xee425f48c78b2e 0x1bba465c4a11193 0x872466c5990b3a 0x2222467c1270b4e)) (q (w 0xb1415f81f303f6 0x234615182c29113 0x234e44488bb03e6 0x89246ac2c707e5) (w 0x218e43180298052 0x173246bc63f05b5 0x167c46cc4d90b12 0xf441e787e691b7))))))) (q (q (q (q (q (q (w 0x237e1d4832891bb 0x136a470c3a3096d 0x2442c7822d023e 0x238e2d283e707c2) (w 0x8941b581a30a75 0x87a472c5dd0bbe 0x5543f448e78f8a 0x218c11348e9829e)) (q (w 0x7ec0f9819090c7 0x1f0623e87c083f7 0x23ae1cc83a3068d 0x2172052c0a5001d) (w 0x11fc25948ed82a6 0x23c60f282b291df 0x23ce329867d0a59 0x165247ac2110471))) (q (q (w 0x10bc47748f789a2 0x23ee21783e091f3 0x10bc47ec47d0965 0x24060af817291ff) (w 0x8e2481c2430449 0x47c11549058b26 0x10ec47049078122 0x23f621988fc9213)) (q (w 0x13e2485c2870561 0x122c2f7490d82a6 0x11b43cf490f8536 0x244e2c682369223) (w 0xf8a48ac1510475 0xa542f64917885a 0x246e2e0848b1233 0x135a48ec5430ad1)))) (q (q (q (w 0x16e4342491f8a2e 0x248e24484b49243 0x1652492c5bb11d5 0xa2c1584927841e) (w 0x24ae2de85d09253 0x24b62a3814f09ed 0x24be0d781b30bd5 0x24c60d781b30bdd)) (q (w 0x24ce31586790a55 0x24ca49ac19706ae 0x244c4974937832e 0x18d2489c1af035a) (w 0x197a31ac1ed0bee 0x24e61d8865f8c56 0x191a49dc1970a55 0x24f600d82db0bfe))) (q (q (w 0x13e249fc243044d 0x6b411e49418b22 0x132c2ca4943835e 0x148c16a8600928b) (w 0x251e01d84f88c03 0x25260d981ad10b9 0x16644a5c4cb09b1 0xf9c16a88dc929b)) (q (w 0xdf427a494f87c6 0x24fa4a9c37712a3 0xe44a3495584de 0x255e1a982da928f) (w 0x195a4acc4cb09ad 0x9bc112495b872a 0xd7c26e495d8486 0xd7c49b495f86b2))))) (q (q (q (q (w 0x2586319867e926f 0x17042f6493b9276 0x135a4b2c28312c7 0x132c4a3496786be) (w 0x25ae28a85da92d3 0x17a24b6c52509b9 0x25be24384b506ea 0xaba4b8c5250b9d)) (q (w 0x134c2ca49738506 0x20842e744d38b92 0x25de1ca832692eb 0x3e24bcc281055d) (w 0x25c20d8c1af0362 0x5124bdc5250fea 0x640ba497d8a6a 0x26060cb85d692ff))) (q (q (w 0x3a4c1c48b0eb5 0x2bc1f949858162 0x262613e85ec930f 0x102a4c5c0b50815) (w 0x17aa4c6c2f508f2 0x14d42ee498f8b82 0x14a24c9c2771323 0x15424cac6530cfa)) (q (w 0x193432b49978d12 0x266e2dd85d09333 0x26760e681d90c61 0x24fa4cfc9650f59) (w 0x154249fc26d015e 0x148c2e649a18d0e 0xde427c49a38b3e 0x26960a984cb11da)))) (q (q (q (w 0x194a188c3110679 0x23ea23ec48708fa 0x15542b548fb879e 0x26a628b856e934f) (w 0x6421d2c3a5096d 0xa820fec1fd03ea 0xc341a749939326 0x26b62dd85cc9357)) (q (w 0x1ed63da82f30675 0xcd24c2c0a91309 0xcd2012c33d004a 0x2a41f849af85e6) (w 0xa601482269363 0x26ce20580b50479 0x176a406c5591019 0x8924dac53308da))) (q (q (w 0x25f62ee802912fa 0x2542494c1d31251 0xda4178495185f2 0x26e61ca8922936f) (w 0xc1a4a9c9530969 0x167c30049bb807a 0xa140ab82368c03 0x26fe0ac823a937b)) (q (w 0x27061ba837109e9 0x1a042a9495392a6 0x271622a834e9387 0x121425949c788c2) (w 0x1e400f80669393 0x4342fa401f80ee 0x272e2c5875680f3 0x9024e6c289055d)))))) (q (q (q (q (q (w 0xed426349cf816a 0x22ec0fe88d093a3 0x25d2440c88104ca 0xb3c19249758b3e) (w 0x275628a84d693a7 0x12d2460c48b1181 0xa8415f49d78752 0x3043af49d9917e)) (q (w 0x25f64be88e493b7 0xb724eec2fd0645 0x12d24efc5f30c7e 0x275a4f0c48b0202) (w 0x279608089e38916 0x9040a488690ead 0x1d6c3b2827d016a 0xb3c471486985fa))) (q (q (w 0x27a621e888493cf 0x12d24f5c3a9095d 0x27be08389ed890a 0x177a40ac5a51029) (w 0x27ce13a89f188e2 0xe024fac1cb0ad5 0x152417b837f86fe 0x247e2cf891e93ef)) (q (w 0x104c4fcc2e507d9 0x27f620683ee93f7 0x15fa4ffc4630bc5 0x4644694a018786) (w 0x29605580a491a7 0x108620e842107c5 0xfba3d5c2490f55 0x1652501c3ed0056)))) (q (q (q (w 0x120c03c4a058412 0x281e082881280f3 0xfd2504c4851075 0x1302056c0ad05ce) (w 0x17c2505c49f076a 0x283e2ac8a0d8942 0x28462cd8209106d 0x177a509c2750bc5)) (q (w 0xb941f84a1584ea 0x14cc01289ae942f 0x26be50083c30822 0x286629c82730bb9) (w 0xfc21ddc3bb098d 0x12ca50dc3ef06ce 0x78c1584a1d820e 0x28862dc87a2943f))) (q (q (w 0x138a511c3690a75 0x14cc1784a258a5e 0x168c10f4a278a5e 0x2441f84a298412) (w 0x103c4884a2b843e 0x40c0f4890a9223 0x28b61de84c083d3 0xa6c517c5430f41)) (q (w 0x28ce100857e9463 0x10aa51ac49b0855 0xe1c2f84a37893a 0xa2411c4385870a) (w 0x14f251dc2091473 0x9e4111453d834e 0x28fe1db857c947b 0xedc28482e50669))))) (q (q (q (q (w 0x15742bc4a41861a 0x29161c2857a9487 0xaca523c107055d 0x26241204a4981fe) (w 0x292e23183ec9313 0x1a42526c4630bb5 0x18940af4a4f81fe 0x294e09d822894a3)) (q (w 0xda41794a55848a 0x2032012c335004a 0x8ea406c3490772 0x1f43f44a578ede) (w 0x8dc4de823b04fe 0x296e09d822494b3 0x100a0f7c1ef0f49 0x11418d47a5879a))) (q (q (w 0xe2619a833f0712 0x297601583eb05e5 0x297e1af841d068d 0x298614982990f59) (w 0x1afa531c02d0285 0x6e40ad46bf84f2 0x17fa532c4f509f2 0x28d2533c097013e)) (q (w 0xef41a74a3588ae 0x1dbc11c4a69876a 0x69c12d819094d7 0x297a12dc5df0bb6) (w 0x87c2e780190bfe 0x1f4a536c21d0ba2 0x41425a47d38b72 0x11843cf4a6f8756)))) (q (q (q (w 0x30c48a81328f3f 0x18c431785fd0c32 0x8740cc85d694e3 0x8ec01e840294e7) (w 0xdc41844a758186 0x231605888c494ef 0x1df253cc0ff055d 0x166c3ba477d881e)) (q (w 0x29ee21f883a8eeb 0x10fc53ec48b1075 0x1e663cc840094ff 0x1772540c0c10475) (w 0x1db2541c4670a76 0x103c50b476d8536 0x2a1e1ad8322950b 0x2a262a084790be1))) (q (q (w 0x17a2545c36905dd 0x173a546c5b90906 0x98452d4a8f8a52 0xa8443742618492) (w 0x21be4ec88bf1046 0x272245fc2e507e5 0x156451f49d9885a 0x2a461b284e0947f)) (q (w 0x6a61b681a90a75 0x16521b6c091107d 0xd54229483f8b7e 0xf0c20984c89527) (w 0xdc42c587f6952b 0xe4c25a496f92de 0x14cc1e0857e952f 0x1ee613a87b89533)))))))) (q (q (q (q (q (q (q (w 0x27e21b3c36714b9 0x10445054a5d881e 0x29062078a409417 0x22e203ac45b00e9) (w 0x169c3314a9b8826 0x24d62b389348cc7 0x24a2300c4470c01 0x168c3e949298206)) (q (w 0x239e2d488e68fa7 0x268a413c5a1104d 0x161441249a386aa 0x18f62d3863c8b0b) (w 0x134a412c19512f5 0x124c4fb44d38b96 0x25ee2ce868e8b97 0x172a412c59f1049))) (q (q (w 0x4dc4ae45cb872e 0x10bc21d834693ef 0x20162658804953b 0x27c251ec46b1479) (w 0x1f9435349f184f2 0x6a60d480e28fcb 0x5ca54fc59d043d 0x169c3f84aa19292)) (q (w 0x146c2a94aa3824e 0x1652341c6830c5e 0x2ec11985ff0cb2 0x10043ad82ff05fa) (w 0x4bc1104aa587fe 0x2a9e1e284c8825f 0x130c26283c3082d 0x207e40f84f69553)))) (q (q (q (w 0x13d2555c1b3035e 0x2abe2658aad85fa 0x178a558c8d50645 0x12fa559c53504ee) (w 0x132255ac3c30826 0xf0c2098465022e 0x2ae621684b6956f 0x2aee05d82110475)) (q (w 0x2af6223881907c1 0x2afe2f9860b0141 0xbdc4058373064d 0x2b060ca81349017) (w 0x11141d5810b096d 0x2b1617883f29587 0x1cde24584850e6d 0x1f3a563c5171295))) (q (q (w 0x30424b87cf8536 0x1a163fa86849593 0x1fd62a1829b0bdd 0x1a5608081050d29) (w 0x2b2e05d80c3157d 0x2b361e084690989 0x2b3e0d681b90ad9 0x23ca568c40d1495)) (q (w 0x23ce2b4856d032e 0x2b4e02080450815 0x13641ad851b0f59 0x12342f44ad589b6) (w 0x1dac2f54ad78b7e 0x2b6e328830895b3 0x2b7624684930f59 0x2b7e25a83550965))))) (q (q (q (q (w 0x572570c3950f59 0x19b2571c5fd0c4e 0x2a4e5498ae58c76 0x1eb2523c28f148d) (w 0x1002573c93903be 0x299c1a34ae9817e 0x2bb62f9860295d7 0x4cc577c5fd0c39)) (q (w 0x18bc312815a95e3 0x2bce24985ee82b7 0xd3a57ac3a90ad9 0x11ce3d9847308be) (w 0x1e6a432c26310c9 0x2bde155869f0f3a 0x18fc35689570961 0x17cc4a784790972))) (q (q (w 0x220c2a083050be2 0x2aec47689a509f2 0x16b411586ab0122 0x166407e84cb085a) (w 0xfa419a44b982a6 0x253c2b985750d52 0xbd418286a70582 0x269427c88830972)) (q (w 0x8ac048836709ae 0x54c4a6811f0252 0x16b435186ab0b32 0x2bdc35884cb0b5e) (w 0x1e1c21689930b56 0x1abc13785dd0a2a 0xfa61d488bc86cf 0x12dc1f087590746)))) (q (q (q (w 0xb0404d84cf01fa 0x62c0e187750a76 0x106c35886b30ac6 0x12e61e6859b069e) (w 0xd9e137889506cd 0x1a7435684b90d51 0xd3c239845708b6 0x11ce1b5842d04de)) (q (w 0x22d425cc1130581 0x89c2b5879d0396 0x129423a87750122 0xf6c359842d0556) (w 0x8ec2c884f688eb 0x1e742b9c1530ac7 0x15d613782ab057a 0x23940c88261040d))) (q (q (w 0x3042ba82b9033a 0xf8a0cec26f0232 0x72c0a98173120e 0x67415f82c10f3a) (w 0x166c1e684750d5a 0xdac216826f0556 0x14544fa419d8a2a 0xff411d42078d66)) (q (w 0x13dc27d84b30b22 0xb043ce80fd02a6 0x118c3568207057a 0xd342af819d0d52) (w 0x10b4155854108e6 0x16bc351826f0bba 0xd9c3c385ad0d56 0x1a720cec5ab0d62)))))) (q (q (q (q (q (w 0x1aa44f982079076 0x1ab406082b98ebe 0x11e4213834f0942 0x1a8c355819d0be2) (w 0xdac21685af0b5a 0x67613785dd0f0e 0xae21b3c9f30d39 0x3043c3842d090a)) (q (w 0xae60ce82a50d46 0x1aa41e688390455 0x10b415c86ad08c6 0x9bc2ee81a30f0e) (w 0xa8450c86af0b32 0x6762d686ab033a 0x9f415287730d45 0x55c14c87f88573))) (q (q (w 0x11d6297857e88e7 0x8e0c0802302fd 0x15d635988b70d4d 0x113e3158669089d) (w 0x87410f801915e1 0x124c17b83fe8eb3 0xbfc53386589073 0x914112465985fa)) (q (w 0x239603e8abe916f 0x241e240847b0cad 0x20da4a7c1b30aa1 0xb243f349578b52) (w 0xfd401083369327 0x91446249f585ce 0x195c3268308918b 0x2bde0a9888295e3)))) (q (q (q (w 0x8da277c4ef046d 0x54c0bb4af982a6 0x2be61048af895f7 0x17ac3ad849110cd) (w 0x2bfe24584ae95fb 0x8f2580c51f0f59 0x4642644b038536 0x2b6e2ff8ada960b)) (q (w 0x298e2718a6309c1 0x1652540c2091501 0x11e43ae4b0787aa 0x2c2e048897a9613) (w 0x1f82586c0bb0801 0xa3c1564b0f81fe 0x2c4e06084049623 0x2c56015808d001d))) (q (q (w 0x8f258bc829046d 0x118c5014b1981da 0x223644683f29637 0x2c761a380b90bfd) (w 0x23a258fc3fd0479 0x1f62590c20b041a 0x20124a0c1531282 0x2bb402b4b23859e)) (q (w 0xc14061888695db 0x4c430c862e910f 0x16ec21a85cc964b 0x2ca623c8b16964f) (w 0x2c5a4e7c27d139d 0x54c1448941163e 0x2c7e2a387ac9283 0x145c595c1271295))))) (q (q (q (q (w 0x16e42e74b2d8b46 0x2cc62fe8626965f 0x1eb2599c43110cd 0x21a259ac51b0a32) (w 0x82c10e48698906 0x121c2a685e8966f 0x2cee27981749673 0x5e259ec99d0565)) (q (w 0xeca59fc12303b2 0xb6426d465f8cbe 0xc144574b418252 0xa0c4c74b4382aa) (w 0x13061e284c0968b 0x2d1e31781510bf1 0x295a5a4c1e50559 0x10742e64b4b82a6))) (q (q (w 0x16f42e74b4d8b76 0x2d462a5862e969f 0x15a25a9c1e10559 0xc8a5aac56d032e) (w 0x10ec25b4b578596 0x2d6e01e85fe96b3 0x15ba0c4c1890c45 0xd542b44b5d86aa)) (q (w 0x5725afc51d0b9a 0xa0c31841898312 0x21cc3b44b61851a 0xf3455e4b638a86) (w 0x2d9e1bc834696cb 0xaba5b4c46b1425 0x3d607a8b6b81da 0x15ea5b6c27d0ee5)))) (q (q (q (w 0x40c1574b6f8792 0x73456f8ae096e3 0xe4c4f74b7383b2 0x2dde167866696eb) (w 0x214c5bcc58909ed 0x54c55d4b7b8a86 0x2dfe21887ac96fb 0x1214060876f0ced)) (q (w 0xe9622083a49703 0x295a5c1c0c30bf1 0x5644434a578182 0x6d40de84f6970b) (w 0x1fe40b6821c970f 0x1fc25c4c209055a 0xb3c3c64b8b824e 0x255c2c988028f1b))) (q (q (w 0x2e3604f85f89007 0xc2401a803d02ed 0xdf41b9856c971f 0xffc01d88e49723) (w 0x1e925c9c3cd0ebe 0x55418281770062 0xb544b383e08f4b 0x2e561bc879492cf)) (q (w 0x2e5e31d866d08a1 0xffa5ccc34508a1 0x10d44cd4b9b94ee 0xb541f0499b8b36) (w 0x54c55d87e6973b 0x1afe13786be973f 0x57a128c2510429 0x2e860ba8179035a))))))) (q (q (q (q (q (q (w 0x5d25d1c3770c55 0x61c10a4ba5807a 0x142423a4ba7826a 0x1cf451e874e88eb) (w 0x16f45474a3d8e8a 0x10d431587ad0cf2 0x5dc0c2815e9753 0x2eae5d08ac1026a)) (q (w 0x2eb61a386291741 0x26725d7c353096d 0x2b040ba4bb192f2 0x2b6c30e815315f6) (w 0x28f43664bb38bfa 0x2b040bb4a3d8ea2 0xc844ef4bb582ea 0x259459e4bb7802a))) (q (q (w 0x2eee093821a9773 0x1eb25dec4f30bdd 0x8525dfc79506f2 0x2d941a34bc18bfa) (w 0x2f0e24684930b72 0x2d9a5e2c46b1429 0x2d842f685ef083e 0x6f45df4b678bfa)) (q (w 0x1a925dfc7950eb6 0x1a725e3c41f1086 0x2f2635a86ad0f92 0x15c1568b3f16c1) (w 0x18244ce8bb90212 0x2cfe4b283470ca6 0xa245e5c5b30d45 0xde41818af30d62)))) (q (q (q (w 0xf8c1ac8bc9167e 0xb643af83ff0076 0x166c1e683e5059e 0x16e44b88bbe95e7) (w 0x1a84352896515e6 0xf8c1f2835907fe 0xc22579c3cd0b36 0x17fc3268085128a)) (q (w 0x16e41bc83470cae 0x2bca4a2c03b0f2a 0x166c1e683e3178e 0x2cfe5e486a095e7) (w 0x1a8a5e3c437086a 0x2c725e4c5af13b6 0x16ac3584b1d8076 0x1adc58e8303179b))) (q (q (w 0xb641ff83590ebe 0xf8c1f28af3178e 0x18c2579c3cd0b36 0x1e243504b1d841e) (w 0x2f1e5e486b68f13 0x2bcc3c48435128a 0xd6421683ff0ebe 0xf9416782d907c6)) (q (w 0x16523c4c59b079a 0x107c56b830909da 0x42402b4345868a 0x11441818bb91756) (w 0x18243358345117a 0x190431086490c3e 0x21431f86470c8a 0xec1ac89df05ba))))) (q (q (q (q (w 0x107c421434587fe 0x185c3128baa8c13 0xbf4304862b0cae 0xd641a282f70642) (w 0x195a1a2c3ff0076 0x2edc4ef841f1016 0xd1405d87a30bf2 0xffc01d83590b36)) (q (w 0x11d21a2c75f079a 0x79434986b3078a 0x1a9c0bc81cb03c6 0xd141688015003a) (w 0xd1635786ad0d6a 0x18a40b984f302bd 0xde42e783470332 0x28842dc818503b2))) (q (q (w 0xd1421a8bbf0f2a 0xec1ac859b12ca 0x2f1c3af83cd07fe 0x182624e834e868b) (w 0x166c1f1834507c9 0x2a945d54345879a 0x16e445e832105fa 0x187e1a386290c3e)) (q (w 0x5400e8b3b15e1 0x1e541bc861f05a2 0x166c3c386b5086a 0xffc01d8359085a) (w 0x2f1c350875f079a 0xf8c1f283450d4a 0x5d21a2c3cd0b36 0xbf40a989df003a)))) (q (q (q (w 0xbdc3f3461f976e 0x2e42f9462185a2 0x19ae13782c48c93 0x2d9a1a2c7890689) (w 0x1ecc34e47898bfe 0x10f421686a10d6a 0x53c3d6480b887e 0x294431749458606)) (q (w 0x2a961b889ee94a3 0x1ece3c287b30d8d 0x1ada579c5ab0e8d 0x67635086b5033a) (w 0x166c1f1880b0689 0x22ac3e34345879a 0x674352480b96f6 0x10dc22487e69157))) (q (q (w 0x444bf4b3b8136 0x4400c817892ff 0x76440b894e96cf 0x2cec5c98b6703ca) (w 0x17bc58b83790372 0xec03e89410512 0x25943af83cd07fe 0x2e841478bbc9283)) (q (w 0x7340ec862f0c4a 0x4400c8b6702ea 0x3643484bb78076 0x25944a08bb711ca) (w 0xffc01d83450d4a 0x1a8a4a0c75f079a 0x2ef635b8bb78b5e 0x2eb24a0c941178d)))))) (q (q (q (q (q (w 0x1d6c1bc84f3046a 0x1ad422384350f2a 0x4400c81750076 0xffc10b83451726) (w 0x10b43c3875f079a 0x15a25c9c2171282 0x1e1a5d6c37106f2 0x2e4c22586b5085a)) (q (w 0x2ee24a0c2171282 0xd1a5c9c6a501fe 0x17f45c94bb98592 0xf8400d88e500fa) (w 0xf341ff803b1282 0x166c10b83450ebe 0x25564aa86a29727 0x25525dfc1cf0c5d))) (q (q (w 0x85c1a2809113b6 0x218435a4b939726 0x6c01d88e51726 0x166c3af83e107fe) (w 0x250410b8345079a 0x2186090821a868b 0x86a3c4c0b90f11 0xd644308789003a)) (q (w 0xffc01d859b07ca 0x1e26350875f079a 0x2c424a0c1b90c5d 0x27c04b85fd133a) (w 0x2e4c3c483e29727 0xf341ff803b0b36 0x1a944b286a10ebe 0x170448c4789868a)))) (q (q (q (w 0xde42df83469233 0x18ba5c9c5ef0bda 0x24645c9829d10c2 0x2f3e0cb8178978f) (w 0xf8c1f28359178d 0xec2ff85f90b36 0x2f1e3af83cd07fe 0x17bc2df8379172d)) (q (w 0x196441f4bd18bda 0xf3416782c90c42 0xd14350483f812e 0x2f4e092821a868b) (w 0x2f1e3af80b9178e 0x2745e2cbc50d39 0x1cc5764bd5978e 0x258e149896280e7))) (q (q (w 0x1ab41a28bd50f11 0x2f56106821e8f13 0xde432b84350849 0x1d6c3ca8abd01e2) (w 0x25c2fc86b50b72 0xec2cd8bc7013e 0xd143af83cd07fe 0x255435047898f12)) (q (w 0x9441bc865297af 0x9462c688290bd2 0x2e4c1b880eb0969 0x2e4a5ecc43b153a) (w 0x12cc25780eb06a6 0x2f1c5338bd907c2 0xf342cd83ff0076 0xd163c483450ebe))))) (q (q (q (q (w 0xb723c4c27b0bbd 0x19b4315864305ee 0x190e1ac84510cd2 0x1be2334c7850d5d) (w 0x18ba37cc6bd04ea 0x14b25e3c1dd03a2 0x10d432b4bdb86be 0x76c5df4bdd888e)) (q (w 0x1ce423586c683b7 0x1c7c23586c0977f 0x6b4576817497bf 0x2f862fc862f03b6) (w 0x2f8e140828b0c5d 0x35c59d837b01f5 0xd045cc40d781b2 0xdee5a7899c81f7))) (q (q (w 0x1ada039c07302ed 0xd145de4b99979a 0xd1c314815e868b 0xca25f2c2f705fa) (w 0x2f9e3fc816f82de 0x2fa60b9814b0c5d 0x177a5f5c1bb037d 0x2fbe35a8bed9176)) (q (w 0x2fc604f81250f2d 0x17141aa825517cd 0x19bc1ef841f08a2 0x6bc0bb4255813a) (w 0x170c538814b0ff2 0xf8419082c9068e 0x8241e6812104aa 0x956104821d05ee)))) (q (q (q (w 0x2f742dd8bb907c1 0x82432c859504aa 0x175a12ac2f7079a 0x94c06e465986b6) (w 0x1c40ed820f046e 0x2b6c5d9815315da 0xf7c4ef834106ba 0x16342e640dd8bf2)) (q (w 0x94e4ed834483b7 0x2bca1a2cbd50c41 0x16bc37247b38f66 0x1c1a5d9c6f715e7) (w 0xd125dcc7850b5e 0x2ee4357434585fe 0xb2417f862097ab 0x14bc28484e097cf))) (q (q (w 0x100c05f8a6697e7 0xf341648be7068e 0x2fd624a848f012e 0x2fc20180351749) (w 0x123c1a38a67174b 0xb545fbc3cd092a 0x2fee093866717f3 0x1d3a5fec6690d69)) (q (w 0x2ff43a687411772 0x2ee61e683e3085a 0x19a45df8bf317bd 0x1ad4163809d17ea) (w 0x10b45ea86b4977f 0xf343598bbf07c2 0x2ee65dc84850d6e 0x2ee25dfc52f1425))))))))) (q (q (q (q (q (q (q (q (w 0x17e433d4bb9892e 0x2ee45fd8bba8cf7 0xab25dcc59b04a6 0x7945efc2b301de) (w 0xd4c1ad856e97f7 0x2e445fa88bd17fb 0x2d725ffc48f013e 0x2e4420e8b9706be)) (q (w 0x2ee45fd825296bb 0x2fee2d787029773 0x17fc1a280bf0805 0x87c092820d117a) (w 0x12541a383cd0436 0xf8c1f2842106b2 0x11ac3804345879a 0x16bc37c86bd0bbe))) (q (q (w 0xd1404e86b50d6e 0x2ee4129859b090a 0x2ee60278326868b 0xd125e2cbc50d59) (w 0x17fa1a2c253092e 0xb6452f8c01841a 0xf8c1f2863d0442 0x8861e68495024e)) (q (w 0x49c5d2859b17f2 0x241c228463d879a 0x18f41f0895f083a 0x25c53385f90cde) (w 0x2e94110809d013e 0xf342cd8345024e 0x166c347434584a6 0x1a3e05d84028c7b)))) (q (q (q (w 0x8ec52fc15315b5 0x30424a8bf50806 0x2fe604b8209079a 0x100c11d825514bd) (w 0x299c10483cd0182 0x3ec24b80970bf2 0x2742cd8bf907c2 0x94c31e8a670cde)) (q (w 0xf341048a7517e2 0x3ee1298485068a 0x9564af841d08a1 0xf3412a8bf907c1) (w 0x299c337809d024e 0x241c54e8b9c84ab 0x299c2fc82550902 0x3ec0938797012e))) (q (q (w 0xd141048bf114ea 0x3ee12983cd0b36 0x17fc12ac495068d 0xf8c223821f041a) (w 0xd162cd83cd0842 0x5dc0e881cf0765 0x13c330814d064e 0x22f431687ad05fe)) (q (w 0x19f45e38a8e829b 0x5dc16e86450c82 0x100c0188039064e 0x82c0a6837706e6) (w 0x87c5d281210b1a 0xf8c223843d068a 0x166c1e683e50842 0xd6c5fb414d97a6))))) (q (q (q (q (w 0x8642c683df0baa 0xece2238bf6868b 0x166c10c834507c2 0xb721a2c14d079a) (w 0x299c3238bf50cb2 0x5341ef859b013e 0x27c5fa88bc8bab 0x2f1c29485d68c7b)) (q (w 0x133433e85950b7a 0xb7431f86450c82 0xe4193817709f6 0xdcc1be84030062) (w 0xf7c04f863d06ee 0x19641e68ba50242 0xd141ef85d51336 0x94c07d814d0b36))) (q (q (w 0x9565338254899b 0x175617f804f0649 0x111c0e681e51751 0x1254330c59b17be) (w 0x6bc08880f88cdf 0x16f43d680cf039e 0xdc0bb86550b2a 0x100c01a803d060a)) (q (w 0xd1c30a8613017e 0x10f42cd83cd17ba 0x19bc24a8447083a 0x111c1d9812104aa) (w 0xd1426683e1083a 0x94c2cd814d012e 0xde1e680fb10aa 0x18045d28bf70441)))) (q (q (q (w 0xf342cd8037024e 0x13ea01bc0fb04a6 0x12545ee40cf82a6 0x2eaa0a6c5f901f7) (w 0x73e20188970642 0x88616e85ff010a 0x9563568aa90d65 0x3fc190c4971155)) (q (w 0x18ec336845101b6 0x5c10a8257090a 0x189c31f82210006 0x194c31583470c3a) (w 0xf8c1f283590842 0x85624a83cd0b36 0x2ee2110c61d174d 0x194c16e837706e6))) (q (q (w 0x45d282210c8a 0x10841ac8215000a 0xf342cd83e307ca 0x22210ac03704a6) (w 0x36a044c0c90172 0x5e40a781d910ae 0x5400b8ba102ea 0x3fc04485ff003a)) (q (w 0x194c1a38b970c4e 0x108410a849506b2 0x166c1f183e504a6 0x191430e4017879a) (w 0xe41938bb505ba 0xddc1b984030062 0xe420140c98002 0x187417f804f176a)))))) (q (q (q (q (q (w 0x40648653117a 0x32400b83208193 0xf9421083e306b2 0xf3412980370b36) (w 0x2e3a00bc253090a 0x2fc5608403060a 0x26c59d8ba50baa 0x2e5c30e864b012a)) (q (w 0xf7c1e686530c5a 0x8565ea8a3c81b7 0x10b410a844901b5 0x2d7210ac495083a) (w 0x8540f280db0892 0x36e5d9841d092a 0x123c24a80c90fcd 0x187431381ce842b))) (q (q (w 0x21f406488bd00fa 0x123c24a801b042a 0x1bec5f98706839f 0xb2435b85af0e06) (w 0xb1c35a83cd039e 0x7945fe81ce8443 0x1ad406d83e10442 0x1a9206dc59b079a)) (q (w 0x1ad406d8bb312aa 0x25459d40db8122 0x94c24b80da839f 0x94c2428017006e) (w 0x8443108af0802f 0x20ac33b840302a6 0x36e1e680c1092a 0x22610a82110111)))) (q (q (q (w 0xc168861f0611 0x2e5c31680890c96 0x30424a84030192 0xf8c1f283590842) (w 0x23d2001c3cd0b36 0x540ba40898176 0x88655d85ff003a 0x95e37b85ab0de1)) (q (w 0xb7600d8be715b5 0x28f21a2c0110651 0xf8421681cf0f66 0x54c5a4825705ba) (w 0xa1c415808902a2 0xf3406084030b36 0x125c24a848f1156 0x15ba12bc6b50006))) (q (q (w 0x36415742dd83ca 0x95e12b80168767 0x171c210c253006e 0x2aec4bf80a088a3) (w 0x94c2428450899b 0x4345d7834688a3 0x184e00d8abf0bfe 0x1a8a30ec48504a5)) (q (w 0x125c5de461f8486 0x125c5cc462184a6 0x16f4493463b84a6 0x1e9430d8ac08cab) (w 0x28455f860f174a 0x1ca307c037079a 0xd7407780f701ba 0x8f444b840306a6))))) (q (q (q (q (w 0x94c1e680c1042a 0x221c01b897f157e 0x112c1f081531576 0x2aec443897f157e) (w 0x166c1e6862102a6 0x95c039c63b006e 0x37601b82530c3a 0x1faa07bc43d0ee9)) (q (w 0x130c20b83bd0666 0x1a7408b8aa9098a 0xfdc1ed86ad0d5e 0x1a94228825308f2) (w 0xf8c216889301ee 0x3741e683e5058e 0x121400140f78b36 0xdc12980f7002e))) (q (q (w 0x2df4307400381ba 0x3de05f88e481bb 0x85633081d917bd 0x85212bc1511055) (w 0x1cc1f18253092a 0x1ce00183cd0b36 0x184a10ac2850c61 0xf841a980950192)) (q (w 0x43421f84b707c6 0x120401b859b079a 0x1cc210825308f6 0x16ac3a440038006) (w 0xf8400d80dd050b 0x5c2cd83cd07c6 0x94c21084830ea2 0x376001807308a2)))) (q (q (q (w 0xa163a881530509 0x13341f280c90441 0x10ec54e8611050a 0x120c23d800301ba) (w 0x1cc00b84210902 0x94c2cd83cd08a2 0x2f042ca4003806e 0x2d3426a84d1174a)) (q (w 0x13542eb40178846 0x125432b85f9174a 0x2541298037002e 0xf8400186010136) (w 0x5e2cd892b079a 0x1ce4a28aa10f59 0x2bc2064c9451541 0x2394201837700e6))) (q (q (w 0x16f426a8525174a 0x94c4cd85d10bae 0xb6440a8601006e 0xc2cd83cd07c2) (w 0x5e3ba801700e7 0x5cc0db81b501f1 0x7b448040dd8362 0x2bc4029811101ba)) (q (w 0x165426984cb1742 0x284002808100fe 0x189430a86390806 0x195c1a380f70c1a) (w 0x145c29285c9083a 0x21f431340dd892a 0x645a084cb1742 0x25d406e80010022))))))) (q (q (q (q (q (q (w 0x111c129859b079a 0xdc001843d0896 0x2e8206ec01707be 0x4400c8b410996) (w 0x18c207bc0a10002 0x14942ca82130192 0x32626584d90b92 0x32207cc5c911ed)) (q (w 0x21420185cf09aa 0x173a088c4cb0b2a 0x2bc4201808501f2 0x194c2dc80050222) (w 0x2e9426a85ce81f3 0x16e45e180f90bfe 0xb641678bbd0926 0x107422380dd07ca))) (q (q (w 0x94c2cd83cd002e 0x15c0bb40178006 0x1eb4303899d1252 0x2bc44a286570ca6) (w 0x1ce039877481bb 0x48c26a8b4f01b9 0x2e42018af10192 0x1254002841d0ca6)) (q (w 0x1804129859b079a 0xb3c16c801700e6 0xdec5c740dd8006 0x2d0c5d2840309aa) (w 0x194c32685f9017e 0xb3c06e84950cae 0x18042cd83cd05b2 0x5c039841d0006)))) (q (q (q (w 0x134c26b40dd84a6 0x2f92064c4cb0192 0x3e60b982ad036a 0x2ec44ce80ef04b1) (w 0x194c26e85c901f2 0x3e620e837715e2 0x32407c84d312e9 0x1fc20183770ca6)) (q (w 0x1074002807d0102 0x183431280f68193 0x3741f280c901f6 0x180401b859b079a) (w 0x94c00b80730006 0x5cc0da862e8193 0x2e945f085f9055a 0x25404d84d50a4a))) (q (q (w 0x224c40a83e10bae 0xf34064844b1256 0x5e00b80030b36 0x25b2064c2910f59) (w 0x2bc416780c90246 0x100c0a5815306ee 0x1405d8abb0112 0x5c300859b079a)) (q (w 0x376129841d0006 0x94c1e68ba50299 0xc16c807301ba 0x3740a6825281ef) (w 0x3e600182d900e6 0x8f41bb82970191 0x3e406181510806 0x18041e680f70246))))) (q (q (q (q (w 0x1cc20e8003002e 0x32433a40f784a6 0x125400180170c02 0x164455f897f0296) (w 0x137426d8ba50a4a 0x374129841d006e 0xf3407b83e500e6 0x3e62cd8003002e)) (q (w 0x2842018ba30c15 0xf9407c80191596 0x1cc20e80dd01ee 0xdc129859b079a) (w 0x1ce00180170c02 0x149432a8be117d1 0x2e9446c85f909a2 0x166c22585d681bb))) (q (q (w 0x25404d80dd09aa 0xf341f088151132 0xc00b80730896 0x164433b40178b36) (w 0xdc190825280e7 0x123c0644037802e 0x3760e783e48193 0x2d0c4b38b41173d)) (q (w 0x166c1e684cb134a 0xa044ce40f78006 0x3dc12b8af081f3 0xf8416a88150c42) (w 0xc2cd83cd006e 0x259a07bc25306ee 0x166c1e68b9700e6 0x187401b80170006)))) (q (q (q (w 0xe129841d0c42 0x30424780f70805 0x5e3108253079a 0x112459d80db07c9) (w 0x20ac001808902a2 0x166c1e68495050e 0x5c20e8621006e 0x5e34f800384a6)) (q (w 0x26c04a83050bf1 0x18041f186570806 0xde060859b079a 0x2f32039c5410af9) (w 0x21bc08b869d006e 0xde2d786a30d6a 0x1ab401b87d50d65 0x166c3ce86a50d6a))) (q (q (w 0x123c24a84850006 0x11641a740378d6e 0x1acc12a8acd0ab2 0x2bac1f140db8d5a) (w 0x2edc1048a750c02 0xf342cd86b50d42 0xdc35b8495091e 0x3de1048a74806f)) (q (w 0x9ac15040fb94ce 0x12dc48483e88223 0x92452986ae829b 0x1dd401b8091002e) (w 0x16f41ad8b008363 0x98c2e885d70356 0x15e429882a0836f 0x36c100850b0be2)))))) (q (q (q (q (q (w 0x36e35681170d66 0x6dc0e582b90581 0xf8424a848f17fe 0x27434e811701b6) (w 0x1ad435786ad0d42 0x11e42cd83f707b6 0xf3435b8485002e 0xa8201bc0370362)) (q (w 0x36e15f82c503ee 0xc9a01bc0370ee9 0xdc35240318062 0x6c62e3819c806f) (w 0x672032c06506c1 0xf8c2e38bc5013a 0xdc2cd83cd090a 0x177c1308a82806f))) (q (q (w 0x19ac3d5885103de 0xa7c0f741b784de 0x23420e7c2c5057e 0x73c13288bb03de) (w 0xde01b86a483db 0x299207dc3cd01f5 0x135409941ef928e 0x84e2eb870883ef)) (q (w 0x5a110c58d0439 0x1d540504253848a 0x184435182870112 0xf8400d8495068e) (w 0xf342cd8037042e 0x100a050c48f0eea 0x304415808916b6 0x123c12bc347050e)))) (q (q (q (w 0x163433b4261892a 0x282142c59b16ca 0x166c1e683e10cb2 0x140438240a18d6a) (w 0xddc1be84e909ea 0x47c26a863d0e06 0x266c2c68589043a 0x1b9410985150ba2)) (q (w 0xb1c1f180030da2 0x166c1e680a107c2 0x87426a87588643 0x3dc10485d714e6) (w 0xf341f083e3012e 0xc19086a10b36 0xa1410943218142 0xdc1f0832106b6))) (q (q (w 0xab2109c59b079a 0xa1610e8759032a 0x1bd2190c4f102b9 0x28410987090cba) (w 0x16bc35b40a1806e 0x982050c0a10427 0xf8c1f082d50036 0x1a8c1e6859b006e)) (q (w 0x1a7413c822a84c3 0x4ec050814d021a 0x24400b82610d5e 0xf341f083e30036) (w 0xdc23d84810b36 0x142c29784e8829b 0x15a4279882a8667 0x95c1a9835b179a))))) (q (q (q (q (w 0xf341f083e30036 0x95e35b80370b36 0x1ac4182889713bd 0xff412b83430b56) (w 0xf841f1801b0d6e 0xd3a12bc59b079a 0x95c3bc43438a6e 0x1acc0a68b3f012a)) (q (w 0x4ec1f082c70666 0x171c00b82610d5e 0x1a8c1f182170142 0x14b212bc3cd0b36) (w 0x15a40f080c30cf6 0xdcc1be8b910806 0x25412b834106ee 0xccc359814d167e))) (q (q (w 0xf8c1f0801b058e 0xf3435186af0276 0x2842e380370b36 0x84c1308017042e) (w 0x53617f84028143 0x95e34e809d0d41 0x1a8c14387730d41 0x17c201bc0370142)) (q (w 0x30c0a640a18a82 0x12dc1d78692829b 0xcce2878a0084c3 0xde35b85af006d) (w 0x3f408b87530d49 0x1e7413680da86bb 0x250c15640db8d4a 0x19dc5a9820f0f5a)))) (q (q (q (w 0xd7412a80db050e 0xf6c35180c10d5a 0x10b423c800307ee 0x10742238495002e) (w 0x36e35a869d006e 0xdc06d844b0d69 0x171c2428b3e81b7 0x9543aa86a484ab)) (q (w 0x10b406d87870d46 0x60206dc485006e 0x1ab212ac2030a1e 0x16bc06d435d890a) (w 0xa043d640db8d42 0xd1c07d897a86c3 0x7c40fc819086f7 0xfa62d98716877b))) (q (q (w 0xdea1fec5af0da1 0xdc223841d092a 0x16521bdc0db176e 0x1c2e286230642) (w 0xf9404f809701f6 0x100c14b829106b2 0x3043b98b970476 0x1074001837b092a)) (q (w 0x3dc1ae84a5006e 0x166c5db8209079a 0x2edc104883701b6 0x22da01bc59b01b6) (w 0xdc35b40db8276 0x45c13a81ce806f 0xdc5e440f7848e 0x3ee2dd8424806f)))))))) (q (q (q (q (q (q (q (w 0x73e1e1850f0af9 0xf3417b8be701b9 0x1ac206ec4370b36 0x77c5f143218b66) (w 0x77e08182b3055e 0x1f9a01bc0370d6d 0x125c01b435d85b2 0x1a945eb86b486f7)) (q (w 0x108628a84d8882f 0x9040b08823044d 0x9f404882490d46 0xdc3af80b50eb6) (w 0x24420b442393b6 0x1146060889c8893 0xdec01b84230892 0x13b45784423802e))) (q (q (w 0x944224cbe70b2a 0xde401d859b0172 0x13361e683ff0bd2 0x133405d82330891) (w 0xffc2f4803b06f2 0x1d7c223843507ca 0xf342dc875b0eea 0x1082119c0370b36)) (q (w 0x1ac42ee84218996 0x36c08f86af0b66 0x1ad4351826f12ba 0x108c11980170b36) (w 0xd74357423386f6 0xdc228823286bb 0x51a119c6a10d4a 0x5f60be81810a16)))) (q (q (q (w 0xd12211c2d11325 0xc242a883e5073e 0x1c327868905ae 0x188c31386290c5a) (w 0xde427981b902ba 0x2ec2f78b170b7e 0xec00182890f46 0x1d7c2cd83cd07fe)) (q (w 0x654159415d806e 0x4ec28684e485af 0x1a9c1a382d50d5e 0xb1c00d84230bfe) (w 0xd162a585ea8613 0x1a8a224c8b3006d 0xffc17e84518642 0x259a266c37b079a))) (q (q (w 0x1abc5e884d18996 0x16cc14780d70d62 0xec00b86a314aa 0x1f404883e107fe) (w 0x1d7c2cd83cd07ca 0x8cc1bd8449006e 0x1ad412987ba81af 0x35c03c86a30d3a)) (q (w 0xf341f280910892 0x1e62cd80370466 0x94206bc3df0ba1 0x2bc42768595010a) (w 0xde406b8775086a 0xec2dc879516ca 0x1d7c2cd83cd07fe 0xc0c1844085806e))))) (q (q (q (q (w 0xdc42184510b7e 0xffc01d801700fa 0x1e4119875f079a 0xb6433440d786f6) (w 0x2e4c3e385ff0d66 0xec14786b508a2 0x2143af83cd07fe 0xd64216837b099a)) (q (w 0xdc11980d70eea 0xdec3af80b900f2 0x1a84119837b02ba 0x2160cc821c80f3) (w 0x35e2f5894f0559 0x7da0aec3b90989 0x173c10d8199003a 0x27c2fc8bdc83ef))) (q (q (w 0x8ce1f283e1012e 0xf7c5ee861903ed 0x1e541bc82330b72 0xf342cd83ff0076) (w 0xdc001875f110a 0x1d220fbc37b00f2 0x59c364871701ee 0x2e4c4b382848467)) (q (w 0x210c147858d0b12 0x1ad42ff80f70d4a 0x25c04f82570076 0xf343af83e507fe) (w 0x85c01b80030b36 0x9460fb837b00f2 0x95c35a80f70d49 0x17fc5ec4253842e)))) (q (q (q (w 0xffc04b809f0076 0x166c1e6875f07ca 0xa161bd8079006e 0xa1435682510d45) (w 0x293c1478bd084a3 0x2622142c4a506b2 0x129432182330b7e 0x8cc05c80dc8467)) (q (w 0xffc142803681bb 0x372119c37b079a 0xb3c17e83e9048e 0xffc01d80b505a2) (w 0x3dc34e40dd879a 0xd7207bc6a50d6a 0x1ac405c852f0606 0x8042d9850f1402))) (q (q (w 0xec35a86b30d4e 0xa161e683ff0d4a 0x9f412081670d61 0x202c57883790bde) (w 0x10dc14286a5048e 0xec11980dd01ee 0xf343af80b507fe 0xd640fb837b006e)) (q (w 0x51c0bf40dd84a2 0x291c5cb40238046 0x16fc42140f786b2 0x3de18180f6828f) (w 0xf341ff82fd0641 0x3dc5528af082cf 0xd6452786ad085e 0x1d7c1e683ff0076)))))) (q (q (q (q (q (w 0x9407e8a9681ef 0x284c28788810a5e 0x10b435a869d0d66 0x1ab421f86a70d4a) (w 0x3dc1e683ff05ea 0x105401b816703ee 0x94406e83db07ee 0x3dc352824706f6)) (q (w 0x7dc06e825102ce 0xb0a119c03706f6 0x15b407e827d0396 0xdc41bc84b50bde) (w 0x1a94123880b15e2 0x3dc356842f0466 0xec05a835903ee 0x59c3af83cd07fe))) (q (q (w 0xdc1bd825101ba 0x3c421240dd8d46 0x20fc2118b930b1a 0x25c1f082c91072) (w 0xf8c1ff803b14ce 0xce2078c3cd0b36 0xf1402f86af0a1a 0x77c5c9869305aa)) (q (w 0xbd41638253051e 0x29dc40583b081ef 0x1e3c082837106a6 0x1ab450e84b3095e) (w 0x199407886a701ee 0xec53385f90ca2 0x25c04f83e107fe 0x166c3af8775016a)))) (q (q (q (w 0x7dc1bd80370006 0x1a8c1e6807901ba 0xd541914003802e 0x1e43468036802f) (w 0xd645cb40038006 0x1e602f8254806f 0x15ea06ec4851439 0xd5c19140f18aba)) (q (w 0x59e08982ba81ef 0x15aa0efc821105d 0xac54541f7832a 0x13da015c4e509c6) (w 0x9462a3823382ae 0xd3a129c51d1601 0x9d4373425588d2 0x2b3c57142858d76))) (q (q (w 0x15bc1ba856a8577 0x9c42ad85fa85ab 0xbf43e5427184c6 0x43e08783b08613) (w 0xc86192803309f1 0x14a21a9c8eb095d 0x2e6c257435592c2 0xdee1e084c886bb)) (q (w 0xec602682f50671 0x1f9a1e6c44b0d39 0x1fa21f4c3050606 0x16242f6441582b2) (w 0xf9401b83e2886f 0x85613f8214806f 0x290a224c28f0f8d 0x2254134827b077a))))) (q (q (q (q (w 0xd3a134c50b0a5e 0x202a1dec3b90782 0xa82266c401016a 0x14d415044ed9432) (w 0xba40a084e48a5b 0x14c613786a085d3 0x171610488370d39 0x21622e4c04d066d)) (q (w 0xf0c23a460193ee 0x181e020806088eb 0x8e12381610045 0x177a2abc5571175) (w 0xa0c433445f88be 0x138a306c5ed0bd2 0x1a41c0460f89fa 0xe06598815e80d3))) (q (q (w 0xd962ed83650d15 0x2c7a308c04f1035 0x48410e46138a8a 0x186e02781768c2b) (w 0x1ffa30ec40d1635 0x65c49d46218b2e 0x18ee2d185d08c73 0x2d02097c5a7025d)) (q (w 0x168c407463d8b4a 0x6de12481b68c87 0x173a327c117100d 0x91c0f646518b46) (w 0x19662458a0683db 0x2af2330c5a314e5 0x11d44d746658b42 0x19ae2cb85d08cd3)))) (q (q (q (w 0x136a336c1571555 0x16944b3466f8b4a 0x19ee2d18a6c8ceb 0x89a368c2790ff5) (w 0x2caa372c279015e 0x9d413846f58b4e 0x1bee167885a84e3 0x1d4e1cf80510fcd)) (q (w 0x15f2098caef0261 0x2be23afc3b70aba 0x125c224477584fa 0xe261c485768ef3) (w 0xc9619187530649 0x218a3a9c8170aa9 0x7042be47a584ce 0x2cd426b41c184b6))) (q (q (w 0x183c0cf8a6284b7 0x1eae21680dc833f 0x1c023d9c7ed0bbd 0x2d451d47bb8cba) (w 0x1f9e019815e8fab 0x1fb622d846d069d 0x22223ffc4830425 0x41434e869304ea)) (q (w 0x284a403c0fd0202 0x7d4160480b88e2 0x23aa3c4c2750f12 0xd76257835d07a6) (w 0x1a7240bc8f10d65 0x4945d0481b8202 0x20ae2098aa69043 0x2d82417c4ff0fb5))))))) (q (q (q (q (q (q (w 0x20de15782b303c2 0x136a1b1c36305e1 0x3fc34e4839802a 0x2146105821e907f) (w 0x3a42acac91795 0xb5c10d4857814e 0x216e32e86a485af 0x2154431c5ab0d6d)) (q (w 0x8ec01e840490ab 0xbac1a748878186 0x224e31f82de85d7 0x824093812114e1) (w 0x22de1e98400913b 0x22f62f9860b0145 0x15bc2b6852116a1 0x148632b8bc7073e))) (q (q (w 0x23462fc80bf108d 0x236645e80190439 0x256a47ac3d51619 0x23de56f84b511fa) (w 0x240614c814b0ff1 0xb72483c4430f59 0x176c26485150726 0x2456061891485bb)) (q (w 0x49c422c845119d 0x199c04888d4924f 0xdb410d493b9776 0x265a1b6c1270cce) (w 0xbc452549438c66 0x18e031819a85e3 0x66e10d820d1279 0x6224a2c45b07d9)))) (q (q (q (w 0x1a9a443c887052e 0x135c20284b1063e 0x15641c2857d0a1e 0x14d41a784cb0542) (w 0x10b422d86af0a2a 0x26d42ef88950bba 0xd3a1c2c2010d62 0xfbc22d85d9148a)) (q (w 0xa842ad897b0122 0x8041c282731176 0x1a7a1c2c59d136a 0x40406083851696) (w 0x27cc358869d090a 0x177429682bc870b 0xe161c286a48963 0x14b628a82c712b1))) (q (q (w 0x116c2ec8a450945 0xe145db44a38be2 0x67a2ecc5ab070b 0x2d2a0cfc52f09fa) (w 0x25ec5db44fd8182 0xcbc4a7c3f30122 0xa842ad84a30afa 0x9cc25283f71176)) (q (w 0x1064100850f065f 0x255625283f70d66 0x8042878a3f069d 0x12941fb86b30832) (w 0x25542ef846d08b6 0x128c198894e92ab 0xa840fe855b065e 0xfdc13982651176))))) (q (q (q (q (w 0x81408e432f894a 0x16bc12584b1057e 0xcbc2ee85350542 0xfdc20c89f3042e) (w 0x92e4aa86b3094a 0x2d5a15fc1531121 0x163c446432f873a 0x128e2e388aa8663)) (q (w 0x12c610082490579 0xaa2446c04500d5 0xfca154c18b031a 0xebc34d4891936e) (w 0x1fa609687e88d37 0x1b6439c86f50e75 0x118c49d46f58dda 0x22ec0fe80f092ab))) (q (q (w 0x14440e040f184ca 0x156420985ab0be2 0xee423188cb0942 0x256e23187848383) (w 0x5123e7c0c10f9d 0x9bc4ae82430052 0x257623187868053 0x34400580a91121)) (q (w 0xd3c24e8a37156a 0x1e944da8a4d0382 0x118c4f8824d0d6e 0xb4c26d41c1845e) (w 0x1fb43c244db8252 0x80452188ba8f4b 0x25861538a0c9123 0x143c063860702f9)))) (q (q (q (w 0x216401181610f7a 0x62c100824711a6 0x31c56486a2818f 0x181e1fb846317da) (w 0x1ef65de885b0d41 0x2b12469c9b50c11 0x28dc068800b0152 0x63c4f889b5069e)) (q (w 0x63e35b84630f66 0x63c0e7855b0d6d 0x63e23187b303e2 0x12842f88b6d0d45) (w 0x1a8435b85590b5e 0xe4444683188ab3 0x17c40ae811b038e 0xee41a683490942))) (q (q (w 0x1adc55987b30aba 0x7c42ae857d0a0a 0x27c41dc83f70f66 0x46a0aec4630ab2) (w 0x7c410185df04f6 0x2a5455a838b039e 0xbc20aec46302ba 0xc920e3c4631406)) (q (w 0x2aec048854511aa 0x54c48a897b019e 0x212a0e7c2fd0412 0x92452d41f19512) (w 0x2cac357420384de 0x14545e6827b8d3e 0x118c3c388cd149a 0xbc62f285c7033a)))))) (q (q (q (q (q (w 0x118c26785c70efd 0x1a9c0e78bcc8633 0x22ac231869f176e 0xaac2f285c70632) (w 0x29341a189fb0836 0x157c4b041cf88c6 0xc6623185df1176 0x672192c83512f5)) (q (w 0xda42f285c7129e 0xe2e52684630d16 0x17c42a080c11095 0x1a9c15386b105fa) (w 0x171c5f785ab176e 0xe2c1a1849d13f6 0x2821a1c463149a 0x12fa050c84b04fa))) (q (q (w 0x22c05944a1876a 0x1a2e1758a4a8abb 0x30433b8593112d 0x1dfe23c84048cef) (w 0x1b6441ac24b0709 0x22362d582ab0aca 0xaac2b288350e75 0x254434148d58b56)) (q (w 0x2abc44187570372 0x82c00d893d0bf2 0x233c10d85930102 0x2d0c40284d906b6) (w 0x179400184cb024e 0x20d439c46838b3a 0x159444688d50d06 0xaac25185ab0556)))) (q (q (q (w 0x1974341c6a50bca 0x53c4a88552911b 0x220c55787570d02 0x20400d893d000e) (w 0xd6c467821b0b26 0x49c5a18805129a 0x20626585e50006 0x22345fd856507fa)) (q (w 0x23562d78704911b 0x6c4ce8ba50bf9 0x86c2c9820b041a 0x253e09388cf0cce) (w 0x223432e85ab11a9 0x1cc42e488d8d06 0x252c159816d0396 0xe4c21685db0a2a))) (q (q (w 0x121408389ef0966 0x13ac28883fd0b32 0x1ce34186ad1702 0x1bc42be855b0f65) (w 0xacc0e585ab0a22 0x27bc2598393085a 0x1ab40398485020e 0x2e045fd8683111a)) (q (w 0x233a039c6ad0d06 0xb6a0b6c7570b26 0x24dc31f8bbb16ce 0x23f425989530c56) (w 0x1c3440586c10202 0x132c00185c702da 0x49c4a6835b0a2a 0x1cdc34f86b7100a))))) (q (q (q (q (w 0x1d2a16dc56507ee 0x2154358468390aa 0x233a16dc2db0de3 0xb4c24683471802) (w 0x20145a1816d06b6 0x21541b7873b0dea 0x1c7c49d87ed0e7a 0x85c03982db0db2)) (q (w 0x2dd42bb42db8d5e 0x2abc4a685410a2a 0x1bd63718729024e 0x1b543ab858b1085) (w 0x1f044a98934911b 0xa3c08389ef0fc6 0x132c4468127129a 0x13ac28886f50906))) (q (q (w 0x2dca341c6830b8e 0x41c4f787e30f82 0x1a0a37ac483051e 0x1a0e16d8073148e) (w 0x2abc2f3894f0559 0x1cf442a873b02da 0x1cc34186d90e3e 0x259437a416d85b6)) (q (w 0x1b6c3a286838906 0xb6c0b687390e42 0x67438d416d80e6 0x1e1c352419d8b8e) (w 0x27c4103842d05b7 0x5b40ce84830d42 0x12da0cec6ad00e6 0x1b6e1ce84438886)))) (q (q (q (w 0x1bd647e86531679 0x1bde36786830ded 0x136418f858f0fed 0xacc31c819509ba) (w 0x10b43d981ab0f5a 0x1b6c25a84b3072a 0x1ae44b2810d11fa 0xfdc2e386e30dae)) (q (w 0xaca18fc5990aca 0x3e632982af01f2 0x12d425983950866 0x1b3439b810d0db6) (w 0x1a0c4f8831f07ee 0x67437b89f1063e 0x1bd218fc07302da 0x43456f84b512de))) (w 0x27c424189650d82 0xc7c36a86e90e52 0x1ab40ce816d00e6 0x738d5e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,712789),(3,216055242866692),(11,418877101442646084),(15,515044718053547161499015979150),(17,4706083587042524787242653369860265),(18,586853704731496090487578239174),(19,66497856797758229383905413),(20,76472970675218252400263336),(21,8560320691077555454101),(24,360328107061862407),(27,2515306021959461808328657206476820),(49,3984712917444804714513),(50,32644391690834856225513489),(52,4058707078566841466897),(53,4422080338314117699579800034803847),(57,626470506071758421546230939735),(58,9335137989218249908424),(60,8892235968219517862033),(64,77073153535031413622349865),(66,522477483715870765),(68,47832917008403),(80,77077211818719932001542166),(82,99516339626118),(86,8117540287063193264261),(99,42041723991981112420717556707169263785),(100,235234904478833254124061311020),(103,495452588557656105),(107,906210496653181138926179983422),(109,1031427681043259561),(110,53332488675393),(111,102265387180181),(120,76473450484232698465886397),(122,6375874583),(123,490934695480574020),(124,3320765255824458457120),(125,4612109407376003186714),(135,6815166954715201037145109479039009),(136,1148524020670898357),(151,454892702778163205),(152,15717659148632992979664900),(163,69825095983169),(166,391858252457369607),(173,17531416839961858464342022),(174,5132046384832744769200134623838295),(179,58337681405931764137042065),(183,2951807851952473432101),(189,846776247090577545),(190,4888516330822665503396764843049092),(196,30829748429675369062522886),(199,5132046385739881882798170685382782),(205,207996898847158488266317266950),(207,76473450461726243993059496),(212,594282856124500891624589729940),(216,139101173956660),(219,9335065917328211648672),(221,30239925592079),(224,42041723991981112383819563859805454391),(227,76472970819351584565723336),(231,5172640915810359527676320865910871),(237,563013732344234035),(239,37783212016548400625057860),(244,62126769496081),(246,1139516820879122592),(247,88859848212345678522023959),(248,77076031227103613777657878),(251,508967238280519717),(253,106115355779217),(254,132504104681649),(257,1139536612759609513),(259,85768417296476),(265,1499262),(266,1819489987813892140),(269,3557064724),(272,67627750170660),(273,1139543212245614780),(281,495452590436704303),(293,5172640912183139256850988275523637),(296,508963389318815791),(297,37783101318059662709833774),(298,1013431426824650909),(299,98966516178965),(301,2353039319001465177594694065405998),(304,648580475258634272),(305,106115557081245),(308,9335137994715203707037),(312,631422266376491898638158921885),(317,8412471966127876792373),(322,9334903780586948034588),(336,140200686117036),(340,139650796011693),(348,1148524020670062645),(349,279805279438555332391464910852),(351,3800452665382795665449),(362,62129655373872),(363,292763115857379348),(365,139102986346560),(366,626465670073295999910262874153),(372,1044961021121699973),(373,1031444175731146949),(374,1044961021926867077),(376,77078356079878331315003560),(388,4685981958111746515017),(392,70126220906306276918108296),(396,9408979012006950068417),(400,3800470672084522532871),(402,990909029163655221),(407,454916893846347846),(408,66498779058376528181747748),(409,8892393616748611764393),(417,631425893449085147902411022423),(418,572024230469156911),(419,224306412503116),(425,15053052124237509918810),(426,33853944789819433645621292),(430,67797240130366780028640221297373675526),(432,27203708975713965157236780),(433,1026935627428962436),(434,1139542662422692049),(435,139102516682780),(438,8117540287056481525801),(445,8892344074404938490016),(447,38387453479846891496267846),(448,30829600855720029130375172),(450,42374274412030537461560002275243982901),(452,4888645092304779284478619689754820),(453,77078356133923176916361409),(464,4612140924325849178129),(466,563003284902903825),(472,8560226109437797523465),(473,418870503634346005),(477,8302034751047723122833),(478,132506252427473),(486,85770296336469),(492,14647120165776485146642),(499,50583239688212),(500,31133160660864922755940356),(510,140199007273000),(522,255033179546521786635035754500),(523,666600918867165236),(528,1067416890274258980),(529,27203967239142594794635270),(539,69825632911422),(545,436893149487693853),(548,572019281996005441),(551,29017651170518961356374044),(552,835638),(559,139102919295133),(569,572013781216305199),(570,9335137994716411928752),(574,1824027674583752780),(592,8302034753247350743241),(593,139096677154868),(600,8892199942722308972713),(604,7121298999746992775313),(608,68010268698602296885641361),(614,455617247499249268558897274962),(616,4280108551393277263949),(617,37782953708079925550268453),(621,4280099542543949438981),(630,1148557008569901247),(631,4095641109555126394930),(638,463922444504588329),(656,980486898678163469707078221865),(662,1067461421367615589),(664,139101174472756),(670,1135039063399170237),(683,9335138000214372655293),(684,8892344067255696343127),(686,810733704968315012),(689,495452587550883862),(697,495452587550908438),(698,131954818285649),(706,8389361747),(738,702625319248912437),(740,7969930299079227113481),(741,572019280922140745),(746,391853304319385607),(748,5172640919436804945066951119994933),(761,213856219611140),(762,436900846605959197),(763,213858904293420),(764,218254266122244),(765,76171219038349435975631020),(766,222652312633348),(767,224851335888900),(768,9334921801040758481065),(771,42041723991981112383824066909744128087),(772,1148541615004565708),(774,314473646016437503046470606892),(775,1085497268072390820),(776,4169401049959085973511),(777,34156250045217882449068076),(778,522446697188925481),(780,3252517),(781,328789163828887559),(782,1139534415213011077),(783,106115288703030),(784,69827377856604),(786,3252519),(788,3350823),(789,213861052039244),(790,216060075294796),(791,217707194990636),(792,222105241501740),(793,224854020571180),(794,33852284393686771224117264),(796,37480832969660160073408558),(797,68727664771125),(798,454917444138770437),(800,3252549),(801,563017031214342189),(802,3318085),(804,1751948085346484228),(806,3252551),(807,8892344059559383851165),(808,68727664902197),(809,222657145061452),(810,4612208489865736052791),(811,217709342736460),(812,69826572460049),(813,3318097),(814,47833118335029),(815,33853465129440271045066768),(816,563000534513369133),(817,486444289657053225),(818,563017029335531597),(819,55529901039657),(820,5132046386948807711423298992128176),(821,8389607516),(822,56628540219439),(823,454917444138991652),(824,140202833862860),(825,35060804330885834145431558),(826,454917444139106381),(827,463918595274448951),(829,309521885564075998830773026822),(834,4612208498113818435620),(837,76473007712840831697854670),(838,69824827285557),(839,391858252256043027),(840,8523358240),(842,85771571437601),(845,8412363878087015538769),(863,1139514621720789020),(872,1139511872942481555),(875,9371909852130196578344),(877,436891499951816733),(882,1139527816062607517),(888,835671),(890,2576106203608241187964968470052893),(892,9334903781686459678748),(893,454910297112125460),(937,38085258954455229361668140),(938,4362526749),(939,463922444504809545),(940,287232314215278665492485783558),(941,69827377741886),(942,69827377741879),(943,8892375592454497632431),(944,69825297276990),(945,463909248217432086),(946,463922444504735766),(947,69827377766455),(948,572024230469492798),(949,67624126308374),(950,69825297047574),(951,51682885394454),(952,34088551882774),(953,47832917008437),(954,860244157368016937),(955,69827377922140),(956,572019281995948097),(957,1013428127551529110),(958,968391031363379333),(959,122601385541654),(960,201766424133708),(961,60480052568134),(962,139104396026076),(963,139102986444981),(964,76473450412166856949629085),(965,120958426775616),(966,4280099535397795209252),(967,101709120978984),(968,1892438),(969,835670),(970,69827377872990),(971,30240126828564),(972,572017632124526614),(973,8892199942722308997289),(974,101716972797992),(975,1013428677710029001),(976,69827377872958),(977,572024229194113079),(978,1139543212245557454),(979,30240126607365),(980,8117540287063462060180),(981,121502545141825),(982,3320765255823988736044),(983,959370087072440467),(984,72846082639502610793832584),(985,139102986346670),(986,574473094970082794893887996036),(987,1139543211641512124),(988,1139543210634780829),(989,8264961052936457691189),(990,105565196894295),(991,138544975421525),(992,69825498669118),(993,9335065933273479381197),(994,522464290582978580),(995,572019281996005438),(996,139103321890973),(997,572019281996062790),(998,9335137996364538290345),(999,69825297309751),(1000,72845197092194933510815880),(1001,572025878662783005),(1002,680113367083835445),(1003,10805059632),(1004,571992890495352870),(1005,1044961021927170212),(1006,63777244880916),(1007,33854018585810625662386222),(1008,69823350833184),(1009,69825498456112),(1010,109960826789897),(1011,10847144912193109417993),(1012,250081419315593285390900969476),(1013,9298240004618901356740),(1014,139103053717710),(1015,563003286044147789),(1016,63775365832740),(1017,178676679950412),(1018,572019281996005431),(1019,572010484829143110),(1020,34088551882790),(1021,846777897163399315),(1022,454892702644117542),(1023,100611824279639),(1024,571992890495377446),(1025,53332018634781),(1026,463926291520200745),(1027,9334921797192467095585),(1028,8855464076159572877366),(1029,1139540462392582301),(1030,77078319244940828349309135),(1031,563017031416160301),(1032,11878801440),(1033,508960090515308561),(1034,454914145604223049),(1035,131945757745184),(1036,4612235521359776161861),(1037,10469777441),(1038,508960089106333764),(1039,495452588020785190),(1040,727939572700690847966047551493),(1041,106115557138606),(1042,68726255132717),(1043,68725651447876),(1044,69825297104947),(1045,8302025742198798286993),(1046,47833453846550),(1047,1040457422299799716),(1048,563017031214735452),(1049,68727262117939),(1050,347130055983354161977667371724371957121077),(1051,1819524076029878304),(1052,4280099542541466148869),(1053,53332622934045),(1054,67626274054214),(1055,10469515297),(1056,70125667467947571225600133),(1057,69827176357953),(1058,4280131069389266296868),(1059,14647138180724011745284),(1060,60480052420678),(1061,495452589698629654),(1062,7121298997548305088657),(1063,9408708775686396182673),(1064,63775634268180),(1065,572024230469492830),(1066,1892439),(1067,959353042293014660),(1068,106115691372716),(1069,105558955188277),(1070,60480052568102),(1071,572025877857476637),(1072,29140078370836),(1073,1892478),(1074,8301904129064263073949),(1075,38387490413869084560539692),(1076,455617247499303311754627047497),(1077,69827377684535),(1078,423386198426673174),(1079,9408924951217289207968),(1080,7121271975400449507485),(1081,67627347927110),(1082,8302025743848334500000),(1083,9335065929974206242976),(1084,563017030409355309),(1085,8892344072205848141984),(1086,222657480679500),(1087,972894630654935133),(1088,9335137974922451017888),(1089,463926292795432998),(1090,8523849820),(1091,16949563708181030193928527322701692967),(1092,7121289990349184565393),(1093,69827377684542),(1095,846777897163235461),(1096,626470506366942352223598256297),(1097,14315123807345938309124),(1098,139104396026044),(1099,463918595878494230),(1100,562996688168656916),(1101,572025879736934494),(1102,1764713253186938012756388855562244),(1103,8892402626148500578480),(1104,8302021240249378193558),(1105,360328106927792145),(1106,508966136420106257),(1107,495452589698654246),(1108,1031425481885515909),(1109,69277554573364),(1110,572019282331623472),(1111,56631627399206),(1112,139102986403949),(1113,69827377684545),(1114,131951059410985),(1115,51683154124822),(1116,1139534415280119956),(1117,139101174472878),(1118,3099179116718851145732),(1119,1031445275242733716),(1120,69827377766429),(1121,508942496181780497),(1122,959367338091946117),(1123,16913301621),(1124,8892344075504718643407),(1125,9408924968811891458255),(1126,15302295669),(1127,55528894382121),(1128,14647138180724011712516),(1129,77078356138425127142072526),(1131,14315051745353585434628),(1132,287227478512000198178418868230),(1133,563009333827960868),(1134,3136320334185749331972),(1135,508960089106317320),(1136,508960090381459488),(1137,56826302738913760392159300),(1138,1918587497101152796676),(1139,46733808017428),(1140,31131979875570177766735876),(1141,1837530776884428881),(1142,495452590638030889),(1143,53332488708128),(1144,62126769381408),(1145,307043285955912527111399260236),(1146,51682885427219),(1147,119688342051743856322674717),(1148,53332421550112),(1149,522470889196527684),(1150,572010485097168925),(1151,572010485097603104),(1152,571987392802971689),(1153,869298094457921700),(1154,45633893752854),(1155,240188478467435059386320781341),(1156,508960089911697440),(1157,35737819283488),(1158,463924642386993193),(1159,69826371133495),(1160,1139528917520589001),(1161,69822679752751),(1162,391843407506776071),(1163,995359295028215828),(1164,8523595835),(1165,8523620411),(1166,572019282331623504),(1167,563012082607079492),(1168,69827377897573),(1169,53331683303456),(1170,15053106181727964635217),(1171,522476937181306921),(1172,4362461201),(1173,68727262117947),(1174,508963389318750249),(1175,69827176046639),(1176,69825296998447),(1177,37480832969667857997201452),(1180,33853243727977340482420752),(1182,25390246441303524251942918),(1183,959372835784401053),(1184,1783486479226732583),(1185,33854018585804027250196524),(1186,1139531116745236676),(1187,56631425687559),(1188,56631627227183),(1189,522476937315917860),(1191,3726634151794595733545),(1192,463924644064911433),(1193,463924644199129120),(1194,9335065928317958266921),(1195,46732801359901),(1196,522476937315917892),(1197,1139543212245655765),(1198,1139534415078629557),(1199,522473088353935396),(1201,69825297080375),(1202,69825297129531),(1204,56631627014151),(1205,16980344941),(1207,4685909891720273322016),(1208,563017031416061997),(1209,69823350923296),(1210,68726725320772),(1211,436892599463755784),(1212,4362559520),(1213,3691421716),(1214,9335079425378516115624),(1215,22542538678277),(1216,563013731270139949),(1217,69827377766462),(1218,117110136283270),(1219,990909029164687517),(1221,999917878962077719),(1222,972895727079120967),(1223,69826370846779),(1224,139104395690157),(1226,33853944789827131569438764),(1228,179776191578188),(1229,8389353557),(1231,314465183056012789434441646124),(1232,14905473675745324285998),(1233,563017030409265229),(1235,906210194089666827543604756526),(1236,563012082606932016),(1237,981902929958609095),(1238,563013732344234075),(1240,972894630655205523),(1241,67103352950434537419497510),(1242,139104395894989),(1243,1067478469435760772),(1244,53331616145440),(1245,12027664488512367419431),(1246,463906499438460975),(1247,463901001544548359),(1248,56631426162767),(1249,14462814868921438027822),(1250,1013431426489106636),(1251,123709890928846),(1252,53332488675360),(1253,553999385324347465),(1254,69823350890528),(1255,828762947890700311),(1256,8302034751047723458720),(1257,454910296508121096),(1258,1067416890140016708),(1259,508960090515644448),(1260,121502545141792),(1262,463918595744276548),(1264,69825498578973),(1265,572019281593180192),(1266,572019281593180189),(1267,56826302738913760392159305),(1268,69827377766485),(1269,508960090515800137),(1270,53332153073696),(1271,53332153073729),(1272,139102516584605),(1273,139102516682909),(1274,66498890031625530464845957),(1276,1031445275444158665),(1277,1031448024491663561),(1278,1013430876867567764),(1279,1139540463198052540),(1280,8892393620598513279152),(1281,120960776315013),(1282,4501528025423478710325),(1284,53332488675357),(1285,8302025743298712903840),(1287,1148550411231813822),(1288,46732935602205),(1289,1139540462862344349),(1290,139102986444957),(1291,1031443076219478164),(1293,118761551667348),(1295,292768063391268881),(1296,572025878461554743),(1297,1080994217999245484),(1298,1139543212447015076),(1299,9335137999112780685444),(1300,68723168157716),(1301,7969952814323080798258),(1302,68010268698602297154412704),(1303,572025879736934462),(1304,572025879736934455),(1305,8892393620597372362921),(1306,1139534415481462938),(1308,571992890495352854),(1309,571992890495377430),(1312,8892362086054467592393),(1315,8523620417),(1316,4362469405),(1318,139104060448981),(1319,8523358237),(1320,30829748465705265861550086),(1323,51682885427238),(1324,2089249138005804045390101610545156),(1326,1031445275377049801),(1328,38386715538020300621275180),(1331,1842018980395655174),(1332,123709689569481),(1333,423386197889835030),(1335,53332622778385),(1338,391858251249369095),(1340,4362584093),(1341,53332622876701),(1342,69825498677277),(1343,69825498619933),(1344,47832447229990),(1346,1031442526463664276),(1347,490936345016475718),(1350,572025879535558743),(1352,1044961021658767556),(1353,307037240588872628475169177628),(1354,8892344074404737130656),(1356,9335137996365679403184),(1357,1139534415078695060),(1358,1837521980522930254),(1359,3557179412),(1361,55529028624425),(1366,495452590436966473),(1367,495452590638293065),(1368,8117526740522062389318),(1369,1139543211641315501),(1370,8892344075504718618825),(1371,8892344070555641061533),(1372,121502545084448),(1373,47832447107091),(1377,563003284634443793),(1379,4612208498113482891300),(1380,8523538487),(1383,62127776063527),(1384,1139534415213011140),(1385,999917878961578119),(1386,2353039319001465177594693394219044),(1387,69826371084375),(1388,572017629976780822),(1390,38386900045993434027507756),(1391,53332622811168),(1392,240187571441019956135555612716),(1393,30829305680793252013326340),(1394,191870819483724),(1395,18611017558423014092934938014148599854),(1396,51682885648391),(1397,27203967239144242988359686),(1398,2656412220204165152772),(1400,30830929165428868883472390),(1401,140199812579380),(1402,508967237542551600),(1403,3800484190580187258921),(1404,463904850171043881),(1405,463901001410486280),(1406,314474553411819013518439956524),(1407,69825498677328),(1409,69822679662614),(1410,8302025743848535761041),(1411,4501528025423814213651),(1412,122604070346807),(1413,9999671349),(1415,69823350833181),(1416,8523358256),(1417,51682885550135),(1418,108312298430598),(1419,572008833883758630),(1420,427876053151957025),(1422,1819484489450373164),(1424,31131795439656287464644612),(1425,3800484189480675614761),(1426,17531343052985563626119172),(1427,563013732344225877),(1428,1004372540053184550),(1430,4612194981816908029993),(1431,69827377922156),(1433,2576175538225075449395465706487852),(1434,34156176249234388490338350),(1435,63775634268196),(1436,572024229798355023),(1439,68176163799068),(1442,69826370871355),(1443,143617668984422448746939432964),(1444,62126769553449),(1446,563013732344258651),(1447,68727262249019),(1449,62126769553453),(1450,62129789599789),(1452,436895898468458528),(1455,4612235521361185718349),(1456,1819524072808636460),(1457,572019281995808830),(1459,26391030702085),(1460,1139540463197888669),(1461,52231164903447),(1463,8892402629996791070865),(1464,4362584081),(1467,454910296507981865),(1468,67627347927078),(1469,572019281996005414),(1471,309514329703916443748513726508),(1472,53332152950839),(1473,14647106637931078631428),(1474,56630687752199),(1475,56631426015279),(1476,4279937393164946939945),(1477,522473085803601961),(1478,14647097629632178044934),(1482,572025878461669447),(1490,391858250309730311),(1492,20771540470982129484783957069158268972),(1494,62129655373895),(1499,2089014),(1501,55528894308372),(1502,1032246),(1503,9335137994716076318877),(1509,1892406),(1510,2089062),(1511,490917101146767368),(1515,1139516818529370164),(1517,13429788191944442880044),(1518,1783494178157273166),(1521,217707664891948),(1525,33247747683392912806502438),(1526,139102986444974),(1528,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49c2ed85151089 0x16ac41a8716821b 0x199a040c5650102 0x10045d2807d127a) (w 0x10b45dd80910662 0x16640018adf0966 0x20435b416d824e 0x128a040c69f0946)) (q (w 0x1e2434e419d842e 0x2fb435182a30202 0x11c4103431f81fa 0x5b418f8331885a) (w 0x2a8c352831d0906 0x13763c386a0863f 0x120c2598683885a 0x1a84057869c8dd3))) (q (q (w 0x1ba42e38101082e 0x1a94564869f063e 0x1f3a040c0730102 0x204357431f8906) (w 0xff437140818d5a 0x1214083816c882f 0x1cc18e8b81082e 0x132c4a9416d8102)) (q (w 0x1af421987051272 0x2b7c0f185ab0b5e 0x12144f782b30966 0x2bcc4f88565020e) (w 0x2e0420b831d0d6e 0x1ce040816d00e6 0x25bc37a81471525 0x171c25a84b315be)))) (q (q (q (w 0x1a7c24189650006 0x1abc0408073020e 0x3fc36240738d5a 0x51e170834e8103) (w 0x92a0b6c9d90f09 0xe140f1c6a50aca 0x67e29785dd033e 0x67c125c1010d99)) (q (w 0x128c0b6878508e2 0x3c43f6416d833a 0xe4c352852f112a 0x120c3c2842d095e) (w 0x1e12078c07302da 0x1ab403980f10f56 0x3c619283fc80e7 0x14ec1b486e30d9e))) (q (q (w 0x249c357416d834e 0x5b42518515033f 0x40435c416d919a 0x1aea170c6d304ea) (w 0xc9637382750202 0xe160bc87e702e5 0x18cc09181dd1296 0x189c20bc7cf1232)) (q (w 0x6ac47e8653068e 0x1b9c13a88bb0d76 0x1a7c0cf86f30dde 0x145446684b512de) (w 0x120c0d3853b06a2 0x404363416d82da 0xc94493871504ea 0x233428a816d05c2))))) (q (q (q (q (w 0x18a420b416d8bb6 0x166447e84b511d6 0x145408084830356 0x67438a87b30e32) (w 0x176c13786bf0da6 0x20ea0b6c07302da 0xa9c2af85f108f2 0x7ec036801e833b)) (q (w 0x42c1c98697033f 0x1b5c25984af01fa 0x99413988bb033a 0xfdc36987ed0d72) (w 0x42e2368471085a 0x22ec150855f0be1 0x7ec00f419d84e6 0x3f40ce838d0d2a))) (q (q (w 0xd3c125827304ca 0x20a4075876e833b 0x67c45d42a7919e 0x1a640cfc27304ca) (w 0xc961c986f3075e 0xa9c3a0819f0d35 0x1a940ce834f064a 0x12cc25780fd0726)) (q (w 0x282435f419d890a 0x116c236810b033a 0x1cc0b6842d08e2 0x1ae42168a0882db) (w 0xcc20cec9f30bbe 0x5b60b685df090a 0x7943a0894f0de5 0xd820cfc2b30d3e)))) (q (q (q (w 0x1ae40f083990866 0x6be4f881af0dbe 0x2b7c0d781e50d65 0xacc15784b3096a) (w 0x1214039816d033e 0x194a0b6c16d020e 0xb94078419f95ae 0x1d62078c9d70daa)) (q (w 0x150410e809303ee 0x17c4104897b170a 0x1454078847907fa 0x1b742ce810b0bb6) (w 0x13b42d586b90d9e 0x1b4c371827504de 0x1aca078c4cf0dbe 0x2642ff410b80e6))) (q (q (w 0x23d4104897b122a 0x16bc47586a3035f 0x7de2598433096a 0x1b9a0d7c1af11d5) (w 0x22f20d8c1f70362 0x25ec10e8915024a 0xc2ce88f50412 0x6c42d786f9050a)) (q (w 0x6c635b85c70f16 0x24540a98abb1179 0x16ac36441f78412 0x25fc0fb42a784ea) (w 0xa120fbc15312f6 0x12140d842858d7e 0x1cc0b680f10216 0x6c617080f193b2)))))) (q (q (q (q (q (w 0x170c57c8b870c61 0xf4c212835d0b12 0x36425783a9035e 0x17f4090897b01aa) (w 0x23d4003864b0bfe 0x24542ce821d024a 0x7dc15340d58412 0x1dd42f841af8006)) (q (w 0x15bc2a081b30aaa 0x120425586870ad2 0x24c06a85fd08f2 0x874092891512f6) (w 0x22f206ac59d0412 0x49406a848511ea 0x8244bd821d122a 0x16742ed85150006))) (q (q (w 0x19cc01d83fe81ab 0x21840d985930ede 0x3642b4856f043e 0x176c28a8207095a) (w 0xa9e2d786f883ef 0x1a94242827503ee 0xa1206ac59d01aa 0x35606a81f78202)) (q (w 0x35438d82750495 0x6be08081ae81ab 0x1a940d78101054d 0x354238824b03ee) (w 0x3560d8810b01e2 0x13f2078c19d0da5 0x16ac2b786c90956 0x13b435e82c10396)))) (q (q (q (w 0x177428a81010b5e 0x1a9407e85df08e2 0x1cc07889c90d66 0x3542ef842d02da) (w 0x2ba42fc40d58d6e 0x87404c80930b26 0x195c3d6812110c2 0x1b2c45d88fd0356)) (q (w 0x3c62418adf04ea 0x264049803315d9 0x774430817902e6 0x2b7c47e87ad0242) (w 0x275c48c84b512de 0x6ac34e84831026 0x246407882751176 0x120c25a896f0b3a))) (q (q (w 0xce137869f0d42 0x35401982751035 0x162c266403380e6 0xcc35240f190a6) (w 0x5b64e588528067 0x6761d781e70add 0x177a0d7c1010d79 0x35401984830662)) (q (w 0x3560a98b7a8067 0x42c01988f10d3d 0xce3568033020e 0x15ca085c96b1159) (w 0xfec3cc41b18a86 0x7de2a187cb099a 0xacc15781e10429 0xa9e1d18442850b))))) (q (q (q (q (w 0x2e642380b911a1 0xca170cae508a5 0x66c3334325894a 0x5ca0cdc127119e) (w 0xc0c3c143318252 0x25bc25a435d8a8a 0x17a40de855086c3 0xebe08f84e6871b)) (q (w 0x5e416383fb8a2a 0x79c02988a30ade 0x163c0f7840483cf 0x1a820f7c75705fa) (w 0xa742f743fd8436 0x110e46c897a882f 0xf4c3128b390cad 0x114e3ab81ef0b16))) (q (q (w 0x1f8c3e0893115cd 0xa1222dc919051e 0x2644bd42858ca6 0xe4c55c878488db) (w 0x128e297850b1466 0x270a255c0bb1705 0x2abc441862d0372 0xc8c00a82de899b)) (q (w 0xf5434744e7864e 0x5402a8605000e 0xbf45c28323064e 0x13b62ec86b280ab) (w 0x78e27681e30d65 0x1ac4219846d07d1 0x1214589820711ea 0x78c42a82a701a6)))) (q (q (q (w 0xdc41e982e083c7 0x12d42598adf0802 0xa9e24280c11626 0xa9a170c3670d49) (w 0x78e00185c703c6 0x22ac0f1810105c1 0x78e5c085e50b8e 0x78e0f1831f0d6d)) (q (w 0x143c5f687cd0045 0x1aca011c4a30402 0x1a9c01182a781e2 0x2b7c1c9842d08a6) (w 0x215435884b50966 0x1adc35287ff042e 0xc940b5878f0b5e 0x1aca011c1e30d46))) (q (q (w 0x1d940fb86a70fa2 0x59412080b50082 0x1ac406d800f0d5e 0x9bc30088c50152) (w 0x1ffc3508bd70b66 0x1e3c2d786b70d4a 0x78c351832502d6 0x1ac444082a681b7)) (q (w 0x36c011885501fa 0x1a943ff85af0d6e 0x1a8c192816b0f1e 0xa04318402383c6) (w 0x194c0f081d5055e 0x78c5db40db8566 0x2b7c22d84b482cb 0x150c0cf41f786c2))))))) (q (q (q (q (q (q (w 0xd8422981f7106e 0x1ac456f81650d6e 0x78c192816b10aa 0x8c08384850046) (w 0x9bc30084b08047 0x23604680b282cb 0x1a7c35789550d41 0x1ce45c586ec833f)) (q (w 0x1aba0f1c6d90e02 0x1a7c35186b115ee 0x67c03941f78d4e 0x1cc23182db054f) (w 0x23340cf81e280e7 0x156c2db41e38046 0x3f440883c30afa 0xcc2318a950f66))) (q (q (w 0xfdc0fb807303c6 0xaac4e681c083ef 0x118c54a80fd0d46 0x7dc288807303c6) (w 0xcc23187850066 0x70613786a48067 0x78e42184971395 0x67a0fbc0230d59)) (q (w 0x67e0fb84630f0a 0x67c03981c10445 0x2ef2039c1f708c6 0x8bc35386b103c6) (w 0xe22039c03300e6 0x67e29782e50a12 0xa9c55980290d49 0xf0c0cf84630066)))) (q (q (q (w 0xfdc0fb80730826 0xa43488bbc8053 0x118c0398a9501fa 0xa6019822f03ee) (w 0x1d92019c49702d9 0xacc15680eb01de 0xc24357407383ca 0x67e17886b70d66)) (q (w 0x67c38a810d0dcd 0x1bc435388cd08c6 0x43634f81f70052 0x1ada0cfc319039d) (w 0x67c35980338066 0x43437886a50d4e 0x7dc4ae81f70052 0x1f5c16e410d8d4a))) (q (q (w 0x1cc359419f83ca 0x43401486a70d3e 0x42c35b40738d62 0x20aa085c46305e2) (w 0x1a9408588b50232 0x1aca085c6b308c6 0x42c2318413033e 0xa4039869f03ee)) (q (w 0xcfc02283348053 0x1cc23189fa8217 0xa6358802903ee 0x6d40ad812d15a9) (w 0x2b5c3e38919060a 0x125c34687cb10ba 0x1ce26585990a86 0x26d415c86090be1))))) (q (q (q (q (w 0x2b2435085590d6e 0x2fb41fb80c70d46 0x2abc2a0878b08c6 0x1a9423185c70d4e) (w 0x181c35b40c78d5e 0x2ad43c3875f11a6 0x2fb410080c70a1e 0x7dc23180290d4a)) (q (w 0x5ac1ae8072818f 0xe2c35b86b30d5e 0x118c06386a509ba 0x225a039c02903ee) (w 0x12ac4df40c7920a 0x9fc10a862f0bfa 0x5760ae818e821b 0xab40ca801d0261))) (q (q (w 0x293428a894b12b2 0x166432e82870112 0xa40b58b850d5e 0x1ef2098c07303ee) (w 0x14b419a415d82ba 0x143c1e185db05ea 0x1d8435383ff0826 0x118c147849703c6)) (q (w 0xa40ae86af0b32 0x5760fb80730556 0x1aca098c1311779 0x574098818f8ef2) (w 0xefc1a7407380e6 0x4542604131876e 0x1e9444885dc82bb 0x14bc285895b0e26)))) (q (q (q (w 0x1cf42d787ba833f 0xd0a0cfc95b033e 0x7dc35b86a50632 0x2ef41438023033e) (w 0x2eda0cfc02900e6 0x67e0cf86b70ee6 0x706425823509f5 0x67a0e7c5891559)) (q (w 0x125c07841e38536 0x78c3c786b30d46 0x7dc4ad819f02d6 0x1f1a014c02900e6) (w 0x256c01486b3092e 0xa60cf807303ee 0xa40fb895b031d 0x2cfa014c19f00e6))) (q (q (w 0x8e01185c70eaa 0x8c35185af0065 0x1e1c35289fb0d4e 0x118c4ad86b30d42) (w 0x8e039802903ee 0x1ac2014c4790ead 0xa7c12f40238046 0x8e42a80228067)) (q (w 0x19ba039c0ff1215 0x2c445440f1859e 0x63e3ee83e28163 0x19420cfc14b168d) (w 0x10e445e41e38a2a 0x7de2fc865717ba 0xffa065c0cb04b1 0x8564e083730b1e)))))) (q (q (q (q (q (w 0x23c12e80e101a1 0xf2a12fc5df011f 0x1d61a5834d00ea 0x1d41e189fb06c9) (w 0xc355407588ae 0x139408f83fc84ff 0x95c195832d06ca 0x46c12f87870816)) (q (w 0x12fc1e283c30986 0x38607085de84bf 0x130c13f8a3504be 0x3418b425f88ae) (w 0x97404780d10816 0x38451a408f8bbe 0x9fc070c4570986 0x12fc1e484c30236))) (q (q (w 0x16c4047429f88ae 0x1aac153ca35011f 0x45c12f8003069a 0xa7e22b84c3053e) (w 0xf2c08a82a704fd 0xd2c1a6825f053e 0x97e22b84c3097e 0x115c261834d011d)) (q (w 0x1aa2047c0e1146a 0x99c06f407580ea 0x8c45c86eb0856 0x130c2ef86a908ae) (w 0x23e12f808f08ae 0x22e4501808d0855 0x45404782170d52 0x115c26184bf00ea)))) (q (q (q (w 0xf1403a408d84be 0x115c25f808d04be 0x23601186a880eb 0x23e29a82730bc5) (w 0x23206fc5b50d55 0x97e06f80e18006 0x1282070c0e10d55 0xb3c4ac4267893e)) (q (w 0x150c5bc85ea84e7 0x1abc13986b0853f 0x166c0c742a78d4e 0x104424f89d0831f) (w 0xb7624f83ba85b7 0x1dc203ac49b00e9 0x95c4bd42e18536 0x11ac23186a90d42))) (q (q (w 0x1774137825f0d46 0xcdc19e82f309be 0x99c24f846315a6 0x26ac0078a69069e) (w 0x1a82133c41100ea 0x1aa412b86a312f6 0x1e1c43b811704be 0x99c20884671222)) (q (w 0x76e2c381da84cf 0xbc62e985810bad 0xbce24385490bdd 0xbc2182c14105d9) (w 0x10c41a343098a2a 0x74c0ea8938862f 0x75605789fc83a7 0x5b20f3c3ad03cd))))) (q (q (q (q (w 0x16ec129416d8906 0x111449585d10633 0xc662de8318863f 0xc961e9848d0ead) (w 0x47c2c681e309d1 0x1cb20f1c21b043e 0x872195c0030046 0x1934317432d8b2e)) (q (w 0x14bc3074343860e 0xf4c20e83fe8697 0x5e1ac801686c3 0xd9628b856709cd) (w 0x2b621b3c35f089d 0x10b417843898512 0xe2e16384d507ea 0xeb64e082f90645))) (q (q (w 0x1eb21ddc4691459 0x18dc0f543cb86ee 0xfa604b8b8c83d7 0xff60ac830109f5) (w 0x12da227c3d107c5 0x21d2229c4af01de 0x273c425445b88c2 0x1012234c543145e)) (q (w 0xa4c4c7446d85ee 0x128e2a1890e8943 0x13d2255c999060d 0x26b2258c4f71376) (w 0xa6c57c44c18862 0x126c22a84c289ab 0x112c2c2889889bf 0x75623281d48897)))) (q (q (q (w 0x21fa276c5b91061 0x4b4110452d8122 0x19aa29dc5a70c86 0xffa2a8ca9f0b1a) (w 0x12ba2aac3d3169a 0x100a2acc3a908f6 0x2a443f544038b16 0x159e58886a48abf)) (q (w 0x2c122b9c2530b9d 0x20cc46745878792 0x16943c683e08b4f 0xe7422084b68b6f) (w 0x7ce0f982628b7b 0xcb22e1c5a3158d 0x11841bd432d8412 0x174e0cb82b286f7))) (q (q (w 0x16618a80590671 0xfba2ebc51f05e1 0x2a41f745d988ba 0x14f6137853c8bb7) (w 0xd361a4834d08ed 0x2ca037c1c900dd 0x126c1de40b38012 0x11a20e4c4c30992)) (q (w 0x27121dec4fb0292 0x10340e4887b06f6 0x22b40ca894a8393 0x67a234c5990a36) (w 0x7742b74477841e 0x21c40f988888a37 0x7d445d889483e7 0x1be1c7806e8c03)))))))) (q (q (q (q (q (q (q (w 0x17aa1c7c29b0f41 0x190427346058512 0x1826265891e8c0f 0x13d2307c947137d) (w 0x83c12c462985ea 0x193654c89aa8c6f 0x17b225cc2050971 0xde4191438d871a)) (q (w 0x121c1ca85e906f3 0xca401a830a8cbb 0xe54257430b8646 0x108c1f0466f890e) (w 0xb9405383f28d1f 0x1a661028b6e8d2f 0x102a34dc47f0f59 0x3405946298c52))) (q (q (w 0xfb458a842a8167 0x126c24f834e8d73 0x2d8449882b08d77 0x1afe2cb8b2e8563) (w 0x852362c289053d 0x163430a421586e2 0x1a8a363c5a3101e 0x167c26046c990d6)) (q (w 0xa2c14085f68983 0x1b2e00186a88503 0x22cc35246cf8d56 0x504176800e8da7) (w 0x173c35a46d5801e 0x9dc11546d78a2a 0x4fc4814277827e 0xcfa09fc8591046)))) (q (q (q (w 0x46416e46d9877e 0x1b762c687d885bb 0x173c06b835f0f01 0x10742dc8597110a) (w 0xdf42cb85b90ba2 0x53206bc7a10eb6 0x10c4570414d8b26 0x1b7e56f84b3096a)) (q (w 0x17f431082cd01ed 0x153c4338631002e 0xab40cb85ce81ef 0x83c2778654859b) (w 0x31c24680f707f2 0x2e1417e875b0112 0xf4c07b40c78b2e 0xa4c2f388f50eae))) (q (q (w 0x31e17e8b85018e 0xdd429482d30645 0x2a1a07bc6530b96 0xfe600b862106ae) (w 0x3dc1ba80310bf1 0xffc1e983d50f5a 0x2b7433f8795080a 0xc631886330c5e)) (q (w 0x3de3ad81bd0f29 0x2d3a246c4130f3d 0xa8c09f44ef8b46 0x179e2d08b26827f) (w 0x1852139c5a504e5 0x169426846158b46 0x16de16785b689a3 0x169a103c485040d))))) (q (q (q (q (w 0x74c57345a78b3e 0xee61dc839083a7 0x165c35f81990fe1 0x16e42cb85728dc7) (w 0x16ec20e85d08ae7 0x1b9e1ce8b58883b 0x287a374c0a707dd 0xddc5ca46eb8212)) (q (w 0x36606c888486ef 0xdce1ba83730f29 0x13ee0da81bd09f5 0x1d8a362c1530d89) (w 0xeec4d546ed82a6 0x1bbe22a89fa8777 0x432379c59d0fe1 0x4942ff410d937a))) (q (q (w 0xf3c1e884228deb 0x261a37bc3e707c6 0x16644ac46f988e2 0x1bec1af88dc8e03) (w 0x197a389c2cf07ce 0x1afa38cc435088e 0x120c07b471f8a4a 0x1cde31588d68e5b)) (q (w 0x8e239cc2f712ed 0x167c4b8473b905a 0x1dbe1ca84b48e7b 0x19fc1a385290bcd) (w 0x19fe10a83468bcf 0x110425783570b99 0x1dd61d48afe86af 0x18de2e082930c6d)))) (q (q (q (w 0x12ba28dc51f0a35 0x5a23bcc3990902 0x10441dd41698086 0x11d630084748777) (w 0x2062300c8230d41 0x1b742f5435986b2 0x1ad236ec28902a6 0x103426f47818046)) (q (w 0x5360a6891489bf 0x298223bc21108ed 0x1b8c2ce875b06ae 0x244c0df47878b72) (w 0x45c23284c2837f 0x1e2e21685a68f13 0x1dc411d81b50829 0x11843d441b58412))) (q (q (w 0xc3e1878334882b 0x1a82103c445040d 0x834583478d8486 0x12c02183368f33) (w 0x12602483368097 0x1ad43cfc6bf0d6d 0x127c1c847a98a2a 0x9542644391861a)) (q (w 0x1e7e28a879e84ab 0x109e26384270991 0x1eae02180410481 0x15dc29285090d5d) (w 0x113421c85410f5a 0xa7414a85d10f2a 0x165c35f875b0a2a 0x1ad434e84970b72)))))) (q (q (q (q (q (w 0xdbc55b83c304be 0x1b3c2d7834f0d6e 0x1ea612f87a88aef 0x280415b803303f9) (w 0x104c21385af0f52 0x115455a84290786 0x148c4d180648067 0x1e54433844d06b2)) (q (w 0x16e43ad82950e3e 0x1a7435786930d62 0xcc28186b50d6e 0x2ad42c388c708f2) (w 0x15dc20d84550dde 0x2adc209825f0b5e 0x15043d040338d9e 0x1acc01986aa80cb))) (q (q (w 0x104c20a40338b6a 0x16d424686ce83fb 0x1a82019c6a70066 0x91c3cd4415927e) (w 0x1afc0cc821a8853 0xa5414e87ac8a07 0x1e6e4f486a88aef 0x2304350869d127e)) (q (w 0x84c01986ad0d6a 0x9bc44a897c8f53 0x1a8412187a902ca 0xf1c08e41658d66) (w 0x1acc4c888588487 0x9ea137c2a31176 0x167421685e30a2a 0xb0410286928547)))) (q (q (q (w 0x3a102c0fd020a 0x81425947a98042 0x10a40b282a30916 0x1ac4359889504de) (w 0x81635b80330d5a 0x812137c32b0e65 0x9ec35842058b66 0x29f434e427b8b3a)) (q (w 0x10b435686b70547 0x9ee2d9827a8657 0x66c31c815502e5 0x86c1ad820b013a) (w 0x1ac40938667119e 0x9ec34f86af0d3a 0x6ac13a85c70b66 0x2760b282051176))) (q (q (w 0xcc04e832b0f09 0x276359820504ea 0x7b40b080790239 0x9d445d809d048e) (w 0x1acc3538033040a 0x2762208b3280f3 0x3a08ec58d0ca1 0x87a0f6c0ad0dd2)) (q (w 0x1e2c1b6411d823a 0x145c2cf8684840b 0x95621382548437 0x22da13dc1a70a7d) (w 0x167c0ef432b88f6 0xbfc20241df8a2e 0x11dc11e40c38186 0x238c35042ff8472))))) (q (q (q (q (w 0x213c088884c86b7 0x25d41c5821a8223 0x18ac449421b8a2e 0x168c04285ce86db) (w 0x20242cf8958810b 0x1a821c5c7050e06 0xbac1f6426d84da 0x145c28e84e685d7)) (q (w 0x1d642918656884f 0x24c04c8a750bf2 0x25ec178858b0b76 0x165c10486610cd6) (w 0x19ac1b8883c8853 0x3b43b843718852 0x281223bc4b708a6 0x1e74350447b87a6))) (q (q (w 0x152c498856c8a7f 0x7560ea86a08c73 0x1f0a057c0af0d41 0x164c04246678782) (w 0x1b0e08086c28d0b 0xacc32881950441 0x1a82110c59d0ba6 0x8943504137826e)) (q (w 0x8a611486a0844b 0x1a82113c2270d41 0x8ac350426b84d6 0x8b611686a08457) (w 0x1a82055c0ab0d41 0x92435040a98152 0x4e609c86a08493 0x1a820bdc17b0d41)))) (q (q (q (w 0x4ec3504245848a 0x5060a086a08277 0x1a820a1c2170285 0x223c350427984f2) (w 0x1ba64c286a08ba7 0x1a823acc86f0d41 0x27c4350477d8efa 0x1e763e486a08f17)) (q (w 0x95a30fc61f0d41 0x85c0be4257842e 0x6de0db86a082fb 0x1a823d9c7fb0d41) (w 0x1b4435046e58dca 0xba617486a08da3 0x1a82101c2030d41 0x85c2ae4305860a))) (q (q (w 0x176e2ed86a08abb 0x1a8229ec53d0d41 0x1ebc35047bb9362 0x4fe09f86a08f5f) (w 0x1a8236ac6d50d41 0x294350427784ee 0x2ce10b80b2814b 0x1a82058c0b10d41)) (q (w 0x279c35042178df2 0x44608886a08df3 0x4be16c87c5025d 0x12c216cc59d03c5) (w 0x15da258c4cb0a86 0x15ca2bbc4990922 0x124424c8295053a 0x10a622284288ae7))))))) (q (q (q (q (q (q (w 0x10a42408371095d 0x24843574371888a 0x1ad42098a170853 0x1a8635b86b31536) (w 0xbaa188c4110621 0x11436a42eb881a 0x1163dd8335067e 0x1b560cf861b0bf9)) (q (w 0x4722e1c12d0b85 0x126459a411d8b46 0x83c414834509ae 0x1d1c11c858d0b22) (w 0x2ad414d873f0b32 0x1ae4189840b016a 0xfb41f7874b058e 0x16c424d87050b5a))) (q (q (w 0x16d452e84110836 0x1c5c13387488837 0xa6c2a083890f42 0x22c00780470722) (w 0x2d44fa870507de 0xed42d8830d0e96 0x16d420885ad0ef6 0xed420d834e876b)) (q (w 0x1ae41a743b5891a 0x1044501855d0ef6 0x11e455a441b891a 0x18b432584b08d73) (w 0x1244258c7010a32 0x18243a845198932 0x1d0a3dec5190e2f 0x1acc3de87451462)))) (q (q (q (w 0x1ef618e83f704ce 0x1c543a085430711 0x12c435947158e8a 0x1c5435b84990922) (w 0x2d418e83f70f7a 0x104400783130816 0xe2c38444b188f2 0x1c0c28c87068717)) (q (w 0x1ae42d684b10e16 0x1df41f685db058e 0x2974208831d07ee 0x106a258c3b50b6a) (w 0x12c623c84b10166 0x10443bd88a1069d 0x1fd438b46b98626 0x1d143ae87428e2b))) (q (q (w 0x1acc275838b0e2a 0xa6c384438b858e 0xe2a2f7c89b0bde 0x63412e8a230bc2) (w 0x17bc35b40d181a2 0x1ac08d82670d66 0x15042b0818b0386 0xd3c5348a0b0722)) (q (w 0x11c55a80d10856 0x3c35c84090082 0x10442d68a0307da 0xed427585b514ba) (w 0x106a035c4b1091a 0x22c3bd834f0936 0x1234208800d0bb6 0xb8435b400d80d6))))) (q (q (q (q (w 0x1ae405a806b8d46 0x340ea85ad091a 0x1044056800f0b6a 0x10441f7800d014e) (w 0x29e2dc8afc801b 0x1ad2056c2010665 0x1d5438d40d1910a 0x9ec05680d10d9a)) (q (w 0x2d403587b102f6 0x10b423289ab0b5a 0x1dec0458a850822 0x11842da8455069e) (w 0x1ada035c00d08c6 0x1ac34f81531606 0xd3c3bd85ad016a 0x1ae006846108aa))) (q (q (w 0x1ac38587770e11 0x16d4231842d118e 0x1dec0458a850b5a 0x342308455069e) (w 0x1d1a035c5b10d62 0x1d243a5873f09da 0xa6c28c87c68237 0x1c5c3a7417b8e9a)) (q (w 0x1824384418b8e8a 0x1a820c6c7030e0e 0x16b43bd808b00d6 0x342308455069e) (w 0xcdc56987a880d7 0x9761728a170387 0x1d0a0e1c3eb0385 0x145c3594267871e)))) (q (q (q (w 0x62c133817b0e02 0x16b418e83f7031a 0x46c1f882c704ba 0x3c02383910a82) (w 0x9740e183f105ce 0x1dec24f85b10b6a 0xd3c53489ab0b5a 0x1154231842d0822)) (q (w 0x46e035800d08c2 0x11c1c8829b00c9 0x70c1f882e7001e 0x118c3a4874b0e0a) (w 0x46c1e1806b001a 0x127c2d8877b0b5a 0x1962da8411061a 0x99c1c788ed0dc1))) (q (q (w 0xa741a184f482f7 0x16e43d08879052a 0x5ec38187090996 0x1043d8831d0d6e) (w 0x10b41fb80c5005e 0xdbc035800d08c6 0x1dec08d8a410b5a 0x1942da8411061a)) (q (w 0xee402380c48083 0x1dec03580410a82 0x16d408d830d093e 0x3422a8461069e) (w 0x115c23389aa801b 0x196564872a8083 0x1ae11b85911219 0x77c495801d1649)))))) (q (q (q (q (q (w 0x1e8208dc51711b6 0x65c35f417b94c2 0x22520c5c12102e6 0x289c568418d8a62) (w 0x65e00689ff0c3a 0x70e17a84f31365 0x8ea035c15300d5 0x2f3a0efc151017a)) (q (w 0xd7c294425d8242 0x9ee0a9880084cf 0x4c62848131067d 0x6f60dc81bd0ff1) (w 0x2cdc277812704cd 0x54c5404267830e 0xb9e222855085c3 0x12da186c433120d))) (q (q (w 0xf1c199c6ad0d2a 0xb9419a83930786 0x1af219bc42d0a12 0x16cc3cb870905ce) (w 0x20bc08f8a170122 0xfdc011834d0636 0xb9a19bc4a5066e 0x25141a742e78122)) (q (w 0x1ad452082e51222 0x1aac542869d05ce 0x118c13742e7866e 0x860108a16866f) (w 0x285c35a809103c5 0x167428482e5066e 0x3435641e385ce 0x285a0f1c2e703c6)))) (q (q (q (w 0xb941f681e30166 0xd3c1db830e83c7 0xb9c42b8a1685cf 0x78c4fc846f08ba) (w 0x4c2187c2e50a12 0x27e422e830f0042 0x285a010c2e503c6 0x3a098c021015e)) (q (w 0x78e17280210f76 0x78c17383bf0215 0x142401082e905ca 0x4c41c9833283c7) (w 0x42c1e3842d0dde 0x1eec28482e9001e 0x78c172802107da 0x4c608286928043))) (q (q (w 0x27b435541e3878e 0x84207839303c6 0x78e01084130d5a 0xb9e010840f0d55) (w 0xb9a174c3150671 0xec427c430f9592 0x1a7c358815302ea 0x78e0f1850905ca)) (q (w 0x160c2c486d709c1 0x8c28482e503c6 0xc5608f87da83c7 0xc3c431850903c6) (w 0x86010840f0d56 0x1ad408f832d0275 0x8417380230fb6 0xc2427440218a12))))) (q (q (q (q (w 0x8601086a283c7 0x1732173ca470d6d 0x14bc27043098b2e 0x1382187c50905ca) (w 0xb9428485af0f3e 0x8618786b50042 0x902187c4831135 0x3a09fc13f0f1a)) (q (w 0x2a6542877d0152 0x1514181884907fd 0xd42ff42418902 0xcde0de85ea8667) (w 0x15aa19cc42d14f9 0x7860f0821d0332 0x15a219fc03d02b5 0xdf45a243438752))) (q (q (w 0xd1a1a6c99506aa 0x2de21c5c4910932 0x1dc20d6c92f035a 0x4ba1d8c7f90072) (w 0x27542f0412f813e 0x161449943b58b12 0x24ca1dbc3cf07ba 0xf842698595083e)) (q (w 0x16944738219076e 0x1a0c1f141998332 0x97c35182370b26 0x1adc2d680e08433) (w 0xee601186ce876f 0x12fc11c80411315 0x1f1c2f584790b1a 0x29a414d85430822)))) (q (q (q (w 0x104403a83b70d66 0x193401243bf81c2 0x3428780ad0402 0x11d41e1841100ea) (w 0x26ac02087b6815b 0x8aa020c41100ea 0x314005808b028a 0x15c43bd8391008e)) (q (w 0x14d42998025069e 0x2be429880410bba 0xf0c23a80ad0d3e 0x1d4006822f077e) (w 0xedc070829b0822 0x962d886b08017 0x102a005c0e10016 0x12fc1f783830aba))) (q (q (w 0x127c30e840d0f12 0x10623180230d56 0x11e14d8af90049 0x22e34f80410d9e) (w 0x22c056c5ad0d6d 0x95a045c0410d9e 0x31628a871316d2 0x104070c5ad0d9d)) (q (w 0x9cc30780c48707 0x31610484cb025e 0x24721c8c59d0b89 0x131428a86b30726) (w 0x11ac08b8b6904d2 0xdbc06286af0722 0x22c367849f0b3a 0x10435483830d6e))))))))) (q (q (q (q (q (q (q (q (w 0x1b3c012800b0d4e 0x155c28840418082 0x132415b8a990af6 0x119c29985e30782) (w 0x31612b86a88117 0x1712134c7b912f6 0x1041a78457142a 0x9a613486a90b3a)) (q (w 0x103426f837b069d 0x15ec0e2817c86f7 0xd8c4db819100c2 0xadc05981c70116) (w 0x161c1328275056a 0xdec45c80750d16 0x2b4430e840d032e 0x118c011808f0d56))) (q (q (w 0x22e020800b04d2 0x1aac2068b0b1171 0x9d42e2408f8046 0x6a404886fa8167) (w 0x171426b858f022e 0x145429b86af059e 0x1a9c04584670bc6 0x2c04786a90166)) (q (w 0x115c2ef408b8b3a 0x1aa4059808b069e 0x1062ce808f0082 0x104354846309b9) (w 0x23e02084dc8117 0x177428a859b054d 0x10429885b1112a 0x1aba059c00b0116)))) (q (q (q (w 0xca40f3817d859e 0x1a9c35986930aea 0x22c005869f0fca 0x1d4059834f05ba) (w 0x1aba059c08f08ce 0x92435386f90406 0x14c4047842d0166 0x23e005808b0082)) (q (w 0x1040db84bd09b9 0x1b40c840b3811e 0x177200fc349003e 0x2054357406d8a62) (w 0x65e0a980248323 0x6a60c88593046e 0x10b434f827d0d4e 0x6de005808b0166))) (q (q (w 0x18c20bec17d07cd 0x48c2db41c58daa 0xa6414981c50d5e 0xf440be86b716ce) (w 0x72c35381910352 0x14c40db85ad0582 0x2cc34f800b0082 0x23c25e842d0116)) (q (w 0x16b414d86b682fb 0x544248868e8323 0x8e411e876d0b26 0x16fc24884248353) (w 0x17e429083cf019a 0x166c0d480bd0d3a 0x6a444a86b28353 0x2cc34f86b70322))))) (q (q (q (q (w 0x5f42d6836f085a 0x104298808b08d6 0x54430d4191830e 0x1bdc0a882188353) (w 0x22c216859b0082 0x1a720dbc0b30d3e 0x25600286f7012a 0x93c29c81fb003d)) (q (w 0x5cc3f2819f00da 0x6a42f9401f82f2 0x64400f81350c2e 0x133c04784bb097a) (w 0x2cc34f809502fa 0x166c216846b06de 0x7e045800b0082 0x19c026807b0fc9))) (q (q (w 0x9dc08f814102ea 0x6dc04881970456 0x7c0e582c104fa 0x23c25d84bd08ce) (w 0x2cc34f853102fa 0x2c020846b06de 0x1bdc04d869c803f 0x10b42cd801f0002)) (q (w 0x1a9c045836f08d6 0x119c22b834f0016 0x22c13f804109ba 0x8d41ea88968017) (w 0xbf4067401f821a 0x13614887728083 0x1a92033c299066d 0xa3456e406d902e)))) (q (q (q (w 0x28bc44d8b5f168a 0x22e2dc880f0a86 0x1832047c6d30d69 0x197c3034095869a) (w 0x124c1bf409b8cae 0x1ada059c3730a9a 0x23e1fb83b9011e 0x1b6c23e876f068d)) (q (w 0x436318863311fa 0x9f42da888b0d55 0x1ad415286b7026b 0x150c012414184be) (w 0x5f6001879282f3 0x57209ac1350425 0x29e434e41918822 0x1b7c4dc869a833f))) (q (q (w 0xc8c00883328353 0x10fc34e40118652 0x7163b386b6836f 0x1bfa0f3c4ef0c61) (w 0x1a7a0fdc00b04be 0x9b411641838306 0x4ee09d869e8407 0x1b020fac1f50589)) (q (w 0xc7a10cc71d087e 0x8d622282f10ef2 0xef2127c3731561 0xbc2132c54305fa) (w 0x1f4434f4269888a 0x18141be894284ef 0x202152c58d1052 0x23c06f4081820e)))))) (q (q (q (q (q (w 0x1c02047c5af0556 0xa9e2cb852306b2 0x2cda15ac50f0d3d 0x104c22d42b78b46) (w 0x44e08981f2858b 0x4ba0f9c00d0cd1 0x6cc0d6412f8b52 0x6ce21e8718835b)) (q (w 0x2ca16ec5810769 0x49444e40b38606 0xcce28e8364863f 0x1a7a0fcc1f90d3d) (w 0x7fc34f4137826e 0x806100869e83ff 0x1a7a19bc50b0d3d 0x143434f43498a02))) (q (q (w 0xd96282869e86c7 0x1a7a1b7c5070d3d 0x92434f4247848e 0x17e02f869e8493) (w 0x1a7a02dc05b0d3d 0x91434f41398272 0x5860b0869e848b 0x1a7a0b1c1630d3d)) (q (w 0x17434f413d827a 0x5fe0bf869e80bb 0x5120c0c1810d3d 0x5ac0a1414582d6) (w 0x9360b5824c8287 0x46a0b5c16b0a25 0x97435f411b8b3e 0xdce21888ee84bb)))) (q (q (q (w 0x50a1bdc13b09c9 0x50e27284e10346 0x98a0d1c1bd0465 0x164c5d2416182c2) (w 0xa920cdc21d0336 0x8e411e820f0372 0x16e414486050e7a 0x8ce2cd844e8373)) (q (w 0xaf2131c27508bd 0xcdc2bf42a58492 0xfc03b437f8402 0x2bc101403f80f6) (w 0x1a3444d845080f7 0x23435a4203892e 0x80e0018203011b 0x2e400080511041))) (q (q (w 0x15cc44d40b98c4a 0x16243144383945e 0x1f1c2f580b508f2 0xe462a1829b0ee2) (w 0x1a8a1dac09f15c5 0x4f417643b784be 0x142436c413d8692 0x26345b142e385c6)) (q (w 0x7e40c142ed8f8e 0x7be24b81ee83f3 0x6e00e801b0f2d 0x147415b86f5068d) (w 0x1d4c2b443b984a6 0x190416f43bd8a36 0xee432b80010baa 0xc221dcc5170a3a))))) (q (q (q (q (w 0x7a184c51d002e 0x3d43ab401f8462 0x153c3d040f5912e 0x2e1c1e54231851a) (w 0x219c2f587830f2a 0x1362146c5b90996 0xefe2d18525025a 0x295a1e0c43f031d)) (q (w 0x284436643c7890a 0x54c40f43cb84ea 0xf4624f88c8879f 0x1c3c005825f0df9) (w 0x1ac0e183ce84bf 0x4ec51241c38536 0x46408843cf866e 0x1860b180608223))) (q (q (w 0x10635880410d4d 0x58e34e82570895 0x131c261845514d1 0xb1616286710826) (w 0x17c424e848d069d 0x23c35243dd941e 0x421f5c6a307cf 0x25ec008c09707be)) (q (w 0x12dc4dc8a9d07db 0x16b435543ef8752 0x23c35143f18006 0x102e23b84ae8813) (w 0xc0405e81590ec5 0x107e2da86a28837 0x1ad2215c3b70d69 0x1e9c46f44338016)))) (q (q (q (w 0xe64491401b8036 0x41c47c890901b6 0x4de09b81f881b7 0x45419e84590775) (w 0x10441e2805f02ba 0x209c16381e2822b 0x78e401869c82bb 0x59a0b1c1630d69)) (q (w 0x5840c0416783fe 0x91c0ff805f02ce 0x7fc02f818282c3 0x7e634a82608303) (w 0x90a0ffc44111c1 0x156c2fd857d113e 0x9b429887590c02 0xea415d424384d6))) (q (q (w 0x3ac1f742478036 0x986104823b0ff2 0x17602d805d001d 0xa5c06188f515c5) (w 0x6c3b9848514ae 0x1b9c4dc80f88187 0x36c083872511f2 0x3e6180861081b7)) (q (w 0xc9a119c0970465 0xaee1cb804f05f6 0x25ec10e83df02dd 0x2faa0b7c2090b36) (w 0x52c0de81d1052e 0x5bc20542fb8412 0x2e220b7c3a904c2 0x114c58c4261850e))))))) (q (q (q (q (q (q (w 0x94c0ed433d895e 0x3b45678239041e 0xcf4229847f0912 0x9c11541db895e) (w 0xa1c5a440278156 0x6a62de81a88157 0x13447a831f0de5 0x15aa143c48505f6)) (q (w 0xc0c27987990632 0xf540af840709e2 0xf44364005800a 0xf605185f9043e) (w 0x60008b670ce5 0x1631280050079 0xf6108807d0475 0x17442e7844706a9))) (q (q (w 0x8ee10486148147 0x66a130c59b04c1 0x2c2c50d419b824e 0xc7e32284e685f7) (w 0x13ba08ec0910239 0x1a9219ec187132a 0x278c3594399820e 0x29f21ddc5ad0d6e)) (q (w 0x1a9a1f7c6c10432 0x122c05643bb8776 0x194c158899e880f 0xe3418083208563) (w 0x65410e858d0b22 0xb5c1598a6707be 0x1a1c1a384b30562 0x23fc25a83950ca6)))) (q (q (q (w 0x135a0cac59d0dce 0x1abc13e82cf086e 0x284c11184b90a2a 0x1a9434986b504ea) (w 0xe5421681b3032a 0x101c25a84b30756 0x167405683bb0aca 0x17e403e821e832b)) (q (w 0x6560ca86a88367 0x1a9a158c2750971 0x17d434e4195832a 0x6563548195080e) (w 0xed44bd42d7820e 0x153458b83b1016e 0x243c14d876d037a 0x2baa190c3ed153a))) (q (q (w 0xa6c4bd87c10762 0x12bc1cec39d071b 0x59c09843b58916 0x1a943c786a30282) (w 0x1ad413a83210263 0x1a9425684a9087a 0x34613a80d082cf 0x19bc06883b50261)) (q (w 0x2b416b86a502ce 0x622068c6a7032a 0x20c123413196a6 0xa242e086370ed2) (w 0x82451c88010072 0x34606886a88107 0x122c0b3c5ad0495 0x1aca123c19501a2))))) (q (q (q (q (w 0x3f41cc81631102 0x6bc0db84af0752 0x344083878f048e 0xc820b1c6a7032a) (w 0x59c10c84ad0952 0x6be0ca80d102c6 0x12bc36083950739 0x59c0d782471422)) (q (w 0x1b0c0ca80d102c6 0x2b2068c19501a2 0x441f24163948e 0x14446e834707c2) (w 0xc8c194835105f2 0xb416382ef11f6 0xd0c28a84e309c2 0xea42ce80f90a86))) (q (q (w 0x5ac35980d10d62 0x4635380ad01a2 0x1ca43a58b230e89 0x1ac459186ae805b) (w 0x2174590821c81f3 0x150c0938469025e 0x3e439287230e42 0x3442ce8011005a)) (q (w 0x22c41a140118b5a 0x7740908384805b 0x152429087ad0c4a 0x10b4217843b005a) (w 0x122c48d84af0c72 0x1a9207cc2750752 0x13ac07c80d101b6 0x4606880ad0022)))) (q (q (q (w 0x4406dc9e90d69 0x78c35386b3015a 0x3e61f787288023 0x2ce42a682f910e5) (w 0x219c20b87ac825f 0x13c0aa817482cf 0x1abc5df86a482ab 0x2ddc523816b8d6a)) (q (w 0xac20cac42d087a 0x1ad435286930282 0x122c4f484af0756 0x2b43518195148e) (w 0x46353801101a2 0x95c0c74195836e 0x984008c011032a 0x5bc008418f81a2))) (q (q (w 0x5be2d6874f01a2 0xe341ef839506f1 0x65621d890f12f6 0x1d120b7c01102de) (w 0x1c6c5bb83cb0446 0x63c0b781950ea2 0x3442d6842d087a 0x19bc1da416f8022)) (q (w 0x5be008816f015a 0x63e48785490719 0x16b4394843b0e4a 0x14bc3318720832b) (w 0xf7c0ca8a130a2a 0x1c9c130870d12f6 0x2e220cac42d087a 0xe8c0c741af8512)))))) (q (q (q (q (q (w 0x1ca40ca87250816 0xdd44d0418f8b5a 0xa6c20585fd15f2 0x240410481df121e) (w 0x654119818f0aca 0x2fc42d6816f0e52 0x3e2008c0d10022 0x462d6801102de)) (q (w 0x3e62a581d115e9 0x265432282df0cb9 0xadc467867d024a 0x61c10584ef04ce) (w 0x49621884410b72 0xbb20b7c34909c5 0xd3a0c3c2890faa 0x63e333807507a2))) (q (q (w 0xbaa0cac7bf0d51 0x1aa20dbc49b093e 0x2b3c0df41df879a 0x1a620ddc2990376) (w 0x69c01f807700de 0x22241618859034a 0x63a01fc3c90232 0x1be2068463036e)) (q (w 0x7ca03bc46b0f09 0x104403a8a991356 0x2f405b85f880eb 0x53c0d68176816f) (w 0x5fc0b48182831f 0x7600e873682d3 0x5ba0d2c32b06a5 0x25c443341a78a2a)))) (q (q (q (w 0x168c2dc8a8d1236 0x1ddc1b385ce835b 0x15143f941b78b72 0x6fe2b7856d084e) (w 0x33624780cd01f5 0x3ee2a181c1145d 0x23a20e0c2090885 0x28439d41e389b6)) (q (w 0x1a9c01086ae8143 0x43e08784ae83e7 0x42e19a810b0635 0x1adc35781a70d7d) (w 0xf6c3c9808d0d62 0x69e2ce87f1023e 0xf403f86370311 0xb7401a8067117a))) (q (q (w 0xfcc16388df103a 0x279434e827508e2 0x69c09689210d6a 0x1acc35686b70d4a) (w 0x1fc410f80190122 0xd61ed82090b3a 0x19e10481bd0375 0x1aa400180110d55)) (q (w 0xd618e80350d5a 0x200403383b10261 0x1adc1d482890106 0xd601a86b30d5a) (w 0x19e0de866d15e9 0x248434e880b0d69 0x1fc410f81330126 0x1a9428a82090b3a))))) (q (q (q (q (w 0x18bc30c85690036 0x1fe25083a916aa 0x17e403f81b31471 0xff425080d10c5e) (w 0x150c03386ab16aa 0x1adc0b683a90036 0x82401a86b30d5a 0x17a200dc31d0b3a)) (q (w 0x1a7201ac549090e 0x19644f286930226 0x1ab4359878f0d4a 0x291c00d86a30d6e) (w 0x1aa200dc6b70d5a 0x2dc29040118022 0x246c3b687c105e6 0x2852033c48b0536))) (q (q (w 0x27944f5869d085a 0x278c08386a50916 0x1acc35686b70d6a 0x20e3b386a280ff) (w 0x246c4f587ef16fd 0x16e432180350916 0x1adc07c83a900fe 0x6e359801b0d5a)) (q (w 0x1674428852d1255 0xbf40f88764806b 0x1acc0618bb680ff 0x6c2d686ab0d5a) (w 0x3e621885588187 0x101402886490c7d 0xbdc15d873909ce 0x27ac05c84410cae)))) (q (q (q (w 0x3e41028287090a 0x16b435583a9011a 0x1acc20c80c307b6 0x6c2d680e10d5a) (w 0x20940f340c3863a 0xdb432089490666 0x5432b8653037e 0x1540ad4015864e)) (q (w 0x1c427c803902e2 0x162420185471302 0xc2449585690ade 0x54220851d03fe) (w 0x90417e89dd064e 0xea404680f90186 0xf6c35986ad0d56 0x167400d80e10b5a))) (q (q (w 0x6e0fd8710802b 0x246414a80e904b1 0x1cba01cc5b90416 0x6c39a407184be) (w 0x1eb427d87a08037 0xc941fc850310ce 0x167442882fd0166 0x3a6219842a8187)) (q (w 0xda07cc6f10f25 0x1aa40d98a4f013e 0x10342c585bf0932 0x18140f0862f0f8e) (w 0xa2451c818707fa 0x2d142528209137a 0x167400a80e90d4a 0x1aac2d686b70a86)))))))) (q (q (q (q (q (q (q (w 0x1aac20f80f90d66 0x2d7c3218576802b 0x226c2dc8a2f006f 0x1adc2a1859d002a) (w 0x3e435986ab0b5a 0x1a8c3c782648227 0xbf42ce80fb0116 0x3e43598003011a)) (q (w 0x30403f408b8226 0x3e442d80fb8572 0x4c604586b70226 0x22e098808b1779) (w 0x1acc358820310c5 0xc04641318f26 0x226a00ac0150267 0xde2a18a2f006e))) (q (q (w 0x16242c7867b0ead 0x1044868abb0a8a 0xc74104814d02a6 0x1acc00a84eb0116) (w 0x106098811305fa 0x212c27d807d0771 0x30c2a18a2f0d7e 0xbf400185cb064a)) (q (w 0x44c02086a30426 0x22c3598131002a 0x13bc1b3892a802b 0xe1c3d240418b3a) (w 0xcdc29785790afe 0x22e19b8a2480fb 0x44e2a7829d0f41 0x246420e84990081)))) (q (q (q (w 0x45c0e440418b3a 0x56e0b186ac8263 0xa2451d8b6b0f45 0x5403e86ae82db) (w 0x13cc197816680fb 0x122c3fc87c10a9a 0x1f448d829b121e 0x4400a86b50402)) (q (w 0x3a407c831d0d5a 0x1aac2d686b70d4a 0x1a740d5810c80fb 0xaf413a88bb1236) (w 0x1a8c3c78141100e 0x1ad407486ad00fa 0x80435585ad0d6e 0x71203ec0150d4a))) (q (q (w 0x17f2086c6ab0b5a 0x1a7404c80930836 0x179a0a0c0150262 0xff44b483f90a9a) (w 0x27c1f481b50602 0x18cc0a086a9012e 0x542b286310c5e 0x25e2d686b708e6)) (q (w 0x258c31b80f30471 0x1ab451480970526 0x1aac2d686b7021a 0x3e4104807d0d4a) (w 0x1aaa03ec6ab083e 0x71a04bc07d02c6 0x27e037840d05f6 0xc7404f80970d59))))) (q (q (q (q (w 0x134204bc6ab002a 0xeb40cc816d0b16 0x132c13982cf01e2 0x1ab434e80770d5e) (w 0x25c35480d112ae 0x542b2831d0412 0x1f435585ad0d6e 0x1aac35a841f01f2)) (q (w 0x1eb42548972812f 0x16e459c8431133e 0x293c02080a6813f 0x22141af83db051e) (w 0x16b435b85b90ca2 0x3c44a881988083 0x18341a684cb059e 0x27c02086a91336))) (q (q (w 0x16e4442865106be 0x159403e80970462 0x16b435b80f9002a 0x22c357407d8d56) (w 0x22e00a811f025a 0x1ad404586f3083d 0xefa045c07d0d56 0x1b8c20f40978996)) (q (w 0x1aac2d686b70116 0x31c0bd407d80fa 0xc9417e83f90166 0xc94316862303de) (w 0x23417e80b307f2 0x22e07c807d0006 0x2edc07c80fb00f9 0x22e352808b0d6e)))) (q (q (q (w 0x18fc273839306fd 0x1afc31586af0a2a 0x2cc38f83f9064a 0x22c35282fd002a) (w 0x1f407c8003011a 0x2ab41be8756818f 0x5c2c4858b03ee 0x2ec33080850256)) (q (w 0x8245c2897b0de6 0x1fc5db80bb85fa 0x64c06386b70542 0xc04686a50116) (w 0x7aa03fc07d01f2 0xab40e085f90212 0x296400f8089055e 0x26f4514832d0032))) (q (q (w 0x16740018209170a 0x2d841d981b68033 0x8c40618653013e 0x2cc1fc8325110a) (w 0x84c2ce800305fa 0x542b280190d46 0x3e403e8003011a 0x1a143fb401980fe)) (q (w 0x41c110401f8b72 0x1f4001808d0032 0x3640db408980fe 0xc05983250186) (w 0x100c042408b8b3a 0x2edc17e82090176 0x884044808b0d6e 0xc046807f0032)))))) (q (q (q (q (q (w 0x1aba00cc0f900fa 0x1bcc551811f0696 0xa8a03ec019002a 0x1f45e5407f885a) (w 0x1034102407d8d6a 0xa3c06b40898032 0x246c1868a7c8117 0x1a7419c8bed0356)) (q (w 0x4400a852f1016 0x1adc012812f063a 0x87205dc6ab0b5a 0x14ac33c85f3041a) (w 0x5544a582cb05a6 0x2ec3578127100a 0x542b280e90d5a 0x1aac01280190b3a))) (q (q (w 0x9ec20f40bb8d6a 0x642d686b7004a 0x2ee35580bb0d4a 0x30e2ce81251255) (w 0x163c1eb81e30ff9 0x274310842506aa 0xd5c07386350ca6 0x6a453786310f2a)) (q (w 0x30c08989830916 0x167400a8565025e 0x2ec2dc80250032 0x31e35585ad0d6e) (w 0xd5410582950195 0x1afc089888506be 0x1ab409880890d3a 0x542b283db018e)))) (q (q (q (w 0x1adc05d85b9004a 0x22635286ab0b5a 0x16e400a85650145 0x64012859d1646) (w 0x2652051c5ad0d6e 0x246422384350932 0x44c051892b09de 0x159404486a91646)) (q (w 0x16742d686b7002a 0x2ec35580250032 0x2c8c4cd80948113 0xd7c04f80410d52) (w 0x2241188651110a 0x9400c80150aca 0x16b435b80bb0b72 0x40447b40418d56))) (q (q (w 0x26404985f90916 0x104090815510c2 0x1aac00c85ad0d6e 0x202c210816a8113) (w 0x44044869d08e2 0xc7435280e90d5a 0x4842ce86ab002a 0x1ac435a80190082)) (q (w 0x764588401180fa 0x10435585ad0d6e 0x1e52008c0110032 0xe2c0fb815f0a9a) (w 0x17f42ff85270c4e 0x144106863b0b9e 0x18540c585b9009e 0x44430825d0476))))) (q (q (q (q (w 0x16b435b8041030a 0x4600c859d0d56 0xa7414a80b90c5d 0x234445849710d6) (w 0x10600c80110006 0x83402780510701 0x61412e823b0316 0x1adc2dc8041010a)) (q (w 0x44001808d0b56 0x18c2020c6b10032 0x13e001872d0186 0xcf4029818f0f59) (w 0xa3203ec3f90136 0x13c03e8127056e 0xc9405983f90ca6 0x19fa027c2fd0006))) (q (q (w 0xc1aa84e70aaa 0x18cc32382fd0b3a 0x19f410a831e80fb 0x5c1b08267132a) (w 0x1674001892b09de 0xa42f8408585fa 0x229c27c85410b1e 0x54c5db402985fa)) (q (w 0x6400882b90052 0x14c04d40298082 0x13c04b825d003e 0xc19280b307f2) (w 0x13ec156401f85fa 0x154c0e7404f839a 0xd0400b86890ba2 0x1674042807d0c66)))) (q (q (q (w 0x2c8200bc01f05fa 0x201444188cf05a6 0x164c07a4017802e 0x1a9402780170c2a) (w 0xbf400f86b70052 0x44001808d0082 0x4600a85650032 0x3a00ac01b0e65)) (q (w 0xc4200bc13d0d2e 0x661b7805f078a 0x54001802300e1 0x384398401b84de) (w 0xa62208316803f 0x10624082150969 0xda027c2010af9 0x51a01bc5b90b3a))) (q (q (w 0x271a029c10b093a 0xad40108ab5101a 0xadc1fd84ee80e3 0x13fc420814280fb) (w 0x257c0cd4085905e 0x226093859d0b4e 0x2562ce81df0eed 0x22e2d6808b0d6d)) (q (w 0x111c21a803910cd 0xefc44286910f42 0x34354808b0996 0x1adc00886a7051e) (w 0xb8c35d40398b5a 0x104415a805f022a 0x17c5b8869280bf 0x25414780390d5e))))))) (q (q (q (q (w 0x44353800d0d66 0x95201cc5ad0d6e 0xe4352811705b6 0x342d686b7012a) (w 0x1a9c35983c30822 0x16d404140398022 0xe435685ad0d6e 0x159c35b40398d56)) (q (w 0x3a403a81cb0b5a 0x1ad400886a7056a 0x1aa406283c080bf 0xe402f815a80eb) (w 0x1fa2041c6ab0d66 0x55c0ac87f11236 0x25ec58b80990126 0x1aa40f985b10d62))) (q (q (w 0x442ce869d14f6 0x16b435b829b0916 0x2fb43af834e8117 0x24e3dc847104c6) (w 0x243c1f4812d1281 0xec44bd87f11236 0x1abc04986a9162e 0xa6c0458275112a)) (q (w 0x80403c86a30916 0x1adc2ce80830d4a 0x4435382b50b5a 0xe402f86ad0d6a) (w 0x1a7201cc6ab0d66 0x217c35b405f80ea 0x34354869d0b5a 0x1d600886a70d56)))) (q (q (q (w 0x1d40748a4f0d49 0x1aac34e85ad0d6e 0x16c41c886b080eb 0x1aa420780df0d46) (w 0xe400886a714f6 0x1d4356848b0d3a 0x1d635585ad0d6e 0xcfc0c889290d25)) (q (w 0x11245b1829f08f2 0x1a941478b4516a6 0xe4435a80e908d6 0x1e443588543006e) (w 0x1adc00886a70822 0x1d401c86ab0b5a 0x1f1c14d841e80eb 0x1ab424587910d62))) (q (q (w 0x1aac2d686b700ea 0x1d642a80398072 0x23400880330da5 0x2342b286c90006) (w 0x14a041c6ad0006 0x20c35b8071101a 0xf0c20980230042 0xe41fb86ad0d9e)) (w 0x1d400886a7056a 0xa7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,35060804339894133113298949),(1,712789),(2,19937767080211915983410594978419119128000552716602599165575172),(3,216055242866692),(5,139103321989175),(6,123709488275657),(8,598069),(10,963838496421363776),(11,571997517270545394187935727656),(12,8523409190180961263656),(13,1139528361791193152),(14,27203930345656096844718117),(15,14228111444),(16,132506520821961),(17,16980287575),(18,1761382),(19,8117414157133615767604),(20,1837537373954220110),(21,8560320691077555454101),(22,76472675504756587238269001),(24,21104030004183221446174349064369717292),(25,1013416031312281672),(26,7969952814323684827189),(27,572025879736934453),(28,5771796520),(30,30239120072723),(31,72846082535910472508899473),(32,463924093772226592),(34,574473397201542205999301558324),(35,968343742564442153),(36,65289669010055925983150215),(37,7969930299079092658311),(38,47832715681845),(39,8892402627796627103784),(41,132497594032168),(42,31133049948873632766033936),(44,70126220870269782511984775),(45,110510113611816),(46,110510717607976),(47,116558702321717),(48,60452748093337568881442856),(49,3984712917444804714513),(50,963886877013344311),(51,38387564173814434376261636),(52,4058707078566841466897),(53,463909248687333417),(54,131954280570912),(55,9335137994716412043477),(57,35737819283485),(58,15502581800),(59,1139543212245655709),(60,9372085506265330876488),(61,7859182271294428389428),(62,1031432075196457013),(63,121506504892513),(64,123155771826209),(66,4685803660271382081122331114512425),(68,37782658497119402940866601),(70,8322211924),(71,1499201),(78,314474553005990655443782287404),(79,2576175535807002431213577745842220),(80,77077211818719932001476630),(82,86321663098932),(83,38388006922695450907066412),(84,8449577176790337634356),(85,62126769496105),(86,1761406),(87,117108525670452),(88,1031441425005322292),(89,572025879065714767),(91,218256749289476),(100,235234904478833254124061311020),(102,4612100399626724196381),(103,495452588557656105),(106,4685981958111276490793),(107,4686036006255144214590),(109,138546988720213),(110,53332488675393),(111,1499222),(112,2089172),(116,15101075580),(120,454917444139032612),(123,69827377741871),(135,55829847693030856421724327859720822817),(136,9408852893623250985012),(141,309519165702405844644403707944),(142,81922005762101),(153,1015895),(154,12819292285),(155,72846340749789057327202344),(156,90718635196456),(157,125905154768936),(159,8449478081103512387636),(162,1026915284114505769),(166,391853303446970375),(174,8560320664684242632789),(176,574464933872151079666161164328),(178,869295340913229876),(180,574473698252265859756737200168),(183,1062976521021718568),(188,118206023737455),(190,835669),(191,8560118009300832780328),(192,70125113998062017532010536),(193,8560118009300698333224),(198,1139543212245393460),(202,138552692973661),(203,118201191309351),(206,508966138030661649),(207,10469515326),(209,463924641380343855),(210,123314603001753681254866966),(214,2576175535807150023188263989772341),(215,4685995448016820412457),(216,4685981958108659130390),(220,314474553042879642188718202902),(225,67103352950395507508174889),(228,1085491219684565152),(233,2271852729299684337516471925555249),(234,1013428127953821748),(237,37783101264017566827208737),(239,116558702551133),(244,62126769496081),(246,8117540287063193264262),(249,132505446154312),(250,8892199941622528860320),(252,702640714291093596),(254,1013427027905683604),(255,563012082338471968),(256,132504104607784),(258,7969952775289411379241),(259,702630267856805917),(265,1499262),(267,1139527816867717172),(269,7969952787935406202981),(273,1139543212245614780),(274,103366442385460),(275,103366442254388),(276,101166076821556),(277,103365100077108),(278,846777896022474804),(282,37783212016542352371204125),(288,508963389251969103),(289,5172611206155225509463818109321268),(290,101717106917416),(292,106115287646248),(294,105565532897321),(295,544757998046270071654650028102),(296,508963389318815791),(297,37783101318059662709833774),(301,2353039319001465177594694065405998),(308,68726725287965),(309,106115557072948),(310,106115556941876),(312,631422266376491898638158921885),(315,72845197092194933309243432),(316,139100905775156),(319,1753173),(320,213859374194732),(322,34155475169369098644021280),(323,4169401057654660833321),(326,314474552710833739215743172652),(335,572019281995743270),(336,140200686117036),(338,7121298999746991915048),(339,563017030543646797),(340,139650796011693),(346,132506789158952),(348,1148524020670062645),(351,3800452665382795665449),(354,1148541614333436064),(358,4612235521357964099629),(362,62129655373872),(364,8560320682276428357652),(366,9335043396577402855492),(368,463918594066391081),(371,17046446145),(372,70126220870269782511911047),(374,65289927034751441219412030),(376,8389492828),(377,572019281593229374),(383,2287643987311497232388),(386,1044961021926613044),(389,98531217821736868141146180),(391,4686036006804967399511),(394,1044961021927170085),(396,4612240023311276949550),(402,572013783632502857),(405,53332421566486),(408,454889953395261445),(411,132506789388328),(418,572024230469156911),(419,224306412503116),(420,128108608659496),(427,4612235521360111845453),(428,563017031415865413),(429,56826302378620841930293300),(430,508963389520404559),(433,128108474212392),(434,132506789404712),(439,128108608430120),(440,37782510923150869070675997),(441,68725987041312),(443,69827377619015),(445,1044961020785098792),(449,69827377897575),(452,572017630178107414),(453,224308895670348),(455,69827377872951),(464,4612140924325849178129),(466,563003284902903825),(471,129757741613093),(475,2072630),(478,20937876514619975096159613612529664041),(479,563005485335617581),(483,53332152868902),(487,1139543212244238376),(492,14647120165776485146642),(494,77077913403056558559535294),(499,1573047),(501,1572918),(504,2089045),(513,67625804152854),(516,532534),(522,959372835784204340),(527,1761334),(529,27203967239142594794635270),(532,125352849416305),(552,835638),(566,423386199030833174),(573,36876517584274087544807477),(592,69826370822199),(593,572019281996030007),(597,27204004132632391682940934),(604,8892199942722308776081),(608,563009333828001883),(614,2555860939762476901350322098241609),(618,572013781216305193),(621,4280099542543949438981),(622,139102986444852),(631,68726724976693),(638,463922444504588329),(653,563012081197359145),(664,139101174472756),(669,563012082606710829),(670,8855504620655411175476),(671,101709120962600),(687,9298240004618901397700),(689,495452587550883862),(737,4612194981816908029997),(740,7969930299079227113481),(745,846777894210412596),(747,68727060791341),(748,986407079945412756),(763,213858904293420),(764,218254266122244),(765,76171219038349435975631020),(766,222652312633348),(767,224851335888900),(770,572024230267854903),(772,563012082741321796),(777,34156250045217882449068076),(783,106115287662644),(784,69827377856604),(790,216060075294796),(791,217707194990636),(792,222105241501740),(793,224854020571180),(798,454917444138770437),(807,8892344059559383851165),(809,222657145061452),(810,4612208489865736052791),(811,217709342736460),(813,3318097),(818,563017029335531597),(821,8389607516),(826,454917444139106381),(827,463918595274448951),(863,8523849836),(866,4685981958109330333737),(867,563012079385419817),(868,100064081977431),(869,1736791),(871,1753300),(872,1139511871331786804),(877,436891499951816733),(878,4685968447310448222249),(882,1139527816062410804),(884,117107988676660),(885,292768063391244305),(886,463909248217456662),(887,1031448024424554697),(911,69827377799213),(918,572025878663061551),(925,391851654649405462),(926,68727664844845),(938,4362526749),(939,463922444504809545),(941,69827377741886),(942,69827377741879),(944,69825297276990),(945,463909248217432086),(946,463922444504735766),(947,69827377766455),(948,572024230469492798),(949,67624126308374),(950,69825297047574),(953,47832917008437),(954,572019281593335881),(955,69827377922140),(959,122601385541654),(960,14295203927),(963,314474552489441285133971152949),(965,139102516387892),(966,106115288719412),(968,1892438),(969,835670),(970,69827377872990),(973,116556756394081),(974,139103321694260),(976,69827377872958),(977,572024229194113079),(981,855785096552194183),(982,3320765255823988736044),(983,959370087072161844),(985,846777895552704564),(986,574473094970082794893887996036),(989,972894630654926900),(992,69825498669118),(1001,572025878662783005),(1007,33854018585810625662386222),(1008,69823350833184),(1013,9298240004618901356740),(1016,63775365832740),(1042,68726255132717),(1044,69825297104947),(1048,563017031214735452),(1052,4280099542541466148869),(1055,10469515297),(1074,8301904129064263073949),(1075,38387490413869084560539692),(1076,455617247499303311754627047497),(1077,69827377684535),(1086,222657480679500),(1090,8523849820),(1091,16949563708181030193928527322701692967),(1098,139104396026044),(1106,508966136420106257),(1111,56631627399206),(1114,131951059410985),(1119,1031445275242733716),(1120,69827377766429),(1121,508942496181780497),(1125,9408924968811891458255),(1135,508960089106317320),(1138,1918587497101152796676),(1145,307043285955912527111399260236),(1146,51682885427219),(1159,69826371133495),(1163,995359295028215828),(1164,8523595835),(1167,563012082607079492),(1168,69827377897573),(1170,15053106181727964635217),(1173,68727262117947),(1174,508963389318750249),(1175,69827176046639),(1189,522476937315917860),(1199,522473088353935396),(1209,69823350923296),(1212,4362559520),(1215,22542538678277),(1235,906210194089666827543604756526),(1236,563012082606932016),(1238,563013732344234075),(1254,69823350890528),(1257,454910296508121096),(1264,69825498578973),(1268,69827377766485),(1271,53332153073729),(1291,1031443076219478164),(1296,572025878461554743),(1301,7969952814323080798258),(1308,571992890495352854),(1315,8523620417),(1316,4362469405),(1319,8523358237),(1320,30829748465705265861550086),(1323,51682885427238),(1332,123709689569481),(1333,423386197889835030),(1341,53332622876701),(1343,69825498619933),(1350,572025879535558743),(1367,495452590638293065),(1377,563003284634443793),(1380,8523538487),(1400,30830929165428868883472390),(1403,3800484190580187258921),(1405,463901001410486280),(1412,122604070346807),(1415,69823350833181),(1419,572008833883758630),(1422,1819484489450373164),(1428,1004372540053184550),(1430,4612194981816908029993),(1444,62126769553449),(1447,68727262249019),(1449,62126769553453),(1456,1819524072808636460),(1457,572019281995808830),(1463,8892402629996791070865),(1472,53332152950839),(1492,20771540470982129484783957069158268972),(1494,62129655373895),(1510,2089062),(1517,13429788191944442880044),(1521,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1c62ce809f0eed 0x1a4c08283730359 0x1a7403886a502c2 0x1f4c396813506ae) (w 0x7cc04685b90e3e 0x4435382b507b6 0x120c2ce80750d62 0x1e1a038c0530072)) (q (w 0x2cc26586a308f6 0x2340f980710b72 0x4424180030d52 0xe402980750d62) (w 0x11040e940718b3a 0x1041b982b312f2 0x1a9408380dd13de 0x1ac402985650022))) (q (q (w 0x3841ed808d00ea 0x20e01c80710d6e 0x1eb2045c0710425 0x1341b983a50082) (w 0x12e4160869301fa 0x20c10082b904e2 0x1a8c1b881a30d3a 0x23426583bf0116)) (q (w 0x3841ed81f30042 0x1ac402980710d6e 0x4435382b500ea 0x47410d40418072) (w 0x24450b404d8a2e 0x13435782e505b2 0x1b3c20980410d66 0x23400886a707ee)))) (q (q (q (w 0x1aba029c0390006 0x1acc0298363009a 0xfdc36784130082 0xc04680110d4e) (w 0xba2026c6ad0072 0x9a434e801700b6 0x1fac2af851506d6 0x13402082e509c2)) (q (w 0x44353836f0b8e 0x295c4438772802f 0x16cc3518209090a 0x1abc28b853b09de) (w 0x13402086b3002e 0x1ada00bc4eb0072 0x5c07086a913d2 0xc3c1094017809a))) (q (q (w 0xe400b86b1009a 0x76a029c0410d66 0x1eb40ff84410746 0x145c12884ef0982) (w 0x1acc12084cb0b86 0x167418a87f080e3 0x1abc00886a706c6 0x13402986a300e2)) (q (w 0x5c35880030d52 0xe409980410072 0xe626a86b0802f 0x16b435b8047002d) (w 0x7ca020c5b50d46 0x1aac0998017040a 0x1a9c02086cf0826 0x212023c6ad0022))))) (q (q (q (q (w 0x1abc3778a6905ca 0x4cc00b8413040a 0x1a9c02086cf0d56 0x1aca026c6ad0022) (w 0x1aac0998047006e 0xde02686b10082 0x5dc0f6802f00ad 0x180c305800508ca)) (q (w 0xa045f1883f0002 0x3ac07781030516 0x1b40f28b491492 0x104c001859d0d4a) (w 0x4435386ad0d9e 0x4cc02386b30d8e 0x600b80410d56 0x184c1cd830300d1))) (q (q (w 0xd7c21c887d04a6 0x1ac42ce85d10b9e 0x1a7408c8693009a 0xdc35b82c5022e) (w 0xb9401a86310002 0x1b3c20982050d5e 0x1b1c35680110d4e 0x1aac09980470d66)) (q (w 0x28aa000c0170082 0x24b400040058b3a 0xb94002858d0b22 0x11c35982050d5e) (w 0x1aac09980170826 0x1a9c35680410d9e 0xb8402686b10022 0x104355804d0d62)))) (q (q (q (w 0x103c1024001802e 0x5c35780110d4e 0x16b435b80010f36 0x291c35240058d56) (w 0x401ac079005f 0xde00885ad0d6e 0x16b435b80110069 0x1a8a01ac0010d6a)) (q (w 0x49c00280350fe2 0x1aac00b859d0d5e 0x14010879a800b 0x435980110d4e) (w 0xd635585ad0d6e 0xd435a80370d55 0x1adc0d78016806f 0x17a020c59d0b5a))) (q (q (w 0x104352889504ea 0xd435a80370d46 0x1a9c35580050042 0x1635980010022) (w 0x4cc00880030111 0x1b2a010c017000a 0x1acc002802103e6 0x1e4401c40058022)) (q (w 0x16b435b80df0d46 0x4ca010c0170d56 0xc35482e500fa 0xd600886a70042) (w 0x6941e980e50849 0x121425986330f5a 0x1eb401489ac806f 0x15a40e883a30c66)))))) (q (q (q (q (q (w 0x412086c70ad6 0x167459686af006a 0x5c0108133000a 0x173449284ae8073) (w 0xe42a386330052 0x1abc01a82410d8e 0x16742d986b1165a 0x121400b8133000a)) (q (w 0xda01cc0010042 0x147431983190052 0x53c1d781728053 0xe428a802903a2) (w 0x90435782e5006a 0x1a9c2d986b1165a 0xc35480010022 0x8409980050d8e))) (q (q (w 0xa1c3514011802e 0x400280210022 0xc944334001802e 0x157c0224005955e) (w 0x4172841309fe 0xc4c02d833a8023 0xb94054840f06c6 0x41e740178002)) (q (w 0xe2405a82ec8043 0xa12014c5430512 0x1e2c34e80810db6 0x1acc35682f30f82) (w 0x16b435b86a50512 0xd600080230d56 0xd420680290049 0x1aac2d686b70d4a)))) (q (q (q (w 0x89201ac6b30046 0x8401a85310492 0x1aac00b86a70276 0x107c00086b50046) (w 0xde35a80230d56 0x1ab42d884a30d61 0x1a9c0f9800d0d66 0x107c2d684cf0d6e)) (q (w 0x1e2c03f82228073 0x1adc52386a50a62 0x19a020c0010b5a 0x11e16388df00a2) (w 0x11c10b89e10d39 0x1adc02086b30752 0x1ad420f80010b5a 0x1a8a01bc0370072))) (q (q (w 0x3a42da806f006a 0xe435a80370d5a 0xd635a80230d56 0x1aac35681d5033d) (w 0x1a941448a470002 0xe64608034806f 0x5a40c1811900c1 0x8040e4830502fe)) (q (w 0x5c09d85b1066e 0x1ac200bc0010492 0x5c35985b10706 0x1ec34e80390d5a) (w 0xd435580370492 0x2b24000813b045e 0x104c5348044802f 0x417283630dde))))) (q (q (q (q (w 0xda429e8224806f 0xe61a4816f06f6 0x1ab2020c377049d 0x92022c0350ece) (w 0x10343ae84790386 0x1163558035008a 0x10b421880410fbd 0xd5c34e8885015e)) (q (w 0x120c460872d151a 0x10600085970b72 0xd400b886b0089 0x10c3748228802f) (w 0xcdc100817f0306 0xe2021c0010276 0xe600080430276 0xef2022c485057d))) (q (q (w 0x1bb2023c56f03a2 0x11140fc404d85fa 0x14fc03d81810d3a 0xd8c3598b810d4a) (w 0xd426786a703e6 0x1ab2028c0010276 0x1adc2d686ab1702 0x2b0c02a4053802e)) (q (w 0x1acc358869d0752 0x14fc021803900f6 0x1ab402880530d4a 0x1adc2d686ab006a) (w 0x10e000813b002e 0x1ac201bc0370d4d 0x1aac01b85ab0cee 0x282028c6b70b5a)))) (q (q (q (w 0x1ac406082fd0efe 0x144352853f0072 0x16b43558043006e 0xde00080170d6e) (w 0x16b43558153078d 0x2eb457840398d6e 0xf1c195840502a2 0x22fa021c0c1090a)) (q (w 0x67434980590dd2 0x13843f5851506d6 0xe435884ff0abe 0x1a9c0f982e50d66) (w 0x1ab401b85c7099e 0xe60008035002e 0x16b435580451799 0x5c35680390d6e))) (q (q (w 0x172457d4039806e 0x4643b188b505ea 0x2ac35282c50182 0x1acc3588a6902a6) (w 0xb9400886ef0826 0x171c26786a703e6 0x1adc2d686ab006a 0x1aac060804c8023)) (q (w 0x125406440458b5a 0x100c202829706b2 0x136060873b0646 0x1474226892b008d) (w 0x8e40a58b1c808f 0xa5c3194051847a 0xd1c32980510522 0xf4c21c80cc80a3))))))) (q (q (q (q (q (q (w 0xbdc023805080a7 0x11e060851b009a 0x6140ee851f134d 0xe5c31680510d02) (w 0x3040298047073e 0x440228bcc808f 0x5c35b80370072 0x16b410386aa8023)) (q (w 0x113431040178d3a 0xe60008110806f 0x1aaa017c02f0d59 0x1a8a022c011083e) (w 0x12409f404d8022 0x2c4007804b0f56 0xfaa024c3eb0c3e 0x1a72025c001082a))) (q (q (w 0x1ab401a804b040e 0x12e0228011009a 0x104c3dd8a690091 0x1a9c09a82e50dde) (w 0x1d5a01ac001006a 0x52427c858f092e 0x1a942d7813f0d6e 0x16cc35882fd011e)) (q (w 0x125c35b40498002 0x12405a87650b5e 0x16cc02580350d62 0x460228011009a) (w 0xd600880e105cd 0x2212022c18d0d49 0x44024c6b5032a 0x1adc00080450097)))) (q (q (q (w 0x1ada022c01101c2 0x12600880e10092 0x892026c7670d69 0x409d804d0a62) (w 0x38435b86a30a7e 0x400880350d4a 0x121c25388f280ab 0x9402bc54301aa)) (q (w 0x1aa4267842f0876 0x1662e386b30022 0x192c4bf803d000d 0xec2c7830707c6) (w 0x6c406784f7090e 0x166c2a1815301aa 0xc740248059004a 0x1aac02286b30d6e))) (q (q (w 0x4435480e10d46 0xc2c1688066800f 0x10bc1d4862d0c96 0x1524016403b8876) (w 0x10bc21d80570076 0x38435b84cf085a 0x14c42e380110d52 0x12c3ba80010d4a)) (q (w 0x1acc02a80070d4e 0x4407086b7008a 0x1b2a003c0350d46 0x1e003802d8022) (w 0x9b43d985d3001d 0x16c01540358002 0x9241168183006a 0x4ec008826d0402))))) (q (q (q (q (w 0x1aa2015c001066e 0x411340358022 0xf6000878c8077 0x8aa022c00104d5) (w 0x411640498002 0x15600080ae8097 0x9e202bc0010a61 0x429f40598002)) (q (w 0x186000835a80bf 0x2392033c00109b9 0x43ce40698002 0x1be000861e80db) (w 0x752038c0010da1 0x43d740758002 0x1ee00086e880f3 0x105203ec00102c9))) (q (q (w 0x4372407f8002 0x20e000826c8103 0x46a042c0010149 0x409d40898002) (w 0x23600082488117 0x912048c0010271 0x415240938002 0x25e0008242812b)) (q (w 0x9a04cc001026d 0x8435940018002 0x1dc35640218d6a 0x70a013c6b5000e) (w 0x72c5b740779652 0x15043758b0f0d26 0x3a435282890dba 0x14bc01386ad0d3a)))) (q (q (q (w 0x1acc01086b5000e 0x9e05686ce8043 0x86010809b8022 0xb340ae84471751) (w 0x133c3d0854f0a9a 0x38435b85b90b42 0x1adc04582890022 0x84008833701c2)) (q (w 0x77c442408b806a 0x1adc04586a50056 0xae010801101c2 0x38435b8b090385) (w 0x25fc1f2408b8022 0x12441c584230bfe 0xc042c982110cca 0x1ac3ad823706ee))) (q (q (w 0xa6c2d085b902a6 0x1adc04584110d4e 0xd4010801101c2 0x9fc01580070d5a) (w 0x1ab2010c6b3006a 0x5f401a4007800e 0x2dc17f40218042 0x1ae0a980768057)) (q (w 0xea010c0210d45 0x1a448b403b8106 0x166c2c5876b0bbe 0x1ac2034c05901a6) (w 0x8435284110052 0xf8203bc0070016 0xb2433c856917b6 0x55c3d685f7073e)))))) (q (q (q (q (q (w 0xa7c2c585bf05f2 0xa245a9876916c6 0x1a942cd85430942 0x1c00584cf0d4e) (w 0xd401086b500ee 0x150c1c785b10d62 0x1a92003c0210d62 0x16c4003400b8016)) (q (w 0x9fc0088064800f 0x37c351809b000e 0x1343514007805a 0x46046807f0102) (w 0x19a010c08d04ed 0x40424584b3085a 0x12a016c0110d3a 0x1ec007c00f0122))) (q (q (w 0xb435a403580f2 0x1aa4008869d1182 0x3e042800e8023 0xea008c011005d) (w 0x44356402d80aa 0xa6c0cb8b168023 0x1ab4008841f0916 0x840bc86b28023)) (q (w 0x153425588ae8043 0x52411f80bd004a 0x1d842c486750042 0x243c3e085ed1052) (w 0xc7414d848b0d5e 0x234038805d000e 0x122c53d80db0d3a 0x18421682dc8043)))) (q (q (q (w 0xb3c35a80570bda 0xa6c01086a713d2 0x1c357808d0916 0x1ab420f802f0022) (w 0x162431e80688043 0xa6c3b685ed017a 0x36c00386af0916 0x9453f869c804b)) (q (w 0x4401086ad083e 0x23401640118d56 0x9656480108043 0x12ca016c1330021) (w 0x274002865b021e 0x153438f835716c2 0x120c3ad87950506 0x1c35785970b72))) (q (q (w 0x4401686a508a2 0x1e040084005804a 0x1f44348040805f 0xbc012806f0d46) (w 0x443658011000a 0x4600386ae800b 0xb400280259242 0x257c33540058d5a)) (q (w 0x167c31786570246 0xbe3aa869c805b 0x102400286b500da 0x35c15387ac8077) (w 0x1d6c497837d0922 0x25cc14787e10f42 0x10600885b90e7a 0x8e4153820f014d))))) (q (q (q (q (w 0x1cf402080ed0372 0x4451082890b72 0xee204803b0083 0x12e1e182b5009d) (w 0xf644e9801301e1 0x8e404384f3016e 0x195c1078655046e 0x132c153871f051a)) (q (w 0x124424c87a10b72 0x4e2cc829b0eb6 0x11602282a90129 0x1a9c1b280130d61) (w 0x1e842a0804b0bf6 0x11414d80e90b8e 0x1794002822f0402 0x1ac3584045800e))) (q (q (w 0x12e00284110b62 0x52c49783310055 0x443ef8657030a 0x1d434e402b8536) (w 0x1884223844d0d52 0x1a9a026c0050a46 0x1244015804b0026 0xa6c3ae87a10932)) (q (w 0x1acc022804d0b72 0x1aac00286a501d2 0x1aac20f80110076 0x20c0fa88648027) (w 0xae100808d022e 0x1a8a01ec03d0c9d 0x4cc02f80930082 0xbf401840418026)))) (q (q (q (w 0x1afc35883a10a4a 0xcc01f85b30d26 0x21ac48c80f70d46 0xac100869d092e) (w 0x4401d81330d4a 0xae0208013000a 0x129400dc01b0d69 0x148c01b403187ee)) (q (w 0xde09980128067 0xfe01b86c90025 0xa3201ec03d0d49 0x20e40ba40418e3e) (w 0x18c42fe8a510252 0x163c1ea80bf0e3e 0x1f7c1bb83ff080a 0x24643ca80530082))) (q (q (w 0xcc117849701ee 0x1a7400880130b32 0xac002803f007a 0x512009c0370076) (w 0x38c00080490342 0x1aca000c00700aa 0x3435540138026 0x64358402b800a)) (q (w 0x7a400cc0290d26 0x1435586a30822 0xce155824d0026 0x1ed4014836f0d61) (w 0x1a8c00483130822 0x14007805d0d56 0x1ad403880590026 0x1b140094009800e)))))))) (q (q (q (q (q (q (w 0xcc00486a30f26 0x62004c69d0056 0x1aac35184111186 0x1a8a007c013000a) (w 0x4c00781e500e6 0x2600480ff051e 0x28e42c8820f04b5 0x152424889cd01da)) (q (w 0xb741a286050f46 0x16423586a9059e 0x1a74353859900ea 0x1435586af0d46) (w 0x2414786b50026 0x4c2148a4f000e 0x12004c08f000e 0x1ad41db86b50016))) (q (q (w 0x9400940058012 0x1609980050013 0x2e352807f0d39 0x1aa2002c0090009) (w 0x45c00040098016 0x1aaa000c08308ca 0x8c005c005015a 0x1435b400f8d6a)) (q (w 0x1400780268027 0x232c48f86b2801f 0xfd41a786b7058e 0x104c23281fd0bb2) (w 0x3c2658b810d5a 0x44001801f00aa 0x19dc35380050016 0xe351802f0016)))) (q (q (q (w 0xc007c0050425 0x252a001c013179a 0x145c304835d003a 0x7600186a48033) (w 0x25402d80990541 0x1a9c15a8097006a 0x4c00e8201011a 0x9600286b3003e)) (q (w 0x7435a8021002d 0x4c2d686ab0046 0x1d9200bc005003e 0x14c1d084cd092a) (w 0x1a7434986b10182 0x1c00286af0d46 0x1aac35680390b56 0x84009808d0b5a))) (q (q (w 0x8c012801d0d6a 0x7c00985ad0d56 0x222012c005002e 0x5c35640278bae) (w 0x5601880148053 0x64128844d004d 0xae5e680530996 0x1a72017c5bb1061)) (q (w 0x2c00885970056 0x8401480150d46 0x5c00f8003003a 0x1400985ad004a) (w 0x1eb424a846c802b 0x9c21c80c1169e 0x22941d0882503ae 0x1ab434e80390d26))))) (q (q (q (q (w 0x165c00885170d46 0x8400d808d0016 0xc2d68015003a 0x9400b801f0026) (w 0x10e40174003800a 0x4c2d780028023 0x7a001c01307e2 0x13f45e64015800a)) (q (w 0x4c001800b090a 0x4c2d786a30d5a 0x150413e83dc802f 0x3040a98563047a) (w 0x1aac35185ab0d62 0x1acc2d78003001a 0x5400b80130d4e 0xb426d85f8801b))) (q (q (w 0xa4417b858b0b1e 0x29ac202840111ea 0x304242814b0656 0xc0a68599078e) (w 0x2f3200ac0230d6a 0x1a8c005800315ee 0x16bc00380130d5e 0x1a8a005c00d0026)) (q (w 0x2c1f380030156 0x64021400d8556 0x145c35685990982 0x16b435580230d6a) (w 0x1abc005801f0026 0x1400380030d46 0x5c22082f0802f 0x7c01186b50a2e)))) (q (q (q (w 0x1aac357800b0d5a 0x1400380130b5a 0x260068008802f 0x1ad428b801704d2) (w 0x2c356801f0046 0x4c2d686ab0d5e 0x7a00bc005000e 0x1aac35686af002a)) (q (w 0x1400b80130b5a 0x8d40044015800e 0x26a40e880150d46 0x166435680170752) (w 0x16b435580230d6a 0x1abc005801f0026 0x2600380050006 0xc000c0010d49))) (q (q (w 0x1440918062802b 0x1a4c16a856f074e 0x4640608011116a 0x5434e86a5058a) (w 0x1ad428b85650d4e 0x1aac004801f0046 0x1abc00580130b5a 0x140038003001a)) (q (w 0x34000869c8023 0x4457b80470006 0x2400f80230d6a 0x2c00985ad0d56) (w 0x1400186af0b32 0x3c3514001800e 0x4a000c3db0002 0x101c2)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h30 h44 h52 h59 h60 h64 h76 h122 h123 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1226,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3328⟩,⟨(R u1 Z414 1),(R u15 Z1556 15),Z2387,Z3820⟩,⟨(R u15 Z781 15),Z1775,Z2677,Z4056⟩,⟨Z1040,(R Z1983 u167 167),(R u57 Z2915 57),Z1040⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1312 u28 28) u154 154),(R u37 Z2287 37),Z3498⟩,⟨(R Z480 u12 12),Z1583,Z2416,(R (R Z3923 u12 12) u76 76)⟩,⟨Z894,Z1822,Z2769,Z4106⟩,⟨(R u85 Z1108 85),Z2024,(R u57 Z2952 57),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1388 u89 89),Z2343,Z3635⟩,⟨(R u15 Z531 15),(R Z1656 u128 128),Z2483,Z3949⟩,⟨Z929,(R u37 Z1873 37),Z2806,Z4144⟩,⟨(R u85 Z1157 85),Z2051,(R u57 Z3118 57),(R u85 Z1157 85)⟩⟩,⟨⟨(R Z189 u76 76),Z1527,Z2366,Z3690⟩,⟨Z700,Z1749,(R (R Z2588 u113 113) u122 122),Z4032⟩,⟨Z967,(R Z1931 u166 166),(R Z2854 u117 117),Z967⟩,⟨Z1197,(R (R Z2138 u44 44) u170 170),(R (R Z3209 u122 122) u125 125),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 Z1239 57),(R u123 Z2215 123),Z3359⟩,⟨(R Z429 u137 137),Z1560,(R u15 Z2391 15),Z3825⟩,⟨Z791,(R Z1788 u33 33),Z2685,Z4063⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1996 101),(R u57 Z2923 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1338 u89 89) u122 122),(R u101 Z2317 101),Z3506⟩,⟨Z495,(R Z1605 u79 79),Z2439,(R (R Z3929 u12 12) u76 76)⟩,⟨Z899,(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2776 u53 53),Z4113⟩,⟨(R u85 Z1112 85),Z2028,(R u57 Z2956 57),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1431,Z2347,Z3642⟩,⟨(R u15 Z619 15),Z1723,(R Z2487 u128 128),Z3954⟩,⟨Z936,(R u101 Z1889 101),Z2814,Z4152⟩,⟨(R u85 Z1171 85),Z2057,Z3166,(R u85 Z1171 85)⟩⟩,⟨⟨(R u15 Z309 15),Z1536,Z2370,Z3742⟩,⟨(R u15 Z728 15),Z1754,(R Z2593 u122 122),Z4038⟩,⟨(R Z988 u81 81),(R u101 Z1937 101),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z988 u81 81)⟩,⟨Z1202,Z2156,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1251 57),Z2254,Z3420⟩,⟨Z459,(R u15 Z1565 15),(R u15 Z2398 15),Z3872⟩,⟨(R Z803 u12 12),Z1799,(R Z2697 u124 124),Z4069⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2009,(R u57 Z2927 57),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z90 1),Z1352,Z2332,Z3524⟩,⟨Z505,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2457 u44 44) u176 176),(R (R Z3933 u12 12) u76 76)⟩,⟨(R Z904 u17 17),Z1858,Z2792,Z4123⟩,⟨(R u21 Z1132 21),Z2034,(R u123 (R u121 Z3039 121) 123),(R u21 Z1132 21)⟩⟩,⟨⟨Z157,(R u21 Z1458 21),Z2353,Z3651⟩,⟨(R (R Z665 u69 69) u79 79),Z1727,Z2547,Z4018⟩,⟨Z944,Z1905,(R Z2829 u53 53),Z4167⟩,⟨Z1189,(R u57 Z2074 57),(R (R (R Z3181 u30 30) u64 64) u190 190),Z1189⟩⟩,⟨⟨Z370,Z1540,Z2374,Z3756⟩,⟨(R u15 Z736 15),(R Z1761 u97 97),Z2610,Z4043⟩,⟨Z995,(R u37 Z1959 37),Z2886,Z995⟩,⟨Z1215,(R (R Z2167 u105 105) u122 122),(R (R Z3261 u125 125) u128 128),Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1296,(R (R Z2274 u76 76) u124 124),Z3491⟩,⟨Z476,Z1571,(R u15 Z2402 15),Z3901⟩,⟨Z823,(R Z1815 u97 97),Z2765,Z4075⟩,⟨(R u21 Z1083 21),Z2019,(R u60 (R u57 Z2948 57) 60),(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2339,Z3551⟩,⟨(R u15 Z525 15),Z1649,Z2465,Z3943⟩,⟨Z923,Z1867,Z2797,Z4133⟩,⟨(R u21 Z1142 21),Z2045,(R u57 Z3106 57),(R u21 Z1142 21)⟩⟩,⟨⟨Z174,(R (R Z1470 u30 30) u157 157),Z2359,Z3666⟩,⟨Z684,Z1732,(R (R Z2563 u52 52) u178 178),Z4025⟩,⟨Z956,(R u37 Z1910 37),Z2840,Z956⟩,⟨Z1193,(R Z2086 u33 33),Z3204,Z1193⟩⟩,⟨⟨Z404,Z1545,Z2382,Z3810⟩,⟨(R (R u15 Z745 15) u143 143),Z1771,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4050⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1970 37),(R Z2907 u128 128),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1221,Z2183,Z3321,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1227,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3351⟩,⟨(R u1 Z417 1),Z1557,Z2388,Z3821⟩,⟨(R u15 Z785 15),Z1782,Z2679,Z4057⟩,⟨Z1041,(R u101 Z1985 101),(R u57 Z2916 57),Z1041⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1314 u28 28) u30 30) u154 154),(R u37 Z2290 37),Z3500⟩,⟨(R Z481 u12 12),Z1584,(R Z2430 u79 79),(R (R Z3924 u12 12) u76 76)⟩,⟨Z896,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2770,Z4107⟩,⟨(R u85 Z1109 85),Z2025,(R u57 Z2953 57),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1421,Z2344,Z3637⟩,⟨Z532,(R Z1657 u128 128),(R Z2484 u128 128),Z3950⟩,⟨(R Z930 u81 81),(R u37 Z1875 37),Z2811,Z4146⟩,⟨(R u85 Z1159 85),Z2054,(R u57 Z3124 57),(R u85 Z1159 85)⟩⟩,⟨⟨Z261,Z1529,Z2367,Z3694⟩,⟨Z723,Z1750,(R (R Z2589 u113 113) u122 122),Z4033⟩,⟨Z968,(R u101 Z1932 101),(R Z2855 u117 117),Z968⟩,⟨Z1199,(R (R Z2140 u44 44) u170 170),(R (R Z3210 u122 122) u128 128),Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1242 57),(R Z2218 u105 105),Z3412⟩,⟨(R u65 Z434 65),(R u15 Z1561 15),(R u15 Z2392 15),Z3854⟩,⟨Z792,(R Z1791 u33 33),Z2686,Z4064⟩,⟨(R u85 Z1060 85),(R u101 Z1998 101),(R u57 Z2924 57),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1339 u89 89) u122 122),(R (R Z2325 u105 105) u125 125),Z3517⟩,⟨Z502,Z1606,Z2444,(R (R Z3930 u12 12) u76 76)⟩,⟨Z900,Z1845,(R Z2777 u53 53),Z4114⟩,⟨Z1129,Z2029,(R u123 (R u121 Z3036 121) 123),Z1129⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1444 u76 76) u124 124),Z2348,Z3644⟩,⟨(R u15 Z621 15),Z1724,(R u57 Z2490 57),Z3957⟩,⟨Z941,(R u101 Z1891 101),Z2815,Z4153⟩,⟨Z1182,Z2060,Z3175,Z1182⟩⟩,⟨⟨Z333,Z1537,Z2371,Z3745⟩,⟨(R u15 Z730 15),Z1755,Z2594,Z4040⟩,⟨Z989,(R u101 Z1939 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z989⟩,⟨Z1205,Z2161,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1254 57),Z2260,Z3449⟩,⟨Z465,Z1566,Z2399,(R (R Z3895 u12 12) u76 76)⟩,⟨Z817,Z1800,(R Z2698 u124 124),Z4070⟩,⟨Z1076,Z2011,(R u57 Z2928 57),Z1076⟩⟩,⟨⟨(R u1 Z91 1),Z1353,Z2333,Z3525⟩,⟨(R Z506 u76 76),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z3936 u12 12) u76 76)⟩,⟨(R Z906 u17 17),Z1861,Z2793,Z4124⟩,⟨(R u21 Z1133 21),Z2035,(R u123 (R u121 Z3040 121) 123),(R u21 Z1133 21)⟩⟩,⟨⟨Z160,(R u21 Z1461 21),Z2354,Z3661⟩,⟨Z671,Z1728,Z2548,Z4019⟩,⟨Z945,(R u37 Z1906 37),(R Z2830 u53 53),Z945⟩,⟨Z1190,(R u57 Z2076 57),(R (R (R Z3182 u30 30) u64 64) u190 190),Z1190⟩⟩,⟨⟨(R Z377 u136 136),Z1541,Z2375,Z3765⟩,⟨(R u15 Z737 15),(R Z1763 u97 97),Z2613,Z4046⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1960 37),Z2898,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1216,(R (R Z2168 u105 105) u122 122),Z3317,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1309 u28 28) u30 30) u154 154),Z2276,Z3493⟩,⟨Z477,(R u15 Z1572 15),Z2409,Z3910⟩,⟨(R (R Z824 u76 76) u79 79),(R Z1817 u97 97),Z2766,Z4078⟩,⟨(R (R Z1102 u30 30) u150 150),Z2021,(R u60 (R u57 Z2949 57) 60),(R (R Z1102 u30 30) u150 150)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2340,Z3560⟩,⟨Z528,Z1653,Z2472,Z3944⟩,⟨Z924,Z1868,(R Z2802 u117 117),Z4134⟩,⟨(R u21 Z1143 21),Z2046,(R u57 Z3111 57),(R u21 Z1143 21)⟩⟩,⟨⟨Z177,(R u85 Z1475 85),Z2361,Z3668⟩,⟨(R (R Z692 u30 30) u142 142),(R Z1734 u33 33),(R (R Z2565 u52 52) u178 178),Z4026⟩,⟨(R Z957 u17 17),(R u37 Z1911 37),Z2841,(R Z957 u17 17)⟩,⟨Z1194,Z2117,(R (R (R Z3205 u122 122) u125 125) u128 128),Z1194⟩⟩,⟨⟨Z405,Z1546,Z2383,Z3813⟩,⟨(R (R u15 Z748 15) u143 143),Z1772,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4053⟩,⟨Z1029,(R u37 Z1971 37),(R Z2909 u128 128),Z1029⟩,⟨Z1222,Z2185,Z3322,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1228,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3352⟩,⟨(R u1 Z420 1),Z1558,(R u15 Z2389 15),Z3823⟩,⟨(R u15 Z786 15),Z1785,Z2680,Z4058⟩,⟨(R u21 Z1044 21),(R u101 Z1986 101),(R u57 Z2917 57),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1336 u89 89) u122 122),(R Z2299 u173 173),Z3501⟩,⟨Z491,Z1586,Z2435,(R (R Z3925 u12 12) u76 76)⟩,⟨Z897,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2771,Z4110⟩,⟨(R u85 Z1110 85),Z2026,(R u57 Z2954 57),(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1422,Z2345,Z3639⟩,⟨(R (R Z559 u76 76) u79 79),(R Z1658 u128 128),(R Z2485 u128 128),Z3952⟩,⟨(R Z932 u81 81),(R u37 Z1879 37),Z2812,Z4147⟩,⟨(R u85 Z1168 85),Z2055,(R Z3129 u53 53),(R u85 Z1168 85)⟩⟩,⟨⟨Z262,Z1530,Z2368,Z3696⟩,⟨(R u15 Z725 15),Z1752,(R (R Z2591 u113 113) u122 122),Z4034⟩,⟨Z970,(R u101 Z1934 101),Z2859,Z970⟩,⟨Z1200,(R (R Z2141 u44 44) u170 170),Z3211,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1245 57),Z2250,Z3415⟩,⟨(R u65 Z437 65),Z1562,Z2394,Z3866⟩,⟨Z793,Z1796,Z2689,Z4067⟩,⟨(R u85 Z1062 85),(R u101 Z1999 101),(R u57 Z2925 57),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1340 u122 122),Z2329,Z3519⟩,⟨Z503,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2450,(R (R Z3931 u12 12) u76 76)⟩,⟨Z901,Z1850,(R Z2778 u53 53),Z4115⟩,⟨(R u21 Z1130 21),Z2030,(R u123 (R u121 Z3037 121) 123),(R u21 Z1130 21)⟩⟩,⟨⟨Z141,(R (R Z1445 u76 76) u124 124),Z2349,Z3645⟩,⟨(R u15 Z622 15),Z1725,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3960⟩,⟨Z942,(R u101 Z1895 101),Z2823,Z4163⟩,⟨Z1187,(R u57 Z2067 57),(R (R Z3179 u64 64) u190 190),Z1187⟩⟩,⟨⟨Z336,Z1538,Z2372,Z3746⟩,⟨(R u15 Z731 15),Z1758,Z2606,Z4041⟩,⟨Z990,(R u101 Z1941 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z990⟩,⟨Z1206,(R (R Z2164 u105 105) u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1206⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1256 u17 17),(R (R Z2272 u76 76) u124 124),Z3475⟩,⟨Z466,(R u15 Z1569 15),(R u15 Z2400 15),Z3896⟩,⟨Z818,Z1801,Z2753,Z4071⟩,⟨(R u21 Z1077 21),Z2016,(R (R (R u57 Z2929 57) u59 59) u185 185),(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1358,Z2335,Z3545⟩,⟨Z512,Z1644,(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3938 u12 12) u76 76)⟩,⟨(R Z908 u17 17),Z1865,Z2794,Z4131⟩,⟨(R u21 Z1140 21),Z2042,(R u123 (R u121 Z3041 121) 123),(R u21 Z1140 21)⟩⟩,⟨⟨(R Z162 u12 12),(R u21 Z1462 21),Z2356,Z3663⟩,⟨Z672,Z1729,Z2560,Z4022⟩,⟨Z946,(R u37 Z1907 37),(R Z2832 u53 53),Z946⟩,⟨Z1191,(R u57 Z2080 57),(R (R Z3183 u30 30) u190 190),Z1191⟩⟩,⟨⟨Z402,Z1542,Z2377,Z3769⟩,⟨(R u15 Z743 15),Z1765,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4048⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1961 37),Z2901,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1217,(R Z2169 u122 122),Z3318,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1310 u28 28) u30 30) u154 154),(R u37 Z2278 37),Z3495⟩,⟨Z478,(R u15 Z1573 15),Z2411,(R (R Z3918 u12 12) u76 76)⟩,⟨(R (R Z825 u76 76) u79 79),Z1818,Z2767,Z4103⟩,⟨(R u85 Z1106 85),Z2022,(R u60 (R u57 Z2950 57) 60),(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2341,Z3613⟩,⟨(R u15 Z529 15),(R Z1654 u128 128),Z2474,Z3945⟩,⟨Z925,Z1869,(R Z2803 u117 117),Z4140⟩,⟨(R u21 Z1144 21),Z2048,(R u57 Z3112 57),(R u21 Z1144 21)⟩⟩,⟨⟨Z183,(R u85 Z1481 85),Z2362,Z3670⟩,⟨(R (R Z695 u30 30) u142 142),(R Z1735 u33 33),(R (R Z2567 u52 52) u178 178),Z4027⟩,⟨(R Z959 u17 17),(R u37 Z1912 37),Z2842,(R Z959 u17 17)⟩,⟨Z1195,Z2124,(R (R (R Z3206 u122 122) u125 125) u128 128),Z1195⟩⟩,⟨⟨(R u1 Z408 1),Z1553,Z2385,Z3816⟩,⟨Z777,Z1773,Z2674,Z4054⟩,⟨Z1036,(R u37 Z1972 37),(R Z2910 u128 128),Z1036⟩,⟨Z1223,Z2188,Z3325,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1231,(R (R Z2196 u59 59) u171 171),Z3353⟩,⟨(R u1 Z421 1),(R u15 Z1559 15),Z2390,Z3824⟩,⟨(R u15 Z787 15),(R Z1787 u33 33),Z2683,Z4061⟩,⟨(R u21 Z1046 21),(R u101 Z1987 101),(R u57 Z2918 57),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1337 u89 89) u122 122),(R u101 Z2304 101),Z3505⟩,⟨Z492,Z1588,Z2437,(R (R Z3928 u12 12) u76 76)⟩,⟨Z898,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2773,Z4112⟩,⟨(R u85 Z1111 85),Z2027,(R u57 Z2955 57),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1425,Z2346,Z3641⟩,⟨(R (R Z560 u76 76) u79 79),Z1712,(R Z2486 u128 128),Z3953⟩,⟨(R Z934 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2813,Z4150⟩,⟨(R u85 Z1169 85),Z2056,Z3158,(R u85 Z1169 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1533,Z2369,Z3701⟩,⟨(R u15 Z727 15),Z1753,(R (R Z2592 u113 113) u122 122),Z4035⟩,⟨Z971,(R u101 Z1936 101),Z2875,Z971⟩,⟨Z1201,(R (R Z2143 u44 44) u170 170),Z3231,Z1201⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 Z1248 57),Z2251,Z3417⟩,⟨(R u65 Z443 65),(R u15 Z1563 15),(R u15 Z2395 15),Z3868⟩,⟨Z797,Z1798,Z2692,Z4068⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),(R u57 Z2926 57),(R u85 Z1066 85)⟩⟩,⟨⟨Z88,Z1341,Z2330,Z3521⟩,⟨Z504,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z3932 u12 12) u76 76)⟩,⟨Z903,Z1855,Z2790,Z4122⟩,⟨(R u21 Z1131 21),Z2031,(R u123 (R u121 Z3038 121) 123),(R u21 Z1131 21)⟩⟩,⟨⟨Z151,Z1447,Z2351,Z3649⟩,⟨(R Z643 u5 5),Z1726,Z2541,Z4017⟩,⟨Z943,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2824,Z4164⟩,⟨Z1188,(R u57 Z2070 57),(R (R (R Z3180 u30 30) u64 64) u190 190),Z1188⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1539,Z2373,Z3749⟩,⟨(R u15 Z734 15),(R Z1760 u97 97),Z2607,Z4042⟩,⟨Z992,Z1958,(R (R (R Z2885 u52 52) u64 64) u184 184),Z992⟩,⟨Z1213,(R (R Z2166 u105 105) u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1288,(R (R Z2273 u76 76) u124 124),Z3488⟩,⟨Z469,(R u15 Z1570 15),(R u15 Z2401 15),Z3900⟩,⟨Z819,(R Z1814 u97 97),Z2764,Z4072⟩,⟨(R u21 Z1080 21),Z2017,(R u60 (R u57 Z2947 57) 60),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z101 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2336,Z3547⟩,⟨(R u15 Z524 15),Z1646,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3939 u12 12) u76 76)⟩,⟨Z920,Z1866,Z2796,Z4132⟩,⟨(R u21 Z1141 21),Z2043,(R (R u123 Z3050 123) u124 124),(R u21 Z1141 21)⟩⟩,⟨⟨(R Z163 u12 12),(R u21 Z1464 21),Z2358,Z3665⟩,⟨Z678,Z1730,(R (R Z2562 u52 52) u178 178),Z4024⟩,⟨Z954,(R u37 Z1908 37),Z2839,Z954⟩,⟨Z1192,(R u57 Z2083 57),(R (R (R Z3184 u30 30) u64 64) u190 190),Z1192⟩⟩,⟨⟨Z403,Z1544,Z2379,Z3774⟩,⟨(R u15 Z744 15),Z1770,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4049⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1969 37),(R Z2906 u128 128),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1219,Z2170,Z3319,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z1311 u28 28) u30 30) u154 154),(R u37 Z2284 37),Z3496⟩,⟨Z479,Z1580,Z2413,(R (R Z3922 u12 12) u76 76)⟩,⟨Z883,Z1819,Z2768,Z4105⟩,⟨(R u85 Z1107 85),Z2023,(R u57 Z2951 57),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1367 u59 59) u155 155),Z2342,Z3632⟩,⟨(R u15 Z530 15),(R Z1655 u128 128),(R Z2482 u128 128),Z3946⟩,⟨Z927,Z1870,(R Z2804 u117 117),Z4141⟩,⟨(R Z1154 u151 151),Z2049,(R u57 Z3117 57),(R Z1154 u151 151)⟩⟩,⟨⟨Z186,(R (R Z1496 u89 89) u125 125),Z2365,Z3689⟩,⟨Z698,(R Z1737 u33 33),Z2579,Z4030⟩,⟨(R Z962 u17 17),(R u37 Z1913 37),Z2852,(R Z962 u17 17)⟩,⟨Z1196,Z2135,(R (R (R Z3207 u122 122) u125 125) u128 128),Z1196⟩⟩,⟨⟨(R u1 Z411 1),Z1554,(R u15 Z2386 15),Z3817⟩,⟨(R u15 Z780 15),Z1774,Z2676,Z4055⟩,⟨Z1037,(R u37 Z1974 37),(R Z2911 u128 128),Z1037⟩,⟨Z1225,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3327,Z1225⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
