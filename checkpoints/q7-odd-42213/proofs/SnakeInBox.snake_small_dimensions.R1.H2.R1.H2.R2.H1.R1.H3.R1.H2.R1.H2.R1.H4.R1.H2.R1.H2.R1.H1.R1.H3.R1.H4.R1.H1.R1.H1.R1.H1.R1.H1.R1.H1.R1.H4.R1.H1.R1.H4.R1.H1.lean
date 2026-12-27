import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2755665 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 303139) (lf 127008023109831) (lf 128108608659625)) (node (node (lf 92918464454791) (lf 12080021539) (lf 92918464454791) (lf 92918464454791)) (lf 1925307) (lf 14027448519) (lf 1666398938913718322)) (node (node (lf 29138736029701) (lf 14227767363) (lf 29138736029701) (lf 29138736029701)) (lf 11289668610479358230546) (lf 122060220711062) (lf 3244301)) (node (lf 1946378259) (lf 17114325179) (lf 123710025162959) (lf 3375433))) (node (node (node (lf 2483134469) (lf 92368640737296) (lf 2483134469) (lf 2483134469)) (lf 125905692598437) (lf 128107132035271) (lf 9150634525732254580904)) (node (node (lf 7379454313395251101828) (lf 15436374118) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992653) (lf 53331750363153) (lf 8523833403)) (node (node (lf 117108525703317) (lf 117661166649416) (lf 117108525703317) (lf 117108525703317)) (lf 1556630) (lf 136903762026649) (lf 3359007)) (node (lf 8117288054694580748428) (lf 1153027620231151792) (lf 123710025212121) (lf 3391829))) (node (node (node (lf 4764803079) (lf 92369177608216) (lf 4764803079) (lf 4764803079)) (lf 15503532199) (lf 1695949) (lf 69826438291535)) (node (node (lf 3154255887) (lf 126455112319016) (lf 3154255887) (lf 3154255887)) (lf 11745419407) (lf 14027399313) (lf 140754602934462)) (node (node (lf 10268893331) (lf 123159664394326) (lf 10268893331) (lf 10268893331)) (lf 35738221977645) (lf 14832853147) (lf 3522857)) (node (lf 2214830097) (lf 46734143692805) (lf 59930162520133) (lf 3440993))) (node (node (node (lf 13356032135) (lf 92369446043676) (lf 13356032135) (lf 13356032135)) (lf 128104984289417) (lf 14832771277) (lf 16040927409)) (node (node (lf 7674638256168252850316) (lf 16644472884) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783057) (lf 990910679573102740) (lf 3195139)) (node (node (lf 1261025489527685128) (lf 16644866148) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103915996946589) (lf 6510338139) (lf 3359035)) (node (lf 53328528744465) (lf 8412670172895966150788) (lf 13208364209916567142438) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (lf 1351843) (lf 8486466157489704943750) (lf 136904835915977)) (node (node (lf 110512261111943) (lf 1335363) (lf 110512261111943) (lf 110512261111943)) (lf 4094042157) (lf 14966972615) (lf 1876181)) (node (node (lf 46731190509573) (lf 15033172035) (lf 46731190509573) (lf 46731190509573)) (lf 29140480991253) (lf 119311441764505) (lf 3490065)) (node (lf 120407060603027) (lf 35738356260897) (lf 140202699579599) (lf 3490121))) (node (node (node (lf 9463472261) (lf 109960827043856) (lf 9463472261) (lf 9463472261)) (lf 6641602578041397330052) (lf 128107668971721) (lf 1007723)) (node (node (lf 42333143965709) (lf 2031779) (lf 42333143965709) (lf 42333143965709)) (lf 3288719399) (lf 14027448521) (lf 208915397443644)) (node (node (lf 99516339626117) (lf 13422649416) (lf 99516339626117) (lf 99516339626117)) (lf 4228341787) (lf 136903761928345) (lf 3178789)) (node (lf 4228128791) (lf 1153027620096835744) (lf 141302345490593) (lf 3539285))) (node (node (node (lf 4764917767) (lf 13087473688) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 1794255) (lf 13503584176538449985582)) (node (node (lf 113261375774854) (lf 139649252048936) (lf 113261375774854) (lf 113261375774854)) (lf 1450033) (lf 6107603027) (lf 141304358969569)) (node (node (lf 14429659287) (lf 15772336214) (lf 14429659287) (lf 14429659287)) (lf 4362575917) (lf 123709890977949) (lf 3309867)) (node (lf 4362346521) (lf 97926090784102505085681668) (lf 59930162274341) (lf 3375461))) (node (node (node (lf 22541666164743) (lf 13087506460) (lf 22541666164743) (lf 22541666164743)) (lf 1044931881915957384) (lf 14832738445) (lf 1153052362330144976)) (node (node (lf 1543675923) (lf 109964048269376) (lf 1543675923) (lf 1543675923)) (lf 97318390276241) (lf 1540282755446358038) (lf 3293443)) (node (node (lf 88520954929289) (lf 16644882534) (lf 88520954929289) (lf 88520954929289)) (lf 4362592315) (lf 69825498701903) (lf 3408193)) (node (lf 106113677893785) (lf 56630687899719) (lf 131407143297191) (lf 3211631)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (lf 55528357437477) (lf 57729796874309) (lf 15638241481)) (node (node (lf 92919001325701) (lf 14228414548) (lf 92919001325701) (lf 92919001325701)) (lf 7315365933) (lf 14966972559) (lf 17249018073)) (node (node (lf 83418980732527781374738436) (lf 15436636262) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387141674136125460) (lf 136903762043081) (lf 3408153)) (node (lf 119859250946194) (lf 11806208975238779502624) (lf 1843297) (lf 3244363))) (node (node (node (lf 10000375941) (lf 125353990062096) (lf 10000375941) (lf 10000375941)) (lf 1368103) (lf 7969930299079227113608) (lf 7315693645)) (node (node (lf 95117487743109) (lf 105564391079976) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 123709085556937) (lf 1720444884832075838)) (node (node (lf 1237015) (lf 117661971955796) (lf 1237015) (lf 1237015)) (lf 12819325083) (lf 9150562459341049888920) (lf 3227943)) (node (lf 4228046863) (lf 680003) (lf 9445746397716005191888) (lf 3473751))) (node (node (node (lf 10134560903) (lf 123155503644696) (lf 10134560903) (lf 10134560903)) (lf 10920940888539839889416) (lf 1053962173398220994) (lf 17114718415)) (node (node (lf 44532435656713) (lf 109963242962996) (lf 44532435656713) (lf 44532435656713)) (lf 35737416605737) (lf 1744981) (lf 141304358772929)) (node (node (lf 1253401) (lf 126458870415456) (lf 1253401) (lf 1253401)) (lf 4094009373) (lf 123709890863261) (lf 3277107)) (node (lf 6510092321) (lf 112713432342661) (lf 13134568224772871192612) (lf 3506533))) (node (node (node (lf 22541666164741) (lf 123155772080156) (lf 22541666164741) (lf 22541666164741)) (lf 1433773) (lf 5436465223) (lf 1153052362061512880)) (node (node (lf 1220629) (lf 125357211287616) (lf 1220629) (lf 1220629)) (lf 11879686289) (lf 122610110881991) (lf 3449251)) (node (node (lf 119307280490633) (lf 17046683755) (lf 119307280490633) (lf 119307280490633)) (lf 8523358271) (lf 6376087639) (lf 3522881)) (node (lf 123708011454621) (lf 56630687883271) (lf 1071984270166769830) (lf 3342703)))) (node (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (lf 55528894341157) (lf 12101532530700077023240) (lf 16712016073)) (node (node (lf 110511187435657) (lf 15033720928) (lf 110511187435657) (lf 110511187435657)) (lf 15906250925) (lf 44535523123217) (lf 1040507)) (node (node (lf 99516339626131) (lf 2031683) (lf 99516339626131) (lf 99516339626131)) (lf 103366241058964) (lf 136904298930389) (lf 3522841)) (node (lf 10478020867438799962132) (lf 141300197744817) (lf 193520556818464) (lf 3178833))) (node (node (node (lf 7231862348606289805445) (lf 139647641436176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10846892702916925472774) (lf 8560262142083443753096) (lf 15906676909)) (node (node (lf 112711552868493) (lf 116559507521576) (lf 112711552868493) (lf 112711552868493)) (lf 12819243183) (lf 123709085556881) (lf 141304358756543)) (node (node (lf 5838675991) (lf 14227955796) (lf 5838675991) (lf 5838675991)) (lf 4362575931) (lf 6376087579) (lf 3408169)) (node (lf 10551960982613844508694) (lf 1613893) (lf 9445746397715736690848) (lf 3490139))) (node (node (node (lf 11208351879) (lf 15771828248) (lf 11208351879) (lf 11208351879)) (lf 92919941079177) (lf 5436448781) (lf 140203773452463)) (node (node (lf 82209907429036952849072136) (lf 125356405981236) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11215908654132681342992) (lf 1531270608053633044) (lf 17248821441)) (node (node (lf 10330320810210796666888) (lf 139653010145376) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103916399665309) (lf 995415378645057692) (lf 3424565)) (node (lf 35736342732817) (lf 8412670172896167502018) (lf 61029808365639) (lf 3424615))) (node (node (node (lf 40134926016521) (lf 16644276252) (lf 40134926016521) (lf 40134926016521)) (lf 1433763) (lf 6375989319) (lf 1007667)) (node (node (lf 46731190509587) (lf 16644571200) (lf 46731190509587) (lf 46731190509587)) (lf 12953460881) (lf 122060287959238) (lf 3358983)) (node (lf 972861642219094152) (lf 140200686117051) (lf 8523604055) (lf 3293509)) (node (lf 123708011454609) (lf 127007486189767) (lf 57731273498665) (lf 3506547))))) (node (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (lf 319523) (lf 127008023044231) (lf 16712016103)) (node (node (lf 110510650499207) (lf 12080930868) (lf 110510650499207) (lf 110510650499207)) (lf 1053944579064430754) (lf 14966989007) (lf 2040037)) (node (node (lf 46730922074117) (lf 14228676692) (lf 46730922074117) (lf 46730922074117)) (lf 1482805) (lf 123709622509781) (lf 3293453)) (node (lf 3959660571) (lf 17114325167) (lf 140202833862871) (lf 3408201))) (node (node (node (lf 4630618117) (lf 98965710602256) (lf 4630618117) (lf 4630618117)) (lf 99517145063557) (lf 119310502125705) (lf 893035)) (node (node (lf 1155085) (lf 1335403) (lf 1155085) (lf 1155085)) (lf 15906349229) (lf 12396576851988690042896) (lf 25502367852)) (node (node (lf 99516071190661) (lf 123158724870216) (lf 99516071190661) (lf 99516071190661)) (lf 1360022) (lf 136904298930377) (lf 3408159)) (node (lf 8117414157133615939732) (lf 1153027620231151776) (lf 123710025212113) (lf 3424597))) (node (node (node (lf 1543626759) (lf 98966247473176) (lf 1543626759) (lf 1543626759)) (lf 15503581351) (lf 1794253) (lf 69826438291503)) (node (node (lf 5301739535) (lf 11275165736) (lf 5301739535) (lf 5301739535)) (lf 16040452263) (lf 15101206673) (lf 1153061708313116862)) (node (node (lf 118207768879251) (lf 125358687682646) (lf 118207768879251) (lf 118207768879251)) (lf 35738221977629) (lf 14967070875) (lf 3162411)) (node (lf 4362346525) (lf 55530236715013) (lf 59930162520101) (lf 3490145))) (node (node (node (lf 1122313) (lf 98966515908636) (lf 1122313) (lf 1122313)) (lf 792726454291169416) (lf 15906513101) (lf 17248936145)) (node (node (lf 7674638256168252850312) (lf 139650057355316) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12953460911) (lf 1761367) (lf 3227907)) (node (node (lf 1261025489527668744) (lf 139653278580836) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 864795044787683500) (lf 53332690001999) (lf 3178813)) (node (lf 53330676293657) (lf 1630279) (lf 131407277777095) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (lf 1368227) (lf 1646665) (lf 136904835915945)) (node (node (lf 84122371432581) (lf 13422362659) (lf 84122371432581) (lf 84122371432581)) (lf 7315267629) (lf 16040714439) (lf 1876149)) (node (node (lf 46732801187861) (lf 15033983072) (lf 46732801187861) (lf 46732801187861)) (lf 33538661720085) (lf 123709622509769) (lf 3522833)) (node (lf 120409073885339) (lf 11806208975238779502624) (lf 1008928926708973774) (lf 3539273))) (node (node (node (lf 10000343173) (lf 116557896908816) (lf 10000343173) (lf 10000343173)) (lf 8412490009117514285188) (lf 119311039013001) (lf 1941739)) (node (node (lf 9887797121270329483268) (lf 17046683683) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228259887) (lf 15101206735) (lf 25502253116)) (node (node (lf 117108525670533) (lf 15772221512) (lf 117108525670533) (lf 117108525670533)) (lf 94905178124558541550665754) (lf 9150593986187843240136) (lf 3227941)) (node (lf 1812127759) (lf 1597507) (lf 123709890961617) (lf 3359063))) (node (node (node (lf 4765048839) (lf 109961363914776) (lf 4765048839) (lf 4765048839)) (lf 22542605918217) (lf 1925327) (lf 17114718439)) (node (node (lf 44531361898505) (lf 105565196386356) (lf 44531361898505) (lf 44531361898505)) (lf 35737416622121) (lf 5704933395) (lf 141304358969537)) (node (node (lf 14429642899) (lf 16644751446) (lf 14429642899) (lf 14429642899)) (lf 4362575901) (lf 121510733455517) (lf 3326251)) (node (lf 6509830169) (lf 97926681079912863791333380) (lf 13134568226422340206660) (lf 3391845))) (node (node (node (lf 40133852209159) (lf 109961632350236) (lf 40133852209159) (lf 40133852209159)) (lf 1044931881915941000) (lf 15906480269) (lf 1153052362330144944)) (node (node (lf 10134659219) (lf 116561118134336) (lf 10134659219) (lf 10134659219)) (lf 11879686313) (lf 1540278906820018198) (lf 3326211)) (node (node (lf 119307817394327) (lf 139653412798566) (lf 119307817394327) (lf 119307817394327)) (lf 69823350956091) (lf 6510338127) (lf 3440961)) (node (lf 123705863938201) (lf 47833655336967) (lf 130857454854342) (lf 3244399)))) (node (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (lf 29139809902597) (lf 12101532530700077023300) (lf 15638241449)) (node (node (lf 110511187370117) (lf 14362001443) (lf 110511187370117) (lf 110511187370117)) (lf 7315234829) (lf 16040714383) (lf 16712016089)) (node (node (lf 86321931657363) (lf 1925187) (lf 86321931657363) (lf 86321931657363)) (lf 1387137825643986964) (lf 119311441666201) (lf 3424537)) (node (lf 1286173) (lf 1441187619047604256) (lf 53332689952801) (lf 3293515))) (node (node (node (lf 11074117765) (lf 126453501706256) (lf 11074117765) (lf 11074117765)) (lf 25841275035655) (lf 8560226109437932765320) (lf 7315693613)) (node (node (lf 112709673787525) (lf 11274838056) (lf 112709673787525) (lf 112709673787525)) (lf 4228243471) (lf 14027432137) (lf 1720444884831944766)) (node (node (lf 1677910035) (lf 123159530176596) (lf 1677910035) (lf 1677910035)) (lf 104466222637210) (lf 9150593986187708924056) (lf 3309863)) (node (lf 6375530511) (lf 811075) (lf 8302034753247350751392) (lf 3490135))) (node (node (node (lf 11208302727) (lf 125354526933016) (lf 11208302727) (lf 11208302727)) (lf 10920940892388331929608) (lf 1679437) (lf 17114718383)) (node (node (lf 44533509398537) (lf 116560312827956) (lf 44533509398537) (lf 44533509398537)) (lf 26941055115281) (lf 186922681647172) (lf 17249018081)) (node (node (lf 18143619768341) (lf 15033262176) (lf 18143619768341) (lf 18143619768341)) (lf 95507501207548606221221916) (lf 121510330736797) (lf 3309875)) (node (lf 18143888220177) (lf 117111478853765) (lf 13134568226422339960868) (lf 3539301))) (node (node (node (lf 40133852209157) (lf 125354795368476) (lf 40133852209157) (lf 40133852209157)) (lf 1417379) (lf 6376005711) (lf 1153051262549885104)) (node (node (lf 29138736029715) (lf 126456722931776) (lf 29138736029715) (lf 29138736029715)) (lf 106114751733905) (lf 122610110881943) (lf 3482023)) (node (node (lf 720660063086346376) (lf 17047576702) (lf 720660063086346376) (lf 720660063086346376)) (lf 8523341883) (lf 8523604059) (lf 3547567)) (node (lf 106113677861009) (lf 98531217785703672605851654) (lf 130857387475110) (lf 3482023)))) (node (node (node (node (lf 2483101701) (lf 83572547584016) (lf 2483101701) (lf 2483101701)) (lf 88253503491431971867082756) (lf 12101532530700077006856) (lf 16712016041)) (node (node (lf 110512261177481) (lf 15301640227) (lf 110512261177481) (lf 110512261177481)) (lf 12684992677) (lf 53331750412305) (lf 1007707)) (node (node (lf 117108525670547) (lf 2031811) (lf 117108525670547) (lf 117108525670547)) (lf 12819161239) (lf 123709622493337) (lf 3440925)) (node (lf 10478020867438799962124) (lf 141300197744801) (lf 1585320401457250336) (lf 3293521))) (node (node (node (lf 1105927) (lf 85772107743256) (lf 1105927) (lf 1105927)) (lf 10847144907794593103878) (lf 745549) (lf 15906480301)) (node (node (lf 112710479093893) (lf 117659019165736) (lf 112710479093893) (lf 112710479093893)) (lf 11879702671) (lf 14027432081) (lf 140203773386943)) (node (node (lf 47830433718279) (lf 15772319828) (lf 47830433718279) (lf 47830433718279)) (lf 33539064504349) (lf 6107586587) (lf 3424553)) (node (lf 10551960982613844475918) (lf 46734412161093) (lf 9445746396616225063072) (lf 3318163))) (node (node (node (lf 13355835527) (lf 16644243480) (lf 13355835527) (lf 13355835527)) (lf 97318121824393) (lf 7315497029) (lf 9372022478413690945710)) (node (node (lf 6493974569610265067656) (lf 126455917625396) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783081) (lf 1531270608053633044) (lf 1157564758855778496)) (node (node (lf 10330320810210796666888) (lf 126459138850916) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115557138605) (lf 1826911) (lf 3473717)) (node (lf 53328528777233) (lf 7822338331541218279556) (lf 13208364209916567371846) (lf 3457383))) (node (node (node (lf 40134926082057) (lf 139648446742556) (lf 40134926082057) (lf 40134926082057)) (lf 1532079) (lf 7449731143) (lf 811091)) (node (node (lf 46732801122323) (lf 139650862661696) (lf 46732801122323) (lf 46732801122323)) (lf 7084346957107568115856) (lf 999917878962077846) (lf 3383707)) (node (lf 972865490711134344) (lf 12953575599) (lf 8523604047) (lf 3342661)) (node (lf 864779649611399312) (lf 127008023060679) (lf 57731273269289) (lf 3252619))))) (node (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (lf 417827) (lf 7896134315035445444742) (lf 15638257865)) (node (node (lf 92919001325703) (lf 12885426211) (lf 92919001325703) (lf 92919001325703)) (lf 1417261) (lf 16040730831) (lf 2040021)) (node (node (lf 46732801155093) (lf 14362001475) (lf 46732801155093) (lf 46732801155093)) (lf 33538661834789) (lf 119311441764553) (lf 3326221)) (node (lf 6107144219) (lf 1144019871287689390) (lf 140202833862863) (lf 3424585))) (node (node (node (lf 2483200005) (lf 105562780467216) (lf 2483200005) (lf 2483200005)) (lf 125905424130181) (lf 114912455598217) (lf 909419)) (node (node (lf 15944059559941) (lf 1925283) (lf 15944059559941) (lf 15944059559941)) (lf 15906218125) (lf 12396644407632502292496) (lf 208915397443644)) (node (node (lf 117108257235077) (lf 125357748158536) (lf 117108257235077) (lf 117108257235077)) (lf 12752044182) (lf 123709622395033) (lf 3440927)) (node (lf 8117414155484147122316) (lf 9445602264933595480224) (lf 141302345490653) (lf 3473749))) (node (node (node (lf 4764852231) (lf 105563317338136) (lf 4764852231) (lf 4764852231)) (lf 15503515783) (lf 1925325) (lf 61029808201775)) (node (node (lf 5301723143) (lf 15771959336) (lf 5301723143) (lf 5301723143)) (lf 16040583343) (lf 8265082710607389065360) (lf 140203706269886)) (node (node (lf 10268893319) (lf 126458199326806) (lf 10268893319) (lf 10268893319)) (lf 4362575925) (lf 122060556427418) (lf 3195179)) (node (lf 6509830173) (lf 55531042086981) (lf 59930430971973) (lf 3514795))) (node (node (node (lf 13745036271623) (lf 105563585773596) (lf 13745036271623) (lf 13745036271623)) (lf 1044931881915957412) (lf 14832738501) (lf 17248936113)) (node (node (lf 7674638256168252833928) (lf 12885450816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702673) (lf 52232641372183) (lf 3252619)) (node (node (lf 84122774184073) (lf 15435915366) (lf 84122774184073) (lf 84122774184073)) (lf 851282596235411612) (lf 69825498701911) (lf 3350935)) (node (lf 53330676293649) (lf 47834058006599) (lf 131407277777063) (lf 3244397)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (lf 1351717) (lf 44535120453701) (lf 128108608430249)) (node (node (lf 92918464454789) (lf 13423108168) (lf 92918464454789) (lf 92918464454789)) (lf 3020201997) (lf 13893165199) (lf 1745077)) (node (node (lf 46732801122309) (lf 15301640259) (lf 46732801122309) (lf 46732801122309)) (lf 11363464594523139899412) (lf 136904298930391) (lf 3178773)) (node (lf 102265051635858) (lf 1441187619047702576) (lf 1144037465621479630) (lf 3162443))) (node (node (node (lf 11074084997) (lf 117657408552976) (lf 11074084997) (lf 11074084997)) (lf 8412526037914533249156) (lf 128107668906121) (lf 1958123)) (node (node (lf 9887797121271134789636) (lf 17046986878) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7449485359) (lf 123709085573265) (lf 2089087)) (node (node (lf 7822122132367603810436) (lf 16644636744) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819341499) (lf 8265118743802991411352) (lf 3326245)) (node (lf 4228079639) (lf 565315) (lf 141302345474265) (lf 3408215))) (node (node (node (lf 79187223900077411688054791) (lf 116558433779736) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 10920688686960707141640) (lf 1794243) (lf 16040911055)) (node (node (lf 44531361882121) (lf 12080144436) (lf 44531361882121) (lf 44531361882121)) (lf 26941189333009) (lf 6107619411) (lf 17249067233)) (node (node (lf 14429642887) (lf 139652339056726) (lf 14429642887) (lf 14429642887)) (lf 4094074925) (lf 123709890928845) (lf 3178801)) (node (lf 4362346513) (lf 117111747322053) (lf 13134568226422340206628) (lf 3424613))) (node (node (node (lf 40134925950983) (lf 116558702215196) (lf 40134925950983) (lf 40134925950983)) (lf 876603) (lf 8707854109071898083468) (lf 1071986469257216176)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 1540282755446259734) (lf 3350935)) (node (node (lf 119307280507017) (lf 2031723) (lf 119307280507017) (lf 119307280507017)) (lf 4362592303) (lf 8523620447) (lf 3473729)) (node (lf 106113677893777) (lf 56629748359175) (lf 130857454854310) (lf 3285391)))) (node (node (node (node (lf 873787397950718084) (lf 3441023) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894308389) (lf 12101424440460528091144) (lf 136904835899561)) (node (node (lf 110512261111941) (lf 14362632278) (lf 110512261111941) (lf 110512261111941)) (lf 11879686309) (lf 1712209) (lf 141303956185305)) (node (node (lf 99516071190675) (lf 1597547) (lf 99516071190675) (lf 99516071190675)) (lf 11363464594523139899412) (lf 136903762043033) (lf 3473689)) (node (lf 33537319477269) (lf 1441187618913386528) (lf 193520556818512) (lf 3342667))) (node (node (node (lf 13221666949) (lf 15771762704) (lf 13221666949) (lf 13221666949)) (lf 56628003282983) (lf 8560262138234951729288) (lf 13429720636300764741676)) (node (node (lf 95118293082253) (lf 13087604776) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 114912724066449) (lf 1720444884026638398)) (node (node (lf 47830433718291) (lf 125358553464916) (lf 47830433718291) (lf 47830433718291)) (lf 1548349) (lf 1794139) (lf 3326247)) (node (lf 6375858199) (lf 1614019) (lf 9445746397716005191840) (lf 3539287))) (node (node (node (lf 13355786375) (lf 126454038577176) (lf 13355786375) (lf 13355786375)) (lf 10920940892388331913224) (lf 5436448837) (lf 16040714415)) (node (node (lf 82208726765350394861289480) (lf 117659824472116) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 35737416572945) (lf 1531270608053633044) (lf 17249018049)) (node (node (lf 13745439023113) (lf 15772418144) (lf 13745439023113) (lf 13745439023113)) (lf 106115557187765) (lf 1008927827197329612) (lf 3375413)) (node (lf 35736342732825) (lf 125907571875973) (lf 1062977070777794724) (lf 3359079))) (node (node (node (lf 22541666230281) (lf 126454307012636) (lf 22541666230281) (lf 22541666230281)) (lf 1532077) (lf 7449747535) (lf 1007715)) (node (node (lf 46730922074131) (lf 12885778496) (lf 46730922074131) (lf 46730922074131)) (lf 12953460905) (lf 119311441649815) (lf 3514795)) (node (node (lf 7969714099905612644488) (lf 17047683198) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8523341871) (lf 69825364418639) (lf 3178821)) (node (lf 123705863905425) (lf 98531217821735768159698950) (lf 1908841) (lf 3359091)))) (node (node (node (node (lf 4630585349) (lf 85771570872336) (lf 4630585349) (lf 4630585349)) (lf 99517413531813) (lf 128106595147973) (lf 15638012073)) (node (node (lf 110512261243017) (lf 15302156388) (lf 110512261243017) (lf 110512261243017)) (lf 11611185293) (lf 53331750395977) (lf 1007675)) (node (node (lf 86321931657349) (lf 17047249022) (lf 86321931657349) (lf 86321931657349)) (lf 12752044182) (lf 136903762026697) (lf 3490077)) (node (lf 10478020867438799912972) (lf 141300197728417) (lf 1585320401457250336) (lf 3342673))) (node (node (node (lf 1543577607) (lf 10200834072) (lf 1543577607) (lf 1543577607)) (lf 11745435815) (lf 745551) (lf 1067481769849749676)) (node (node (lf 112711552966797) (lf 123156577386536) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 15101206729) (lf 140754603065566)) (node (node (lf 5838659603) (lf 16644735060) (lf 5838659603) (lf 5838659603)) (lf 4094124085) (lf 12765696389844703002650) (lf 3457321)) (node (lf 1318945) (lf 55530505183301) (lf 6913040483) (lf 3375457))) (node (node (node (lf 11208417415) (lf 139648178307096) (lf 11208417415) (lf 11208417415)) (lf 128104984289447) (lf 7315496973) (lf 16040960209)) (node (node (lf 7674566190327676371080) (lf 12080472116) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524493969) (lf 186922681532436) (lf 3162371)) (node (node (lf 1261025489527685140) (lf 15301697636) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106115557138589) (lf 53332690034775) (lf 3506485)) (node (lf 53330676293661) (lf 8412634141899923931268) (lf 13208364209916567371814) (lf 3506535))) (node (node (node (lf 79791760605864921497911300) (lf 11274616867) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1925295) (lf 7449862223) (lf 811059)) (node (node (lf 29139004497941) (lf 13422362691) (lf 29139004497941) (lf 29139004497941)) (lf 3959857203) (lf 122060287959190) (lf 3178761)) (node (lf 972865490711117960) (lf 17114341567) (lf 123710025195735) (lf 3227975)) (node (lf 1008894837687255184) (lf 118210990497927) (lf 57731139051561) (lf 3449251))))) (node (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (lf 811043) (lf 8486430125394151096454) (lf 15638257833)) (node (node (lf 110511187370119) (lf 12886237248) (lf 110511187370119) (lf 110511187370119)) (lf 3288703013) (lf 14027448463) (lf 2039989)) (node (node (lf 29139004465157) (lf 14362894422) (lf 29139004465157) (lf 29139004465157)) (lf 33538661834773) (lf 136903762043093) (lf 3457297)) (node (lf 102814874558611) (lf 1581121) (lf 140202699612375) (lf 3457353))) (node (node (node (lf 4630683653) (lf 13087408144) (lf 4630683653) (lf 4630683653)) (lf 99517413499013) (lf 128107668906181) (lf 876643)) (node (node (lf 24740957921293) (lf 2031651) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488437388) (lf 123709085573321) (lf 25502367804)) (node (node (lf 117110136316053) (lf 126457259802696) (lf 117110136316053) (lf 117110136316053)) (lf 4228358203) (lf 136904298930329) (lf 3522847)) (node (lf 8117414157133615890572) (lf 1153027620231053472) (lf 123710025179297) (lf 3490133))) (node (node (node (lf 2617434119) (lf 10201096216) (lf 2617434119) (lf 2617434119)) (lf 8486285992611741450374) (lf 1695939) (lf 13503516619794991923246)) (node (node (lf 5301985295) (lf 16644374568) (lf 5301985295) (lf 5301985295)) (lf 16040452239) (lf 5839167571) (lf 17249067257)) (node (node (lf 118207768879239) (lf 14362173526) (lf 118207768879239) (lf 118207768879239)) (lf 35738221912093) (lf 123709890978005) (lf 3244331)) (node (lf 2214797329) (lf 55531042021381) (lf 59930430971941) (lf 3539297))) (node (node (node (lf 22541129293831) (lf 10469531676) (lf 22541129293831) (lf 22541129293831)) (lf 1044928033423917192) (lf 15906480325) (lf 17248886961)) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 1540282755446358086) (lf 3260675)) (node (node (lf 119307280507029) (lf 15772467302) (lf 119307280507029) (lf 119307280507029)) (lf 1564735) (lf 6510338135) (lf 3375425)) (node (lf 88521223381137) (lf 56630151028807) (lf 128108608413863) (lf 3309933)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (lf 29140078370853) (lf 44535120453641) (lf 16712016101)) (node (node (lf 110510650499205) (lf 14227767331) (lf 110510650499205) (lf 110510650499205)) (lf 7315234853) (lf 16040845519) (lf 136354744402100)) (node (node (lf 83417800140907063963435012) (lf 15302418532) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1387141674136125476) (lf 123709622509721) (lf 3375385)) (node (lf 119859250954395) (lf 1441187619047702560) (lf 1144036915530088654) (lf 3195211))) (node (node (node (lf 13221568645) (lf 123154966773776) (lf 13221568645) (lf 13221568645)) (lf 8412526040113556504708) (lf 8560262142083443769540) (lf 1941613)) (node (node (lf 86321394720901) (lf 98967321215016) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 14027448465) (lf 1720444884832075870)) (node (node (lf 7822230220957683957892) (lf 139651399532616) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12685107355) (lf 9150593986187843240088) (lf 3211559)) (node (lf 6375563287) (lf 581699) (lf 123709890896033) (lf 3424599))) (node (node (node (lf 9597689991) (lf 117657945423896) (lf 9597689991) (lf 9597689991)) (lf 10920940892388331929636) (lf 1925339) (lf 16040911023)) (node (node (lf 44533509398541) (lf 13087703092) (lf 44533509398541) (lf 44533509398541)) (lf 35737416622097) (lf 5839151123) (lf 17249067201)) (node (node (lf 963853893275631750) (lf 125359358771296) (lf 963853893275631750) (lf 963853893275631750)) (lf 4094074909) (lf 123709890928797) (lf 3211569)) (node (lf 6509830161) (lf 125907840344261) (lf 13134550210374361710628) (lf 3457381))) (node (node (node (lf 13745036271621) (lf 117658213859356) (lf 13745036271621) (lf 13745036271621)) (lf 10994736881380318609442) (lf 1695823) (lf 1153052362329948336)) (node (node (lf 84672462880915) (lf 123158187999296) (lf 84672462880915) (lf 84672462880915)) (lf 12953460909) (lf 12617996332616565440534) (lf 3416479)) (node (node (lf 88520954912905) (lf 2031851) (lf 88520954912905) (lf 88520954912905)) (lf 69823350956079) (lf 69825364451415) (lf 3506497)) (node (lf 123705863938193) (lf 56630687948871) (lf 127558852591782) (lf 3309935)))) (node (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (lf 55528088969221) (lf 12101532526851584983048) (lf 128108474212521)) (node (node (lf 92919001391241) (lf 15033172003) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 53331750412361) (lf 140754200363224)) (node (node (lf 117108257235091) (lf 1925315) (lf 117108257235091) (lf 117108257235091)) (lf 1387141674136010772) (lf 123709622493385) (lf 3490073)) (node (lf 33537050976269) (lf 106115691323553) (lf 1585320401457250336) (lf 3359055))) (node (node (node (lf 13221798021) (lf 16644177936) (lf 13221798021) (lf 13221798021)) (lf 56627600613383) (lf 8560262142083443769480) (lf 15906676941)) (node (node (lf 112710479126669) (lf 109962437656616) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 15101206733) (lf 14093884496544365527102)) (node (node (lf 1677910023) (lf 126458065109076) (lf 1677910023) (lf 1677910023)) (lf 35738222026805) (lf 6376087635) (lf 3375401)) (node (lf 10551960966120767406094) (lf 1630403) (lf 9445746397716005126304) (lf 3391835))) (node (node (node (lf 10134610055) (lf 10201423896) (lf 10134610055) (lf 10134610055)) (lf 97318121824421) (lf 7315529805) (lf 140203773452495)) (node (node (lf 82209907356971112272592904) (lf 123157382692916) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11215841098488869093392) (lf 186922681647124) (lf 141303956119745)) (node (node (lf 18143619751945) (lf 16644833376) (lf 18143619751945) (lf 18143619751945)) (lf 106115557187741) (lf 1008927827197264028) (lf 3391797)) (node (lf 53328528777241) (lf 117111747289221) (lf 1892455) (lf 3408231))) (node (node (node (lf 40133852274697) (lf 10469859356) (lf 40133852274697) (lf 40133852274697)) (lf 1925293) (lf 5436465167) (lf 1007699)) (node (node (lf 29139004465171) (lf 15772155968) (lf 29139004465171) (lf 29139004465171)) (lf 11879653521) (lf 122609976533143) (lf 3547567)) (node (lf 972865490711134356) (lf 12953575611) (lf 6376054863) (lf 3227973)) (node (lf 123708011454617) (lf 118211393167559) (lf 57731273498697) (lf 3391859)))) (node (node (node (node (lf 1409392645) (lf 10939924496) (lf 1409392645) (lf 1409392645)) (lf 95119098552453) (lf 119311039013063) (lf 136904835670185)) (node (node (lf 7379382255801213173892) (lf 15435874339) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218149) (lf 53331750395921) (lf 8523833435)) (node (node (lf 99516339658901) (lf 116561655005256) (lf 99516339658901) (lf 99516339658901)) (lf 1556646) (lf 119311307448473) (lf 3522845)) (node (lf 6936696433977169445004) (lf 869299194305052832) (lf 193520556703776) (lf 3375445))) (node (node (node (lf 2617319431) (lf 10939990040) (lf 2617319431) (lf 2617319431)) (lf 11342766215) (lf 12175328519692063703106) (lf 1957999)) (node (node (lf 1140973575) (lf 125355600674856) (lf 1140973575) (lf 1140973575)) (lf 12819226791) (lf 123709085524113) (lf 140754603065534)) (node (node (lf 5838659591) (lf 139652204838996) (lf 5838659591) (lf 5838659591)) (lf 4094124061) (lf 14967087323) (lf 3506473)) (node (lf 2214830105) (lf 55531042054213) (lf 1876069) (lf 3408225))) (node (node (node (lf 13355901063) (lf 10940022812) (lf 13355901063) (lf 13355901063)) (lf 128104447402121) (lf 14027432133) (lf 16040927441)) (node (node (lf 7674638247921714299016) (lf 15772057652) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702697) (lf 121510330671253) (lf 3187075)) (node (node (lf 1261021641035644936) (lf 15772450916) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115557073053) (lf 69825498701915) (lf 3522869)) (node (lf 35736342700049) (lf 8412670170696942895236) (lf 13208337187768711561254) (lf 3539303))) (node (node (node (lf 84122371432583) (lf 11275624488) (lf 84122371432583) (lf 84122371432583)) (lf 1532067) (lf 100949364644900102929432590) (lf 679987)) (node (node (lf 46731190542357) (lf 13423370312) (lf 46731190542357) (lf 46731190542357)) (lf 3557187603) (lf 118761685827734) (lf 3178765)) (node (lf 1269787) (lf 140200686117039) (lf 140202833862875) (lf 3342663)) (node (lf 1008911880453062800) (lf 127007083520135) (lf 15638257893) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x139a4bbc3e909cd 0x1f024bcc3ef0ac6 0x16644bdc7130ffa 0x89c1b0831892fb) (w 0x88c18c497f8252 0x1a6435949818252 0x261626384e89307 0x261e14d829d033d)) (q (w 0x2626351867709a5 0x262e1bc837f0505 0x524c6c6770d65 0x1f2a4c7c0870126) (w 0x1eac2764991900e 0x264e0b0870f0df6 0x159c27649958ace 0x26662c484f8932f))) (q (q (w 0x1e044cdc8110f55 0x267e4038804933b 0x166435189a18f7e 0x6424d2c6311347) (w 0x269e0d081a7065e 0x13a44d4c99b0e1d 0x26b633f84e89357 0x203a4d7c4c709ad)) (q (w 0x1acc40189b19022 0x26ce34c85790d4e 0x26d62c083f709f5 0x265a4dbc0fd0621) (w 0x16f42ed49978272 0x234428e88d29373 0x147447549bb91c2 0x247a4dec8f911d2)))) (q (q (q (w 0x24f24dfc5210a52 0x27064df892d0a3e 0x216c425851d1099 0x149c49149c39382) (w 0x149449649c58a52 0x21424e2c9c512ae 0x271442d884b0a46 0x2726408879e938f)) (q (w 0x273626a89cb8f56 0x1c6a4e7c4c709ce 0xc340ce87590ffa 0x27464038768861b) (w 0x1ef24e9c8010f1d 0x275e40789d59022 0x1fd434049d98b3a 0x1ff43ac47f58df6))) (q (q (w 0x1f6c3f987b093b7 0x277e30f869693bb 0x1e824f0c67b0b9d 0x27963df89e3900e) (w 0x1356263859709aa 0x139c4eac9d50f55 0x27a612085ee93cf 0x1dbc4f5c7c50f85)) (q (w 0x27be4e8875693db 0xc4a4f8c7bf0b35 0x13fa4f9c6ef0eae 0x1ff43d149f587f6) (w 0x67426d871b13ef 0x27ee33b86ae93f3 0x1d9a4fec9e50b2d 0x276c18b49ff9022))))) (q (q (q (q (w 0x280e1c58a018ed6 0xa0a502c6190d2d 0x14a44704a0785ce 0xf342704a0991a2) (w 0x283625e85ba9417 0x283e47081271279 0x1e4a38ec6f50e39 0x9bc21f87490f76)) (q (w 0x284e11f83229423 0x24b450ac68711a1 0x286617a83a0942f 0xc6250dc3fd0029) (w 0xd9c1904a1d843a 0x9bc376874a943f 0x28861fe84fe8e97 0x173a511c37d0641))) (q (q (w 0x117c21b4a258cfa 0xa541414a27886a 0x28ae40387569453 0x246e454891b0029) (w 0x28b63d387c50eb9 0x252a517c4d90626 0x2482518c5130a52 0x28c6518892d0a2a)) (q (w 0x28ce3e787f30f49 0x28de2e78a3589b2 0xa0a51cc9e50b3d 0x27fc4074a3b8702) (w 0x136a51ec39313ff 0x290618a8a3f8cfe 0x1e9a51cca3909b9 0xedc50d4a438f8a)))) (q (q (q (w 0x24cc0fb88ea9437 0x25040fb88ec948b 0x292617a826a948f 0x1f24525c8110fa9) (w 0x293e34f86b2949b 0x196a3a4c74904dd 0x1b643384a518916 0x14fc232845094a7)) (q (w 0x29562dc85bb0912 0xe9a52bc1890a89 0x82c1914a5985ea 0x9ac14f866a94b7) (w 0x50400a4a5d8c3a 0xbd41344a5f828a 0x297a531c61d14c3 0x276c4044a65923a))) (q (q (w 0x29a63fe880894cf 0xc5c535ca670d4d 0x29be2a98a0a94db 0x23b2538c09902f5) (w 0x18bc3364a738daa 0x29de363885c94eb 0x5253cc767071d 0x5dc53dc11d0226)) (q (w 0x29fe120884094fb 0xe3c4e8c9d11009 0x2a0e40387389503 0x4740be4a858eae) (w 0x50452f898f150f 0x5dc089898e94bf 0x1daa52fca5f02f6 0x10e2544c73b0ffa)))))) (q (q (q (q (q (w 0x2a361e68a8b8966 0xc42547c69914ed 0x2a3c3534a918cfe 0x2a4e2b384e6951f) (w 0x1fa254ac1d10b31 0x274e323843f13a6 0x205454bc7fd0f5d 0x2a6e1b883929533)) (q (w 0x1f0454ec7fd0f09 0x1674550c419153f 0x1bc43c284189547 0x2a9e03c881a954b) (w 0x1d1c554c7fb0dc5 0x1ff439d4aab8002 0x2abe1b88982955b 0x10fc0008aa90f21))) (q (q (w 0x1bbc40286a69553 0x2ace4d086a69563 0x19d42e64ab58b3e 0x2ae62b284e6956f) (w 0x2aee3d088070f05 0x1aca55ec2150b9d 0x15b42ce8abf93ae 0x1bb43754ac186e2)) (q (w 0x134c33d85ca8dd7 0x1bb637787a10f96 0x15b437787bf0b31 0xd14547880503a2) (w 0x1b54363884510ba 0x200a547c6871086 0x1f143d94ac39336 0x93e10a824e958b)))) (q (q (q (w 0x166435383891305 0x1bc43de8803102a 0x139c3d587af0df6 0x135a1c4c699098e) (w 0x18bc3344ac78216 0xc1c2e086809593 0x1a9c35184d709a6 0x1e7c34188530d32)) (q (w 0x1fdc3d586fb1006 0x159427387ad0dde 0x1a1442684c707c6 0x2b2c34388429597) (w 0x2b36317866a9597 0x167a567c6990d4d 0x85453f4ad19342 0x20243788759061e))) (q (q (w 0x19fc34c83450d4e 0x202437887a309a6 0x2b4e34c83450d4e 0x2b5610a85fd0b9d) (w 0x1f34269867b14fe 0xefc40486f10f46 0x2b2c42783fb1096 0x1a1c421868310a6)) (q (w 0x29fe342884d10ba 0xa0c56bc3770745 0x18bc33582b705de 0x82c35386a3066a) (w 0x17a42f38a7f10b2 0x2b4c4228699151e 0x213c1fd884b077e 0x210c34188531596))))) (q (q (q (q (w 0x1a14426885d0d0e 0x1a8c24a8ac894ff 0x1bc43df88090b3e 0x2b263d087a30dde) (w 0x9043e58ad51081 0x12842ce87bf0dde 0x20ec0f6881b0ada 0x1374269810b0cf6)) (q (w 0x211453f81bd1592 0x214c34c83bf15a6 0x212c34386831086 0x2174565884f07f6) (w 0x1a1442685e90bce 0x13c434b47cb951e 0x107c3384a7f8d7a 0x16644f6838e9593))) (q (q (w 0x21141a281d11597 0x210c2ad836706fa 0x17a434386bd0d7e 0x16623e5c7cb151e) (w 0xefc47449e793ce 0x2a043534a8f91e2 0x27be4f7838e95a7 0x18ec2284ad98622)) (q (w 0xedc338866b0902 0x2ace559859895b7 0x2b7633882990cd1 0x265c56fc9d50b31) (w 0xa0a571c1cb15c3 0x107c2278ae595ba 0x13c41c0852d0b16 0x1a5c35e86bf0912)))) (q (q (q (w 0x82c2c884d10486 0x24c2278c5e90bce 0x2ba653f8ae78d0a 0x2bae3348add0c79) (w 0x14b4141841f15b9 0xe0434b86851276 0x164427182430d7e 0x13c42f485e70416)) (q (w 0x17a42f384f115d2 0x2ba64e886a489e3 0x19c2576c345072a 0x4e44ca4aef8902) (w 0x2bc603d89958396 0x1cfc579c7c50f11 0x1c6257bc41915eb 0x17f455247198dee))) (q (q (w 0xe5448f876b00f6 0x19a41648495083e 0x1062552c3e30cd6 0x247c3c1807b0bfa) (w 0x19c456486ef092a 0x2bb435282c9100a 0xd141f18aa50c5e 0x2bb612088b8954b)) (q (w 0x17a42f381e3154a 0xbe44154aa58d32 0xb2410a824d00ea 0x2bee098816095f3) (w 0xddc0f080750642 0xbbc17c82831056 0x1cf437987151276 0x8c410582b715f2))))))) (q (q (q (q (q (q (w 0x2bdc1284af99172 0x125403d8af78bfa 0x2be45648671123e 0xf8c12088b9042a) (w 0x2a9447585e90462 0x1a1c4698683126a 0x24fc2f386850d2e 0x2a9627887cb0d0a)) (q (w 0x218a564c3bf09a5 0x12542cf4af981fe 0x2bfe4fb880895fb 0x1a9c580c67709ad) (w 0x1bd440487a71607 0x2c163ac875d0de2 0x1b8e37286e30001 0x854372c68312c5))) (q (q (w 0xd145828317160f 0x1bc43d184d69613 0x1a9c18888090cfe 0x1d441c4b0b960a) (w 0x19ac16482f9049a 0x1ce440486a30c5e 0x1e843d186ef0de2 0x2c2c33f830509ae)) (q (w 0xefc3724305820a 0x131c4a683fb125e 0x1bd43d384dd09ae 0xc1458383130eba) (w 0x2c1c1894305820a 0x135c3d386f50eba 0x58a583c6770cf2 0x2c1c1824b0d8e22)))) (q (q (q (w 0x8c44648b0911f6 0x13c412085e90bce 0xc1655287cb020a 0x18bc334841f0d2d) (w 0x2c1e37888090d46 0x1a6433f84d70f46 0x2c3e34189429613 0x272c55c4b11842a)) (q (w 0x1d62589c4c709ae 0x2c245888313160e 0x2c4c2f485e707f6 0x1a5a3acc69907c6) (w 0x179c2c88b078a5a 0x414182875909a2 0x1e82584caa50f96 0x17f426e82511506))) (q (q (w 0x7b41d44a83877e 0x23a44358b1185f2 0x2c5603a807b1052 0x2a0e4788a8311d1) (w 0x2c5e15f82b70741 0x28e443983bf10d5 0x118c26281bd03da 0x19c433583a9092a)) (q (w 0x13143344b198b22 0xa0c222862b098b 0xddc58c82ef05f2 0x1a5c27a8b170642) (w 0x16443418b151506 0x17a42f382310416 0x2c2c1a78345066a 0x41418287590d32))))) (q (q (q (q (w 0x2c242008aa50f96 0x2c2633f84d69507 0x15b44bec97d02c5 0x1a0c492807b0396) (w 0x4143ac8a83042a 0x1d661828aa50f96 0x167a541c4950cd1 0xbe424a882103c2)) (q (w 0x18bc458866b0cd2 0x202435386a3068a 0x1e8c37786f10f7e 0x4141df84dd0f42) (w 0x2c6634188be962b 0x22ec1fd88b7162a 0xc1434c8b130eb2 0x17a42f383e3020a))) (q (q (w 0xc163e58aa50482 0x19ac33884630c79 0x2c562fe84168eb3 0x94a58dc56d0b31) (w 0x1cfc3518acd0592 0x1e2437786f5100a 0x1a641df84170f06 0x238c46c807b0bfa)) (q (w 0xf8c3438683115e 0x9042f485e70462 0xc143e584f1154a 0x17142e482508f13) (w 0x134c2cc86a302ae 0x1cdc3cf87bd1006 0x2c4c55c87ab0df6 0x1a6446a84c70aca)))) (q (q (q (w 0x22bc47188d907f6 0xf8c3438683142e 0x90418287890462 0x55e3e584f1154a) (w 0x13f2182c07502c1 0x166409884f18ab6 0x1bbc38887bf02c2 0x1ec58a4789900a)) (q (w 0x23441df88d8954b 0x4141a28b0a959b 0x19b43e08afc962b 0x1a8c3c2862f0de2) (w 0x1ec2fe8789082e 0x1d2c3f8478587c6 0x29d624a8a748f13 0x2b3257ec45b0d45))) (q (q (w 0x1a6458a86830d0e 0x1bdc3a04b1d87f6 0xb243c582530e83 0x17f403d8785082e) (w 0xf8c46888d9115e 0x179c118869103c6 0x1a0c1fd8b1d0bd2 0x1a1c1208699162a)) (q (w 0x232a3c2c1570f96 0x2b544584b1d8daa 0x23c258fc6d511d2 0x1f3c58f8b218daa) (w 0x41426e87a50de6 0x19ec34186f3963a 0x22c258fc24107f6 0x170c5904b238daa)))))) (q (q (q (q (q (w 0x2c7433e81050626 0x1d7435186830de6 0x1e9c37886f51012 0x1a6458f84d30f46) (w 0x1ac2379c24107f6 0x1b5454746f586ce 0x1bce1fd86f30d06 0x9ba37bc6f70ebd)) (q (w 0x1bcc3e5475f9556 0x167a379c78502ae 0x1b5447d4785953e 0x2c7e58283109557) (w 0xd140828b218cf2 0x22c44578b15962a 0x2c9e36388fa964b 0x2c9a594c6c711c5))) (q (q (w 0x2c543798b278daa 0x2cae0ab87cb0606 0x135a3a3c74704dd 0x2cbe3518b2d95fe) (w 0x10fa598c07b082d 0xd5414147918f22 0xd841ac828286ab 0x1bce34386f29667)) (q (w 0x201426986770d4d 0x104a59ac6ef0f42 0x2ca259bc59f153e 0x55c59586f30d0e) (w 0x1d5c40387108de7 0x2ce64c887829657 0x1ce259dc0ff10d5 0x4141894b3d9322)))) (q (q (q (w 0x1e1e3f98786967f 0x41457c4b418e2a 0x2d0e5a0816295f3 0x13725a2cabb09b1) (w 0xe4a5a3c6ef0f42 0x1dc4104b498ed6 0x25ec2cf4b4b80f6 0x19e43594b4d82c6)) (q (w 0x2d464f18710969f 0x1b7636f86dd0001 0x1cf236fc99b0ea9 0x2d4e38a873d8fe6) (w 0x1afa5aac9a909d5 0x15941c44b5786fa 0x2d6609884ec8713 0x2b8e1f1856715c5))) (q (q (w 0x29ca5adc6f7167d 0x1a1c57188d5162a 0x135c5a8815c95c7 0x2d7e5a884d696bb) (w 0x2d861008205167d 0x134a5b1c55b0b31 0x2b8c3e54b658772 0x1c4a379c1570de6)) (q (w 0x2b8e3b587138ffa 0x2d9e2b28adf1571 0x2ae25b4c4c716b9 0x2cac1894b6b898e) (w 0x85457b4b6d82c6 0x2dbe1dc841495ef 0xe54571cae302c1 0x1ec0b04b7180f6))))) (q (q (q (q (w 0x2dd6341893496e7 0x260a5bbc10102c5 0x2de6363893f143e 0x167435282c914e9) (w 0x1d9c3de8803072a 0x13b40988b7894eb 0x29d437d87ab101e 0x78c1a286990aca)) (q (w 0x1b5436388eb127e 0x1f2c2f485e707c6 0x1bcc0ab868711a6 0x125457b89348df7) (w 0x247c1f1866d0d06 0x8542fe825094eb 0xe3c0988a1e95ef 0x1bbc388876902c2))) (q (q (w 0x1ec31786a5100a 0x1a6436a88eb068a 0x2dd25bcc6c7127e 0x1dac378873b15ee) (w 0x2de453a82c9072a 0x1b5447581e3068a 0x17a42f3823100f6 0x55c34388d30f96)) (q (w 0x1bec49883fb123e 0x55e3798aed0de6 0x1a9a378c0b501c1 0x1bee18886f38cf2) (w 0x1bbe3778757100a 0x1cee27689d50b39 0x2bda3abcb4102c1 0x2bd457b47cb80f6)))) (q (q (q (w 0x22c2402c07b154a 0x1d7437d4a758482 0x1a140ab4aed9016 0x2bd64f6859e82af) (w 0x2c7a5a0c8110f01 0x2aca58fc34f0216 0xc3a5bcc34503a2 0x2aac1a281d113de)) (q (w 0x1a0c4b182150cf2 0x13f44a64aab86ce 0x2c9c5bc855b0ace 0x2aae34883211556) (w 0xefc0de8a5f125d 0x2b1c269859910f6 0x1eac408879f0f7a 0x2534263856709da))) (q (q (w 0x232455581310292 0xedc1f18963127e 0x297e34886850d06 0x81c44783bf15a9) (w 0x1e6c13786350946 0x20043dd87450fc6 0x11d432387e90fde 0xa4419e81cf06ea)) (q (w 0x1acc357862308ae 0x1a8c35385990b2a 0x200c3de87c9102a 0x1eac3d788110ffa) (w 0x29cc2b6869909da 0x15b434c83e316f2 0x2aca3f1c1490262 0x29f2539c34f038a)))))))) (q (q (q (q (q (q (q (w 0xe6e475886d0736 0x263c4c68a8f09a5 0x201c07788170f42 0x1f0c3df83310f8a) (w 0x6f40f48599070a 0xd9c53d817702f2 0x263c36a8864931f 0xc845bc8a730736)) (q (w 0x1a443428683076e 0x2c8a1cdc56d0d32 0x1f8c45d88b90712 0xf8c2eb839b0292) (w 0x9041218a5f0d0a 0xe6e0ab80610416 0x1a0432382070f11 0xcf41838475056a))) (q (q (w 0x1abc4c186230522 0x1fe435186a70b2a 0x1f1440187bd102a 0x1ebc3d988110ffa) (w 0x131c5b58b130f56 0x16523c4c5650d32 0x2a5c27347af893a 0x159c0e889e68f67)) (q (w 0x1fe616080da8fc7 0x5f2197c32f06c5 0x297e294898f813a 0xe5253dc13109d5) (w 0x1e042094a7d85aa 0xe6e363839a9557 0x1e84591c98d09a5 0x1efc3e28807102e)))) (q (q (q (w 0xdc40e885990f86 0x238c3418acd0ada 0x1a1c3638b1d0d0e 0x2c9e34288d28f87) (w 0xe6c1fd86870f86 0xf8c1c48b288f87 0x1f0c46a868511a6 0xe6e1cd8b1d0736)) (q (w 0xe6a1aac35b06a9 0x159c4f3439b8d0e 0x11042408aea8f87 0x145429484050896) (w 0x1841db86970d06 0xe6c0ab85e90bce 0x2564293869682af 0x1af424484048737))) (q (q (w 0xedc34b8a7f0a52 0x2b921cdc0610736 0x255415f820b0702 0x1224202841f0a46) (w 0x1a5c53f86bf0d7a 0x17a42f38061076e 0xefc402441f82ae 0x148c4b1893f125e)) (q (w 0x238c34b86830d0a 0x256412088c90d0e 0x8c41cd841f10ba 0x55c2f485e707c6) (w 0x107e1dc84e08737 0xe6c0ab86d312b1 0x1aac57f84d28bd3 0x7541ca4805877e))))) (q (q (q (q (w 0x20443e44a7f8696 0xe6c36385e895cb 0x15e41b886b28737 0x2de61a78b0a8bd3) (w 0x1a9a5bdc67d0b99 0x42c5bec9af15fe 0x118c3354b7f869e 0xb0406444638ce2)) (q (w 0x2e0603d82528583 0x2e0e008800d029d 0x2e161f4857909d9 0x2e1e275867b0bb5) (w 0x262a5c4c0ff135d 0x2e2e1d183a905da 0x28425c6c2e3074d 0x203a5c7c183030a))) (q (q (w 0x2d440ad4b9195ca 0x9c413a83849727 0x14001814e972b 0x2e6655d841a972f) (w 0x6fc07f8b9309b1 0x29a653487cc9737 0x15f427c4b9d8d4a 0x2e860a584fe973f)) (q (w 0xc625d1c14b1235 0x1b025d2c3a9052a 0x25d25d3c37d0b06 0x2ea636886a70d32) (w 0x26145d5c9cb09ad 0x1ec03a8828975b 0x261457c8baa975f 0x2eae34288d3098e)))) (q (q (q (w 0x2ec61ab835f0505 0xa0a5d9c71902b5 0x2d7c0ad4bb585de 0x2ede54784d896bf) (w 0xea2596cb2d0d4d 0x201c3eb4bb983e2 0x17c03083229777 0x2efe59c8416977b)) (q (w 0x2f0632086431421 0x10e25e1c67b0bbd 0x148c5024bc5897a 0x2f263018696978f) (w 0x91a5e5c99d082d 0x14c0bd4bcd857e 0xc845de8bcc979f 0x2f360a484ff0646))) (q (q (w 0xfa44d789cb09d5 0x1b4c34b4bd1898e 0x42c1a78a4097a7 0xea41bd8bb09483) (w 0x2ec456b4bd5874e 0x2f5417782e30506 0x2f5e171835495af 0x1aa25ecc4b10b75)) (q (w 0x2f7626d8bdb95fe 0x1f325efc3c50c62 0x29a42e647cd8ffa 0x2f8631982110d52) (w 0x1f425f1c6191255 0x28cc2e54be58f8a 0x2fa60c2819897cf 0x203a5f5c0230155)))))) (q (q (q (q (q (w 0x1fcc3ed480f9392 0x27265dd87a08fb7 0x2b3426c4bbb8bbe 0x16e25f6c40b098e) (w 0xd445f04bef8956 0x2fce0a48a5a97e3 0x16042dc4bcd979a 0x15442dd4bf58956)) (q (w 0x15242da4bf7896e 0x1b7c18a4bf98afa 0x133c17f80f709de 0x2fee30c891e8dbf) (w 0x82c15b8145048d 0x2a1a5fec31f0642 0x179418f4bff8126 0x2f522f2c37d0d7e))) (q (q (w 0x174a600c28305da 0x1d6c52045d3973a 0x179c1914a418f4a 0xc8a2f3c14909fe) (w 0x1f3a601c2310262 0xac0bb4c058fe6 0x1b4c5e44c0782f6 0x2ed2605c5271813)) (q (w 0xe8c1d4837706f6 0x19f43ae8314976b 0x1f3c3d38ad50f8a 0x290408587f309a6) (w 0xc7a3d3c215077e 0xddc14147cf8486 0x303e1be831e981b 0xc62608c50309f9)))) (q (q (q (w 0x2e9a609c02b005a 0x143c0bd4ba78da2 0x1eae57287aa982b 0xfa41df84eb0b9e) (w 0xae45144ae58b7a 0x305e02a85ee9453 0x2e3260cc8130d61 0x192c35e4c1b9316)) (q (w 0x1bae3758000983b 0x6640ce80a7171d 0x2e3c1a88c1f8382 0x6ec0dc80c30182) (w 0xd460e0871b0e4a 0x2e32392c0790835 0x9141914b8d86f6 0xe9c1bd83549843))) (q (q (w 0x1f5c2ee4c238752 0x194c3258246984b 0x662613c6bf063e 0x1eb438d84e7035e) (w 0x1e843d188070ffa 0x1e861b889b28e37 0x1afa3d1c3831475 0xb0c18f4a3b8c7e)) (q (w 0xc8a615c6bf1853 0x1772616c321057e 0x160c27e4c2f8b7a 0x30ce31f86c49863) (w 0x1e8261ac6cd12e9 0x1dcc3b84c378696 0x30e640c83910ee3 0xc8261dc2b70639))))) (q (q (q (q (w 0x130c0724c3d8f46 0x31062de85de987f 0x2a642744c4387d2 0x1a64622c5790bd2) (w 0x31261f48416988f 0x312e25e8605086d 0x13725f2cbe50e2d 0x2d0420b4b939726)) (q (w 0x310c1df87d58faa 0x1f663fe87d89683 0xd96138827b06c9 0x1ff61bd8c3b074d) (w 0x25a25d6c4c71759 0x31362738c3b87d2 0x1ece40a85790f65 0xdc434c8c390bd1))) (q (q (w 0x1c9e3b987269873 0x17a2625c3ff1895 0xdc451e4c4f8d32 0x2f5c5da4c51989e) (w 0x15e44c14bd79846 0xcc14e822a9847 0xb0602c82c098a7 0x196a629c20918a5)) (q (w 0xedc204465b8c5a 0x101e1db84068813 0xf62202c3b70809 0xed41f043d9876a) (w 0xf6e1da83da87c3 0xf7a1eec3b507b9 0x142c4da43df876a 0x91e1058246936b)))) (q (q (q (w 0x8aa31ec62b0c79 0x824114422b8412 0x8b6104822c8453 0x2942117c209045d) (w 0x8245144a518c5a 0x2f1e3698bc69453 0x8e231ac6230c69 0x80c11d42398406)) (q (w 0xc0610283008477 0xfd21e5c3ad0795 0xebc1f943f5875e 0x86e100821a87e7) (w 0xf22324c6250c91 0x189432343c9875a 0x29964568a648c8f 0x2882621c5f71885))) (q (q (w 0x4e45c24a218a22 0x29761758a5c970b 0x2b6a52ac3b514a9 0x42c5bc4adb84ee) (w 0x2ea636b8ba896f3 0x2eaa5e0c6251781 0x7b46004bab8d0e 0x1ba637480009803)) (q (w 0x2370c6e10001 0x1be402640018dce 0x1b9e3a1826e809b 0xc02137c74504dd) (w 0x1d4c18046f98ea2 0xcae3b0832a8603 0x10fa3a1c78d087d 0x1e4c21f47458f1e))))))) (q (q (q (q (q (q (w 0x10fe3ca843e8ea3 0x14f223fc79708fd 0x1ee429e47538f6e 0x1a063fb86808a7b) (w 0x132390c8110e41 0x2044195404d9022 0x11fe408847e8657 0x1a023a9c8070ea5)) (q (w 0x1fcc3834681900e 0x1c263e287088e0f 0x14f238bc7c50e2d 0x1dcc38f453d8f8a) (w 0x1c2e3b9870a8e3f 0x1d0a373c7ff0dcd 0x200437047438ffe 0x9be400826e8dc3))) (q (q (w 0x1caa3a2c8010e89 0x1fec398472b8ff6 0x1d863fd87768e63 0x23b9c7fb0ef9) (w 0x1eec38140018fda 0x1dde3dd87788e07 0x1ba23bcc7bb0f35 0x1eec3a846e98f76)) (q (w 0x1cb63b2872c8ea3 0x1c1239ac7650e69 0x245c00a47058eca 0x111e22380148ecb) (w 0x521dac3b50029 0xeac00a477d922a 0xede1db80148757 0x52226c44d0029)))) (q (q (q (w 0x243c00a478d916a 0x1e4e47f80148f1f 0x523cac9030029 0x247400a479791ce) (w 0x1ede48380148f37 0x523dcc9110029 0x242c00a47bb9092 0x1fb646780148f8b)) (q (w 0x523f9c8270029 0x4c228401590d2 0x2600484508027 0x1d92007c00f08a1) (w 0x228c3be4451914a 0xeae44483aa8ecb 0x1e3a3bec87f0f19 0x22343c9478d913a))) (q (q (w 0x1e4e44887948f1f 0x1e6a3cac8870f2d 0x22543db4797915a 0x1ede45087b88f37) (w 0x1f123dcc83f0f75 0x220c3f647bb9132 0x1fb640f87f28f8b 0x2b0200ac85f0029)) (q (w 0xd3c3d347f383a2 0x1fde2fb8ae48f4f 0x1fee0a281410f29 0x1ffe10a8a25061d) (w 0x1d7a400c0871895 0x84c403c2ff05fa 0x8aa408c3170622 0x26443ff481f805a))))) (q (q (q (q (w 0x4c48d47ff9456 0x209e4b78009001e 0x184425e83d50871 0x5140a083b49093) (w 0x5140a0891a90bf 0x2b1c38d8bd090d3 0xfa4263810b069e 0x18dc25b86688e37)) (q (w 0x99c14a822e9113 0x12f430e8436914b 0xa2c22d8a10916b 0x233e2e685cf0c46) (w 0x239e46883e911b5 0x13b426783eb0dc5 0xefc49748ff89d2 0xedc21a490392c6))) (q (q (w 0x217e0a0814510be 0x241e1a2834b10c5 0x242e2c284ab0b61 0x243e1e380a513f1) (w 0x99c18f83811451 0x2446120860704d2 0x24560a281410f89 0x192c48bc2410bd9)) (q (w 0xe9a512c613123b 0xbb46064ac186fe 0x2b961d483a305c2 0xf22606c49501c9) (w 0x314c0d347758eea 0x19d43514c4b8632 0x31564c8899f0b9a 0x315e26584c91551)))) (q (q (q (w 0x137262cc0ff09b9 0x316e0b18b5196a2 0x1e1420d4c5d81fe 0xc6410685ce8f0b) (w 0x137426980f10cf6 0xc4262fc9e31322 0x28fe51589e3147e 0x1d7a585cb211615)) (q (w 0xa0a590c235046e 0xe7a630c2ed05c2 0x157c5274c6386ce 0x31962b08598949f) (w 0x18fc633c55b0d79 0x25bc630883698d3 0x275c2cc4c6b9152 0x31be2af8a4f18db))) (q (q (w 0x572638c55f0b31 0x135a639c0f50266 0x1ef44f189b1131a 0x209a63ac5990f7e) (w 0xa541154c778b0e 0x31ee1fb899898f3 0x106a63ec0af01c9 0x39263fc07b077e)) (q (w 0x36a640c0af011e 0xdcc3594c83816a 0x321e24980c8990b 0x3226034813702c1) (w 0x1c3a645c14d0f2d 0x1c9c0dc4c8d9362 0x1d8c1a941b99032 0x1d8e31486a286a7)))))) (q (q (q (q (q (w 0xcfc647c69d0d4d 0x324e03181589923 0x1ac25d1c14d1745 0x134a64ac2ab055a) (w 0x1d3264bc3b1075a 0x1e6216cc2d90dce 0x3266251874d8e86 0x9c1e486eb0ef5)) (q (w 0x141427e477b875a 0x327631385cc9937 0x1b3c64fc37d0d81 0x1d8e31187629943) (w 0x328e101820104a1 0x1bb2652c2890d55 0x323a653c631078a 0x72c2cc4ca98672))) (q (q (w 0x32b602485de9957 0x32be038810302c5 0x135c26e83c518ad 0x1343874cb1992e) (w 0x11f623e85da9967 0x11c6564cb588f2 0x32de3258670995b 0x128a65cc5bd0b95)) (q (w 0xe8221dc43d0876 0x1894357443d86fa 0x13042194cbb8c52 0x32fe03d8418997b) (w 0x15a42ce84750d5d 0x32763118c9c9983 0x330e31982890d49 0xed2662c36b071d)))) (q (q (q (w 0x1ec0b14cc7806e 0xce41b4838e9993 0x3336250841a9997 0x1e3255bcab71985) (w 0x330e0048013001e 0x1b12652c28b1949 0xdb41c94ccf8c96 0x334e38b815c99a3)) (q (w 0x33560b18b5304a9 0x17c266bc56d0d65 0x8246634cd98c96 0x336e0da8598998f) (w 0x20e23f5c7eb0c8d 0x1cc411d4cdd85f2 0x128c382879c99bf 0x1af2670c4590156))) (q (q (w 0x18fc37a4ce38ca2 0x339600983b68deb 0x339e22a84571311 0x31946448c731551) (w 0x1f9c31a4ce9995e 0x1fc43234ceb8ea2 0x33be24a843699db 0x32bc6448c730ebd)) (q (w 0xb2c3b887191996 0x11cc5084cf185a2 0x16646328ca919ce 0x1ea43e3880d0b3e) (w 0x339e16882cb19e2 0xdb43afc3490ebd 0x332c6578c8918e6 0x1c64678c393072a))))) (q (q (q (q (w 0x33ce2cc87c70ee2 0x33124bdc97b02c1 0xb443a44cc58672 0x90c2f64cf58596) (w 0xdec1d04cf78c9e 0x2a7e54f841a99f3 0x33ee3b389b10d65 0x229c3468ce71279)) (q (w 0x332a673c91912da 0x33f65088ca913a2 0x15842b5836d1421 0x229c346893d194e) (w 0x32a41c9891912da 0xe541a487bf133e 0x167c67fc7c70ee2 0xd241b68cfc9a03))) (q (q (w 0x1c4c3b583950726 0x25b4453856119d2 0x33fc68084731232 0x33c2674c68d127a) (w 0x33a465387690e22 0x25b4453868d127a 0x33a64b08ce71232 0x229c3468cf31279)) (q (w 0x339e673891912da 0x2a241294ce999d2 0x33a447c4cf18726 0x33ce32585ea99d3) (w 0x15b44ba4cfd87f6 0x17d447c8ce719fa 0x17f449685f912d2 0x339e4a58ce912c2)))) (q (q (q (w 0x13fa674cba309f9 0x33fe1fe8cfd829a 0x209c25983cd0861 0x13e427f858700a2) (w 0x1b02680c3fd18f6 0x1dc41c74d038f46 0x2a86550859e9a0b 0xe3a683c2370bbd)) (q (w 0x8c41284d0999f6 0x134a686c3251a17 0x1dac1c74d0f8992 0x26c435a4d118e26) (w 0xe4c4ff86b49a27 0x345e38c8cae9a2b 0x309a68cc3711a29 0x22a41be8a23029a))) (q (q (w 0x1c640b04d1b8d9e 0x1b3c4c586c09a3b 0x252c1248d1a9a3f 0x106a673cce712ea) (w 0x2ada68dc7150f0e 0x264455bc28b050e 0x262c35f4d21933e 0x105a691c6cf05de)) (q (w 0x2cf41284d258786 0x34a62b68ce69a4f 0xc64191820d1a15 0x58c0b080f10262) (w 0x1f1c19a87190e82 0x1d22685c5991566 0x1ba4319837306ea 0x26c463986a30d66))))))))) (q (q (q (q (q (q (q (q (w 0x1efc3de8719133e 0x229c34c85990f8e 0x1a3449e891912da 0x342e34c8d0a9a57) (w 0xe82696c7d70bbd 0x34aa697c33506ce 0x34ae4b0807100d2 0xc8426983671319)) (q (w 0x58435181310b8a 0x1c644f1899f1362 0x16643e387bf0f7a 0x342c346893d0d32) (w 0x209a685c9611a56 0x342a695c4a90966 0x339e0e58ce71a52 0x260a540ca81159d))) (q (q (w 0x1a1c6734d0b98da 0x34a61c2831e99cf 0x34c61c78b350ed1 0x2b8a5f2cbe502c5) (w 0x32bc3714d338262 0x174a644cc8918e6 0x34d610883490c66 0x15b469bc6991565)) (q (w 0x34ee3638c1c9a73 0xe3a569c34b15a5 0x157c3a84ae995d2 0x157c3c84d3d8ad2) (w 0x2a241c54d3f8ad2 0x328c59e85ce9513 0x1ef2651c201040e 0x26c44c14d139a26)))) (q (q (q (w 0x27b64f685989a83 0xc8a5a9cb5302c1 0x1dac118871315f6 0xa0a57dc39319e2) (w 0x16526a1c2ef05c6 0xbe41d44a9f953e 0xfdc1fe8ce49a8b 0x351e14f863c99cb)) (q (w 0x12d46a4c3d10871 0x353634d86a29a97 0x10d24e8c9d10729 0x2d22513ca2707c2) (w 0x23c6a54b498e26 0x20c26084369a97 0x10dc017842e9a9f 0x354e1f0842e9aa3))) (q (q (w 0x16646aac9e509ad 0x35664d886b09aaf 0x13ea6adc9eb0b31 0x1f7a6aec3fd029a) (w 0x275c3574d5f8e32 0x1a643574d618b32 0x35963288aea9ac7 0x1daa68cc56d1a31)) (q (w 0x275c4c147d98fb2 0x333603b8ccc9acf 0x172a6b4c2cf19a1 0x16726b5c3bd0c62) (w 0x16726b6c4970ad6 0x1ddc3f34cb5996a 0x26221e5c6350796 0x267c4f18631078a))))) (q (q (q (q (w 0x11d423885da8eef 0x1fa43244475996a 0x38c01480e08c93 0x32d611e831e9313) (w 0x5726b7c62f0d55 0x161c27c4d718e22 0x86e147821a9ae7 0x1372147c6071239)) (q (w 0x17b248ec3c70206 0xe6e35685eb0736 0x101a6bac3450d49 0x10122f1c5e30916) (w 0x35de02f848909ee 0x1a5a6bcc0ed0321 0x35f630c8d7b8daa 0x16626bfc51d1409))) (q (q (w 0x127c2cd4d8183ba 0x361625385b89b07 0x15e24880570191 0x2e926c3c4890811) (w 0x2e96368898b06b6 0x2f7633a867b17b9 0x28d26c4ca4309b5 0x2f7435485cb0cee)) (q (w 0x28d63258d228d53 0x305a6c5c055080d 0x18dc3394c1780a6 0x26864d0859a9b1b) (w 0x363e191805302f1 0x36462cc89d509d1 0x29ca6c9c14909f9 0x204a6cac56d0d32)))) (q (q (q (w 0xd3c4c186991562 0x365e33b8ab29563 0x1efc4f18ac7069e 0x22c0be4d998b32) (w 0x367636386969b37 0x2ec26cfc14909fd 0x101a60dc35f1836 0x183c34b4da18912)) (q (w 0x5dc028817c9b47 0x2acc33b8d909b4b 0x25dc63485da9b4f 0x2b443554da987d2) (w 0x2f0e5e1897695a3 0x17b26d5c99b1309 0x16726d6c5eb02ae 0x2b226d7c1d10ace))) (q (q (w 0x1b026d8c9771396 0xb146144db38d8e 0x18bc24a866e9853 0x31661df8c589b6b) (w 0x91a6dbc3e909d9 0xc846148db980ba 0x36ee1be8b57181e 0x36f636084f30641)) (q (w 0x2afc2cc4dbf86fa 0x1a5c342852c957f 0x13b44ee85da9b83 0x37164ee85de9b87) (w 0x17dc6e3c3bf146d 0xb8c1d04dc98b7a 0x373636586c09b97 0x2e1e4cd8a4b170d)))))) (q (q (q (q (q (w 0x106215bc2b7048d 0x12f43394dcf8f02 0x374e5f384d89ba3 0x13726eac55b1309) (w 0x13346c84dd7877e 0x32941ca4dd98aba 0x12f42dc4ca58692 0x135a6eec50b1bb7)) (q (w 0x334c3ae4ddf8a6e 0x31726f0c31119a7 0x2d440ae4c5d83ae 0x378e07f81d716a3) (w 0x167a543c091150d 0x182c2034de583ae 0x1c640ae4de78c3e 0x37ae07e815c9bd3))) (q (q (w 0xc426f6c5651b01 0x7146c84def945a 0x16c26f9c5671be3 0x13826fac4bd0a16) (w 0x16da095c12b07a6 0x24c4244df78986 0x37e61a58a809093 0x1b0a05dc0bb134d)) (q (w 0xc424d3c6510b0a 0x2740bc4dfb8216 0xfec25e8d509bfb 0x354e6a88d529bff) (w 0xece1d983ad1579 0x1f4a700c4ad0b71 0x122427f4e038dee 0x7dc0bb4e0589fa)))) (q (q (q (w 0xbdc1344e078a4e 0x382e16a83929c13 0x1a5a706c787082d 0x2a92707c5270dae) (w 0x22ca708c7dd15e6 0x7240b04e138c36 0x13e402f84fc9c2b 0x386625b85ba9c2f)) (q (w 0x16c21cdc64b0735 0x1dc0b04e1b8ab6 0xf8425484389c3b 0x38860de85989c3f) (w 0x3772711c4950b29 0x7241c74ddd8b06 0x50c08a80ee9c4b 0x38a62c185b09c4f))) (q (q (w 0x16e2715c3350345 0x186c34b4e2d83ee 0x2de634c8b789c5f 0xc3a718ca9d0ed5) (w 0x276435a4e33868a 0x38d605b80e493b3 0x12a43384e378976 0x38ee10685d49c73)) (q (w 0xe3a310c2490c41 0x21c0ba4e3d83ba 0x39062b385989c7f 0xc92721c40709f1) (w 0x266c5494e4586ce 0x391e12082669527 0x514724c08702f5 0x393634189189c97))))) (q (q (q (q (w 0x5da6c7c1451b1d 0x18e42ea4e4f83d6 0x1a1464b89009ca3 0xec41d78a930f3e) (w 0xc72729c9191527 0x5241904e5586fa 0x1efc71184389caf 0x91c4f1861f013a)) (q (w 0x2ef40ab8c97080e 0x13f427f855b0912 0x395c15f85150292 0x240472989051232) (w 0x394c48281490646 0x394e34289189c47 0xec426c4e239c46 0xecc7094e59875a))) (q (q (w 0x219a1d9c5f5121a 0x3c4085817703d6 0x23f2709c5271cb2 0x5f45ff8063082e) (w 0x39661d683af03d6 0xeb41d8810b09b5 0x219c08e8e589cb7 0x5140a083ab1cb6)) (q (w 0x1f445798a431c26 0x242429385f50766 0x1a1c4668e4d1c46 0x149c5e986851202) (w 0xece48c8e231212 0x5e2433c2410645 0x367a709c02f006a 0x110c2c64e2380aa)))) (q (q (q (w 0x1a5c1f086b91c9b 0x10741fb86830d0a 0x384c5d0832109fa 0x26c42f4441d8292) (w 0xd9c164838c9cb3 0x396634c8e589cb7 0x3976709868307bd 0x149c53d8e530766)) (q (w 0xec41d78a931212 0x1eb44f18c9694f7 0x29ee729890114f6 0x24140a485151cb9) (w 0x29ee72983b314f6 0x384c20e8a210755 0x2f1c1d985290292 0x2f1c53d43b394f6))) (q (q (w 0xecc5498904883b 0x5ea1d9c41d1212 0x2416292841d813a 0x246253dc1bd02f5) (w 0x160c35e43b38766 0x325e2c28ce29527 0xcca0c4c18901dd 0xd141c74e53830e)) (q (w 0x397e04784309cbb 0x1b3422084ab1ac9 0x44c08e87929acb 0x154405b81a09cc3) (w 0x281e16d8a069cc7 0x10e424580550811 0x137c1f04e65885e 0x92c20b44df806a))))))) (q (q (q (q (q (q (w 0x268a125cc4307d2 0xac411c4e678d32 0x3582734c5db0bbe 0x4343754e6b8d32) (w 0x4c3dc4e6d81f6 0x39be42c8009001e 0x37aa738c7a30d7d 0x201c1884deb837e)) (q (w 0x1a641a786a6900f 0x39d61a686a69ce7 0x39de25081cf0b39 0x5cc0bb80990a55) (w 0x52428784fa9cf3 0x39f630089e89cf7 0xdf43688c1b0745 0x9c413d83629837))) (q (q (w 0x39fe36388aa86c7 0x38ce10082051c65 0x27be440834513de 0x22140e883710d0e) (w 0x11740564e818daa 0x39fe7408e7e9d07 0x39fe73f86d3112d 0x356e7198d5b0eb9)) (q (w 0x1fda740c4c71b21 0x277427647f7898e 0x2aca742c3e91886 0x90418f4e878696) (w 0x3446688815c9d13 0x3a2e03d83e91329 0x2f3265ac37b1969 0x53450945e78bce)))) (q (q (q (w 0x3a3e34388a69d1b 0x804748c3bf0b9d 0x17941234e93840e 0x8fc0a283228bcb) (w 0x8fc076814e9d2b 0xe3a74bc31f0666 0x71463a4e998386 0x38a74ec56d1d37)) (q (w 0x13a274fc4c303ea 0x1d40b149fb93f6 0x3a8e711817a9d43 0x992752c64b0d7d) (w 0x15943574ea7843a 0x12842cf4ea98d32 0x3ab60e981629d57 0x101252cc37d14b1))) (q (q (w 0x5ca757c5ed0916 0x229a758c145010a 0x2202759c88f0d0a 0x390275ace8f1c66) (w 0x194471c4eb78396 0x3ae610f826a9c73 0xd9c1be8c231155 0x3af6342888e9d77)) (q (w 0x1a6444f839b1155 0x1e7c52587f51886 0x14a444d888b1592 0x81410186970d06) (w 0x3afe75984c7040e 0x227c6218a4d1d25 0x183c301888b1136 0x3afc2fa82030c32))))) (q (q (q (q (w 0x229a101c8a71d66 0x135a101c2031cfe 0x375244fc75d1486 0x1b2c19086c10262) (w 0x1fd434c88ab1d76 0x81c102899b1362 0xd144428eb3098e 0x1bdc18a8e8f1102)) (q (w 0x81426b87a90f3e 0x220408284c70402 0x3acc101883d1d1e 0x14945064203914e) (w 0x263e292898e941b 0x5dc0b9809d0a55 0x107e078841e9cff 0x2ae2759c4830b75))) (q (q (w 0x330666084710cee 0x27ba1cdc6030735 0x356c44b49ef9d1e 0xd9c360855b0b06) (w 0x2204101889313de 0x143434b49ef9d1e 0x3aee10188931ab7 0x3aec44b81d113dd)) (q (w 0x3a4c7018eb493df 0x223c2fa86191116 0x3ad6341889b0d0a 0x27be75a86c713dd) (w 0x2b3a749c5fd1d25 0xd1471986f7101a 0x27bc4558e8f1102 0x6f424a8a389157)))) (q (q (q (w 0xcd431783a90ce6 0x1bdc60283150ba2 0x4146eb87a90f4a 0x225c41e888b077e) (w 0x143428a85111136 0x1a1434b888f0d06 0x80410282f50c36 0x224c7478881040e)) (q (w 0x22ac44286d50406 0x17f403d8ca28403 0x226c41e888b077e 0x1a5c34185150a22) (w 0x221436a82031126 0x816100887d1156 0x81e7478b611101 0x20f42e8c5151799))) (q (q (w 0x3a4c3e986f7040e 0x1864301889b1116 0x80c44982050c1e 0x80675e820110fa) (w 0x5da101c09102f9 0x50c4fa42058292 0x1216242865a840f 0x27d241ec66b0ce6)) (q (w 0x130c2dc487d8a26 0x143c0bb488183ea 0x80610088a6910b 0x137a1d9c3b3108d) (w 0x144c10344df88ca 0x20062928800840f 0x2122423c6cd1215 0x7bc73148498a4a)))))) (q (q (q (q (q (w 0x223e0e68d689117 0x31fa449c44b1ac9 0x77456948978bfa 0x229e2828d009137) (w 0x306a455c1d11a31 0x424487490b83d2 0x10d401a8a26921f 0x231c044891a93df)) (q (w 0x2d8607584fe95a7 0x212a55ec5bd1579 0x36a2553cbaf154e 0x1af25d7c7d70f5a) (w 0x134a60dc6570b0a 0x31fe26383bf1732 0xc5a651c6cd1bed 0x27246214a2d945a))) (q (q (w 0x301412585ce9393 0x1e7c3d28a4b0f0e 0x92e2de84c71592 0x3406267813509d5) (w 0xb246da4d1987d2 0xc4c70185ce9acb 0x16dc25e85309ad3 0x26a44c24da98b6a)) (q (w 0x2cb2719c15d1bef 0x176a596c6790cfe 0x3a3e2de8e6387d2 0x16c2661c95f1985) (w 0x8e2749c4bd0a2e 0x4d4274403f807e 0x153c0f885ba8473 0x3ad636c84bd0a2e)))) (q (q (q (w 0x4ba75dc6050869 0x2aa275ec00b0006 0x2614273813507de 0xfa42754aa98402) (w 0x278c57e84d29d7f 0x9c3af4afd933e 0x278c26b84d30d4e 0x43a3afc201133e)) (q (w 0x43e10086dd0e1a 0x5da6cdc1231b35 0x3a12760c143022a 0x7dc0be4ec38262) (w 0x159c4a64ec58a36 0x27542764ec78ada 0x7140e7881c93ab 0x2400987ec9d93))) (q (q (w 0x16d2765c835001e 0x160c2804eb39d66 0x12dc2a885b69d9b 0x3b461a486a69d9f) (w 0x1aba72fc3d31cbd 0x13a2769c69f0ade 0x385276ac1390ae2 0x8045c74e158272)) (q (w 0xd461008350971f 0x2f0260fc201183d 0x8044084bc18402 0x2c861008b209023) (w 0x1b72467c201119d 0x80400046dd8402 0x1b8610086e08003 0x1baa62bc20118ad))))) (q (q (q (q (w 0x80437146eb8402 0x1ba610086e88dc7 0x1d2a3a4c2010e91 0x8043a3474b8402) (w 0x1b9e10086e68e8f 0x23fa137c20104dd 0x80465848ff8402 0x28461008a109963)) (q (w 0xb6267ac20119e9 0x80464442d98402 0x1dee100877a9913 0x39b2403c201100d) (w 0x14fc2c542018402 0x3b5e24a86729cdb 0x252a712c3711c49 0x213a76cc85b0a12))) (q (q (w 0x3b6676c85070a42 0x3b6e042823f04d1 0x3b7649885151099 0x3b7e089811d1235) (w 0x1d222c6c53f0b19 0x4fc2744ee18dd2 0x3b7676c8edc9dc7 0x17b2557c56d155d)) (q (w 0x22ea300c2410c02 0x10fa772c943042a 0x341440c4ee78402 0x7441b88aaf1a0b) (w 0xa7c14a866c955f 0x1f436e86fc9dd3 0x1bf62b28c7480fb 0x1eea6e3c5bd1b8d)))) (q (q (q (w 0x25540098009001e 0x1a04183810e9dd7 0x6542e080e90092 0x1a8c2738985004e) (w 0x2a5c26b84d30d4e 0x204c40a89e3133e 0xecc34c8e6b1d52 0x10fa0cac565098e)) (q (w 0x12423885c18dd6 0x165401383c501d2 0x135c26984e7130a 0x205c4f18a9713d6) (w 0x15942638813102a 0x125c1f284129ddb 0x2ee65d88bb89ddf 0x19f418a85c317b9))) (q (q (w 0x2f760f683a48b87 0xc4a778c14b09f9 0x301455e4ef3842a 0x3bd66eb83bf0f4a) (w 0x99277bc6311421 0x21b277cc269005a 0x3bf60828efb81fa 0x3bfe0fb850f0b75)) (q (w 0x3c065bf8679163d 0x36a5dfcbbf0b95 0x3c0e0458c610162 0x724782c1391c65) (w 0x3c2609b86e29e0f 0x1e42087c0e9021d 0x1bea785c5630aba 0x1bee4cf8a2b0216)))))))) (q (q (q (q (q (q (q (w 0x17026fdc3431bf5 0x147c2704f0d8776 0x10c2787c3d3024a 0x3c461e984e10056) (w 0x25cc2bc813909d1 0x3c4e3cf899b06fa 0xefc78ac68312bd 0x39bc0828f1309b2)) (q (w 0x111429185271256 0x3c4e263844f0896 0x18b478bc6031b59 0x143478989489e33) (w 0x24ea789cf1912aa 0x237c7898f198d0a 0x3c4e1cc8bc90d0e 0x231278dc67d15a9))) (q (q (w 0x5244334f1d85ea 0x3c862ea895e9e3f 0x952791c5ff0bd9 0x3c4c4b74f25842a) (w 0x17b403085ea9e27 0x1dcc1f94f278c5a 0x52419143f38f22 0x3ca6343896e8ee7)) (q (w 0x5f2751c1471d45 0x1142795c17b01d6 0x91a228c141028a 0x5ec191805304c2) (w 0x9f44b7869708a2 0x9867898399072e 0x330c10a87f717c5 0x111434286831276)))) (q (q (q (w 0x4c44b7844f0896 0x1a5c4b74451980e 0x5244a48f1d08a2 0x237c78989670732) (w 0xe5c1308c071e52 0x18b417c84c484c3 0x149c315844b088a 0x25bc13083990a52)) (q (w 0x330c2508c7e872f 0x24ec775894900f2 0x149c28a8be30c1e 0x3b2c462896f0a42) (w 0x112c22282f905ea 0xe5c2fa8261089e 0x260c2b98bc084c3 0xa441e283978d62))) (q (q (w 0x17344b9867905fa 0xdf459f8317157a 0x1cdc51589911362 0x85408282550e72) (w 0x1a1c34288df1276 0xbd476588c500ea 0xd9c48982c905f2 0x112c22782611cde)) (q (w 0x3c4c4b385bd088a 0x17e478e426192de 0x3c54789896704c2 0x71c0b0426192de) (w 0x1116082815e8733 0x5ea228c6cb0d7d 0x36e419044c58292 0x98413e8913863e))))) (q (q (q (q (w 0x49476242618bae 0x36e6092817c9987 0x1a5a130c2f504c1 0x9844b38e6f8c12) (w 0x3b2e0fc85ba9d8b 0x3bae130860312cd 0x2554789c6d71ab5 0x17ac7938dad080a)) (q (w 0x259c225862d1dd6 0x148c7624eeb84c2 0x18246d689550dae 0x9844b3862d1dd6) (w 0x33b63a58cec84c3 0x2d6619283e316b1 0x5ca130c26112dd 0x1745e74ec5823a))) (q (q (w 0x50c08b8178979f 0x1b4c26186689dd7 0x18ac3168dad12aa 0xee41df8f209e2b) (w 0x44c1db4f1d8c56 0x3c860f38175023a 0x9dc17d8f1512dd 0x385278ac27d04c2)) (q (w 0x180c4b74f2780f6 0x153c2db4f159e2a 0x79417b88349e5b 0x245e3168916906b) (w 0x3cbe28685230809 0x245e78a8607122d 0x2a4a41ac83512a9 0x156c54a4a938c5a)))) (q (q (q (w 0xe343b789eb1e2b 0x1af446f8367068a 0xb2431686870d7e 0x25bc363826111ee) (w 0x21640828f069e63 0x156c4a486970a4e 0x1af4549893b11be 0x255436486850d0e)) (q (w 0x98447b862d1e62 0x1b2434b4f0792de 0xcdc1a0874a9e63 0xa0413e8d289e67) (w 0x3cd636989549a53 0x34a61308f071a51 0x3c1e17e82ff1641 0x390a69fc6e31a7d))) (q (q (w 0xd245084e439c2e 0x3ce61df8abc9e6f 0x113c22581490b15 0x2f0e1f48bc2889f) (w 0x18b435e844f0645 0x1a1c46f4f3b8b22 0x2ab412a82151e7b 0x1ec4af82c90ed6)) (q (w 0x23dc16481e30726 0x216279fc36704c2 0x183c35f8f3f1e76 0x3cee69485f50c5a) (w 0x25ba79fc1e30725 0x2f8c4b74f3b9e76 0x25ba79dcd291e76 0x34a479d88c50c36)))))) (q (q (q (q (q (w 0x113e22786c49e77 0x3cee69486671e75 0x26127a0c6671a51 0x1eac79c4f438272) (w 0x1a1c26388df09ce 0x25241f486851276 0x72409c89928f57 0x2f8c3d5895e9e8b)) (q (w 0x156c30d88c50c1e 0x3d04549896f0d7a 0x259c3168f3b12aa 0x2a4e69485f5122e) (w 0x17d427185790f55 0x257c4628a9312e6 0x259c6948be30c1e 0x52418e47ab922e))) (q (q (w 0x2a4c14083851e77 0x1eac4a4826104fa 0x264479c8f188f57 0xb2410a82550e72) (w 0x257c2fa891712ce 0x1eac42c807b0c1e 0x3cf46948be3118a 0x5d23d5cd290c36)) (q (w 0x25ba549c4ff1b16 0x96c12347ab8f56 0x18467e425b80a6 0x266c5258bc29a53) (w 0x362e03084069787 0x98447b85271069 0x2f44495483592de 0x5ec4f780f10262)))) (q (q (q (w 0x102441a868302fa 0x96c4b3844b1292 0x24ec11f827d122e 0x25bc3d5825d0d0a) (w 0x14542624835837a 0x245c12d81bd106a 0x20d63d5896f04fa 0xc8427e86b90709)) (q (w 0x98414081490a2a 0x310a140c96f04fa 0xd9c49583910fb2 0xb240bc832113de) (w 0x9f412d823112ce 0x10244a488350d0a 0x112c48b823f0502 0x9741a2868312be))) (q (q (w 0x3ca446f896f0f56 0x113a12dc26111ee 0xc6c61c89731e62 0xb24316834504b6) (w 0x1eac12e826111ee 0x20d44b78f2911be 0xe5212dc2811292 0x1a4412d42818616)) (q (w 0x319c4b9425b92de 0x1e7c4cd8b6b12ee 0x131c1f48f1d09a6 0x255449d89491256) (w 0x149c29085150a52 0x259c316825b0d2e 0x95c12e896f122e 0x2c5449d42578f56))))) (q (q (q (q (w 0x25bc13088f70d0a 0x95c42c8f2911be 0x3ce459e824e84af 0x17d43078be312be) (w 0x8c448b89670592 0x95c462896f0f56 0x98458a88f684b7 0x25cc557895484bb)) (q (w 0x25bc1a286c70da6 0x92a225c26111ee 0x257c78e844f8bf6 0x1454341892b1292) (w 0x112c33486970982 0x8a412d825d10b2 0x259c315862d0606 0x98413b82fb118a))) (q (q (w 0x9f412b82470006 0x3cf44b789170f56 0x95e4b78f1912de 0x95c315862d0cd5) (w 0x95a12dc6d504af 0xd14557425d8d8e 0x25cc12d88f704c3 0x3cd434388df04ba)) (q (w 0x266c75f425784ae 0x976106826a84b7 0x39a413bc6e90e65 0xbee301825684fb) (w 0x25240828bcd10b1 0xefc462824b1dea 0x95c2fa8be30c36 0x237c49d82fb12ce)))) (q (q (q (w 0x95c34386850d26 0x92c307895e8497 0x15942ca424b84ae 0xbee26384d284af) (w 0x104a225c105147d 0x5da315c5cb1672 0x27b41ca462d8242 0x1eae57f8ac88d27)) (q (w 0x85418747d98d46 0x216602d8406906b 0x1362462c3bf18b5 0x18c12e48df877e) (w 0x172a12ec41b0b9e 0x170210dc5cf0436 0xbf418745cb81e6 0x15a432086ae91ef))) (q (q (w 0x4141df8a3e922f 0x24ee1df8d0e9257 0xfa4266856f09cd 0x1f8637387e09293) (w 0x33d24aacb210bbd 0x33d41ca495f8dd2 0x844168825492cf 0x1d363a684a492e7)) (q (w 0x85e10b83c70b9d 0x1d3a4f6c49d0b3d 0xb5c039806b0dc2 0x92e125896e85af) (w 0x1baa3a7c4bf0b65 0x10124b7c1350276 0x78c72e4a3f80be 0x2ce636886c295ff))))))) (q (q (q (q (q (q (w 0x138257ec4c715f9 0x27445a402f805e 0x2cf6261866e916b 0x3b125b5c6750bb9) (w 0xad42ee4be38122 0x4940bc4c67855e 0x3b162898dfc9cbb 0x2782316c1e90c59)) (q (w 0x3bd656489e1877e 0x13aa78cc10d0dc5 0x3c764b786eb07e2 0x1fd2794c3c509a5) (w 0x1be6314826d0df2 0x11f655483ef08f9 0x15d4273847b1ac5 0x1be423e87909553))) (q (q (w 0x266c26380010dc6 0x1b3436140019496 0x1be631986a488fb 0x94412a82a90475) (w 0x3cd602582509e63 0x3cf610a8343062d 0x18d2180c6e90601 0xd2437c4ed19da2)) (q (w 0x36a63668da88df3 0x92c191820b1879 0x3d1e67a838a9e83 0x312a7a4c605085d) (w 0xd746254f4b86c2 0x8d45084f4d823e 0x337c3a34f4f87de 0x3d360f48f4c99bf)))) (q (q (q (w 0xa0a7a8c2450bdd 0xc8c1bb837b0416 0x1fd27a9c24b0642 0x3cc27aac6290c4e) (w 0xb343a34f318e5e 0x1a863508c84859b 0x11ec642c69f087d 0x10ba7abc6b50d66)) (q (w 0x3d6629284bd0c22 0x2832679c5ff19e5 0xb4c1664f5b83d6 0xb4e19e88f6859b) (w 0x23de1b4836d0e8d 0x8ee1c6836d0475 0x2b5a252c7790949 0x2174456887b03d2))) (q (q (w 0x14946ed47798496 0x13ac0208f349ebb 0x4fc2754f35827e 0x3d8659085dc9ebf) (w 0x18d27b1c20b063d 0x3c8a7b2c6ab08b6 0x1b420b4f238c96 0xfac7af4f6787d6)) (q (w 0x7dc5d283a29ebf 0x92c4c54ba58496 0xa0e12582829317 0x1d6252ac24b14a9) (w 0x92c59947598496 0xd5612583549667 0x2baa5d8c24b1761 0x92c5ea4aeb8496))))) (q (q (q (q (w 0x30061258c0097ab 0x28a25ebc24b17ad 0x92c3d14a298496 0x2ed61258bb48f47) (w 0x244261ec24b1879 0x92c00449118496 0x2b961258ae48013 0x31825c5c24b1715)) (q (w 0x92c0074c618496 0x4e1258012801f 0x347a691c24b1a45 0x92c6a14d1f8496) (w 0x28d61258a349a87 0x339256bc24b15ad 0x92c6814ce58496 0x242e125890a9a07))) (q (q (w 0x281a738c24b1ce1 0x92c5dc4a078496 0x92e1258f029773 0x21c2781c3550631) (w 0x2f5a7b4c1e903ee 0x243e24bd78db2 0xecc09f810e9ed7 0xd4e37383529edb)) (q (w 0x303a7b7c2231e05 0x3b9c26b4f718416 0x3dce4f18ac89dcf 0xe9c1d4835f1315) (w 0x272c75f4f7585ea 0x3dde1be83a69397 0x3de604e861d1789 0x3daa7bdc06316bd)))) (q (q (q (w 0x3df60098f6b801e 0x394630982211ca1 0x3dfe00480130ef9 0xea41d18377140d) (w 0x3e0e2de85cc9f03 0x3a5e61e8e970505 0xe2656ccad1cd1 0xd143554f85815e)) (q (w 0x3e2633c830e9f0f 0x3e2e19b83410e91 0x235a7c6c34b10c1 0x1a9a7c7c851020a) (w 0x149445a4f899f12 0x3de62928f78916b 0x210a7c8c5bd0b9d 0x3e4e57c883b0216))) (q (q (w 0x23647cac10510a5 0x3e660f788229f2f 0x98a7a5c68b1e95 0xc8a7cdc21d05d6) (w 0x1e8a5c1c20b1706 0x3e6e028831f1f36 0xe0c3d18b331439 0x3e760e6881a943b)) (q (w 0x3e7e04e852502f1 0x235a7bac6d11ee9 0x1940b04fa18ace 0x2ebe4f18bae80cb) (w 0x3e8e089811d0f75 0x3e9616f82eb0505 0x3dd27d3c1391bd5 0x8747a94f7583e2)))))) (q (q (q (q (q (w 0x16f47344fa98632 0x3eae0988bac9cd3 0x3a5a7d6c1391759 0xdf41d082db05ce) (w 0x3ebe24586bc9d2f 0x5da7d8c4090912 0x220c7ba4fb38226 0x1d4a7dac8d71196)) (q (w 0x18743384fb78d36 0x7d440e4fb9897a 0x3c7bf4fbb83d6 0x3ef61bb82829eff) (w 0x54e2b281530b31 0x2efa7dec37b1f79 0x149471f4fbf8c5e 0x3c361e08f0c9c7f))) (q (q (w 0x3f0607a81030dd5 0x3ca27e1c2b50c8d 0x12ac2db4f2993c6 0x3f1e36c8ad69f8b) (w 0x3b8264acc950719 0x139a7e4c0fb021a 0x9925e5c3e91796 0x1e427e5cef9045e)) (q (w 0x12a432d47318e62 0x3f3e0f88fc69f9b 0x3e045ea82db1761 0x2f6a7e9c1e91fa3) (w 0x25825edcac7069e 0xd2c3458acf0f56 0x149c4e3887911c2 0x1a1c4544fd582a2)))) (q (q (q (w 0x27746214fd79106 0x2f1c4684fd99d7e 0x3abe75785ee9fb7 0x3fc42d4fdd8c16) (w 0x3b41994fdf90f2 0x260410e891b0506 0x8f411f8b330632 0x25d450e8321063e)) (q (w 0x24527f1c6871fc3 0x3f960f58527150e 0x239c4dc89dd1d7d 0x17ba4eec40b11b6) (w 0x27743058fdd177a 0x277a7f3c4e30816 0x18fc7f34fe98a46 0x1b0435e88d90636))) (q (q (w 0x234426381310d06 0x3f9e47086c91fd2 0x3fae0f5852702ed 0xc8c46d82311fb1) (w 0x3fac421813910ce 0x1a0c46c8fe71fdb 0x238c3648fe911a2 0x131c7eb8fe311c2)) (q (w 0x3fbc7f18fa09fdf 0x1e8a7f8c55b1fae 0x3fce18f8263052e 0xc6c7fac6cd0d81) (w 0x24411183191fe6 0x2cd43eb4ff790d2 0x25a41188c43077e 0x3e7c4338323125a))))) (q (q (q (q (w 0x25847ef834b1fee 0x3c4345897510f2 0x159c4ab4ff78d0e 0x3fe62ad8ff70d0e) (w 0x5e434b825f0645 0x3c436485271fce 0x238c7d08f9311c2 0x156c2bc8ff11ff2)) (q (w 0x25a27d0c0f11fae 0xf1c01289911f22 0x4e47b6881310ce 0x131c62385e90262) (w 0x1a640c9868b12c2 0x3a419c875e9fe3 0x364455986430f7e 0x1a642638e6b0b32))) (q (q (w 0x311a3afc38907e2 0x3f540bc4ff98262 0x24b41df8bcb00c6 0x219c4b485911f3e) (w 0x1a2c4b084c71ff2 0x1bac1b88f569fab 0x279c0248f291362 0x37b46c887bf0f7a)) (q (w 0x3f5473f8957037a 0x3f7c08480f91ff2 0x24644b08ff110f2 0x3e8426384e309a2) (w 0x311a6f6c0f10d16 0x3f560988f57898e 0x139a6f6c6871bd9 0x20545e38a9711ce)))) (q (q (q (w 0x219c19083671306 0x23847d084c71faa 0x297c4214ff19bda 0x239c3af81bd03c6) (w 0xe2446680f111b6 0x3fee30589e88ebf 0x1d7e1c483e30ebe 0x2b144f581531309)) (q (w 0x3fc43af88d682a7 0x1d7e6f688e11f42 0x37b625883d10861 0x10247ec892d138e) (w 0x3fcc118824112d2 0x51404882230632 0x1644271813110d2 0x2b227f8c68b12c2))) (q (q (w 0x1ae449685bd175e 0x219c1908f9f12d2 0x15fc07f88271fe2 0x258443c8fdf0b0a) (w 0x1a2c263868712ea 0x21a461e4baf81e2 0x2ebe5d78ff69fe3 0x1bac4b48979087d)) (q (w 0x1a9c34d8ee31222 0x1efc4cf89190696 0x7742cc87bd1336 0x2b241e2892d013a) (w 0x16643df89e309a6 0x255c08480f903ba 0x25d44b088791fbe 0x2ebc343868b098e)))))))))) (q (q (q (q (q (w 0xfa07cc0f11fc6 0x2f2c158806b04ee 0x233446d89dd1fb2 0x210c07a81031ff6) (w 0x131c0988fe51aee 0x3fb446888e10492 0x234447080f1098e 0x1b2446c8fe9159a)) (q (w 0x23840788fef0d06 0xe6c46d403f91c6 0x2ebe0e88d9093bb 0x37f26bbc4c70262) (w 0x1ef45e188d11412 0xc8c54a88db0462 0x3c46bbcd7710ce 0x3d0a6fec03f11ae))) (q (q (w 0x3d0e2cc87bd1336 0x235c6fe884303c6 0x3e843af80f9007e 0x149c717403f9fae) (w 0x37f67c988e10d92 0x3e4c6fe8d7711ad 0x1d7c07c88e3007e 0xfe0788fd71f42)) (q (w 0x8fc1418e53029d 0x260c1b3831f047a 0x21a44c28ac5102e 0x260410e8f530262) (w 0x3e6271835d0632 0x37c23afc1f717ad 0x8747814d778262 0x255c6bb8f53185a)))) (q (q (q (w 0x3e443c8fdf0ebe 0x15e407884c711f2 0x381a3afcfd70d0e 0xb0477c4df19fca) (w 0x2f5407284870d2a 0x208c17980af01b6 0x2a1c4cd87bd1cee 0x4c448a89850122)) (q (w 0x1b545ea469583d2 0x235c34a8f5305ce 0x7a452f88d11be2 0x1b5c7e846958af2) (w 0xa441a94df183e2 0x1a8c19382b506a7 0x1a644c18d630d4e 0x235c0a9880b102e))) (q (q (w 0x15e434a88431be2 0x54e46580f10326 0x149c0fb82031229 0x27ac63846959c0e) (w 0x260c40b8eed038a 0x1a0c19088d906ce 0x1a5446b8d77119a 0x54c4318f930af2)) (q (w 0x131c3af88e11196 0x3dba0a9c0f11fae 0x288c6078869047a 0x25d47f088f91fbe) (w 0x32d41aa475f81e2 0x1d7e343875e98e3 0x7a442185671e85 0x1b2c7da8fd1037a))))) (q (q (q (q (w 0x288a6fec8cb11c6 0x1a5446b85671aee 0x232c6fe88631f26 0x54c3af88e111c6) (w 0x131c0788fd7007e 0x18c1df8bca807f 0x263c0b9892d0af2 0x1a2c4b084c703d6)) (q (w 0x1bf20a9c86712d2 0x255c73f81bd06e2 0x138c2688ff902a6 0x4e46234153898e) (w 0x54c3afc85b0d2b 0xc8a0a9c03f098e 0x4a448d823f1faa 0x21e20a9c1530232))) (q (q (w 0x284c48d498f986e 0x54e0a9898e9427 0x246c11f8f9b0645 0x22a47f081190252) (w 0x30ca5e5c15312ea 0x292c5d68c2f0ab6 0x90418d879f12d2 0x88c7f984d70462)) (q (w 0x131c09888690122 0xfbc5c74c339152 0x177c35582ad08ba 0xe440cc819d185e) (w 0x1dc438f8a4b1016 0x135c3d4879f1486 0x25a411883670b7a 0x219c1918321050a)))) (q (q (q (w 0x131c19a8c33187a 0x25840e188a91232 0x88c7f842ad8d16 0xc62619c8a9043a) (w 0xab66198879055a 0x48c08a88691425 0xfc400042ad855a 0x1aac0c0845d0032)) (q (w 0x202c0cc819d09d6 0x290c2b8871f1336 0x2d7c5d687a90f3e 0x16f4000c4c709ae) (w 0x1a2c4b0891912d2 0x3dec7f94c338262 0x90418f87a3043a 0x22a426381311866))) (q (q (w 0x4e40004d77866a 0x35dc43389690b7a 0x1a2c4b08919066a 0x1e8c7448c329aef) (w 0xc6410e834b187a 0x21e40ea88a91aee 0x3ac5cb812c9867 0x26bbc4e309a2)) (q (w 0x1a2c4b085bd0696 0x35dc43389690272 0xab442d81d51866 0x54c4ba8bcb10f2) (w 0xc03f1232 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5030485767080862629682336565305396),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(23,8117540287059636330629),(31,51081027056883904763297813),(38,124824173590529663033212935),(43,122607224676495),(50,10330320810210796642311),(62,178283314408939000453610389508),(93,544759511306622050728527675525),(124,337592179282503877812620858819208238784597),(135,163423802254450953630540414980),(149,8117540287063193264261),(171,1121523314164293729),(196,986374640124461203),(202,38387453511377586915811352),(220,14130629332913497522198),(256,15089819494550180372486),(257,7969754636150751002757),(258,972895727750684820),(259,1040449724912705683),(267,107598235323386772274356229),(269,7221260807318735326679160785797124),(276,810742502202318980),(277,1026915284316102788),(278,1026919682362613892),(279,1026919682631049348),(284,12617996332616565071891),(285,792370484953813609180878397446),(291,1035923583082487942),(293,3914965619491405717356738423931013),(295,89464348029142593159110694),(299,1585336894333050960),(301,15237474523479968129046),(302,484616593549198387544603745687694238883908),(304,69825498456117),(311,1769972931565568044),(315,1328598175166021636),(318,59485062437019034444379781391863300100),(320,96716463884617087231197205),(321,102266259734690),(327,17114652841),(347,1035925232349929606),(352,13825794191),(358,14610298719827592028177),(361,169328750534692),(363,12130544221903226470881691335905116169),(364,32038895664264827462058000),(381,186922815889476),(384,19949416080169151068422148),(386,10330361346455935041553),(390,148568824826192081376132628492),(405,124826092160020613624643610),(407,864795044384964763),(424,69786619946881769815988435559662125073),(425,269902967459890680502558244892),(426,869298644079460514),(433,105565801316527),(434,103915929854108),(452,4685909891720541683777),(459,7748194942240954458372908090081324),(460,1261021641035620360),(461,17114800359),(469,80273342496835),(473,548888),(474,887298196832829572),(475,896305396087570564),(484,11953868503918762827780),(485,32946918275626545650696196),(492,1026937276964864197),(493,954875284611965060),(494,1026932878649892996),(495,1026937276696404100),(496,1026937276964839556),(505,2150187984958800258232302042628102),(506,12027736550504854511622),(514,963883583378350214),(515,1035941177416278150),(516,1035945575865442438),(526,7969898756287098986646),(527,990910679572062229),(541,1513259508011958288),(542,1153061705292939440),(543,15053020595190753755202),(546,10330559516384411435016),(547,932334193106534532),(549,15384967400829514850329),(550,986377388634980484),(551,31133566489239492303028265),(552,1148554810150625470),(561,1153052362061488304),(570,886471457437845056170932953120),(574,1148548761964495038),(575,124825649582289029129879566),(578,1144045712428376238),(594,14942295089804420415504),(610,972895727750684808),(618,240188780588241035894852943892),(623,125359158239381),(632,118761685434463),(670,15827855906080488570906),(710,1144037465621504206),(736,262470492037476332790507159556),(737,762601593229577688674761875476),(741,17614096554156082120614521895129235460),(744,1121522765482229913),(745,36876222463396002239316004),(753,1076488417469587590),(754,633902377732167162103759954054),(755,1049457474862907545),(756,1720444884831887425),(768,130857387729065),(784,9150634525732254580777),(789,267426484283635819374929559620),(790,7969952812676565639318),(794,1639370194458083372),(798,130307430383788),(803,1648378493358686254),(804,1765480330611507246),(813,1144045712428351662),(832,1878068121400131634),(841,3579091724402780667936),(842,572004986935320601),(848,210015244501051),(852,940867074691396281538810707988),(878,1751936540138848260),(879,1906761925468508367274303178326035),(880,1769950938648330244),(881,1787965337157812228),(882,139654687866980),(883,1751958533056086060),(884,1823994134176776196),(885,1842008532686258180),(886,15385071003414905397316),(887,229252201357332),(888,62870636653085369849487502),(889,25501859891),(890,1720506462113882234),(891,3547445),(892,1711434935388610605),(893,1878047777884643357),(894,38386973832974676936359956),(897,3318029),(898,3350797),(899,3481873),(900,3514641),(901,3547409),(905,3449113),(907,3514649),(908,3547417),(909,31133049971391630768603165),(910,3514653),(911,3547421),(912,3383583),(914,99135754491495030840434705),(915,3547423),(917,3252517),(918,3350821),(920,10884056434532395089986),(922,3350823),(925,29319919505397767626555414),(926,3481897),(928,3547433),(929,14352044320389790793794),(930,14499618272979467206722),(931,1783483730447679532),(932,1819512527466643500),(933,1842030525603495980),(934,262472305868950137102397882384),(935,68010268698602296885641361),(936,14942340130748496445506),(937,15385134048311459332122),(939,1481701871268839432),(940,9445804950009255690412),(943,9150269677528125423681),(944,3252549),(945,3113067),(946,80273342496875),(952,3547457),(953,14429765785),(954,14315051745353585434628),(955,229254953082957),(956,9445876986155970560024),(957,25390246441303524251942918),(958,756685010740740136),(962,31435650338658765123092488),(963,3481929),(964,38387158345452511361024053),(966,1026900988382969956),(967,900800198816596040),(968,14610298737421724516418),(969,954843394345042004),(970,864771401797632064),(971,1143994578694602878),(973,963850593599782998),(976,69824827367484),(977,140200551743650),(979,30528513261097222461005853),(981,1715926989070286921),(983,1585320401457225801),(985,1724948482110406726),(987,1035908187637710950),(988,684627416702812184),(989,1008886589873487968),(993,436896998114246688),(994,810728206269186100),(997,89464237222577360865640473),(998,3449189),(999,15503704239),(1002,13245230659421577183240),(1004,4501491998275928735817),(1005,3481959),(1008,1643872141999194156),(1009,436896998114246721),(1013,1783486482179801134),(1014,657604719426961424),(1017,572024229395562561),(1018,1860053722890649650),(1019,31133566489239492302766102),(1020,53199193175658590463164552),(1021,864775251229179968),(1022,1153027619224289430),(1023,126034354072493372836585513),(1024,1040455222470844551),(1026,3984951630218375274556),(1027,51177427936563469212387987540404125700),(1031,3137877),(1032,51177427936563469212387987541813526534),(1039,1026915284316102793),(1043,136354073264332),(1050,11363649245956354228265),(1054,77380624464302782478155950),(1059,1148541614803321039),(1060,1031448023216103557),(1068,1035941177416278159),(1071,574469467638996422422275620996),(1075,15503532182),(1076,136349710737540),(1086,1040449724912705686),(1088,9445746397715736240273),(1090,8302003195060381991060),(1092,9445804950009323200717),(1093,8301958157414907936913),(1095,175926222905361),(1097,1148545463630962895),(1099,99135643833552435346219033),(1101,549492485215731741),(1103,169880251416596),(1106,574473093641759578005508784260),(1107,9408956488511255027847),(1109,572017632325673008),(1114,1013420430365892761),(1122,30528513220542283947081736),(1127,484579372508127609298420768501293839138852),(1135,12544240880419607224340),(1139,8486403092793753395252),(1147,1783483730917580844),(1151,983027757818548728225922727940),(1153,9371972920119111884869),(1154,8301940149613870915734),(1155,98966516015165),(1157,9408852893621774688409),(1159,250089580634849888059726635013),(1160,140203236073608),(1161,126456589303976),(1162,810732055700734004),(1163,14093884496543895789647),(1165,136349240836228),(1166,1531279404347629573),(1173,126034243319974085320417305),(1181,1531279404750774345),(1188,12618144960200965808201),(1194,3991977687542609296293890848450006720660520964),(1199,2150098845719447346883892655210500),(1203,1000352269719158943043914375200),(1207,15089828501747556081668),(1209,89464348029149190027550728),(1211,12618036868861838114889),(1212,12618036870511105556559),(1213,1589788262325731336),(1214,3579091706258489769992),(1215,99517413433477),(1216,846776247090651269),(1217,210015244501054),(1218,1540282755446382614),(1219,6383316631413488566420),(1220,7674638256168252850309),(1221,1148524020670759074),(1222,1720444882952806462),(1223,1116978478018388033),(1224,3416421),(1225,28412966809682178847457288),(1226,436896997308571656),(1227,1540284404713701401),(1228,1148536666665377990),(1229,3383639),(1230,2810185),(1231,3416445),(1232,1715924790650994720),(1233,549498534677430304),(1234,4501460470880117825568),(1235,1153061707440578750),(1236,2810137),(1237,1265563178176757782),(1238,1540282755446104086),(1239,186922815889428),(1240,3383679),(1241,69824827342908),(1242,1013428127551529110),(1243,11363464594523139842073),(1244,13208364209916567396422),(1245,977380080823631924),(1246,977386677893398592),(1247,1121515614495211592),(1248,119307279958088),(1249,119302649348120),(1250,119307280056392),(1251,119303454654488),(1252,12581143384562709635110),(1253,12581143376865792696342),(1254,1544781406935744532),(1255,3468379745758919294996),(1256,1715907196182986784),(1257,274854729019115366590001463342),(1258,1589822351347335190),(1259,3137889),(1260,38387453493361538668937248),(1261,3449141),(1262,1148554806257565748),(1263,1153058408301666473),(1264,107598235323379625314820132),(1265,3416405),(1266,2892117),(1267,3579091736498885148704),(1268,127558852591785),(1269,3514721),(1270,1585320400316342304),(1271,574473094970082794893888102536),(1272,1873550777608962080),(1273,1878030185027371028),(1274,1040450275608436886),(1275,3449173),(1276,210474592166844174227206209548),(1277,115465033918161135642271766),(1278,1535780805556174880),(1279,3137857),(1280,1445688469291827220),(1281,160950945671151468505186172948),(1282,140754200232137),(1283,869296994543542434),(1284,977380085454143540),(1285,8117540287063462060180),(1286,9445746396615218036889),(1287,1116976830227316788),(1288,262470492037476332793191841836),(1289,1116985626387955844),(1290,136902620020788),(1291,13422362676),(1292,1153027620231151785),(1293,7933005284632488460420),(1294,77076068471913219095765140),(1295,1228863),(1296,1121514518205350023),(1297,17114341526),(1298,140203236565161),(1299,574473094970082794893887996036),(1300,105015844151461),(1301,3416373),(1302,1535760461839237140),(1303,25692699239112873404039188),(1304,119307279974472),(1305,2924885),(1306,1148544911525945506),(1307,257522057164249056065618214932),(1308,3579051200253008281620),(1309,140754602672239),(1310,1724914395571945504),(1311,963883583378350231),(1312,15643221817860978671645),(1313,3514709),(1314,7822144650911939199040),(1315,7895931627206777421888),(1316,1044941227764777096),(1317,3383655),(1318,2941285),(1319,1720444883154198590),(1320,1144045712428294318),(1321,8781695137908314874032),(1322,77379554463061318557016224),(1323,999920078253432979),(1324,1153061705292783776),(1325,1335446),(1326,9445804932963134414984),(1327,9187383865151929393300),(1328,1044941227764793480),(1329,905329639316308104),(1330,1143998428126150782),(1331,3121461),(1332,3121509),(1333,20737638460),(1334,549472143445098516),(1335,7969952819276588228756),(1336,7969898751338826875025),(1337,549492487161815069),(1338,1040437078246555688),(1339,1157562003633455128),(1340,1855518784765788192),(1341,972861642218995745),(1342,11806208974137992675345),(1343,1441187618107924505),(1344,571992890965196832),(1345,1153052362330144849),(1346,2531625),(1347,7969754636151019479173),(1348,10957658747848140128288),(1349,8560262140434176311432),(1350,8560262144832491298952),(1351,8412616123095850721344),(1352,1387154318989631508),(1353,4665489063924219245439207366377620),(1354,193520556818497),(1355,3449175),(1356,3137879),(1357,1441221704109391904),(1358,3449161),(1359,31435650401713008532815880),(1360,31435650338658765257310216),(1361,257520848090832965900962103304),(1362,99135643779503741924089881),(1363,900803498021822473),(1364,14094852773211485651023),(1365,15200585535083281694788),(1366,3449129),(1367,69825498456124),(1368,572008833883742237),(1369,549492487161872416),(1370,549492486222348320),(1371,14021128834667986165805),(1372,12618144956902162448454),(1373,2793801),(1374,107598235332395619655786537),(1375,4686022487209387999264),(1376,9445881489758954578080),(1377,3121495),(1378,3514711),(1379,1531270608053510173),(1380,1531279404348096585),(1381,3579091724402914983968),(1382,8412616116498780954676),(1383,25502408764),(1384,486442091439161376),(1385,9150490364358582894632),(1386,107598124629397786098835497),(1387,1153027618351874205),(1388,19647332235247982129446932),(1389,77380034150470326601253037),(1390,1153052362061512877),(1391,188572754493472),(1392,3579091736498079531033),(1393,1445673074249875464),(1394,9445602263832338890897),(1395,136903559659604),(1396,4501491978483175751712),(1397,9445804950009255952588),(1398,235299515310100),(1399,9445804950007846592688),(1400,3579060203604106616857),(1401,3514697),(1402,176478126473248),(1403,89464237222577360865640456),(1404,810733700538114069),(1405,257511175503540295367341056008),(1406,1878068120661958733),(1407,11806353092076257058841),(1408,186925231808532),(1409,1711554781082255380),(1410,169880251236372),(1411,633900564306683885594212892824),(1412,186922681393172),(1413,46733271146516),(1414,1873515038850056200),(1415,136903559774294),(1416,1153027620096680081),(1417,4685909891720541683732),(1418,46733606690841),(1419,1153027620096827559),(1420,136900472766504),(1421,193522570108960),(1422,1157562005511995444),(1423,46732801359901),(1424,2150190453584585897409895756611588),(1425,115464960131176044106907710),(1426,7084360464602075824153),(1427,136901277941812),(1428,1157562005512503348),(1429,2531609),(1430,46733271130132),(1431,549498533872025620),(1432,99135754459968184181399577),(1433,851279847053607069),(1434,229253879201852),(1435,31435650338658765257605152),(1436,9408911458013143376062),(1437,7379400237759766667285),(1438,9445804952208077619345),(1439,11363577184513824161817),(1440,2109625644956453574011460675485704),(1441,1481701871268823048),(1442,1481731012152557588),(1443,229253879201812),(1444,1265547233580154912),(1445,756683907134595081),(1446,3579028655863706583048),(1447,1720444882952634419),(1448,3136252754899148914708),(1449,1337586683192983560),(1450,1265559329550417942),(1451,140754603065537),(1452,12618469267207925514327),(1453,15975263202941212065817),(1454,3136315805293932101652),(1455,25692699076967891776733192),(1456,972895730300788883),(1457,193529012559904),(1458,186930197864530),(1459,4685909891720340357152),(1460,3210116292387652419604),(1461,13208422760010325221414),(1462,16020111946448387969286152),(1463,12101951365465422479368),(1464,180758892994059742028757147670),(1465,10330505466592283009046),(1466,136903425556564),(1467,10330415389651463372805),(1468,69824693051421),(1469,13134568226422339821604),(1470,549486988999753748),(1471,549486988999696413),(1472,89464347903039054343880729),(1473,14362632344),(1474,12618144960200697258009),(1475,124825649627337670324174870),(1476,1531271707766267929),(1477,77380661164111952100982929),(1478,140750441799840),(1479,262466865186185465618499870747),(1480,3137893),(1481,25692182568133827909287944),(1482,139650863194285),(1483,117657945956485),(1484,12581147876616525348872),(1485,25692699239099677586669576),(1486,196271013724220),(1487,1013430327178879174),(1488,118761685827731),(1489,136353871487108),(1490,5192928275964061815782284467576980),(1491,140202833797313),(1492,1711509160746033212),(1493,75261388078547860724064278),(1494,423386199433068564),(1495,3579091736498885107734),(1496,869298643609600157),(1497,15975024496765919461384),(1498,1153027620096721056),(1499,841868142865338988141386137620),(1500,77379554359460933263442077),(1501,12581147889262586806310),(1502,1630343),(1503,267426484283635815526437519368),(1504,314470321470415540720478142508),(1505,124825428261900238379884582),(1506,8560302678878136598664),(1507,16711950537),(1508,140754200355032),(1510,1035946675980796057),(1511,972869339471618183),(1512,3800421139085892173844),(1513,136904768757976),(1514,9445602257235269124253),(1515,1013416031178473632),(1516,77379554481080115515695264),(1517,4501491989479634149405),(1518,77378373754336014173970577),(1519,36875964123400132629069844),(1520,36876074875930963876356137),(1521,6235720159176139391109),(1522,1607802660835196936),(1523,12581165904211053658180),(1524,10478160494420612587540),(1525,9887797135016103903245),(1526,841868142126996347231526092820),(1527,9445746397715736682656),(1528,36876074875930962869690397),(1529,14429741209),(1530,9445746394417134690464),(1531,9445746394416463216797),(1532,77379554476576516559077533),(1533,1121524414547656776),(1534,1035932379779498137),(1535,7969898751339095335045),(1536,77378373736313918143570065),(1537,319511),(1538,3481957),(1539,972865490711134341),(1540,136904701649112),(1541,136904701649049),(1542,6493974569610130817105),(1543,17114341542),(1544,1013431976379195542),(1545,103366240837765),(1546,8302003195060381991048),(1547,127558852092039),(1548,1873567272162672702),(1549,1153061707843379407),(1550,140754603008222),(1551,47189743978924118719482548885188149265),(1552,15503376519),(1553,210015244443710),(1554,15348186522466875359270),(1555,9445881488109150158982),(1556,1958063),(1557,140754602672303),(1558,1433750),(1559,13208364209916567396390),(1560,1148541614534877334),(1562,141303889010814),(1563,69824827367453),(1564,4685864843627962171424),(1565,1117019157264146503),(1566,140199276593302),(1567,8301827554674377588872),(1568,13208337187768912887846),(1569,13208332683068834390054),(1570,4686022481711024578582),(1571,572004986935320598),(1572,99135754595085519187116040),(1573,564567155771003225575670390932),(1574,103372308197990951555842121),(1575,210015244443713),(1576,572004985794330656),(1577,125355601207437),(1578,1878060425221546020),(1579,262468981064678267941168398340),(1580,12544240880419002884121),(1581,3136252754899148898312),(1582,3579051193653321211912),(1583,126037453485805520191922244),(1584,869296994543485073),(1585,869298093987987519),(1586,193520556793888),(1587,13208337187768711503919),(1588,140754602025055),(1589,1116998822943662096),(1590,210562987048992),(1591,572010485097414688),(1592,869298644079419554),(1593,1261054627055607827),(1594,38386973864499874327953428),(1595,9408956492909435797708),(1596,1026918033095172228),(1597,1148536666665377993),(1598,62870636594536924620849285),(1599,31435797944143150066507784),(1600,62871559003799854209179781),(1601,53199119357155448965939336),(1602,123315119627687931564097602),(1603,131403317633158),(1604,119996218156275477900427289),(1605,9371914346387263750270),(1606,3137817),(1607,25501859899),(1608,25501851677),(1609,10330793692020162609172),(1610,945882908765622169971961856047),(1611,140754602959055),(1612,262470492148165809933201719312),(1613,999917329072070806),(1614,1603340298196131876),(1615,140754602934465),(1616,17114579137),(1617,9408852909568585629841),(1618,1711543784623677472),(1619,1878058225996832845),(1620,25501900859),(1621,193520556818457),(1622,886453928013460644046087454743),(1623,10330559509787811454981),(1624,841831266974903526344485814276),(1625,84929621543246900267909127),(1626,12953444521),(1627,9445881511203122577584),(1628,13134568226422474448964),(1629,210015244607582),(1630,8560194582591139094664),(1631,99135754491495030974652441),(1632,7748752081750438496603893685411872),(1633,8301994206003068993669),(1634,1441221704109482016),(1635,108312969494662),(1636,10330505466592283009044),(1637,175926223003680),(1638,99135754568056224505602065),(1639,140203236507838),(1640,1441187618108071968),(1641,1391629878721429524),(1642,257506036793989633953746812936),(1643,1720444884831969342),(1644,1148545463832068262),(1645,1585320399376482327),(1646,1144020420103487504),(1647,32040297616812779986280454),(1648,24483625863555102978187268),(1649,140754602934479),(1650,65894390187793823386845316),(1651,8412530502476195242009),(1652,1117014767875842180),(1653,269902968788186869195566759980),(1654,33551602663459632861003820),(1655,8560262138234951237713),(1656,257511175503540295367743766536),(1657,140203236565190),(1658,14905446628855839596585),(1659,15571148975),(1660,1153027620096835759),(1661,1445725307562344510),(1662,118761685827719),(1663,118761685852295),(1664,1540278906014343187),(1665,1153061707238965410),(1666,1724914395572043808),(1667,108202698242201285109817351),(1668,38387896201692564689485856),(1669,572010485298741280),(1670,89467521089827690019848200),(1671,186923084324932),(1672,19647332235236435579551764),(1673,1589840494832894014),(1674,38387453479834795660148768),(1675,15975263196342934249477),(1676,12618036865012607426579),(1677,10367538587771379154952),(1678,1950076232515371016),(1679,1148539963723579554),(1680,1878058225996537901),(1681,1148548759816642722),(1682,99135754586070623149162501),(1683,13171443665532405186568),(1684,118761685573767),(1685,136354073288905),(1686,15348159500319019548710),(1687,1153027619290603581),(1688,3136252773043574112288),(1689,1445738495661514760),(1690,36876074875914471537483817),(1691,572010485298724896),(1692,69825498415136),(1693,140204444541150),(1694,122408425186410819356295234),(1695,2576128492272046993798198600974340),(1696,227057674731582),(1697,106115355779234),(1698,1153027620096704657),(1699,130307430383781),(1700,70125667467949770584162437),(1701,8560262140434175893637),(1702,25502253147),(1703,8560262138234951311495),(1704,8560262142083443769477),(1705,574473094970082798742581878982),(1706,194069507227668),(1707,3579091735399373209620),(1708,1860056473280561214),(1709,1153058409375604951),(1710,999917878962102407),(1711,2941209),(1712,4686022494356415168544),(1713,210015244632158),(1714,1153052353806082097),(1715,194072325898302),(1716,257522057164172478927826354196),(1717,13134550210374361784393),(1718,1585320400450560032),(1719,25503309884),(1720,1873515038850072596),(1721,1148538315999994054),(1722,1711434935858372661),(1724,119859250946199),(1725,136904768684225),(1726,136903694819521),(1727,140754200207561),(1728,1585320401457127453),(1729,12986944728737593425937),(1730,77379554490087314904653984),(1731,1035950524204638342),(1732,1932090974889607188),(1733,1035941177416278183),(1734,9445777926760882086064),(1735,118757524668551),(1736,3579091736498884837398),(1737,122060287959193),(1738,69825498357789),(1739,436900846471970848),(1740,3579091735397427052573),(1741,7969808679346279424133),(1742,140204444549336),(1743,118761685827737),(1744,1035950523265114246),(1745,140754200338648),(1746,972865490711117959),(1747,3579091736497408442390),(1748,5172628535200930205324097155760280),(1749,1860038328989687830),(1750,1121527164670107745),(1751,1585320400987488321),(1752,31133566520765790011670601),(1753,140204444467390),(1754,1153052358302605393),(1755,12618036868861838041110),(1756,7969952794534355206277),(1757,1153061707776008360),(1758,1153061706903773374),(1759,1153061706903773377),(1760,77380439978843247753101464),(1761,272378244514564324466885181462),(1762,12654934865557425012774),(1763,257522661737839327822798422036),(1764,31133566480230643780583444),(1765,1153027620231151791),(1766,1148554809076883646),(1767,15200585535083281694728),(1768,9445795942809799827632),(1769,267426484283635822124312592404),(1770,1540353673946374166),(1771,1531279404348022804),(1772,436899197472735254),(1773,9445746397715736633504),(1774,9445881507353758081184),(1775,1531276106215890964),(1776,18135842874288826065534996),(1777,3579051193653321211926),(1778,1585320400517308441),(1779,9187528000683587739782),(1780,1950076232515371028),(1781,1261037034668236822),(1782,68010047270111171421732997),(1783,1535760461839351828),(1784,9187491964737729872029),(1785,436896998113910806),(1786,9445746397716005183689),(1787,1265563178176782358),(1788,571992890964967453),(1789,11363577191111095369757),(1791,70126220946839223790018693),(1792,77379554490087314904318097),(1793,2924853),(1794,118761685901462),(1796,1044928033423761544),(1797,11806208975237504303121),(1798,15680200877151237996552),(1799,1121523865665151129),(1800,108504818881517118028062745),(1801,972885831676248197),(1802,1261055728781828104),(1803,122060287959175),(1804,9445746396616225038496),(1805,9445746396616225063007),(1806,10330505461644010897425),(1807,4706083593994918282795631124742276),(1808,193524851810398),(1809,972895727280791687),(1810,1441221704109490201),(1811,968373436022988947),(1812,77380661308244735987212496),(1813,8117288054694580748349),(1814,77379554490087314971697305),(1815,140754200232105),(1816,2695489),(1817,28412966877236173258014740),(1818,62871706577752443885592712),(1819,7563957791726800871560),(1820,9445881511201511907504),(1821,1062977070777794597),(1822,11806353092076257116189),(1823,68009493665100585403318407),(1824,193520556761120),(1825,8486502191785355886792),(1826,11141300287),(1827,1044962118485704840),(1828,7969898751338826875015),(1829,972888031169290375),(1830,1144037465621381325),(1831,8302007697010741919892),(1832,125907236135081),(1834,140200685912214),(1835,14429962393),(1836,227057674674241),(1837,1441256895997812796),(1838,7969952790685863182469),(1839,65289853509024612403519621),(1840,7822126636516986896468),(1841,108202919607636519910301769),(1842,591805464962424588981524570308),(1843,572016532814282784),(1844,886453928013460645695354896390),(1845,572017632325910560),(1846,1008928926910300366),(1847,1153058409308422345),(1848,1153061708312707234),(1849,208915732537373),(1850,208915396993069),(1851,1585320401457192977),(1852,5030592243528567605032049909596305),(1853,1013431976379072665),(1854,127008962560169),(1855,5030592243528567645568295047970964),(1856,3579091736499086163990),(1857,9887945740058838016004),(1858,31133566520765789206003734),(1859,4501442454830394376221),(1860,15503704233),(1861,3800466176181677662233),(1862,14429790343),(1863,108202919607636520111628361),(1864,107598235323386772274618404),(1865,9445746397716005167305),(1866,11342651527),(1867,633902377031190894999445455000),(1868,1441187619047702557),(1869,38386973864499874327928852),(1870,4685909890619486216212),(1871,8301827550826086908040),(1872,10330361346455935025169),(1873,972895727750684807),(1874,140754603008190),(1875,8560104498502420471974),(1876,1720444884026662999),(1877,1585320400047570961),(1878,10330307299411780313096),(1879,8560329699376321839238),(1880,761196308224704647),(1881,9445746396616225054880),(1882,1013427027637182621),(1883,193520556761113),(1884,8560081978854747472005),(1885,8523368650087532626056),(1886,954862087519248519),(1887,12618036865013211799574),(1888,7969961813278951940243),(1889,45640750174646680762785830),(1890,7933005268139210096788),(1891,139652338819167),(1892,85771571437601),(1893,77379554481080115716956305),(1894,1148541614467629206),(1895,9445746397714998100125),(1896,114861382642574516785086529),(1897,1720444884026613847),(1898,1540281106178916377),(1899,1153051262549622865),(1900,119311306506264),(1901,1044931881915850887),(1902,1121515609998917656),(1903,1116979029519540358),(1904,262463237744553761983627837444),(1905,1540282755446358023),(1906,8412679160296561352741),(1907,56494339979131811446129349467528667142),(1908,1071984268623061157),(1909,7969961830870668173448),(1911,99135754568063921825587268),(1912,122060287959187),(1913,11363649242107862130708),(1914,107606942200102011332534308),(1915,2211045120615058287348242096439340),(1916,1044931881915957381),(1917,7822122094977765023765),(1918,954848886466486293),(1919,77379554481079565961142425),(1920,47834460495901),(1921,7121258459652959781012),(1922,3468379745756368805908),(1923,2150190453584401461496005454520324),(1924,14647012045846229434372),(1925,119687567288493311217205314),(1926,2150158272886700121074969509773318),(1927,990909029500002437),(1928,66498890031625530464845957),(1929,1121523865665331393),(1930,193529012559937),(1931,136905171460193),(1932,119989023840511190087385094),(1933,107598124516805045628854313),(1934,8296352310013454361379438493581316),(1935,127008022798489),(1936,4381493223491685054086858595696774),(1937,140203236565158),(1938,89464348029142593159110664),(1939,10330568534581466963993),(1940,1878056575655624781),(1941,972865490711109768),(1942,77379554490085665703985309),(1943,9187491977934352736390),(1944,970634455147771775115824529414),(1945,15089914069593136472110),(1946,846840451219166216171825692679),(1947,2150158270771006118245676865765422),(1948,881444743842984925567394422825),(1949,118210252030105),(1950,93091014645392451370721300),(1951,11806353092076257017881),(1952,17114169494),(1954,3468379737512246190088),(1955,8194885793539350070424046468931616),(1956,8523368653936024666308),(1957,66497598579374392717058196),(1958,68916889154720540321357977),(1959,144296839210555928168030771995941166981159),(1960,127558852591751),(1961,12953419926),(1962,227056332455986),(1963,572004987136647190),(1964,8449622206189340754073),(1965,9445746396615218012313),(1966,9445746397714729664665),(1967,1540278906820042759),(1968,3991983132392807325053001755931206494487461892),(1969,1556643),(1970,14021164861263834480684),(1971,99135754523020228232028167),(1972,869283249036984348),(1973,8043708269822869651508),(1974,26296055164115835592810500),(1976,17114341539),(1977,1878056575655624777),(1978,9408852893622244491421),(1979,1153061705292841120),(1980,1013420430231675033),(1982,981897982156111924),(1983,981897982156013608),(1984,9445602263832808669344),(1985,13134568226422474448932),(1986,59243416400319521383055493),(1987,208914457567285),(1988,1711537187218432036),(1989,14905446628856040955950),(1990,756690503667785768),(1991,8264952076524132671509),(1992,13134550211474074664996),(1993,810733705034899477),(1994,8412399899736201928725),(1995,8412526029114077519893),(1996,8301845569623447470096),(1998,684626312559861784),(1999,8301940149613401129108),(2001,8264848494286016135264),(2002,102266461036706),(2003,1261055727976554521),(2004,7121289988698977517716),(2005,680095226618617876),(2006,423386199433093140),(2007,1153061707239252167),(2008,9445881510102470025350),(2009,7969714102104837243027),(2011,1878052727767580698),(2012,9445804946159153053865),(2013,1013398437112283152),(2014,106115691282594),(2015,586815014419263926450411569160),(2016,15089819494548301324294),(2017,1648378493358686271),(2018,9445746397716005118112),(2019,1013416029903388829),(2020,2150145887743171664255145149112326),(2021,70126110063690805182537894),(2022,9372022476213258363054),(2023,123708011462813),(2024,9445602253386978427037),(2025,9445602253386978402457),(2026,680113368560476225),(2027,1335348),(2029,1121520014353563700),(2030,75264155630653002701127814),(2031,1116978479696093205),(2032,74960079298659099694235774),(2035,42373706457504800414925336184053473332),(2036,1153058408905646249),(2037,9187491944945446731924),(2041,77075994630892079595929736),(2042,140202833854654),(2044,680113368560451649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755665,get4 s2755665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d8a0a9c1e30df9 0x48c5cb42ad870a 0xc0a2812c8dfb 0x1a1c000412d81d6) (w 0x3f842bc80f88003 0x298c49640f99152 0x1eb44f184d9077e 0x303c4ba8579130a)) (q (w 0x46448d823f00a2 0x2604263813101f2 0x3e61ae868b12c2 0x3e47d481191425) (w 0x1a1c47c835d1302 0x25d207cc001007e 0x1a9c11e8699181e 0x284e454833506aa))) (q (q (w 0x246c19980ed1f51 0xc7c11e823f0506 0xc6410e82231f7a 0x135c521880b1426) (w 0x1bf448d4a139152 0x138c26880eb025a 0x1bf626388f91426 0xd9c3cf89b11845)) (q (w 0x25d4263832109ae 0x1a1c47c86fd1446 0x601f800101f2 0x235a07cc6c91fd1) (w 0x2eb42ad85671fce 0xfc7ea88e30262 0x1ecc62746fd8002 0x284e37e83228f67)))) (q (q (q (w 0x272646c89c917d9 0x210c0de85290839 0x235c2b2815318ea 0xd9c4e488d1178e) (w 0x236c47086830642 0x90411886fd007e 0x2a520a9c0011426 0x3e446b85671aaa)) (q (w 0x131c34189c911a2 0x90446d815311c6 0x238401f8a130462 0x1bd433540f98002) (w 0xcd417a861b0742 0x202c3178b1d0d4e 0x1e7c5218b2f1362 0x131c46584d70d32))) (q (q (w 0x156c7d5415391c2 0x238c1be8dcd0642 0x238407c88cb02a6 0x209a000c03f0002) (w 0x1544413403f8a92 0x3aaa07cc5850afe 0x159c5d7415383ca 0x1bd626185ba883b)) (q (w 0x1bf626389cb1591 0xe7a4e4c1cb1b21 0x1eac35349cb83da 0x284e30d8bd28f57) (w 0x2ccc18c4b1d8a4e 0x1b8c7854b2f823e 0x10242208e1e975f 0x30ce4f28ac89797))))) (q (q (q (q (w 0x3a3c209863f1505 0x3f0421f4a8387d2 0x3f74001822e9aab 0x35de1338269052a) (w 0x37362a485510025 0x9a25f3cbe709a5 0x159c4e448a5914a 0x19d440586a29393)) (q (w 0xf142698be71486 0x2d240b04dfd8c62 0x346e68d81609693 0x3f42703cd3b11b5) (w 0x18bc5f34e1f83e2 0x292c1df85bd1506 0x2b243d287870f3e 0x12f452a4e53898e))) (q (q (w 0x3aae7bc88b503ee 0xfa776ca431591 0xf3c2ea403f8aa2 0x16144134f0b8c6e) (w 0x159c5d64f438afe 0x2f9e1df8be69edf 0x32f27bdc52913bd 0x194c3ac4cbd8136)) (q (w 0x3daa7cdcbb106be 0x173a7b5c5491b9a 0x264434084d90612 0x1eac496430993c6) (w 0x3e8609888668b9f 0x25d434c84c70b9d 0x173e00083450d9a 0x131c1848813189d)))) (q (q (q (w 0x16f44ba86990002 0x3de458a885a8613 0xc2600083090772 0x241648281eb131d) (w 0x3d5a4c7cfa51df1 0x258418489691f42 0x1b344b085cf12ea 0x173e1b78c948613)) (q (w 0x7ac543886902f5 0x24b42c889c5013a 0x10e42408408992b 0xfbc6e14435886a) (w 0x1b4c1844fa18aea 0x219c54b8c4c8613 0x15e46278131102a 0x3136263892d188e))) (q (q (w 0x3134482884910d1 0xc2618484c70ebe 0x30d23afc1c30e35 0x12c441343098612) (w 0x30d61208fdc920b 0x10d2184c6d30611 0x51411283d51c8e 0x313604e861710d2)) (q (w 0x3e9626381310839 0x8c41208c4312d1 0x3ed62b38a949f53 0x3f5659a8fd18f7e) (w 0x418184d10d1d 0x1e0c624892c9fb3 0x9ac59a8063013a 0xbac72882210772)))))) (q (q (q (q (q (w 0x22a45128c3d12d2 0x3f647d28a258c26 0x1b6c58a834510b6 0xc241c3800112ae) (w 0x312662389588db7 0x3f665678ac31309 0x3126263841d1891 0x31227ecc5651fb1)) (q (w 0x1b6c18481310d8e 0xd143d089589893 0xac46214fe18002 0x3bbc4b58a111cc6) (w 0x18cc3c187d710ce 0x1a6434d869d166a 0x1eac1df88050cea 0x2eea34ec4c71bfa))) (q (q (w 0xc8c26b83e30462 0x5e42de80f113de 0x1a744978529013a 0x5441d984c709a2) (w 0x9844b1886712d6 0x186c00083451fc2 0x1b1c62486db0612 0x334c18b469d8db6)) (q (w 0x1b1c34a89588f57 0x214418486db098e 0x29da184c69d0612 0xc240008b1504c2) (w 0xeda184c6db0d3a 0x131c6d8469d977a 0x1b6c341830893df 0x255c36c88f88613)))) (q (q (q (w 0x1b4c36a88ee8db7 0x318a36dc3090db6 0x29de3538983066a 0x1eb4562899f102e) (w 0x36444c282f5037a 0x23e426386990aca 0x2eec36789749777 0x1b6c18488f90262)) (q (w 0x26c44058a769777 0x3c426b879f1486 0x131c27184d11cfe 0x366443c4a778d32) (w 0xbd453b81bd03d2 0x1b3c2c889750aca 0x436d8bbb10b6 0xe7a53bc30911f2))) (q (q (w 0x16641b38335037a 0x15944c182f50d4e 0x26c447c89750d32 0x202c4f187bf0f3e) (w 0x131c08284d71486 0x23e40008a770d9e 0x18d253bc6db0612 0xcf415a86358fc2)) (q (w 0x3aa44c188e9077e 0x134c35386a31cea 0x267c57e881714be 0x1eb456281bd13c6) (w 0x2eb44c28d9101e2 0x1f862b28699098e 0x297e69c81a91365 0x2bf60ca868311e1))))) (q (q (q (q (w 0x1efc4c181a90b31 0x135c3cf89e31362 0x190c3a486e9021a 0x297c19e834d15fa) (w 0x219c479813d027e 0x15944728001098e 0x21143f0813111f6 0x3eb23f0c8fb0002)) (q (w 0x15943f08a5f820a 0xc2453b800111f6 0xc2653b86c70db6 0x1b6e4d8863f1d51) (w 0xc2653b86d50611 0x43f0c3450f41 0xc6c51d85e094ef 0x184c11282670462))) (q (q (w 0x1ec43ed86fd12c2 0x24444b483e91d7e 0x21a40488131098e 0x22d444984088bc3) (w 0x24b462689110c3a 0xc2427185e1138e 0x51453b897512ae 0x23e442d88690122)) (q (w 0x8346e389608bc3 0x8fc76d82630c26 0x5cc07881131236 0x1d7c43c81eb17c6) (w 0xbac263891112d2 0x3ea251dc8a9187a 0xf6a3eac3bf0faa 0x18e47288673096e)))) (q (q (q (w 0x97c1f487d512c2 0x244433832312d2 0x13441758a3b00c6 0x420588a9187a) (w 0x255c47c8a7712ea 0x38e420447d58612 0x187445a89111477 0x3e7c75e809d05d6)) (q (w 0x30f43ea892d192a 0xc0c27184d10bc2 0x255c00088a90612 0x23e442d8a7712ea) (w 0x1f5613089748bc3 0x1a3a45ac6e311ed 0xd1418184d1144a 0x17843ea8fa50002))) (q (q (w 0x178600088f910b6 0x2d72347c4c70d29 0x41426389118392 0x29de0008a258272) (w 0x25a22f0c8f90bc2 0x4c427383e910ce 0x2b1c3cf8bad1336 0x131c7e388790216)) (q (w 0x29644ba85791152 0x21e257ec85b03ee 0x1a645bf8bbb9fa6 0x27f25f1c85b1152) (w 0x21e441b8ac70942 0x29640de81e903e6 0x255c5f189750ace 0x27f642d84c715fa))))))) (q (q (q (q (q (q (w 0x216c4ab89c71d55 0x36545dd4afd925a 0x3eaa5ddc85b1152 0xa6c43c8c3d0216) (w 0xdf452c83a103d2 0x159c17a885b1152 0x9ac57e8bbb12ea 0x27f4496809d0c3a)) (q (w 0xc24000885b05ea 0x15e45d649fd8bc2 0x2bf608289750272 0x21e45ddc1bf16b9) (w 0x20dc03b8b5e97c7 0x4e452c81bd03f2 0x2bf608284c715fa 0x1a8c2ca863f1b69))) (q (q (w 0x312634c85651d52 0x265c5af840f0b2d 0x1efc09c85670396 0x135c3cf89e31336) (w 0x4142638afd12ae 0xd9c1d34afd8002 0x261456288170d6e 0x21e40f881390af2)) (q (w 0x131c4ba869917b6 0x2b1a626c62f05ea 0xe92631c75d1486 0xfc5d88da90d76) (w 0x13445f186531152 0x4140a884c709c6 0x2d725f1c13905ea 0x38e409c8be3037a)))) (q (q (q (w 0x3ee46e8863f189a 0x187417a8105098e 0x3136259867297c7 0x165c1f1806319dd) (w 0x159c0e5899716be 0x278c4cd87bf0272 0x255c29784d70f3e 0x2bf4496861d17c6)) (q (w 0xc2426384e309a2 0x27f408281510bc2 0x1f84422452f8002 0x36ac3cf45e18002) (w 0x1a3c5db81390af2 0x42f08105098e 0x7242258d708bc3 0x240c08283450272))) (q (q (w 0x3fa42f0885d11f6 0x2c7418480010d06 0x148c6ed444b8a5e 0x212c72988548bc3) (w 0x1a0c7f4839b10a6 0x14bc58e861b0612 0x7240ae49fd8896 0x131c09c891095fb)) (q (w 0x23a437e88f29223 0xe6c53b813911e2 0x112c18486831fd2 0xe2a225c9fd0a5e) (w 0x18bc6e949fd86ce 0x35da541c5bd1506 0x182c1208c35182e 0x3f544a84be38d06))))) (q (q (q (q (w 0x102c1df8be31ca6 0x41a2830309c6 0x325629783090c36 0xfbc34d89e31dcd) (w 0x4fc4f38ab30f7e 0x159c0e8841d1f6a 0x138c5f1892719df 0xd141d98303098e)) (q (w 0xe6c67788549ae3 0x35c47bd826110ba 0x131c64a89c71bfa 0x1a5c00083450766) (w 0x3256184852f0c36 0x256c3f1c3e90fc5 0x214c7bd892517c6 0x131c2718c95129e))) (q (q (w 0x14bc34180010606 0x35ac3984c958612 0x1cc62b1855d195a 0xfa44f78a4b180a) (w 0x1e7c3d286fd0b7a 0x23a45f18ac911e6 0x211447788f11ef6 0x131c27183b3192a)) (q (w 0x112c00083030492 0x3256184852f0d06 0x23bc677c1391edd 0x32540828a771ae3) (w 0x2152225c44b0002 0x394a53bc951163a 0x271c7174c958c36 0x32545f18a769aef)))) (q (q (q (w 0xc0c2718d770816 0x3256162875894ef 0x14bc1848a770001 0x288c0b58a5894ef) (w 0x312434b896b1aef 0x138c5f1861b05ea 0x7a45d883a89b53 0x36c63178ed69b57)) (q (w 0x202c6d4425d84ba 0x26c44f187bf1486 0xc0c2058ac90f3e 0x112c1848001098e) (w 0x27ba6d4ca770a5e 0x16f41f486fd0e62 0x30143cf8a4b0492 0x1cc62638ac90f4a))) (q (q (w 0x1cc430d8da9160d 0xc2427184d10816 0x29dc2c883b30a5e 0x7a41398ad68e63) (w 0x365431f886b0eb2 0x24ba583c5bf032a 0xbd47bd8b071aee 0x2972583c61b0d2e)) (q (w 0x1d6633887590856 0x2ec40988f931759 0x327c74b83210ab6 0x194c6bbc4e306fa) (w 0x18fc0ca885d1b53 0x16fc18182f50eb2 0x212c4ef861f107e 0x1cc40008a77160e)))))) (q (q (q (q (q (w 0x65629783090896 0xd3c5ed85c304b9 0x30143c387a90dee 0x9761df84d90f4a) (w 0x2f8c4508df110e9 0xe9c1388c948b87 0x992398c1f11772 0x170a53bc2090416)) (q (w 0x131c181869904ba 0x1a5c29682f5020a 0x102c26884e30c36 0x375464f425d82a2) (w 0x2f8c4b585c38272 0x13643cf899b0606 0x138c08284c7077e 0x186c541825d0816))) (q (q (w 0x1e943c3879f1496 0x41426383bf09b2 0x654297844b0612 0x12ac32d425d8002) (w 0x19ac3398c291507 0x1a645ed862f160f 0x170c4974c958d5a 0x1e7c4cd8be3192a)) (q (w 0x248c398886b158e 0x29dc18184c709c6 0x9a22e1c61b05ea 0x1cc612089e90846) (w 0x36d630d82f50d2e 0x4e46178d5f02b5 0x9940de80630462 0xa8c14f8bb504d6)))) (q (q (q (w 0x110425486730c7a 0x4142df86ad0cb6 0x254431f82f514ee 0x30bc6bb8958985f) (w 0x29dc0a883031852 0x186c34b87591b6a 0x170c7f485bf05ea 0x16fc297844b0612)) (q (w 0x97612e8001032a 0x8c43398d4704c9 0x16f42ee84410952 0x16fc6bb896b0cb6) (w 0x30a431f82f514ee 0x292c0a883030e62 0x131c08284d70f3e 0x14b42df82f50eb2))) (q (q (w 0x186c17a8c490d2e 0x112c18484e309a2 0x26c42c881510a5e 0x202c4f187bf0f3e) (w 0x41412e84d71486 0x65600084c7032a 0x1a0c4a78b1d10a5 0x2b1c7e9887284bb)) (q (w 0x159c4bb87ad13c6 0x3dec4928be312b6 0x131c271868310a6 0xbd453b825d0606) (w 0x112c18480010c36 0x325212ec1950a5e 0x37c4439861b05ea 0xc0c26384e317c6))))) (q (q (q (q (w 0x1a0c205894f113a 0x654297844b0612 0x3fa449245c38002 0x170c2eec683129e) (w 0x170e0ca852f0612 0x2f8c4ad81391d7d 0x21cc563879f1336 0x253c44e89631eea)) (q (w 0x102c18184c709c6 0x42e185dd0d06 0x654297844b0612 0xbd462445c384ba) (w 0x278c3df879f1362 0x41426b8a431016 0x36a45ab45dd898e 0x1774341889d12c6))) (q (q (w 0x65412e81510b86 0x112c18480010606 0xfbc2e041958a5e 0xc6c360425d87e2) (w 0x112e04d826a8613 0x2bf2297c5270b71 0x14a450245c38272 0x1d6661985948bbb)) (q (w 0x256a392c4a10e49 0x348a57ec6030c1e 0x3ecc3ca46618cc2 0x1fee7258bff0ff6) (w 0x3a82182c1e10609 0x13043394c2f83c2 0x312633e8a369867 0x38ca64ac3ad1e19)))) (q (q (q (w 0x3fc09c8579037e 0xc7c58b89129a47 0x33be0828cee962f 0x23726a3c63f1b59) (w 0x19342f84d5f8d0e 0x36a6595815e9aef 0x3d4a6dacfdb11ad 0x21c48d4dc790d2)) (q (w 0x6740548c1e9ba7 0x37f62ea89609bb7 0x392e3d48719185d 0xcca728c2491b75) (w 0xbd453b4e538a86 0x398e11e8fca94ef 0x35da595cb2b062d 0x18144964d7787f2))) (q (q (w 0x1c5c2e14e758c06 0x41473fc3170eba 0x374e0498dd29d2f 0x2d3a750c5f91f05) (w 0xdac5e04eab93fe 0x2bda76bc6b30d5e 0x25da76dc0630462 0x3b9e3cf899b0ace)) (q (w 0x2e4665d8b911939 0x327639c87ad1e69 0x5ea777c06902c1 0x24560f38bff122a) (w 0x3c3629381eb0b75 0xc3a4fec77113f9 0x3aac56c4f35841e 0x3dbe5a783109d57)))))))) (q (q (q (q (q (q (q (w 0x1d9c3b489b11456 0x4847304f7b871a 0x3e0e2c385009cc3 0x3c2a7cfc5091b25) (w 0x18146bb4f0b8c22 0x2af62fc8abc9aef 0x1782775c5091dd5 0xec462b45e18da6)) (q (w 0x3b562668ed498af 0x43a79cc5fd1e71 0x1b3c52c410f8766 0x3db609c8f6c94b3) (w 0xfca125c0070495 0x1b445d243f3875e 0x1cc63068730974b 0x398a12ec3af04b9))) (q (q (w 0xebc7a74e6384e2 0x3e6e3678f9a9e9f 0x113a747c5f71d1d 0x7cc125444f877e) (w 0x1bee1a786fa8497 0x17824e4c1391391 0x19c27d2c1bd0ab6 0x175232ac4a90caa)) (q (w 0x1dc0b143db87b6 0x122c51f4fa983be 0x18063008e7d10ce 0x355a51fc1c910b5) (w 0x17dc4b04e7d898e 0x7540ae4fab92d2 0x3ece10983129f5b 0x10c27dccedf02ed)))) (q (q (q (w 0xe3a26fc17d09be 0x77c5a44eab9d56 0x1ffc39c4b4980ea 0x2cee59d884a9f8f) (w 0x3f2e42080ff10c1 0x3f6e435810b11a1 0x31127f0c10b10e9 0xf8c2f74c458272)) (q (w 0x3af255cc99b1572 0xd0c5574fe383d6 0x3aae1b88eaa9fcb 0x3f9e45785fd11b1) (w 0x2db603d821516d9 0xc4a4d5c9ab02b9 0xbfe17f813519a6 0x19c2189c2cb1421))) (q (q (w 0x31840704fed8c9e 0x3fbe67a839298c3 0x182c61a805f13d1 0x3be414f822e986b) (w 0xae41414ff184ca 0x3fde2e188f88573 0x17c27fdc9ff0729 0x1abc1b3863f16b2)) (q (w 0x159455c8677131a 0xa0a2f8c9b11336 0xbf41884ab98536 0x3ff608d891a96b3) (w 0xd0418b82870729 0x400616a82549fff 0xebe1d783b109cd 0x27ec47f847b0fd5))))) (q (q (q (q (w 0x1b8479843b189da 0x3bbe09d8eee8fd7 0x27ec27482b51319 0xa0412a43b18762) (w 0x266c4d883b08503 0xe3c1b58cf48763 0x1d04140498d872a 0x2e5c11742818ee2)) (q (w 0x1104221858a9e63 0x15bc26684e8a007 0x1b743868110a00b 0x4fc47f41118766) (w 0x19fc187470d8dc6 0x8545bd8834a00f 0x1ffc20f831696f7 0x40267de8320883f))) (q (q (w 0x954542ca85062d 0x5ec0bb806301e2 0x403601d8810a017 0xc42807c09d14c5) (w 0x1c3c515899b135a 0x3f4808c15d0e22 0x128449350138272 0x1c6418248339066)) (q (w 0x20dc03b892ca02b 0xc841188ec2a02f 0x266c4d64ec3863e 0x334c77950198e1e) (w 0xb62669c0fd03ae 0x2cac0b1501b8552 0x40761a180fd1657 0x277a3abc7570831)))) (q (q (q (w 0xe6c450451d8a3a 0x380e7018316a03f 0x24b2810c57f1839 0x6fc4d550239e4e) (w 0x300c62149ab8af2 0xfa44cd8a4b09da 0x409609c90109807 0x4072253c4a70b61)) (q (w 0x19ba80ec1d5042a 0x15e47a250278cb6 0x127424b843e9e8b 0x40ae24b8750a053) (w 0x4002816c2cb0725 0xdbc816500180f2 0x40be0e18870a05b 0x10e2818c0990861))) (q (q (w 0xe9a819c51f0132 0x4f4386503583e6 0x1c44b7470d91fe 0x40e60388b76a06f) (w 0x26c44cd8cc10b39 0x40ee3bd8ef29983 0xe5281ec67f1069 0x1aba1a3c34705a2)) (q (w 0x6f41d346af9f86 0x82c807888c9f87 0x40fe1ba86b4a01f 0x41063128e8f12c9) (w 0x310c3a282b10c91 0x1baa324d0411d1e 0x2cc23a2c10101e6 0x19dc4bb4b3187d2)))))) (q (q (q (q (q (w 0x26c44cd85e90af2 0x10e402a842e8bd3 0x3a661a18e98a083 0x2213bc2771959) (w 0x3492821c4a90966 0xfc42764d2580e6 0x133c11c50458276 0xfa468c827c8473)) (q (w 0x133e0f7874e84fb 0x9f23a7c3770665 0x29e2823c99b1496 0x29e67618c0306ce) (w 0x98a722c2311c89 0x88c59782dd0ff2 0x25c0f38007015e 0x21f60a4887c85bb))) (q (q (w 0x41261be86cf1d49 0x17ba825cbb10741 0x2ba2826c3fb0c1a 0x145427f4ae9868a) (w 0x41461cd8970a09f 0xefc6b4867f146d 0x25b251bc2150bfa 0x3972828c96520a2)) (q (w 0x186c4894e5d8126 0x1b2c5ab86971852 0x414e58a88f506fa 0xefc6eb8a331971) (w 0x414311868312ba 0x4156341895c9467 0x414c2888a331251 0x175c4b886851272)))) (q (q (q (w 0x24a42fb90549467 0x1a1449c90530a22 0x28ce4b88a330bae 0x13e470b8bc70bc5) (w 0x160c36486970d7a 0x28cc6af45e38a1a 0x28ce828894712da 0x215a6afc50309f1)) (q (w 0x178c4b64a339466 0x156c0e889a2a0a3 0x23d427e86290c46 0x41444a981491446) (w 0x414428a896ca0a3 0x28ce4a389711466 0x23746ba86d511e9 0x1ad4409899f0d0e))) (q (q (w 0xd9c31286290c46 0x14540a484f11cae 0x34a42448de689e3 0x1a5c2f384fd09fe) (w 0xc8c28a814909e2 0x25b2278c96d0292 0x19342f545e78a1a 0x379e24084f88d6b)) (q (w 0x17e436989df1185 0x18941fd89650bb6 0x176e1f1850d0c4e 0x4142ed8dd71251) (w 0x292c4fb868711ba 0x188c35188031012 0x415428684f90c52 0x215c4b686851272))))) (q (q (q (q (w 0x176e4a38a3309e2 0x1bec4618df110ed 0x32ec5c88813042a 0x189e451868711ba) (w 0x25960e4837115d1 0x1a0c4ae85f50c4d 0x23744b288f50d2e 0x188c34289390d0e)) (q (w 0x25b442b86d30c52 0x13c42ed855b0bce 0x399a2edc9471466 0x179e2b681cb0c46) (w 0x35ea313ca9109ad 0x4140ae495d8bea 0x176c2f3895295d3 0x251c51984f110ae))) (q (q (w 0x56c08086e289e3 0x11dc02280cb0f22 0x6ec4cb82390b3a 0x1c9c54b89eb008b) (w 0x205440b882b0e32 0x1acc6ec8c011032 0x365434c89a510da 0x3b1c49f81390396)) (q (w 0xd9c1be837b06ee 0x224448089390642 0x11441540cb9262 0x2a5c4f589a51bb2) (w 0x72c60087190e4e 0x21b440c8815102e 0xdec1bb8ab10d66 0x2244480893906ce)))) (q (q (q (w 0xfca022c6990aca 0x1674238825d00ca 0x1c6454b89eb132e 0x24e440c8815102e) (w 0x265c56186a480cb 0x2f0412e834d0c66 0x1a8431f8dad126e 0x376441580651d52)) (q (w 0x2b5c0de81ed134a 0x40407e80f310da 0x270c44889011272 0x24d434388d31af6) (w 0x1a642b286d50d06 0xfce1a78ab280cb 0xbd482545db83ae 0xccc6a145e7847a))) (q (q (w 0x3b480883350742 0x21b456b81bd029e 0xc7c02e80650bb6 0x22442b28699008a) (w 0x24d406581311262 0x270c34388d30d06 0x32f2032c6d51af6 0x2e5c80181fd07c2)) (q (w 0x102448985e714b2 0x303c328865300ba 0xe6c1be8c9f08a2 0x24d40658065127e) (w 0x270c49988d30d06 0x2f1c34385110a52 0x224447586d51af6 0x3ba2032c6190816))))))) (q (q (q (q (q (q (w 0x9c422084b30cb6 0x251e22e80aa87c3 0x1012519c61b1b39 0xc8c32684f5177a) (w 0x26ba326c5ed0bde 0x37bc5634ac39486 0x385c2034b918216 0x7240e38824972f)) (q (w 0x32ee03083249803 0x247a65ec57f193d 0x26aa6f7c82b00ee 0xfdc27c49ab8272) (w 0x2bdc15482549be3 0x129a154c21500f6 0x52c7a944a78b02 0x41461df8cb8a097))) (q (q (w 0x37c2829c48b0cdd 0x22da82ac5810a16 0x3612553cb4b154e 0xe626c2c50b0b02) (w 0x12dc7be439980ea 0x38062c08e00a0af 0x25ea77fc4b71dfd 0x10042f5497b80f6)) (q (w 0x52c1da50598cae 0xbc4072505b829a 0x32c282fc4c120bb 0x24740ae8163007a) (w 0x33cc0308f229963 0x3cd61a68f349e47 0x135c01e801d18ad 0x41860ae816309ba)))) (q (q (q (w 0x267c59a8ca91e6d 0x418e0a580ee9e6f 0x24ae49587691c49 0x29ea832c39b127d) (w 0x90c191506780c6 0x351e6a38d628487 0x23aa0abc1570645 0x180c6bd906984c2)) (q (w 0x24cc832868711a6 0x984499506b9816 0x419434388d31816 0x21b41b38ab0a0db) (w 0x40241778dab0642 0x90c83688eb0daa 0x159434388d31122 0x41940a8906b1dba))) (q (q (w 0x2b5a121cc0b1266 0x21b4834906d8daa 0x41ac121816b1b2a 0x22448328c0b1266) (w 0x313a0b5c68711a6 0x159c2768ac5102e 0x376423a86488487 0x24d42fb85bd1ad6)) (q (w 0x1f6c3de82430d06 0x1eb43d8899b1322 0xfa42b381d109da 0x240429389c31266) (w 0x524498813102a2 0x2a22121c16b126e 0x854613825506ce 0x24fc3638683126a))))) (q (q (q (q (w 0x20ac0e682d51872 0x18c045891f0bf6 0x2a1c0be8bff1172 0x24c40b589371122) (w 0x39840a087930292 0x90c1a2814510da 0x2fea23ac68711a6 0x1a0c34b893514f2)) (q (w 0x159c557893f0d8e 0x11d40de81eb1266 0x234c4368243068a 0x24c40b589370d0e) (w 0x159c56542438292 0x2a2412a44758386 0x4172543c2d500f2 0x130c0fa808b0162))) (q (q (w 0x11d44998a871056 0x85461383670f46 0x1a5c45c85f517f6 0x52449888911466) (w 0xd0c0a081450f26 0x90c0e1868711a6 0x2a2634189350d8e 0xfa42b389d51b01)) (q (w 0x2a2429389c31266 0x4c40b5893702a2 0x2a2612181491262 0x313c40c87711d31) (w 0x90c544893f06e2 0x524498868711a6 0x19045c7832a8487 0x26e46b582351642)))) (q (q (q (w 0x1d6c5258c050bbe 0xd3c34c88350eaa 0x37142774a898b7a 0xa14544867f1e0e) (w 0x244c36f83671f7a 0x24d41b285bd042a 0x183c45c8bb5069e 0x2c740fb886d0bea)) (q (w 0x24e44808fcf1c1e 0x1e4c00b81311122 0x23ac36a8141028a 0x90c032891f07d2) (w 0x1a1c469816b126e 0x1b7e0a489310af2 0x24ca544c1e920d9 0x15e434c86df14e6))) (q (q (w 0x524498868711a6 0x90c4758a8910da 0x296448946df9122 0x29ce1be8bb506ca) (w 0x29cc52285671d85 0x24fc341837d126a 0x5ac49b86870dbe 0x247c36a81491262)) (q (w 0x90c4758a8900ca 0x12846e742439122 0x8c44158bc300f2 0xdf4539831d03e6) (w 0x2a244368d95127e 0x1a1c46988910daa 0x24dc2fd83e90486 0x24d236fc56702d6)))))) (q (q (q (q (q (w 0xd140e8868314f2 0x24dc2b386df11d6 0x1b7e34388d302d6 0x2dd2522c2430641) (w 0x5ac49b8aa30bee 0xa7464380de9b8b 0x20ac04b826b1dd2 0x24d2643c4950942)) (q (w 0x18c601826b0442 0xfa42ce8dc50f7a 0x321c2b3816b126e 0x90c191823f047a) (w 0x321e36f88b90c36 0x30f46e2caaf127d 0xbac6434dcf9122 0x234c1a28dcf03a2))) (q (q (w 0x1b7c45c82430d0e 0x21b46ca893e8dbf 0x1b7c4758a8906fa 0x1a1c4698891148a) (w 0x363c7f18bce8dbf 0xc8419182bf048e 0x3712522c527163a 0x19434b83450d8e)) (q (w 0x1b7c48f89c317f6 0x291449988d302a2 0x196343816b0486 0x1b7e4758261127d) (w 0x3b74498816b1799 0x1b7a643c15100ca 0x321c30d8a331af6 0x291449980651dba)))) (q (q (q (w 0x1a1c46981510486 0x2f0c3de406582d6 0x90e6d7856702d7 0x13b236fc21f04c5) (w 0x31a64cd8b8718d2 0x38c44982c104d1 0xbdc26181ef0c36 0x1ec6f7886d1172)) (q (w 0x1c3c70a8deb00c6 0x24d42fb840b18d2 0x19442686c907d2 0x1f7c6f78bb298d3) (w 0x310c07e81bd03f2 0x3f3c118886d14e6 0xc0c63488eb181e 0x213449a840b1122))) (q (q (w 0x29ce36485d700ca 0x35ac75f85370c91 0x11cc4c8899b1496 0x5843ab87110e1e) (w 0x17dc2de85d71326 0x1a1c469453787d2 0x213409c8a730eaf 0x2ec41d14a7380ca)) (q (w 0x2f8a634c1f11767 0xe6c49b4c878d0e 0x22e2539ca731b5f 0x138c205852d1466) (w 0x36bc1f48af100ca 0x1944268a731266 0x78c1a28a7894e7 0x29e62b28065109a))))) (q (q (q (q (w 0x32c76181310089 0x234c53c88eb0daa 0x213427189350d0e 0x29cc49f856500ca) (w 0x4e40e58d1c808b 0x15941b389831032 0xc9c6b58a108197 0x3cd433d84cd056a)) (q (w 0x27ec35983e5106a 0x26c427689ad09d2 0x1cdc51589911336 0x8c40988af70e72) (w 0x2404065831f0642 0x1a1c46985651272 0x194426807b0d32 0x1a1c5f188b90bfa))) (q (q (w 0x24fc49b84e30816 0x1165398935008a 0x1cda065c1df14f9 0x1f345bd4a799cb2) (w 0x35d440688090dee 0x20ac26186730c5e 0x29e412a82c905aa 0x1b4c1a28699042a)) (q (w 0x2bda53cc8d30c06 0x8c407e834f150a 0x3f3c604864d10da 0x85453c88eb0c06) (w 0x102c448868711a6 0x213403d8a73127e 0x17f4022893300ca 0x18fc6b24a79926a)))) (q (q (q (w 0x3a3c12a8cbf1d42 0x292c39e8787180a 0xd3c18b87550eb6 0x17f403d821501fa) (w 0x24d4436875707d2 0x1b5c53c8937109a 0x3f3c03280451266 0x1d5e02289331122)) (q (w 0xfa43ab8f4511d5 0x213403d8a79126e 0x1d5e539893f00ca 0x58253cc60b1c8d) (w 0x23ac4158def03be 0x19aa0efc2f505ee 0x18fc38781df1fe2 0x300c369861b0462))) (q (q (w 0x4e42bc8e851b86 0x24d420585bd07d2 0x29cc49f8065109a 0x1d5c45c80451266) (w 0x138c64340458d0e 0x1f745798d2483bf 0x17dc0224a73995a 0x1d5c45c81df126e)) (q (w 0x284a022c9350816 0x186c52441df8a1a 0x28dc33d88de8eaf 0x16242c38f7c95e3) (w 0x32b636385dc96f7 0x9e613f82790559 0x17dc0ca844f0ef9 0x32b4342878f1122))))))))) (q (q (q (q (q (q (q (q (w 0x44003800d1146 0xab65f9889504f2 0x22a4156901f04f1 0x9e4341889c84f3) (w 0xab641f82799152 0x1df6105800d1d5d 0x5247cf8da109fd 0x7343f648918a12)) (q (w 0x11e623c8a108fdb 0x39ca44ec0fb1e31 0x1b5471748a394ce 0x3476203850094cf) (w 0x2f626b2c481080d 0x1b542ee4bd98a9a 0x260a6d7c88d1b43 0x2b1440b8f6306ce))) (q (q (w 0x9cc7a9813109da 0xab45f9889507d2 0x22b42bc8daf107e 0xab45f988951ee2) (w 0x1c008891b107e 0x15ac2ca4273801a 0x2b160828af0915b 0x3042578c6d71fd1)) (q (w 0x151c2da4c118b06 0x143427c4daf8afa 0x3d408186e89b87 0x111603d84449b8b) (w 0x31426e7c57d1c2d 0x130c7654def839a 0x19d45f34e2f8db2 0x17460746758cee)))) (q (q (q (w 0x19d43514be79446 0x454091879a8ceb 0x5040a2879a9c8f 0x22c03f879a9cb3) (w 0x3a3e08290249cc3 0x3a663b4899f0d55 0xfe630483f91aa5 0xc52304c99f1f11)) (q (w 0x20d2582cb05165a 0x1bce515899f0de6 0x182253ec1e514f9 0x7341ca46099456) (w 0xd3c5c84eaf85aa 0x26444f084d29723 0x1a1449f49e193c6 0x2bcc692827c9d87))) (q (q (w 0x1f243e8899b1496 0x411a13ec3e90b7a 0x952579c07300d6 0xa7c41e4ecb96a6) (w 0x36a14ac271052a 0x7b441ec0e5090e 0xb861708bb09dd3 0x2bd62508af514f9)) (q (w 0x1cea78cc295045d 0x322a7b8c563092e 0x2d4c57b4c8b8296 0x152c0044b5380f6) (w 0x16f46b44f898aa6 0x38662a68e189ad3 0x3f8e07580ed033d 0x407e07e834f062d))))) (q (q (q (q (w 0x69c823c5410321 0x166423984a2a0bb 0x3b1c2cc44a38b3e 0x68419781a6a0cb) (w 0xd2c0ec83948343 0x41a63698da2865f 0x13f26b4c2151ad1 0xbd4132506b8afa)) (q (w 0x19e433f8bdaa0df 0x382e0e68e0aa0e3 0x3cfa65bc6cd196d 0x32243a388f70596) (w 0x1c644cf8ccb194a 0x16643e387bf0ee2 0x78c46e88cd0ab6 0x3cdc4f18d0ea0e7))) (q (q (w 0x127424b87110596 0x1ec68d8b7315f6 0x2bec4c788ae95f7 0xc6c2f788db0bee) (w 0x2b3446583670702 0x1a0c64f86c111b2 0x234446e88cd1106 0x52c3e281cb0262)) (q (w 0x235c279814d09ea 0x144434288d30bc6 0x13ce34b85151086 0x1d445088cf519a1) (w 0x167c632849d092e 0x1dbc3e38ca9194a 0x1c4438b8719133e 0x1a6c76886a289eb)))) (q (q (q (w 0x127424b87911276 0x1f964cf89e30fca 0x1dc465288f70725 0x33d43f2859f0f8e) (w 0x40a23f2c99f1952 0x1f943df859f18ca 0x2dcc09b86e90dd6 0x13d46448c73195e)) (q (w 0x34f43a444f583c6 0x18ec62646eba05a 0x110422485568fcb 0x263e2b28d368aaf) (w 0x2bee67283f70011 0x14fc24184611ef9 0x25ee4bd859c989b 0x31ce46c844f11b5))) (q (q (w 0x12b625c84ad1ef9 0x1b4c644c5271b45 0x110c2a880ba995f 0x334616380c88177) (w 0x4142672c52717a5 0xcba3e6c8090f9a 0xdc45404d0f9d32 0x2c742938bcc9a6f)) (q (w 0x113c5934da39816 0x368c65788d911aa 0x2c7460588af11b6 0x3396672861911a2) (w 0x1af26d1c34b1a6d 0x113c468465f8cbe 0x180c30c88db1da3 0x234c00088af1e6f)))))) (q (q (q (q (q (w 0x1bd2814c5f511ba 0xb546f746f583ea 0x41d603d8c5c9bdf 0x2dea162c2c50505) (w 0x19fc5644b7b88c6 0x41e60f68822a0ef 0x177a83dc56d11c5 0x177e2de85fb1c22)) (q (w 0x12b282bc4ab20ad 0x12b62da85bb0afa 0x380483ec5511ef9 0x12b60f784ad0a92) (w 0x2fd47678f6b0b69 0x16ec2be90569ed7 0x15f483e507f8b6a 0x7c45fa8f6b20fe))) (q (q (w 0x2a6e0e48a9a9ed7 0x1ec83ec1bf18b5 0x22bc56688631f26 0x77c30c8f6b1b6a) (w 0x339442186d70b22 0x1a1446986830a1a 0x3dae36b850d0d2e 0x234c4578bc71da1)) (q (w 0x17dc4684ed191b2 0x234c46e8af10002 0x3b4434188d90d0a 0x235446d86850d06) (w 0x3cdc4694ed19ed6 0x3cde45788d90d0a 0x19cc33882a30589 0x2cd460c42c5865a)))) (q (q (q (w 0xea41d3833506ce 0x35643cf4c198d32 0x1bb41188c249ab3 0x19cc31f862f1fe2) (w 0x1bb62de85f70ce2 0x1d5c602820d1d21 0x41fe1b28912984b 0x6f40e28ad710c5)) (q (w 0x4206441856d1cd6 0x18bc41182f90cdd 0x2a7c73384950942 0x2eb2841c56d0396) (w 0x14446be50858aca 0x350c729858aa10f 0x1afc36083a10ca2 0x2fc1e28d548b17))) (q (q (w 0x6ec269859708ee 0x266c39389e30f7a 0x261429a87b50f5a 0x4e471c8f7d175a) (w 0xde44c58d430fca 0x208c0f0858b06ce 0x220c46e88cd1622 0x6ee46a84c711ae)) (q (w 0x11de365837f1855 0x134c56686190375 0x131c34188d90d96 0x278c44184771762) (w 0x1a1446989850f5a 0x6ee46a88430272 0x22bc5c583991045 0x1c640dd8f7503e2))))) (q (q (q (q (w 0x234c36589850f6a 0x1a1444184771762 0x2354421813911c2 0xde46a18bb88377) (w 0x156c2b386c111ae 0x235423b86cb0376 0x350a0ddc88311c2 0x7a46d583a306f2)) (q (w 0x220c23b8bb10376 0xe920ddc8e10d96 0x180c5bd44779762 0x220c3258d3b146a) (w 0x6ec728858b8d96 0x10f20ddc8e10d96 0xbd4341861b1f36 0x220c36581bb115e))) (q (q (w 0x2b046d541bb91c2 0x14444ef472783d2 0x1e940318c249583 0x17dc4218c5918ba) (w 0x28cc46d85150b7a 0x23644688acd0b16 0x235c36586831582 0x234c0dd88630bc6)) (q (w 0x210a5bdc8e10d0a 0x1a0c56690750ba2 0x22bc0dd88630b16 0x1a14469840b16f6) (w 0x162e47085e311ae 0x23842c5908711a1 0x23642fb89dc8b17 0x174646e86830002)))) (q (q (q (w 0x2776341839b18e5 0x2e2e2e88b7b915e 0x235446988e111a2 0x4e45b44bb98b16) (w 0x210c7c981d7184b 0x2ee4291852911ae 0x6ec43188e111a6 0x2384342858b11aa)) (q (w 0x1a5c5198f368377 0x23840dd86cb0d06 0x2d720ddc58b11aa 0x235446984c71f26) (w 0x1b545e4458b9086 0x420431f90829773 0x23545e6884300f6 0x236446983bf089e))) (q (q (w 0x1a0c46888db0d0a 0x238436a8d7d1772 0x257412481bb11c6 0x299c457495d91c2) (w 0x23824aec8e112ba 0x1a144704bc98d06 0x18bc3e6867498e7 0x1b5478b866b11b6)) (q (w 0x39aa33ac61b05ea 0x18fc60c81bd0ada 0x234c1df86750f9b 0x1b540dd88e318e6) (w 0x23845e488d905ea 0x144400088d48ceb 0x237433a88d11376 0x272233ac95d11c2))))))) (q (q (q (q (q (q (w 0x210c46a89c9898e 0x30664dd8a090a22 0x25744708d5591a2 0x236c3e68f169b57) (w 0x1a0c46c8acd0bee 0x102c33a81bb11c6 0x238436a82f51b56 0x41ea33ac8e1164e)) (q (w 0x41e483647cd8376 0x41d454f88630942 0x3f9c457888300f6 0x23843418acd0cea) (w 0x1f342058c7311a6 0x1e7c36d8f168f9b 0x131c2278ac911b6 0x1f34421851511aa))) (q (q (w 0x31cc469868311b2 0x25740dd88e311c2 0x23846aa8675115e 0x148c737467592ba) (w 0x19d446b8ed10dae 0x18fc6b146db91c2 0x18bc24a89b10cd2 0x1f648148c7f0f3e)) (q (w 0x1a0c46c8fe71592 0x23445f188af00f6 0x3b4436b86990db6 0x13440dd88e309c6) (w 0x19d446b8ce51086 0x2b9236dc4c711c2 0x2c9a170cbd505c2 0x235a36dc8e10db6)))) (q (q (q (w 0x19d647086751ed6 0x19d446a85790db5 0x36320ddc1bb11c6 0x2e5c6b946758966) (w 0x1f362498cd08db7 0x220e039806b0dc5 0x117c212868907b9 0x144c6c943dd89c2)) (q (w 0x33cc7918404884b 0x241c7c98b7c880b 0x415c2a3854911a6 0x6ec465869919ca) (w 0x37a4406495d91c2 0x3e4c09881d50d4e 0x13f44698863120e 0x339442185470a92))) (q (q (w 0x379c7be4a9f8d32 0x31344ae88d5153e 0x6ec46588e108c2 0x170c421495d8b56) (w 0x1ea438c88d719ca 0x17822e1c4c709ae 0x16be4708c4d0b5e 0x15244698f930b85)) (q (w 0x33940dd88cb0a8e 0x235c82b88e111ae 0x178624089988b87 0x2a7e205839b1ac9) (w 0x35cc54f85af11a1 0x23542f08f7d1c2e 0x16ac4ae88e30b86 0x23842308c4d11ae))))) (q (q (q (q (w 0x13f421084f28b57 0x10866b988e1189a 0x35cc2108d3b1ac9 0x10864708c4d1c2e) (w 0x1d2a2d7c39b11c1 0xe4c6548ca5059e 0x1dc44cf8777087e 0x1f1c3df8563059f)) (q (w 0x131c0f2859f13ce 0x113c0ca88ae8727 0x208c26088d10bee 0x237446688db0726) (w 0x16ac0dd88cb092a 0x313436083670a6a 0x108446a88e10736 0x1f1c16787be8727))) (q (q (w 0x130441181e50b3e 0x16bc46d88e707de 0x125446e88cd0726 0x14d40dd88cb0b56) (w 0x235462686c106ce 0x23644708b270842 0x3e0a167c8e10d06 0x23521c9c3e309e6)) (q (w 0x238450485151716 0x17dc1c984128843 0x23445668d3b11b6 0x2a744e488d50a22) (w 0x210c0f1859f0f82 0x1a1446c88d30842 0x125432f82cf0d06 0x232c47085ab189a)))) (q (q (q (w 0x359c2cd42cf8376 0x1fca1c9c56d06e2 0x6ec46585ab092a 0xb3e16788e30d32) (w 0x118416786850aa9 0xb3e47085ab0b22 0x2ca2210c0991229 0x16ac16781d10726)) (q (w 0x125447081bb1196 0xe4e57d84fa859f 0x2f72279c4411c99 0xeec26944fb85f2) (w 0x16be35786b28b57 0x104c20d804107e9 0x15a424b85948083 0x17860468c7c8b87))) (q (q (w 0xb3e2dc82cf0b69 0x197e0818c5709a5 0x2cf2357c14b0645 0xba3f9c2f90db2) (w 0x1584508402f824a 0x25762b68caa922b 0x3df2504c6d91c31 0x387254fc57d0b02)) (q (w 0x1a641f94b2983c2 0x42c5488ac687e7 0x1efc4f187c70dee 0x1408e80ba9523) (w 0x15946604b3d83d6 0xcb414b82b896fb 0x2a9e553815e8573 0x3a1a324c5d70c91)))))) (q (q (q (q (q (w 0x25c7044b8b83ba 0xc04288a4972f 0x14a428a86871fba 0x4dc45a460b8c16) (w 0x4cc78448a58266 0xdb41b486e697bb 0xffe1ff8f508dcf 0x3082201c4031ea1)) (q (w 0x5346104be3828a 0x2a6c0e48ae2989b 0x31f61be839e95c7 0x2cb263fc1cd105d) (w 0x7fa58fcb1f0216 0x13247db4b2d81be 0xcbe16a832e9957 0x3aea660c51f1cb9))) (q (q (w 0x28421dac3b7076a 0xe3c35582ab08ae 0x33466528ca9072a 0x3ab21a9c32706a5) (w 0x7bc6514d3b81fa 0x219c20384fe9aab 0x197c26e4d8d9d1a 0xe3414586a48cbf)) (q (w 0xad46b1428b8692 0x28b426c4dab9306 0x151c2a68826945b 0x251e14989469bcf) (w 0x92a6f4c1491cb1 0x142c253424b84ea 0x38260a4904e894f 0x19d235ac5ff0d69)))) (q (q (q (w 0x1b2c64f46758c22 0x387628889f49c2f 0x2ea5cbc61b172d 0x17ec59840bb800a) (w 0xb1615c82c49663 0xd4a58fc34f163d 0x189467643538c46 0x39363208fa099db)) (q (w 0x3dc21fcc44107f1 0xefc4f04e5187ca 0x35a62fc8d6893c3 0x2d2247fc3af11fd) (w 0x3cc17f4b4985aa 0xebe1d7870c85ff 0x343a23ac34b08e9 0x544553470d8696))) (q (q (w 0x2a4e7028a92954f 0x2bd2579c07b15e5 0x7046ed4af583ca 0x1d8e3b18cd09a1f) (w 0x322668c11b1415 0xaee07280dd0576 0xddc7de8a071d4d 0x376e53b82411d12)) (q (w 0x3e1c304862f1c75 0x38ee1a2899f0772 0x62e5d8818b0e9d 0x1d3e36c81f71eb9) (w 0x2e42729c6cd2041 0x14fc5064b91a0e2 0x396636c81f70e9e 0x156272ec7a3063d))))) (q (q (q (q (w 0x3d5421f4e6f8882 0x4ec09a896f0602 0x188c314826d1aea 0x32da09ac96f087e) (w 0x15bc2d7413b946a 0x9b664287f1087e 0x1a9a180c3b71b3d 0x27fc71246298d36)) (q (w 0x18ec23647f1989e 0x347265bc0bd190b 0xc7a68ec00b0296 0xd3c4db4e879f7a) (w 0x3a9e0918318936f 0x2da2756cc0b1489 0x6fc42581931676 0x112a59dc1510272))) (q (q (w 0xc9c676444b85e6 0x3aee3648d5a96d3 0x273626389cd1d7d 0x3c92768c4c711bd) (w 0xc0c7564f098bfa 0x163a791c6851e2f 0x14bc2dd853f1cde 0x19ec6c4452f8a4e)) (q (w 0x10bc2328d528a7f 0x3afc4d484449b13 0x2d1459849a9898e 0x4e44d44b45898e) (w 0x1ea433e8b5a9cdf 0x41410a8ac5146e 0x2b1652a8bc48cfb 0x4aa517cc49145d)))) (q (q (q (w 0x25475c4b5b8a9e 0x904398864c9893 0x41bc77c8f189d73 0x2df278cc2f5181e) (w 0x2df638787190f8e 0x2b5a792c0b520bd 0x8941354f3783d2 0x25bc68b87a89ea3)) (q (w 0x3bcc2b389ac9a2f 0x1c443878a2b1336 0x4147824f5582ba 0x3dae30284089e0b) (w 0x10c27b8c1cb02c5 0x150c0c74f75a086 0x132c64a4f9b89fa 0x325626e84d70992))) (q (q (w 0x39260a385131c91 0x19041f38e111371 0x1a1c4a54e118bfa 0x3f7633e8fa191aa) (w 0x298226fc61109bd 0x281c36f4a618482 0x2b236fc3771f7a 0x10c12680d5051a)) (q (w 0x1ec4be4043808e 0x2b663988d2808f 0x25bc0348cb31ddd 0x2d7206ac1031f82) (w 0xacc06a84d71a2e 0x284467a8f3f055e 0x131c0f1843f0ea2 0x3ada06ac55d0ac6)))))))) (q (q (q (q (q (q (w 0x3e5a146c9e30f7e 0x135c26983c51792 0x23542638151051a 0xdb479f428d91a6) (w 0x3bbc6e2874919ea 0x23743b88719194a 0x131c26b81e3119a 0xabe46a88d31952)) (q (w 0x238c21f8f1d1c0d 0x15942b1855d11c2 0x1ed43e385990ab6 0x78c46688dd055e) (w 0x135c08180f5051a 0xabe46988d5098e 0x27ac7778baf0b31 0xabc406880b0e32))) (q (q (w 0x237426b80f50206 0x235426381e3119a 0x572157c28d11a6 0x1574272843f1f82) (w 0x166465480d50ac6 0x1efc4058ca51dde 0x278c52187710e32 0x234c14682af0f52)) (q (w 0x23540f188cd11ba 0x57481b816281ab 0xabe6ce88e2851b 0x32a44068771198a) (w 0xace0dd88cb11c2 0xd243198e990729 0x40b415744e585a2 0x6ec46581e311c2)))) (q (q (q (w 0x171c6a68c98855f 0x58412682530086 0x3fc7e080690466 0x16642cf84731962) (w 0x1c4c38389eb123a 0x278c4cf8777155a 0x1da43b5876d0ede 0x1c143a582cb055e)) (q (w 0xacc27288cd11ba 0x35447085110c32 0x6ec46581e309a2 0x11ac31e404391a2) (w 0x15946d54069854a 0x3df42038b9e81ff 0x9363668e928467 0x1dd2152c1f314e1))) (q (q (w 0x134406a42af8e86 0x11ae0f1859e81ab 0x148c4dd80d511ad 0x6ec46588d10a22) (w 0xfa45668bbe8b8f 0x178c34288d511a6 0x1c1620585bd0b7e 0x177c07a81031641)) (q (w 0x239c3828b450c66 0x178c46a839b11b6 0x1ec2fe88cd11ba 0x234c20585bf159a) (w 0x3d12382c8e10d0a 0x232c03d840b11ce 0x175c38288e30376 0x24764f1865e8eeb))))) (q (q (q (q (w 0x177c3188783046e 0x1ec2fe8bbf154a 0x129468d45df8b7a 0x2b8c0e482d519ea) (w 0x13fc54f813108a6 0x38442ef83e31b86 0x31cc28688d3159a 0x16fc46e877511aa)) (q (w 0x164403d85fd0816 0x238c0dd88cb11c2 0x143460444a58e0a 0xc4e49d83128bbf) (w 0x1d044f18b8112e6 0x1ec2fe88191026 0x2b0c39f89728eeb 0x3b4c7e0836f1422))) (q (q (w 0x8c43ba826d0d62 0x17f42f585ef0c7e 0xfac1f1869900f6 0xdbe46d88cd11ba) (w 0x4d23bac6310fb1 0x24ec5f684eb0206 0x1e044f1899f1336 0x23341b78aa50f06)) (q (w 0x1dd420585bf159a 0x139a09ac699098e 0xf942ba8aa5133a 0x177c46a84c7026a) (w 0x180c34288d3159a 0x1c1447184a511b6 0x16fc47081bb1196 0x4e427641358816)))) (q (q (q (w 0xf5e1eb84e086df 0x236a1f2cc291225 0x36d446c8c870bee 0x234c00086831fd2) (w 0x138c2c888dd0d0a 0x131c62244a58da6 0x238c34788d28e0b 0x6ec465839b0d0a)) (q (w 0x3852347cce51086 0x234c263813916aa 0x1ec0dd88cb0d0a 0x12944578ce51086) (w 0x1a3e347840b11ce 0x10242328549001d 0x1af46c48e650b16 0xe647cc458b8b62))) (q (q (w 0x1ed42a887190b76 0x15fc5d584e91efa 0x72409c858b0ab6 0x138c465839b1126) (w 0x210c2e38683097a 0x234c26386d3115e 0x6ec67284a518e6 0x129634788d10c32)) (q (w 0x131c252869511c5 0x6ec4658c7311a6 0x2baa252cce51086 0x186c27c86830916) (w 0x13f2245c6d30a1a 0x210c5a4858b8262 0x129446a850d19ca 0x171e0dd88cb06e2)))))) (q (q (q (q (q (w 0x22bc2e38ce311c5 0x15244118f7d0916 0x1b4c54f85b1095a 0x122e25288d50a1a) (w 0x16c42248c730ab1 0x235428686d3153e 0x8ca245c48b094a 0x14347be8dcf0bbe)) (q (w 0x356a119c4a511aa 0x129446a82330c32 0x2352245c48b0da6 0x332a2e3c4a503be) (w 0xdc409a898313fe 0x156c2c188e30392 0x232c46885df1c86 0x143467288430376))) (q (q (w 0x129446a868311b2 0x171c457848b0882 0x208c2568906826b 0x23542868e0b071e) (w 0x6ec46581c9094a 0xdc467d8ce51086 0x6ec46586990ab6 0x1f146a581fa895b)) (q (w 0xb3c2d88ef10aa2 0x178c67f88e3095a 0x171c45781350c32 0x143467281bb0916) (w 0x4d636984a511aa 0x12f425b84ab0465 0x2546a44135826a 0xb3e0bf80ee8467)))) (q (q (q (w 0xdc40e8856d157d 0x238c252c6990917 0x4d446b86970d8e 0x12b630d81bb1196) (w 0x232c09a848b11ad 0x238c2e3c6990376 0x6ec83988ca8bbf 0x210c593813511ae)) (q (w 0x12b41cd8bcc8bc7 0x178e25688af0bc6 0x3c82347c6311781 0x177a34ac3fd0132) (w 0x178e6c985df8bc6 0x1f743bb89eb0945 0x310446c47dd8fae 0x1f7438c83989277))) (q (q (w 0x2c8449d47dd8fbe 0x2d4408180f50fba 0x78c27288cd11ba 0x1e742fc81bb1196) (w 0x4d446b88d90086 0x1f141ea84fd0262 0x22bc05682b31de2 0x78c256840b0bbe)) (q (w 0x4d446b85e31086 0xf8c1dc81bb1196 0x13e41fd88db07fa 0x4c480a43d58bbe) (w 0x11ac41184fd0f8e 0x22bc21c84950982 0x6ec46583d50bbe 0x210c09a88d7095a))))) (q (q (q (q (w 0xd9c6d943d58bc6 0x128c3758b4911c6 0x1ddc3b787c70b32 0x58438887170e32) (w 0x78c27288cd11ba 0x232c05680430f3a 0x102c09a88d70376 0x23641ea80630b16)) (q (w 0x177c45782b30d06 0x178c42181e3095a 0x6ec465813511ae 0x13d446940438c32) (w 0x232c46688dd18e6 0x234425688af0376 0x10e09a88d70086 0x177c0218d931085))) (q (q (w 0x110422485548087 0x35606a8b26815b 0x235c02181bb1196 0x159473342b3826a) (w 0x28cc46c88e30b8a 0x6ec46581e30d06 0x234c000813511ae 0x22bc02188d50d0a)) (q (w 0x1662159c8dd0566 0x131c2b284d313ca 0x1a1451988d311c6 0x235c0dd88cb03c6) (w 0xacc02188d5026a 0xb444e886f88567 0x35445743498692 0x10c0dd88cb0566)))) (q (q (q (w 0x238a06ac13511ae 0x241c0ee898f195a 0x210c0dd88cb10c6 0x235409a88d701aa) (w 0x31b462742b38086 0x208c47181e50aca 0x235c1598421195a 0x23540dd88cb026a)) (q (w 0x35606a88430086 0x10c46a8a3316f5 0x35446885c711c6 0x27547da4043964e) (w 0x277446840d58ace 0x145446a852111a6 0x174445742b38086 0x234c2e388e30566))) (q (q (w 0x10c28a852111aa 0x26c46a342b391a2 0x78c2cc87bd0c06 0x6ec465813511ae) (w 0x10863df89ec87ab 0x235c421856d07a9 0xacc1cd88e3026a 0x10863bb842087ab)) (q (w 0x128e24b83e7166d 0x1922256c4f5115d 0x86a27ac7811496 0x105c692806b04fa) (w 0x16f446684f51662 0x232c0f185f70946 0x9f609a88d70376 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6235476935654773530676),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(23,8117540287059971874949),(31,1117016417478754461),(32,6653437518339196800118881595760708),(33,136903694647348),(34,9187505485976468881481),(35,29319919442325929816432660),(38,124824173590529663033212935),(43,122607224676495),(50,136903425990740),(52,15906668685),(62,178283314408939000453610389508),(86,123160135106767),(93,8301958159064376705157),(101,11806208974137992618001),(106,436896997308899350),(124,9408956494009484419229),(127,1720444883154165807),(135,15717068780757343856017412),(136,25388475337673277540712452),(149,8117540287063193264261),(150,954848893044170887),(154,136904298627124),(157,77077581330138034060402850),(169,1585320400047841297),(171,1121523314164154465),(181,106691540967680800759291942),(196,986374640124461203),(197,8080543201828881580189),(202,761166618121920597),(208,544751652366511396798814388364),(220,14130629332913497522198),(221,12953485364),(239,136904298913961),(256,15089819494550180372486),(257,7969754636150751002757),(258,972895727750684820),(259,1040449724912705683),(267,107598235323386772274356229),(269,7221260807318735326679160785797124),(276,810742502202318980),(277,1026915284316102788),(278,1026919682362613892),(279,1026919682631049348),(281,70125667467949770584432773),(284,1540282755445891091),(285,792370484953813609180878397446),(289,257522661590274381332865359910),(291,1035923583082487942),(293,7121222419309793493125),(294,9408852909568586064073),(295,89464348029142593159110694),(299,1585336894333050960),(301,15237474523479968129046),(302,262474421489161483201370275844),(304,69825498456117),(310,8276168942867201505423600160178242),(311,1769972931565568044),(313,10939588632),(315,487301631484059930168359169164893738811396),(316,12886237337),(318,218523087413988859356331669755689203593934785074331673),(320,8782540869556344792471200375939080),(321,102266259734690),(325,14020966714974589665325),(326,1012719580152844817852717539348),(327,17114652841),(330,9445877007603427811493),(338,7969898769480768733329),(340,732891939054826197901163962393),(342,12886237208),(343,2150158272584468679683760567369732),(345,1121506270458880052),(347,1035925232349929606),(348,105016045478050),(349,62871743399174749788635270),(352,13825794191),(354,9445777915214869012642),(358,14610298719827592028177),(359,82473305399323),(361,169328750534692),(363,12130544221903226470881691335905116169),(364,32038895664264827462058000),(366,6678482549341814923397),(368,9445602249538553487505),(381,186922815889476),(383,3209972179399069605907),(384,65289927088808932613865604),(386,10330613552982870114321),(388,1153061707238924439),(390,148568824826192081376132628492),(393,31058091870265410000585296094775550703545490964521),(405,124826092160020613624643610),(407,1441187617638162449),(419,11806208965891655467037),(420,4501460453284643151904),(424,69786619946881769815988435559662125073),(425,32945590051500394952376348),(426,869298644079460514),(433,105565801316527),(434,103915929854108),(439,1540282755446259737),(452,4685909891720541683777),(457,549711271869839665271319838870),(459,7748194942240954458372908090081324),(460,1261030437330010129),(461,17114800359),(469,80273342496835),(471,14648255077280830267396),(472,8376949633909195151592244694401028),(473,548888),(474,571993587560425658023180025988),(475,896305396087570564),(484,11953868503918762827780),(485,32946918275626545650696196),(490,1121523314231509044),(491,8117540287063461625989),(492,1026937276964864197),(493,584377824689800799288105926788),(494,66498890031626076663390340),(495,1026937276696404100),(496,76775349870719781553152165),(498,131407076114600),(505,4685909895566684586013),(506,12027736550504854511622),(508,616563963442890313427863593161),(511,127558852616327),(513,127558852731015),(514,9408879935014238273736),(515,1035941177416278150),(516,1035945575865442438),(526,436896998114205718),(527,567642167764628043597491691458048284762148),(528,3726679198787596525600),(530,122060220735641),(538,574473699433001609407595872390),(541,1513259508011958288),(542,1153061705292939440),(543,15053020595190753755202),(546,84627943648308485461057558),(547,932334193106534532),(549,8560194579840548241553),(550,986377388634980484),(551,3800484190580992712745),(552,1148554810150625470),(561,1153052362061488304),(565,1585320400517603353),(570,436896996973330461),(571,633883637795466583818462560413),(572,2150170653798176453410861072367660),(574,1148548761964495038),(575,124825649582289029129879566),(578,1144045712428376238),(581,69827176439873),(593,31435871776152142173732896),(594,8523620417),(595,9445746396616157946057),(598,29911037612446628536868446622292803609),(610,972895727750684808),(615,68010268698602296885616785),(618,240188780588241035894852943892),(623,4726348672437872356918241061445768),(626,454899299512557600),(632,876630),(633,139653010940109),(637,9445602264933595324561),(654,1153058408100339881),(663,42540448213718784994843549350277382297),(667,20937430271891785886033951411335774216),(670,15827855906080488570906),(671,1932098671672328212),(683,123160135065756),(710,1144037465621504206),(725,1531270608053706825),(727,115465919361883271307444302),(736,262470492037476332790507159556),(737,1585336894332985417),(739,136901278294068),(741,17614096554156082120614521895129235460),(743,115464222261428487545389103),(745,36876222463396002239316004),(749,4501442454829589045273),(750,140754200109209),(752,62870636635070971340005509),(754,633902377732167162103759954054),(755,77378373754325568209567901),(756,15237582618667453587521),(760,124830151204883445431672919),(768,1040457422366900393),(772,229252201357348),(773,75264155693712743333150873),(784,9150634525732254580777),(787,12545173125540996358164),(788,25502113852),(789,267426484283635819374929559620),(790,7969952812676565639318),(794,32947139744644019507281964),(798,130307430383788),(803,1648378493358686254),(804,59485508650031222213458178638443257922),(806,1044962121707225254),(810,9445777914665784180911),(813,1144045712428351662),(815,841831266384576189692098322438),(816,1148546011037573282),(826,1153047412447191216),(830,3726625148993387438105),(832,1878068121400131634),(839,2576140875299512566953202514608172),(841,3579091724402780667936),(842,4381532849361518494536726897410193),(846,109412279795844),(848,210015244501051),(852,940867074691396281538810707988),(855,14429765779),(858,127008962633926),(877,631418941461512557183219908808),(878,1751936540138848260),(879,58337718213841622091759749),(880,1769950938648330244),(881,1787965337157812228),(882,139654687866980),(883,1751958533525987372),(884,1823994134176776196),(886,2854811205335639459789940990004735053784490052),(887,229252201357332),(888,62870636653085369849487502),(889,1878056573977665577),(890,9445746396616224612497),(891,3547445),(893,229253879078941),(894,3800484190580992712726),(897,3318029),(898,4686022481711225905177),(899,3481873),(900,3514641),(901,3547409),(902,486424497105379345),(905,3449113),(907,3514649),(908,3547417),(909,31133049971391630768603165),(910,3514653),(911,3547421),(912,3383583),(914,99135754568056224505733137),(915,77380661164105355031191705),(917,3252517),(918,3350821),(920,1040450824424521897),(922,3350823),(925,29319919505397767626555414),(926,3481897),(928,3547433),(929,14352044320389790793794),(930,15089733919008555704326),(931,1783483730447679532),(932,1819512527466643500),(933,1842030525603495980),(934,262472305868950137102397882384),(935,1013431975439507609),(936,14942340130748496445506),(937,15385134048311459332122),(939,1121502421430075528),(940,30528956037004786034933833),(943,31133049971391631574081565),(944,3252549),(945,7708107958216597069662047487623200),(946,80273342496875),(952,3547457),(953,14429765785),(954,4501460464282242752585),(956,9445876986155970560024),(957,25390246441303524251942918),(958,1044962121505898659),(962,31435650338658765123092488),(963,3481929),(964,38387158345452511361024053),(966,1026900988382969956),(967,900800198816596040),(968,14610298737421724516418),(969,954843394345042004),(970,864771401797632064),(971,1143994578694602878),(973,963850593599782998),(976,69824827367484),(977,140200551743650),(979,30528513261097222461005853),(981,18135842811238431282348052),(983,1585320401457225801),(985,572004986935361601),(987,1035908187637710950),(988,684627416702812184),(989,1008886589873487968),(993,436896998114246688),(997,89464237222577360865640473),(998,16040190086),(999,15503704239),(1002,1144050651304042549),(1004,4501491998275928735817),(1005,3481959),(1008,69824827367477),(1009,3800466176182281904193),(1010,9445777913566272553133),(1013,49183545467200383874201322732220628996),(1014,5387097861545668386849),(1016,572004985794428953),(1017,1071986468787331217),(1018,1860053722890649650),(1019,31133566489239492302766102),(1020,53199193175658590463164552),(1021,65289410715086706596585536),(1022,1153027619224289430),(1023,126034354072493372836585513),(1024,1040455222470844551),(1026,3984951630218375274556),(1027,51177427936563469212387987540404125700),(1031,3137877),(1032,51177427936563469212387987541813526534),(1039,1026915284316102793),(1043,136354073264332),(1049,8486403073003550941265),(1050,11363649245956354228265),(1054,7637744768020833730696),(1059,1148541614803321039),(1060,1031448023216103557),(1068,1035941177416278159),(1071,574469467638996422422275620996),(1075,15503532182),(1076,136349710737540),(1086,127008023060633),(1088,9445746397715736240273),(1089,14647043593583743614985),(1090,8302003195060381991060),(1092,9445804950009323200717),(1093,8301958157414907936913),(1095,175926222905361),(1096,8486470664937689784454),(1097,1148545463630962895),(1099,99135643833552435346219033),(1101,549492485215731741),(1102,14647097636781151133702),(1103,169880251416596),(1105,169883069751325),(1106,262463238002884740209696759812),(1107,9408956488511255027847),(1109,572017632325673008),(1110,193520556703823),(1114,262463238002884740209226858500),(1122,30528513220542283947081736),(1127,484579372508127609298420768501293839138852),(1135,12544240880419607224340),(1139,8486403092793753395252),(1147,1783483730917580844),(1151,119998505593084561550655492),(1153,9371972920119111884869),(1154,9150598490336890831049),(1157,9408852893621774688409),(1159,250089580634849888059726635013),(1160,391859901187694612),(1161,126456589303976),(1162,2150175607069564678944540112306220),(1163,14093884496543895789647),(1165,136349240836228),(1166,1032474032434524752026563452934),(1173,314467298491707150252615573529),(1187,1207024624592855044),(1188,12618144960200965808201),(1194,3991977687542609296293890848450006720660520964),(1198,193522570108953),(1199,2150098845719447346883892655210500),(1202,4686022493254755721241),(1203,1000352269719158943043914375200),(1207,15089828501747556081668),(1209,89464348029149190027550728),(1211,12618036868861838114889),(1212,12618036870511105556559),(1213,240188780329932554224498057238),(1215,99517413433477),(1216,846776247090651269),(1217,210015244501054),(1218,1540282755446382614),(1219,6383316631413488566420),(1220,7674638256168252850309),(1221,1148524020670759074),(1222,1000352270494106844473351020576),(1223,572010484828962848),(1224,3416421),(1225,28412966809682178847457288),(1226,436896997308571656),(1227,1540284404713701401),(1228,1148536666665377990),(1229,3383639),(1231,3416445),(1232,1715924790650994720),(1233,549498534677430304),(1234,4501460470880117825568),(1235,1153061707440578750),(1236,255041945365640239257001074710),(1237,4685864852971730444308),(1238,1540282755446104086),(1239,186922815889428),(1240,3383679),(1241,69824827342908),(1242,1013428127551529110),(1243,1387137825643929625),(1244,13208364209916567396422),(1246,977386677893398592),(1247,1121515614495211592),(1248,119307279958088),(1249,119302649348120),(1250,119307280056392),(1251,119303454654488),(1252,53332153114649),(1253,7121298999746992775313),(1254,31133049971391631775154196),(1255,3468379745758919294996),(1257,274854729019115366590001463342),(1259,3137889),(1260,38387453493361538668937248),(1261,3449141),(1263,1153058408301666473),(1264,15385052987366054633508),(1265,3416405),(1267,3579091736498885148704),(1268,127558852591785),(1269,3514721),(1270,1585320400316342304),(1271,3800484194429417726025),(1272,1873550777608962080),(1273,1878030185027371028),(1274,1040450275608436886),(1275,3449173),(1276,210474592166844174227206209548),(1277,115465033918161135642271766),(1278,15975740591099454292000),(1280,1445688469291827220),(1281,160950945671151468505186172948),(1282,140754200232137),(1284,8302007727800557510816),(1285,8117540287063462060180),(1286,9445746396615218036889),(1287,1116976830227316788),(1288,262470492037476332793191841836),(1289,136904298922153),(1290,136902620020788),(1291,13422362676),(1292,1153027620231151785),(1293,7933005284632488460420),(1294,77076068471913219095765140),(1295,1228863),(1296,1121514518205350023),(1297,17114341526),(1298,391859901187923993),(1299,574473094970082794893887996036),(1300,105015844151461),(1301,3416373),(1302,25692699239116721896062996),(1303,257522056684620191652699734036),(1304,119307279974472),(1305,140204444418217),(1306,1148544911525945506),(1307,30528992889953937791459348),(1308,3579051200253008281620),(1309,5192928278081047176273927941259398),(1310,1724914395571945504),(1311,136349642924065),(1312,15643221817860978671645),(1313,3514709),(1314,75264118786711048990957718),(1315,7895931627206777421888),(1316,1044941227764777096),(1317,3383655),(1318,2941285),(1319,1720444883154198590),(1320,1144045712428294318),(1321,8781695137908314874032),(1322,77379554463061318557016224),(1323,999920078253432979),(1324,140200685936800),(1325,1335446),(1326,9445804932963134414984),(1327,423386199433322521),(1328,1044962120096358536),(1329,905329639316308104),(1330,1143998428126150782),(1331,136903694753961),(1332,3121509),(1333,20737638460),(1334,549472143445098516),(1335,7969952819276588228756),(1337,400189345552307119624710108780781767942149),(1338,1040437078246555688),(1339,127556302217379),(1340,1121523312151003272),(1341,972861642218995745),(1342,11806353092076122742801),(1343,1441187618107924505),(1344,571992890965196832),(1345,9372022476214332170414),(1346,1337602078234935316),(1347,2109551357672841624852033526038545),(1348,1121502420960256153),(1349,8560262140434176311432),(1350,8560262144832491298952),(1351,8412616123095850721344),(1352,1589817401732931613),(1353,569517707998534876020811677844),(1354,193520556818497),(1355,3449175),(1356,3137879),(1357,1441221704109391897),(1358,3449161),(1360,31435650338658765257310216),(1361,257520848090832965900962103304),(1362,99135643779503741924089881),(1363,84632186827337429963423764),(1364,14094852773211485651023),(1365,15200585535083281694788),(1367,69825498456124),(1368,572008833883742237),(1369,549492487161872416),(1370,549492486222348320),(1371,14021128834667986165805),(1372,851282595832701090),(1373,2793801),(1374,13134545706772720951337),(1375,4686022487209387999264),(1376,1153058408234557609),(1378,5192871330723103328600019894009992),(1379,1531270608053510173),(1380,1531279404348096585),(1381,3579091724402914983968),(1382,8412616116498780954676),(1383,25502408764),(1384,486442091439161376),(1385,9150490364358582894632),(1386,107598124629397786098835497),(1387,1153027618351874205),(1388,19647332235247982129446932),(1389,77380034150470326601253037),(1390,1153052362061512877),(1391,188572754493472),(1392,3579091736498079531033),(1394,9445602263832338890897),(1395,136903559659604),(1396,10330559516384881221654),(1397,9445804950009255952588),(1398,235299515310100),(1399,9445804950007846592688),(1400,1121520015763841193),(1401,8376892688969767052955846304800777),(1402,3578997148810605830161),(1403,89464237222577360865640456),(1404,810733700538114069),(1405,8043748802220925706402),(1406,136904834859108),(1407,11806353092076257058841),(1408,186925231808532),(1409,1711554781082255380),(1410,382838957232390164),(1411,77380624464302782478557360),(1412,186922681393172),(1413,46733271146516),(1414,1873515038850056200),(1415,136903559774294),(1416,1153027620096680081),(1417,4685909891720541683732),(1418,46733606690841),(1419,9445768899769209946280),(1420,136900472766504),(1421,193522570108960),(1422,136904298537113),(1423,5704687645),(1424,2150190453584585897409895756611588),(1425,115464960131176044106907710),(1426,7084360464602075824153),(1428,10330613570575056158737),(1429,18135842811238431282331656),(1430,4543774792309250213739999916032136),(1431,6678505071188846551193),(1433,851279847053607069),(1434,229253879201852),(1436,9408911458013143376062),(1437,7379089489385478135833),(1438,1013422626637553797),(1439,11363577184513824161817),(1440,2109625644956453574011460675485704),(1441,1481701871268823048),(1443,229253879201812),(1444,2398355975300804952081),(1445,756683907134595081),(1446,3579028655863706583048),(1447,1720444882952634419),(1448,3136252754899148914708),(1449,250085952787394322802864758806),(1451,140754603065537),(1452,1387141674538803220),(1453,8302007727800288780421),(1454,3136315805293932101652),(1455,25692699076967891776733192),(1456,972895730300788883),(1457,193529012559904),(1458,186930197864530),(1459,4685909891720340357152),(1460,33551454981412405991817260),(1461,13208422760010325221414),(1462,250085952787434856848778534932),(1463,12101951365465422479368),(1464,180758892994059742028757147670),(1465,10330505466592283009046),(1466,136903425556564),(1467,10330415389651463372805),(1468,69824693051421),(1470,10367642179909597126688),(1471,549486988999696413),(1473,14362632344),(1474,12618144960200697258009),(1475,124825649627337670324174870),(1476,1531271707766267929),(1477,549492487161913373),(1478,140750441799840),(1479,262466865186185465618499870747),(1480,486435494503555101),(1481,25692182568133827909287944),(1482,139650863194285),(1483,1121489227089125521),(1484,12581147876616525348872),(1485,25692699239099677586669576),(1486,196271013724220),(1487,1013430327178879174),(1488,118761685827731),(1489,136353871487108),(1490,631417429234187251788138356884),(1491,140202833797313),(1492,1711509160746033212),(1494,423386199433068564),(1496,869298643609600157),(1497,77378373754328316653076637),(1498,1153027620096721056),(1499,841868142865338988141386137620),(1500,136904701575361),(1501,3136315803644664659988),(1502,1630343),(1503,267426484283635815526437519368),(1504,314470321470415540720478142508),(1505,124825428261900238379884582),(1506,8560302678878136598664),(1507,16711950537),(1509,315820256432433954840263435291243008016516),(1510,1035946675980796057),(1511,972869339471618183),(1512,3800421139085892173844),(1513,136904768757976),(1514,9445602257235269124253),(1515,1013416031178473632),(1516,77379554463064067738771616),(1517,4501491989479634149405),(1518,1787965337627713540),(1519,36875964123400132629069844),(1520,36876074875930963876356137),(1521,15503401095),(1522,1607802660835196936),(1523,17114341511),(1524,10478160494420612587540),(1525,9887797135016103903245),(1527,9445746397715736682656),(1528,36876074875930962869690397),(1529,14429741209),(1530,9445746394417134690464),(1531,9445746394416463216797),(1532,77379554476576516559077533),(1533,1121524414547656776),(1534,1035932379779498137),(1535,7969898751339095335045),(1536,105562780213273),(1537,15237474531177354944585),(1538,3481957),(1539,972865490711134341),(1540,136904701649112),(1541,136904701649049),(1542,6493974569610130817105),(1543,17114341542),(1544,1148541614467752086),(1545,103366240837765),(1546,8302003195060381991048),(1547,127558852092039),(1548,75263639063261143728980020),(1549,1153061707843379407),(1550,140754603008222),(1551,47189743978924118719482548885188149265),(1552,15503376519),(1553,210015244443710),(1554,391859898973102100),(1555,9445881488109150158982),(1556,1958063),(1557,140754602672303),(1558,1433750),(1559,10330613552982870097937),(1560,1148541614534877334),(1561,9445795942808189010065),(1562,9187518997882446618775),(1563,69824827367453),(1564,4685864843627962171424),(1565,1117019157264146503),(1566,140199276593302),(1567,8301827554674377588872),(1569,13208332683068834390054),(1571,572004986935320598),(1572,8560194570494967881861),(1573,564567155771003225575670390932),(1574,15503908999),(1575,210015244443713),(1576,572004985794330656),(1577,125355601207437),(1578,1878060425221546020),(1579,32039670540121858879045636),(1580,12544240880419002884121),(1581,3136252754899148898312),(1582,3579051193653321211912),(1583,126037453485805520191922244),(1584,515041393876433066745964642444),(1585,1391659019605024797),(1586,193520556793888),(1587,13208337187768711503919),(1588,77379554359468629844836509),(1589,1116998822943662096),(1591,572010485097414688),(1592,869298644079419554),(1594,38386973864499874327953428),(1595,9408956492909435797708),(1596,1026918033095172228),(1597,1148536666665377993),(1598,1148524020469465248),(1599,1008885487811174433),(1600,62871559003799854209179781),(1601,53199119357155448965939336),(1602,8117504253867792375948),(1603,1121523315171197097),(1604,1153058409174278297),(1605,1144032512986611838),(1606,3137817),(1607,25501859899),(1608,25501851677),(1609,10330793692020162609172),(1610,102762605759835960454053894),(1611,140754602959055),(1612,262470492148165809933201719312),(1613,999917329072070806),(1614,125732122554547016065908743),(1615,140754602934465),(1616,17114579137),(1617,9408852909568585629841),(1618,1711543784623677472),(1619,1878058225996832845),(1620,25501900859),(1621,1878052727767605274),(1622,140204444295321),(1623,136904567431321),(1626,12953444521),(1627,8117504253867792375965),(1628,13134568226422474448964),(1629,109414158876807),(1630,1153061707440677057),(1631,99135754491495030974652441),(1632,959377231817392261),(1633,8301994206003068993669),(1635,108312969494662),(1636,10330505466592283009044),(1637,175926223003680),(1638,99135754568056224505602065),(1639,140203236507838),(1640,66498890031623881197068435),(1641,250093206342352544623625445398),(1642,257506036793989633953746812936),(1643,1720444884831969342),(1644,1148545463832068262),(1645,1585320399376482327),(1646,1144020420103487504),(1647,32040297616812779986280454),(1648,24483625863555102978187268),(1649,140754602934479),(1651,8412530502476195242009),(1652,1117014767875842180),(1653,269902968788186869195566759980),(1654,4095636594410358423596),(1655,436896998315434009),(1656,257511175503540295367743766536),(1657,140203236565190),(1658,14905446628855839596585),(1659,15571148975),(1660,1153027620096835759),(1662,118761685827719),(1663,118761685852295),(1664,1540278906014343187),(1665,1153061707238965410),(1666,1724914395572043808),(1667,108202698242201285109817351),(1668,38387896201692564689485856),(1669,572010485298741280),(1670,89467521089827690019848200),(1671,5760466794301891623963564903137297),(1672,19647332235236435579551764),(1673,1589840494832894014),(1674,38387453479834795660148768),(1676,12618036865012607426579),(1677,257515709381282286892631638024),(1678,8486502191234996043923),(1679,1148539963723579554),(1680,1878058225996537901),(1681,572004987136352281),(1683,13171443665532405186568),(1684,118761685573767),(1685,136354073288905),(1686,15348159500319019548710),(1687,1153027619290603581),(1688,3136252773043574112288),(1689,1445738495661514760),(1690,36876074875914471537483817),(1691,69823350931488),(1692,69825498415136),(1693,10330415388002196004872),(1694,122408425186410819356295234),(1695,2576128492272046993798198600974340),(1696,227057674731582),(1697,106115355779234),(1698,1153027620096704657),(1703,8560262138234951311495),(1704,8560262142083443769477),(1705,574473094970082798742581878982),(1706,9408852909568585605265),(1707,3579091735399373209620),(1708,1535797300109885502),(1709,1153058409375604951),(1710,999917878962102407),(1711,1013431976379195590),(1712,4686022494356415168544),(1713,210015244632158),(1714,1035942826683719814),(1715,194072325898302),(1716,31133566403653505653219348),(1717,13134550210374361784393),(1718,1585320400450560032),(1719,25503309884),(1720,67706929840003439371952148),(1721,1148538315999994054),(1722,1711434935858372661),(1723,127007486189734),(1724,119859250946199),(1725,136904768684225),(1726,136903694819521),(1727,140754200207561),(1728,1585320401457127453),(1729,12986944728737593425937),(1730,9445746393866841956512),(1731,1035950524204638342),(1733,1035941177416278183),(1734,7969961827025531773078),(1735,118757524668551),(1736,3579091736498884837398),(1737,122060287959193),(1738,69825498357789),(1739,436900846471970848),(1740,3579091735397427052573),(1741,7969808679346279424133),(1742,140204444549336),(1743,118761685827737),(1744,136902688120985),(1745,69823350702109),(1746,972865490711117959),(1747,3579091736497408442390),(1748,1391626030229389320),(1749,210015244501039),(1750,1121527164670107745),(1751,77379554476576516559511712),(1752,1153049059767722065),(1755,12618036868861838041110),(1756,7969952794534355206277),(1757,1153061707776008360),(1758,1153061706903773374),(1759,1153061706903773377),(1760,77380439978843247753101464),(1762,14942245541958624911366),(1763,1116998822003941508),(1764,31133566480230643780583444),(1765,1153027620231151791),(1766,1013431426018943123),(1767,1013430327178879111),(1768,9445795942809799827632),(1769,1117003218775326857),(1770,1540353673946374166),(1771,1531279404348022804),(1772,436899197472735254),(1773,1044962120096456873),(1774,9445881507353758081184),(1775,1531276106215890964),(1776,18135842874288826065534996),(1777,3579051193653321211926),(1778,1585320400517308441),(1779,1117016417478811854),(1780,84122774044758),(1781,1261037034668236822),(1782,68010047270111171421732997),(1783,572004985794273297),(1784,999917878962151625),(1785,436896998113910806),(1786,9445746397716005183689),(1787,1265563178176782358),(1788,571992890964967453),(1789,11363577191111095369757),(1790,9150648037628500541540),(1791,70126220946839223790018693),(1792,77379554463065167384281233),(1793,1607818055877165076),(1794,118761685901462),(1796,136903627686041),(1797,1441187619047546897),(1798,15680200877151237996552),(1799,1121523865665151129),(1801,972885831676248197),(1802,1261055728781828104),(1803,140204444467393),(1804,9445746394417000456352),(1805,9445746396616225063007),(1806,1121523315238314134),(1807,9445746381769663594653),(1808,193524851810398),(1809,972895727280791687),(1810,1441221704109490201),(1811,968373436022988947),(1812,77380661308244735987212496),(1813,8117288054694580748349),(1814,77379554490087314971697305),(1815,1013430876934512785),(1816,2695489),(1817,28412966877236173258014740),(1818,62871706577752443885592712),(1819,7563957791726800871560),(1820,9445881511201511907504),(1821,15385629518486028427317),(1822,11806353092076257116189),(1823,68009493665100585403318407),(1824,193520556761120),(1825,8486502191785355886792),(1826,10066845735),(1827,7896021699202881994838),(1828,968384431541919879),(1829,12581116329975435395089),(1830,38387232159456451411697686),(1831,8302007697010741919892),(1832,3579060206902842753046),(1833,140203236532443),(1834,140200685912214),(1835,14429962393),(1836,1013430326172065945),(1837,1441256895997812796),(1838,140199276626082),(1839,65289853509024612403519621),(1840,7895895594564756512854),(1841,8560316169884131516585),(1842,591805464962424588981524570308),(1843,572016532814282784),(1844,886453928013460645695354896390),(1845,572017632325910560),(1846,1008928926910300366),(1847,31133049971391630768676889),(1848,1153061708312707234),(1849,208915732537373),(1850,15638257736),(1851,1585320401457192977),(1852,5030592243528567605032049909596305),(1853,1013431976379072665),(1854,3579091736499086163988),(1855,26296534923592883908059156),(1856,3579091736499086163990),(1857,9887945740058838016004),(1858,31133566520765789206003734),(1859,106114416165026),(1860,15503704233),(1861,3800466176181677662233),(1862,14429790343),(1863,28412966877251568299933721),(1864,107598235323386772274618404),(1866,11342651527),(1867,26297272815877679858614297),(1869,38386973864499874327928852),(1870,4685909890619486216212),(1871,8301827550826086908040),(1872,13134568225872583925796),(1873,972895727750684807),(1874,140754603008190),(1875,846776246755074181),(1876,1720444884026662999),(1877,38386863053417298377572372),(1878,9187491975183828459670),(1879,1441187618913329169),(1880,761196308224704647),(1881,9445746396616225054880),(1882,1013427027637182621),(1884,1044962121707028649),(1885,1148554809748234455),(1886,954862087519248519),(1887,12618036865013211799574),(1888,7969961813278951940243),(1889,139654687866964),(1890,7933005268139210096788),(1891,139652338819167),(1892,85771571437601),(1893,257506036793989633953746829320),(1894,1148541614467629206),(1895,9445746397714998100125),(1896,12544240881519320178708),(1898,188022595969049),(1899,63473212966837899587181743815665393708),(1900,119311306506264),(1901,89466672481051857104838697),(1902,1121515609998917656),(1903,1116979029519540358),(1904,262463237744553761983627837444),(1905,1540282755446358023),(1906,8412679160296561352741),(1907,12581143382363686453321),(1908,62569032400989367489888392),(1909,968391028141875336),(1910,1932099771184070729),(1911,10330568516987066195975),(1912,122060287959187),(1913,11363649242107862130708),(1914,107606942200102011332534308),(1915,2211045120615058287348242096439340),(1916,1044931881915957381),(1917,7822122094977765023765),(1918,954848886466486293),(1919,77379554481079565759815833),(1920,47834460495901),(1921,7121258459652959781012),(1922,3468379745757778149401),(1923,2150190453584401461496005454520324),(1924,89464237222577361335427080),(1925,125907840344228),(1926,77380439947315850935247001),(1927,990909029500002437),(1928,66498890031625530464845957),(1929,1121523865665331393),(1930,193529012559937),(1931,9187491975182016495669),(1932,633895426298181549976871837862),(1933,107598124516805045628854313),(1934,8296352310013454361379438493581316),(1935,127008022798489),(1937,1121520012542263349),(1938,7416370328338242347144),(1939,10330568534581466963993),(1940,1878056575655624781),(1941,972865490711109768),(1942,77379554490085665703985309),(1943,9187491977934352736390),(1944,68916667735239912647229591),(1945,15089914069593136472110),(1946,1387137825644060713),(1947,1153027618351849625),(1948,107598198429891477224464425),(1949,118210252030105),(1950,93091014645392451370721300),(1952,17114169494),(1953,1148554259522642124),(1955,8194885793539350070424046468931616),(1956,8523368653936024666308),(1957,66497598579374392717058196),(1958,68916889154720540321357977),(1959,17614360255194815450199064448174727207),(1960,8560320671284265549957),(1961,12953419926),(1962,2048763556632532192747179158454292),(1963,572004987136647190),(1964,8449622206189340754073),(1965,9445746396615218012313),(1966,9445746397714729664665),(1967,1540278906820042759),(1968,3991983132392807325053001755931206494487461892),(1969,1556643),(1970,14021164861263834480684),(1971,99135754523020228232028167),(1972,869283249036984348),(1973,8597146621932096512134),(1974,3209967671400791711748),(1975,945879281988037223645469646868),(1976,1261061223655571464),(1977,1878056575655624777),(1978,65894427067769522454855813),(1979,1153061705292841120),(1980,1013420430231675033),(1981,314465182133603519358027825172),(1983,981897982156013608),(1984,9445602263832808669344),(1985,1148538315932745878),(1986,59243416400319521383055493),(1987,208914457567285),(1988,995412629462950021),(1989,14905446628856040955950),(1990,756690503667785768),(1991,8264952076524132671509),(1992,13134550211474074664996),(1993,810733705034899477),(1994,8412399899736201928725),(1997,7969961816027462590614),(1998,684626312559861784),(1999,122060220833945),(2000,14362001460),(2001,8264848494286016135264),(2002,1121520015763038241),(2003,1261055727976554521),(2004,10330505479785952739345),(2005,1117019166726758473),(2006,10330469431197724491796),(2007,1153061707239252167),(2008,9445881510102470025350),(2009,11363433067675876753413),(2010,193520556761153),(2011,1878052727767580698),(2012,74961370530209113669025926),(2013,1013398437112283152),(2014,106115691282594),(2015,586815014419263926450411569160),(2016,15089819494548301324294),(2017,1153027620231053345),(2018,9445746397716005118112),(2019,89766579484054497595400233),(2020,2150145887743171664255145149112326),(2021,6198808653876867432469),(2022,9372022476213258363054),(2023,123708011462813),(2024,228704928849985),(2025,9445602253386978402457),(2026,3579060210201042362428),(2027,1335348),(2028,4685909891720541601814),(2029,7379508363184359145493),(2030,64681257979041852273532953),(2031,1116978479696093205),(2032,8486204891529061244949),(2033,6936696433976968110220),(2034,572010483352510493),(2037,9187491944945446731924),(2038,9445777927860393476271),(2039,1000352269719158944143426002976),(2040,71637415128336662732808358),(2041,77075994630892079595929736),(2042,140202833854654),(2043,10331293679543891730452),(2044,680113368560451649),(2045,1724914395437727776),(2046,9150544413602230616196),(2047,96725429056282854917668884),(2048,89464347903048400192700433),(2049,123160269340877),(2050,1540300897656692758),(2051,1387154318989631524),(2052,106114416132246),(2053,35892401450584303412425547350467223588),(2054,51178016225478991900676069276831260692),(2055,869287647755051080),(2056,232759023736076107084845989908),(2057,28412966764657727915663385),(2059,1117002668414541833),(2060,1265563178176503830),(2061,32038895664264827327799312),(2062,30527775260712291088408584),(2063,1387137824704405529),(2065,84633957858852360759353369),(2066,28412966764657727915630612),(2067,633902075611559374769184178350),(2069,1002763471934451529142858489922),(2070,11806488200064071442464),(2071,1008892084880941089),(2072,65289669010057028514816145),(2073,70125556787483128968192145),(2074,9445602264932789985425),(2076,10330415394599735599109),(2077,419244659253953566905695262797196106547206),(2078,11363649258601207734313),(2079,1720444884026638383),(2080,8560262142083443753095),(2082,12618036868861837647879),(2083,121508518387858),(2084,17114652865),(2085,118210453405843),(2086,1040449724912836774),(2088,107598382910852910686052425),(2089,9445795929614452318384),(2090,123709488226505),(2092,1148545463832207567),(2093,968382232652865668),(2094,465521675725580317569332691084),(2095,7416370328337436999816),(2096,6896712543703238274698767224741908),(2097,118207835963539),(2098,1585406721173233696),(2099,972861642218151945),(2100,136904567431384),(2101,1013430327178879126),(2102,1121502420960280733),(2103,1044941227764793508),(2107,1531279404348022835),(2110,3136252753249881456648),(2111,8486358061751523934364),(2114,4685909891720541290516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d624e86310c55 0x162e2ae84cd13cd 0x13d421f872d04f9 0x16f446688dd0946) (w 0x232c0f1858b0bee 0x9f609a88d70376 0x16645508af30f79 0x17dc2de8563092e)) (q (w 0x1ec43ed864889eb 0x346444185368ba3 0x10fc3c8896f0ba2 0x9f41de83c309ea) (w 0x78c46688dd0b16 0x6ec465813511ae 0x2344159884311ce 0x247213ec3d511b6))) (q (q (w 0x11ac3c287bf00d6 0xbdc37644f583c6 0x128441184ad0c36 0x1b1c25184f5092a) (w 0x141c4698acd0842 0x171c471827d11aa 0x78c02188cd11ba 0x4d446b82b31086)) (q (w 0x23642fb81bb1196 0x1a0c1ea88db11a2 0x6ec2058c188377 0x10e09a88d70086) (w 0x4d620085811cf5 0x106c3bf847107e9 0x5560aa8fc1082e 0x8a20ddc6d11979)))) (q (q (q (w 0xf3c42483e11ef2 0x352114c6111e16 0x115c35140d587c6 0x524511427d8b2a) (w 0xf5604a8f508567 0x106a021c04311c1 0x399444443e180e6 0x1086246885887eb)) (q (w 0x31d222bc5d51285 0x3242246c94d1d8e 0x3b1c68544a3933e 0x16145f744ad929a) (w 0x141e2c28fc489eb 0x10a2c5cbfd074d 0x181409d435586aa 0x278c26d413b897a))) (q (q (w 0x17467ee89308b8f 0x36ba013c027055d 0x159c4bd42af8a06 0x7c74145df8396) (w 0x31da00fc291032e 0x15341eb41978b12 0x178e5d881fc87af 0x19dc55a462b8742)) (q (w 0x1efc4f1834f158e 0x368449746d18b3e 0x2d5c16185e48dd7 0x288c18f8697028a) (w 0x3f6a2f2c37d0d96 0x223454489bf0d0e 0x4c451146ed8a52 0x39cc3758567130a))))) (q (q (q (q (w 0x266c40586870086 0x1bb426b879f1486 0x131c4468a8910d6 0x26fc4e28a310a52) (w 0x130c1a888288ddb 0x14bc09889db06ce 0x7dc52283170b16 0x15e45ef8d951246)) (q (w 0xd3c4908215098e 0x3f6c5e68a170d32 0x2a2434386eb10d6 0xecc34280650bca) (w 0x2ee4494888d02a2 0x183c492861b116e 0x368437686d50d2e 0x162e343804286a3))) (q (q (w 0x278c2f2c7bf12b9 0x1d5c15f8ab88dd7 0xcb4162842b14c6 0x29dc4ef83a70752) (w 0xcb630c86d505ea 0x165a376c37d1d8d 0x1be6498886f1522 0x1be4747901310d9)) (q (w 0x3ef41af8ec90dda 0xcd416284950982 0x35fc30c83a70752 0xb166be85110daa) (w 0xfca1d4c1051615 0x20ac436856503c2 0x244a0f0c3a91262 0x1bb649f83f38736)))) (q (q (q (w 0xfca37cce4b135d 0x1be446443f385c6 0x4141f9894d19ba 0xcd41ab81e10dda) (w 0x350c17c83770746 0x35fc19682c505c6 0x2e0c6be85110daa 0x30ca0f0cd7d0a22)) (q (w 0xd440f042c58c5e 0x2c7c43541e18b16 0x1b54342891f15ae 0x7862c581e1111a) (w 0x7841abc68310a5 0x270c6be43a386a2 0xdf483f43f39096 0x1b5456b8bb52092))) (q (q (w 0x3e4c19a8b048ddb 0x8541f98ad7176a 0x212c19688410746 0xc0c1a881e1107e) (w 0x35f20f0c6d50b16 0x2f121d1c84b138e 0x12f452a8d8700aa 0xdf41cd907e87e7)) (q (w 0x24bc56b8bb514b2 0x1bb237cc6d5111a 0x1bb6196837d1ec6 0x1be43768bc712b1) (w 0x1bb60f0858b0606 0x131c4388c63203d 0x22f410a894115ae 0x253c28888991266)))))) (q (q (q (q (q (w 0x1a0c6bd8d7f178e 0xcb619686190daa 0x56237cc1051759 0xcb41d1472d838e) (w 0xcb61a8858b03c2 0x390c5e0855b0d6d 0x2fd422e8183030a 0x24840ce8ea10332)) (q (w 0x6fc4d88c050e3a 0x1d543ad875d1676 0xd9c7de901f050a 0x22dc4898927042a) (w 0x249447e8a131772 0x2ed41b283350d06 0x21ac07e86990606 0x1a1448f888d15ae))) (q (q (w 0x85480f47778daa 0x19aa3c2c8b70f03 0x186c64386731506 0x18bc37b878505ea) (w 0x131c5638bdb0f52 0x1a643bb850d1242 0x24944358365123e 0x1a0c56b8bb50d0a)) (q (w 0x1ab4196888d1246 0x1b540f083a30dda 0x7861a8858b0606 0x24bc196c57914bd) (w 0x169c0ef8c9f1242 0x1a1448f861b0d2e 0x36fc49743a38daa 0xe8c4918dc11a72)))) (q (q (q (w 0x186c34b81bd069e 0x15b463a43a38daa 0x10f41d0892f06ce 0x4143418e631762) (w 0xbd44468303123e 0x1a1430d89230daa 0x6f41d1886b03e2 0x1a1458f891e8747)) (q (w 0x278c5848ef28ddb 0x1c4449287779456 0x248c4148c2f0d06 0x1bb443581f103da) (w 0x22dc342891f020a 0xe8e1a881e10746 0x22ec376c1051849 0x6f461247859172))) (q (q (w 0x19fc4f9479d820a 0x4145748b5d0e22 0xd9c1be848c8f63 0x25043d881310642) (w 0x6f4082879d1dca 0x1e760de8f54891b 0x1ec61be9049162d 0x2df407f8bc119d9)) (q (w 0x1a647548ed5134a 0x3cd419a87b1127e 0x26c416989ad106a 0x1c443878a2b1336) (w 0x7b44158567060a 0x4e43ce80fd10da 0x24d44988933042a 0x14443c2848d1202))))) (q (q (q (q (w 0x1b540de8d7b178e 0x1a0c0f083a30c32 0xc161d186d51afe 0x1d5a246c5651cf9) (w 0x1ed414a87191926 0x15e42f389851f7a 0x41424688710272 0x3c643568a77037a)) (q (w 0x1e1634186d50606 0x265c0ad810104b9 0x1c6454b80e700c6 0x206440a87930eae) (w 0x3ef46118c49052a 0x179c6ec89a506ce 0x24dc43681390aca 0x1e1449a89391266))) (q (q (w 0x147417a8af1037a 0x8fc34c86ad14ee 0x1b5418186191e32 0xd9c25640e78d06) (w 0x39c4a0886f0bce 0x2b0453b8af1037a 0xc0c30c8f190d5a 0x19aa073c6830daa)) (q (w 0x18f2256c6731f9a 0x12cc215865d14ba 0xa5422581fc8967 0x19c432d84410c7a) (w 0x39c0c984ad0966 0x1ab436a89df15e2 0x1a0c18182f51cc6 0x277c17a87310c32)))) (q (q (q (w 0x8bc3ab40e78daa 0x39a225c0030112 0xe8c18281e106a2 0x18c09c815a81cf) (w 0x110431e82950eae 0x12b425986710cb6 0x1c643418e631d72 0x24fc08289af0f52)) (q (w 0x277c17a8303129a 0x1b54560851d0c32 0x26c2f1843c852b 0x119c219409b95e2) (w 0x347c31e844b1b0e 0xb0c04d8757053e 0xbd42598ff10ce2 0x277c560861914ee))) (q (q (w 0x26e1cd86830daa 0xb0e260898b0c55 0x1d5c161829b0879 0x19cc335842b0ca6) (w 0x39c14a809b8136 0x2bc417a8a7713be 0xd441d18619060a 0xc0c36a81e1037a)) (q (w 0x20fc181809a81cf 0x277c57882f50c32 0x34bc55f409b8daa 0x21742b28699131e) (w 0x2b04428884f0136 0x1b540de8af105ea 0xad40248ee08137 0x43455f834d067a))))))) (q (q (q (q (q (q (w 0x263c7358d9101f6 0x15942468b670d32 0xe6c6dd4295898e 0x271c427829510ba) (w 0x35fc6be884d0a22 0x212c42b83b30daa 0xd44073884b0136 0x26e2c581e1037a)) (q (w 0x286a073c8a3203d 0xf2a0f0c58714ae 0x161c27e42c388b6 0xe8e1a78a6a860b) (w 0x3b121e5c54d1415 0x10c2215c1150286 0x18f2030c06100a6 0x37441ea82331892))) (q (q (w 0x12f436c82f50c3a 0xf562c18d028467 0x10ce30283fb1aa1 0x16042538d5f0ab1) (w 0x129e03a8d3a8897 0x110422483f70895 0x10c57c8efa8897 0x12ce17787e4895b)) (q (w 0x24c5e28f6b1bd9 0xf4422080030a4a 0x1476609804287a3 0xc722a6c6111ba1) (w 0x10ba2f1c05300a2 0x5340a5905b076e 0x2e848358afa8bcf 0x409a315c50b0296)))) (q (q (q (w 0x3ef41bd8d430c76 0x3d4a1bbc44106ee 0x1b6430e84b30bce 0xf2a259c50b097a) (w 0xa6c7de43cb8a2e 0x3e0412083a720de 0x67a329c2f50c0e 0x1cc61af865da0ba)) (q (w 0x1e161be86cf074d 0x3a9a346c68d0085 0x28d415b4227844e 0x365a15bc3a11432) (w 0xada3cecdf3038a 0x12b43d542b79ec6 0x278c7e844ad8606 0x172e08085ca8f57))) (q (q (w 0x26323d8cabb09b9 0x21723e2d02d1f16 0x19442647db84c2 0x1f7e130894c8fbb) (w 0x1f962cc86090f7d 0x21ea411c105135d 0xd143f848299b32 0x116022891e9087)) (q (w 0x16ea424c21518a9 0xdc47bd48598972 0x23ac33e88e890c7 0x28ac20f488d91e2) (w 0xe0c3e7441f842a 0xdee1bd87ce9147 0xd1454a86f30f7d 0x3bb43ae47cf8ace))))) (q (q (q (q (w 0x1d6c6028ef4915f 0x204a465c75d1486 0x19f443948cd93c2 0x339c02148d190d6) (w 0x177e09c85de91a7 0x235651b867b145d 0x353c2608d510f75 0x28ac3b480cb105e)) (q (w 0x14445d08345062e 0x19f4082892307f6 0x94246bc2150c06 0x1da439c838f20ce) (w 0x17f41df82310ffe 0x248c1b38323068a 0x14540a48e1d0642 0x235e10a88d710a2))) (q (q (w 0x235c46cc6851265 0x32a46bc683129e 0x2562065c1051402 0x177446dc6c71bde) (w 0x24cc1a280cb10a2 0x248c260882f0d0a 0x5f40de8c508197 0x6f461c4035806a)) (q (w 0x226401a83b51e56 0x79c43840358132 0xb240648c3701c6 0x20bc04c8439006a) (w 0x236c4ac83ff19ee 0x271c2ee839b07f2 0x32c491860310a2 0xd14341894f042a)))) (q (q (q (w 0xd1474b88d71282 0x85446b89411266 0xd63428683129e 0x1a64554877504d9) (w 0xe6c7b389590402 0x1ffc3c187ad1026 0x131c1df8345145a 0x8544a989090bae)) (q (w 0x25044a788d90bfa 0xd601a868311ae 0x14544388b7f1281 0x24cc33e88511512) (w 0x41244ac86850d32 0xd44778bb90136 0xd6341894f1132 0x2142065c4c70f4d))) (q (q (w 0x4134491426d9256 0x1a144998f1f04da 0xe6c4ac83450482 0x1a147ab806484db) (w 0x1fc442843b58262 0x9b44338941076a 0x2564341894f068a 0x9b601a88bd0736)) (q (w 0x23bc5dc82f51d71 0x180c01a88bd04da 0x12ac57540358b16 0x1a0c2f58f2f0882) (w 0x9b660486d30c06 0x24c21dac88d1089 0x14340a74045808a 0xc0028c0b1812)))))) (q (q (q (q (q (w 0x248433e884e87f3 0x14fc56a43ff9286 0x290418b8c050eba 0x14fe10a834f0216) (w 0x1932446c4bd1589 0x23241208c09178e 0x217246bc6030736 0x236e4b1892f0cfa)) (q (w 0x26c47d83451cfd 0x253442e81050cfa 0x24fc6458a65042a 0x1a0c46b839b12c6) (w 0x1a1c02183f90d0a 0x235e46d88c887f3 0x20ec7e78c471089 0x210442989c70f4e))) (q (q (w 0x22c246dc4c70262 0x26ac46848dd876a 0x2182470c105098e 0x23747e788e11a46) (w 0x23865e380451eae 0x2f1c022813111b6 0xffc45d48db8a1a 0x30d43be804511b6)) (q (w 0x302c6048bc70a1a 0x1a0c1fc86870086 0xfe601a86030d0a 0x235c1ff813911c1) (w 0x1141cd8a5b10ce 0xfe47568c090a1a 0x1a1c0218bc70d0a 0x204a46dc683006a)))) (q (q (q (w 0x21141a286b10ffe 0x17f41df883b1f9e 0x236c42989c70f4e 0xc841b383ff098e) (w 0x296c43388d70d32 0x302428680450736 0x10c5e386851d5a 0x9b431f86830d0e)) (q (w 0xffe01a83f91842 0x22dc0828d591da1 0xffc45d8841117e 0x9b41b386990c7e) (w 0x219c610832111ae 0xe6c5e3850d008a 0xfe475686831812 0xd434380430d0a))) (q (q (w 0x9b62ad8f04806b 0x1d621fcc1c91d55 0x13721ffc4c70aca 0x1bae1df81050dd6) (w 0x202c4f585650b31 0xbac7988a788eb3 0x193443383fb0846 0x1a5c30585ef1d72)) (q (w 0x180c34386830482 0xd147fd8ea88847 0x26f449f893103c6 0x26bc4078ea88c17) (w 0x2c5408288fb11da 0x204a305c60b101f 0x85475483450c12 0x2174427884511b7))))) (q (q (q (q (w 0x35d2470c84110a6 0xb543ac882b058a 0x24c445c81e30d32 0xb2440789bd127e) (w 0x102c04d88e10c16 0x10c2c886831b82 0x18fc1cd84230d0e 0x1a5c34280351b5a)) (q (w 0x236c51842c58c06 0x22dc49288e9125e 0x250c83b88348c17 0x26c44fb8ea91176) (w 0x203440188090dee 0x257a3acc345159e 0x232c7b3824f05a6 0x17f410a87390f06))) (q (q (w 0x240c4a688c9166a 0x4343ac896312e2 0x1d661a28b0b01f6 0x17f410a88cd1d51) (w 0x23ec45888f111da 0x5441d9860b0eb2 0x21cc7b988128c17 0x1a645bf8ea9098e)) (q (w 0x1d646ca886e8eb3 0x253406588c88eb3 0x2a243ac89630ef2 0x1934118860b0136) (w 0xb140a880650a52 0x1a1c02186830d2e 0x36b431f839b0846 0x32e3428603006a)))) (q (q (q (w 0xb1406585290ef9 0x2b5a065c6030d2e 0x278441d87bf1c42 0x17f410a856d1b2a) (w 0x2d2a162c84110a6 0xefc4308c5b1622 0x11a305c1050cfa 0x6f430588bf0ada)) (q (w 0xea458f8335176a 0xb1604d82c5020a 0x170c16986310625 0x34d42e989f7049e) (w 0x202439c87bf1196 0x1bcc2fe8215077e 0x2104429884b159e 0x237458a83450766))) (q (q (w 0xb1646b8699058a 0x1f142cc89ed1a79 0x39dc415431383c6 0x23ac56b81ed0ada) (w 0x1db480f886d0626 0x1cfc39e8a2b13d6 0x1ec10a82510e72 0x24fc45c891f0bfa)) (q (w 0xb143ee89351202 0x145432682310416 0xd434186970a22 0x108c30186870086) (w 0x138c278839b0d0a 0x85446a40cb8196 0x162a105c3bf0bfa 0x1b54341868511ba)))))))) (q (q (q (q (q (q (q (w 0x92420581510196 0xc4e15a8cec858b 0x100c3328ef9076d 0xd43018dad13d2) (w 0x29d464386af0196 0x221c20582c51162 0x36b2162c0cb0daa 0x33fc3ca8d510cc6)) (q (w 0x180c28883fb1742 0xe6e06586d5006a 0x23b401a89c911d5 0x1b5416288e90736) (w 0x10ba162c6850196 0x204c1f189e316ca 0x10c2638ea90f12 0x1a1c476863f0cc6))) (q (q (w 0x175c294839b1b5a 0x211434280650c06 0x32c36a8035058a 0x36ac5b486a68737) (w 0x26c440589831d52 0x2b24319879f1486 0xffc26384970fb2 0x38221dbc6990aca)) (q (w 0x23b40abc14902ae 0x1941cd88e9076e 0x23c416288450d0a 0x1b5401a86830bae) (w 0x55c01a42c58196 0x1a1c130804282af 0x22e2162c2c5006a 0x179c4fa439b8d0a)))) (q (q (q (w 0x100e58a8ec287ff 0xb1447d86870086 0x108e06586d50d8e 0x29922e9c7cf0085) (w 0x232412088671df2 0x36b44a686650ba6 0x1a1c211885d02ae 0x1a0c4b180350c06)) (q (w 0x1b5436382c511f6 0xa8c31e40358196 0x213c70789408197 0xb1625086d082af) (w 0x108e39289e10f05 0x174e45b83bf1171 0x250a2f3cf8d1161 0x7bc42c45d18ba2))) (q (q (w 0x23bc28688ec8c07 0x193668985988c17 0x220a332cb151261 0x3ea2392c16101e6) (w 0x5823acc1050e22 0x36a44db476d9106 0x3ebc721477981fa 0x1f162c1877d89f2)) (q (w 0xaf4138863d1ba1 0x12f46a98aeb14a2 0x1f3e3b88e24857b 0x1bf23ecc4c91421) (w 0x1a0c45f8ead0262 0xc0c01a88c109a2 0x72445848598b16 0x7bc364887f15ae))))) (q (q (q (q (w 0x1c642058aa702ba 0x131c09c84eb0f6a 0x1b2601a88c107d2 0x210436481050b15) (w 0x180e2a886028d93 0x14347008bf91efe 0x23361e98434910f 0x16d4258857d1efd)) (q (w 0x23566c2850b0b76 0xdf41f2837d08a1 0xd7402143e5806a 0x114628687c486bb) (w 0x103c73448d7806a 0x292c3df87330b2e 0x1e7c4f180730dd2 0x316462e8133026e))) (q (q (w 0x1cce0e585f71bc6 0x20845a58b431999 0x1ccc4308ad703da 0x21fc45981cb0ada) (w 0x17dc1f288c90daa 0x41404d80351182 0x236e0828b468e67 0x1a1445c8b1f0b15)) (q (w 0x1ccc1a948dd90c2 0x34e44d1884106ea 0xe1c0de81e9157e 0x2c642e981930d32) (w 0x1a1445c809b0816 0x232445e88dd0ada 0x1b5443f8ad707ca 0x2d2c62d473391ba)))) (q (q (q (w 0x7c40fc88411f96 0x1ccc04d81bd03ee 0x244a46ec6851172 0x3dfc25b8b8d06ee) (w 0x21fc5fa8e430afa 0x23741f286d5006a 0x1ccc83488bf077e 0x26c20586851172)) (q (w 0x348c7e7886091bb 0x21fc46e88bb11c3 0x22e439983e51192 0x2f3445d48dd8d0a) (w 0xd446e884110b2 0x26c34288b90e66 0x232443f88e091bb 0x210434288b907ca))) (q (q (w 0x237428688bb0a4e 0x19dc6b043e58e66 0x7b417c8e348e67 0x154c2828cd091bb) (w 0x1cc080815e91c3 0x239e1f288c691c7 0x359247eccab1421 0x2d437880db00aa)) (q (w 0x18a43b144218842 0x230401a88c6920f 0x24a629188c6923b 0x41475d89111175) (w 0x186434388b90086 0x21041f288b10d0a 0x221e0f788869223 0x2812195c1830655)))))) (q (q (q (q (q (w 0x3c52495c6c70a22 0x145459a877d0f7e 0x22fc1a288410ba6 0x1a1c3418043164a) (w 0x22e41f288b1006a 0x1a1e34286c71256 0x23241f282611161 0x2dda343c58b0d0e)) (q (w 0xfa43e148839106 0x47e08f80428f87 0x1b6a495c3451615 0x2aca36dc4490b0e) (w 0xa1c47b493b8d36 0x74456586930fca 0x107409f889d068a 0x162c1cd892b098e))) (q (q (w 0x22c446188b30ace 0xa1e34388bb07ca 0x2b621cdc9e30b55 0xd0c44d81dd0cf2) (w 0x146c09283d68d0f 0x1ea44068b0287af 0x226c38f819c9137 0x3a2412086de92a7)) (q (w 0xd861b080428dbf 0x10a10ec21d0085 0xd6c021496f92fe 0x49e093804286b7) (w 0x10a18cc3190085 0x4a402149719302 0x4be181812e8253 0x10a08cc1190085)))) (q (q (q (w 0x48c0214115822a 0x1a2e34580428247 0x10a111c2230085 0xc0c116435986b2) (w 0x8be181822e845b 0xd924becb330085 0x317c02143658606 0x2606625804292ff)) (q (w 0xd8a4c6ce270085 0x3b0402143638606 0x26ae6cd8042933b 0x10a4dbc3031d79) (w 0x3d3402149bb974a 0x26fe1818f8e937b 0x3e4a4e1cc710085 0x3c0c02149d18606))) (q (q (w 0x276e5eb804293ab 0x10a4eecf4b0085 0x2cbc02149df943a 0x27a61818fda93cb) (w 0x68216ec2dd0085 0x376c02141a18606 0x8a6181822893e7 0x10a181ce470085)) (q (w 0x10ac0214227844e 0x10ae6f481728087 0x1b6450684df086d 0x2eca26fc1f7097a) (w 0x4747c247fd8ffa 0x27fe107831693eb 0x18dc339845f0ba9 0x18de0808fb288bf))))) (q (q (q (q (w 0x2b5c1df853f10dd 0x250c30d88bb0136 0x1b5c2c587dd0d06 0x291c4a581570d0a) (w 0x25041c3889502a2 0x28064ef8e8882af 0x281639481810db9 0x16ea503c541031d)) (q (w 0x142c01f8bf9120a 0x332449649059b0a 0x284e23088269417 0x3ff24d0c9a11ce5) (w 0x15246aa4a178256 0x29a43544a1d8afe 0x141463d46a99972 0x28de33b8b8a945b))) (q (q (w 0x23e2522c5830499 0x107c6964a478d0a 0x231c19285f90462 0x16f436c84b306ee) (w 0x1a241a7896112d2 0x2e9c34686850962 0xf8c0758011000a 0xf2c2858b6107f6)) (q (w 0xc9634288e110f2 0x33fc48d8b5b10f1 0x25d2259c6850a16 0x295e3428a51974e) (w 0x2439c83771a19 0x13dc03a8215083e 0x20dc46385f50afa 0x38bc1198bc50b62)))) (q (q (q (w 0x41541fd84bd0db2 0x25844548a570d5a 0xd3c787885b0d12 0x138401584b30d1a) (w 0x142c67f891b07a6 0x12f478842338d0a 0x142c67f891b0466 0xc9431542338d0a)) (q (w 0x216a119c2330022 0x45c1a2897507f2 0xf2c523868501e2 0x3bc4315855b0b06) (w 0x8cc28580110d1a 0x11b43178964864b 0x1a64787803110b6 0x1a3452289751236))) (q (q (w 0xf341e58a470d0a 0x8cc2858cff0962 0x199c06f4377864a 0x16c42d9843903f6) (w 0x63413d80c9097a 0x15f42a2802b0062 0x3c3c1e9800909c2 0x41542858cff16b6)) (q (w 0xae1bb83250466 0x33fc01586851235 0xe5a015c3250a16 0x41546f340318d32) (w 0xc62015c02b0d0a 0x161c35e418d8246 0x25d41db89608467 0x102c4b490490c02))))))) (q (q (q (q (q (q (w 0x10442ca427b89c6 0x266c4f187bd05f6 0x65426389770f5a 0x5da13dc27b12da) (w 0x198c4c4832590d2 0xb0457282f91dbe 0x17ac5d88837048a 0x73c42d86b50bde)) (q (w 0x27241f18879037a 0x25d43c48d95052a 0x17fc3458cf72092 0x25a4454891912da) (w 0xedc824897486ef 0x14ac1bb896112d2 0x102c26884e30b22 0x216c411868a86ef))) (q (q (w 0x39dc0458836872f 0x7a40bb817d10d2 0xe5c345810b10f2 0x278c3de89af01e2) (w 0x25dc4b087ad1336 0x9ec4638377089e 0x13442c885670a56 0x9ee26384e30816)) (q (w 0xdde4ab88a91f9d 0xdd435b439784f6 0x231c33588110c7e 0x18bc2ff828505de) (w 0x4c45ed900910ce 0x25d45d68ee30d32 0x42c454891912da 0x26c44cd87a90dee)))) (q (q (q (w 0x290c4058ba90f3e 0x41241a784c7158e 0x1e7c4cd897712d2 0x9ec4ab84c7158e) (w 0x25d21dbc39710f2 0xedc2ad8579193e 0xd3c521880b1752 0x131c1cb8879158e)) (q (w 0x22a44ed827b12ae 0xe5e13d895703ee 0xede0fb88a913b5 0x21e43d38a59118d) (w 0x10460fb88a91216 0x231c4e786531875 0x1b6443c87a70216 0xefc0fb88a91f9e))) (q (q (w 0x10444ba8579098e 0x131c1cb8961076e 0x21e21cbc27b12ae 0x18c1dbcfcf1736) (w 0x25a40ca85f514c2 0xefc33e89cd118e 0x255c454896d098e 0x216c082813904f6)) (q (w 0x6fc38d4411872e 0x387c300887912d2 0x216c45484e30816 0x1b642088961072e) (w 0x26ba208c27b12ae 0x231c222871113c6 0x216c08281390822 0x27cc7d54411872e))))) (q (q (q (q (w 0x25b40ca85f50d16 0x131c1df83b6832b 0x9ec4ab81391152 0x10440ca88c700f6) (w 0x25820cac39710b6 0x10440ca827b8d16 0x21e41ae897e832b 0xefc38889e318b2)) (q (w 0x3f7a1cbc9610bfa 0x544454815f1f9e 0x2d8c27c43b780f6 0x1e0c3df8aa507c6) (w 0x56c7ef835d12fe 0xedc4ab85330396 0x5441df840b09a2 0xe5c4b085fd00f6))) (q (q (w 0x56c4bf8710872f 0x25a40df85f7076f 0x25c436f88791fbe 0x5441df88a90a3a) (w 0x21e40df83b68823 0x17dc18c80f10232 0x219c7a98969043a 0xefc208891b0296)) (q (w 0xede45489c31d1a 0x7b410e8fbd073d 0x22a40788fdf0632 0x87418c441185e6) (w 0x246c1cf81191f7a 0xbcc454897103da 0x21e40df8b508873 0xedc80b84110872)))) (q (q (q (w 0xe5c4638e8d1386 0x6544a588a90816 0x5443458961077e 0x1f4452184dc872f) (w 0x1cc36e87290436 0x41f21dbc3bf1232 0x46448d4411877e 0xedc208887912e2)) (q (w 0xc642fb85bd01e2 0x3a34433821d12d2 0x4dc3458961118e 0x252c7a9835b0266) (w 0xede1cb8131032a 0x3f3c4f185e512ad 0x349c748867b09b2 0x17f403d83bf1152))) (q (q (w 0x1e2c3a087ea8823 0x83420881550206 0x246c2eb81190632 0x4dc1df8919048e) (w 0xc8c1188c2d0266 0x924511897506b6 0x25841db85fd00f6 0x4c47a9896f0d16)) (q (w 0x14ca0aac195072e 0x102c2688d291f9e 0x4c419181511152 0x6544a5839702aa) (w 0x21e47ef907c82ab 0x5441db807b02aa 0x5563458961077e 0x255c1cbc1f713b5)))))) (q (q (q (q (q (w 0xc841b388a91d3a 0xede0a48a2312ea 0x143c4098cd712ad 0x47c0bb869912fe) (w 0xefc1db887903d2 0xd9c4548c2d06aa 0x52451189750642 0xede4b085fd10b6)) (q (w 0x2b424a80c90de1 0x14c050850f0836 0x26f40b9817700c6 0xc8c616840b03d2) (w 0x2c6a208c1491ea6 0x7dc4424439838a 0x104443c843912ae 0x31e44bf87830f7e))) (q (q (w 0x17f41db80f113aa 0x25841df84d10492 0xd547a982270d16 0x288c4ba88a9185a) (w 0x216c0ca894b0292 0x4544ea43b782aa 0x231c746821d1236 0x3d4c1aa8227076e)) (q (w 0x55442d8149185a 0x5560ca894b1152 0x28425c80b918c1 0x38140648d8d104e) (w 0x7dc287906b02f6 0x3d4c13a82711152 0x3a6c43c42278292 0xd9c0bb80f11dbe)))) (q (q (q (w 0x89c4ab856d0642 0xede0a48a2312ea 0x10462b6810b1d35 0x9c40648a130de1) (w 0x120c24886f08873 0x69c21c84010a02 0x5c40508189016a 0x5ca21cc91b0292)) (q (w 0xd7c21c84459dbe 0x288c4ba841110f2 0x89c4ab832106ce 0x9c43578247076e) (w 0xbbc0a4891b1ea6 0xede0a4840b1ea6 0x25c41b8d671ced 0x104443c8edf02e6))) (q (q (w 0x15b41908367076e 0x25d4205822712ae 0x21e21dbc1491446 0xedc0f484119b2a) (w 0x288c4ba822712ae 0xcaa113c1490816 0x36416683730676 0x132c1e080c30dc6)) (q (w 0x137464a867f0cee 0x1ef438589e3158e 0x15b42cb87c70f7e 0x30e03c810b0942) (w 0x231c06182b312e9 0x20dc0de803b1232 0x255c0f4887903e6 0x25d2195ce8d03ee))))) (q (q (q (q (w 0x1fc72a88370186 0x3ac40b988c700a6 0x13440c981c5025e 0x2e01d800b1232) (w 0x9d441b8c6b1905 0x278c1f38c9480ff 0x1e473b8aa30f7e 0x3c403f84a1039e)) (q (w 0x25a40b98f530bf6 0x1dcc02c824500a6 0x2c43c803b0ada 0xcac751850f12ae) (w 0x1664638149044e 0x25d41be86cf0ff9 0x2c43c88a900b2 0xcac751850f12ae))) (q (q (w 0x89c7468149044e 0x3d4c13a87308017 0x1476f81730052 0x1e144ba40298006) (w 0x31aa02cc2971b2a 0x25d203fcc7d058a 0x9d402c807f1b2a 0xa443c81c51ea6)) (q (w 0x524603850f12ae 0x288c4ba400b8016 0x255c0f488791b2a 0x2e0a4800b03ee) (w 0xa651589e30c4d 0x25b40ca800b1295 0x11242ac8eb28017 0xb4c46740598882)))) (q (q (q (w 0x30e3678dca80ff 0x23b2097ccaf1281 0x14fa0c9c59102ae 0x1a144988195877e) (w 0x21bc5e3858b1242 0x22ec293817d03d6 0x41a44a14227963a 0x2482113c527044e)) (q (w 0x1d6c6028f39178e 0x24c465789431e7a 0x474092830310de 0x2c7445d822701e2) (w 0xc01a89450326 0xdc4613894c8327 0xd140e68a8706ce 0x162c4768ee50da6))) (q (q (w 0x20b4001889502ae 0x164409780051cc2 0x22ec04989210bf6 0xd44a281930122) (w 0x146f48f22800b 0x164a5858b1296 0x162c097ca330fbd 0x23b400289411462)) (q (w 0x4bc4a541579296 0x4be47680051282 0xbdc135820d1609 0x64e1a1810b0c36) (w 0x178406d84af0581 0x2c14078842b0066 0x2e5c1358345041a 0x21bc0f3861b05ee))))))))) (q (q (q (q (q (q (q (q (w 0x54476e80970326 0xce4a588ed025e 0x2cd456483b908ad 0x19dc31787bf13c6) (w 0xd1455a8ad102a6 0x8840c9c4a103ca 0x30f456489430c2a 0x1a643df894d13c6)) (q (w 0xd1455a81530cee 0x4bc76e88951bd2 0x23b40f281511296 0x55c019882d0942) (w 0x64a113c0051282 0x2b244a18615044a 0x54c33b87bf13c6 0x12840f28345156a))) (q (q (w 0x252c0978edd044e 0xcc41688ed02a2 0x162c002894102ae 0x30147c840339296) (w 0x17dc1068a41025f 0x251404d8757077e 0x55e019894b006a 0xd9c5588a8910dd)) (q (w 0x288c190894d1d8e 0x162c0028941112a 0x80a0c9c94b0066 0x21bc0f48fd30d22) (w 0x64c6f4809102ae 0x1a1434189311286 0x252c019858b112a 0x4740ab886e8067)))) (q (q (q (w 0x24c44a18de902ca 0x162c34286830326 0x41da019c0331296 0x232c3e8830f1486) (w 0x32b449889211e72 0x22ec01a89450d0a 0x250c772894b0066 0x2504130894d068a)) (q (w 0x2cd2002c033000a 0x120abc3451c76 0x2c3a002c94b0d06 0xd44a280050bf2) (w 0x1601988bb1296 0x252a019c94b0b16 0x5967d08b1f15ce 0xcc47688951511))) (q (q (w 0xce0b2886f1296 0x1bba0b2ca19162d 0x6b40ac4193869e 0x80e02f8cba83cb) (w 0x252a113c6cf1855 0x3bbc3a242458ace 0x15944fd428d851a 0x231a162c9b11336)) (q (w 0xcae45e8303850e 0x1a8219dc6cd134d 0x1a1446343b78ada 0x313c1b88d048857) (w 0x115e34188c68873 0x3ea2236c8e71161 0x143c6c94483820a 0x2e7c6e784068923))))) (q (q (q (q (w 0x127420944078a1a 0x112420344b18776 0x11548304407806a 0xd14483445589ba) (w 0x5244da44b388e6 0x12e62a885491efe 0x7ac46a86d3118d 0x172430444b98972)) (q (w 0x267c1a28f87166a 0x12e625c832a89b3 0xaf41fc85511c35 0x18643698105068a) (w 0x115c46380350b16 0x12e4420842b1172 0x12f428588e71162 0xfe64648303117a))) (q (q (w 0x3dfc25ccafb1331 0x1b342d885510a92 0x142c25e83f90b06 0xfe643f8303117a) (w 0x115c45f85f71239 0x2fdc7bf44e1916e 0xfe420386d317ea 0x13de18188bd0a1a)) (q (w 0x22dc45c88db0eb1 0x115c45f842b0ba6 0x13dc0f588410b16 0x22f436988871042) (w 0xc0e46383f90606 0x34606880d30729 0xaf2069c30308d9 0xd436986191126)))) (q (q (q (w 0x15fc2d843039efe 0x12f42218549057a 0x115c2158302857b 0x16c4488858e8607) (w 0xc0c22085511eb6 0x24a425e8619057a 0x231c369803508ae 0x134a15ec0d30856)) (q (w 0xc0e26387ad13c6 0x10fc39a8a731e39 0x1a642b785750eea 0x3afc68086c91192) (w 0xfa4420830309ce 0x22dc2e984e110b2 0x16f426388b31186 0x22e446380351182))) (q (q (w 0x22fc06988bb0856 0x34e19582bd08ae 0x37ea15ec10b0b15 0x136c33f86770746) (w 0x162c181caed1486 0x34c43088b90bce 0x10ac2e983e51162 0x22e415e8457117e)) (q (w 0x34e06988610856 0x34c1438bc71179 0x36dc4a540d3918e 0x15f44134287925a) (w 0x3bf44e8884c857b 0x17dc09787a48657 0x216a097cdd7077e 0x1a0c42d43a38d0a)))))) (q (q (q (q (q (w 0x15e41f489ce87cb 0xd442a81df109e 0x77c29f80d283bf 0x162c41d83bf13a2) (w 0x213441f809b1f9e 0x20ea0efc85b10a6 0x2afc0de81c515ae 0x216c2b6883f0daa)) (q (w 0xe8c1f281df10a2 0xd9c1be885d0d32 0xe8e28584ce83bf 0xf962cc8d6d1229) (w 0x24f21fcc5f720a1 0x143c28d894b1eae 0x110e34185d08857 0x105a22bc7331aad))) (q (q (w 0x42c181446d8096 0x6e60dc86b28607 0x13fa267c1f51419 0x5240bc405580aa) (w 0x13de13580d289c3 0x81227cc58b12ad 0x48c27c81f70a1e 0x267448d45018066)) (q (w 0x162c0fb850f0a3b 0x15161ae83188a7f 0xcc280853f09f1 0xbd617a80d28a03) (w 0x13e40fb850f1d45 0x2282280c0330a02 0x47c2a2453f84e6 0x88c50d8a268a8b)))) (q (q (q (w 0x18748078a490d16 0x102c0218513013a 0x1a340aa893c8087 0xcc021858b125a) (w 0x25fc4f840438d1a 0x15662fe84a1077e 0x14722b7c1551259 0x20da28ec5131c92)) (q (w 0x24c27045759356 0x24f40aa892d0a26 0x55609180330d1a 0x24b45188a1b09fd) (w 0x246c0a388a909c3 0xefc2508a388afb 0x4540ed857d0b0f 0x151418c887901e2))) (q (q (w 0xcc346893d0a02 0x51c2c384e08a8b 0x45443c891b03b6 0x22a428080f1023e) (w 0x20dc019868d127a 0x246a270c27b02aa 0x28c20a1c143028e 0x15b40e781790ab2)) (q (w 0x24f4069850109c2 0x20dc01981430d1a 0x9ec021897502aa 0x17f41df842289c3) (w 0x246c7cd898c8847 0x28c428e808703d2 0x9d42708423125a 0x34c2a2820d0456))))) (q (q (q (q (w 0x554346893d0286 0x10c13d85bf0066 0x4022021c8370a02 0x50c454804306b6) (w 0x15ba021c03302aa 0x24f402181f30a3a 0x162c01981550d1a 0x23f2021c0330566)) (q (w 0xdcc0d6847b056a 0x263c4d287bf0522 0x2afc6b08d9113ce 0x25b40de85991cce) (w 0x159434c84c71232 0x350c21e415592ea 0x123c413422b8d9e 0x1b0435f90030a86))) (q (q (w 0x1b3c11583790666 0x26ec02184e30b16 0x24ca115c3190412 0x1a34295427b8ace) (w 0xc9402184e306f3 0x5f2192c319005a 0x138c2c5832506f2 0x5544b043258086)) (q (w 0x1a2c0aac957127a 0x10c11583250d1a 0x42437143258b16 0xc9c1a980490e8e) (w 0x3a43118291056a 0x39ac4c78b671b22 0x131c685848d1cce 0x130464088688093)))) (q (q (q (w 0x21e441b82f91cf2 0x3b1c02481c5039e 0x255c4ba8155127a 0xecc1c3868d0d16) (w 0x368402184e302a2 0x8241cb822b064a 0x1bf404d40498632 0xc84098868b129e)) (q (w 0x3ef41bd895112ae 0x10c44c893306aa 0x37ca074c04906b6 0x10c26381730262) (w 0x426024835d10f2 0x4241ce8c2b02a9 0x2584227892d0126 0x3a4021858b12d2))) (q (q (w 0xd541bd835b1f7a 0x3a606980491fae 0xd6c074858b1b8d 0x24f2074c68b0092) (w 0x32d407441098fba 0x5447eb83550212 0x276a024c68d0092 0x1240fb80e99fae)) (q (w 0x54413989da8093 0x714246410983ee 0x21e45078a2312ea 0x3c4021886912ae) (w 0xd44024811f0246 0x283c02441558212 0x8ae1b38d0a8413 0x12409380650411))))))) (q (q (q (q (q (q (w 0x9ce77389ae8413 0x824263804901e2 0x162c4ab81550086 0x21406940438212) (w 0x10c5f18968810b 0x12408a81231236 0x7cc41940438b16 0x159c0e284d514b2)) (q (w 0x256c1df87a701a6 0x131c20580350d06 0x34a024c0430216 0x256c3d381098c36) (w 0x1244a88e0f0d06 0x12626380350086 0xd429f86611c1d 0x3cdc43a415582a2))) (q (q (w 0x1b2c0a8853f0092 0x21ca024c351006a 0x54401a853f1512 0x8262ad8e16838b) (w 0x71634181c513de 0x10c0e2810b04e5 0x7161a88049098e 0x1e7c4cd820912ed)) (q (w 0x131c021810b09ae 0x34a024c3510092 0x2a244384209963a 0x54401a853f04e7) (w 0xa440aa8f768523 0x1b2c0e280491ed2 0xefc6018aaa8093 0x1a0c24a857910e6)))) (q (q (q (w 0x21ac43d83e90a5e 0x138c268803510ea 0x14fc5448e0f0bea 0x36840248151006a) (w 0xd429f8f6904e6 0x14fc544415582a2 0x21ca0e2c151006a 0x21ec2b289ef0d06)) (q (w 0x71401a887510d6 0x1b546d081550092 0x2f440988f1682ab 0x134401a895912d6) (w 0x9ce341894e838b 0x714148c69916fd 0x10c085804906a2 0x18c482841c582aa))) (q (q (w 0x15744b185f70c92 0xecc1a889770d06 0x1e946028a4b02a2 0x202c739896b12f2) (w 0x266c02480351486 0x10c0aa8ac70f3e 0x108a024c1c5098e 0x121c0644155842a)) (q (w 0x9c4176824b01ca 0x2f320e2c08b03e6 0x154477f424b94ce 0x145401a824a856b) (w 0x1a1403280490066 0x8545428f088093 0xbb61a786aa8497 0xc02192c6390cdd))))) (q (q (q (q (w 0x1a7427f432797e6 0x3bac193800d028e 0x99e13380d2828f 0x192c2028a3515dd) (w 0xc9e2ff86cf19e6 0x1d2a1a8c1491879 0xe3c1ca836b05a2 0x1e7a1a9d02d1e66)) (q (w 0x26bc84281a91a82 0x3b7a1b5c56d1cfa 0xde602481e91c92 0x26c460f83751edd) (w 0x127c24d86f70e3e 0xd3c4d0880d1006 0x73c1bc88791ce6 0x28c40a482a5106e))) (q (q (w 0x2c496836b1296 0x1244b681510766 0xdae02180f10ada 0x25f21bcc1e316e1) (w 0xe5e7b1831f047a 0x19721cec58b10b5 0x9d41b080b51fc6 0x108e2c18ff486c3)) (q (w 0x443781491829 0x70c436887710e2 0x9ac34689e50bea 0x6f413882e9043a) (w 0x162c43c4001812e 0x3a7a16ec2dd04d7 0x1eec22382f70582 0x5040e182dd012e)))) (q (q (q (w 0x43d18c3d063e 0x3a540e88387055a 0xe5c43c4001873a 0x5cc2c58ff30636) (w 0x48c1118091031a 0x277c135418d837a 0x1fb40a081150642 0x40e18e95031a)) (q (w 0x61ce8387055a 0x162c0c6c5751235 0xca135c141028a 0x27d216ec39d0292) (w 0x2ec3fb83d9041a 0x25a434589c512c2 0xb7448d8837127a 0x5b4293852510f2))) (q (q (w 0x734135851b02ce 0x4c40de81d10386 0x2ee1ce8141028a 0x2ff418f87f91225) (w 0x2bc1b0808b0f46 0x21c441787bb023e 0xab40a281410176 0x40e181cd070e)) (q (w 0x2ee0de81d1073a 0x47c438852710f1 0x91c0298bcf02e6 0x70c05d8c2d0646) (w 0x6f40e8839d0002 0x9d473840018392 0x25f4629819f1af2 0x9e408f88a313ca)))))) (q (q (q (q (q (w 0x12dc64240538d16 0x17c2f940bb817a 0x1b34029814f00ba 0x6f41c3864b1ca6) (w 0x14e000828f0002 0x1e8c4be89870631 0x1614362405d8706 0x2f60d18dcd0cae)) (q (w 0x4c4458c011f39 0x196423e857f0b0a 0x3b402e80bd12fa 0x14c00880eb0282) (w 0x14e00081bd070e 0xd402ec1c310f1 0x14e0298001017b 0x3ae0008035147d))) (q (q (w 0x2142029c0530292 0x5240a7c1d10392 0x9ae029814e82cf 0x67c6678381208d) (w 0x26040568c531cda 0x28044be868d13ca 0x9e40a0811f1146 0x1a2c0de838704d6)) (q (w 0x59e02981670002 0x14c0cfc1d1205d 0x74463f405382ce 0xb042aa84610de2) (w 0x28a44c380ad0a82 0x47c34689e513ba 0x30b443381bd033e 0xc84191838704f2)))) (q (q (q (w 0x14c0758f4104ea 0x306c6e640ad8002 0x261c2a485ad0322 0x47c4f289dd02ee) (w 0x9d413c8c2d10ce 0x3ac05680bd1e82 0xe1c0de800100a6 0x4540e180148003)) (q (w 0x149c02e40538246 0x54045881c80bb 0x5f40a081c3039a 0x560de81771b4a) (w 0x14c0968bcf0645 0x6f402e8015024e 0x2e5412c881e802b 0xc84191868b13ca))) (q (q (w 0xe1c0a882ad185a 0x632029c0150002 0x5b42c581bd039a 0x14e02981450282) (w 0x4c4293842b12e9 0x47c029817302fa 0x600081bd002a 0x600081d109f1)) (q (w 0x600081c90739 0x5643c81d510b5 0x246a029c4c12061 0x1b34714405d8d06) (w 0x2f61be84fa815b 0x62a075c61d01a5 0x1b34283412784fe 0x59e28b8bd8825b))))) (q (q (q (q (w 0x30a0b6c4bb11b9 0xdfc11340c386fe 0x6362fe82a88317 0xf520c8c1ed05c1) (w 0x188c31a419f8d9a 0x71600181c483ab 0x33aa113c62513a5 0x144c34a426b8c46)) (q (w 0x9e1d6802684f3 0xc0a13fc6990b9d 0xb9c069428f869e 0xab617480d28553) (w 0x34a16ec2eb01a5 0x874069421f843e 0xb6e16d80d2843b 0x34a170c2f301a5))) (q (q (w 0x184c06942e78c3e 0xbae30b80d285d3 0x34a179c60701a5 0xbdc06943038c1a) (w 0xb7e16f80d285ef 0x34a04bc09701a5 0x244069409d813a 0x23604680d28123)) (q (w 0x34a040c08101a5 0x88c06940898112 0x97e12f80d28447 0x34a11ec23d01a5) (w 0x88406942418482 0x89611280d28443 0x34a04ac09501a5 0x8fc069425984b2)))) (q (q (q (w 0x99613280d2847f 0x34a131c26301a5 0x92412340d384d2 0x8b6124822c848f) (w 0x34a050c2490141 0x2934748424985ea 0x289a134c5bd1886 0xdf40b2437f8a52)) (q (w 0xe76036895e872f 0x375a1d6c4a50f2d 0x278c4f08b350616 0x1b1c1d6430b877e) (w 0x42402487950d2e 0xeb648d82090f76 0x15741eac4b10c91 0x27bc3c187d70ac6))) (q (q (w 0x1e342c585f70616 0x1e3c1f483890d06 0xeb428a85290f36 0x8243dd86850f26) (w 0x1243ca87b70756 0x1e321c4c91b006a 0x1e3c3c9844f0d06 0x145429485210f36)) (q (w 0xe2448d80350f6e 0x26bc1698fc8875b 0x27dc13f84c7193a 0x204c3cd8be10dee) (w 0x16f440688090ed2 0x1bcc18082150bf2 0x1a0c1a2878d159e 0x1243ca87650756)))))))) (q (q (q (q (q (q (w 0x1b1c3cb86990712 0x14fc34287930f6e 0xeb434b8151006a 0x9fe48d858b1236) (w 0x1e4a1d5c58b1235 0x113c3c943d98d0a 0x1e3c01a87b70d0a 0x183c3c683890c32)) (q (w 0x1213fc91b04fe 0xeb41d5827f0602 0xd4024853f0f2a 0x1e52002c1511236) (w 0x143dc809b162a 0x143dc867d1236 0x9fc02e878c84ff 0x278c0828dd684ff))) (q (q (w 0xfe46d8841a8603 0xe2627b8c0500c6 0x375c3c1820d0f4a 0x17dc1df8301025e) (w 0x1e5417a809b0daa 0x143dc8105162a 0xeb601a87b70212 0x1e32215c6d31ab5)) (q (w 0x246c13f805d075a 0x2adc80d405d87b2 0x246a13fc25504a2 0x3c2417a405d80ba) (w 0x1741d543ad8592 0xf662858c308757 0xbdc21ec1ef187d 0x1abc1d54447815e)))) (q (q (q (w 0x87c7de4461805a 0xeaa23ec267063e 0x3f7c5f44487847e 0x19fc4fc448d90f2) (w 0x6c00e8019061a 0x25b404d88f48033 0x215402488f28037 0xb7427b401d806a)) (q (w 0xb7416f8282861b 0x2bdc1ce824e85bf 0x11b4128424f8bfa 0xe763c1873900da) (w 0xbf462b88af061d 0x105c67a849d08e2 0x8541df8f090836 0x3ec08686e90bfa))) (q (q (w 0x232c187441b8416 0xbf62fe821505fa 0x1cbc3b483e70475 0x93c3748cf50dc2) (w 0x8542fe839d05fa 0x43439c8345077e 0xecc4b6820b01f6 0x401c564423b82a2)) (q (w 0x2af460287a50eb6 0x1dfc207823b0082 0xe7420d820b0402 0xd141df82150bfa) (w 0xecc4b687390f06 0x3c6c187404182a2 0x1ea43d286f7180a 0x12c424b8c5709a6))))) (q (q (q (q (w 0xd141ce80410826 0x8541df896d0f06 0x1364105810d0bfa 0x3b6449e8a310083) (w 0xcc287895702a2 0x24b451883928403 0x112422084e31152 0x3b7c1fe8d9e8477)) (q (w 0x274289814902f2 0xc28f88cc85fb 0x27407584368727 0x97e12f832287fb) (w 0xdba207c3bf0d51 0x104e496894b07d2 0x303a15ec5810579 0x241d5441b8482))) (q (q (w 0x3fda004c013001e 0x2ce2007c75d0e2e 0x25d42ad863f1316 0x4e45c2836f170e) (w 0x4e4cd83e91152 0x13e072804f01c1 0x330a1b7c11702ed 0x5141d5446d8122)) (q (w 0xdba0bdcf2b02f6 0x178c1d5436f8282 0x2141d5449f82f6 0x44c1d544d382f6) (w 0x8161028c071d46 0x1aca26ac14903d2 0x66433c81ad035e 0x3e2409543118622)))) (q (q (q (w 0x35cc2a581e08257 0x91a0f0ca2d0256 0x81c35783210706 0x24c04e80870756) (w 0x3ba270c14902f2 0x28847d14187830e 0x91c18f44f982f2 0x2e425d80de8a03)) (q (w 0x13da156c1ff055a 0x388c0a3450785ee 0x11f411741478006 0x90406982670552) (w 0x184454543038606 0x36e40bd447d879e 0x14be2448d8a8a57 0xd46c987731c12))) (q (q (w 0x48c11183188a7f 0x151651e86b08a83 0x91a028c05100a9 0x1abc02ac321057e) (w 0x15419142bf8296 0x24c3dd814100ab 0x24ca2aac035010e 0xc8c34282311682)) (q (w 0x21404887bb0282 0x25442fb83e900c6 0x4241334559806a 0x1e7c5258c430462) (w 0x3c46e488df041a 0x1bf4263813102f2 0x253c2ac803512a2 0x15be49188d90d06)))))) (q (q (q (q (w 0x254409886fd04e5 0x14844998923006a 0x292c13b45758ade 0x3a446e487c9021a) (w 0x17dc2de820d043a 0x9dc084830c84ef 0x156437e813f027a 0x256461e8683129e)) (q (w 0x23bc44c89090f66 0x254449183e90092 0x148449984c7006a 0x256213bc5750ade) (w 0x131c0988c47195a 0xe4c21a89331c26 0x12447784e30006 0x14a4173809d006a))) (q (q (w 0x2f2c1bf443584ee 0xd4341823f0d0a 0xc8c29482e7013a 0xb9c294843510be) (w 0x138c44c8277013a 0x10e40988a7a84ef 0xd146568959188e 0x1a142c58933098e)) (q (w 0x1554294804911de 0x113c499437f84ee 0x9dc1bf89230d0a 0x9ce139803512a2) (w 0x5040f980a102f1 0x255a0f9c3ab06de 0xbcc069427384e6 0x2c40e240d38482)))) (q (w 0x9de19e8b58838b 0xc8a1bfc1411445 0x2342834435847e 0x14866d483168a0f) (w 0x131c10a889f062d 0xaab 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4362502177),(2,84122438516868),(4,14631420108),(5,9150454339406364483637),(7,11401204835819045724180),(9,68626425877109342248290100315597381657),(10,1116978479695929377),(12,210467942521307869116020891653),(13,7181238336),(14,136896043286552),(15,1207024627612819469),(19,262470492258846274375459053589),(20,1878047777884643348),(21,123709488275657),(23,8117540287059971874949),(24,945824577209174883543120560172),(25,14362550358),(26,2040039),(31,1117016417478754461),(32,41209171328094958325588179868153454633),(33,12953264180),(34,9187505487084370067540),(35,29319919442325929816432660),(36,16711688345),(38,124824173590529663033212935),(39,7674638256168252833927),(40,118761685328007),(41,7969898772232433508497),(42,126453904621609),(43,122607224676495),(44,77379554463063518116839580),(46,80273342496821),(48,7969930299079092658311),(50,136903425990740),(52,15906668685),(62,178283314408939000453610389508),(63,3969951890496510226617671305375279993627983908),(64,79723788034088),(66,84121834545192),(68,110510113611816),(70,79723788017704),(72,84121834528808),(74,110510113595432),(75,84122371432488),(77,16711688264),(78,110511187370024),(80,7379346223155702169641),(86,9408852908468806017232),(93,8302025737800416338077),(94,9445881489759759736977),(97,140200686092463),(101,130307430383805),(104,11806281034482084618249),(105,127005405282344),(106,896269657999679510),(115,571986292150345753),(116,123708011446324),(117,15638011944),(124,9408956494009484419229),(127,1720444883154165807),(132,16712015912),(135,15717068780757343856017412),(136,25388475337673277540712452),(138,84122639949876),(140,86321663205428),(143,86321931657268),(145,84122639835188),(147,986394433817002141),(148,86321663090740),(149,7969952819826344042629),(150,1148541614803247264),(151,3800484189480675475476),(154,1040455223410811033),(157,9408879932814342496418),(161,1117010915356762244),(163,972895731307454599),(167,123155503390753),(169,1585320400047841297),(170,30528955996465790372356113),(171,15385629518487102169141),(178,1153047961397608636),(179,9445746392767196111008),(181,106691540967680800759291942),(182,923344037020311688),(189,972865490711019652),(195,842259452048605331),(196,986374640124461203),(197,17114341551),(198,89464237222577361268318233),(200,1153027618351849617),(201,229251731398676),(202,3726625148993387438109),(203,1148554259388358860),(207,1148541614467416226),(208,544751652071309446774061629493),(220,38387896201690913408499734),(221,140202833830081),(226,869289846107152517),(234,4021840609816753848364),(239,106115691118616),(240,631415616694129672019758039197),(242,84627131806907362793652232),(249,4381527897298908496645739768741929),(256,614083849356421307383543144489),(257,13356220551),(258,7969961801733878522006),(259,1040449724912705683),(260,136904298405928),(261,3726625148993387438100),(267,107598235323386772274356229),(269,7221260807318735326679160785797124),(270,95118829191208),(271,95118829854760),(272,125905692565544),(273,90718635196456),(274,125905155432488),(275,33551455035463848864268334),(276,628943061641223229214865694773),(277,860257354326458400),(278,1026911433608568873),(279,1026915284114505781),(281,1153061708313092311),(284,1540282755445891091),(285,74961592138863465479716936),(286,11745419304),(287,11208286248),(288,15503515688),(289,257522661590274381332865359910),(290,136353803935839),(291,1035923583015108649),(292,1044941227563221032),(293,250085953045702788528489005064),(294,9408852909568586064073),(295,3300654585889090928969156612836980741860638724),(299,1585336894333050960),(300,91820295004200),(301,15237474523479968129046),(302,262474421489161483201370275844),(303,128103172087848),(304,69825498456117),(305,792724804889280552),(306,1044931881714614312),(307,1044926384022028328),(308,257522661737848336671320621092),(309,32946918338680239438708780),(310,8227639716774842466329),(311,1769972931565568044),(313,123155570753623),(315,169328750534676),(316,532374972757682964120619630737),(317,1008922871139590228),(318,14021110830164813267021),(319,4237626198994899850245688601498810484372144136),(320,8782540869556344792471200375939080),(321,102266259734690),(323,103372308125991632708026390),(325,14020966714974589665325),(326,1012719580152844824450391343129),(327,382843356084346909),(328,572004987136548893),(330,314468810091766587698415312928),(338,7969898769480768733329),(340,106114751766568),(342,4543767364668903820993908263944232),(343,9445746396066402181280),(345,140202162528409),(346,77379554458556069259223193),(347,77380661164113053357498502),(348,105016045478050),(349,62871743399174749788635270),(350,1117016417613045964),(351,1035946121661300777),(352,13825794191),(353,4021840607618468773892),(354,15237582622516415488022),(358,14610298719827592028177),(359,82473305399323),(361,169328750534692),(363,12130544221903226470881691335905116169),(364,32038895664264827462058000),(365,106114751782952),(366,11879686184),(367,102266460979240),(368,106114751537192),(371,136904835670056),(372,15638241320),(373,128108474212392),(374,208914457468957),(377,15638257704),(378,12953460776),(379,11879456808),(381,186922815889476),(382,9150553444991278194728),(383,3209972179399069605907),(384,15385039467770274029593),(385,571997214338024122295244988456),(386,1148538315999994006),(388,1153061707238924439),(389,15385052987366054633525),(390,1044930232312725544),(392,63476884484075985568364120720311246868),(393,4095636594410694066220),(396,103365100077108),(402,9445804948358646071469),(403,77077544427636639535734946),(405,954848893110493205),(406,572004987136548889),(407,1441187617638162449),(413,140202833731774),(419,11806208965891655467037),(420,4501460453284643151904),(424,1148536114023514265),(425,1012731670886960647221872500768),(426,869298643609600052),(427,136899399024664),(428,103916399468596),(429,106115557072948),(430,106115556941876),(432,52291945363584463420923956),(433,105565801275445),(434,103915594154037),(437,7121132345117014499413),(439,972894628239057043),(443,136352395141216),(444,240182432915918712263783161878),(445,15503728815),(447,140200685805715),(452,38824794912302362696009505385084183970498824667176),(457,574473699359210129510244614277),(459,1153061707776008380),(460,1261030437330010129),(461,1878047779361235017),(462,125732122491488924701327367),(465,68010268698601747129802897),(468,46733271146521),(469,9798992004),(470,89467631891887675096342536),(471,14648255077280830267396),(472,8376949633909195151592244694401028),(473,548888),(474,564564738362135384879714967593),(475,210015244525627),(484,11953868503918762827780),(485,1013427027905683604),(488,8301998716202987495557),(490,267917366304858986892813368242517855957049888458981442),(491,1013427027905290373),(492,1148541614467653782),(493,584377824689800799288105926788),(494,66498890031626076663390340),(495,1026937276696404100),(496,99135754491495030840303621),(498,58488181990137625390290804571646558240),(505,42540001953665783497309183091150479520),(506,348487696004440002534734020736067202261188),(508,13134568225872584286281),(510,7969930299079226761256),(511,574474001664461020513143373956),(513,9372067455025262534681),(514,9408879935014238273736),(515,1121520016971981000),(516,1035945575865442438),(519,267426484357436309217428865044),(520,1116978478018469941),(521,103372308125991632708026393),(525,140203236270120),(526,436896998114205718),(527,8458309563629885174702225714749481),(528,569512871704852527901645709457),(529,140202833797310),(530,122060220735641),(533,136904768757975),(537,8523368657784785150085),(538,10067435560),(540,572004985794428960),(541,1513259508011958288),(542,8301827553025110147208),(543,15053020595190753755202),(545,75263528432284618715373593),(546,74959304481359860092436614),(547,8301741978034516303912),(549,9445746393866841956508),(550,986377388634980484),(551,3800484190580992712745),(552,77380661416336625206223048),(554,6896712543703238288210665618481172),(555,38387453493361539004235796),(559,9445777926760680521892),(560,968365190423847046),(561,1153052362061488304),(565,1585320400517603353),(566,8301994206003068969000),(570,436896996973330461),(571,633883637795466583818462560413),(572,2150170653798176453410861072367660),(574,1031443075682607240),(575,124825649582289029129879566),(577,84627943648315083336130577),(578,1144045712428376238),(579,91819019894824),(581,69827176439873),(582,703224901470980851325758570528),(584,123709958054041),(591,7969849211742925766788),(593,27984879645),(594,8523620417),(595,10330415394599534272529),(598,524933726977814206513796030486),(600,99135754568062822179741766),(601,940931147427704381120188948512),(604,631415314462674765064131125410),(610,972895727750684808),(615,9445746396615217979537),(617,7969714099905344077864),(618,972895729965310105),(620,1878056575655485493),(623,68010047252095123309404296),(624,9408812373322373472404),(626,454899299512557600),(632,876630),(633,139653010940109),(634,9445881507353825239200),(635,1044931881580167208),(636,41376765163411808668692790905519800416),(637,9445602264933595324561),(640,1035932379577892905),(643,1044925283235307560),(654,74961333821370200239407156),(656,18135842811234582790307848),(661,972894628239057032),(663,1035950523265114279),(667,20937430271891785886033951411335774216),(670,15827855906080488570906),(671,1121515068901097625),(672,846760851511083048),(674,38387896273750158727315488),(678,9445795941160532385968),(682,30528587061577169355743252),(683,123160135065756),(709,2039860),(710,1144037465621504206),(725,1531270608053706825),(727,115465919361883271307444302),(736,262470492037476332790507159556),(737,1585336894332985417),(739,1878047779361161236),(741,2150158270771006118239077379776518),(749,4501442454829589045273),(750,140754200109209),(751,3579060207452598640665),(754,228706942197785),(756,15237582618667453587521),(760,124830151204883445431672919),(769,9445746394416463192209),(772,229252201357348),(773,9187455935386055524416),(784,9150634525732254580777),(788,25502113852),(790,7969952812676565639318),(795,11363433067675876794373),(798,130307430383788),(803,1648378493358686254),(806,4685968444013859553312),(810,9445777914665784180911),(813,1144045712428351662),(815,841831266384576189692098322438),(818,7896161273952053141529),(826,1153047412447191216),(830,3726625148993387438105),(832,1878068121400131634),(835,3578961118363849564180),(837,1876020),(838,1744948),(839,2576140875299512566953202514608172),(841,3579091724402780667936),(855,14429765779),(858,127008962633926),(872,3579051200252001648669),(877,9408875425917187055816),(878,1751936540138848260),(881,1787965337157812228),(882,139654687866980),(883,1751958533525987372),(884,1823994134176776196),(885,38387121451963263624847385),(886,391859900382445593),(887,229252201357332),(888,62870636653085369849487502),(889,1878056573977665577),(890,9445746396616224612497),(891,3547445),(892,3468379745757778092054),(893,229253879078941),(894,3800484190580992712726),(897,3318029),(898,4686022481711225905177),(899,3481873),(900,3514641),(901,3547409),(902,486424497105379345),(905,3449113),(907,3514649),(908,3547417),(910,3514653),(911,3547421),(912,3383583),(914,8052809881137044388154088483897365),(915,77380661164105355031191705),(917,3252517),(918,10330289283364003389448),(925,29319919505397767626555414),(926,3481897),(928,3547433),(929,14352044320389790793794),(931,1783483730447679532),(932,1819512527466643500),(934,262472305868950137102397882384),(935,1013431975439507609),(936,14942340130748496445506),(937,15385134048311459332122),(943,31133049971391631574081565),(944,3252549),(945,7708107958216597069662047487623200),(950,983009018693486852242999001106),(952,3547457),(953,14429765785),(955,15385039467768931754004),(956,1955580067739177500680),(957,25390246441303524251942918),(958,77380661330763833635692744),(960,11363649242107258052633),(962,140200685994144),(963,3481929),(968,14610298737421724516418),(971,1143994578694602878),(974,3579091736497408417814),(976,69824827367484),(977,140200551743650),(981,187473242808385),(983,1585320401457225801),(984,180875367579668),(985,572004986935361601),(993,3800466176182281904160),(994,77380661330765482903134408),(997,89464237222577360865640473),(998,16040190086),(999,1950128462002356249),(1002,1144050651304042549),(1004,2150145892881844370974055009206316),(1005,9371630589918488993816),(1006,136903425425432),(1008,69824827367477),(1009,3800466176182281904193),(1010,3579091721653531738144),(1013,49183545467200383874201322732220628996),(1016,572004985794428953),(1017,1071986468787331217),(1018,1860053722890649650),(1021,65289410715086706596585536),(1023,126034354072493372836585513),(1024,1040455222470844551),(1026,3984951630218375274556),(1027,51177427936563469212387987540404125700),(1031,628938224572367735905099096089),(1043,136354073264332),(1044,628920692712954557607981785120),(1050,11363649245956354228265),(1054,7637744768020833730696),(1057,572004985794371609),(1059,1148541614803321039),(1060,15385071003414905135145),(1073,38386863053417298377703444),(1076,136349710737540),(1086,127008023060633),(1088,9445746397715736240273),(1089,8052809881137044388154088483864581),(1092,9445804950009323200717),(1094,633895426113660070443569381512),(1095,175926222905361),(1096,8486470664937689784454),(1097,1148545463630962895),(1099,99135643833552435346219033),(1101,237500216344596),(1102,14647097636781151133702),(1106,262463238002884740209696759812),(1107,9408956488511255027847),(1109,572017632325673008),(1110,193520556703823),(1114,262463238002884740209226858500),(1122,30528513220542283947081736),(1128,564561109960881122918252380185),(1129,8412152194057900466201),(1131,9445881520548568817864),(1136,7933059331129169125523),(1137,10330505473188882989061),(1147,1783483730917580844),(1151,119998505593084561550655492),(1153,9371972920119111884869),(1154,77380403053824954267336861),(1159,250089580634849888059726635013),(1163,14093884496543895789647),(1165,136349240836228),(1173,46733606690836),(1181,436900847008841760),(1187,1207024624592855044),(1188,12618144960200965808201),(1193,3136216726102398369804),(1194,3991977687542609296293890848450006720660520964),(1198,193522570108953),(1203,1000352269719158943043914375200),(1207,95118292983860),(1209,89464348029149190027550728),(1211,12618036868861838114889),(1213,240188780329932554224498057238),(1214,851275997957562420),(1215,126037453139026698543071284),(1217,210015244501054),(1218,1540282755446382614),(1222,968358592548855860),(1223,572010484828962848),(1224,3416421),(1225,28412966809682178847457288),(1226,436896997308571656),(1227,1540284404713701401),(1229,3383639),(1231,3416445),(1232,38386973864497124944904221),(1233,549498534677430304),(1234,4501460470880117825568),(1236,255041945365640239257001074710),(1238,1540282755446104086),(1239,186922815889428),(1240,3383679),(1241,69824827342908),(1242,1013428127551529110),(1243,954848892909838389),(1244,13208364209916567396422),(1247,8264825944947502260245),(1248,119307279958088),(1251,119303454654488),(1252,53332153114649),(1253,7121298999746992775313),(1256,702645110458195989),(1259,3137889),(1260,38387453493361538668937248),(1264,15385052987366054633508),(1265,3416405),(1266,6420205617060791918644),(1267,3579091736498885148704),(1268,7379400237759766896661),(1269,3514721),(1270,1585320400316342304),(1271,3800484194429417726025),(1275,3449173),(1278,15975740591099454292000),(1279,11363464594522804396052),(1281,160950945671151468505186172948),(1282,10810089280713934290948),(1283,121508518396059),(1284,8302007727800557510816),(1285,84633957858827069777190932),(1286,9445746396615218036889),(1288,262470492037476332793191841836),(1290,136902620020788),(1291,614084758375580238029186572422),(1293,7933005284632488460420),(1294,1148541614735728785),(1295,1228863),(1296,1121514518205350023),(1297,17114341526),(1298,391859901187923993),(1301,3416373),(1302,1148536116775346377),(1303,257522056684620191652699734036),(1304,119307279974472),(1306,1148544911525945506),(1307,436900846472011805),(1308,3579051200253008281620),(1309,5192928278081047176273927941259398),(1311,136349642924065),(1313,3514709),(1317,3383655),(1319,1720444883154198590),(1320,1117016417075994750),(1321,8781695137908314874032),(1322,77379554463061318557016224),(1334,549472143445098516),(1335,7969952819276588228756),(1342,11806353092076122742801),(1343,1441187618107924505),(1344,571992890965196832),(1350,8560262144832491298952),(1351,8412616123095850721344),(1352,1589817401732931613),(1353,569517707998534876020811677844),(1354,193520556818497),(1355,3449175),(1356,3137879),(1357,1441221704109391897),(1358,3449161),(1360,31435650338658765257310216),(1361,257520848090832965900962103304),(1367,69825498456124),(1368,572008833883742237),(1369,549492487161872416),(1370,549492486222348320),(1374,13134545706772720951337),(1379,1531270608053510173),(1380,1531279404348096585),(1381,3579091724402914983968),(1383,25502408764),(1384,486442091439161376),(1385,9150490364358582894632),(1387,1153027618351874205),(1389,77380034150470326601253037),(1390,1153052362061512877),(1391,188572754493472),(1392,3579091736498079531033),(1395,136903559659604),(1396,10330559516384881221654),(1398,235299515310100),(1401,8376892688969767052955846304800777),(1402,3578997148810605830161),(1403,89464237222577360865640456),(1405,8043748802220925706402),(1406,136904834859108),(1407,11806353092076257058841),(1408,186925231808532),(1409,1711554781082255380),(1410,382838957232390164),(1411,77380624464302782478557360),(1414,1873515038850056200),(1417,4685909891720541683732),(1418,46733606690841),(1423,5704687645),(1424,2150190453584585897409895756611588),(1425,115464960131176044106907710),(1428,10330613570575056158737),(1429,18135842811238431282331656),(1430,4543774792309250213739999916032136),(1434,229253879201852),(1438,1013422626637553797),(1439,11363577184513824161817),(1443,229253879201812),(1444,2398355975300804952081),(1446,3579028655863706583048),(1447,1720444882952634419),(1449,250085952787394322802864758806),(1455,25692699076967891776733192),(1461,13208422760010325221414),(1462,250085952787434856848778534932),(1463,12101951365465422479368),(1465,10330505466592283009046),(1466,136903425556564),(1468,69824693051421),(1470,10367642179909597126688),(1474,12618144960200697258009),(1476,1531271707766267929),(1479,262466865186185465618499870747),(1480,486435494503555101),(1481,25692182568133827909287944),(1484,12581147876616525348872),(1486,196271013724220),(1488,118761685827731),(1489,136353871487108),(1491,140202833797313),(1494,423386199433068564),(1496,869298643609600157),(1498,1153027620096721056),(1499,841868142865338988141386137620),(1501,3136315803644664659988),(1502,1630343),(1503,267426484283635815526437519368),(1504,314470321470415540720478142508),(1505,124825428261900238379884582),(1506,8560302678878136598664),(1507,16711950537),(1513,136904768757976),(1514,9445602257235269124253),(1517,4501491989479634149405),(1518,1787965337627713540),(1522,1607802660835196936),(1523,17114341511),(1525,9887797135016103903245),(1528,36876074875930962869690397),(1530,9445746394417134690464),(1532,77379554476576516559077533),(1533,1121524414547656776),(1535,7969898751339095335045),(1538,3481957),(1542,6493974569610130817105),(1543,17114341542),(1544,1148541614467752086),(1547,127558852092039),(1549,1153061707843379407),(1550,140754603008222),(1552,15503376519),(1556,1958063),(1558,1433750),(1559,10330613552982870097937),(1560,1148541614534877334),(1563,69824827367453),(1566,140199276593302),(1569,13208332683068834390054),(1571,572004986935320598),(1574,15503908999),(1575,210015244443713),(1580,12544240880419002884121),(1581,3136252754899148898312),(1586,193520556793888),(1587,13208337187768711503919),(1588,77379554359468629844836509),(1591,572010485097414688),(1594,38386973864499874327953428),(1597,1148536666665377993),(1600,62871559003799854209179781),(1604,1153058409174278297),(1606,3137817),(1607,25501859899),(1608,25501851677),(1610,102762605759835960454053894),(1611,140754602959055),(1612,262470492148165809933201719312),(1613,999917329072070806),(1615,140754602934465),(1616,17114579137),(1617,9408852909568585629841),(1618,1711543784623677472),(1619,1878058225996832845),(1620,25501900859),(1621,1878052727767605274),(1622,140204444295321),(1627,8117504253867792375965),(1631,99135754491495030974652441),(1632,959377231817392261),(1635,108312969494662),(1637,175926223003680),(1638,99135754568056224505602065),(1641,250093206342352544623625445398),(1642,257506036793989633953746812936),(1644,1148545463832068262),(1645,1585320399376482327),(1647,32040297616812779986280454),(1648,24483625863555102978187268),(1649,140754602934479),(1652,1117014767875842180),(1654,4095636594410358423596),(1655,436896998315434009),(1656,257511175503540295367743766536),(1657,140203236565190),(1658,14905446628855839596585),(1660,1153027620096835759),(1662,118761685827719),(1663,118761685852295),(1665,1153061707238965410),(1667,108202698242201285109817351),(1668,38387896201692564689485856),(1669,572010485298741280),(1671,5760466794301891623963564903137297),(1672,19647332235236435579551764),(1674,38387453479834795660148768),(1677,257515709381282286892631638024),(1678,8486502191234996043923),(1679,1148539963723579554),(1680,1878058225996537901),(1681,572004987136352281),(1685,136354073288905),(1687,1153027619290603581),(1688,3136252773043574112288),(1689,1445738495661514760),(1691,69823350931488),(1692,69825498415136),(1695,2576128492272046993798198600974340),(1698,1153027620096704657),(1706,9408852909568585605265),(1707,3579091735399373209620),(1709,1153058409375604951),(1710,999917878962102407),(1712,4686022494356415168544),(1713,210015244632158),(1716,31133566403653505653219348),(1717,13134550210374361784393),(1718,1585320400450560032),(1719,25503309884),(1720,67706929840003439371952148),(1723,127007486189734),(1728,1585320401457127453),(1729,12986944728737593425937),(1735,118757524668551),(1738,69825498357789),(1740,3579091735397427052573),(1742,140204444549336),(1745,69823350702109),(1747,3579091736497408442390),(1749,210015244501039),(1752,1153049059767722065),(1758,1153061706903773374),(1759,1153061706903773377),(1760,77380439978843247753101464),(1762,14942245541958624911366),(1768,9445795942809799827632),(1769,1117003218775326857),(1770,1540353673946374166),(1771,1531279404348022804),(1772,436899197472735254),(1774,9445881507353758081184),(1775,1531276106215890964),(1776,18135842874288826065534996),(1778,1585320400517308441),(1779,1117016417478811854),(1781,1261037034668236822),(1783,572004985794273297),(1784,999917878962151625),(1785,436896998113910806),(1786,9445746397716005183689),(1787,1265563178176782358),(1788,571992890964967453),(1790,9150648037628500541540),(1791,70126220946839223790018693),(1793,1607818055877165076),(1794,118761685901462),(1796,136903627686041),(1797,1441187619047546897),(1798,15680200877151237996552),(1802,1261055728781828104),(1804,9445746394417000456352),(1813,8117288054694580748349),(1814,77379554490087314971697305),(1816,2695489),(1817,28412966877236173258014740),(1819,7563957791726800871560),(1820,9445881511201511907504),(1822,11806353092076257116189),(1823,68009493665100585403318407),(1824,193520556761120),(1826,10066845735),(1830,38387232159456451411697686),(1831,8302007697010741919892),(1832,3579060206902842753046),(1833,140203236532443),(1834,140200685912214),(1835,14429962393),(1836,1013430326172065945),(1837,1441256895997812796),(1838,140199276626082),(1839,65289853509024612403519621),(1842,591805464962424588981524570308),(1843,572016532814282784),(1847,31133049971391630768676889),(1849,208915732537373),(1850,15638257736),(1851,1585320401457192977),(1854,3579091736499086163988),(1856,3579091736499086163990),(1858,31133566520765789206003734),(1859,106114416165026),(1861,3800466176181677662233),(1872,13134568225872583925796),(1874,140754603008190),(1879,1441187618913329169),(1881,9445746396616225054880),(1882,1013427027637182621),(1892,85771571437601),(1893,257506036793989633953746829320),(1894,1148541614467629206),(1895,9445746397714998100125),(1896,12544240881519320178708),(1898,188022595969049),(1899,63473212966837899587181743815665393708),(1900,119311306506264),(1901,89466672481051857104838697),(1902,1121515609998917656),(1903,1116979029519540358),(1908,62569032400989367489888392),(1909,968391028141875336),(1912,122060287959187),(1913,11363649242107862130708),(1915,2211045120615058287348242096439340),(1918,954848886466486293),(1920,47834460495901),(1922,3468379745757778149401),(1923,2150190453584401461496005454520324),(1924,89464237222577361335427080),(1926,77380439947315850935247001),(1927,990909029500002437),(1929,1121523865665331393),(1938,7416370328338242347144),(1939,10330568534581466963993),(1940,1878056575655624781),(1942,77379554490085665703985309),(1946,1387137825644060713),(1948,107598198429891477224464425),(1949,118210252030105),(1950,93091014645392451370721300),(1952,17114169494),(1953,1148554259522642124),(1955,8194885793539350070424046468931616),(1956,8523368653936024666308),(1959,17614360255194815450199064448174727207),(1961,12953419926),(1964,8449622206189340754073),(1965,9445746396615218012313),(1966,9445746397714729664665),(1967,1540278906820042759),(1968,3991983132392807325053001755931206494487461892),(1970,14021164861263834480684),(1971,99135754523020228232028167),(1973,8597146621932096512134),(1974,3209967671400791711748),(1976,1261061223655571464),(1977,1878056575655624777),(1978,65894427067769522454855813),(1985,1148538315932745878),(1987,208914457567285),(1992,13134550211474074664996),(1994,8412399899736201928725),(1999,122060220833945),(2000,14362001460),(2002,1121520015763038241),(2003,1261055727976554521),(2006,10330469431197724491796),(2008,9445881510102470025350),(2010,193520556761153),(2011,1878052727767580698),(2012,74961370530209113669025926),(2013,1013398437112283152),(2014,106115691282594),(2015,586815014419263926450411569160),(2017,1153027620231053345),(2019,89766579484054497595400233),(2023,123708011462813),(2024,228704928849985),(2026,3579060210201042362428),(2028,4685909891720541601814),(2031,1116978479696093205),(2032,8486204891529061244949),(2034,572010483352510493),(2037,9187491944945446731924),(2038,9445777927860393476271),(2039,1000352269719158944143426002976),(2043,10331293679543891730452),(2044,680113368560451649),(2047,96725429056282854917668884),(2048,89464347903048400192700433),(2050,1540300897656692758),(2053,35892401450584303412425547350467223588),(2054,51178016225478991900676069276831260692),(2056,232759023736076107084845989908),(2059,1117002668414541833),(2060,1265563178176503830),(2062,30527775260712291088408584),(2063,1387137824704405529),(2065,84633957858852360759353369),(2066,28412966764657727915630612),(2069,1002763471934451529142858489922),(2070,11806488200064071442464),(2073,70125556787483128968192145),(2074,9445602264932789985425),(2076,10330415394599735599109),(2077,419244659253953566905695262797196106547206),(2078,11363649258601207734313),(2079,1720444884026638383),(2080,8560262142083443753095),(2082,12618036868861837647879),(2084,17114652865),(2085,118210453405843),(2089,9445795929614452318384),(2090,123709488226505),(2092,1148545463832207567),(2095,7416370328337436999816),(2097,118207835963539),(2098,1585406721173233696),(2100,136904567431384),(2101,1013430327178879126),(2102,1121502420960280733),(2114,4685909891720541290516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755665 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26e46b18c6708f1 0x1a642de8bc10d62 0x18cc10c85cc88f3 0xd343198b9d0ab3) (w 0x120624090528adf 0xd6c1aa823d1d0d 0xd6e24d859686ab 0x224075823f0491)) (q (w 0x15f61188b528aeb 0x30a2c0c23d063d 0x14bc77840c386ca 0xb74339452f9742) (w 0x22222c3c2e90c72 0xc9431045958bfe 0xc9625586510ce2 0x16da23bc1f108ed))) (q (q (w 0x222d6c5470afe 0x146c71645b38956 0x173670c80088b93 0x16d425585470011) (w 0x146c0fb85c91c32 0x151e5fa80088957 0x127c17a80030a01 0x134a280c36f074e)) (q (w 0x146c0fb836f08da 0x2fd415785cc88db 0xad400442af8a06 0xad60fb8bf517f2) (w 0x16b42dc85850011 0x59e28b8167097a 0x176042809100b9 0xa6614c829f09ed)))) (q (q (q (w 0xa7e191821f090d 0x121e11f814d0645 0x22b2269c2731281 0x158465545ad892e) (w 0x17362a880088b93 0x44003800d0755 0x360578c0c800f 0x4661e829f09ed)) (q (w 0xdf41cb85811761 0xf6e31c83da8b9f 0x5ea2e8c88f0e91 0x7ac04e817b97fe) (w 0x87418645d38a4a 0x152425c8008861b 0x37d428580070aa2 0x2c0a25cc5830d9a))) (q (q (w 0x272a2f0c9e3133e 0xb6c63442e185c2 0x422f1c1f1074e 0x4604e837f0292) (w 0x14940fb888d09bd 0x23c226fc0eb013a 0x21422f3c8e90616 0x9043b944d389a6)) (q (w 0x17416f80d28bd7 0xc8c18f81410702 0x12dc00445ef8482 0x1b342c18c1c8c03) (w 0x8cc82c80088c0f 0xbcc231864b0d9e 0x8ce17a86cf0c96 0x22d2231c5830921))))) (q (q (q (q (w 0x2274403460d9ebe 0x10062008ecc8c27 0x40d230ac271048d 0x35b43a8461786fa) (w 0x23da30dcc6513da 0x752309c36d0c26 0x3d9459a461d88b6 0x8dc309461f933e)) (q (w 0x184e3668ea4846f 0x1872311c0f10341 0x267c7c38b351952 0xcf4647461d868a) (w 0x15262a485cc8c4b 0xf922e6c6390a99 0xc9400443e586d2 0x12e40f78a1d1d9e))) (q (q (w 0x22192c2f10d9a 0x192c3668e530b2a 0xb5e03b82d68b2b 0x330427f8eeb1435) (w 0x189e2828149013a 0x254175822509ed 0x181c366877c85d7 0x12303c5030056)) (q (w 0x79c71b4005824a 0x18ae17c8616824b 0x33621fdc3fb1e91 0x4743cb46358482) (w 0x7a41cf46498226 0x206c33e88308ca7 0x164c1a9843e8caf 0x28421a9c55f093a)))) (q (q (q (w 0x3ffa2c9cbc1207e 0x276232cc7710dee 0x19762b484970c82 0x33f2330cfe512e9) (w 0x216c331c891177a 0x199e271893d1db2 0x2f72348c7251a21 0x1e4434881331106)) (q (w 0x1dbc38989eb1ada 0x78c1a28aff0ed6 0x285c53788268d23 0x14144538c7b03c2) (w 0x9042f64695800e 0x36f22f6c64b05e6 0x42434b869106ce 0x1a7636389011272))) (q (q (w 0x1c644bd90391149 0x28443e384970ad6 0xda41b681e307ca 0x3b6c0ba43e58d22) (w 0xe3c1b381491e76 0x1a860f3834503a2 0x1aa610a8e031579 0x102355c68912c1)) (q (w 0x1a14426404189c6 0x35a433f8a2e8d63 0x24ca362c5f9042a 0xd1443146c98856) (w 0x14fc04e84f88d97 0x181a27cc1490a2a 0x3422303c9750b06 0x1b2a36fc837039a)))))) (q (q (q (q (q (w 0xe1c16482f10c46 0x188c0278fb88c47 0xdc40a186df016e 0x25d459e84b70d32) (w 0xd142ad8583057a 0x50e248850f03d6 0x1b6a102c1490409 0x12f425b80091ca6)) (q (w 0x23aa056c0ad108e 0x42434b44918d0a 0xc0438846238daa 0x8f4242430182c6) (w 0x18bc132866b0ce6 0x27fa242c3f9041a 0x1ec5f2466b869a 0x62c5d846cb957a))) (q (q (w 0xf9c1f685ca8db7 0xb6e16d8cf88b97 0xc0c357809515a5 0x2bea181c0070482) (w 0x1a2449e46df8312 0xf861e083e08dc3 0x3ef2389c0071f9d 0xaa60038bd50552)) (q (w 0x381427e8543104d 0x143c36c82b489fb 0x12ec05980de856b 0x23464f819700ae) (w 0x30c0fe83211746 0x25d4367878506fa 0x21e44ab82f51b2a 0x11646878c9880af)))) (q (q (q (w 0x6640ce8917030a 0x2ac438f89b106ea 0x15b440688031342 0x2ce1a78e730d32) (w 0x30e1328c4d08c1 0x7f62a9854b0011 0x20dc80b84a11699 0xd343a34461925a)) (q (w 0x154c0044543867a 0x141434a8a2d03c2 0x8ac19041e1800e 0x1f1c38c815b0262) (w 0x152e0e5856d0b3a 0x1c36782330b9d 0x405c250854a8467 0x24b41198975106e))) (q (q (w 0x15b411582e08a97 0x19b2115c23312ea 0x164c31f85351a56 0x26944b489171ac2) (w 0x24644b689610606 0x34e41a6833d05ea 0x15b434c89a30c5e 0x287c63a42e181d6)) (q (w 0x1a24175893d1746 0x26c417a854b05c2 0x15b4115895d0f7a 0x8cc4ba8d39066a) (w 0x30406b42eb8396 0x2f743808543003e 0x24b480b84a11652 0x20dc0e5891912da))))) (q (q (q (q (w 0x1a24170401f8202 0xbac082893d003e 0x1c6438589b10456 0x268c19a87c70f7a) (w 0x15b40e58d3912ba 0x7e11989750d32 0x1104279812b19d1 0x11241fb8f748457)) (q (w 0x8ce095809507a6 0x255c42d801f00ad 0x15e0c98710803f 0x167a170cb151279) (w 0x1dbc3e385990966 0x1c4438b8719133e 0x1efc66d8afe85d7 0xd14377815d0ed2))) (q (q (w 0xc0e48c81e305d6 0x1a443c881b50ed9 0x16644f685ad18ca 0x5820dac1e305d6) (w 0x32941b682d7114a 0x1dc44cf8aff072a 0x3cc0da87c70f7e 0xd1417583030202)) (q (w 0x23e40f1891912da 0x216c00f892d12ae 0x326c546819685af 0x3eb40b1813100c6) (w 0x14147f2897500ae 0xc0e07e88f903c6 0x6437b8659100d 0x58c3d482ab007a)))) (q (q (q (w 0x115471e839515d2 0x167c3b4871108e6 0x24f454880290b32 0x78c48c896d0606) (w 0x3ac07e88f90686 0x46c47086de8033 0x33fc5d183ab09fe 0x6443c85050466)) (q (w 0xb5c47c82e1000e 0x6600f895710b6 0x24b403d805702c5 0x3f44ab81d70032) (w 0xd6c3c8401f90b6 0x2940ac8bdd035e 0x9fa01ec1d700ea 0x37c33980630bea))) (q (q (w 0xf441b84c105f2 0x23e4367818b0192 0xf6051891912da 0x1c0c4a3807103c9) (w 0x1a1c1978a7f19ea 0x1174317869b007a 0x67464882ed0d4e 0x229c602880d0332)) (q (w 0x1d6c37b871d145a 0x1c4439c87bf12ea 0x39c80f8aed0ed2 0x258410a834f0326) (w 0x75c07e801f0d12 0x255c42d896d10f2 0x634135401f8032 0x9dc35189ed1422))))))) (q (q (q (q (q (q (w 0x267c39e87c70cd6 0x1c4438a87191456 0x11c0b1855f0ad2 0x2f201ec69900f6) (w 0x25d468f86cf06be 0x1184023803d0ab6 0x24644b6892d0396 0x7c00c895710b6)) (q (w 0x5c5d14057800e 0x2af441383c91c0a 0x150c67685350ec2 0xdd424d8d631422) (w 0x1a8c5a7859b0c62 0x267c4d887c71de6 0x1c3c38c8a2b1322 0x134448c896d0e22))) (q (q (w 0x29b41a6833d0ada 0xeaa038c2150d32 0x16340958a1720c6 0x8ac64d8e0509fa) (w 0x5620d7c50519fe 0x397c031883700e2 0xf4c1fb84a90862 0x6bc0988ba30256)) (q (w 0x25844ba81cb0456 0x102c344850503c2 0x255c42d88f900ae 0x58a02bc01f0032) (w 0x24b403d807185d6 0x1f520ebc1e31232 0x15c0eb81e583c2 0x7c00c895710b6)))) (q (q (q (w 0x2f746d5854280af 0x1ef438c89b116e6 0x15b44ae8d390f8e 0x18220ebc1cb0202) (w 0x3042a18749041e 0x2f7437482cd01b2 0x267c5b98625026e 0x1f1c3df87190e16)) (q (w 0x3cc08084a10b3e 0x13ea115c1cb00f6 0xdf411588370db6 0x24b40eb89750d9e) (w 0x1c47c891912da 0x9441db8b208457 0x6da119c7391026 0x2fc29d87370e42))) (q (q (w 0x9c3bd868104a2 0x2af418386311642 0x2644379884905a6 0x16f42b782331456) (w 0x17d40318969106e 0x10bc7ba83fb1cbe 0x112423783f70952 0x4c45d1812b07a6)) (q (w 0x1a640e5856d035e 0x7844b08975042a 0x8ac20586890a0a 0x13444ab891912da) (w 0xd4a013c0f30202 0x2acc40684970ee2 0xd1434c8acf156a 0x4ae6658966817f))))) (q (q (q (q (w 0x1f1c09b87710dd2 0xbac1a281b516e6 0x78c48c896d125a 0x404079802703ca) (w 0x255c42d801f00ae 0x2c7c49e401f8032 0x1a8a02bc01f004f 0x125c59f820f04d6)) (q (w 0x377c2cf867f0cee 0x278c4cf87c709ae 0x1c4438c83bb1456 0x2464505804718b6) (w 0x24b433e807b020a 0x13241dd826a808f 0x267c26b84dd0d46 0x72c02341af93c6))) (q (q (w 0x7c49e89570032 0x18dc161404790b6 0x135c26e86a30cfe 0x41451589e3133e) (w 0x1a643df877703cb 0xea41a6810512ba 0x278c58081e48457 0x2f441b41e5820a)) (q (w 0x2f63678105185e 0x2f4388877703c9 0xd3419a822b12ea 0x23e4023840b0752) (w 0x24f408289570032 0x15c43c885b003e 0x216c00f893d162a 0x6ac16680d88033)))) (q (q (q (w 0x1d4052815917ba 0x12c20c401f8306 0xb643a384a10dc6 0x63478487cb1a42) (w 0x28ac39e878705a6 0x85403d87110e2a 0x6cc2cb40478bfa 0x1cfc38489eb01b2)) (q (w 0x172a025c4a11e12 0x10642cb83bd0ac2 0x1e1c4f587eb199a 0xb4c3ad875d0e7a) (w 0x1ec250804b059a 0x17f410a80f30396 0x12e0808bdd026e 0x15e1e087b107c1))) (q (q (w 0x142c4da906b0011 0x2f60038282814b 0x2ec206cc00712f9 0x1c3d141ab800e) (w 0x7960038bb48367 0x347a115c0070899 0x1c51a4233800e 0x9de0038ad684a3)) (q (w 0x279213fc0071f79 0x1c3934283800e 0x64600381908587 0x340a15cc0070571) (w 0x1c83642d7800e 0x9e6003827885b3 0x67a176c00707fd 0x1c09d419f800e)))))) (q (q (q (q (q (w 0xc0e0038a1a8277 0xd42183c007064d 0x1c0084327800e 0xd4600385ee8023) (w 0x11da1a9c0070bc5 0x1c16f435b800e 0xd56003835485bf 0x189a1afc0071cb9)) (q (w 0x1d43964007800e 0x6fc1888dea86eb 0x1bdc38c885b01fa 0x200c4d8880d0e3e) (w 0x21e41a786990d4e 0x6447c87130623 0x3843e687f28753 0x9fc15082a3009e))) (q (q (w 0x130c0fc8d45074e 0xea452843a78db2 0x2f121d4c8f90032 0xeac04a84f7198e) (w 0x33c00f43b781d6 0x1c5c38e8199033a 0x407c3ad875d0e0e 0x3f403d82150496)) (q (w 0x8c7b0401f869e 0x2af42fc85bd1782 0xef60f889048047 0xb8400c83110c0d) (w 0x2032188c3a910b6 0x25d41e0cacf0f9e 0x64281854f015a 0xb841d4834510b6)))) (q (q (q (w 0x6642d83a90622 0x37a056c3450781 0x162411d40df85e2 0x138c76c86628477) (w 0x2c49e42e182a2 0x6449682e10623 0xea650f8b4e85c3 0x7cc0bc858d005d)) (q (w 0x26c41d4831501e2 0x39cc40688030dee 0x3b64702814712ea 0x156c0a484e302a2) (w 0xacc1a780191f3e 0x21e43448961042a 0xc4400c82e10bd6 0x7ce47c892d0032))) (q (q (w 0xabc49e800b0031 0x23e40f981f70db2 0x21e20f9c92d0032 0x3d02157c1f31fca) (w 0xab60a484c5055a 0x166c1a38497171d 0x27ac3b4836d0332 0x2bb40c986870e3a)) (q (w 0x2b720c9c1dd0686 0x12ec0d986b90d76 0x1a240ff82030c42 0xab40c980f11526) (w 0xabc4ba819708a6 0x13fc028805b0ab6 0x138c76c88911f3e 0x21e40a8891912da))))) (q (q (q (q (w 0x5240f98387125a 0x1d0a028c9570032 0x2ac0cc86ff0a72 0x125c25080210e3e) (w 0x2c146cc889b093a 0x3d0414286d112a6 0x7741a1891912da 0x1984496893d0216)) (q (w 0x7cc0a4895700a2 0x62010c01910f2 0x8601080518bd6 0x24b44b68919017d) (w 0x7cc010887903ba 0x3914127405b92ae 0x3dc083838f1996 0x1bcc0c987690e72))) (q (q (w 0x156c0cb896108a6 0x25b448c8f9f0d12 0x21e40ee8343125a 0x7cc00c81490042) (w 0x9c02d897512ae 0x70c69b402190f2 0x21e41a18c1112ea 0x640a481f30042)) (q (w 0x2de46188974804f 0x21e40a48027127a 0x8600c80210a1e 0x1c0bc836b1279) (w 0x144c04e89750292 0xbd400880190042 0x23e400c802101d6 0x330415f891a800f)))) (q (q (q (w 0x460a48513028e 0x6140c181810045 0x3a840cc819d0526 0xf145258c050e3a) (w 0x1aa43aa875b0eba 0x8e10a810b062e 0x4449e810b0165 0x524152883703b6)) (q (w 0x21e44b6891912ea 0x6401085130816 0x255c00388f912d2 0x1e00c88f90566) (w 0x209a008c66110f1 0x8ec18282c1055a 0x102c04e81490ee6 0xe1c00c80210a26))) (q (q (w 0x9e4ab80070022 0x25842ad82150fc9 0xd0c00c86891f3e 0x2faa02dc87903ba) (w 0xd1c3a4819d0e06 0xda41b6871d1d5e 0x1bec3438aed0ed2 0x16c49e810b051e)) (q (w 0x8ec182882708a6 0x77400880270292 0x21e44b680070686 0x6401085130816) (w 0x64010887d12ae 0x5241528836800f 0xd3c4b080230382 0x2fd441384df0452)))))))) (q (q (q (q (q (q (q (w 0x24640fb8e590db2 0x24f400c851312da 0x21e401080070056 0xa3a008c97512d2) (w 0x3ac04e8bc50772 0x24f443c80190a26 0x8e01080070056 0x3cf4052822912c1)) (q (w 0x2b3c40686f70046 0x4447c83430292 0x21e4085801912ea 0x84003802b127a) (w 0x442c184248023 0x4601080070032 0x81c40084331235 0x144c00384bd0022))) (q (q (w 0x199a003c0190042 0x170a008c01902a2 0xc42010c91713ae 0x6447c892d0a12) (w 0x23e4003801909aa 0x9e36782768047 0x1efc321839b1421 0xd0419b865d0cee)) (q (w 0x122c63785990c9a 0x7442b68aaf06e2 0x2963ea802280b7 0x19141f3856b08fd) (w 0x2b2430e826b0182 0x19dc34d89e30b56 0x2ad456887bf0f7a 0xd140e884a102a6)))) (q (q (q (w 0x3e0c41e88268157 0x79c21080b51c6e 0xb740558837012e 0x24640a48f41050a) (w 0x8c4968969000e 0x64284893d014a 0x1824107861e8167 0x2fc3b4812a817f)) (q (w 0x2fe1a281d10fce 0x12c455086292055 0xfb4036899f153a 0x186c37487bf0f82) (w 0x24ac07d810d017e 0x17ec10081d1068a 0x138c284893d0166 0x25a400c896d1232))) (q (q (w 0x20da036c023125a 0x3d040f382850156 0x24640088149040a 0x24b44b480070032) (w 0x255c03680a50046 0x1c26a88f88023 0x1b600c80110a26 0x29600382fd0031)) (q (w 0x27ac5278d830b25 0x1d9c3b786411362 0x74416a8e0b1156 0x13fa055c3710ada) (w 0xcdc055883704f2 0x25d40a48aaf0682 0x255c003896d1232 0x4405280190a26))))) (q (q (q (q (w 0x492055c06d12d2 0x29f41ca88370592 0x11f44b086f30ed2 0x126c13540b3868a) (w 0x166c2e48f87041e 0x267c379860913d6 0x1da43b7855b02fe 0x3b7c7578ef120c6)) (q (w 0x24c04388371236 0x246422980b30132 0xd1400c8513000e 0xc14413408783a2) (w 0x21c0a480938476 0x29405581e1127a 0x44205851300da 0x46003801912ae))) (q (q (w 0x6428781eb0409 0x144008c011000e 0x144020801880a3 0x1a82020c957125a) (w 0x1bcc41b87690e72 0x1a244b0834515ea 0x1c00c81210a12 0x1440118957125a)) (q (w 0x55c3df861a80db 0x24b44b68919017e 0x25842ff893d03a2 0x44036893d0082) (w 0x8e011805112ae 0x23e40a18135007d 0x1c00c8023056a 0x21f400840078022)))) (q (q (q (w 0x115a003c019000e 0x6ba008c56d0396 0x2ad43df83bf069a 0x34fa00cc59f1472) (w 0x32fc2cb84cb07da 0x278c3c387c709ae 0xeec38887150e32 0x15c03d8c5b02c6)) (q (w 0x325433d8d068047 0x125c4f18a4b09ae 0x8c20687110e1e 0x8e03d8c5b02c6) (w 0x375a020cb9909b9 0xd4a028c933137e 0x23ea02bc1f10552 0x2c32036c93f162a))) (q (q (w 0x185419140878052 0x12740ea40a59ea6 0x399c19e834d0c86 0x34e42b680110032) (w 0x1a6408280210396 0x1a1437589368033 0x74493896b12b6 0x6449a4021806a)) (q (w 0x66429890d12c6 0x15b469c8d2f1a15 0x3f0c2cc40ab8396 0xc2c2b681df0f7e) (w 0x2ae2fb80ab1dba 0x1e9410687870711 0x4141df8dd7025e 0x17dc055885d127e)))))) (q (q (q (q (q (w 0x26c36a86850032 0x42427182f50c46 0x23ac2f385e48033 0x23ec47885f70d0a) (w 0x8400c88e9108a 0x3e4200cc0070d06 0xefc3d28c05090a 0x254449980510bee)) (q (w 0x1b54342850d129e 0xd417a86230136 0x2f4c47740218212 0x1a0c00c80210c16) (w 0x66003810909c6 0x863638dbf0c45 0x13dc24a80630081 0x209431782f70ce6))) (q (q (w 0x1e1c6028ccd07f2 0x375c09787a5041a 0x1a0c4788a8f0bee 0x211447988eb020a) (w 0x1a1401a802111d2 0x23ba055c6c70212 0x2ac010860b0f8a 0xd427180190d8e)) (q (w 0x19f449b4019800e 0xd400e802192b6 0x2ce34280068157 0x24d47ca81cb0045) (w 0x8e429890d12c6 0x1c54783873d0f95 0x58c5b683c30512 0x8543658b2b19aa)))) (q (q (q (w 0x75c01e40bf80f6 0x39c43682d9037a 0x85433e893f1202 0xf604d84f10046) (w 0x4bc32b819113a1 0xf442680c182aa 0x2ac2fd8023042a 0x138c34284f10d06)) (q (w 0x1c36a809b0032 0x253c33e89328047 0x20ac16483a6807b 0x6fc1a7801f0496) (w 0x24d4389832b10da 0x13c404d807b1202 0xd3c043401f89c6 0x3e5438988d1037e))) (q (q (w 0x1ec01e801f0cfa 0x7e30786850136 0x21340ca87131075 0x1a1400f885110a6) (w 0xf200fc09b0c1e 0x1a1404d86831e26 0x21c6ad8850810f 0x1c36a8023003e)) (q (w 0x1a141da401f8032 0x1c00f80238d06 0x72c05f401f8032 0x21e2fd8901126a) (w 0x21c01487111ee1 0x12c5b9408780f6 0x11c0c881cb1056 0x3bf40798901126a))))) (q (q (q (q (w 0xcd404381050202 0x1a0c05584f1072e 0x26c363803509c6 0x214c10a80c0808f) (w 0x11c42a884d0d06 0x1b1c00c80350166 0x11e003809b003e 0xf2025c6c711ad)) (q (w 0x1a0c02588510d0a 0x64003809b008e 0x1c00c8023003e 0x7e58a89368033) (w 0x1a141c3826100d9 0x11e58a891e8047 0x1b6342805b1099 0x1a1458a81090d91))) (q (q (w 0xecc03640878046 0x212c01a885510ae 0x1b4215885080db 0x1b6084808710ba) (w 0x24bc49f867d12c5 0x1b434180b3015a 0x1ac4055c019000e 0x16a05fc00709a2)) (q (w 0x213442a88570766 0x3cf441d405b9096 0x7bc2a340c18656 0x101c36980c10c06) (w 0x206c02d88510a1a 0x1f4c3a086f72002 0x85405f884d1e72 0x212c42e88530bf6)))) (q (q (q (w 0x1a0c03680ab10aa 0x16e00c8007006a 0x5743df81330369 0x78c17583450dde) (w 0x35ac314869c80db 0x6d43df8991133e 0x17dc1a2806d01e6 0x7c48089350b7a)) (q (w 0x2c5427184f1006a 0x2ae3428683008e 0x1dc41408ccb19e9 0x6d409b87c70dd2) (w 0xbac08080f316e6 0x1ec0f1890100da 0x11c00f85fb162a 0x1a1401a84e309e2))) (q (q (w 0x1c00c805b0156 0x53c0318300803f 0x20bc10682f709ee 0x1ea437b8483062e) (w 0x26fc01480510e22 0x12c499894f1246 0x1a0c3428109068a 0x114401e89228053)) (q (w 0x1a1400f86830052 0x16c3638019006a 0x8ac004401f800e 0x18ec68e8081011a) (w 0x1af433986510532 0x167c2ad849505ae 0x206c17b81d1152a 0xd1459a87bf02a6))))))) (q (q (q (q (q (q (w 0x4243418853077e 0x213442580350d8e 0xd1481e40098d0a 0x1f4437b8a431592) (w 0x1a0c4298f390fa6 0x212c01a88550012 0x2142004c685109a 0x16c00f80090096)) (q (w 0x1a004c0070032 0xdcc3ec40198d06 0x355c32086430c66 0x4473389a518ea) (w 0x23ac082856d0396 0x6c00c88f10166 0xd4479869911ca 0x102c003809b11f6))) (q (q (w 0x2f1c47740118012 0x102c04d80110033 0x34da008c0070012 0xd140158959029e) (w 0x7e58a89328037 0x18bc12a82c91ba1 0x30145e28ea100c6 0x1aa43ad83b90e7a)) (q (w 0x8542fc8105062e 0x2b44b58963127e 0x6c00f86830da6 0x440438023068a) (w 0x242888619006a 0x1f6c4224011800e 0x260a00dc40b0136 0x21441b88d371f4a)))) (q (q (q (w 0x1a9c40189b10036 0x211442e8699068a 0x24205809b0022 0x18642888d9d000e) (w 0x14fa004c0070012 0x47418140118a2a 0x156c55888650226 0xc84212817906ce)) (q (w 0x12447d81491c12 0x98428a8011013a 0x156c32488288037 0x13142128179037a) (w 0x19400d814919fe 0x4428a809d0d0a 0x52451080548037 0x4400d801f806a))) (q (q (w 0x6602480188037 0x109410c855b1dad 0x137458284c9078a 0x26c44fb810b158e) (w 0x13e4401880910e2 0x253c4998699159e 0x824342895912a2 0x5441d980350d06)) (q (w 0x4400d8019068a 0x446568011003e 0x56a003c0070012 0x2641b901703a6) (w 0x46387867f04b5 0xd141c38ff71bc2 0x66003894b0272 0x405c00480110ef1))))) (q (q (q (q (w 0x3f4003892d1296 0x6e17c83a68023 0x2f2008c85b0022 0xc1c4b0401f824e) (w 0x129c41b402392ea 0x1c644b0854d05f2 0xd3c3d4862f0aaa 0x41436c8b891722)) (q (w 0x216c003894b098e 0x19d432a88268053 0xcd42aa89610c22 0x1c4a583a506b6) (w 0x3fb41ad403d8db2 0x125c2e040478db2 0x165c0c2818108b2 0x1cc1a78199033a))) (q (q (w 0x246407e815b00d6 0x216c0e5813912da 0x12e003894b0ace 0x24b441b84a10b2d) (w 0x7b43c2906480a3 0x23e417a804b10f2 0x3a2c003885b0396 0x1c6438f87bd00a2)) (q (w 0x25a420987b51336 0x252c2b3885b0396 0x16ba025c007125a 0x4043f788ff1532) (w 0x9f40ad87510f22 0x3764401870f0f7a 0x18c34c85f11ca2 0x90420d80d312ea)))) (q (q (q (w 0x25b448c82f505e6 0x216c0e5813911f2 0x12c2eb892d0ace 0x2582028c0071296) (w 0xc1c32585f30afa 0x26b431b83b112ea 0x1c3c1f18a2b1336 0x1ec5b989950e22)) (q (w 0x24b402585d700a2 0x72c09c88f91232 0x1c4a5856710b6 0x1c720894a8097) (w 0x216c0e587190f8e 0x216c2ed887880a3 0x156003894b0ace 0x8bc0f6829d20bd))) (q (q (w 0x18c03784f7106e 0x97400b810102b6 0x13a433b8055134a 0x25b44cb8ed50472) (w 0x159c42d81cb0272 0x252c4b482f501d6 0x1444b0800711f2 0x72c56f804b0d12)) (q (w 0x1c4a5856710b6 0x14437c893c80a3 0x252c2b3885b0272 0xa740d24051800e) (w 0x7f40d5827f01da 0xdec18f83230236 0xa546ca893d10f2 0x9944ba809515a6)))))) (q (q (q (q (q (w 0x90482480d31aee 0x246407582f500a2 0x1c4a588f912da 0x146025885b0396) (w 0x4e466990191f4d 0x18c481d40558ace 0x2af47509045135a 0x1c3c51589911336)) (q (w 0x6aa02dc2150e22 0xbe427d866f058e 0x39344d2843e80cb 0x1b3c6ec89750d32) (w 0x2d4034827f00ca 0xbe40f680e501c6 0xa3403188370982 0x21e402d81610732))) (q (q (w 0x17e410a82ff00aa 0x24f434489610b7a 0x25b448c89691e0a 0x216c0e5813911f2) (w 0x102c003894b0ace 0x89a02ac0510096 0x2df44d882c501fe 0x193c00f40658e1e)) (q (w 0x209c05a80690cda 0x7b40b6846f01ca 0x20dc21f84c105f2 0x5841cc828d00c6) (w 0x1a244b089a500ca 0x36546ec893d10f2 0x41244ba8699052a 0x14402a85d71cea)))) (q (q (q (w 0x72c2b3804b0816 0x4e447c896d1232 0x7e42d80071296 0xa1c4ba855b193d) (w 0x24387899b170a 0x1c4c1d3887901fa 0x1c4a5813912d2 0x7c4ab86d910b6)) (q (w 0x2647c82f5125a 0x9940168c17013d 0xbcc12080d3074e 0x7c4ab82f50012) (w 0xb4c590400991f2 0x16f410a8e850ab2 0x57c079868912c2 0x1c6437b899111c6))) (q (q (w 0x15e45c287b50f5a 0x17ec03d896d1232 0x2449689a9127a 0x216c003894b0272) (w 0xdf40c5835a805b 0x21e436c802d12ea 0x252c09c89690022 0x255c47c885b000e)) (q (w 0x1c3c1cc4011803e 0xbe417788370026 0x23e44b485fb0022 0x216c003894b0272) (w 0x24496801f12ae 0x8542bc80228023 0x6fc1a785212022 0x1c4a5813901fa))))) (q (q (q (q (w 0x24b4004807b11f2 0xdda004c01110b6 0x2443c88f9003e 0x19cc31c827e8013) (w 0x4636c85ff008e 0x6341f58f3519bd 0xb4c27689ad15ee 0x1c54515899b0e7a)) (q (w 0x85403d87110e1e 0x8e2638bda8027 0xd9c0ad8c8d0d6d 0x32c14c83a100c6) (w 0x145c73283cd0c7a 0x15e4011893d0d12 0x1c4a581390d32 0x19c431f8dd10c5e))) (q (q (w 0x1b6400484bd01d6 0x21e40df80fd05ea 0x7c4ab88f90e26 0x169c217402d90b6) (w 0x209c15184670466 0x38e43c283970812 0x374401689750376 0x1c07582f50aea)) (q (w 0x2425e88f90db2 0x2582016c01f12ae 0x1c443448a2b0f02 0x252c0148fa7127a) (w 0x7c4ab885b000e 0xa6016800911f2 0x20dc11981c704d9 0x6ec01e82f905de)))) (q (q (q (w 0x414196897506fa 0x21e475a81f1127a 0x1c4a5802d0052 0x23e400f895710b6) (w 0xd3c80840298012 0xb609c80fd037e 0x4403180690879 0x1c6417c815f1ba2)) (q (w 0x26140e387b5106e 0x3ad449e81051e0a 0x25d42bc802d10f2 0x12f40148e750276) (w 0x252c09c80090816 0x255c36c885b000e 0x2b82004c8f9003e 0x252c4b483e90ace))) (q (q (w 0x255c0f18007125a 0x3362008c85b0012 0x10e44ba824101aa 0x4417983450272) (w 0x255c0f180071296 0x1c2008c85b0012 0xf9200fc1e301fa 0xde449d849d05a2)) (q (w 0xd1409c85670bbe 0x24644ab81e30022 0x24b4004894b12da 0x3072008c85b000e) (w 0x644ba89690d9a 0x21e400a80fd0872 0x216c003892d1296 0x156c00483450022))))))))) (q (q (q (q (q (q (q (q (w 0xf679685308053 0x8842ea849516dd 0x258417485870c72 0x11e48c83e90a6e) (w 0x192c7298adb19b1 0x11c4b482f30482 0x1c543c382d705ba 0x1b3409c892d1c2a)) (q (w 0xd1442d843912ea 0x44003894b0012 0xf601e85b8808f 0x11c80b84c303de) (w 0x28fc21c89750d9a 0x216c003894b0052 0x156c00483450022 0x26bc37089608053))) (q (q (w 0x278c03d80fd203a 0x24b40148f270e22 0x1c4a5800910b6 0x6460e8968808f) (w 0x156c00886cd125a 0x28fc42d843912ea 0x1c4a58009068a 0xe2c1b386c08033)) (q (w 0x153c6aa883705aa 0x21e400c8105127a 0x1c5c366876f008e 0x28fc21c8f2712ea) (w 0x24b44a5855b0052 0xd14008885b000e 0xbcc31a40198012 0x25d41f183e912d2)))) (q (q (q (w 0x28fc09c84391326 0x216c003892d1296 0xa600c8009068a 0x216c00387f11295) (w 0x2582023c009068a 0xfa44b4801319e6 0x4e4793899307c6 0xa40238975147e)) (q (w 0x24b4004894b12da 0x4e00c885b000e 0x1c4a5802d10f1 0xf200cc85b0032) (w 0x640f78e371e86 0xbdc02389750d9a 0x18c80b807b0986 0x1c49680110026))) (q (q (w 0x15e44a5401190b6 0x116464c4013800e 0x1da40ce8de501a2 0x2bb4377871d13d6) (w 0xd0c2ae8563003e 0x3ac449401981fa 0x9344b08de7203a 0x278c5c4893d0d12)) (q (w 0x1c4a581630e22 0x216c07e80110012 0xb7414c8dd0803f 0xa636682d701d6) (w 0x17344b0800f1e79 0xa403a883705e2 0x252c16b801f00c6 0x240088387000e))))) (q (q (q (q (w 0x255c366885b01fa 0x5400989750032 0x252c4b6891910f2 0x102c42d8009000e) (w 0x912007c55b0022 0x153c1264015800e 0x24f458a80088033 0x25d400a89570032)) (q (w 0x442ad800f0026 0xb44a5400f90b6 0x21e4007885b000e 0x252c51f90248027) (w 0xd14007885b000e 0x210c4ba401f8012 0x216c003894b0012 0x78c0078da6805b))) (q (q (w 0x241a2885b0272 0x20d2004c0071296 0x3e515899b135a 0x255c1e58f430031) (w 0x41449e802d0012 0x44009801f01e2 0x21a40b9400990b6 0x11ec3d782268023)) (q (w 0xa1c27690051b56 0x266c4d882c513d6 0x246473988031016 0x252c4ba8565125a) (w 0x73c55a4013800e 0x25d200cc6990942 0x3f644ba401f8822 0x9fc160831e805b)))) (q (q (q (w 0x2bc0e280db1dd2 0x48417c817310d2 0x21e449e883703d2 0x25d4009802d0032) (w 0x1c4a5892d0012 0x39dc31588368027 0x24143899b0f7a 0x1c4a58567125a)) (q (w 0x1e7443c403d8d9e 0xf44b482510586 0x159c00480130d9e 0x26ca009c0071296) (w 0x21a4190804786ce 0x25d400c88370116 0x1c4a5892d0012 0xf482489688033))) (q (q (w 0x18b2009c0130032 0x21e40f48bff10d2 0xb46ca893d1382 0x24003894b12ea) (w 0x73c6d340198816 0x64367862b106e 0x4c00480071296 0x263a009c8f9002a)) (q (w 0x5cc04b8837039e 0x365443c81e90242 0x24005893d0262 0x5aa00ac0071296) (w 0x128427b85970bea 0x17411888370536 0x3d0430b8165037a 0x1e141be837f1caa)))))) (q (q (q (q (q (w 0x25a400a89750d9e 0x252c2b381310012 0xc8a00ac2f5000e 0x24b400a80198482) (w 0x56009813111f2 0x3d02016c1e90889 0xb400f837f053e 0xbd407584f70aea)) (q (w 0x23e40048015013a 0x2a8a00ac0130262 0x2f0a00fc3e90bf6 0xca4137402d8bf6) (w 0x133429e87e9050a 0xb411386471ea6 0xd9c24e831d0462 0x358c6d582570b86))) (q (q (w 0x202c4d889eb1306 0x159434c86a71006 0x4c44b6891912ea 0x54003894b125a) (w 0x23e451188f90026 0x263a00ac0130262 0x147c152862d1d92 0x252c4ba80090262)) (q (w 0x6a414a402d800e 0x26c44c1802d127a 0x159434c86a71006 0x252c4b6891912ea) (w 0x5400988f9000e 0x23e400981311446 0x25c0e280108027 0x24f473b8121106e)))) (q (q (q (w 0x260c40b800b13d6 0x7a4329836704fe 0x2417a834f10f2 0x24b4009833511f2) (w 0x1c4a589750aca 0x2d413f839e8023 0xc4c0dc401585f2 0x35a016c5651ca2)) (q (w 0xb4685870b0362 0x39dc00f8d610f8e 0x20dc03c84a1039e 0x69c0bf80a3002a) (w 0x2c49e81210346 0x7a434c8565125a 0xcf41a6834f10f2 0x4c19a89750022))) (q (q (w 0x1c4a5800911f2 0x35841898d0a805b 0x1e425081cf003e 0x25a200fc6990aca) (w 0x16fc2ff826b1292 0x18bc153866d045a 0x2a5c4f5827d0d46 0x204c40a8817133e)) (q (w 0x9fc04584931306 0xe7c77480e106ce 0x20dc17c8015095e 0x24f40fe846f003e) (w 0x21e40f4802d0016 0x1a641a7833d069a 0x24644ba85650022 0x4c19a88f90012))))) (q (q (q (q (w 0x46003894b125a 0xd3c43c81e9004d 0x4c47c80090022 0xdbc6e9852a8023) (w 0x54072401f8a3e 0x20dc04c84c105f2 0x7c49e8295039e 0x252c4b6891912ea)) (q (w 0x7a40088335000e 0x23e4009834f10f2 0x21e40f480270012 0x2447c8013069e) (w 0x1608b80048023 0x279a009c7d50021 0x25a41f481dd146e 0x24b4009800906a2))) (q (q (w 0x1c4a580110ace 0x84c4cd860c802b 0x1f943de813d05a2 0x360423a8da70d26) (w 0x159c1a181dd146e 0x444b68919002a 0x56003894b125a 0x98c2fa82310485)) (q (w 0xf0c7c8402789ee 0xc544b081110bee 0x240a8820d0442 0xee42fb8dfc805b) (w 0x18c12f84151546 0x1a94317802d004e 0x139c16e867f0cee 0x267c4cd8a9d1e82)))) (q (q (q (w 0x4f409f86f71322 0x1efc3de87c10262 0x128473b873b0f8e 0xfa4008834509a2) (w 0x24b4009835112d2 0x252c00480150ace 0x3439d4027800e 0xbdc0b9813110d2)) (q (w 0x9c41b81e7012e 0xd444b483e90ace 0x1c4a5892d0026 0x2400a88790242) (w 0x23dc10983ae801b 0x266c1c7830f1e6a 0x1f1c3de87710dee 0x562b38fb5068a))) (q (q (w 0x159c00a86791565 0x444b68345001a 0x36003894b125a 0x241a887c312d1) (w 0x24f4263892d0026 0x56003894b001a 0xaac16882150c39 0x2b2c34987e50f7e)) (q (w 0x9e2b383450b32 0x44006893d002a 0x440e880071296 0x5e421a8004801b) (w 0x3ac1c98869000b 0x4c003809d06a2 0x56004800d0a3e 0x1d8c0d6847109dd))))))) (q (q (q (q (q (q (w 0x1c7433b880d0332 0x3cf45768a6d0dee 0x85430487ad0ed2 0x3dac819402d8686) (w 0x3c3c1e98e5f0aae 0x66a01ec4c10a3e 0x1d8c670880d0e3e 0xb3a025c1b7018a)) (q (w 0xf41d5804b10d2 0x41c371803b027e 0x10ec01680f101ee 0x23dc373859b0f32) (w 0xcbc71e88370ace 0x18243b487230f7e 0x21e40ee834309ca 0x252c2c8896d1232))) (q (q (w 0x44004840b000e 0x1a244b08015042a 0x1bcc4b0402d801a 0xd1400a803b8d12) (w 0x21a40ba403d8022 0x79c04c84c11902 0x29f41ca88370592 0x4840e8803d0ed2)) (q (w 0x147c00a802d068a 0x3600680110012 0x267c59a845b1f0d 0x1efc09e810d04ba) (w 0x107473e893b13ce 0x25a40e88567152a 0x4c004896d06a2 0x3449e8345098e)))) (q (q (q (w 0x4e00880071296 0x24f400981d1004d 0x1c4a58011001a 0x15c40c28fb6801b) (w 0x2423683108023 0x12009c00d12ae 0x2400689570a36 0x87c1848262800b)) (q (w 0x1b347a182d705ba 0x21a41eb87a112ea 0x7ac43c8343000a 0x23e4003894b0a56) (w 0x255c28d892d0026 0x16c2002c009001a 0x63c503857f07ba 0x25d43668f4104ea))) (q (q (w 0x3bc0bb81eb0fc2 0x17404881170282 0x1c4a5851b000a 0x23e4004800d12ae) (w 0x23e2002c92d0026 0x24f426380130f66 0x644b483e9000a 0x5cc21a8ede802b)) (q (w 0x25a43af887903d6 0x2400689570032 0x1449e801311f2 0x9e003894b125a) (w 0x13dc7a182dd05ad 0x21e41748225167a 0x25a437e875f12c2 0x311c4ba86cd06a2))))) (q (q (q (q (w 0x255c013813110d2 0x4c47c8009001a 0x24b4002893d098e 0x52013c0071296) (w 0x24013805d0282 0x5649680071296 0x209a016c45f07b5 0xf7c449803f0176)) (q (w 0x21e476f8189005a 0xc8c16e82590ebe 0x25d43668f4104be 0x50400c8969002a) (w 0x9c02e80850122 0x4c47c8005127a 0x255c003894b125a 0x137a002c009001a))) (q (q (w 0x30dc4ba40138db2 0x5643c80071296 0x2400988f90ba6 0x9e002800d12ae) (w 0x3d0421a82dd1475 0x1c00c80270d9a 0x149425e83fd01d6 0x344ab8009000a)) (q (w 0x25d419d8408804f 0x99c61b82410636 0x9c4348145006e 0xff443c801311f2) (w 0x27407585d3178a 0x252c0028525097a 0x344ab8009000e 0x28247a184aa800b)))) (q (q (q (w 0x4e366851b03ee 0x2400587e111f1 0x1c4a58975125a 0x1bc402780c88017) (w 0x6841b18297016a 0x3c0449e4027834e 0x24003894b0a36 0x1d9a016c00d12ae)) (q (w 0xdc416a838b0bd2 0x7d447c88370686 0x1c4a581bd03ee 0x344ab80050012) (w 0xd940238500806f 0xd3c01686d903ca 0x1c4a58f01127a 0x24b443c8969006e))) (q (q (w 0x25d4004800d12ae 0x1da44cf8ace806f 0xd3c01b88f9065e 0x20dc002887912ea) (w 0xf60e18438806f 0xdc00d801511f1 0x28200ac00d12ae 0x14ac01788691842)) (q (w 0x24b4002831103ee 0xbe00689570012 0x1ce439b8131001d 0x19bc16483ad2016) (w 0x258406582150bfa 0x168c24784890d6a 0x12ac5048de70ab6 0x24b400280071296)))))) (q (q (q (q (q (w 0x240fb86d903ca 0x24f2007c00d12ae 0xb4017800f0016 0x1441b8079069e) (w 0xec49e400b925a 0x23e41978f010ed2 0xd3c00288370016 0x23e2005c0071296)) (q (w 0x2c007c01b007a 0x252c4ba8015069e 0x21e40068957000e 0x2400983108017) (w 0x4e0068957125a 0x1da428d841f0d55 0x252c7808395127a 0x344ab8009000e))) (q (q (w 0xb5449685fb0686 0x4c47c81d9000a 0x1ce200ac8790016 0xd0c3558f09083e) (w 0xb54496807910f2 0x2c00988f9000a 0x1b3464b8de68037 0x255c4b480150016)) (q (w 0x1d7c49e4015801a 0x1c4a58015005b 0x2c00988f910f2 0x220200ac92d12d2) (w 0x1b3428d8e191e86 0x20dc016802f83ea 0x244a58969002a 0x23e4496800d12ae)))) (q (q (q (w 0x1c00588790026 0x17f42ca89608027 0x24b4002801b108e 0x255c28d80130016) (w 0x306a00ac009001a 0x344ab80130d9a 0x379c00a401b8016 0x16544b08195127a)) (q (w 0x344ab80050036 0x4c0058879125a 0x18bc2ff8668802b 0x131c0ca8b9112c2) (w 0x20dc261802f127a 0x1b34009864b002a 0x1c4a588790016 0x344ab80050012))) (q (q (w 0x1e844a5400b925a 0x1c4c47c8007068a 0x25d400689570016 0x3c241df8fc68027) (w 0x38c41c540158bfa 0xfa42fd83670832 0x209c72989690d82 0x1b342db8ecf092a)) (q (w 0x84c11b401b825a 0xe2c8008253041e 0x1ed43b887410dee 0x10144b485fb12ee) (w 0x24f4263801512c2 0x3d0c25b85bb0a36 0xb540e6801b0ab6 0x252c4b6891900f2))))) (q (q (q (q (w 0x1c1a2892d000a 0x4b4366871311f2 0x255c00581eb0026 0xd7a00ac009001a) (w 0x13c06e82f10582 0x2dc0138edf02e2 0x130c50e86f5104e 0x1c4c0968015106e)) (q (w 0x4c366800903d6 0x5600689570016 0x1b342a88f4319c5 0x2c00a803f0026) (w 0x23e2005c00d12ae 0x4e4a5874f1bde 0x1b642c7801f00b1 0x37bc47c81f71cb2))) (q (q (w 0x2c29280050026 0x25d400689570012 0x4e41b80071296 0x4c6f7871311f1) (w 0x344ab8005106e 0x4e003894b12ea 0x252c43c834f001d 0x1c00689570026)) (q (w 0x403476f400f92ea 0x3204434817501e2 0xe3414582c90596 0x204c3b886f7133e) (w 0xd1462783711032 0x1a64007871311f2 0x4c25f809903ea 0x252c4b6891912ea)))) (q (q (q (w 0x2c2928005000e 0x3e00689570012 0x136c36089fd0f51 0x2f14263810b0772) (w 0x252c3448611127a 0x1b3443c8343000e 0x240058525001e 0x379a009c00d12ae)) (q (w 0x12f436685b119c6 0xfbc2fc89b8802b 0x1b0c68789690c7e 0xdb4525871d0c26) (w 0x280c3aa875d06ce 0x5449e810b1e7a 0x24640098961042a 0xd0c0e0894b12da))) (q (q (w 0x140fb88f905aa 0x3c366800710f2 0x255c004800b0a4a 0x5bc0774013801a) (w 0x281c0098dd302d2 0x149416b85b104ea 0x2400586cd097a 0x4e007800d12ae)) (q (w 0x560788a1f1405 0x6042de85f912a9 0x6644b480a707de 0x1c74309819d1a1e) (w 0xd9c1b4836d1496 0x3cf450187550eba 0x24f4263810b121e 0x246410a80150796)))))))) (q (q (q (w 0xd0c0e0894b12da 0x4c7a183d110d2 0x7dc47c82d5000e 0x255c005800f000a) (w 0x560048879001a 0x18441e7859507e9 0x3d0c2c2801512c2 0x2429280070026)) (q (w 0x3c366800b097a 0x3d62009c00d12ae 0x1494308859507e6 0x563668f5d0b0a) (w 0x6e1bf837d093d 0x19c4b485f904a9 0x23dc1b386e30c26 0x6c47c82d50716))) (q (q (w 0x6740cc80a70302 0x28ac39e871d0ed2 0x243c18b875b0eba 0x42c00a8961042a) (w 0xd3c1e88465098e 0x28340b38f43127a 0x24640e080131eba 0x14003894b12da)) (w 0x2c00786cd0a4a 0x21e400689570012 0xb 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4362502177),(2,136349911261201),(3,1761333),(4,16644243509),(5,16644636725),(6,16643792949),(7,17047683125),(8,1878051078231703581),(12,15503376424),(14,136896043286552),(16,569521334664871854867128590361),(17,4501491990579347103773),(20,9408852909567310364712),(21,123709488275657),(23,9408956494008812773521),(24,945824577209174883543120560172),(25,14362550358),(26,2040039),(31,1117016417478754461),(32,31435207616800996093755400),(33,12953264180),(34,9187505487084370067540),(36,16711688345),(38,124824173590529663033212935),(39,7674638256168252833927),(41,7969898772232433508497),(43,1153045212618268712),(44,77379554463063518116839580),(45,3133394913512134186746978414513706838962389010),(48,7969930299079092658311),(62,178283314408939000453610389508),(63,3969951890496510226617671305375279993627983908),(68,110510113611816),(70,79723788017704),(72,84121834528808),(73,631424381406321873130251010120),(74,110510113595432),(77,16711688264),(78,110511187370024),(82,1035934027234721833),(86,69823350874137),(94,12483674284),(97,70126220901781233994899496),(108,103915527053364),(111,7674624737122832187528),(116,123708011446324),(117,15638011944),(124,9408956494009484419229),(132,16712015912),(135,15717068780757343856017412),(138,84122639949876),(140,86321663205428),(143,86321931657268),(145,84122639835188),(148,86321663090740),(189,7969898751339095335048),(195,842259452048605331),(207,140202833797292),(217,17114325164),(220,38387896201690913408499734),(260,136904298405928),(261,3726625148993387438100),(267,107598235323386772274356229),(269,7221260807318735326679160785797124),(270,95118829191208),(273,90718635196456),(285,77078171553880899432136776),(286,11745419304),(287,11208286248),(288,15503515688),(291,1035923583015108649),(292,1044941227563221032),(302,262474421489161483201370275844),(305,792724804889280552),(308,257522661737848336671320621092),(313,123155570753623),(317,1008922871139590228),(321,783716505653289012),(328,572004987136548893),(330,314468810091766587698415312928),(347,77380661164113053357498502),(348,12819341489),(349,62871743399174749788635270),(350,1117016417613045964),(352,13825794191),(358,14610298719827592028177),(363,140754602934444),(365,1153027620096827432),(366,11879686184),(367,12483698728),(371,136904835670056),(374,70126220906306276918108292),(377,15638257704),(378,12953460776),(381,186922815889476),(383,3209972179399069605907),(390,1044930230432989224),(396,103365100077108),(402,42374172972746327403024976074647937065),(403,140202162356377),(406,572004987136548889),(407,1441187617638162449),(420,4501460453284643151904),(426,106115556081704),(427,136899399024664),(428,103916399468596),(430,106115556941876),(432,52291945363584463420923956),(442,10330361342607443001361),(459,1153061707776008380),(460,1261030437330010129),(462,125732122491488924701327367),(465,68010268698601747129802897),(467,123708011577489),(468,1720457529551208499),(469,9798992004),(473,548888),(475,68010047252083025527226408),(478,77380403053824954267607197),(488,8301998716202987495557),(490,267917366304858986892813368242517855957049888458981442),(492,1148541614467653782),(495,1026937276696404100),(512,9408879932815282135190),(513,9372067455025262534681),(519,267426484357436309217428865044),(525,140203236270120),(529,140202833797310),(533,136904768757975),(540,572004985794428960),(542,8301827553025110147208),(545,75263528432284618715373593),(547,8301741978034516303912),(549,9445746393866841956508),(551,3800484190580992712745),(561,140202833797273),(565,1585320400517603353),(572,4259929638372424429939190039788397352238661676),(576,1153051260872089776),(579,14429511720),(582,703224901470980851325758570528),(584,136902083248192),(593,27984879645),(594,8523620417),(598,524933726977814206513796030486),(604,1148541614467653789),(615,9445746396615217979537),(617,123159664394264),(620,1878056575655485493),(624,9408812373322373472404),(626,454899299512557600),(632,876630),(634,9445881507353825239200),(635,1044931881580167208),(643,1044925283235307560),(654,74961333821370200239407156),(663,8486475169636828897427),(672,846760851511083048),(674,38387896273750158727315488),(676,123709890871453),(682,30528587061577169355743252),(704,12752117800),(709,2039860),(729,123709689569484),(739,1878047779361161236),(744,122113314174702019280207889),(745,1013420427614298152),(750,140754200109209),(752,229253879136276),(758,17114652712),(768,123709689569486),(769,9445746394416463192209),(777,140203236532414),(781,122416726221243987178045472),(785,136903694753832),(813,1144045712428351662),(815,841831266384576189692098322438),(818,7896161273952053141529),(837,1876020),(838,1744948),(839,2576140875299512566953202514608172),(855,14429765779),(866,31133566480222945857052692),(878,1751936540138848260),(882,139654687866980),(884,1823994134176776196),(886,391859900382445593),(894,3800484190580992712726),(898,4686022481711225905177),(902,486424497105379345),(905,15101075613),(907,3514649),(908,3547417),(911,3547421),(917,3252517),(926,3481897),(928,3547433),(929,14352044320389790793794),(931,1783483730447679532),(934,262472305868950137102397882384),(937,15385134048311459332122),(943,31133049971391631574081565),(952,3547457),(962,140200685994144),(963,3481929),(981,187473242808385),(1006,136903425425432),(1008,69824827367477),(1009,3800466176182281904193),(1013,49183545467200383874201322732220628996),(1018,1860053722890649650),(1021,65289410715086706596585536),(1023,126034354072493372836585513),(1026,3984951630218375274556),(1031,628938224572367735905099096089),(1076,136349710737540),(1088,9445746397715736240273),(1097,1148545463630962895),(1099,99135643833552435346219033),(1122,30528513220542283947081736),(1129,8412152194057900466201),(1153,9371972920119111884869),(1154,77380403053824954267336861),(1193,3136216726102398369804),(1207,95118292983860),(1209,89464348029149190027550728),(1215,126037453139026698543071284),(1217,210015244501054),(1218,1540282755446382614),(1222,968358592548855860),(1224,3416421),(1229,3383639),(1231,3416445),(1233,549498534677430304),(1234,4501460470880117825568),(1240,3383679),(1243,954848892909838389),(1244,13208364209916567396422),(1251,119303454654488),(1252,53332153114649),(1264,15385052987366054633508),(1265,3416405),(1268,7379400237759766896661),(1271,3800484194429417726025),(1282,10810089280713934290948),(1288,262470492037476332793191841836),(1290,136902620020788),(1297,17114341526),(1298,391859901187923993),(1301,3416373),(1304,119307279974472),(1311,136349642924065),(1317,3383655),(1321,8781695137908314874032),(1322,77379554463061318557016224),(1344,571992890965196832),(1351,8412616123095850721344),(1354,193520556818497),(1355,3449175),(1357,1441221704109391897),(1358,3449161),(1367,69825498456124),(1380,1531279404348096585),(1390,1153052362061512877),(1395,136903559659604),(1401,8376892688969767052955846304800777),(1406,136904834859108),(1411,77380624464302782478557360),(1417,4685909891720541683732),(1423,5704687645),(1424,2150190453584585897409895756611588),(1425,115464960131176044106907710),(1430,4543774792309250213739999916032136),(1434,229253879201852),(1438,1013422626637553797),(1443,229253879201812),(1444,2398355975300804952081),(1455,25692699076967891776733192),(1461,13208422760010325221414),(1466,136903425556564),(1476,1531271707766267929),(1481,25692182568133827909287944),(1489,136353871487108),(1491,140202833797313),(1494,423386199433068564),(1499,841868142865338988141386137620),(1501,3136315803644664659988),(1503,267426484283635815526437519368),(1506,8560302678878136598664),(1507,16711950537),(1518,1787965337627713540),(1523,17114341511),(1528,36876074875930962869690397),(1533,1121524414547656776),(1538,3481957),(1543,17114341542),(1550,140754603008222),(1556,1958063),(1558,1433750),(1563,69824827367453),(1569,13208332683068834390054),(1575,210015244443713),(1580,12544240880419002884121),(1581,3136252754899148898312),(1586,193520556793888),(1604,1153058409174278297),(1608,25501851677),(1612,262470492148165809933201719312),(1615,140754602934465),(1616,17114579137),(1617,9408852909568585629841),(1619,1878058225996832845),(1620,25501900859),(1622,140204444295321),(1627,8117504253867792375965),(1637,175926223003680),(1655,436896998315434009),(1656,257511175503540295367743766536),(1658,14905446628855839596585),(1660,1153027620096835759),(1668,38387896201692564689485856),(1674,38387453479834795660148768),(1677,257515709381282286892631638024),(1678,8486502191234996043923),(1681,572004987136352281),(1688,3136252773043574112288),(1689,1445738495661514760),(1692,69825498415136),(1706,9408852909568585605265),(1710,999917878962102407),(1719,25503309884),(1720,67706929840003439371952148),(1735,118757524668551),(1745,69823350702109),(1747,3579091736497408442390),(1752,1153049059767722065),(1760,77380439978843247753101464),(1762,14942245541958624911366),(1769,1117003218775326857),(1770,1540353673946374166),(1774,9445881507353758081184),(1783,572004985794273297),(1784,999917878962151625),(1785,436896998113910806),(1787,1265563178176782358),(1788,571992890964967453),(1791,70126220946839223790018693),(1797,1441187619047546897),(1798,15680200877151237996552),(1802,1261055728781828104),(1813,8117288054694580748349),(1817,28412966877236173258014740),(1823,68009493665100585403318407),(1831,8302007697010741919892),(1833,140203236532443),(1835,14429962393),(1837,1441256895997812796),(1843,572016532814282784),(1847,31133049971391630768676889),(1854,3579091736499086163988),(1856,3579091736499086163990),(1881,9445746396616225054880),(1893,257506036793989633953746829320),(1894,1148541614467629206),(1896,12544240881519320178708),(1912,122060287959187),(1915,2211045120615058287348242096439340),(1926,77380439947315850935247001),(1938,7416370328338242347144),(1940,1878056575655624781),(1952,17114169494),(1953,1148554259522642124),(1955,8194885793539350070424046468931616),(1959,17614360255194815450199064448174727207),(1965,9445746396615218012313),(1966,9445746397714729664665),(1967,1540278906820042759),(1971,99135754523020228232028167),(1974,3209967671400791711748),(1977,1878056575655624777),(2000,14362001460),(2008,9445881510102470025350),(2010,193520556761153),(2013,1013398437112283152),(2015,586815014419263926450411569160),(2024,228704928849985),(2026,3579060210201042362428),(2031,1116978479696093205),(2032,8486204891529061244949),(2037,9187491944945446731924),(2039,1000352269719158944143426002976),(2044,680113368560451649),(2059,1117002668414541833),(2065,84633957858852360759353369),(2070,11806488200064071442464),(2080,8560262142083443753095),(2085,118210453405843),(2090,123709488226505),(2100,136904567431384),(2114,4685909891720541290516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755665 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x14c4db805f1c7d 0x3d0c23484650576 0xbc267888100b2 0x1441b809903ea) (w 0x2400584bd0a4a 0x344ab800f0d9a 0x3d6c07c8f5c800b 0x1b34002801383d6)) (q (w 0x344ab800b001e 0x12447a40058012 0x12442e400990ae 0x124478400b91f6) (w 0xb9c34b400d90a6 0x56019884e801f 0x3e29186d7001d 0x6e425804911d1))) (q (q (w 0x105a00fc6d700ad 0x1c573402795e6 0x36c4020402d800a 0x17dc1a7840f00ee) (w 0x250c437882d077e 0x14b4341801f074e 0x26c31182f50816 0x25140a888ed0daa)) (q (w 0x4142688007006a 0x19940028109005a 0x7e016800709a2 0x1447684430135) (w 0x7c01684d1000e 0xb426880070cca 0x4242058dc0803f 0xb6003800502a2)))) (q (q (q (w 0xb4017c09b0921 0x1a14002402d800a 0xb436a84908067 0x1a0c022402d800a) (w 0x188c0078519006f 0xb42488005000e 0x1dc5df400f800a 0xfa42de83bf0bee)) (q (w 0x8c43a8873103a 0x1a0c1d38b070c5e 0xd4356869900ae 0x14b417a801f0212) (w 0x1c26881510c46 0x8e002809b0816 0xbd464f85a70f09 0x17dc03b8fbe805b))) (q (q (w 0x20e458383e90b7a 0xb44b589631206 0x14b40118683074e 0x26c31182f50816) (w 0x4240a88035000e 0x8e00f84d1000a 0x8c00f81051ae1 0x2bcc706402d801e)) (q (w 0x17dc3cf87a507d2 0x2a3c5db88e90b7a 0xb43418bc711e2 0xd401188e511e6) (w 0x3c08284c7000a 0xea43fa4023803e 0x1e7c09885d91362 0x42145898565101e))))) (q (q (q (q (w 0x23bc479869909ae 0x1b1c36986d511f6 0x3c26381050046 0x7c0028035000e) (w 0x9ec09c8da6801f 0x148c49981e30047 0x1a0c3428045068a 0x42400f80070d2e)) (q (w 0x7c376800f000a 0x3a016c00f0392 0x100c007403b815a 0x1401686c70076) (w 0xbfc02d8160801f 0x1a0c010402d842a 0x860078005006a 0x102c0108e6f006d))) (q (q (w 0x1c00f800f000a 0xcb4475403b8066 0x7c002803b0136 0xda01ec0ad0066) (w 0x14003840b0d0a 0x82017c005005e 0x7c268800f1cde 0x33bc0174021805e)) (q (w 0x41047d84037803e 0x23c436283b9085e 0x23bc29184bd0d06 0x23cc30c86c7006e) (w 0x8404d88e911f6 0xd4003802f020a 0x8601e8005001e 0xbe01a8685126d)))) (q (q (q (w 0x8a01bcadd0365 0x16440f18033068a 0x1fa011c01f0042 0x15c41658a2b1322) (w 0xb476587110aee 0x16f42fc82151c2a 0x2952016c1c90272 0x2f1421b882b03de)) (q (w 0x12b4016806300ea 0x8541a281390392 0x1b1c29184bd16ea 0x24045fd891f1266) (w 0xbc0118033127e 0xf4002800f003e 0x7c512803b0042 0xcc3ee400f8042))) (q (q (w 0xf5200fc00f000a 0x15742b18a4b0f0e 0x2b244f7879f0f4a 0x7400683e90bee) (w 0x32010c4c70766 0x8e00780050d06 0x16fc4f785650041 0x54002801d0046)) (q (w 0x8600f8007001e 0x3f52016c6830009 0xd4016895b077e 0x7c0108345000a) (w 0x1f8c003800f002a 0x5400f84c70042 0x1f5a010c007001e 0x8c4017cc431ee6)))))) (q (q (q (q (q (w 0xce37e81310646 0x82442a802d10a6 0x5400f84c7006a 0x1c007802109a6) (w 0x3acc300403b800a 0xf629386d31e1a 0x74016844f0019 0xec00a801f000a)) (q (w 0x1f84006c007001e 0x3c1ab8004803b 0xd442a844f005b 0x3c00a801f000a) (w 0x1faa020c03b000e 0x7ac39c817d00c6 0x4347f087ff073a 0xefc10a80f101f6))) (q (q (w 0x1a5c2fa8afd0416 0xec36983b3006a 0x149c00f800d068a 0x8426980050082) (w 0x5201ac007001e 0x76003800f003a 0x10400e8c8912c5 0x3c01084d30da6)) (q (w 0xf200ec005000e 0x149c36985b50afe 0x7ac27a854903d6 0x1a0c3af8873007b) (w 0x1b4c00f8015003a 0x140208527001a 0x1c007802109a6 0xec01a844f006a)))) (q (q (q (w 0x1c0078015003e 0x7626c8fd0801b 0x3404d8845005a 0x3c00a801f000a) (w 0x1c00784d3000e 0x14006884b178e 0x1a0c4924021801e 0x2abc372402d995a)) (q (w 0x8c0168345000a 0x84139800d000a 0x8e003800f002a 0x21940de85290ff5) (w 0x7c1d98291052a 0x1c00a82730136 0x24006801b0042 0x2a004c005001e))) (q (q (w 0x3400d8009195a 0x26010800f000a 0x84139801d0045 0x1c0078015003e) (w 0x177400d40098012 0x84369800d001e 0x3faa005c009000a 0x24942aa80f11ff2)) (q (w 0x24bc58f886b20d2 0x824293800d098e 0xd1400480050042 0x3c00a801f0016) (w 0x2436985dd000e 0xf200dc0050042 0x155200ec5270da6 0x824006892513d2))))) (q (q (q (q (w 0x5400f800b068a 0x743418007001e 0x1401080090036 0x8400486d30bba) (w 0x30c1244005800a 0x1e12082f305ea 0x294a004c4b70b65 0x8f41c2400b85ea)) (q (w 0x3635781870642 0x1a32007c0050b15 0x14345401b800a 0x462668010803b) (w 0x7e289840b0125 0xeaa010c0051f41 0x25ba011c083011e 0x1418c402d800a))) (q (q (w 0xee0028114806b 0xd6201ec0050245 0x1406c4041800a 0x11e002897e808b) (w 0x2632024c00511a5 0x14087404b800a 0x14e00280e880a3 0xa0a02ac0051ed9)) (q (w 0x1410d4057800a 0x16e0028a1480b3 0x47a02ec0050231 0x141ae405f800a) (w 0x19e002812880cb 0x1472021c0050085 0x141b04069800a 0x1be002822280db)))) (q (q (q (w 0x872000c0050001 0x142a04071800a 0x1de002830c80e7 0x4a002c00506a9) (w 0x19c1d540138d9a 0x1e6046844680cf 0x1d4a02dc05b1259 0x1a7c2b984c9030a)) (q (w 0x206007893c80ff 0x2eea041c00f10b5 0x131c0a888791fbe 0x37e443c40859296) (w 0x22e021885a810f 0x11a046c01b1279 0xf41d54047866a 0x144c04e81790076))) (q (q (w 0x2f2047c4870292 0x12c01a833100e2 0x12e03983ab0076 0x24e47c84a512ad) (w 0x1c4037904b0755 0x17145a34097890e 0x26e2cc89a30f7e 0x25a202ec05d00cd)) (q (w 0x26c419f8479000e 0x26c43c807f1496 0x1efc3de8d390c66 0x166473380f100ba) (w 0x1449e8035134a 0x6c04b81cb0ada 0x216c4b68919090e 0x255c4b086990086))))))) (q (q (q (q (q (q (w 0x252c4ab8049003a 0x74049804310b6 0x11c59a4007801e 0x3c25288f8808f) (w 0x22c4e4893c80cf 0x3c03380070036 0x2582003c00f12ae 0x393a033c01d001e)) (q (w 0x5241b8808700be 0x3c003850f0002 0x2a00ac0150106 0x23e2005c4bd01d6) (w 0x540418043001e 0x1bc0208034802b 0x1741db83ab05be 0x1040a5800c8083))) (q (q (w 0x37fc176404180ba 0x1fe25e850b0c0a 0x142c24386ad0081 0x18c40184041800e) (w 0x1c3c4cf89b10d46 0x38aa018c6990e22 0x16a468481b902fe 0x21e003855b0b4a)) (q (w 0x22e4f18ca70cbd 0x1745d1800d0755 0x34cc616400d890e 0x405c19a8045071e) (w 0x340378079006a 0x23e4020837100ba 0x1c3568713090e 0x32a434786a2801b)))) (q (q (q (w 0x26c44cf89830ae6 0x382c2a287670ed2 0x24140f7883705aa 0x1a641a480071232) (w 0x37c401f404186e2 0x1a8a03cc0070a16 0x260c2b98ca91dee 0x8d432089b1133e)) (q (w 0x33c42a287670ed2 0x20dc03a82d51c16 0x1c48c80790746 0x1e61b886990692) (w 0x2dc043804f00b9 0x1d1c41b82c917ba 0x40b47058a9b042e 0x204c19c87711322))) (q (q (w 0x16a43598d091032 0x10403c855b057a 0x246434c834906e2 0x16f4003801b127a) (w 0x23e436c83bc8083 0x12f403f89690082 0x126444b4041800e 0x1dac09b8a9d0116)) (q (w 0xefc7058b490ed2 0x33c41588d14809f 0x2f74374874719ea 0x2c8a03cc371026e) (w 0x1c4438789e31362 0x40c1b8807902c2 0x40b203ccc5b01ea 0x2f7404587470ed2))))) (q (q (q (q (w 0xce434c8349026e 0x1d32043c3711502 0x58468d8711194e 0x1e42bd8573010e) (w 0x316c02783390206 0x16441a483711502 0x1ec48c8699000e 0x19c49683bf002a)) (q (w 0x23e451f800d0082 0x1c00d893d0e26 0x13c400a815100ce 0x2c16d865a8083) (w 0x1fc3569055000a 0x94a005c0070db2 0x4cc5ee8b21059a 0x267c0ac82171922))) (q (q (w 0x204c38c87411322 0x1d42de81bf1032 0x1c44251803080f3 0x3574052813106ea) (w 0x1c28589830ab6 0xcd44cf8d6e8063 0x33e461487110cde 0x534123837505c6)) (q (w 0xd9c190831f0262 0x1fc25e80790062 0x2c5f880070db2 0x7e441b85bd0d32) (w 0x3f7c6d188f900a6 0xac03f893d12d2 0x6fc48c8151000e 0x3f7c462402b90f2)))) (q (q (q (w 0x6c018c151127a 0x23e402981f9202e 0x6fc015892d1b46 0x19c003804110f2) (w 0xae00784f1002a 0x17e4496807f12d1 0x28fc00680418bfa 0x1c4c47c801502a2)) (q (w 0x3600380670056 0x6c49690170061 0x1c02981f90016 0x6fc6d188f90082) (w 0x540068879000e 0x17d4215802b00ce 0x2e01080070056 0x24f47ef83bf1725))) (q (q (w 0x944f0400d82a2 0x3b444c28f5f00a2 0x174c4f18a9700b6 0x313c43c8813102a) (w 0x19c0038579186e 0x131c42d804311f2 0x5600d893d0016 0x26144b481310031)) (q (w 0x174c54b805b0bee 0x30dc6278879102a 0x23e403380070af2 0x54005885b0086) (w 0x24f200ac01b127a 0x6634c801b0e0a 0x232010c00b002a 0x9638988791a46)))))) (q (q (q (q (q (w 0x1c00a802111f2 0x2640bd40158016 0x8642d892d138e 0x83401085fd13c1) (w 0x204c19a805f006a 0x10e441b88791f76 0x16446f78c37189e 0x23e40008067000e)) (q (w 0x216c00d893d0086 0x23e200ac0150016 0x3d3c4dc40198032 0x6401280068043) (w 0x582003c00b002a 0x3c003400b9bee 0x561c18580800f 0x24b419a83bf1a61))) (q (q (w 0x395c047804b06ce 0x24f44b0800110b6 0x25d400a84870036 0x3d0200cc01d000e) (w 0x25d4038806f1746 0x11401a4025800e 0x33c64c402b80ba 0x3194235856b08b2)) (q (w 0x1da43df8391152a 0x1061a585e112a6 0x102c02083d912ad 0xb742408d1c8097) (w 0x18bc2c18ecd0d9a 0x14bc2fb840f0a66 0x3d041b3804b125a 0x2e8c1d583230642)))) (q (q (q (w 0x258448c896d0002 0xd2c00c81511fbe 0x121c012802b10f2 0x6c49e80151296) (w 0x7400385d712ea 0x255c2c180288097 0x420580950082 0x24f47ef891912da)) (q (w 0xac43c801902a2 0x6c4a58487004a 0xc841b3804b002a 0x132020c00712ea) (w 0x31c1f3813700d6 0x1cac3a387430dba 0x1640c081830e52 0x1c7c602848d0332))) (q (q (w 0x1ea43cf87a50c62 0x17dc1df8c59081e 0x8c41428041125a 0x25b400083231e82) (w 0x3f7c4b085bd1232 0x21e41a5801902a2 0x252c24380250056 0x25d400d893d002a)) (q (w 0x74003804b002e 0x56c066859e8083 0x17844a987110f7e 0x1dc41b819f12ae) (w 0x404a80eb0a0e 0x640a8893d1fbe 0x9401588790696 0x5400d894b090e))))) (q (q (q (q (w 0x104098804b12ea 0x281402c404d800e 0x1ac38f8c050332 0x316400687a90f4a) (w 0x13449685f7077e 0x12c00b80410262 0xac43c8fdf0696 0x121c00c8151004a)) (q (w 0x16f448c80011296 0x25d400d893d002a 0x3600e800712c2 0x13dc29284291659) (w 0x6604e817902e6 0x32400c802f1259 0xa5c150818f0892 0x15c01d803501de))) (q (q (w 0x8c411f80710756 0xc841918f410702 0x131c00a896110d2 0x1c4ba801b127a) (w 0x109c01c4019803a 0x5e415c82a109ee 0x24401e83211e82 0x3d0a012c06f00e6)) (q (w 0x2444ba802907a2 0x4c46f98957000e 0x21e426384e3004a 0x216c00c8073008a) (w 0x6c49e800d002a 0x66003838712ea 0x258400c80331259 0x6c49e800d098e)))) (q (q (q (w 0x8fc0154019803a 0x547a0832300e2 0x1c416f8262804b 0x22418f83810366) (w 0x3437e892d047e 0x25d400d893d12c2 0x2f2017c01d000e 0x3b403881b30666)) (q (w 0x9401783ab0056 0x25d409c8015008a 0x96003800d0032 0x2d7c2ad80630051) (w 0x24b40128fdf175a 0x272409c89570dfa 0x54426389610002 0x25d400d893d0032))) (q (q (w 0x9600e8007001a 0x9741f880a900f9 0x12340c08b5f09d6 0x131c48c896d0272) (w 0x6740cc879f1336 0x21e45c487a90e3e 0x420581511fbe 0xac43c834b002e)) (q (w 0x54012800300de 0x344ba801b127a 0x9a00bc0070032 0x24b42fb83e9077e) (w 0x1e7c3d28787002e 0x1bc01588791712 0x3400c80250006 0x16f400a801b127a)))))))) (q (q (q (q (q (w 0x1c48c896112ea 0x17b44b44003803a 0x3c003800312ea 0x1e00389748007) (w 0x106c00286cf072d 0x3c001800711f2 0x1600d80808007 0x3600e804912ad)) (q (w 0x12d406f40158006 0x1a46e981ff0172 0x17c01e803b0582 0x1384191801f0476) (w 0x216c5188149064e 0x1c496894b002a 0x142b38e80802f 0x1ba41b38f468033))) (q (q (w 0x15409e83210696 0xf1c00c8131027e 0x278c4cf82fb1952 0x39f43e387bf0ee2) (w 0x24644b685671f6a 0x14001800112c2 0x255c00b88f9003a 0xc6658fee802f)) (q (w 0x11c3b487bf0c36 0xefc000891912da 0xd9c4ab89610bfa 0x252c00a885b1cae) (w 0x23e400e8003000a 0x1eac17d4015802e 0x25841df88f9002a 0x740028957002e)))) (q (q (q (w 0x2c401180de802b 0x9c46ee81fb0192 0x12e40cf86cd0896 0x3bc41d58463097a) (w 0x142c00385831aba 0x16e200bc92d002a 0x660f786031e86 0x15c41088f291421)) (q (w 0x1c441b4836d0aee 0xe645a4800b1d96 0x4e4263807505aa 0x7e00180050bf2) (w 0xfc792842d1125 0x640f78d5505ae 0x8e00e84bd0d9a 0x10f40d382e50089))) (q (q (w 0x38cc05b806301e2 0x156c7a185a10016 0x20dc0f780190046 0x24644b0896d003e) (w 0x4e436684bd0002 0x14009885b1296 0x181401b400b803a 0x1b3425e86130c96)) (q (w 0x18fc0108b6a8027 0x4464886a70d7a 0x1da43188a4b133e 0xb54197870d0ece) (w 0x1b344b68881106e 0x13941a585f91296 0x4c4b4800b10f2 0x258400b8001125a))))) (q (q (q (q (w 0xc00a800711f2 0x171c3b44011803a 0x363c1dc838f01e2 0xc84123806106ce) (w 0xf444348c2d0646 0x252c26380111e86 0x21e41a584bd0002 0x24b400989690016)) (q (w 0x1c00b801511f2 0x212008c003000a 0x7e002894b0272 0x7c42d89c70021) (w 0x4c4b4800b0b22 0x23e400a892d002e 0x25b4027400b800e 0xc00289610bfa))) (q (q (w 0x100401f4011803a 0x7bc651832500da 0x4462d883701e2 0x1ec018842306ce) (w 0x4231819f10b6 0x258400583bf11f2 0xc00380150b06 0x4600e801b000a)) (q (w 0xc8c4b4823104d1 0x15c4348c1d041a 0x17f416b8271005a 0xc00e800512c2) (w 0x21a465b8f408027 0x12dc59e855107be 0x1b3420580131e86 0x1742009c01d0036)))) (q (q (q (w 0x3d9c66588371b8a 0x1dbc00c8ed112e6 0x12544f1873d0f0e 0x346c38887150e2e) (w 0x14c403d81392046 0x25b4366801310b6 0x17f41df840b1232 0x14000894b12c2)) (q (w 0x23e400e80030036 0x2c0088007002a 0x19bc72d86be8003 0x394c32586cd0012) (w 0x2cd431789690ed2 0x21e41a58805089e 0x444a584c70002 0x258447c800b077e))) (q (q (w 0xc0028015000e 0x10c000c00f003a 0x1b3c15b40098106 0x1c607837d17ce) (w 0x2e00080650002 0xe001800d0011 0x1e7c4cd8dd51941 0x288c09880031712)) (q (w 0x14003800b10f2 0x2e9c001c0090002 0x7a002c001000e 0x2400280030e26) (w 0xf0002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  intro h15 h28 h44 h46 h58 h59 h62 h64 h91 h92 h120 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755665 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3868,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z836 1) 21),Z1808,Z2677⟩,⟨⟨Z173,Z3983,Z173,Z173⟩,(R u85 Z1073 85),(R u101 Z1985 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z473,Z4081,Z473,Z473⟩,(R Z1256 u27 27),(R (R Z2222 u105 105) u123 123),Z3375⟩,⟨(R u15 Z619 15),(R u91 Z1592 91),Z2413,Z3652⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3900,(R u1 Z41 1),(R u1 Z41 1)⟩,Z922,Z1850,Z2697⟩,⟨⟨Z190,Z4004,Z190,Z190⟩,(R u85 Z1110 85),Z2029,(R u57 Z3118 57)⟩,⟨⟨Z498,Z4104,Z498,Z498⟩,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2265,Z3460⟩,⟨Z719,(R Z1654 u92 92),Z2462,Z3708⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3922,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z971 91),(R u101 Z1889 101),Z2823⟩,⟨⟨(R u15 Z308 15),Z4027,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1167 85),(R u120 Z2056 120),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u91 Z541 91),Z4124,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1511,(R u101 Z2311 101),Z3515⟩,⟨(R u15 Z779 15),Z1727,Z2547,Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3943,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1034,(R u101 Z1933 101),(R u120 Z2892 120)⟩,⟨⟨Z403,(R Z4047 u60 60),Z403,Z403⟩,Z1216,(R Z2165 u105 105),Z3319⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4145 u60 60),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1543,(R u15 Z2386 15),Z3589⟩,⟨Z795,Z1763,(R Z2619 u59 59),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R u65 Z862 65) 85),Z1817,Z2681⟩,⟨⟨Z177,Z3991,Z177,Z177⟩,(R u21 Z1078 21),(R u101 Z1995 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z477,Z4085,Z477,Z477⟩,Z1296,Z2253,Z3397⟩,⟨Z651,Z1609,Z2425,Z3658⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3906,(R u65 Z62 65),(R u65 Z62 65)⟩,Z930,Z1861,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z262,(R Z4012 u60 60),Z262,Z262⟩,(R u21 Z1130 21),(R u120 Z2043 120),(R u62 (R (R Z3183 u46 46) u58 58) 62)⟩,⟨⟨Z502,Z4108,Z502,Z502⟩,(R u21 Z1461 21),Z2269,Z3488⟩,⟨(R u15 Z730 15),(R Z1658 u92 92),Z2471,Z3715⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3927,(R u1 Z103 1),(R u1 Z103 1)⟩,Z989,(R u101 Z1895 101),(R Z2830 u56 56)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4033,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1182,(R u57 Z2070 57),Z3296⟩,⟨⟨(R u91 Z548 91),Z4128,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u62 Z1515 62),Z2359,Z3524⟩,⟨(R u15 Z783 15),Z1734,Z2560,Z3775⟩⟩,⟨⟨⟨Z149,Z3948,Z149,Z149⟩,(R Z1040 u92 92),(R u101 Z1940 101),(R u120 Z2906 120)⟩,⟨⟨(R u1 Z408 1),Z4067,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1220,(R (R Z2193 u44 44) u59 59),Z3325⟩,⟨⟨Z596,(R Z4151 u60 60),Z596,Z596⟩,(R u15 Z1556 15),Z2390,Z3615⟩,⟨Z815,Z1773,Z2639,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,Z896,Z1830,(R u120 Z2685 120)⟩,⟨⟨Z181,Z3996,Z181,Z181⟩,(R u21 Z1085 21),(R u101 Z1999 101),(R u122 Z3090 122)⟩,⟨⟨Z481,Z4090,Z481,Z481⟩,(R (R Z1311 u28 28) u58 58),Z2257,Z3433⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1630 u64 64),Z2435,Z3665⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3910,(R u65 Z66 65),(R u65 Z66 65)⟩,Z936,Z1866,(R u62 Z2770 62)⟩,⟨⟨Z285,Z4019,Z285,Z285⟩,(R u21 Z1142 21),Z2048,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,(R u85 Z1487 85),Z2273,Z3501⟩,⟨(R u15 Z741 15),(R u37 (R u1 Z1677 1) 37),Z2482,Z3721⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3931,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1013 u28 28),(R u101 (R Z1904 u69 69) 101),(R u120 Z2840 120)⟩,⟨⟨Z371,Z4038,Z371,Z371⟩,Z1193,Z2117,Z3300⟩,⟨⟨Z565,Z4134,Z565,Z565⟩,(R u62 Z1520 62),Z2370,Z3559⟩,⟨(R u15 Z787 15),Z1751,(R Z2566 u58 58),Z3782⟩⟩,⟨⟨⟨Z155,Z3952,Z155,Z155⟩,(R u85 Z1060 85),(R u37 Z1959 37),(R u120 Z2910 120)⟩,⟨⟨Z459,Z4071,Z459,Z459⟩,(R u120 Z1224 120),Z2201,Z3333⟩,⟨⟨Z606,Z4160,Z606,Z606⟩,(R u15 Z1563 15),(R u15 Z2395 15),Z3619⟩,⟨Z819,Z1785,(R Z2645 u123 123),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,Z901,(R Z1843 u44 44),(R u120 Z2690 120)⟩,⟨⟨Z185,Z4000,Z185,Z185⟩,(R u85 Z1106 85),Z2018,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z491,(R Z4097 u60 60),Z491,Z491⟩,(R (R Z1335 u89 89) u92 92),Z2261,Z3439⟩,⟨(R Z694 u46 46),Z1641,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3689⟩⟩,⟨⟨⟨Z87,Z3917,Z87,Z87⟩,(R Z957 u27 27),Z1870,(R u120 Z2792 120)⟩,⟨⟨Z289,Z4023,Z289,Z289⟩,(R u85 Z1157 85),Z2052,Z3247⟩,⟨⟨(R u15 Z519 15),Z4118,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u62 Z1504 62),(R u37 Z2291 37),Z3509⟩,⟨(R u15 Z747 15),Z1712,Z2486,Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3935,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1018,(R u37 Z1909 37),Z2850⟩,⟨⟨Z378,Z4042,Z378,Z378⟩,(R Z1206 u56 56),(R (R Z2141 u44 44) u58 58),(R u120 Z3310 120)⟩,⟨⟨(R Z586 u28 28),Z4140,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1532,(R Z2380 u126 126),Z3566⟩,⟨Z791,Z1759,Z2606,Z3787⟩⟩,⟨⟨⟨Z160,(R Z3958 u60 60),Z160,Z160⟩,(R u85 Z1065 85),(R u37 Z1969 37),(R u57 Z2925 57)⟩,⟨⟨Z466,(R Z4076 u60 60),Z466,Z466⟩,(R u120 Z1228 120),(R (R Z2217 u105 105) u123 123),Z3340⟩,⟨(R Z615 u92 92),Z1583,(R u15 Z2401 15),Z3639⟩,⟨Z823,Z1797,Z2651,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z842 1) 21),Z1811,(R u120 Z2678 120)⟩,⟨⟨Z174,Z3984,Z174,Z174⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z474,Z4082,Z474,Z474⟩,Z1288,Z2250,Z3378⟩,⟨(R u15 Z621 15),(R u91 Z1597 91),Z2414,Z3653⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3901,(R u1 Z42 1),(R u1 Z42 1)⟩,Z923,Z1853,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z247,Z4007,Z247,Z247⟩,(R u85 Z1111 85),(R Z2034 u56 56),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z499,Z4105,Z499,Z499⟩,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2266,Z3462⟩,⟨Z720,(R Z1655 u92 92),Z2463,Z3710⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3923,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z980 91),(R u101 Z1891 101),Z2824⟩,⟨⟨(R u15 Z309 15),Z4028,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1168 85),(R u120 Z2057 120),(R Z3261 u125 125)⟩,⟨⟨Z542,Z4125,Z542,Z542⟩,Z1512,(R u101 Z2317 101),Z3517⟩,⟨(R u15 Z780 15),Z1728,Z2548,Z3762⟩⟩,⟨⟨⟨Z141,Z3944,Z141,Z141⟩,(R Z1036 u92 92),(R u101 Z1934 101),(R u120 Z2893 120)⟩,⟨⟨Z404,Z4049,Z404,Z404⟩,(R u120 Z1217 120),Z2170,Z3321⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4147,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1548 u126 126),Z2387,Z3598⟩,⟨Z796,Z1765,Z2626,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R u65 Z868 65) 85),Z1818,Z2682⟩,⟨⟨Z178,Z3993,Z178,Z178⟩,(R u21 Z1080 21),(R u101 Z1996 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z478,Z4086,Z478,Z478⟩,Z1305,Z2254,Z3399⟩,⟨Z654,(R Z1627 u28 28),(R Z2430 u79 79),Z3660⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3907,(R u65 Z63 65),(R u65 Z63 65)⟩,Z932,Z1862,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z270 u5 5),Z4015,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1131 21),(R u120 Z2045 120),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z503,Z4109,Z503,Z503⟩,Z1470,Z2270,Z3491⟩,⟨(R u15 Z735 15),Z1659,Z2472,Z3716⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3928,(R u1 Z104 1),(R u1 Z104 1)⟩,Z992,(R u101 Z1896 101),(R u120 Z2837 120)⟩,⟨⟨Z360,Z4035,Z360,Z360⟩,Z1187,(R u57 Z2074 57),Z3297⟩,⟨⟨(R u91 Z554 91),(R Z4130 u60 60),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u62 Z1516 62),Z2362,Z3525⟩,⟨(R u15 Z784 15),Z1735,(R Z2562 u58 58),Z3776⟩⟩,⟨⟨⟨Z150,Z3949,Z150,Z150⟩,(R Z1041 u92 92),(R u101 Z1941 101),(R u120 Z2907 120)⟩,⟨⟨(R u65 Z434 65),Z4068,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1221 120),(R (R Z2194 u44 44) u59 59),Z3327⟩,⟨⟨Z598,Z4153,Z598,Z598⟩,Z1557,(R u15 Z2391 15),Z3616⟩,⟨Z816,Z1774,(R (R Z2641 u113 113) u123 123),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,Z897,(R Z1839 u44 44),(R u120 Z2686 120)⟩,⟨⟨Z182,Z3997,Z182,Z182⟩,(R u21 Z1086 21),(R u101 Z2000 101),(R u122 Z3092 122)⟩,⟨⟨Z486,Z4092,Z486,Z486⟩,(R (R Z1312 u28 28) u58 58),Z2258,Z3434⟩,⟨Z671,(R (R Z1631 u28 28) u64 64),Z2444,Z3668⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3911,(R u65 Z67 65),(R u65 Z67 65)⟩,Z942,Z1867,(R u62 Z2771 62)⟩,⟨⟨Z286,Z4020,Z286,Z286⟩,(R u21 Z1143 21),(R u120 Z2049 120),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u15 Z513 15),Z4115,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1496 u89 89) u125 125),Z2275,Z3505⟩,⟨(R u15 Z742 15),(R u37 (R u1 Z1678 1) 37),Z2483,Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3932,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1014 u28 28),Z1905,(R u120 Z2841 120)⟩,⟨⟨Z372,Z4039,Z372,Z372⟩,Z1194,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u120 Z3307 120)⟩,⟨⟨Z566,Z4135,Z566,Z566⟩,Z1521,Z2373,Z3560⟩,⟨Z788,Z1753,(R Z2567 u58 58),Z3783⟩⟩,⟨⟨⟨Z156,Z3953,Z156,Z156⟩,(R u85 Z1061 85),(R u37 Z1960 37),(R u120 Z2911 120)⟩,⟨⟨Z462,Z4072,Z462,Z462⟩,Z1225,Z2203,Z3335⟩,⟨⟨(R Z612 u92 92),Z4161,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u15 Z1569 15),(R u15 Z2398 15),Z3620⟩,⟨Z820,Z1788,(R (R Z2646 u113 113) u123 123),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3895,(R u1 Z38 1),(R u1 Z38 1)⟩,Z904,(R Z1844 u44 44),(R u120 Z2691 120)⟩,⟨⟨Z186,Z4001,Z186,Z186⟩,(R u85 Z1107 85),Z2020,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z492,(R Z4098 u60 60),Z492,Z492⟩,(R u91 Z1384 91),Z2262,Z3454⟩,⟨(R Z695 u46 46),Z1642,(R (R Z2459 u46 46) u64 64),Z3694⟩⟩,⟨⟨⟨Z88,Z3918,Z88,Z88⟩,(R Z962 u27 27),(R u37 Z1875 37),(R u120 Z2795 120)⟩,⟨⟨Z291,Z4024,Z291,Z291⟩,(R u85 Z1158 85),(R u120 Z2053 120),Z3257⟩,⟨⟨Z521,Z4119,Z521,Z521⟩,Z1506,(R u37 Z2294 37),Z3510⟩,⟨(R u15 Z749 15),Z1723,Z2487,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3937 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1021,(R u37 Z1911 37),Z2858⟩,⟨⟨Z400,Z4043,Z400,Z400⟩,Z1213,(R (R Z2142 u46 46) u58 58),(R Z3313 u126 126)⟩,⟨⟨(R Z587 u44 44),Z4141,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1537,Z2382,Z3568⟩,⟨Z792,Z1760,(R Z2615 u59 59),Z3789⟩⟩,⟨⟨⟨Z161,Z3960,Z161,Z161⟩,(R u85 Z1066 85),(R u37 Z1970 37),(R u57 Z2926 57)⟩,⟨⟨Z469,Z4078,Z469,Z469⟩,Z1229,(R Z2218 u105 105),Z3341⟩,⟨(R Z616 u92 92),(R u91 Z1584 91),(R u15 Z2402 15),Z3641⟩,⟨(R Z824 u79 79),Z1799,Z2657,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z847 1) 21),Z1813,(R u120 Z2679 120)⟩,⟨⟨Z175,Z3987,Z175,Z175⟩,Z1076,(R u101 Z1987 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z475,Z4083,Z475,Z475⟩,Z1293,Z2251,Z3380⟩,⟨(R u15 Z622 15),(R Z1603 u79 79),Z2416,Z3654⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3903,(R u1 Z43 1),(R u1 Z43 1)⟩,Z925,Z1857,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z258,Z4008,Z258,Z258⟩,(R u85 Z1112 85),(R Z2035 u56 56),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z500,Z4106,Z500,Z500⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2267,Z3463⟩,⟨Z722,Z1656,Z2464,Z3712⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3925,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z982 91),(R u101 Z1892 101),Z2825⟩,⟨⟨(R u15 Z318 15),Z4029,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u85 Z1170 85),Z2059,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u91 Z546 91),Z4126,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u62 Z1513 62),(R (R Z2325 u105 105) u125 125),Z3519⟩,⟨(R u15 Z781 15),Z1729,Z2553,Z3763⟩⟩,⟨⟨⟨Z146,Z3946,Z146,Z146⟩,(R Z1037 u92 92),(R u101 Z1936 101),(R u120 Z2894 120)⟩,⟨⟨Z405,Z4065,Z405,Z405⟩,(R u120 Z1218 120),Z2188,Z3322⟩,⟨⟨Z593,Z4148,Z593,Z593⟩,(R Z1551 u126 126),Z2388,Z3613⟩,⟨Z797,Z1770,Z2627,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,Z883,Z1819,Z2683⟩,⟨⟨Z179,Z3994,Z179,Z179⟩,(R u21 Z1082 21),(R u101 Z1997 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z479,Z4087,Z479,Z479⟩,(R Z1309 u28 28),Z2255,Z3412⟩,⟨(R (R Z665 u69 69) u79 79),(R (R Z1628 u28 28) u64 64),(R Z2432 u79 79),Z3661⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3908,(R u65 Z64 65),(R u65 Z64 65)⟩,Z933,Z1864,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z272 u5 5),Z4016,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1133 21),Z2046,Z3211⟩,⟨⟨Z507,(R Z4111 u60 60),Z507,Z507⟩,(R u85 Z1475 85),Z2271,Z3496⟩,⟨(R u15 Z736 15),(R u37 (R u1 Z1666 1) 37),Z2473,Z3718⟩⟩,⟨⟨⟨Z113,Z3929,Z113,Z113⟩,(R Z1010 u28 28),(R u101 Z1898 101),(R u120 Z2838 120)⟩,⟨⟨Z366,Z4036,Z366,Z366⟩,Z1188,(R u57 Z2076 57),(R u120 Z3298 120)⟩,⟨⟨(R u91 Z558 91),Z4132,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u62 Z1518 62),Z2366,Z3545⟩,⟨(R u15 Z785 15),Z1749,(R Z2563 u58 58),Z3778⟩⟩,⟨⟨⟨Z151,Z3950,Z151,Z151⟩,(R u21 Z1057 21),Z1957,(R u120 Z2908 120)⟩,⟨⟨(R u65 Z443 65),Z4069,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1222,(R (R Z2195 u44 44) u59 59),Z3328⟩,⟨⟨Z600,(R Z4156 u60 60),Z600,Z600⟩,(R u15 Z1561 15),(R u15 Z2392 15),Z3617⟩,⟨Z817,Z1775,(R (R Z2642 u113 113) u123 123),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3883,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z898,(R Z1840 u44 44),Z2688⟩,⟨⟨Z183,Z3998,Z183,Z183⟩,(R u85 Z1103 85),Z2011,Z3095⟩,⟨⟨Z488,Z4093,Z488,Z488⟩,(R Z1313 u58 58),Z2259,Z3436⟩,⟨Z683,(R (R Z1632 u28 28) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3913,(R u65 Z70 65),(R u65 Z70 65)⟩,Z943,Z1868,(R Z2776 u56 56)⟩,⟨⟨Z287,Z4021,Z287,Z287⟩,(R u21 Z1144 21),Z2050,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z516,Z4116,Z516,Z516⟩,Z1500,Z2276,Z3506⟩,⟨(R u15 Z743 15),(R u101 (R u65 Z1692 65) 101),Z2484,Z3724⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3933,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1015 u28 28),(R u37 Z1906 37),(R u120 Z2842 120)⟩,⟨⟨Z374,Z4040,Z374,Z374⟩,Z1199,(R (R Z2139 u44 44) u46 46),(R u120 Z3308 120)⟩,⟨⟨Z567,Z4136,Z567,Z567⟩,Z1527,(R Z2376 u126 126),Z3563⟩,⟨Z789,Z1754,(R Z2590 u113 113),Z3784⟩⟩,⟨⟨⟨Z158,Z3954,Z158,Z158⟩,(R u85 Z1062 85),(R u37 Z1961 37),(R u57 Z2923 57)⟩,⟨⟨Z463,Z4073,Z463,Z463⟩,(R u120 Z1226 120),Z2205,Z3337⟩,⟨⟨Z613,(R Z4166 u60 60),Z613,Z613⟩,(R u15 Z1573 15),Z2399,Z3632⟩,⟨Z821,Z1791,Z2647,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3896,(R u1 Z39 1),(R u1 Z39 1)⟩,Z920,Z1847,(R u120 Z2692 120)⟩,⟨⟨Z187,Z4002,Z187,Z187⟩,(R u85 Z1108 85),Z2022,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z496,Z4102,Z496,Z496⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2263,Z3456⟩,⟨(R Z697 u46 46),Z1648,(R (R Z2460 u44 44) u64 64),Z3696⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3920,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u91 Z967 91),(R u37 Z1879 37),(R Z2804 u126 126)⟩,⟨⟨Z293,Z4025,Z293,Z293⟩,(R u85 Z1159 85),(R u120 Z2054 120),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u15 Z525 15),(R Z4121 u60 60),(R u15 Z525 15),(R u15 Z525 15)⟩,(R u62 Z1507 62),(R Z2299 u46 46),Z3512⟩,⟨Z777,Z1724,(R u57 Z2490 57),Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3939,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1022,(R u37 Z1915 37),(R u120 Z2888 120)⟩,⟨⟨Z401,Z4044,Z401,Z401⟩,Z1214,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3317⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4142,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1538,Z2383,Z3569⟩,⟨Z793,Z1761,(R Z2616 u59 59),Z3791⟩⟩,⟨⟨⟨Z164,Z3981,Z164,Z164⟩,(R u85 Z1068 85),(R u37 Z1972 37),(R u57 Z2927 57)⟩,⟨⟨Z471,Z4079,Z471,Z471⟩,(R u57 Z1242 57),(R (R Z2219 u105 105) u123 123),Z3351⟩,⟨(R Z617 u92 92),(R u91 Z1586 91),Z2409,Z3645⟩,⟨(R Z825 u79 79),Z1800,Z2663,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z849 1) 21),Z1814,(R u120 Z2680 120)⟩,⟨⟨Z176,Z3988,Z176,Z176⟩,(R u21 Z1077 21),(R u101 Z1988 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z476,Z4084,Z476,Z476⟩,Z1294,Z2252,Z3395⟩,⟨Z650,Z1606,Z2420,Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3905,(R u1 Z44 1),(R u1 Z44 1)⟩,Z926,Z1858,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z261,(R Z4011 u60 60),Z261,Z261⟩,Z1128,Z2042,(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z501,Z4107,Z501,Z501⟩,(R u21 Z1449 21),Z2268,Z3467⟩,⟨Z723,(R Z1657 u92 92),Z2468,Z3713⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3926,(R u1 Z102 1),(R u1 Z102 1)⟩,Z985,(R u101 Z1894 101),(R Z2829 u56 56)⟩,⟨⟨(R u15 Z320 15),(R Z4031 u60 60),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u85 Z1171 85),(R u57 Z2067 57),(R u120 Z3295 120)⟩,⟨⟨Z547,Z4127,Z547,Z547⟩,Z1514,Z2356,Z3521⟩,⟨(R u15 Z782 15),Z1732,Z2554,Z3764⟩⟩,⟨⟨⟨Z147,Z3947,Z147,Z147⟩,(R Z1039 u92 92),(R u101 Z1937 101),(R u120 Z2903 120)⟩,⟨⟨Z406,Z4066,Z406,Z406⟩,Z1219,(R (R Z2191 u44 44) u59 59),Z3323⟩,⟨⟨Z595,Z4149,Z595,Z595⟩,Z1553,(R u15 Z2389 15),Z3614⟩,⟨Z814,Z1771,Z2630,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,Z894,Z1825,(R u120 Z2684 120)⟩,⟨⟨Z180,Z3995,Z180,Z180⟩,(R u21 Z1083 21),(R u101 Z1998 101),(R (R u122 Z2998 122) u126 126)⟩,⟨⟨Z480,Z4088,Z480,Z480⟩,(R (R Z1310 u28 28) u58 58),Z2256,Z3432⟩,⟨(R (R Z668 u69 69) u79 79),(R (R Z1629 u28 28) u64 64),(R Z2434 u79 79),Z3663⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3909,(R u65 Z65 65),(R u65 Z65 65)⟩,Z934,Z1865,Z2753⟩,⟨⟨Z284,Z4017,Z284,Z284⟩,(R u21 Z1140 21),(R u120 Z2047 120),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z510,Z4113,Z510,Z510⟩,(R u85 Z1481 85),Z2272,Z3500⟩,⟨(R u15 Z737 15),(R u37 (R u1 Z1672 1) 37),Z2476,Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3930,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1011 u28 28),(R u101 Z1901 101),(R u120 Z2839 120)⟩,⟨⟨Z369,Z4037,Z369,Z369⟩,Z1190,(R u57 Z2080 57),(R u120 Z3299 120)⟩,⟨⟨(R Z560 u79 79),Z4133,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u62 Z1519 62),Z2368,Z3546⟩,⟨(R u15 Z786 15),Z1750,(R Z2565 u58 58),Z3780⟩⟩,⟨⟨⟨Z152,Z3951,Z152,Z152⟩,(R u21 (R Z1059 u5 5) 21),Z1958,(R u120 Z2909 120)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4070,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u120 Z1223 120),(R Z2196 u59 59),Z3331⟩,⟨⟨Z602,(R Z4157 u60 60),Z602,Z602⟩,Z1562,Z2394,Z3618⟩,⟨Z818,Z1782,(R (R Z2644 u113 113) u123 123),Z3824⟩⟩⟩,⟨⟨⟨⟨Z35,Z3885,Z35,Z35⟩,Z899,(R Z1842 u44 44),Z2689⟩,⟨⟨Z184,Z3999,Z184,Z184⟩,(R u85 Z1104 85),Z2016,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z489,Z4094,Z489,Z489⟩,(R (R Z1314 u28 28) u58 58),Z2260,Z3437⟩,⟨Z688,Z1640,(R (R Z2457 u44 44) u46 46),Z3680⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3915 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z946,Z1869,(R u120 Z2791 120)⟩,⟨⟨Z288,Z4022,Z288,Z288⟩,(R u85 Z1156 85),(R u120 Z2051 120),(R Z3237 u59 59)⟩,⟨⟨(R u15 Z517 15),Z4117,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1501,(R u37 Z2287 37),Z3508⟩,⟨(R u15 Z746 15),(R u101 (R u65 Z1698 65) 101),Z2485,Z3735⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3934,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1016,(R u37 Z1908 37),Z2849⟩,⟨⟨Z375,Z4041,Z375,Z375⟩,(R Z1205 u56 56),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3309⟩,⟨⟨Z576,(R Z4138 u60 60),Z576,Z576⟩,Z1529,(R Z2379 u126 126),Z3564⟩,⟨Z790,Z1756,Z2594,Z3786⟩⟩,⟨⟨⟨Z159,Z3955,Z159,Z159⟩,(R u85 Z1064 85),(R u37 Z1962 37),(R u57 Z2924 57)⟩,⟨⟨Z465,Z4074,Z465,Z465⟩,(R u120 Z1227 120),Z2214,Z3339⟩,⟨(R Z614 u92 92),(R u91 Z1580 91),(R u15 Z2400 15),Z3635⟩,⟨Z822,Z1796,Z2650,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3899,(R u1 Z40 1),(R u1 Z40 1)⟩,Z921,Z1849,Z2693⟩,⟨⟨Z189,Z4003,Z189,Z189⟩,(R u85 Z1109 85),Z2026,(R u57 Z3117 57)⟩,⟨⟨Z497,Z4103,Z497,Z497⟩,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2264,Z3458⟩,⟨Z718,(R Z1653 u92 92),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3707⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3921,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 Z970 91),(R u37 (R Z1888 u5 5) 37),Z2806⟩,⟨⟨(R u15 Z305 15),Z4026,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u85 Z1166 85),Z2055,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u15 Z530 15),Z4123,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u62 Z1510 62),(R u101 Z2304 101),Z3514⟩,⟨(R u15 Z778 15),Z1726,Z2541,Z3759⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3942,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1025,(R u101 Z1932 101),(R u120 Z2891 120)⟩,⟨⟨Z402,Z4045,Z402,Z402⟩,(R u120 Z1215 120),Z2161,Z3318⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4143,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1540,Z2385,Z3570⟩,⟨Z794,Z1762,(R Z2618 u59 59),Z3792⟩⟩,⟨⟨⟨Z172,Z3982,Z172,Z172⟩,(R u85 Z1069 85),Z1983,(R u57 Z2928 57)⟩,⟨⟨Z472,Z4080,Z472,Z472⟩,(R u57 Z1245 57),(R (R Z2220 u105 105) u123 123),Z3372⟩,⟨Z618,Z1588,Z2411,Z3651⟩,⟨(R Z827 u79 79),Z1801,(R u120 Z2674 120),Z3866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
