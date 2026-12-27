import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2613720 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126456722931776) (lf 57349) (lf 57349)) (lf 16040452263) (lf 1712209) (lf 2056403)) (node (lf 9887797121270329483268) (lf 105015642742935) (lf 119311441764553) (lf 9408965512754617893054)) (node (lf 88520954929289) (lf 106115691405495) (lf 69825498701911) (lf 3309867)) (node (lf 10846928735012546469894) (lf 118210990497927) (lf 1646761) (lf 126453501706256))) (node (node (node (lf 13221568645) (lf 131955623329876) (lf 13221568645) (lf 13221568645)) (lf 62126769446953) (lf 123709085573265) (lf 2039929)) (node (lf 417811) (lf 12819341499) (lf 136903761928345) (lf 141303956250849)) (node (lf 761883) (lf 35738289143840) (lf 1843297) (lf 3211591)) (node (lf 26391030841380) (lf 43985364615176) (lf 15906480301) (lf 139648178307096))) (node (node (node (lf 11208417415) (lf 136354877866086) (lf 11208417415) (lf 11208417415)) (lf 132504104607889) (lf 6107619411) (lf 2072701)) (node (lf 5704458245) (lf 68723839311925) (lf 16846119067) (lf 3293443)) (node (lf 53330676293649) (lf 1613893) (lf 9445746397715736690848) (lf 3293535)) (node (lf 1532079) (lf 7315497029) (lf 132507191861423) (lf 105564391079976))) (node (node (lf 40134926082057) (lf 103915996995749) (lf 1761367) (lf 69827243663455)) (node (lf 10256777044238822162438) (lf 1135012671898730668) (lf 6241820749) (lf 3244321)) (node (lf 11611218085) (lf 954875284611965060) (lf 60480052543526) (lf 3309935)) (node (lf 12684992677) (lf 6375989319) (lf 62129655382064) (lf 138550545711156)))) (node (node (node (node (lf 1204357) (lf 139650862661696) (lf 1204357) (lf 1204357)) (lf 8781505959783715618958) (lf 53331750412305) (lf 1728691)) (node (lf 113811198713999) (lf 1107986125593821334) (lf 136904298930391) (lf 141304359002305)) (node (lf 972865490711134344) (lf 140200686117039) (lf 12913153249393756520526) (lf 3277107)) (node (lf 96218610196615) (lf 127008023044231) (lf 68727060930637) (lf 92369177608216))) (node (node (node (lf 1105927) (lf 123159664394326) (lf 1105927) (lf 1105927)) (lf 91882494649641645491191824) (lf 132506252353741) (lf 8389615707)) (node (lf 14161207443) (lf 12550824091) (lf 1794139) (lf 9482770506747171700960)) (node (lf 761917) (lf 106115691421857) (lf 53332622934048) (lf 3342663)) (node (lf 26391030824968) (lf 647245) (lf 62129856897103) (lf 1572928))) (node (node (node (lf 1122313) (lf 138554572243056) (lf 1122313) (lf 1122313)) (lf 3959857203) (lf 14698586323) (lf 563017030879117372)) (node (lf 696373) (lf 4094074925) (lf 68725987057755) (lf 3211529)) (node (lf 123708011454617) (lf 46734412128261) (lf 1892579) (lf 3195235)) (node (lf 4094042157) (lf 14027432133) (lf 140203773255855) (lf 123156577386536))) (node (node (lf 92918464454791) (lf 103366241173668) (lf 51682885648454) (lf 69827176546366)) (node (lf 118207768879239) (lf 69823350956091) (lf 139103322218715) (lf 3260709)) (node (lf 12148121765) (lf 43435608825863) (lf 15503777959) (lf 3195259)) (node (lf 8707709976289488437388) (lf 7449731087) (lf 1007715) (lf 116560447045686)))) (node (node (node (node (lf 73733) (lf 126457259802696) (lf 73733) (lf 73733)) (lf 62125695688745) (lf 62128917192777) (lf 16712130775)) (node (lf 2951695233922430500872) (lf 4228358203) (lf 123709622493385) (lf 141304358904001)) (node (lf 118757994471560) (lf 1144019871287689390) (lf 140202833862875) (lf 3277119)) (node (lf 127005338427527) (lf 1646665) (lf 1639378441399271468) (lf 109961363914776))) (node (node (node (lf 2617434119) (lf 138552827412566) (lf 2617434119) (lf 2617434119)) (lf 132504104607919) (lf 8265082710607389065360) (lf 8255135803)) (node (lf 5704458259) (lf 35738222026805) (lf 6376087579) (lf 9482761497348356702400)) (node (lf 4362346521) (lf 141300197728417) (lf 141302345490649) (lf 3260747)) (node (lf 11342749833) (lf 1794253) (lf 69826438291535) (lf 1835104))) (node (node (node (lf 40133852209159) (lf 139654889193596) (lf 40133852209159) (lf 40133852209159)) (lf 11289668611578937106450) (lf 1744981) (lf 141304224522429)) (node (lf 47830433718291) (lf 106115557187765) (lf 8389369947) (lf 3211543)) (node (lf 1351717) (lf 112713432342661) (lf 15906414757) (lf 3178861)) (node (lf 3020201997) (lf 15906480325) (lf 1974385) (lf 138549740404776))) (node (node (lf 84122371432581) (lf 34638307680279) (lf 122610110881943) (lf 140204578824415)) (node (lf 819738705199775878) (lf 69823216705591) (lf 139103322218701) (lf 3227943)) (node (lf 30239724216359) (lf 56630687948871) (lf 1892553) (lf 83572547584016)) (node (lf 7449485359) (lf 16040730831) (lf 811059) (lf 131953610063926)))) (node (node (node (node (lf 565253) (lf 139651399532616) (lf 565253) (lf 565253)) (lf 62125695672361) (lf 101553901283135817486237712) (lf 17114783927)) (node (lf 7674638256168252850312) (lf 4228341787) (lf 119311307448473) (lf 141304224751809)) (node (lf 14631256219) (lf 35738356260897) (lf 140202699612375) (lf 3227973)) (node (lf 1384489) (lf 44535120437257) (lf 139104396091565) (lf 126454038577176))) (node (node (node (lf 11208302727) (lf 136354475212896) (lf 11208302727) (lf 11208302727)) (lf 106114751766673) (lf 1728595) (lf 16980598971)) (node (lf 204805) (lf 68723570860085) (lf 16846135515) (lf 3219847)) (node (lf 6510092321) (lf 1153027620231151776) (lf 9445746397716005191888) (lf 3293521)) (node (lf 483375) (lf 5436448837) (lf 13503584176538181550126) (lf 2064508))) (node (node (lf 40134925950981) (lf 12550856883) (lf 120960776315090) (lf 1153060609606779068)) (node (lf 47832446984211) (lf 139101174472885) (lf 68725987057741) (lf 3244315)) (node (lf 29140078338053) (lf 14295867589) (lf 61029808365607) (lf 3162479)) (node (lf 3984766962290204639244) (lf 1695823) (lf 62129789829200) (lf 109963242962996))) (node (node (lf 92919001391241) (lf 34088551858198) (lf 9076770979996205891734) (lf 9445881521099734106302)) (node (lf 2214797335) (lf 11732696719620923932726) (lf 1826911) (lf 3162411)) (node (lf 56628540153895) (lf 12027736550504854511622) (lf 1974473) (lf 109960827043856)) (node (lf 11879702695) (lf 16040845519) (lf 2023651) (lf 109964048269376))))) (node (node (node (node (node (lf 155655) (lf 131954281152576) (lf 155655) (lf 155655)) (lf 12819226767) (lf 53331750412361) (lf 2056371)) (node (lf 112161729937549) (lf 855784546461073558) (lf 136903762043093) (lf 141304359002361)) (node (lf 119307280507017) (lf 140200686117051) (lf 69825498701903) (lf 3326251)) (node (lf 10847144907794660253702) (lf 127008023109831) (lf 16174882985) (lf 131951059927056))) (node (node (node (lf 13221601413) (lf 136353669906516) (lf 13221601413) (lf 13221601413)) (lf 62125695639569) (lf 132505178595473) (lf 140754200477912)) (node (lf 3422740499) (lf 12685107355) (lf 9150593986187843240136) (lf 141303956250817)) (node (lf 499745) (lf 35738289045536) (lf 53332689952801) (lf 3227975)) (node (lf 216195324652584968) (lf 14027399367) (lf 1135039063399170220) (lf 1376296))) (node (node (node (lf 13355901063) (lf 138553901154406) (lf 13355901063) (lf 13355901063)) (lf 8855234388183685070992) (lf 5839151123) (lf 68727664902236)) (node (lf 5704687641) (lf 4362575917) (lf 9224371956933029675162) (lf 3326211)) (node (lf 10625756967207516176400) (lf 46734412161093) (lf 9445746396616225063072) (lf 3318163)) (node (lf 12483674284) (lf 5167947789) (lf 140203773452495) (lf 109962437656616))) (node (node (lf 79790579942186610048679940) (lf 103366241173668) (lf 52232641470535) (lf 69827243532351)) (node (lf 100615582834835) (lf 1135011022429913260) (lf 8389369941) (lf 3178789)) (node (lf 99517145063557) (lf 1630279) (lf 56631426072614) (lf 3342703)) (node (lf 12684992653) (lf 7449731143) (lf 17248952559) (lf 139650057355316)))) (node (node (node (node (lf 1204359) (lf 116561655005256) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 53331750395977) (lf 1126035161941164210)) (node (lf 1187857) (lf 1107989974220062870) (lf 123709622509721) (lf 141304358969569)) (node (lf 118757994471574) (lf 140200551866551) (lf 12913288357932669026382) (lf 3309875)) (node (lf 100616656707719) (lf 1035945575865450695) (lf 68727060930605) (lf 98966247473176))) (node (node (node (lf 1543577607) (lf 126458199326806) (lf 1543577607) (lf 1543577607)) (lf 106114751783081) (lf 123709085556881) (lf 8389615675)) (node (lf 945853788618670227) (lf 16845856923) (lf 6376104027) (lf 9482770506747171700928)) (node (lf 414364153214615564) (lf 141300197744829) (lf 436900847076114464) (lf 3162443)) (node (lf 11342766217) (lf 745549) (lf 62129856897071) (lf 1638472))) (node (node (node (lf 22541129293831) (lf 139654083887216) (lf 22541129293831) (lf 22541129293831)) (lf 3557187603) (lf 14295916691) (lf 68726725247036)) (node (lf 5704687621) (lf 68723570810925) (lf 6510321755) (lf 3326221)) (node (lf 123708011454609) (lf 1459208065542299652) (lf 1941701) (lf 3228003)) (node (lf 3288702989) (lf 14832771277) (lf 1144046262788341966) (lf 126455112319016))) (node (node (lf 92919001325703) (lf 12617949348) (lf 51682885648406) (lf 69827176415294)) (node (lf 118209782161559) (lf 35738356211759) (lf 139103053766869) (lf 3309861)) (node (lf 11611185285) (lf 56630687899719) (lf 9076870067985174806694) (lf 3219847)) (node (lf 1433647) (lf 4058707078566841466894) (lf 1007699) (lf 117659958689846)))) (node (node (node (node (lf 2483101701) (lf 131954818023496) (lf 2483101701) (lf 2483101701)) (lf 62126769446959) (lf 53331750363153) (lf 16712130743)) (node (lf 2951695242168969052172) (lf 4094124083) (lf 136904298930389) (lf 141304358772929)) (node (lf 1270064576834265106) (lf 1144019321196298414) (lf 123710025162959) (lf 3326271)) (node (lf 127005875298439) (lf 44535120453701) (lf 16980517101) (lf 116558433779736))) (node (node (node (lf 4764917767) (lf 139652339056726) (lf 4764917767) (lf 4764917767)) (lf 132503030849681) (lf 8855378520966094717072) (lf 13946306041455445753914)) (node (lf 434195) (lf 4362575931) (lf 8255135771) (lf 3162371)) (node (lf 6509830169) (lf 141300197630113) (lf 141302345474265) (lf 3293515)) (node (lf 792726454291169416) (lf 1794255) (lf 69826438291503) (lf 1884262))) (node (node (lf 40134925950983) (lf 12282405043) (lf 6241820741) (lf 139104127525053)) (node (lf 30238247673863) (lf 139101174472891) (lf 53332555767885) (lf 3227927)) (node (lf 29140078370853) (lf 14295834821) (lf 129757540286628) (lf 3244397)) (node (lf 7315234853) (lf 13758931085) (lf 62129856946257) (lf 139649252048936))) (node (node (lf 110510650499205) (lf 30239992635415) (lf 9076798002144061571270) (lf 140204578824383)) (node (lf 963853893275631750) (lf 69823216672815) (lf 139103053717709) (lf 3260711)) (node (lf 25841275035655) (lf 56630687883271) (lf 1892521) (lf 1179664)) (node (lf 4228243495) (lf 14966972615) (lf 679987) (lf 136351656640566)))) (node (node (node (node (lf 4630814725) (lf 117661971955796) (lf 4630814725) (lf 4630814725)) (lf 35737416605713) (lf 101553901350691461298487312) (lf 16577781975)) (node (lf 7674638256168252833928) (lf 8254906427) (lf 136903762026649) (lf 141304224686305)) (node (lf 270363) (lf 35738356162593) (lf 140202699579599) (lf 3293509)) (node (lf 26940786663461) (lf 43985364631620) (lf 132507057627309) (lf 131951596797976))) (node (node (node (lf 13355786375) (lf 138553498501216) (lf 13355786375) (lf 13355786375)) (lf 132504104607917) (lf 5839167571) (lf 17114816731)) (node (lf 434201) (lf 8389107771) (lf 14832853147) (lf 3227907)) (node (lf 35736342700049) (lf 9445602264933595480224) (lf 8302034753247350751392) (lf 3277139)) (node (lf 163831125229612) (lf 6241787981) (lf 140203907735783) (lf 2080894))) (node (node (lf 22541666230281) (lf 12282388627) (lf 118761551708356) (lf 1139548160517701820)) (node (lf 47832446984199) (lf 139101174472877) (lf 6510321741) (lf 3277083)) (node (lf 1315075283132653572) (lf 117111747289221) (lf 56631493189671) (lf 3211631)) (node (lf 11879686309) (lf 5436465223) (lf 62129789829168) (lf 123157382692916))) (node (node (lf 110511187435657) (lf 30239925518358) (lf 9076798002144061472918) (lf 9445881521099733975230)) (node (lf 1677910025) (lf 11732696719620923932718) (lf 53332690034775) (lf 3195179)) (node (lf 56627600613383) (lf 118211393167559) (lf 1974441) (lf 116557896908816)) (node (lf 12819243183) (lf 14966972559) (lf 2023635) (lf 116561118134336))))) (node (node (node (node (node (lf 141838207991812) (lf 136352327729216) (lf 141838207991812) (lf 141838207991812)) (lf 16040583343) (lf 62127843434569) (lf 1859795)) (node (lf 112161729912964) (lf 1107989974220161190) (lf 119311441764505) (lf 141304359002353)) (node (lf 119307817394313) (lf 106115691372719) (lf 69825364451415) (lf 3178801)) (node (lf 10847144912193109417990) (lf 118211393151111) (lf 1117024664419893416) (lf 139647641436176))) (node (node (node (lf 13221798021) (lf 138552693194836) (lf 13221798021) (lf 13221798021)) (lf 62126769446929) (lf 123709085556937) (lf 2056315)) (node (lf 10403111059) (lf 16845873339) (lf 8265118743802991411352) (lf 141303956119745)) (node (lf 761889) (lf 35738154827808) (lf 53332622934096) (lf 3260743)) (node (lf 22542538801160) (lf 14564335817) (lf 1957999) (lf 1474612))) (node (node (node (lf 13356032135) (lf 139653412798566) (lf 13356032135) (lf 13356032135)) (lf 1466419) (lf 12470404365078758055954) (lf 68727664902204)) (node (lf 434181) (lf 68723839311917) (lf 1810525) (lf 3350935)) (node (lf 106113677861009) (lf 42336097181701) (lf 1859683) (lf 3342687)) (node (lf 1417261) (lf 7315628109) (lf 140203773452463) (lf 116559507521576))) (node (node (lf 79791760533807327459983364) (lf 12617949362) (lf 52232641470487) (lf 69826438225983)) (node (lf 118207768879251) (lf 1564735) (lf 8389369933) (lf 3195173)) (node (lf 12148088997) (lf 47834058006599) (lf 60480052314150) (lf 3252619)) (node (lf 15906349229) (lf 5302181903) (lf 132507057660081) (lf 105565330604086)))) (node (node (node (node (lf 9798992004) (lf 117661166649416) (lf 9798992004) (lf 9798992004)) (lf 35737416622121) (lf 62127843418185) (lf 17114800375)) (node (lf 26940249612297) (lf 9076653868811560468630) (lf 119311441666201) (lf 141304358969537)) (node (lf 118757524684936) (lf 140200551833775) (lf 12913288357382577635406) (lf 3162431)) (node (lf 127005875314855) (lf 1035941177416278150) (lf 62129722466349) (lf 100065759117336))) (node (node (node (lf 2617319431) (lf 131955757547606) (lf 2617319431) (lf 2617319431)) (lf 97318524493969) (lf 132506252353737) (lf 8523833435)) (node (lf 204819) (lf 9224227824150620029082) (lf 6376087635) (lf 9482770506746634698944)) (node (lf 1318945) (lf 141300197744801) (lf 53332622835744) (lf 3195211)) (node (lf 97318121808009) (lf 181425459019852) (lf 69826572574799) (lf 1736788))) (node (node (node (lf 40133315338247) (lf 138555109113976) (lf 40133315338247) (lf 40133315338247)) (lf 3959873587) (lf 14698602707) (lf 139105067180253)) (node (lf 1237015) (lf 8389107765) (lf 68725718605909) (lf 3211535)) (node (lf 123156108083344) (lf 1459212463857246212) (lf 1941669) (lf 3309923)) (node (lf 7315267629) (lf 15906513101) (lf 1080995317645164718) (lf 131952670539816))) (node (node (lf 110511187370119) (lf 1499191) (lf 47834259308566) (lf 69826371108926)) (node (lf 118209782145171) (lf 69823350956087) (lf 123709890928845) (lf 3326245)) (node (lf 12148056197) (lf 47833655336967) (lf 1974503) (lf 3309947)) (node (lf 3288719399) (lf 14027448519) (lf 1007667) (lf 123157516910646)))) (node (node (node (node (lf 4630585349) (lf 136352864600136) (lf 4630585349) (lf 4630585349)) (lf 35737416605737) (lf 62127843385361) (lf 17114783975)) (node (lf 7674638247921714299016) (lf 8254890043) (lf 123709622493337) (lf 141304224751857)) (node (lf 12483518610) (lf 1581121) (lf 140202833862871) (lf 3350935)) (node (lf 819750800968704134) (lf 40136939708425) (lf 16175177933) (lf 117657945423896))) (node (node (node (lf 4765048839) (lf 126458870415456) (lf 4765048839) (lf 4765048839)) (lf 106114751766697) (lf 8855446076609906933904) (lf 17114833147)) (node (lf 696339) (lf 68723839311931) (lf 4501428942933745877018) (lf 3187075)) (node (lf 4362346513) (lf 869299194305052832) (lf 123709890961569) (lf 3342667)) (node (lf 385069) (lf 14631420108) (lf 13503521126143398363182) (lf 1966192))) (node (node (lf 40133315338245) (lf 12550840499) (lf 50583239802948) (lf 1153060609606910172)) (node (lf 47830433718279) (lf 139100906021045) (lf 68725987057749) (lf 3277079)) (node (lf 24741763391493) (lf 117111478853765) (lf 1892455) (lf 3309933)) (node (lf 7315365933) (lf 15906611405) (lf 62129856716849) (lf 100067638165556))) (node (node (lf 92919001325701) (lf 34638307581975) (lf 8191327264458147414166) (lf 140203773386943)) (node (lf 963870385950048390) (lf 11732417495893935570990) (lf 1008927827197329612) (lf 3309863)) (node (lf 56628003282983) (lf 12027664488512367419398) (lf 15503794345) (lf 100065222246416)) (node (lf 7449468967) (lf 16040714439) (lf 67076786634802) (lf 138550679928886)))) (node (node (node (node (lf 9463472261) (lf 123159530176596) (lf 9463472261) (lf 9463472261)) (lf 62126769446957) (lf 123709085573321) (lf 16577781943)) (node (lf 1204243) (lf 8254873627) (lf 123709622395033) (lf 141304224686273)) (node (lf 4093911067) (lf 35738221944865) (lf 1008928926708973774) (lf 3342661)) (node (lf 22542605918217) (lf 40136872591368) (lf 16980484301) (lf 136349643374616))) (node (node (node (lf 10134610055) (lf 139653010145376) (lf 10134610055) (lf 10134610055)) (lf 106114751733905) (lf 6107603027) (lf 17114816699)) (node (lf 696345) (lf 35738221977645) (lf 14967070931) (lf 3252619)) (node (lf 53328528744465) (lf 1153027620231053472) (lf 9445746397716005191840) (lf 3211615)) (node (lf 1433773) (lf 7315529805) (lf 140203907735759) (lf 98967321215016))) (node (node (lf 40133852274697) (lf 1482805) (lf 120960574963908) (lf 1153060608667254972)) (node (lf 10256632912558071889926) (lf 139100905971885) (lf 8389402717) (lf 3326235)) (node (lf 1315079681447600132) (lf 13758931077) (lf 61029808136231) (lf 3260783)) (node (lf 12685025453) (lf 6376005711) (lf 508967238280806448) (lf 126455917625396))) (node (node (lf 110512261243017) (lf 34088551759894) (lf 9076798001593970114710) (lf 9445881521099197104318)) (node (lf 2214797321) (lf 11732696719620923899950) (lf 69825498701915) (lf 3244331)) (node (lf 56628540203047) (lf 113812943986823) (lf 2040009) (lf 117657408552976)) (node (lf 16040468655) (lf 16040714383) (lf 2023603) (lf 117660629778496))))) (node (node (node (node (node (lf 1106053) (lf 138551351017536) (lf 1106053) (lf 1106053)) (lf 16040452239) (lf 62128917192783) (lf 1859763)) (node (lf 1216014783430647814) (lf 1107989974220161174) (lf 123709622509769) (lf 141304359002337)) (node (lf 87971199107208) (lf 140200686117047) (lf 69825364418639) (lf 3211569)) (node (lf 100617059377319) (lf 127007486173319) (lf 1941613) (lf 1245208))) (node (node (node (lf 882795696314450053) (lf 139652204838996) (lf 882795696314450053) (lf 882795696314450053)) (lf 91880723694654925561987088) (lf 114912724066449) (lf 8523849851)) (node (lf 12013723795) (lf 12819325083) (lf 9150593986187708924056) (lf 141303419248833)) (node (lf 761869) (lf 106115691421873) (lf 436900847076114464) (lf 3293511)) (node (lf 26391030841352) (lf 7969930299079227113608) (lf 69826572574823) (lf 1490998))) (node (node (node (lf 7305658333200028598407) (lf 136355548954736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3691421747) (lf 14430150867) (lf 68727664771132)) (node (lf 696325) (lf 8389140541) (lf 53332555817045) (lf 3178761)) (node (lf 123705863905425) (lf 46734143692805) (lf 23757373539) (lf 3162467)) (node (lf 3288703013) (lf 7315496973) (lf 131407143362735) (lf 117659019165736))) (node (node (lf 84122371432583) (lf 12148162724) (lf 52232641372183) (lf 69827176546398)) (node (lf 100615582834823) (lf 35738356244535) (lf 123709890978005) (lf 3227941)) (node (lf 99517413499013) (lf 56630151028807) (lf 16040911047) (lf 3187075)) (node (lf 15906218125) (lf 7449862223) (lf 9445818464107209818288) (lf 109963377180726)))) (node (node (node (node (lf 1089541) (lf 123158724870216) (lf 1089541) (lf 1089541)) (lf 26941189333009) (lf 62128917192781) (lf 16712130791)) (node (lf 44533509529617) (lf 1531963) (lf 136903762043033) (lf 141304358904033)) (node (lf 972865490711134344) (lf 864796144299327662) (lf 123710025195735) (lf 3211583)) (node (lf 127005875364007) (lf 1035945575865442438) (lf 1639371844329504812) (lf 105563317338136))) (node (node (node (lf 4764803079) (lf 136353804124246) (lf 4764803079) (lf 4764803079)) (lf 106114751783057) (lf 132506252353681) (lf 8523833403)) (node (lf 3556974611) (lf 1548349) (lf 8255168603) (lf 9482770504547611443392)) (node (lf 2214797329) (lf 141300197728433) (lf 53332488618016) (lf 3244363)) (node (lf 11879653541) (lf 1695949) (lf 69826572574767) (lf 1753174))) (node (node (node (lf 22541666164743) (lf 139654620758136) (lf 22541666164743) (lf 22541666164743)) (lf 3691405331) (lf 14430134419) (lf 141304224653501)) (node (lf 30238247673875) (lf 8389107757) (lf 6241869909) (lf 3244303)) (node (lf 123158188531856) (lf 117111747322053) (lf 1613989) (lf 3342691)) (node (lf 4094009381) (lf 14832738501) (lf 1144046262788145326) (lf 136350717116456))) (node (node (lf 110512261111943) (lf 34638307680295) (lf 51682885550102) (lf 141304358756543)) (node (lf 118209782145159) (lf 69823350956079) (lf 139103322218709) (lf 3211559)) (node (lf 1368103) (lf 56629748359175) (lf 2040039) (lf 3342715)) (node (lf 4228259887) (lf 14966989007) (lf 811091) (lf 126456051843126)))) (node (node (node (node (lf 303109) (lf 138551887888456) (lf 303109) (lf 303109)) (lf 26941055115281) (lf 62128917192721) (lf 17114783959)) (node (lf 7674638256168252850316) (lf 4228341811) (lf 136903762026697) (lf 141304224751841)) (node (lf 14631002258) (lf 35738356260913) (lf 140202833862863) (lf 3178821)) (node (lf 1035923583082487942) (lf 44535120453641) (lf 139104396091597) (lf 123155503644696))) (node (node (node (lf 10134560903) (lf 131956428636256) (lf 10134560903) (lf 10134560903)) (lf 97318390276241) (lf 8855446076609772716176) (lf 16980599003)) (node (lf 5704687635) (lf 4094124085) (lf 14967087323) (lf 3195139)) (node (lf 6509830161) (lf 1153027620231151792) (lf 141302345474257) (lf 3178833)) (node (lf 483373) (lf 1679437) (lf 13503584177088541343790) (lf 2031736))) (node (node (lf 40133852209157) (lf 12148170899) (lf 990910679573217476) (lf 1153060609606910140)) (node (lf 47832447000599) (lf 106115557138605) (lf 6510321749) (lf 3326231)) (node (lf 29139809902597) (lf 13490495621) (lf 61029808365639) (lf 3342701)) (node (lf 7315234829) (lf 15906480269) (lf 62129722499121) (lf 105565196386356))) (node (node (lf 110511187370117) (lf 34088551858214) (lf 9076798002144061571222) (lf 9445881521099734106334)) (node (lf 1253401) (lf 96114251527134608856891438) (lf 1135030266232520908) (lf 3326247)) (node (lf 30239321546759) (lf 12027736546106405347334) (lf 2040049) (lf 105562780467216)) (node (lf 7449600047) (lf 13893165199) (lf 2056439) (lf 139650191573046)))) (node (node (node (node (lf 11074084997) (lf 126458065109076) (lf 11074084997) (lf 11074084997)) (lf 35737416572945) (lf 132506252353743) (lf 16577650871)) (node (lf 188435) (lf 4501284810151336230938) (lf 136904298930329) (lf 141304224555201)) (node (lf 499739) (lf 35738289143856) (lf 1144037465621479630) (lf 3162439)) (node (lf 26940786663433) (lf 43985364631560) (lf 16980484269) (lf 138548666662936))) (node (node (node (lf 13355835527) (lf 131956831289446) (lf 13355835527) (lf 13355835527)) (lf 132504104607913) (lf 5704933395) (lf 1144052860663316666)) (node (lf 3556974597) (lf 4362575925) (lf 16846151899) (lf 3260675)) (node (lf 53330676293657) (lf 1153027620096835744) (lf 9445746397716005126304) (lf 3277151)) (node (lf 1532077) (lf 6241755205) (lf 140203907735727) (lf 100066832859176))) (node (node (lf 40134926016521) (lf 32988906012708) (lf 120960776315076) (lf 2089087)) (node (lf 10256777027746147745798) (lf 864795044787683500) (lf 68725718556749) (lf 3211553)) (node (lf 99517413531813) (lf 14295801989) (lf 60480052543558) (lf 3285391)) (node (lf 15906250925) (lf 7449747535) (lf 62129789599792) (lf 131953475846196))) (node (node (lf 7379454313395251101828) (lf 100617327796375) (lf 123709622509781) (lf 9445881518900173848766)) (node (lf 17593863946248) (lf 11732696719070832541742) (lf 53332690001999) (lf 3260715)) (node (lf 56628540137479) (lf 127008023060679) (lf 2039977) (lf 123154966773776)) (node (lf 12819226791) (lf 8781650092566125265038) (lf 2056419) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11a2429c36b08d1 0x3242ac37109fe 0x17f4145485780e2 0x94c14342838506) (w 0x2166313866a8517 0x115242dc43b08d5 0x70a42ec6430bd6 0x19aa181c3030612)) (q (w 0x1dc006485f8bd6 0x1a4c2a1486180da 0x185c28d847290c7 0x158c2f8827a90cb) (w 0x21a61b5846e90cf 0x6ec179817104ed 0x1af437186fd02b6 0x1435986bb0d6a))) (q (q (w 0x21b62d3866890d7 0x21be2fd86010ced 0x18dc438c5930ca9 0x21d62f6827890e7) (w 0x116243bc5f308d5 0x9e243cc6550c02 0x18d432a487b848e 0x21fe30b847690fb)) (q (w 0x11d623a85fb08f5 0x1bca23dc35508b5 0x1a0c43e46f38ebe 0x1f7c2c987e09103) (w 0x22162fb86549107 0x221e24d84a11015 0x221c40a84991045 0x1e4424b8792910f)))) (q (q (q (w 0x196224bc8870f3a 0x21f2444c6350d12 0x2024401888b8b26 0x222c3e8488d900e) (w 0x1cb2447c7cd0fa6 0x5243d848918ed6 0x225631a86589127 0x1e8444bc2d91111)) (q (w 0x14f244cc78f0f3e 0xb7432c489b8d26 0x207244ec6870c6a 0x202a44fc80f0932) (w 0x227e44f849d092a 0x2286407848d1051 0x2284245849d1019 0x228e0a487a89143))) (q (q (w 0x22963fc84990ff5 0xa76259829d0225 0x199a259c37f08f1 0x22a623488a78bd6) (w 0x195a455c34f08ad 0xbb433548ad8c6a 0x22c63438894915f 0x992459c6d101b9)) (q (w 0x1b4406f48b58bfa 0x22e611a81c2916f 0x22ee26285870cb5 0x195a45ec5930cb9) (w 0x1d0c39948bf8c06 0x23060dd83ad0e02 0x188a461c6110c45 0x95c13248c58c26))))) (q (q (q (q (w 0xf941f488a8918f 0x22a611f833687d3 0x1962464c3810019 0x1b1438148cb85b2) (w 0x111c22c47038376 0x233e30c8286919b 0xb640af8303066d 0x234e31c81c291a3)) (q (w 0x1b4a46ac2e50645 0x1b1436b46d38eca 0x235e0ed81c28daf 0x3246cc5970cb9) (w 0x61c14148db84b6 0xc2e18581c291bb 0x237e3ed81490fad 0x238640e81490ff5))) (q (q (w 0xa22471c62d0cd5 0x130a472c5fb0c12 0x13c429c48e78c6e 0x1c0638081ba91d3) (w 0xa22475c60d0c45 0x39400648db91b6 0x1ebc477c0e911db 0x23ce30f828891e3)) (q (w 0x39c47ac0e30019 0x23e61af800c91ef 0x23ee26e82cd0c8d 0xed247ec3590769) (w 0xd4c22d48ff87aa 0x240e11083229203 0x1ec087490585da 0x24261af845a920f)))) (q (q (q (w 0xc8a485c6270c8d 0xd6422b490d85da 0xbb413b490f876a 0x7fc0fc83349223) (w 0x2456160890a9227 0x245e1d688910eb5 0x5440d049198b6a 0x24762f688ae9237)) (q (w 0x19da48fc5011222 0x1d9435d49218c6a 0x249600286fd1247 0x1cac35a87170699) (w 0xb740e14927875a 0x248c397492985aa 0x22ca491c3ad000a 0x1ae600286b70d72))) (q (q (w 0x99a459c24704bd 0x1404234492b84a6 0x24be1238276925b 0x1b0a498c16904c5) (w 0x95c05546c38d8a 0x1ad438b834a8d8b 0x24d61d6872b1267 0x24de17286250cd5)) (q (w 0x190a49cc43b08d1 0xbb4497493b8c4e 0x24fe31b860a927b 0x14ba4a0c59d0769) (w 0x18f40e149438822 0x4fc1608324928b 0x252611081a6928f 0x1844a5c411073d)))))) (q (q (q (q (q (w 0x253e06b87a6929b 0x9ea4a8c0d708dd 0x14044a84953848e 0x25562c5864492a3) (w 0x3fa4abc4110a59 0x105c2964959819a 0x1af435d800492b7 0x1af615786468d77)) (q (w 0x11b202dc05b01fd 0x257e21d895d81ae 0x190a4b0c7030ec5 0x1d442c749638782) (w 0xeb439586b512cb 0x25a6129826292cf 0x6ea4b5c2570019 0x5b44b54925924a))) (q (q (w 0x25a24b5c26b04ca 0x104c297496d82d2 0x25c6208839a92df 0x9da37ec6fd0375) (w 0x1841ce49738be2 0x1cbe39783ac92eb 0x191a4bbc2d10385 0x25ee22a89798bd6)) (q (w 0x56a4bec1e104c9 0x1435986b50dc6 0x260609f87a892ff 0x260e20884170ef1) (w 0xc924c2c59f0cb5 0x17b43354987857e 0x262e26984549313 0x1ad635a86b30009)))) (q (q (q (w 0x24cc359498d81a6 0x135c29446b3800a 0x263e09985289267 0x192a4c8c4f90a51) (w 0x34c07f4993858e 0x265e34c87a8932b 0x19e24ccc70f05e9 0x35c3d7499b8c6a)) (q (w 0x267e06b87f0933b 0xed24d0c4c508b1 0x324d1c4f309d6 0x17cc13d49a58896) (w 0x26a606b89a788da 0x191a4d5c0250019 0x33413d49ad8bda 0x26c620887aa935f))) (q (q (w 0x1ed24d9c35308ad 0x14043e949b19362 0x96c30549b58f8e 0x7942d149b78896) (w 0x25864b085b49373 0x182a4ddc44708ed 0x1912154c2ab0552 0x1cf2155c58b0596)) (q (w 0x1434448c3ad1122 0x26f603e81108a1b 0x1dca4dfc21f0649 0x14924e0c52f082e) (w 0x14043dd49c38822 0x25de16b8976938b 0x99a0f0c1e105c1 0x70417049c782da))))) (q (q (q (q (w 0x16bc33349c9837a 0x1314096853e9397 0x273e1a0845e939b 0xc924e8c44708b5) (w 0x69a4e9c2c70262 0x17bc2af49d580c2 0x177a4ecc46d13af 0x8bc4bb49db8b4e)) (q (w 0x98a4eec33d0672 0x17f432b89df8a9a 0xc0a4f0c6230bee 0x278e19c833f0472) (w 0x98a461c4891185 0x77c32b860303b6 0x279e2d3866693cb 0x70a4f4c4930c45))) (q (q (w 0x70a4f5c301060a 0x1a9446149ed8b8a 0x27c6289847293df 0x27ce226850f08e5) (w 0x187c076844f08f1 0x27de076800c93eb 0x27e619f81db04d5 0x187c18385150cf5)) (q (w 0x27f62be87e693f7 0x27fe02180450511 0x2302500c25304c9 0x158a501c5b10b66) (w 0x5e42b24a058bde 0x44400f8266940f 0x282e118833c9413 0x191a506c5e90abd)))) (q (q (q (w 0x10942a14a0f89c6 0xb644f04a1189e2 0x284e313866693c3 0x150250ac41f0a81) (w 0x116a50bc41f0a26 0xd8c2b54a198a9e 0xa840f04a1b8b4a 0xcf20f0c26704ca)) (q (w 0x180c1324a1d83f2 0x11542628659143f 0xc1411d81c29443 0x288e19c833f0602) (w 0x11b2512c18f0509 0x138c4854a27940a 0xc0618081c29453 0x28ae30c83070509))) (q (q (w 0x9aa516c47f1375 0x1a4c4fd4a2f803e 0x28c62c3855293f7 0xa040cac0410329) (w 0x164c32b428183fe 0x20842d3881e9467 0x235e0fd88d6946b 0xcfc132826b04aa)) (q (w 0x28e62d38a12946f 0xe82261c1150985 0x181c1334a3b8682 0x28fe0fe8678947b) (w 0x12520c3cd0a85 0x17c1d046c38d86 0x291611889769487 0x291e1828a1d0509))))))) (q (q (q (q (q (q (w 0x25da524c1930511 0xcfc19e8a4b860a 0x293e1b5846c949b 0xc42528c36b0ac9) (w 0xc341854a538542 0x295610082848617 0x186431a830d0cf2 0xa2c0ff8288861b)) (q (w 0x10544ed4a5784a6 0x289630e8a2493b7 0x294a52cc36308d1 0x179a529c28b14ae) (w 0x164c40145958b2a 0x25f41334a578caa 0x296e28a887e92fb 0x2976004800701e9))) (q (q (w 0x297e0b782e50505 0x1a02530c5a70bb5 0x87c3c14a638b4a 0xc2c1454a658442) (w 0x94c529826494cf 0x299e30c8a6694a7 0xa2a534c2af1451 0x2942535c3070c32)) (q (w 0xc344944a6d8b4e 0x251433c430d84a6 0x29c635288c494df 0x29ce40982230ef1) (w 0x1dc253ac0410509 0x13bc22c4771882a 0x29e60fe894494ef 0x29ee16d82d30385)))) (q (q (q (w 0x29f653d81fd1335 0x195253fc02108b5 0x189c3344a818a96 0x1dcc16389be9507) (w 0xb1c3fa49bf8f72 0x19ec2df8944950b 0xb1c4214a878cfe 0x2a2e16388169513)) (q (w 0x288e5268a451445 0x291616b823b067d 0x1954526c5ff0aa5 0xb6451b8338951b) (w 0x19f42fb867e946f 0x94c12b80f48cfb 0x2a3e309828a8cff 0x2792548c48513a1))) (q (q (w 0x141c1f449e585ba 0x29f61978a7c87d3 0x12360c6c10009 0x1afc00246b78d6e) (w 0x1afe37c81ba800b 0x6ea37cc6fb0375 0x1c2412841bb8dfe 0x94638582508df7)) (q (w 0xeb237fc72b0759 0x1cc41d647098e5a 0x1cae39983ac8e17 0x11121d6c7350759) (w 0x1d2c2a344458e76 0x1cc63a785468e5b 0x151a399c7490a8d 0x1d1c2a347358e9a))))) (q (q (q (q (w 0x1cee3b786328a8f 0x18ca3a3c7690c65 0x1d9c38646338eda 0x1c7e3b3871e8e1b) (w 0x1afa3a4c7670eb1 0x1d9c37f46bf8ece 0x151e3b385468dff 0x1ada372c76b0dc9)) (q (w 0x1dac37c46b78ed6 0x1c263b587088df3 0x1d1a399c76b0e65 0x1d9437347478ed6) (w 0x1bc63b286f08dcf 0x1c8a38cc7650e31 0x1d9439647238eca 0x1ba63af86e88e5b))) (q (q (w 0x1c923a5c75f0eb9 0x1d7c00247258ebe 0x6ee3af81ba800b 0x1c6a385c75f0e15) (w 0x1d0c393471b8e86 0x1ce63a187388e4f 0x1b023a0c7430e81 0x1d0c39546c18e86)) (q (w 0x1c4e38a87128e57 0x1b72376c7150dd9 0x1c5437b46dd8e2a 0x1b2e38a86ca8def) (w 0x192a193c32714f9 0x131430287159462 0xed23a1c45f08b6 0x1d3e288874d8a2e)))) (q (q (q (w 0x9923acc1e50cb1 0x180c31e897d05c2 0x59412b82668c7b 0x1d7e18588ce8ebb) (w 0x1d963ec836b0fb9 0x248433d8205061d 0xdb435d430f8c6a 0x11ac23784430ecf)) (q (w 0x1dae11283228ed3 0x99a3b6c0e70019 0x14e23b7c25302c6 0x269422c4a7d883e) (w 0x29e60ee8a78934b 0x29ec19383090679 0x8bc11c8300864f 0x1172180c33f0672))) (q (q (w 0xc9c19c4a938682 0x2a5609f8942864f 0x10fe21f843d1245 0x11f254bc4110741) (w 0x77c4694a9989f2 0x188a0efc65d0cb2 0x2492469c6110906 0x19ea54dc17502f6)) (q (w 0x8bc0e14a9d8c6a 0x33c35d42398472 0x2a861728334953f 0xeb2551c4fd11c5) (w 0x11e2552c407081e 0x22ec2f04aa78c02 0x9d40d348bb8a5e 0x8841924aa981fe)))))) (q (q (q (q (q (w 0x2ab611c87749557 0x384557c0050da9 0x1cac3aa859081c3 0x2ace12782789563) (w 0x131c22a4ab5819e 0x2ae627e8528956f 0x185c54e44c7898e 0xbe40dc82fc9577)) (q (w 0x1e9c18387ba85f3 0x2af628c83b485fb 0x196255fc5f304f1 0x132c55c4ac18c72) (w 0x2b0e1e980849573 0x1962562c1790ac5 0xdec4324ac787aa 0x22ae27988aa86f7))) (q (q (w 0x9da564c0ad0d81 0x5dc13d4acb8bda 0x2b3e3448a9c959b 0x157a568c5870bb1) (w 0x103c2974ad38b4e 0x2a7e0698a9e95ab 0x1c4256bc06101fd 0x2b6e17d8ad98376)) (q (w 0x18ac3234add8522 0x1a02570c2bb15bf 0x3bc4fb4ae38c2e 0x7bc0f8866893ef) (w 0x7bc0f8866c95cb 0x2ba634488ac95cf 0x7bc0f68acb15c9 0x2bae35f87049597)))) (q (q (q (w 0x1bfc39b4aed8452 0x9da577c4190e6f 0xdfc2394af185e2 0x9345784af38c36) (w 0x2bd6342892095e3 0x2aea57bc4130ff1 0x8044944af98d0a 0xcdc16b8a8695f7)) (q (w 0x158a57ec691060e 0x7b413e4aff8be2 0x7bc13b4b0183de 0x2c160e4864a9607) (w 0x158a583c2b515bd 0xb641344b098066 0x2c3616c8a009617 0x9da584c0311611))) (q (q (w 0xa6c17d4b0f85ca 0x2c4e201872e9623 0x2c5639780ad0d75 0x2c5e13486030cb1) (w 0xba458cc62f0cd5 0x1a1434488029637 0x202434e884a963b 0x1a444284b1d963a)) (q (w 0x2c7658e8849100e 0xc8258fc44708b9 0x1841cf4b21855e 0x14b41ef86669647) (w 0xba41904b258a06 0x2ca60278994964f 0x2c12595c0170349 0x187c1454b05839a))))) (q (q (q (q (w 0xd8c27c8474965b 0x19a2598c0cd165f 0xf3c27b4b338c5e 0x16644564b3588b6) (w 0x1a1444a4b3785ba 0x3340b7828c912b 0xee41de885c9673 0x2cee314864690bb)) (q (w 0x1c02593c2b5164d 0x2cda59ec20d042a 0x8ec5434b3f8d0a 0x1a4430c830715fa) (w 0x2d06182833695fb 0x11e217fc71105fd 0xe0630f838101de 0x2cdc5a1c30b0cf5))) (q (q (w 0x11f25a2c6350d0a 0x2c6c4604b47888e 0x47e08f84b49693 0x9e25a5c43d08a9) (w 0xc0c543491d923a 0xc0c5374b4d8d22 0x29be348823b0462 0x2bca5a7c1790349)) (q (w 0x11d2579c481088e 0x2d4e0668b5186c6 0x69a5aac6390cad 0xb1c323417382e6) (w 0x140c27e872a96af 0x140c27e872e96b3 0x10f621e8ab696b7 0x2ade223848308b1)))) (q (q (q (w 0x14a25aec6831159 0x8c40e14b5f89ba 0x104c3bd4b618476 0x2cde59b83028ef7) (w 0x11f25b1c60304cd 0x1fd25b2c0cd06c6 0x111c23d4b6789aa 0x2da6162832488f7)) (q (w 0x173248ec2ed1239 0x2aec4908b6b840a 0x2b1e5638b5c9577 0x1cc1a88427074d) (w 0xd46227800c80e7 0x109e2cb84f310f9 0xdd25b6c6250d79 0x1c6c3aa4b6f806a))) (q (q (w 0x9da5b8c58f0696 0x9ea5b9c2eb02fa 0x1b0454f8b7582fe 0x157a5bbc7010dfa) (w 0xc925bcc3df07b6 0x61c1424b7b8436 0x2dfe28c847296fb 0x17a434085a50ac1)) (q (w 0x19125c0c6470c4a 0xfd41c64b838582 0xed22b3c567170b 0x188a5c3c4ed09ce) (w 0x25925c4c611091e 0x104c29649658d7e 0x740424b8b827a 0x24ca00ec0970132)))))))) (q (q (q (q (q (q (q (w 0xbb419040998272 0x2e3e0668282971b 0x21404d4b9182de 0x10742a0408580f6) (w 0x2e5634b86229727 0x4425cbc68b11d5 0xb5c4fc4b9980ee 0x28da4fcc6930606)) (q (w 0x18644cd4b9b8d3e 0x127c3098b94973b 0x2e86277845e973f 0xc9e1838619064d) (w 0x29ba524c61d1491 0xe325d1c6150b76 0x11dc23c85130076 0x2e5e24f8b96974b))) (q (q (w 0x432475c68d11d5 0x11da5d3c2890072 0x1a241934ba981d6 0x2eae344899a864f) (w 0x188a5d6c0710221 0x239423c4baf8d32 0xfcc1c64bb181d6 0x11e45dac4771767)) (q (w 0x19b25dbc611089e 0xc0c19c4bb98b4e 0x43a5deca451777 0x27825dfc06701d2) (w 0xdc08849e18d32 0xcc41354bc18216 0x2f0e01080250222 0x5bc502ca0510a5)))) (q (q (q (w 0x21a417280cd0506 0x2f1e1b58859178b 0x195a5e4c55108b9 0x81452a4bcb8a9a) (w 0x2f36223847894ab 0x2a3a5e7c35308bd 0x29d6129861314ea 0x176a5e8c041032d)) (q (w 0x234a5e9c5a50416 0x16b433348d38d32 0x34406a86c297ab 0x1cbc1d6876917af) (w 0xfa61f483ea97b3 0x115a1f5c5ad06ca 0x29544a24bdb888e 0x2f76185867d0cf6))) (q (q (w 0x19ea498c2d71261 0x12444d94bdf8d1a 0x2f862488bce9367 0x2f325f1c4ef0cb9) (w 0x2c141924be581de 0x10b42a04be7858a 0x2fa6099852e885b 0x9ac13282571355)) (q (w 0x19f25f6c45d17d7 0x125422c4bef8b7e 0x2fce0b2826a97e3 0x16f45fac5170cf9) (w 0x2fe630d847897ef 0x195a259c61b0965 0x2fee2cf863505b6 0x15025fec6e702b5))))) (q (q (q (q (w 0xfcc23c4bff8842 0x5240854c0188ee 0xf3c22d4c03893e 0x2cd422c4c0588b2) (w 0x301e1c18864966b 0x22ba604c21f0645 0xbb44364c0b8c4e 0x303e276845e981b)) (q (w 0x3046239804308ed 0x3042609c38508e9 0x305630884470906 0x3fa60bc04108f1) (w 0x2dac33d4c1980ba 0x306e3068b6b8cee 0x302a48fc179123d 0x5443a14c0b8a02))) (q (q (w 0x1804608474384be 0x290432e4c1d8bee 0x1a7c0a4853c9483 0x30860988320983f) (w 0x2aa611c5a71505 0x30960728257089e 0x179a5aac59316a9 0x3a46094c2783f6)) (q (w 0x30a60f385a29827 0x239a615c44b1201 0xbb418f48e78a1e 0xfbc1f8867c985b) (w 0x30c63008654985f 0x30ce1e483cd08ae 0x9e261ac2c512a9 0x304261bc24705da)))) (q (q (q (w 0x8842ef4c39889a 0x12ce22784b29877 0x11ca61ec1390641 0x30bc2f34c3f871a) (w 0x2f3e24c8bce9883 0x2332621c4d508a9 0xd4c5ed48cd890a 0x3116226847697b7)) (q (w 0x39c623c06d021d 0x2e9e0738ba69893 0xa32625c69b1179 0x1a1432a4c4d8c3e) (w 0x158a627c6350b26 0x1a0c3114c5182de 0x315624d862298a7 0x115a62bc3070505))) (q (q (w 0x1a1c43e4c5989de 0x840864c5b89de 0xe401d8bb098bb 0xec428f4bb18c3e) (w 0x26ee30f89ba98bf 0x9ea630c1651255 0xe241a84c6390ee 0x319630d847508ee)) (q (w 0x9ec173809f1249 0x98a633c27716e6 0x22e2634c16504aa 0x187414248b98456) (w 0xbc417988c098d7 0x158c0fa818098db 0xefc1cd4c6f8abe 0x31c62c4840d0c86)))))) (q (q (q (q (q (w 0x1b0a639c13f0f0d 0x25ea63ac0b70196 0x112c3624c7789aa 0x13a422688e68d8b) (w 0x107421283b491cf 0x2e761858b9c883b 0x21de06b887704f1 0x19540f282a10385)) (q (w 0x11345bf41e58cb2 0x189c47d4b7f8c2e 0x31ee165864698f3 0x56a63ec5a10aa5) (w 0x1b0437380db159a 0x192a63fc7010dfa 0x3206165825f03a6 0x36c13d803508d9))) (q (q (w 0x32161ed83769907 0x242a643ca1904cd 0xabc22e8c89898a 0x120423d4c8b84ca) (w 0x1a0427c846a88f7 0x229e453846a991b 0x2332647cbb1021d 0x18241334c9189de)) (q (w 0x111c24089009927 0x16ec30a899a992b 0x161c157865a992f 0x14bc2f08325098a) (w 0x326611284170282 0x19f264dc3c10735 0x11f264ec5a509f2 0x32863408c9f8c02)))) (q (q (q (w 0xc0a651c1490679 0x14043334ca585ae 0x13742974ca78c4e 0x31a61688c689953) (w 0x2642655c3930a49 0xc0c5054cad825a 0x282e5de8a4512ee 0x1762522c06b020d)) (q (w 0xd4c22e4bbd8b4a 0x32c606b8c62995f 0x21c2659c7130759 0x12744de4cb58d36) (w 0x41c03e84a2937b 0x134c56a44a38216 0x32e63428a32996f 0x150a65dc5bf14f5))) (q (q (w 0x17ac4964cbd87de 0x229a65fcb2507b6 0x334303846f1436 0x140430e8283050a) (w 0x330603a81109437 0x2902259c0e50965 0x2d442b14a4189e2 0x51c21785409987)) (q (w 0x111c23f8a76885f 0x331e312867a998b 0x3326087832d0505 0x2fea614c3d71851) (w 0x1a1464b4bfb8d12 0x314e3068c52992f 0x30aa5edc48117b5 0x12342594ccb8932))))) (q (q (q (q (w 0x30ce1e58c328967 0x2f925efc60d17bd 0x13ac4394be58c3e 0x18f631a863c90e7) (w 0x2b1a5dbc00b176d 0x1a244684ac78c6a 0x2d1630c8b4491a3 0x282a55dc6171575)) (q (w 0x1a4459b4a0b8d22 0x333610e8b68966f 0x2f721f5c50707d5 0xebc21a4bdd8c32) (w 0x1a0c5634435886e 0x217626f885c886f 0xfaa563c50110a5 0x2e456443eb880a))) (q (q (w 0x2c5c3008bc89593 0x248258bc6590cba 0x35c42d4bc98d0e 0x334639c8754999f) (w 0x321a1e8c3d10cb9 0x126c31185fb0bfa 0x110c068846c990f 0x9da66ac36b19a7)) (q (w 0x158266bc2910526 0x7c40f7897392e6 0x336e1b5855e99b3 0x11a41cd84391525) (w 0x18d430c860a9527 0x166416e865c99bb 0x1454245842e99bf 0x338e016818099c3)))) (q (q (q (w 0x3396384873d0a15 0x339e30b844d08f9 0x1acc1d684cd08a9 0x93c13d4ce98d86) (w 0x258c22a4ceb81b2 0x7d42dc4ced89be 0x24e41ee839e99df 0x71c0ae493986ca)) (q (w 0x33ce371815c99e3 0x44267ac0e50215 0x6ca67bc4950292 0x15ec6144cf98402) (w 0xb641af8553004e 0x1d40b1826b147a 0x33ee4e287ae9853 0x3267ec1650365))) (q (q (w 0x34060358cff8eba 0x340467e818919fd 0xb4445c89771852 0x4dc3b94c2997e6) (w 0x18544f6856a99fb 0x105c209881293db 0x32f665e853c99ff 0x340630b851508f9)) (q (w 0x340e0f681f50bbd 0x2ac25eac5eb17a9 0x34162ec85df039a 0x2dea222c4ad0889) (w 0xc406f413b8276 0x11d25bdc27904ee 0x11d2683c041008a 0x199a684c0370076))))))) (q (q (q (q (q (q (w 0x19a2685c62d0a0a 0x1ca41bb4d0d90ea 0x141428388c09a1f 0x10ac21083b49a23) (w 0x14b41dd85289a27 0x345e25b851c9a2b 0x20be3ce8485105d 0x20bc241849b0f29)) (q (w 0x206c2478792905f 0x1b0437a81829a33 0x347625b851e9a37 0x20be310882f1a31) (w 0x204268cc4111019 0x1ad43634d1f8afa 0x1bf437881809a43 0x34962448b949a47))) (q (q (w 0x2cf2693c4110bbd 0x34a6190832505ce 0x34ae20183650735 0x24d2696c13916bd) (w 0x17c42b04d2f8822 0x34ce0bc8d3184f6 0x11da69acbfb0605 0x34de227861f01da)) (q (w 0x13d21e8c3cf07a1 0x34e632b865d0c6e 0x28c265dccbb1755 0x180c32a4a318c0e) (w 0x1e6c3b887909a77 0x52424585428ee3 0x26ee07589ba9a7b 0x25fe12f801712fd)))) (q (q (q (w 0x16b433383dd0bb1 0x6ee0dd82fe9a7f 0xbfe27f84fb0e5d 0x1a026a0c1f10b69) (w 0x79c0414d438616 0x2d41a189229a8b 0xd9421d8455018e 0x126422f4d4786da)) (q (w 0x35c13c435586aa 0x33ec42c4d49848e 0x3536304845a9a97 0x353e397872306ed) (w 0xa226a8c72d0e5d 0x156413b4d5381d6 0x35560bc892e8ab3 0x14ba6abc4d70a5d))) (q (q (w 0x2d442b24d59826e 0x356e2c588c096a3 0xa1a6aec179034d 0x9f25e8c28517a2) (w 0x1dc67b4d5f8cca 0x358e1b5839a9ac3 0x343a6b2c6150cf1 0x17cc4ae4d0f8d86)) (q (w 0x110c2fa4d6784f6 0x35ae39685f49ad3 0x2eaa6b6c0d908d5 0x3940864d6f8c2a) (w 0x35ce075810e9ae3 0x247628080d71239 0x25724c4c98904ed 0x11da6bac0d7157e))))) (q (q (q (q (w 0x119c13e48e591ca 0x35e642f88529aef 0x24426bdc13f0645 0x1ca26bec17915fe) (w 0x22da6bfc3750d86 0xdac50248b78d6e 0x34866908064940b 0x289e1b980db144d)) (q (w 0x190a6c0c6e70df9 0x9da6c1c629099a 0x98a57fc17915fe 0x13e44c44d858bfa) (w 0x36260bc827c9b0f 0x2e3a6c5c0610351 0x35dc4c44b8f85ca 0x35de0bc82ed1afa))) (q (q (w 0xe3260bc045182d 0x189c3224d8d808a 0x364628089569b1f 0x29b26c9c2ed1845) (w 0x19c0874d9582f2 0x36660578b769b2f 0x2f1a6cdc1510aa5 0x92412f4bc78a02)) (q (w 0x367612682768493 0xd326cfcaf115d9 0x2d2a6d0c6c30e3a 0x1cdc20d4da3899a) (w 0xe841df852e8837 0xba459947378816 0x369e03083a09b4b 0x1aea6d4c1f3034d)))) (q (q (q (w 0xc7a6d5c6fd02ee 0x36be1728dad8442 0x36c631484ab0c85 0x19126d9c0f910b5) (w 0x1bf26dac62b0572 0x7244604db78b5e 0x36ee0e685d89b73 0x13744c74dbd8bbe)) (q (w 0x3706269852e9b7f 0x35c017802d1acd 0x190c1dd85d89acf 0xba43804dc38b12) (w 0x28344364dc585de 0x372621d8cec9b8f 0x15826e5c21f130d 0x169c4f38dcd8bd2))) (q (q (w 0x37460bc8a049b9f 0x1bf26e9c0db0d75 0x5fc5134dd597fa 0x7cc0fb85609baf) (w 0x24bc0cd825e9bb3 0x2abc5bd4ddb863e 0xbc01a81a6955f 0xf742ef4b7b86ee)) (q (w 0xb0c6e24ddd87ce 0x6c0d44ddf864a 0xc8c091831e9bc3 0x37961f0846c9bc7) (w 0x2d2a6f3c6871539 0x1c741d6834b0956 0xa5c149831e9697 0xf8c509425184a2)))))) (q (q (q (q (q (w 0x37ae28384691bd3 0x2cca642cc8508d1 0x1bf46e285071a82 0x37be2668b3a9bdb) (w 0x2c526f8c73f0a15 0x7b40c24df38956 0x6926fac1a50352 0x6d40c24df7806a)) (q (w 0x33c40ae81a71bf3 0xee42974df59bea 0x18bc2ae86689bf7 0x33c459e831b034a) (w 0x198c18f4dfd8dd6 0x156c0ae85f5039e 0x37f40d381a904a2 0xf843608d0f0dd6))) (q (q (w 0x155c14985f484a3 0x37143178b330642 0x19a26fec215167a 0x18cc2fa4dff85da) (w 0x1bbc3758df48c67 0x343a700c6b70d82 0x9f40bb83ad0686 0xf8428282ed1aee)) (q (w 0x1a02701c43b08da 0x33c40d24e05977a 0x343c37581791aba 0x33c40d34e078d82) (w 0x2ef433e4e09834a 0x382e1a183ac977b 0x383600a83950d65 0x383e686855d04f9)))) (q (q (q (w 0x1e926efcddf0645 0x37241d64e118186 0x384e28285070c4e 0x14ba70ac3b90d65) (w 0x164c2194e17827e 0x14441da44339482 0x1b8c37b8df49483 0x68270cc5470e62)) (q (w 0xd944914e1b82ba 0x1a7c19f4347868e 0x5243dc8e1d85b2 0xcfc652833c9c3f) (w 0x378600a8de09c43 0x2b461ed83e315a1 0x2ee2711c307050d 0xce252fcdcf14be))) (q (q (w 0xa1a49bc659126e 0x13844914e2593d6 0x2caa713c0c7099e 0x31c35c4b2b8022) (w 0x4400b81a89c53 0xcc04f8e289c57 0x38a642d843b08d2 0x1b0409481251a51)) (q (w 0x51c3b94e2d818e 0xcc04f8e2c9c5f 0x38a442d843b08d2 0x27b2716c0bd0f52) (w 0x21643dc49ed8a92 0x20dc5688e269c63 0x180c34f869d0cb6 0x131416c82651442))))) (q (q (q (q (w 0x288621d846908a6 0x42c1b2849d102d 0x20ec3cf81491c4e 0x11a401984e31442) (w 0x216c71680cd013e 0x1ae2510c0bd0876 0x378a568c4690066 0x1ea458d82ed167a)) (q (w 0x6404f86c115a2 0x11a40198a2108aa 0x38ce05e885b0876 0xb3c71ac1f70df9) (w 0x28a4509885915c2 0x216c21d8ad09453 0x1fb40a48b9a95a3 0x1bf271bcb0d0f1a))) (q (q (w 0x2f43c3420f841e 0x38ee0a48e1c9c73 0x52441a4e3d8f62 0x1240bc856b020e) (w 0x6a40d081fd03f2 0x2d840ed82390486 0x181c12a8e3d0416 0x9ac13281510bfa)) (q (w 0x2f416c8e371c72 0x11a41b1885b019a 0x1e7a0edce330876 0x2c1471a41f99452) (w 0x38d6509885915c2 0x238a514ca291075 0xd0c704834704ea 0x11a401986c10dd6)))) (q (q (q (w 0x205a471c85b0876 0x1aec22a88e31c6a 0x216c21d84690066 0x69c13a88589c6b) (w 0x1244718e35102e 0x5240858107093a 0x10ec22a885b019a 0x76c0fc8ad11452)) (q (w 0x6401986bb1c66 0x216c04f845508d2 0x288412e80bd0876 0x18b41d641db8f4a) (w 0x7e6336866b07c6 0x76a510c1cd0351 0x6470041db8192 0x11a41ca88e29453))) (q (q (w 0x24c69048e38876 0x21aa568c1a90127 0x3852700c24702a6 0x135c22a852511c6) (w 0x27c21d84690066 0x3502471ce2910b6 0x1c0c39582190ec2 0x19ac0fc83e30c5e)) (q (w 0x9d40bc84d30cda 0x69422a843d15ce 0x4400c80171c56 0x216c05e8e2911c6) (w 0x3240ed843b08d2 0x7e630c8e2283b7 0x134e1b2836b1aa1 0xd94269872b0c65))))))))) (q (q (q (q (q (q (q (q (w 0x238e39a85f48c67 0x1bf270ac6190519 0x1642711c2190422 0x13343974e33878a) (w 0x85c1074e3589be 0x7b469081a4841f 0x85e35d86fd041e 0x1fe2124c2b90491)) (q (w 0x28a271fc8030af2 0x992514c36b072a 0x69a720c253061a 0x389c22a40938126) (w 0x391615983209c87 0x38a2723c09f0d71 0x5e46334e29817a 0x392e32985529c93))) (q (q (w 0x192a705ce0b08a9 0x33a422a8e4d8782 0x1ed271ac6bb1c6a 0x1eca445c7b91116) (w 0x393e5198e4b0a92 0x390a725c5491c95 0x1e1a721c1a9072a 0xee4049812d020e)) (q (w 0x5e402484550d66 0x343c70380871c4e 0x1b3c21d8469019a 0x216c06d80d90d76) (w 0x394e14d85f49ca3 0x38f441d4e5584ee 0x38f63cb87ff0fb6 0x17d40a1829d0255)))) (q (q (q (w 0x24413a8273063e 0x11541ca83931c12 0x7440da80871c4e 0x1b3c721815d039e) (w 0x1bac35d86e10db2 0x18c41a346cf8d82 0x382413985f5167a 0x38b422a83950686)) (q (w 0x1cd436786eb062a 0x3241b286c106d6 0x216c06c80db08d2 0x390e21d80bd1c52) (w 0x72c72bc1430255 0x18c437e820f0392 0x5c413985f5053a 0xe541a183471c12))) (q (q (w 0x1b3c7218e2708aa 0x3241b2836b0e6a 0x1b8436c843b08d2 0x36436086eb0d76) (w 0x38a442d80db017a 0x5e40da8e1a8397 0xea41e18d0f1ca2 0x1bac21d84690d66)) (q (w 0x216c06d80d90d82 0x17d40db873a8d9f 0x2b4439a827302ba 0xf6c1f283710126) (w 0x49c26781251c4e 0x10ec23486cf08aa 0x36436086eb0d86 0x1aca049c85b01b6))))) (q (q (q (q (w 0x38b470384550752 0x36418a821f1a42 0x3240e5809301b6 0x38a442d843b08d2) (w 0x4aa093c0bd03b6 0x93466b82770532 0x5e4690808d041e 0xea41e18d0f1c0e)) (q (w 0x23635d84530d66 0x1ea43c38e1f0f49 0x24c10581271c7a 0x76c06480bd0396) (w 0x18a408f40939c52 0x47e271843b1bde 0x38d40bc82cf1c35 0x1acc04683a916f6))) (q (q (w 0x138c22a811f1a8e 0x10ec23480c90126 0x1b0437586c30e52 0x216c06d80bd01b2) (w 0x17b4321408d9c52 0x236063808c8127 0x1f8c3f08c4f0fbd 0x49e26b808c823f)) (q (w 0x72e01980191c8d 0x2c7408f88cb1119 0x149c09b8d20823f 0x1acc1d483b91c0e) (w 0x6401981cb1956 0x216c04f845508d2 0x32404680bd0876 0xc2c54e408d824e)))) (q (q (q (w 0x19543f8859f0c32 0x20da093c63510e2 0x1ed20e5c6870d0a 0xe7c1a541db8d0a) (w 0xd0c1b683468533 0xf9624e842c868f 0x692216c02f1bed 0x10b423680310056)) (q (w 0x1a6c34e87fe885b 0x18641838ace899f 0x1a2434f883c8a4f 0x1a1c3ff46cf8f52) (w 0x1a243d446d98d12 0x11b2446ccfb0dc3 0x5e46874cab81b2 0x35926a3c46704f6))) (q (q (w 0x2cf40b94d658b76 0x24d439588c100a6 0x1d4410686be82e7 0xac018858f034e) (w 0xf741f3846d1876 0x19ea0b9c17307c2 0x5ca6fbc619060e 0x2c1c6f7864b0782)) (q (w 0x37423641738876 0x141d686d507c2 0x2dc065843b18ea 0xdb4029839c81bb) (w 0x293c1ca8df48dab 0x13fc3d84c7588da 0x87c09a8dde9beb 0x19842d388e29bbf)))))) (q (q (q (q (q (w 0x238e0e981a88cc3 0x38241a5871b0dd5 0x11b40158031073e 0x381e00083e107ba) (w 0x14c704803108d9 0x1cac49a86eb06da 0x378a70dc0011c0e 0x23dc5334e1f85ca)) (q (w 0x94c714c9c712fa 0x1f843cf87f510a2 0x1bac37a8c749c5b 0x2d143da4c75813e) (w 0x1ae4514846c9c6b 0x1e9a514c0190876 0x1eec71687a51c6a 0x186470f867a9c6b))) (q (q (w 0x1aca70fc6870c6a 0x387c3d34e3d9452 0x38d411087bb0f62 0x37da70fce2d09f2) (w 0x1f8c3ea87d70c6a 0x1f9472088089c6b 0x387c3678e351c6e 0x28a270fc4f91c5a)) (q (w 0xd0c70d872b18ea 0x24d463ac43b0032 0x37f40d44e2d8032 0x11b4032837704a2) (w 0x1ae436387211bbe 0x10b435a86b70d82 0x141c13380b502a2 0x6463a843b04a6)))) (q (q (q (w 0x1963d385050a0e 0x10b4128c0b51c4d 0x94c21d826702a2 0x1943d3843b08aa) (w 0x1963d28e1f0a0e 0x1943d28e370f51 0x32404680bd0f72 0x31d609c852e80cb)) (q (w 0x13ec27f8e2d0772 0x135c22a4ddf88a6 0x377e21d8ddf1bfb 0x377c3d38b0d0f51) (w 0x1a2471a4ddf8f4a 0x1ee270fc7e30fae 0x23405e80651bbe 0x198c2fa40658192))) (q (q (w 0x18542e28bc89bbf 0x21c441f8e359252 0x20da71bc6350cb2 0x18d40e58e3710e2) (w 0x39062b6884a9c6f 0x3772721ce37108a 0xf9c5038e430442 0x396627c83e11ca3)) (q (w 0x2002559c0d91565 0x38d644b88b11c6a 0x377e1278ddf1565 0x69252bc8cb14ad) (w 0x33ac361801b002a 0x20dc71d88029cb7 0x295e52b84cf0f36 0x1f7a72ec2211bc5))))) (q (q (q (q (w 0x343a72fc7dd0ada 0xe82730c019068e 0x52451b4e638022 0x1b3c3d0883d1012) (w 0x5244fc83389ccb 0x9942fe8ace9ccf 0x1ffc5fd82d90606 0x39a616c8e66959f)) (q (w 0x5dc735c02f1c11 0x5dc735846c9cdb 0x39ae37286b701b6 0x1782737c0c90f49) (w 0x293c71b8e718442 0x5e41bb4e738726 0x39b472d871f1ceb 0x2d2c1a586ed0e2e))) (q (q (w 0x161c739471f8756 0x20fa5a5c6350caa 0x54472782691c96 0x9bc59e8e5d0352) (w 0x17d47048245049a 0x1ad436087310dc6 0x18d400c83410d86 0x1a1c5a580b50d0e)) (q (w 0xe5421d8a4f06da 0x6a42c38d9a9697 0x152472082210bc2 0x2d2c3d84d9b908a) (w 0xe4c52783951b36 0x13e421d84670e3e 0x2d2e25780190682 0x38dc2fa82711cb9)))) (q (q (q (w 0x2c3c33e42718e62 0x281c2b185a50be2 0x17e41874d9b82f2 0x9a416a86530aa6) (w 0x9cc59e81a102a2 0x9c42fa8245049a 0x9b43438d9b0e62 0x1b043618341062a)) (q (w 0x68271bc019013e 0x88472485e103a6 0x38240e585f10732 0x640bc8d9b0ac6) (w 0x2cf448d85528397 0x152412682730b3a 0x9c441a85f509ea 0x114471b81cb0e62))) (q (q (w 0x1b0c1a0808d09f2 0x1ad437180c90d82 0x10ec23680db013e 0x36c35987bb0032) (w 0x12bc5a5846d013e 0x23421d83ab0952 0xdda0e5c0190192 0x5e467282718686)) (q (w 0xc06c8ceb08da 0x1cf439f8e6b0e4a 0x23421d81cb0a16 0xed20e5c0190192) (w 0x1ec448dc4f109d2 0x1940e583d91cb2 0x33920e5ce6f011a 0x2d2e25583e109c2))))))) (q (q (q (q (q (q (w 0x142c39e80c71cd5 0x2d2c236809f0956 0x2d2c728843b08aa 0x10ec0e58455098a) (w 0x234064806509f2 0x5dc36141cb9cde 0xbb45598e0304fa 0x83410a8dec9697)) (q (w 0x397435d86c11bc6 0x39ac3ad8b4b01b6 0xbb4559843b0032 0x4941904b4b9aee) (w 0x2d2c22a81298252 0x1ee26f6c43b05da 0x3240328ded0396 0x170c1da41cb811a))) (q (q (w 0x20026f6c6151792 0x37b66f687991cd2 0x390c7328acf09e2 0x1772567c6cf1cbe) (w 0x1bf45678e2311c6 0x3824126817119de 0x1ad439886e30bea 0xe4c1ca86c30d76)) (q (w 0x12a4257871f06da 0x39ac39e875b0a16 0x1f8a1c9c4f90876 0x2d41c945dd9cca) (w 0x1c7c6f843938032 0xdcc5278ceb000a 0x10ec233839302f2 0x37b43d243938032)))) (q (q (q (w 0x47e31a811f09e2 0x5740e881cf0255 0x50c08f8e230342 0x9cc704805f0f62) (w 0x12c435985f5049a 0x142c1d584a9095e 0x1b7c39e87310dc6 0x39ac36186bb0d6a)) (q (w 0x11b46cd809f01b6 0x114c27c843b0726 0x47e2ee86cf0032 0x1ec43d2891b1c69) (w 0x47c1ec83e11b36 0x47e27c86cf0bba 0x2c0410781c715d9 0x39b45bd824d0dce))) (q (q (w 0x39841a38c83085a 0x6421d8e6b0e42 0x1c9c138872a83a3 0x7440018ddf0e6a) (w 0x119c28385050876 0x9343738e2284e3 0x1c846418e6d16f6 0x39ac73083470727)) (q (w 0x176a1a3c0190876 0x1bf4711872b0b1a 0x199417887350e5a 0x33ac5598ddf02e2) (w 0x141421d8271068e 0x1e92138c11f0a0e 0x17743d484a9912e 0x23408f8455098a))))) (q (q (q (q (w 0x72c21d8065017a 0x47e0cc80c90c82 0x11b406d809f1c4d 0x1154046811f0a0e) (w 0x10ec0cc864100ca 0x1cd612685f48963 0x1c9c38087330c5e 0xddc58082190e42)) (q (w 0x343a471c0011c56 0xe4e4718e6b0726 0x3432471c6d504a1 0x18942da85f504de) (w 0x1c9c52b87330ec2 0x6941058b010e42 0x4400b8e2b06ee 0x71c37e4a578002))) (q (q (w 0x2dec12686e71602 0x1c84641842d1cda 0xe4c52b8e6b1a1e 0x131408f850711c6) (w 0x12c4233843b08aa 0x32432080650396 0x2d40cc80bd011a 0x127447187d88727)) (q (w 0x1f6c3c587d7183e 0x10ec22a84c50726 0x72c05e80c909f2 0x23408f85070c82) (w 0x93471143938332 0x12c62ec85e10cc2 0x34840cf8af1041d 0x72472b419f8d76)))) (q (q (q (w 0x18bc14e8217041e 0x67c70482730bea 0x1436d86bb19e2 0x76210bc6b50dc6) (w 0x21c3808ad10246 0x198c13b8171033a 0x76636085f50c5e 0x6840a88b0b1c7d)) (q (w 0x50a373c24504e6 0x73c043812b0122 0x6a40d3886b02e2 0x17d40ec862f053a) (w 0xf0c25882170dce 0xeb41dc83430782 0x1b0435d86c308a6 0x6404f80050db6))) (q (q (w 0xee41e084b0810f 0x1cc40438e5f075a 0x1aec36086cd0dbe 0x27c06d8e6b0d86) (w 0xe4c00c827108da 0x2f406480650876 0x141c28286410396 0x21e0cc808d023e)) (q (w 0x351c13b8665140d 0x38fc16c8269048a 0x67c25881a102a2 0xeb41dc83430782) (w 0x141c28281cb0876 0x1b0435d8e5b023e 0x289c35a86e31c12 0x64043817919d6)))))) (q (q (q (q (q (w 0x19405e808d0192 0x1f7a048c1990c82 0xf043ec84b107ca 0x1a7c1d683b90686) (w 0x1f6c3c587d711be 0x396c35d86c10122 0x32427c843b0032 0x141c28281cb017a)) (q (w 0x289c675808d023e 0x1904032808702f2 0x94422a40918332 0x21c0bc8a270122) (w 0x23421d811f0a0e 0x21e0cc864100ca 0x17d2048c24d1ca9 0x24439d820f0dce))) (q (q (w 0x1b0c3208e091a42 0x47e35a86e30d76 0x4dc69082290351 0x6dc14a815d0256) (w 0x9cc2fa873b053a 0x1b0c320811f02e2 0x1ad437180050db6 0x17840f885b8800b)) (q (w 0xf041e180050bb2 0xeb423683b90686 0x13fc3618e610e62 0x23404384fb0a02) (w 0x39ac3ad870708a6 0x32432080650032 0x1621d8199017a 0x36c236834703a1)))) (q (q (q (w 0x194064843b000a 0x21c27d84ff0c82 0x17d2002c199011a 0x1ccc389811f9622) (w 0x18ca0a1c7210e52 0xddc1a184d31ca6 0x2acc23681710286 0xc06c80a119d6)) (q (w 0x32421d87a5000a 0x140427f864100ca 0x664046808709f6 0x17c40fb8276800b) (w 0x5e450385630b6e 0xd0c6ac8d208287 0x13ec27f83ad0772 0x396c229808d010e))) (q (q (w 0x289c35a86e31c12 0x5e406480bd19d6 0x66432080650032 0x21c21d8dfd000a) (w 0x4e46fd83ac800b 0x2dea0cfc0190d86 0xee41a1852f0636 0x5dc70d846d04fa)) (q (w 0x39ac390819f01b6 0x190403280c90876 0x66404684fb09fe 0x642298087000a) (w 0x1ccc3a385f483a3 0xddc1a1863283b3 0x11b417381d90e42 0xc06c80a11566))))) (q (q (q (q (w 0x1904032843b03a2 0x21c27d850109fe 0x7460028199011a 0x37f20ecc26f0be9) (w 0x746043843b03a2 0x38241dc83990d65 0x4e437184550a5e 0x289c59586b509ae)) (q (w 0x140e8817919d6 0x10ec3208065010e 0x2aca002c1990192 0x1b0c0b880a1023e) (w 0x21e38980191cb6 0xeb417f872d1c36 0x47e27d850109fe 0x74632581230a5d))) (q (q (w 0x141dc83c10f72 0x23421d811f08a6 0x74208fc1990192 0x38b40e8c3b90782) (w 0x32405e811f00ca 0x66404684fb09fe 0x74c0ae411f88a6 0x47c62187b8841f)) (q (w 0x1bea08fc0050876 0x1ba42a385f50526 0x36c46f7820f0dc6 0x19405e8e2d095e) (w 0x381c21680030032 0x10ec0cc808d0192 0x17d41ca8e188007 0x28a404f80a108da)))) (q (q (q (w 0x6406480bd0876 0x1c5c2a385f4842f 0x85c674834b0142 0x23421d8e2d095e) (w 0x66403280bd0192 0x3792050c0030032 0x23400180a11c8e 0x10ec0cc80bd0032)) (q (w 0x2860158e088007 0x33c45bd846d0062 0xddc2364217885a 0x1b9439282171c8e) (w 0x24ec285873d0e7e 0xea41d583430782 0x23405e843b0006 0x114c0cc80650192))) (q (q (w 0x1782001c11f0032 0x9c62ec85b90422 0xc14ac4e308a9 0xe0cc843b00ca) (w 0x386c236836d0e3d 0x324046843b01b6 0x7542c740658332 0x41a14ec6431bde)) (q (w 0x83c0d043479126 0xe6414e8e2304e2 0x12bc06482731c12 0xa761268199011a) (w 0xb3c32481d31441 0x383470481710e02 0x17d4126829d08da 0x1cc41d686e3095e)))))))) (q (q (q (q (q (q (q (w 0x1b0435987571c26 0x19436186bb0d6a 0x324735875b011a 0x1e1a032c43b0332) (w 0x24e402487a9068e 0x381c23686b3019a 0x10ec05a806507c2 0x66404680bd0192)) (q (w 0x642298003023e 0x21a032c0050f72 0x1b943998725042e 0x142c39e873f0e8a) (w 0x24ec3dc40878032 0xeac1a183c1010e 0x23421d80650752 0x47c00281990192))) (q (q (w 0x25da001c4530006 0x524733833d03fa 0x138c3dc40658d26 0x10ec0018455000a) (w 0x21e31587348007 0x190c32382cf0b1d 0x1d44584894b0bd2 0x1b0c527836b00a6)) (q (w 0x7441d689350dfe 0x23427d84ff016a 0x310c00c84d50332 0x82c0d0411f8876) (w 0x746135833502a2 0x143dc811f0005 0x7441578dee823f 0x38f210bc89305fa)))) (q (q (q (w 0x234672821702f6 0x2d40cc80bd0192 0x10ec2718455018e 0x5ec050846c842f) (w 0x28637286b706e6 0x1e843c68afd0f35 0x142c1d584f9042e 0x31c050873d011a)) (q (w 0x66406480bd016a 0x224c3c342178876 0xabc54d81d0853b 0x36c46f78ae10b16) (w 0x138c046850b042e 0x2d406380a10e7a 0xa7417e843b0192 0x11b2050c199017a))) (q (q (w 0xea41f08e071c8e 0xc05087a883a3 0x138c22a81d1023e 0x2f404680c9018e) (w 0x3243d2843b0332 0xc1c5238bd08143 0x38b20e8c2530c32 0x141428386271b92)) (q (w 0x10ec27184550142 0x664064808d017a 0x27e4032867c8143 0x85e3538a2280cb) (w 0x2b8413b85ab05f5 0x158c1f385f10286 0x142a0a1c179140e 0x50c1f0836b0e3e))))) (q (q (q (q (w 0x1d6c39e870f023e 0x2343618e131cd6 0x32459584e308aa 0x5e46758a270332) (w 0x1ee421d80a10006 0x82c19a4003800a 0x67c5f38172800b 0x13fc05a8139058e)) (q (w 0xc26a808d09f6 0x10ec62180190332 0xf0470d8e3c8143 0xb1c22a8def0c96) (w 0x10ec05a80c709c6 0x66405e80c9011a 0x9d40d0411f8006 0x1b8c59e820f1bc6))) (q (q (w 0xf8435a86c108da 0x1cf42f6850b1906 0x39ac6f786470c96 0x31c2718ae1058e) (w 0x324046843b016a 0x47c05080030332 0x47c5a582948143 0x324046843b0142)) (q (w 0x1c02050c0030332 0x386c0cf411f85d6 0x14bc22a83b9016a 0x32421d813909ae) (w 0x72c04684fb09fe 0xe00181990142 0x350a046cafd0f19 0x18645a140a194aa)))) (q (q (q (w 0x1a1c44e8bdc8287 0x16fc4bb417384a6 0x72e1238c82833f 0x2eea0cfc19f066d) (w 0x3884115823512ee 0x14bc65b8d2e852b 0x99c518864a868f 0xe4e5f98165055e)) (q (w 0xe4a1cac0bd0f2d 0x2d321d4c4550682 0x2fcc13382d70bfa 0x38443c343ab82ca) (w 0xcfc11a83028787 0xc3d143e58672 0x180c2c38e04885b 0x99c2a9832b0bfa))) (q (q (w 0xa540b28bf3147a 0x641a3812d0a46 0x13fc27d84550682 0x192229c4f90876) (w 0x20ea032c6930292 0x19421d84530752 0xeac3da406589f2 0x25fa032c4f900ca)) (q (w 0x19473743a99902 0x1ea43dd8e39085a 0x18641858a8680cb 0x234412a88b88757) (w 0x114e16c826b04ca 0xcf2257cb371151 0xb6c16983031172 0x12ba1f2c68907ca)))))) (q (q (q (q (q (w 0x39ba257c2d90d12 0x12c6032842d08a6 0x134e07b80c90bb9 0x38742a3cc691171) (w 0x12c44e284d28c67 0x1963d480651c72 0x12c62fe8255061d 0xc8c35d80db1601)) (q (w 0x1c02269c2eb1566 0x91c1d4464997ce 0x72e16081cb016e 0x134c1d4cb070c91) (w 0x15ec3e887bf09a7 0x2c2463746498032 0x97c6408bfc8d67 0x191c1e085ed05fe))) (q (q (w 0xc82366c2c10c96 0xea61d4832503de 0x21d236dc2c10c95 0x1b7e6e4864b0632) (w 0x3fc361802f08d9 0x10ec09f80b117ae 0x385c1c9879e8dcb 0x1e1a373c3410772)) (q (w 0x13fc37383ad0dca 0x10ec22a801909f6 0x2122372c42d00ca 0xc2698649068e) (w 0x4e421d84550032 0x13fc17f872b0f4e 0x1fd21a3c06509f6 0xf0436f43938726)))) (q (q (q (w 0x205a269c43b08aa 0xe4c26986498b02 0x14bc09684a3019a 0x11441a383b90686) (w 0xd04290862108c2 0x10b421d806508aa 0xd1e2168c610dca 0x1ee2269c5ed04bd)) (q (w 0xc1a387a50d9a 0x19421d84550032 0xc1c987be868f 0xe4e21d84550682) (w 0x24e44de80790ef1 0x4b403184a3020e 0x1b1c1d48135085a 0x36c16386b50d82))) (q (q (w 0xf8423680cd013e 0xc310846108a2 0x3dc21d84550032 0x33941638dee8753) (w 0xd1c03283930752 0x264a1c9ce390f72 0xea621d84550782 0x10ec22a83430c92)) (q (w 0x19241d487d08c93 0xe4e03280030726 0xf9c2af85730fdd 0x37bc2f48ce507c2) (w 0x1efc3ea82c10c8e 0x1941c983470006 0x1e9421d81ca8c93 0x1941c980030c92))))) (q (q (q (q (w 0xc7a0e5c0650752 0xea612f897f038e 0x192615882bd0e01 0xe4c0e580c90fc1) (w 0xc71487d28397 0x72c63081cb04a6 0x134c32343939c72 0xe4e1c987a48d8f)) (q (w 0x1bac015871b0531 0xf841ee815b08da 0x17b46728c8104be 0xf043238def01ba) (w 0x3dc1c986db0582 0x10ec22a80191c72 0x9b41a380650006 0x11b206ec7b90396))) (q (q (w 0x12c413341cb86da 0x193c2a9429982ca 0x5945f98299147a 0x13e421687bb062a) (w 0x19421d84550682 0x1864050406581ba 0x25f44948cfb0c6a 0x94c27c846104ca)) (q (w 0x1a1c4be8bdc8143 0x94c00187d30f92 0x13e403280a118c2 0x72a032c7a501ba) (w 0x32403240a181b6 0x3760b2896880cb 0x1e1a0e5c4d700c9 0x138467283e112be)))) (q (q (q (w 0x72c03284ab0f4e 0x20ec4de88168533 0x128c3e443478fa2 0x12449c87aa8727) (w 0x222a327c9bd020e 0x1ecc2b282750ed6 0xb54187861508da 0x1ee43d486871162)) (q (w 0x10ec09681491c5e 0x33432787a28d9b 0xc21d83e108da 0xf841f387b10d9a) (w 0x1e9c27184e119ca 0x19425584c509f2 0xc8214cc2990396 0x72c3d844e1856a))) (q (q (w 0x193e27180648397 0x1ee2366c30b16f9 0x1274086417382e6 0x193c0b946df80fa) (w 0x131427c82990396 0xf0a032c7a500ca 0x149c3d4417384ba 0x1eec06480648397)) (q (w 0xa66066885a80cb 0x640198db30d71 0x27c22a84690a52 0x19426b843b10b6) (w 0x149c66787868a4f 0xfd433b452780ca 0x14a409684a28c9f 0x1484310846108a2))))))) (q (q (q (q (q (q (w 0x266c1fc851c8d73 0x33435c46e5953a 0x10b435cc4d710b6 0x1ed2293c0650a4e) (w 0x2f43c646e7989e 0x1bee49486588dd3 0x1c1e1b585730f65 0x11a43d186df0f56)) (q (w 0x10ec3d8885b019a 0x1942938e390006 0x149e1b2825080cb 0x250236fc3c10695) (w 0xed2389c5170a22 0x16ac2ef471f8856 0xbac10983228e4b 0x1cd611289868e63))) (q (q (w 0xeb239dc1f30305 0x131c68a8bd707b6 0x140407c80c10a5a 0x24b4280885b0f0e) (w 0x2fca263c43b00ca 0x194216874594d2 0xa745cd47478f4a 0x1dae05e87970f3e)) (q (w 0x1dae3b580bd0f1d 0x1f263f68b0d1075 0x1f863e48b9b0f71 0x1daa319c6330f71) (w 0x131e3d284c70e8e 0x1d1e16c8a1f1195 0x382a3a2c74500c9 0x284128c2510d86)))) (q (q (q (w 0xb641a380c7016a 0x10ec3a287e117e6 0x224c28385050006 0x131c21680650a02) (w 0x31c05a8250868f 0x1e941a387a884a3 0x10b435c8892868f 0x128a35cc347098e)) (q (w 0x1144290885b019a 0xcd2251c62108c2 0x41c534826b035a 0x216442d82e5019a) (w 0x131c1a386b900ca 0xa641c941ad885a 0xc310846108a2 0x1ae425181ad0c66))) (q (q (w 0x6b621684c7068e 0x6260c4806b0365 0x6b63d281ad0f51 0x115214cc92912d1) (w 0x1c9c1a483770a4e 0x1bbc37a87090d6e 0x15740fa80350306 0x10ec2368d0d04fa)) (q (w 0x16d42068e62868f 0x1c9c3b1834906ee 0x1bd437b87090d6e 0x15740fa81830dde) (w 0x19b44c4862d07c6 0xc17688af01b2 0x216c21d84690066 0x31843d3434980ca))))) (q (q (q (q (w 0xc1a34393885a 0xbb455985070a0a 0x35c3c3400380ca 0x128e2d78668868f) (w 0x94606d843b04a1 0x10b4263c5810f55 0xe4c0d6800304a2 0xe03285050a0e)) (q (w 0xe4a032c8dd1251 0x1e940d680030692 0x74c12f40038192 0x19a46a0831e835b) (w 0xd26572831e84a3 0x176a1c9c2cd1215 0x1be44cc442d8b5e 0x1576035800c8a4f))) (q (q (w 0x442319c3bb0735 0x389452946b98362 0x1eda37bc25312fa 0x13e453147458006) (w 0x1f862bf87448ed7 0x1a4411f819f0cf9 0x216e2e085e6833f 0x38ea435c3bd0735)) (q (w 0xbfa445cc691172 0x127c5ca489d8d76 0x234628088589153 0x18a446ec5891ab5) (w 0x24ca471c64711bf 0x7d433449338a02 0x17841ef85da926b 0x257e25b84f49273)))) (q (q (q (w 0xdf41da499387aa 0xd2617783489333 0x32216c2130859 0xdac4ec49f993fe) (w 0x13344604a1f8b4e 0xabc5504a2789be 0x28c60f98adc9453 0x150a523cc850a49)) (q (w 0x38c1444a578852 0x29a60bf892494c7 0xe6a54dc3f10769 0xbac4924aa18802) (w 0xb9c08f4acf85ce 0x2b4624f8540823f 0x77a578c1571c01 0x2c2e19f833903f6))) (q (q (w 0x297a588c20b0351 0x19ea59bc46b019a 0x12dc54e4b439a6a 0x22245fd84f50606) (w 0x2a7221bc8a9086e 0x2d2e31a867907f2 0x1eaa5cac6031795 0x14d42524bbb8afa)) (q (w 0x28dc3a388b5175e 0x992252c78b05b2 0x1f6a29ac26b172a 0x15bc29a87dd158e) (w 0x1f8a3a3c8a90876 0x1f723a3c7470a6a 0x1f8c3ed856f158e 0x10ec454874705b2)))))) (q (q (q (q (q (w 0x5e453688828e8f 0x1ef43f187dd0faa 0x17dc32088b50cae 0x1e2e3a386130c1e) (w 0x5e42bb8a6d0fbd 0x1ef43f187dd0faa 0x183c309878b05b2 0x118422884a50e8e)) (q (w 0xb643d244a58722 0x15fc2528bba8c1f 0x183421b44a58192 0x12943c3860f08a2) (w 0x10de4cb87a90192 0x318a02dc13d00b5 0x2c343d244a582f2 0x1d1405e84368e8f))) (q (q (w 0x1e2e4a088ac886f 0x35ba3eacb5516c1 0x1f6e69a8a7b0b8a 0x222454e84b70dc9) (w 0x22b2441c6151a6a 0x1a243dd48a99326 0x265e34e87b49327 0x1eda536c59d1159)) (q (w 0x17344cd4a9d8aee 0x2e561768d54958f 0x19b25e5caf104bd 0xef45584bd189f2) (w 0x2ff602780fe97f7 0x2b1a621c2e51aa9 0x19942ef4ac79696 0x3216029894a98df)))) (q (q (q (w 0x1eca667c2211a4d 0x84c3244cef8ade 0x34be0a9825e99e3 0x2b0a6a0c053034d) (w 0xf5c6a24ac38046 0x339e28c8ce687af 0x26ea692c6111a49 0x94c4e349bb890a)) (q (w 0x33863478ce09a8b 0x350a6a3c4851ae1 0x187c4724d438c32 0x356e3498e6691cb) (w 0x3362258c2530961 0x10fc6744cd982fa 0x17ec2a5845699d3 0x17dc27786550926))) (q (q (w 0x38326b7c69713d2 0x4e41924d71805e 0x103402c89229b67 0x2fee5fd85de9247) (w 0x10dc6e4c91f0f65 0x379611087b49bbf 0xa326f6c91b189d 0x343a6f7c5f70c06)) (q (w 0xe72687c5ad0b4e 0x14a2491c39b1246 0x351447b4df18272 0x37f647b810e9bf7) (w 0x4e405e89330f41 0x2e32499c437072a 0x5e413d4e018272 0xc546fd8a529c07))))) (q (q (q (q (w 0x24cc30984371cde 0x1e9c2b78dde9267 0x24cc3d887bb0f46 0x5e441f49338f6e) (w 0x1a0c306830e9bbf 0x13e404c8436861f 0x14d416a830d061e 0x1a0c7378437062a)) (q (w 0xb563d887b71266 0x1eca187c0bd0f21 0x2e7c3d3453582f2 0x1f0c72e88129267) (w 0x29944ed4dfb85da 0x51c71787b30f6a 0x20fa4edc0cd0216 0x10ec4ed8a4f1cba))) (q (q (w 0x1eec6fd87a305da 0x15f42bb856f1266 0x10dc16a8e39093e 0x10dc5cb8e38886f) (w 0xb563f087b705aa 0x10de10e82130e05 0x17e62fc8607050d 0x70a16ac00305a9)) (q (w 0x25fa3f0c9291582 0x2bba4edc1b70562 0x34542968ab907b6 0x37ee6e283229583) (w 0x2d2a702c56f0f6d 0x1f6c4444e07860e 0xcec11781de9113 0x18d43ac887c83bf)))) (q (q (q (w 0x382e3618aa48eb3 0x2a92706ccbf0a59 0x291e2928a470882 0xc8a708c18f0385) (w 0x1eaa678c32119e2 0x100c5ec4e138ae2 0x386610e8dc49c2f 0x386e15982c30e01)) (q (w 0x38661908e190649 0x1414220862d0969 0xadc16487009c3b 0xb2650883b4856f) (w 0x1e8a508c3ed0769 0x4fc1904a6594ca 0x2ff606a8bfc9c43 0x229c1f1844115dd))) (q (q (w 0x1404237805b08d6 0x389e05d87a49c4b 0x386411082c31bf5 0xebc1d8851c9bf7) (w 0x1414220846a8763 0x2b2c0cd81829c53 0x1bbc15f8de304be 0x24f417682470d6e)) (q (w 0x177c2c68db68307 0x1cbc711840d0bc2 0x24f671387868337 0x2c4a6b6c4431ad9) (w 0x2c4e68a852d1572 0x24ba6dbc5f304bd 0x1e8a713c2f302e2 0xfe429d4e2d8442)))))))))) (q (q (q (q (q (w 0xe842b5840111fa 0x64c08480490076 0x117c1a0861d01ce 0x1d40064e35892a) (w 0xb94190812d0222 0x18740c68c6b174e 0x51c5328986831b 0x38d447c4a65825a)) (q (w 0x634224845f14ca 0x1824302844b057e 0x13bc24a8459092a 0x1eaa47cc93d0f62) (w 0x38d6073800d06aa 0xa341728e2d1bc5 0x182430e800d0326 0x29940844e2d8896))) (q (q (w 0x38b43da4a658042 0x24f471a818d14ca 0x112c3048ba109de 0x11a0c6c2bf14ee) (w 0x227c0c64a6587fa 0x1ec449e82d511f2 0xe1c532856a831b 0x125430e8ba6913f)) (q (w 0x23e462e800c91f3 0x2e8453b844b0c12 0x307c3d448f9892a 0x38b62358a6589f2) (w 0x29dc21c88f9019a 0x63449e84ef092a 0x38ba0c6c7a50f62 0x1cd609687b50e6a)))) (q (q (q (w 0xa406280b30305 0x155400687a70f76 0x29dc5d0844b18ba 0x60e49e8495031a) (w 0x60c45184950215 0x3d20c1c7a5127a 0x125453b844b08c2 0xf2454d48a3927a)) (q (w 0x13e439a853a91f3 0x1042b588f908d6 0x181422488a30086 0x29dc5d085fb0872) (w 0x24f424a84ef031a 0x38b20c6c183019a 0x13bc0c68a770872 0x60c066893d092a))) (q (q (w 0x36c56641838f4a 0x15b40c187b0831b 0x2cc06286c08307 0x186470342b7856e) (w 0x13ac22484569147 0x2a6e69a8b4a91f3 0x380a1f7c3ef0bcd 0x310428e4acd848e)) (q (w 0x313c33e84eb0ca6 0x18241424b4b8b7e 0x17bc2344c418bf6 0x1e1421185e698bb) (w 0xc0c5b08b4a9c0f 0x118416d82d314f6 0x104c4084b4b8a42 0x104c3d54e2d8f02))))) (q (q (q (w 0x2d2c5194e358ee6 0x57c1314b4b8c6a 0x6f40df83129c6f 0x2ebe24d8bae9c7b) (w 0x32ee16d83031975 0x179a71fc4490c15 0x1f92720c59903ba 0x63415b4e43857e)) (q (w 0x115a713c2471c4e 0x2d8442d4e498c02 0x2fd242dc2d314f6 0x4bc60c4bf58612) (w 0x22ae24c88aa9833 0x2762725c44908b9 0x5244314e4f993a 0x290460f4863892a))) (q (w 0x316c2ce84ef092a 0x307e05d87869483 0x1f743b281791351 0x1e1c3de8e1f1112) (w 0x144418a865f183e 0x29044a084491366 0x1ef6277889718b6 0x3946277844917e1)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(2,869299194304921649),(14,62871669684270893737582734),(45,436871705521209361),(50,76471568704654251964833942),(57,7969916788280344584325),(66,4219246337850592347589356008120452),(67,563003834994483255),(70,631422266007399384577456128024),(72,441397847418920998),(73,68726725247027),(76,53332622876737),(80,391858252457369607),(110,103366375415977),(112,3173083187703512612868),(143,1819489987813892140),(147,77380661434346625332805686),(148,6241656894),(157,292766964148019217),(161,9445881521098123042988),(185,10201243701),(193,76776124638478873618284631),(196,6494042136800291659911),(198,391843407506776071),(202,819750800968704151),(205,980486898678163469707078221865),(207,77077913330981370791895209),(214,490925348289396781),(221,4648863265240792809516),(229,1148557008100057152),(232,633902377621486702610177392800),(236,4501446951832817950759),(237,141304359002224),(239,633901772789642017670159401105),(240,1135012672032907442),(242,9445872513898734149806),(252,1148524020133937302),(263,1315111018065862660),(267,8892344059559316725920),(284,106115355779217),(292,68723436593188),(296,7423676388582859890083266424193084),(312,906210194089666827543739220009),(320,105014636109975),(321,104465886920854),(325,1107989974220185750),(330,9445881489759290073248),(332,1139511323186806948),(334,106113677393944),(340,1108009767241474203),(341,563017031214342189),(347,33538661793798),(356,633901772974222062692798636192),(362,16979255381),(380,1432213955031851062),(382,106115690905654),(383,1783478785128718412),(384,9445602263833748177041),(385,140200686117036),(389,140200551833772),(390,9445881522745175892149),(391,109961364021320),(403,1148557006153900192),(419,83568722632727),(420,572024227247915055),(424,118211661054084),(426,990909029500002437),(445,9408812373322977894601),(448,7969961829224622252167),(457,69827377725493),(458,123155503644757),(468,160950945671151469604966121478),(469,9445881516150320717996),(470,224306412503116),(472,123160269340877),(481,12080840789),(488,1153060606586691772),(491,15905980557),(498,1148557006153785504),(500,38387453479846891496267846),(501,572019280922140745),(503,77380144857966263838302384),(525,33853465129440271045066768),(526,123709689569481),(531,9445881522748665798861),(534,572019282331312175),(535,77380144799411771630887057),(537,348491185369895898923806418571888220700816),(538,1080987069898621072),(539,1842034374364053553),(542,53332421550148),(543,3136320334185749331972),(546,14757823148216879308818),(553,1148557006153883817),(570,999917878962077846),(573,118211795820677),(587,977347095474798616),(593,572024230469156911),(594,3800452665381587591190),(596,1148557007965921332),(599,9408979020801700700329),(600,77380661434346623454322867),(601,1040449724912705683),(609,75566055071195379099189394),(611,1384520),(615,1157564208629153856),(617,67623992074276),(624,562985691710447648),(646,4649007398023202455628),(659,2361467000100808409132),(666,126447528517671),(675,106115020234921),(684,4095641109555126394930),(686,761192459464155268),(691,131405062922374),(714,9445818464105330745520),(750,76776124165536583529168920),(764,124807321936022),(775,139101174472756),(793,418877101442646084),(798,140204578439349),(804,1819489987679658030),(807,77380661420849020725223623),(816,122106193763040056035655730),(830,1153061708313116862),(831,963869838073323654),(857,88859848212345678522023959),(858,213856219611140),(859,216055242866692),(860,972870439318847641),(861,218254266122244),(862,103912238432348),(863,213858904293420),(864,222652312633348),(865,224851335888900),(866,959366236768223379),(867,563000534983155748),(869,3350797),(870,77078097622773475076047017),(871,1157564200911634496),(873,3252503),(874,391853304319385607),(875,3350807),(876,1157565308946088000),(877,563009333223759925),(878,3350811),(879,1459226207484157956),(880,141304359002176),(882,633902378470275643323539177662),(883,140204712886384),(884,100065759371318),(886,3350821),(888,3252519),(889,3285287),(891,1144049557564727446),(892,216057927548972),(893,9445872513898734067886),(894,217707194990636),(895,213861052039244),(896,222105241501740),(897,224854020571180),(899,92914571616327),(900,216060075294796),(901,220458121805900),(902,3187007),(905,1148557009107034335),(906,8338811117012024787004),(908,3252549),(909,3318085),(911,1013429776953229457),(913,3252551),(914,508963388110798895),(915,3318087),(917,222657145061452),(918,26643054691),(919,217709342736460),(920,508942495712141344),(921,26374619235),(922,8855450553817697361973),(923,436891499951816712),(924,3318097),(925,10847144917140509089798),(928,3318111),(929,65289853454939626171441202),(930,16643711061),(931,139101174423604),(932,3187055),(933,3285359),(934,1148541615004664012),(935,140202833862860),(940,1153061709319733421),(942,12148088979),(943,1148518522240204950),(946,8486403092793753395252),(947,14647106647829904506884),(948,14647138180724011745284),(949,9408965512751395758175),(950,824242854582960260),(951,100617462030469),(952,8855337958878606925848),(957,7822068058931142991945),(965,9445881522747122237628),(990,631425892895628778646432710743),(996,8265010639264086229046),(1002,9445872508949119860913),(1005,1148557008704118973),(1008,9445872497403442348204),(1047,1121515609998917656),(1065,463922444504809545),(1066,463924093772251215),(1067,689131017068421254),(1068,69827377741886),(1069,633901773564598933446817489085),(1070,68725181653069),(1071,69825297276990),(1072,110511187443849),(1073,77077323026174809155838105),(1074,9408812373322977894598),(1075,463909248217432086),(1076,463922444504735766),(1077,490934695480574020),(1078,572024230469492798),(1079,1153061708313116883),(1080,1153060609606951132),(1081,1153060609002791125),(1082,67624126308374),(1083,423386197889835033),(1084,9445872506202152960213),(1085,34088551882774),(1086,1153061709319864540),(1087,9408839395470833500310),(1088,1148557009912430812),(1089,633902378470208089328860012732),(1090,1153060609405583580),(1091,977365239832674376),(1092,1148557008704340161),(1093,9335065917328211648665),(1094,9482765982246688776256),(1095,77379369779402714337116200),(1096,192970331111500),(1097,106113677860960),(1098,1148557009375428796),(1099,1148557007965921461),(1100,66497598484775708381413400),(1101,77077323035185857238147232),(1102,29319956398883712532529156),(1103,609136323133350497794323972231),(1104,977365238222078024),(1105,9445881522746383933623),(1106,8006751703236677795904),(1107,572017632124526614),(1108,633902378470176563582182523068),(1109,9335011883480142913689),(1110,1153061709319864508),(1111,572024229194113079),(1112,1148557008301686972),(1113,32989040255012),(1114,16577429685),(1115,3172948079714691497988),(1116,106115355779241),(1117,626473224678613065226743316512),(1118,1153060609002799292),(1119,1153060608666992819),(1120,3320765255823988736044),(1121,140754200305879),(1122,140754200232119),(1123,12617949331),(1124,968384434159108228),(1125,9445872513898734166197),(1126,120960709206169),(1127,1148522370866495638),(1128,572025878663061566),(1129,1139547609352544449),(1130,105007722922016),(1131,105015844151461),(1132,9445872508950931939516),(1133,9076622334266440728708),(1134,37783101318059662709833774),(1135,37783470270965980770811950),(1136,7822144650911939199040),(1137,309519165997553764118347333678),(1138,8191327264456335212694),(1139,1139534415481462938),(1140,77380587521269540660576461),(1141,140204444418241),(1142,968358042658717828),(1143,118207768879236),(1144,84122774044758),(1145,968374537145335958),(1146,824242854582861956),(1147,100615582834820),(1148,1139531116745236676),(1149,68727664812085),(1150,119861063303365),(1151,130306960736462),(1152,118761551708361),(1153,508942496181854240),(1154,4685981937217938202656),(1155,7969898751338826875025),(1156,118761551708293),(1157,69827377725500),(1158,571992890495336480),(1159,8117549295912521187534),(1160,571992890495352870),(1161,869298093920936096),(1162,572025878327337013),(1163,201766424133708),(1164,33854018585810625662386222),(1165,139103322218702),(1166,4685909891719199383577),(1167,38387195238940657437827113),(1168,9445881522749001547998),(1169,2292135137996457148764911801876486),(1170,2140029502323630850052),(1171,3320792278522472734724),(1172,139100905971886),(1173,12282405028),(1174,572010484829143110),(1175,34088551882790),(1176,106115020243117),(1177,1139547610023141430),(1178,572024227046481959),(1179,633901772789642016568768454750),(1180,62129655373872),(1181,69827377856604),(1182,1474712),(1183,9335160511064878760114),(1184,139104127500494),(1185,508960090381426720),(1186,140204578291884),(1187,4612122903328927907865),(1188,508942494772543496),(1189,508960089106333704),(1190,4169401049959085973529),(1191,100061396803607),(1192,4685909891719534927897),(1193,30240126844950),(1194,563017031214399533),(1195,508960090515644448),(1196,83015275585544),(1197,508960090515308561),(1198,391858252256043033),(1199,1008928926910283980),(1200,33854018585804027250196524),(1201,563017029805252677),(1202,4132561606655657492524),(1203,4132561614353581309996),(1204,103366375415972),(1205,12617949318),(1206,103366375415981),(1207,436899746289025041),(1208,508960089106333764),(1209,495452588020785190),(1210,328801260268757017),(1211,106115557138606),(1212,68725651431484),(1213,563000536661000252),(1214,12148162733),(1215,18135842874295424141901830),(1216,105559626096665),(1217,900799097895395409),(1218,1139548159443697837),(1219,35737685065760),(1220,572008833883758630),(1221,436895898602676292),(1222,14351814601070975533060),(1223,53332622934041),(1224,122602056810528),(1225,141304224292990),(1226,247715573369208839),(1227,141304224292976),(1228,981896882443313287),(1229,9445881522749001547966),(1230,117651435364375),(1231,8855256872091256037399),(1232,118761551708253),(1233,139103053717710),(1234,990910679572594820),(1235,391851654179504150),(1236,391851654179504153),(1237,108312969494662),(1238,68725651243059),(1239,83016819294246),(1240,131954817900625),(1241,1013430876733325513),(1242,9371909852130196578344),(1243,9224480046622218576019),(1244,1135039063399170237),(1245,999917329071923353),(1246,1013420428419661977),(1247,1134986275296976928),(1248,648580475258634272),(1249,508960090515800137),(1250,139644487065687),(1251,12148162693),(1252,138551351550127),(1253,572024230469419055),(1254,9445746397715198877729),(1255,120960776314949),(1256,118761685950660),(1257,68723839205401),(1258,328789163828887577),(1259,60480052420678),(1260,495452589698629654),(1261,19647221523256692541898758),(1262,9445602264933125587089),(1263,130304745840818),(1264,1139547609419489461),(1265,9445881489759759761553),(1266,1153060604975915181),(1267,572024230469492830),(1268,1153058410315129045),(1269,106115691372716),(1270,9408879917969928716454),(1271,136904298913985),(1272,74357239914028594649227462),(1273,9076811514592278274246),(1274,972895730301067411),(1275,118209782145156),(1276,9076694401208206639236),(1277,9408965501208202059959),(1278,136901412061238),(1279,1107994922022486151),(1280,12617965749),(1281,38387490413869084560539692),(1282,463922444504735782),(1283,495452588557656105),(1284,7969808689242353901701),(1285,1148550409084117152),(1286,67627347927110),(1287,68727664713788),(1288,119860794851527),(1289,69827377872990),(1290,77380144799411771631329440),(1291,77380144799408473029337248),(1292,118761551708325),(1293,69822476669742844266422359),(1294,9445602264932722991264),(1295,4685981958110806876182),(1296,490917101146767368),(1297,9445818439364641202336),(1298,1040435979809603759),(1299,37782363340203724858834988),(1300,869291495843684413),(1301,1148524020133937318),(1302,9076811516241478590614),(1303,103366240837765),(1304,4648867771589668995111),(1305,1153060609606951100),(1306,8855473099851636269140),(1307,1153060605781254304),(1308,572025879736934494),(1309,108307264643080),(1310,15235195044),(1311,77380661420849018577494191),(1312,77078356066360934893363353),(1313,360328106927792145),(1314,761196308224721031),(1315,67797240130366780028640221297373675526),(1316,1040432131183132807),(1317,869299744128032949),(1318,138004548583588),(1319,463918595878494230),(1320,495452589698654246),(1321,9372053980518184034454),(1322,1108016912255041711),(1323,77380144799410672119685280),(1324,109407715909714),(1325,9408852906269715611798),(1326,117659959222405),(1327,6752183940748373975134),(1328,572019282331623472),(1329,9076622340864584392851),(1330,76472860116369140144136256),(1331,1148518522441531542),(1332,255033179546521786635035754500),(1333,1148524020133961878),(1334,1153061709319610556),(1335,9408947495607329104049),(1336,1121520016770474167),(1337,8855337954475728314409),(1338,1121500773102297223),(1339,1139534415280120018),(1340,1148555909729329329),(1341,139101174472878),(1342,77380144799411771899838671),(1343,972894631594369157),(1344,1153060609606779077),(1345,69827377872958),(1346,1135007166018068534),(1347,77380661402831873436532908),(1348,1135033556780195901),(1349,1135017062092513341),(1350,9445872506202152796324),(1351,1121500773102297238),(1352,118211795779737),(1353,66498778815166203975770182),(1354,4169401060404647960601),(1355,508960089106317320),(1356,9076766473646993752159),(1357,9445881522749001294017),(1358,1974392),(1359,1787959290313760772),(1360,114903864623172),(1361,69825498669118),(1362,1837530776884428881),(1363,9261373529272213880982),(1364,19042611016973841802141704),(1365,508942496047636512),(1366,7121280982050014674960),(1367,212944427136656475319624056836),(1368,4575283472122610548780),(1369,47832917008403),(1370,34088551653395),(1371,136903963369685),(1372,69825498669088),(1373,633902378470248625024578281678),(1374,1148540514956067020),(1375,45633893752854),(1376,314470623480527527693078757392),(1377,13221855373),(1378,463924642386993193),(1379,633902378470275652120437309614),(1380,27179294726),(1381,69822679752751),(1382,463901001746030614),(1383,19647369106213181461676036),(1384,77380439947316950446899353),(1385,572019281996038214),(1386,508960090381459488),(1387,328785314934104086),(1388,175375997321260),(1389,4648867771589467684908),(1390,4648867771589669011500),(1391,68725651243067),(1392,8389361723),(1393,9408965508355497582782),(1394,69827176046639),(1395,69825296998447),(1396,1148557009039663292),(1397,167679415926828),(1398,33852284393686771224117264),(1399,33853243727977340482420752),(1400,314454301432251563378183651334),(1401,1040453574143418569),(1402,9408979023553701462238),(1403,7379562373944026071057),(1404,9408979020803647135934),(1405,1139542110049312935),(1406,9408924967160811806901),(1407,463909248687333417),(1408,30239858483222),(1409,247725470584791078),(1410,68725651152941),(1411,68725651284027),(1412,56631425687559),(1413,9445872497404247769248),(1414,139101174423733),(1415,105007051849766),(1416,97309530816520),(1417,14610393316863263711264),(1418,3320765255821773815812),(1419,9445872497405589946549),(1420,69825297104955),(1421,69825297129531),(1422,1157494381789184064),(1423,120960709206212),(1424,103908211408928),(1425,360328107062009881),(1426,572024229395554336),(1427,572025876515348512),(1428,247720521641435143),(1429,2751774725),(1430,968378385771700374),(1431,972895727079120967),(1432,972895723387936791),(1433,69826370846779),(1434,9298167939327409692882),(1435,55313042229327396019560530),(1436,9076653868811559428119),(1437,68725651497020),(1438,1819489987478298665),(1439,1148557009375109293),(1440,9445602263833748308143),(1441,77380661434362020241326273),(1442,9408979020803646873781),(1443,9076798001594171441302),(1444,314465183056012789434441646124),(1445,633902378470253119276409692247),(1446,9408947495606255362220),(1447,463901000940683272),(1448,67103352950408152362049574),(1449,999917878961037335),(1450,1153060609002537147),(1451,68727664771137),(1452,1824027674583752780),(1453,1783495277937418316),(1454,1148557009912430780),(1455,68725987065888),(1456,132504104681649),(1457,16845807780),(1458,9076798001593969074199),(1459,9297978721614351212598),(1460,562985690770808864),(1461,633902378359595187678180262094),(1462,138001393885276),(1463,12027664488512367419431),(1464,33853944681730844303654916),(1465,463906499438460975),(1466,463901001544548359),(1467,2089231806845254059076751080964100),(1468,56631426162767),(1469,98531217785703672605704233),(1470,9076653868811560542377),(1471,1148538315999994054),(1472,5172623582532897679568312717508646),(1473,563017030878896181),(1474,1076486768202145926),(1475,123709890928846),(1476,140754200223897),(1477,436900845800595473),(1478,571992890830938144),(1479,100616454529047),(1480,104465885880343),(1481,77379554490087314904653984),(1482,4685936901221664596009),(1483,140204444491929),(1484,972888031169290373),(1485,1139534413736353952),(1486,9445881522748464226476),(1487,1139547610023387289),(1488,1139534415280120004),(1489,1148550411634352305),(1490,4990042282926429514369593045598345),(1491,9076770962401871995015),(1492,74357129233564152391721113),(1493,9408979023553499766974),(1494,972865490711093381),(1495,9335174032858474356889),(1496,7969961814377993674887),(1497,1035950523265114246),(1498,4990042280206309504225034221305990),(1499,75264118746180302954217619),(1500,572019281996005438),(1501,2039880),(1502,77380661294717437517594704),(1503,7969961801733610020999),(1504,118757994471559),(1505,77681453790995008613195909),(1506,55312156700034667538595903),(1507,55313042283370591749333065),(1508,9408979023553500029150),(1509,2576014589999930154452790685089798),(1510,9076770979996407218326),(1511,120960574890137),(1512,122604070223934),(1513,131403518713964),(1514,572019281391935567),(1515,1842020078028251140),(1516,232759931426677612220204130308),(1517,120960709206217),(1518,9445881505702342967468),(1519,9408965514402811355326),(1520,123709823819977),(1521,9445872506202488479932),(1522,7969961830873688367239),(1523,563000535318634528),(1524,53332488618009),(1525,108314513285254),(1526,8117526774614171492486),(1527,9445881516150320775343),(1528,1013430876733325465),(1529,12617949353),(1530,77380661366794279317938351),(1531,9445881516150522241214),(1532,8523368657784919343254),(1533,307043285955953059507911131180),(1534,391835709717291015),(1535,77379554490087314904318097),(1536,9076770979996205965462),(1537,1121520015226642582),(1538,118761551708365),(1539,9408879927867479834831),(1540,292768063391268881),(1541,4686035998007800373303),(1542,4686022496006085025847),(1543,1013428677710028996),(1544,9076798002144061571207),(1545,8191327264457945718919),(1546,1121518367436087431),(1547,9076770979996205637767),(1548,40133852315665),(1549,633902378359608698477062373582),(1550,1130525566757953671),(1551,1245237),(1552,35738289143833),(1553,572025879736934462),(1554,968373436022988947),(1555,77380144857966262831538351),(1556,959372835650085017),(1557,118761551634579),(1558,571992890830938160),(1559,1153061706366836926),(1560,1153060608667254995),(1561,9445872495206566863053),(1562,563017031214440493),(1563,571992890495377430),(1564,9076798003793396162695),(1565,508967236401635369),(1566,53330676531260),(1567,4990042282019735149658621567631494),(1568,116011228913830),(1569,860244157368016937),(1570,9076798003793396162710),(1571,7969898751338826875015),(1572,7969898763983680381063),(1573,1139543211977179324),(1574,7932955736241568268438),(1575,140204713058524),(1576,91816133935174),(1577,140204713124056),(1578,1153058410315030681),(1579,1148524020133838998),(1580,9335065929974743187652),(1581,1148557009039925461),(1582,54432134520902),(1583,1144037465621381325),(1584,12282405033),(1585,423386197419933718),(1586,8523395679932774531204),(1587,255035295166724126634533765124),(1588,106115422920873),(1589,1040435979809603750),(1590,38386715538020300621275180),(1591,4685981953712290521136),(1592,4612235519709502054470),(1593,83569393803297),(1594,53332488618049),(1595,563003285440069692),(1596,69827377766453),(1597,563017029805056045),(1598,1017926228882333860),(1599,1764713253186827332293595865694212),(1600,563000534513369133),(1601,391858251249369095),(1602,4169401049959085973511),(1603,1153058408100176025),(1604,121504558719036),(1605,64383048409795006278131837),(1606,631424986976139899957829845014),(1607,65289927183388373549236359),(1608,1139534415213011097),(1609,14161453220),(1610,14430150857),(1611,1148557009375518910),(1612,9335178463332792803345),(1613,490936345016475718),(1614,1153061705090981983),(1615,9261373532570748764310),(1616,631423777755100336306609701014),(1617,9445746381771072995481),(1618,1148524020670898357),(1619,572025879535558743),(1620,68725986951200),(1621,391858252256043027),(1622,122606351818844),(1623,120960574963913),(1624,423386197419933721),(1625,175378145067084),(1626,1139548160853287132),(1627,508960089911697440),(1628,1148557009979580604),(1629,9408979023553701093565),(1630,9445746396616225054880),(1631,4685909891720273322016),(1632,972870438983245957),(1633,67103352950408151892246566),(1634,139103322169557),(1635,9445881518899099844731),(1636,636366469308212113727013699720),(1637,117111478493331),(1638,563012080190726176),(1639,4169459609948582846505),(1640,2990417),(1641,47833453633555),(1642,463918595274121235),(1643,33539064520742),(1644,56628540219439),(1645,495452590436966473),(1646,9408979012556504359090),(1647,9445872508950931742893),(1648,9408924968811555397777),(1649,10846928735012546469897),(1650,4649011904371877331020),(1651,1148538315932745878),(1652,309510702373046268248740380676),(1653,47832447107091),(1654,563017029335531597),(1655,2039910),(1656,14905478154053499658272),(1657,1747425245675167748),(1658,972895727750684819),(1659,1013427027099984008),(1660,8818336396986193051784),(1661,139652338819167),(1662,9664471073),(1663,1080973868241920017),(1664,9408852905719624155286),(1665,62127776063527),(1666,37480869867659605177909324),(1667,999917878961823879),(1668,999917878961578119),(1669,69826371084375),(1670,572017629976780822),(1671,314470926228392185669124931588),(1672,38386900045993434027507756),(1673,123709689569425),(1674,53332622811168),(1675,1008928926910300366),(1676,7896107245602079424593),(1677,30829305680793252013326340),(1678,1144037465621504206),(1679,136904633532488),(1680,21761550277852453192908804),(1681,17531416839961858464342022),(1682,139104932864215),(1683,508967237542551600),(1684,14905261978522136944672),(1685,436896997912944708),(1686,68725987065921),(1687,270245118056177705),(1688,495452587550883862),(1689,495452587550908438),(1690,140204712665279),(1691,999917878961954963),(1692,77380587570810235804811452),(1693,1153060608667254963),(1694,77379554481079565961142425),(1695,572024230469533775),(1696,328789163828887559),(1697,9408965508355497320620),(1698,12282404997),(1699,968391028141875336),(1700,391847256133115929),(1701,9371909829592087273534),(1702,118761551593651),(1703,30830929165428868883472390),(1704,459421593857802316),(1705,9076766458802244731033),(1706,463904850171043881),(1707,53332018855968),(1708,53332488618001),(1709,9408852893623519715481),(1710,463901001410486280),(1711,4685972946511357853718),(1712,8301994210403799998597),(1713,463918595744276548),(1714,9445881521099398504638),(1715,391843405828792327),(1716,549493036447842323),(1717,1787996129121157170),(1718,51682885427219),(1719,139104932864213),(1720,342312608973602825),(1721,7969961814378463568008),(1722,391851654649405465),(1723,4685936913316963606569),(1724,4685936917166730846270),(1725,436884902143983641),(1726,4685936903971114770473),(1727,25994783138088232987705348),(1728,161082346160172),(1729,68726725238869),(1730,135802303979684),(1731,1004372540053184550),(1732,463904850170945558),(1733,328789163828871193),(1734,1035941177416278183),(1735,69827377856572),(1736,4685981954812271992864),(1737,4686036006804967137335),(1738,38387564200843729929953321),(1739,7969714099905612619911),(1740,2089231806845364757556692634509316),(1741,77380661294669605875671081),(1742,34088820334630),(1743,2576143337577404545406726624821264),(1744,3099395315889243996164),(1745,68725584339012),(1746,69826370871355),(1747,360328106927792153),(1748,283753167957860360),(1749,143617668984422448746939432964),(1750,508942496182009897),(1751,860249655597301801),(1752,68726725271643),(1753,53330676514864),(1754,68726724976693),(1755,45633759518756),(1756,27203708975711765798461486),(1757,508967236401504301),(1758,62129789599789),(1759,68725987065881),(1760,436895898468458528),(1761,563017031214809165),(1762,1819524072808636460),(1763,4685981961960171290686),(1764,69517920537732896744988713),(1765,292763115588943889),(1766,67627347927078),(1767,572019281996005414),(1768,3800452665382795665449),(1769,14647106637931078631428),(1770,2140029502325107499012),(1771,56630687752199),(1772,56631426015279),(1773,19647332235249081842548777),(1774,62128782958640),(1775,8855473044871222468647),(1776,37936372719621),(1777,4362584112),(1778,131945757810729),(1779,9408979023552627589310),(1780,572025878461669447),(1781,572025877991931983),(1782,1148557009375469774),(1783,1130507972356915350),(1784,53332622934081),(1785,28715419661567706930397188),(1786,123151678365775),(1787,9445881521098123124919),(1788,10847144912193042309126),(1789,14905541230836763140128),(1790,7969817686545534091396),(1791,572024230267854903),(1792,572010483352567863),(1793,463901001544704022),(1794,1892472),(1795,5192925804921346946633961932046352),(1796,10773132748769539981316),(1797,34155733477832071730741252),(1798,4685909895568966672416),(1799,4685936904520669257750),(1800,1040433780786299047),(1801,1892424),(1802,9408695262138332397718),(1803,1967626491485638722245902460985348),(1804,14905541230836763295776),(1805,222105711386670),(1806,572007736318550042),(1807,76472749255711228795732020),(1808,436884902144081945),(1809,1783487578738401321),(1810,21103766303147813216090663786872250390),(1811,4685864841428603412521),(1812,69825095983126),(1813,3221561349),(1814,8486403073003550941265),(1815,123705863905296),(1816,138546988695614),(1817,1639378441399410732),(1818,109960827248721),(1819,846776247694762153),(1820,1245269),(1821,9335065917328211706009),(1822,139650796011693),(1823,9224480046622621474994),(1824,77380587593335930254500013),(1825,864791188107345973),(1826,35738289135648),(1827,243207575561093124),(1828,1130524467246309572),(1829,120960977641668),(1830,563000536124137532),(1831,633902376145341804362129260566),(1832,1139534415481446553),(1848,508966136890007593),(1850,807160482324201356930176049158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613720,get4 s2613720 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613720 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a60bc836b1351 0x394e24a81491979 0x29ec5fac5c917e9 0x2fc2458c4ef1162) (w 0x125429c83f110de 0xe1c2b54e558a2e 0x27620c8c5c70322 0x1f743b2867d0b4a)) (q (w 0x35c05d88890606 0x387a1c3c8970eb2 0x197c18a83870176 0x14444d98787112e) (w 0x316c52089410892 0x180c131438789de 0x1f7616c88cb02ca 0x225e7288e550769))) (q (q (w 0x30cc1da844908b1 0x126c46248cb8a86 0x29063008c58918b 0x2a0631b8a8111f1) (w 0x2f8c32c854b1481 0x30c462c454b89de 0x290627788fd1282 0x1f822a5c4930a95)) (q (w 0xb9464e47e199be 0x30c670d8d2897c7 0x102c619c4db0a5d 0x34a6106832299bf) (w 0x2f5a618cc3105d6 0xba47224e1f8172 0x2d2e5a587a89c8b 0x2542728c1330f0d)))) (q (q (q (w 0x35c280805b1582 0x2304161813a80b7 0x345455c8cbf15de 0x4ee2808b1b0a5a) (w 0x1eea4a8c2ef1a51 0xbc45e54ac19696 0x2bbe123818d1ada 0x10042118cfd0a59)) (q (w 0x2ce44344b1b90b6 0x1f9440087f9140a 0xd4c47e8aef1636 0x164c69d845d0ada) (w 0xabc31b86010bee 0x189433582e5117a 0x2c6e560850110e2 0x179c3ec87651541))) (q (q (w 0x11745b085790682 0x22f42c982d90ada 0x1d9643886390c02 0x11742f3842311f9) (w 0x2a8609b87770466 0x8cc2bc8af70eed 0x2a8429684010bce 0x2c6c3b287d70fc2)) (q (w 0x189431b86670b4a 0x14042c988710c02 0x2c6457842339582 0x35b4577825f031a) (w 0x216c4d14765848e 0x16943ea85e68faf 0x1f5c51986250cce 0x78c00e47d78b26))))) (q (q (q (q (w 0x1f5c3d44097812e 0x8cc26285250802 0x78e3d18ac10a02 0x1efc066816f1bdd) (w 0x22bc4348a0505ca 0x26d43e587c30cd6 0x8ce3128461111e 0x2814429819d1b6d)) (q (w 0x20641b5839d19f6 0x179a3e1c461108a 0x14b419284010416 0x1f5e21187728f97) (w 0x5043eb8e4105bd 0x140433385a50f96 0xd4c47e82330f86 0x9742b6845d0682))) (q (q (w 0x313c18a85d10c82 0x18e431286010b26 0x22f415788710c6e 0x82c10f8e068283) (w 0x117447e85c1064a 0x223c3f187e10272 0x313c2c985d10c82 0xabc43886370c02)) (q (w 0x4e43e54233917a 0x8cc28086670b4a 0x22f431282af0282 0x1eea0a0c59310e2) (w 0x10042f383b50b7a 0xabc192852f0416 0x13cc27585930272 0x1eea119c141098a)))) (q (q (q (w 0x8ce2c98233115a 0x131411985011be1 0x5063d881e30282 0x78e59480b91629) (w 0x8ce11c80890039 0x29ec18185c90cf9 0x8cc53d47c385b6 0x77a119c2db05a6)) (q (w 0x29641d341df828a 0x126403d84390f97 0x7dc2ed47d79156 0x37ec55c872a8fc3) (w 0xd4c725485b9a2a 0x223e0a087b490e3 0x91c0c680c50d85 0x12643c648ab9ada))) (q (q (w 0x266c2fd80bb08ae 0x1f943f3830306a6 0x16945ce8aa51156 0x1d644ab852d0bb6) (w 0x14a4265887d0b0e 0x22ae4558aa4915f 0x1f9c0a283550109 0x29ca042c7e50eea)) (q (w 0xc9c0a286e510e2 0xa3c46046e58c32 0xc2c37242df85be 0x21f42ce8759010a) (w 0x2ec3c646e58416 0x2ec657879090e3 0x21c445189410892 0x1d6423082df0dca)))))) (q (q (q (q (q (w 0x22ac108821910fa 0x10044ab8d15115e 0x132c2968417080e 0x1f92372c7a50a52) (w 0x2f3c44c81e3061a 0x1b9416c87f90996 0x255c68a85290c82 0x320f1c52d080e)) (q (w 0xd5424c81451892 0x1e843fb86e59996 0x1f8c26580bb1156 0x202440c878505b2) (w 0x14b44ab841703c6 0x34d433e41e38a52 0x16940f8821905be 0x14bc2ec85e109b6))) (q (q (w 0x3140598e0a85bf 0xb7c3d38247031a 0x18d40a184fb09fe 0x119c69842df89f2) (w 0x5e433e85a5140e 0xb7e16f87a49133 0xb7c451c2d90f51 0x33ec3ac887d0b0e)) (q (w 0x1e8c44781e308c2 0x1f0c1da41e38282 0x14a427c82df8f52 0x13cc230852919f6) (w 0x78e0f184c509d6 0x18c46aa8dd90e01 0x110425a8a470bd2 0x49429284111156)))) (q (q (q (w 0x1b0c36081530236 0x55c6b686b70e42 0x46e123818d04be 0x7c42dc8c430cf9) (w 0x1d842ec85e10b4a 0x1b0427c84ff0a46 0x55c0c680b30236 0x161c157824704be)) (q (w 0x2143c6411b90fa 0x10042088327155a 0x4cc09b81250a4a 0x2161698759025a) (w 0x13e429182fd1779 0x1ea443e8587010a 0x21643e859d0236 0x1eec042860f0f51))) (q (q (w 0x345c1198772810b 0x268c27984010f86 0x4dc16f84f90a4a 0x13ac262812d08c2) (w 0x2143dd87a909e6 0x2163d1888f03c6 0xd4c24c807b074d 0x1dcc3d58e5107e6)) (q (w 0x100409b84611a2e 0x104426284f90a4a 0x46e26284f90a4a 0x34d419d8bd30cf9) (w 0x196445685870236 0x1eca08dc12d0c6a 0x1e9c4418d351132 0x13e40a184f908c2))))) (q (q (q (q (w 0x1314456859f0a52 0x2143d186350cb2 0x46c44741438f52 0x1eec3d48143010a) (w 0x1dcc3728786810b 0xbd208dc7a70f56 0x50e5dc89e70536 0x13143b280bb0235)) (q (w 0x14044ad89570a52 0xcf208dc7b5055e 0x46c3d241e3828a 0x78a08dc2d90f46) (w 0x63c50d4233845e 0x1e9c4f582328537 0x24f453d82db19fa 0xabc280876505b2))) (q (q (w 0x46c16c87a30f4a 0x3208dc141010a 0xd5447c83a71332 0x8ce03d8ccb0fae) (w 0x1fe41a982d5114a 0x279c2f58b3685bf 0x46e08d87a8864f 0x12d64f385eb10a5)) (q (w 0x13ce13284991a99 0x18c61a9849908ad 0xb940ef878319fe 0x196430086250cd6) (w 0x1b96294852d098a 0x3fa3acc0bb0f35 0x204c0308b0d133e 0x16c58687f08ec3)))) (q (q (q (w 0x1d643ef87610722 0x1e8c28086e50f36 0x16e0a080850236 0x5062808e270ec9) (w 0x180431881df0ef1 0x8e40a641df8cb2 0xb940ef8937066e 0x196431286390cd6)) (q (w 0x255c294895b098a 0x46c042850100b6 0x4b41808cfc80b7 0x77e7248658829b) (w 0x1e8c0a0814d0f4d 0x4b451b87a4829b 0x5e46e7414d829a 0x46c0a680848603))) (q (q (w 0x1caa02dc7a900b6 0x14b468a8ab9197e 0xc9419082151b8a 0x126411940858a02) (w 0x2aac3d1411b86a6 0x4e444782af00b6 0x3274294414d80b6 0x19642c384c50bb6)) (q (w 0x6ea119c635115a 0x8cc3dd46e583ee 0x4e4110832305ca 0x223c0a6805b0f46) (w 0x14b4203885a829b 0x5343d181390a02 0x16e3d8805b111e 0x29ea0a6c5a71a65))))))) (q (q (q (q (q (q (w 0x47a119c32b0536 0xa6e1928321043a 0x35ea195c0b917b1 0xcac09d82ef15ce) (w 0x2ae468a852d197e 0x174434287d3136a 0x30ca09dc13908c2 0x387c7124761881e)) (q (w 0x14b465f832b075a 0x14040998ab91a2a 0x1f0e3448cfa8ecb 0x19c08347d788c2) (w 0x2c743b2879a90b7 0x103c26d85248ecb 0x2b402786c290fb 0xeb405c8bd701fe))) (q (q (w 0x223e09987611107 0x223c3c748998f42 0x190458e88990d12 0x254455c8b48911f) (w 0x14040428e0d0586 0x85419240858272 0x7cc0a148998586 0x1ea20a1cdcf1772)) (q (w 0x2296290805b0d3a 0x22ae33381f70b69 0x3421c806d0f95 0x46c3c247cb88ae) (w 0xb7c3bb411b9032 0x1c44180814285bf 0x132c29684070e16 0xa3c17a48ad8a52)))) (q (q (q (w 0x272c17283350472 0x353a17ac5eb10be 0x217e234846b0066 0x5043f3823305e9) (w 0x1de43ec8811028a 0x506296841712ae 0x51416c885b17d9 0x33431887790282)) (q (w 0x199c2ea8b7b08de 0x22b442f85eb0872 0x1c2c38487110e42 0x101c16f86890236) (w 0x10043da8957082e 0x14a429684c50996 0xe6c02c834c8237 0x2ac20a0c4111296))) (q (q (w 0xdac13885b9036a 0x1c2438b875b0282 0x5062088d050dfe 0x18843eb86e10d5d) (w 0x223a08dc11b0a42 0x1e62119c5290996 0x22b444187910ae2 0x132c20884070466)) (q (w 0x1904294852d0eca 0x13ec44742338236 0x46c119850109fe 0x148402d87a3114a) (w 0x3454230888c8237 0x46e290805b0236 0x8ce20881250a49 0x9c62a985490b09))))) (q (q (q (q (w 0x6a41a0858702a2 0x88c02f8a430bc2 0x8cc4cb42df8722 0x33ec290805b0236) (w 0x148402d84610d12 0x265c3d442f58f52 0x116a2eac52100b6 0x18c624c83530872)) (q (w 0x21546858cb30285 0x1eca0a1c5a70602 0x1eac31881430ae2 0x1e8c2ea887d1326) (w 0x1f0c290805b05ea 0x1ea4290805b08c2 0x1b9a08dc11b1ca2 0x2143dd414392ae))) (q (q (w 0x337c08d81430f46 0x1e8c0a087b48287 0x337c16a8641189e 0x50c27d84ff0a02) (w 0x506230814319f6 0x14a420881db19f5 0x11840a084c50a5e 0x14a20a0c52100b6)) (q (w 0x1f820a1c4fb0996 0xacc38182f59562 0x2a9420383230586 0x345429682211556) (w 0x21434288188bab 0x190468a85d51026 0x5043d546318286 0x10041aa87ca8283)))) (q (q (q (w 0xd4c294852d098a 0x16a1aacccb0932 0x1aba0edc52103b6 0x386a370c3150af2) (w 0x1cac19182c305ea 0xbd63d182211556 0x13fc37081db0ec2 0x19040a1814106aa)) (q (w 0x46c290805b0c42 0x76e4ab87aa8283 0x204c3cd84030655 0x4ee09d87888657) (w 0x1e8405c8e170c61 0xcac342813b010a 0x21668a852d0286 0x214195c5790f69))) (q (q (w 0x46c0a0852100b6 0xeb45eb80fe810b 0xd5666f80610172 0x1a1409d88190f42) (w 0x4ee27f85010286 0x204c3e683550f35 0x15e427f81430276 0x148402d80850f6a)) (q (w 0x2c5202dc11b0282 0x2f5c07f846f005e 0x50c3c48aa50172 0x175429684070ec2) (w 0xbd2042c1430c82 0x16c3b0808509fe 0x50408d86410286 0x16c09c811a80b7)))))) (q (q (q (q (q (w 0x216119895680b7 0x14b429484cb1549 0xa6c3988e1a8237 0x4e43d4413b8e56) (w 0x8ce2bd87b48283 0x1ed217ac57b00b5 0x1e92042c2f5010a 0x30a43d242f597e6)) (q (w 0x160404287aa86ab 0x1314297408580b6 0x1fc463087de8997 0x18c663087e68bab) (w 0xa6a370c0d91ba5 0x541a646e79c36 0x1e9a385c39f0736 0x1c6417f41cb8396))) (q (q (w 0xe6c1df87118e16 0x1ed4208852f0e0e 0x21402d82d50af6 0x4e41f287a88e0f) (w 0x1d962218caa87cb 0x1c1c09683e500b5 0x1b243b286b687cb 0xe6c1cf801500c6)) (q (w 0x15aa031c36b1bae 0xf944e246c98bfe 0x131c02d4085810a 0x1d8409d405b810a) (w 0xf9615f8320810b 0x1b34494470785ca 0x1b3630c825305ba 0x1d962f784630abd)))) (q (q (q (w 0x1eca032c2e500c9 0x1f0e3d587899352 0x1ec23e5c36b12e9 0x164c43c47cd80b6) (w 0x1f5e34d84ef092a 0x1ecc1a087cb0f55 0x18043d1878708ba 0x1f3427787d7196a)) (q (w 0x10e462c445d8af2 0x13e41cd88530682 0x12542a1853d0802 0x1f5e1b584ef0292) (w 0x225a3dec8b10f79 0x13bc3f0cc5b0b3a 0x21e653284b490ab 0x1176310845d0b09))) (q (q (w 0x1c7243ec69f0f51 0x21543c7488397ae 0x2f823dec7bd10ab 0x117622e87cd09de) (w 0x17ec53d832916f9 0x7620efc1df0c12 0x293a0eccd0d0cc6 0x1b845ba4663957e)) (q (w 0xb9c08f86fd0d82 0x17a4233855e911b 0xbb47078d74911f 0x2b24373489781ae) (w 0xdcc4ec48a58262 0x22c41c340d581aa 0x1f821c3c85506e7 0x1e1c3f0c4ef0d0e))))) (q (q (q (q (w 0x159242ac7cd0f76 0x336a456c9d904ea 0x22be2d386690bd2 0xdac3da85a71159) (w 0x11742bd85810f56 0x1a7c3eb48b190aa 0x1f9453283268faf 0x125427787d71006)) (q (w 0x11742bd85810f56 0x1f3442a88b10f0e 0x200c3eb88129163 0x17a466d87aa8faf) (w 0x16043eb85a70cd2 0x22c43c3845d0af6 0x1b023ebc8550f9a 0x1924688839b068a))) (q (q (w 0x35e427c853b0802 0x375c1238b7306d6 0x192615e82ed1566 0x169c436888f1771) (w 0xea44ed86491026 0x91c6eb8ab30e6a 0x177a1d4c2ed186e 0x14ec6918401043a)) (q (w 0x27642b284f90062 0xba43f885a7096a 0x1592324c36b05de 0x1ed42d389d91722) (w 0x12540cc836b0c92 0x43a324c7ab05ca 0x316421c8a4f019a 0xe7c1cd80490682)))) (q (q (q (w 0x35e427c853b0802 0x1eac24a84ef06d6 0x6641d487350c92 0x21542c0849509de) (w 0x11743e6857b0fae 0x1c242c68a608753 0x60469186ef043a 0xfac4ec85650062)) (q (w 0xba42d38d0b06d6 0xea43c342e985de 0x1b3c1c385dc8753 0x222c401438780b6) (w 0x222c3fc458d8fbe 0xe1c2c688790fb2 0x12542bd84ef0752 0xe1e22e85810f9a))) (q (q (w 0x1f8c53b81651925 0x22bc3da458d892a 0x324c5f845dd85da 0x22ba324c7d902ca) (w 0x17742ea82e985d2 0xe1c3f0858d0c92 0x13bc1d481990b02 0xe1e22e87cd0af6)) (q (w 0x1e1a1d4c69f0fb9 0xdcc3d44387870e 0x1eec02d86cf06e7 0x19944ec458d8f9a) (w 0xdac06b8d4910d2 0x103402b839e8bab 0x60437787090d6e 0x15942f4866903e6)))))))) (q (q (q (q (q (q (q (w 0xfac06a8d0b19b6 0x16342ea87b50b4e 0x15ec0cc836b19aa 0xdcc2c0881881ab) (w 0x7620c0c05b0d9e 0x22b4453855b0eca 0x352413d82330b4e 0x3540c080d7048e)) (q (w 0x77c29e41d98f9a 0x1eac24883531366 0x1a7c3d3832709f2 0x7643da87a909de) (w 0x1f342bd80d50302 0x2764332846e81ab 0x1e920c0c0d71aea 0x1f3427787a90752))) (q (q (w 0x35622e838701aa 0x316c3438713024d 0x338a093c4ef1096 0x103439f839f0de6) (w 0x11042b18ce50a16 0xdac4348a4f0bde 0xd1402b839c83b3 0xaf40d68a6083bf)) (q (w 0x2fec2164233843a 0xe1a1b9c1b50426 0x77c35b43a98176 0xf9c2858ce50e7a) (w 0x25744ec846f0882 0x33541b580d71bae 0x16ac2d481d883bf 0xc820ecc36b13b2)))) (q (q (q (w 0x253c06e82af00ca 0x1e940ec80cd0262 0x66402d81df024e 0x1e92032c7cd0af6) (w 0x18c43ec412782ca 0x194263416597c2 0x1ed4174816480cb 0x6641d48065112e)) (q (w 0x11743e6857b09de 0x1963d9838701aa 0xabc0988de50649 0x196c2a8826881ab) (w 0x3dc36c87bc82cb 0x19402d893d0306 0x13bc4518b1683b3 0x1f3443e87cd03b2))) (q (q (w 0x77e1af855283b3 0x16c49e87e10305 0x644494405b80ca 0xd7c47e8165001a) (w 0x1804304844b0892 0x12545f88ba10bf6 0x1e1c0b2c4ef0a92 0x35403287cd00b6)) (q (w 0x764032856d0f46 0x60e0b681de81ab 0x1e1c0308de50351 0x312c13581510f46) (w 0x16c0b284ef01aa 0x1eac03287cd03b2 0x1942b880650ae6 0x63c4948a0080b7))))) (q (q (q (q (w 0x4c419182e518d6 0x121c239406584a6 0x363414140d58a2a 0x64603b810c82cb) (w 0xc344b4854d16b9 0x111c23f847283b3 0xba62478c5283bf 0xa0c47282e517a1)) (q (w 0xea62278ba4870f 0x36aa216c0130341 0x1344397445d82e2 0x8844c344c78d76) (w 0x242c3dd45518272 0x2022c6c4dd0ab7 0x15e440b4081878e 0x17561e0858e878f))) (q (q (w 0x17765bc83dd18b9 0x2fc22e8a9f04f5 0x2872318c247015e 0x1a1c55d464983fe) (w 0x29415181148d9f 0x1eba36cc659014b 0xe8c23a46f385aa 0x1bcc47385390db2)) (q (w 0xe321d1c4e90c6e 0x29408a84750016 0x3112052c6590546 0x239c052861b0db2) (w 0x18dc1d983a30de6 0x16c3fe40a589d2 0x112453b41158ff6 0xe7a052c0a50f5a)))) (q (q (q (w 0x1eb2151c0ff16ca 0x4d46e543a380b6 0x1966022828c8c6f 0x1b662cc82db0cb9) (w 0x37da389c2d50745 0x35bc3d647358a22 0x1cfe6b787b68e7b 0x1eba3b2c7ad00b6)) (q (w 0x1d963b287ad198a 0x169c3decdcd0cd1 0x1d9458683c28f9b 0x1d9637987648787) (w 0x1f5e2a48e110ad5 0x2e4a3ecc56d0f31 0x42a3eec4870a26 0x5243b2848b01d6))) (q (q (w 0x19240ca43c38786 0x11cc302856a832b 0x185c5e446498c36 0x65432485848ecb) (w 0x144c2a083ed07e2 0x349408583b5142e 0x122c0a483c30d3e 0x2a320cac4e909e2)) (q (w 0x5441da83cd0792 0xf26157824704be 0x32f41e484330cb9 0x14f42878d3d0d3e) (w 0xf2634f81490916 0x1dd421482df0fe1 0xf241da87e70f7e 0x100465e8b890786)))))) (q (q (q (q (q (w 0x122c29e850f1a7a 0x6543d2869f0292 0x34f41da842b032b 0x122c29e850f197a) (w 0x246a1e4c69f0292 0x144c1da442b8842 0x1a7c24581490a82 0x652219c4e909e2)) (q (w 0xf2421983c90856 0x246c2898bfe832b 0xce458581fb0486 0x38ec16c89e50faa) (w 0x1a7c2458149032a 0x42c5e088ec832b 0x52466081490916 0x2920cac1950916))) (q (q (w 0x122c16480a58a1e 0x1a7c0a481950fba 0x35630b80d4832b 0x2b72121c5f7154d) (w 0x19b2164c2c7059e 0x3fa1e4c5030b5a 0x8545b4442b8022 0x2f9c58386fc8867)) (q (w 0x185c28a8de689d3 0x196c31a86ae8f7f 0x13b422b47dd8cba 0x34ba3efc3b511fa) (w 0x4dc5af47e18596 0x96c07680aa8fc7 0x2c041914855889e 0x934016892490f3)))) (q (q (q (w 0x9e413e842b01fe 0x11ca43ecab510f2 0x1fa2445c5fd0c12 0x1ff2447c7eb05aa) (w 0x45608a88978006 0x164216fc41505bd 0x12d220ac7030eae 0x2b8447145918a02)) (q (w 0x18ac46f48a389ba 0x22be160831e914f 0x22c6220850510a5 0x6ca46fc2c104bd) (w 0x146c55e45478a8e 0xdd439186fc91c7 0x1c8404886f891cb 0x1be2048c375087e))) (q (q (w 0x2c243ad827b049a 0x24600180910b6e 0x9dc01780a31afd 0x33646ec8d5d04fa) (w 0x122c2a0443f82f2 0x18ce1df863291db 0x1d92284c8910a11 0x2ecc23c47658a2a)) (q (w 0x111c30f80eb1376 0x16742a94891890a 0x249631a8cb891f3 0x185c1fb83fd1941) (w 0x5fc1b7856487ef 0xff61c6847c82ff 0x276249bc3ed0719 0x24f62d38c23171e))))) (q (q (q (q (w 0x23b6349851511d9 0x3f607e8a3b163d 0x2cca113caeb044d 0x3c423e495b85e2) (w 0x15845b7855e92bb 0x264e28a8a2c930f 0x265e28784e70a79 0x2666308848908e5)) (q (w 0x33724cdc4c51359 0x304360499f84a6 0x11fc22d49ad8162 0x2716241845a936b) (w 0x235e19c88d7067d 0x26624e5c4d50a49 0x29e419c49998a2a 0x23aa4edc67d067a))) (q (q (w 0x29543eb44a18942 0x11046d8846893cb 0x104427d85249437 0x28de2878c10943b) (w 0x11b244dc1491135 0x112c1544a3b8bd6 0x18ec71f4a438d8a 0x6f418482e0948f)) (q (w 0x37e40ae42a18542 0x1ad436086e30dea 0xc400b80d701a2 0x1844ea81a901fe) (w 0xb3c32240d18442 0x32184c70311ba 0x11dc60880e51212 0x10451546f5890a)))) (q (q (q (w 0x2862484c25314d6 0x13642974a598bf6 0x9422f4a658816 0x29e611081a094ef) (w 0x2712457c221115d 0x2842012c447004a 0x14f42a084e709da 0x2a362b68844938b)) (q (w 0x11e425b83f311f9 0x2a8630d844718ca 0x2a961fa83f908e9 0x3fa553c061169d) (w 0xa8a556c0510062 0x2afe27c8ab180c2 0x27c630d838313e1 0xed252bc4ed14ad))) (q (q (w 0x265e50b8a57132e 0x285e0ea81cd0649 0x21ea4cac0511329 0x112c22d4ac185ca) (w 0xb3c2c5864a95cf 0x2bbe5648c3095d7 0x106246fc24711bd 0x2bc6297852907ba)) (q (w 0x25be09b84dd12dd 0x2bde39784c71675 0x1240ce89af0211 0x6761dc834c8213) (w 0xee616381350649 0x11624d7c50f1889 0xb1c5c64b018896 0x2c366b787b89617))))))) (q (q (q (q (q (q (w 0x2c5626a885d0a5d 0x13da58bc0e508f1 0x303a58cc3af0766 0x346c66b4b1b86b2) (w 0x30742b38998966f 0x322429f45678c02 0x15940b7893c9333 0x265e23f8996927b)) (q (w 0x117204dc1450135 0x30bc2a04b39849a 0x2d2e10c85e09693 0x1f52048c43f0121) (w 0x149221fc23114f6 0x29c30544098812 0x116422d84b91542 0x242a4861b088e))) (q (q (w 0x2dfc61c838c8013 0x15c02886ba814f 0x111c24284728fab 0x2a8630f8ba894f7) (w 0xfc41f6886f10c9 0xfc638c870a87db 0x31d25aec5a71b8d 0x2c245ba4b698822)) (q (w 0x10fe34e843e96df 0x2d0a54dc6171535 0x2a6a5a1c6890c2e 0x9fc23e4a9b8d12) (w 0x13144c8427f8c12 0x2f6c1bd89a296eb 0x21d46ff4b79888e 0x1b3e28a86ce90eb)))) (q (q (q (w 0x2bd25bdc3af18bd 0x2bd62de851b0c2e 0x262a5bec01702b9 0x22ac335498b8686) (w 0x199c1f1839a8cd7 0xde21f1c5030806 0xde61cd83a1005e 0x22ae28184030a49)) (q (w 0x2fe25a6c6171699 0x3b41444b8d8712 0x14b25c7c61f04b6 0x2e4e23b8b9189f2) (w 0xed25cec61b08ed 0x1c641a64ba189da 0x7260e483229753 0xe72589cb5b1625))) (q (q (w 0x25025adc39f033a 0x18ec5b549418a32 0x2ef61af8b1e9767 0x2482213c685084d) (w 0x18d433d81e5040a 0x1f325e8c6851797 0x8142e74bd385da 0x299c0b4892a97b3)) (q (w 0x8c1e9836094cf 0x1a0430182848047 0xf6c2ee43618c32 0x1104221892287a7) (w 0x30d42f687e087b7 0x11a42f786b28bbb 0xf1c42446b388de 0x248e102828c878f))))) (q (q (q (q (w 0x24fa5edc56d0f69 0xd7447c493f889a 0x3247cc16d076a 0xd742a94be1971e) (w 0x271c4fc4bed82da 0x15a4129861d171e 0x27fc079828897e7 0x11b25fcc2530c3a)) (q (w 0x1c7437f8bd70882 0x67420684050e2e 0x25d46c58b230036 0x25f44f54bd78442) (w 0x1e4c5eb87fb18d6 0x206e40d836304a6 0x206c6a288f70511 0x94c30e87c51016))) (q (q (w 0x2fcc2b485730ae2 0x351453189f88513 0x362c406481b84a6 0x298e00187c70f2a) (w 0x38145fdc0030f5d 0x2032144cbf30512 0x2ffe3e3879512ea 0x20844168003108d)) (q (w 0x15bc2b68bf30512 0x231c5258c6a8513 0x1eaa525c25317f2 0x15c43c387a317ae) (w 0xa2422883630ae6 0x18742b48bdb1036 0x73c0988e1897af 0x176c0ae81f50b72)))) (q (q (q (w 0x1c6c2c387490dda 0x6742a987170e3a 0x2c8c0a8801b080a 0x8841a089d51b16) (w 0x1f1c3ca880d17fe 0x9742a4855517ae 0x11441b185730ae2 0x15a430e881b0512)) (q (w 0x206c52587a917b6 0x23fa00dc61d0ad2 0x6765de81830972 0x1b1452184c10231) (w 0x67400684b981da 0xe241c184470c16 0x152430e82890036 0x12e4305401b84a6))) (q (q (w 0x18742a48253088e 0x19341ea89b8833b 0x2ef40b6818304d2 0xfe43388bd88513) (w 0x64c23e856b189a 0x3225cc61d01de 0x182c25c8289033a 0x94c2a4861d088e)) (q (w 0x9a20cec01b0ada 0x248a144c16905ba 0x18740e187d7031e 0x25da25cc01b04a6) (w 0x28044be82d113ca 0x15a600d82530c3a 0xa942dcc9e50385 0x6c12988c712fa)))))) (q (q (q (q (q (w 0x19362a4861d136e 0x6c129861d0b71 0x8844e987b88b73 0x1ea43da878700b6) (w 0x15cc2b687af0f46 0x342338ce05033a 0x21243e888170262 0x1f1c4a4882c81a3)) (q (w 0x1f5e0b48c7c8d8b 0xc2c70a80e70ce1 0x18740c9856b0b9e 0xebc00d856d04a6) (w 0xd643eb85b90382 0x320e0c5690a92 0x19340e083599a8a 0x16e61858bd88383))) (q (q (w 0x173e4f5897712d9 0x170c3398e3f0769 0x4544038a831012 0x45617285a5100a) (w 0x19c61da8a4717b1 0x16c11089d310a1 0x19ce41987d31096 0x19cc54180d11061)) (q (w 0x1bc40c286c481a3 0x20b40cd806106e6 0x34402d87c7101a 0x2a0c6d286690c5a) (w 0x88403240d18ce6 0x15cc3e7856d108e 0x2a0c42640658ade 0x170c068884f00ca)))) (q (q (q (w 0x173c08a867107b2 0x155413682e5040a 0x15b42b9825304ba 0x15ac2d280290382) (w 0x6c2a4861d0326 0xa142b8856f033a 0x1e1c30e819304a6 0x3460738a4880cb)) (q (w 0x19341ac825300ca 0x1304680863e80cb 0x215430584a70552 0x1e5208ac44f13ea) (w 0x187408a883113a6 0x456110800304a6 0xc08a80ed0f5d 0x6165338a52822b))) (q (q (w 0x152430e811501c6 0x19400d856f0ae2 0x3208acbdb0ad2 0x3461298d4501a2) (w 0x54400680ef14c5 0x15c41298267138e 0x3442b98bdb0442 0x16e4146419d822a)) (q (w 0x1240b7889f0ad6 0x5a40d481a1001a 0x152430e815102da 0x24ac00d856d04a6) (w 0x2f6c1108115033a 0x1eb208ac5730f46 0x1ea208ac11500ca 0x61208ac1150ad2))))) (q (q (q (q (w 0x15a430e8d4511ee 0x45608a8e04833b 0x98a0e0c18f0531 0x7042b585c71252) (w 0x3bc006816d11f2 0x94c2a4861d127e 0x1e520e0c1150036 0x1eb214cc79305aa)) (q (w 0x704154c299017a 0x34608a806501a2 0x34407680e30551 0x1eb2068c11500ca) (w 0xf443eb41c18de6 0x144c25c83b505ba 0x11f425386390a62 0x24fc22789f50c16))) (q (q (w 0x194068819d0382 0x4542b8856f0036 0xaa630e854904a6 0x64c2b58bd90519) (w 0x70449f88f9001a 0x15b400d806501a2 0x18742a48253022a 0x14cc32d43598552)) (q (w 0x171c49489df0cae 0x187423e860104a6 0x7041ac851308ea 0x6c032811501a2) (w 0x63c494826486e7 0x45400d83730ad6 0xdce30e854904a6 0x15ac0c784f50df5)))) (q (q (q (w 0x1abc2538243154a 0x24fc1ac83af06e6 0x15a4068819d0382 0x15b42b7801b00ca) (w 0x152412981150ae2 0x19d4146418f8c3a 0x23e400681930ad6 0x3440e0893f0a36)) (q (w 0x94c08a801b00ca 0x63c154861d0a92 0x1efc144830a8327 0x63c0c98475094e) (w 0x454068819d0382 0x15c42b7801b00ca 0xb1c555401b84a6 0x34667e87b080cb))) (q (q (w 0x1eb208ac0030f59 0x87c1dc418f8186 0x64624c81908327 0x192c0f783bd1181) (w 0x2f9c58383250642 0xbc01689a6833b 0x2e45fe86ba805b 0xa362f689108487)) (q (w 0x191412883c5122d 0x191c25586271216 0x2a0c42c83e70c4e 0x2862f980a084a3) (w 0x9ea154c6171325 0x2e921acc2790e76 0xd14435435186a2 0x1c0431986c11276))))))))) (q (q (q (q (q (q (q (q (w 0x19121a2c5b31406 0xdce162831f039a 0x11941268559010d 0x2acc3318505068a) (w 0x21e6eb836b10b2 0x35b442984410689 0x375c04382f10cca 0xef464d408786d6)) (q (w 0x284a1a2c6331276 0x2fd21e8c85903ee 0x1a645c444658d26 0x2060eb80808973) (w 0x152a0ebc2d71c6d 0x52447644c18d2e 0x14ce31d87348a63 0x28da1fbc3fb07ed))) (q (q (w 0x113c58b43fb889a 0x156622389b48a97 0x173a1f6c51b07d9 0x13ac5404569860a) (w 0x76634181d88b73 0x21e22e3c0e7191d 0x66416f45cf85d6 0x182e16a87b885bf)) (q (w 0x22ca30ecd510be9 0x18e61658d8f03a6 0xc261d686270611 0x191a31fc4d50c8d) (w 0x3702326c6290956 0x3b41fe46578816 0xa121fec61f0016 0x225c3fd467193d6)))) (q (q (q (w 0x682357c8050ce7 0xf7c4b046c59606 0x149450181f70ba6 0x3237dc8591426) (w 0xa4413c473581d2 0x145460842938526 0x4d460447cf8c2e 0xb5402d881e9037)) (q (w 0x11cc212838c9063 0x17dc1d78539183a 0xf846f444258c02 0x2156092890a909b) (w 0xf74509486b8246 0x16c3e2487987be 0x7dc2b247c58fa2 0xfb42a047d183e6))) (q (q (w 0x225e0bc8bd28a83 0x219a44fc35f0ab1 0x139c4d948ed82f2 0x2dcc44648f98892) (w 0x35c28084a4911b 0x23fe0ab86c2894b 0x282200dc01b0f49 0xb248bca7f0c12)) (q (w 0xadc459402d8056 0x1b0c17f811a856f 0x139c5f8411b8d76 0x7c64949238892) (w 0x2f146bc493f94fe 0x311a4b6c36b0a02 0x23ca4c9c0e9091a 0x33d400648f384a6))))) (q (q (q (q (w 0x12345cc8993134f 0x3942278a5a9367 0x47448549b58916 0x14042648e1d0a52) (w 0x26de28083d0823b 0x1dae292876b0bbd 0x241a112c2250771 0x5d42b043b9828a)) (q (w 0xd6c22f49078b56 0x117e26a894286b7 0x32a24dcc4d90e55 0x100c29649d38272) (w 0x17344a2868093bf 0xeb42c78d82928b 0x37bc34049e58eae 0x14ce3498532946f))) (q (q (w 0x1044521c4dd17d1 0x29261e983ac948f 0x268a0cec19d0a5d 0x1592525cbd115ea) (w 0x1f4419181ed03e2 0x298e272864a94a7 0x158c2d2816f146d 0x190a51bc6190abe)) (q (w 0x299e26c8525077a 0x17bc13d8b650ac5 0x1afa21cc5f30872 0x641a54a7f85d6) (w 0x2a062c58b4a8697 0x9f2552c4fd11b9 0xbb40bc8d7d16a6 0x2c0e1d98bb29567)))) (q (q (q (w 0x89a58bc24f06b1 0x89e2ec85df039a 0x2d2e06b8d5f1961 0x2852362c1710d89) (w 0x282c3d24a158a2e 0x2d4e288889a9417 0x25dc3d24ba589ce 0x2ece64b882a92ef)) (q (w 0x1e925dec3e10abd 0xefc4b14bc598d2 0x5e41468668877f 0x16c3dc428d85da) (w 0x2c4e39b8b1292c7 0xa7a5e8c6bb0335 0xa7e317824d05e2 0x2b5a050c0a10319))) (q (q (w 0x4cc58980b9153e 0x135c412462f80c2 0x23a634d88e89627 0x70a5e9c5fb0309) (w 0x4fc19242a5854a 0x2304251896697af 0x2f6642c866907ce 0x2e321adc4ed06b5)) (q (w 0x18f43d24b8d81d2 0x40c08089168c7b 0x2ce61278b38922f 0xb6616c843f067d) (w 0x1ed25f4c5191605 0xb544104bf38aee 0xae456f4bf580b6 0xf061e08b7095bf)))))) (q (q (q (q (q (w 0x29a2364c6c90d01 0x91c43d827b03e6 0x185c28c8c4494d3 0x2276056889c96e3) (w 0x27425fcc3dd0a5d 0x92c6b44bff97d6 0x11401c83a68497 0xdc02183a69813)) (q (w 0xeaa604cc090506 0xb346c74c0f8a2a 0x30ce00188269853 0x4543d74c379066) (w 0x311606487ac9887 0xa0a511ca230f49 0x1e92623c039006e 0xcac3d54afd95fa))) (q (q (w 0x1064668858e8657 0x29dc0064419877a 0x299c37d4b019602 0xb3c15d811d1276) (w 0x47626e86271216 0x9aa37dc4b3032d 0x28a4485416782ce 0x1bec0064a2990b2)) (q (w 0x31262bc87aa8df7 0x2162625c8311055 0x8844a34c4d8a4e 0x316624487b0928f) (w 0x233a62dc35d0769 0x317647b800d04b6 0x29c262fc2c50e05 0xc145124a718926)))) (q (q (q (w 0x2e4c0668ad6944b 0x215a634c41118c3 0x42c0888bc101c6 0x217642e88c090af) (w 0x1e92134c25704d1 0x120c22b4bc39786 0x4c40324c6b888e 0x322617384e098fb)) (q (w 0x36e06d836d08dd 0xdb613c8b3904f9 0xb0459cc2471bb5 0x2efe5df800c991f) (w 0x1c7a39ac73518c9 0x14f42a18cbd0a22 0x150e5ff87a48a7b 0x1c7e39a80e518c9))) (q (q (w 0x1cd64f18ca513b9 0x1e924e9c41113a5 0x634567426584ca 0x2f2a4f1c2471672) (w 0x88c0d44acf8d06 0x2ffe1108d7a9673 0x31962e1851b1241 0x2b2264dccff0f05)) (q (w 0x24a652ce1b01a6 0x32ae13c836d0b16 0x2222657c1331285 0x175c0d34cb39346) (w 0xb2c0d68644996b 0x1f8431886fc835b 0x193c5b54631848e 0x19ec2b3867c8c9f))))) (q (q (q (q (w 0x1454244868b0c1a 0xb1c42a8b0a8acf 0x32e648a87b896d7 0x29e265fcd930f4d) (w 0xb9c53f4a7982f2 0x27ce30889f294ff 0x15bc30685111605 0x321e64387a49607)) (q (w 0x31ae4d188fd18d5 0x146c43283f51241 0xd7c4e848658c2e 0x2cc641897e9243) (w 0xb3464086470bd6 0x13fc2924c83848e 0x13746414cd1880e 0x3356300845a9907))) (q (q (w 0x370c28382f30611 0x342c5098a8312b6 0xc3e24cd78c4e 0x142e326850a8f8b) (w 0x188a43ac2ed10e9 0x10a44744ce38d16 0x16fc613867891d3 0x33fe27f89de984f)) (q (w 0x29a547ca8f0f49 0x1e92053c3b30a32 0x1324294425784ae 0x34362f981ac9a17) (w 0x177a1adc49506b5 0xc8a68ac5af15ca 0x1a7436c4c6f98de 0x6061b581808db3)))) (q (q (q (w 0xc945c181c709a5 0xe82269c2bd142e 0x11b25c1c3bf081a 0x1f441ed861d0146) (w 0x370c1cb83990d76 0x16bc2518d150336 0x16402983eb0c4e 0x24ec27283088337)) (q (w 0x66e1f5819b11ba 0x1bf436080a31ad5 0x11ac1cb8a810e02 0x141423484b507a2) (w 0x14c313819b0882 0x1a4c1f6419b80b2 0x57c3d243db8a62 0x98e13187a482bf))) (q (q (w 0x1e92133c2670f49 0xb443d2428b8516 0xb5e16b87a485a3 0x1e92135c26b0f49) (w 0x94c3d2416382c6 0x97612e82e284a7 0x1e92130c2610f49 0x5a43d2425584aa)) (q (w 0x5b60b687a482d3 0x1e9216ec2dd0f49 0x24ac3d242e392d2 0x187653587a4896b) (w 0x1e92495ca2f0f49 0x7843d2496992fa 0x24a649487a483c3 0x1e92186c30d0f49))))))) (q (q (q (q (q (q (w 0x271c3d2497d9412 0x27764ee87a4938f 0x1e92504ca3d0f49 0x19fc3d2476f8ede) (w 0x1d763ae87a48cff 0x1e92517cb2d0f49 0x2cfc3d24a3d968a 0x280650087a494d7)) (q (w 0x1e9257dcafb0f49 0x2fac3d24a7594ea 0x2cfe61287a4965b 0x1e925a2cc8b0f49) (w 0x35143d24beb9b0a 0x322e6ad87a4984b 0x1e9237bc6f70f49 0x67c3d247c98f92))) (q (q (w 0x12c625887a4833f 0x1e92046c08d0f49 0x3743d241d183a2 0xa5614a87a481bb) (w 0x1e925cdcb9b0f49 0x22d43d24217842e 0x114e22987a4916b 0x1e92257c4af0f49)) (q (w 0x1b343d241d783ae 0x13ce27987a48d9b 0x1e920c1c1830f49 0x7643d245478a8e) (w 0x231e46387a483b3 0x1e92484c9090f49 0x15a43d2499f933e 0x6160c287a48ad3)))) (q (q (q (w 0x1e925f6cbed0f49 0xa243d247d78fae 0x25ae4b587a48513 0x1e92479c8f30f49) (w 0x324c3d24b6396c6 0x24fe49f87a49927 0x1e9216cc2d90f49 0x9a43d24bd397a6)) (q (w 0x59e0b387a484d3 0x1e9248bc9170f49 0x1cd43d249e193c2 0x1e9649887a48e6b) (w 0x24c6411856f103d 0x142268dc48b014d 0x189c334885907ce 0x22e65e288b89a47))) (q (q (w 0x34a643c884d073d 0x1c041cf83690d81 0x192c31588a70bae 0x21ac07f4d2f8c8e) (w 0xc1c3498b489a77 0x2b946dc4b498a2e 0x34fc2ed8db10522 0x370c5098a831b1e)) (q (w 0xb544154d3d8c4e 0x12ec08c4d3f9262 0x11fc223890e8977 0x2d1e30b8b46921f) (w 0x1a0262fc2b518bd 0x170c2ba86490502 0x186c239860108ea 0x3504360428186fe))))) (q (q (q (q (w 0x3604107464988ba 0x5245cc420f8b16 0x111c240837a9a8b 0x30f444c8dc486f7) (w 0x24026a4c1390e56 0x34c26a6c487088e 0x221c4f04b4b9696 0xcb434048879046)) (q (w 0x2fb404149e18cee 0x28240a282d707ae 0x1dc1ab826b004e 0x1b1a041c16d1732) (w 0x31b45414357859a 0x24ec27e81d51406 0x51450543d79216 0x18ec28c86769407))) (q (q (w 0xf0c3d44b998c2e 0xbcc3dc87b10f4e 0x222c13343c385de 0x34c63508b8897db) (w 0x353e55080eb17a5 0x15026a8c5fd04cd 0x54c51045418a2a 0x14c41e5889a9443)) (q (w 0xb7c41645318a2a 0xf142c7489b8c42 0x357e47b861c9ab7 0x8be11781450669) (w 0x29646b4cd510c45 0x35ae26b894294b3 0x35a400f857d00fd 0x24ba6bcc1111782)))) (q (q (q (w 0x37520fac1f503ee 0x7de3238c810c56 0x7d610881f50bbd 0x168a68ccd190a5d) (w 0x93c06f46538ca6 0x2bfc488827d0066 0x1bf44b086d302f2 0x356c6da46d385da)) (q (w 0x29740864d5b836e 0x154c0f3802694bb 0x350c52e402782d6 0x1f4c48a87c483cf) (w 0x2b4a3e0c7c70f82 0x97c1e388430be2 0x168c2a981510d8e 0x8cc20a43c780b6))) (q (q (w 0x17c453082ef077a 0x36b44858c3b1b4a 0x1ff42d3855f0442 0x8ce1e3882b105a) (w 0x201a177c2bf0ff9 0x154c0a882bf06ae 0x8cc177805b0b46 0x13143e087bb098a)) (q (w 0xd8c2bc83910f6e 0x9c0f38bcf075e 0xdf41f9800d0c0a 0xe9c2be857107ea) (w 0x332c430858106a6 0x79e24c8601088e 0x358458c805b0f6d 0x15f422381e70f5e)))))) (q (q (q (q (q (w 0xe9c1be800d179e 0xd4c66588610932 0x60c329826283cf 0x2f3c01381e702da) (w 0x18241d7837d001a 0x12642bc83a70c0a 0x60e1a98ccb10c2 0x60c1c780430219)) (q (w 0xd4c1d38571088e 0x60e66588610932 0x1eda0f3c4dd0c95 0xf2c27b42338afa) (w 0xdf61e685a285df 0xbba1c7c2110e49 0x15f43db87af00b6 0x111c0c1841d179e))) (q (q (w 0x105c6ac41838892 0x60c24c8900878f 0xf3667e852e8307 0x1faa224c90b1079) (w 0x196224cc94f133a 0x5e45a540438086 0x352c3dd455f81ae 0x19664fb8a2e8ca7)) (q (w 0x192c32385d31419 0xdc44eb84688e4b 0x472234c4ff0b52 0x1a3c5fb411d8a02) (w 0x1f1601786c28f83 0x2b3a3e3c86518d5 0x74c2ed47d38c1a 0x97e15e821d04be)))) (q (q (q (w 0x8742ed81d5063d 0x240628d894090c3 0x2cea48ac4e316ad 0x272a4a0c8c1144e) (w 0xf744f2494f8822 0x275e20285d8933b 0x41a506c48b1541 0xe3252ec06701d2)) (q (w 0x184424489f307f6 0x34546818dcc87f7 0x72419049f38b4e 0x14e42128a108393) (w 0x261a212c60108e6 0x19a437c85e90e42 0x7b46e649879666 0x36ec6ee4a1195ca))) (q (q (w 0xecc1fd4a6187ba 0xc443d43fb8ade 0x84c6ee4031925e 0x1d5c201858f0a4a) (w 0x1b8c37686bf0dfe 0x1b1c4c586db02b6 0x18fc2f586290c56 0x32020adc0cb0582)) (q (w 0x18fc0ad86c78bda 0x13c446c415b8582 0x1ebc37983a289e3 0x2ac16981188747) (w 0x111c23f84588157 0x35bc3ce805b0f2a 0x1a7c2778e530176 0x1e1c0ca83a28233))))) (q (q (q (q (w 0xa64692879c85a7 0x702169c2d30232 0x46416983a3832a 0x1b6e67787b685a7) (w 0xb4c06181190f59 0x11fc05287de8233 0x1e4a169c69f088e 0x1bce05d817382e6)) (q (w 0x16c3d7811905a5 0x5cc169cd6f0f6e 0xb4e16987ad0186 0x125446543a38746) (w 0xb4c0a4891b0746 0x2e6a08cc69f0232 0x1eda169c1190292 0x183c3d7805b0982))) (q (q (w 0x1eb466287ad0232 0xe8e30782648233 0x58c13544c184ae 0x4641698e388fbf) (w 0xb4e2d283fe8233 0xebc00e80890385 0x2263248700803b 0x293a189c2050625)) (q (w 0xffe44682750886 0x22617582e70111 0x2f4a446c36b1b35 0x12d45f88a7711ee) (w 0xbcc49a892e9197 0x94c366826491b3 0x1cbc20d83f08d9b 0x16c428383e887e3)))) (q (q (q (w 0x15cc3d143e990f2 0x24d64d086468ae7 0x1f1206ec0dd0f45 0xe861d0839b0022) (w 0x314090829f18fd 0x242c31c88d91166 0x48616682470c4e 0x2d0a14fc0cf1319)) (q (w 0x2d9c3f4463992be 0x236626e8b128f8b 0x20ca4afc4d70fd1 0x1faa16ac82705aa) (w 0x1e8a4c5c7e90006 0xecc27a498d824e 0x140c2044a77875e 0xb4425d8b3e8813))) (q (q (w 0x2a444668b2d001a 0x22d430784f68977 0xec6848bcd096e 0x3a45e0810d0292) (w 0x233454883cf090a 0x13dc1af84ba89ef 0x2b3e3d78aa19522 0x9aa569c68d1711)) (q (w 0x282438a4ae582da 0xabc010871589c6 0x1ee43d6801f1256 0x5245cd848b0222) (w 0x282656787af0f62 0x269e2458149134d 0x32589c75d0f45 0x6a2596ca09118e)))))))) (q (q (q (q (q (q (q (w 0x1e8c57581511a5e 0x20dc063875d04ce 0x138c485883d1416 0x2cb4157897703d6) (w 0x33d408388a10092 0xe8c3dc809d11de 0x269c40e800d04ae 0x224c56787af1412)) (q (w 0x28262b48658934f 0x183c25483d515d1 0x2ba62b487ec87ab 0x992596cb630cf1) (w 0x27b441e4b338c0e 0xb443dc84e31216 0x27b6157860f05ae 0x9ac19a81511621))) (q (q (w 0x1ac01c87a313da 0x98a4f6c1070092 0xe244f64b1182a2 0x1c024f6c0e9103a) (w 0x2d43608ae115d6 0x282c41b80c71677 0x7ac271890b107a 0xabc30789770f72)) (q (w 0x8e412a8262967f 0x68402f81510efe 0x2d2e10581791aba 0xcd45a588b90f45) (w 0x1fb44f68835167e 0x203c0748029145e 0x38f2014c81d1326 0x1824022847d0cde)))) (q (q (q (w 0x57c0eb8beb0a8e 0x22e419f8bc50386 0x11613680e900d6 0x5e413b824504c9) (w 0x11617280450f46 0x88c19f85e3106d 0xe40d4856b0416 0x41c599877f0092)) (q (w 0xe2430d80e914ba 0x11441a826b02a2 0x11441a85730052 0x2ccc2b540458052) (w 0x1e8a0ebc61b0712 0x88e024806b169e 0x11c1b18aff1319 0x98a1c4c1510446))) (q (q (w 0x1e8c0bc8277048a 0x75c41a83890312 0x244c102820303f6 0xa417280e9008a) (w 0x269c449802915d2 0x1122022c7af159e 0xb5c3dc830309c6 0xa402282af0c1e)) (q (w 0x2b3c3d7881d1126 0x122c5e04029934e 0x1ebc4d380290292 0x28a404787848053) (w 0x19c26e85290a4a 0x1c43c240458416 0x1494514808f001a 0x1eb2047c20b0a52))))) (q (q (q (q (w 0x23e047818989aa 0x23c0ebc93f0975 0x209a022ccf5008a 0xabc26e890b0e2a) (w 0x3400f892b0042 0x11427c8d0903ae 0x25bc3c2401f99ea 0x137448580459032)) (q (w 0x23e4958071055e 0x7ac57680c71a5d 0x994157897715c2 0x27412b84d5160a) (w 0xc5400688271032 0x1c143a485b483f7 0x17440d2822902f2 0xb9435481510cd2))) (q (q (w 0xabc19a833f04d6 0xc54582890b1156 0x82c32086210a42 0x6243d58acb0c4e) (w 0x12403f808b03f6 0x1e8c00f8485011e 0x7ee3048264811f 0xabc27c88b508fa)) (q (w 0x1140c4890b1452 0x40c04780670076 0x7e105801f090a 0x5143b9896f0f55) (w 0x111c46c401f803e 0x1dca047cb930a5e 0x185c320808f0826 0x51408081050f56)))) (q (q (q (w 0x6436f408f825a 0x25ac1578c770c96 0x388c25d87191016 0x29cc3da806700e2) (w 0x40e50584dd15c2 0xd8c072844f1531 0x10444a5800d0a4a 0x191c15782628313)) (q (w 0x9dc0a882450bda 0x1240f681ef034a 0x6245708aec83db 0xc54045806700e2) (w 0x22e58286170092 0xc54570896f15d9 0x260c1e641ef960a 0x40c0f6808b03de))) (q (q (w 0x233446c408b811e 0x22e320808b098a 0x7a047c1690605 0x11da00fc7a30116) (w 0x404006844f1322 0x185c26e89b3025a 0x7c036848d00ee 0x14a457083d68117)) (q (w 0x102409687b3162a 0x3426a8cf50966 0x12343b987bb0f5a 0x1b403d81d70116) (w 0x1ebc00f8077091a 0x12cc3d9401f8052 0x22e03b806d001a 0x544080c25704cd)))))) (q (q (q (q (q (w 0xef44a087ac8207 0x14bc31581d307ba 0x33f4323864b0a52 0x1c41578a9109ba) (w 0x32010c92b0042 0x69c0b880210206 0x863d180490352 0x13e430d8c9308f9)) (q (w 0x3a429785291c5a 0x137467e803b00ce 0x3574045802100ce 0x1243d181a902a2) (w 0x7e01487af003e 0x992010c1010019 0x1fdc485808b855e 0x343e28a0304ae))) (q (q (w 0x40e32084bb00fe 0x1c40ebc96f0ee9 0x1fdc30b818883db 0x1fc44b582af1216) (w 0x7b425d81030f8a 0x40e02486410fce 0x3ac0c4c569145d 0x1f9a081c10303db)) (q (w 0x19c01c88f303ae 0x1bea01cc10301d2 0x3ac4798a2f060a 0xe403b806d0f4e) (w 0x7e01487af003e 0x20a01cc2d702cd 0x1ebc47787af091a 0x7c3d7848d021a)))) (q (q (q (w 0x5143bd852e80db 0x2a843d64077825a 0xd042c382708107 0x9ac157897b0c96) (w 0x13543108a0b02da 0xb944ee80448207 0x91415782791216 0x13540b689c704d6)) (q (w 0x188429086410d52 0x242c0bc8a8c808b 0x9ac12282af04f6 0x40c022816d138e) (w 0x3a426a87a3001a 0x20c08380cd01ca 0x40e4c18c9a808b 0x4b40a28e350a5d))) (q (q (w 0x11604184d5008a 0x1b402281ed0f4d 0x7e01487af003e 0x11f427c84d70a49) (w 0x3407481070076 0x22d4304825702da 0x40c30783a304d6 0x1140968d56808b)) (q (w 0xa400f87b90206 0xc4c2ca40458f5e 0x34e419b87470796 0x10fc2c98b55117a) (w 0xa429080450d3a 0x114400f87b90c1e 0x1b634e82d8808b 0x5143078a5d12d5))))) (q (q (q (q (w 0x1ebc00f87b9008a 0x121427b8542808b 0x1ebc30787ad0107 0x27020b3c01f0f72) (w 0x15e43da816d89ae 0x1144d9812d028a 0x1163d7802902ce 0x12a431a83d50c71)) (q (w 0x1ee43078083008a 0xa429087af003e 0xcbc67c8680803f 0xc0c5b1847112ee) (w 0x58c03a8cc10fbe 0x394074800d0072 0x14a2022c2950c2e 0x1d74006408399fa))) (q (q (w 0x114083806b00ea 0x59e081852e808b 0x1140a28581025a 0x11622987b909ba) (w 0x13e40cf832904d5 0x1374505812d0a52 0x11425787b9024e 0x116014801f0f5e)) (q (w 0x2912093c57b003d 0x183c3ef800d01d2 0x135c3d6419f8982 0x59a0f6c35503af) (w 0x7b40b3c12d028a 0xcfa0cfc19f0b02 0xabc2ad416782ce 0x1aa40f688b902ce)))) (q (q (q (w 0x67c3dc86210a42 0x7c02281270b02 0x1edc00fc0290f5e 0x49e27b84ba808b) (w 0x51467a8bad177d 0x23640414167891e 0x43c68484f90107 0x49c67a800d01d2)) (q (w 0x7b612a82ac833f 0x7be08188d90a55 0xfc10487a50385 0x172c08b860903da) (w 0x30446838c1d08ea 0x7bc27c8c131872 0x12e42b786110afa 0x123c096812702ce))) (q (q (w 0x34074832d0666 0x2e2419886a3118e 0x59c25c848f033e 0x2dec1c6888a807f) (w 0x9842a985a3075e 0xcc44d9897d0c0e 0x1c01c8bc315ca 0x12e45c486a3007e)) (q (w 0x1ebc022856f091e 0x1a02014c0290a42 0x2b4c3db4039970a 0x7e00f87af0052) (w 0x11e2014c1451b2d 0x3a4086803b03f6 0x1163018264807f 0xc0c0e18a3f066d))))))) (q (q (q (q (q (w 0x1edc346811782d2 0x11445a826504aa 0x1a4408b412784d6 0x9541358045116a) (w 0xd4c279411784ca 0x2ce440e805f101e 0x59e00f81510006 0x20e32080831039)) (q (w 0x255c0cfc1830f55 0x7b6001808319fa 0x7b40b3c1670efd 0x5a418181c3045e) (w 0x99412a801f1916 0xbd43d1826b024e 0xc0c34084f90f6a 0x9ac02288b502d2))) (q (q (w 0x34d45d541ef822e 0x7ec0f787b883f7 0x2ce43c041ef916a 0x9ea0fdc0490446) (w 0x7ec02380cd0a6a 0x11840c1838b0f4e 0x1eb44b581510f46 0x172417a80030f6a)) (q (w 0x8bc2e28201040e 0x91400f826b0386 0x49c132825304aa 0x9ac0b481ef022e) (w 0x7a023c26b011e 0x1644443408f8e26 0x45e00f8931103a 0x22d408b8baf0f6d)))) (q (q (q (w 0x182c02387bb011e 0x208208bc7b9003e 0x23c08b8847175e 0x22d400f87b90c16) (w 0x7c2c886da811f 0x45c5dd87b6822f 0x49e2bf87a2822f 0x1ed43dd81170f61)) (q (w 0x14040f64117808e 0x235c0a287bb02ce 0xbd413287a304aa 0x45c31086a90f6a) (w 0x9ac00f808f0c82 0x4543db408f808e 0x9920b3c01f022f 0x11845e0810b0cfe))) (q (q (w 0x7b60478149003e 0x7b424a849f02cd 0x11846a5408f811e 0x2d8419a82e50f62) (w 0x11c13287bb04aa 0x7c047806d0f72 0x1ec467d8b5e80db 0x1b409681ed88c2)) (q (w 0x28ca023c01f008e 0x11402387b90d3a 0x9541324047811e 0x11c0a486a711ae) (w 0x59a023c26b011e 0x2f046a2800d1856 0x35e2036c49d0292 0x44403d806d0d4a))))) (q (q (q (q (w 0x1b60a4849d137a 0x1ee2b78a1f0f65 0x1eec03d8a4f107d 0x15dc3d6856f0876) (w 0x23ac3528c87019a 0x7c24f8c030f56 0x108404b407b80da 0x248c22d8c0511fa)) (q (w 0x8e44ee8203022e 0x118407a80a912ee 0x1ec02382d1003e 0x23e0a4810b1782) (w 0x1ec047849502cd 0x1ec08a8822811f 0x2f0403f4097803e 0x52467b8495127e))) (q (q (w 0x1ec3a2809680ff 0x23c03fc07f003e 0x1b403f408f80da 0x14dc00e83b480db) (w 0x1c403389a51636 0x1eb467b84951246 0x23c197806d0e8a 0xb4416b801f00f6)) (q (w 0x157200ec149008e 0x33dc24a875d127e 0x7400f86a5022e 0x127c35c8d6880cf) (w 0x1d7407a406d8292 0x2f04085801f08c2 0x45a03dc01d0292 0x1b400f807b092a)))) (q (q (q (w 0x7a00ec01d00ce 0x272a033c7b70006 0x19f427c87b10206 0xb44118823903fa) (w 0x1b616b830312ee 0x137403dc9430f69 0x4b430787b90f62 0x1b419e85770f56)) (q (w 0xc0c00e860f0f72 0x19e02382d700ce 0x19c00f84a10e89 0xe9422c808280cf) (w 0x345c28e8431097a 0x1b61d884f9185e 0x179c2a68d511659 0x280c2df8bef00da))) (q (q (w 0x7c23089770606 0x11c30787b905ae 0xb445b08067003a 0x2d7c3d84067808e) (w 0x1dcc26e83c680db 0x183c3dc87b50f62 0xb5c181833d028a 0x19e00e804700ce)) (w 0x183c3dc80d100d9 0x13e41688239003a 0x25dc03381fd0cfa 0x19e02382d70606))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,869299194304921649),(4,8523382169133892935827),(13,15503646772),(14,1013416031245508660),(15,106113140441140),(16,90168947146804),(17,116561655931021),(18,1121514519010779269),(19,1017921279536201861),(20,7969862718693315846279),(22,47832446869511),(24,34088551882759),(28,5172633493308243056726681073467526),(31,74356907868116821017157684),(33,9076694405056833142919),(34,16845865012),(35,106115489800244),(45,139102516093015),(49,255041945181172799619350069264),(50,563012080190693408),(51,9445881489759357050932),(57,7969916788280344584325),(59,524944913268338338224860201033),(61,1080917243057479712),(64,1207024624592855044),(66,34155733477830425617817632),(67,314474553005990649944881946668),(68,1480776852314290057359377903534084),(69,11945877556),(70,631422266007399368627960840216),(72,51839470476738916413341564617579412852138670348305148503709237252),(73,68726725247027),(76,53332622876737),(77,62871263855890825760309384),(80,391853303446970375),(82,9445872500154771898583),(83,77078097834465200302645448),(85,626463554084073225990867959955),(104,15033565217),(106,9408852905719624179910),(109,423386198628032519),(110,103366374359080),(112,3173083187703512612868),(126,66498853138067005710278681),(128,11007057972),(132,534838459649020275948580544521),(138,14228070487),(139,16644735063),(140,16980385985),(141,279803768539697356875224891396),(142,69827377766487),(143,1819489987813892140),(144,4686035992508094652434),(147,2039848),(148,6241656894),(157,34155475169369098644021280),(160,12885696545),(161,53332421566496),(166,4685981958108659130390),(173,309514329667054479149688594472),(175,95119098552372),(177,92919806599220),(178,69520835587228885514117270),(180,11611185204),(182,648580475258576928),(185,116558433525784),(191,495452588758982663),(192,4685936913317500477465),(193,14295834777),(194,1107991073731559476),(196,968380035038887988),(198,391843407506776071),(199,14227513369),(200,959377231817392261),(201,68723839148049),(202,1139534415212847257),(205,314474553079705560948094083081),(206,309514329667076999896604573728),(207,14295441480),(214,563017027187785773),(221,4648863265240792809516),(224,16980295892),(228,35738289020960),(229,1148557008099082294),(232,633902377621486702609304911924),(235,14227873885),(236,1148557009911996468),(237,900782054391398432),(239,9076811516241478590662),(240,1135012672032882740),(241,9445602264932789985425),(242,9445872513898734149806),(243,68726725287996),(246,1144037459043737632),(250,4169324478868675223593),(251,2535528999559530187260511503294468),(252,1148524020133937302),(263,309519165997400627436425879556),(267,8892344059559316553780),(274,68727060570129),(275,279807697290302658488111005712),(281,1646712),(289,14647106630235101274130),(292,68723436593188),(293,549493036447866899),(296,38388006963242141405921340),(297,12282388532),(298,12550823988),(299,12013690932),(302,1135011022429847605),(303,4169459592355054501933),(305,103366039732276),(307,11946721332),(308,103365100068916),(309,12617809972),(319,74357129229051205103542439),(320,77077544396112542662516937),(321,104465886920854),(324,139100167708724),(325,1107989974219931700),(326,4685968447310448222249),(329,33539064520726),(330,9445881489758484693044),(332,1139528367697231896),(333,14905478154053365456928),(334,106113677393944),(335,1751930493294796804),(336,1148556456263917743),(337,4990022472863264430258459691393032),(338,138001394286764),(340,1148541614467752086),(341,563017031214342189),(347,247727119650816006),(356,567522276753776686),(361,8191291231262276173935),(362,1144053407936053374),(363,106115557072948),(366,139100905906228),(367,9150665986597812772881),(369,103366375276596),(372,1148557009912258713),(375,1135030266232520913),(380,1432213955031851062),(382,106115690905654),(383,1783478785128718412),(384,4685981958111276490793),(385,140200686117036),(388,314474553079719074496963362862),(389,140200551833772),(390,9445881522745175892020),(391,109961364021320),(403,6752080350259691896919),(405,917576),(418,572025877320769606),(419,83568722632727),(420,572024227247915055),(421,178125984563269),(424,40878426381733310581670642744604803204),(426,959372834844647476),(427,68725651185700),(428,88859811125191751070040070),(429,1013427027905290373),(432,9408911456361728368806),(438,2287643987311497232388),(441,563017027993190445),(444,98531217821736868141146180),(445,1148536116775346377),(446,1135039063399211180),(448,7969961829224622252167),(451,65289927183391671882604654),(455,508963388110790697),(457,69827377725493),(458,123155503644757),(464,1842016232959148050),(468,4990042282926429514364092131991689),(469,9445881516150320717996),(470,224306412503116),(476,7969898769480768733329),(479,68727664648261),(480,4132561604457372418052),(481,572025328839942191),(483,62128917282833),(484,572019281593229374),(488,69827377741871),(489,56630687965263),(493,77077323008161510090875033),(497,4686022487208381456452),(498,35738289086496),(500,4686036001306335371334),(501,572019280922140745),(502,9445881502405955821775),(503,77380144857966263838302384),(504,2271867587300460226150969687719952),(507,9408807865323961368719),(509,1121520016971981000),(510,569519521387309359252769267859),(511,17115575196125202663735135928985116676),(522,4575283464424686731308),(524,33853944704252141176717328),(525,33853465129440271045066768),(526,123709689569481),(530,42540387359063845367267926364443574487),(531,1148557009375371469),(533,17593863946245),(534,216195324652363781),(535,77380144799411771630887057),(537,562985690569449504),(538,1080987069898621072),(539,1842034374364053553),(540,74357129228998971589320742),(542,53332421550148),(543,139104395731121),(546,14757823148216879308818),(558,17531453724441157293981700),(559,4612194978517299568672),(562,1148541613930717359),(564,508963389251969103),(570,999917878962077846),(573,118211795820677),(587,977347095474798616),(588,117659958190103),(593,572024230469156911),(594,38387195238940656766623769),(600,77380661434346623454306356),(602,12282265652),(604,1139547609352380569),(609,75566055071195379099189394),(611,37782363308677425270931460),(613,121502545084448),(615,1157564208629153856),(617,562985691106353184),(624,562985691710447648),(628,14610384306913283522592),(632,9445872508951267483836),(644,3542202753600629358668),(645,105785658358789363949223996),(646,4649007398023202455628),(659,2361467000100808409132),(664,77077323008161509956657305),(665,1148541614736023735),(670,77380661308244735986761873),(672,77380661308242536896782496),(673,7969961830873016877108),(677,9076770979995400216723),(680,508960088569323561),(684,123709488275652),(685,139646366089276),(687,4685936913316292403225),(691,9408960997608574746814),(692,106115691372596),(697,1892392),(710,139646366130236),(712,4685981958111478079561),(732,1153060607526371541),(739,7969961814378463568007),(743,292764215503224854),(746,1639371844329447468),(750,4612194960922965811241),(764,124807321936022),(773,8322211925),(775,139101174472756),(782,1148524020133707828),(791,4685909884021946785817),(792,37781071932996831668412441),(793,51132458672198),(795,35737685008401),(798,140204578439220),(799,563017030140862524),(804,8214556646256115929675977248096260),(806,68725852823612),(807,633902378359595187678180262087),(809,1144031961485680702),(811,436895898267099168),(812,968378385771298868),(816,122106193763040056035655730),(817,3800421132488084480022),(821,110621398517234025747955790),(824,9076667379610442629286),(825,963886881375723584),(830,1153061708313116862),(855,1117010369560707136),(857,88859848194340626935234600),(858,213856219611140),(859,216055242866692),(861,218254266122244),(862,103912238432348),(863,213858904293420),(864,222652312633348),(865,224851335888900),(866,247725470450524196),(867,563017579560869933),(868,631423777755140872551546732710),(869,3350797),(870,1148557005482696756),(871,77078356133924276428005582),(873,1416249785051858071799064795492179242675150872),(874,391853304319385607),(875,3350807),(876,1139543211641413805),(878,3350811),(880,1787976884513071108),(882,4649079440771954163756),(883,14905478154053029838880),(884,100065759371318),(886,3350821),(888,3252519),(889,14228324405),(890,9076798001594171539609),(891,1144049557564473396),(892,216057927548972),(894,217707194990636),(895,213861052039244),(896,222105241501740),(897,224854020571180),(899,105007722962976),(900,216060075294796),(901,11953868506118054551622),(902,3187007),(904,240189082819691435953056456774),(905,16979533911),(908,3252549),(909,3318085),(911,8523395679932774555780),(913,3252551),(914,37783101291039164658663484),(915,3318087),(917,222657145061452),(918,26643054691),(919,217709342736460),(920,508942495712141344),(921,26374619235),(922,9445881489757880590388),(923,436891499951816712),(924,3318097),(925,10847144917140509089798),(926,139104932864084),(927,139103322153080),(928,3318111),(929,65289853454939626171441202),(930,16643711061),(933,3285359),(934,1148541615004664012),(935,140202833862860),(940,131951596798005),(943,1148518522240204950),(944,62128917159968),(946,1148557009174143191),(947,14647106647829904506884),(948,14647138180724011745284),(949,5172633493306766826251792895574064),(950,824242854582960260),(951,100616656429108),(952,8855337958878606925848),(964,8485894127209840713753),(965,9445881522747122237628),(978,106114818875444),(990,572017632728301606),(991,1148557008301646014),(992,1148550411231813822),(993,8486403041664314974233),(995,5192928284428608723548177992163538),(996,8265010607926125445172),(997,3800421132488487018521),(998,572019281995743270),(999,9408852906269715611783),(1000,56629546967087),(1001,1148557009912316124),(1002,1787969185918369801),(1003,1017926228882333748),(1004,132501352529944),(1005,1148557008704118973),(1006,626472622134718654160500687036),(1008,562979093835259945),(1009,68725987065873),(1037,35738288988177),(1047,1121515609998917656),(1048,1139537157682937943),(1062,69827377619015),(1065,463922444504809545),(1066,69827377463329),(1067,972878135564640401),(1068,69827377741886),(1069,720660063086321799),(1070,309512213788597724866498904108),(1071,252568181091784311385539313736),(1072,508967235394977837),(1073,77077323026174809155838105),(1074,77380661434343326463181007),(1075,463909248217432086),(1076,463922444504735766),(1077,8523849761),(1078,572024230469492798),(1079,1153061708313116883),(1080,100065759117365),(1081,1153060609002791125),(1082,572017630178107414),(1083,423386197889835033),(1084,69827377635407),(1085,34088551882774),(1086,19647332212725034982252566),(1087,9408839395470833500310),(1088,1148557009912430812),(1089,1463717709329129476),(1090,1153060609405583580),(1092,1148557008704340161),(1094,633902377325933420680554405929),(1095,1139528367697477686),(1096,69521167687169556727668870),(1097,106113677860960),(1098,1148557009375428796),(1099,4685981958109330333737),(1100,35737148137504),(1101,72543444928324136981569553),(1102,29319956398883713002291204),(1103,123709488275589),(1104,977365238222078024),(1105,37783101318063511000547374),(1106,4169256924873794723846),(1107,4612240023311276949550),(1108,633902378470176563582182523068),(1109,572010485164662857),(1110,4058747614811174461495),(1111,4612194960923569856553),(1112,572013783632502857),(1113,32989040255012),(1115,3172948079714691497988),(1117,626473224678613065226743316512),(1119,1153060608666992819),(1120,3320765255823988736044),(1121,140754200305879),(1122,1153058408100192409),(1123,12617670708),(1124,968384434159108228),(1125,557139516568452740437769396276),(1126,120960709206169),(1127,1148522370866495638),(1128,572025878663061566),(1129,1139547609352544449),(1130,105007722922016),(1133,9076622334266440728708),(1134,37783101318059662709833774),(1135,562985691240636452),(1136,7822144650911939199040),(1137,140202699579596),(1138,212949263467218826628199448582),(1139,1139534415481462938),(1140,9335137992517187469517),(1141,140204444418241),(1142,463909248217456662),(1143,118207768879236),(1144,84122774044758),(1145,968374536339898420),(1146,824242854582861956),(1147,100615582834820),(1148,123709756711113),(1149,68727664812085),(1150,119861063303365),(1151,15089675365617135403014),(1152,1148557009107017943),(1153,508942496181854240),(1154,4685981937217938202656),(1155,508963389318750249),(1156,1148524020133584948),(1157,69827377725500),(1158,571992890495336480),(1159,8302025744948517314766),(1160,571992890495352870),(1162,68727664713793),(1163,7859002109165579575348),(1164,33854018585810625662386222),(1165,139103322218702),(1166,4685909891719199383577),(1167,38387195238940657437827113),(1168,118761685950597),(1169,123709756711065),(1170,140204713058492),(1171,3320792278522472734724),(1172,139100905914420),(1174,572010484829143110),(1175,34088551882790),(1177,1139547610023141430),(1178,7969952822020266737724),(1179,1035942826683719814),(1180,62129655373872),(1181,69827377856604),(1182,453124442385416930754709610566),(1185,508960090381426720),(1186,5172623587974540044265836049186988),(1187,37783101264002721608179737),(1188,508942494772543496),(1190,4169401049959085973529),(1191,4612194978517903646793),(1192,571992889958408224),(1193,30240126844950),(1194,563017031214399533),(1195,508960090515644448),(1196,83015275585544),(1197,69826370822199),(1198,4990022472863264961743147158880390),(1199,954863183070994486),(1200,33854018585804027250196524),(1201,117106310848599),(1202,4132561606655657492524),(1203,4132561614353581309996),(1204,11946795060),(1206,6752080344761731047497),(1207,68725986893841),(1208,508960089106333764),(1209,495452588020785190),(1210,328801260268757017),(1211,106115557081140),(1212,68725651431484),(1215,18135842874295424141901830),(1216,105559626096665),(1218,1139548159443697837),(1219,2576138397605417973879515526840364),(1220,572008833883758630),(1221,963886880704634934),(1222,11073388584),(1223,53332622934041),(1226,328793011515498503),(1227,9445818456958974992544),(1228,633893310382759229058416877628),(1229,121504423968819),(1230,1010196855121231822689615314988),(1231,9408979012556504358964),(1232,118761551708253),(1233,139103053717710),(1236,3800421132487614603289),(1237,108312969494662),(1238,222656809082886),(1239,9076811514592278274198),(1240,131954817900625),(1241,118210990178457),(1242,1148541614467260563),(1243,572025878663061551),(1244,14942425702990713929806),(1245,999917329071923353),(1247,1134986275296976928),(1249,508960090515800137),(1250,77379554490087315307290784),(1251,11946467380),(1252,138551351550127),(1254,9445746397715198877729),(1255,120960776314949),(1256,118761685950660),(1257,563012082338439233),(1258,328789163828887577),(1259,508967238280798281),(1260,495452589698629654),(1261,77380661425339424266764448),(1262,9445602264931716177972),(1263,436900846203641888),(1264,77078245480485829779923105),(1265,1764730585858719101101665677361156),(1266,123315045791160495952724012),(1267,572024230469492830),(1268,1153058410315129045),(1269,106115691372716),(1271,136904298913985),(1272,8523409190731657134287),(1273,572019281995890735),(1274,972895730301067411),(1275,118209782145156),(1276,9076694401208206639236),(1277,9408965501208202059959),(1278,136901412061238),(1279,1107994922022486151),(1280,12617965620),(1282,463922444504735782),(1283,495452588557656105),(1284,968380035038740532),(1285,1148550409083945012),(1286,8302034750498168823961),(1287,68727664713788),(1288,572017632728195119),(1289,69827377872990),(1290,77380661380305078804144288),(1291,59927746158624),(1292,118761551708325),(1293,563009333156831302),(1294,4169401060405856100425),(1296,490921499461754888),(1297,9445818439364641030196),(1298,1040437629077045423),(1299,37782363340203724858834988),(1301,1148524020133937318),(1302,9076811516241478590614),(1304,4648867771589668995111),(1305,1153060609606951100),(1306,8855473099851636269140),(1307,631416522429119541329473060934),(1308,572025879736934494),(1309,67625804152854),(1310,9408979020803646873652),(1312,77380587521267341637361870),(1313,68725986951193),(1315,563012082338439193),(1316,15053007084392475664460),(1317,77078356160951921304854741),(1318,138004548583588),(1319,463918595878494230),(1320,495452589698654246),(1321,463909248888594464),(1322,1108016912255041711),(1323,77380144799408472895103136),(1324,9445854497850688970804),(1325,9408852906269715611798),(1327,6752183940748373975134),(1328,508967237408383021),(1329,68726725124156),(1330,563003284903239712),(1331,563017030140936269),(1332,255033179546553311831286497284),(1333,1148557009375043636),(1334,1153061709319610556),(1335,9408947495607329104049),(1336,1121520016569147575),(1338,1121500773101920308),(1339,123160135106767),(1340,4169428067157797052452),(1341,9076798001594171441305),(1342,77380144799411771899838671),(1343,1751935993403334700),(1344,563012081197359145),(1345,69827377872958),(1346,1135007166018068534),(1347,77380661402831873436532908),(1348,1135033556780195901),(1349,1135017062092513341),(1350,139654150996070),(1351,1121500773102043188),(1352,118211795779737),(1353,66498778815166203975770182),(1354,4169401060404647960601),(1355,508960089106317320),(1357,1148557007630491841),(1358,1974392),(1359,1787959290313760772),(1361,69825498669118),(1362,2576175538829759720132764454305838),(1363,3800358072196287201305),(1364,19042611016973841802141704),(1365,508942496047636512),(1366,328784215422476295),(1367,212944427136656475319624056836),(1368,4990022472863264430258460295430169),(1369,549710667369639997507639894057),(1370,34088551653395),(1371,136903963369685),(1372,69825498669088),(1373,633902378470248625024578281678),(1374,1148540514956067020),(1375,4990005140187314409279372042436633),(1376,105007051874326),(1377,13221855373),(1378,463924642386993193),(1379,633902378470275652120437309614),(1380,27179294726),(1381,69822679752751),(1382,463901001746030614),(1384,77380439947316950446899353),(1386,508960090381459488),(1387,328785314934104086),(1388,175375997321260),(1389,4648867771589467684908),(1390,4648867771589669011500),(1391,68725651234869),(1392,8389361723),(1393,9408965508355497582782),(1395,118761551593619),(1397,68727060791341),(1399,2398324450103883145222),(1400,831929559901807477600748306448),(1401,1040453574143418569),(1402,1148557009375387855),(1403,980486292923918516938743005188),(1404,9408979020803647135934),(1405,1139542110049198132),(1406,9408924967160811806772),(1407,463909248687333417),(1408,990910679572848774),(1409,9445881520549575532763),(1410,68725651152941),(1411,68725651284027),(1412,56631425687559),(1413,572025876515315744),(1414,136904298897532),(1415,105007051849766),(1416,103366038814757),(1417,9865429032),(1418,563003285440143392),(1419,88859811125186252303917062),(1420,138553499295951),(1421,123709555384525),(1422,1157494381789184064),(1423,120960709206212),(1424,103908211408928),(1425,360328107062009881),(1426,572024229395554336),(1427,572025876515348512),(1428,247720521641435143),(1429,2751774725),(1431,972895727079120967),(1432,972895723387936791),(1434,9298167939327409692882),(1435,2068956826090948387987620001529860),(1437,37783101241495718117556228),(1438,1819489987478298665),(1440,9445602263833748308143),(1441,9408979025751449460929),(1442,64383048409793353588121652),(1443,9408839394920943370390),(1444,77077323008157111104757920),(1446,9408924967162288283820),(1448,67103352950408152362049574),(1449,77077323026178108227592345),(1450,1153060609002537147),(1452,1824027674583752780),(1453,11953868502269360668676),(1454,572019281995808830),(1457,16845668404),(1458,9076798001593969074199),(1460,508960090381426753),(1461,69827377504311),(1462,138001393885276),(1463,463924641380319239),(1464,1148538315999994006),(1465,463906499438460975),(1466,122610378350624),(1467,2089231806845254059076751080964100),(1468,9408979007059282010313),(1470,160532187676709),(1471,1148538315999994054),(1472,5172623582532897679568312717508646),(1473,4612235519709502054408),(1474,1076486768202145926),(1475,123709890928846),(1476,140754200223897),(1477,436900845800595473),(1478,8523368657784918974599),(1479,118209782268051),(1480,122602056712224),(1482,4685936901221664596009),(1483,140204444491929),(1484,1153061708313092311),(1486,8523395679932775022742),(1487,1139547610023387289),(1488,1013431426824708302),(1489,1148550411634352305),(1490,77077323021672859131453593),(1491,9076770962401871995015),(1492,1787975236655292420),(1495,9335174032858474356889),(1496,7969961814377993674887),(1497,77078356138419077612617814),(1498,4990042280206309504225034221305990),(1499,75264118746180302954217619),(1500,572019281996005438),(1501,2039880),(1502,495452590437032015),(1504,118757994471559),(1507,55313042283370591749333065),(1508,9408979023553500029150),(1509,9445881522749001416924),(1510,9076770979996407218326),(1512,21103786568223535939442643953273323524),(1514,572019281391935567),(1515,436884902009765913),(1516,2576175541549842782730036271595564),(1517,1892464),(1518,9445881505702342967468),(1519,9408965514402811355326),(1520,968374536339767428),(1521,1153061699789250623),(1522,7969961830873688367239),(1523,563000535318634528),(1524,77380661402831324217827543),(1526,8191327264457341829172),(1529,2039920),(1530,1139542655241158743),(1532,436901396831920160),(1533,14362288213),(1534,391835709717291015),(1535,4169401045560502591513),(1536,9076770979996205965462),(1538,118761551708365),(1539,9408879927867479834831),(1540,65289669010055928600780935),(1541,4686035998007800373303),(1542,4686022496006085025847),(1543,77380661380305078736838828),(1544,9076798002144061571207),(1545,8191327264457945718919),(1546,1121518367436087431),(1547,9076770979996205637767),(1548,40133852315665),(1549,633902378359608698477062373582),(1550,1130525566757953671),(1551,1245237),(1552,35738289143833),(1553,572025879736934462),(1554,12282011700),(1555,633902378359595188228338614447),(1556,69827377856565),(1558,571992890830938160),(1560,1819489987276906528),(1561,1144030862041358423),(1562,563017031214440493),(1563,1144031967324389497),(1564,9076798003793396162695),(1565,508967236401635369),(1566,53330676531260),(1567,4990042282019735149658621567631494),(1568,116011228913830),(1569,14363033721),(1570,1736757),(1571,104465886683271),(1572,1974344),(1573,1139537163924217958),(1574,314474552378625695109095997484),(1575,140204713058524),(1576,91816133935174),(1577,140204713124056),(1578,1153058410315030681),(1579,1148524020133838998),(1580,136903762042976),(1581,119860593467525),(1582,9408695262136654413956),(1583,1842040971433844782),(1584,40878142403238240929875604352962658329),(1585,423386197419933718),(1586,77380661434359820211380431),(1587,255035295166724126634533765124),(1588,40878142403238241520247975905333608473),(1590,38386715538020300621275180),(1591,38387564164811084083363872),(1592,4612235519709502054470),(1593,83569393803297),(1594,53332488618049),(1595,563003285440069692),(1596,69827377766453),(1597,563017029805056045),(1598,563012080190693401),(1600,563000534513369133),(1601,4612122915423690072104),(1602,4169401049959085973511),(1603,1153058408099946548),(1604,562985691509088288),(1606,631424986976139899957829845014),(1607,4611978786491718869033),(1608,1139534415213011097),(1609,14161313844),(1610,14430150857),(1611,1148557009375518910),(1612,9335178463332792803345),(1614,1153061705090981983),(1615,9261373532570748764310),(1616,631423777755100336306609701014),(1617,9445746381771072995481),(1618,2398351479399168286743),(1619,572025879535558743),(1620,68725986951200),(1621,309519165370229344977742381060),(1622,122606351818844),(1623,508960090381426713),(1624,423386197419933721),(1625,9408979015305484943553),(1626,4169455097550714748936),(1627,508960089911697440),(1628,1134976931260276789),(1629,9408979023553701093565),(1630,9445746396616225054880),(1631,6715186868710013722689),(1633,67103352950408151892246566),(1634,139103322169557),(1635,9445881518899099844731),(1636,636366469308212113727013699720),(1638,563012080190726176),(1639,4169459609948582846505),(1640,508960090381541455),(1641,47833453633555),(1642,138003206545604),(1643,4686036006805437079607),(1644,56628540219439),(1645,495452590436966473),(1646,9408979012556504359090),(1647,53331481927712),(1648,9408924968811555397777),(1649,1148554810687758552),(1650,4649011904371877331020),(1651,1148538315932745878),(1652,309510702373046268248740380676),(1653,47832447107091),(1654,563017029335531597),(1655,2039910),(1656,14905478154053499658272),(1657,1747425245675167748),(1659,1013427027099984008),(1662,9664471073),(1663,436896997912944672),(1664,9408852905719624155286),(1665,62127776063527),(1666,37480869867659605177909324),(1669,563003286044237856),(1670,563017029201076269),(1671,314470926228392185669124931588),(1672,38386900045993434027507756),(1673,123709689569425),(1676,64684910555972235048960032),(1677,631423777459965944126303174809),(1678,1144037465621504206),(1679,136904633532488),(1680,21761550277852453192908804),(1681,38388006891177951707627582),(1682,139104932864215),(1683,508967237542551600),(1684,572025877454987272),(1685,436896997912944708),(1686,68725987065921),(1688,1121528813467656345),(1689,495452587550908438),(1691,999917878961954963),(1693,572025873830690824),(1694,572025879736991852),(1695,9335088446873300566118),(1696,328789163828887559),(1699,968391028141875336),(1700,314466089750377500406322790441),(1702,123709488275657),(1703,67103352950431247005589556),(1704,16577232948),(1705,9076766458802244731033),(1706,463904850171043881),(1709,13429792697192867651637),(1710,463901001410486280),(1711,9408708772935536508980),(1713,463918595744276548),(1714,9445881521099398504638),(1715,391843405828792327),(1717,508960089911664672),(1718,51682885427219),(1719,139104932864213),(1720,342312608973602825),(1721,7969961814378463568008),(1722,391851654649405465),(1723,4685936913316963606569),(1725,436884902143983641),(1726,4685936903971114770473),(1729,68726725238869),(1731,1004372540053184550),(1732,463904850170945558),(1733,328789163828871193),(1734,1035941177416278183),(1735,69827377856572),(1736,4685981954812271992864),(1737,4686036006804967137335),(1738,38387564200843729929953321),(1740,2089231806845364757556692634509316),(1741,77380661294669605875671081),(1742,34088820334630),(1743,2576143337577404545406726624821264),(1744,3099395315889243996164),(1745,68725584339012),(1747,360328106927792153),(1748,283753167957860360),(1750,508942496182009897),(1751,860249655597301801),(1752,68726725271643),(1753,53330676514864),(1754,68726724976693),(1758,62129789599789),(1759,68725987065881),(1762,1819524072808636460),(1764,69517920537732896744988713),(1768,3800452665382795665449),(1771,56630687752199),(1774,62128782958640),(1775,8855473044871222468647),(1776,37936372719621),(1777,4362584112),(1781,572025877991931983),(1782,1148557009375469774),(1785,28715419661567706930397188),(1786,123151678365775),(1790,7969817686545534091396),(1791,572024230267854903),(1792,572010483352567863),(1793,463901001544704022),(1794,1892472),(1796,10773132748769539981316),(1801,1892424),(1802,9408695262138332397718),(1804,14905541230836763295776),(1805,222105711386670),(1808,436884902144081945),(1812,69825095983126),(1813,3221561349),(1815,123705863905296),(1816,138546988695614),(1817,1639378441399410732),(1820,1245269),(1822,139650796011693),(1825,864791188107345973),(1826,69823350923296),(1827,243207575561093124),(1830,563000536124137532),(1831,633902376145341804362129260566),(1832,10201341985),(1848,508966136890007593),(1850,807160482324201356930176049158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613720 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13743258cd11145 0x1fe00e87b080db 0x27743d882e50ca5 0x183c3dc801f08c2) (w 0x514033801d008e 0x1ee40f6801e8107 0x20c06880670c1e 0x1ed200ec047003a)) (q (w 0x183c3dc82af00da 0x25dc0f5801f00fe 0x1634023801d0d22 0x183c3dc82af00fe) (w 0x21e4549401d808e 0x309400640678a0e 0x20e45478a7501c6 0x7c40e89eb0006))) (q (q (w 0x1fe00e804705ae 0x1edc5478a7511e9 0x11c16b89eb184a 0x282c4134083803a) (w 0x2084195890b00ee 0xabc4bb81eb00da 0x183c3dc84dd003e 0x1fc0418003008e)) (q (w 0x29546464077803e 0x189430e8619019a 0x242c4bc86470f76 0xabc03fc4dd04a6) (w 0x1ee400f82d713d6 0x7402389770c1e 0x1c5c6fa86fe811f 0x7c228870b1526)))) (q (q (q (w 0x169c49e409780ee 0x203c1b58d5f107a 0x20d400f8c250306 0x94c03b8977144a) (w 0x1ee40478837003a 0x20f2047c0470c1e 0x1ee45158c41168a 0x1dc16b89eb0c1e)) (q (w 0x5bc00e8253008e 0xe740e683410346 0x106c6c7805f12ce 0x13142688067012e) (w 0x357c41e890b068a 0xabc41a836b184a 0x1ee425a81510f46 0x25dc51283550c1e))) (q (q (w 0xcac129804700ee 0x7c00e808f0ba2 0x1ee4157801f00fe 0x25dc16b89eb0c1e) (w 0x74203bc01d008e 0x33da03fc693052a 0x38c073800d122e 0x2c02047c077003a)) (q (w 0x1eb467b8495188e 0xabc25a8647098a 0x7c00182d713d6 0x189c0418077003a) (w 0x25e023860f0f72 0x52424a808f0215 0x25c413408f80ee 0x25dc512807f011e))))) (q (q (q (q (w 0x1dc0a480830006 0x7c023801d04a6 0x7e03587a2803b 0x2f7a023c0c90039) (w 0x2eda035c68d13b6 0x1de247856f01ca 0x205a041c4b90f71 0x16443d5408f8306)) (q (w 0x203c1b58a06812f 0x15dc3da85a7012e 0x20c58687a30f5e 0x1ee45d7860d0f76) (w 0x1fba054c56f0f66 0x1fc43f680d18b22 0x2a42bb87e70fee 0x20c3d7856f0afe))) (q (q (w 0x183434c88c5161a 0x1eb40c187b9175e 0x11c3d64083808e 0x1ec453887a68153) (w 0x27bc3d840f58152 0x60c528880e8207 0x24d20b3c1790b4e 0x27a419c82af0bf6)) (q (w 0x40c3d781670d4a 0x3d46aa82e5053a 0x2a424d801d01ee 0x15fc3d180830c4e) (w 0x3d463c808281eb 0x60c3f34083803a 0x2fcc0418cee81eb 0x40e16681e68107)))) (q (q (q (w 0x126c47580830f75 0x1b6442840838152 0x255c4b789eb1096 0x13e440c82831a3a) (w 0x26ec1c08c171802 0x1fdc3c2883d0c3e 0x1fd2054c0e90052 0x255c4b787f1084e)) (q (w 0x23243f687750fce 0x30041da84f918ae 0x2dc443f8c17179a 0x59e00680e90c2e) (w 0xb9418281e51c61 0x12fc3d38cc90506 0x300427c851f1a3a 0x59c0548c11182e))) (q (q (w 0x43c09681490052 0xa66a3800d01d2 0xa6014861f0f4d 0x7a2054c0e90219) (w 0x122c1ed41678476 0x73630c81848347 0x1e1a08bc1170f5d 0x31cc3d841d18262)) (q (w 0x127c245811683cb 0x1c43b94117892a 0x38c038c00d026a 0x4b40858bc10222) (w 0x74409c87b1022e 0x19e1b28066822f 0xc6449d85d31505 0x100429f8999098a)))))) (q (q (q (q (q (w 0xb943e64135825a 0x27dc479828b02de 0x187c366876f0f76 0x1e8c0458aaa83cf) (w 0x94c00d87b303ce 0x2eea045c7b9022e 0x35bc3dd87b11b22 0x70438987b703b2)) (q (w 0x1ee408b808b0f5e 0x79e4e389f68117 0x187c18a8253030a 0x15dc3db87130f5e) (w 0x22e3dc808b0f6a 0x223a0f6c69b09e1 0x342a0f7c7eb00b6 0x160c3d141fb8c9a))) (q (q (w 0x80e00e878683fb 0x34fa103c68b1605 0x17f413f42099896 0x8a630b8be88447) (w 0x29a117c61518c9 0x127c67140a78c2e 0x8e628d82808463 0x306a130c48b0a61)) (q (w 0x7404642658ade 0x9c631a8b42811b 0xff213cc2530ce1 0x1a3c607427f889e) (w 0xa5630b8d1a8503 0x353a156c613174d 0x7c450842d1803a 0xbd600e88ca85b3)))) (q (q (q (w 0xfa2182c6270691 0x17dc212431386e2 0x25a415280448653 0x8d43d140458c06) (w 0x8de11b87a2846b 0x1e8a0afc15f0f45 0x8f43d1422b8456 0x8fe11f87a2847b)) (q (w 0x1e8a152c57b0f45 0x15d43d1432d8b02 0x8b611687a2865f 0x1e8a0d7c1af0f45) (w 0x1f43d1407980f2 0x1d603a87a280fb 0x1e8a034c0690f45 0x58c3d1406f80de))) (q (q (w 0x6ae0d587a282c7 0x1e8a0c3c1870f45 0x6c43d1416182c2 0x62e0c587a28363) (w 0x65a0d9c1b30f45 0x6642c241978332 0xb7e2e882de8333 0xa2a198c24d0da5)) (q (w 0x28846c7428b8ad2 0x60c3fd43338596 0x19340ce433d8ff2 0x19aa19fc52f07ba) (w 0x1cec0aa8d8b0432 0x1da42f5836b18da 0x36c631846f10ee 0x1d6c39786f108d6))))) (q (q (q (q (w 0x36e06b8e290e12 0x2844ba80190d85 0xd640008b5a8143 0x118c3ea81810142) (w 0xeb42f984430876 0x38a439787190de2 0x2f82050c0db01ae 0x17941be415580ea)) (q (w 0xd2630f8d528433 0x15bc3cc80831001 0x7c0d588da86ab 0x16743ee41ab80ea) (w 0xdc62d489d686b3 0x1cbc38e84050e15 0x15c02887d50d86 0x16bc68880da86fb))) (q (q (w 0x335c2c4858b0576 0x1ed43d5890b1276 0x1eea15dc7a70f72 0x93433043818d26) (w 0x36c05083090e56 0x16b43d582bb09ca 0x1ed43dc8cd70b5e 0x1a9c1c087a71c52)) (q (w 0x28624c87af0d3e 0x1eec3dc80b30241 0x1a7c3c3801d0f5e 0x2863d386930142) (w 0x42a06dc07519ed 0x311c006412181c6 0x7c00642bb9bfa 0x36e06d81211bfa)))) (q (q (q (w 0x48607580750219 0x592054c01f0151 0x187c2238bcd1802 0x37f430f835082cb) (w 0x1fa407581210b8e 0xc263c9881d11c2 0x320b2c0eb02c9 0xab6304844b055a)) (q (w 0xa121a8c4470f8d 0x2e9c0f089c9032e 0x7430c82531402 0x17c45878ae283c3) (w 0x5e45038ac50b4a 0xe261af8a908703 0xe2e073818b18ad 0xa21d1cbb51799))) (q (q (w 0x111c3ff87ed0242 0x48618386588053 0xe1c27c816f16a1 0x11621c3c5a714be) (w 0x268c44243a59a3a 0xebe2238c111826 0xebc28f83f907dd 0x2d721d7c593087e)) (q (w 0x2aca1d8cbb9165e 0x296431143cd9b0e 0xf5e1f98d8c87ab 0xab625a82ad1431) (w 0xf6e4fc8be50019 0xe8a012c0250969 0xec5e643a3888e 0x7fc0cb43e9806e))))))) (q (q (q (q (q (q (w 0x96c0768b8f050e 0x65e61282ac81db 0x96414181870385 0x33920ffc75f0616) (w 0x22b454142838776 0x12d2043c36b010e 0x96c0fc4287931a 0x11b41f0846a83f3)) (q (w 0x92447f83ac855b 0x1b521ddc8dd0b12 0xeec39780011752 0x38c0fc40018b12) (w 0x1d40d8802083f3 0x9bc1ff4021803e 0x2cf408f8d9c8363 0x45c032426f842a))) (q (q (w 0x20dc2b6883480cb 0xfbe30b8cba8777 0xb5c4bb818704f1 0x24a41e58c2684f3) (w 0x18d42cb8a6d0caa 0xed42df8b988797 0x2bd430b83cb1252 0xfe606487fa87e7)) (q (w 0xfcc1f78c4f09d6 0x109c1fc43fd924a 0xfbc57a83fd076a 0x339a1f7c92507e6) (w 0x29c1c684a701ca 0x113428c863b0986 0x38f419b43f38766 0xf5c69b42db85b6)))) (q (q (q (w 0x55400683d793ea 0x41600f8075020a 0x32ca1fcc5791031 0x12c413143fd845e) (w 0x3244c6892907ff 0x5e44b94409862a 0x108657a8dec8837 0x109602f821f1ab9)) (q (w 0x1fea213c51314f9 0x246c5e544318232 0x8be28a8617045e 0x185c28a87cf187d) (w 0x52e0a587348877 0x16840b5835d1499 0x119402289e082d7 0x77c21d83f5138a))) (q (q (w 0x145430b844708fe 0x19f41fa843a808b 0x1454223847f03be 0xaec1ad83b486bb) (w 0x12540a481f91692 0xed215dc533060e 0x68e13081a3052a 0x3402130c0bb0f31)) (q (w 0xd8c2d280cd10de 0x5e46cd841b04fa 0x2e941da42958a2a 0xd6e24a814914ae) (w 0x112627385110a7d 0x3402225c59b0bcd 0x5ac00680ef0086 0x9fc30086030502))))) (q (q (q (q (w 0xed430c851513f6 0x10e29983070f82 0x36e24a814901b5 0x41a077c27901b9) (w 0x185c3d380eb0356 0x1fc44af8b68820f 0x6ae3f687e50fce 0x5bc23e83630ac5)) (q (w 0x15142fc83490cde 0x3ac30b86070c0a 0x96c2278cdc84f3 0x7c03a800c84b7) (w 0x88c49b809484ff 0x316c467851b07ee 0x3419083f305ca 0x7a40c582af0ca2))) (q (q (w 0x6fc0a782370366 0x1ac42cf8105025a 0x3ac0ff81610c42 0x35ac40140958046) (w 0x4b404a87fb0ff2 0x254064881c812b 0x167c0b0825b0aa6 0x3ac0ff86210d62)) (q (w 0x1e9c08387b304f2 0x25631086b10382 0x612082c15f05c5 0x58c133410781c6) (w 0x734073800d02bf 0x6ac1298619020e 0x1a40d94095812a 0x1b0467840698316)))) (q (q (q (w 0x25604a86f281cf 0x3720b0c2dd0209 0xc2c14281871252 0x2540b0c25302c2) (w 0x188435887a70c32 0x1ea409c83e4812b 0x7fc0de8ac705ca 0x25430b87a701d6)) (q (w 0x56a0c3c1c10f62 0x1eb43d587b909aa 0x56e3d881870f52 0x6ac06ec30d01b9) (w 0x7320c3c15b012a 0x56c3d3818b81d6 0x135468c882c82b7 0x45c3d887ad0006))) (q (q (w 0x1ee40ad86731316 0x61e379815b830e 0xcfc5ee82af0209 0x1ee426a852909f2) (w 0xeb2082c11704a6 0x4143d641ab886e 0x207206ec7a901ba 0x1e9c0c380dd072a)) (q (w 0x6ca04ac09502b6 0xb9c59040dd931a 0x17642c384150fba 0x131428683e714c2) (w 0x255c398852f0956 0x104400186210cae 0x56e32f81058272 0x19da0c3c7b50f72)))))) (q (q (q (q (q (w 0x13545b441bd96c6 0x1eb43d581870f6a 0x2563d887a9012a 0x1052073cab501cd) (w 0x16942ec8dbd078a 0xb9417382eb0d02 0x2e14239418789f2 0x19ec33e8601183a)) (q (w 0xa9404a41bf8c2e 0x4fc08b878c812b 0x73609687068383 0x2fb20f4cad905ed) (w 0x1b3c3b283f5131a 0x88e28a848b0f72 0x1efc3b282050811 0x81628a879f0d0e))) (q (q (w 0x1ee43df82e51841 0x26341ff4205840a 0xabc3dc85150d0e 0xc3d78223040a) (w 0x23c2102c0c9012a 0x38bc088810b00ea 0x1ed42458003044a 0x2cea04ac095040a)) (q (w 0x17b42f48b7316de 0x25471c40c7818e 0x2563d687a917f6 0x2bd42cc891b0cb9) (w 0xa9c47342058d1e 0x8142df83b50386 0x1efc3b28af503da 0x2520f6c2af0f72)))) (q (q (q (w 0x3ba023c047054a 0x11c71c40958c2e 0x3be1f787b8808f 0x331a102c1190f71) (w 0xabc16b86470606 0x11e02387ac8447 0x2a5a112c5a515c5 0x11ca008c0190022)) (q (w 0x152c00642378c02 0x11e196804684b7 0x2f5c173821d1b31 0x2fc39882471c42) (w 0x185c0b0421d827e 0x23041a58da282c3 0x14bc27483dd0e32 0x1cc465b8529199a))) (q (q (w 0x245213cc4d5160e 0xb42063c4e3018e 0x21742f042818a2a 0x50a153cd831272) (w 0x8a43c541438272 0xb4630786891536 0x11a17bc1330ec1 0x1a1c11740478ae6)) (q (w 0x29b428c84f4845f 0x1a243ed82711112 0xf2c5cc83b4861b 0x4ea1a4caf50d0a) (w 0x32dc26b809917f2 0xd8c64f867a8697 0x2b346cd82e5019a 0x32121f2c6171aaa))))) (q (q (q (q (w 0x253c3d543ef86de 0xe021f9c4f90f72 0x11dc23a860106c6 0x4445b43f78c2e) (w 0xfda1ffcacd07de 0x10de5668409819a 0x113634385410d9d 0x10140298369073d)) (q (w 0xc3618687a880a7 0xae41b4c62b0c7d 0x1aec56f86fc8573 0x114e0f28956889f) (w 0x45c07588d5119d 0x4143d5446384a6 0x118c3d3801d0cbe 0x3243dc80470442))) (q (q (w 0x9ec1278d20820b 0xfdc1c080cd005e 0x13e404c402f82f2 0x3574009802f0133) (w 0x88431a87b314f2 0x3dc082848d0722 0x326411084630f4e 0x3243dc8635008e)) (q (w 0x118c3d3402f8f62 0x41606480470442 0x56e3dc801d02b5 0xed403980990e3d) (w 0xdfc246823916fe 0x32643b9815b0f56 0xbc08287b90c6a 0x892017c7b10192)))) (q (q (q (w 0x5e413e8d3305ca 0x7401787a88133 0x1cc1da402f8192 0x123438f823916fe) (w 0x7ac20a407386fe 0x161c32d8a770b9a 0xb9457185a50bb6 0x226419182af0566)) (q (w 0x88409c87611556 0xbc1ca8635008e 0x14a42628358820b 0x2aac15783150c42) (w 0x13e447181e50f62 0x1ee4023802f020a 0x32416887a8820b 0xc3a082c7b9020a))) (q (q (w 0xabc45d84110ae2 0x884082802f1556 0xbc0f28635008e 0x1ee43d88105061a) (w 0x7cc58881a0805f 0x180c13c81058376 0xb9427c84110cf6 0xc8c294852f055e)) (q (w 0x185c32f8ccd1556 0x56e26a8b070442 0x83c15341eb8272 0xc5435881ea841f) (w 0x32401786410c42 0x743d441eb808e 0x7ae0f580c9044b 0x360c0bd804f1969)))))))) (q (q (q (q (q (q (q (w 0x304058850d19d2 0x1044230865f0f0e 0x14a4297840f080e 0x7ac72887b309aa) (w 0x1dda027c047005e 0x104420b87f900e6 0x74358815b0a5e 0x190402380c90c42)) (q (w 0x1ce027802f09aa 0x14bc20885710f21 0xbc027807309aa 0x33a459487a680e7) (w 0x101c20780c10162 0x1cc00d852f0822 0xbc26a80470192 0x45c3d34073809e))) (q (q (w 0x32409c82248163 0x1ce0398e5100e6 0x13c039857107e5 0x83a017c02f0c82) (w 0x2aac39882c5056a 0xbc3d8404f8442 0x122c14087a6805f 0x1132039c0c9005e)) (q (w 0x180406a40c1845e 0x1454476809906c6 0x35628a83f7019a 0x56e3d480c70f65) (w 0x1240d48071009d 0x1ee424589b5021e 0x1e110800f000e 0x2bac65580b50111)))) (q (q (q (w 0x1c06687ab09c6 0x1c7c110800f0f72 0x1cc06087b902b6 0x122c28a8047003a) (w 0x743d480c9005e 0x1efa003c9b30192 0x1ea440d89bf05ca 0x1c09681471c5e)) (q (w 0x11c01780c9003a 0x262003c7b51c72 0xd8c11b400f8812 0xbe30b8d9b001e) (w 0x26b2027c48b0501 0x3e413e40719652 0x275413780710636 0x121c06a407182f2))) (q (q (w 0x1eb40038bfa80e7 0x22626c8ad4800f 0x26616081391555 0x30612386c5056d) (w 0xa7c07d86e31c11 0x93456d40d59656 0x78a07cc27d04f6 0xa0c235415b860e)) (q (w 0x18a473889390c96 0xb1461a858b0bd6 0x10b40d3417b8442 0x78e6ee850a8353) (w 0xddc18c80611551 0x35b46698ddd03c6 0x8840bc817708ba 0x47c3a0872705ce))))) (q (q (q (q (w 0x1b020f1c0d702f6 0x78c67581a7005a 0x38ac06b817b023e 0x5ec715836d0442) (w 0x90a016c0d70442 0x2ecc3dc417b815a 0x28f457c81ee83c7 0x36cc3d841eb800e)) (q (w 0x22a444a41ef857e 0x1a140f58325055e 0x1c3d887b90272 0x3ba0f5c2e503de) (w 0x1ebc077c65f163a 0x7be003860b0ba2 0xe641e041eb83d6 0x69c21e8d830026))) (q (q (w 0xf740f9850d0342 0x2f9c58a85290376 0x2c1c3d381170a5e 0x11c00385d10cbe) (w 0x2fec0f5846109aa 0x2db419d420f8f62 0x1e32117cba31aca 0x288a11bc7e5003a)) (q (w 0x1c3488afd195a 0x3243d387a90473 0x7ac26a820f0487 0x54c63341eb8f62) (w 0x2b340bc802b0342 0x54e12380cb1aba 0x83e3d98c970f71 0xb94003804702a6)))) (q (q (q (w 0xf2c55e426f83d6 0x185c3428af915ea 0x9bc140c7b904f3 0x33ca137c2e5000e) (w 0x1754325428394fe 0x14ba14fc4d518ee 0xc6458a8529133a 0x29fc3818751053e)) (q (w 0xa9e26a82eb05ce 0x2f9a15bc56d0f65 0xa9e26a82a70272 0x7ac00385d104de) (w 0xa0c0e78db284df 0x5e40d0801302a6 0x1c30581e31aba 0x9bc0f5804705ca))) (q (q (w 0x7ac00385d1054e 0x22da0a9c1ef0027 0x2dc065802b0186 0x1f8422e8953034e) (w 0x32c12382b9016e 0x1bb45be86c48057 0x18ac3a887570d7e 0x1354323829f0bda)) (q (w 0x2c540258af08187 0x2d409186b50c92 0x57437186eb0e72 0x135451881a1034e) (w 0x9ea025c0c30522 0x12a061c24f013e 0x1ada015ce2b0056 0x5dc17d870f016a)))))) (q (q (q (q (q (w 0x38ac32581d30342 0xb3c0da81b709aa 0x174432f84610056 0x4c0f58047000e) (w 0x4e3d88bfb02a6 0x27dc4ea816f1c29 0x180c2bc816b102e 0x18ec50683b50f3e)) (q (w 0x19ec3fa83ab0c02 0x1a3c30b87bf0a2a 0xb9400387c1008e 0xae00187af0026) (w 0x12e19289cd0c8d 0xabc16082b50209 0xac023865f0096 0xed421486250c06))) (q (q (w 0x145430b867b0c76 0x4c17287c10d1e 0x10a015cbfb000e 0x1fd4403832b0722) (w 0xbe2021c0070ba2 0x19142c787510e1a 0x59a065c3b70ba2 0x15e452680238046)) (q (w 0x232082c59b0fca 0x236003878f02e6 0x283404680610655 0x6840d38151020a) (w 0xabc14881e903e6 0x1894300865f0196 0x1f0433d863b076a 0x2a1c33e85bb0086)))) (q (q (q (w 0x1efc34786170a2a 0x1c2e887af05ca 0x11c009802b0006 0x10e0b482628057) (w 0x10a402582af0582 0x189431d83b50f72 0x1454543867b0c06 0x1f0434786170f7e)) (q (w 0x12e17287af000e 0x10e40083e50085 0x166c3eb81690045 0x8ec19b40238af2) (w 0x11c50782af0086 0x19f42dd86250c06 0x145430b8a870cf6 0x1c34780030f5e))) (q (q (w 0x1ebc3df87b90087 0x4c001802b0096 0x1454543402b85ca 0x7143d7868f0c2e) (w 0xb9400980030056 0x4e41914013800e 0x12e00987b10057 0x8e43d340cb8f52)) (q (w 0x32c3d884d50192 0x1eca065c04b03de 0x1ee464b82791aaa 0xb1c0238013000e) (w 0x4160658013063e 0x16941b180cd1941 0x5e420d8aff04fa 0x355410741238c2e))))) (q (q (q (q (w 0x1c1408007008e 0xae405b845c82a7 0x8c1da40b7925e 0x19ec2de85ff0c76) (w 0x1a445a682230cfa 0x15b430b80071002 0xeec26a8e2b016e 0x11c00385d10246)) (q (w 0x4c065810502a6 0x155c1cb80908047 0x5e420d8aff07be 0x8ba048c0031aba) (w 0x2443d987a90d22 0x38ac2948525025a 0x1c2e8865f09aa 0xedc27c80470026))) (q (q (w 0x1ec428c851b076a 0x32c08281530046 0xc2c3d340238026 0x2c605883228123) (w 0x2c432f82fd0f51 0x3ba058c0230026 0x115205bc0070ba2 0x2d42f68ced1ae2)) (q (w 0x5e457f82770872 0x1c15b84d51aba 0x11c00980b70c2e 0x29bc200844a816b) (w 0x1ea429283b50606 0x19bc28d85190cea 0x2dc26a80b509f2 0x2c40118617000e)))) (q (q (q (w 0xc3d787b10096 0x2c612387e08047 0x2d632381d50c85 0x9dc0bc82b7000d) (w 0x7bc26a80b50bda 0x11c02580230026 0xc7a011c7b10196 0x8c009800703da)) (q (w 0x2fec009831f058e 0x3dc02782368097 0x2dc05e808c816f 0xc3d785150192) (w 0xada025c0230096 0x4c0258047052a 0x8c34780030f5e 0x33b44b24013800e))) (q (q (w 0x2dd462740238126 0x324140404b95f2 0xabc61e408d800e 0x1ee2049c7f5124a) (w 0xb94049830b14d6 0x32400387b1011a 0x2bc420189e4811b 0xa7c18e8b150a5e)) (q (w 0x1afc38187390ea2 0x24e26a8b070e02 0x174410682150f62 0x4c023821f000e) (w 0x1354121408d811a 0x1ebc3d8808d03de 0x12c3dc408d8006 0x1c6aa82e50636))))))) (q (q (q (q (q (q (w 0x12e3d980470026 0x24941a485bf1251 0x12c3dc80b78c2e 0x2343d88bfb000e) (w 0x834049404b83de 0x4c26a8b05043e 0x24e02380070ba2 0x17b42f9824d0045)) (q (w 0x2b6c56e83688047 0x5e466c802304ee 0x24c3d984d5160a 0x4c00385d10cbe) (w 0x23402587b1008e 0x12e2b680068047 0x108400340238046 0xc3d787b90046))) (q (q (w 0x1dd467086e8811b 0x24c0278e388127 0x1c009821f0192 0x1e02027c0470046) (w 0x1a3c670848b005e 0xbe28a8047000e 0xc5c1b38a271701 0xa546cd82e505ce)) (q (w 0x854106879902f2 0x1eca049c5150c2e 0x1c347809300e2 0x87c027802f011a) (w 0x1c60118013008e 0x2f43cc80730f21 0x4c10f802f00e2 0x15b40238023009e)))) (q (q (q (w 0x1ea2009cbfb000e 0x32428a87a715fa 0x8c00980030f5e 0xb94021402f800e) (w 0x1ebc046868f052a 0x8c00180070026 0x12c01787b3008e 0xb9c31840138f5a)) (q (w 0xfc2a1402385d6 0xbe24288cd0ca2 0x4e420889a10a5d 0x1fc43f687e50fce) (w 0xe201fc485088e 0x111c30b8a7b1822 0x3345604039890a 0x238c23b80390087))) (q (q (w 0x12142238617180a 0xbc023c6350026 0x185c31086b1007e 0x10c23b403f8026) (w 0x4c2238617037e 0x12e09c89568087 0x121402184f90f6a 0x1ea43d587b10026)) (q (w 0x6f2027c7a7007e 0x29ec60883f51356 0xf3c58988e3076a 0xfc0278a91119a) (w 0x12142238617014e 0xfe00981830026 0x2a544ca818701cd 0x1e1c008841112ae))))) (q (q (q (q (w 0x18d43208c730f6a 0x3662027c7b10c2e 0x2dcc15e82b1017e 0x203c4088791043a) (w 0x1ea402782471026 0x372027c03f10e2 0x82c2c387dd15f6 0x18842d28d270bb2)) (q (w 0x2612038c4c50822 0x1c4571809105ba 0x131427c82a30092 0x10440e08a9512ae) (w 0x1fb43f287e70f1a 0xfc22386170fe2 0x13e02780130c6a 0x1f742c383710109))) (q (q (w 0x12ac0c38321055e 0x18844ab852f098a 0x1c620886350c82 0x185c3cd879903ca) (w 0x1bc454f8b1680e7 0x36f408f86fd0d82 0xb9c17586810b4a 0x2cdc380408585ca)) (q (w 0x35ec0e486c10426 0x15c0428ab51c42 0x104403882a300a2 0x18d400984470c2e) (w 0x25645a34071827e 0x1ed2042c363072e 0x1ac4027807300e2 0x13e3d5803f0c42)))) (q (q (q (w 0x13e40f289b10a59 0x1ea43d8803f009e 0xfe01f8786809f 0x97c08f80af0d81) (w 0x39c172867d0b4a 0x4fc4ab84f9048e 0x1c6c1b3870a80e7 0x36f41e2811f0a1a)) (q (w 0xb9433e85a50bb2 0x23627c84ab0cbe 0x35ec36082130dcd 0x15c028813f156a) (w 0xf8438d870a80af 0x299461a850d023e 0x23433d88430c4a 0x1e9c038805705ca))) (q (q (w 0x255c25584f90546 0x114432f8a950822 0x4c223861708c2 0xfe01f813f009e) (w 0x1ed2027ccd91c35 0x1ea43d887ab007e 0x15e2408b78807f 0x2324006806f074d)) (q (w 0x11ec22b8ae705de 0xed41a78481088e 0x15c037c6b10452 0x4c310803f06f6) (w 0x1c64dd8786807f 0x12140b2408d8026 0x1e6c22987908123 0x32e046803e8127)))))) (q (q (q (q (q (w 0x62c1f481cd021d 0x224424280eb0122 0x24c073c6170026 0x1e5c01f80cb09f2) (w 0x582049c03f01ce 0x32e049803f0176 0x1434057836706f9 0xa8c3d987b914ca)) (q (w 0x255c4a184110956 0x111c30b84510cbe 0x1eac09f84610026 0x94c4b48bdc81cf) (w 0x32c35887b501ce 0xfe049803f0c42 0x1ed409f84f903b5 0x1ea43d88093007e))) (q (q (w 0x11e46a388c8807f 0x111c075807d0322 0x188403740938902 0x4c01f805706f6) (w 0x15e30b8a4a807f 0xb1c69684dd067d 0x32e1af8cd480df 0x39e6c6804108f9)) (q (w 0x1e344da889f0019 0x3be23f84470f9e 0xb9457186251269 0x111c16080ef10f6) (w 0xfd415480cd08fe 0x1ee4009861703be 0x4c0ef83f51792 0x41600980710c2e)))) (q (q (q (w 0x21ec17280cb15c5 0x22444da800d0fca 0x3343e781050f1e 0x111c21d83f50552) (w 0x185c00981df08fe 0x1e6c15787248197 0xd7c00689b504d2 0x116426289d1131a)) (q (w 0x416223847f0f9e 0x341cd89b50f21 0x27441a0835f020a 0x4c223847f0f9e) (w 0x57a082c7b90f66 0x32087c9f704a6 0x32c08241238712 0x77c1fa83631792))) (q (q (w 0x185c01f847f0876 0x2aea065c013088e 0x2a41c641058d12 0x1e7c0a9c48514f6) (w 0x21920aec617020a 0x1e343fa84850d12 0x2c644e7415f888e 0x121453d836312e2)) (q (w 0x20ec42488170f3e 0x4c30b815d1536 0x54c3c3415d8196 0x2cd20a9c6170026) (w 0xecc0098447090a 0x57432081530f0e 0x68c021878c82a7 0x4c0a9847f0d26))))) (q (q (q (q (w 0x10e00980710196 0x8d411583031289 0x363401d80dc80e3 0xdc06e403b871a) (w 0x39e01d847d01ce 0x8f4693843505a5 0xf401b80dd0416 0x185c1c2847d0082)) (q (w 0x80a01bc013088e 0x11201ec0cb0086 0x2ec01e40438d26 0x219c0be88a4808b) (w 0x32e40387f51086 0xdf413186290d79 0x3c404e8257131a 0xe7420680510196))) (q (q (w 0x33407b84510736 0x116426289d10682 0x1eac087844708fe 0xfd45e480450f6a) (w 0x10ec3e781df06c6 0x185c01f82a908fe 0xfe01e8013088e 0x32e18a81cb0fe9)) (q (w 0x11f41b180fb073d 0x4c2238617019a 0x39c4ae40dd8822 0x111c30b80710076) (w 0xc0c571403b8026 0x9ac5b183f505ae 0x34078816308fa 0x185c589803b006e)))) (q (q (q (w 0x10c01e80f7088e 0x1ec4009803f008a 0x4c01f80450086 0xfc02280950f6a) (w 0x116201bc32d0f56 0x111c2428c071346 0xde2b980368077 0x1ca01ec13900dd)) (q (w 0xfe008813f132a 0x1a241fe40438f52 0xb940b786c8808b 0x11f4066887b12a6) (w 0x111c30b85c30706 0x1143dc406f8026 0xec3c340458026 0x1c601e87a88077))) (q (q (w 0x36d202bc0570f71 0xda039c1b712ce 0x36bc3f24037854a 0x11c01c8e430fe2) (w 0xdc00987b90c6a 0x57c56688428073 0x33407b80391536 0x29ec1c6803708ee)) (q (w 0x111c30b84851822 0x29c59a40398026 0x19040098447090a 0xe600981830072) (w 0x185c5668b650701 0x20446678800808f 0x1a042d28047107e 0x111c30b863510e2))))))))) (q (q (q (q (q (q (q (q (w 0x25601c80370026 0x205c40386b1007d 0x18843cf87f51092 0x20045ff879881cf) (w 0x25402382e5107e 0x111c073863510e2 0x25601b80390026 0x1fb441a8635008d)) (q (w 0x2a6c08240479076 0x2b345b2894c81e3 0x1fd44218849102e 0x11c04a80f10f3e) (w 0xe400984470c2e 0x2643c74047806e 0x251c3f240958f36 0xfc40040998fe2))) (q (q (w 0x2641f2883f1022 0x20d201fc037012a 0x1ac401f87ed07ca 0x190401b80390c42) (w 0x1314227403f808e 0xe3c05f80fd015e 0xfbc2088a811562 0x1fc43f3878d0fde)) (q (w 0x5e40614099888e 0x1e6c3cc879107fe 0x2b3406e87aa8187 0x131456f40dd806e) (w 0x33443d8adb01fa 0xd8c55881f508fa 0x374408894d0822 0x4c22386170cbe)))) (q (q (q (w 0x37601b80b1062a 0x2ddc3a98d5b15bd 0x69c0678a9f19b2 0x204c0bc8acd00c2) (w 0x30c05f80dd107e 0x118404c82470162 0x1ec401b86170026 0xfe01c8047007e)) (q (w 0x1204438843704c1 0xdc0098039007e 0x1214490871e8073 0x2ac201fc0390026) (w 0x32c20887e5027e 0x185c3f887e70f1a 0xfc3c34047888e 0x26407e8ab08133))) (q (q (w 0x268c22386170822 0xe401b801300de 0xfc02380e70f56 0xe401b801315e6) (w 0x1ec43da8039008a 0x10c4a387f8808b 0x190431086b1012a 0x2bcc01f87a7008a)) (q (w 0x10e01c80370026 0x2cc38080530d81 0x13740818ae11146 0x2e0c1a64053859a) (w 0x5dc35a862b0e2e 0x21ec4a980af15b6 0x369c1b1847d019a 0x7d43c38061129a))))) (q (q (q (q (w 0x185c32f84110022 0x4c058844708a2 0x10c3d58315006e 0x2bcc01f87a7008a) (w 0x323a01cc0390026 0xe43da40238046 0x260455840398f62 0x2ec046403f8822)) (q (w 0x15c01cc0390087 0x248400640458026 0x185c37a406f81ca 0x1f6204ac013088e) (w 0xf43c7869107ca 0xe401b80950f1a 0x249c4ba4099808a 0x21453281fb0806))) (q (q (w 0xb0409f80bf1562 0x4c22384510c2e 0x1fe2057c7a9006e 0xdc05787e70046) (w 0x1e9c1f287b28047 0x8c2b68691006e 0x15e401c80450132 0x8e3d880430072)) (q (w 0x25c43f8800f107d 0x29ec54883630682 0xdc30b8013090a 0x3e3dc86350f0e) (w 0x2ac406a84111bbd 0x4c223861715ae 0x3dc0238133006e 0xdc0118013001e)))) (q (q (q (w 0x4c01d87b8801f 0x4fc5948aee8073 0x4cc558403b806e 0x11c01d88030822) (w 0x185c007803901ee 0x15c01b8013088e 0x28da007c7ab0026 0x21406682890616)) (q (w 0x45c2a28ab101fe 0x2124401883f133e 0x1e1c030801b007e 0x4c4dd84470c2e) (w 0x4c02b803704a6 0xa4444c81ba8073 0x2aac1108d7b120e 0x45c40985451022))) (q (q (w 0x1e4451e899f0036 0x26ec01c88170ff2 0x111c32f800f04da 0x3e01180370026) (w 0x325400782710f71 0x2e46d0400f8026 0x2ca404280cf12ea 0x185c5588ad70e6e)) (q (w 0x184009844708a2 0x1c40074039806e 0xe201dc0230406 0xe601d87a70266) (w 0x1eaa01dc0e50245 0x271c09040398072 0x325401c825300e2 0x1ec40118013001e)))))) (q (q (q (q (q (w 0x8e4ca8ac8801f 0x3a01ccaad01c1 0x116201fc01301de 0x2543cc89f1170e) (w 0x4c007847f088e 0x3c23f803f086e 0x156201fc0370026 0xdc01f89750682)) (q (w 0x185c00781df06c6 0x18f41c0403f8026 0x27c407780950f32 0xd8c4e8834112ea) (w 0x11642738c05076a 0x111c23f861703be 0x4c01b800f007e 0x746cd87988087))) (q (q (w 0x25d407780430d26 0x139c1da834113e2 0xfc22c8c0513a2 0xd8c23f8447006e) (w 0x4c30b800f03be 0x27c44768810807f 0xfc3f38459170e 0x11fc2238d4d006e)) (q (w 0x77c1b182a9019a 0x234009800f0c2e 0x25d41a0845a807f 0x11fc01b8447007e) (w 0x4c30b81df06c6 0x3c6a687ab001e 0x23f458f400f8026 0xfe03c8110806f)))) (q (q (q (w 0x10e242812d19fa 0x11622384851809 0x146c28c83b50026 0xda023c787001e) (w 0x11c0998529098a 0x146428d84f90026 0x3c28a87b1001e 0x209a01bc7bb001f)) (q (w 0x142ef404789ae 0x22ba002c2e50cca 0xf8a02bcc3b0dca 0x55c4b3871b069a) (w 0x36d46ad82490eaa 0x132426c8627036e 0x2360f88960810b 0x25644089010fa5))) (q (q (w 0x1ed204cc1270f6d 0x1edc2bb80990aa2 0xfb41948264815f 0x1a2c10385150a72) (w 0x131455b87ac817f 0x32e05787b08187 0x2c07640cf9a4a 0x1422005c6110ade)) (q (w 0x1ed41108a391bba 0x3762b784610f66 0x1eec244856f017d 0x1334262857701ba) (w 0x2bc06787b909be 0x2be09380cb0186 0x2e543f680eb070d 0x2be05787b6817f))))) (q (q (q (q (w 0x23a405284270769 0x131455b40a58d36 0x30e3db87b103ae 0x32e2878513121d) (w 0x1e4a067c4e30f59 0x2adc06740dd89c6 0x1edc26281190f72 0x2be05787a90186)) (q (w 0x444085807511dd 0x30e353899680eb 0x292067c0830f51 0x29623f84ef0196) (w 0x91c05980c5155d 0x39e10081b281cb 0x3b63d58caf0f0d 0x3be0ba82d9034d))) (q (q (w 0x2bc62c80ed0f69 0x4cc63040ed8f6e 0x63c22384110c22 0x29c341835081e3) (w 0x1e1c07887b4814f 0x1eac07687b70132 0x144c5d080ca81db 0x13bc1c987b88197)) (q (w 0x2ec3d08797156e 0x63c3db80ed015e 0x3b43d840f18f0e 0x3b434588c281db) (w 0x3002076c7b701e2 0x1eea078c00d01d2 0x3f60678cef172a 0x4162088c75019d)))) (q (q (q (w 0x20d43ff80bf1079 0x15bc041848f020a 0x3b407e8098817f 0x24cc65c40fd8f6e) (w 0x43e06589ba820b 0xb04090c12d1555 0x3ac5cf87b90216 0x123c07e81050fee)) (q (w 0x3b404c80bf019e 0x2fe3da80af0f6e 0x3f60678b690f61 0x1ed407e868b1711) (w 0x1edc07680af017e 0x2be3db857d0f56 0x2ba05fc0d306e9 0x2fca057c7b70aee))) (q (q (w 0xf4429340d38ba2 0x56a076c50510b2 0x119c38840fd8482 0x48e370836c820b) (w 0x154a0a9c6e10df9 0x23f422b8605035e 0x218c5a98cbd0432 0x9fa0abc2350292)) (q (w 0x1d3c21740e381c6 0x51c347849514ae 0x33bc04b87b482b7 0x2bc3d787b10f76) (w 0x16443fc40978f6e 0x1ed20aec8031002 0x1f4a0afccef0b22 0x10445c884110996))))))) (q (q (q (q (q (q (w 0x39443da80970f6e 0x33c3db41618f56 0x99462a8a76819f 0x18d4341860d0fa6) (w 0x58c27c804a82c7 0x1edc0b08097019e 0x12e3d887ab0f6a 0x412067c0af0f5d)) (q (w 0x32432589c30b12 0xb3426e81271c06 0x104412380bb0f3e 0x201a082c56f04c2) (w 0x58620880831952 0x1edc0b089d30f71 0x502082c7b7020a 0x41409987870106))) (q (q (w 0x4163db804b019e 0xbac17380c502a5 0x5e4701892f0162 0x1e6c0418803024e) (w 0x41441f88490176 0x15bc02580cf048e 0x31d43f240cf8f6e 0x1374523878d0106)) (q (w 0x33c3f887f50822 0x1e7a067c04b0f6e 0x41620880bb1952 0xc1c4e184f900d5) (w 0x4e43cf878f09ba 0x1d64082812d0266 0x12c06787b7012e 0x32a402587b880d7)))) (q (q (q (w 0x1ac04181410822 0x1ec43d587b50f6e 0x1ae07a878c8097 0x12a04bc1830f3d) (w 0x20c3c3404b8466 0x33e08c88028107 0x1ea405d80830f6d 0x20e04187a8820b)) (q (w 0x1edc3dc860b0e79 0x1eea0a9c0af0f5e 0x3144f14161972e 0xafc12387e10166) (w 0x13b43a68ad082c7 0x124c0a3853d1a26 0x64c3ba41658d16 0x1e343fb820702ca))) (q (q (w 0x31146778cbf02c6 0x12c3db8153024e 0x2bc05d87af020a 0x29040908cbc8177) (w 0x49c24984ef0b72 0x1ee430586970f5a 0x1edc05787af057e 0xfe0a3803e815f)) (q (w 0x48615f88551555 0x54e15f81d11555 0x64c3c2814710ad 0x124c0908153172e) (w 0x2643db80c90f5a 0x41402580bb015e 0x25c40b404b8f6a 0x1edc069804a812f))))) (q (q (q (q (w 0x16b428186668097 0x2e2c27c82a2815f 0x104455f89568177 0x8446d484a281a7) (w 0xde41d08728820b 0x54e2208ce4828f 0x5961b284051645 0x59e1b58e4f10d1)) (q (w 0x2a0400881f500a5 0x132450e40118822 0x5600a892680a7 0x8143d4416b873e) (w 0x5de08c87a882e7 0x2d6a0c3c4311049 0x1d9c1ce418b86de 0x2d6a0c7c9270e5e))) (q (q (w 0x15cc3d941919106 0x3ee07d81908327 0x31320c8c1190f3d 0x66c5c181051a22) (w 0x11ba082c6270556 0xe5c723846d02a6 0x10340f981a71a82 0x177402b81bb080a)) (q (w 0x15e1108e2b115e 0x27643e8809f0001 0x22c42d38c231a7a 0xdac025800307d6) (w 0x4f420980ba82a7 0x4f601b87ae8177 0x66e3f5800f0fed 0x68e422800f1055)))) (q (q (q (w 0x69e404800f0ff9 0x20f202ec05d0175 0x62a05dc829001e 0x1bf438d86c10faa) (w 0x1445ad418b8e02 0x1b8c37586b50e36 0x6be22285f480a3 0x2ae45ac89df0e55)) (q (w 0x6de09c81b599be 0x131c66d83e710a5 0x56431985e90bd6 0x22cc06c8c81035a) (w 0xb2c1b582471bae 0x1cac6e2812881b3 0xc4c1a288b11216 0xe6a0acc2c106d6))) (q (q (w 0x6f620584d91c9a 0x7163138d0d1259 0x91c06c8a3b0359 0x21456f40d986d6) (w 0x12c00189b70e02 0x17c07788c0810b 0x2141a283f100e6 0x22c418983450e56)) (q (w 0x1ce1b5804b0006 0x25943858a1b1491 0x1c741b5804b0006 0xb340de40858e06) (w 0x2812042c36b010a 0xfc20d6ca51193a 0x1cc19981c500be 0xc4588313068a)))))) (q (q (q (q (q (w 0x1eaa039c36b0096 0x3c42541c59a9a 0x353441041c9905a 0x30044d141cb9026) (w 0x73e00982d4839b 0x16cc0ba83c30f79 0x19b42f48bbc83a7 0x7561768dff130e)) (q (w 0x75e406800f1031 0x76e27f83d30a59 0x1eaa0efc6c718f5 0x1eea0f1c7b3065e) (w 0x2f546f541e98026 0x2cc450341eb8a0e 0x30a0f6c301159a 0x3dc07241ef8292))) (q (q (w 0xc61768031183e 0x39660f80db0f51 0x42c60f41f18f4e 0x80664187b883eb) (w 0x81624284471739 0x1ea103c183183d 0x1ee3d58459098a 0x319c0fb81b10251)) (q (w 0x91c5b980d91bae 0x1eac46f80170582 0x16c3dc81930f52 0x16c10041298096) (w 0x55c40c41b18096 0x29a464080d9098a 0x22cc147809d002e 0x8d4157825d04fe)))) (q (q (q (w 0xb94651833919ee 0x12c02d824710f6 0x52424a81f5019a 0xb940b34017983e) (w 0x5c428881710f6 0x12540fa80cd0142 0x6c40c987b10292 0x9b460f805b0252)) (q (w 0x307c0c187af0096 0x44407181f4802f 0x1341ce409d983e 0x1d0c059834112fe) (w 0x294c3b981bb052e 0x27409684d30642 0xb041b587a7007e 0x1ec43d58c1f092a))) (q (q (w 0x5c3d4819300e2 0x60c025805b0f72 0x5c3d3404d983e 0x16946288360802f) (w 0x293c4ec84f90bde 0x3343d5836b10d2 0x9a038c193060e 0x1c40ff85f906be)) (q (w 0x7e4183827f001a 0x40a013cc1f0716 0x11a44b8816b0b12 0x212c1b580530822) (w 0xa9401388451032 0x36c3d884510ae6 0x1ee460f804d002e 0x307c0c1804b00b6))))) (q (q (q (q (w 0x36404340178f5e 0x1363f287f9004f 0x285a038c19316d6 0x1f9c6c7815910d6) (w 0x64c02682c100e2 0x12c02d87b9002e 0x1bbc4588708809b 0xdac2d883450d66)) (q (w 0x320c3f787e71426 0x1eaa038c5730a02 0x64c3d881f1004e 0x13418a801700e2) (w 0x60c025805b0f72 0x2f1c3d54027983e 0x1dcc10d8158809b 0xfc07283250f56))) (q (q (w 0x125404e82cd025a 0x64c02687b1183e 0x307c0c18027002e 0x5e025805b0f72) (w 0x1eba013c1370369 0x1ebc0258115002e 0xfe0258037002f 0x1e9a026c1831031)) (q (w 0xc43d4407196d6 0x1e9c00b8461007e 0xc62308030807f 0x26a043c2071889) (w 0x104c561877300f2 0x1a7429782db0802 0x10c03d84c5047e 0x1ee43d5845913a2)))) (q (q (q (w 0x21c6228485088e 0x307c01f8017001e 0x5c01b8c790096 0x122c3d840438096) (w 0x224c03a801680f3 0x5c60f8079183e 0x43201fc03f0086 0xfc075848d00fa)) (q (w 0x1a2021c017183e 0xc440a7822d0a9e 0x27fc68e825908ae 0x2444dd8bcd1802) (w 0x121422381f51122 0x3c2b98521188a 0xfc075861f0096 0x9fa034c017183e))) (q (q (w 0x3ac30f85730752 0x1d600b8c1f007e 0x307c01f80eb0219 0x1a43d8407b802e) (w 0x1d403d40918086 0x1a403c80430122 0x10e00b8c1f0086 0x7f43da816d0f59)) (q (w 0x187c04983b919fa 0x5c01f8c1f01d6 0x2a444840698086 0x307c034c069188a) (w 0x1e601f80170ae6 0x3dc01480c90611 0x20dc0fe831504da 0xfc00b8c1f0ae6)))))))) (q (q (q (q (q (q (w 0xf5c0aa40298086 0x7f40148bb104fe 0x1e40c98387106e 0x307c01f80eb0ae6) (w 0x1f403a4029802e 0x5c60f81491ae6 0x20f2021c043007e 0x307c021802900d2)) (q (w 0x12c00b800f0ae6 0x12146224029807e 0x307c00b8029007f 0x1ea401887a6802f) (w 0xa60258461027a 0x111c025800f0749 0x187c07584471802 0x31140148c1f1376))) (q (q (w 0xa401f8c1e8053 0xc603887b88053 0x1eb407589af021d 0x122c018861f0192) (w 0x5a018cc1f0052 0x331462240438c6e 0x118409e80290062 0x5a014c7a90096)) (q (w 0x28ca018c5a703da 0x342fb85fd0156 0x3341d789210746 0x12c0078017159a) (w 0x21cc60f8447032a 0x1ecc04380290d3a 0x307c3dc8c45090a 0x31e40f787b080d3)))) (q (q (q (w 0x31140348029183e 0x1a60258461027a 0x1a43d980310f69 0x118409e8c1f007e) (w 0x812018c7a70096 0x111c30d8c01074a 0xec60f403f890a 0x12c007803e8077)) (q (w 0x2e3401d8c1f0062 0x307c2428031088e 0x26bc065403b8a42 0x186c10287b1007f) (w 0xec60f84850062 0xc42238b8d00de 0xc66228c1f090a 0x111c4dd8c010749))) (q (q (w 0x3114075861f090a 0x12c0078c1f0a42 0x42a01dc7b10062 0xa401d81490916) (w 0xa660f803101d6 0x12c018c9630f5d 0x2dac3fe403b8052 0x1a6025813d0052)) (q (w 0x1a43d48163002d 0x1eba034c7a70076 0x67c60f40298052 0x6f4233852480df) (w 0x1d5c4a9858f077a 0x31456f86c308ba 0x137416681030166 0x91c0c680b100de))))) (q (q (q (q (w 0x67a038c029002e 0x307c00b80710022 0x1b6166806c8023 0x13442728d29031d) (w 0x2cc062890b0212 0x63460f82cd0182 0x11440378017048e 0x443d884950292)) (q (w 0xd6a038c029183e 0x52435387bb142a 0x1ec43da8c1f092a 0xec03480710022) (w 0x1d635d8af680e3 0xd9403a858914c5 0x424361871d16b6 0xb3406080b3018a))) (q (q (w 0x6340a48451033e 0x5c03882470052 0x1a400887b1092a 0x463d3803b183e) (w 0x12c00881150051 0x1a60a288568023 0x285452b84490769 0x2d241ad40718d1e)) (q (w 0x3dc01e809680f3 0x12c014805b183e 0x16c0478c1e80f7 0x106203ec04b0052) (w 0x1f8c292878107a6 0x3f433d8d6509f2 0xcf430c8691060e 0x23ec0ef804d0c4a)))) (q (q (q (w 0x1f426e810318f2 0xc0088c1f0f6a 0x1f603d804b0052 0x148c08980810255) (w 0x1dac42f86dd0d96 0x241c1d68619060e 0x18942f486290422 0x3140598589009a)) (q (w 0x334456f83c712f2 0x31e447d806d067a 0xec16684dd0206 0xc008807b00fa) (w 0xa460f87b1002e 0xd3436a407b8096 0x1c6406280b30d86 0x337c67f83ad0e5e))) (q (q (w 0x5c00181430272 0x1ec02580290f62 0x2140ba856280fb 0x15b4400808186d6) (w 0x2b7c0ef807b1006 0x1ec426e88fb0bd2 0xa402d8807002e 0x1d2043c07d0096)) (q (w 0x162468182111a82 0x1b6208806d19a2 0x40c06280b3010e 0x5c40382cd09ba) (w 0x12c01487b100b6 0x21203ac07d00f6 0xc1c3c081ad02ea 0x443c2856d0d22)))))) (q (q (q (q (w 0x1ec4b78c7900ea 0x1ec426e8adf03be 0x1f601480170076 0x20600b80810051) (w 0x1f4546869101f9 0x20463c80750022 0x77c56f88fb0bd2 0x1ec403d803b09ba)) (q (w 0x216c62e407d983e 0xc1c2a9835f11ee 0x1e0c4258549028a 0x1d4040807d107e) (w 0x1ec4b78c790022 0x40c2c38adf03be 0xd5c0a888fb0bd2 0xec60f87b109ba))) (q (q (w 0x40c06280b300da 0x1ec01d82cd09ba 0x1b601480170f62 0x49444c8b2712c9) (w 0x30a4485830509ca 0x5a03ac2cd002e 0x1d43dd407b8242 0x10c3b940758076)) (q (w 0x307c036807502b6 0x1bc03982b68087 0x1ce01480170076 0xe742f983410e85) (w 0x1b424a836b10a6 0xb34014806f183e 0x1ce03987ba80eb 0x13e43a1899b0a71)))) (q (q (w 0xe7c03a83410802 0x1ddc1b5805f073a 0x1b424a80171002 0xb34014806f183e) (w 0x12540a4807880bf 0x17a03ac68f183e 0x1a3c0ad80750ada 0x1b4008804300e6)) (q (w 0x10e3da803b183e 0x307c07b8adf00ad 0x1b4290801104da 0x1ec0378029002e) (w 0x2aac09280430076 0x5c01d82cd0086 0xaf 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1393950400650569285392232411904550659040813074),(1,8120885333),(2,477901680581208796550788677695),(3,140203840405625),(4,8523382169133892935827),(5,1121514516997365801),(7,17114521721),(8,1490997),(9,17114497145),(10,3320792278522472734729),(11,434216),(13,15503646772),(14,12953264180),(15,84121834545192),(16,84121833865256),(17,1823997984950714393),(18,9187446939737511731252),(19,1824027674583572497),(20,704565),(21,53330676531248),(22,2555893129225628389310410262913049),(23,77682819070744941636558900),(24,117662039375993),(27,14429438073),(28,1744467981481716876943775601147908),(29,14295203893),(30,8389402689),(31,74357239945554342132228246),(33,14295105589),(34,118211795853465),(35,1144030862041161821),(37,983093),(38,1144031413609152584),(39,14905433118057158860849),(40,88556915668577227634786308),(41,4612194978517702336585),(43,14294720565),(45,139102516093015),(46,74356870952060642312527889),(49,255041945181172799619350069264),(50,824227458869370921),(51,66498778963805882869735497),(52,972883634666283153),(53,959366781020323864),(54,15034130485),(55,14294777909),(56,77077913344504815601451168),(59,1121514518138265747),(63,77077507516122547593936948),(65,16710631448),(68,563012082338471968),(69,100613635973172),(70,33854018585804027250221100),(74,1148557009912299735),(76,983080),(82,1139543211977138389),(83,631425893781149060877191389384),(87,572024230469443663),(90,68727664771117),(91,1148557009375387700),(93,1008875593884500054),(95,807162900397206027469699883031),(97,8892344071655957995680),(99,4612194981815834386487),(101,1013432526336352469),(103,1139542662220480576),(104,569507428882049346893318266934),(105,4990005140187978568627219251593241),(106,2029376057831212654615),(110,954846692275626008),(112,3173083187703512612868),(115,8818336396985857277992),(118,314474552268048816757071593516),(119,572013780679335944),(120,609131789255712106652380577924),(122,959366786456289334),(124,38083524748825525051768854),(125,26297235958423825137459204),(128,11007057972),(130,21104030014086741649736387827320922153),(131,9076662876009137332276),(139,12281454625),(140,16980385985),(141,279803768539697356875224891396),(142,69827377766487),(143,1819489987813892140),(145,119989097609474187471429636),(147,2039848),(154,5192853998652575074272923622055969),(157,34155475169369098644021280),(158,8456708182),(160,12885696545),(163,30830781600484578040512530),(165,9445881507352281227316),(166,4685981958108659130390),(169,314474553079777626239720136745),(174,594280739471172763566899650624),(175,9187559482443424260169),(176,136904298406014),(178,4169356017261548478489),(180,11611185204),(185,15100510272),(187,16980385856),(189,1787976883573620761),(191,495452588758982663),(192,4685936913317500477465),(193,14295834777),(194,1107991073731559476),(195,1013426472713093184),(196,968380035038887988),(197,2089296185167758235022056474427396),(200,1013416029232005144),(201,835624),(203,9187451443337139265588),(204,1117024664419893289),(205,819724409534857270),(206,309514329667076999896604573728),(207,14295441480),(209,1035897191648772182),(211,864760405808562240),(212,26391030841349),(213,34155475169369098644045873),(215,990388907281792193805437779986),(217,792724804889280552),(218,1824027674583572512),(219,1824027674583572545),(222,4612122909927340032060),(223,633902377621617325143594959038),(224,684600474036781089),(226,123709488275528),(228,1080933187922559062),(229,8855450583501760004168),(230,626472016970742495104131022998),(231,1139528367697019001),(232,10201079841),(233,4686031497707311718441),(234,2576138397605417946854069002158124),(235,900789202827526216),(236,1148557009911996468),(237,463924093772226592),(240,631425590848654813878047637545),(241,6845693992),(242,123155503390753),(243,968374537145212980),(244,14228111481),(245,572025879736803407),(253,563003285842657312),(257,12952436760),(260,1139537163924963430),(267,8892344059559316553780),(274,10268180532),(275,279807697290302658488111005712),(277,106114751782952),(280,1148554810687758489),(286,106114751537192),(293,549493036447866899),(296,38388006963242141405921340),(297,12282388532),(298,12550823988),(301,74356907868122318575288452),(305,103366039732276),(307,11946721332),(309,12617809972),(323,12281348136),(325,1107991623487373364),(326,4685968447310448222249),(329,33539064520726),(332,1139528367697231896),(333,14905478154053365456928),(334,106113677393944),(336,1148556456263917743),(338,1974312),(342,47834259382294),(347,1974374),(349,9408852904618971553945),(356,567522276753776686),(367,1116954834894135313),(369,103366375276596),(372,1148557009912258713),(378,68010194893609953062494260),(379,62128917159961),(383,1783478785128718412),(403,6752080350259691896919),(405,917576),(406,1646632),(408,1416249785051858071799064684793700401908359192),(414,864775246732394560),(419,83568722632727),(421,34155733477834273908514848),(426,136896043286552),(430,5192928282312287594472423474921662),(441,563017027993190445),(452,118211795427461),(472,65289927034751441219412030),(479,68727664648261),(484,572019281593229374),(486,4381532826992848619902537696616486),(490,1153058408301764660),(493,609131789255725604258800877700),(508,139654150996040),(509,1121520016971981000),(526,123709689569481),(530,3800358077694784905233),(533,17593863946245),(537,562985690569449504),(543,139104395731121),(559,4612194978517299568672),(564,508963389251969103),(570,999917878962077846),(587,977347095474798616),(594,38387195238940656766623769),(602,12282265652),(613,121502545084448),(615,1157564208629153856),(624,562985691710447648),(644,3542202753600629358668),(659,2361467000100808409132),(685,139646366089276),(687,4685936913316292403225),(691,9408960997608574746814),(692,106115691372596),(697,1892392),(712,4685981958111478079561),(743,292764215503224854),(773,8322211925),(775,139101174472756),(791,4685909884021946785817),(807,633902378359595187678180262087),(816,122106193763040056035655730),(817,3800421132488084480022),(825,963886881375723584),(855,1117010369560707136),(859,216055242866692),(861,218254266122244),(863,213858904293420),(873,1416249785051858071799064795492179242675150872),(875,3350807),(891,1144049557564473396),(892,216057927548972),(894,217707194990636),(896,222105241501740),(900,216060075294796),(913,3252551),(917,222657145061452),(918,26643054691),(919,217709342736460),(921,26374619235),(927,139103322153080),(930,16643711061),(933,3285359),(943,1148518522240204950),(950,824242854582960260),(952,8855337958878606925848),(964,8485894127209840713753),(978,106114818875444),(993,8486403041664314974233),(996,8265010607926125445172),(997,3800421132488487018521),(998,572019281995743270),(1000,56629546967087),(1047,1121515609998917656),(1048,1139537157682937943),(1062,69827377619015),(1068,69827377741886),(1072,508967235394977837),(1076,463922444504735766),(1077,8523849761),(1078,572024230469492798),(1082,572017630178107414),(1086,19647332212725034982252566),(1094,633902377325933420680554405929),(1099,4685981958109330333737),(1100,35737148137504),(1101,72543444928324136981569553),(1102,29319956398883713002291204),(1104,977365238222078024),(1107,4612240023311276949550),(1109,572010485164662857),(1110,4058747614811174461495),(1119,1153060608666992819),(1120,3320765255823988736044),(1123,12617670708),(1126,120960709206169),(1128,572025878663061566),(1129,1139547609352544449),(1134,37783101318059662709833774),(1137,140202699579596),(1138,212949263467218826628199448582),(1142,463909248217456662),(1143,118207768879236),(1147,100615582834820),(1148,123709756711113),(1150,119861063303365),(1153,508942496181854240),(1154,4685981937217938202656),(1156,1148524020133584948),(1157,69827377725500),(1158,571992890495336480),(1160,571992890495352870),(1162,68727664713793),(1164,33854018585810625662386222),(1166,4685909891719199383577),(1167,38387195238940657437827113),(1168,118761685950597),(1169,123709756711065),(1171,3320792278522472734724),(1181,69827377856604),(1185,508960090381426720),(1188,508942494772543496),(1190,4169401049959085973529),(1192,571992889958408224),(1194,563017031214399533),(1195,508960090515644448),(1197,69826370822199),(1199,954863183070994486),(1200,33854018585804027250196524),(1203,4132561614353581309996),(1206,6752080344761731047497),(1211,106115557081140),(1220,572008833883758630),(1221,963886880704634934),(1222,11073388584),(1223,53332622934041),(1226,328793011515498503),(1233,139103053717710),(1236,3800421132487614603289),(1238,222656809082886),(1243,572025878663061551),(1244,14942425702990713929806),(1251,11946467380),(1257,563012082338439233),(1267,572024230469492830),(1271,136904298913985),(1273,572019281995890735),(1275,118209782145156),(1278,136901412061238),(1280,12617965620),(1284,968380035038740532),(1289,69827377872990),(1301,1148524020133937318),(1302,9076811516241478590614),(1305,1153060609606951100),(1306,8855473099851636269140),(1308,572025879736934494),(1309,67625804152854),(1313,68725986951193),(1315,563012082338439193),(1319,463918595878494230),(1320,495452589698654246),(1325,9408852906269715611798),(1331,563017030140936269),(1336,1121520016569147575),(1344,563012081197359145),(1345,69827377872958),(1346,1135007166018068534),(1348,1135033556780195901),(1349,1135017062092513341),(1352,118211795779737),(1353,66498778815166203975770182),(1355,508960089106317320),(1358,1974392),(1361,69825498669118),(1362,2576175538829759720132764454305838),(1363,3800358072196287201305),(1365,508942496047636512),(1366,328784215422476295),(1368,4990022472863264430258460295430169),(1369,549710667369639997507639894057),(1370,34088551653395),(1371,136903963369685),(1372,69825498669088),(1380,27179294726),(1381,69822679752751),(1387,328785314934104086),(1392,8389361723),(1395,118761551593619),(1397,68727060791341),(1407,463909248687333417),(1412,56631425687559),(1413,572025876515315744),(1416,103366038814757),(1417,9865429032),(1421,123709555384525),(1426,572024229395554336),(1427,572025876515348512),(1428,247720521641435143),(1440,9445602263833748308143),(1450,1153060609002537147),(1454,572019281995808830),(1457,16845668404),(1460,508960090381426753),(1472,5172623582532897679568312717508646),(1473,4612235519709502054408),(1476,140754200223897),(1478,8523368657784918974599),(1483,140204444491929),(1501,2039880),(1512,21103786568223535939442643953273323524),(1516,2576175541549842782730036271595564),(1517,1892464),(1521,1153061699789250623),(1530,1139542655241158743),(1534,391835709717291015),(1536,9076770979996205965462),(1540,65289669010055928600780935),(1541,4686035998007800373303),(1542,4686022496006085025847),(1546,1121518367436087431),(1548,40133852315665),(1551,1245237),(1553,572025879736934462),(1554,12282011700),(1556,69827377856565),(1558,571992890830938160),(1560,1819489987276906528),(1561,1144030862041358423),(1563,1144031967324389497),(1564,9076798003793396162695),(1569,14363033721),(1572,1974344),(1577,140204713124056),(1583,1842040971433844782),(1588,40878142403238241520247975905333608473),(1590,38386715538020300621275180),(1591,38387564164811084083363872),(1592,4612235519709502054470),(1594,53332488618049),(1598,563012080190693401),(1603,1153058408099946548),(1604,562985691509088288),(1608,1139534415213011097),(1609,14161313844),(1610,14430150857),(1618,2398351479399168286743),(1619,572025879535558743),(1624,423386197419933721),(1633,67103352950408151892246566),(1634,139103322169557),(1640,508960090381541455),(1641,47833453633555),(1647,53331481927712),(1650,4649011904371877331020),(1653,47832447107091),(1655,2039910),(1666,37480869867659605177909324),(1671,314470926228392185669124931588),(1673,123709689569425),(1679,136904633532488),(1681,38388006891177951707627582),(1683,508967237542551600),(1684,572025877454987272),(1685,436896997912944708),(1686,68725987065921),(1688,1121528813467656345),(1689,495452587550908438),(1693,572025873830690824),(1694,572025879736991852),(1700,314466089750377500406322790441),(1702,123709488275657),(1704,16577232948),(1710,463901001410486280),(1713,463918595744276548),(1715,391843405828792327),(1719,139104932864213),(1722,391851654649405465),(1723,4685936913316963606569),(1726,4685936903971114770473),(1732,463904850170945558),(1737,4686036006804967137335),(1738,38387564200843729929953321),(1743,2576143337577404545406726624821264),(1747,360328106927792153),(1750,508942496182009897),(1752,68726725271643),(1758,62129789599789),(1759,68725987065881),(1762,1819524072808636460),(1764,69517920537732896744988713),(1768,3800452665382795665449),(1776,37936372719621),(1777,4362584112),(1785,28715419661567706930397188),(1792,572010483352567863),(1794,1892472),(1796,10773132748769539981316),(1801,1892424),(1804,14905541230836763295776),(1805,222105711386670),(1808,436884902144081945),(1812,69825095983126),(1813,3221561349),(1815,123705863905296),(1817,1639378441399410732),(1826,69823350923296),(1848,508966136890007593),(1850,807160482324201356930176049158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613720 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x125440480690f09 0x6e4125800080bf 0x134439781050e5a 0x242c0f581530b12) (w 0x4413686271852 0xb34021806f0006 0x12c01480170076 0xaec3d4400180ae)) (q (w 0x188416f800100be 0x15c03780170096 0x1b40088043183e 0x12c01480030f5a) (w 0xbb40bc83cc8003 0x6dc70d8d488023 0x14bc20589511572 0xf642628139033e))) (q (q (w 0x5e3dc88cd1346 0xa943d4800f0f76 0x3c2014c001003a 0x12144c68b131aa2) (w 0xee0008389088e 0x1fb441e80111069 0x12142b680290ffe 0x268c01d800f1922)) (q (w 0x400e87b9119a 0x2e341c1825a8053 0x2da442540438c36 0x23342628017009a) (w 0x5042974017801e 0x5c3fc88030822 0x400e88cd098a 0x20dc44b8834802f)))) (q (q (q (w 0x5c3ff87ed107a 0x32440c1801d0052 0x23344d180430076 0x121422383890f72) (w 0x1bda00bc001001e 0x5c014c61f01d6 0xba00bc001001e 0xbe0008b890c22)) (q (w 0x1fcc54e8905108d 0x20e400e88050272 0x185c427803b1922 0x268c1c488ef1802) (w 0xbc2428447119a 0x23bc600861f0002 0x23341c489a3002e 0x5e3dc8485088e))) (q (q (w 0x1b4410a81a90d6d 0x93405180df0da6 0x16cc488827d06de 0xa342d881791afa) (w 0x5c018402f85da 0x434a8c868097 0x381442040578f6e 0x60c40a88470b22)) (q (w 0x126c0cb405f80ae 0x3443f840698002 0x15bc6e4806901ea 0x15e04c805700be) (w 0x1edc24d8c530f75 0x1ec202bc7af00ae 0x12c3d480570e7e 0x400e87b9002e))))) (q (q (q (q (w 0x2b2c652887c802f 0x4c419082c3121a 0x2f44687404b85da 0x9f42d68293006a) (w 0x30b47148d75156a 0x38ac06b82ed10ea 0x6407d40358442 0x1843e5836b01fe)) (q (w 0x15e0f3828a8033 0x6dc700804f0645 0x21d406683b0809f 0x4ea02fc5a705da) (w 0xf2455181e519be 0x1e3c176879b0f2e 0x16c3ca800f0f42 0x1b602d8795198a))) (q (q (w 0x36f43808027044d 0x10442d389f312b6 0x9c2b98798804f 0x1b418a81910f2e) (w 0x3c3d082a50f36 0x16c3ca832d0f22 0x1e32036c0170f72 0x400b806d050e)) (q (w 0x1be19687aa80db 0x1ee402d804b0279 0x249c0a3407380da 0x255c05c80ad0a06) (w 0x4cc17b80271572 0x16c22888030822 0x1d6307826a804f 0x9e000898d004e)))) (q (q (q (w 0x9c03cc1770f61 0x1b403787b9054a 0x1d40d3402780e6 0x1ee402d8073004e) (w 0xa1a013c001131a 0x386c70c406d8002 0x14b46378213036e 0x1ce3f884110382)) (q (w 0x66c0398cc50fd9 0x1b43d3407380b6 0x5c3c34027804e 0x1ee64a87aa80eb) (w 0x22a03ec62f0f75 0x371471040818002 0x25440db88991c36 0x9c03d8075027e))) (q (q (w 0x179c2118774810b 0x5a40e185c11682 0x17dc4d1805d04c6 0x2d5451988bf0cba) (w 0x111c34e843f0c1e 0x1ea202ec0010b26 0x3c03e805d010a 0x1ee403d802700ea)) (q (w 0x1fdc04081a6810b 0x16c03e805d010a 0x1ec03a800f0f72 0x4cc069405d804e) (w 0x27c01c8e0880fb 0x2e40da8ad70dd6 0x18402d862f0266 0xf846f940398002)))))) (q (q (q (q (q (w 0x2b5c4ab89430066 0x253409980b919be 0x16c02e80390392 0x9c03d80750f72) (w 0x183c45f82628067 0x54402587ff099e 0xe60008593154e 0x2e444c8e450315)) (q (w 0x114408b80ff013e 0x20d4007883d00c2 0xcda02ec0a50ada 0x133c21f860f0ad2) (w 0xe43f6805d0ffe 0x15b441e883503a6 0x1ec03a8033014a 0x43dc800f004e))) (q (q (w 0x1ee402580788073 0x2aaa025c03300ea 0x20dc04f818b0566 0x3fc4a880b9106a) (w 0x45c44c801b198a 0x4030845100e6 0x17466287fe80bb 0x46400087c880bb)) (q (w 0xcc00b804b00ba 0x1ee4013807b00ea 0x331405d40278072 0x1ee402d8033004e) (w 0x2c1ed40278062 0x262005c253004a 0x15bc0534025804e 0x9c3db40318afa)))) (q (q (q (w 0x1840bc8948804f 0x3340e68ab68067 0x18440998bbb15ae 0x1fb201cc483088e) (w 0x20dc110890d0016 0x331441e87ff03ca 0x18442bb80310072 0x5c03a80270906)) (q (w 0x2e00080250f72 0x1ee400588d3004d 0x203c48e87e68017 0x15f41938812802f) (w 0x347c28084a513fa 0x15f440740318ade 0x1ec2018cd6f0062 0x942bb803102be))) (q (q (w 0x35bc00587af00ea 0x49a012c7b9004e 0x7643d340319352 0x945dd80310f76) (w 0x2c3d787b900ea 0x15bc3d98001004e 0x12dc61c400b804e 0x354408083b5001a)) (q (w 0x121446680258712 0x11401240278076 0x1e1c01d8485119a 0x9a012c001131a) (w 0x9e0228001131a 0x572012c0250f5d 0x60c1528c0b0ae6 0x302c3c740318016))))) (q (q (q (q (w 0x96012800b0062 0x7c0d980410219 0xb841af81dd001a 0x99c080845b04aa) (w 0x190424a826b1926 0x7e000898d0016 0x9601287b10f0e 0x94018c0010405)) (q (w 0x13e45598a88804b 0xbb432088591216 0x2402188fc8073 0x12142238b8d001a) (w 0x131401c83891522 0x1ebc0058485119a 0x2a004c7a9004a 0x9145884039823a))) (q (q (w 0x25840b889110342 0xdcc15782b5011a 0x189c5418d7704a2 0x174401dc00105da) (w 0x2c6c49183b507b2 0x1782020c00b092a 0x30b409a82b511ba 0x14142d782210646)) (q (w 0x2164541803b09f2 0x197c32080410d56 0x2c6c49183b507b2 0x2c01c87b1092a) (w 0x9400487a905da 0x19c48c40098f0e 0x260188008804b 0x249a018c2a50f69)))) (q (q (q (w 0x18c0de839f00aa 0x10441b584691ac6 0x67c01880530f66 0x1ec415787af08a2) (w 0x742b98027003e 0x44c6826b0016 0x192c17588a68073 0x1c2462f81bc8077)) (q (w 0xbac2db875b0ec6 0x294427f84fb15fe 0xadc0bc8dd106d6 0x1062e8800b027a) (w 0x1d6c38482c90379 0x13ec57f87d10b6e 0x37441b58a5109fe 0x15b4400404382f2))) (q (q (w 0x742e880410086 0x106000800b027a 0x1cac02c811f0245 0x10e6958a970e5e) (w 0x33441b284c51525 0x10c6f0892709fe 0x14c5408e710b12 0x11443da82210822)) (q (w 0xe409e819f0082 0x892020c00b0012 0x10602080438002 0x109471780710f75) (w 0xed415b841f092a 0x12e49184951636 0x15b4347888d1001 0x7402588090a2e))))))) (q (q (q (q (q (q (w 0x248c24a8b1b076a 0xec323404b8002 0x14ec26282c71b5a 0xb7c71787731a26) (w 0xf643dd85170f6a 0x248c24a8b1b076a 0x1ec40cf804b0016 0x2401c813d0082)) (q (w 0x1edc000801d0f52 0x1a4c0a540098f0e 0x204a01dc0010073 0x2a92020cc49065a) (w 0x189c4078d3d015e 0x28e417882f3065a 0x78c0058c230b4e 0x2a020c13d0082))) (q (q (w 0xc402087b1148e 0x359c08d40418012 0xbdc05c80ff015a 0x104025c0d70266) (w 0x1063d880310012 0xa6a02ac1cb1059 0x2b2438040238046 0xbcc1788d3d0b16)) (q (w 0x308c2d3805982fe 0x4f40c9806f0016 0xb1c098802280b7 0x8e005832d0f56) (w 0x16c03781810325 0x19e411580e680bb 0x2d8c6a889770542 0x4bc07f804904d6)))) (q (q (q (w 0x1fe4349814b0ef2 0x18e00080d71032 0x31c422085a919c9 0x198c52788ad1476) (w 0x19e06b836b10d2 0x211440080390f01 0x18c2b98c1900ce 0x16c06b802300ba)) (q (w 0x1042908031065a 0x2634004800b0c82 0x402011c7b70002 0x213447240318002) (w 0x20446be8951164e 0x34a44b0403983ae 0x9d40d18a8309c2 0x3fc06a817902e2))) (q (q (w 0x2ca4219803900c2 0x2c2bc856d0002 0xe458581c88073 0x2c63e81310016) (w 0x39d201cc0090046 0x110c6758cd3055a 0x1bf406b87230d76 0x10ac5fe843300c2)) (q (w 0x35c07f85cf1912 0xd401640418016 0x2c62487b5005b 0x1e2201ac041027e) (w 0xb43da80350ada 0x2c01c8041027e 0x6ba016c0230012 0x16d43ad874b0e66))))) (q (q (q (q (w 0x189c6948a8310b2 0x5e40b881a3006b 0x27c06a827504e6 0xe6000806101fe) (w 0x357407781c71b3d 0x1060308179154e 0x20ac40080c31069 0x69c06180ba80b7)) (q (w 0x4bc02d80410f5e 0x114401c812d0266 0x4f201cc32b0016 0x5c413a8273006a) (w 0x114407f809f01aa 0x155419580610016 0x1ec201ac0010072 0x4cc3d787a90186))) (q (q (w 0xd63da8035025a 0x2d45708c6d17b1 0x22426e8ab91276 0xd40058627164a) (w 0x1060e287b08073 0x1c8405f40398072 0x21342f886f904f6 0x34f42b285610b16)) (q (w 0x308c2d382f105e6 0x10202dc82b02f2 0x16c01cc0390266 0x10609e800b006a) (w 0x8c01680390f5d 0x15c40eb40398012 0x2401680410072 0x17440cc40398046)))) (q (q (q (w 0xb401a80390722 0x36c2020c0090046 0x13e42848ab10ba6 0x35413a8a8310b2) (w 0x189c5c18d2901fe 0x28b202dc00100c2 0x16a01fc47f007e 0x111c30d807d10d6)) (q (w 0x198201ac00b006a 0x216469184ad1592 0x35413a82731506 0x189c5c1899501fe) (w 0x1eba02dc00100c2 0xb401c8041006a 0xd609e80090046 0x369a01cc0d71a75))) (q (q (w 0x2d44b383bd077e 0xe2020c6271276 0x384c3d9403980c2 0x24ea031c55f00bb) (w 0x18a033c58909ca 0x2401a80230072 0x2f8c65840398016 0x20440bc8d891a66)) (q (w 0xfe43fc856d0d22 0x18e06b87b50af2 0x18c4d48bdb0f65 0x2401a802d0046) (w 0x255407c40638072 0x9ec2d585ed0592 0x35c0bc8d3304fa 0x2401a802d00ba)))))) (q (q (q (q (q (w 0x8c03180390016 0x18c02587b080bb 0x1dca004c009006a 0x243d487bb0076) (w 0x18c02e82df0072 0x9f2004c023005a 0x4176817901aa 0x2600487b68047)) (q (w 0x9e03680270f19 0x44c684b500d5 0x358c0de8014805b 0x11a4029836b073e) (w 0x15cc3f887ef0822 0x9ac3d882af054a 0x114400e801f096a 0x1e1c000898d0016))) (q (q (w 0x5601387af005a 0x1e9c3c380010051 0x3e00487af001e 0x67200fc0090f4d) (w 0xc840268dc51372 0xabc21981db03f6 0x20440b481170ebe 0xcf461288f71402)) (q (w 0x114400e8183096a 0x400582530036 0x92013c0150f0e 0x200426284c900ca) (w 0x14044b6890b14ce 0x743138ca7136e 0x960008a01055e 0x18643af81070ed9)))) (q (q (q (w 0x30940b480250f76 0x6c005801d096a 0x9c3c3800104a6 0x2400f80150f62) (w 0x13142ad400f801e 0x125415782f503c2 0x1e1c00086411402 0x2c00f801b001e)) (q (w 0x3e0008009002a 0x34a44c784fd0081 0x2ff444e401580c2 0x4cc6df82f70172) (w 0x13445708526804b 0x279c69e85090b16 0x19c3138c230b4e 0x1cbc435817a804f))) (q (q (w 0x1fe2014c06702ca 0x46a689211412 0x1540058c7d0f5e 0x3254416402d88a2) (w 0xd60058c7d1026 0x7cc0d0815105c5 0x174c2eb8a830a4e 0x2b84485893b055e)) (q (w 0x400584dd15d6 0x231c1578b808073 0x242451580f302de 0x1e94419875f0c32) (w 0x68c0d38c950ad2 0x94c00d80f70072 0x13e452184dd00da 0x1eac000800b1b7e))))) (q (q (q (q (w 0x312403680350f6a 0x20a4248802c806b 0x11fc0164039992a 0xd401c880d101e) (w 0x3822016c06d1892 0x384556836f00a2 0x3fc04f80b90f66 0xd60008061022e)) (q (w 0x3340d381890f5d 0x13740998ad7002a 0x24844fb40158002 0xe630f847f007e) (w 0x187c01c80570ffd 0x1ebc01cc00104a6 0xfe00585d1002a 0x9a00aca470029))) (q (q (w 0xec4198d2901de 0x226c41487fd0efa 0x5401c882b105a 0xb40308035007e) (w 0x1b400d800b08a2 0x4004800f003e 0x1b463e832a802b 0x9403640278016)) (q (w 0x1ec462487b50016 0x96007801f002a 0x15a44e38c090019 0x41a98ae704a6) (w 0x124447c841d0f52 0x94007801f004e 0x643d940258f56 0x337c17f4027822e)))) (q (q (q (w 0x946df813302f6 0x3c00f806d002a 0x4b400c402d8016 0x1ea400082170f66) (w 0x43d884510036 0xb43d840358f6a 0x2b8457580ec8073 0xb401a802909a2)) (q (w 0x94228801b004e 0x7c004806d002a 0x26000800b001e 0x64096807f0f75) (w 0x211200cc0010036 0x1ea400c87810076 0xd416f80390012 0x540128027005a))) (q (q (w 0x7c036801b08a2 0x263db8001001e 0x1144718c150019 0x1ab4311400f80ee) (w 0x15f40078786802b 0x22007c0091242 0x15dc00440198106 0x190400780148037)) (q (w 0x6418a86110016 0x1e1a007c0090aee 0x32c60a800d00ee 0x24842be800f07f6) (w 0x24228882f0f5e 0x1e9c01187b2801f 0x5600481270ade 0x7e3d580330f69)))))))) (q (q (q (q (q (q (w 0x20fc41a813f18d1 0x70463440239022 0x7c3f387ed0fe2 0x120c22380f70046) (w 0xd7200fc56f0c22 0x240c17287bb0d16 0x744308856f0f6a 0x5400d801f01ee)) (q (w 0x56004857d024e 0x1eba00fc1270011 0x31a200ac00f002a 0x184422387b50266) (w 0x242be84830f56 0x27bc3d440238f62 0x6c00780090046 0x3e3d78015003e))) (q (q (w 0x34b200ac9d30f35 0x1a841ea40238a02 0x3c0008c0b0f62 0x1ec2012c0090016) (w 0x20d2013c799123e 0x9c46880171352 0x15e4012849b0926 0x3c004856f0016)) (q (w 0x1ed200bc2ed003e 0x5c0058627181a 0x5e004856f0f66 0x1e42012c57d0011) (w 0xdac4764027833e 0x1ed402489488053 0x33400a8179021a 0x2c01280270052)))) (q (q (q (w 0x5600d801f001e 0x1ec43c381610011 0x15bc3d98017002a 0xd1c01440158012) (w 0x126c24b8799002f 0x3c3108451002a 0x5600f80090ade 0x26a4012c0250f55)) (q (w 0x7c0078015004f 0x1e9c004856f0f66 0x7c00780270032 0x3e3d3800919de) (w 0x5600480690f0d 0x2c01289d30f69 0x5440d240198036 0x15a414284b502de))) (q (q (w 0x9400a80610f52 0x2412986130032 0x56000800f003e 0x6c3da8c7d0f0d) (w 0x7c005800900d2 0x1ec2005c7a9001e 0x3c00a800b14e2 0xacc0d540098012)) (q (w 0x349c19084fd09b6 0x4e433683c90a5e 0x1fa451a841105da 0xd2a005c80b1042) (w 0x56409800f8272 0xbb441f8139009d 0x2a8c00a800f0033 0x1044682400f85da))))) (q (q (q (q (w 0x169c09c8ab919be 0x1fbc3f387f11156 0x24005800f12be 0x212c0238b68801f) (w 0x3e004800f03ae 0x205420884d718e9 0x15cc0078823108e 0x3e1528009065a)) (q (w 0x66c0d180c71095 0x2a2c60680188037 0x189c4858a851512 0x6c41340198c82) (w 0x6600484dd0032 0x213c4238d931081 0x3c2b980190fe6 0x1eda007c2a5065a))) (q (q (w 0xa940078009000e 0x3e01e87b8800f 0x1ca200cc0110f65 0x2c241ba80df0dae) (w 0x9f42d88557049e 0xa340178d7d1222 0x30c200dc2ed02f2 0x4f200fc139036e)) (q (w 0x204200dc5d10036 0x15b400d81a3003e 0x1c3db87a70af2 0x12342b880188037) (w 0x1ebc0038787027a 0x9600487ac8033 0x2a8c012801f0029 0x6c003801905da)))) (q (q (q (w 0x10c3db87a7027a 0x7440240078f0e 0x15b441840158f3a 0x262c60587b9123e) (w 0x3a00cc4610012 0x11841528019039e 0x2a007c0070012 0x243058573065a)) (q (w 0x240098c330046 0x2fd4110802a8017 0x6660582ed0f72 0x30ca00dc0030fd1) (w 0x3c005801b0032 0x1edc0048013000e 0x118400e86728017 0x1c3c380010012))) (q (q (w 0x400580150016 0x2e00481e8800f 0x1c007c0bd0049 0x563da8577000f) (w 0x49a00cc57d000d 0x1c00a82ed1206 0x104426580948037 0x7e2be87910f42)) (q (w 0x6c00f82e90f75 0x1c3dc860b0f5e 0x1eaa00dc015004a 0x5400d801908be) (w 0xc540a04015804a 0x9144e34015802a 0x334074827b001a 0x20c003400d8002)))))) (q (q (q (q (q (w 0x1e00787a7002a 0x271a00ac00104a5 0x40c240198002 0x7e000898c8037) (w 0x8200ec0010039 0x405b40218002 0x600080d48047 0x5bc0d9820b1bc5)) (q (w 0x13e4661402785da 0x9dc4c4800d0be2 0x7c01882ed004e 0x1e6c2458021019e) (w 0x1c3d782a5106e 0x36012860b0f72 0x203a00fc48d0021 0x122c0084021805e))) (q (q (w 0x182c3d7801f0042 0x1ea40068007004a 0xbc3c8401f803a 0x6443c78011090e) (w 0x2400f87970532 0x9430587b9000e 0x4f4427400d801a 0x182c3d785770046)) (q (w 0x7e00680250f72 0x1e6c4258b97108d 0x3400f88370392 0x3601280070c16) (w 0xda00fc0070f61 0x1edc021848b0022 0xdcc19840119a62 0xa342d985b11222)))) (q (q (q (w 0x30dc357862705da 0x5e431080130006 0x44004801d153a 0x9400682a5003e) (w 0x1ed415b87b50f0e 0x363e187ae8007 0xa008c173003d 0x246214003801e)) (q (w 0xe00187a6801f 0x60bc80010299 0x7c245805f103d 0x15cc009c0090006) (w 0x7c0048793030e 0x1fe4450805e8043 0x1152011c4610f22 0xd0c3a885d91c66))) (q (q (w 0x5f446086bf081a 0x1f342f5862d06ce 0xbb4430886d16ba 0x5cc013c5a712b6) (w 0xcb400f81190046 0x1c01080030f72 0x4a010c5730f66 0x743d48627122a)) (q (w 0x1411e87708027 0x37448582af066a 0x1e3c61182e5053a 0x1e642d38d931426) (w 0x174400380090026 0x15cc19680030042 0x5f401381d4800b 0x364c3e688610f5a))))) (q (q (q (q (w 0xc2d3800905da 0x202a009c4610022 0x2461185a700b2 0x5fc4d640218006) (w 0x34f42c587ab0e02 0x308c17985a712b6 0xcb400180130042 0x162b987b3000a)) (q (w 0xc11082ed1bc5 0x460088013800a 0x10c3c380010f65 0x384c00180050026) (w 0x1e4c435805a8003 0x1c00487fb003a 0x14008801308c2 0x1e1a000c0010006))) (q (q (w 0x4c00080bd0086 0x163db800f0003 0x33bc002400f824e 0x12008c627181a) (w 0x822009c7ab0afa 0x1ee43058187112e 0x3c00287af0ade 0x24001801f0002)) (q (w 0x2400880028013 0x246ca83548013 0x4c00780050f5e 0x1ebc3c480030002) (w 0x400780050ade 0x1edc00580018026 0x1eea004c127000b 0x74448140018002)))) (q (q (q (w 0x15bc0df800b85ca 0x15f44f7878f0a2a 0xc00484890d16 0x7c30880010462) (w 0x2c2b3400f800a 0x1400f80010afa 0x3c07b80030012 0x11d4300864e8017)) (q (w 0x5e413e80cd14b6 0x159c172800b1002 0x434585150afa 0x184400f848913de) (w 0x15bc00480030ba2 0x5c3d54003800a 0x1834118857d0f32 0x1c3d887af0002))) (q (q (w 0xc002856f0012 0x4001800c8003 0x142b780090afa 0xe03680018f4e) (w 0x5400c89f70035 0x1ebc18a80010c3e 0x143a28024800b 0x182a003c7b50aee)) (q (w 0xc003802500ca 0x1e1c02180050002 0x25017a 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h58 h59 h64 h79 h92 h114 h116 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613720 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4072,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1168 85),Z2011,(R u121 Z2940 121)⟩,⟨(R Z270 u5 5),Z1384,Z2251,Z3263⟩,⟨Z596,Z1580,Z2388,Z3524⟩,⟨(R Z957 u17 17),Z1800,(R u116 (R u114 Z2689 114) 116),Z3911⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4120,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1200,Z2046,Z3052⟩,⟨(R u10 (R u1 Z414 1) 10),(R u85 Z1475 85),Z2269,Z3307⟩,⟨(R u14 (R u10 Z678 10) 14),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2435,Z3644⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u114 Z2798 114),Z3939⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4151,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1228,(R u57 Z2076 57),Z3158⟩,⟨(R u10 Z474 10),Z1513,(R u101 Z2322 101),Z3325⟩,⟨Z797,Z1712,Z2486,Z3755⟩,⟨(R u85 Z1066 85),(R u37 Z1911 37),Z2842,Z4019⟩⟩,⟨⟨Z161,Z1319,Z2170,Z3225⟩,⟨(R Z538 u15 15),(R Z1550 u78 78),(R u14 Z2347 14),Z3471⟩,⟨(R u114 Z922 114),(R Z1760 u97 97),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3824⟩,⟨(R u85 Z1107 85),(R u37 Z1969 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4078,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1180,Z2020,(R u121 Z2944 121)⟩,⟨Z336,(R Z1391 u92 92),Z2255,Z3294⟩,⟨(R Z613 u74 74),Z1588,(R Z2404 u15 15),Z3559⟩,⟨Z968,Z1811,Z2767,Z3922⟩⟩,⟨⟨⟨Z88,Z4124,Z88,Z88⟩,Z1206,Z2051,(R u57 Z3111 57)⟩,⟨(R u65 Z447 65),(R u85 Z1490 85),Z2276,Z3311⟩,⟨(R u14 (R u10 Z690 10) 14),Z1635,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3651⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1873 37),Z2812,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨⟨Z141,Z4163,Z141,Z141⟩,(R u57 Z1242 57),(R u121 Z2096 121),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u14 (R u10 Z478 10) 14),(R u14 Z1517 14),Z2332,Z3352⟩,⟨Z822,Z1730,(R u121 (R u114 Z2516 114) 121),Z3767⟩,⟨(R u21 Z1078 21),(R u101 Z1932 101),Z2852,Z4025⟩⟩,⟨⟨Z173,(R (R Z1339 u74 74) u122 122),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z547,Z1557,Z2358,Z3493⟩,⟨(R u114 Z927 114),Z1772,(R u116 Z2630 116),Z3867⟩,⟨Z1128,(R u37 Z1974 37),(R u57 Z2923 57),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4107,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1189,Z2028,(R u121 Z3028 121)⟩,⟨(R Z376 u136 136),(R u21 Z1449 21),Z2260,Z3299⟩,⟨(R (R Z617 u74 74) u92 92),(R Z1603 u79 79),Z2411,Z3610⟩,⟨Z981,Z1818,(R (R Z2778 u50 50) u53 53),Z3928⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4131,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1217,Z2059,(R u57 Z3124 57)⟩,⟨(R u10 Z463 10),Z1501,(R u37 Z2291 37),Z3316⟩,⟨(R u14 Z789 14),Z1648,Z2467,Z3666⟩,⟨(R u116 Z1031 116),(R u101 Z1891 101),Z2823,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨⟨Z150,Z4167,Z150,Z150⟩,(R Z1256 u17 17),Z2117,Z3200⟩,⟨Z516,Z1527,(R u14 Z2339 14),Z3424⟩,⟨Z883,Z1751,(R u114 Z2586 114),Z3810⟩,⟨(R u21 Z1082 21),(R u101 Z1937 101),Z2859,Z4032⟩⟩,⟨⟨Z178,Z1353,Z2203,Z3251⟩,⟨(R Z559 u79 79),Z1566,Z2369,Z3501⟩,⟨Z941,Z1782,(R u116 (R u114 Z2676 114) 116),Z3895⟩,⟨(R u21 Z1133 21),(R u101 Z1987 101),(R u57 Z2927 57),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4113,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z1195,Z2034,(R u121 Z3038 121)⟩,⟨Z404,(R u21 Z1461 21),Z2264,Z3303⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1609,Z2420,Z3635⟩,⟨Z989,Z1831,Z2794,Z3933⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4138,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1222,Z2064,(R u121 Z3138 121)⟩,⟨(R u14 (R u10 Z470 10) 14),Z1507,(R u101 Z2310 101),Z3320⟩,⟨(R u14 Z793 14),(R Z1655 u92 92),Z2482,Z3694⟩,⟨(R u21 Z1050 21),(R u37 Z1906 37),(R Z2832 u53 53),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z157,(R u121 Z1274 121),(R (R Z2166 u74 74) u122 122),(R Z3207 u122 122)⟩,⟨Z528,Z1539,Z2343,Z3445⟩,⟨Z900,(R u114 Z1755 114),Z2607,Z3818⟩,⟨(R Z1102 u150 150),Z1958,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4038⟩⟩,⟨⟨Z184,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2220,Z3259⟩,⟨(R u10 Z566 10),(R Z1576 u15 15),Z2382,Z3517⟩,⟨Z945,(R Z1791 u33 33),(R u116 (R u114 Z2685 114) 116),Z3906⟩,⟨(R u85 Z1156 85),(R u101 Z1998 101),(R u121 Z2936 121),Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4075,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1169 85),Z2016,(R u121 Z2941 121)⟩,⟨(R (R Z297 u69 69) u78 78),(R Z1388 u92 92),Z2252,Z3291⟩,⟨Z600,Z1583,Z2390,Z3525⟩,⟨(R Z959 u17 17),Z1808,(R u116 Z2692 116),Z3914⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4121,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1201,Z2047,(R (R Z3101 u92 92) u122 122)⟩,⟨(R u1 Z420 1),(R u85 Z1481 85),Z2270,Z3308⟩,⟨(R u14 (R u10 Z683 10) 14),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2444,Z3645⟩,⟨(R (R Z1012 u52 52) u148 148),(R u116 Z1850 116),(R Z2803 u117 117),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4152,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1231,(R u57 Z2080 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z475 10),(R u14 Z1514 14),Z2325,Z3327⟩,⟨(R Z802 u15 15),Z1723,Z2487,Z3756⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1912 37),Z2849,Z4022⟩⟩,⟨⟨Z162,(R (R Z1336 u92 92) u122 122),Z2181,Z3227⟩,⟨Z541,(R Z1551 u78 78),(R u14 Z2348 14),Z3488⟩,⟨Z923,Z1765,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3825⟩,⟨(R u85 Z1110 85),(R u37 Z1970 37),(R u116 Z2890 116),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4103,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,Z2022,(R (R u121 Z2945 121) u122 122)⟩,⟨Z353,(R Z1392 u92 92),Z2256,Z3296⟩,⟨(R (R Z614 u74 74) u92 92),Z1592,(R Z2406 u15 15),Z3560⟩,⟨Z970,(R Z1812 u97 97),Z2768,Z3923⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4126,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1213,Z2052,(R u57 Z3112 57)⟩,⟨(R Z455 u74 74),(R u85 Z1493 85),(R u37 Z2278 37),Z3312⟩,⟨(R (R u14 Z695 14) u142 142),Z1636,(R (R Z2459 u64 64) u176 176),Z3661⟩,⟨(R u116 Z1025 116),(R u37 Z1875 37),Z2813,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨⟨Z147,Z4164,Z147,Z147⟩,(R u57 Z1245 57),(R u121 Z2100 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z479 10),Z1518,(R u14 Z2333 14),Z3380⟩,⟨Z823,(R (R Z1735 u33 33) u50 50),(R u116 (R u114 Z2579 114) 116),Z3769⟩,⟨(R u21 Z1079 21),(R u101 Z1933 101),(R Z2853 u117 117),Z4027⟩⟩,⟨⟨Z175,(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z548,Z1558,Z2361,Z3495⟩,⟨(R u114 Z928 114),Z1773,Z2646,Z3868⟩,⟨Z1129,(R Z1983 u167 167),(R u57 Z2924 57),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4110,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1191,Z2029,(R u121 Z3029 121)⟩,⟨(R Z377 u136 136),(R u21 Z1452 21),Z2261,Z3300⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1605 u79 79),Z2413,Z3612⟩,⟨Z982,Z1819,(R u114 Z2790 114),Z3929⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4132,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1218,Z2060,(R Z3129 u53 53)⟩,⟨(R u14 (R u10 Z465 10) 14),(R u14 Z1503 14),(R u37 Z2296 37),Z3317⟩,⟨(R u14 Z790 14),Z1652,Z2473,Z3668⟩,⟨(R Z1036 u92 92),(R u101 Z1895 101),Z2824,(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨Z151,(R u121 Z1265 121),(R u10 Z2135 10),Z3204⟩,⟨Z520,Z1530,Z2340,Z3425⟩,⟨Z894,(R u114 Z1752 114),(R (R u114 Z2592 114) u122 122),Z3813⟩,⟨(R u21 Z1083 21),(R u101 Z1938 101),Z2862,Z4033⟩⟩,⟨⟨Z180,Z1355,Z2217,Z3252⟩,⟨(R Z560 u79 79),Z1571,Z2372,Z3503⟩,⟨Z942,Z1785,(R u116 (R u114 Z2677 114) 116),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u21 Z1140 21),(R u101 Z1995 101),(R u57 Z2928 57),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4114,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1196,Z2035,(R u121 Z3039 121)⟩,⟨Z405,(R u21 Z1462 21),Z2265,Z3304⟩,⟨(R u14 (R u10 Z672 10) 14),Z1614,Z2425,Z3639⟩,⟨Z990,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2795,Z3936⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4139,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1223,(R u57 Z2067 57),(R u121 Z3143 121)⟩,⟨(R u14 (R u10 Z471 10) 14),(R u14 Z1510 14),(R u101 Z2311 101),Z3321⟩,⟨Z794,Z1656,Z2483,Z3703⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1907 37),Z2837,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z158,(R u121 Z1277 121),(R (R Z2167 u74 74) u122 122),(R Z3209 u122 122)⟩,⟨Z532,Z1541,(R u14 Z2344 14),Z3446⟩,⟨(R (R Z906 u17 17) u50 50),Z1756,Z2610,Z3820⟩,⟨(R u85 Z1103 85),(R u37 Z1959 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4041⟩⟩,⟨⟨Z185,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2221,Z3260⟩,⟨(R u10 Z567 10),(R Z1577 u15 15),Z2383,Z3519⟩,⟨Z946,Z1796,(R u116 (R u114 Z2686 114) 116),Z3907⟩,⟨(R u85 Z1157 85),(R u101 Z1999 101),(R u121 Z2937 121),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4076,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1170 85),Z2017,(R u121 Z2942 121)⟩,⟨(R (R Z298 u69 69) u78 78),(R Z1389 u92 92),Z2253,Z3292⟩,⟨Z609,Z1584,Z2394,Z3545⟩,⟨(R Z962 u17 17),Z1809,(R u116 Z2698 116),Z3917⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4122,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1202,Z2048,Z3105⟩,⟨(R u65 Z443 65),(R u85 Z1482 85),Z2271,Z3309⟩,⟨(R u14 (R u10 Z684 10) 14),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3647⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u116 Z1861 116),Z2806,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4153,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1235,(R Z2086 u33 33),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u14 (R u10 Z476 10) 14),Z1515,Z2329,Z3328⟩,⟨Z820,Z1725,Z2488,Z3757⟩,⟨Z1076,(R u37 Z1913 37),Z2850,Z4023⟩⟩,⟨⟨Z163,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2183,Z3231⟩,⟨Z542,Z1553,(R u14 Z2349 14),Z3489⟩,⟨(R u114 Z924 114),Z1770,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3854⟩,⟨(R u85 Z1111 85),(R u37 Z1971 37),Z2901,Z4050⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4104,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1187,Z2023,(R u121 Z3026 121)⟩,⟨Z370,Z1393,Z2258,Z3297⟩,⟨(R (R Z615 u74 74) u92 92),Z1597,(R Z2408 u15 15),Z3606⟩,⟨Z971,(R Z1814 u97 97),Z2769,Z3924⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4129,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1214,Z2054,(R u57 Z3117 57)⟩,⟨(R u14 (R u10 Z460 10) 14),Z1496,(R u37 Z2287 37),Z3314⟩,⟨Z777,Z1642,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩,⟨Z1027,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2814,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨⟨Z148,Z4165,Z148,Z148⟩,(R u57 Z1248 57),(R u121 Z2102 121),Z3192⟩,⟨Z512,(R u14 Z1519 14),Z2335,Z3384⟩,⟨(R (R Z825 u78 78) u79 79),(R (R Z1737 u33 33) u50 50),(R u116 (R u114 Z2580 114) 116),Z3773⟩,⟨(R u21 Z1080 21),(R u101 Z1934 101),(R Z2855 u117 117),Z4030⟩⟩,⟨⟨Z176,Z1341,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z554,Z1560,Z2366,Z3496⟩,⟨(R u114 Z929 114),Z1774,(R u116 (R u114 Z2674 114) 116),Z3871⟩,⟨(R u21 Z1130 21),(R u101 Z1985 101),(R u57 Z2925 57),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4111,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1193,Z2030,(R u121 Z3036 121)⟩,⟨Z402,(R u21 Z1456 21),Z2262,Z3301⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1606,Z2414,Z3613⟩,⟨(R Z983 u81 81),Z1822,(R u114 Z2791 114),Z3930⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4134,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1219,Z2062,(R u121 Z3132 121)⟩,⟨(R u14 (R u10 Z466 10) 14),Z1504,(R Z2299 u173 173),Z3318⟩,⟨(R u14 Z791 14),(R Z1653 u92 92),Z2474,Z3670⟩,⟨(R u21 Z1044 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2829 u53 53),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z154,(R u121 Z1268 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3205 u122 122)⟩,⟨Z521,Z1533,Z2341,Z3427⟩,⟨Z895,Z1753,Z2594,Z3816⟩,⟨(R u21 Z1085 21),(R u101 Z1939 101),Z2869,Z4034⟩⟩,⟨⟨Z181,Z1358,Z2218,Z3257⟩,⟨(R Z564 u79 79),(R Z1574 u15 15),(R Z2377 u78 78),Z3505⟩,⟨Z943,(R Z1787 u33 33),(R u116 Z2683 116),Z3902⟩,⟨(R u21 Z1142 21),(R u101 Z1996 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4115,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1197,Z2042,(R u121 Z3040 121)⟩,⟨Z406,(R u21 Z1467 21),Z2267,Z3305⟩,⟨(R u14 Z674 14),Z1620,(R Z2430 u79 79),Z3641⟩,⟨Z992,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u114 Z2796 114),Z3937⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4140,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1225,(R u57 Z2070 57),(R u121 Z3144 121)⟩,⟨(R u14 (R u10 Z472 10) 14),Z1511,(R u101 Z2313 101),Z3322⟩,⟨Z795,(R Z1657 u92 92),Z2484,Z3752⟩,⟨(R u85 Z1060 85),(R u37 Z1908 37),Z2840,Z4017⟩⟩,⟨⟨Z159,Z1288,(R (R Z2168 u74 74) u122 122),(R Z3210 u122 122)⟩,⟨(R Z533 u15 15),Z1544,(R u14 Z2345 14),Z3449⟩,⟨(R (R Z908 u17 17) u50 50),(R u114 Z1757 114),Z2613,Z3822⟩,⟨(R u85 Z1104 85),(R u37 Z1960 37),(R (R Z2882 u52 52) u184 184),Z4043⟩⟩,⟨⟨Z187,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2222,Z3261⟩,⟨(R u10 Z576 10),(R Z1578 u15 15),Z2385,Z3521⟩,⟨Z954,Z1798,(R u116 (R u114 Z2687 114) 116),Z3908⟩,⟨(R u85 Z1159 85),(R u101 Z2000 101),(R u121 Z2938 121),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4077,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1171 85),Z2019,(R u121 Z2943 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R Z1390 u92 92),Z2254,Z3293⟩,⟨(R (R Z612 u74 74) u92 92),Z1586,Z2399,Z3546⟩,⟨Z967,Z1810,Z2753,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4123,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1203,Z2050,(R u57 Z3106 57)⟩,⟨(R u65 Z446 65),(R u85 Z1487 85),Z2275,Z3310⟩,⟨(R u14 (R u10 Z689 10) 14),Z1634,(R (R Z2457 u44 44) u176 176),Z3649⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1866,Z2811,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨⟨Z139,Z4162,Z139,Z139⟩,(R u57 Z1239 57),(R u121 Z2093 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u14 (R u10 Z477 10) 14),(R u14 Z1516 14),Z2330,Z3351⟩,⟨Z821,Z1727,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3765⟩,⟨(R u21 Z1077 21),(R u37 Z1915 37),Z2851,Z4024⟩⟩,⟨⟨Z172,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2188,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z546,Z1554,Z2356,Z3491⟩,⟨Z926,Z1771,(R u116 Z2626 116),Z3866⟩,⟨(R u85 Z1112 85),(R u37 Z1972 37),Z2909,Z4053⟩⟩⟩,⟨⟨⟨⟨Z35,Z4105,Z35,Z35⟩,Z1188,Z2025,(R u121 Z3027 121)⟩,⟨Z373,Z1447,Z2259,Z3298⟩,⟨(R Z616 u92 92),(R Z1600 u79 79),Z2409,Z3608⟩,⟨Z980,(R Z1817 u97 97),(R (R Z2776 u50 50) u53 53),Z3925⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4130,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1216,Z2057,(R u57 Z3118 57)⟩,⟨(R u10 Z462 10),Z1500,(R u37 Z2290 37),Z3315⟩,⟨(R u14 Z788 14),Z1647,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u116 Z1028 116),(R u101 Z1889 101),Z2815,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨⟨Z149,Z4166,Z149,Z149⟩,(R u57 Z1251 57),(R u121 Z2106 121),Z3199⟩,⟨Z515,(R u14 Z1520 14),(R u14 Z2336 14),Z3385⟩,⟨(R (R Z827 u78 78) u79 79),Z1749,(R u116 (R u114 Z2583 114) 116),Z3774⟩,⟨(R u21 Z1081 21),(R u101 Z1936 101),(R Z2856 u117 117),Z4031⟩⟩,⟨⟨Z177,Z1352,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3247⟩,⟨Z558,Z1562,Z2367,Z3500⟩,⟨Z936,Z1775,(R u116 (R u114 Z2675 114) 116),Z3872⟩,⟨(R u21 Z1131 21),(R u101 Z1986 101),(R u57 Z2926 57),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4112,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1194,Z2031,(R u121 Z3037 121)⟩,⟨Z403,(R u21 Z1458 21),Z2263,Z3302⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1608,Z2416,Z3632⟩,⟨(R Z985 u81 81),Z1825,Z2793,Z3931⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4137,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1220,Z2063,(R u121 Z3137 121)⟩,⟨(R u10 Z469 10),(R u14 Z1506 14),(R u101 Z2304 101),Z3319⟩,⟨(R u14 Z792 14),(R Z1654 u92 92),Z2475,Z3689⟩,⟨(R u21 Z1046 21),Z1905,(R Z2830 u53 53),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z156,(R u121 Z1271 121),(R Z2164 u122 122),(R Z3206 u122 122)⟩,⟨Z522,Z1537,(R u14 Z2342 14),Z3430⟩,⟨Z897,(R u114 Z1754 114),Z2606,Z3817⟩,⟨(R u21 Z1086 21),(R u101 Z1941 101),Z2875,Z4035⟩⟩,⟨⟨Z182,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2219,Z3258⟩,⟨Z565,Z1575,(R Z2379 u78 78),Z3506⟩,⟨Z944,(R Z1788 u33 33),(R u116 (R u114 Z2684 114) 116),Z3903⟩,⟨(R u21 Z1144 21),(R u101 Z1997 101),(R u121 Z2935 121),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4117,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1199,Z2045,(R u121 Z3041 121)⟩,⟨(R u10 (R u1 Z408 1) 10),(R Z1470 u157 157),Z2268,Z3306⟩,⟨(R u14 (R u10 Z677 10) 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2432 u79 79),Z3642⟩,⟨Z995,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u114 Z2797 114),Z3938⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4150,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1226,(R u57 Z2074 57),(R Z3155 u117 117)⟩,⟨(R u10 Z473 10),(R u14 Z1512 14),(R u101 Z2316 101),Z3323⟩,⟨Z796,(R Z1658 u92 92),Z2485,Z3754⟩,⟨(R u85 Z1062 85),(R u37 Z1910 37),Z2841,Z4018⟩⟩,⟨⟨Z160,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2169 u74 74) u122 122),Z3211⟩,⟨(R Z534 u15 15),(R Z1547 u78 78),Z2346,Z3470⟩,⟨Z920,(R u114 Z1758 114),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3823⟩,⟨(R u85 Z1106 85),(R u37 Z1961 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4046⟩⟩,⟨⟨Z190,Z1381,Z2250,Z3262⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1579 u15 15),Z2387,Z3522⟩,⟨Z956,Z1799,(R u116 (R u114 Z2688 114) 116),Z3909⟩,⟨(R u85 Z1166 85),Z2009,(R u121 Z2939 121),Z4070⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
