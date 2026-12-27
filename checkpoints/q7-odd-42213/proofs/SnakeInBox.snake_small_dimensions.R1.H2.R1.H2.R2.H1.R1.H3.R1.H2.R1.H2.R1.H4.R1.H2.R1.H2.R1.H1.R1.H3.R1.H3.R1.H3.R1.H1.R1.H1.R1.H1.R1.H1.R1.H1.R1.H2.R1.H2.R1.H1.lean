import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2472079 : Store4 := (node (node (node (node (node (lf 57349) (lf 104465886920854) (lf 57181181870116) (lf 57349)) (node (lf 7674638256168252850312) (lf 630853) (lf 811091) (lf 7674638256168252850312)) (node (lf 103914654638235) (lf 7449747535) (lf 3211569) (lf 103914654638235)) (node (lf 7315234853) (lf 123159866687640) (lf 117658213859356) (lf 7315234853))) (node (node (lf 13221568645) (lf 11658630518499585654812) (lf 62129454243913) (lf 13221568645)) (node (lf 47830433718291) (lf 127008023060679) (lf 141304358756543) (lf 47830433718291)) (node (lf 123705863938201) (lf 62127843434513) (lf 3244363) (lf 123705863938201)) (node (lf 7449600047) (lf 6241755165) (lf 123157516910646) (lf 7449600047))) (node (node (lf 13355901063) (lf 11732417495893935570990) (lf 69826572574823) (lf 13355901063)) (node (lf 819738705199775878) (lf 114912455614601) (lf 3195139) (lf 819738705199775878)) (node (lf 1368103) (lf 132505178579089) (lf 3309933) (lf 1368103)) (node (lf 11215908654132681342992) (lf 12913288357382577635406) (lf 126458199326806) (lf 11215908654132681342992))) (node (node (lf 110511187435657) (lf 35738289045536) (lf 1144045712428351662) (lf 110511187435657)) (node (lf 972865490711134344) (lf 1679437) (lf 3277079) (lf 972865490711134344)) (node (lf 96768164659336) (lf 51682885648454) (lf 131951059927056) (lf 96768164659336)) (node (lf 417811) (lf 53332488618016) (lf 417811) (lf 417811)))) (node (node (node (lf 1106053) (lf 4228341787) (lf 61029808136231) (lf 1106053)) (node (lf 369322658980085779) (lf 1630279) (lf 8523833435) (lf 369322658980085779)) (node (lf 18143888220177) (lf 6375989263) (lf 3326269) (lf 18143888220177)) (node (lf 12684992677) (lf 6376104027) (lf 139648446742556) (lf 12684992677))) (node (node (lf 13221798021) (lf 106115557073053) (lf 860233) (lf 13221798021)) (node (lf 47832446984211) (lf 963883583378350214) (lf 140203706269886) (lf 47832446984211)) (node (lf 106113677861009) (lf 62128917192777) (lf 3293521) (lf 106113677861009)) (node (lf 16040468655) (lf 15101305037) (lf 109964048269376) (lf 16040468655))) (node (node (lf 40133852209159) (lf 140200686117051) (lf 69826572574767) (lf 40133852209159)) (node (lf 17593863946248) (lf 936859236700815496) (lf 3293443) (lf 17593863946248)) (node (lf 1324087980348203014) (lf 8855378520966094717072) (lf 3219847) (lf 1324087980348203014)) (node (lf 132504104607919) (lf 140202833862871) (lf 131956428636256) (lf 132504104607919))) (node (node (lf 42333143965709) (lf 106115691323553) (lf 508967238012370992) (lf 42333143965709)) (node (lf 120407060603027) (lf 6241755205) (lf 3326235) (lf 120407060603027)) (node (lf 385069) (lf 122610110881943) (lf 100065759117336) (lf 385069)) (node (lf 491570) (lf 123709890896033) (lf 491570) (lf 491570)))) (node (node (node (lf 1089541) (lf 12819325083) (lf 495453140528185382) (lf 1089541)) (node (lf 84672462880915) (lf 47833655336967) (lf 2089087) (lf 84672462880915)) (node (lf 53330676293661) (lf 14027448463) (lf 3350935) (lf 53330676293661)) (node (lf 8707709976289488437388) (lf 122060556427418) (lf 1753174) (lf 8707709976289488437388))) (node (node (lf 2617319431) (lf 1564735) (lf 7584194605) (lf 2617319431)) (node (lf 10256777044238822162438) (lf 44535120453701) (lf 141304358904033) (lf 10256777044238822162438)) (node (lf 864779649611399312) (lf 123709085573321) (lf 3293533) (lf 864779649611399312)) (node (lf 12819226767) (lf 69825498701915) (lf 131954281152576) (lf 12819226767))) (node (node (lf 9740205138888510980100) (lf 140200551866551) (lf 132507192058063) (lf 9740205138888510980100)) (node (lf 17593863946248) (lf 647245) (lf 3178761) (lf 17593863946248)) (node (lf 15503581351) (lf 5839151123) (lf 85771570872336) (lf 15503581351)) (node (lf 106114751766673) (lf 1843297) (lf 139654083887216) (lf 106114751766673))) (node (node (lf 112710479126669) (lf 1153027620231151776) (lf 1153054011731837136) (lf 112710479126669)) (node (lf 119859250954395) (lf 14832771277) (lf 3227943) (lf 119859250954395)) (node (lf 1532077) (lf 122060287959190) (lf 123155503644696) (lf 1532077)) (node (lf 34088551858214) (lf 9445746397715736690848) (lf 34088551858214) (lf 34088551858214)))) (node (node (node (lf 4630814725) (lf 4094124061) (lf 15503769766) (lf 4630814725)) (node (lf 85771907383428) (lf 12027664488512367419398) (lf 69827176546398) (lf 85771907383428)) (node (lf 53330676293649) (lf 1712209) (lf 3293511) (lf 53330676293649)) (node (lf 4228243495) (lf 6241869853) (lf 2080894) (lf 4228243495))) (node (node (lf 4765048839) (lf 69823350956087) (lf 132507057627309) (lf 4765048839)) (node (lf 118207768879239) (lf 468418346611163144) (lf 17248952513) (lf 118207768879239)) (node (lf 368677) (lf 132505178579145) (lf 3293535) (lf 368677)) (node (lf 62126769446959) (lf 69825364451415) (lf 126457259802696) (lf 62126769446959))) (node (node (lf 10268778629) (lf 35738356260897) (lf 140203773452495) (lf 10268778629)) (node (lf 88520954912905) (lf 1695949) (lf 3326217) (lf 88520954912905)) (node (lf 127005875298439) (lf 671812) (lf 109960827043856) (lf 127005875298439)) (node (lf 16174686353) (lf 53332555735073) (lf 16174686353) (lf 16174686353))) (node (node (lf 26940249612297) (lf 1613893) (lf 1153054011597390000) (lf 26940249612297)) (node (lf 51131384602653) (lf 15906480269) (lf 3244331) (lf 51131384602653)) (node (lf 4094042157) (lf 123709622509721) (lf 1277980) (lf 4094042157)) (node (lf 104465886920854) (lf 6644342821) (lf 104465886920854) (lf 104465886920854))))) (node (node (node (node (lf 155653) (lf 4228358203) (lf 1892455) (lf 155653)) (node (lf 7674638256168252833928) (lf 565253) (lf 811059) (lf 7674638256168252833928)) (node (lf 8117288054694580748428) (lf 6375989319) (lf 3178813) (lf 8117288054694580748428)) (node (lf 7315365933) (lf 119311374549144) (lf 123155772080156) (lf 7315365933))) (node (node (lf 11074117765) (lf 106115557187741) (lf 7047274569) (lf 11074117765)) (node (lf 30238247673863) (lf 118210990497927) (lf 140754603065566) (lf 30238247673863)) (node (lf 106113677893777) (lf 53331750395977) (lf 3260747) (lf 106113677893777)) (node (lf 4058562945784431820814) (lf 12839366271999406604316) (lf 126456051843126) (lf 4058562945784431820814))) (node (node (lf 13356032135) (lf 11732696719620923932718) (lf 62129856897103) (lf 13356032135)) (node (lf 963853893275631750) (lf 119310502125705) (lf 3227907) (lf 963853893275631750)) (node (lf 30239724199943) (lf 132506252353737) (lf 3285391) (lf 30239724199943)) (node (lf 11216124826914795126800) (lf 123710025195735) (lf 131955757547606) (lf 11216124826914795126800))) (node (node (lf 13490069641) (lf 35738154827808) (lf 1974385) (lf 13490069641)) (node (lf 972865490711117960) (lf 5436448837) (lf 3293463) (lf 972865490711117960)) (node (lf 11141415048) (lf 51682885648406) (lf 139647641436176) (lf 11141415048)) (node (lf 3959873587) (lf 123710025212065) (lf 3959873587) (lf 3959873587)))) (node (node (node (lf 1204357) (lf 4501284810151336230938) (lf 495453140528414790) (lf 1204357)) (node (lf 10134659219) (lf 47834058006599) (lf 8523833403) (lf 10134659219)) (node (lf 35736342732825) (lf 14027448519) (lf 3211583) (lf 35736342732825)) (node (lf 15906218149) (lf 8255152219) (lf 1490998) (lf 15906218149))) (node (node (lf 7231862348606289805445) (lf 12953559213) (lf 7584161865) (lf 7231862348606289805445)) (node (lf 47832446984199) (lf 1035941177416278150) (lf 17249067249) (lf 47832446984199)) (node (lf 123705863905425) (lf 53331750363153) (lf 3178845) (lf 123705863905425)) (node (lf 12819226791) (lf 15101304989) (lf 117660629778496) (lf 12819226791))) (node (node (lf 40133852209157) (lf 106115691372719) (lf 69826438291535) (lf 40133852209157)) (node (lf 17593863946248) (lf 972888033719779464) (lf 3318163) (lf 17593863946248)) (node (lf 1324114368627269638) (lf 712787) (lf 3309947) (lf 1324114368627269638)) (node (lf 12953460909) (lf 140202833862863) (lf 139653010145376) (lf 12953460909))) (node (node (lf 9887797121270329483268) (lf 141300197728433) (lf 508966138500743216) (lf 9887797121270329483268)) (node (lf 120409073885339) (lf 5167947789) (lf 3326241) (lf 120409073885339)) (node (lf 483375) (lf 122609976533143) (lf 105563317338136) (lf 483375)) (node (lf 409636) (lf 9445746397716005191888) (lf 409636) (lf 409636)))) (node (node (node (lf 2483101701) (lf 104466222637210) (lf 15973802182) (lf 2483101701)) (node (lf 86321931657363) (lf 56629748359175) (lf 69827243663423) (lf 86321931657363)) (node (lf 35736342700049) (lf 14966972615) (lf 3162439) (lf 35736342700049)) (node (lf 3288719399) (lf 1810525) (lf 1835104) (lf 3288719399))) (node (node (lf 4764803079) (lf 35738356244535) (lf 1639371844329504812) (lf 4764803079)) (node (lf 100615582834835) (lf 44535120437257) (lf 141304358904001) (lf 100615582834835)) (node (lf 1008894837687255184) (lf 132505178595529) (lf 3342685) (lf 1008894837687255184)) (node (lf 16040583343) (lf 53332690001999) (lf 139650862661696) (lf 16040583343))) (node (node (lf 10268778631) (lf 140200551833775) (lf 132507192058031) (lf 10268778631)) (node (lf 2147688456) (lf 745549) (lf 3211529) (lf 2147688456)) (node (lf 12282290311) (lf 6107586579) (lf 1179664) (lf 12282290311)) (node (lf 132504104607917) (lf 53332690051153) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 112710479093893) (lf 9445602264933595480224) (lf 1153054011731837104) (lf 112710479093893)) (node (lf 119859250946194) (lf 15906513101) (lf 3309863) (lf 119859250946194)) (node (lf 12483674284) (lf 118761685827734) (lf 126454038577176) (lf 12483674284)) (node (lf 34088551858198) (lf 9445746396616225063072) (lf 34088551858198) (lf 34088551858198)))) (node (node (node (lf 9463472261) (lf 4362575917) (lf 860263) (lf 9463472261)) (node (lf 85772108734596) (lf 12027736546106405347334) (lf 69827176546366) (lf 85772108734596)) (node (lf 10625756967207516209168) (lf 53331750412361) (lf 3342663) (lf 10625756967207516209168)) (node (lf 3154436111) (lf 6510321741) (lf 105565330604086) (lf 3154436111))) (node (node (lf 10134560903) (lf 69823350956079) (lf 15906480301) (lf 10134560903)) (node (lf 118209782161559) (lf 468418346611146760) (lf 17248821441) (lf 118209782161559)) (node (lf 303109) (lf 114912724066449) (lf 3318163) (lf 303109)) (node (lf 62125695688721) (lf 69825364418639) (lf 131954818023496) (lf 62125695688721))) (node (node (lf 110511187370117) (lf 35738221944865) (lf 140203773452463) (lf 110511187370117)) (node (lf 720660063086346376) (lf 1794253) (lf 3244301) (lf 720660063086346376)) (node (lf 1035927981531652230) (lf 753732) (lf 117657408552976) (lf 1035927981531652230)) (node (lf 132504104607889) (lf 53332622934096) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 2951695233922430500872) (lf 5167980613) (lf 1007715) (lf 2951695233922430500872)) (node (lf 270233571774644236) (lf 1695823) (lf 3260715) (lf 270233571774644236)) (node (lf 7315267629) (lf 119311441666201) (lf 100066027552796) (lf 7315267629)) (node (lf 12752183462) (lf 7046996005) (lf 12752183462) (lf 12752183462))))) (node (node (node (node (lf 155655) (lf 4094124083) (lf 61029808365639) (lf 155655)) (node (lf 1812127763) (lf 112713432342661) (lf 679987) (lf 1812127763)) (node (lf 8117414157133615890572) (lf 7449731143) (lf 3277117) (lf 8117414157133615890572)) (node (lf 11879686309) (lf 123159866572952) (lf 126454307012636) (lf 11879686309))) (node (node (lf 11074183301) (lf 12953559227) (lf 925801) (lf 11074183301)) (node (lf 47830433718279) (lf 127008023109831) (lf 140754603065534) (lf 47830433718279)) (node (lf 123705863938193) (lf 62127843418185) (lf 3293515) (lf 123705863938193)) (node (lf 11879702695) (lf 15101305051) (lf 131953610063926) (lf 11879702695))) (node (node (lf 1122313) (lf 11732696719070832541742) (lf 62129856897071) (lf 1122313)) (node (lf 1253401) (lf 972891882211819716) (lf 3252619) (lf 1253401)) (node (lf 56628540203047) (lf 132505178546321) (lf 3252619) (lf 56628540203047)) (node (lf 12953460911) (lf 140202833862875) (lf 139652339056726) (lf 12953460911))) (node (node (lf 13490135177) (lf 106115691421873) (lf 508967238281003088) (lf 13490135177)) (node (lf 1270064576834273307) (lf 6241787981) (lf 3326231) (lf 1270064576834273307)) (node (lf 11812520072) (lf 47834259308566) (lf 85772107743256) (lf 11812520072)) (node (lf 3691405331) (lf 123710025179297) (lf 3691405331) (lf 3691405331)))) (node (node (node (lf 1204359) (lf 12819341499) (lf 495453140528414758) (lf 1204359)) (node (lf 10403094675) (lf 56630151028807) (lf 1702429936633724986) (lf 10403094675)) (node (lf 53328528777241) (lf 14966989007) (lf 3277119) (lf 53328528777241)) (node (lf 15906349229) (lf 6376087635) (lf 1572928) (lf 15906349229))) (node (node (lf 1105927) (lf 12953559197) (lf 1941613) (lf 1105927)) (node (lf 10256632912558071889926) (lf 1035945575865442438) (lf 17249067233) (lf 10256632912558071889926)) (node (lf 123708011454617) (lf 62128917192721) (lf 3244381) (lf 123708011454617)) (node (lf 11745419407) (lf 14832738461) (lf 123158187999296) (lf 11745419407))) (node (node (lf 40133852274697) (lf 140200686117047) (lf 69826438291503) (lf 40133852274697)) (node (lf 2147688470) (lf 972891882211819656) (lf 3326211) (lf 2147688470)) (node (lf 1324114369164140550) (lf 745555) (lf 3342715) (lf 1324114369164140550)) (node (lf 11879686289) (lf 140202699612375) (lf 131956831289446) (lf 11879686289))) (node (node (lf 86321394720901) (lf 869299194305052832) (lf 132507192107217) (lf 86321394720901)) (node (lf 102265051635858) (lf 7315628109) (lf 3162407) (lf 102265051635858)) (node (lf 163831125229612) (lf 122060287959238) (lf 109961363914776) (lf 163831125229612)) (node (lf 491556) (lf 9445746397716005191840) (lf 491556) (lf 491556)))) (node (node (node (lf 4630585349) (lf 1548349) (lf 15973802150) (lf 4630585349)) (node (lf 86321931657349) (lf 56630687948871) (lf 69827243532351) (lf 86321931657349)) (node (lf 53328528744465) (lf 16040714439) (lf 3211591) (lf 53328528744465)) (node (lf 4228259887) (lf 6510321755) (lf 1884262) (lf 4228259887))) (node (node (lf 2617434119) (lf 69823350956091) (lf 16175177933) (lf 2617434119)) (node (lf 118207768879251) (lf 468418346611163204) (lf 141304358772929) (lf 118207768879251)) (node (lf 1008911880453062800) (lf 132506252353743) (lf 3211615) (lf 1008911880453062800)) (node (lf 1450033) (lf 69825498701911) (lf 117661166649416) (lf 1450033))) (node (node (lf 13490004103) (lf 864796144299327662) (lf 140203907735759) (lf 13490004103)) (node (lf 88520954929301) (lf 745551) (lf 3227913) (lf 88520954929301)) (node (lf 15503646887) (lf 6174687300) (lf 100065222246416) (lf 15503646887)) (node (lf 12953460881) (lf 53332690051105) (lf 12953460881) (lf 12953460881))) (node (node (lf 918820095555379332) (lf 1153027620231053472) (lf 9445818464107209818288) (lf 918820095555379332)) (node (lf 1286173) (lf 15906480325) (lf 3162411) (lf 1286173)) (node (lf 1417261) (lf 122060220711062) (lf 131951596797976) (lf 1417261)) (node (lf 30239925518358) (lf 843875) (lf 30239925518358) (lf 30239925518358)))) (node (node (node (lf 10000343173) (lf 4362575901) (lf 7047274569) (lf 10000343173)) (node (lf 1237015) (lf 12027736550504854511622) (lf 69827176415294) (lf 1237015)) (node (lf 88521223381137) (lf 62127843434569) (lf 3162443) (lf 88521223381137)) (node (lf 7449468967) (lf 6510321693) (lf 109963377180726) (lf 7449468967))) (node (node (lf 13355786375) (lf 69823216705591) (lf 131957301805228) (lf 13355786375)) (node (lf 118209782145171) (lf 114912455614661) (lf 3162371) (lf 118209782145171)) (node (lf 11611185285) (lf 132506252353741) (lf 3342687) (lf 11611185285)) (node (lf 62126769446957) (lf 12913153249393756520526) (lf 139651399532616) (lf 62126769446957))) (node (node (lf 13490004101) (lf 35738289143856) (lf 1080995317645164718) (lf 13490004101)) (node (lf 972865490711134356) (lf 1794255) (lf 3211543) (lf 972865490711134356)) (node (lf 96768164659336) (lf 1761367) (lf 123154966773776) (lf 96768164659336)) (node (lf 450611) (lf 53332622934048) (lf 450611) (lf 450611))) (node (node (lf 6493974569610265067656) (lf 598085) (lf 1007699) (lf 6493974569610265067656)) (node (lf 414348759850500108) (lf 5436465223) (lf 3309867) (lf 414348759850500108)) (node (lf 4094009381) (lf 123709622395033) (lf 105563585773596) (lf 4094009381)) (node (lf 12752183446) (lf 7315431461) (lf 12752183446) (lf 12752183446))))) (node (node (node (node (lf 141838207991812) (lf 8254890043) (lf 56631493189671) (lf 141838207991812)) (node (lf 5570224147) (lf 13691822212) (lf 67076786634802) (lf 5570224147)) (node (lf 1318945) (lf 7449862223) (lf 3309885) (lf 1318945)) (node (lf 12685025453) (lf 1794139) (lf 131951865233436) (lf 12685025453))) (node (node (lf 13221666949) (lf 12685107357) (lf 7584161865) (lf 13221666949)) (node (lf 47832447000599) (lf 127008023044231) (lf 140754602934462) (lf 47832447000599)) (node (lf 123708011454621) (lf 62128917192781) (lf 3342667) (lf 123708011454621)) (node (lf 12819243183) (lf 14832853149) (lf 139650191573046) (lf 12819243183))) (node (node (lf 13745036271623) (lf 106115691405495) (lf 69826572574799) (lf 13745036271623)) (node (lf 18143619768329) (lf 7969930299079227113608) (lf 3260675) (lf 18143619768329)) (node (lf 56628540137479) (lf 132506252353681) (lf 3187075) (lf 56628540137479)) (node (lf 106114751783057) (lf 123710025162959) (lf 126458870415456) (lf 106114751783057))) (node (node (lf 7379382255801213173892) (lf 106115691421857) (lf 508967238281003056) (lf 7379382255801213173892)) (node (lf 1270064576834265106) (lf 7315529805) (lf 3244315) (lf 1270064576834265106)) (node (lf 11812503688) (lf 51682885550102) (lf 1245208) (lf 11812503688)) (node (lf 4026941476) (lf 123709890961569) (lf 4026941476) (lf 4026941476)))) (node (node (node (lf 9798992004) (lf 12685107355) (lf 468430992672604198) (lf 9798992004)) (node (lf 10403111059) (lf 56630687899719) (lf 140753327849660) (lf 10403111059)) (node (lf 53328528777233) (lf 16040730831) (lf 3326271) (lf 53328528777233)) (node (lf 15906218125) (lf 8255168603) (lf 1638472) (lf 15906218125))) (node (node (lf 1543577607) (lf 12684992669) (lf 7584194637) (lf 1543577607)) (node (lf 10256777027746147745798) (lf 1646665) (lf 17249067201) (lf 10256777027746147745798)) (node (lf 123708011454609) (lf 101553901350691461298487312) (lf 3277149) (lf 123708011454609)) (node (lf 16040452263) (lf 1826911) (lf 126456722931776) (lf 16040452263))) (node (node (lf 9739988966106397196292) (lf 140200686117039) (lf 140203907735783) (lf 9739988966106397196292)) (node (lf 1677901832) (lf 972891882211803272) (lf 3350935) (lf 1677901832)) (node (lf 12282355879) (lf 679955) (lf 83572547584016) (lf 12282355879)) (node (lf 16174686381) (lf 140202699579599) (lf 139653412798566) (lf 16174686381))) (node (node (lf 95118293082253) (lf 1153027620231151792) (lf 132507192107185) (lf 95118293082253)) (node (lf 119857237680274) (lf 14027432133) (lf 3211559) (lf 119857237680274)) (node (lf 1433773) (lf 999917878962077846) (lf 117657945423896) (lf 1433773)) (node (lf 1499191) (lf 9445746397716005126304) (lf 1499191) (lf 1499191)))) (node (node (node (lf 4630618117) (lf 4362575931) (lf 130857387475110) (lf 4630618117)) (node (lf 85772108734610) (lf 56630687883271) (lf 69826438225983) (lf 85772108734610)) (node (lf 53330676293657) (lf 16040845519) (lf 3227975) (lf 53330676293657)) (node (lf 7449485359) (lf 53332555816989) (lf 1966192) (lf 7449485359))) (node (node (lf 4764917767) (lf 35738356211759) (lf 16175177901) (lf 4764917767)) (node (lf 100615582834823) (lf 468414498119122952) (lf 17248952545) (lf 100615582834823)) (node (lf 1351717) (lf 123709085556937) (lf 3244383) (lf 1351717)) (node (lf 35737416622097) (lf 69825498701903) (lf 123158724870216) (lf 35737416622097))) (node (node (lf 84122371432581) (lf 1581121) (lf 140203907735727) (lf 84122371432581)) (node (lf 119307280507029) (lf 181425459019852) (lf 3293449) (lf 119307280507029)) (node (lf 127005875364007) (lf 753746) (lf 105562780467216) (lf 127005875364007)) (node (lf 16174817457) (lf 53332689952801) (lf 16174817457) (lf 16174817457))) (node (node (lf 113261375774854) (lf 1153027620096835744) (lf 1153054011731607728) (lf 113261375774854)) (node (lf 51131384569883) (lf 13758931085) (lf 3195179) (lf 51131384569883)) (node (lf 3288703013) (lf 123709622509769) (lf 139648178307096) (lf 3288703013)) (node (lf 105015642742935) (lf 7315677221) (lf 105015642742935) (lf 105015642742935)))) (node (node (node (lf 11074084997) (lf 4094009373) (lf 7584161895) (lf 11074084997)) (node (lf 30238247673875) (lf 118211393167559) (lf 69826371108926) (lf 30238247673875)) (node (lf 106113677893785) (lf 62128917192783) (lf 3195211) (lf 106113677893785)) (node (lf 4228243471) (lf 53332555702301) (lf 117659958689846) (lf 4228243471))) (node (node (lf 11208351879) (lf 69823216672815) (lf 1957999) (lf 11208351879)) (node (lf 118209782145159) (lf 119311039013063) (lf 3187075) (lf 118209782145159)) (node (lf 11544076420) (lf 123709085556881) (lf 3178861) (lf 11544076420)) (node (lf 62126769446929) (lf 12913288357932669026382) (lf 123159664394326) (lf 62126769446929))) (node (node (lf 10268844169) (lf 35738289143840) (lf 1144046262788145326) (lf 10268844169)) (node (lf 972861642219094152) (lf 14631420108) (lf 3227927) (lf 972861642219094152)) (node (lf 11812520100) (lf 52232641372183) (lf 126453501706256) (lf 11812520100)) (node (lf 483379) (lf 53332622835744) (lf 483379) (lf 483379))) (node (node (lf 7674638247921714299016) (lf 4899512325) (lf 1007667) (lf 7674638247921714299016)) (node (lf 88521223397525) (lf 6376005711) (lf 3326251) (lf 88521223397525)) (node (lf 3020201997) (lf 123159866687688) (lf 109961632350236) (lf 3020201997)) (node (lf 12282282134) (lf 59380608024644) (lf 12282282134) (lf 12282282134))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8a2e9c28f06c1 0x93c0b945d58696 0x11f424e45d78492 0x176e0ee81e88bb3) (w 0x8022eec3cf06d9 0x5cc12984a5035e 0x177e2478227045e 0x126a2f0c0a70199)) (q (w 0x23407645e38882 0x83c079408d81fe 0x7ca079c103020a 0xd2c1ab40ff83ba) (w 0xf1c14f836e8207 0x179e1fa840a8bcb 0x164a2f4c5490a3d 0x17b607085eb825a))) (q (q (w 0x16fa2f7c4b507d9 0x16d22f8c5b706f6 0x17c62f8837906fa 0x16322f6c5ed0b59) (w 0x17b607085ed025a 0xa842f9c1550831 0x16ac2d485af0b36 0x17de15083728beb)) (q (w 0x16b22fcc34b06b1 0x164a2fdc5a906fa 0x15e22fec58f06fa 0x18062c685ff823e) (w 0x7aa301c1cb02e5 0x66c0f8460583ba 0x8c4130419b833e 0x132e26584e2833f)))) (q (q (q (w 0xb5c27e853b0a49 0x115c0b944e382da 0x18260a981fe8c0f 0x3a305c1d704dd) (w 0x133c27f460d8546 0x54c0fc44ff82da 0x137e2a284de8c1f 0xb32308c441093d)) (q (w 0x1392177c2cb05de 0x6140b944e5899e 0x184e21a848e830b 0x53c0fc4615875a) (w 0x186612881728c2f 0x186e090811f0b59 0x123a30ec1210b25 0x122424e461f885a))) (q (q (w 0x188e1d483ea8c43 0xd62312c3a705bd 0x13f40b64627890a 0x18a60aa81fe89fb) (w 0x127a074c0e90721 0x2d4007462b887e 0x3a317c0b90c5b 0x592318c0b70166)) (q (w 0x8b413b463383ae 0x8e40f84635823e 0x18e6049800e8c6f 0x254071463b812a) (w 0x18fe24281e88c7b 0x1c29085450985 0x7740f3464185ae 0x190e1da836083cf))))) (q (q (q (q (w 0x7c2322c23904c1 0x7740f846478906 0x89c11781728c93 0x192e1d68624844f) (w 0x133203bc1ad00ed 0x12041ff41ad899e 0x133e1a58360899b 0xd5a326c2390c91)) (q (w 0x9f42d4464f873a 0x194e19483e08ca3 0x5b232ac32d07bd 0x130c26284f989f2) (w 0x130c0034657800e 0xcb41f044c3898a 0x9f42ce44c5822a 0x196e0a881728cb3))) (q (q (w 0xd6a32ec1d504d9 0x11fc0f4465f8ca2 0x198e13e835a8cc3 0xffa332c1550b39) (w 0x148416b466788f6 0x19a608b858c8a43 0xad2329c1170ca5 0x1562213c27d084e)) (q (w 0xd62335c329065a 0x11fc24e466d84f2 0x12fc25e80068cdf 0x12fe0538364897b) (w 0x7d2338c39d07b9 0x17a429a467383ba 0x19d61e085e985ae 0x166233bc09d06c9)))) (q (q (q (w 0xbcc2394679876a 0x1204205467b88ee 0x110424c467d86ca 0x1a061e1836c8cff) (w 0xdca341c0bd06e5 0x5ca1f2c37507ca 0xd62111c2230452 0xfd420646858ca2)) (q (w 0x1a2618a845e8d0f 0x1a2e225844d09c5 0x102a346c39307d5 0xcdc1f9468f88f6) (w 0x16c31e46918752 0x1a560d282748d27 0x91c12581d302e5 0x5ca34bc27104ee))) (q (q (w 0x9340fd4699848e 0x6160d381848d37 0x9d434ec1a90949 0xbcc1f9469f8bae) (w 0x6b60d6800685e7 0x1a8610a823104e1 0x7ea30cc2530c31 0x1a8e12984a5035e)) (q (w 0x1a960a0823103f1 0x7e2353c44108cd 0x18640fe46a9834a 0x1ab61fa840e8d57) (w 0x5ca357c3430599 0x1a74358c22b044a 0x92c35482748d3b 0xfe01f80768d53)))))) (q (q (q (q (q (w 0x1a7203bc3770bc9 0x1324003426b84d6 0x130626080068993 0x5b2003c4c7000d) (w 0x13dc0b644c789ea 0x5b627d816c89eb 0xb5a27bc51d05ad 0x148c16b44fb8a3e)) (q (w 0x147e29282d68a3b 0x123216bc52705ad 0x152c24645238a9a 0x13b62a384ec891b) (w 0x131a289c5470a25 0x151c27b44c78a8e 0x13062a484c089ef 0x13ea27ac54909e9))) (q (q (w 0x151426a44fb8a92 0x13c62a284f089ab 0x1a28bc5450a2d 0x150c0b640078a86) (w 0x14762a1851c82db 0x146226bc53b09ad 0x14ec29445198a76 0x149e29d85308a4b)) (q (w 0x1322294c53b0a71 0x14ec28f44c98a76 0x143e288850e8a3f 0x1362274c51109d1) (w 0x144428444d98a22 0x13ae28884ea8a13 0x7aa132c26504d5 0x77c32b426b8906)))) (q (q (q (w 0x874131451183c2 0x129c0d982548a63 0xa4426142558946 0xd461b1836706a2) (w 0x174229cc1bf04c1 0x10942d2453b884a 0x1516214858e8a87 0x17322a3c4290b39)) (q (w 0x3a2a4c41b084a 0xcd41f5454b82a6 0x7ec1288184866b 0x9460aa816502c6) (w 0x9d22a6c1550829 0x1ac413285e5849e 0x71c0e8869884cb 0x9d20e8c27704e2))) (q (q (w 0x1ac40e386998496 0x99413841c783a2 0xd3c1a6864083a3 0x1ace19482ba8d3b) (w 0xdd235ac39d06b5 0x189c0f446b7875e 0x1aee04f84c28d73 0xb5a310c3b10c41)) (q (w 0x121a35ec31f064e 0x10bc23244938926 0x2c400384e08d7f 0x1b0e0f281f28d83) (w 0xe541aa46c5813e 0x1b261d883dc8d8f 0xfe424346cb872a 0x162c12685988d9b))))) (q (q (q (q (w 0x1b4624281f28d9f 0x1b22282c16d0a09 0xa7c2ee46c9872e 0x1b5623f81f08da7) (w 0x90236bc4af094d 0xf8236cc50f0916 0x28c35d46db864e 0x1b7609185528d77)) (q (w 0x80c121816d0a19 0x6540cb849a8487 0x6540cb849e8dbf 0x13dc29f84328dc3) (w 0x64c36a86de8a7f 0xa841b646d5832a 0x1b9625584a28dc7 0x129a373c44f0945))) (q (q (w 0xdc20746e9849a 0x65c0c986868dd7 0xd6c140869c8ddb 0xc1c20546ef86ae) (w 0x1baa379c3030de3 0x113c23b46eb806a 0x1bde1fa83fe8deb 0x169237cc31b0a41)) (q (w 0x127237dc59b0972 0xffa37ec2350916 0xa8420946ff85da 0x1c0e1fa86ea8e03) (w 0x121a382c3450591 0xebc1b743f787ee 0xedc24e47078512 0x1c2e245849a8e13)))) (q (q (q (w 0x55e22981570829 0x129a286c50d0489 0x1bf4271470d8c32 0x12cc2eb84a68e1f) (w 0x74c2eb84a48e23 0xa8416647138966 0xccc19c82de8e2b 0xedc1d8851e8e2f)) (q (w 0xedc1d885208e33 0xf061c483c08e37 0x5ca363c34d0d8d 0xdd238ec1d30392) (w 0xa7c16f471f8512 0x1c8e17183fe8e43 0x1c9617782870595 0x8616680210589))) (q (q (w 0x1172166c2870589 0x1c9e25384a30366 0xdbe15180bf06dd 0xf7a22fc30f08bd) (w 0x1ca618d82b50606 0x1bc2376c6ed04c1 0x1bcc1ef46f1851a 0x1cae01c82988de7)) (q (w 0x1cb611b814503e1 0x1aec397c14703e9 0x1cc627e84f90992 0x1cce18082fd0815) (w 0x53c0fd46f38de6 0x1cde1e6836c8e6b 0x1e00384e10159 0x7e2270c23904bd))))))) (q (q (q (q (q (q (w 0xcc41f84739813a 0x74612681d08e77 0x894358871d0d31 0x113c389473d8d2e) (w 0x1cfe13e82b68e27 0xdcc1e3803d0555 0x2ec1b8403d86e2 0x74625781d08e83)) (q (w 0x1cf23a1c4af0949 0xca41ef473d8972 0x1d1e05d83728e8b 0x8a6114869f0445) (w 0x1a7e221828d0815 0x38a3a4c5d704e1 0x36a3a5c0dd0076 0x14fa02bc09500ae))) (q (q (w 0x2940d6474d8302 0xb5c1a8874f8142 0x9f420043518a42 0x1d4e1a184788ea3) (w 0xd5a097c12f038d 0x3320e3c389071a 0x45c066438d821a 0x1ce03980f28eab)) (q (w 0x18d2079c22d091d 0x19406f475783ae 0xb3601082cc8eb3 0x1d6e1b6804106e1) (w 0x19523aec21d03d1 0xbcc247475f822a 0x12ec09683ec85e7 0x1d8e0eb84788ec3)))) (q (q (q (w 0xe4223ac1a708e9 0x8e412e47658786 0x1da611c81f28ecf 0x1db6053876b83ba) (w 0x1c61a080710105 0xdb21a0c33308ed 0xebc1b8476f8556 0x1dce1a182ce8ee3)) (q (w 0xdf43bac06501c1 0x8417a82868eef 0x7143014779858a 0x1dee1a583648c07) (w 0x1df611e823f09c5 0x102c207819d0291 0x1086210869e8eff 0x159a34fc1190aa5))) (q (q (w 0x12e42474781822e 0xe943b24783845a 0xcc419b82de8ecb 0x108c21585cc8663) (w 0x1e1e30c84a48f0b 0x6e011801b02b9 0x76012801d02b9 0xdfa011c51103d1)) (q (w 0x9606d80dd00c2 0x7740f08019000d 0xd92003c1e903da 0x18605581f50072) (w 0x1232055c2fd0535 0x2fc304448d8a3e 0x1e2602281668a23 0x84c0a9808f0185))))) (q (q (q (q (w 0x113c25240c383f6 0x1e3608480d28f17 0x10f21a0c4550681 0xdfa17cc2f9031e) (w 0x1e3e06e80db00ca 0x1ac236dc39b0db5 0xc341f9479188ae 0x1e4e18c83de861b)) (q (w 0x9343a14795875e 0x1e6602c80e28f2f 0xcf621a833d08f1 0xbca2fbc37b0bed) (w 0x8b430a42f38752 0x1e2e255878a8f37 0x1ab23cdc4b90f35 0x106c34346ad8836))) (q (q (w 0x1c0e20d87028f3b 0x26a097c4bb025d 0x1c9204bc0970016 0xb5a013c2cb004e) (w 0x41204dc3950736 0x7aa17cc48f05f2 0x12b4251479f8276 0x1e8e1d5857c8f43)) (q (w 0x1e96101820503e1 0x65c0ca86470819 0x1e9e029800e8c8f 0xb7a3d4c0a7019d) (w 0x3ca3d5c3a50752 0x2404c47ad895e 0xa5432047af801a 0x1ec62ea83610142)))) (q (q (q (w 0xefe27d8535077d 0x16423d9c42f07fd 0x10a42dd46798cf2 0xcac2dd47b5884a) (w 0x60421947b7865a 0x10ce240840107fe 0xdd2186c30d07d9 0x67423447b98792)) (q (w 0xf1416f47bb8326 0x1a6e0aa869a8f7b 0x7cc0f88035015d 0x1a061508680815f) (w 0x1efe24483b90931 0x138a3e0c51b0535 0x7a23e1c3b90776 0xb941ee47c583be))) (q (q (w 0x13cc0a547c787be 0x106c2d147c98992 0x14425e84d08f97 0x47402f80e08f9b) (w 0x13e427881488f9f 0x1f4e1dd849e8fa3 0x12323eac32908d1 0x123624386ef0716)) (q (w 0x14e007805301c1 0x1d0a3ebc12304e5 0x17400747918f22 0x59400f815e8fb3) (w 0x63c0c68104803f 0x63613e8358820b 0x1f6e1dd828b06c1 0x19023eec6190951)))))) (q (q (q (q (q (w 0x29c0f947df84f6 0x145c14d47e183ba 0x2ec0ff47e38a42 0x38404580e28fcb) (w 0x38e0d687c08117 0x1f060fa8485097d 0x19023f3c0bb01c1 0x19bc0f847e985fe)) (q (w 0x29c36884be8fd7 0x13bc0be84f48da3 0x1fbe05d81f88fdb 0x1fc610b821b09fd) (w 0x1d6c3b747f38136 0x1ce611887388edf 0xaaa3fac11704c1 0x111427140438086))) (q (q (w 0x10c421784e28fef 0x1fe602586ba8863 0x3323fdc6bb09f1 0x9f435c47fd813e) (w 0x20060f086c08fff 0x1c2a401c3bb05ad 0x8542474805846a 0x202631482aa900f)) (q (w 0x1192405c1bd04b9 0xf82406c46902f6 0x6e4271480f8736 0xc43e04811842e) (w 0x3923e0c0a70066 0x13d427740e58412 0xb96172846a8413 0x204e17f83030569)))) (q (q (q (w 0x13f2104c2090295 0x178a11ac23b046a 0x1c0c3bd48158d1e 0x206618282d6902f) (w 0x3ce25d83ab01e5 0x19fc40dc47b0819 0x684206481d8882 0xc64163481f8332)) (q (w 0x208e0c1846a9043 0x193a412c37b0ee9 0xdd2413c75d090a 0xbfc23448099012) (w 0x44c29c4829860e 0x20b625684a69057 0xe8a40bc297102d 0xe8a28ec51d0a5e))) (q (q (w 0xd843a781c70a66 0xd5c1ac82e906ca 0xd0c1c0452f8696 0xe8a417c2cb0592) (w 0xb5414d483185aa 0x42c28d85330746 0x33c06980a50e9e 0xd74144882f008a)) (q (w 0xc0c27b4833818a 0x71c1d1852f0a56 0xd2c1ab835905d2 0x3343a7809a89ef) (w 0xd2c1ab83d50766 0x42407280888a5f 0x6b402886c503ca 0x1f0416b84e909b2))))) (q (q (q (q (w 0x71c174827d0506 0xd5c1ac85e10f52 0x17541a584bf0606 0x49c2c944bf814e) (w 0x20d611c849a8bc3 0xf5441bc01501a5 0xd2c1ac83570a5e 0x141628282208a5f)) (q (w 0x20e610d813903d9 0x127424f838b1031 0x20e43a784c9046a 0x29405082e90506) (w 0x14408484f69033 0xd9406780cd0066 0xeec16b84d90e9e 0xa0c0e3835705d2))) (q (q (w 0x20ee1a5835904fa 0x121a41ec3430589 0xe2c3df829b080a 0x18ac20b42d585aa) (w 0x9fc1458640880b 0x207435286108517 0x5660ac84188c57 0x1a96123824b02e5)) (q (w 0x4ac2a947bf83fa 0xbf41828464907f 0xc1424482d69083 0x1472421c49f093a) (w 0x127424f8489060a 0x211e224849e908b 0x212624582030939 0x16b2425c2fd07bd)))) (q (q (q (w 0xb4441847a38f46 0xe2c103852285a3 0x9ec148828a840f 0x12ac37385948523) (w 0x147417682e48717 0x1b5a172c8290712 0x12b42d646d7849a 0x2a40444831895e)) (q (w 0x200e1dc88028113 0x21362d084b70b49 0xb7a361c0a90d85 0x17ac2b3484f88b2) (w 0x47c096858290a3 0x21560da826c90a7 0x18242bc23709f9 0x1943b9406183ba))) (q (q (w 0x17862f085788ee7 0x9c413b81cb0bad 0x996257826510b3 0x91c301485b8bfe) (w 0x1a6242ec27704e2 0x217411286b10c06 0x1e8423682f88d33 0x117217cc3ef091e)) (q (w 0xc3c23680d70c52 0x35e1f783ed091e 0x30e35580c302e5 0x155432c805f0e09) (w 0x101c0a5455584f2 0x85c10d84fc90bf 0x218e03282ca90c3 0x1abe1be80650d5d)))))))) (q (q (q (q (q (q (q (w 0x10023b9c37d0ee5 0x18742bc486587ea 0xe2e1c5859690cf 0x21a62bc811d0aa5) (w 0x59217cc22705f1 0xdf406f486b83b2 0x8a442c486d80ca 0x12b417c4229896a)) (q (w 0x94c3d0822701ae 0x183a06bc4ad094e 0x39404440b7816e 0xd6400c84c30d86) (w 0xd2c03081dd03d6 0x14bc2b340e589d2 0x7442c642538b26 0x205c1c542f98c02))) (q (q (w 0x80c0d0824489d3 0x6fc29c826308d2 0x4742a984e9048b 0x97c0ba88108a5f) (w 0x1806118861904c2 0x1232307c15503f6 0x130c0f081e9042e 0x12361ac828307ea)) (q (w 0xe6c29080e50b15 0xe241ce83b30136 0x12341c546c38206 0x14bc2a982451023) (w 0xf541e9834b023a 0x39436182f90a1e 0xecc04d839b0a42 0x94c0818389073a)))) (q (q (q (w 0x12342ca452f875e 0xbe41a588110c1e 0xecc1c4839b0a42 0x1b0c081839d07aa) (w 0x19da40bc3af04a6 0x154c2ca8025052e 0x205c27482450c1e 0xf4c1a5835d0a5e)) (q (w 0x1b0c17c850f07aa 0x26c1cd852101ca 0x40c1c4839d0766 0x2042012c3af04a6) (w 0x3c01680b70c02 0xd2c0128093012a 0x148436182f907aa 0xe741c483b30736))) (q (q (w 0x15e41d782530206 0x962c98103073a 0xe241df82e906b1 0x14cc072852c848b) (w 0xd2c1c4824505a2 0x1ec0bc822081cb 0x1424275811b03be 0x14cc06981eb03da)) (q (w 0xb4400a8019002e 0x9141ac82ff0612 0xf44081834b09ee 0x5340d14017804a) (w 0x96410d84ed098e 0x14ac0ef840b04b6 0x7b41818309060e 0xe8c06981eb04d6))))) (q (q (q (q (w 0x5400c80010a3a 0xd6400b84f705d2 0x40c1c4834b0ace 0x162a000c02507a2) (w 0x5e256858d0dd2 0x1ee2c586d70b19 0x1ac08dc1b70a61 0x39c07d817f0046)) (q (w 0x6426184db09ce 0x87408587c503da 0xd9405280a100f6 0x159c1ac83bf0606) (w 0xf441c483af0696 0x40c00083a1004a 0x15ec114859a8003 0x1ae1e8857b0c36))) (q (q (w 0x1ee09681210af9 0x16a207dc5f30b5d 0x219a090c5fb0eea 0x19641ac414d87a2) (w 0x12b41f6837d02ff 0x5341c983af0696 0x35c08180250002 0x40a68393075e)) (q (w 0x5362bc8103004a 0x5e01283af002d 0x102c11885390715 0x12b41818307094e) (w 0xf441d783bf107e 0x5c3ae8483020e 0xe8400080250712 0x166a114c103029a)))) (q (q (q (w 0xdf432c424584ca 0x1652129c4ad07da 0xd94205809d0c52 0x94c1df8303060e) (w 0x5c1ac875d0906 0x40a683a10452 0xe241c983af0696 0x601283d10206)) (q (w 0x40a00bc85f090d 0x401283d101ca 0x6b429186cc804b 0x6410c80f70112) (w 0x9430281e906b2 0xd2c000806103ba 0x62cc81030712 0x2172012c3f50efd))) (q (q (w 0x1752044c127045a 0x20dc1ac40e5813a 0x26a07bc34b0e9e 0x53607b83df05fa) (w 0x9bc0e281cb0185 0x12bc11680c3849a 0x8a62b4856b0aca 0x1ec428d80ab07bd)) (q (w 0x41c06980150e9e 0xd2c1b080a50516 0x1b3c0fe40a58142 0x29412280ab8b1a) (w 0x8a42ea809d06b2 0xe741ca834b06ba 0x29600081030736 0x34c1ef80451041)))))) (q (q (q (q (q (w 0xac4162856c8453 0xf7c18c85f904f2 0xa241e8835d0702 0x2943c0834b06c2) (w 0x5341ab42538002 0x17541b08253022e 0x296000834b014a 0x159c0a6c0a70ba9)) (q (w 0x29600080a504a7 0x9340eb879104dd 0x9ae18a84a284cb 0x177a145c2ad0626) (w 0xcb42ab4297886e 0xab6083811d07be 0x6b41fc8207090d 0x176c1ac82078032))) (q (q (w 0xe7442d42b18c0a 0x63217cc0a50206 0x77415843098696 0xbe617c858c8563) (w 0xd640f5820703d1 0xa5e2558296840f 0x1e4a189c1190ca9 0x9e42aa82c90232)) (q (w 0xe2e2ce85a500ca 0xe2c35582970b2d 0xd84144809d06b2 0x2a4158438b8696) (w 0xc241c9838b0563 0xd2c1b085d5006e 0x29400082f90206 0xf7c18c82c88717)))) (q (q (q (w 0x9e41b082890767 0x14821dfc34b06b2 0x11a418287e3091a 0xdc1ec800704b6) (w 0x12361ac839b072a 0x15621dfc065077d 0x12341df837f0f9e 0xc2404e83d106ba)) (q (w 0x40c1a583610baa 0xe2c18980a5018a 0x123a189c00105f2 0x73c21b81670312) (w 0x12341d941898956 0x1aac13c81890b0e 0xa2404e857b06b2 0xc4c2bf80650726))) (q (q (w 0xd842ea8309073a 0x417c81030696 0x40c15880a5018a 0xd2c2ea8361006e) (w 0x6d40cf40a58002 0x67e14483608313 0xe641a5829106b1 0xac62f985c68523)) (q (w 0x1e3a17cc0a50b25 0x81c1ab43138c76 0x162c04e80aa840f 0x412980010baa) (w 0x13f408d80508157 0x1304264883909a6 0x77c0f680d30032 0x1d7410e82910216))))) (q (q (q (q (w 0x55420685948237 0x1e1c100843f0282 0x119a100c4830c32 0x132427e81b9088a) (w 0x165c420828301c6 0x77c100843702ea 0x38e2168359040e 0x38c14785f30b29)) (q (w 0x27425685790bbe 0xe4c1b080370512 0x1754050834b06ae 0xbe405585670b16) (w 0x159c050811b0002 0xd8401b835706b2 0x405585d50696 0x18c2050c00104a6))) (q (q (w 0x1aaa039c0b300e6 0xb7c03985df020a 0x15f406b83cb078a 0x1ac0e888310f46) (w 0x72c13a407380f6 0x1aaa055c4b5049a 0x18c416f85df0876 0x35c04a83cb078a)) (q (w 0x74441887a30afa 0x1ae03d806b00e6 0xdf4032866d0595 0x1cc128828a80e7) (w 0xd74032886d0f5e 0x1ce096859b0696 0x1a1203dc3a9109d 0x4b441880e500e6)))) (q (q (q (w 0xabc34240738696 0x27435580ab0242 0x3d403982450baa 0x81a035c34b00d6) (w 0x77403085d50152 0x294000834b00d6 0x1a035c0a105f2 0x3144338073843a)) (q (w 0x2ae1a58359006e 0x9f404e87770b1d 0xd84055834b06b2 0xbe405080010baa) (w 0x1664035834b014a 0x1ae1ce85888003 0x28642e86a90d61 0x45c1ee80f70135))) (q (q (w 0x8dc0dc8260814b 0x125411f80168157 0x22200bc1f303ea 0x9fc3ef40b38976) (w 0x38e2f9857281af 0x1472072c4490935 0x3de14a867f0912 0x4162f986890a99)) (q (w 0xd8405281171095 0x17ac39e40a58696 0x2da08dc5ad0b92 0x1b7c12e41218462) (w 0x77c41c82350f86 0x163410e875d08fe 0x147413e85fd0ec2 0xebc1c982e90a3e))))))) (q (q (q (q (q (q (w 0x41dd83b9076a 0xed42c981030bf2 0x112423341d18002 0x41da883a8403) (w 0x16ba0e8c1d10ace 0x81e0aa85850166 0xb52122c12d0141 0x146428f80ad03c2)) (q (w 0x16e411a82950996 0x1c0aa87770436 0x9f411881f910ce 0xf441748073108a) (w 0xd8401b809d018a 0x12ec12240ad8696 0x1754056809d0b1a 0x2b62fc81d10002))) (q (q (w 0x2ce39e80b30b0d 0xd8400088190acd 0x9160e885d50696 0xf442c685e10165) (w 0xd8414480fa8167 0x5d427f40fb8696 0x210c0b984490916 0x91c125849f093a)) (q (w 0x81c07d81f90462 0xba400080b301ee 0xd842ea809d07a2 0x4242ab40b38696) (w 0x20bc022806301a6 0xd742b585b10b52 0xd2c1b0828904f2 0x34c022882e81ef)))) (q (q (q (w 0x2842c78597020e 0xd7407b85670976 0xd84144809d04f2 0x66436c40a18696) (w 0xa5440e867f05ae 0xba400080fb0c22 0x7441a583610bf2 0x13d4285824081ef)) (q (w 0x1b840bd848b01f7 0x21042348499093e 0x18ac3f182fd060a 0x9f405983990142) (w 0x2741b08037048a 0x744000834b0baa 0x28605685f905d2 0x41c056c3df0b8d))) (q (q (w 0x127a059c73d0c52 0x1a103c2350d16 0xba428f82070436 0x187405b8312840f) (w 0xe542c188450462 0xa5410340b786ba 0x5540564207806e 0x8c40f481f904b2)) (q (w 0xc1424c849f08fe 0x2dc10387e305fa 0x31417486fd00e6 0x1cf2039c037013a) (w 0x16bc2e68585023e 0x12e43ab40ad8c52 0x16a42dd857f016f 0xf7c083873c848b))))) (q (q (q (q (w 0x165c03282c90632 0x1cf42e442518a3a 0x1634128839510a6 0x9e40568295048a) (w 0x46a056c28905d2 0x2741a580ad0c9e 0x127c090800e815b 0x1e3c18280950126)) (q (w 0x16141ca811f0fc6 0x46e31485af0b8e 0x46c32786290b8d 0xc2403980ad0c56) (w 0x175404e8361006e 0x744000834b06ba 0x1ce05085f905d2 0xac41ca835101c5))) (q (q (w 0xd843ed8289051e 0x2b6174827f0696 0x1a071c8190ae1 0xc141ef849f04b2) (w 0x29410387e305fa 0xba437e80e3072a 0x17541a58361006e 0x173417e80b2814b)) (q (w 0x155a059c7e30b5e 0x8a4417811500c6 0x9e41ae856b0b62 0x38e1a583610512) (w 0x1cf43bc81070f25 0x46e2b285750f06 0x77c337881f0481 0x1ec400c81eb0906)))) (q (q (q (w 0xa5404d850f0236 0x2741c986290166 0xe742c780e3006e 0xd841448593072a) (w 0x2b405285d50696 0x2841ae83810002 0x7442fc82e900e6 0x185c358826c8167)) (q (w 0x11a40838231036a 0xbf418283df093e 0x2cc07b862b0fc6 0xba40528593072a) (w 0xd2c1b08037013a 0x28403980ad0baa 0x162c00081d10bf2 0xccc23040738206))) (q (q (w 0x121c203829a8143 0x7cc27984950a32 0xeec1af801703ea 0xba400c8640802f) (w 0xd94054835903d6 0xee41dd8309002e 0x41a5806103ba 0x8fc421401780e6)) (q (w 0x5f40d684c309f2 0x1c0f588490032 0x1754054835905d2 0x7740628017099e) (w 0x1cc000834b00c2 0x400b82528003 0x61a5835700e6 0x1472003c6790b95)))))) (q (q (q (q (q (w 0x5d4271401785d2 0x1ce031886a80c3 0x1a3a052c4530829 0x42c06640a98882) (w 0x16602c87a6815b 0x1032059c2870591 0x3de22280e3828a 0x126a08dc08b001d)) (q (w 0x1eec3e44121833a 0x7460d9822682eb 0x1c12103c4590f41 0x6e4100422980c6) (w 0x94602480ce848b 0x35a129c43f082d 0x1164154425d8842 0x24c04a80528517))) (q (q (w 0x58c0d2815a80a7 0xfe41ac41a582ce 0x7d40cc82428523 0xa6e19c8478852b) (w 0x9da154c7790ea5 0x94a111c11f0446 0x46429c42538512 0xd6400b83568563)) (q (w 0xb2e21d82de802f 0x7b216ac23310ad 0x7743ae42f98026 0xc4e0be85048613) (w 0x1a9413743338406 0x14721a8c1d7086e 0x1543ec435f864a 0xd963f6814a80ab)))) (q (q (q (w 0xc5e2528317094d 0xd621bfc4370bad 0xdfc239438187f6 0xdfe389844f0f16) (w 0x41c139846f0825 0xbf43e983df0462 0xe5424787e3060a 0xdc08183930736)) (q (w 0xed432185d50512 0x9dc428838b8696 0x7c09f43b383ae 0x8ac112865b02be) (w 0x165a09fc1d70766 0x409f8225884a 0xece3018164827f 0x1d0a09fc13f0b29))) (q (q (w 0xdfc2cc43b988b6 0x409f8595044a 0xeee1578544827f 0x89209fc001027e) (w 0x4fe000813f0972 0x20d4c1a908b9 0xee209fc13f0836 0xee6358822b0bae)) (q (w 0x106c1c583510b45 0x29c24785970002 0xd2c1ab85d50726 0xd443a985928717) (w 0xefe0a681d70b16 0x59400f803b00cd 0x151c2db812f0c52 0x5341df85b90cca))))) (q (q (q (q (w 0x106c0eb8001018a 0x19e1c585970002 0x19c097c4250001 0x169c1bf85a280cf) (w 0x534367826e8717 0x5342d243bf83ae 0xd741df85d10186 0x30c29d43bf818a)) (q (w 0x3141ae814d0a86 0x19c00083bf08c6 0x18141fd85f880cf 0xfa42c9414d8002) (w 0xd4434b848f08f2 0xed40a681d70b16 0x4be097859700ce 0x150a0a6c4bf027d))) (q (q (w 0x1a1dfc5d10186 0x30c1a885bd0ea6 0x5341df81d70716 0x3141ae841b084a) (w 0x4fc09780670002 0x17e41fd81ec800f 0x1e00382150002 0x12e4033c2250001)) (q (w 0x16340008429000e 0x30e0758390800f 0x89c11784570f0d 0x4fe0a08252825f) (w 0x21820a6c45d0949 0xc5c0a642258992 0x5cc21d848e829b 0x125c234422f844e)))) (q (q (q (w 0xe2e0dc886084a7 0xfb21dfc4430fed 0xddc34043e98f7a 0x101e1e6837487f3) (w 0x1a9a19ec4b70679 0x12cc1bf4421883e 0x4be255812e86ff 0x191a1a8c4b906a1)) (q (w 0x8f43854443828a 0x47c156861a888b 0x114e07c835a855b 0x44c22dc04d01a5) (w 0x60e0c1846688c3 0x1982186c30d07d1 0xfa624c849f04b2 0x190c17e830507be))) (q (q (w 0x1f8a237c34b076a 0xdc081839b072a 0x190c237834b06c6 0x127a081c34b076a) (w 0xed432187eb027e 0xebc0cf8412827f 0x1664255844f0dce 0x106c2ca419f8696)) (q (w 0x67c237c00106c7 0xd843a78802833f 0xba414188330ef6 0xd2c2fc835704f2) (w 0x164a246c0010852 0x421484030206 0x1a32081c007033e 0x9e41b08355075e))))))))) (q (q (q (q (q (q (q (q (w 0xdf435787730512 0xd2c1a1848d0ace 0x67c000854507a2 0x40c25b8403000e) (w 0x106c2b9400788de 0x10a420d85b88207 0x1e0038066833f 0x1daa033c1b30209)) (q (w 0x107c2dc4105813a 0x7840f5434b8b76 0x7b409d802286ab 0x93418b43619072) (w 0xdf611881fc862f 0x12ac2e5446f84be 0xe2c130448d896e 0x125611a838b84be))) (q (q (w 0x5ca0b6c16d0a19 0xd4423c41a7834e 0x1ce412f44c783ae 0x8d2056c10b015a) (w 0x87405644cf837a 0x19e033854c815b 0x98a1b0c86106c1 0x1002267c25f099e)) (q (w 0x5a44304401802a 0x8220b4c495099e 0x6643e0817d0406 0x1f840fa87a90bb6) (w 0x125605381dd0c0a 0x86c0f6817704c5 0x136e34882de899f 0x4fe1da85d9027d)))) (q (q (q (w 0x1852274c42b08c9 0x1b2437c44eb825e 0x18ca276c7c707be 0x175c3c844f380ca) (w 0x1e141a544f78456 0x14360a786b08697 0x1ac2103c3cb040d 0xe7c1f041c98392)) (q (w 0x15e228dc3230797 0x4442bc4523821a 0x19fc23e85d28a57 0x97c0de82d48a5f) (w 0xc9c1e541bd84c6 0x14ee07c85da8797 0xf7c1ee83970d79 0x6c60d886b0872f))) (q (q (w 0x6f628f88610379 0x10022a1c21d04bd 0x2152200c0d30276 0x107c2ba4555845a) (w 0x106c2d745878ae6 0xbe617c80d28b8f 0xece1d9824703f5 0xd9a2a1c10b0a85)) (q (w 0x29c368867d092e 0xd9e0da8766814f 0x174e245823d0939 0xdb22eac0bb0bed) (w 0x104a2efc3c906ee 0x18fc1ab441388a2 0x9bc109871c8bc3 0x6ae0d586948bd7))))) (q (q (q (q (w 0x3b22fbc4ad0e4d 0x83e047820f0202 0x63c0c5808d0055 0xaf4160800f02e2) (w 0x123c1b6875b087a 0x1d941b8808f041e 0xfb41f5834305b6 0xae0038591074a)) (q (w 0xaaa046c0070b21 0x1dac2c5418f8eb6 0x16a432882b4857b 0x19cc2a342bd857a) (w 0x151c15e85988a8f 0x123c23684150282 0x27410780bb0512 0x1dbc373837106da))) (q (q (w 0xd243b083190eca 0xb741f583ed0256 0x164401582db074a 0x116c2da412b800e) (w 0x5ca15ec55b0ade 0x1d6c06082ab02ae 0x123c21b837106da 0xb743b280eb0202)) (q (w 0x3a61d280e907da 0x4c407480070579 0x4ac01583ed020e 0x3a61d283eb068e) (w 0x83c0608351091d 0x1d941b8875b011e 0x3a4003856f0203 0x4c609583a507da)))) (q (q (q (w 0x4061d2810107d9 0x10a40abc27d0575 0x4042ad85b5009a 0xc641a380e90262) (w 0x4ac00383a507d6 0x5c421e40e98056 0x23c10780ed091e 0x494046876506e2)) (q (w 0xb7401580e90692 0xe941f683eb05b6 0x12c0ee88008057 0x33406981e9005e) (w 0x406089855281d3 0x99c358820f0c2d 0x3b404788088257 0xd44288843d02e2))) (q (q (w 0xb74093812b091e 0xddc3b283a505b6 0x23e25d83c30056 0x10dc076c22b091d) (w 0x4ae25d8698824f 0xdb2047c08d011e 0x4c61e38377053e 0x83e13387350d61)) (q (w 0x7f4048824701e1 0xb2c2474091817a 0xddc03b837107c6 0x34c0c5878880ef) (w 0xf1c1b883e7091e 0x23c03b83e50086 0x9a425d8699020e 0x7f43df81ff04ce)))))) (q (q (q (q (q (w 0x1de25d86990c52 0x3c613782130c05 0x62c0ae80450195 0x4f400d81908197) (w 0x41c065401b801e 0x7dc00d84bb0d32 0x1a6407886a504d2 0x12ec044809101de)) (q (w 0x1dc05f809d011e 0x1de13e86f68037 0x1a6404b820f0035 0x2342b384bb0112) (w 0xddc1e3873a8037 0x6c096812a8113 0x23e1d282de8037 0x2d404584150079))) (q (q (w 0x18d40d583790132 0x12ec0e282750366 0x1d2c316408b825a 0x4b41bc808b01ba) (w 0x22c00e87988117 0x4b425d81c50356 0xf0c015401d86f2 0xde435882f28117)) (q (w 0x7416f812d0976 0x761bc84bb0116 0x4b41f8830b06d9 0x12ec1bc801d078e) (w 0xde404584da803b 0x12ec096801d0112 0xedc223849e803b 0x25e1e4882c8123)))) (q (q (q (w 0x3440188033081d 0xc9c35f40998e06 0x3c61da852e8197 0xef2095c37907e1) (w 0xf243d0415d8bd2 0x1ccc14682b48357 0x51c14984108367 0x7de1a78356838b)) (q (w 0xdd2107c5090441 0xf2409542138556 0x14040e0412b896a 0x1cac205422b89ea) (w 0xc40674267881a 0x9a630f83fe8063 0xd6c24082938726 0x9da14fc18d042a))) (q (q (w 0x17ba0c2c271030a 0x12c437342bd825a 0xb6e256802a8597 0x1d72179c2170f89) (w 0x207c37643478c4e 0xa94209434987ea 0x20c188807c86a3 0x12405180d080fb)) (q (w 0xc4611880fe81a3 0x9a214ac29503e5 0x1ae41ac82150902 0xd7e18e835e84d3) (w 0x20f21e1c3c306e1 0x5dc0f643e38542 0x12c437a43e582f2 0xa6e21c829a87cf))))) (q (q (q (q (w 0x13ec38d84890cfd 0x9821f6c5150a2e 0x9ba1f8c49f07aa 0x88a0d4c4a50352) (w 0xb2a111c11f0bca 0x63c39b42cb8792 0x12c02484c2831f 0x104e1bd8740881f)) (q (w 0x177221cc4b30dcd 0x110440a430b8616 0x116e375872e887b 0x12041b682890815) (w 0xe601c87d089f7 0x1272288c3c90bed 0x76c3eb452f8cce 0x11541e786e483b7))) (q (q (w 0xaec019829c88ab 0xc6c1ed42b5856a 0x2e44124547876e 0x138608b84e08173) (w 0x13b22eec0bd03fd 0x181c3ee44ed8e36 0x8340c381a68bcb 0x69e1e4836c830f)) (q (w 0x34c106c0130c09 0x56615381588bd3 0x3b2153c0070add 0x12bc18b40ed8876) (w 0xb6e1e282da862f 0xf8a095c12d0255 0xeb4117412d86ee 0xeb6214873e845f)))) (q (q (q (w 0x2621e2c4b9098d 0x19c0fd40998836 0x1c4c1f3406782aa 0xf8e2f9858a83f7) (w 0x203a1f3c7b50001 0x1ff40d643238646 0x10ee069804b0092 0x7ca263c0070b55)) (q (w 0x572102c2050406 0x68420845ef838e 0x1a840f444118332 0x822fbc1dd03e6) (w 0xd3c06b40218662 0x35e1ad8357069a 0x1d5405185e90449 0x8e436286450daa))) (q (q (w 0x1a72112c11709c2 0x9f41ad818d05da 0xece0aa83b289c3 0x3a2fcc31b07c1) (w 0x75c2ee801f02b2 0x1c7c213401f82aa 0x17ee02582ba82b3 0x1c9a128c0a304a1)) (q (w 0x5ec11545fd85ba 0xd620bdc46508d2 0xc043be422b8d3a 0x176c2ec8499043e) (w 0xd6c23e834d05c6 0xc061ce83db0c9e 0x7ea300c3030815 0x27c39841fb8686))))))) (q (q (q (q (q (q (w 0x78c11e820a8c07 0x12dc31141e38916 0x2a6054867e8417 0x11ca2fec3cd0bf9) (w 0x68a050c4790142 0x66c22681450886 0x17a435d4443847e 0x68e36a81a28c0f)) (q (w 0x8fc0cd844d028a 0x8140cc8312828b 0xdc20ccc1f503e6 0x28c3f441f5879a) (w 0xd3c1a6801505c6 0x19c406683e101a6 0x4341ce864f0d6a 0xdc61d78670840b))) (q (q (w 0x1602307c1d30535 0xb0420c4581800e 0xf1405083b302aa 0x163c352871d086e) (w 0x92c12385970972 0x1702050c24b0d62 0x2843054247800e 0x4ca050c5970972)) (q (w 0x1a640a784f300e6 0x6c050822d0d62 0x1ce2cb84b90b1e 0x5fa050c71902d1) (w 0xfca0a7c659099a 0xa9420b417f867e 0x544052424b88a2 0x1dac04e8374814b)))) (q (q (q (w 0x5fe092817e8583 0x128a19fc48902b9 0x130a1e2c459079e 0x1edc2b043f38d8a) (w 0x5fe0bf830c882f 0x9ae1b6826b0edd 0xc3624383530985 0x1f521a9c10d0a09)) (q (w 0x7241384451836a 0xa440f541c984ea 0x11a2138c4830902 0x33213ac4490dc2) (w 0x142148c0d30ff2 0x11d4252445989ae 0xf340c7447588ae 0x1b7c234418f85ba))) (q (q (w 0x94c13042dd8892 0x49e25c812684a7 0x29e1478423014d 0x133a147c1810841) (w 0xc2c09544218216 0xa0c313879e8617 0xd6424281ea8507 0x1e3200ac0150026)) (q (w 0xc540d3404d809a 0x13360d583770a22 0x1c82279c3770e29 0x128a1d2c3a50752) (w 0x6c2c644a3879a 0xb7a2b0c5930b16 0xddc04486910056 0x8ec11f85608057))))) (q (q (q (q (w 0x4ac17882bc8ac3 0x1a7c1f0412b8792 0xaf62c68593065a 0x1da0e4c4b90391) (w 0x61c2394077883a 0x6843244187894a 0x1a740c641a1833a 0x86410f87fa883b)) (q (w 0x182e19883ea88e7 0x211a30bc10701a5 0x5dc0f346198476 0x13a619484e88c37) (w 0x110416e87bb1035 0x11ec28a826685bb 0x1456385849b09ea 0x187636f81931035))) (q (q (w 0xdd2016c02d01ad 0x50c32440bd817a 0xd407f4143847e 0x11d4113461f8c92) (w 0xce619c84350c2a 0xd7a0dbc1b70fe9 0x744247435f8652 0xeac25681ab012e)) (q (w 0xd641a6853e83a3 0xbf41d641818302 0xb6c30542fd8576 0xb6e1bb83c9095a) (w 0x13321d6c3a90c25 0x1ee16d81ab00f6 0xddc045808909b5 0x115410582de8113)))) (q (q (q (w 0x22c1a185990792 0x1662105c4bb06ee 0xddc045820b00f6 0x22203dc08d0976) (w 0x12ec1e8808d10a2 0xcdc15082c48417 0x322162c37705ea 0xb1c0228373013a)) (q (w 0x41c19b82f50416 0x32625d83770d22 0x1ec2a480a90b29 0xfac1d784350b2e) (w 0x12ec19b83770752 0x1ee0648289058a 0x12ec1bb808b05bd 0x1ee03d81310153))) (q (q (w 0x123c064c2150bb5 0x4c405483a90417 0x1ee04684bb00f6 0x176a054c01d0119) (w 0x15b425d827d053e 0x15d2098c0a900f6 0x108c215857306a2 0x2a42b682a70262)) (q (w 0x94427040a980f6 0x1814138813b07fe 0x1072098c54504fa 0x9c409d835b0dfe) (w 0x4c4054413b84fa 0x1ec2c7807b05f6 0x4c603d85448153 0x12ec1d484350415)))))) (q (q (q (q (q (w 0x9f413883fe8417 0x123c216829f8b1e 0x176c10a807b0976 0x82c054808f0262) (w 0x12ec149835a811f 0xd6424085db042a 0x181414f83fd0262 0x4ea03dc13100f6)) (q (w 0x116c13e86050366 0x822054c1dd07ea 0x48432441318c3e 0x28c25e4121847e) (w 0x1c2e2413b813e 0x105414584188417 0xa7e003859e8517 0x13b2153c2a10bbd))) (q (q (w 0x33428d804b0d76 0x6c2cf42c581a6 0xc02842f580f6 0x1c5c16343378162) (w 0xd463358416858f 0x2ec2ce83290b49 0xea61a8812901b6 0x15e2077c3cd01dd)) (q (w 0x2e408d43eb873a 0x62433d40b98d26 0x80c385411b894a 0x80e17782de8313) (w 0x34c04f80a30f99 0x74c0c84415819a 0xc2e1bc830a8323 0xcfa20bc56101c9)))) (q (q (q (w 0x654011447585ce 0x98c017825f0842 0x108610e80d3019a 0x12ee2bc810b0acd) (w 0x156a25ec7810b25 0x1a7c2c944db800e 0x153c08b855c89db 0x44c08c85708a7f)) (q (w 0xb4e16983bc8b4b 0x1ca21d6c4b70759 0xf7c050867504fa 0x10ac0008329022e) (w 0x184e30f80d68c17 0xd62270c4e100ed 0x1ca428f85410866 0x10ce13e86c70646))) (q (q (w 0x14fa134c27d04d1 0x47402b453f8b4a 0xf3e1e786e280af 0x5fa095c3790255) (w 0x65c30e417f824a 0x61e2558186832f 0x26217ec42905f9 0xdec431409987ea)) (q (w 0x36606c81668a83 0x34a2d2c34309e5 0x1c0c018453f8a7e 0x187614684e08c2b) (w 0xbe610e82f90841 0x96c0f444218216 0xa7439483050faa 0x1344260851303c2))))) (q (q (q (q (w 0xaec019804f09a6 0xa8c3a3404f8652 0xdec05d80df0c76 0x12ac275429d80ca) (w 0xc1623183e68547 0x2fe0a980bf03f1 0x33a0a9c21b1015 0x1d62019c033006e)) (q (w 0x1cdc10140378176 0x5543f241f9879e 0xf3e178848e8407 0xb3c01f82f700fd) (w 0xcec16c81d902ca 0x764276403f826a 0x1844383843c80ff 0x14e02980dc826b))) (q (q (w 0xf3a06ec0190c09 0xb7c21a8471030e 0xf14373844f079a 0xe9c0618254830f) (w 0x2d420340c3879a 0x9560c782ab070a 0x10d424782f10ec5 0x101a155c58d09ee)) (q (w 0x61215fc1f5057e 0x64415f80b50266 0x95423c834500ea 0x49c0e98437074e) (w 0x129c21c87110492 0x13dc15582df079a 0x1d622a800f0b1a 0x4ce04e8311094d)))) (q (q (q (w 0x304142805b058d 0xf341b5836905be 0x16e00584550266 0x13dc3cd80ef0bd5) (w 0x51c30e40c1894e 0x3042d785a90bce 0x12941e6843f05be 0x7cc3398231094e)) (q (w 0x2c22a805b033e 0x2e04e81dd0022 0x11541e682ab05bd 0x181409b81a48023) (w 0x1154008821300ba 0x21940d9874c8023 0x16e202dc3f500ee 0xa2430685e70cc6))) (q (q (w 0x7740f9809d080e 0x2400686cf06c6 0x8c4251843f030e 0x1c440938393094e) (w 0x684071405d879a 0x7dc10c84c309f2 0x18143cf81390bc2 0x2ca060c3f503ba)) (q (w 0x183416f84070076 0x26236800d0012 0xcd2006c1370c09 0xde41b6403b878e) (w 0x177a059c3c7054a 0x1ffa071c2db074a 0x16740a7842d100e 0x17f409582de81df)))))))) (q (q (q (q (q (q (q (w 0x56c0af41278616 0x1c44307818b0012 0xd043a981fb0792 0xd0c0eb847708ae) (w 0x2fc31d85828013 0x14e40df82310a62 0x152a05fc55d09da 0x1ab2095c1ff027a)) (q (w 0x50425083750512 0x165405d87e503fa 0xe2a099c08d0b16 0x71c30541398992) (w 0x163c19185970e8a 0x164c2c687810ace 0xf02099c133027b 0xf8429482df05f6))) (q (q (w 0xca43a2838b045e 0xd7424885970af2 0x8c441381710bfa 0x51e2c7816f029a) (w 0x734037807d05bd 0x14ac276822f00be 0x51c0b8816f020e 0x162c05d86ab0b1a)) (q (w 0x2342c981330bfa 0x85c2ed4133827a 0x6f41fa86f2827b 0xca43a283e10712) (w 0x165c0ee872d0646 0x51e1a5858f0b2a 0x1f543248409084d 0x176c194825b04b2)))) (q (q (q (w 0x51c2cb858f0b2a 0x6cc27041478696 0x56e1fa827d0506 0x16320b7c1791045) (w 0xaea099c133028e 0xd64009834d06be 0x4e06e860506b6 0x180a099c1330b25)) (q (w 0xbcc2f480cd0436 0x15b439685db022e 0x4e20a3c1dd0b72 0xc0c2f341398d8a) (w 0x203417684e302e3 0x8dc254843f08ca 0xe241d782310466 0x1964363805a830b))) (q (q (w 0x1ada0c3c4630b46 0xe4c3f283dd0086 0x8c412f8215091e 0x2ec355843703fa) (w 0x61a021c4550956 0x10e021859d0646 0x9f43a886f30301 0x16d419183f500ee)) (q (w 0x423180430b82 0x189414b40438266 0x2ec355852b0546 0x10c2c884550b16) (w 0x10e0cf81330002 0xb7a0c0c4630865 0x6042c7407180e2 0x76402f80708317))))) (q (q (q (q (w 0x62e0c581328323 0x11406181d900e1 0x16c15d85850abe 0x41c231839b07b2) (w 0x198c13e84550956 0x4640f7827d0d8e 0x4cc2c8805b8222 0x1c6021818b0002)) (q (w 0x156422a80c30321 0x1c425585b50afe 0x402181ef0266 0x62c0888119020e) (w 0xa8c2bc4043833e 0x15fa038c2e1030e 0xb7c038859d0546 0x42c88455031e))) (q (q (w 0x51c02d818080e3 0x16c05485c080b7 0x4cc4138071028e 0x10e0218001070a) (w 0x10a02dc4cf0c05 0x10e2c9858d033e 0xde41e484ad04d5 0x1c602180070b22)) (q (w 0xa24066809d0f71 0xeac18783ee8267 0xf2425685110356 0x7442168076828f) (w 0x179a0c0c04300ef 0x97c10e85650266 0x6ac118843f0976 0xd2c0388181012e)))) (q (q (q (w 0x5fa0c0c5950086 0x16020bfc4ad0756 0x118426d817f0842 0x1c0c083830ade) (w 0x920bfc0710086 0x13c421d81330132 0xfbc29082d7020e 0x198c1c983a10732)) (q (w 0xbec18780770afa 0xf2425685110356 0x5fc263856b0b5e 0x1c61a5804300e2) (w 0xc541e885f1034d 0x1c2da85110356 0x1564092814680ef 0x15b42a1882b0afe))) (q (q (w 0x8c42dd85a900ee 0x1c400385b5012e 0xa4427c40718086 0x163a03bc23704b2) (w 0x1eac24741258ffe 0x4ce2588455086e 0xb7c0b982110ec9 0x11541d6813308ae)) (q (w 0x49410a80970356 0x10e046804300e2 0x8b408f81cb0e91 0x1fba038c4af0446) (w 0x1e5c126845d035e 0x496021858b062e 0xd341ad845b04b9 0x193c1ce8481069e)))))) (q (q (q (q (q (w 0x7742c985970af2 0x4942c780710696 0x6a2038c5950086 0x9342578317045a) (w 0x1b5c0868370824b 0x164c2b381250af2 0x1c603880430b16 0x16542c7834b0151)) (q (w 0x9942c5407180e2 0x108c05441258966 0x1c42c781250b2a 0x1b3c04b40718086) (w 0x10c038807b0922 0x37410686b28087 0x25e08f863c80e3 0x232054c0010b21))) (q (q (w 0xdec05c40438086 0x30c19c82de8173 0xdba061c4ab08aa 0x254156800f075e) (w 0x104a007c37b0126 0x3c2be8671075e 0x3e08385ad0b62 0x10c413829d0af1)) (q (w 0x2fe08e80be824b 0x160c099c21d08dd 0x3c09285c9017e 0x1f9c08380370176) (w 0x3e021837b00ca 0x9c049803f0e41 0x3c0e780d90256 0x1f9c01b86ab03ea)))) (q (q (q (w 0xdec032858b0176 0x18341b9400f8086 0xdec06a8093012a 0xcb40c283de804f) (w 0x27407f8869057a 0x3d41bd802701be 0x165c05c811d020e 0x10c032858d0b2a)) (q (w 0xc242bc4027801e 0x3dc22d8656806f 0x120410f821901ba 0x193c2ed81f706b6) (w 0x16bc2d8857d073a 0x3c013803703ba 0x7bc06140278b26 0xfc01b858c807f))) (q (q (w 0x9e013800f0086 0x7bc06180370b8d 0x10c00780270a92 0x9e1a4816c801f) (w 0x9c15884590715 0x34c2678015005e 0x159c2cb82f3019a 0xabc24884bd0b2a)) (q (w 0x164c00780430b1a 0xf3421b870c804f 0x115432582df091e 0xde151812f0956) (w 0x3ac2f2403f8ad2 0xb7c14b83cd0722 0x7dc15184550726 0x5401786c10b16))))) (q (q (q (q (w 0xfc06680d3013a 0x209c25e857906ba 0x3c01385930b1a 0xdc17c8578804f) (w 0x1f2c2a48103022e 0x3c01385930b8e 0x1bcc04d86ee804f 0xde0ee83f508b6)) (q (w 0x13e401b80ab0b99 0x27c35d81ad099e 0xbcc06980cd005e 0xde2b381170bd2) (w 0x7bc01fc0c30ac9 0x98201bc0370612 0x59c26481b505aa 0x4dc022802f013e))) (q (q (w 0x181406980cd099e 0xdc049c1170bd2 0x7bc01f8586806f 0xde04980370612) (w 0x1d7c04d830702e1 0x27c20a81ad098a 0x34c06685e9005e 0x10c01b858c807f)) (q (w 0x24e30380cc806f 0x3c01380370b25 0x91a007c04301c6 0x3e00780a90836) (w 0xfd404c82990efd 0xde1028578804f 0xa043d940958ace 0x91c20f85c28133)))) (q (q (q (w 0x18bc02940b9800e 0xdec032811f012e 0xebc1df84fa817f 0x19c410c821f069a) (w 0x1b6c2bc85db0c9e 0x38404e85f68187 0xdec25780c3020e 0x30e007804300ca)) (q (w 0x30416f839301d9 0x6a422d85fd0bae 0x1b4c1fa8215095e 0x77406185830bb6) (w 0xdec2a485970b16 0x1654021800f017e 0x2fe2a480010b22 0x12d400381270b21))) (q (q (w 0x154a05fc00f017e 0xfe2b3803f022a 0x8bc16f806300f9 0x175c124824f00de) (w 0x12bc0ea812304e6 0x12bc2fe803f045a 0x16542a482af0b2e 0x116c060403f8b26)) (q (w 0x7742b2839d07ea 0x164c05f809480df 0x10c007858b007e 0x2e4054803f817e) (w 0x13342c8403f807e 0xfe021803f000e 0x93425786a30299 0xf2a01fc03f001e))))))) (q (q (q (q (q (q (w 0xb0c203407d821a 0x27416f816503ea 0x192407f829b0282 0x8b413782310bae) (w 0x2a625981d70682 0x36032800d02cd 0x15c42b9810300dd 0x162c0eb80a9001a)) (q (w 0x234007803f0086 0x1d40058010801b 0x12443cd82df00ba 0x75c1a084b304ae) (w 0xdc2c9400b8966 0xfc021858b0016 0xa7a005c00d001e 0x340058591097e))) (q (q (w 0xfc25982648017 0x22005c00f0016 0x10c005808d0036 0x26007803f0966) (w 0x9f440986c70ce9 0x2e36d858f0e8a 0xca413e804f084d 0x163408c858f0026)) (q (w 0x197a006c5970016 0x1ed40068827073a 0x162c1ae84030922 0x2a006c5930012) (w 0x3142c68597097a 0x164c3da835d0922 0x159a005c08d001a 0x3600580090406)))) (q (q (q (w 0x1b041a7818d0b1d 0xbc00a81ef06ba 0x3e08b80d3019a 0x1474296840f05f9) (w 0xd6c1a7834d0746 0x9c413e818d0132 0x2b400785b70b92 0x163400481550f6a)) (q (w 0x7fa006c00b001a 0x55420c828b0082 0x2e004800b001a 0x12b410387ab04d1) (w 0x163c00580090f6a 0x1941bd81f88017 0x3e2b3800d8542 0x4602280630a7d))) (q (q (w 0x964009c09309f1 0x58c0a08649046e 0x18140be81370022 0x3c179858b0bb6) (w 0x163415085f3001a 0x3e04680090016 0x3c00482a70119 0x1fc08d400b8016)) (q (w 0x12ac25182df0cf6 0x24005844f08aa 0x232007c08d0b1a 0x24005800f0596) (w 0x2434d858a8017 0x10fc228400f8016 0x12bc1dc874304de 0xde1a7818c8023))))) (q (q (q (q (w 0xfe038832902e9 0x8c4324861f006e 0x3c21584030022 0x163c2cb80090016) (w 0x1b7413940118b26 0x7c419681b50462 0x10fc0a0846508ce 0x1eb421687010832)) (q (w 0x7742cb82a10c96 0xee404a84af078a 0x2c2cb800f084a 0x164c0048011001a) (w 0x2c004837f011a 0x2403d800e8013 0x10ac2b640098016 0x5bc121400b8aea))) (q (q (w 0x7941a78486801b 0x1cb402d8754801f 0x1822008c11703ba 0x85c00840418176) (w 0x4608b85e90bb6 0x1b14324861f007d 0x13e35d86728087 0x1d1202dc52b0b19)) (q (w 0x2ec0ac405d8e32 0xebc194806f8b16 0x138a038c5970e8a 0x110416e8445101a) (w 0x16641db85950db6 0xe1c03ac7450652 0x1c603885970012 0xad203fc0090b31)))) (q (q (q (w 0x1c6c28b809584fa 0xca4201835d0736 0x1d141f080a9876e 0x1c42cb832900fe) (w 0x16cc413858880e3 0x1c60388566815b 0x16415c82890179 0xe6c33a40b9808a)) (q (w 0xebc03a806e817b 0xca41f087450712 0xe2405e406f8012 0xca41ae874507c2) (w 0x1bc3a283e10152 0x1d62b3832905f6 0x97c13081970fe1 0x165a05ec4cf046a))) (q (q (w 0x163c03882df00ea 0x54024841c80e3 0x1d141db86db01a6 0xedc20e407580fe) (w 0x8aa05fc049002a 0xf7c18d80c18566 0x5402480bf817e 0x1fc19180c381a6)) (q (w 0x1c62c7807101ab 0xf843a280a900dd 0x165c03f85670652 0x174203ac07500df) (w 0x2403780750186 0x1be2c7807105c2 0x252038c3eb07c1 0xc8c36582d7017a)))))) (q (q (q (q (q (w 0x25605b858c80eb 0x1c6c38c851700ea 0x1d61db832306ba 0x184a054c0bb01b5) (w 0xf4c33140b78472 0x1bc2b38075017b 0x1b84130407580fe 0x133c28f870f046a)) (q (w 0xc8c36583df0636 0x181418985da8187 0x8c413e852e81b3 0x8b43c181db085a) (w 0x2542b5854f0972 0xf7419583930186 0x1fc037807507be 0x1c203ac58f01aa))) (q (q (w 0x9da038c075017a 0x12e404081c90362 0x15f402f81d90252 0xc6419585650aa2) (w 0x1c41ef86710186 0x1be03a806f00fe 0x2fc03585f901ad 0x34c02580490646)) (q (w 0x163c03a800900de 0x1c6016863a80df 0x1b606d806d0c5d 0x17c02b86390151) (w 0x6841b285da80af 0x8e401a849f02b6 0x7743b486050c9a 0x10402b40758dfa)))) (q (q (q (w 0x1d42a9858b0176 0x10608c810707aa 0x162c05d802d00ad 0x46408380b70aa6) (w 0xf4425e80410a8e 0x1a92016c06f00fe 0x1634048844900c2 0x127424f848b0b2e)) (q (w 0x162c05d81fd0462 0x1bc1ea839b072a 0x882020c07f005a 0x14242ed860502fa) (w 0x8c42aa846880af 0x16342cb8091088e 0x174c02b809b020e 0x15e07a83d907aa))) (q (q (w 0x18611f81a1093d 0x1fc01680570081 0xb404a404180de 0x2e405440418082) (w 0x41c1d783d70b16 0x16c402f83a880af 0xf6c194809506a2 0x1fc2a3807100ae)) (q (w 0x1e413d86b280af 0x2034234817b0efa 0x165c03cc23d047e 0xf5c1d88613092e) (w 0x1b404140818a8e 0xd442d8805f03aa 0x2041ed83190652 0x151c0388057020e))))) (q (q (q (w 0x1bc020809500fe 0xb62c78567005a 0x13741ad80dd0981 0x7dc0ee861f015e) (w 0x15e42487c48083 0x9040b7866f03d1 0xe5404d850f09c6 0x111c13a80570736)) (q (w 0x15e02b827502f6 0x165c39e86fb01dd 0xe4c1ec83d500ae 0xb408b81150b32) (w 0x198c004806f020e 0x15e016806f0cd2 0xf640cc80c702ad 0x18142ed81dd022e))) (q (q (w 0x1bc02b805f8cc6 0xb62c7802d01ea 0xfa02bc1530411 0x85c0f185e3010a) (w 0x193401a82390916 0x10a01ac1dd0ed2 0xfe222823d0882 0x7543f7850d04d9)) (w 0x15dc2d985630d9e 0x169c0868111021e 0x1b608380090b12 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,852055),(3,87),(4,255),(5,1080973871933104152),(6,311995045891603033039141576750),(7,67076786413587),(8,463924092295634969),(9,2140070035821533855769),(10,73733),(11,432395047754383388),(13,15101075639),(14,123709488111769),(15,1085494518219284663),(16,8302016736648811298949),(17,270241269362507780),(18,10847153946332009775110),(19,54172004114181456596340253113589170201),(21,9445746397715669524640),(22,968383881584377953),(24,21442154643463),(25,4764934151),(26,314470925970250359730541649975),(27,598035),(28,2619698896935045136423),(29,77380144799410672119767247),(30,69521536635570077278847113),(31,314470925970250359730138963993),(32,414378448879280152),(33,279805884713378602822683516953),(38,40134120775697),(39,1787959291186192388),(41,972865490979594390),(42,13490077833),(43,279805278885252099819220295686),(44,10268852361),(45,105563586043937),(46,122408425217936015472795680),(47,31435650307123669778006041),(48,69825297047599),(51,139654084747447),(53,1144000075715584093),(54,7932802582512719544353),(55,968383878027550752),(57,1144020420506026056),(58,4685941420765418627127),(59,180758893104798762613562769433),(60,11601929388159282270223957900678290601114509697057),(61,15101075511),(62,508960089374433305),(63,126),(68,1153045214095024288),(69,1153045214363582679),(70,214),(71,132506252222519),(72,572019281593229374),(73,218256749363225),(75,7969862720892540354693),(76,62129387094093),(80,38387564173826530413649952),(82,16175128751),(83,4685936913317500477465),(85,508942495712141344),(86,1144019868938387553),(89,1040455223410811033),(96,24483625881585443936452612),(100,1548343),(101,508967238012510285),(104,328793011515498503),(108,288262265680281628),(110,4630962181),(114,572024230469156911),(116,387349704155070489),(119,9445723867620689379382),(120,4685981958111478079561),(121,129757473153181),(125,2361467000100808409132),(128,79169199546393),(130,83021651255351),(144,69827176095791),(150,8892371098751414640836),(152,30829896057677201984028711),(153,824241199543222301),(154,534855082268683806469490794558),(156,279794096210708660564644642820),(157,1751930493294796804),(158,4362559543),(159,8522967772538641825847),(161,69822679736327),(162,572013781216280623),(167,900819988280836150),(169,62126769553453),(174,3542202753600629358668),(180,1819524076029878304),(183,508963937866719277),(189,279807698175818434919547650064),(193,4169459613796068098093),(196,69826370838587),(198,671817),(203,572014334193311791),(204,19345063864336529139925014),(205,30239925592079),(208,7449534511),(209,38387453335714109019439118),(219,3578961118363446878225),(226,4058752127207096115207),(227,778331),(228,132504104714400),(243,4026982436),(251,753683),(256,4685981960860726591535),(257,127008022913177),(258,53330005172249),(260,3763397025106856566790),(261,17047404670),(263,15089724916209562255388),(274,572010483352526873),(275,12685000861),(276,1085478024404041873),(290,4685981960860726730799),(293,1085494518219399334),(296,40135865606151),(297,314470925970241356379577516064),(307,807170154911494033511581073480),(308,140752253157449),(312,99),(321,5),(327,4685981958108189401125),(329,9445579699650418155588),(330,38083524775852071021019158),(334,968384433085456537),(340,633898146196754207207637696688),(352,8191322751507100082231),(354,38386973769907787465465881),(358,972891882413170886),(360,1567305453124837404),(361,12913153249393488019533),(363,224306412503116),(366,4685981958661636489263),(370,34155991759278403043590172),(375,972890232944377992),(377,532539),(378,123709421002838),(384,572010485298683933),(386,13422698583),(388,4362526749),(390,119990389043708725337047044),(393,2361457992901016723484),(408,123709689569481),(409,2361467001749538906140),(411,5639163528150468754710649362259974),(414,132506252320944),(415,38387933104204405648506956),(419,4563935261),(420,468430990457823264),(425,240179712685241618459898683417),(426,294931),(432,222105711263750),(433,1884265),(435,797206957395509303),(446,12282150975),(448,7047102501),(454,53328260309014),(459,15053052124237509427229),(470,132506252320956),(473,127006546518152),(477,860233),(481,1013430327178879126),(497,15503769654),(498,401453),(500,572017632124346401),(501,10469777501),(502,98834371735454046510235724),(504,38387453493360987906490416),(505,14646994047940528488452),(507,549499083426250789),(508,1040455223679312073),(512,468428239463981061),(514,8523287566048020906046),(519,1787969185918369801),(520,468430990793498671),(523,572024230469435439),(528,4362313753),(536,4169455102501000265774),(542,4685981958661636407358),(545,4685941425712012869679),(546,69826370822199),(553,37387489255453),(557,3837386691972967055367),(559,1144046262788169902),(560,40136536694801),(567,824241199543451680),(569,18438148098152730420502532),(570,314473948469262345536983933006),(582,141303418437728),(585,4685972948162437439538),(586,56080931938329),(608,216055242866692),(609,218254266122244),(610,508960090381033489),(611,14362869824),(612,222652312633348),(613,3318039),(615,4362444832),(618,3252489),(619,3318025),(620,3350793),(623,3252503),(625,3320765255823988736044),(626,3350807),(628,508967238280945737),(632,3252519),(633,8523409190181431484552),(634,216057927548972),(636,217707194990636),(638,222105241501740),(639,224854020571180),(642,2361457992901016780828),(650,21103725755664602350500046195415957548),(651,3252551),(652,3318087),(653,436891499951816733),(655,222657145061452),(657,85768416796697),(658,3318097),(659,3318109),(660,3318111),(663,4685959440662895558718),(669,51130981949469),(672,968384434092408985),(674,1638505),(678,15973802167),(688,69825431330863),(722,8892371098751414640776),(745,69825297080375),(746,1040449724912951449),(748,69825297276990),(749,491575),(750,118209782268051),(752,753724),(753,572024230469492798),(755,60480119693382),(756,30238717452293),(758,7969682573058013659200),(759,432397796801888332),(760,977365238222078024),(761,15503769783),(762,7084009138750291968054),(765,3837283095438514397189),(767,106113677860892),(768,4058752127208774164559),(770,450596),(776,572019281996005438),(778,56627466280967),(779,10804731912),(780,572019281391788079),(781,32989040222253),(782,463910898558353412),(783,4161200135),(784,69825498669118),(791,118207768879236),(795,571992890495352870),(802,571992890495336480),(804,4161200166),(806,69823350890534),(807,6510231581),(808,109964048244800),(809,4169401060404647960601),(810,508960090515308561),(812,109963377156150),(814,869299194304921745),(817,753737),(823,69825297104947),(824,53332622442525),(825,3691298838),(833,972895730301067411),(835,60480119693350),(837,38387490413869084560539692),(840,9445746394416463552672),(845,140203236270263),(854,6912786470),(859,118210788769887),(860,557116),(861,1787959290313760772),(862,1837530776884428881),(864,3173083187703512612868),(866,34088551653395),(868,572010485097168925),(874,69822679752751),(887,50582769418244),(888,3837386691975651647561),(889,3837386691975785865248),(896,130857387614409),(897,6912401415),(900,572024229395554366),(908,1824027674583752780),(909,1783495277937418316),(913,486445940937990221),(914,972888033719287940),(920,2089231806845254059076751080964100),(921,468430992672694351),(926,132504104657056),(930,508960090515644448),(947,571992890830938160),(949,69823350890518),(950,572004985794387993),(952,118761685434463),(959,88859885128367218314625030),(966,15944596463624),(970,122609573044256),(974,7382818854),(975,409605),(978,33539064520742),(981,15101305038),(989,508963937866604583),(994,491579),(998,2656412220204165152772),(1000,2140065532221906542598),(1002,4169459613798484222000),(1011,7969961814378463568008),(1017,3579087227950314528814),(1018,436884902143983641),(1022,30238717452307),(1026,69826370871355),(1030,508967238012370989),(1044,508963938873499696),(1050,572024230267854903),(1052,532525),(1054,8892344072204908544196),(1062,1157525167309324342),(1072,222105711386670),(1075,88520954478620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472079,get4 s2472079 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472079 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x163c03783d50cc5 0xd5c1be85d880e3 0x1cf42ba40818176 0xca4083805b0102) (w 0x1c42c583eb07b6 0x20e037802d00da 0xfac04180810ad9 0xb403680710b16)) (q (w 0xb4037852300de 0x1d41ea804080db 0x444056857f0472 0x241ae8257022e) (w 0x1c6036802d00de 0x158c10a82310cb9 0x2b408785db0082 0x241ae858900d6))) (q (q (w 0x14ec2bc406b820e 0x1d6037802d00da 0x41c03c81c90b2d 0x8c41d883b707ae) (w 0x16c020858f092e 0x1b4038806b00ea 0x16e1ae806f005a 0x1ac02d83010af1)) (q (w 0x16e037802d00da 0x16c086805f0afd 0xb6016806f00da 0x1b041a7838106a9) (w 0x334069802f002a 0xfc202fc11700b7 0x1514016406b833a 0x1b60c48504805b)))) (q (q (q (w 0x1be0f4833303d5 0x1c611c81050269 0x15203ac1bb08d1 0x17ea03cc3b30bba) (w 0xa341de408184fe 0x66c3dd81a28107 0x16404b4095847e 0x14e02980b50c5e)) (q (w 0x77436282f30e61 0x25e244851e80b3 0x1e9204dc10d0589 0x884277816b0296) (w 0x4ec04f85030982 0x13a054c17d0332 0x26c054404f8412 0x77412881eb0f3e))) (q (q (w 0x6840ca87d48137 0x17441948043001a 0x13e2006c4290136 0x10bc0ae4043809e) (w 0x1b541c788290402 0x864021841700c2 0x13e0be81dd0152 0x125412881eb0f3e)) (q (w 0x172c056c42903ba 0x172006c00d0b92 0x68404a405d8a36 0x342b3409583ba) (w 0x344021400d8bb6 0x97c0bb81950466 0x2be2f4826303ce 0x193432286d50261))))) (q (q (q (q (w 0x10a05ac1170472 0x2d42e880d10156 0x17a4057821b042e 0xc940ae40ab822e) (w 0x1eec1c78829016f 0x82420b86d500c2 0x187c0a981e9042e 0x10ac11c876d0c9a)) (q (w 0x77405585c90b96 0x25430f80568157 0xca411c80350c9a 0x2c2ba85710aee) (w 0x2e157800d0156 0x5bc0bd804d0a09 0x110c194803f0882 0x176c2cb81dd0846))) (q (q (w 0xc32006c0110b32 0x138c3cf83f50912 0x1340bd831d064a 0x110c27c81c501b2) (w 0x110422281dd0846 0xfe0bc8182806b 0xfc01a838500e1 0x110405385bf0bb6)) (q (w 0xabc00685c90b96 0x15ba006c00b0846 0x15c42bb80f1005a 0xabc005800d0aea) (w 0xae401980b08017 0x19bc20783b5019e 0x137c19481e903c2 0x363e284f901f6)))) (q (q (q (w 0x15e22383b70931 0xb42e080670b3d 0x172033c007055e 0x17627e8505021a) (w 0x1c602480330571 0x32033c00b00cd 0xca4220880d05ba 0x62402e400d8846)) (q (w 0x110416e880d001a 0x362cb84230652 0x1d1427482ed0141 0x165c08b84410ca6) (w 0x2c0338599001a 0x1ae2005c5670b26 0x24005400d88a6 0x16cc05685da8017))) (q (q (w 0x162a02ec3d100f6 0xc9406040678036 0x19c00540a1863a 0x19e005805d0b1a) (w 0x4e410b821b00ed 0x1de06885e9015e 0x20403880370d81 0x12c05040378856)) (q (w 0x33406980370092 0x2a01bc06700ee 0x3cc2bd405d80ba 0x19640a7800d085a) (w 0x163421582af0036 0x176202ec00b00ba 0xd6c12c825b05ca 0x166408586b906b2)))))) (q (q (q (q (q (w 0x17421583d104fa 0x16aa01bc00b006e 0xc0c2f7405d85ea 0x24c0a4868680cf) (w 0x1240c484f909e2 0x110421580d301d2 0xc9419f861080e3 0xb742b08417063a)) (q (w 0xfc03840778856 0x10ac1e8807701d2 0x12c01140718882 0x7b2011c0d30092) (w 0x2a040c3e5051e 0x32038c03700e2 0x3ec24d40a184fa 0x1b40f4847f03be))) (q (q (w 0xd62208035014f 0x20d421e84890105 0x1032041c4410472 0x178a01cc40b0072) (w 0x120c23d81e904b2 0x13f429480830072 0x28401a880507d2 0xf4403b84410856)) (q (w 0xfe01f8080806b 0x2c220842b006a 0xe2005c071006e 0x1b40f4848303be) (w 0x1ec00d85a6806b 0x2e0058598806f 0x2a01fc441007d 0xabc182400b8012)))) (q (q (q (w 0x11f40c6400b8016 0x159c005859680e3 0x20a424480b68017 0x1b5420b809500c2) (w 0x1dc09e820880ef 0x18dc11c81530c3e 0x105c01c407783ba 0x1ee220847f0906)) (q (w 0x134040c79f0151 0x181412885db03ba 0x8942ae404d88c2 0x8fc1a940838aae) (w 0x19243d280d30b5a 0x59c0a080450c6e 0x13404181d902be 0x176c302817d026e))) (q (q (w 0x26c2c9404d83ba 0x2c2ed804d04ae 0x9c4149404d8b16 0x154a041c65106b6) (w 0x11840a0815f03b2 0xabc25b80830c6e 0x176c10a808f03ba 0x1340058605026e)) (q (w 0xe4c32c835a8107 0xf44041884d01de 0x2c23182af009a 0x20e00485a6809b) (w 0x164a026c04d00fd 0x2562c882af005a 0x1eac04dc4b704d1 0x165400581550496))))) (q (q (q (q (w 0x1362c8804d012a 0x132050c0090b9d 0x16ca026c0070776 0xe4c33140ab8012) (w 0x108c157801b01de 0x23c00584b7009a 0x2562c680950016 0x102419782d307d1)) (q (w 0x37415d82b7051a 0x14942948093081e 0x218400884f90e62 0x1934362817d042e) (w 0x110c11c86050bb6 0x2b6230842303ba 0xfd43ce84930fe9 0x13d43e885010386))) (q (q (w 0x65c11d87f4815f 0x78404380ae816f 0x118401186c1042e 0x12426780cd015a) (w 0x2dc08b80d30096 0x1c0c05840238846 0x92024c40f019e 0x12400180050c3a)) (q (w 0x13f427c84cb09e2 0x5a001c04d0846 0x11ec23e84890de2 0x11342b0849f0936) (w 0x2c23180230846 0xc04a804d0842 0xbcc0058463015a 0x26a001c04d012a)))) (q (q (q (w 0x2c2c983570726 0x13421181e9090a 0x25401180030436 0x1fc0058463009a) (w 0xc21180008007 0x1812000c567009a 0x1d9a001c5db02fa 0x167a002c21b0c36)) (q (w 0x16742d1800b8e02 0x8e2ca843f0a9a 0xe343cf84730bb5 0x187c054402583ba) (w 0x18142ed879f00de 0x1af4235404983ba 0x94024404b8862 0x77c10c81e88093))) (q (q (w 0x13f438c8396809b 0x43403e804d09fe 0x70417484c480fb 0x138c218804b07fe) (w 0x12e27a850109fe 0x120c02582410c41 0x13d4282850b03d2 0x2c2ce404b80fa)) (q (w 0x402480228017 0x77c02b804a812b 0x1f403681e908fe 0x19ca025c049012a) (w 0x176c02780a30062 0xc60ee879f0c0a 0x33407e80850985 0x7043c68109008e))))))) (q (q (q (q (q (q (w 0xba417582e308d6 0x138c21883bd0a5e 0x13d428084ff0a7a 0x34a023c04d09f2) (w 0x7aa017c0cd005e 0x71c24e404f87ee 0x3ec14180470912 0x6c2c94047809a)) (q (w 0x16fa005c43f0016 0x2c2ca401b80ba 0x2e02580010062 0x15e23283fd06b1) (w 0x11fc23e82ff03d6 0x13407d849b093e 0x2c023c0a7008e 0x1c6a005c04b0062))) (q (q (w 0x8fc0a1879f07e6 0x1d2018c1dd00c2 0x1e7c028404b865a 0x39416b847f09b2) (w 0x139419b405d8122 0x65423486bd09b2 0x1b24069802f00ba 0xc4025810d071a)) (q (w 0x7a2018c4490196 0x147c23f85070442 0x5ac04880e50c42 0x12641eb840080bb) (w 0x1d63cf847f0906 0x1354069802f00a1 0x1af2028c71b07ae 0x11fc24481e9041e)))) (q (q (q (w 0x11a403a80510932 0x5ac018805d032a 0x146224804b0196 0x119202bc2ff00ad) (w 0x57203ac42f0e46 0x127c03a81eb00ae 0x11fc23d847d0912 0x112402884170ac2)) (q (w 0x16f2005c0010016 0x1a6c0aa85c500f2 0x144024808280a3 0xdc2e540578142) (w 0x17a43e640378012 0x2a4086807581a6 0x12c14a80a3013e 0x68430285db0f3e))) (q (q (w 0x284028808303ba 0x4005803700ae 0x12e21f806c8017 0x94a005c00b0b19) (w 0x1460df8655065a 0x334069802f066d 0x135c265805100af 0x14608b822502d2)) (q (w 0x1e611c81310c99 0x2161fc833109e5 0x10bc0278321012d 0x784043846708d2) (w 0x135c02b80b1037e 0x13e01780cd0996 0xe8c414825b0bc1 0x9c404c81c70a3e))))) (q (q (q (q (w 0x1e4011804f07d2 0xbcc27f84fd0a66 0x4a011c42100a2 0x4c4324401385e6) (w 0xbcc2ed801304b2 0x8e011807e8027 0x20a407287f508e9 0x112430c823b08d2)) (q (w 0x8c03f81b9048a 0x3f2005c0010016 0x1c6c073839f00d2 0x434049807509ce) (w 0x50c24486c50102 0x5ac0908061047e 0x77430285db0092 0x16a400f859c8047))) (q (q (w 0x162c039858c8093 0x40118491009f 0x23c2db40238016 0x8a42ae40518b52) (w 0x4240068279025a 0x1adc03040578542 0x24c06684f9013a 0x144150804d00ae)) (q (w 0x664051808080a3 0x14402bc5db0c0a 0x168a028c59503ba 0x1682034c5af00e6) (w 0xaa200fc5ad003e 0xd0c2c681d7096e 0xa8400fc01f06ee 0x6c02880690092)))) (q (q (q (w 0x42cb84910046 0xdd2011c07f0016 0xd6413c82c90f2a 0x5404e86c1010e) (w 0x34c066802f008a 0x16542c8858f0542 0x34a024c117044a 0x13cc02280630202)) (q (w 0x170c2e483f90662 0x12dc01540518b76 0x7642ac855b0aba 0x44c302813702be) (w 0x1b541d78261020e 0x50410b807900c2 0x77411c864d03d2 0x1a0c02a402b8002))) (q (q (w 0x162c2c983770b4a 0x1644028858f0542 0x1242ca80510056 0xae011800b0002) (w 0x1f32024c0090ba1 0xbc3fe8237036e 0x45c2f480d30026 0x4c2f980828027)) (q (w 0x28400485bd0542 0x14600485c48027 0x11430b40138026 0x242de85a50112) (w 0x4c028848d0b26 0x8c01580a10092 0xf8a005c00b0002 0x81402b40138542)))))) (q (q (q (q (q (w 0x1cc2c5402383ba 0x109401185f50012 0x2d2011c0010016 0x2c011805f027a) (w 0x33405180428047 0x1c04025804d01f2 0xd641ad847d0242 0x176c302828307f6)) (q (w 0xa842128597003e 0xebc202401f8b1e 0x8e432682c10282 0x1a4401082868057) (w 0xddc1fc883d096e 0x165c02d81070b26 0x7c01584250542 0x1654011858f0542))) (q (q (w 0x164403f80010016 0x42c7400b800e 0x2e001800a803f 0x2c00f80130b29) (w 0xc403e400b811a 0x13a009c41f007e 0xe6c377401f8012 0x122c2e987090e36)) (q (w 0x36403781990d76 0x116c2ed86050506 0x7740a2802507ea 0x1fc005841b0016) (w 0x107c01f80348047 0xcc14c40258882 0xc7c02e83ed0822 0xfc01282dd064e)))) (q (q (q (w 0x2c0008013083e 0x1fc0118001003e 0x1bcc0134013800e 0x13e428c84f107ea) (w 0x45c17984cf09fa 0xd74008805f0692 0x4c08b800b0002 0x4e00385b48023)) (q (w 0x1cc2008c0110119 0x3407c80dd03ee 0x13e42ed81dd0126 0xa0c260401f809a) (w 0x174c0e383bd0a6a 0xc4c051809f0896 0x51400f819900da 0x7742ed86050006))) (q (q (w 0x19c24f401f86ba 0x1a1c2f387d10ac2 0xe641d0817d0d16 0x7841aa81f703d2) (w 0xbc066804d0d82 0x80200ac0d3002a 0x1a1c02383fd0326 0x110401f807b03d6)) (q (w 0x124400a800d009e 0x36026801f06ba 0x11ec39982e70bdd 0x105c16e8201093e) (w 0x110401281970ac2 0x561ae8491009e 0x8e01986150d59 0x7c20d800d0029))))) (q (q (q (q (w 0x34003801a801b 0x3401b80aa801b 0x127c23d8600801b 0x5611c88350a2a) (w 0xe43bf844b0531 0x13d427784fd0a32 0xef428b85368037 0x1224205830304ce)) (q (w 0x8ec24d849f08f6 0xef42ec401f889a 0x112c2948359069a 0x16400a84fd0032) (w 0x7c11c80050c0a 0x20e400d401985e6 0xbcc00c83f50046 0x44006835d003e))) (q (q (w 0x106c046800b0002 0x62b3807f0016 0x89c01d83ad05bd 0x2e25b808b0756) (w 0x164a006c0050029 0x403285910b4a 0xfe401087248023 0x442e185c90542)) (q (w 0x415780650be2 0x212008c5950a8a 0x1094008401580ca 0x6603285a48023) (w 0xd1c052800b0af5 0x641bc859d04fa 0xd9a005c0010406 0xb7c1d6833d042a)))) (q (q (q (w 0xac04e82a50786 0x41bc800b0ed6 0x742cd400b80fe 0xb7c06483ac8033) (w 0x12dc05980190116 0x2c000820306f2 0x164c2ca85910b2e 0x162c10180008017)) (q (w 0x163a00cc5910b2a 0x5400c801100ee 0x1644000800b0b2a 0x2c00e858c8017) (w 0x164c03f85910002 0x15e402980008017 0x1e003800a8023 0x48200ac5d50b15))) (q (q (w 0x14179807900e2 0x2400984c70416 0x6d403540138806 0x4dc179816100f2) (w 0x4fc0a086050082 0x82c11c80050c6e 0x3140098065098e 0x2420180070002)) (q (w 0xac2c6400583ba 0x1c002802d0542 0x1c02002c07f0806 0x59c0a881d708be) (w 0x1504392802902c6 0x19415082ef059a 0x14046802d06f6 0x2420180070002)))))))) (q (q (q (q (w 0x23400a802c800b 0x42018007000a 0x1043f985da800b 0x3140a2800d0896) (w 0x77401682af0002 0x1654046823906ba 0x163403f858b000a 0x1041688016800f)) (q (w 0x149c1a7800f0912 0xfd43cf83610992 0x8e418484430c3e 0x2c00080c503ba) (w 0x162c046835d000e 0xd8a003c07f0b1a 0x1e0038009800a 0x41bd85ff0021))) (q (q (w 0x374261400b811a 0x12041ad84f908b6 0x193c001821903ee 0x110c00585db073a) (w 0xb4002859503ba 0x1fc0048007011a 0x400e85928007 0xde42c94009811a)) (q (w 0x1c00180088017 0x1dc433840038b16 0x1943f381070176 0x234001800106f6) (w 0x4cc2f640078af2 0x41c14e800710ce 0x2ec1bd80650fce 0x1e04680010006)))) (q (q (w 0xf2004c02d0119 0x400180bb000a 0x41c2374005811a 0x400180bb0fce) (w 0x242c9400d811a 0x874006400f800e 0x143f385ed10ce 0x400180bb001e)) (q (w 0x2c0038009011a 0x23400080070012 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h10 h15 h20 h28 h44 h58 h59 h62 h64 h79 h92 h116 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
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
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u126 := (R (R (R Z3979 u15 15) u62 62) u79 79)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u26 := (R (R (R Z3964 u15 15) u79 79) u90 90)
  have u42 := (R (R (R Z3970 u15 15) u79 79) u106 106)
  have u50 := (R (R (R Z3973 u15 15) u79 79) u114 114)
  have u60 := (R (R (R Z3978 u15 15) u79 79) u124 124)
  have good : Claims4 f s2472079 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1393 u89 89) u123 123),(R (R (R u50 Z2565 50) u58 58) u178 178),(R u1 Z3 1)⟩,⟨Z404,(R u50 (R u42 Z1729 42) 50),(R u57 Z2926 57),Z404⟩,⟨Z700,(R u37 Z1961 37),Z3546,Z700⟩,⟨(R u21 Z1083 21),(R (R Z2272 u106 106) u124 124),Z3951,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1524 u62 62),Z2653,(R u65 Z65 65)⟩,⟨Z516,Z1799,Z3247,Z516⟩,⟨Z816,Z2021,Z3665,Z816⟩,⟨(R u21 Z1144 21),(R u42 Z2347 42),Z4056,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1574 u15 15),Z2811,(R u65 Z129 65)⟩,⟨(R Z559 u79 79),Z1851,Z3319,(R Z559 u79 79)⟩,⟨Z936,Z2053,Z3816,Z936⟩,⟨(R Z1203 u20 20),(R Z2408 u15 15),Z4126,(R Z1203 u20 20)⟩⟩,⟨⟨Z185,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2858 u117 117),Z185⟩,⟨(R Z616 u92 92),Z1905,Z3427,(R Z616 u92 92)⟩,⟨(R (R u84 Z1038 84) u116 116),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3914,(R (R u84 Z1038 84) u116 116)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1461 21),Z2613,(R u65 Z19 65)⟩,⟨(R (R Z429 u10 10) u137 137),Z1765,(R u57 Z3117 57),(R (R Z429 u10 10) u137 137)⟩,⟨Z788,(R u37 Z1973 37),Z3604,Z788⟩,⟨(R u85 Z1107 85),(R u37 Z2278 37),Z3960,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1540,(R u60 (R u50 Z2661 50) 60),(R u65 Z71 65)⟩,⟨Z528,(R Z1813 u97 97),(R (R Z3263 u123 123) u125 125),Z528⟩,⟨Z820,Z2028,Z3694,Z820⟩,⟨(R u85 Z1159 85),(R u126 Z2369 126),Z4067,(R u85 Z1159 85)⟩⟩,⟨⟨Z150,Z1583,Z2815,Z150⟩,⟨(R (R (R Z586 u10 10) u28 28) u140 140),(R Z1867 u116 116),Z3325,(R (R (R Z586 u10 10) u28 28) u140 140)⟩,⟨(R (R Z957 u17 17) u20 20),Z2060,Z3868,(R (R Z957 u17 17) u20 20)⟩,⟨Z1217,Z2414,Z4137,Z1217⟩⟩,⟨⟨Z262,Z1640,(R (R Z2884 u64 64) u184 184),Z262⟩,⟨Z651,(R u37 Z1910 37),Z3449,Z651⟩,⟨(R u21 Z1044 21),Z2203,Z3924,(R u21 Z1044 21)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),Z2476,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1487 85),(R (R Z2619 u59 59) u179 179),Z35⟩,⟨(R (R Z455 u89 89) u105 105),Z1774,Z3211,(R (R Z455 u89 89) u105 105)⟩,⟨Z793,(R u101 Z1988 101),Z3613,Z793⟩,⟨Z1128,(R (R Z2325 u105 105) u125 125),(R (R Z3971 u15 15) u79 79),Z1128⟩⟩,⟨⟨(R u1 Z91 1),Z1553,(R u50 Z2766 50),(R u1 Z91 1)⟩,⟨(R Z538 u15 15),Z1819,Z3298,(R Z538 u15 15)⟩,⟨(R Z824 u79 79),Z2042,Z3747,(R Z824 u79 79)⟩,⟨(R u85 Z1169 85),Z2385,Z4075,(R u85 Z1169 85)⟩⟩,⟨⟨(R Z164 u20 20),Z1592,Z2838,(R Z164 u20 20)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z1873 37),Z3351,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u84 Z969 84),(R u57 Z2080 57),Z3896,(R u84 Z969 84)⟩,⟨Z1222,Z2435,Z4164,Z1222⟩⟩,⟨⟨Z288,(R Z1655 u92 92),(R Z2906 u116 116),Z288⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 Z1933 101),Z3501,(R (R Z668 u69 69) u79 79)⟩,⟨(R u85 Z1062 85),(R (R Z2219 u105 105) u123 123),Z3931,(R u85 Z1062 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2486,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u26 Z1506 26),(R (R (R Z2644 u113 113) u116 116) u123 123),(R u1 Z45 1)⟩,⟨(R (R Z510 u90 90) u106 106),(R Z1787 u33 33),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z510 u90 90) u106 106)⟩,⟨Z797,Z2011,Z3649,Z797⟩,⟨(R u21 Z1140 21),(R u42 Z2336 42),(R (R Z3980 u15 15) u79 79),(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1560,Z2795,(R u1 Z104 1)⟩,⟨Z547,(R (R Z1843 u44 44) u164 164),(R u126 Z3305 126),Z547⟩,⟨(R u50 (R u26 Z901 26) 50),Z2049,Z3755,(R u50 (R u26 Z901 26) 50)⟩,⟨Z1191,Z2394,Z4107,Z1191⟩⟩,⟨⟨(R u84 Z181 84),Z1609,Z2849,(R u84 Z181 84)⟩,⟨Z602,(R u101 Z1889 101),Z3359,Z602⟩,⟨Z982,(R (R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58) u170 170),Z3906,Z982⟩,⟨(R u84 Z1227 84),Z2450,(R u84 Z1227 84),(R u84 Z1227 84)⟩⟩,⟨⟨Z370,Z1712,(R Z2911 u116 116),Z370⟩,⟨Z687,(R u101 Z1941 101),Z3521,Z687⟩,⟨(R u21 Z1078 21),Z2256,(R (R Z3940 u15 15) u79 79),(R u21 Z1078 21)⟩,⟨(R (R Z1388 u89 89) u92 92),(R u50 Z2551 50),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1449 21),Z2594,(R u1 Z5 1)⟩,⟨Z405,(R u50 (R u42 Z1732 42) 50),(R u57 Z2927 57),Z405⟩,⟨Z719,(R u37 Z1969 37),Z3598,Z719⟩,⟨(R u21 Z1085 21),(R (R Z2273 u106 106) u124 124),Z3952,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1529,(R u60 Z2655 60),(R u65 Z67 65)⟩,⟨Z520,Z1800,(R (R Z3258 u123 123) u125 125),Z520⟩,⟨Z817,Z2022,Z3666,Z817⟩,⟨(R Z1154 u151 151),(R Z2353 u62 62),Z4058,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1577 u15 15),Z2812,(R u65 Z130 65)⟩,⟨(R Z560 u79 79),Z1853,Z3321,(R Z560 u79 79)⟩,⟨Z953,Z2054,Z3823,Z953⟩,⟨(R Z1205 u20 20),Z2409,Z4129,(R Z1205 u20 20)⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2859,(R u84 Z186 84)⟩,⟨(R Z617 u92 92),(R u37 Z1906 37),Z3428,(R Z617 u92 92)⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3917,(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨(R u57 Z1248 57),Z2465,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1470 u157 157),(R (R Z2615 u59 59) u179 179),(R u65 Z21 65)⟩,⟨(R u65 Z434 65),Z1770,(R u57 Z3118 57),(R u65 Z434 65)⟩,⟨Z789,(R u101 Z1985 101),Z3608,Z789⟩,⟨(R u85 Z1109 85),(R u37 Z2284 37),(R (R Z3965 u15 15) u79 79),(R u85 Z1109 85)⟩⟩,⟨⟨Z87,(R u126 Z1541 126),(R u60 Z2664 60),Z87⟩,⟨Z532,(R Z1814 u97 97),(R u126 Z3292 126),Z532⟩,⟨Z821,Z2029,Z3742,Z821⟩,⟨(R u85 Z1166 85),(R u126 Z2371 126),Z4069,(R u85 Z1166 85)⟩⟩,⟨⟨Z156,Z1584,Z2823,Z156⟩,⟨(R (R (R Z587 u10 10) u44 44) u140 140),(R Z1868 u116 116),Z3326,(R (R (R Z587 u10 10) u44 44) u140 140)⟩,⟨(R (R Z959 u17 17) u20 20),(R u57 (R u42 Z2067 42) 57),Z3871,(R (R Z959 u17 17) u20 20)⟩,⟨(R u84 Z1219 84),Z2416,Z4140,(R u84 Z1219 84)⟩⟩,⟨⟨(R Z270 u5 5),Z1647,(R (R Z2885 u64 64) u184 184),(R Z270 u5 5)⟩,⟨Z654,(R u37 Z1912 37),Z3475,Z654⟩,⟨(R u21 Z1050 21),Z2214,Z3925,(R u21 Z1050 21)⟩,⟨(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),Z2482,(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1496 u89 89) u125 125),(R (R (R Z2641 u113 113) u116 116) u123 123),(R u1 Z38 1)⟩,⟨Z486,Z1775,Z3226,Z486⟩,⟨Z794,(R u101 Z1995 101),Z3642,Z794⟩,⟨(R u21 Z1130 21),Z2329,(R (R Z3972 u15 15) u79 79),(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1554,(R (R Z2777 u53 53) u62 62),(R u1 Z92 1)⟩,⟨Z541,Z1831,Z3299,Z541⟩,⟨(R Z825 u79 79),Z2043,Z3749,(R Z825 u79 79)⟩,⟨(R u85 Z1170 85),Z2387,Z4078,(R u85 Z1170 85)⟩⟩,⟨⟨(R u84 Z175 84),Z1597,Z2839,(R u84 Z175 84)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u37 Z1875 37),Z3352,(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R u84 Z970 84),(R u57 Z2083 57),(R (R Z3897 u15 15) u79 79),(R u84 Z970 84)⟩,⟨Z1223,Z2437,Z1223,Z1223⟩⟩,⟨⟨Z291,Z1656,(R Z2907 u116 116),Z291⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1934 101),Z3505,(R (R Z670 u69 69) u79 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2220 u105 105) u123 123),Z3933,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2487,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u26 Z1511 26),(R u60 (R u50 Z2649 50) 60),(R u65 Z62 65)⟩,⟨(R (R Z511 u90 90) u106 106),(R Z1788 u33 33),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z511 u90 90) u106 106)⟩,⟨(R Z801 u15 15),Z2016,Z3651,(R Z801 u15 15)⟩,⟨(R u21 Z1141 21),(R u42 Z2340 42),Z4050,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1562,(R u126 Z2799 126),(R u65 Z116 65)⟩,⟨Z548,(R (R Z1844 u44 44) u164 164),(R u126 Z3306 126),Z548⟩,⟨(R u50 (R u26 Z903 26) 50),Z2050,Z3756,(R u50 (R u26 Z903 26) 50)⟩,⟨Z1192,Z2399,Z4110,Z1192⟩⟩,⟨⟨Z182,Z1620,Z2850,Z182⟩,⟨(R Z612 u92 92),(R u101 Z1891 101),Z3375,(R Z612 u92 92)⟩,⟨(R Z988 u81 81),(R (R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58) u170 170),Z3908,(R Z988 u81 81)⟩,⟨Z1228,(R (R (R Z2456 u44 44) u64 64) u176 176),Z1228,Z1228⟩⟩,⟨⟨(R Z376 u136 136),(R u42 Z1723 42),(R u57 Z2923 57),(R Z376 u136 136)⟩,⟨(R (R Z692 u10 10) u142 142),Z1958,Z3522,(R (R Z692 u10 10) u142 142)⟩,⟨(R u21 Z1080 21),Z2258,Z3945,(R u21 Z1080 21)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R u50 Z2557 50),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1452 21),Z2606,(R u1 Z9 1)⟩,⟨(R u1 Z417 1),Z1751,(R u57 Z2928 57),(R u1 Z417 1)⟩,⟨Z723,(R u37 Z1970 37),Z3602,Z723⟩,⟨(R u85 Z1103 85),(R (R Z2275 u106 106) u124 124),Z3954,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u126 Z1530 126),(R u60 (R u50 Z2658 50) 60),(R u65 Z69 65)⟩,⟨Z521,Z1808,(R (R Z3259 u123 123) u125 125),Z521⟩,⟨Z818,Z2023,Z3668,Z818⟩,⟨(R u85 Z1156 85),(R u126 Z2358 126),Z4061,(R u85 Z1156 85)⟩⟩,⟨⟨Z141,(R Z1579 u15 15),Z2813,Z141⟩,⟨Z565,(R Z1865 u116 116),Z3322,Z565⟩,⟨Z954,Z2056,Z3854,Z954⟩,⟨(R u84 Z1213 84),Z2411,Z4132,(R u84 Z1213 84)⟩⟩,⟨⟨(R u84 Z187 84),Z1634,(R (R Z2880 u64 64) u184 184),(R u84 Z187 84)⟩,⟨(R (R Z642 u5 5) u15 15),(R u37 Z1907 37),Z3430,(R (R Z642 u5 5) u15 15)⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3918,(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨(R u57 Z1251 57),Z2468,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1475 85),(R (R Z2616 u59 59) u179 179),(R u65 Z25 65)⟩,⟨(R u65 Z437 65),Z1771,(R (R Z3129 u53 53) u62 62),(R u65 Z437 65)⟩,⟨Z790,(R u101 Z1986 101),Z3610,Z790⟩,⟨(R u85 Z1111 85),(R u37 Z2287 37),(R (R Z3966 u15 15) u79 79),(R u85 Z1111 85)⟩⟩,⟨⟨Z88,(R u126 Z1542 126),Z2753,Z88⟩,⟨(R Z533 u15 15),(R Z1817 u97 97),(R u126 Z3293 126),(R Z533 u15 15)⟩,⟨Z822,Z2031,Z3745,Z822⟩,⟨(R u85 Z1167 85),(R u126 Z2375 126),Z4070,(R u85 Z1167 85)⟩⟩,⟨⟨Z159,Z1586,Z2824,Z159⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R Z1869 u116 116),Z3327,(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R (R Z960 u17 17) u20 20),(R u57 (R u42 Z2070 42) 57),Z3872,(R (R Z960 u17 17) u20 20)⟩,⟨(R u84 Z1220 84),Z2420,Z4150,(R u84 Z1220 84)⟩⟩,⟨⟨Z284,(R Z1653 u92 92),Z2888,Z284⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 Z1913 37),Z3498,(R (R Z665 u69 69) u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2217 u105 105) u123 123),Z3928,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),Z2484,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1500,(R (R (R Z2642 u113 113) u116 116) u123 123),(R u1 Z39 1)⟩,⟨Z496,Z1782,Z3227,Z496⟩,⟨Z795,(R u101 Z1996 101),Z3644,Z795⟩,⟨(R u21 Z1131 21),(R u42 Z2330 42),(R (R Z3974 u15 15) u79 79),(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1557,(R u126 Z2793 126),(R u1 Z102 1)⟩,⟨Z542,(R (R Z1839 u44 44) u164 164),Z3300,Z542⟩,⟨(R Z827 u79 79),Z2045,Z3752,(R Z827 u79 79)⟩,⟨Z1182,Z2388,Z4104,Z1182⟩⟩,⟨⟨(R u84 Z177 84),(R Z1600 u79 79),Z2840,(R u84 Z177 84)⟩,⟨Z592,(R u37 Z1879 37),Z3353,Z592⟩,⟨(R u84 Z971 84),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3902,(R u84 Z971 84)⟩,⟨(R u84 Z1225 84),Z2439,(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨(R Z295 u69 69),(R Z1657 u92 92),Z2909,(R Z295 u69 69)⟩,⟨Z671,(R u101 Z1937 101),Z3517,Z671⟩,⟨Z1076,(R (R Z2222 u105 105) u123 123),Z3936,Z1076⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u57 (R u50 Z2490 50) 57),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u26 Z1512 26),(R u50 Z2650 50),(R u65 Z63 65)⟩,⟨Z512,(R Z1791 u33 33),(R (R (R Z3234 u59 59) u64 64) u191 191),Z512⟩,⟨Z814,Z2017,Z3661,Z814⟩,⟨(R u21 Z1142 21),(R u42 Z2342 42),Z4053,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1566,(R (R Z2802 u114 114) u117 117),(R u65 Z118 65)⟩,⟨Z554,Z1845,Z3317,Z554⟩,⟨(R u84 Z921 84),Z2051,Z3757,(R u84 Z921 84)⟩,⟨Z1197,(R Z2404 u15 15),Z4113,Z1197⟩⟩,⟨⟨(R u84 Z183 84),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2855 u117 117),(R u84 Z183 84)⟩,⟨(R Z614 u92 92),(R u101 Z1895 101),Z3424,(R Z614 u92 92)⟩,⟨(R (R u84 Z1036 84) u92 92),Z2170,Z3909,(R (R u84 Z1036 84) u92 92)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨Z400,(R u50 (R u42 Z1726 42) 50),(R u57 Z2924 57),Z400⟩,⟨(R (R Z693 u10 10) u142 142),(R u37 Z1959 37),Z3524,(R (R Z693 u10 10) u142 142)⟩,⟨(R u21 Z1081 21),Z2267,Z3946,(R u21 Z1081 21)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R u50 Z2560 50),(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1456 21),Z2610,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u1 Z421 1),(R (R (R Z1763 u97 97) u106 106) u114 114),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u1 Z421 1)⟩,⟨Z777,(R u37 Z1972 37),Z3603,Z777⟩,⟨(R u85 Z1104 85),Z2276,Z3957,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u126 Z1536 126),(R u50 Z2659 50),(R u65 Z70 65)⟩,⟨Z522,Z1811,(R (R Z3260 u123 123) u125 125),Z522⟩,⟨Z819,Z2025,Z3670,Z819⟩,⟨(R u85 Z1157 85),(R u126 Z2365 126),Z4064,(R u85 Z1157 85)⟩⟩,⟨⟨Z146,Z1580,Z2814,Z146⟩,⟨Z570,Z1866,Z3323,Z570⟩,⟨Z956,Z2057,Z3866,Z956⟩,⟨Z1216,Z2413,Z4134,Z1216⟩⟩,⟨⟨Z189,Z1635,(R (R Z2881 u64 64) u184 184),Z189⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 Z1908 37),Z3445,(R (R Z644 u5 5) u15 15)⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3919 u15 15) u79 79),(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2474,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1481 85),(R (R Z2618 u59 59) u179 179),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u65 Z443 65),Z1773,(R u126 (R Z3208 u125 125) 126),(R u65 Z443 65)⟩,⟨Z792,(R u101 Z1987 101),Z3612,Z792⟩,⟨(R u85 Z1112 85),(R u37 Z2290 37),(R (R Z3969 u15 15) u79 79),(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u126 Z1546 126),(R u50 Z2765 50),(R u1 Z90 1)⟩,⟨(R Z534 u15 15),Z1818,(R u126 Z3294 126),(R Z534 u15 15)⟩,⟨Z823,Z2035,Z3746,Z823⟩,⟨(R u85 Z1168 85),Z2382,Z4072,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z162 u20 20),Z1588,Z2837,(R Z162 u20 20)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R Z1870 u116 116),Z3328,(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R u84 Z967 84),(R u57 (R u42 Z2074 42) 57),Z3895,(R u84 Z967 84)⟩,⟨(R u84 Z1221 84),Z2425,Z4153,(R u84 Z1221 84)⟩⟩,⟨⟨Z287,(R Z1654 u92 92),Z2889,Z287⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 Z1932 101),Z3500,(R (R Z666 u69 69) u79 79)⟩,⟨(R u85 Z1060 85),(R Z2218 u105 105),Z3930,(R u85 Z1060 85)⟩,⟨Z1341,Z2485,Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u26 Z1501 26),(R (R Z2643 u113 113) u116 116),(R u1 Z42 1)⟩,⟨(R (R Z508 u90 90) u106 106),Z1785,Z3231,(R (R Z508 u90 90) u106 106)⟩,⟨Z796,(R u101 Z1998 101),Z3645,Z796⟩,⟨(R u21 Z1133 21),Z2333,(R (R Z3977 u15 15) u79 79),(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1558,(R u126 Z2794 126),(R u1 Z103 1)⟩,⟨Z546,(R (R Z1842 u44 44) u164 164),(R u126 Z3304 126),Z546⟩,⟨Z883,Z2048,Z3753,Z883⟩,⟨Z1190,Z2390,Z4105,Z1190⟩⟩,⟨⟨Z178,Z1606,Z2841,Z178⟩,⟨Z595,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3357,Z595⟩,⟨Z980,(R (R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58) u170 170),Z3903,Z980⟩,⟨(R u84 Z1226 84),Z2444,(R u84 Z1226 84),(R u84 Z1226 84)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z1658 u92 92),(R Z2910 u116 116),(R (R Z352 u69 69) u79 79)⟩,⟨Z681,(R u101 Z1938 101),Z3519,Z681⟩,⟨(R u21 Z1077 21),Z2254,Z3939,(R u21 Z1077 21)⟩,⟨Z1384,(R u50 Z2548 50),Z1384,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u26 Z1517 26),(R u60 Z2652 60),(R u65 Z64 65)⟩,⟨Z515,Z1796,(R (R (R Z3236 u59 59) u64 64) u191 191),Z515⟩,⟨Z815,Z2019,Z3663,Z815⟩,⟨(R u21 Z1143 21),Z2344,Z4055,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1571,Z2806,(R u65 Z126 65)⟩,⟨Z558,Z1849,Z3318,Z558⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),Z2052,Z3810,(R (R (R Z934 u81 81) u90 90) u114 114)⟩,⟨Z1202,(R Z2406 u15 15),Z4124,Z1202⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2856 u117 117),(R u84 Z184 84)⟩,⟨(R Z615 u92 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3425,(R Z615 u92 92)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),Z2188,Z3911,(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨Z402,(R u42 Z1727 42),(R u57 Z2925 57),Z402⟩,⟨Z698,(R u37 Z1960 37),Z3525,Z698⟩,⟨(R u21 Z1082 21),(R (R Z2270 u106 106) u124 124),Z3949,(R u21 Z1082 21)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R u50 Z2562 50) u58 58) u178 178),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
