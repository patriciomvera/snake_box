import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2720998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 57349) (lf 57349)) (lf 11879686309) (lf 15906513101) (lf 1974385)) (node (node (lf 95118293082253) (lf 109961363914776) (lf 95118293082253) (lf 95118293082253)) (lf 11363464594523139899412) (lf 117112149942421) (lf 17114816699)) (node (node (lf 30238247673875) (lf 116561655005256) (lf 30238247673875) (lf 30238247673875)) (lf 139101174472861) (lf 12839492374438240485452) (lf 3482023)) (node (lf 106113677893785) (lf 125907571875973) (lf 13208364209916567371814) (lf 3473729))) (node (node (node (lf 10000343173) (lf 3441009) (lf 10000343173) (lf 10000343173)) (lf 12819243183) (lf 16040730831) (lf 132507057660081)) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (lf 11437260579116744491030) (lf 122610110881991) (lf 2089087)) (node (node (lf 963853893275631750) (lf 125358687682646) (lf 963853893275631750) (lf 963853893275631750)) (lf 11732696719070832541742) (lf 12913288357382577635406) (lf 3473689)) (node (lf 11611185285) (lf 12027736546106405347334) (lf 62129454227529) (lf 3424585))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (lf 11879702673) (lf 53331750363153) (lf 2023635)) (node (node (lf 46732801122323) (lf 2064508) (lf 46732801122323) (lf 46732801122323)) (lf 12819325083) (lf 123709622493385) (lf 9445881521099733975230)) (node (node (lf 720660063086346376) (lf 139653412798566) (lf 720660063086346376) (lf 720660063086346376)) (lf 1441187619047702576) (lf 1153045214564909264) (lf 3162411)) (node (lf 12282355879) (lf 44535120453641) (lf 139104396091597) (lf 3473749))) (node (node (node (lf 9740205138888510980100) (lf 98965710602256) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3691405331) (lf 132506252353681) (lf 16577650871)) (node (node (lf 99516339626131) (lf 117659958689846) (lf 99516339626131) (lf 99516339626131)) (lf 68723839311901) (lf 6510305365) (lf 17248952513)) (node (lf 720662262378037388) (lf 1153027620096835744) (lf 13134568226422340206628) (lf 3522869)) (node (lf 11812520072) (lf 972891882211819656) (lf 69826438291503) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3506535) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 1695823) (lf 62129856913457)) (node (node (lf 44533509398537) (lf 125354526933016) (lf 44533509398537) (lf 44533509398537)) (lf 103366241173668) (lf 972894631594852500) (lf 8389615677)) (node (node (lf 47832447000599) (lf 126457259802696) (lf 47832447000599) (lf 47832447000599)) (lf 139100905906333) (lf 12839492371139302883356) (lf 3178761)) (node (lf 123708011454621) (lf 954875284611965060) (lf 131407143526599) (lf 3178821))) (node (node (node (lf 13221601413) (lf 3539313) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 16040845519) (lf 1085498367919390896)) (node (node (lf 10403094675) (lf 138548935098396) (lf 10403094675) (lf 10403094675)) (lf 1107989974220161174) (lf 122609976533143) (lf 1720444884832075870)) (node (node (lf 18143619768329) (lf 139652339056726) (lf 18143619768329) (lf 18143619768329)) (lf 140200686117047) (lf 1144037465621479630) (lf 3195163)) (node (lf 15369281669) (lf 127008023060679) (lf 62129722662989) (lf 3162443))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (lf 11879686289) (lf 101553901283135817486237712) (lf 1859795)) (node (node (lf 29138736029701) (lf 109963242962996) (lf 29138736029701) (lf 29138736029701)) (lf 1548349) (lf 119311307448473) (lf 17249067261)) (node (lf 972865490711117960) (lf 1441187618913386528) (lf 1153045214162190496) (lf 3309867)) (node (lf 15503646887) (lf 12101424440460528091144) (lf 139104127393965) (lf 3408215))) (node (node (node (lf 110511187370119) (lf 116557896908816) (lf 110511187370119) (lf 110511187370119)) (lf 12148170899) (lf 5704933395) (lf 17181884632)) (node (node (lf 99516339658901) (lf 131953610063926) (lf 99516339658901) (lf 99516339658901)) (lf 68723570745373) (lf 6107602973) (lf 3162371)) (node (lf 18143888220177) (lf 55531042054213) (lf 130307497435301) (lf 3473719)) (node (lf 163831125229612) (lf 181425459019852) (lf 13503584176538181550126) (lf 3490145)))) (node (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 6375989319) (lf 13577312605488510992464)) (node (node (lf 97317584773257) (lf 139648178307096) (lf 97317584773257) (lf 97317584773257)) (lf 103366241058964) (lf 52232641470535) (lf 141304224768189)) (node (node (lf 10256777027746147745798) (lf 117661971955796) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 35738356244535) (lf 69825498701915) (lf 3358995)) (node (lf 1351717) (lf 47834058006599) (lf 1108016365720846534) (lf 3342661))) (node (node (node (lf 1105927) (lf 3473779) (lf 1105927) (lf 1105927)) (lf 35737416622097) (lf 62127843434569) (lf 1007699)) (node (node (lf 14161207443) (lf 1572928) (lf 14161207443) (lf 14161207443)) (lf 4228358203) (lf 9076770979996205891734) (lf 14093884496544365527102)) (node (node (lf 1261021641035644936) (lf 138553498501216) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1144019871287689398) (lf 6510338081) (lf 3178789)) (node (lf 125906229436549) (lf 963883583378350214) (lf 68726792429645) (lf 3293515))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16174817457) (lf 123709085556937) (lf 2089207)) (node (node (lf 46732801187861) (lf 125356405981236) (lf 46732801187861) (lf 46732801187861)) (lf 33539064504349) (lf 15101272217) (lf 17249067249)) (node (lf 102265051635858) (lf 106115557105825) (lf 15504023779) (lf 3309873)) (node (lf 1035927981531652230) (lf 114912455614661) (lf 1957999) (lf 3539287))) (node (node (node (lf 10268778629) (lf 126453501706256) (lf 10268778629) (lf 10268778629)) (lf 837769598330101906) (lf 14698586323) (lf 8523849851)) (node (node (lf 117110136316053) (lf 116561118134336) (lf 117110136316053) (lf 117110136316053)) (lf 106115557187741) (lf 6510256157) (lf 3252619)) (node (lf 53328528777233) (lf 55531042021381) (lf 129757741613220) (lf 3178813)) (node (lf 12483674284) (lf 14631420108) (lf 140203907735727) (lf 3309923)))) (node (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 7449731087) (lf 13577312604388730732592)) (node (node (lf 7674638247921714299016) (lf 105563585773596) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396149973036711974) (lf 1540278906820018198) (lf 1153060609606910140)) (node (node (lf 118209782161559) (lf 131955623329876) (lf 118209782161559) (lf 118209782161559)) (lf 69823350956079) (lf 69825364451415) (lf 3277079)) (node (lf 55528894275589) (lf 56630687948871) (lf 1108016365720617126) (lf 3293511))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (lf 62126769446929) (lf 62127843418185) (lf 679987)) (node (node (lf 29138736029715) (lf 1835104) (lf 29138736029715) (lf 29138736029715)) (lf 12685107379) (lf 14564384981) (lf 141304358887615)) (node (node (lf 119307817394327) (lf 138553766936676) (lf 119307817394327) (lf 119307817394327)) (lf 35738356260913) (lf 141302345490641) (lf 3211559)) (node (lf 56628540203047) (lf 44535120453701) (lf 13429788191944442740780) (lf 3211601))) (node (node (node (lf 13745036271621) (lf 3539327) (lf 13745036271621) (lf 13745036271621)) (lf 3691421747) (lf 132505178579089) (lf 17114783975)) (node (node (lf 83418980840616371454885892) (lf 139650057355316) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35738221977629) (lf 745555) (lf 17249050865)) (node (lf 4093878293) (lf 1153027620231151792) (lf 55531981545509) (lf 3391797)) (node (lf 96768164659336) (lf 119311039013001) (lf 69826572574799) (lf 3211615))) (node (node (node (lf 13490069641) (lf 1245208) (lf 13490069641) (lf 13490069641)) (lf 33538661720085) (lf 981902380739747986) (lf 8523833403)) (node (node (lf 117110136283269) (lf 126456722931776) (lf 117110136283269) (lf 117110136283269)) (lf 106115557138605) (lf 8389304397) (lf 3326211)) (node (lf 53330676293657) (lf 117111747322053) (lf 57731273252903) (lf 3350935)) (node (lf 7315267629) (lf 630853) (lf 131407143362735) (lf 3424613))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 155653) (lf 155653)) (lf 12685025453) (lf 15906480325) (lf 62129856946257)) (node (node (lf 918828891648401540) (lf 116558433779736) (lf 918828891648401540) (lf 918828891648401540)) (lf 1387141674136010772) (lf 119311307415701) (lf 16846119099)) (node (node (lf 47830433718291) (lf 117661166649416) (lf 47830433718291) (lf 47830433718291)) (lf 103915996946589) (lf 12839366270349736509468) (lf 3514795)) (node (lf 123705863938201) (lf 125908377247941) (lf 13208337187768711561254) (lf 3506497))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 14966972615) (lf 141303419117745)) (node (node (lf 1812127763) (lf 125354795368476) (lf 1812127763) (lf 1812127763)) (lf 105015642742935) (lf 122610110881943) (lf 69827243663455)) (node (node (lf 1253401) (lf 126458199326806) (lf 1253401) (lf 1253401)) (lf 106115691405495) (lf 123710025195735) (lf 3490073)) (node (lf 15369347237) (lf 12027736550504854511622) (lf 1621353597059760200) (lf 3457353))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (lf 16174686383) (lf 62127843385361) (lf 2023603)) (node (node (lf 15944596496389) (lf 2080894) (lf 15944596496389) (lf 15944596496389)) (lf 16845889723) (lf 15101272277) (lf 9445881521099197104318)) (node (node (lf 972865490711134356) (lf 138554572243056) (lf 972865490711134356) (lf 972865490711134356)) (lf 1441187619047702560) (lf 1013431976446263456) (lf 3195179)) (node (lf 11745419399) (lf 57729259986953) (lf 139104396091565) (lf 3490133))) (node (node (node (lf 9731907719) (lf 100065222246416) (lf 9731907719) (lf 9731907719)) (lf 11289668611578937106450) (lf 1728595) (lf 17249001689)) (node (node (lf 117108525670547) (lf 123157516910646) (lf 117108525670547) (lf 117108525670547)) (lf 33538661785629) (lf 8389402715) (lf 17248821441)) (node (lf 846764701413228692) (lf 1613893) (lf 13134550210374361710628) (lf 3359031)) (node (lf 11812503688) (lf 972891882211803272) (lf 69826438094895) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 5436465223) (lf 62129856716849)) (node (node (lf 114908697059465) (lf 126454038577176) (lf 114908697059465) (lf 114908697059465)) (lf 103366241173652) (lf 117112082825364) (lf 8389500989)) (node (node (lf 47832446984211) (lf 131954818023496) (lf 47832446984211) (lf 47832446984211)) (lf 7084401006900703232156) (lf 12839492374437837766684) (lf 3211529)) (node (lf 123708011454617) (lf 1026932878649892996) (lf 131407143526567) (lf 3227973))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (lf 16040583343) (lf 16040714383) (lf 1153054011731607728)) (node (node (lf 12013707411) (lf 139648446742556) (lf 12013707411) (lf 12013707411)) (lf 1107986125593821334) (lf 9076798002144061571270) (lf 1720444884832075838)) (node (node (lf 18143619751945) (lf 125359358771296) (lf 18143619751945) (lf 18143619751945)) (lf 140200686117039) (lf 1144036915530088654) (lf 3326235)) (node (lf 99517413499013) (lf 127007083520135) (lf 62129722662957) (lf 3195211))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (lf 16174686381) (lf 123709085573321) (lf 1859763)) (node (node (lf 46730922074117) (lf 116560312827956) (lf 46730922074117) (lf 46730922074117)) (lf 35738222026805) (lf 14564368537) (lf 141304359002353)) (node (lf 1270064574820999186) (lf 106115691421857) (lf 1859683) (lf 3326251)) (node (lf 15503515783) (lf 12101532526851584983048) (lf 1080994217999302828) (lf 3424599))) (node (node (node (lf 13490004103) (lf 117657408552976) (lf 13490004103) (lf 13490004103)) (lf 12550856883) (lf 6107619411) (lf 2015448)) (node (node (lf 117108525703317) (lf 138550679928886) (lf 117108525703317) (lf 117108525703317)) (lf 95507501207548606221221916) (lf 8389353501) (lf 3187075)) (node (lf 35736342732825) (lf 46734143692805) (lf 129757741859012) (lf 3506487)) (node (lf 1433773) (lf 1695949) (lf 140203907735783) (lf 3514795)))) (node (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (lf 3288719399) (lf 7449731143) (lf 13577312605488510992432)) (node (node (lf 114910844690577) (lf 1277980) (lf 114910844690577) (lf 114910844690577)) (lf 1499191) (lf 52232641372183) (lf 139105067180221)) (node (node (lf 100615582834835) (lf 123159530176596) (lf 100615582834835) (lf 100615582834835)) (lf 69823350956091) (lf 53332690001999) (lf 3391763)) (node (lf 29140078338053) (lf 56630151028807) (lf 1108016365720846502) (lf 3211591))) (node (node (node (lf 1543577607) (lf 3506547) (lf 1543577607) (lf 1543577607)) (lf 62126769446959) (lf 62128917192783) (lf 1007667)) (node (node (lf 12013756563) (lf 1638472) (lf 12013756563) (lf 12013756563)) (lf 4094124083) (lf 9076798002144061472918) (lf 141304358985967)) (node (node (lf 1261025489527685128) (lf 139653010145376) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1144019871287689390) (lf 1585320401457250336) (lf 3227941)) (node (lf 1026919682631049348) (lf 1035941177416278150) (lf 68726792429613) (lf 3342667))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (lf 16174686353) (lf 132505178579145) (lf 2023655)) (node (node (lf 46732801122309) (lf 126455917625396) (lf 46732801122309) (lf 46732801122309)) (lf 68723570860085) (lf 14564270233) (lf 17249067233)) (node (lf 1286173) (lf 141300197728433) (lf 15436906723) (lf 3326257)) (node (lf 11879637157) (lf 110514274869385) (lf 69826572574823) (lf 3178845))) (node (node (node (lf 110511187370117) (lf 131951059927056) (lf 110511187370117) (lf 110511187370117)) (lf 1482805) (lf 14295916691) (lf 8389615707)) (node (node (lf 99516339626117) (lf 117660629778496) (lf 99516339626117) (lf 99516339626117)) (lf 103916399665309) (lf 8389402701) (lf 3260675)) (node (lf 53330676293661) (lf 11953868503918762827780) (lf 1892455) (lf 3277117)) (node (lf 1417261) (lf 5436448837) (lf 132507191861423) (lf 3342691)))) (node (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 100949364644900102929432590) (lf 141303419363565)) (node (node (lf 7674638256168252850316) (lf 109961632350236) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1396149973036711958) (lf 1540282755446259734) (lf 140754468946108)) (node (node (lf 118209782145171) (lf 138552693194836) (lf 118209782145171) (lf 118209782145171)) (lf 69823216705591) (lf 69825364418639) (lf 3375385)) (node (lf 1315079681447600132) (lf 47834057990151) (lf 62129454243941) (lf 3342663))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (lf 11215908654132681342992) (lf 44535388905489) (lf 1666398938913718322)) (node (node (lf 46730922074131) (lf 1867876) (lf 46730922074131) (lf 46730922074131)) (lf 12685107355) (lf 15101272279) (lf 140204578824383)) (node (node (lf 119307280507017) (lf 139653278580836) (lf 119307280507017) (lf 119307280507017)) (lf 35738356260897) (lf 141302345490593) (lf 3227943)) (node (lf 56628540137479) (lf 57729259987013) (lf 139104396091621) (lf 3375445))) (node (node (node (lf 40133852209157) (lf 83572547584016) (lf 40133852209157) (lf 40133852209157)) (lf 3959857203) (lf 132506252353737) (lf 17114783927)) (node (node (lf 86321931657363) (lf 105565330604086) (lf 86321931657363) (lf 86321931657363)) (lf 68723839311925) (lf 8255168603) (lf 17249050849)) (node (lf 88521223397525) (lf 1153027620231151776) (lf 57731139018789) (lf 3424565)) (node (lf 11812520100) (lf 972891882211819716) (lf 69826572574767) (lf 3244383))) (node (node (node (lf 13490135177) (lf 98966247473176) (lf 13490135177) (lf 13490135177)) (lf 1387141674136125476) (lf 1744981) (lf 17114833147)) (node (node (lf 6641530511650192507012) (lf 131954281152576) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115557138589) (lf 5704884253) (lf 3350935)) (node (lf 53330676293649) (lf 125907840344261) (lf 61029808365607) (lf 3375425)) (node (lf 4094009381) (lf 7315497029) (lf 1080995317645164718) (lf 3457381))))) (node (node (node (node (node (lf 155655) (lf 3424615) (lf 155655) (lf 155655)) (lf 15906250925) (lf 13758931085) (lf 62129856946225)) (node (node (lf 918828892453707908) (lf 117657945423896) (lf 918828892453707908) (lf 918828892453707908)) (lf 99517816152213) (lf 118761551708356) (lf 2072701)) (node (node (lf 30238247673863) (lf 123158724870216) (lf 30238247673863) (lf 30238247673863)) (lf 139100905971885) (lf 12839492374438240485404) (lf 3547567)) (node (lf 106113677893777) (lf 125907840311429) (lf 13208364209916567142438) (lf 3522881))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 16040714439) (lf 1153054011731837136)) (node (node (lf 82814444134824463330082835) (lf 126454307012636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 855784546461073558) (lf 135804250415303) (lf 69827243532351)) (node (node (lf 18143619768341) (lf 131955757547606) (lf 18143619768341) (lf 18143619768341)) (lf 140200686117051) (lf 140202833862875) (lf 3522841)) (node (lf 12148056197) (lf 127007486189767) (lf 1941613) (lf 3490121))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (lf 106114751783057) (lf 62128917192721) (lf 2056419)) (node (node (lf 29139004497941) (lf 100067638165556) (lf 29139004497941) (lf 29139004497941)) (lf 12550824091) (lf 123709622493337) (lf 9445881518900173848766)) (node (node (lf 972861642219094152) (lf 139654083887216) (lf 972861642219094152) (lf 972861642219094152)) (lf 11806208975238779502624) (lf 1153045214564909216) (lf 3244331)) (node (lf 15503581351) (lf 44535120437257) (lf 139104127590605) (lf 3539285))) (node (node (node (lf 110510650499207) (lf 105562780467216) (lf 110510650499207) (lf 110510650499207)) (lf 12282405043) (lf 5839167571) (lf 17181884632)) (node (node (lf 117110136283283) (lf 125356540198966) (lf 117110136283283) (lf 117110136283283)) (lf 68723570810925) (lf 6510305309) (lf 141303419248833)) (node (lf 846764701413228684) (lf 46734412161093) (lf 13134568224772871192612) (lf 3408183)) (node (lf 385069) (lf 647245) (lf 13503521126143398363182) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 6376005711) (lf 62129722499121)) (node (node (lf 97316510998665) (lf 131951596797976) (lf 97316510998665) (lf 97316510998665)) (lf 99517749035156) (lf 118761551593620) (lf 1711436586065690684)) (node (node (lf 47832446984199) (lf 138551887888456) (lf 47832446984199) (lf 47832446984199)) (lf 9298023808194401632412) (lf 1826911) (lf 3227913)) (node (lf 123708011454609) (lf 1026937276964839556) (lf 127008828350631) (lf 3260741))) (node (node (node (lf 13221666949) (lf 3391859) (lf 13221666949) (lf 13221666949)) (lf 8781505959783715618958) (lf 1712209) (lf 1153054011597390000)) (node (node (lf 14161191059) (lf 1474612) (lf 14161191059) (lf 14161191059)) (lf 1107989974220062870) (lf 8191327264458147414166) (lf 1720444884831944766)) (node (node (lf 10330320810210796666888) (lf 126458870415456) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 140200551866551) (lf 1843297) (lf 3244321)) (node (lf 125906229502117) (lf 127008023109831) (lf 68727060930637) (lf 3244363))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (lf 106114751766673) (lf 132505178595529) (lf 1728691)) (node (node (lf 46732801155093) (lf 117659824472116) (lf 46732801155093) (lf 46732801155093)) (lf 35738222026781) (lf 15101272265) (lf 141304359002337)) (node (lf 1270064576834273307) (lf 141300197744817) (lf 6913040483) (lf 3178801)) (node (lf 127005875364007) (lf 12101532530700077023240) (lf 1135039063399170220) (lf 3473751))) (node (node (node (lf 84122371432581) (lf 123154966773776) (lf 84122371432581) (lf 84122371432581)) (lf 12282388627) (lf 5839151123) (lf 2097368)) (node (node (lf 99516071190661) (lf 139650191573046) (lf 99516071190661) (lf 99516071190661)) (lf 95509714830349899919622172) (lf 6510256205) (lf 3195139)) (node (lf 53328528777241) (lf 55530236715013) (lf 129757741858980) (lf 3522871)) (node (lf 1532077) (lf 1794253) (lf 132507192058063) (lf 3539297)))) (node (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (lf 4228259887) (lf 5302181903) (lf 13577312605488510795824)) (node (node (lf 6493974569610265067656) (lf 98966515908636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 34638307680295) (lf 1540282755446358086) (lf 141304224653501)) (node (node (lf 100615582834823) (lf 125358553464916) (lf 100615582834823) (lf 100615582834823)) (lf 35738356211759) (lf 69825498701911) (lf 3178773)) (node (lf 55528894341157) (lf 56630687899719) (lf 1071983720075411622) (lf 3227975))) (node (node (node (lf 2617319431) (lf 3539315) (lf 2617319431) (lf 2617319431)) (lf 35737416605713) (lf 53331750412305) (lf 811091)) (node (node (lf 1220629) (lf 1736788) (lf 1220629) (lf 1220629)) (lf 94905178124558541550665754) (lf 9076798001593970114710) (lf 141304358985951)) (node (node (lf 1261025489527668744) (lf 126459138850916) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1144019871287656622) (lf 141302345490649) (lf 3309861)) (node (lf 1368103) (lf 1035945575865442438) (lf 13429734148748914294828) (lf 3359055))) (node (node (node (lf 13745036271623) (lf 3473791) (lf 13745036271623) (lf 13745036271623)) (lf 8855301943827497320592) (lf 114912724066449) (lf 2023639)) (node (node (lf 83417800140907063963435012) (lf 131953475846196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 68723570860061) (lf 8265118743802991411352) (lf 17249067201)) (node (lf 2214830101) (lf 141300197630113) (lf 1876069) (lf 3309875)) (node (lf 11208532105) (lf 119310502125705) (lf 62129856897103) (lf 3195229))) (node (node (node (lf 13490004101) (lf 139647641436176) (lf 13490004101) (lf 13490004101)) (lf 33538661834789) (lf 14698602707) (lf 8389615675)) (node (node (lf 117108525670533) (lf 123158187999296) (lf 117108525670533) (lf 117108525670533)) (lf 139100906021045) (lf 6510190621) (lf 3293443)) (node (lf 35736342700049) (lf 11953940561512800755716) (lf 61029942616135) (lf 3211583)) (node (lf 3288703013) (lf 663629) (lf 140203773452495) (lf 3375461)))) (node (node (node (node (lf 4630814725) (lf 3375473) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 14027448519) (lf 141303419363505)) (node (node (lf 7674638256168252850312) (lf 116558702215196) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1396146124410372118) (lf 12617996332616565440534) (lf 139105000063164)) (node (node (lf 118209782145159) (lf 139652204838996) (lf 118209782145159) (lf 118209782145159)) (lf 69823216672815) (lf 12913153249393756520526) (lf 3408153)) (node (lf 1315106069726666756) (lf 56630687883271) (lf 57731273498697) (lf 3375433))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (lf 11216124826914795126800) (lf 62128917192781) (lf 2056439)) (node (node (lf 29139004465171) (lf 1884262) (lf 29139004465171) (lf 29139004465171)) (lf 16845873339) (lf 14564384969) (lf 9445881521099734106334)) (node (node (lf 119307817394325) (lf 131956831289446) (lf 119307817394325) (lf 119307817394325)) (lf 35738356162593) (lf 141302345441441) (lf 3309863)) (node (lf 1324087980348203014) (lf 40136939708425) (lf 132507057823949) (lf 3391829))) (node (node (node (lf 40133852274697) (lf 85771570872336) (lf 40133852274697) (lf 40133852274697)) (lf 3557187603) (lf 123709085524113) (lf 16577781975)) (node (node (lf 99516071190675) (lf 109963377180726) (lf 99516071190675) (lf 99516071190675)) (lf 35738221912093) (lf 16846151899) (lf 17249050817)) (node (lf 103914654638235) (lf 9445602264933595480224) (lf 59930162274341) (lf 3473717)) (node (lf 96768164659336) (lf 936859236700815496) (lf 62129856700463) (lf 3318163))) (node (node (node (lf 7379382255801213173892) (lf 100065759117336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1387141674136125460) (lf 5704818709) (lf 16980599003)) (node (node (lf 7822122132367603810436) (lf 138551351017536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 139101174472885) (lf 8389304349) (lf 3416479)) (node (lf 10625756950164750401552) (lf 125908377215173) (lf 61029808136231) (lf 3408193)) (node (lf 7315234853) (lf 893005) (lf 1144046262788145326) (lf 3506533))))) (node (node (node (node (node (lf 141838207991812) (lf 3457383) (lf 141838207991812) (lf 141838207991812)) (lf 12684992677) (lf 15906480269) (lf 62129856913489)) (node (node (lf 113261375774854) (lf 123155503644696) (lf 113261375774854) (lf 113261375774854)) (lf 103915996881045) (lf 118761551708308) (lf 8389615725)) (node (node (lf 47830433718279) (lf 125357748158536) (lf 47830433718279) (lf 47830433718279)) (lf 139100905971869) (lf 12839492374438240419868) (lf 3383707)) (node (lf 123705863938193) (lf 125908377182341) (lf 13208364209366475784230) (lf 3547567))) (node (node (node (lf 11074117765) (lf 3506545) (lf 11074117765) (lf 11074117765)) (lf 11745419407) (lf 13893165199) (lf 1153054011731837104)) (node (node (lf 10134659219) (lf 131951865233436) (lf 10134659219) (lf 10134659219)) (lf 1107989974220161190) (lf 119311441649815) (lf 69826438225983)) (node (node (lf 13745439023113) (lf 138552827412566) (lf 13745439023113) (lf 13745439023113)) (lf 106115691372719) (lf 140202699612375) (lf 3162395)) (node (lf 15369412773) (lf 113812943986823) (lf 68727060930661) (lf 3539273))) (node (node (node (lf 11208351879) (lf 3473789) (lf 11208351879) (lf 11208351879)) (lf 12953460909) (lf 101553310987325458780586000) (lf 2056371)) (node (node (lf 46731190542357) (lf 105565196386356) (lf 46731190542357) (lf 46731190542357)) (lf 16845856923) (lf 14564368585) (lf 9408965512754617893054)) (node (node (lf 972865490711134344) (lf 139654889193596) (lf 972865490711134344) (lf 972865490711134344)) (lf 1441187619047604256) (lf 9445746397715736690848) (lf 3260715)) (node (lf 12282290311) (lf 12101532530700077023300) (lf 139104127590573) (lf 3359063))) (node (node (node (lf 10268778631) (lf 109960827043856) (lf 10268778631) (lf 10268778631)) (lf 12550840499) (lf 6107603027) (lf 2097398)) (node (node (lf 86321931657349) (lf 126456051843126) (lf 86321931657349) (lf 86321931657349)) (lf 68723570810909) (lf 8389353557) (lf 9482770506746634698944)) (node (lf 1318945) (lf 55530505183301) (lf 13134568226422339960868) (lf 3424567)) (node (lf 483375) (lf 745549) (lf 13503584177088541343790) (lf 3473761)))) (node (node (node (node (lf 9798992004) (lf 3178861) (lf 9798992004) (lf 9798992004)) (lf 8707709976289488437388) (lf 7449747535) (lf 62129454063665)) (node (node (lf 114910844559501) (lf 138548666662936) (lf 114910844559501) (lf 114910844559501)) (lf 846776247694688404) (lf 1761367) (lf 141304224768237)) (node (node (lf 10256632912558071889926) (lf 139651399532616) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1564735) (lf 53332690034775) (lf 3326217)) (node (lf 1008911880453062808) (lf 1630279) (lf 131407143297191) (lf 3293509))) (node (node (node (lf 13221798021) (lf 3424627) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 53331750412361) (lf 1007715)) (node (node (lf 10403111059) (lf 1490998) (lf 10403111059) (lf 10403111059)) (lf 9076653868811560468630) (lf 9076798002144061571222) (lf 1720444884026638398)) (node (node (lf 1261025489527685140) (lf 131956428636256) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 140200551833775) (lf 6510338129) (lf 3326241)) (node (lf 125905692565637) (lf 127008023044231) (lf 68727060930605) (lf 3260747))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (lf 12953460881) (lf 114912858284177) (lf 1126035161941164210)) (node (node (lf 46731190509573) (lf 123157382692916) (lf 46731190509573) (lf 46731190509573)) (lf 68723839311931) (lf 123709622395033) (lf 141304359002305)) (node (lf 102814874558611) (lf 141300197744801) (lf 194620404039779) (lf 3211569)) (node (lf 127005875298439) (lf 12101532530700077006856) (lf 1135037413527748780) (lf 3490135))) (node (node (node (lf 9731907717) (lf 125353990062096) (lf 9731907717) (lf 9731907717)) (lf 12550824083) (lf 14430150867) (lf 2056315)) (node (node (lf 117108257235077) (lf 109964048269376) (lf 117108257235077) (lf 117108257235077)) (lf 106115557187765) (lf 8389402709) (lf 3227907)) (node (lf 35736342732817) (lf 55531042086981) (lf 125909249589412) (lf 3391803)) (node (lf 1532079) (lf 1794255) (lf 132507192058031) (lf 3228003)))) (node (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (lf 7449485359) (lf 7449862223) (lf 13577312605488242360368)) (node (node (lf 7674566190327676371080) (lf 100066027552796) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 34638307581975) (lf 1540282755446358038) (lf 140754468946156)) (node (node (lf 118207768879239) (lf 126458065109076) (lf 118207768879239) (lf 118207768879239)) (lf 69823350956087) (lf 69825498701903) (lf 3277077)) (node (lf 55528357404677) (lf 47833655336967) (lf 1108012517094375590) (lf 3260743))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (lf 62126769446957) (lf 53331750395977) (lf 811059)) (node (node (lf 15944596496403) (lf 1753174) (lf 15944596496403) (lf 15944596496403)) (lf 12819341499) (lf 119311441764553) (lf 141304358953199)) (node (node (lf 119307280507029) (lf 131956697071716) (lf 119307280507029) (lf 119307280507029)) (lf 1581121) (lf 123710025179297) (lf 3326245)) (node (lf 30239724199943) (lf 1646665) (lf 13429788193594314162220) (lf 3178833))) (node (node (node (lf 40133852209159) (lf 3506559) (lf 40133852209159) (lf 40133852209159)) (lf 1466419) (lf 123709085556881) (lf 2023607)) (node (node (lf 83418980732527781374738436) (lf 138550545711156) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35738221977645) (lf 778331) (lf 141304358772929)) (node (lf 4093911069) (lf 869299194305052832) (lf 59930162520101) (lf 3375413)) (node (lf 11879620745) (lf 119310502109321) (lf 62129856897071) (lf 3277149))) (node (node (node (lf 10268844169) (lf 85772107743256) (lf 10268844169) (lf 10268844169)) (lf 29140480991253) (lf 14430134419) (lf 8523833435)) (node (node (lf 117110136348821) (lf 125357211287616) (lf 117110136348821) (lf 117110136348821)) (lf 139100906021021) (lf 8389402653) (lf 3318163)) (node (lf 53328528744465) (lf 11953940565911115702276) (lf 61029942616103) (lf 3277119)) (node (lf 4094042157) (lf 7315529805) (lf 140203773452463) (lf 3391845)))) (node (node (node (node (lf 9463472261) (lf 3408241) (lf 9463472261) (lf 9463472261)) (lf 11879702695) (lf 14966989007) (lf 141303419347121)) (node (node (lf 1204243) (lf 117658213859356) (lf 1204243) (lf 1204243)) (lf 1396149973036613654) (lf 119311441748167) (lf 140754468831420)) (node (node (lf 819738705199775878) (lf 123159664394326) (lf 819738705199775878) (lf 819738705199775878)) (lf 11732696719620923932718) (lf 12913288357932669026382) (lf 3424537)) (node (lf 12148121765) (lf 12027664488512367419398) (lf 62129454243913) (lf 3408201))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (lf 12953460911) (lf 62128917192777) (lf 2023651)) (node (node (lf 46731190509587) (lf 1966192) (lf 46731190509587) (lf 46731190509587)) (lf 12819325107) (lf 14564384921) (lf 9445881521099734106302)) (node (node (lf 119307280490633) (lf 138553901154406) (lf 119307280490633) (lf 119307280490633)) (lf 35738221944865) (lf 141302345375905) (lf 3326247)) (node (lf 1324114368627269638) (lf 57729796874311) (lf 132507057823917) (lf 3424597))) (node (node (node (lf 9739988966106397196292) (lf 1179664) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3959873587) (lf 132505178546321) (lf 16577781943)) (node (node (lf 117108257235091) (lf 116560447045686) (lf 117108257235091) (lf 117108257235091)) (lf 68723839311917) (lf 1126021967331868826) (lf 17248952545)) (node (lf 6936696433977169445004) (lf 1153027620231053472) (lf 13134568226422340206660) (lf 3506485)) (node (lf 11141415048) (lf 972888033719779464) (lf 69826438291535) (lf 3342687))) (node (node (node (lf 86321394720901) (lf 105563317338136) (lf 86321394720901) (lf 86321394720901)) (lf 1387137825643986964) (lf 1531270608053633044) (lf 16980598971)) (node (node (lf 1237015) (lf 139650862661696) (lf 1237015) (lf 1237015)) (lf 106115557073053) (lf 8389238813) (lf 3449251)) (node (lf 88521223381137) (lf 117111478853765) (lf 13208364209916567371846) (lf 3440961)) (node (lf 7315365933) (lf 14027432133) (lf 1144045712428351662) (lf 3539301))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12524a4c3950929 0xab24a5c3990a26 0x1f92152c2a50c86 0xa42156c71f1072) (w 0x6ae07981ab0606 0xa424a6c2650551 0x1ab24a7c0f3034a 0x119424b49518ce2)) (q (w 0xc9419581f092a7 0xcae31886ac864b 0x207c4aac8430fed 0x1c1c3e3849a92af) (w 0x256e09989598e36 0x9f2041c4050105 0x257e12c895d819a 0x1f1a4b0c2fb0515))) (q (q (w 0x25963ce8963909e 0x1c6c4b3c84f0ec5 0x964097829b12d3 0x21024b6c0cd12d7) (w 0x1cc40ce496f9086 0x25c600386e90dd6 0x25ce321864b0b25 0x1aaa4bac109025d)) (q (w 0x2a40a849778ba6 0x258c38d40a982b6 0xa6a4bcc49702b7 0x1dac4bdc6ad0c66) (w 0x1f3c37f870310a6 0x18e424b497d8f96 0x2606071800e92ff 0x260e2428487005a)))) (q (q (q (w 0x1a5a4c2c2590535 0x3b400749878cf6 0x213c426498981ba 0x12ca4c6c83f1317) (w 0x1222256c4ad0c82 0x207a259c0f906fe 0x31413e498f92de 0x264e31c82d91323)) (q (w 0x23d24cac6c9130d 0x23f24cbc6dd0db6 0x265e4cb89310dc6 0x15fa4ccc63d0d2d) (w 0x131c465499b8a9a 0x131c478499d9192 0x134c480499f91de 0x131c44149a18996))) (q (q (w 0x24124d0c9a11102 0x221a4d1c4d309a2 0x26964d18881099a 0x1b3e33d86cf0d35) (w 0x19b24d3c0f1090d 0x26a646788d70db6 0x26ae3e3884f0f75 0x20ae383882b0c75)) (q (w 0x23f24d6c8430ef9 0x23fa4d7c6d50d92 0x26be4d789470dba 0x22e24d8c83d0f55) (w 0x19ec34d49b38316 0x26de17e86ce936b 0x21344dcc84f0fc1 0x26ac23f49bb8a66))))) (q (q (q (q (w 0x26f636486649357 0x14ca3adc8390eb5 0x1fa429949bf8fc2 0x1f324e0c7830e06) (w 0x1d5a4e1c807104a 0x18d42b149c592ce 0x272642187bc938f 0xa624dcc9b90f8d)) (q (w 0x1f1c24a49cb8ec6 0x213435749cd8e0e 0x1fac3f449cf8e0e 0x1d624e8c7830fd3) (w 0x19c435449d3935a 0x1efe41c87be93ab 0x1f0c381875f04fd 0x276631886a893af))) (q (q (w 0x1c1c4e549db892a 0x27761bc84849397 0x277e48784cf1265 0xd224f0c6710d55) (w 0xc5c35649e39382 0x1dea4f3c67113cb 0x20f439449e9909e 0x27ae3bd83468e53)) (q (w 0x20fa4f6c84d0e0e 0x259c3bd49ef909e 0x27ce0cf81f093e3 0x27d644a80f11139) (w 0x23224fbc24703e1 0xde424649f989a6 0x27f6128836093f7 0x24a24ffc25904fd)))) (q (q (q (w 0x2072500c6510caa 0x28164008a03909e 0x281e46280f111bd 0x1a7a504c6570cd5) (w 0x27c41a34a0b8b76 0x283e0d38288941b 0xfa43a487dd0f61 0x19543344a1183d2)) (q (w 0x28560e382aa9427 0xa2a50bc6570cd1 0x286e0728a1984d2 0x276a50ec0e5001d) (w 0x1a6a20ac4150832 0xb2434d441985fa 0x7a437d874a93b7 0x287e32d82a88e97))) (q (q (w 0x1a6a510c32b0929 0x19fc0f84a23860e 0x3a407588ca944b 0x174c35749f593ea) (w 0x28a6132828a944f 0x28ae1ef83ff07c1 0x1d62516c20103e1 0x170434f4a2f9086)) (q (w 0x28ce3f5875e9463 0x275c23f4a358f86 0x1f0251bc25913af 0x11fc51cc7fb104a) (w 0x197c2cc4a3b8ac6 0xc1c1454a3d8392 0xcb619681f0947f 0x1aba4f4c9e91099)))))) (q (q (q (q (q (w 0x1fac3e149ed93da 0x290e36486669483 0x13bc4474a458ca2 0x292612881e2948f) (w 0x292e0c1818111e9 0x2002526c1831171 0x19dc3564a4f909e 0x294e33e84de94a3)) (q (w 0x11fa52ac65b0555 0x1d240f44a578c72 0x1bde0f986f70e93 0x213252cc6510cd1) (w 0x296e3558a039406 0x1aba52ec1cb03c1 0x67c0f14a5f8ba2 0x18f434d4a61848e))) (q (q (w 0x2996195849694c7 0x522533c6fd0ec9 0x28fa534c18101d2 0x44c0074a6b84ca) (w 0x9440f04a6d822a 0x29c653688ec94df 0xa72539c9f10685 0x211253ac7070ec6)) (q (w 0x20e4422475b8eb6 0x287607c8a1c94ef 0x3c1bc80f50919 0x260c238847307e2) (w 0x29ee0e488e094f3 0x20fa53ec98d0d19 0xc5c14c4a7f92ce 0x2a0e3bd83429503)))) (q (q (q (w 0x2a1607380db001d 0x2a1e18b8a730531 0x522420c9ad1081 0x100c2e649ad81ce) (w 0x2a2e1be856e9513 0x212a341c6830c9d 0x131c3354a8d8e0a 0xfa44d88814951f)) (q (w 0x2a4e18c8a918bca 0x13c1d8846f1305 0x214c3e78a20952b 0x1d9c3b586ff0e06) (w 0x288618b85150532 0x214c3e5c8390f95 0x279454cc495152f 0x145451086330c72))) (q (q (w 0x2a6e329866a9443 0x1f9454ec8390f41 0x2a8629983cd153f 0x2a363b68a8d0d19) (w 0x1d9a551c67b0d79 0xa643b3c8531072 0x20dc3774aa58d5a 0x15bc10585cc954f)) (q (w 0x82c0f14aa98ad6 0x2ab62e68aab840a 0x15bc34a84830521 0x7c2557c1a70ada) (w 0x2ace17a8ab1860a 0xfa40038aa70f59 0x2ad641f868c954f 0x9ea55bc9f30519))))) (q (q (q (q (w 0x20dc3d64ab984b2 0x2af631785609577 0x125255fc2650519 0x210c3cf4ac18a2a) (w 0x99c0f84ac38f7a 0x2b1e18b8346958b 0x193a564c5c50ad9 0x2b361378acb8cfe)) (q (w 0xe140d1800f03e2 0x2b3e2e2856b0ada 0xa62568c6370531 0xc240f84ad384b2) (w 0x259c3ce4ad585ee 0x1be637d86f895af 0x15bc102861f1511 0x1bee0d3856d03c6))) (q (q (w 0x3a544c6350abd 0x15aa56cc0f301c2 0x1fac3e74adb86c6 0x125456fc76b15bb) (w 0x28660708a1895c3 0x2b964a78ae3801e 0x29aa573c26b03e1 0xc5c5694ae981e6)) (q (w 0x2bb633e864e95d7 0x14ca577c6530ccd 0x27441a14af1887e 0x2bce3b5829e93a3) (w 0x2bd647b836911dd 0x2bde47285a711d1 0xd0a57cc4650929 0x2bf613e8afb93a6)))) (q (q (q (w 0x7c257fc4b90cc9 0x21043464b018d02 0x2c1616d83491607 0x126c583cadf0539) (w 0x1454584c10904b2 0x2c362d7868c9617 0x1e92587c22f0691 0x18143464b118fd6)) (q (w 0x236c58488c69627 0x1c963828724962b 0x225258bc4450a65 0x1efc4224b19818e) (w 0x2c763a281e89637 0x2c7e00386ef0de2 0x1bc4590c6ef000d 0x2c96164895e9647))) (q (q (w 0x2c9e112821f06b1 0x173a594c42d0c49 0x2cae313862b0802 0x2cb648385a71215) (w 0x1a0a597c515116d 0xda4468468388ea 0x1d2c40d4b319192 0x2cd62d286289667)) (q (w 0x2cde472836911b9 0x7244624b398392 0x2cf606688c49677 0x1db259fc2650511) (w 0x9a4007476d8e0a 0x2d0e0e281f09683 0x27fa5a2c30305e6 0x1c143b049ff819a))))))) (q (q (q (q (q (q (w 0x2d262018388968f 0xd8c2b74b4b804a 0x2d3e21f83c6969b 0x23b25a8c1c911b9) (w 0x18bc2af4b538392 0x2d5e37088b096ab 0x2b925acc7ad07d1 0xbbc0f84b5b85f6)) (q (w 0xc0c17981f096bb 0xa2c0d28b4096bf 0x2d7c44c4b618522 0x191c15e8ab696c7) (w 0x208e4128822956f 0x5e44584b658fce 0xda42d083c696cf 0x24e4364893a96d3))) (q (q (w 0x1b24368894296d7 0x251c36c894496db 0x272c3ce4b6f96da 0x2dc602981349397) (w 0x23045b9c6c91185 0x945564b7595de 0x7c423b8acc955b 0x2b360d481a3001e)) (q (w 0x2dde3ac88430e39 0x9fa5bcc9550f3d 0x1d643de8b7b94ae 0x226a5bec6fd0eb3) (w 0x31c4534b7f818e 0x186438288289703 0xac14547058f0a 0x3345be879e9707)))) (q (q (q (w 0x81c1454b7d96d2 0x9a456581f0970b 0x299c3ac4acb833e 0x23543acc0cd15a6) (w 0xc5c49b83691596 0x242c47d88e9159a 0x7140e48191036a 0x11fc5408b3c94cf)) (q (w 0x1fdc2b186350c6e 0x1c1c37e87630f7a 0x16845b4879d0f3e 0x234418b87588dfb) (w 0x2a0237ec6fd11ca 0x1d6612c89ff138a 0x6d437e8b311672 0x2bd45be88f68dfb))) (q (q (w 0x1bf621f86fd118e 0x23bc46e87591191 0x2b2c37ec1b50dfa 0xe3c0078a67159a) (w 0xea42c6804f0ca6 0x1fde0e281c90322 0x23ec474875911a9 0x1fdc0d281a90dfa)) (q (w 0x1b64335849f0392 0xe3c0c88aef0dba 0x2dd41d481b50ca6 0x9fa37ec87909de) (w 0x1b643334759819a 0x14c11781e28fef 0x1c6c3bd8135068e 0x96454087630e0e))))) (q (q (q (q (w 0x299e0bc80cd062e 0x22c453387f711d1 0x2dd40e486fd036a 0x299e329887909de) (w 0x194c53387f711a9 0x2b2e36e866694cf 0xd0c12b82c90511 0x1bfc3b1877f1502)) (q (w 0xc5c38d871f0e0e 0x2d8418388a6959b 0x193a598c0b5018e 0x9240f8867f04ce) (w 0x14c02e81e310e6 0x5e45668b31026a 0x242c47d88e9093e 0x299c33386d90cd6))) (q (q (w 0xea42c6804f036a 0x1bf443c84ef16ea 0x194c56581c50392 0xa24348864e94cf) (w 0x2cc62788896959b 0xc5c506ca0d1501 0x2ac44a78b311673 0x9244324b3d836a)) (q (w 0x2cf4477805d03e2 0x2df602981e3045e 0x2da41e48b4d11ed 0x78a5a6c8ef087e) (w 0x2cf45b0822f0042 0x1c043d18b4d1562 0xe3c5be81350e42 0x2d45b04b3d809e)))) (q (q (q (w 0x2ac60278ab1167a 0x5b444c81ab03e1 0x99c0078ab102f2 0x13c566825704d2) (w 0x2ac641287a28357 0x15bc4514acd8e42 0x2da41e484f106c6 0x1c8438087a3087e)) (q (w 0x237457588c88e03 0x1c6c38387630e02 0x1e8e0668b188e03 0x1c063d187010269) (w 0x272a059c0b304e1 0x10fc5b48259062e 0x219c437886110c6 0x2b54040820e90c3))) (q (q (w 0x9240f180530e02 0xc5c1178a0c8103 0xae434e420f83c6 0x2040f8867f0c9e) (w 0x2ce44574081871e 0x10040378099045e 0x9bc2e5800f080e 0x18040e481b503da)) (q (w 0x137c1f8406f84ae 0x1bc0f880b30b92 0x6d4040868f0c9e 0x71404381c90b1a) (w 0xb140f8406f809e 0x1a3c2e384df0c9e 0x206567856d07e2 0x6d4040806f10c1)))))) (q (q (q (q (q (w 0x6ac0278b671162 0xe3c2c681c9038a 0x1bfc3d08b6880df 0x9643bf88c911a2) (w 0x21e18b8b39068e 0x3345b48acd0269 0x237446288e500ba 0x8e42228081010e)) (q (w 0x6ac5b388b100de 0xe3c33584a1093e 0xea42c6804f036a 0x2b2c0e281c9075a) (w 0x2b0c23f406f8ca6 0x21e31989e48103 0x1c1c3b1884d1502 0x6ae0bc85330fc2))) (q (q (w 0x172621f844510cd 0x2dd453386fd00dd 0x194c333887909de 0x1a3e3bf834680df) (w 0x11fa37ec5c70ad9 0x25a409a46ff86c6 0x2262380c0cd15a6 0x1ab2426c17902da)) (q (w 0x272438e48618c66 0x1bac374800690df 0x28360e488ea9397 0x1be277806f1181) (w 0x5b447e8b5b1151 0x2d144544a6782f2 0x4bc05a80c70516 0x1dac14e825714ce)))) (q (q (q (w 0x1f3c38387030e36 0x23ac08484990f8e 0x119402781b5071e 0x299e058864e8e07) (w 0x249c43c81c90e05 0x258c3ab470380de 0x25d40ad84989587 0x28340adc4650212)) (q (w 0x2c245064acf82f2 0x199c0da89af0a2a 0x235c0668acf0ca6 0x249c43c838f0e06) (w 0x2c1c24c470380de 0x2b3e0848259141b 0x1c0a58cc0ff0935 0xc1c572470389de))) (q (q (w 0x2c542788899167b 0x145443c804f036a 0x1bc4798685135e 0x7241c787030dba) (w 0x56c3648b52962b 0x2d161c780cd02f2 0x1eb4030843507d1 0x1bbc37586f10e12)) (q (w 0x5c1e280070dd2 0x11fc2998103020e 0x1eec3f0812f026a 0x2b043e387070e36) (w 0xe3c2328b450a2a 0x138427680cd02f2 0x1bc400a8b208dd3 0x7a43ab874513fe))))) (q (q (q (q (w 0xb2c16b82330e0e 0x2ce43b18101020a 0x2a04380896d150e 0x1c7a375c31704b2) (w 0x1bc63bf86ef9072 0x1c7e1a38701825e 0x24a449286eb14f5 0x1b6436481b50dd2)) (q (w 0x288459d46e982f2 0xe3c46686eb91b2 0x28844554745836a 0xe3c0e48b3d112e) (w 0x1ba43a2804f036a 0x1bc38186c9162a 0x227a53dc4f110f2 0x1d1453d84f1167a))) (q (q (w 0x13c3648b150dd2 0x1be43c806f0e06 0x23a2374c67b0d7d 0x119456047038212) (w 0x194c03786668e8b 0x29ee26383b080df 0x8742f283131665 0x4d258ac6a90d5a)) (q (w 0x1bc45a4b2180b6 0x2cee05a84869667 0x29c007802d0909 0x12e423784af090e) (w 0x1434597804f0ca6 0x2d163058532965f 0x6ac481843f1249 0x6ae1c788af1442)))) (q (q (q (w 0x236c4638b0b11e5 0x2a6c25c84c70356 0x6d41c78b2f0392 0x2bbc36c86dd10f2) (w 0x6ae5778b731666 0x2cbe0e28ab316c1 0x2ccc0d5804f143a 0x122c012800e8357)) (q (w 0xa340f1864d04d2 0x28745b0819f0406 0x2d4e239800e969b 0x2874146864f034a) (w 0x2d8455b8b4d158a 0x28742c68653038a 0x18e414e4b4d809e 0xe1c2b74b5b8932))) (q (q (w 0x2dd631c849896c3 0x1d8e3b187c716b5 0x2d6e1a486f10265 0x1bc5a684f71235) (w 0x2d7c5724b7d8356 0x2df444e8ae5838a 0x1be0378b4d009e 0x4d25a6c4f71139)) (q (w 0x29cc5694b7d8192 0x260e4c18898970f 0x194c5c4c4b90cd5 0x22da5c6cb331717) (w 0x6d443c8b8d1616 0x131c53c4b0b871e 0x22ba53cc04f0762 0x20ec3934b0b9616)))))))) (q (q (q (q (q (q (q (w 0xea425c8a948e4f 0x2e241d84a7994f2 0x2a563298a8f009e 0x2c025c3c2db170d) (w 0xfa40e287b10dee 0xc4436384f309c6 0x194c5c3830f062a 0x21e40bc858f036a)) (q (w 0x2cd237bc4230812 0x20fc1a4868d045e 0x18c43b187070ef6 0x24a43738acf0212) (w 0x2a5420e83ad0dee 0x163c0da852d071e 0x22bc5858b330356 0x1bde16d887902f2))) (q (q (w 0x4bc3918a3304f9 0x6ac37b88c09467 0x15c2798aa68def 0x2a5609781330192) (w 0x29e41d288ef0a62 0x13dc38388990e36 0x143c23685130ec6 0xe3c5678b090212)) (q (w 0x23f45998879036a 0x13dc4c14b358356 0x2cd447984b908de 0x6ac02786f711fa) (w 0x2a520d5c8af1666 0x11b43b187070e36 0x24a44878acf0212 0x29e420483ad074a)))) (q (q (q (w 0xe3c27b84e31156 0x1bde5998879036a 0xeb449485311611 0x1bdc0b688ab14f2) (w 0x6ac19b86d5135e 0x6d41c78b0b115e 0x14ca0d5cb3310f2 0x1c1e24d86f79372)) (q (w 0x12323b1cacd0265 0x9b43274983870e 0x6ac45649b988e6 0x194c333806f0392) (w 0x199457f8a7a80df 0x29e6319827c8357 0x194c53dc4cb0cd5 0x231a567c06f152b))) (q (q (w 0x233436e86c90dd6 0x12fc1c781b511ae 0x1bae03786530cd6 0x1bc0278989165d) (w 0x2cbe27888a89617 0x2c2c48d804f15ca 0x194c3338acf0dd6 0x2b3e21f87068dd7)) (q (w 0x2b963f587fd0acd 0x193a585c06d012d 0x12fc3354b3388f2 0x1bc5c3c653166b) (w 0x6d451088ae971b 0x2e340e488b7071e 0x2e3e36c862a9443 0x7c4162814f1665))))) (q (q (q (q (w 0x18ec337869d0b8e 0x1eb441b87ef0a9e 0x2b54542816307d2 0x226427084ed02ce) (w 0x2da4278853311ee 0x1fac3ce87e11066 0x1d143e387cf109e 0x71421f825908ca)) (q (w 0x236c47d88f10a2a 0x1b6436e88f311de 0x15cc5108a7b0cce 0x1bc2c6838f0ca6) (w 0x10241f781c90dd6 0x53e0278b8d0762 0x194c0a78b730ccd 0x58e269866a829f))) (q (q (w 0x23040378653029e 0x1636269866c829f 0x53a375cafb04f5 0x29ec45a414f89de) (w 0x53c03786530f5b 0xb1c162864e80df 0x16bc172868c829f 0xfa44d887d8858f)) (q (w 0x252290c5210f9f 0x1c40074095844e 0x26c603d8148844f 0x2b7c24c4a2189a6) (w 0x2bee2d388ba950b 0x2d72599c5151185 0x81c1864b5d85f2 0x2e460588478971b)))) (q (q (q (w 0x2e4e3548a030c25 0x9f25cac4d10cd9 0x27c414f4b97938a 0x100c2b649f1868e) (w 0x2e6e268866a9733 0xd225cec3630919 0x1b4c45c4b9f8e02 0x2e860378aef1186)) (q (w 0x15825d1c84f0fe9 0x1fe413f8ba58c6e 0x21143c388390ec2 0xe9426a47619096) (w 0x296c3094ba7875a 0x15fc31786b094b7 0x2eae31a857e9753 0x31c44b4bad8932))) (q (q (w 0x284e25d8a12975f 0x185a5d8c5d30d51 0x20e44294bb39406 0x2ede2618668976b) (w 0x194c5dcc6df0ccd 0x7ac0f683329777 0x194c2a8859683db 0x2c0048120977b)) (q (w 0x2efe2fb81f08017 0x1fe2509c6e31425 0x29de2b3868d14ee 0x2e0e1328b83167d) (w 0x271e1b489c708fd 0x202208dc11b001d 0xbfc0f84bc18fd6 0x27bc4004bc385e2)))))) (q (q (q (q (q (w 0x15342d385810d1a 0x27be266866a9003 0x2f162c289c30931 0xd823d2cbc10f49) (w 0x210c4014bc18312 0x13402782aa978f 0x2f2e0c882909793 0xf2a5e6c4250bf9)) (q (w 0x17845084bcf96f2 0x18d42c14bd18bbe 0x2f564b283ca97a7 0x20825ebc5510b25) (w 0x201430988219072 0x1040a34bd98b02 0x19c42e9880097b7 0x174c2d38bd89003))) (q (q (w 0x8c1464bd98a9a 0x184a5eec0ed0292 0xc9c5e14bdf92ae 0x15fa5f0c35f06c2) (w 0x20e43fc4be38c5e 0x2f963f587fc8ff3 0x1a625f3ca390abd 0x2ed44024be98b4a)) (q (w 0x201e4128806976b 0x26b23decbc70f79 0x169c3464bc780e6 0x2fb6187895097d7) (w 0x29de1b485a714ed 0x1f0e2d38ae50f85 0x19b23fdc8250ff5 0xadc5c648258dbe)))) (q (q (q (w 0xa42572c28d0516 0x20843d04b8d81d2 0x2086323828a8f43 0x2fbe23f80b50d36) (w 0x6443238be90acd 0x165a5f4c2910516 0x12625f8c1b5071e 0xd8c2b14bf397a6)) (q (w 0x2f2e05a8bca97eb 0x245a5fbc5bb0d31 0x248a5fcc9190ba6 0x242a5fdc91708ca) (w 0x1f1a5fec925072a 0x12642b187c79746 0x2e8e2a6839506d2 0x165a516c2211459))) (q (q (w 0x191435f4bff8086 0x300e32582889803 0x1afa602c64b0519 0x1be40034c078446) (w 0xb24187835a8df3 0x302e0e782aa9813 0x1612606c4fd1155 0xadc1994c0f872a)) (q (w 0xcb6197832c8667 0xa32608c1ef0619 0x8a41534c138362 0x253411282aa982b) (w 0x27a43574c1784ca 0x185c3d083cc9833 0x160260dc4430ba6 0x197c4a64c1d8a9a))))) (q (q (q (q (w 0x253460b8332983f 0x2e165c2828c8667 0x1e12610c0810795 0x110c30c47858f0e) (w 0x308e196894c8f0f 0x30961ca854d0b05 0xcce13283330515 0x2f12611c65b1845)) (q (w 0x285a613c5d3072a 0x2f943914a178dc6 0x30a6056864e97cb 0xa9a615c5a7117d) (w 0x2ed43574c2d8096 0x1f0e3e1847e985f 0x29da402c8391009 0x29f44a84c318ce2))) (q (q (w 0x30ce266866c94fb 0x30d647582e1112d 0x30de49f82e11149 0x2aee1f48abb0f15) (w 0x18f43624c3986ea 0xda449c46c38d86 0xa404146c5921a 0x20e32b894c8053)) (q (w 0x2ca4a6c65515fd 0x195c33340b3858a 0x2bfe32a8b88858b 0x25825c4c6df1865) (w 0x190c145496181d2 0x30f60358a5c9877 0x309261fc65313dd 0x268c4d44c258b3a)))) (q (q (q (w 0x26a62cd8bd89347 0x30c2400c59b1001 0x146c20a4bd98b42 0x29de2d08a76882b) (w 0x306a613c59f184d 0x1bd40034c1b8b3e 0x1bb637680068deb 0x292003c6f3000d)) (q (w 0x1c4c05246f38e22 0x1c463a081e8814b 0x7a2389c74303d1 0x1d5413141e98e8e) (w 0xad63b782b484c7 0xfa23a0c7a907d1 0x1ebc1f447438f56 0x1d563d883e88e8f))) (q (q (w 0x106a1f4c7b307d1 0x1fbc2a7441b8f6a 0x1ea63f9854e8edf 0x18ea2a7c7f10a9d) (w 0x20bc31d47ab905a 0x1ec641a863a8f5f 0x18ea3d9c8330c75 0x213c379463b9062)) (q (w 0x106e427841a8de7 0xad2052c8430149 0x210c3d542b59086 0x1ebe41c87ae8f57) (w 0x1c42391c7eb0e45 0x20ec3a047119076 0x1ed641e87d48e83 0x1c4a376c83d0dd9))))))) (q (q (q (q (q (q (w 0x20f43a14713907a 0x1c3641b870c8e87 0x1cea399c8370e65 0x20dc3c5473b906e) (w 0x1e5641b87948f17 0x1dba3eac8371019 0x205c3c6476f906e 0x1e5e40b87968f1b)) (q (w 0x7a2003c817000d 0x205c3a341e9902e 0x1e3e3ee878e8e8f 0x1bd23ccc7dd0f31) (w 0x1f743aa46f58fba 0x1cde3bc87368eab 0x1cfa395c7790e55 0x1de4387473f8ef2))) (q (q (w 0x1cbe3bc872e8e1f 0x2e8a3a9c7790ea5 0xdfc00747798b3a 0x2c7a3f5c4730fbb) (w 0x165a3f7c25d04b6 0x1fce0e487f18cbe 0x2164406c76d0535 0x20b657282a6902f)) (q (w 0x172c417c20d0d35 0x20ce11082549063 0x1a045c2830d0515 0x9a414646818c8e) (w 0xcb450f4835834e 0x8e42d38786906f 0x11b41cb8b228f0f 0x234a41cc4970936)))) (q (q (q (w 0x243a41dc8d50ba6 0xa3241ec93b06d2 0x213e1328843834a 0x1a5a50fc1c7001d) (w 0x25f44a948319062 0x30c601582889747 0x2a9a620c78906e5 0xa6a621c46908ce)) (q (w 0x10fc1e74c45974a 0x272452b827c988f 0x8145124a57945e 0x1b02512c69f0d36) (w 0x9140f84c498cf6 0x4045914245849a 0x312e1878356849b 0xfa2528c51114a1))) (q (q (w 0x52a21ec433087a 0x143435e40a38146 0x97c58f4c4d8ba2 0x185c3538532963f) (w 0x1c62353c7ed1052 0x20442dc4c4f800e 0x98414d4c518eaa 0x230a62ac10118a7)) (q (w 0xa6a194c8af0652 0x7a43b94c578c72 0x316607b84868ee7 0x1bd262dc7a1079d) (w 0x21543544c5d816e 0x15342e9857e98bf 0x936082824c98c3 0x25ea631c98b0e35))))) (q (q (q (q (w 0x1fb43f0876d1316 0x31963388bea92f7 0xbaa633c91b122a 0x1dda175c7110ee2) (w 0xc7e158831f03d2 0x1aaa3b8c11d0235 0x16da3bbc215042e 0x7e4634c741101e)) (q (w 0x11243a087b698d7 0x31b61148ab28f6f 0x31be10a8213053d 0x3072638c03b0b05) (w 0x15fa639c2170426 0x31de2088c75882e 0x31e617e82fb1151 0x31c263dc2fd1451))) (q (q (w 0xfcc1b94c718072 0x31fe2a6855e98fb 0x1422640c42f16b1 0x2c8c3eb80bb016e) (w 0x31aa641cb590e8e 0x18dc2af4c6b87fa 0x321e1fe855e990b 0x1a5a644c54d18e1)) (q (w 0x103c3544c8b8b4a 0x1a32646c5170a66 0xd0a647c5b303ee 0x155c4154c918626) (w 0x2d543464c938d0e 0x3256017800e96ab 0x1aaa64bc0f9001d 0x20442da4c998cf2)))) (q (q (q (w 0x10b41f045b58eaa 0x32461678c909937 0x32762f781cd0b25 0x2a7e2998a9f079d) (w 0xd0a64fc6450d8d 0x4d2650c6ef0efe 0x19fc34e46f18de2 0x262c043829a9947)) (q (w 0x2ac41e7408792ce 0xdb41e54ca58e42 0xbec07b8a28994f 0x32ae4c586ac9953) (w 0x7c2656c5d10d51 0x19fc2cb85910452 0x1a7c34d85c30c8a 0x32c61878358995f))) (q (q (w 0x1a62659c0e5090d 0x17bc2cc4cb58cfe 0x32e63b6880a996f 0x2c0c1a14cbb8532) (w 0x145c28887549607 0x4cc4b4829e997b 0x145c2888b5892d3 0x11bc25c8486997f)) (q (w 0x330e42c86ae9983 0x331636c83071461 0xd82663c5a70c31 0xab42994cc9830a) (w 0x19242cb4ccb826a 0x13bc4754ccd896a 0x334617d8290999f 0xa6a669c9550abd)))))) (q (q (q (q (q (w 0xf7a66ac77b12ce 0x21a515ca2b071a 0x1bbc3474087862e 0x19422f83e08d1f) (w 0xf8401283da80cb 0xc5c04389ea99af 0x3366072848893d7 0x1aaa618cc310515)) (q (w 0x8ac2fd4cdb9316 0x13c4511889699bb 0x33862e988bc99bf 0x338e07b8b5f0515) (w 0x339632886d10cc9 0x3dc673c641090d 0x10842fe4ce9951e 0x33b63cd83a299d7))) (q (q (w 0x10bc1e384110a65 0x33c602b813299df 0x31d2639cc73068d 0x16c42af4cf38726) (w 0x15c1d14cf586ce 0x14ca1d1c3cf078e 0xf41cf4c7798ee 0xc540dc8298873f)) (q (w 0x9340dd829c99ef 0x33e63a48b1d0dea 0x33ee207840b0afd 0xe3c1e34c7798ee) (w 0x33fe11a834899fb 0x164a680c1c1054d 0x194435085911742 0x341616d868c9a07)))) (q (q (q (w 0x13421184a90761 0x195425f86688953 0x1c38c810e9a0f 0x43e370866c800f) (w 0x14ca38cc4c70cd9 0x342e0bb8d098882 0x26c04e801f0109 0x21607f82a4803f)) (q (w 0x2142686c0e90515 0x19c45c94d0f8f56 0x1b6c3344b938ba6 0x21444b78bea9a23) (w 0xcc40f783349a27 0xcd63698a588663 0x296e2d3867114b5 0x345603980ed0291))) (q (q (w 0x345e26886571a21 0x1aba68cc5bb0d2d 0x197c6054d1b90ae 0x110c62d87869817) (w 0x2b7442b86aa8f0f 0x306e1ca8c1a98b7 0x2ffa68ec5a50ae1 0x134419a4bff8082)) (q (w 0x296636a8a589a3f 0x34863f08963092d 0x14ca691c631092d 0x16942af4d219a42) (w 0x349e36e86689a4b 0x3a694c96312a5 0x108c1d9406980d2 0x11dc2588d2b895e))))) (q (q (q (q (w 0xe4c2bf4d2d8caa 0xc941ad4d2f8baa 0x50c01f81489a63 0x34d61c785909a67) (w 0xdd269bcc050add 0x28423c4c9cb0f12 0x1ab420985db0cf2 0x258c4c584950d5e)) (q (w 0x2f4e5e989489a73 0x34ee2df81ad0ad9 0x1be2c8806f0b25 0x346e2e98add1a35) (w 0x1b443334d3d9292 0x35062a8856a9a7f 0x12c260ac22b1829 0x30b40414d4388de))) (q (q (w 0x1b3a616c2650cae 0x154403746cf8602 0x17643544d458ca6 0x35260fe8c689a8f) (w 0x352e08181070df1 0x17641c884150835 0x15fa20ac98b12c6 0x353624d841b9386)) (q (w 0x26662dd89990fed 0x18426a7c9c30b05 0x174c5d88d519406 0x355623784849aa7) (w 0x31226abc4bd0cd5 0x30545804d598ca2 0x1b0e19686c30d82 0x1b02580c3691475)))) (q (q (q (w 0xdf42424d5b8daa 0x17460d4d5d8982 0x258c5278bac9abf 0x34a6694871a975b) (w 0x25426b0c42d0c2d 0x2ed43554d6390ae 0x2f9e5f3847e9acb 0x15826b3c0f31825)) (q (w 0x2c7a6b4c54d0b36 0xa7c14d8c550372 0x116e22d8546963f 0x193a6b5c1090931) (w 0x96413e4d6d8aa2 0x35c637185449adf 0x35ce242802d090d 0x32524d6c0711359))) (q (q (w 0x3256148828b04d2 0x4ba6bac0c5025d 0x32542454d7782f2 0x35e6063815a992b) (w 0x35ee28a831712f9 0x2c4e1a08b130d55 0x9f26bec6dd0831 0xdfc2464d7f946a)) (q (w 0x69c1484d8181ea 0x361602983ca9b07 0x5126c3c0d104f9 0xc0434d4d8980f6) (w 0x36361be84889b17 0x9f26c7c80d0fa1 0x1b6c5114d91968e 0x36565a387fe9b27))))))))) (q (q (q (q (q (q (q (q (w 0x108e25784230961 0x365e268818b0285 0x366632a84b9095d 0x366e415875704f9) (w 0x35626cec0770281 0x194c3324d598d92 0x368652b87c89b3f 0x6d40c8822f03b9)) (q (w 0x369666a83429b47 0x1b8c3364da785b6 0x12ba6d5c4d11b53 0x172a6d6c4ab009a) (w 0x12e46d64daf8806 0x257a6d6c65508de 0x1b7c3324db185b6 0x12c26d9c6550976))) (q (q (w 0x255c3084db58096 0x17409949578abe 0x1af466e86c09b6f 0x2d413e46bd8ca2) (w 0x36e603381e099bb 0x36ee23784b713b9 0x121a6dec177162d 0x11341f14dbf81d6)) (q (w 0x164a6e1c38d1b83 0x18fc5454dc58396 0x371e0b583429517 0x121a6e4c37d0919) (w 0x8941af4dcb88e6 0x16ec65a4dcd83b6 0x36362398d8c996b 0x294a6e7c5510add)))) (q (q (q (w 0x35fc23f45238a46 0x374603d83e09aff 0xa6a586c2df1619 0x375612c8dd3862e) (w 0x110c30b4dd78212 0x8342e644438472 0x195425e86689bb3 0x376e41186148cd3)) (q (w 0x355a661c76d1985 0xb41484ddd8caa 0x15b456483890d2a 0x377e0d38aff0ade) (w 0x25226f0c9bb0d5d 0x120c1464de38a2a 0x379e43781309bcb 0x189a669ccd30f91))) (q (q (w 0x76a210c62d0842 0x17cc3134de9836a 0x37b6387805e9bd7 0x77a6f7c1730685) (w 0xdf46aa4df18396 0x37ce23a84ae9aab 0x77a6fac6490ad5 0x37c6c64df78392)) (q (w 0x322e645855e81bf 0xaaa6fcc2770f55 0x3c41464dfb8392 0x14a61f685289bfb) (w 0xa326ffc65714f5 0x51a700c1a701ba 0x38162678e0380f6 0x15ba703c1a7157d))))) (q (q (q (q (w 0x1ac0ef4e098906 0x383616d83429c17 0xa72707c0cd12e9 0x88c2fe4e1192fe) (w 0x69c13382889c27 0x385e1cc87449c2b 0x189a4fbc23f13ed 0x1a7c56a85ef0486)) (q (w 0x71412181e09c33 0x387632f82a69c37 0xfa270fc65302c5 0x2842710c3fd09ae) (w 0x2262711c31b063a 0x86c0de4e25860e 0x1fca713c57f0b06 0x3dc1464e298aa2))) (q (q (w 0x167c6974e2b84ca 0x38b60bd885e9a5f 0x328a717c17910f1 0x1be2718c1f115aa) (w 0x148a719c0c101a6 0x11441f8452388ea 0x25fc14d4e358896 0x38de4b189670212)) (q (w 0x1a5c10682b703e1 0x1db43e24e398d36 0x6437c8e209c77 0x38f613d827d0d1a) (w 0x5223f7c7ef04f9 0xe8271fc07b0992 0x14545324e418816 0x11943bc4e43862e)))) (q (q (q (w 0x30944e1849a8ef3 0x214c3564e45872a 0xffc3144e478f5e 0xe3c24d43ff8716) (w 0x30a61618c289c93 0x4ba725c4cd0669 0xc9c6804ca19942 0x210e07c88429c9b)) (q (w 0x77a50ac11d1429 0x2f5a727c1a50042 0x276424b4bd7839a 0x3946326828c93b3) (w 0x1ba2583cb07092d 0x1602374c5eb0cb2 0x1d9c3554c2f985e 0xcd272ac3171ca7))) (q (q (w 0x1f246b54e578976 0x1b4c3334e598f56 0x37f272ec6511cb7 0x1aa26feca7b0c86) (w 0x199a72fc6710a2a 0x71465b4e618daa 0x398e1778e14996f 0x39962c984250761)) (q (w 0x2962733c4c30cd9 0x10042b54e69898e 0x39b62f58d029cd7 0x2faa737c26b054d) (w 0x39c6338882b107e 0xf6a4d8c4cf1361 0x39ce1b1838f085a 0x202a73ac0b51739)))))) (q (q (q (q (q (w 0x107c2a44e77968e 0x39e633b87aa883f 0x2b0273dc3f50a11 0x39f6646840b0c62) (w 0xe225ebc65f17ad 0xc045fb402f805e 0x3a065da8bb09cff 0x1ba26ccc46f1b31)) (q (w 0x19444de46e98d96 0x12de25b8d54937b 0x398206fc4c901bd 0x196469f4d558ca2) (w 0x1be329806e8cb3 0x35b26adc6511ab5 0x1b644cc4d6d8ca6 0x28563308a149333))) (q (q (w 0x1a02630c59b18c1 0x3469646818cf6 0x373611f8dcc9a5b 0x10523c3c5a10f0d) (w 0x196c36144158a36 0x165431f85988d87 0x16663288d3e8b2b 0x32ca69fc2691c01)) (q (w 0x1b244da4cb388e6 0x380628a8d3c936b 0x28aa20ac4310829 0x3a730c3df005a) (w 0x13b41f44e8380d6 0x30c62e4e8589c2 0x3a1e6fc847e98bb 0x22ac46c89611121)))) (q (q (q (w 0x2586321865111fe 0xa0a744c19904fd 0x19f45114a35946a 0x3a36201869e9d17) (w 0x38464b389631c21 0xe5423681030931 0x9fc6ca85629d1f 0x34a6694812e9b2b)) (q (w 0xa62748c0ed14d9 0x1602749c2b10566 0x19c0074ad195a2 0x3a5e1ca857e9d2b) (w 0xd40de4e998a9a 0x3a7608184969d37 0x3a7e03381c703bd 0x40c750c399154d))) (q (q (w 0x147a751c953092a 0x1262752c7430fb2 0x16a42af4ea7872a 0xfa2754c63506ce) (w 0xa72755c6f909ce 0x17a2756c10b04c2 0x1c5406a4eaf8436 0x3fc72240d59396)) (q (w 0x210c3268d729d63 0x2ccc45b48438996 0x3ad62fb85949d67 0x1ace35b86b30c9d) (w 0xd8235bcdb9001d 0x70c0ec4eb793ee 0x3aee0d3892a9d73 0x121a55ecabd17d5))))) (q (q (q (q (w 0x3af6078828b0c9a 0x52235bc8430d6d 0x1ada1a8c35103ae 0x3c426583511966) (w 0x1ade659800e86a3 0xd440ea81450096 0x210c2658ebd01e2 0x27dc75c81f083ab)) (q (w 0xa34134800f00ce 0x3af417c82ef03aa 0x756265884301e2 0xd4622284411215) (w 0x2a8a20fc41f0a89 0x43406a48438d92 0x185a75cc1090216 0x351a75ec2130436))) (q (q (w 0x14941f84d478c62 0x185c0fc8c508a4b 0x26ec5d84c518c22 0x33fe0ba8cfe9d7f) (w 0xc5c12c8cd50681 0xa6401c811099ab 0x2ecc35741118536 0xfec2d58a109767)) (q (w 0x1aa21fdc5630ac2 0xe82760c6770a32 0x146c5084ec38f36 0x1e141a04ec58a32) (w 0x2572764c84b1d8f 0x1924245495d84b6 0x3b361fa85329d97 0x239a767c3690ac9)))) (q (q (q (w 0x28243358ed18ca6 0x3b560f681b29da7 0x3b5e50883670abd 0x3b66445807710e1) (w 0x3b6e48d86d91231 0x3b762ec85df1279 0x3b7e44684cb1231 0xfa2770c6d90589)) (q (w 0x1cf40df4ee39d9a 0x1d1c3eb4ee58dea 0x6f273dce7b1dcf 0x31c437a8ee98e7a) (w 0x8d45084eeb8142 0x3b844474eed8f6e 0x25cc1554eef90fa 0x15440e485929de3))) (q (q (w 0x3bd603d81e29de7 0x3bde42c87850685 0x15342e9859b185d 0x1844e58708985f) (w 0x25c277dce891df3 0x1d6477d8efd802a 0x19444764efb819a 0x6f277fc2c50cce)) (q (w 0x1aba780cb1d0e76 0x12f45044f038a36 0x3c1e25d8d109e0b 0x185a784c43f1765) (w 0x19c0a34f0b887e 0x15345804f0d801e 0x194432989409603 0x3c460848d289e1f))))))) (q (q (q (q (q (q (w 0x18962e084530c49 0x3c4e2178391078d 0x16025e0cbc31781 0x1db4527829d0c6e) (w 0xc747298ad29e2b 0x3a729c1b90bc2 0x8c0ed4f1780ea 0x191c34b4f1983c2)) (q (w 0x3c765a185949e37 0x140a5e7cbcf0abd 0x25c2281c7410fa6 0x3c7e13d827d0032) (w 0x159a0d7c1af0ae1 0x38cc3d4427984f2 0x165a790c395072e 0x3c8e32e81cb075e))) (q (q (w 0x3c96289850f16b1 0xaa4573c1c115cd 0x20da793c657054a 0x1b1a794c2a515ce) (w 0xb646c34f2b865a 0x3cb61b28aa69b0f 0xa6a6fdc65f1bf5 0x15b2797c2590212)) (q (w 0x197c7794f31805e 0x3cd602183b09e67 0x3cde5ac87950741 0x52279cc21b037d) (w 0x25da79dc147014e 0x174c52d4f3d8ce2 0x2f965f2855e9e7f 0x3a5a7a0c5af1421)))) (q (q (q (w 0xe541e34f438c6e 0x3d1e0848e109e8b 0x3b0a7a4c1090935 0xe3c58c4ec38df2) (w 0x18e46b54b19855e 0x11b43d54f4b853a 0x3d3e08584969e9b 0x27aa025c04b17b5)) (q (w 0x27ae28a81790212 0x2f6e28a8d7b0935 0x35427484fb16b1 0x1341da40d59646) (w 0x15841b8819a9ea3 0x7ec0ff85609ea7 0xb2c16b874a83ff 0x262c19589489eab))) (q (q (w 0x3d663bd8f5792c6 0x3cfa4e9c9d30681 0xe545e94f3f8b36 0xe740868bf297a7) (w 0x3d6e0bc834697e7 0x3a6263ec4e718f9 0xa227aecb690c06 0xc3c0424f5f8c86)) (q (w 0x36d60278db4810b 0x2f4e4b18a4f17a5 0x28427b0c1d30ae1 0x29cc7974f638bae) (w 0xda42328be694e7 0x293c74b4f65819a 0x14cc75f87e10c5e 0x14542e9843f0b3e))))) (q (q (q (q (w 0x25fc40b86ae9ecf 0x145408483171af6 0x11fc1b88ea29ed3 0xa6c0508f1e9ed7) (w 0x2fac0dd825904fa 0x19c416d8aeb161a 0x25bc42c8b470eda 0x3db618b8f3d10a2)) (q (w 0x1cf27b7c1b515d5 0x2a927b8ce270dea 0x35ec5ed897f0afa 0x42418b8f690a2a) (w 0x3dd621f89be9ee7 0x3a5a7bbc1910505 0x1f2c40289490c6a 0x3de628a8e5f10a6))) (q (q (w 0x174c3388d130d55 0x184c19c89769a27 0x25bc40e885517d6 0x169c4018a4f100e) (w 0x295a7bdc6710ba6 0x2de41e34f7d819a 0x3ac0a14f7f8abe 0x16ac2d48a109f03)) (q (w 0x3e1637883489f07 0x205e4be897f102d 0x3e1e18b810913ce 0x31827c4ca991761) (w 0x201474b4f8b9ef6 0x2ec47c488530c6a 0x2faa7c6c3950ba6 0x27a41a04ec99d92)))) (q (q (q (w 0xda423f4f8f9e7a 0x3e4e05c8cf89f23 0x4ba7a4c5151e91 0x96c13d4f958202) (w 0x145c2ef86a89f2f 0x3341b48a569f33 0x11ac28c84949f37 0x146c1f44f9d872a)) (q (w 0x3e8600c85629f3f 0x150a7d1c3131931 0x4244a94fa588ba 0x3ea62368b229f4f) (w 0x14cc7d5c4e30879 0x19d4169868c9f5b 0x3ec63388bb09f5f 0x3ece16f82370681))) (q (q (w 0x18427dac43d0a65 0x38327dbc61703f2 0xd9c1e34e0d82f2 0xdc01a8f4a86cf) (w 0x1c4c39c4f4b8212 0x3eee0df825f1f73 0xf1a7dec3f50c31 0x6fa7dfc40d0822)) (q (w 0xc4c3a44fb99f72 0x3d44c14fc18632 0xf4e1e985709307 0x2ec47e1c62f0b01) (w 0x3ac71f4fc58ba6 0x2fce0dd8bf29c7f 0x3f1e10c821d0b01 0x3e02088cc4f0221)))))) (q (q (q (q (q (w 0x34c5914c4f8302 0x105c20686169f03 0x1be41ce8498881b 0xdbc6434fc99a96) (w 0x3a8c1cc8c74990f 0x1860ba806098eb 0x11945918c7516b1 0x141a63aca4f12c6)) (q (w 0x1a323a3c7470fae 0xbf47124fcb8b66 0x3f366a58e849c4b 0x1a747e7c66f0d51) (w 0x3f4e33a868c9fa3 0x1aaa7eac1891171 0xef43c44fd7862e 0xef461c4fd9802e))) (q (q (w 0x12640988411002e 0x11fc1fc895309ae 0x1dcc17643bd88ca 0x1dce2be86ae85db) (w 0xfa2131c6f504c5 0x3f6e28c851b09f2 0xa0a7eec39107d1 0x1827efc2d7032a)) (q (w 0xb7c7e54061806e 0x3f860748a6a9f97 0x2a9a7e9c2cf1fa5 0x165a7f1c36b0722) (w 0xc9c0f84fe5839e 0x3f9e15483278646 0x33c27484fb154d 0x102c20986109fd3)))) (q (q (q (w 0x3fb633b83e89fd7 0x3fbe35786ad0826 0x31ee43d8c7b10f9 0x1d043c6839106e9) (w 0xfe428387d30fae 0x141e1fe85b886eb 0x1e3627c84e716b1 0x1e223e9c2d31f2d)) (q (w 0x3f8a7cbc47f07f2 0xfc27f1c365072e 0xff47de4ff18cfa 0x103620684d70e8e) (w 0x126213ac2751055 0x19142b54fbd8216 0x3fd605f8fe89fe7 0x314a352c6a51055))) (q (q (w 0x9843528c538216 0x5640aa83428d4b 0x1e050800682b3 0x22824d9c9b310f1) (w 0x1d227fbc1810316 0x388c7524ff9862a 0x3cac60a8ab29ff7 0x196c33d8b850516)) (q (w 0x79c0de4ffd84ca 0xe7437a82630e7a 0x20ac2a6899b0b02 0x27f20f3c54d149e) (w 0x22b2131c2fb0312 0x8fc5e149fd819a 0xd8417c83249fff 0x2d7469842f986be))))) (q (q (q (q (w 0xbe617c823f048e 0xbe2698cfd51125 0x7045ae42f98dae 0x27f64fe8878a003) (w 0xd6c1b082470649 0x68c2df856ca007 0x136c6798ea48b7f 0xf9c28f44db8c5e)) (q (w 0x27dc1af4cf387ca 0x68c0f15005864a 0xd6c19189f6a00f 0x33443e500986c2) (w 0x31c4713500b918a 0x34de0d38d3698e3 0x21e2806c63304f5 0x16ac30c500f9ad6))) (q (q (w 0x1dc4335011846e 0x3c7c0fa8340a027 0xb5c3a4501584f6 0x60c4d850178596) (w 0x406e0ba885ca033 0x126280ec33d0c31 0x15342b1501f872e 0x408e0e181dea043)) (q (w 0x409644680cd11a9 0x1e8c43b80d110f5 0x113c1d283dc8f47 0x40a611c805ea04f) (w 0x224a815c10d203d 0x5fc42f4a4d949a 0x169c2b3502d9126 0x40c60d38dcea05f)))) (q (q (q (w 0xc0c5b1832d1a01 0x2952181c65b04ca 0x13e47524a55838e 0x4012819c4d709de) (w 0x1b5c80182f105fe 0x401626b8ea48daf 0x401281ac0550265 0x92c0f8500589f2)) (q (w 0x9cc4fe50378486 0x40ee0c488b0a073 0x236a81ec1890dad 0x2cfa36bc8970dae) (w 0x29c40a3503f834e 0x277c48789ad00f6 0x410e0698006a083 0x2192794c32d1e51))) (q (q (w 0x59c0bf8533088a 0x18b41118ab2a08b 0x170422986250d32 0x1a6622288628c4b) (w 0x1b5a58bc17b162d 0x54c47188db0312 0x2ebe5d7887c8daf 0xf72823cad910ed)) (q (w 0x99452a504980d6 0x412e69f800e94ab 0x3e5a826cadd0929 0x65413d504f803a) (w 0xfc0ec505185ae 0x1b5e36b8896a0a7 0x2b4a82ac26d1bf5 0x17a62f48eaf062a)))))))) (q (q (q (q (q (q (q (w 0x22aa757c44302f9 0x380c487505789e2 0xdc455349df93be 0x31c53588aaa0b3) (w 0x9946fd505b816a 0x37ec32587f2a0bb 0x418610c81bea0bf 0x223a756cead18a6)) (q (w 0xfa263dc87f18f6 0x13847668d4b0816 0x145409280cb0a66 0x102e0e48e1c824b) (w 0x782831c0a7001d 0x1b941315065a06e 0x398c4fb81e284c7 0x19c0ec46e5834e))) (q (q (w 0xdac7964e638386 0x2ec06586f89e5b 0x11fc1b483bca0cf 0x41ae833847ea0d3) (w 0x1aaa836c10910f1 0x26c4459506f8bb6 0x41c601983ca9363 0x39e2839c3f5079d)) (q (w 0x15346434e798f52 0x2f34779507592aa 0x502779c65f1c52 0x41de05a80d1149a) (w 0x37ec1ea826b20c9 0x9ea832c1c920be 0x18141a0507983fa 0x1a341638fc10d56)))) (q (q (q (w 0x22f283dc67105b6 0x1264753838f1c52 0x41fe3bb8340a0fb 0x1e32840c5db0c25) (w 0x30406990839646 0x1252843c47f210b 0x3fca844c39517aa 0x3b0a845cd190b76)) (q (w 0x8640de508d9fd6 0x17fe22685fe837b 0x1aba847c3f5078d 0x39e2848cad31e72) (w 0xdac1b48f2d0df2 0x742ac87889cf3 0x1e2623f827f07f2 0x2f8280cc0e92031))) (q (q (w 0x20b25f0d0091ffe 0x270c612482d84ca 0x39942cb4fff9d4e 0x40265e685929ccb) (w 0xf2a849c5971776 0x2eec45f50958f3e 0x22cc3bc8bd9117a 0x64445d82c901fe)) (q (w 0x381c145833313de 0x22b432b8abf04ca 0x2d419b90978d42 0x230284cc5151172) (w 0x21e284dc8ad14d6 0x23044498d17018e 0x145484c909b1172 0x169c5e75099816a))))) (q (q (q (q (w 0x25142a5838f00a6 0x2eec2c98f1d03c2 0x24ec48787791282 0x3fc1978221107a) (w 0x70460b8c15054e 0x27bc0c88b5f05e6 0x195c55f828b170a 0x165a84ec2651c0e)) (q (w 0x334c753509f9792 0x50a669c5a70a9a 0x22b2850c18309a2 0x1b4c36150a3a13a) (w 0x9945358b85128e 0x19ec1978e38a14b 0x236446b8d590d9a 0x24ca366d0a3214a))) (q (q (w 0x704153832f1d66 0x99432b828b16be 0x11e41f785fa91af 0x185a23cc64f0d8e) (w 0x235c45645fb96ca 0x185e286848f0d9a 0x154c32780b1001d 0x22ac06388908d9b)) (q (w 0xa4c1998a7111af 0x299c23c50a3816a 0x1b4460a81c90aa6 0xcb43618f2b105a) (w 0x428c3408ffd1846 0x195c55f8b85034a 0x123c23d82651c0e 0x22b42868337016a)))) (q (q (q (w 0x11e605a90990c2e 0xa9c18789512135 0xa2c32b8b5f0382 0x158a30bc0b504ca) (w 0x224a361c9390d8a 0x29b4416c879018e 0x215c30b8abf034a 0xccc07f895315ba)) (q (w 0xcdc05a86570d42 0x224c27888b88c2f 0x2284063888694cf 0x11e623c86169ffb) (w 0x25cc152822b1799 0x72482f86179bf6 0x254c0928494a0bf 0x4962328add0fd2))) (q (q (w 0x24ca23cc4791159 0x251c84e909989de 0x2d7c0e082a7065e 0x99453586570516) (w 0xa9c0e486cca13b 0x1a04611832d185a 0x2afc5c281a52146 0x994703909d0cae)) (q (w 0x11e44568337016a 0xa2c17d88b088f3 0x195c5cd50a384ca 0x145485188b9105a) (w 0x215c35650a5816a 0xa9c4a9830f15ba 0xccc0e0867101fe 0x29ac17d8b5f11fa)))))) (q (q (q (q (q (w 0x429e132828b0d42 0x9945c28fe70665 0x2afc0d28a6ca153 0x226480082a6a157) (w 0x9944a884fd061e 0x31c63c8898a003 0x215c855900118f6 0x42a407f895315ba)) (q (w 0x429432b828b214e 0x1a8405a829304ca 0x6243718be098f7 0x31ee63d88aca003) (w 0x54c17d830311fd 0x31c536887e8607 0x308e47f88991846 0x308c726ce4d16b9))) (q (q (w 0xa2c5c281a50606 0x2d41328657157e 0xc0e23c8c7b115a 0x11e61b4805d0f0d) (w 0x27244aa8f5308fd 0x31ee00580fc9847 0x2d7c0d28a6d182d 0x9940748d0d157e)) (q (w 0x13bc45c4a6d8cae 0x426c19b90971ea7 0x8848298120a12f 0x9945af81c1054e) (w 0x426e14390538cae 0x165a852c0e1091e 0xda445e8a3b0a96 0x22e44f788b31602)))) (q (q (q (w 0x22ec0e38bc909de 0x994232848f0242 0x2eca853c1910cae 0x22e4216822f0a2a) (w 0xd8c4f783dd03c2 0x22fc51d88b30ba6 0x22f4770854d1602 0x195c23288c11176)) (q (w 0xfac1c69026a15b 0x1b6c26a88331c26 0x42be33581e10b2a 0x23048568ee1058a) (w 0x71c5e4803f061e 0x67c8538121185a 0x429459f903f0322 0x11ec84b80e101e6))) (q (q (w 0xcdc1328303091e 0x425e3508a6d0cae 0xaac0e38ad92151 0x195c13286a1212e) (w 0x426e070909aa12f 0x3bfc0f086230dcd 0x243c1b189ef07ba 0x42962a68b011476)) (q (w 0x1b9c51d89ef1079 0x16542cb861d0a96 0x42944a08eff03c2 0x23c0b250a59276) (w 0x28b441982c10126 0x243c1b183dd03c2 0x11942a68b011476 0x42bc77f408f8322))))) (q (q (q (q (w 0x4294770808f1282 0x2f2401f832d1276 0x67c0908c2d038e 0x426c59f903f0322) (w 0xa4c232848f08f6 0x3cc070865704ca 0x24e50f82aa811f 0x427407080f3011e)) (q (w 0x9941818a6d212e 0xb12047c657066e 0x195c2a9864f0d22 0x596132828b1c0e) (w 0x1b6c5d383d50761 0xb1433581e10b2a 0x11ec09080b102ca 0x7820b2c657091e))) (q (q (w 0x28b460a8165007e 0xa8c57282b71566 0x9941458657066e 0x59604790ab157e) (w 0x7040e48ab70d99 0x6940b28c2d054e 0x9947038abf0516 0x3a4463d41658cae)) (q (w 0x123c23d8165014e 0x1b7c1624165811e 0x3cf45da85848583 0x3cb423f43038ba6) (w 0x29b65c1800e8d9b 0x29c004811501f9 0xa2c5598ae4956f 0x78c1eb84d4976b)))) (q (q (q (w 0x31ee72e85710cd6 0x2304748c4fd1125 0x195c60b8ab3212f 0x7c4614800ea13b) (w 0x2cfc81f819f0aa6 0x71c5da909d1706 0x41740418c170556 0xcdc32b808f02ca)) (q (w 0x30b4090408f84ca 0x67c24788b1064e 0x3a4247909b167e 0x384079809301c2) (w 0x23c13286572146 0x2d741938d008127 0x195c132828b170a 0x2ed61328e4c82cb))) (q (q (w 0x5940538ab714da 0x59632b847b1162 0x2ed47f3819f167d 0x24c32b81651162) (w 0x23e4568265011e 0x1a6a049c2431e31 0x3cd40f041658db6 0x7c4125906514db)) (q (w 0x19ac1158bcd084a 0x192c15289730fe6 0x92e32b82ab04d6 0x3182614c4d31c05) (w 0x414c81f47bd8f7a 0x1b6c4a34e4d834e 0xb127f3ce5d058a 0xed41ee505396d6))))))) (q (q (q (q (q (q (w 0x9542e683eb08aa 0x78c7b08ab30406 0x1d401681c10392 0x135455b80fd1c9e) (w 0x2dbc09b8e4d0c02 0x40fc162866b014e 0x195c8298e07034e 0x4fc63d40fd9fce)) (q (w 0x251c101820d03c6 0xadc5598b5f061a 0x381c0d3903f0cd6 0x3f40418c1720a6) (w 0x68c37e40fd8cae 0x263e4c78bea826f 0x2b7423f902b20cd 0x1d943b589c91fb6))) (q (q (w 0x2d451d4c1788ca 0x31ee144828b0322 0x11fa726c5ef0b25 0x2d40298de79bce) (w 0x3a92727c29103be 0x258c58889531f7e 0x1fd43fe84f909ce 0x36127b0c369205e)) (q (w 0x104428f4d859562 0x1fd44b18d6b09ae 0x11fc43789749fcf 0x90c0f1486f88ca) (w 0x353e6a78d6aa0a7 0x417612181c303c1 0x1d1a832c4db15f1 0x3fd423f509b86de)))) (q (q (q (w 0x258c20a89c92056 0xd14232877b0efa 0x35ec4a9509d862e 0x2b741de50a38a2a) (w 0x1d943b589c90e46 0x2f8e2e98be2a14b 0xa22853c5bb0ad9 0xc1c5c650ab84ae)) (q (w 0x300c37e81f0971b 0x78c10f8ab31c2a 0x69c03d86fd83be 0x5ac18b8ca09c2b) (w 0x42be1ca815aa15b 0x2d021abc18506ad 0x3a44d6828d1a66 0x3fd2858c4d10306))) (q (q (w 0x215423f902b1e06 0x202440389c915ba 0xe542e98c611006 0x42c484b4ff5862e) (w 0x1de45ec893ca163 0x21d2859c0ff1166 0x243c4a289610f0e 0x155409190b3107a)) (q (w 0x1de449f47878ca6 0x30ec1648787121a 0x14c03b866b0ca6 0x3a40a1814901fe) (w 0x209468f81530306 0x42c484b819109a2 0x17dc68147879ea6 0x293c832882a92c3))))) (q (q (q (q (w 0x782832c7f512c6 0x13f445050978482 0x1be2859c4ef2163 0x42d64a583e917e6) (w 0x42de44d84f11209 0x3ae2038c0711d29 0x11fc2b18ea70032 0x1e744e4895512c6)) (q (w 0x15341ca83c70f3e 0x25845af4e9588ca 0x343285cc291180a 0x42ee5af81f104ce) (w 0x22ea3c3c7871181 0x60c69989ad2096 0x22ea825c0e909a2 0x412c7a950bd834e))) (q (q (w 0x1b842e6504b8f0e 0x8342018667061a 0x15bc2b6864304ce 0x69c6c18c05051a) (w 0x42fe27e8896861b 0x15b2186c30d1175 0x18fc2b790c19692 0x42cc23d88bb1736)) (q (w 0x1e1c825830d01da 0xa42186c787217a 0x1bea825c0e916be 0x13445cd866d0c7e) (w 0x42f42788930a17b 0x77c10f904b1152 0x69c69f807103c6 0xc363c3830d1272)))) (q (q (q (w 0x370a3c3c38d07c5 0x78402783b507d6 0x2d7c0d282431456 0x29a4686828d0dce) (w 0x29a603d901901d2 0x87c730804f03a1 0x1ec77a81df051a 0x58c329864309a6)) (q (w 0xfac20e87869b87 0x153445e47879456 0x14fc1f183631476 0x398632984d308ca) (w 0x28ec2a684ef1259 0x1b9c31183e306c6 0x194426984651cc2 0x228a1aac3550ca6))) (q (q (w 0xd561aa862389fa 0x28ec29f836307c5 0x24fc278854d1262 0x2d41aa88a91272) (w 0x1340f08d89028e 0x28ac3c383b5009e 0x29a46e18191034a 0x1944329866d0df6)) (q (w 0x1ec269863f0c86 0x123c23d830d02c6 0x3442186c08f08ca 0x5cc7b3435589a2) (w 0x239c47188db11d2 0x3fd2534c8dd112e 0x24b447a892f06d2 0x344623289051142)))))) (q (q (q (q (q (w 0x3522730c4f11149 0x158c2af8f1318c2 0x41d4558880709c2 0x25243e487cd12aa) (w 0xda4730854d072a 0x226a6a4c51508ca 0x34446a48ff589e2 0x13c44714a6994d2)) (q (w 0x27343fa4d11912e 0x169435e855f0a1a 0x1b24418869707d6 0x119427888ab0d7b) (w 0xda4730854d072a 0x77c0338e64939b 0x27344874d49838a 0x1b246a48a691172))) (q (q (w 0x191c1aa87f70cce 0xa3455982fd0c86 0x1a142478291180a 0x1ef423f4d49971a) (w 0x239c59b88e9072a 0x15023dec46511ba 0xfac1f684010a56 0xf1a295c8310d2e)) (q (w 0x20c674c855f0c06 0x20941aa863d0a55 0x123c36d84d11a3e 0x4f41338eb68a57) (w 0xbf469386dd0512 0x3ade0e5800e827b 0x42f6335813f03be 0x1a143fb813d14d2)))) (q (q (q (w 0x4f607680dd171a 0x19b409f90531565 0x3d7c17e8a690db2 0x2e34342813d0ca6) (w 0x29a6730892c827b 0x143430188431289 0x157c57c83c70ba2 0x29a42a683951d32)) (q (w 0x258c5278ab10ff6 0xda423f87bb0f82 0x42f405a88b308ca 0x3b406e8b8d0fee) (w 0x273481b8e629cc3 0x24cc00782f51566 0x19443298f5f121e 0x14ac09e8e610c7a))) (q (q (w 0x2e346a480dd01da 0x2736278892a827b 0x2e526a4c7851051 0x37c449a4e618db6) (w 0x228c73089cc9cc7 0x2da209ecb8d027a 0x15341ca856316f2 0x2de61118db8939b)) (q (w 0x71432585931cca 0x36e618390bb1a1a 0x10fc4e688e71a22 0x237459b88e311d2) (w 0x27363fb8355091e 0x28e65f48a3917dd 0xf2c7df801301a9 0x1ff44b18b1115f2))))) (q (q (q (q (w 0x158c085810d0fea 0x15341ca8b010ef2 0x22f406ac36908ca 0x273445981910246) (w 0xc3409e8191033e 0x67c6dc4b37811e 0x10548158fe897d3 0x28ec2b187f512c6)) (q (w 0x3994007854b013e 0x2fbe1b48465091e 0x90484e816f10d9 0x2fbc03381e1045e) (w 0x17442c9406786d2 0x2d0c0334bef8d56 0x64416482f51566 0x1fdc49781a5033e))) (q (q (w 0x24cc2478be91142 0x199c36e88f50d92 0x2de44b9406786aa 0x9a40f88b43001e) (w 0x67c033828b04ce 0x13c44534067834a 0x34e440f901096f3 0x33f2688c7f512aa)) (q (w 0x152c69c85970f3a 0x34442b385630b56 0x13b42708e25062e 0x14541b4846509e2) (w 0xbd45a18b79087e 0x165a67ec19f0322 0x2d0c11185f914da 0x192c133806f03e2)))) (q (q (q (w 0x19c82b8cfd0516 0x199c36487f7033e 0x2fa485b848f17d2 0x123c1aa89cd166e) (w 0xc3409e819f0322 0x3bac6124067811e 0x158c06787f5149e 0x225c2a68b010ef2)) (q (w 0x33e1b4846511ce 0x229473084f11259 0x48c04780cf01aa 0x84418386530322) (w 0x22cc1868c3b1566 0x23c186813d00ce 0xc5c0e58bee80cf 0x33e49988f5001e))) (q (q (w 0x415c03785151959 0x29a433386dd019e 0x18bc2a587bb1316 0xda45808a3b08fe) (w 0x27344da88b308ca 0x2c0445e40cf8a56 0x33c459865308ca 0x2d407480dd050e)) (q (w 0x6940cf819100ce 0x22ec047830d027a 0x301434a856c80cf 0x69c37e40cf8522) (w 0xd5669f8071027b 0xf8a033c30d00ce 0x293c1b1881d1ac2 0x153463085d31476)))))))))) (q (q (q (q (q (q (w 0x14ae4968933125e 0x201c4538c611149 0x119456087cd09e2 0x1b6c232852b20ae) (w 0x13c4451452b8db2 0x3a4295892b0dfb 0x7846c4822f016a 0xe3c1da804f009a)) (q (w 0x6440d28a2b0f0e 0x4f43368dc30db6 0x1ec2698e1f0ca2 0x11ec186806702c6) (w 0x23a2033c08f091e 0x23ac47388db1f16 0x23744738395061b 0x424406884a876b))) (q (q (w 0x14ae3388beb062e 0x24fc49e88f91116 0x22343388e58939b 0x35ac4474a6d9286) (w 0x20243d58add0ce2 0x15345368c611006 0x2ff4738890c94db 0x27342a68a6d072a)) (q (w 0xa4414682c904ae 0x321414d49cd891e 0x3e1c3e08c170ff6 0x169c18b810908fe) (w 0x24f447c888b06d2 0x29b62328909127e 0x293c6b58c611119 0xe5423f87bb12c6)))) (q (q (q (w 0x308a59bc46506d2 0x214411b8fdb0e6e 0xc5c3558a5b1f0e 0x23bc59686710ba6) (w 0x2cdc440890d1216 0x2d4536ca6d0a9a 0x1b7c37183b5139a 0x119453643b588ca)) (q (w 0x23c1da8666939b 0xc5c79e43b580ce 0x1b7c371893711ee 0xed61da88ba94db) (w 0x2fbe0e2824103b5 0x253c0708eb72125 0x2fbc5af82911806 0x11e427e8863112e))) (q (q (w 0x2374474887d11b6 0x1b8c5dd86a111d6 0x305c14d4c2395de 0x223418b81091f0e) (w 0xa82642c94311f6 0x21fc0f28317037e 0x64833819b1d72 0xfa423f87370e7e)) (q (w 0x258c20a87bf2056 0x13f427c84e70eda 0x2fac425883f108a 0xda4232867117b2) (w 0x4ac8398c82995b 0xd0c06583910a32 0x11fc8158d6b12a6 0x27245588add0ef6))))) (q (q (q (q (w 0x1d943b4876b12ce 0x265c08483170536 0xda46428cad111e 0x14ac4774cad88ca) (w 0x32b4440890d1216 0xa4414682c904ae 0x14c0da81de8a57 0x424098829f195b)) (q (w 0x23ec4468cfd862e 0xf2a688c7250eda 0x1aac00a85d11a6a 0x7ec2a58e230336) (w 0x157c27c84e70e66 0x169c817878d17d6 0x265a69ac3690ce2 0x105469a888f19fa))) (q (q (w 0x2ac43fd88491a22 0x29043b687251316 0x11fc3e287bb0f82 0x2bbc033846506d2) (w 0x18c0ba886699fb 0x72c1d081df02b6 0x2d6400787950062 0x139c28d80e101e6)) (q (w 0x13f47c3889b09f2 0x33f4440890d11de 0x23c611852b016a 0x2eec2b9852d00ce) (w 0x14ae1da8aef0dc6 0xa6c852847d182d 0x219e084828d04ae 0x10c5af82230b29)))) (q (q (q (w 0x6d4731828903b6 0xa6c14f8ad904ae 0x2d427e90a51146 0x42418b8f8710ce) (w 0x239449c888911ee 0x2bbc371852b120e 0x19c04783b50ae6 0x14ae72e88ec876b)) (q (w 0x25144a0810919a5 0x22444878947107a 0x13e4832486788ca 0xe5445f85a70abe) (w 0xa3412b88bd0a9a 0x308e1b4852d08ca 0x4bc31b833b0535 0x169c084855f16aa))) (q (q (w 0x334e49e888b11f2 0x157c6b585a71119 0x2124669854d072a 0x1db439289630ff6) (w 0x1f143dd87c11482 0x119461180b508fe 0xd2c6ad4c2386d2 0xa3417c86470a6e)) (q (w 0x21c21a5c3350522 0x59c0c6812d00ba 0x63644582f90212 0x258c0c68395201d) (w 0x11fc3e287bb0e4a 0x636232834b016a 0x255455888071061 0xe5475387c90f9a)))))) (q (q (w 0x24fc4a181090a9a 0xda40c68c23111e 0x226a0c6cbb908ca 0xd2e17d82f989fa) (w 0x2ee4433818d1165 0x2d7c606418d8a56 0x11fc71d829c8a6f 0x393c05a8257036a)) (q (w 0x2fbc29b82910512 0x23fc084847910ea 0x243c4a3883d128a 0x2bbc72e86e31122) (w 0x2ee4232852b031a 0x19c04783b51176 0x31b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1992356458997481521156),(5,117657945956485),(15,515044718053547161499015979150),(20,108313439240333),(23,954875284611965093),(37,972869339471618183),(48,653654104027164259058037366788),(50,8892303531561723240583),(51,6678410462606289182772),(52,905307647540011140),(55,130857387704417),(56,10268852361),(64,1481731012152557588),(65,104465887043734),(66,100616454529047),(67,15237582613718174720022),(71,824215912252612660),(73,132502896558213),(74,53199193175658590463164552),(81,1270064574820999191),(82,126033542186047456325828627),(84,102265387180181),(89,100067639189659),(103,9482765990498663694484),(106,17282053283483267678301877608181432344),(111,1031441426146336915),(126,529902416966956315553620263012),(135,16175005889),(136,6287759921559154487898967522721796),(141,968374535333134468),(146,1062190940680720776838831611925),(155,139103590695085),(158,139103590326408),(167,1108009767241474203),(172,1441187619047448597),(173,26297272838392927807021076),(177,16510427289),(178,139104999973052),(198,343045504242122880437402114875664802422836),(213,9445840968359437983878),(215,1062975419295572101),(222,1324092928687398918),(234,117110941851801),(243,4605269959570625664384845656098150647951671300),(244,220455974060076),(246,139650863194285),(255,13134550210374361653293),(263,406085441049237386496783466528),(275,84122438541446),(290,106115355779217),(293,9371986438618401259670),(294,1787959290313760772),(305,1085491218207907997),(314,124826092322162294972129317),(316,881445952805698018997334089749),(338,104465886920854),(342,2892057),(346,126035017979635242799349786),(352,16175079607),(354,2097335),(355,14020088513050473570349),(373,19345063877848428137775132),(374,37479061866046405432672284),(380,900805695770370120),(385,314474553079782138635239276582),(390,41875550215040179623174955557458591798),(399,4648867771589669011500),(402,140200686117036),(403,106115691372716),(404,106115690905654),(405,1720444882952806462),(406,140200551833772),(408,139650863194294),(409,76775866208404963610247316),(410,17114603736),(421,60453412275223754386874440),(424,1080973868241920017),(426,139103590326425),(427,7121298999746992775313),(435,99135754586074471910154310),(442,2515266407878204685161011771310084),(463,12027664488512367419431),(465,54504960150234700186573878032471719961),(478,6937425968304082457275573987360788),(489,8707894637619850805385),(500,224306412503116),(509,59152937982236026147248892085931458596),(511,596759038729710496407606395012),(517,127006345191602),(518,911161349783880523632710385692),(522,15237582624165011775561),(524,1153060609606557877),(525,12654961887705280823366),(527,1153045214162182304),(528,1153054011597381808),(529,9076770979996205965462),(542,1837530776884428881),(545,111225344864159680946511889),(557,77380144799411771631280288),(596,122608969900183),(598,999917878962077846),(601,7969952822025367494789),(603,125908511531209),(621,7261414636175504267443113801908297),(641,3542180232303420735516),(643,1639378441399468076),(656,4649007398023202455628),(657,1139534415481462938),(658,1148541615004565708),(660,1144037465621381325),(661,123707272970294),(679,222108194734179),(710,17181515929),(714,130857387475110),(716,2089201),(730,33853944789827131569438764),(735,132506520928429),(740,900799097895395409),(756,7424129475846127265390361259204661),(765,13023910283276955811888),(767,76775681952659249403863214),(779,76775645023125260790448278),(785,1026906485336866901),(786,77380587633869975967047861),(797,1909593318791725106),(812,17114734823),(820,17181630665),(832,9408969986663605567636),(833,9076816018191838306482),(839,1265547233580154912),(844,6715263423305535332406),(850,8377402727519507583353374466564115),(851,8762315419703491873508791253598240),(857,9482775003198496850098),(859,972894629648187524),(862,23295503729551127809029383162935296884140963053636),(865,7221161809595945476750652371279908),(866,9298185943824139460677),(870,6896242120141338596751410060214278),(871,140204712665245),(875,9408659185504906297372),(882,125907034873992),(884,1148557009375518910),(885,19647332235247982129479712),(886,216055242866692),(887,3449113),(888,1445673074249859080),(889,124824616366432827151122451),(890,222652312633348),(891,1544788004810915872),(892,224851335888900),(893,9482761486902056362120),(894,1026906483659120725),(895,1531332180906229780),(896,1445673074249875476),(897,8855256872091256037399),(898,11843318661460032880688),(899,29319919505397767626555414),(902,3252489),(903,3350793),(904,213858904293420),(905,216057927548972),(908,17181614281),(911,19647332181193240051105812),(913,3514649),(914,3547417),(915,3186971),(916,3219739),(917,3350811),(919,3350817),(921,3252517),(923,3350821),(925,3252519),(927,3350823),(928,213861052039244),(929,216060075294796),(930,12618144956902162473030),(931,4575224925327454732316),(932,222105241501740),(933,224854020571180),(937,3350833),(938,222657145061452),(940,11363577184513824161817),(941,3121461),(944,115154169283443240294711316),(945,1481701871268839432),(947,3137847),(950,3547447),(951,218259904036963),(952,118209782145156),(953,115457101710114251841454119),(955,1720444884831576111),(956,31133566489239492302766102),(962,3547457),(963,68916741666350639430566020),(964,462835196298483054925126021261317929844742),(965,3252549),(966,217711691604046),(967,3318085),(970,3252551),(971,3285319),(972,3318087),(976,3023177),(977,810733705034899477),(978,2941257),(980,224307217989731),(981,1878068121400131634),(982,16510034004),(983,1896082519909613618),(984,1945622115810689074),(985,1927607717301207090),(986,3219805),(987,33853243727977340482420752),(990,326709292173864361915291336729159985971220),(991,3449173),(993,2535581006341135234069834351542292),(995,2924887),(997,3449175),(999,192970331111500),(1001,1387177408666705956),(1002,3252585),(1006,959377234770149510),(1012,3514721),(1013,959382732597141638),(1015,762589200042650530362150666244),(1016,1040455772025577638),(1017,127008761233591),(1019,16980558065),(1020,3449189),(1021,3481957),(1024,38388006967746293205008422),(1026,3449191),(1027,3481959),(1030,1950092727203282966),(1035,115759333124481663594061846),(1040,138001327235220),(1041,3481969),(1042,16175079640),(1045,1860053722890649650),(1046,85772108210197),(1047,1153060609606918317),(1049,8855301951524280041616),(1050,125906229297299),(1051,1148518522240204950),(1052,119998505593084561550655492),(1053,8855473082259450224692),(1054,9371972920119111884869),(1056,3121473),(1057,1148557009711120606),(1062,864776896871931929),(1063,100617461858437),(1072,1720444882952634419),(1075,23204148713232390858863683068184156280377037201463),(1079,26297272829385728552280084),(1131,9371648634557662142485),(1188,12618036868861838114889),(1189,12618036870511105556559),(1190,17181630677),(1191,103366241001605),(1192,1720444885033271358),(1193,1540282755446382614),(1194,3416421),(1195,279807698323500494243930701892),(1196,1265563178176659478),(1197,28412966809682178847457288),(1198,11363577188362718978073),(1199,11363577188362450542617),(1200,140203236540591),(1201,3383639),(1202,2810185),(1203,3383607),(1204,18740379517029239962648584),(1205,18740379584583234373206036),(1206,25691961310803128658108438),(1207,3416445),(1208,3689546993467687747588),(1209,130857387319462),(1210,10330568524683647590420),(1211,14093884496544566927422),(1212,1265563178176757782),(1213,13023973324872827199510),(1214,12655038443398636167190),(1215,1540282755446104086),(1216,959353042293014660),(1217,1031443076219117701),(1218,1396149973036736534),(1219,140754603188460),(1220,99516071190662),(1221,3383679),(1222,3137917),(1223,13614260143428863828028),(1224,11363464594523139842073),(1225,11363568183911840456729),(1226,17114833132),(1227,141295566454848),(1228,16980517093),(1229,13208364209916567396422),(1230,977380080823631924),(1231,977386677893398592),(1232,119302649348120),(1233,6641516985454590230580),(1234,119303454654488),(1235,972894631594729625),(1236,38388006967746293204910118),(1237,1544781406935744532),(1238,972865490979594373),(1239,141295700901952),(1240,1013397887357452360),(1241,106113677393944),(1242,17114833084),(1243,140204712665269),(1244,9224480046622218576019),(1245,1724931989905735712),(1246,17114833112),(1247,1855536379099480096),(1248,1445708813008764960),(1249,2941271),(1250,2548021),(1251,881516070503235676836121051156),(1252,3416405),(1253,213856219611140),(1254,1544935115525639784417962704266197088604507164733923033108),(1255,1860056472475123774),(1256,1589806406750928928),(1257,1391648023146627120),(1258,1720444885033402462),(1259,25692699239112873404039188),(1260,115465033918161135642271766),(1261,140754468945981),(1262,972894631594926281),(1263,76772693192765754466631752),(1264,1720444885033402430),(1265,29319919473864323226796064),(1266,14093884496543291547703),(1267,14093884498192558989367),(1268,3137857),(1269,38386973832963681350451225),(1270,38387453479834795660148768),(1271,16510623945),(1272,19647332212727234408218646),(1273,102266729513125),(1274,689132662241525788),(1275,12953534641),(1276,977380085454143540),(1277,972894631259349140),(1278,98966247743509),(1279,11363577185613537116185),(1280,16576921686),(1281,3137905),(1282,3023207),(1283,6715303975492518330420),(1284,1769655),(1285,1153060609002873020),(1286,26297162157928486757777430),(1287,125906699329714),(1288,3320765255823988736044),(1289,15101255873),(1290,118209782366343),(1291,123709555220663),(1292,103366241001619),(1293,117110606307475),(1294,117110136283270),(1295,100616522317956),(1296,110511657263252),(1297,1153060609606459549),(1298,1153060605445677230),(1299,14093884491596093440062),(1300,103366375415956),(1301,68916741666347340694356100),(1302,105015844151461),(1303,3416373),(1304,1153060609002676412),(1305,18135842874288826065534996),(1306,1535760461839237140),(1307,25692699239113973116993556),(1308,42540427780267195930884305626088489028),(1309,257522057164249056065618214932),(1310,130857387475127),(1311,1139510223473713300),(1312,3514709),(1313,17114833142),(1314,2089213),(1315,1134990675491332120),(1316,132504104501384),(1317,725165861937872960),(1318,88520954478620),(1319,3383655),(1320,1720444883154198590),(1321,1139532766213980314),(1322,1148518522441351303),(1323,15384967400829514850324),(1324,17114529985),(1325,314474553079809160784839688240),(1326,127005405282439),(1327,1720506457818644542),(1328,106115020202120),(1329,140754468921532),(1330,115465033918152339079282710),(1331,15033663573),(1332,1035951070067343445),(1333,1139511323186667668),(1334,7748516838692204112302059463409719),(1335,132504104517768),(1336,9371635123209427206198),(1337,215421214167891416914290016281),(1338,1860016886029533206),(1339,309521886228262385869476298788),(1340,1387176309222187028),(1341,16510525593),(1342,38388007008281438160666684),(1343,3121463),(1344,11437553318590417354790),(1345,1855518784765788192),(1346,1400667318371532822),(1347,38385793119740276106379296),(1348,13134568226422340083780),(1349,1112515016337727652),(1350,1400688211777126460),(1351,16510525641),(1352,33854018585810625662386222),(1353,2576143351784017104486727181410367),(1354,15503892633),(1355,3137879),(1356,1724930340168548422),(1357,1892568),(1358,3449161),(1359,257520848090832965900827885576),(1360,257520848090832965900962103304),(1361,9445881522749001547998),(1362,38387896201690914952200230),(1363,3320765255821304053764),(1364,9298240002969432588484),(1365,15906218120),(1366,9298240007366002647173),(1367,77682818994189795554140341),(1368,3481929),(1369,139100905971886),(1370,1855551774141546556),(1371,7822243731756700311687),(1372,1387141674270367780),(1373,178676679950412),(1374,7708197100478707265419444872511524),(1375,100617461989524),(1376,12618144956902162448454),(1377,2810165),(1378,99517816225964),(1379,11806488200064608370720),(1380,1139536614974398628),(1381,16980558017),(1382,2695449),(1383,279803768798001336046537932822),(1384,886458763938104537795170590758),(1385,1396149973036736550),(1386,139100905914525),(1387,2695479),(1388,99516339626118),(1389,129757741858885),(1390,3514711),(1391,2810167),(1392,1400671166997872710),(1393,846776246285156484),(1394,76169411045732989051043988),(1395,100617327837351),(1396,1139511323186667653),(1397,11437553318590417379366),(1398,9335160511064878760114),(1399,2097383),(1400,12987016787982039982112),(1401,1927574729066332182),(1402,8412616123095850721344),(1403,8855464076159572877366),(1404,1540282755446382662),(1405,125352715100269),(1406,19647332235247982129446932),(1407,1761493),(1408,257522661737839327822798422036),(1409,37783433354935644885319712),(1410,37783433354935644281241632),(1411,28412966863738020437475350),(1412,28412966809694825110355993),(1413,62870046267194771252543621),(1414,14020088513050473668653),(1415,1441249191900184608),(1416,3514697),(1417,63478344906699133715569547204308222012),(1418,7748194942241286616875219410231340),(1419,12987016787982039916561),(1420,6937193211099269804917620864696407),(1421,3121493),(1422,217707194990636),(1423,6287802011520490163807266352971780),(1424,10330505461644010881029),(1425,218254266122244),(1426,11364045576467592421401),(1427,1153027620096827559),(1428,1153054011731837009),(1429,77380550699847784177467564),(1430,8855464086055177527368),(1431,1134992876326625365),(1432,819740900598652982),(1433,139644487065687),(1434,16510541977),(1435,39879923114275134785994481107286286356),(1436,38385793097219529056239648),(1437,118761551708181),(1438,139100368904326),(1439,103366375415972),(1440,99517815898244),(1441,127006076666023),(1442,106389641590200916993515552),(1443,3547445),(1444,1067469673342738564),(1445,1067469673342738569),(1446,954848891298914388),(1447,99136086640987943144570948),(1448,1040441476293132342),(1449,117112149426308),(1450,940942028867007175288410374204),(1451,17248952384),(1452,217709342736460),(1453,19647258394216945212899336),(1454,106115557138606),(1455,103915996954781),(1456,1031448573777313925),(1457,7084401004151520624668),(1458,3023201),(1459,105559626096665),(1460,99136086627470547662479430),(1461,1157550457016516708),(1462,141304357945456),(1463,141295700902000),(1464,1261083214357930004),(1465,17249050750),(1466,1540278906014556182),(1467,2531609),(1468,1080949679992873045),(1469,102770058244436240212721684),(1470,10330415389651463372805),(1471,7379400237759766667285),(1472,8855139778500810186773),(1473,103366375415941),(1474,99517749108884),(1475,15503909017),(1476,16175079625),(1477,15503909077),(1478,1139510222534189209),(1479,1139543212849496240),(1480,981902380739747991),(1481,314474553079800153585719427120),(1482,17181712537),(1483,1400652473018236948),(1484,1031448573240713380),(1485,16510623897),(1486,118761551200325),(1487,19647258394216945212899348),(1488,127006949040254),(1489,38386863152510234679238678),(1490,13134568226422339821604),(1491,69823731201487537983512728),(1492,7748766872050519959116362566647870),(1493,13208364209916567248966),(1494,124825649627337670324174870),(1495,6715317487940734992405),(1496,14093884496544566927454),(1497,314470926191642825358326612016),(1498,1107991623890297013),(1499,140753998979285),(1500,16510755041),(1501,16175128801),(1502,127008962560166),(1503,1148549312122667180),(1504,9445746381770133455005),(1505,106115557081245),(1506,272378244514514778272773226518),(1507,7969898751339095335045),(1508,1107994922022486151),(1509,103366240018453),(1510,1144046262788087982),(1511,267426484283635815526437519368),(1512,38387490413869084560539692),(1513,124825428261900238379884582),(1514,12654934849062871531528),(1515,1071983720276615343),(1516,314474553079768617940953825316),(1517,38386973832966430800666646),(1518,7969808689242353901701),(1519,13171484235866900856880),(1520,1153027619761160349),(1521,108203546882508916916019270),(1522,10367556615365907464260),(1523,267426484283635822124312592404),(1524,5132058766046563214381729822515353),(1525,14020088513050473963580),(1526,1720480069539831902),(1527,127005338402961),(1528,1108012517093335079),(1529,108211478896886720403791879),(1530,13134969046789176180772),(1531,9445872513900143747260),(1532,8855473099851636269140),(1533,1035945576267300947),(1534,8855401035659521876039),(1535,1108012517093875847),(1536,9445881518900173889726),(1537,124807187701924),(1538,124806717800596),(1539,77380661420849018577494191),(1540,1153027618216861757),(1541,1040432131183132807),(1542,1144000075715813461),(1543,108202919607636519171989542),(1544,9298023808193663434908),(1545,1031423832416747653),(1546,1108016912255041711),(1547,51676314511671993340956571867518787609),(1548,1445725306757038142),(1549,314470925933311835585707646984),(1550,13208364209916567396390),(1551,1040435979809628310),(1552,257517220870620737397615394824),(1554,13208332683068834390054),(1555,314470925933311840535187865622),(1556,110511657263254),(1557,131949784834149),(1558,104465887043719),(1559,38387564200851427920691238),(1560,103366241173637),(1561,17181712585),(1562,9297978754048064987190),(1563,9298194926832661831741),(1564,30226466255621554296102916),(1565,135802303979668),(1566,127007083331719),(1567,15503990985),(1568,14315051745353585434628),(1569,3136320334185749331972),(1570,7221305374369186113955629134807062),(1571,99136086640987943144554504),(1572,9445881522749001416894),(1573,869298093987987519),(1574,9445881521099733065823),(1575,7969952812676565639318),(1576,61147003104704681136616215439278194764),(1577,1396163717401862163),(1578,1396149973036507155),(1579,1396161518378606614),(1580,972894631594729629),(1581,1544804499364626494),(1582,1823973793681547270),(1583,1909596069181636702),(1584,13208440776058035019846),(1585,3137817),(1586,14020097521898996146236),(1587,940910600596194861120471334972),(1588,37480832969667857997201452),(1589,4575296993367658446897),(1590,1139542110049312935),(1591,1396146124343336982),(1592,886453928013460644046087569431),(1593,7261894951168312449307894763348000),(1594,4605245458077011133855380658710488512095895556),(1595,886471457437845056170932953120),(1596,869298644079050780),(1597,3813541193581771697897370725007428),(1598,97927603484675491683147780),(1599,13134568226422474448964),(1600,14610258205025279508553),(1601,307036333451750000147088588804),(1602,2810220597991657756326784457124751847956340786),(1603,13134550210374361849933),(1604,13208337187768912502791),(1605,881490688558824550380616826948),(1606,115465402853049207104331808),(1607,14020088513049668231213),(1608,11806488233050628382752),(1609,124826203052176779900239909),(1610,7859258834688257720454),(1611,959366236432646278),(1612,1720444884026376251),(1613,972888033719287889),(1614,9076883578784056795311),(1615,9408947493957323702462),(1616,19647332235236435579551764),(1617,139104060145851),(1618,10367538587771379154952),(1619,99135754586070623149162501),(1620,959372835784401053),(1621,1860056473280430142),(1622,11006173193),(1623,77380587615855579202371772),(1624,1153027620096835647),(1625,118761551470739),(1626,9445872508951535780027),(1627,1108018014988058799),(1628,2941239),(1629,1616826354777866278),(1630,1824027674583752780),(1631,1783495277937418316),(1632,14430150804),(1633,1400689310483333182),(1634,1139543210634682525),(1635,111225787599528250737033264),(1636,9445602263833278390417),(1637,29319919473846178935898120),(1638,74357461301979076122427542),(1639,1135007168165748790),(1640,869294244891959444),(1642,38385793119740276307787798),(1643,972891882211819653),(1644,7969952822025031950483),(1645,1860056473280561214),(1646,1387190602873348146),(1647,633901773896397117542921576502),(1648,126452360945775),(1649,959366238379032733),(1650,17114734808),(1651,135804183290004),(1652,972894630990749853),(1653,1144046262788169902),(1654,15053002578593220976646),(1655,871608923411475773052359835680),(1656,10330505461644010897415),(1657,1576329145255452749),(1658,107599010100150317097787465),(1659,11437445232199360462895),(1660,51509674068472335329081600336944316420),(1661,13208337187768711651407),(1663,11806208974138261053457),(1664,1107989974220161199),(1665,140203706343650),(1666,14020088513050138124341),(1667,17181630617),(1668,12986944728737324990481),(1669,12986944728737324933137),(1670,846776247694631065),(1671,1724945734069534770),(1672,71949333525581994674392746974278770708),(1673,38388006967746293205024828),(1674,7969898762884168753285),(1675,139103321907353),(1676,1153060609606951141),(1677,12655038453846748414014),(1678,125907236061293),(1679,17114603673),(1680,29319919505398867809271830),(1681,1540298698834763798),(1682,13135149190774271000644),(1683,139104731463873),(1684,28412966877236173258014740),(1685,4990042280206309504225034221305990),(1686,8486475169636828758163),(1687,13208377720165357969481),(1688,106113677393948),(1689,972865490711117959),(1691,125907236200596),(1692,68623971428218807656865558221071826988),(1693,1085493419445756077),(1694,314470925933343368481962795070),(1696,129757876101316),(1697,9076770979996407218326),(1698,130857387728993),(1699,14093884491595489370191),(1700,3023169),(1701,1842020078028251140),(1702,272378244514564324466885181462),(1703,2109625644049759195788039638269977),(1704,14130714927699797540944),(1705,314473646385435442613838397520),(1706,2089153),(1707,16510542025),(1708,140204712902846),(1710,1031448024021876937),(1711,314470925933311835585707712529),(1713,1927610467892314174),(1714,1616862093402554430),(1715,1031423832416821381),(1716,13134590746619634556964),(1717,12617964804669589348377),(1718,1126026915805282482),(1719,1387141674270367764),(1720,1013431976446140576),(1721,118761551708293),(1722,10330415389651731947542),(1723,10330613566177009647636),(1724,26297272838392927807053849),(1725,103670074941846170930438166),(1726,139104999710901),(1727,25692699239116721896177684),(1728,972894630990553221),(1729,125906699329684),(1730,15680349512981572796484),(1731,11363577191111095369757),(1732,972888030699503764),(1733,1153060609606557853),(1734,8449581680389965119635),(1735,1544768760739938326),(1736,1950091627557437460),(1737,1139548159779184797),(1738,257522057164172478927826354196),(1739,1013416029299327124),(1740,122060220833942),(1741,36875853429412795251048468),(1742,720660063086346385),(1743,17181761752),(1744,12654849277920501211156),(1745,74770079342629),(1746,19647332235249081641074710),(1747,309504657153557798708773650454),(1748,15101264065),(1749,15101075609),(1750,122060220833927),(1751,1080994217999245484),(1752,93091900179186579986096153),(1753,16175079639),(1754,9076770979996205637767),(1755,10330505461644010897425),(1757,118211795853513),(1758,12987016787982039588881),(1759,972894631594533017),(1760,8892303534860459868296),(1761,68916594042844708615782553),(1762,1108016365720846471),(1763,11806208975238779346969),(1764,1031443076219478164),(1765,118761551200403),(1766,1153027619224322208),(1767,127008962543780),(1768,972891882211819673),(1769,11437553318590417354774),(1770,11437553318590417379350),(1771,93696436884977388666396697),(1772,1135039063399170237),(1773,15680241429891399680048),(1774,1761481),(1775,77682818994189795419816117),(1776,38387453493361538668937248),(1777,103367843513969610435739721),(1778,8006846303024618815652),(1779,25692699239097478362071048),(1780,11812503591),(1781,9445818463005751771311),(1782,15089544747482167164932),(1783,11806353092076257116189),(1784,127004599976071),(1785,9076798003793396162710),(1786,129757741736132),(1787,127005875273864),(1788,126035018141776923609833493),(1789,127005875388566),(1790,117110136406169),(1791,14295687321),(1792,314470925933356879280844906558),(1793,972888031169290390),(1794,1013420427815624854),(1795,125906363785364),(1796,8449626718586067517589),(1797,110512060006535),(1798,96718677692073663508422681),(1799,84628017489329076144701465),(1800,15237433991081509568534),(1801,1144046262788145329),(1802,1139536613296480409),(1803,103367843513969610435764303),(1804,9445872508952005894301),(1805,132506654728328),(1806,1040435979809603750),(1807,15503794329),(1808,224307687710798),(1809,38386715538020300621275180),(1810,1139514621720789020),(1811,886453928013460644046087569414),(1812,127008962560183),(1813,959367338091905181),(1814,79171347292193),(1815,83569393803297),(1816,1139540459775164573),(1817,1842018980395655174),(1818,123709689569481),(1819,15237433991081979469849),(1820,1153060609606541486),(1821,2793783),(1822,517280375533267470266346813816649917022214),(1823,959377232287211673),(1824,12027736547755672788998),(1825,945889557857517472536567668758),(1826,31133566520765789206003734),(1827,38387896219722907459764274),(1828,1540340480276619286),(1829,17114603721),(1830,9076883578784056729766),(1832,116010624778388),(1833,4686022490505305563183),(1834,11474446838077608960055),(1835,17114603735),(1837,17114775777),(1838,2089185),(1839,14093884498193632993367),(1840,16980385945),(1842,74357461319992925010313350),(1843,17181712597),(1844,140202028376257),(1845,1031448573509214404),(1846,140203907670242),(1847,1107989974488637606),(1849,972888025867018309),(1850,118761550553109),(1851,2941237),(1852,567612091587574696761397413998729885794310),(1853,37480021200333676290342940),(1854,7748752081750438496603893685411872),(1855,77380587633869977577595037),(1856,13245334269153927553118),(1857,110510717608068),(1858,224306882322510),(1859,8458606640825314068308624958464037),(1860,11363649242107861958661),(1861,1153060607526084765),(1862,1153060606586691772),(1863,12618036865012607426579),(1864,10470006869),(1865,1396149423549374502),(1866,141574580498294928820907316856844888473628),(1867,108202919607636519910301769),(1868,108202919607636520111628361),(1869,1324087980348203017),(1870,12617996332616565071891),(1871,100616321048711),(1872,255042852133805447216663412740),(1873,465523393665058907057361380230751223595012),(1874,4649011904371877331020),(1875,12618036865013211799574),(1876,107598567378292547061915721),(1877,37782068160772245918105604),(1878,93702598165064096694820870),(1879,500943498607654338646406914401270019358744),(1880,45640750174646680762785830),(1881,139652338819167),(1882,1148544911861473446),(1883,127004801384580),(1884,26296165952668867930267652),(1885,1008905833407086688),(1886,13577312602188096593959),(1887,314473646385412920766806753312),(1888,1720444884026613847),(1889,30830486416546749686530052),(1890,38386900045993434027507756),(1891,1950094376940568624),(1892,309521886228262374873621823536),(1893,124808865546388),(1894,1585320401457225760),(1895,107598382897339361951031332),(1896,135801900679222),(1897,14496350262),(1898,76775202125622708045914244),(1899,484580037182980160625842359096784976199724),(1900,1035903237687017488),(1901,1157541660789178452),(1902,1080990362929848399),(1903,1080983215097413656),(1904,16980517047),(1905,123323420545420914286247968),(1906,3763342978061292322820),(1907,191870819483724),(1908,1819483939358957574),(1910,18611017558423014092934938014148599854),(1911,1085451081401942040),(1912,9076870067982288863382),(1913,9372026980363983577262),(1914,110512731095193),(1915,1724914395572043808),(1916,2656412220204165152772),(1917,419242000554516129938307811400533802033158),(1918,3689546993467687772166),(1919,17180901430),(1920,2140065532221906542598),(1921,14093884489945752133694),(1922,14430052535),(1923,139104731537623),(1924,2576145827361938038853907807453232),(1925,111225344864159682557190192),(1926,7969714099905612628100),(1927,16576921702),(1928,28412966877248818111520788),(1929,99135754568063921825587268),(1930,1072180899670766655730818007062),(1931,110510717608070),(1932,11812520069),(1933,140754468831411),(1934,1071983718196265132),(1935,762601289559132622183368638470),(1936,247617931981227831982626873365),(1937,127008761372807),(1938,1783478785128718412),(1939,104465886970006),(1940,140200014872726),(1941,77078245480485829779841196),(1942,27203967239142594794635270),(1943,11437373172956055117849),(1944,71335072983978957992427717),(1945,130857387729079),(1946,963883583378350217),(1947,30830929165428868883472390),(1948,1324119320187691014),(1949,972865490711109768),(1950,14093884498193834369086),(1951,38388006967746293205024816),(1952,309519165997544756920166334510),(1953,108202919607636519171989555),(1954,99135754595085519656919108),(1955,15237433991081509568537),(1956,103367843486942513972305945),(1957,103374594950219900188172295),(1958,15385134050510213890067),(1959,12617996332616565317651),(1960,1035945575865442455),(1961,15033409621),(1962,1842007985816510510),(1963,124826276812127629019258942),(1964,97020982960991158001016894),(1965,11806353092076257017881),(1966,487338850070793248807416258908670512406598),(1967,135802303979684),(1968,171523084407756932165784153125587092013078),(1969,279808000370424894123485380652),(1970,2190757759251544663851217614970905),(1971,38387564200849228427763744),(1972,38387453493357689371549721),(1973,31243388764844918664180614128823929340817318248454),(1974,38388006967746290789048373),(1975,11437733496661043765301),(1976,7261360160768925103067105236926468),(1977,314473646016451012195346997273),(1978,15200626076827186176032),(1979,1387199398966370324),(1980,314474552969101674194794111049),(1981,888879336213870784220666568769),(1982,15384967400829514850329),(1983,267426484283635819374929559620),(1984,14647097629632178044934),(1985,34156176249234388490338350),(1986,19647258394216945212882952),(1987,38388006882169101775986713),(1988,314473646385412919117069566022),(1990,314473646385417427664969064521),(1991,314474553079777614144354091056),(1992,12544240880419607224340),(1993,421967249968925371922678417641454482661380),(1994,10330424396850718212115),(1995,6896266878942124277306173086023684),(1996,14093884496543895789647),(1997,126034243319974085320417305),(1998,12618144960200965808201),(1999,15053115173532513001548),(2000,107598235323386771133341701),(2001,1720444884026400827),(2002,8302034751047320469649),(2003,12617996332616766644249),(2004,1787976886391980036),(2005,1837537375027994705),(2006,123323420671532149682978848),(2007,1711436585125765173),(2008,14093884498193834369118),(2009,11806479219254303899693),(2010,123323420617480157860151328),(2011,13577312605488242360365),(2012,3763397025106856566790),(2013,30829637771730024722128902),(2014,12617964804669589348371),(2015,12101532538946816909380),(2016,1819524072808636460),(2017,13208422760010325221414),(2018,945894393560867997995703713830),(2019,13208337187768711503919),(2020,1012738319093439253095324467204),(2021,14020088513049668362285),(2022,29319661241972433906491396),(2023,1720513054888542302),(2024,115461750888651257893732446),(2025,1711436585125814331),(2026,106113677893728),(2027,14093884496544365289527),(2028,30225949715258441121996806),(2029,15053115190025522962517),(2030,15052948535947314143303),(2031,11363649248705133256724),(2032,1139511323186667673),(2033,27204041057644087159070738),(2034,9076838540037124972679),(2035,7241686824615851628154368192602137),(2036,3136297789245886709766),(2037,13577312604388730724423),(2038,1837538475210555468),(2039,123324527485173324740878398),(2040,139105066926284),(2041,138004548853956),(2042,900805693891321928),(2043,869283249036984348),(2044,14905261980171605827628),(2045,237713202851774116047855476780),(2046,8264843990133075779605),(2047,31133566489237843035340822),(2048,123708011634845),(2049,1153061705292939424),(2050,4649142509311162490958),(2051,125905893957768),(2052,628947897750357090495676924070),(2053,6715425574331791884309),(2054,1387176309222187044),(2057,900804047308128272),(2058,53175367061162214819954161126564052998),(2059,1819489987679658030),(2060,1013420429224943769),(2061,5756032705080064180249),(2062,911158025053409133867278262305),(2063,12617964804669790404615),(2064,13134550211474074664996),(2065,96218274398343),(2066,8855247886883912065045),(2067,8523328117690751656072),(2068,653666495295382317579649466372),(2069,12617964804669790674951),(2070,88520953921552),(2071,107599010140684363212816420),(2072,127008962543797),(2073,567522278901456974),(2074,10330320810210796642311),(2075,16174760113),(2076,83568588398613),(2077,123705863938112),(2078,140202833617053),(2079,125906699346101),(2080,628921902782724523979205836854),(2081,25691666153874806527926278),(2082,7139883598125530781495834702495808),(2083,6678405983748827086872),(2084,936859236700815495),(2085,815247201072816281),(2086,1932095923027591238),(2087,56494218272293882079912856748747276294),(2088,11363649248705133297709),(2090,127005875159187),(2091,1144000075715584085),(2092,250091091902885959773685170182),(2093,628950011267387356729242230805),(2094,132502896312455),(2095,1144046262251085974),(2096,1324114369768120326),(2097,83023128215684),(2099,1842018978516606982),(2100,56831393532343114407287293854401871892),(2101,123625209224417008475643910),(2102,83568722632727),(2103,14093884496544566591535),(2104,99135754459968184181252103),(2106,15385052988466640101453),(2107,46246947236024010383204373),(2108,11363685274753373192237),(2109,8195039380925048233427537897201717),(2110,103371607010043119480152086),(2111,945882908765622169971961856047),(2112,111225861386506744799559727),(2113,4612068867277875888132),(2114,4612068867280224821254),(2115,841837008782237374678699515910),(2116,257522661479593917990119702536),(2117,1153060609002873028),(2118,61146779985817827112745239792834363396),(2119,12101532529050809581636),(2120,63476925073653995207123740383540322310),(2122,15348159483824466067464),(2123,96218408689800),(2124,1144037459111157845),(2125,307039658661899810414820630556),(2127,74357461319975881103687815),(2128,1013396238090027156),(2129,38386973832974677137874966),(2130,93997672215712058747043860),(2131,1139543212245663908),(2132,9372053975570247237780),(2133,103366241058867),(2134,314456417236912330317714604052),(2135,255041945365640240355908722708),(2136,1008892086827352149),(2137,123155772317781),(2138,3992298914096982659733565599478089985911046148),(2140,9408879908622603362452),(2143,819740902477701174),(2144,69219342056131922356371588)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720998,get4 s2720998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23a447385d31ef1 0xed647588dd11c6 0x241223cc9c31d31 0x169c7bf453789de) (w 0x13543354831887e 0x123c23d818d1387 0x1744594418d80ce 0x2ca61ca8e99078e)) (q (w 0x1aac5af82110bc9 0x1d5471188a51032 0x35ac1c884fd09ce 0x239c787888b0ce2) (w 0x16942d985b11652 0xb24329846516aa 0x35aa40cc3690c02 0x223c49f8c23872a))) (q (q (w 0x1fec424881911d6 0x258c527898b1562 0x11fc3dd87c11482 0x22cc329846506d2) (w 0xa3405a8f5f0dbe 0x2cdc49e48198c86 0x2d5457b85a710ce 0x290442487c10ff6)) (q (w 0x219e232836908fe 0x23ac4a38b37127d 0xd2c4e6486790ce 0x219c46e890d121e) (w 0x1944033808f1032 0x2d47af82c90ca6 0xd2e0c68643051a 0xc5c1a081f9163d)))) (q (q (q (w 0x2b641b58af50062 0x228c23f868d05f6 0x1e143b689c912de 0x3a9c3e887c909fa) (w 0x222449a86710212 0x241c47289391276 0x206605a82c908ca 0x23b44718de31da5)) (q (w 0x221c611892c90cf 0x24fc1ca8744939b 0x219c4e684ef128e 0xda423f87bb12c6) (w 0x219e329865108ca 0x219c29bc5371219 0x2d440c834b09aa 0x19443298f5f051a))) (q (q (w 0x123c23d818d0c86 0x407a0c6c067011e 0xfa423f9067020e 0x1ff44b184151482) (w 0x159c27c84e70fea 0x21f42958af711d2 0xd2e1b4846511d6 0xfa2295c0d51115)) (q (w 0x1054520902b20d6 0x1ff427c84e712c6 0x1de449e902f0fea 0xda4232852b0212) (w 0x207c3bb90809033 0x139c69c8ec51316 0xb7c3fa895509f2 0x2f648178317059e))))) (q (q (q (q (w 0x1194446887f0b4e 0x2c8a433c67106d2 0x1fd43c689632056 0x18dc7c385630a36) (w 0xda423288fb190a 0x273643380cb0176 0x1054815906707d1 0x1fd427c84e712c6)) (q (w 0xda423289cd205e 0x40bc642486790ce 0x28ec3e086370ff6 0x2bbc371886708fe) (w 0xda403384651032 0x25140848f609033 0x19c40c8e5d1122 0x3af40df48198a5a))) (q (q (w 0x25543b6881f053e 0x16a421c85670ffe 0xe4428c873d07d2 0x35ac4a990670dea) (w 0x1de41b484652056 0x219e06580bb0212 0x255414d86370d85 0x1b0e3e887c90eda)) (q (w 0x28ec3e286371019 0xc5c361886708fe 0x2bbc72e8997128e 0x250c0848779127e) (w 0xda41a58819111e 0x644033808f08ca 0x1aaa1a5c52d031a 0x262c4158581052a)))) (q (q (q (w 0x174c6b487f5149e 0xf476146c38a9a 0x1db44b1829f1ad6 0x203608487ff0fea) (w 0x40ba40cc7650535 0x2ec065880d08fa 0x1846b5480d88ca 0x1c8c56e812f0262)) (q (w 0x1ff462240618212 0x1f0c1b880610ed6 0x146c406878d0e1a 0x1b8c47783171f0e) (w 0x19c4361890915de 0x420a386c10908ca 0x243a3e1c0bb0196 0x242c596870d1cba))) (q (q (w 0xd2c46e8881121a 0x6340c88067011e 0x3a9c54b89768697 0xe5c02b8bd48e1b) (w 0x2d7c1088ee52056 0xa7c14d82570516 0x20360848465182e 0x1aac02d85db1dc9)) (q (w 0x258c4c581312056 0x4243e287bb0e4a 0x2ee41a588ba90cf 0x13e42738c74939b) (w 0x41c05080cb0fea 0x15343bc8b010ac6 0xda4232887d11ce 0xc5c4068f868143)))))) (q (q (q (q (q (w 0x30ec45282fb11f2 0x2d406380bb0196 0x1aac79c82a0901b 0x16c41f48e230e7e) (w 0x159c1c885190b66 0x1fec8158d6b12a6 0x18dc3b689631316 0x28ec3e287bb0f82)) (q (w 0x3c3c338880d08fe 0x28429581090ef2 0xda4329819108ca 0x24fc08487788143) (w 0x64405088eb111e 0x20145f940a18ca6 0x146c42987c30f96 0xc5c2e88f870d56))) (q (q (w 0xbec81b88ef1656 0x31c61d889b05e6 0xa864868671016a 0x13f447782631135) (w 0x3f2413087b300c2 0xe6428c83e90e1e 0x4242328d6b12a6 0x3f5c477452b8ce2)) (q (w 0x139c2d9826317a2 0x13f42b0825f1136 0x2b744aa87ab10ae 0xdbc1b8852b0f92) (w 0x19c42a682a11476 0x2204486890f1212 0xd2c36f80a111ba 0x644033808f08ca)))) (q (q (q (w 0x194c328818d033e 0x19aa131c8bb139a 0x13540c6808f0142 0x19c23d848f04c6) (w 0x636328866a8143 0x28429b42a1921e 0x13bc49540a184c6 0x28613180a11272)) (q (w 0x5ac0f1872516e1 0x236c81b81910f8a 0xbf417a8b0108fe 0x364c63d8baf112e) (w 0x11943fb863d0c86 0x239c2a6887d06d2 0x28e2131c6db15de 0xbd605a8baf060e))) (q (q (w 0x1f045278ab11eb9 0xbd45f3847f0f76 0x15341ca826311d2 0x119436d8aef11ce) (w 0x1b64336426386d2 0x422409587bc85eb 0x23a476985731ece 0x26f4476851505ea)) (q (w 0x21f413184d511c6 0xda4232848f08f6 0x31c0b5886e84c7 0xa7c31988668697) (w 0x42418b8c550536 0x22f2295c7c50eda 0x159e36d853795de 0x21548158f031fd1))))) (q (q (q (q (w 0x3184404880715ba 0xe5423283170ba6 0x1af444840bf817e 0x21dc3fb888d017e) (w 0xc1c321864710fe 0x2d451c828d05fa 0x1b6c577836908ca 0x2fe2b383950a9a)) (q (w 0x180c37a88110b6d 0xf1c085801507ee 0x40ac7538e990796 0x7f44b18a4f1562) (w 0x11fc5f387bb0f82 0x119406a8191017e 0xe542a683690d0a 0xa3205fc0670ace))) (q (q (w 0x157c05a85a51e36 0x6444e4895508fe 0x4246b587790f92 0x159c2a68395017e) (w 0x2fe1b484650db6 0x13b406583971905 0x138423f83c71e26 0x1f243e689c91562)) (q (w 0x42428a843f12a6 0x24b44458941127a 0x3a5206ac36908ca 0x2cdc7b3843f02aa) (w 0xda44438891111a 0x180c742892e87ef 0xf1c74c9067081e 0x2ac4403847f0abe)))) (q (q (q (w 0x1f340dd89c912aa 0x4246b58fff0f92 0x3542a6839507ee 0x13544de82f51536) (w 0x11ec1b48263017e 0x19c0478465091e 0x208205fc0a10d0a 0x226c06acd93060e)) (q (w 0x1be2131c0b5018e 0xe741f489670d4a 0x56c26b851b0e36 0x11940b58f1112ea) (w 0xe642748ea487ef 0x103e0b58f1102b6 0x228a05fc0bf1165 0x35605a80c701aa))) (q (q (w 0x228c47b82c92159 0x1b6c6c98d7d0d36 0x31441e2813089d3 0x174c7c68ec10a36) (w 0x18f433787f7126e 0x1f44392868509d2 0x2b7442b87cd1046 0x1b6c57789351d4e)) (q (w 0x103c45143c58212 0x19ec4db8d9311ee 0x11fc1fc83c51276 0x3a9c3e489c90a5a) (w 0x42436d8aef126a 0x35321e2c0d508ca 0x174c1ca8f8d0c5e 0x24ec49b89350a2a))))))) (q (q (q (q (q (q (w 0x24ac4de82f51536 0x222408483c509aa 0x28405f890711ca 0x19c047848f08f6) (w 0x1bec5a5856c8143 0x69c2a8903115de 0x100c5dc85cc817f 0x15bc2b68643041a)) (q (w 0x69c602828d0522 0x15b40168b48878b 0x215479e44e98ade 0x21fc74b8317100e) (w 0x2244445888d0ba6 0x3a2b3c87d111e 0x146c28c8f2d0062 0x315423f8d6701c2))) (q (q (w 0x14ac4528f87214a 0x23e408484fd062e 0x239c49f8941127a 0x14ae05a855508ca) (w 0xc423f8e8f1e59 0x202400789c915ba 0x14646b380e11006 0x3e3444b8e970a36)) (q (w 0x23a433884fd0ba6 0x2d423288eb11da 0x16ce02981308b63 0x201c2c181b503be) (w 0x35ac3e887cd0e4a 0x14ac1ca85b10212 0x2d40d384650ace 0x159e11781da8a57)))) (q (q (q (w 0xa7c7c785b1836a 0x243c18b8109214a 0x23bc46e8881121a 0x1b8c29589091216) (w 0x300c5dc86670592 0x13a431f864b0a96 0x155472e83c5016a 0x2fe23d80bf034e)) (q (w 0x18fc32184e90519 0x135436d80be878b 0x69c1e2866b0cce 0x23c247847b0142) (w 0x6446f440a180ce 0x1b0c2c080bf845e 0x169c7bd831714b6 0x21fc33885d30a9a))) (q (q (w 0x223c448888b111a 0x35a2295c87d1112 0x79c0c886a58fea 0x2d405d80cb051a) (w 0x27c00741e788ca 0xf7c591806b00ea 0x2f9c3c6836306e2 0xe3c1ce839903ce)) (q (w 0xc342a686710ba6 0x239447688e915ee 0x19c29588bd11d6 0x30cc37186db08ca) (w 0x2e2426689ef0c86 0x23c0508e4b187e 0x19c42d386c2813f 0x97c6878c9883cf))))) (q (q (q (q (w 0x18cc355430d8cf2 0x1fd43b6898b0536 0x146c28c83fb0ffe 0x119418b830d1746) (w 0x8dc76246bd8212 0x200479f84f90372 0x3d7c16488c1062e 0xc5c18681091746)) (q (w 0x1b0e232854d0ba6 0x6e414f8cb91839 0xc5c36181910d7a 0x1af62e9854d0212) (w 0x200400781b51c15 0x226416480e101e6 0x64427e8f5f051a 0x22fc35e88fd03ce))) (q (q (w 0x27bc3218b8908ca 0x79e61986db0dc6 0x254c7e487df1fcd 0x6446b487f512c6) (w 0x2d405d80cb051a 0x1af62d3810908ca 0x3cc007806b2045 0x3d7c1468b5f01c2)) (q (w 0xe6481946c38c86 0x1fd44b18d6b12a6 0x22ac36181911ad2 0x1af45f3836f081e) (w 0x251c4a288ff0b4e 0x14b4232854d03ce 0x27bc3218b891c96 0x42461986db0dc6)))) (q (q (q (w 0xef40658fc883cf 0x27247ed87cb18aa 0x214c7c3876d0e4a 0x29b418b885910a2) (w 0x79c49d88f71272 0x14ac45e809f0212 0x2e2461986e30db6 0x23c2328e4b187e)) (q (w 0x37c204fc0a100ce 0x19c43c41e780d6 0x31b411181da881f 0x3014148806f1566) (w 0xfac1c683dc8a57 0x88c70986bd99d6 0x72c61e83ab0b2a 0x113482446c380d6))) (q (q (w 0xfc482383a7874e 0x33147458c3b071a 0xc1c4a786d90fee 0x99c4f947bd90ee) (w 0x2d7c406c28b0522 0x1843b58c549023 0x6440ef48218df2 0x26de7a5813290cf)) (q (w 0x3f224e6c09f1ea5 0xe6438349f38f92 0x230251cc5130866 0x13bc46049cd939a) (w 0x23e436a894094db 0x2864361800e9603 0x41d41f44b1f929e 0xa6c833892d0eca)))))) (q (q (q (q (q (w 0x95c3fb80310d86 0x30ec007851b0a32 0x253c50c8ba30516 0x3ff40848317060e) (w 0x1a8423d88e31256 0x3ba47e24b2d816a 0x1b0c47486f511ce 0x3c10887f70062)) (q (w 0x253c50c88111876 0x1a8423d8baf060e 0x4248514b49816a 0x215c4048b491697) (w 0x32c5968515024a 0xc1c58f41258176 0xdc01e8968963f 0x5ac6bc84fb1e6e))) (q (q (w 0x194c3fb8b1f1142 0x4241db847b125a 0xdbc1fe8be689f7 0xd2c1b883f692d3) (w 0x13ec2a689690e8e 0xc5c350868508ca 0x2e8c28d85191256 0xfde4718109062e)) (q (w 0x13ee32987f70d85 0xf7439f838f1c4d 0x31dc1b1842d1d0a 0x201c3f0847f0a66) (w 0x1f243e689631392 0x31a47e08d3892d3 0x28ec5f387bb032e 0x3a8c3aa837108fe)))) (q (q (q (w 0x145427689691c2e 0x15340bc846509c2 0x1ac27d88e7032f 0x253c50c800f0062) (w 0x23942788897060e 0x3c44350868508f6 0x4941fb851502f2 0x250451c8e84824b)) (q (w 0xc427d8b6f20ce 0x286461d800f0cce 0x31c4558307129e 0x2914342847b016a) (w 0xc440a643f782f2 0x2c8c41082610de6 0x253c50c800f0062 0x3c94395870f060e))) (q (q (w 0x13b41b88e851156 0x1384289871b09e2 0xfdc7888d7710de 0x23b4499810902f2) (w 0xedc23281251276 0x18f46be4125948a 0xfde531866684c3 0x22c4379c2fd0dba)) (q (w 0x27c20789cd024a 0x27e0508067011e 0x4962b6837b1bb1 0x2e2431f8f5f0ade) (w 0x1bea207c1a713de 0x34dc602886f87ae 0x25a6333866b034e 0x27362a8886f2061))))) (q (q (q (q (w 0x2cb62eb81b90b01 0x221a5a4c5ad1e81 0x103c4478b7189de 0xa3432189689773) (w 0x2d7c8554969834e 0x77c0da81c3053a 0x384079800f00d6 0x42485284fd1142)) (q (w 0x305e05a893111c6 0x69c2078969199e 0x327c37d4c238aaa 0x3c14f806b061e) (w 0x38407985d10afa 0x13c429788a918a2 0x1944333850d0aaa 0x250c4e684ed127e))) (q (q (w 0x19442cc866b0cce 0x144c28789671046 0x56c38d8721128e 0x35dc85184ef1e22) (w 0x305c0bc8c230212 0x103c0d385551772 0x42c24e6c969016a 0x1ac03a800f01c2)) (q (w 0x2ee649888f50dca 0x1b944a78a191d05 0x13c447e8c791152 0x25a44e68bb909de) (w 0x284033808f081e 0x1b6c61946e5813e 0x411c278888692d3 0x23d24e6c00f106a)))) (q (q (q (w 0xb2417e88a1215a 0x20d414480b501c2 0x24cc007810904d2 0x3a5dcc1a711c6) (w 0x38444b4c17906a 0x3844554c23801e 0x308c08490a3001e 0x2262622c4f11847)) (q (w 0x13c43798e2515c6 0x27345dc8c17188a 0x2914035807512d2 0x28404f86e5027a) (w 0x19e4568067011e 0x231a050cd49068d 0x2bca372c8950602 0x35e40308821007a))) (q (q (w 0xfa43a3870f02d6 0x11941b7837108fa 0x3af477240618212 0x20867a581308e1f) (w 0x4ca44ac03d053d 0x2b8e02e82390d1e 0x2f52579c233068d 0x35aa63ad02b072e)) (q (w 0x32940994bd597aa 0x31e61158e3898ef 0x2b8a63dcab10799 0x215c5d44ae382ea) (w 0x12543e68add100e 0x2ea61cc851b0bbe 0x23a4642c4d11049 0x329616288e3193f)))))))) (q (q (q (q (q (q (q (w 0x199a662c18917c1 0x182669c1a7078a 0x5ac85740618a32 0x343e72e894099fb) (w 0x34d60f88b431c99 0x1db44038f430535 0x34fe75387d10f9a 0x3564421830f0ba2)) (q (w 0x272474348438ca2 0x119475387790f92 0x158a6a4c54d06d2 0x25543d5847f04ee) (w 0x40ac84342779392 0x1dac28d89c915ba 0xc5c14d8ba30eca 0x66451b4d5b84b2))) (q (q (w 0xfa45918e331ac3 0x35f627384f90f1a 0xe444f38a9715f1 0x4346be8a978a36) (w 0x3f247104db98216 0x324c4a9825d0a36 0x2f9c3e487bb0332 0x119413b847f1476)) (q (w 0x324e066854d0ce2 0x25bc141855d1a09 0xb6c3e887c9168e 0x146c01b8f369bc7) (w 0x1f2409889530932 0x356a6f4c4650e3a 0x11946dc4d5b88ca 0xc6483f4db986d2)))) (q (q (q (w 0xa0c7ef81990fde 0x1df442887c5168e 0x3aaa6f8c47f14ae 0x11fc7f583970182) (w 0x258c3df88230932 0x66441f8845108e 0x13e41b48a7717d6 0x3aaa53bc4650b4e)) (q (w 0x207c24c8feb072e 0x34c3fa895512c6 0x18bc5f3855f0182 0x11941b484f914ee) (w 0x3fac8194a778b4e 0x258c411849912a6 0x382e13e87570eba 0xf406080d32119))) (q (q (w 0xa7413e84990a9a 0x2d1c4b1882b1046 0x212c41f88470eda 0x9642d3846517d6) (w 0x254c7f58ffa9c2f 0x207c14d90510932 0x25543b68b4712c6 0x157c27c87ff0fea)) (q (w 0x18bc12c85a708ca 0xb6c53b8e170ce6 0x254c7f58ea49c73 0x393e4b188230932) (w 0x11f413e87570eba 0x385c3398e3906de 0x169c16d846514ee 0x2c445b44e3984b2))))) (q (q (q (q (w 0x35f43fe84310722 0x169c23283690abe 0x20fc72788469cb3 0x18cc7054e4f88ca) (w 0xb6c2328e4f1a0a 0x19c27384f9019a 0xfa42ee86129c17 0x6543f78d4b0466)) (q (w 0x1d845a388230332 0x1776083884b108e 0x398e45581832081 0x50c07f8a771361) (w 0x13442968067149a 0x26c603382db09fa 0x1252738c2332101 0x1fbc7628a110736))) (q (q (w 0xe6e13e825b1ce2 0x9640cc83691cc6 0x1d8423f8fdf09ce 0x26c405a84f904fa) (w 0x2d1c4b187bf1046 0x212c41f8845108e 0x22fc2d38beb09fa 0x19c16d852d08ca)) (q (w 0x50c05a8be69363 0x26b48208a7106d2 0x43472c89de935b 0x26b471c80ff0216) (w 0x169c27e88ab0306 0x26c43178671128a 0x14b4033846509a2 0x26c602b8130935b)))) (q (q (q (w 0x3e6c6f8871d020e 0x37a24efc46506d2 0x139c27c8a571926 0xf7c39185b294e3) (w 0x1264141838f0ebe 0x29c41b18de30aba 0xb6c33889df08ca 0x29c632b89ee8b67)) (q (w 0x242c26685b30e06 0x1b4c4a2867113be 0x16ce36f806705b6 0x37a44a98fc91f3d) (w 0x1784781470388ca 0x1fbc1f4893d061e 0x41c6a5905f0552 0x97432b870301fe))) (q (q (w 0x344413e88e904ae 0x6545a389631316 0x20fc4b781910332 0x16cc34687611096) (w 0x19c427c84e713be 0x9cc8128945111a 0xb6c36f86d3066e 0xe5c83845b380ce)) (q (w 0xda453b8db92086 0x2fac0668845153a 0x434772470385b6 0x19a3f7ca811eda) (w 0x177472749dfa072 0x139c1b8839b1122 0x277c27c847f1fbe 0x2d1c4b187bf1046)))))) (q (q (q (q (q (w 0x212c41f8845108e 0x169c16d846517d6 0x3fac63845dd80ce 0x417c3c687391282) (w 0x2c8c3768a4f1046 0x1d5c3ae837111da 0x3fc0848103020e 0x334705827d17ce)) (q (w 0x18cc31786711122 0x26b42d985a70bba 0x1b7c369852d08ca 0x3cba2d9c06705b6) (w 0x177618b895f138a 0x1d764a2888d11d2 0x1c0c12c87ef1c2d 0x9cc06080d32016))) (q (q (w 0x208c738884b0eda 0xb6c3388beb108e 0xe6a381c5a700ce 0x1d847ef84e70332) (w 0x258c411870309f2 0x212c41f8847168e 0xb6c232867117d6 0x1c21cdc5a700ce)) (q (w 0x13440a390a101b6 0x16cc46047038306 0x1d862e885948b67 0x31823dfc1c90495) (w 0x9d43dd47ef872a 0x353213ac47f1476 0xfa24d6c51b0732 0x2d2468249c59a96)))) (q (q (q (w 0xc64189851b12de 0x3a9c3868f8d0f92 0x1814682470d8ce2 0x4248528f2e93bf) (w 0x16ce2d988ba9927 0x34451081831155 0x1340074d11816a 0x34141b18d1c9bc7)) (q (w 0x347616d896f1efa 0x1f443e48b471eee 0x2f12727c0cd05b6 0x10c43019087006a) (w 0x341423e83c70796 0x1f244b789c9072a 0x119475387cd1562 0x2f166978f2c8c07))) (q (q (w 0x1dba731c97f04f9 0x1eac56e8b591d4e 0x1dac1b2851b0a32 0xa6c6ad8ba30eca) (w 0xc5c338825908ca 0x201c69790868edf 0x1f3431781bb1392 0x3a9c3018a0d0f92)) (q (w 0x356e12c8465072a 0x19cc0dd88071789 0x356c50687cd0c5e 0x11941ca8ea70c06) (w 0x3a92301c0c104b2 0x258c24c89530722 0x9f427c84e70eae 0x2d1c80a4bc588ca))))) (q (q (q (q (w 0x139c7964d5b8f0a 0x2a5c6ad87c5210e 0xc5c3b7810d0216 0x1dbe12c82db08ca) (w 0x9f42a78bf31c65 0x13e44038add0eaa 0x14645178fdb0f56 0x1d943b4876b0a36)) (q (w 0x19c418b829b1746 0x3a1e12c82db08ca 0x258c3918a410779 0x257c1dec7570ebe) (w 0x39960e48e649d2b 0x1c32761c6570aa2 0x3ba64458f8d0a32 0x3fc3388e4f20f9))) (q (q (w 0x21e403388b308ca 0x22ba775ca0909a2 0x19c7758f1b9d0e 0x343a775c0ff0aaa) (w 0x644753856d0aa2 0x169434382831c9e 0x14b42328e0b077a 0x19c06682db0aaa)) (q (w 0x3fc50484d11122 0x134454d4d0f921e 0x180c44889411e73 0x23b412c8bc5019a) (w 0x3bac4a2890f1a1e 0x3fc03382db0a5a 0x11fc58d8d048c07 0x15bc2b683630b4a)))) (q (q (q (w 0x295c38e81309637 0x36825e2c01d002a 0xfa45e28fc91872 0x154447385d3135a) (w 0x18dc12e81911636 0x13e4273827d0506 0x343e43e900b077a 0x3fc03385551e35)) (q (w 0x180c2668a091186 0x22343df8ee88c07 0x2a9a6d0c671091e 0xe441cb825d178a) (w 0x139c24c827d0506 0x33472783bd09f2 0xb6c2aa84651b42 0x2f16459867100ce))) (q (q (w 0x13e442a875520f5 0x200c403878512de 0x410c01c85851016 0xe547c6851b0a32) (w 0x40943df888b0ba6 0x19c139848f019a 0xf3a6d0c6710526 0x146c30581291e5a)) (q (w 0x254435583410686 0x214432582a9061e 0x347458d877d0f3e 0xb6c273867108ca) (w 0x336a305c1070206 0xa0c7938757061e 0x22f40c881a30ba6 0x21e445f87bf0c16))))))) (q (q (q (q (q (q (w 0x19c16d848f1b42 0x2f1445986710cae 0x28244f784d11186 0x182e36f86d30cae) (w 0x36e06d80e71e19 0x225c073d0a10306 0x2f16268876f09fa 0x23744858f6d1211)) (q (w 0x60c7b690be99b7 0x336c70288bf117a 0x19c2688a9b178a 0x154458d4bc58aaa) (w 0x1c3414188e70322 0xb6c2aa8465077a 0x4252386c4e70ce2 0x3cb45918f7d00b6))) (q (q (w 0xe547c6851b0f1a 0x336e273867105b6 0x1d7c20a8a410d99 0x2c6c0c882830eae) (w 0x41c66d88e70aa2 0x402c273870d0206 0x9cc232876f10fa 0x19c403382db0aaa)) (q (w 0x11947438d0e8e1b 0x19c416d855504e6 0x38cc3d487b09637 0xc5c7b6810d1ab6) (w 0x1194060900b04b2 0x1ec633882db04e6 0x212c42c877d1625 0x42c13e8d5b145e)))) (q (q (q (w 0xb6c12c8317021a 0x1ec44578b138ce2 0x2f143ae870d1636 0x1c3603382db0aaa) (w 0x1d7606681091d29 0x13f445587031122 0x180c305870d11da 0x16cc2aa806705b6)) (q (w 0x16ce46086df0da6 0x24ba305c63f0add 0x1c0e471892b1c72 0x1a322d9c5b31ea5) (w 0x25bc3d5827b0aae 0x36e44824557945e 0x8bc0da81e100f6 0x1d941a08a810536))) (q (q (w 0x19c418b85570efa 0x238c495893304b2 0x25ca58dc2db08ca 0x7246fd82a50d72) (w 0xe443cf8b68978b 0x18bc6be85570862 0xb6c2328e5906d2 0x26947014cdb84b2)) (q (w 0x13f45268cdb120a 0x24bc381810b021a 0x48c03388e31256 0x336e6b28c1c8e07) (w 0x35a2687c4112065 0x11e44a44d1d8322 0x35965e4800e88f3 0x28322d9c5b31181))))) (q (q (q (q (w 0x31d61cb8c75006a 0x3c94789896512a5 0x34c7198b231d0a 0x25224b2c4ed0182) (w 0x35f623283691356 0x1c6c4e489631ed5 0x65c02981350e3a 0x41c23284e109da)) (q (w 0x19c06685151a52 0x14c83b419782f2 0x45476188bc9b43 0x742701c65702c6) (w 0x38160f181df043e 0xa7271ccd5b10b1 0x1d2c7424e4f836a 0x1db416b82cb19ee))) (q (q (w 0x42c08687d11ab6 0xc5c5ed87451752 0xe54033825908ca 0x22e437188b09cb3) (w 0xb1c71186aa9d2b 0x146441f84f910ae 0xe545d68add0a36 0x11942e98ea71f1a)) (q (w 0xa5c3554ee98ce2 0x1eec527898b0b0a 0x14640858f2d08fe 0x3e341ca8ee90a36) (w 0x3bae33884650ba6 0x1f022d9c5b31d29 0x3bac84390771b0a 0x1464085810d1e5a)))) (q (q (q (w 0x3e341ca8ee90a36 0x28426c2c67108ca 0x385c1de4e958bb2 0x284270bc0cd12be) (w 0x26b4775c4f909ce 0x19c472985d30a9a 0x27fc2ac847e9e1b 0x37a451789c90f56)) (q (w 0x119478684f909ce 0xb941698259019a 0x37a633881091c2e 0x404a18fc219063d) (w 0x22f270bc1411442 0x13bc2d94f0d8f7e 0x18bc20d45b39182 0x106e7c683951292))) (q (q (w 0x39ba78dc5d30a2a 0x1d921a6c9f7069a 0x1194743829b0aae 0xc5c12c867105b6) (w 0x36e66dc876e8aaf 0xda46a486870abd 0x3a9c3e489550a9a 0x8e47c24e6f88ca)) (q (w 0x3992743c17500ba 0x1bc41a14e658cae 0x3c9e08485568de3 0xef27a0c5b30589) (w 0x3d0e4af8d7f06d2 0x254a22dc4cd08b5 0x1d5c4b18d6b1a1e 0x3342328f429a1f)))))) (q (q (q (q (q (w 0x21e27a1c10904b2 0x3d0c4574f5d990a 0x258c2868fa69ec3 0x257c459875708b6) (w 0x22c416d8f61115e 0x16cc0338f5d1e82 0x383c5bb895e88b7 0x19c16d8f41115e)) (q (w 0x116c0b38f5d1162 0x2ca42d28be688b7 0x116c4604f6b8a9a 0x3df668f887888b7) (w 0x1ec27c2c5b31729 0x224443e85570736 0x2c4a3d8c067111a 0x21f43d885570736))) (q (q (w 0x19c7c2888d1122 0x36845e745579efa 0x2e5443f47b197ce 0x116c2d98f410aae) (w 0x42445745579182 0xe6c2d38e0b1627 0xe6e091852d117e 0x2f3e03382db1ec1)) (q (w 0xcd447686030e19 0x1d7447288dd099a 0x19c16d839b179e 0x4242328d0e8737) (w 0x155c1cd88b08c07 0x3a621cdcf4108b6 0xe6c460445b8ba6 0x22cc2c688788737)))) (q (q (q (w 0x9dc52784da8aaf 0x42243cf879d19e6 0x41dc3ef80530796 0x36e40868d7f1c66) (w 0xe5412c854d01fe 0x238c49683691cde 0xb6c2328887120a 0x2dc226dc4ef00ce)) (q (w 0x16cc26d870d8b1a 0x29dc07f870289b7 0x2c6c3508659125e 0x19c16d8887120a) (w 0x136c38684ef0aaa 0x1dbc49944db8b66 0x163433389050ca2 0x199a381c88711c6))) (q (q (w 0x13bc381470d8ca2 0x136e03385b309b6 0x238c793860312bd 0x19c16d84db09de) (w 0xc7a26dcf410736 0x1c0e14e831f85ca 0xe6c26d84ef11e9 0x8ac595439b9182)) (q (w 0xd8417f8bc309b7 0x42c419b8a4b06be 0x308217fc55504a2 0x365c0a380b500a6) (w 0x119443c84d10316 0x39bc07f839506d2 0xda43d8476f8a6e 0x169c17f892e8f63))))) (q (q (q (q (w 0x3fc3b788870f62 0x153423283951cde 0x3fc4a942ff8a6e 0x26942d9866c8a6f) (w 0xe6c2d9806705fe 0x1cec79242ff89de 0x1ec62c688b28edf 0x2f041af81eb09b5)) (q (w 0x2bbc45244db8312 0x136c7b587df89fa 0x11ec128866d09aa 0xedc0918555091e) (w 0x1f0455887bb149e 0x334232836908fe 0x15346158be69497 0x29de066846506d2))) (q (q (w 0xd6c1878f2f115d 0x3c640d942f185e2 0xd7c0f582251b9a 0x62417889f71782) (w 0x1f143b687df04e6 0x3cbc381895e85e3 0x2d1c3b682590212 0x13f436b47038f8a)) (q (w 0x119423f870311da 0xbc236bc067019a 0x29dc33684d5058a 0xedc1b4847f1496) (w 0x16cc232848f08f6 0x33409185550736 0xbe2178c06705fe 0x136e128890509b6)))) (q (q (q (w 0x7243f983d503c1 0x136c61988b88e07 0xbc42aa839b0b66 0x1f7e80082f889b7) (w 0xbe2525cde91215 0x2374525890f207a 0xe6c03389050fbe 0xbe626d82f105fe)) (q (w 0x383a3efcde9125d 0x400c41581670e36 0x27fc16485590d12 0x180c49986d712be) (w 0xb1447182590fbe 0xbc426d82f91866 0xe6c19b85b308ca 0xbc6277806705fe))) (q (q (w 0xbe64958c851111 0x22e217fc1910501 0x36ac49944db9eba 0x163448345599122) (w 0x1b5e2cc88c28c07 0x136a301c6031111 0x3fc6c247df89de 0x24bc1da892d1dd2)) (q (w 0x2bbc43c83b71b56 0x16cc1cd82c50fbe 0x269433643b580ce 0x199c32885588fbf) (w 0xe6c2d987df076a 0x34c41ad43b589de 0xb241738559861e 0x4248528f430536))))))))) (q (q (q (q (q (q (q (q (w 0x32c47974a4b84b2 0x3cba53bd0a50592 0x429416482e70ab2 0xb1452588ae8ab3) (w 0x334178839b0b66 0x241a525c067076a 0x1d7258dc92b1866 0x29de066810914ee)) (q (w 0x2dc64718c3311b9 0x2dc408485590eb9 0xe6c2d98a4b058a 0x19c1da80cd05e2) (w 0xc3c0b3835a85e3 0x230427782f08737 0xed61ce8ea085e3 0xd1a2acc38f0ec1))) (q (q (w 0x20462345b39d5e 0x1d7600a83ca8103 0x1f0416b8ab112e2 0x96451b847f1afe) (w 0x262c39c90908ec3 0xdac3ab86ed12ce 0xc5c12c8a3704fe 0x1d240ca83fa92e3)) (q (w 0x201c3aa8679165a 0x13b427089550f56 0x254c4d687c90f9a 0x153412c851508ca) (w 0x19dc85a4a4b8ba6 0x1eac3e588051d12 0x21444298b4720ea 0x14542328a2710b2)))) (q (q (q (w 0x292c085854d04b2 0x3e5c00e847e9497 0x2f0651789c904fe 0x38741358bbf12e5) (w 0x5ec11c8346977f 0x5343938730979f 0xb5c165819d09c2 0x9fc001810b014a)) (q (w 0x9645178bc104fa 0xfa2001c46509e2 0x16ca052ce330872 0x1e1441182330bb6) (w 0x2a9442c88551dca 0x2c8c396831713ca 0x1d944289090829b 0xfd435186108b67))) (q (q (w 0xfa416b87ab0a0e 0x38cc80a8f211026 0x2b743bd902b0932 0x1da43b589671046) (w 0xbc434284650536 0x146428d831704b2 0x1c9e03380c1145e 0x1cb61e387a10c21)) (q (w 0x1eac1fe83f50d46 0x38cc79687a907d2 0x1194393810d0926 0x30428c851b04b2) (w 0xfd439646a380ce 0x38cc79683e907fa 0xe542e98d3f021a 0x19c23280c10d46))))) (q (q (q (q (w 0x1a8e28c851b062e 0x1a8c23f83650e8d 0xbc434284651392 0x1d82351c5190a36) (w 0x124c79683c7014a 0x1f2414d8c532056 0x146435187650f3e 0x19c12c84650a36)) (q (w 0x208c75e40a5862e 0x2bac8488ee510aa 0x1a8e3768739062e 0x208c1e790290c31) (w 0xfd435187691562 0x96473c83e907fa 0x34c4e587091c66 0xe4457086a28e4f))) (q (q (w 0x43423287270862 0x34c18b8ba30216 0x1ce433b85b300ce 0x96406986ed029a) (w 0x2e8c085810d00ce 0x53623283171a7a 0xa6c13e833b0a65 0x258c3b68b470fc2)) (q (w 0x16ce12c89530fa2 0x9f413f82d70339 0x1cb62708fe28e4f 0x27246c3909b08fd) (w 0xdbc82c47a9945e 0x126400e8374954b 0x2b746c3827f08fe 0x1d943b58a2f1392)))) (q (q (q (w 0xdd612c84650536 0x7c2570c3711ac1 0xd02610c2490482 0x1e144aa85b704f2) (w 0x216442881e50426 0x3a145d490911dca 0x1a142328aeb09da 0x38cc409831705e2)) (q (w 0x428c08686ed0e72 0x9e603380c101a6 0x21643a284ed1fdd 0x16de3b5876d15ba) (w 0x434719831704f2 0x254a13cc0672146 0x27045e74c2b9b1e 0x42424e0c44502f6))) (q (q (w 0x262c3a286af0afa 0x1bb4575873912c6 0x1f143dd81990eda 0xc5c232847f146e) (w 0x2f3e851810b021a 0xcec3a584e11f69 0x9d46f84cb185ae 0x97455286370c66)) (q (w 0x11fc1b88fcc84eb 0x8cc30c4aa588ca 0x1e247e08e4699e7 0xdc437a83691fbe) (w 0x3a247e6478988fe 0x33455287c5168e 0x157467987489a1f 0x1d6423f86f50596)))))) (q (q (q (q (q (w 0x208c7ef8e8904fa 0x1f8c3f38b471392 0x343c21985330fda 0x40c0bc80cd08ca) (w 0x10f437b4cf3820e 0x5c7ec8d4b092a 0x206237bc1070206 0x146c28c83170f52)) (q (w 0x283240cc25908ca 0x5326b0c1bb073a 0xf1a0a6c06701a2 0x36164b283cf006e) (w 0x1a8a13cc47d04f1 0x10f42ec8f030ece 0xc5c03384e11d0a 0xc447fc4d8f8df2))) (q (q (w 0x146418b83749b2f 0x368611f8a2486eb 0x19bc1648e3913c9 0xc5c12c8d191416) (w 0x2b5481b8dea9417 0x40dc21042f785ee 0xbde2dd82f7196a 0x176421989bb0d51)) (q (w 0x1384679863304ea 0x1454694810708ca 0xa0a13ac0cd02f2 0x28bc4e48a57209e) (w 0x32d61a4877d0843 0x17141bd8ff30d2d 0x1f445a3895e99e7 0x3c444a98c2b0676)))) (q (q (q (w 0xcee0848259019a 0x5ac6c38b771c1d 0x7ec1764db984b2 0x22e26e6c2b105db) (w 0x37ae1788de98db6 0xfd411c805f079d 0x208c1f48709081a 0x1da471989cb1562)) (q (w 0x1a142328dd518ea 0x96428c851b05e2 0x2941b480d30182 0xdd263ac06701a2) (w 0x206608483759032 0xbc46f586c91665 0xbc436c88be9c17 0x2da41cb89649c1f))) (q (q (w 0x2596459843f06d2 0x3c6c45d8e030281 0x22cc4b2807702fe 0x195c0b1889310be) (w 0x34405a8465091e 0x2c5c3e68ab100ce 0x254c70789630fc2 0x21e44578deb1c16)) (q (w 0x10fc23e8d8492cb 0x22648228a2111de 0x1f844b2887f11f6 0x254c3e689631562) (w 0x37ac17886d90dba 0x19c06880b51c16 0x22cc78d8f0c92cb 0x36160b18b69891e))))) (q (q (q (q (w 0x22bc07f84650cae 0x222c3df900a9c73 0x201c42b8fc51c72 0xe424a87cd15ba) (w 0x123c45f90430076 0x1b64364827308ca 0x19c7058deb05e2 0x22ea01dc96501fe)) (q (w 0x22cc78d83691c06 0x58c5b48465091e 0x222a4b2c65708ca 0x220426a8f1b1536) (w 0x259443c4b69891e 0xbc43648e0f115e 0x1f244e4847f1bd6 0xec2328e0b12a6))) (q (q (w 0x1b242328d848077 0x259632b8deb05e2 0x111411c85fb162d 0x22bc4b288789b0b) (w 0x3fc17886d9117e 0xbc436488c30076 0x1db46ea88b08077 0xbc436e89530fa2)) (q (w 0x2596033803b1c16 0x10fc78d85b70d45 0x4340858e3308ca 0xc5c6f58e0b12ca) (w 0x385c03380d30076 0x270481680ff016a 0x13c418b8e0b1c1e 0x16de01d89651bd6)))) (q (q (q (w 0x35fc04082d71df9 0x3c6c4b88259179e 0x382c0858e0f1bd6 0xec4b2810d0b6e) (w 0x363a2dbc46500ce 0x3c6c2db86a386d6 0x4347058deb08ca 0x383c01d89650216)) (q (w 0x292c5e088508b6f 0xc5c12c8465144e 0x30a42db88b29497 0x382c70789c1205a) (w 0x37ac278896501fe 0xee43c803b062e 0x6443b68f6f03bd 0x16de23f8a370f8a))) (q (q (w 0x2f046a2885114bd 0xec45849659112 0x3a1201dc2f10dba 0x5455886f91e26) (w 0x11fc51b80810f82 0x16cc085810d08ca 0xec4614081887e 0x1b3201dc2f10d92)) (q (w 0x1f8c3f089c9082a 0x1194270843f0a66 0x3f140de8a268b67 0x10f4219873f1e6e) (w 0x1f8c3a285331d9a 0x27244b18a4f1316 0xc6465841bd8f76 0x1fb416588610d9b))))))) (q (q (q (q (q (q (w 0x1c942108bc11316 0x5c09a871d0e36 0x9d40de847f1f2e 0x16cc23284e10676) (w 0x34a408181071c1e 0x382c01d80cd02f2 0x1b2446180671bd6 0x1b74458403b85e2)) (q (w 0x21f201dc2f10076 0x24b20dec8e3193e 0x9d6577866d09a2 0x16ce65b8ad5195d) (w 0x223443b888b0ca6 0x1264753838f04ea 0x11946ea876b15ba 0x33416281bd01a2))) (q (q (w 0x50c26888b894bf 0x21e406880b5149a 0xec52f8c9f81fe 0x19c066851505e2) (w 0x32be17a890a94bf 0x297c4d288790b1a 0x19c066803b05e2 0x345c4964a5f8a2a)) (q (w 0x10e43a34d1791ce 0x151a3a3c79d078e 0x314421688b909a2 0x201c22d874706ca) (w 0x3a9c5d687cd103a 0x146c286868508ca 0x19c0688a4d0a32 0x345c1ca8a5f0ba6)))) (q (q (q (w 0xbc428a803b15de 0x21b411c8c1a86cb 0x41dc01984d100ee 0xd9407f80070286) (w 0xbc45268aef1a2e 0x34406680b50076 0x297c28a806701a6 0xd94162900a86cb)) (q (w 0xd96033803b04e6 0x3b9458888271ce1 0x16a4575845b078e 0xfa44b38a4f0872) (w 0x124c1b48e330e8e 0xd9463a80a5021a 0x34406082f10d0a 0x145403380cd01a6))) (q (q (w 0x29652f85190a36 0x163452685451209 0x145405289a510f2 0x344066803b0a1a) (w 0x327c61540a580ce 0xb140de8259062e 0x29403380cd0076 0x106e2e9841a86cb)) (q (w 0x222a22dcaef1a2d 0x53420d845b15de 0x33401d82f108ca 0x1f7c1b280a500ce) (w 0x53603380cd0076 0x22ba1b2c2c511cd 0x22f222dc8bf1dc2 0x2bbc22d82791cb2))))) (q (q (q (q (w 0x534052803b05e2 0x116c01d87b088b7 0x9e450586028a8f 0x3b8443e90a3021a) (w 0xbc422d8547111a 0x19c06680c10076 0x22f2052c14d014a 0x2940a684651e36)) (q (w 0x1634459803b15de 0x19c06688790076 0xf1c21d805e814b 0x1e7c38483e90796) (w 0x2b843d489cb0df2 0x53612c8f2d0ec2 0x53213cc9a5195d 0xdd4086810b0926))) (q (q (w 0x19c232851b0a32 0xf2e05282f10d0a 0x1eac358857b15d5 0x2b7433b876d10ae) (w 0x2be40a687d10f92 0x42c13a83951752 0x9e41e58c2b021a 0x16346528259062e)) (q (w 0x1a1403384650246 0x536052803b05e2 0xec16283cb0379 0x9e616288ae837b) (w 0x6f440c843b8076 0xbc4052868500ce 0x5360a68878837b 0x6f40a6833b04f1)))) (q (q (q (w 0x242a0dec03b00ce 0x3b8432b892f13de 0x206419d445b915e 0x6f40a6845b0a8f) (w 0xbc4052868500ce 0x35f468c88e4829b 0x2bbc33383650c7a 0xec16288e90a2a)) (q (w 0x6f60a682f1014a 0x116e28a8369179d 0x24d4333863f214d 0x2bbc49e460395de) (w 0x39644b881910c06 0x428c086810b08b6 0xec0338465037a 0x53428a82f1014a))) (q (q (w 0x23742c6887c837b 0x22340b1890a8c07 0x180e3018ee10cae 0x2a9464682c914f1) (w 0x27243f088570d36 0x258c56e867d168e 0x2b041f887d10f92 0x23942d9838f074a)) (q (w 0x194c70c85bb0b82 0x3b8423285151a52 0x33cc7f88d18874b 0x65c47282f70d63) (w 0x237444b83a506ca 0x5e427886851dc2 0xbc401d81bd0c06 0x65e03380a5029a)))))) (q (q (q (q (q (w 0xec0cb82c511d1 0x222c2c68908832f 0x3a12301caef05ef 0x4342328ae10df2) (w 0x2be2384d0a30216 0x1f244288aeb0ee6 0x2ea438480030eca 0x6f428a80a508ca)) (q (w 0x534851810d062e 0xcec301819700ce 0x53428a81bd032e 0x21f20a6c03b00ce) (w 0x13346cf4197858a 0x1d1e38d812e837b 0xc4c18c82371e01 0xb1457788e68ec3))) (q (q (w 0x206613a88788ee7 0xec23283cb0836 0x19c2a3843b029a 0x10ec05282f10d0a) (w 0x43408586a28a8f 0x145478d90a30102 0x53405284650a8e 0x1f7a040c43b00ce)) (q (w 0xbc434283750212 0x10ec03380a50076 0x367c17b45478102 0x1e2433b87a885ef) (w 0x21445a389c91782 0xbdc5138ba910b2 0x30ac4d2810d0216 0x1a1423285470676)))) (q (q (q (w 0x534052803b05e2 0x10ec18b806704b2 0x292c30142f18102 0x428c19d810d0216) (w 0x10ec04082f10a2a 0xec03380a5029a 0x19bc4aa8c8a8103 0x11947538d490f92)) (q (w 0x322a052c54d06d2 0x5364aa82770cde 0x250213bcad50d35 0x20446142f195de) (w 0x200c2d28b288103 0x1c3404042f78f3e 0x2d9429940818076 0xda40a645478c22))) (q (q (w 0x39fc45f414d8a9a 0x199c78d863d1162 0x2b043e4814d1176 0x119401d839500ce) (w 0x230a301c4f11126 0x180c33386a38ca2 0xec57788bd0076 0x1c360358f168c07)) (q (w 0x180e01d86030aad 0x53459b82f717cd 0x536232854d06d2 0x23d217bcdab1171) (w 0x180c43c82f7172a 0x14c43346038076 0xa7409889ff036a 0x1f443b68725168e))))) (q (q (q (q (w 0x9640668465092e 0x291445547898212 0x1e245228eb28f53 0x3f3a3efc279091e) (w 0xb240fd869b17a2 0x2d1c42b895f13fe 0x138427687d115ba 0x145461584970636)) (q (w 0x2c92433c25908ca 0x125c3e8869b168e 0x133445949ff88ca 0x292e33688b91417) (w 0x56c164839b1e5d 0x5341ca8f43214a 0x334091803b1496 0xfda0a6c0670212))) (q (q (w 0x30cc4778f430592 0x180c3ef814d11ea 0x24ca0a6c0670076 0x31e4551439b948a) (w 0x19ec32883f78d82 0x3682360cc33121e 0x2947a18a770592 0x19c084803b0d82)) (q (w 0x23bc42188fe814b 0x5341cd8c33014a 0x143408487df08ca 0x19c01d86030f12) (w 0x29601d8aef117a 0x9e20a6c2c516e1 0x3582052c03b014a 0x8845124603821a)))) (q (q (q (w 0x1e2618081648d83 0x2904560872d08fd 0x11943ab875f12c6 0x6d41c78a0c8e5b) (w 0x2372421c5930b22 0x19b433384d30cae 0xc04122835c944b 0x19fc18788a510e2)) (q (w 0x13c40b3817710ce 0x42478889ff1746 0xaaa122c0cd0a2a 0x6d45de435d814e) (w 0x17440374867871e 0x1bde09486f693ff 0x237252fcacb1161 0x35aa53bc8e3099a))) (q (q (w 0x1c944b181310786 0xda423f87c50f76 0x2a8e32988bc94f3 0x294551859d0aad) (w 0x22fa2abca5f0dba 0x26643d88aa58b3e 0x29455188791176 0x155e2ab86dd14be)) (q (w 0x91446982fd14c5 0x194c4738f0f0dba 0x29e448442458cae 0x2294063866d099a) (w 0x424122892d0f12 0x18f4052846511ce 0x1b7452f86570ca6 0x98445642458aae)))))))) (q (q (q (q (q (w 0x297c2ab86dd0fbe 0x1b742ce8a4a84c3 0x916052824504c2 0x56a130c2fd141d) (w 0xc3c2bc835b02ce 0x9f4797829d0592 0x42412c90a5077a 0x1f7c53b43bd819a)) (q (w 0x23944cc88e90b3e 0x19b45518657077a 0x297c2ab82450dba 0x1bcc46840a5814a) (w 0xef413088ac877b 0x297c12280a50c86 0x91626982f4814b 0x15ba052c0a51161))) (q (q (w 0x3872130c3810362 0x27dc0f043bd84d6 0xe040d48dce8aaf 0x1ec61c78a2a8f13) (w 0x1f7e527898b1f89 0x1a724fbd0090b2d 0x2ddc1414a0f8b96 0x295c2ad82829497)) (q (w 0x297e3e887c9168e 0x2b0253cc5c10c59 0x170c0f84aa39fde 0x2ca632f8ef0964b) (w 0x1d5c4b1898b1545 0x1194570827f0df2 0xc5c5d1810b04b2 0x87c3134aa38a2a)))) (q (q (q (w 0x27a4430421f8452 0xc5c5438343166f 0x2dc60b588a096cb 0x252a2acc1b50ab1) (w 0x1194687827d1586 0xc4c5e84ba3819a 0x16525d4c6ad0d52 0xe3c54085d1036a)) (q (w 0x262c56088610d5e 0x1f143dd876d12c6 0xba5e0c3170a2a 0x19142b5856d1d1a) (w 0xbe2dd86d917ee 0x3f7a5efcbdf1ad1 0x27b43f68fc1168e 0x3a1421e85d90a66))) (q (q (w 0x41c2708d4b0dea 0x2f9e0bc8d290206 0x3d6c1a483130d99 0x1f144e487850fc6) (w 0x11945f3837108fe 0x40c65a46cd82f2 0x2f9e2328b9f020e 0x376a5fbc767144d)) (q (w 0x203c21e87e70a0e 0x1c443a58cb109c2 0xb5c28a86850632 0x11fa283c0a50596) (w 0x1c6c3dd81350dee 0x1bde694846509c2 0x34e443082d715f9 0x3a54283480f9316))))) (q (w 0xc6418982d70672 0x1d2c7da4507814a 0x2f9c21082370fc6 0x203c18983190a0e) (w 0x13b408381030dee 0x11940bc84e11a52 0x283c515014a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,567607605341681827318698120796858747092998),(3,1992356458997481521156),(5,117657945956485),(15,515044718053547161499015979150),(20,108313439240333),(23,9335137994715539505340),(29,141294224203861),(37,972869339471618183),(48,95044010229812262591933820192297921580160726398853145),(50,8892303531561723240583),(51,57180443811892),(52,905307647540011140),(55,130857387704417),(56,10268852361),(64,57180443811905),(65,104465887043734),(66,100616454529047),(67,15237582613718174720022),(71,824215912252612660),(73,132502896558213),(74,53199193175658590463164552),(79,8412530506324553408564),(80,1661864000788758560),(81,1270064574820999191),(82,139094060081216),(84,102265387180181),(89,100067639189659),(95,3288653861),(103,9482765990498663694484),(106,626466576951970492645053243413),(109,7969714102104837243029),(111,1031441426146336915),(115,1013428673951506582),(126,529902416966956315553620263012),(135,16175005889),(136,6287759921559154487898967522721796),(141,968374535333134468),(146,623994323798635246088541937828),(155,139103590695085),(158,139103590326408),(166,140743931396150),(167,1108009767241474203),(172,1441187619047448597),(173,26297272838392927807021076),(177,16510427289),(178,139104999973052),(198,2089176),(203,140747689345048),(213,9445840968359437983878),(215,1062975419295572101),(222,140752992346313),(234,117110941851801),(243,127007083233415),(244,220455974060076),(246,139650863194285),(255,13134550210374361653293),(263,406085441049237386496783466528),(271,1153054011597119655),(275,84122438541446),(290,139104395796633),(293,9371986438618401259670),(294,1787959290313760772),(304,1031448572972146821),(305,626465669335268569740485009429),(314,140747756847200),(315,1153060609606402205),(316,2097206),(336,118760678604872),(338,104465886920854),(342,2892057),(346,126035017979635242799349786),(352,16175079607),(354,2097335),(355,14020088513050473570349),(373,19345063877848428137775132),(374,37479061866046405432614940),(376,140754535039078),(378,16980517080),(379,12953264224),(380,1085492861233528856),(383,11363937476332505939988),(385,314474553079782138635239276582),(390,38387453497858540018556983),(399,38085775292144261253210151),(402,140200686117036),(403,106115691372716),(404,106115690905654),(405,1720444882952806462),(406,140200551833772),(408,139650863194294),(409,76775866208404963610247316),(410,17114603736),(413,28412966877254317213392921),(421,26297272829391227653955609),(422,9482734445510197125286),(424,1080973868241920017),(426,139103590326425),(427,7121298999746992775313),(430,9076622340864584360083),(434,140752924229686),(435,99135754586074471910154310),(442,172884047377117962490721708410870633250836),(461,139103254331488),(463,12027664488512367419431),(465,54504960150234700186573878032471719961),(466,1569464772939207908779626960694267435927522418880564895764),(467,1085481323140251783),(474,31133160660864922755940356),(478,1040435980078080166),(482,9113723013288842141860),(485,21103604041397521997197202749940752408),(489,8707894637619850805385),(500,224306412503116),(507,9445881522749270048990),(509,59152937982236026147248892085931458596),(511,596759038729710496407606395012),(517,127006345191602),(518,911161349783880523632710385692),(519,1135033015279886517),(522,15237582624165011775561),(524,1153060609606557877),(525,314470925970277392874654548041),(527,1153045214162182304),(528,69288037731723697356571476103392280582),(529,9076770979996205965462),(541,57180443811894),(542,1837530776884428881),(545,111225344864159680946511889),(557,21103543196642173195276438310551461908),(572,272378244514577835265767391305),(596,122608969900183),(598,999917878962077846),(601,7969952822025367494789),(603,125908511531209),(621,16174022680),(628,8449626715836416032917),(637,628950013038486504274631123076),(641,3542180232303420735516),(643,344386859110582713104574526588187851300884),(656,4649007398023202455628),(657,1139534415481462938),(658,1148541615004565708),(660,1144037465621381325),(661,9335092932327765082209),(667,1540314091997552725),(675,279807698323500492044639010848),(679,222108194734179),(683,106115355689096),(684,127001042673703),(691,11141414961),(710,17181515929),(714,130857387475110),(716,2089201),(728,11006255143),(729,77380587615855579202371741),(730,33853944789827131569438764),(731,2758722168559304903366121361940500),(735,132506520928429),(740,900799097895395409),(750,314463067251302467504370524185),(756,7424129475846127265390361259204661),(765,13023910283276955811888),(767,76775681952659249403863214),(769,3800421137435417001991),(773,135805055565988),(779,76775645023125260790448278),(785,1026906485336866901),(786,77380587633869975967047861),(797,1909593318791725106),(812,17114734823),(820,17181630665),(832,9408969986663605567636),(833,9076816018191838306482),(839,1265547233580154912),(844,6715263423305535332406),(849,2023550),(850,15200626082875104337956),(851,8762315419703491873508791253598240),(856,9445872508951535927497),(857,9482775003198496850098),(859,972894629648187524),(862,345766766479607486366345377045482415652996),(864,1153060605647093937),(865,628946084029572756729813328004),(866,9298185943824139460677),(870,1416251144520013906948145321544782646543065108),(871,140204712665245),(875,1974398),(882,9334903780586948034588),(884,1148557009375518910),(885,19647332235247982129479712),(886,216055242866692),(887,3449113),(888,19647332235236435579535368),(889,16980123829),(890,222652312633348),(892,224851335888900),(893,9482761486902056362120),(894,1026906483659120725),(895,1531332180906229780),(896,1445673074249875476),(897,8523413694880100573360),(898,11843318661460032880688),(899,29319919505397767626555414),(900,21103543196642173195298956308688314388),(902,13490077833),(903,7464206540028528018035522840608772),(904,213858904293420),(905,216057927548972),(908,17181614281),(911,19647332181193240051105812),(913,3514649),(914,3547417),(915,762659319474267695125717221380),(916,3219739),(917,3350811),(918,765085331252197984565333229586),(919,3350817),(921,3252517),(923,3350821),(925,3252519),(927,3350823),(928,213861052039244),(929,216060075294796),(930,12618144956902162473030),(931,1855500640340590612),(932,222105241501740),(933,224854020571180),(937,3350833),(938,222657145061452),(940,11363577184513824161817),(941,3121461),(942,99135754459968184181366789),(944,314470924531251189147431657478),(945,1481701871268839432),(947,3137847),(950,3547447),(951,1328615222764298316),(952,118209782145156),(953,17180704822),(955,1720444884831576111),(956,31133566489239492302766102),(962,3547457),(963,68916741666350639430566020),(964,127008962584709),(965,3252549),(966,217711691604046),(967,3318085),(970,3252551),(971,3285319),(972,3318087),(976,3023177),(977,810733705034899477),(978,2941257),(980,139098690928668),(981,1878068121400131634),(982,16510034004),(983,1896082519909613618),(984,68916741666347336533573703),(985,1927607717301207090),(986,3219805),(987,33853243727977340482420752),(990,5132046385739402213395312865935384),(991,1144041313307910294),(993,4612068867278345773062),(995,2924887),(997,3449175),(999,192970331111500),(1001,1387177408666705956),(1002,3252585),(1006,959377234770149510),(1007,124826276857169123925016614),(1012,3514721),(1013,959382732597141638),(1015,108203546837467422882717769),(1016,1040455772025577638),(1017,127008761233591),(1019,16980558065),(1020,3449189),(1021,3481957),(1024,38388006967746293205008422),(1026,3449191),(1027,3481959),(1030,103366241140884),(1032,99517480542356),(1035,115759333124481663594061846),(1036,140744334245912),(1040,6937351691901245574964989965533191),(1041,3481969),(1042,16175079640),(1045,1860053722890649650),(1046,85772108210197),(1047,1153060609606918317),(1048,2535581006341135292624876180389956),(1049,8855301951524280041616),(1050,125906229297299),(1051,1148518522240204950),(1052,119998505593084561550655492),(1053,8855473082259450224692),(1054,9371972920119111884869),(1056,3121473),(1057,4990062091780815168226278605471766),(1062,864776896871931929),(1063,100617461858437),(1072,1720444882952634419),(1075,127008961519655),(1079,636377350968947901521418821813),(1098,11437301115362016935943),(1131,9371648634557662142485),(1188,12618036868861838114889),(1189,12618036870511105556559),(1190,17181630677),(1191,103366241001605),(1192,1720444885033271358),(1193,1540282755446382614),(1194,3416421),(1195,279807698323500494243930701892),(1196,1265563178176659478),(1197,28412966809682178847457288),(1198,11363577188362718978073),(1199,11363577188362450542617),(1200,140203236540591),(1201,3383639),(1202,11601015859325250444746472649003736828769971426140926379180038),(1203,3383607),(1204,16980385993),(1205,18740379584583234373206036),(1206,25691961310803128658108438),(1207,3416445),(1208,11601806712279461648088390066942446459530915233798),(1209,130857387319462),(1210,10330568524683647590420),(1211,14093884496544566927422),(1212,1265563178176757782),(1213,13023973324872827199510),(1214,12655038443398636167190),(1215,1540282755446104086),(1216,959353042293014660),(1217,1031443076219117701),(1218,1396149973036736534),(1219,140754603188460),(1220,99516071190662),(1221,3383679),(1222,3137917),(1223,13614260143428863828028),(1224,11363464594523139842073),(1225,11363568183911840456729),(1226,17114833132),(1227,141295566454848),(1228,16980517093),(1229,13208364209916567396422),(1230,977380080823631924),(1231,977386677893398592),(1232,119302649348120),(1233,6641516985454590230580),(1234,119303454654488),(1235,972894631594729625),(1236,38388006967746293204910118),(1237,1544781406935744532),(1238,314470019275912684101796749334),(1239,141295700901952),(1240,10330505457795518857223),(1241,106113677393944),(1242,17114833084),(1243,6937351691901245574968838457573383),(1244,9224480046622218576019),(1245,1724931989905735712),(1246,17114833112),(1247,1855536379099480096),(1248,4169401061503622692881),(1249,9076807008243603275928),(1250,27204041026120535947534340),(1251,881516070503235676836121051156),(1252,3416405),(1253,213856219611140),(1254,567044244517008560639938568216),(1255,1860056472475123774),(1256,1589806406750928928),(1257,1391648023146627120),(1258,1720444885033402462),(1259,25692699239112873404039188),(1260,115465033918161135642271766),(1261,140754468945981),(1262,972894631594926281),(1263,940872213290266487855325290545),(1264,1720444885033402430),(1265,29319919473864323226796064),(1266,14093884496543291547703),(1267,14093884498192558989367),(1268,3137857),(1269,38386973832963681350451225),(1270,38387453479834795660148768),(1271,16510623945),(1272,19647332212727234408218646),(1273,1030089729150913121982588534788),(1274,689132662241525788),(1275,76775866424604137023193254),(1276,977380085454143540),(1277,972894631259349140),(1278,98966247743509),(1279,127008760520801),(1280,16576921686),(1281,3137905),(1282,3023207),(1283,6715303975492518330420),(1284,1769655),(1285,15101272136),(1286,26297162157928486757777430),(1287,76473782543651418662207660),(1288,3320765255823988736044),(1289,15101255873),(1290,118209782366343),(1291,123709555220663),(1292,103366241001619),(1293,117110606307475),(1294,117110136283270),(1295,100616522317956),(1296,110511657263252),(1297,1153060609606459549),(1298,140747756601398),(1299,14093884491596093440062),(1300,103366375415956),(1301,68916741666347340694356100),(1302,105015844151461),(1303,3416373),(1304,1153060609002676412),(1305,18135842874288826065534996),(1306,1535760461839237140),(1307,25692699239113973116993556),(1308,34155954870289456265691158),(1309,257522057164249056065618214932),(1310,130857387475127),(1311,1139510223473713300),(1312,3514709),(1313,17114833142),(1314,2089213),(1315,1134990675491332120),(1316,132504104501384),(1317,1265544484197007380),(1318,88520954478620),(1319,3383655),(1320,1720444883154198590),(1321,1139532766213980314),(1322,1148518522441351303),(1323,15384967400829514850324),(1324,17114529985),(1325,314474553079809160784839688240),(1326,127005405282439),(1327,103669263303120226372460564),(1328,106115020202120),(1329,140754468921532),(1330,115465033918152339079282710),(1331,15033663573),(1332,1035951070067343445),(1333,1139511323186667668),(1334,16912228437),(1335,132504104517768),(1336,15101141175),(1337,215421214167891416914290016281),(1338,1860016886029533206),(1339,977381181140566070),(1340,9445872508950126633136),(1341,16510525593),(1342,38388007008281438160666684),(1343,3121463),(1344,11437553318590417354790),(1345,1855518784765788192),(1346,1400667318371532822),(1347,38385793119740276106379296),(1348,13134568226422340083780),(1349,1112515016337727652),(1350,1400688211777126460),(1351,16510525641),(1352,33854018585810625662386222),(1353,2576143351784017104486727181410367),(1354,15503892633),(1355,314474552120465865215484370999),(1356,1724930340168548422),(1357,1892568),(1358,3449161),(1359,257520848090832965900827885576),(1360,257520848090832965900962103304),(1361,1416234810301584857627158635351898795140087814),(1362,131948442607689),(1363,3320765255821304053764),(1364,9298240002969432588484),(1365,15906218120),(1366,9298240007366002647173),(1367,77682818994189795554140341),(1368,3481929),(1369,139100905971886),(1370,1855551774141546556),(1371,7822243731756700311687),(1372,1387141674270367780),(1373,178676679950412),(1374,7708197100478707265419444872511524),(1375,100617461989524),(1376,12618144956902162448454),(1377,2810165),(1378,99517816225964),(1379,11806488200064608370720),(1380,1139536614974398628),(1381,16980558017),(1382,2695449),(1383,279803768798001336046537932822),(1384,886458763938104537795170590758),(1385,1396149973036736550),(1386,139100905914525),(1387,2695479),(1388,99516339626118),(1389,129757741858885),(1390,3514711),(1391,2810167),(1392,30528513261087326856183813),(1393,34154847921516098097430545),(1394,76169411045732989051043988),(1395,100617327837351),(1396,1139511323186667653),(1397,11437553318590417379366),(1398,9335160511064878760114),(1399,2097383),(1400,12987016787982039982112),(1401,11806425149670294937632),(1402,8412616123095850721344),(1403,8855464076159572877366),(1404,1540282755446382662),(1405,125352715100269),(1406,19647332235247982129446932),(1407,1761493),(1408,1157551556527964224),(1409,37783433354935644885319712),(1410,37783433354935644281241632),(1411,28412966863738020437475350),(1412,28412966809694825110355993),(1413,62870046267194771252543621),(1414,14020088513050473668653),(1415,1441249191900184608),(1416,3514697),(1417,100061396803607),(1418,7748194942241286616875219410231340),(1419,12987016787982039916561),(1420,6937193211099269804917620864696407),(1421,1153046855644086344),(1422,217707194990636),(1423,5152358509531475289678781842104477),(1424,10330505461644010881029),(1425,218254266122244),(1426,1139543212782207150),(1427,1153027620096827559),(1428,1071983717189468310),(1429,77380550699847784177467564),(1430,108203030288100962167349295),(1431,1134992876326625365),(1432,819740900598652982),(1433,139644487065687),(1434,16510541977),(1435,1445725305683034163),(1436,38385793097219529056239648),(1437,118761551708181),(1438,139100368904326),(1439,103366375415972),(1440,99517815898244),(1441,127006076666023),(1442,106389641590200916993515552),(1443,3547445),(1444,37783101318059662709833774),(1445,38386973832974677137874969),(1446,954848891298914388),(1447,99136086640987943144570948),(1448,1040441476293132342),(1449,117112149426308),(1450,940942028867007175288410374204),(1451,17248952384),(1452,217709342736460),(1453,19647258394216945212899336),(1454,106115557138606),(1455,103915996954781),(1456,1031448573777313925),(1457,7084401004151520624668),(1458,38386863053417298511839264),(1459,105559626096665),(1460,304928229359907456423656644891809392771096),(1461,1157550457016516708),(1462,141304357945456),(1463,141295700902000),(1464,8264843959344669401113),(1465,17249050750),(1466,1540278906014556182),(1467,2531609),(1468,1080949679992873045),(1469,102770058244436240212721684),(1470,10330415389651463372805),(1471,7379400237759766667285),(1472,8855139778500810186773),(1473,103366375415941),(1474,99517749108884),(1475,15503909017),(1476,16175079625),(1477,15503909077),(1478,1139510222534189209),(1479,1139543212849496240),(1480,981902380739747991),(1481,314474553079800153585719427120),(1482,17181712537),(1483,1400652473018236948),(1484,1031448573240713380),(1485,16510623897),(1486,118761551200325),(1487,19647258394216945212899348),(1488,127006949040254),(1489,17115859209287425576506463737149071383),(1490,13134568226422339821604),(1491,69823731201487537983512728),(1492,7748194942240954539450896461865004),(1493,13208364209916567248966),(1494,124825649627337670324174870),(1495,6715317487940734992405),(1496,14093884496544566927454),(1497,314470926191642825358326612016),(1498,1107991623890297013),(1499,140753998979285),(1500,345768926272266628229904678871267805945881),(1501,16175128801),(1502,127008962560166),(1503,9408879913571680878758),(1504,844344926944621984036382318647),(1505,106115557081245),(1506,1157565307470405782),(1507,7969898751339095335045),(1508,1107994922022486151),(1509,103366240018453),(1510,1144046262788087982),(1511,172880225866910014581160223145266355019796),(1512,38387490413869084560539692),(1513,124825428261900238379884582),(1514,2109586025132282222282367259844616),(1515,1071983720276615343),(1516,314474553079768617940953825316),(1517,38386973832966430800666646),(1518,7969808689242353901701),(1519,279807698323500495343643394084),(1520,1153027619761160349),(1521,108203546882508916916019270),(1522,10367556615365907464260),(1524,5132058766046563214381729822515353),(1525,14020088513050473963580),(1526,1720480069539831902),(1527,127005338402961),(1528,1108012517093335079),(1529,108211478896886720403791879),(1530,13134969046789176180772),(1531,11474446833129337110590),(1532,8855473099851636269140),(1533,1035945576267300947),(1534,8855401035659521876039),(1535,1108012517093875847),(1536,9445881518900173889726),(1537,124807187701924),(1538,124806717800596),(1539,77380661420849018577494191),(1540,1153027618216861757),(1541,1040432131183132807),(1542,1144000075715813461),(1543,108202919607636519171989542),(1544,9298023808193663434908),(1545,1031423832416747653),(1546,1108016912255041711),(1547,1031423830403367044),(1548,1445725306757038142),(1550,13208364209916567396390),(1551,1040435979809628310),(1552,12483698833),(1553,2832442395853313397648931940271761754373193753),(1554,13208332683068834390054),(1555,314470925933311840535187865622),(1556,110511657263254),(1557,28412966877252667945926678),(1558,104465887043719),(1559,38387564200851427920691238),(1560,103366241173637),(1561,17181712585),(1562,9297978754048064987190),(1563,9298194926832661831741),(1564,30226466255621554296102916),(1565,135802303979668),(1566,127007083331719),(1567,15503990985),(1568,14315051745353585434628),(1569,3136320334185749331972),(1570,345757128400062670611441887240205292281881),(1571,99136086640987943144554504),(1572,9445881522749001416894),(1573,869298093987987519),(1574,9445881521099733065823),(1575,7969952812676565639318),(1577,1396163717401862163),(1578,1396149973036507155),(1579,1396161518378606614),(1580,972894631594729629),(1581,1544804499364626494),(1582,1823973793681547270),(1583,1909596069181636702),(1584,13208440776058035019846),(1585,3137817),(1586,14020097521898996146236),(1587,940910600596194861120471334972),(1588,37480832969667857997201452),(1589,4575296993367658446897),(1590,1139542110049312935),(1591,1396146124343336982),(1592,886453928013460644046087569431),(1593,7261894951168312449307894763348000),(1595,257515709381282286892631638024),(1597,15680200880999730036744),(1598,97927603484675491683147780),(1599,13134568226422474448964),(1600,14610258205025279508553),(1601,307036333451750000147088588804),(1602,16175079577),(1603,13134550210374361849933),(1604,13208337187768912502791),(1606,115465402853049207104331808),(1607,14020088513049668231213),(1608,11806488233050628382752),(1609,247614305129878419112022188052),(1610,7859258834688257720454),(1611,959366236432646278),(1612,1720444884026376251),(1613,972888033719287889),(1614,9076883578784056795311),(1616,19647332235236435579551764),(1617,139104060145851),(1619,99135754586070623149162501),(1620,959372835784401053),(1621,1860056473280430142),(1622,11006173193),(1625,118761551470739),(1627,1108018014988058799),(1628,2941239),(1629,1616826354777866278),(1630,1824027674583752780),(1631,1783495277937418316),(1632,14430150804),(1633,1400689310483333182),(1634,1153045212618481821),(1635,111225787599528250737033264),(1636,9445602263833278390417),(1637,29319919473846178935898120),(1638,74357461301979076122427542),(1639,1135007168165748790),(1640,869294244891959444),(1641,1153047412916945077),(1642,38385793119740276307787798),(1643,972891882211819653),(1644,7969952822025031950483),(1645,314473646274736963223181312038),(1646,1387190602873348146),(1647,633901773896397117542921576502),(1648,126452360945775),(1649,959366238379032733),(1650,17114734808),(1651,135804183290004),(1652,972894630990749853),(1653,1144046262788169902),(1654,15053002578593220976646),(1655,871608923411475773052359835680),(1656,10330505461644010897415),(1658,107599010100150317097787465),(1659,11437445232199360462895),(1660,51509674068472335329081600336944316420),(1661,13208337187768711651407),(1662,2089303616435324894044245182324756),(1663,11806208974138261053457),(1664,1107989974220161199),(1665,140203706343650),(1666,14020088513050138124341),(1667,17181630617),(1668,12986944728737324990481),(1669,12986944728737324933137),(1670,846776247694631065),(1672,628941549450606740188997001237),(1673,38388006967746293205024828),(1674,7969898762884168753285),(1677,12655038453846748414014),(1678,13134824936549372452965),(1679,17114603673),(1680,29319919505398867809271830),(1681,1540298698834763798),(1682,13135149190774271000644),(1683,139104731463873),(1684,28412966877236173258014740),(1685,4990042280206309504225034221305990),(1686,8486475169636828758163),(1687,13208377720165357969481),(1688,106113677393948),(1689,972865490711117959),(1690,9076883578784056819884),(1691,125907236200596),(1693,1085493419445756077),(1694,314470925933343368481962795070),(1695,2231322579062905063612209149960214),(1696,129757876101316),(1697,9076770979996407218326),(1698,130857387728993),(1699,14093884491595489370191),(1701,1842020078028251140),(1702,272378244514564324466885181462),(1703,2109625644049759195788039638269977),(1704,14130714927699797540944),(1705,314473646385435442613838397520),(1706,2089153),(1707,16510542025),(1708,140204712902846),(1709,8782530966036362604872121761021958),(1710,1031448024021876937),(1711,314470925933311835585707712529),(1713,1927610467892314174),(1714,9076694401208206639236),(1715,1031423832416821381),(1716,13134590746619634556964),(1717,12617964804669589348377),(1718,1126026915805282482),(1719,1387141674270367764),(1720,1013431976446140576),(1721,118761551708293),(1722,10330415389651731947542),(1723,10330613566177009647636),(1724,26297272838392927807053849),(1725,103670074941846170930438166),(1727,25692699239116721896177684),(1728,972894630990553221),(1729,125906699329684),(1730,34156213156237184156049425),(1731,11363577191111095369757),(1732,972888030699503764),(1733,1153060609606557853),(1734,8449581680389965119635),(1736,1950091627557437460),(1737,1139548159779184797),(1738,257522057164172478927826354196),(1739,1819489987813892140),(1740,122060220833942),(1741,36875853429412795251048468),(1742,720660063086346385),(1745,74770079342629),(1746,19647332235249081641074710),(1747,309504657153557798708773650454),(1748,15101264065),(1749,15101075609),(1750,122060220833927),(1751,1080994217999245484),(1752,93091900179186579986096153),(1753,16175079639),(1754,9076770979996205637767),(1755,10330505461644010897425),(1756,26297272815874931079487513),(1757,118211795853513),(1758,12987016787982039588881),(1759,972894631594533017),(1760,8892303534860459868296),(1761,68916594042844708615782553),(1762,1108016365720846471),(1763,11806208975238779346969),(1764,1031443076219478164),(1765,118761551200403),(1766,37479061875055253954797596),(1767,127008962543780),(1768,972891882211819673),(1769,11437553318590417354774),(1770,11437553318590417379350),(1771,93696436884977388666396697),(1772,1135039063399170237),(1774,1761481),(1775,77682818994189795419816117),(1776,38387453493361538668937248),(1777,109411541598340),(1778,8006846303024618815652),(1779,25692699239097478362071048),(1780,17249050720),(1782,15089544747482167164932),(1783,11806353092076257116189),(1784,172883715171506303967441663159300023025670),(1785,9076798003793396162710),(1786,129757741736132),(1787,127005875273864),(1788,126035018141776923609833493),(1789,127005875388566),(1790,117110136406169),(1791,14295687321),(1792,314470925933356879280844906558),(1794,1035927980860309638),(1795,125906363785364),(1796,8449626718586067517589),(1798,96718677692073663508422681),(1800,15237433991081509568534),(1801,1144046262788145329),(1802,1139536613296480409),(1804,9445872508952005894301),(1805,132506654728328),(1806,1040435979809603750),(1807,15503794329),(1808,224307687710798),(1809,38386715538020300621275180),(1810,1139514621720789020),(1811,886453928013460644046087569414),(1812,127008962560183),(1813,959367338091905181),(1814,79171347292193),(1815,83569393803297),(1816,1139540459775164573),(1818,123709689569481),(1819,15237433991081979469849),(1821,2793783),(1822,517280375533267470266346813816649917022214),(1823,959377232287211673),(1824,12027736547755672788998),(1825,945889557857517472536567668758),(1826,31133566520765789206003734),(1828,1540340480276619286),(1829,17114603721),(1830,9076883578784056729766),(1831,1396207697397170198),(1832,116010624778388),(1833,4686022490505305563183),(1834,11474446838077608960055),(1835,17114603735),(1837,17114775777),(1838,2089185),(1839,14093884498193632993367),(1840,16980385945),(1841,846844077627690166491336065044),(1842,8523413693230766022790),(1843,17181712597),(1844,140202028376257),(1845,1031448573509214404),(1846,140203907670242),(1848,111225861386506744799698991),(1849,972888025867018309),(1850,118761550553109),(1851,2941237),(1853,37480021200333676290342940),(1854,7748752081750438496603893685411872),(1856,13245334269153927553118),(1857,110510717608068),(1858,224306882322510),(1859,34154847921514998585786385),(1860,11363649242107861958661),(1861,1153060607526084765),(1863,12618036865012607426579),(1864,10470006869),(1865,1396149423549374502),(1867,108202919607636519910301769),(1868,108202919607636520111628361),(1869,1324087980348203017),(1870,12617996332616565071891),(1871,100616321048711),(1873,465523393665058907057361380230751223595012),(1874,4649011904371877331020),(1875,12618036865013211799574),(1876,107598567378292547061915721),(1877,37782068160772245918105604),(1878,93702598165064096694820870),(1880,45640750174646680762785830),(1881,139652338819167),(1882,1148544911861473446),(1883,127004801384580),(1884,26296165952668867930267652),(1885,1008905833407086688),(1886,13577312602188096593959),(1887,314473646385412920766806753312),(1888,1720444884026613847),(1889,8523427204029648134278),(1890,38386900045993434027507756),(1891,1950094376940568624),(1892,309521886228262374873621823536),(1893,124808865546388),(1894,1585320401457225760),(1895,107598382897339361951031332),(1896,135801900679222),(1897,14496350262),(1898,76775202125622708045914244),(1899,484580037182980160625842359096784976199724),(1900,1035903237687017488),(1901,1157541660789178452),(1902,1080990362929848399),(1903,1080983215097413656),(1904,16980517047),(1905,123323420545420914286247968),(1906,3763342978061292322820),(1907,191870819483724),(1909,4612068867280560570412),(1910,18611017558423014092934938014148599854),(1911,1085451081401942040),(1913,9372026980363983577262),(1914,110512731095193),(1915,1724914395572043808),(1916,2656412220204165152772),(1917,419242000554516129938307811400533802033158),(1919,17180901430),(1920,2140065532221906542598),(1922,14430052535),(1923,139104731537623),(1924,2576145827361938038853907807453232),(1925,111225344864159682557190192),(1927,16576921702),(1928,28412966877248818111520788),(1930,1072180899670766655730818007062),(1932,11812520069),(1934,1071983718196265132),(1935,762601289559132622183368638470),(1937,127008761372807),(1938,1783478785128718412),(1940,140200014872726),(1941,77078245480485829779841196),(1942,27203967239142594794635270),(1943,11437373172956055117849),(1944,71335072983978957992427717),(1945,130857387729079),(1946,963883583378350217),(1947,30830929165428868883472390),(1948,15503990937),(1949,972865490711109768),(1950,14093884498193834369086),(1951,38388006967746293205024816),(1954,99135754595085519656919108),(1955,15237433991081509568537),(1956,103367843486942513972305945),(1957,103374594950219900188172295),(1958,15385134050510213890067),(1959,12617996332616565317651),(1960,1035945575865442455),(1961,15033409621),(1962,1842007985816510510),(1963,124826276812127629019258942),(1964,97020982960991158001016894),(1965,11806353092076257017881),(1966,16175079448),(1967,135802303979684),(1969,279808000370424894123485380652),(1970,2190757759251544663851217614970905),(1971,38387564200849228427763744),(1972,38387453493357689371549721),(1974,38388006967746290789048373),(1976,7261360160768925103067105236926468),(1977,314473646016451012195346997273),(1978,15200626076827186176032),(1979,1387199398966370324),(1980,314474552969101674194794111049),(1981,888879336213870784220666568769),(1982,17114603544),(1983,267426484283635819374929559620),(1984,14647097629632178044934),(1985,34156176249234388490338350),(1987,38388006882169101775986713),(1988,314473646385412919117069566022),(1990,314473646385417427664969064521),(1991,314474553079777614144354091056),(1992,12544240880419607224340),(1993,421967249968925371922678417641454482661380),(1994,10330424396850718212115),(1996,14093884496543895789647),(1997,126034243319974085320417305),(1998,12618144960200965808201),(2000,107598235323386771133341701),(2001,1720444884026400827),(2002,8302034751047320469649),(2004,1787976886391980036),(2005,1837537375027994705),(2006,123323420671532149682978848),(2007,1711436585125765173),(2008,14093884498193834369118),(2009,11806479219254303899693),(2011,13577312605488242360365),(2012,3763397025106856566790),(2013,30829637771730024722128902),(2014,12617964804669589348371),(2015,12101532538946816909380),(2016,1819524072808636460),(2017,13208422760010325221414),(2019,13208337187768711503919),(2021,14020088513049668362285),(2024,115461750888651257893732446),(2025,1711436585125814331),(2026,106113677893728),(2027,14093884496544365289527),(2030,15052948535947314143303),(2031,11363649248705133256724),(2032,1139511323186667673),(2034,9076838540037124972679),(2037,13577312604388730724423),(2038,1837538475210555468),(2040,139105066926284),(2042,900805693891321928),(2043,869283249036984348),(2045,237713202851774116047855476780),(2046,8264843990133075779605),(2048,123708011634845),(2050,4649142509311162490958),(2051,125905893957768),(2054,1387176309222187044),(2059,1819489987679658030),(2060,1013420429224943769),(2061,5756032705080064180249),(2062,911158025053409133867278262305),(2064,13134550211474074664996),(2067,8523328117690751656072),(2069,12617964804669790674951),(2070,88520953921552),(2071,107599010140684363212816420),(2072,127008962543797),(2074,10330320810210796642311),(2075,16174760113),(2077,123705863938112),(2078,140202833617053),(2079,125906699346101),(2085,815247201072816281),(2086,1932095923027591238),(2088,11363649248705133297709),(2090,127005875159187),(2091,1144000075715584085),(2093,628950011267387356729242230805),(2094,132502896312455),(2095,1144046262251085974),(2096,1324114369768120326),(2097,83023128215684),(2099,1842018978516606982),(2100,56831393532343114407287293854401871892),(2102,83568722632727),(2103,14093884496544566591535),(2108,11363685274753373192237),(2109,8195039380925048233427537897201717),(2114,4612068867280224821254),(2117,1153060609002873028),(2119,12101532529050809581636),(2123,96218408689800),(2124,1144037459111157845),(2127,74357461319975881103687815),(2128,1013396238090027156),(2129,38386973832974677137874966),(2130,93997672215712058747043860),(2131,1139543212245663908),(2132,9372053975570247237780),(2136,1008892086827352149),(2137,123155772317781),(2140,9408879908622603362452),(2144,69219342056131922356371588)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720998 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17442e98d4511cd 0x19ec4ed83488def 0x96c508480f82f2 0x306e0c3809c97cf) (w 0x3d8a628c233202d 0x14942a24c758baa 0x278e0bd89e28a4b 0x9f259bcb3715f9)) (q (w 0x1df44c58a2f10c2 0x9f2430c3410ef6 0x274e12c831713a6 0x3aa263cc6551e0d) (w 0x1e48134c8b8b42 0x327632f8c9c993f 0x3caa652c59b1ef5 0x19746664caf8cb6))) (q (q (w 0x103e4b4840e9963 0x3ab265ac59f1f19 0x167c20d4ccd800a 0xc3618d830c8837) (w 0x28625efc59b17bd 0x41742e54cf3860e 0x121c201838b07ae 0x24105826703e2)) (q (w 0x19342458569192a 0xa4414586470d3a 0x399a2b4c30701ee 0x167474c4c958db6) (w 0x345e2328ea29a1f 0x6f268cc6530fed 0xc3c7ad41bd8db6 0xc1c0748c3a9a73)))) (q (q (q (w 0x13c451188769a93 0x13c4511889a9ac3 0x259c44a8f369afb 0x10441b7871b0a32) (w 0x35e41a589751e22 0xdbe084831702d6 0x24ba44ac9c91f21 0x1b6477f497596f2)) (q (w 0x243c0b188909b1f 0x230a6cfc653148a 0x18cc77d4da1948a 0x2d1c4c581350d52) (w 0x14cc3f687e10e4a 0x8e411b860f0c12 0x41c08185070d9a 0x145405281791a52))) (q (q (w 0x1a7c33f8b248a0f 0x18aa304cad50d36 0x3fc2226c44d0be6 0x37c22f9c69b1462) (w 0x2e8c68b863306e2 0x119427684e114be 0x14540bc8d29020e 0xdc435888e486e3)) (q (w 0x90c22685f30592 0x1b641d283650c12 0x5e444b850711d2 0x29404088dd09e2) (w 0x20428388be86cb 0x22e41b280a51dc2 0x14b436d814c86cb 0x5341b288ac829b))))) (q (q (q (q (w 0x195c0b1887886cb 0x214c3e5874486e3 0xdc445943a5871e 0x28221b2c8af06ca) (w 0x36821b8c8e3134a 0xdd419d436586ca 0xcee45681092146 0x2a8a1bac0a50d0a)) (q (w 0x1c245e7855b07ca 0xf96851810d0a2a 0x2b4c56085791115 0xc3b287c912ca) (w 0xc5c232808107ca 0x42c086851504b2 0x270445f4003a146 0x163461486d9205a))) (q (q (w 0x13c407f80031166 0x29418b85152146 0x26946f4866c8007 0x36841b283750006) (w 0x3fc8168c288007 0x1fa424b84f1162e 0x1abc42988570f96 0xbd428a88d51076)) (q (w 0x23244d189f91c3e 0xc5c1ba800310f6 0x11943428da106ca 0x1b0c0904003814a) (w 0xd9682f8ae919e6 0x25041b284f10f51 0x251407e85550b36 0x363c476893300ce)))) (q (q (q (w 0x123c23d8685121e 0x5345228273066e 0xd9207ec123014a 0x13c44538307207e) (w 0x123c23d8d1911d2 0x18f466f4375948a 0xf9636c8ee10fee 0x193c2e583ed1721)) (q (w 0x28b4110867f1c62 0x71c61681e10556 0x3c0cf855300d6 0xc1c6798b3f207e) (w 0x195c247847b15d2 0x23a45bc844d84ca 0x19a1bac3e506ea 0x215c29986af0c0e))) (q (q (w 0x254c4b18add0fc2 0x417c15380ff061e 0x145413982650392 0x1ac09e86c28a0f) (w 0xc1c679894f001e 0x194c2838b310ab7 0x17ce1f28a4508f6 0x181e534859b0df9)) (q (w 0x69c34a83d70ae1 0x23a307d03f027a 0x2824226860f0c0e 0x305a047c273058a) (w 0x4f403580751846 0x19c2cd88e509e2 0xdd42f9808f11ce 0xf940918a4504e6)))))) (q (q (q (q (q (w 0x2822047c0a502f2 0x22e21bac8dd09aa 0x48c07e8375011e 0x23e0a6848f08f6) (w 0x13c4445836510ed 0x19c30788890b36 0x3bbc1628a09111a 0x123c23d868510fa)) (q (w 0x19a07eca4504e6 0x239447483658b36 0x134c70a86571da6 0x9cc07e824502c6) (w 0x22047f08ff481fb 0x23c1b880fd11ba 0x1ea2047c003029a 0x199c31e84f11446))) (q (q (w 0x25a4499868516de 0x1ea207eca45121e 0x3cdc01884f1167a 0x53648789691266) (w 0x1ac03a8c450519 0xa7409e81a704ae 0x5342cd85791276 0x143c4b380fd09da)) (q (w 0x56c788871b0822 0xa4c08481791aee 0x24cc1398067011e 0xc522890f12d2) (w 0x166c5b540fd814a 0x9142c68e15128a 0x3f46cf88911282 0x9cc342890f00ce)))) (q (q (q (w 0xfc207ec003148a 0x3a2c1c6800f074e 0x5361838cf3129e 0x35e4788841100c1) (w 0x2284030c16b0696 0x11ec3428b1b029a 0x1fdc31e8625062e 0x42405290a312d2)) (q (w 0x69c853414d8db2 0x5363fb863f029a 0x24b41b78b1f1141 0x19c23d892b0b36) (w 0x294851892f04e6 0x1d45dc415b8212 0x5340ad813d00d6 0x428c1498a4512d2))) (q (q (w 0x226a0a6c109014a 0x2c6c31e8d9300c2 0x241436d866719a6 0x1a1408490a3029a) (w 0x186052831708f6 0x11ec12284f10f79 0x58c6a48b78829b 0x27320a6c14d111a)) (q (w 0x4f470a806b00ea 0x536296814d02b7 0x13c44458b1f10ed 0x11ec44480670b36) (w 0x289a122c60104e6 0x6945348a2b074a 0x134c03d8dc31a92 0x11ec1228e1f02c6))))) (q (q (q (q (w 0x56c28a852d148a 0x242a0a6c52d029a 0x2fa43fb89090b36 0x3fd44838b8d1a92) (w 0xd541398067091e 0x24aa0a6c14d1102 0x24bc0338e150b36 0x1b6c4828887125a)) (q (w 0x269454d82f50cda 0x3f418b8061029a 0xc139808f0526 0xf0c0404003814a) (w 0x1eec4b18d6b00c3 0x11941b48f911bce 0x1684040408f8212 0x3b0a0a6c94501fb))) (q (q (w 0x2020adc7bf022a 0x1b6c26a42458b3a 0x167476987730697 0x48c1db848f08f6) (w 0x23a21aac0a50102 0x282417a8ed30b3e 0x167c4cc88e886df 0x1b6c162877311ca)) (q (w 0x2041aa836f09aa 0xedc052848f08f6 0x294342833b0246 0x1efc28a85368677) (w 0x1b6c49e88e9125e 0x1eec3b989630db2 0x123c7c8859d0b42 0x22fa1aac6a108ca)))) (q (q (q (w 0x56c45e43719332 0x167c24783b70d42 0xdbc26a88bb06e2 0x11ec1db8355091e) (w 0x13440cb4371915e 0xcec1b783710db6 0x221a1b8c0a50102 0x23521d2c87b08b6)) (q (w 0x24ba1d3c8d31a32 0xe9c22d82750db2 0xdc41d2859d0b42 0x29404080a50676) (w 0x222c2cf888c874b 0xedc26a8a9b05ea 0x34644cc8934874f 0x276c6ad43c3917e))) (q (q (w 0x30ac3e886030216 0x18f428a874504b2 0x26643fb82f911a2 0x29418b84650db2) (w 0x2bac2bb86ae85f3 0x1f4456e876d10ae 0x235449785150e8a 0xc5c1e1839505f2)) (q (w 0xcec1d280a506e2 0x2f0437f8dce85f3 0x1cc439343c388ca 0x1cb42db836b1396) (w 0x25c40c883c31db2 0x30ac4e0810d0216 0x145418b846504b2 0x16da1b5c8bb115a))))))) (q (q (q (q (q (q (w 0x2b241b18389004a 0xe262a8847b1b9e 0x40ac57c85191e59 0x259c4b1841518a6) (w 0x28dc13f83bb0eae 0x24b412c83890322 0x167c1b5892b119e 0xcec1db846505f2)) (q (w 0xe940528371062e 0x29404080031b42 0x21dc108860885f3 0x2b840858d871dca) (w 0x3754575902b04b2 0x1db45a3896310f6 0x1f143dd8275111a 0x11947c8859d0b42))) (q (q (w 0x14b41b8833b014a 0x14b440c436b8db6 0xd8c84543898db6 0x96401782c91afe) (w 0x11ec43d8889111a 0xe242cf83b708ca 0x1b6c5ca808106d6 0x368419d837105f2)) (q (w 0x1fda017c0a50006 0x2040a6859d1e1e 0x4fc1a5414d814a 0x334c1e280cf0cd6) (w 0x24ea067c13d034e 0x3464534413f829a 0x15940c88b8d114e 0x20542f281e518d2)))) (q (q (q (w 0xe4431784ed0e86 0x2b0452889e50d5e 0xda4342851509e2 0x16743e087fb1316) (w 0x258c05283170b42 0x5362328f910f76 0x5344968d19125d 0x16742d0808f074e)) (q (w 0xedc067813f06aa 0x294522847b091e 0x33c45d80a50102 0x53623d848f076e) (w 0xd542ce808f1115 0x23e0528081014a 0x222449a8cfd1145 0x18f46c9808f11ca))) (q (q (w 0x199c1628b9515de 0x33c09f814d0db6 0xc1db802f148a 0xe247847b014a) (w 0xbe4408969110d 0x160a047c5a100cd 0x5ac097414d9972 0xcee53a871a85f3)) (q (w 0xd0a1a5c41f0a49 0x19dc5084355966e 0x5cc0bc887686d7 0x22ac75c90a286e3) (w 0xe2606380cb112e 0x4246a786371419 0x123c7598d20874b 0x3f8453343a788ca))))) (q (q (q (q (w 0x15442fa8d028777 0x35606a88888787 0x225a1f2cb7f1101 0x27b220fc8c501a2) (w 0x14fc0a4444d8bb6 0x258c37789b688b7 0x14963bd877f12ce 0xc5c2f08cc319ed)) (q (w 0x14fe80b8d5a8a6f 0xa9c0f0826b1841 0x160e4fe80028acb 0x16de2c18b730b19) (w 0xe9a2f9d0a31499 0x107c474817f0d32 0x3442db85f311c6 0x163436c86c9014a))) (q (q (w 0x28840b381630cae 0x2d403d814501fe 0xe9e2c184d30006 0x145418b8d1b092d) (w 0x234c46c88d5118a 0x51407f83a7119e 0x387c36486d90cae 0x1634269816300f6)) (q (w 0x160c00180b508ca 0x291448743a7814a 0x26642cf8944883f 0x294178813f0102) (w 0xe9c5b98a45083e 0x23a44cc88ba85e3 0x1454040841b0b3a 0x1194162877311c6)))) (q (q (q (w 0x17ce51285b7814a 0x2b0429b853f0fa1 0xc5c49585378a2a 0x29229fc2590c06) (w 0x14dc49745f5848a 0x14de12c8603062e 0x380469e859f0795 0x17d429f89990a6e)) (q (w 0x11941ca86030dea 0xc06980c10246 0x2942f9831704b2 0x160c57788b3117a) (w 0x22ca1e5c2f1074e 0x56c4574537874e 0x1a841d38583091e 0x168445d88bd05e2))) (q (q (w 0x14dc1e586d9117e 0x14dc1e586d9154a 0x1dc42f415b8876 0x270407f902d0282) (w 0x22e418b85152146 0x29436c88bf01a2 0xf2c0ad8003016a 0x3984456858305e2)) (q (w 0x416c47640d18b06 0xc1c61d41419122 0x2d477087f7175e 0x22345358b8082b7) (w 0x21c2178c0b511d2 0x2c5c513850700f2 0x1f8442b8e2f03c2 0x258c56e830f0442)))))) (q (q (q (q (q (w 0x70428a8497054e 0xccc5598ffd01fe 0x195c514826514d6 0xcdc00180b508ca) (w 0xe9e0688a45014a 0x239c0d3836511c9 0x2ebc183855b0522 0x5040ad82f1074e)) (q (w 0x2d423d848f06ea 0x34452282730006 0x3ff41c48d608283 0x1fdc31e8c3b060e) (w 0xc05a82730db2 0xa4c06880a5148a 0x166c4a0415b8282 0x3c0d386c31276))) (q (q (w 0x33cc033894f0522 0x11ec46b8945060e 0x29141398003016a 0x2d2c49742f181a2) (w 0x13c443b4375911a 0x2945a58cf3074f 0x69c27d800e8797 0x222c29581a50796)) (q (w 0xc05a847b1696 0xf2e06880a5148a 0x24b41838d83163d 0x2d423d83cb1ffa) (w 0x34452282f10006 0x22221e5c14102b6 0x3a0a27dc92b1696 0x34dc41a813d0702)))) (q (q (q (w 0x13ec2cd809e8703 0xbc41ba83cb0702 0xc05a827302b6 0x56e0a080d1014a) (w 0x22044828b4b083d 0x506052814102b6 0xedc26a836f0875 0x56e247847b0282)) (q (w 0x16847fe838916d1 0x13ec61d8375060e 0x1194067866b027e 0xbd41398003016a) (w 0xedc26a89bd014a 0x344247847b0282 0x28aa0a0c15b0526 0x370c0d287871ea2))) (q (q (w 0x1ec70a8a09028a 0x35f20adc4d31c3e 0xbc636c87f70c7a 0x194c2958be91fe9) (w 0xbc4485859b1212 0x24140678067120e 0x9cc23d848f02b6 0x5040688003016a)) (q (w 0x16841dd88e882b7 0x22ec2db86d90876 0xedc067813f0282 0x29140ad847b091e) (w 0x167403342f181a2 0x13c445288a306df 0x9d41b7892a86eb 0x34643fb8d4906ea))))) (q (q (q (q (w 0xedc06782730db2 0x2fa213ac47b091e 0x25d449e8b8d1a92 0xdd624783b704ea) (w 0x22ec1ba85a1013d 0x123c1db80cf04e6 0x3440a0815b08f6 0x38041b78936813f)) (q (w 0xc5c1398465013e 0x33c09f827505e2 0x56c23d848f076e 0x34452280a50282) (w 0x24bc047892a813f 0x123c0678275013e 0x504068827308f6 0xba047c15b076e))) (q (q (w 0x14b40018263172a 0x23c36d80d11866 0x222c06388a4805f 0x27c12280d4813f) (w 0x2e54333863d1b26 0x11ec66980a50006 0x23c36d8aef1866 0x1d2a001c02f01a2)) (q (w 0x2032017c2370466 0x192c154408f9566 0x3fc794409f8c7e 0xabc18786ae814b) (w 0x165c2ca864b0ba2 0x2b0424b838f01fe 0x145432f89631316 0x386c79a8f1c819f)))) (q (q (q (w 0x2efa068c1ef0bde 0x3bca06ac1c9065a 0x3fc6ea413f8456 0x56e26386648283) (w 0x2a4a122c91d16de 0x3b3419586a9191a 0x98e31887ed10b2 0x9d64808bb71209)) (q (w 0x2c52178c979025d 0x11343a4436f991a 0x40c17843759f82 0xb5c1ba42f188da) (w 0x256409743758596 0x390426c84948703 0xdd21c4c7990eaa 0x41c24b437598a2))) (q (q (w 0xe263aa838909b2 0xd0a1aacfc106a9 0x1b6c5db43bb9f82 0x241436d82748797) (w 0x24541e5892a84eb 0x11362fd85328877 0x4ba27dc0e31b95 0x3562283c533055a)) (q (w 0xac24643298652 0x261a015c38716c2 0x14ca1c3c67b105e 0x31441a3452b9cfa) (w 0xd8229bcfc10686 0x405a29fc35b0d82 0x14cc13e85db0712 0x25fc4ec8d471d9a)))))))) (q (q (q (q (q (q (q (w 0x258c4c580cf0fda 0x1c7438d8725145e 0x417c28a80ff025e 0x246426a891d076e) (w 0x3b845048179148a 0x15cc247891311e2 0x92a1c4c1c90006 0xb142adc1c9178a)) (q (w 0x399402687f28b07 0x3c6410581b28b6f 0x3d6c45845f383b6 0x17d609787230f06) (w 0x8bc2fa8e2f1161 0x1a74153830f0be6 0x16dc322864b0aa2 0x123c2ad8a8f01fe))) (q (q (w 0xe2416281c90cbe 0x17ee11081f08beb 0x80c3258e1d056e 0x156c54781db0b6e) (w 0xb14303c1c90cbe 0x17d416482830322 0x33a2fac389091e 0x26bc18785150656)) (q (w 0x4bc3258179054e 0x156c54780ff0b6e 0x262c0e4865f091e 0x1d5c3af8723058a) (w 0x22e41c486850bea 0x10fc28a85068713 0x92c4ce88d901fe 0x28240bc8a4511aa)))) (q (q (q (w 0xe2446388cf1dc2 0x92e0e48003091e 0x258c4c585d113b1 0x14cc1c787e10b2a) (w 0x98a1c4c5150e0e 0x125c299846b087e 0x22ba131c7ed0a2a 0x1b6c162424b8496)) (q (w 0x156e1d885948a0f 0xf2a2facc7b0e41 0x141c46f860f8ca6 0x76a125c0030496) (w 0x1b74577420b8416 0x22d2125c24b0c4b 0x8dc7e046958006 0x16544b98b188d33))) (q (q (w 0xcac354830f0ba2 0x197c28a80cf0c62 0x3cca067c98b12c6 0x81c0f8413f827e) (w 0xb3416e87488d3f 0xd0c34c8348859b 0x11ac6458b5885bb 0x405a34cc4971072)) (q (w 0x79629b82dd03ca 0x92c43c42dd8dea 0x14de12d827c8497 0x2762358c46d1dc9) (w 0x15667a48e110ab2 0x1b060848d771171 0x384424b831d0d61 0x1ac608489631c6e))))) (q (q (q (q (w 0x1b0e001860f1169 0x6fc1cb83f90791 0x2c74508873b086e 0xd22366c50f0a26) (w 0x1bf616b828303ea 0x47a586cd1071 0x42458e873b037e 0x1bfe2868af08d9b)) (q (w 0x15cc0bc86fd0d99 0xc4412c8109053a 0x1e0c45c8f2f062a 0x28bc4b389631562) (w 0x1c7438d87210e46 0x22c412586c30d82 0x194c0de82748e13 0x35dc38480030d82))) (q (q (w 0x18520dec24b0212 0x10f42f483391f06 0x11ac289827d0e4e 0x401e8d6b0936) (w 0x206c399873b037e 0x243c3a58b1d048a 0x96414e80030d0a 0xc5418881091baa)) (q (w 0x1e5c3eb42459e5e 0x264c01e85091c82 0x126c766853308d6 0x9146ac850d092e) (w 0x194c45c81790dfa 0x3cbc14e830f0d86 0x258c41187830fda 0x1c8c3928a2f12ce)))) (q (q (q (w 0x6f438e871b0e42 0x4242b980030d0a 0x6f6384824b04b2 0x4244b1898b0ab1) (w 0x6f445842458a2a 0x7dc36641bd8c4a 0xa6c14f8ca104be 0x1c84558896302f2)) (q (w 0x35dc38d896718de 0x1bfc46a42758212 0x9d418786e91892 0x1b244de880f133a) (w 0x9143c187ed11b2 0x35dc38d87230e4a 0xf2c46388cf02f2 0x6f446586530c4a))) (q (q (w 0xc12581090ae6 0xb5c11b89d2837b 0x6f60de88788497 0x333213ac03d0935) (w 0xce658e86f50e76 0x7240e28609112d 0x156681d88988797 0xfc22f4c4c11b91)) (q (w 0x72406746158706 0x258c4aa86988d83 0x256a34cc77b0efa 0x1b0e0838057072e) (w 0x3d22366c1091c85 0x258c70886b1007a 0x1ac2374c5150212 0x258c0848e1104ea)))))) (q (q (q (q (q (w 0x1ac630788b884eb 0x2d4434c839705b9 0x121c2ca88e5098e 0x174437b841302f2) (w 0x236c4748463071e 0x1b0424b849b13b2 0x258c31286b10a2a 0x160c45742dd9316)) (q (w 0x2d424782dd01fe 0x1a7216ec0b90192 0x158c2d281910c0e 0x10ec1b185a10abe) (w 0x19142a585511d96 0x160c54789050b6e 0x194c471892f058a 0x2c76a44138c1e))) (q (q (w 0x15440298e1d1bee 0x5e42db81330c96 0x22c40e48583151e 0x189432986a1091e) (w 0x13ec3ee848c8c0f 0x1bd446e8031098e 0x5e429981e5087e 0x183e44b88db11d2)) (q (w 0x183c2c180ff0c0d 0x1f843fa84130a2a 0x123c16e877b0e36 0x32406280b50006) (w 0xb7631281bd0172 0x10741c580090355 0x17042dd8b8f1d96 0x16cc2f782431c9a)))) (q (q (q (w 0xf2c44b86091c32 0xbd436c82c5098e 0x31432980b505ba 0x8bc69c41ab837a) (w 0x14c43481e10aca 0x1c6c3f08133162e 0x3fc28a81790ef6 0x160c76d8913019e)) (q (w 0x23c416285070392 0x1a1424781ab11be 0x33e31286530006 0xf8c24383ab0fd5) (w 0x3a0d5c4c707c2 0x94324847317fe 0x131c0d58487091a 0x2d9c29941ab8ca6))) (q (q (w 0x1ba43f08625087e 0x98a16ec5150ae6 0x37546bd81790eda 0x3242b982dd11f6) (w 0x33aa131c6250212 0xde42c883f10bf2 0x12341e8864908e2 0x23bc4cf81ab090e)) (q (w 0x1d9c53241ab8ca6 0x145418b8dd51af6 0x189413181aa85bb 0xb7435080b50006) (w 0x33c0de86b10212 0x230c45686951a32 0x6ae36482c4819f 0x125a067ca45019d))))) (q (q (q (q (w 0x1c5406b41bd88d6 0x33c43c40d79396 0xf2e2368f4e84c7 0x3b3429984e51901) (w 0x1c236849687a3 0x13d4508400781ae 0x141e08990548827 0x12122b2c1ed1065)) (q (w 0x118c24345b388e2 0x4bc5bb8d6e8b83 0x170605a85c08c0f 0x4240b680c51465) (w 0x258c731460984b2 0x4bc38e871b145e 0xd9a34ac0c50c1f 0xbf44564367886e))) (q (q (w 0xaa40da8eb085fb 0x17d409a4699854e 0x1ac632b8ed08beb 0x4ca374ca4b0269) (w 0x38443a346f78e3a 0x1c263b183cc8dff 0x283414e86350299 0x1c567278596829b)) (q (w 0x5361d286390299 0x5321d2c1090c0d 0x11ac553414d8212 0x130422585408c0f) (w 0x1c8605380fa8897 0x114626084510a81 0x19b2393cb971e5d 0xe54496472d8996)))) (q (q (q (w 0x23bc2cf88f88e8b 0x18e4753474791f6 0x1d9e0b988928ec7 0x35a372ce250dc9) (w 0x18c420d47978796 0x1324242441b996a 0x8dc6cb47a986fa 0x14223dec3490686)) (q (w 0xe644cd45099dce 0x258c29547bf8baa 0xb5c389452b9316 0x1aa410e85e48faf) (w 0x1f760b3835e8bcb 0x10f629984e50879 0x3b0221bc43707d1 0x6406b47eb8ba6))) (q (q (w 0xb3418a8af2901f 0x9f240cc7550f7a 0x3c4456482f97ce 0x7560ea88ac9067) (w 0xdf4264807b07c5 0x20ee16687bc906b 0xf341e3801706ed 0x1bb42368fbc86ef)) (q (w 0x1c52438c05f0e16 0x21c2249c38f0926 0x2fcc1e383cd002e 0x4246ba4715872a) (w 0x32405c86f890e3 0x1e663cc873c90f7 0x124631a84910afd 0x222a10fc21f14dd))))))) (q (q (q (q (q (q (w 0x7040ed48c584c6 0x155c19183bc918f 0xb3662e82cc8647 0xef61f1804307b5) (w 0x126a1edc05b194d 0x3a722abc107073a 0x317441d48c988da 0x3dc2465c16b05f2)) (q (w 0x2eb2467c3951d1e 0x1612468c107073a 0x234e5278bad052e 0xf8a46ac1a71159) (w 0x2c8437a48d79c6a 0x8bc5cf48d998ba 0x23bc20d88fa92b3 0x1baa4b2c51511f2))) (q (q (w 0x233a4b8c2d902e6 0x16c3f08963149e 0xe54550853300ae 0x8f4388874c919f) (w 0x124465c829a92eb 0x35ec69149798c72 0x261e28a81091ee6 0x1ab24ced02d0291)) (q (w 0x7624d1c6790636 0x6948258241012a 0x1fe03b817f00fe 0x35c204acbc51dfd) (w 0x334097417f8312 0x27365a4868c936f 0x2d643c684eb01ad 0x277c35540d79646)))) (q (q (q (w 0x1d5c5a3898b1096 0x19c412c827d13a6 0x277e0bd853293b7 0x17b42538bc90761) (w 0x27b62c985970556 0x27e618e81b919b5 0x1c8c5208add20d1 0x5740a84a2188ca)) (q (w 0x22da511c0af0576 0x341d94a258006 0xaec5118151095a 0x57434d41518d36) (w 0x57633e85450a46 0x19746f98a230d35 0x151433e83ef02a2 0xc45b815d0a46))) (q (q (w 0xaec05441519866 0x19f4238848709be 0x151433e869b116a 0x97421040a982a2) (w 0x5d442f41518c72 0xaee64a88b482bb 0xfc21d9c95518fd 0x7821f7c41d0802)) (q (w 0x31fa200cf1900fa 0x289415d442186d2 0x1aba291cc79095b 0x3d1232ec5170bb2) (w 0xb9c304467d8b3e 0x16bc2d38f1e9447 0x4cc009812e9463 0x6ec1ce814c946f))))) (q (q (q (q (w 0xb7c1678ec49497 0x315451b86f8949b 0x1dec3bf89670dde 0x4cc044853294bf) (w 0x42471b871b0fc2 0x299627983e88113 0x8c43a580890a26 0xd0c1a382df059e)) (q (w 0xd4553408989c6 0x144c51b813309e6 0x38dc3778c55053e 0x2243bd877f12ce) (w 0x1642044c10909c6 0x2522533c6530aa2 0x1f1e23284210f8e 0x2d82003c797000d))) (q (q (w 0x1eda3cbc1b1180a 0x3b22118c2310466 0x237a3dbc3170ce2 0x16e2534c8e10006) (w 0x106a2dcc74b1026 0x32ac3bd48138a2a 0x29d61ca8ace94d7 0x258c5d68c4d0935)) (q (w 0x6245e1835a9527 0x2a9605381209547 0x89a393c2590e4d 0x141c0e481df1d3e) (w 0x258c4c98ea6844f 0xbe438e871b145e 0x2d744064993818a 0x2b062e78628954f)))) (q (q (q (w 0xd02564cb851159 0xfe48474acf85b6 0x2ba61fe850295c3 0xf1a28ec7cf0a39) (w 0x2bc667d87cf8726 0x96406080d30221 0x2bce0608f808223 0x16320b8c1711a11)) (q (w 0x2145d64af98dc2 0x2164c585d31e7a 0x8ea050c0a11e15 0xc6c64c47538ea6) (w 0x47e08f84b4962f 0xe7e2c0839f0afd 0x13cc3a5879106e5 0x15fe1878e0c896b))) (q (q (w 0x28bc4aa8ba51d11 0x1b8c61945818332 0x2b0e5618d6a9633 0x174c338898f0c25) (w 0xd224c7c5a70b36 0xa258dc23902ea 0x12ec255402980ee 0x9646d34b1f8caa)) (q (w 0xee61dc855e9643 0x1bd211dc05d0475 0x17f2592c0bb0196 0x2cde2cb85910452) (w 0xd6e1ad8a2d06c1 0x13cc27185131421 0xb940ca900c9693 0x28742454b51858e)))))) (q (q (q (q (q (w 0x2dae263848496d3 0x3a5a5b9c4c30669 0x13142464b798ba6 0x2dfe3188498898b) (w 0x12225c0ce6b1551 0x45452a40ef81de 0x295605c86ec8913 0x2e362a68fc718e5)) (q (w 0x2b0e2328ac312bd 0x14cc10a83111691 0xf2a5a4c3490686 0xa2a1e5cccd0ede) (w 0x121a348c6470d22 0x13fc508476f8996 0x236441d4b9189d6 0xba45c8483b8202))) (q (q (w 0x23c37342d585aa 0x23660318a5c85d3 0x199a52ec653151d 0x2ddc0994b918dc2) (w 0x15aa5cbc1091572 0xb6c37545bd8b7a 0x144c21787069747 0x6ec19d8132974b)) (q (w 0x18cc5f5433b80ae 0x2d1c423827b175b 0x169c6b487ff0ff6 0x15c01c8132975f) (w 0x29c057815e9773 0x57e2398cd8815f 0x8f25dfc4111e6d 0x1bd43a78107206a)))) (q (q (q (w 0xd0c10a87490e26 0x13042a14bc18692 0x211c5d682808983 0x35a43ff87fb168e) (w 0xdfc0774bad8b4e 0xdfe236860681df 0x50a262c0eb0989 0x31457e46078996)) (q (w 0x1aaa5e4c25902d6 0x262c06b89e7082e 0x1dec00c80bd0072 0x2e8c57e8da509fe) (w 0x19c412c8a870686 0x35e17083171792 0x24c64de83351261 0x524243802516a5))) (q (q (w 0x13160c184c51a66 0x258c7a38bf10935 0x27d42434b538212 0x3e3a4fac47b09ee) (w 0xdf45544ba3862e 0x2776320863f13ba 0x2aa658186331b49 0x131626880eb0989)) (q (w 0x30ba5e7cca518c1 0x8ac0f84be7862e 0x116622c8a7897d3 0x185a53cc3eb0b95) (w 0x2407d4617894e 0x1db44028ad097e3 0x2fce11c8d5e95a3 0x18b4315820d17d1))))) (q (q (q (q (w 0x91c0d94be9856e 0x1fe41dc899a848f 0x153441f8845149e 0x15bc2018aac8773) (w 0x31fa201c1a90ada 0x305e2d38aad8b36 0x30063288c0100dd 0x30864258f15107d)) (q (w 0x1aac42c8ad110a5 0x205e40b895095a3 0x205a611c3911e91 0x193a40bc5150212) (w 0x29c05584af09ba 0x16c02b8b2289bb 0x2260bc80889857 0x195425c846f0955))) (q (q (w 0x311610080d48957 0x3a4a5c94b1421 0x138429047898f12 0xf478045218a66) (w 0x1a603980689893 0x1ab2039c3eb0a51 0x91c0ef45298bca 0x1544791424783c2)) (q (w 0x25247d48b588bcb 0x207a356c5150bbe 0x1cc1c543b38766 0x3d607a898080e7) (w 0x26066d690631b31 0x2fc2626c21b0e91 0x5dc6db400d801a 0x314665f83d097e3)))) (q (q (q (w 0xfda62ec05d0e11 0x260466043f78cf6 0x31a623784b91ae6 0x2d62365c6cb07ed) (w 0x1b1a637c0b71856 0x2d52252c4a1094a 0x17f25aac95512de 0xecc3094c738456)) (q (w 0x4da1d9c5d30b36 0x2a247c841378aa2 0x25544e483690b4e 0x3f041fe87549513) (w 0x2754355868d0a36 0x2d1c4c5884b1d82 0x295263dc6710eae 0x14542954a558192))) (q (q (w 0xadc10185fa8a57 0x227a640c1d90bf7 0x23364668885018a 0x3441f5841d1581) (w 0x192c6718243196e 0x194c52e8aff00de 0x11ac64486ac9583 0x158c4a4849b06da)) (q (w 0x25543e5880519ea 0x153428a885110a6 0x158e2ce8f79072a 0x11ac356836d0eb9) (w 0x343c24d8cf50072 0x158c2ce8c251292 0x21444aa8515072a 0x214c4028a9d0f96))))))))) (q (q (q (q (q (q (q (q (w 0x13bc4d045638a9a 0x5c1b945638ac6 0x125431a8c7086e7 0x1ab652789630936) (w 0x14123aec6351b29 0x3f921f3c50b07ce 0xaba282c65f0756 0x197c0e68bd70456)) (q (w 0x2f5e15b8a288a17 0x2b45eb80b1183d 0x28a40538c1e8163 0x2c432782bd0586) (w 0x2c613285510cbe 0x6b42b6820d167d 0x2c42a881cd03e2 0xaf4132835c857b))) (q (q (w 0x834147435d8cbe 0x7c25ebc1ad0ada 0x164c1ae8bd7182a 0x154432f80b1057a) (w 0x13a460940b184ca 0x3a15ec1b104c2 0x15bc01684e90a0a 0x9942a881ad17ae)) (q (w 0x73c84f402d8162 0x3c13285510cbe 0x9942a882bd0162 0x18542de83f0857b) (w 0xabc161864f08e2 0x9942c783b1009a 0x154464e8d3b03e2 0xb0e2f6865f057a)))) (q (q (q (w 0x38a21aecb61001d 0x6c41ae42c38586 0x164c0e7835d801e 0x197c15e80b10aa2) (w 0x2f5c240856e8b1f 0x1aec196864f035a 0x13428582af179a 0x15441ae81cf0fe2)) (q (w 0x197c15e80b104ca 0x98400741ad8b1e 0x163c0d682c30a0a 0xd720d6c0b10aa2) (w 0x3f920e7c5510162 0x1732157c65f075e 0x193c0e68e4d0d26 0xfc4341847503e2))) (q (q (w 0x15b42748385051e 0xb400781b10ade 0x73c05882650cbe 0xeb41d48551055e) (w 0x2bb2016c1ad1c52 0x20dc19940b188ea 0x22120d6c265170a 0x229a0e6c8830006)) (q (w 0x24644a181cf89fa 0x101c2028d40851f 0x39c426b8a10855f 0x114c1f142bd93ce) (w 0x1e6483042c386f2 0x2d0414543338742 0xa720d8c2910362 0x3e421aec29b20c2))))) (q (q (q (q (w 0x1cd44e58b2508d2 0xde602b805b0e62 0xb7c1a081f90d19 0x254410e89d4870b) (w 0xeb651a847e8753 0x11940848a85053d 0x101e32a8b34880b 0x1e5a229c27300cd)) (q (w 0x130c242448181f2 0x163e2cf8b788a17 0xcca2e6c5fb17d1 0x177c4d64333807a) (w 0x3c6078876e8bdb 0x2e9230ac4c713b9 0x7ac06846838722 0x1a4e08486fe81a3))) (q (q (w 0xee235dc3f51cf5 0x197c4f643b98b3a 0xcee082833a8cbf 0xf82118c2311dd9) (w 0x230237fc07b099e 0x9b43c447318006 0x1cd6193840a84db 0x78a3b7c2df19fd)) (q (w 0x13f44604789804a 0x69c86047978006 0x14a23ccc5512062 0x3fb440d83e90a32) (w 0x1fc60f58c108a53 0x4d4099810520cd 0x9346418d769037 0xfa440d805b00ae)))) (q (q (q (w 0x1384277817916b2 0x419c7ca483789da 0x206c02d80570df2 0x18640fa85609037) (w 0x211c41188450ff2 0xb9c4c849ad8c6a 0xacc158829a9323 0xc5c77b8fd68563)) (q (w 0x10447fd42b382d6 0x258c6b58f2f092e 0x125a4e5c10912ce 0x27760848d6b177e) (w 0x15e42bb8c5b1ad5 0x236c5e788e493db 0x7c251ac8eb11da 0x16fe325826b0b7e))) (q (q (w 0x87610c821d0b09 0x96414d8c0904f9 0x2b365668130950b 0x26ae23289ab1d4d) (w 0xea576c4651f21 0x167c0404b358b42 0xc5c4bc8d3e9683 0x184c0c8856692f3)) (q (w 0x2b1a1fdcf8307f6 0x271a2b3c1750472 0x35724e3c9c912aa 0x15f44ec4b6188e2) (w 0x7845308b4296f3 0x724381865e94c3 0xd5e12783568cbf 0x1c6c39287ed0a55)))))) (q (q (q (q (q (w 0x1b442f58c00974b 0x2efe8338cec8bd7 0x2992191c1c90645 0x2f5e7d685130a1e) (w 0x31021d4c5150751 0x3cec6f147418e82 0x31f20a3c147178e 0xfcc3a48a110f1e)) (q (w 0x1e3e28a8f8687e7 0x2f1e167825f1b49 0x2fa63f48a5f17ad 0x3d6c4f88783036e) (w 0x6de0bc81090466 0x27c60848be90f05 0x362292c1090a49 0x4bc01a8037080a))) (q (q (w 0x400281090266 0xa6c01e8b748003 0x1c6c4b38963053e 0xb840f487170002) (w 0x3ecc1a383430466 0x60848bc70a4a 0x259c4b18b750535 0x15d442c8fd6800b)) (q (w 0x27b414f84050eda 0x36618b810908ca 0x38a20f4c81b07d1 0x1a841498095094e) (w 0xb3c16f8bd0812b 0x27b60d182268e2f 0xf4c03e8025035d 0x76c6fb8249040a)))) (q (q (q (w 0x13406a81a313da 0x2a420d7c1c91c52 0x1040e8420589c6 0x26c2124c1db03c6) (w 0xde40cd43d3820a 0x49c1588b1c86f3 0x2232093cc551856 0x22b2063c8a7018e)) (q (w 0x286c64b49ed96ba 0x157a5bacb5d154e 0x7145ba4be986da 0x6c3a04b758396) (w 0x30062a88d3a8037 0x19e412f831b0569 0x300c70482909813 0x304e278891a9823))) (q (q (w 0x121c24584c70715 0x14544bf8da4983f 0x16d24bfc1791af6 0xd0468284170c0a) (w 0x1df442589510d56 0x1d5c5178b471316 0xcac6a38e228b6b 0xbe40b5868e8657)) (q (w 0x37ec0d7813e8d1f 0x2ec209fc1c91c3a 0x1a0445641af97c6 0x22fc57c88b28d03) (w 0x2f8e2be8f4895f3 0x1a7a542c1091509 0xf645378a49044a 0xd7c1b082b70b9a))))) (q (q (q (q (w 0x173637082510cda 0x22fa34fc67114f9 0x244a2e6c8b30b9a 0x34c2537c4f709fa) (w 0x29be53788b509de 0x17fe31685ff0c4d 0x1b8438c8b1914dd 0x1ac0d98a4894df)) (q (w 0x13c448f4a7d8012 0x1d7c39188711222 0x2272612c0c50506 0x3094620c8b70006) (w 0x18ac1ec8a490322 0x2c9c11482c90602 0x17cc2e18a7d03a2 0x94458c827302ce))) (q (q (w 0x19a453486250cda 0x74677086e10e32 0x18b42ff83d9043d 0x16ec0e8421f84a2) (w 0x29bc4608625043e 0x22cc33685cd0d42 0xc48e41d18dc2 0x87e3fb8a451402)) (q (w 0x230458c90991239 0x16643708719043e 0x2be443c88b303a2 0x87e2e88b2a83a3) (w 0x230427784fd1a61 0x10643708719116a 0x22b437086670c7a 0x22fc2e681d11166)))) (q (q (q (w 0x1e00c800683a3 0x3d321ecc76d18ad 0xfc152441984ba 0x3ebc50845c38082) (w 0x17ce65488ac8b9b 0xa0a2ffc18517c1 0x48485441fd83fa 0x2d32315c64108e6)) (q (w 0x33448b462d89de 0x1b8436a85fc8cd3 0x2b3c4208d049403 0x131c25e8a689083) (w 0x29be54c89d49493 0x1544818886f0f31 0x2576165895c90df 0xb1430e85bf0cbd))) (q (q (w 0x160a2dfc551193a 0x27245bd45b78b6e 0x197e414881f168e 0x38a42db80950c2d) (w 0x2562a881c91412 0x1b9a2dfc5bf1411 0x247a30bc91f04c6 0x14141364a7d8006)) (q (w 0x3ccc2df8095027e 0x37da04ac551115e 0x10941ea8e13188a 0x194c3f985930e06) (w 0x7b4205413f8392 0xe3464f426d8c96 0xd3413682550016 0x1ae42fe83eb0392))))))) (q (q (q (q (q (q (w 0x9563258c150816 0x9b639a82e90365 0x2bc460862d1171 0x8241038625069e) (w 0x3c053826d03da 0x95478c81db187a 0x2a3c0e48c150d72 0xb1461f8e1f0ca6)) (q (w 0x192c2058f050b06 0x9b212aca09027e 0x29c100822101aa 0x2c0078df703c2) (w 0x95451e83ab07aa 0x160c09f864b0816 0xb1470f8c3f1e0a 0x16da06ac1c91412))) (q (q (w 0x4fe32587f3094e 0x194c5e286b9054e 0x9561628a090392 0x194c153813f0549) (w 0x3d6a09fca090392 0x283c373426d8e02 0x3c641a685fb03da 0x7243298b1f0ee2)) (q (w 0x31cc21483eb058a 0x192c6fd86490c8a 0x4fc1158bcd0fe6 0xba604a80d504aa) (w 0x240c0bc85a10141 0x24844798925110a 0xe36373861704c6 0xe341448201141d)))) (q (q (q (w 0x22fa100c22f0dce 0xda42328a3b0b42 0x23cc59a88f6871b 0x22ca1eac8fb11de) (w 0x64445d88b7071a 0x22d44068289016a 0x17ec10084c30a96 0xba432981c9069a)) (q (w 0x2f343f986450c96 0x9541158c7307d6 0x282409f830f0ba2 0xe3604a80d5058a) (w 0x22cc5768ec70f89 0x23400780af0f46 0x7b40d98df7007e 0x8bc187800b0aca))) (q (q (w 0x17ec32981c9069a 0xb6c504853d027e 0xb1436d88c1115a 0x22d43258dfb01aa) (w 0x2102205ca090986 0x249449485a70ce2 0x8bc09f830f0816 0x35416286db1182)) (q (w 0x23c2205c8bb115a 0x130c1c6840b07aa 0x194c1a685fb0402 0xc3c50482c50392) (w 0x191463983eb0ba2 0x8ac5e687f30c96 0x25406a8255027e 0xd3c04d420185d2))))) (q (q (q (q (w 0x203204dc1ed0412 0x26c0f881b3056e 0xfc03e800f014e 0x80478c81db03c2) (w 0x10ac67582c50392 0x1fcc3258dfb18e6 0x95409f822b179a 0x2c2a03ec09501aa)) (q (w 0x7840078565004e 0x4e409d81150646 0x37ec03e82270a0e 0x33ac21587f30c96) (w 0x9541158c73179a 0x35409f8a090392 0x25c2b2407d812a 0x359419181e1004e))) (q (q (w 0x89c28381390276 0x233413640278392 0x185c1318e2f110a 0x4fc187840b0dce) (w 0x354162834d045e 0x1b9a04bc6530392 0x23cc47882630986 0x234057809707aa)) (q (w 0x28a40d98df70122 0x4842b281ed014e 0xd3407f8a090016 0x17ec32981c9058a) (w 0x109c01380d5027e 0x13425383b1083a 0x194c06a8a09027e 0x22cc5ec88b4811b)))) (q (q (q (w 0x307c45f88bb1186 0xb2400f8cf31182 0x63c67986e6803f 0x6cc145801f0a7a) (w 0x644053809b0e6a 0x3c640ed8401001e 0x7243298027011a 0xfac324813f058a)) (q (w 0x129c1d88427083a 0x7e02680d51412 0x9e101820703b5 0xe2c283848b09a9) (w 0xec41f58a09001e 0x684113408d81aa 0x29c046400b8016 0x32bc72e800b001e))) (q (q (w 0x129c3228649003e 0x2ca44b984a9009a 0x282403e8a3d0b26 0x25432981c901aa) (w 0x71475a400b915e 0x13665e81e4803f 0x1f66c084fb001d 0x397a046c4570a91)) (q (w 0xb7c3a540919aa2 0x26e2618a16812f 0x2f5a053d0671fb9 0x25bc55e40d58df2) (w 0x2fd2090c5a712aa 0x2eec005413992aa 0x13cc102418f9172 0x262c72f83a90a56)))))) (q (q (q (q (q (w 0x72642487e9107e 0x225a0f6c5ef1581 0x21441b7420189ee 0x10b438342058fc6) (w 0x2c5ab8278840f 0x8ae277818e844f 0x22dc12acaff1169 0x9e436c88c10456)) (q (w 0x1b64460422b8016 0x9b6005827904c7 0x1b0409f877b0afd 0x8ac11388af031e) (w 0x37fc43c413f84da 0x9b445784ef116a 0x7b209fc13f031e 0x13547158ce3033e))) (q (q (w 0x1b640c7852d012a 0x22bc335826504f2 0x22d215bc00b0ca6 0x63c54a82e989de) (w 0x302c50e432384da 0x4b21a6c265035a 0x18d41b683bf1f42 0x126c41c85331856)) (q (w 0x1f2c3f488c9092e 0x216442988570e4a 0x1a0c2718b59162a 0x8144aa834d01fe) (w 0x228c27981c91f96 0x19c428a857310ee 0x135415b84f706e2 0x22b433588b30646)))) (q (q (q (w 0x8ac247826d027e 0x14b430080950ca6 0x9e437088af031e 0x230204ac2270016) (w 0x63c52e812d85d2 0x25400582790db2 0x38344f48950812b 0x1b4404a88c2827f)) (q (w 0x29b2005c2790016 0x20844ee40958006 0x139c4b389630e46 0x257c3ab875f09f2) (w 0xb6c2328109019a 0x2e420c7c0031182 0x71472641c98ca6 0x377c01286fa840b))) (q (q (w 0x194c33387992062 0x8342e742278aa2 0x6f628781bc841b 0x8ae0e2823f03b5) (w 0x1212136c61b0ad9 0x334213cc46f0972 0xbe215bc8ad01ee 0x3dc85c43238212)) (q (w 0xe0c6ec8c10869b 0xd3e2a8856d1b9e 0x9f21b7c03713b9 0x1d7c797829d063e) (w 0xc7e12c81090ed6 0x7d43a58bd71781 0x1fa43bd827b0692 0x1dac4b38a2f0e46))))) (q (q (q (q (w 0x32405c81790eca 0x3884682427b85b6 0x25bc4b18b7f0e96 0x1c7438d81f50a26) (w 0x4cc5cb8b5b12b6 0xa747728035007a 0x29cc18a831104f6 0x9640bc810905b6)) (q (w 0x15cc46080c90172 0x2c0918273019e 0x33c46041f59162 0x35ba13dc12304e6) (w 0x28bc13d838b85b6 0x4240fa8d770e3a 0x8f20fac8b10016 0x2d243a68bd706a2))) (q (q (w 0x1c943f687110e96 0x1e0c1a18311062a 0x69c1a7427b8e46 0x2c263827a871b) (w 0x1d2c5eb427b9536 0xc54188827b1232 0x1e0c0bc8343173e 0x25439287ed0e46)) (q (w 0x9ee00581091aee 0x2f5c3a58315036d 0x192c4b043a982f2 0xec607b88110516) (w 0x22d41d883a9114d 0x9ec16482e1059e 0x25439287ed0cb2 0x9ee00581091aee)))) (q (q (q (w 0xb7c5cf8237117d 0x5e4005810904f6 0x196445f427b8cb2 0x13cc1e586f8877f) (w 0x259c4b187e917ae 0x1dec3c185250026 0xefc11b834916b6 0x2c084857305be)) (q (w 0xc441d442df82f2 0x1e0c29289f10fd2 0xc445e343bf82f2 0x314c0938ef88797) (w 0xefc0db80890686 0x1c940998f4b146e 0x1f844b187ed0eda 0x4240bc83cb0752))) (q (q (w 0xc5419c8d968113 0x4cc51b8f4b0112 0x1f843b6872512c6 0x5e41e583a90fda) (w 0xb7c00585730212 0x1fc4325828a8113 0x22fa093ca4512c2 0x22b432c827b0112)) (q (w 0x22c40fa8a451182 0x2264618d551186 0x6de2a8840310dd 0x126a0fac23913c5) (w 0x304213dc10d072e 0x1eb443c42df834e 0xb1c2e643398ca6 0x20ac4d6832a8753)))))))) (q (q (q (q (q (q (w 0x152c1d4883f1316 0x17442ed85d900de 0x168427184f30122 0x19c40058259087e) (w 0x2ef2195c5a70a2a 0x13bc19c43bf9c92 0x102e31288c10807 0x102e20582f710f1)) (q (w 0x21e4212cc85117d 0x59c6d244279172 0x2a6c26889fc88af 0xc5c4ed44a78672) (w 0x2c46184a70953 0x22e47be88ad05b6 0x3f444444a7884e 0x2e6c0db89a5110a))) (q (q (w 0x194c2538a9b0cce 0x1804342833908f6 0x21fa07ec8b9084e 0x102c45c80fd1e72) (w 0x73479c891e81fb 0x11ec07e88c10006 0x44207ec4030672 0x289446041118072)) (q (w 0x3f619c80fd0807 0x1a6c250801f15a9 0x1b2433d89bd07ee 0x44414c43398ca6) (w 0x3562088c2590536 0xa6629380b1057e 0x9be33f826f1ad9 0x3f607e8b8710f1)))) (q (q (q (w 0x2d5215fca7d1225 0x3b5a205c5a706d2 0x152c4ff41ff83fe 0x129e2388486884f) (w 0x14162d38b9d16a9 0x141e2fb8ac50d65 0x22b2293cb991b9d 0x1b241fb452b8516)) (q (w 0x14f64bd8b4487ef 0xaca2a4c109116d 0x1744159456585c2 0x227c2b288f28567) (w 0xebc2ca45658ce2 0x23cc170889e8aff 0x2360c3808c8b07 0x16de2af87fb0c75))) (q (q (w 0x1e7c2188feb078d 0x14744f245bf903e 0x37822e6c8510b7e 0x32fc5ac85cf8bb2) (w 0xa7c4338d6a8c2f 0x2164429876d0f96 0x3f408483171fae 0xf6442c461b8016)) (q (w 0x42418b8fd70c36 0x13521ecc00b01fa 0x2a6c07e81231776 0x149e2a885268c37) (w 0x18d6478800311e5 0x186c57786db036d 0x22b407e812309aa 0x19c41ec461b9536))))) (q (q (q (q (w 0x194c0db866687b3 0x101231dca9b115a 0x299c2c9838f036a 0x230c18b83d90ba2) (w 0xafc460863b1cda 0x133448988f5123e 0x3f400586530c36 0x89a15fc5511536)) (q (w 0x2a6c45682bf097a 0xafe25d88b8844f 0x395414d43d99536 0x164e18b86390c62) (w 0x29a30dca0b1535 0x139c5768d6b2056 0x1c6c4e484f912c6 0x1f0a053c4650e3a))) (q (q (w 0x18ee07e83970722 0x29c31d80610261 0x2c07e81090c36 0x2f540fd837880c3) (w 0x25542d0902f0816 0x272457680cb06d2 0x119408484990f92 0x146c5488fd6814f)) (q (w 0x84446186711f0e 0x15cc06388111cba 0x22b407e81230016 0x2bb40538bbb016a) (w 0x272427c885709ce 0x18424c87c915ba 0x3f430d84650212 0x2eec1ea40618016)))) (q (q (q (w 0x2a6c26686530cce 0xb245e5406180c2 0x25542058a89205e 0x1734053c5a106d2) (w 0x169c33884f909ce 0x397449288c30b42 0x240c47983691776 0x1334456800b00c2)) (q (w 0x1b6c33340619536 0x18632980611182 0xa6c815906f1f75 0x1f244288fb3053e) (w 0xc5c338877d0eca 0x215c05a8a20818f 0x1d2c108906f1022 0xfa42a787ab04be))) (q (q (w 0x25bc27c8b0d0eaa 0x2a5c28c88a3018e 0x19c418b8f8709fa 0x2eec72e89371186) (w 0x133448388ad0ae6 0x2c07e81091536 0x248423280031182 0x89c45c806111ee)) (q (w 0x2c340cd406187b2 0x31c1f4896f0e6e 0x18dc31c8cf50ac2 0x2fa42d386710b42) (w 0x255431b85a70b42 0x210a063c639018e 0x7fc2e88c8b0a96 0x3f4c7388fd7057a)))))) (q (q (q (q (q (w 0x208c42c8c67161a 0x1da43b6895512de 0x1464063829b0eca 0xc5c7c385a70a36) (w 0x230c46085a10ce2 0x2eec72e86db1232 0x133408489010cce 0x23c44898911122a)) (q (w 0x15cc11383d900c2 0x2a6c07e800b0ca6 0x23d425d88f280c3 0x34d415c8de4818f) (w 0x300416f9031034e 0x149452f419b8aa2 0x13fc0b583e90686 0x22b41648b5f1142))) (q (q (w 0x146428d83170212 0x2c07e88f51f0e 0x18426184b9123e 0xb8415941ff9536) (w 0x3dc00788a11b8a 0x7fc50d880d01f2 0x3f400588f5040a 0x130c32c88c30ce2)) (q (w 0x194c4568a9b00c2 0x5ac1708ca0844f 0xace05a80f71142 0xfac20e820d0c51) (w 0x32dc12185ef01a2 0x192c159828b03fe 0x230c18b819b044e 0x22b432986850cb2)))) (q (q (q (w 0x247c08488f5098e 0x24bc00580fd0972 0x34654d80610986 0x24bc0688d191181) (w 0x34654d80610986 0x27da0ffc551155d 0x394601800f0396 0x2fbc0478ab301f2)) (q (w 0x1a3c05a808e841b 0x1df2047c22f0482 0xd0c765854b0272 0x286c34882c90c9e) (w 0x3c134847301ca 0x6440d2808f11b2 0x7fc21d85a1041a 0x230c18b8ae310da))) (q (q (w 0x22840b58667148a 0x11ec45686530ad2 0x42447a84c7120a 0x18426184b9123e) (w 0x180400580fd1536 0xe44710408f81a2 0x18cc0028e371606 0xd0c6d2877b14be)) (q (w 0x4240b582e10002 0x168409086f68003 0x784495819100a6 0x4e607e8bbd03b6) (w 0x18cc1468beb1d75 0x25bc4b3829d04ae 0x482106c71d0e36 0x90649582278b42))))) (q (q (q (q (w 0x232c0c881a70efa 0x4cc029805703c6 0x22b409c81b5041a 0x247c08484c7120a) (w 0x5ac068800b0972 0x130c47a82e101fa 0x23c4608a9b00c2 0xb841d888a08273)) (q (w 0x211c5f5420d8592 0x15843e487fb16fe 0xe3c2d085a70242 0x258400f892b0a96) (w 0xd344088191034e 0x247c08484c7120a 0x83400580fd0972 0x180432986670dce))) (q (q (w 0x23d404788c101a2 0x22b40308a9b0986 0x1c7467888ca803f 0x902159c16b0efa) (w 0x4e2120c191034e 0x141c01382031742 0x9046028e511a06 0x440683150566)) (q (w 0x241400f88a1024e 0x12e448f8109098e 0x834350800b01fa 0x180432986670dce) (w 0x23d404788c101a2 0x22b40308a9b0986 0x23640b589588003 0x3a1c00788a110da)))) (q (q (q (w 0x2d407c80e501ee 0x199c373820d0002 0x131c48288ad0ca6 0x12e448f810911ea) (w 0x3f454d80610986 0x230406886010016 0x13fc7624001811e 0x7241c68a9a803f)) (q (w 0x39475b4027915a 0x300c55389f701f2 0x2faa030c22b16ba 0x2bba047c67105aa) (w 0x4068c8b90dc6 0x49e312812d0003 0x8fc3258bff14c1 0x2a9c145800f03de))) (w 0x69417d80f71432 0x194c0e48d5500c2 0x273 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15502934068),(1,16979255381),(2,15237402456538739040278),(3,6936816843473492732752789715984390),(5,1892406),(6,810733705035423879),(13,27203930345656096844718101),(15,314474552415622766047407734813),(19,9298199470571913748532),(20,887303694860787849),(21,1031448573979041925),(22,127008962437301),(23,1842034374364053553),(29,141294224203861),(37,972869339471618183),(38,6490685544094246522600269032103968),(48,628947897750357083348448747684),(50,8892303531561723240583),(51,57180443811892),(52,110511187443849),(55,130857387704417),(56,10268852361),(57,76775202269755489650253956),(62,972894630990553222),(63,815237854485684357),(64,57180443811905),(65,104465887043734),(66,68625107374388231244060619943562633286),(67,15237582613718174720022),(68,1040400789665407001),(70,9445746394416463192209),(71,940872817863856754115484172317),(72,2576175538829796663165456852115536),(73,132502896558213),(74,6510272597),(75,15089999637986056552494),(77,123709353894071),(79,124807321936022),(80,2292184663456931848695686485114912),(81,1270064574820999191),(82,140200014872599),(83,126037194979191856927776841),(84,9445872500154973249752),(87,6936696433976968110220),(88,9335160511064878801074),(89,100067639189659),(95,3288653861),(99,977386678698819648),(103,9335092931777203462169),(104,15503728736),(106,7139717699650942798592492047482884),(107,38388006751547119590703133),(108,2576168108771450962651477491245081),(109,7969714102104837243029),(111,1031441426146336915),(115,1013428673951506582),(119,7969952822025367265413),(120,117112082702489),(122,117108525670534),(126,1892376),(135,16175005889),(136,767548819398283230912360677397),(141,968374535333134468),(143,4990022472863264961743147158880390),(144,126035128889807458127020068),(146,623994323798635246088541937828),(147,127007821668404),(150,16913170529),(155,139103724937389),(156,1040448624864436381),(158,139103590326408),(159,314474552489441271389002047513),(160,11437661439067005837365),(163,65289410746611903988179080),(166,31435871731111196889497625),(167,1108009767241474203),(168,8458012418422933911043585872134150),(172,1441187619047448597),(173,140753998880969),(174,79169199546393),(175,972894630655205523),(177,16510427289),(178,139104999973052),(184,12986944728737324965905),(191,1013431976446140573),(198,2089176),(199,252566065287064981705584975897),(203,140747689345048),(205,74357830277400644816642229),(213,17114833079),(214,9076662876011016405140),(215,945894393560867997995703713862),(216,1031427680908771462),(219,636377351374798795739309441205),(222,1540284404982276118),(228,16175128769),(230,1139528367697231896),(231,1080949680865411157),(232,12952928328),(234,117110941622324),(242,122113314269304000203890720),(243,127007083233415),(244,5679297543922090788354788400824345),(246,41875570499936544829734037704378916961),(250,34155733495845923638968337),(254,11363685274753373151252),(255,77682819003198644076322997),(256,819740902477799478),(258,1108018014988288175),(259,63169953166600872457928726),(261,130303940468902),(263,406085441049237386496783466528),(270,13208337187766832455727),(271,77380550699842283129634927),(275,126035128889805806980530212),(280,2271852729299684337516471925555249),(285,752689609143123117229390110729),(290,124830113842983000930181145),(291,8412584591306825728132),(292,1035927981665927332),(293,38387564029689350561570836),(294,1787959290313760772),(298,1761364),(304,1031448572972146821),(305,17248952444),(310,9482711952803915120804),(311,9335092958719131476115),(314,1022576859608056048777141886980),(315,1153060609606402205),(316,14430150852),(317,12617996332615961337863),(327,1135039061721055344),(332,77078356160943674766319803),(336,118760678604872),(338,104465886920854),(342,2892057),(343,127008962617485),(344,1396149423549374486),(346,126035017979635242799349786),(347,959372834509135924),(349,16980385876),(351,14564384864),(352,16175079607),(353,8892303538159263228040),(354,2097335),(355,14020088513050473570349),(358,19647295278696244109811718),(366,38386973832963681350492182),(372,14228103265),(373,19345063877848428137775132),(374,37479061866046405432614940),(376,3468379716618840866835),(378,16980517080),(379,12953264224),(380,10330469431197724491796),(382,139101174472756),(383,11363937476332505939988),(385,314474553079782138635239276582),(390,4685968444562810036279),(399,8681183309034956741965301579718676),(401,84628017399257081986621460),(402,140200686117036),(403,106115691372716),(404,9408979010356339785782),(405,4685551092996615636556354010292277),(406,140200551833772),(408,139650863194294),(409,3763487111394867273767),(410,17114603736),(412,1148557008704299165),(413,31132533327436932286980103),(421,9445881507353825214624),(423,623994323872435741979428954276),(424,1080973868241920017),(426,8194407945057408445782999397826580),(427,869299194304897169),(429,9445602263833949544608),(430,93702598165046504173256710),(434,4169428086951154196532),(435,99135754586083817758990406),(437,38387933023129165116063788),(439,465523227430422366376545512327074008997897),(440,702645111263600673),(441,11953868503918762827785),(442,1000293939306747561356342763552),(443,6653432566578965862614287772098630),(447,3210107310480587538436),(448,28412966809682178847457300),(450,114859759342613973703311405),(451,140754603188397),(452,571978473257269585834351525910),(453,11363757335096324431892),(461,139103254331488),(463,7261909808262209505806627541467208),(465,54504960150234700186573878032471719961),(466,26296350433634148407255060),(467,702645111263764504),(468,63140865403075486146672815893079564334),(470,25692699239116721896062996),(473,38387564223370526038982704),(474,31133160660864922755940356),(476,115154243088435036375621705),(477,122113314269277611589206048),(478,972891882211803271),(479,103371681004228428692119574),(481,140203236565199),(482,9113723013288842141860),(485,4611978784842451255318),(488,119696643086577025620901917),(489,10330505474288394600455),(492,15503908960),(493,99135754586070623149301765),(498,7379400274594278998037),(499,1567320846488993820),(500,224306412503116),(503,130306759336135),(505,2535501770319533159010086364217348),(507,140204713099486),(509,4103821706203903171615005449897529867665621038),(511,596759038729710496407606395012),(512,7379490354287904686214),(513,14362312789),(514,26297272838396777641328665),(515,1761433),(518,911161349783880523632710385692),(519,125909182521525),(521,29319771890900685065388061),(522,15237582624165011775561),(524,15385134050510213914643),(525,4685981958111276752969),(527,139101643718728),(528,107598382910852910686052425),(529,9076770979996205965462),(530,15100747888),(531,127001042903137),(539,15052980062794308763721),(542,123323420617480157859676189),(545,111225344864159680946511889),(549,9445746397715535356105),(550,279807698175895012607363776544),(552,9445746397715535339721),(553,99512782348373),(555,48661662595474572460834838),(556,9445872508949925068945),(557,77681785917965522519097480),(572,272378244514577835265767391305),(576,125908377051269),(580,1148518522441375879),(584,108202919607636519708975187),(585,6288156113455150677474847945580594),(594,77078245444445487419154622),(595,120411020501140),(596,314474553079606474609265123348),(597,122060220833990),(598,16980386006),(601,7969952822025367494789),(602,2535541386214179020600826898251780),(603,125908511531209),(608,8302034749398523125920),(610,123709353599129),(621,16174022680),(622,609134811717862121814629720211),(628,8449626715836416032917),(637,118761551274131),(641,3542180232303420735516),(642,8458299659200478544801664596746300),(644,4575197900431155626012),(645,123709354033348),(654,3542202753600629358668),(656,7139720170694912253544096588202016),(657,2072801),(658,11843201538727830822919),(659,127008962617508),(660,1010274529158620955365293539404),(661,103366039601204),(667,1387141674538803220),(670,21103786620222760761853058180589027350),(671,1153060605781311648),(675,279807698323500492044639010848),(676,117651435364375),(683,12618036868861837647879),(684,1013415480079679516),(685,71939609626716073085943942),(689,7768700182563646550120300613918744),(690,4340911071309336057725965411213337),(691,96718751551107551914565649),(692,139102516584605),(703,1071983719336951943),(704,126034501659974902866935813),(705,7896071240446439505981),(710,17181515929),(711,108203546837467422681391177),(713,4685968436315331944470),(714,130857387475110),(716,2089201),(728,11006255143),(729,120411020501188),(730,3445638017387039247832875377553705477236760620),(731,302090014420140066838627778610),(732,37480722248663321169739820),(734,1085493419445952708),(735,125732454690528032190963780),(736,118761550667797),(737,104465886683271),(740,900799097895395409),(743,314470925711982435748956061728),(750,314463067251302467504370524185),(754,127008962699399),(756,1031448024021803156),(757,1148550411634327649),(758,38387232159456451411697686),(761,959372835784204340),(762,257515709381291294091886362632),(765,12819341489),(767,1153027619761135761),(769,3800421137435417001991),(771,959354691829022868),(772,29319661129369800717606937),(773,135805055565988),(775,232759023736076107084845989908),(778,9298271534214339535049),(779,8032148673971773452304461754515488),(785,1026906485336866901),(786,16980435137),(789,5152261942047423675176615448576134),(790,116558702551137),(794,1139528367697559616),(812,17114734823),(814,14093884491595690663998),(815,13614079969752927993876),(820,8486457093106046279701),(830,99136086636478846428848196),(832,9408969986661927780404),(833,3579060206902842753046),(841,28412966742131483441569812),(842,232759023736076107085114449942),(844,4989943235028163120981304092057673),(847,4686036004055584063548),(849,2023550),(850,15200626082875104337956),(851,8762315419703491873508791253598240),(854,1022627332334852472087108960310),(856,16576725046),(859,972894629648187524),(861,4575197900431356968988),(862,345766766479607486366345377045482415652996),(865,3468379739159299039239),(866,9298185943824139460677),(869,1148557009711145182),(870,945889557857517472536567668761),(871,140204712665245),(875,1974398),(882,1139514613868953628),(884,18135842811238431282331656),(885,19647332235247982129479712),(886,216055242866692),(887,3449113),(888,19647332235236435579535368),(889,16980123829),(890,222652312633348),(892,224851335888900),(894,96725429056282854917668884),(895,1013424278858154137),(898,11843318661460032880688),(899,29319919505397767626555414),(900,257515709381291294091886379016),(902,13490077833),(903,7464206540028528018035522840608772),(904,213858904293420),(905,216057927548972),(906,487341180580491557492088282619629269090320),(907,314474553005990651594350796861),(908,17181614281),(911,19647332181193240051105812),(912,6641530511650326749316),(913,3514649),(914,3547417),(915,26296424243129542303227924),(916,3219739),(917,3350811),(918,17181614233),(919,3350817),(920,8322211925),(921,3252517),(925,3252519),(927,3350823),(928,27203930345656096844718084),(929,216060075294796),(930,8486511133005321936967),(931,8855473093258928529472),(932,222105241501740),(933,224854020571180),(937,15089724909611687182352),(938,222657145061452),(940,11363577184513824161817),(941,3121461),(942,257522056610770156716539805716),(944,314470924531251189147431657478),(945,12618036865012607639574),(947,85768417058849),(950,3547447),(951,11806479192864682352657),(952,118209782145156),(953,17180704822),(955,1720444884831576111),(956,31133566489239492302766102),(962,3547457),(963,68916741666350639430566020),(964,108313707839621),(965,3252549),(966,217711691604046),(967,38388006895679900658098201),(970,3252551),(971,5839167517),(972,8523427202930136490116),(976,3023177),(978,2941257),(980,1031441426750709913),(981,1878068121400131634),(983,1896082519909613618),(984,68916741666347336533573703),(985,1927607717301207090),(986,3219805),(987,314474553079768606944965091376),(990,122113314206227216806109216),(991,108203030288100962368938063),(995,267426484357436314166170918985),(997,3449175),(999,99135754595081671299113028),(1001,1387177408666705956),(1002,3252585),(1003,14499433609450484047918),(1006,1153027620231053345),(1007,124826276857169123925016614),(1012,3514721),(1013,14093884491596093415511),(1015,108203546837467422882717769),(1016,1135012671898640540),(1019,16980558065),(1020,3449189),(1021,3481957),(1024,38388006967746293205008422),(1026,3449191),(1027,3481959),(1031,25388807397082652290990086),(1032,99517480542356),(1033,4685981958111478079561),(1035,38388006895679900456771609),(1036,6490650874821122007319212233850909),(1037,123622995615123214654767129),(1041,3481969),(1042,16175079640),(1046,85772108210197),(1047,6247205010708643516854825784803348),(1048,2535581006341135292624876180389956),(1049,117108257234996),(1050,1031441426616492185),(1051,693275741587236422139091804185),(1052,119998505593084561550655492),(1053,3568500366792677371036626714255007099146919942),(1054,9371972920119111884869),(1062,864776896871931929),(1063,100617461858437),(1072,314465182133603519358027825172),(1080,84628017354219986402648089),(1085,1842001386330562566),(1098,15385039467770878173204),(1122,9334863232799689334808),(1123,100617126535332),(1124,1540282755445891091),(1125,53174799185879753336284697128371142662),(1127,141574580437472461531079393268394797301785),(1128,124825649627337670323806215),(1129,1022571721747150195295640870967),(1130,15369281588),(1131,8302016736648811282568),(1176,140202229071968),(1188,12618036868861838114889),(1189,56826586148181901351099326660969087020),(1190,17181630677),(1191,103366241001605),(1192,1720444885033271358),(1193,1540282755446382614),(1194,3416421),(1195,279807698323500494243930701892),(1197,28412966809682178847457288),(1198,11363577191111498047513),(1199,11363577188362450542617),(1201,3383639),(1202,594280739471172763566899650624),(1203,3383607),(1204,16980385993),(1205,18740379584583234373206036),(1206,25691961310803128658108438),(1207,3416445),(1208,29318849481636657039179805),(1210,4132331908230449299472),(1211,14093884496544566927422),(1212,21103725755664602682581972468791435286),(1214,12655038443398636167190),(1215,2576106206327918440218564071989270),(1216,999917329071644804),(1217,1031443076219117701),(1218,1396149973036736534),(1219,38387195238940657437827097),(1220,99516071190662),(1221,3383679),(1222,3137917),(1223,38388006967746293205008432),(1224,11363757328498918924313),(1225,255041944922882352690147565590),(1226,17114833132),(1227,141295566454848),(1228,16980517093),(1229,13208364209916567396422),(1230,7969682571958501474320),(1231,977386677893398592),(1232,119302649348120),(1233,1720444882952609847),(1234,119303454654488),(1235,972894631594729625),(1236,38388006967746293204910118),(1237,31133049971391631775154196),(1239,141295700901952),(1240,10330505457795518857223),(1241,106113677393944),(1242,17114833084),(1243,10330559516384881221654),(1244,9224480046622218576019),(1245,1724931989905735712),(1246,17114833112),(1247,1855536379099480096),(1248,4169401061503622692881),(1249,9076807008243603275928),(1250,27204041026120535947534340),(1251,126034354072502719557697556),(1252,3416405),(1253,68623342616573736732573137989661982745),(1254,7707625171273862973942379900780590),(1255,1860056472475123774),(1256,1589806406750928928),(1257,38385793119740276307787796),(1258,1720444885033402462),(1259,25692699239112873404039188),(1260,115465033918161135642271766),(1261,2576175538828136249009048058765332),(1263,12986944728737795022865),(1264,1720444885033402430),(1266,14093884496543291547703),(1267,14093884498192558989367),(1269,38386973832963681350451225),(1270,106115557081140),(1271,16510623945),(1273,1030089729150913121982588534788),(1274,65289853518005418479853620),(1276,314473646274736963223181254703),(1277,972894631259349140),(1280,1157556509699743918),(1281,3137905),(1282,3023207),(1283,6715303975492518330420),(1284,1769655),(1286,26297162157928486757777430),(1288,3320765255823988736044),(1289,15101255873),(1290,118209782366343),(1292,103366241001619),(1293,117110606307475),(1294,117110136283270),(1295,100616522317956),(1296,129660504269983906628026388),(1297,37782510923150869070585881),(1298,16980295765),(1299,14093884491596093440062),(1301,68916741666347340694356100),(1302,105015844151461),(1303,3416373),(1304,6247291677090711900210939100807174),(1305,18135842874288826065534996),(1306,5152356030023180206816579912515638),(1307,1261025489527685125),(1308,34155954870289456265691158),(1311,1139510223473713300),(1312,3514709),(1313,17114833142),(1314,2089213),(1315,1134990675491332120),(1316,1139530016226721846),(1317,3837386685925652897799),(1318,314474552415622775944287592494),(1319,3383655),(1320,1720444883154198590),(1321,1139532766213980314),(1322,1769943792292634630),(1323,15384967400829514850324),(1324,17114529985),(1325,314474553079809160784839688240),(1329,140754468921532),(1330,1837537373954195534),(1332,1139528367697477686),(1333,1445725307562344510),(1334,16912228437),(1335,38388006954230545581228102),(1336,15101141175),(1338,279805582297442755326731616278),(1339,977381181140566070),(1340,1080994217999327404),(1341,16510525593),(1343,3121463),(1344,11437553318590417354790),(1345,1855518784765788192),(1346,51513832452707051477774152940055109652),(1347,38385793119740276106379296),(1348,1032479775865302696978226421780),(1349,1112515016337727652),(1350,1400688211777126460),(1351,16510525641),(1353,68626588210679803741823939762308300822),(1356,1724930340168548422),(1357,1892568),(1358,3449161),(1359,257520848090832965900827885576),(1360,257520848090832965900962103304),(1361,9445746381771072979101),(1362,963853893275656326),(1364,309517653216830649460676886550),(1365,15906218120),(1366,13134590746619634556996),(1368,3481929),(1369,139100905971886),(1370,1855551774141546556),(1371,7822243731756700311687),(1372,1387141674270367780),(1373,178676679950412),(1375,100617461989524),(1376,41875570517268612627640513222744973409),(1377,26297272838395678129823769),(1379,11806488200064608370720),(1380,97868145918004),(1381,16980558017),(1382,1481698022776799240),(1384,314473646274736963220564008998),(1385,1396149973036736550),(1386,139100905914525),(1387,2695479),(1388,99516339626118),(1389,129757741858885),(1390,3514711),(1391,2810167),(1392,1477237857550147654),(1394,76169411045732989051043988),(1395,100617327837351),(1396,4021822603116570853404),(1397,11437553318590417379366),(1399,2097383),(1400,886464203882927368394676707396),(1401,1787975784867209222),(1402,8412616123095850721344),(1403,8855464076159572877366),(1405,125352715100269),(1406,19647332235247982129446932),(1407,1761493),(1408,1157551556527964224),(1409,37783433354935644885319712),(1410,37783433354935644281241632),(1411,28412966863738020437475350),(1412,28412966809694825110355993),(1415,1441249191900184608),(1416,3514697),(1417,100061396803607),(1419,1720444884026351671),(1420,15101141185),(1421,11806425149670160539665),(1422,217707194990636),(1424,37781330218940160975044630),(1425,218254266122244),(1426,1824004580007124998),(1429,77380550699847784177467564),(1430,108203030288100962167349295),(1431,1134992876326625365),(1432,819740900598652982),(1433,139644487065687),(1435,76775866424604137023455430),(1436,38385793097219529056239648),(1437,118761551708181),(1438,139100368904326),(1439,103366375415972),(1440,4169428079254438486081),(1441,127006076666023),(1442,106389641590200916993515552),(1443,3547445),(1445,38386973832974677137874969),(1446,954848891298914388),(1447,99136086640987943144570948),(1448,114859316620751259287593005),(1449,1022612829911044034013405044761),(1450,126035128867289459990233148),(1451,17248952384),(1452,217709342736460),(1455,103915996954781),(1456,1031448024424554697),(1457,7084401004151520624668),(1458,38386863053417298511839264),(1459,105559626096665),(1460,959382182505652358),(1461,117112082866372),(1462,141304357945456),(1463,141295700902000),(1464,8264843959344669401113),(1465,17114603733),(1466,1040448624864436391),(1467,2531609),(1468,7748727257969004527485739950465046),(1470,10330415389651463372805),(1472,9298240002969432629444),(1473,103366375415941),(1474,99517749108884),(1476,16175079625),(1477,15503909077),(1478,886461786031288140784654999584),(1479,1139543212849496240),(1480,16510755009),(1481,314474553079800153585719427120),(1482,17181712537),(1485,16510623897),(1489,314474553079777614144219832368),(1490,10367642179909597126688),(1491,69823731201487537983512728),(1492,7748194942240954539450896461865004),(1493,13208364209916567248966),(1494,309519165776233357734404456468),(1495,37783101291044111051563044),(1496,14093884496544566927454),(1497,314470926191642825358326612016),(1498,1107991623890297013),(1499,140753998979285),(1500,10330505465492771381255),(1502,127008962560166),(1503,252565763055637102942576877574),(1505,106115557081245),(1507,37781330218942360132517910),(1508,19647332235249081842376729),(1511,38388006967746293205090369),(1512,38387490413869084560539692),(1513,124825428261900238379884582),(1517,38386973832966430800666646),(1518,7969808689242353901701),(1519,34156213174254881670037540),(1521,6936898554770341732061924385153049),(1522,10367556615365907464260),(1523,314470925933374897526504087590),(1525,14020088513050473963580),(1526,1720480069539831902),(1528,10330613570575056158737),(1529,314470925933311835586848563217),(1531,11474446833129337110590),(1532,8855473099851636269140),(1533,1035945576267300947),(1534,8855401035659521876039),(1537,124807187701924),(1538,124806717800596),(1539,77380661420849018577494191),(1540,15385156547615750807578),(1542,1144000075715813461),(1543,108202919607636519171989542),(1544,8449586183988720345252),(1545,1135023662652203037),(1546,1108016912255041711),(1547,13134644792563942072388),(1548,1445725306757038142),(1549,68009751991577410062631048),(1550,13208364209916567396390),(1551,8412674679794597789828),(1552,115154243070420634778779670),(1553,846789373845033079410140831769),(1555,314470925933311840535187865622),(1556,110511657263254),(1557,1787969185918369801),(1558,104465887043719),(1559,38387564200851427920691238),(1560,103366241173637),(1561,17181712585),(1562,9297978754048064987190),(1563,9298194926832661831741),(1564,30226466255621554296102916),(1565,135802303979668),(1566,127007083331719),(1568,1139528367697264668),(1569,3136320334185749331972),(1571,99136086640987943144554504),(1572,2619698896935045136423),(1573,869298093987987519),(1574,1819515276245696551),(1575,7969952812676565639318),(1576,980554901272057150759902642205),(1577,1396163717401862163),(1578,1396149973036507155),(1580,972894631594729629),(1582,257515709381291294091886379025),(1583,1909596069181636702),(1584,13208440776058035019846),(1585,3137817),(1586,14020097521898996146236),(1588,14899929301),(1589,4575296993367658446897),(1590,1139542110049312935),(1591,222852783929084812671995518985),(1594,34156250045217882449068076),(1595,257515709381282286892631638024),(1596,16980386007),(1597,765085332285319236583472726060),(1599,13134568226422474448964),(1600,860291443818004616),(1602,16175079577),(1603,13134550210374361849933),(1605,13134590742770001485897),(1607,14020088513049668231213),(1608,11806488233050628382752),(1609,247614305129878419112022188052),(1610,16980386005),(1612,1720444884026376251),(1613,972888033719287889),(1617,139104060145851),(1618,108505778346419773397311553),(1622,11006173193),(1624,8523395679381877997718),(1625,118761551470739),(1627,1108018014988058799),(1629,1616826354777866278),(1630,1824027674583752780),(1631,1783495277937418316),(1632,14430150804),(1634,1153045212618481821),(1635,111225787599528250737033264),(1636,9445602263833278390417),(1637,29319919473846178935898120),(1639,1135007168165748790),(1642,38385793119740276307787798),(1643,972891882211819653),(1646,1387190602873348146),(1648,126452360945775),(1649,959366238379032733),(1650,17114734808),(1651,135804183290004),(1652,972894630990749853),(1655,871608923411475773052359835680),(1657,139100368904339),(1658,107599010100150317097787465),(1659,11437445232199360462895),(1660,51509674068472335329081600336944316420),(1661,13208337187768711651407),(1664,1107989974220161199),(1666,14020088513050138124341),(1667,17181630617),(1669,12986944728737324933137),(1670,846776247694631065),(1671,13208364209366677250121),(1672,628941549450606740188997001237),(1673,38388006967746293205024828),(1674,7969898762884168753285),(1676,16980517095),(1678,13134824936549372452965),(1679,17114603673),(1682,13135149190774271000644),(1683,139104731463873),(1685,4990042280206309504225034221305990),(1686,8486475169636828758163),(1687,13208377720165357969481),(1688,106113677393948),(1689,972865490711117959),(1695,2231322579062905063612209149960214),(1696,129757876101316),(1697,9076770979996407218326),(1698,130857387728993),(1701,1842020078028251140),(1702,272378244514564324466885181462),(1704,14130714927699797540944),(1705,314473646385435442613838397520),(1706,2089153),(1707,16510542025),(1708,140204712902846),(1710,1031448024021876937),(1713,1927610467892314174),(1715,1031423832416821381),(1716,13134590746619634556964),(1717,12617964804669589348377),(1718,1126026915805282482),(1719,1387141674270367764),(1721,118761551708293),(1723,10330613566177009647636),(1728,972894630990553221),(1730,34156213156237184156049425),(1732,972888030699503764),(1733,1153060609606557853),(1734,8449581680389965119635),(1736,1950091627557437460),(1739,1819489987813892140),(1741,36875853429412795251048468),(1742,720660063086346385),(1745,74770079342629),(1746,19647332235249081641074710),(1748,15101264065),(1749,15101075609),(1751,1080994217999245484),(1752,93091900179186579986096153),(1753,16175079639),(1754,9076770979996205637767),(1756,26297272815874931079487513),(1757,118211795853513),(1758,12987016787982039588881),(1759,972894631594533017),(1760,8892303534860459868296),(1763,11806208975238779346969),(1766,37479061875055253954797596),(1767,127008962543780),(1768,972891882211819673),(1769,11437553318590417354774),(1770,11437553318590417379350),(1771,93696436884977388666396697),(1772,1135039063399170237),(1774,1761481),(1775,77682818994189795419816117),(1776,38387453493361538668937248),(1782,15089544747482167164932),(1783,11806353092076257116189),(1786,129757741736132),(1788,126035018141776923609833493),(1790,117110136406169),(1791,14295687321),(1794,1035927980860309638),(1795,125906363785364),(1798,96718677692073663508422681),(1800,15237433991081509568534),(1801,1144046262788145329),(1805,132506654728328),(1808,224307687710798),(1809,38386715538020300621275180),(1811,886453928013460644046087569414),(1813,959367338091905181),(1814,79171347292193),(1815,83569393803297),(1818,123709689569481),(1821,2793783),(1822,517280375533267470266346813816649917022214),(1823,959377232287211673),(1826,31133566520765789206003734),(1828,1540340480276619286),(1829,17114603721),(1833,4686022490505305563183),(1834,11474446838077608960055),(1835,17114603735),(1837,17114775777),(1838,2089185),(1839,14093884498193632993367),(1843,17181712597),(1844,140202028376257),(1849,972888025867018309),(1850,118761550553109),(1851,2941237),(1856,13245334269153927553118),(1858,224306882322510),(1860,11363649242107861958661),(1863,12618036865012607426579),(1864,10470006869),(1865,1396149423549374502),(1869,1324087980348203017),(1874,4649011904371877331020),(1875,12618036865013211799574),(1877,37782068160772245918105604),(1881,139652338819167),(1886,13577312602188096593959),(1887,314473646385412920766806753312),(1888,1720444884026613847),(1890,38386900045993434027507756),(1894,1585320401457225760),(1895,107598382897339361951031332),(1897,14496350262),(1901,1157541660789178452),(1902,1080990362929848399),(1903,1080983215097413656),(1904,16980517047),(1905,123323420545420914286247968),(1906,3763342978061292322820),(1907,191870819483724),(1909,4612068867280560570412),(1911,1085451081401942040),(1914,110512731095193),(1920,2140065532221906542598),(1922,14430052535),(1924,2576145827361938038853907807453232),(1925,111225344864159682557190192),(1927,16576921702),(1932,11812520069),(1934,1071983718196265132),(1937,127008761372807),(1938,1783478785128718412),(1940,140200014872726),(1943,11437373172956055117849),(1944,71335072983978957992427717),(1946,963883583378350217),(1947,30830929165428868883472390),(1950,14093884498193834369086),(1951,38388006967746293205024816),(1955,15237433991081509568537),(1956,103367843486942513972305945),(1960,1035945575865442455),(1961,15033409621),(1962,1842007985816510510),(1963,124826276812127629019258942),(1964,97020982960991158001016894),(1965,11806353092076257017881),(1966,16175079448),(1967,135802303979684),(1970,2190757759251544663851217614970905),(1971,38387564200849228427763744),(1972,38387453493357689371549721),(1974,38388006967746290789048373),(1978,15200626076827186176032),(1979,1387199398966370324),(1980,314474552969101674194794111049),(1983,267426484283635819374929559620),(1987,38388006882169101775986713),(1988,314473646385412919117069566022),(1991,314474553079777614144354091056),(1992,12544240880419607224340),(1993,421967249968925371922678417641454482661380),(1996,14093884496543895789647),(1997,126034243319974085320417305),(1998,12618144960200965808201),(2001,1720444884026400827),(2002,8302034751047320469649),(2005,1837537375027994705),(2007,1711436585125765173),(2008,14093884498193834369118),(2011,13577312605488242360365),(2012,3763397025106856566790),(2015,12101532538946816909380),(2016,1819524072808636460),(2017,13208422760010325221414),(2021,14020088513049668362285),(2024,115461750888651257893732446),(2025,1711436585125814331),(2026,106113677893728),(2027,14093884496544365289527),(2031,11363649248705133256724),(2037,13577312604388730724423),(2043,869283249036984348),(2045,237713202851774116047855476780),(2048,123708011634845),(2050,4649142509311162490958),(2051,125905893957768),(2060,1013420429224943769),(2061,5756032705080064180249),(2062,911158025053409133867278262305),(2064,13134550211474074664996),(2072,127008962543797),(2075,16174760113),(2078,140202833617053),(2079,125906699346101),(2086,1932095923027591238),(2088,11363649248705133297709),(2091,1144000075715584085),(2099,1842018978516606982),(2102,83568722632727),(2103,14093884496544566591535),(2108,11363685274753373192237),(2109,8195039380925048233427537897201717),(2114,4612068867280224821254),(2123,96218408689800),(2128,1013396238090027156),(2130,93997672215712058747043860),(2132,9372053975570247237780),(2136,1008892086827352149),(2137,123155772317781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720998 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e4106c4f7113d 0x189409384b9124e 0x49e45680011536 0x152c2b082450fe9) (w 0x169c04885d100de 0x2c07e843f0b42 0x13dc45340918002 0x64404481390122)) (q (w 0x123c26a8d5500c2 0x2a6c07e8123024e 0x7241db80010a5a 0xe22030c653115a) (w 0x2dd4454843f02da 0x13dc45140919286 0x4e404880610457 0x7243128089004e))) (q (q (w 0x13540058109115a 0x3f40918127091e 0xedc000852d1536 0x1861a88872804f) (w 0x7ac373819b03d9 0x199c04488110d42 0x15a407b80270ca6 0x3f4091848f09aa)) (q (w 0x2a6c1db80010a5a 0x197441b4091915a 0x4140df4127862e 0x284439f82b11d26) (w 0x13b4119823707d2 0x1c8c3c18ac70686 0x259c4c5865d024e 0x49e0bc831709c2)))) (q (q (q (w 0x22ea0cdc0271161 0x1df44aa88b51d9e 0xb2431483430b4a 0x3c2008a190116) (w 0x2b0411680430322 0x386c049854b03b6 0x32dc10282430bde 0xedc09181eb038a)) (q (w 0x5e445686530fee 0x2c0cd831701fa 0x22e00085eb1186 0x24e00781cb0afd) (w 0x32c438d850d139d 0x784029803f026a 0x3c0e4c1cb075e 0x135404985d10c3a))) (q (q (w 0x2d407b80f301c2 0x2a6c091808b1022 0x194c33383b70a5a 0xc5c07e8179115a) (w 0x17ac461800b0336 0x9b46a2408b8002 0x199c0008551034e 0x22e0458653115a)) (q (w 0x3dc56c8f2309a9 0x7ae18386e68337 0x1b9c1d78cf3001d 0x3c642cb81e11e6a) (w 0x71411185f90bee 0x7aa0cdc19b1022 0x716408828b0bee 0x1c7c21580ff00a1))))) (q (q (q (q (w 0x72411781d71c26 0xc1c4618289062e 0x2b6426a812d0d92 0x16240e280b501ee) (w 0x17440cd864b0b16 0x14b454d81230016 0x22b43338027076e 0x40bc808b0ca6)) (q (w 0x24c26a405181fa 0x48c07b80f301c2 0x14b454d88ad01fa 0x4843f141c58002) (w 0x10fc2d085330243 0x249449389210a1a 0xc1c37384a50d8e 0x7bc0c88f1d0592))) (q (q (w 0x20446028b850516 0x1bc322864b038a 0x2a6c07e817900a2 0x9c1db80010a5a) (w 0x194c45686670122 0x14601388b10116 0x48c2a8819b1a89 0x42968a9b01fa)) (q (w 0x22b43338027076e 0x146028808b0ca6 0x23f2045c6b90661 0xa2c37281d789de) (w 0xa4c325808b038a 0x1440a980010016 0x12e447886530cce 0x23cc1db88ad1536)))) (q (q (q (w 0x1ba048c0270122 0x3f409180910336 0xedc000852d1536 0x194c4568667004e) (w 0x66e36883308123 0x9c00582930122 0x246329866700a2 0x14401382930335)) (q (w 0x66e00586530cce 0x230445d8227117d 0xb2418383430efa 0x192c602828b0322) (w 0x22c6a2806f038a 0x199c04881790336 0x3f400582930ca6 0x9c1db8001115a))) (q (q (w 0x2cba028c051061e 0x2d3476d406f89de 0x24610689268117 0x2f6c44c84f711f9) (w 0x1f8409985330782 0x42412285150e36 0x1bc04584b90122 0x180432c87f71186)) (q (w 0x1444268a9b0016 0x199c00080fd004e 0x14547ba406f8ca6 0x23cc47d808b848a) (w 0x1c6c0ac812e8337 0x424122877b02b3 0x145c40c41c5862e 0x1f8427a853309ca)))))) (q (q (q (q (q (w 0x13d440c41eb8ef6 0x7ac4c58a510cba 0x9320f6c317087e 0x8161d1813306da) (w 0x13d45ac87951856 0x7b43bf8a9d0dde 0x262c62a865d14a2 0x168421f81eb12ce)) (q (w 0x15cc0e28921124a 0x22c45341c5862e 0x21340cd81c5113e 0x1f8467788368117) (w 0xda42d0871b0f3a 0x227445388a3024e 0x66e21f81ea824f 0x30ac54e86ef0409))) (q (q (w 0x2d642d0877f0f2a 0x13d4278891503da 0x19744b38c55087e 0xc5c0cd898b14a2) (w 0x66c2788eda8337 0x1a144268573024e 0x12e4247852d0dce 0x199c03788c30116)) (q (w 0x401380510ca6 0x49e54d800b01fa 0x49c44c84f111e1 0x3f4005808b0972) (w 0x14401380011536 0x1352045c8c300de 0x22c2a881ff1bbe 0x2a6c07e81230dce)))) (q (q (q (w 0x9c1db80010a5a 0x1bc32988ad0cce 0x69c1a781b6804f 0x194c45686671536) (w 0x22e27b8c1280df 0x22a093c4ef1229 0x1a8404480910972 0x1440138a4501fa)) (q (w 0x22a2045ca9b0002 0x12e4045889d09de 0x3f435080890122 0x40288027148a) (w 0x131c48c40279536 0x1e3c48140519216 0x2c26384b9121a 0x9c0008a9b01fa))) (q (q (w 0x37743c789108117 0x230c04589011236 0x2c32986590fee 0x144013800101fa) (w 0x2a6c01381d1133e 0x242c25e892480a3 0x9c54d80031a32 0x40288a6d00a2)) (q (w 0x131c277889c80a3 0x1af4500408b9136 0x1ac1d58595047e 0x135400781cb187a) (w 0xbec50c8139129e 0x14b454d80fd0246 0x199c02886010002 0x22a048c653115a))))) (q (q (q (q (w 0x1a84373809109ee 0x123c333808900de 0x14b454d80fd0ca6 0x1443428601004e) (w 0x12f445b406f8002 0x22cc037808b9536 0x12e4481406f804e 0x12f44594091898e)) (q (w 0x2ec0658eaa8273 0x240425e89108177 0x28fc1f240cb8122 0x3da44cf419b816a) (w 0x1f845a241a78006 0x267c043817913d6 0x4240018515034e 0x941eb8798834f))) (q (q (w 0x384a09ec13d2062 0x67c0e485cb07d6 0x192c601869d0336 0x253c79180930c8a) (w 0xc5c1838cf3167a 0x1354477889b02f2 0x14b407e81230016 0x189402886a10c02)) (q (w 0x4f400080cb09e2 0x22b454d80270122 0x384c53c869c8337 0x67c2cb85950c8a) (w 0x72c0f38c3d0756 0xc1c679894f001e 0x180432984bd1882 0x406584f100a2)))) (q (q (q (w 0x2a6c0138091027a 0x1744049413d915a 0x66c1838cf3129e 0x13c409e84d51136) (w 0x3f409180910196 0x9c000852d1536 0x18940d388ad0d42 0x454d80fd0016)) (q (w 0x2bba000c051004e 0x230400088c30d92 0x33c45b400180de 0x3f40918139004f) (w 0x2f22028c00104e6 0x208c387406f85b2 0xd0c37587810332 0x84c10d80a08123))) (q (q (w 0x48c13980268127 0xe8a013c00101fa 0x3cc46a040cb87f2 0x2d0c5de41398aa2) (w 0x294c09c84a10b8e 0x12e402883b707da 0x9cc059864d004e 0x4f600582930002)) (q (w 0x59c37480cd1169 0xc2c0f0816100a6 0x1b7409b8b430592 0x1a5c34e81911c26) (w 0x171429382af132a 0x9c4055813d07e2 0x9cc14986470166 0x12e407e800b0002))))))) (q (q (q (q (q (q (w 0x23c2055cd45004e 0x28bc4c587591fae 0x2ce12c871d0e36 0x7dc1658bb91f71) (w 0x1db456383431502 0xc5c7eb88590f0a 0x2cc5b388b104b2 0x84424f8d6d0cde)) (q (w 0x230c2fe8b370c4a 0x171429389950322 0x15cc05580b107e2 0x407e800b0ca6) (w 0x15446a285d10972 0x266445c802700a2 0x137a055c0270976 0xa640a78b370942))) (q (q (w 0x19fc2a8865308ea 0x2c601389990156 0x6a4007847704dd 0x179405883f10a4e) (w 0x11fa055c0270156 0x23d40668aeb1c76 0x5e410740b19226 0xd8c058802504b2)) (q (w 0x11dc00781a91b9e 0x2ef40da84630bca 0x2e9c312800b1186 0x12e407e81230976) (w 0x2ac1e18001004e 0x47a012c6251162 0x7c42f2802504de 0x16442e382290852)))) (q (q (q (w 0xfac5d38139177a 0xa4c32985510156 0xedc07e800b0246 0x9c25c84bb00a2) (w 0x19743cd80ca804b 0x21643a58533009a 0x8cc55887e90ef6 0x259c3b682cb05ae)) (q (w 0x2a1c59c87690ed6 0x5e421f825915d6 0xb2c7dc40ab862e 0x1dec8288bb90686) (w 0x1dac4b38a2f0e46 0xb2c3eb40b18eca 0x4140df80910e72 0x24c0588dd518aa))) (q (q (w 0x23c40bc83170156 0x33c12c85730c4a 0x3f4091800104e6 0x1442d0843f0016) (w 0x12e44898025122a 0x12e448c80270976 0x3a22048cd19004e 0x30ac049cb7d16ee)) (q (w 0x185c08081051646 0x13b421f825912da 0x24a055c0cd09c2 0x197c308409380b6) (w 0x2c742ec85ab032a 0x1dac1ae40b196b2 0x26dc63b872300ae 0x24c058873b049a))))) (q (q (q (q (w 0x1384055831b063a 0x10fc066825909da 0x22543b240ab8b42 0x934591835d08d2) (w 0x1d744eb40b18e76 0x2c438e89b08167 0xbb458e8f9b049a 0x33412c831b063a)) (q (w 0x2b5c1e740cb832a 0x33e0828057130a 0x3e4432e8c8b1885 0x1db44e4895510b2) (w 0x1e8475e411f8eca 0x2b4c0948ee5079e 0x33c08f8c550536 0x2ac21f84f10196))) (q (q (w 0x96406685a10166 0x23ec2d080b30332 0xedc12c88f715ea 0x178c6f040ab819a) (w 0x32fc5ac8b1d085e 0x24c276824d0197 0xb5c16584e112da 0x5e4066831715fa)) (q (w 0x1e0c026409384b2 0x30ac5be8ccb0e46 0xc5c0bc80cb049a 0x24dc276843f0202) (w 0x138416582d70126 0x5e418b8afd12da 0x189405580cd04b2 0x14401280911a32)))) (q (q (q (w 0x2c07e80010d0a 0x208c20640938ae6 0x7941ba82330f02 0x41412686f5163a) (w 0x2bf44b682cb0202 0xc5c03780cd04b2 0x1034501906e8157 0x32e2d08f910c62)) (q (w 0x93433b843916b1 0x37548378fbf1d7a 0x262c55888231502 0x1f143dd87c10eda) (w 0xda405981990196 0x1bc12c80cd0b42 0x1c8c098406f862e 0x2c46ea80570ed6))) (q (q (w 0x2c60668259049a 0x2d644e484671f21 0x1abc21c843110a2 0x2c742ed806f1766) (w 0x2ac18b82cb067e 0x3340598199032a 0x1be1b485a104b2 0x375462a81051dc9)) (q (w 0x274c3b282331502 0xc5c058806f1f36 0x2cc312819911ea 0x24ac49783690b42) (w 0x2440668d190126 0x2c00082590ae6 0x12ec028868501fa 0x9a012c025004e)))))) (q (q (q (q (q (w 0xce44494051857e 0x94461802709e2 0x9c25c88b500a2 0xb2c57e40259536) (w 0x86401a8fb8804f 0x1db439289850262 0x283417282d30fa2 0x3342328ac30932)) (q (w 0x96448f89130212 0x14601288c0806b 0x1be3388e551ba9 0x1d5c4b3849316a5) (w 0x24612c8ac312be 0x29543d586890e4d 0x152c14d87930eca 0x10442cb83330742))) (q (q (w 0x15cc24c8497071e 0x9446082590ca6 0x4240da8001076e 0x3ee2049c00b01fa) (w 0x9fc6b7819505a6 0xd7410c873914aa 0x1f443b68b471e5e 0x230412c85730126)) (q (w 0x3f40848001004a 0x109c3d540938016 0x215c04486711cbe 0xd46b587c915ba) (w 0x133407e82590ae6 0x2a6c46084bd098e 0xd60058001004a 0xf601a803d0125)))) (q (q (q (w 0x135c09884f906dd 0x222049c109019a 0x2b7404989130a2a 0xa74583876b0e46) (w 0x22c0848035007a 0x2c00082590ae6 0x230426384cd01fa 0xd61db80251536)) (q (w 0xd404584651169 0xefa01aca9b098e 0x1db43e5829d036a 0x145472f885910a6) (w 0x24546a280890ba2 0x133400082591226 0x9454d88c1098e 0x2c07e8109006a))) (q (q (w 0x1f542d1803a807b 0xb941698b1d0cce 0x154414e82190122 0x13bc49590a51926) (w 0x15cc084803d019a 0x3f400582590ca6 0x9454d88c1099a 0x22dc01a8001076e)) (q (w 0x23ba01aca9b097a 0xcd4461403b83a2 0x945c5812c807b 0x1df442583848117) (w 0x139c5178b470b6a 0x19c416d895f09f2 0x22c1ec4093862e 0x1d6c6b7408b916e))))) (q (q (q (q (w 0x1f2c61140ab8d1a 0x214c16384e31422 0x397c41f84f30636 0x19c41228817063a) (w 0x46a285d10112 0x22ec07e808b0016 0x1bc3028a8c8163 0x42416d8cd51bae)) (q (w 0x2edc45a40b38ce2 0x22e432986d30197 0xb6c05980911186 0x22ec2a880d11162) (w 0x400586530162 0x222058c0fd0116 0x22c00080fd0656 0x139c17289ca819f))) (q (q (w 0x3e4404887bb09f2 0x194c45a80cd08ca 0x404580fd0016 0x2cc45840918162) (w 0x130c6d483351186 0x406788b90122 0x2c407e808b0016 0x28441cb8ae08123)) (q (w 0x2d447d7831d1f72 0x2c444238f2f053a 0x11ac3b68b47082a 0x1ffc3fa87fd0ff6) (w 0x42412c855f0b6e 0x34633885a10b4e 0x142a055c2e70155 0xcd446180d106c6)))) (q (q (q (w 0x3f400585730986 0x1924058808b0002 0x3d9445a80910a96 0x169c2d080910a96) (w 0x3f4000808b0162 0x24605880cf1172 0x2aa046c08d0695 0x24445940ab818a)) (q (w 0x24601288c1006a 0xd72044c6a10111 0x16c02b883915be 0x10242ad40b18212) (w 0x397c29481b50ba2 0xc41cb88571612 0x2c7441c8b2315ba 0x42424785730e96))) (q (q (w 0x13cc40b831d0636 0x33e06480b90a2a 0x34617290790d19 0x15cc06780b10261) (w 0x2c7438d85150212 0x1d5c06887130e72 0x9643388245107e 0x2c640b831b063a)) (q (w 0x28843b58dd71161 0x33e45a8109019a 0x32e32986df0195 0x1dac3af8d311509) (w 0x32c0668a2109fa 0x1b7c5db88b3019e 0x42401a86530a5a 0x400580fd0116)))))))) (q (q (q (q (q (q (q (w 0x22e2065c0511186 0xd407e80010162 0x230c048800b0116 0x23ba058c0cb00a2) (w 0x2c40e889050f1e 0xd407e800b0196 0x230c02880910116 0x224058c091117e)) (q (w 0x2c2044c08b01fa 0x40f447d40cb8cb2 0x28843af895f05b6 0x2edc48c828f019a) (w 0x224065892f0da6 0x22c08480250ca6 0x144048800b01fa 0x242a000c0b10002))) (q (q (w 0x24405880010cb2 0x15e40404001806a 0x1d5c4b3818f053a 0x96416d895f1586) (w 0x2e00188c10212 0x963698c331165 0x195c33385351411 0x1efc4fc808e806b)) (q (w 0x14633885d30b36 0x237c1be8df51ab9 0x25bc68285a509fa 0x236c3388bb110a2) (w 0x239c474889711da 0x42078a09115a 0x3192040c4cd1632 0x282446d88e505c2)))) (q (q (q (w 0x22e50488ec8113 0x2c6c43a40898112 0xf8c03d80791122 0x169c29c8aad06c6) (w 0x23fc49d866d05c2 0x133458c80011282 0x3ec450488e68123 0x1e144c587f90122)) (q (w 0x224425883f108a 0x22cc04084cd1632 0x4012850d1182 0x26346324081917e) (w 0x225a048cfb10113 0x22cc26680811412 0x47b688bc8103 0x185454740b1915a))) (q (q (w 0x319447b84fd11e2 0x3ec4173885112de 0x22b405888f91132 0x2c64608b190002) (w 0x25bc4028cfb011d 0x214442989f91aa6 0x3ec42cd854d0b4e 0x23e444c88f70ba6)) (q (w 0x1e1c7a840cb8ce2 0x34544d386ff1852 0x103c266800100f6 0x33e4f786411bba) (w 0x222443b80511109 0x1ac35b886880a3 0xe3c1f08cd700f2 0x4242c98953093a))))) (q (q (q (q (w 0x174c02885670aca 0x21444b788590f0a 0x279442988050f96 0x319449a40518ce2) (w 0x25bc0678051186e 0x14ec06589e510a2 0x19b42078ddd0a72 0x143400086710162)) (q (w 0x230445984cd1632 0x14601288c30102 0x96406b815504f9 0x33c44640b185c2) (w 0x19b429d8dc70a72 0x1e145a380b1115a 0xc5c4f382e110b2 0x14447d8945114e))) (q (q (w 0x22cc58c84cd0102 0x146460850d004a 0x3344a9810702a1 0x28246ee88e08103) (w 0x20413e40b1899a 0xd446f4081819a 0x282430a88e4819f 0x2c404080cf151e)) (q (w 0x2d1c4b787cb18ca 0x143442c885110a6 0x20646084cd117e 0x40408bb11179) (w 0x230433888bf0a1a 0x3b4c04888e48103 0x204456840f1412 0x133445f88c10a1a)))) (q (q (q (w 0x20626680250116 0x1bfa058c03511b9 0x21f2067c07b028e 0x14e429d80cf006a) (w 0x2c426680811866 0x282443e403580a2 0x22b480c88b28103 0x2064d280808163)) (q (w 0x14e41f0838f1469 0x103c0358a091da6 0x282446e40d78cda 0xcdc01280d701fb) (w 0xb244a78a19001e 0xd416d88ad00a2 0x29da01ac8bf1182 0x14b401a8535058a))) (q (q (w 0x35e80088ee806b 0x41629684cd14ee 0x236a06bc0d711b9 0x41406b8b191412) (w 0xfca01ac051006a 0x2ab47d78feb0332 0x31846b489f91aa6 0x20144aa85d30b4e)) (q (w 0xb1c42a882310a6 0x3ec4428896f0ce2 0x41658c88b081af 0x3cfa06bc59b01ad) (w 0x169c5f38d69017e 0x3ec44288955062e 0x22247c38920817f 0x2fc461411f9276)))))) (q (q (q (q (q (w 0x3e1c49141298a1a 0x47c09489411116 0x22b4058840f1bba 0x47e28680250002) (w 0x9f2044c08913cd 0x4a65178b5508fa 0x3bac63a8feb1335 0x169c7e984e709f2)) (q (w 0x344444841378b36 0x212c5a3895f04fa 0x200c40f8cf7026e 0x169c12c81290eca) (w 0x25045d781950b36 0x2ab2094c2db0002 0x2d1c3fc827d1cea 0x306a09bc84b108a))) (q (q (w 0x77443a804708ba 0x11e035822f0472 0x184c30c83f518e9 0x2d1c66e85048273) (w 0x11c09c8829103e 0x4dc6828fd30ce6 0x654094891d00fa 0x25042cd8baf0322)) (q (w 0x133400085a70112 0x33a023c2db04b2 0x13342c681830a72 0x22601288c280fb) (w 0x2d406685e9122d 0xc5c4ed89351116 0x11c03e80891eda 0x4082811f05b6)))) (q (q (q (w 0x144460850d004a 0xd64598035117e 0x31e448080031205 0x375a023c035192a) (w 0x11a028c31717ee 0xd601a86db1866 0xd2023c6711609 0x1e3201ac8b31712)) (q (w 0x1f6208839f0f2a 0xf7c216836312ad 0xfea067c07b0dfe 0x2fc2488519061a) (w 0x27e460e81b50a9a 0x2554652859b0f7e 0x3f5c42a882310a2 0x221408fc6710ba6))) (q (q (w 0x12ac067887d0253 0x169c2cd8bcf071e 0x174c2668a090a9a 0x22b432089a6826f) (w 0x23944448f6d02c6 0x22f409b84cd1412 0x4de01a88b30002 0x1a1409b86150cd5)) (q (w 0x4de30088b3099a 0x2a4228844b07e1 0x4dc054c8c10db6 0x4de45984cd006a) (w 0x2e5433286550399 0x4a444441398db6 0x3db4456840f1bba 0x14b404080011116))))) (q (q (q (q (w 0x133409b81391182 0xe3c06740819166 0x15342d3859b179e 0x282445740cf8ba6) (w 0x188c48a4129899a 0x2c420780cf027b 0x13340948f6d115a 0x22f2058c8c11166)) (q (w 0x20405880cf8002 0x22cc26681370272 0x20408288b28103 0x1094412888c8103) (w 0x230c45984cd0102 0x39cc3084081804a 0x174c5e7859b155a 0x2fac42287f9117a))) (q (q (w 0xb6c40f86710b4e 0x24dc7b688e48163 0x3db44574129926a 0x4dc25488e6826f) (w 0x4e616d80cd0002 0x24e09c809311d1 0x19544b38141095d 0x366c492875708c6)) (q (w 0x153412c800b1ade 0x1334000893d11d2 0x24c16d8671019a 0xd445980810112) (w 0x2fac4b780b08017 0x133400080930016 0x22433880811166 0x23045048b8905b6)))) (q (q (q (w 0x115a005c8b3099a 0x5942a285490592 0x1954534831704b2 0x1b6c50486650c7a) (w 0x22cc26680350016 0x23da005c0810112 0x412049c0ab0b4e 0x23ea005c8b30016)) (q (w 0x23e447b88f306ca 0x4e62cd84528163 0x239406cc0d900cd 0x4e406c88e88283) (w 0x22f433888ad0282 0x166c652807c81b3 0x2fc2a685d3179e 0x23844908923124a))) (q (q (w 0x25a446080b101b2 0x103c6ee8a09104a 0x2c64000800b115a 0x22404088b3099a) (w 0x1f618b8b208017 0x2262005c00b1169 0x24e46d88fb0126 0x2bf2058c16b2035)) (q (w 0x263a05fc259062e 0x23a447388630472 0xb6c09480b1017e 0x121c6ae8093016a) (w 0x3c6598473115a 0x19c403a807900d6 0x24e1ce876080eb 0x28d4400898f1606))))))) (q (q (q (q (q (q (w 0x19c434288e515ee 0x2d8446b40d991d2 0x5ac06c413986fa 0x239c4708897186a) (w 0x2f1c00f40d98d0a 0x229c49b81091f96 0x25bc4bb85e1124a 0x262c7eb89510efa)) (q (w 0x19c418b83430ef6 0x24f45f58934803f 0xd0c3be896f003e 0x2c200fc3170ce2) (w 0x228a058c1671f4a 0xb842c188a7023e 0x364058801f186e 0x2c6434284cd0002))) (q (q (w 0x6d458b83fa803f 0x30844c587f91046 0x23c41f8845108e 0x166c28d851913f2) (w 0x32c08485d30a9a 0x236c47d889911ee 0x4e400f88f911e6 0x1334504800100ea)) (q (w 0x7e58c867118d2 0x38d44ab83630b65 0x166c2ac84c1085a 0x23dc2e985a70a9a) (w 0x133400088f911f6 0x38f47c3407582a6 0x2e476e8a2f12de 0x375c393806f0eca)))) (q (q (q (w 0xb6c33889250212 0x248a047c259062e 0x23e0478f6d0166 0x20044c78da3175d) (w 0x4a404788e911ce 0x33a4456807505b6 0x3c018806b0272 0x400f8d8109f6)) (q (w 0x2240408b19004a 0x2c63484cd1412 0x133441280351166 0xd400580a91166) (w 0x22d2005c8b3099a 0x230200fc8c11ea6 0x19aa012c66d0dba 0xd8c55640358caa))) (q (q (w 0x2144216895507c6 0x19c42cd8fb11aa6 0x8bc77a40758b4e 0x208c6b486130322) (w 0x166c428885512aa 0x8bc0da89a88113 0x23e03d8ef503be 0x8dc2d5819517bd)) (q (w 0x2c617d88ac8153 0x2ce2d385ad06ed 0x22b2065cb691159 0x6e414f40d99862) (w 0x4a61ca86ac823f 0x22b209cc6750831 0x8544a540f781ee 0x38341a4863904b6))))) (q (q (q (q (w 0x1e0c13e86fd09c6 0x1c6c3918a2f12c6 0x5060bc82db0e3a 0x22b2074c0e91159) (w 0x13cc0a040838106 0x53e13488ac828f 0x5060bc81410269 0xd2410a86fd105d)) (q (w 0x2e0c45641518686 0x5860cf88ac82ab 0x22b20b2c2891159 0xbbc456419b851a) (w 0x69e14888ac833f 0x22b207dc27301f5 0x38445640f381e6 0x37606e88ac81c3))) (q (q (w 0x22b2072c0e51159 0x3e445640ed81da 0x6960d288ac81f3 0x22b20d4c2651159) (w 0x99c45641b7850a 0x71617988ac837f 0x22b20d9c2730365 0xc1c45641c9850e)) (q (w 0x73618288ac8397 0x22b20f3c9a71159 0x2d8c45641eb967e 0x7fe5af88ac83db) (w 0x22b2102cabf1159 0x2acc456420d95ca 0x84e5ee88ac841f 0x22b210dcc031159)))) (q (q (q (w 0x213c4564223980a 0x8a625988ac844f 0x22b2116cc6d1159 0x2874456424199c6) (w 0x99661688ac848b 0x22b2133cd671159 0x381c45642699312 0x9be61d88ac84db)) (q (w 0x22b2138ce2b1159 0x343445642859bfa 0xa267af88ac850f 0x22b2145d0a91159) (w 0x40fc456428d976a 0xa4637988ac851f 0x22b214cc3c51159 0x15a445642af9432))) (q (q (w 0xace67988ac8563 0x2312130c2611159 0x1fc45642b984e6 0xaf624088ac80ff) (w 0x22b215fc2730e41 0x32cc45640f181e2 0xb7e24488ac85ab 0x22b20afc15f1159)) (q (w 0x6b445642e19436 0x91e1398246835b 0x32176cad91159 0x6c4456400d84e6) (w 0xb601688ac8363 0x22b2139cc111159 0x29c45642ef8c56 0xbce62c88ac814f)))))) (q (q (q (q (q (w 0x147217dc001122d 0x19c43558951082e 0xc1e3c2804c860b 0x22d2185c3b70015) (w 0xc491432b944a 0x1934295433185f6 0xce6111856e8667 0x25a1a5c5150fbd)) (q (w 0x6545d74097859e 0x2dc178434d85ca 0x55e0ab83e6816f 0x16f21a7c6430335) (w 0xb646d2435186f6 0x23542b8435d84b2 0x25dc64c836a86cb 0x8dc21884391316))) (q (q (w 0xecc4ab87f50466 0x16742a683690842 0x72c143436b8ba6 0xdbe0748148850f) (w 0xf7a1bac4e50825 0x13241be856b07de 0x37c03484710c92 0x3ea034c7a9106a)) (q (w 0x123432484730056 0xae034837d090a 0xd440358dc107e1 0x13ec3248471001e) (w 0xac1be84851306 0x98432482288057 0x2c4c2a488e081bf 0xd9431081e08453)))) (q (q (q (w 0x3c1de8043009e 0xdf4015815f01be 0x98403583de84c3 0xac0af80df001e) (w 0x11c41f8402b86fa 0x3d245bc827481bf 0x258c28a81091e8e 0x131c015415f9316)) (q (w 0x396072819a8057 0x3632130c32d0d7d 0x262c4ec40e381c6 0x2eac24a427592c6) (w 0x17541cc8963149e 0x28dc06a43518a26 0x2b742ab87230fd2 0xde63a5843c86cb))) (q (q (w 0x262c4b1851513b1 0x215c760850886f7 0x125c3f08add1d9a 0x28e428a85d304ea) (w 0x14542e98274870b 0xe2601b86f884eb 0x37821c6c44113bd 0x212c1634391887e)) (q (w 0xe5e3388b4718f6 0xe421cfc65107ed 0x39dc2c3439182f2 0xe8e21886108743) (w 0xf32088c0cd0221 0xb6405f43ab9d36 0xebe18b8dee817f 0x1c2c7df838d00bd))))) (q (q (q (q (w 0x30457986ed16b2 0x311c27683c7006e 0x1a7201bc43f09c2 0x17e337862f1a4a) (w 0x106a1d8c1090701 0xef608485d312f2 0xa9a1dfce8118c1 0x6d461743c19902)) (q (w 0xf164d0866a8787 0xe221eac59d0841 0x4e1e783c70026 0x22a21c4cccf11bd) (w 0x237a1e3c62d1826 0xc49443cf9662 0xc43543d7923a 0x93462843d990d2))) (q (q (w 0x4d409784f500b6 0x76a1efc7230fd2 0x354435543e591aa 0x994552808287cf) (w 0xfb60a7819a87d7 0x224a030c5c900c1 0x22da1f7c8b509e2 0xccc25843f3880e)) (q (w 0x45e08b81450086 0xd620a2c6470a55 0x58419281f1180e 0x9bc29581bf0daa) (w 0x33a192c1a7028a 0x22ca199c3f31026 0x22e4199826f02c6 0x58e19288bf1186)))) (q (q (q (w 0x14ac0df86e306b5 0x58e0d381630316 0x34cc0a48023001d 0x58c1378b908047) (w 0x62e0ea891282c7 0x18b2192c1d51169 0xbf446080b103aa 0x13bc17b418b8316)) (q (w 0x36ac17e88c10316 0x18b4398416382c6 0x58c41980e91172 0x58e1f98dab064a) (w 0xbda0c5c599117d 0x22ca0eac3f3012a 0x1b7439643259bba 0xcce0ea88b51182))) (q (q (w 0x312a0eac1d51169 0x145479e82c91366 0x1d4044880103a6 0x174c1998123011e) (w 0x91c0da8aff116e 0x132c547864101de 0x58c0ea806900f6 0x13dc6df88a280eb)) (q (w 0xccc26580751256 0x2a3c3208b1900d2 0x60471f407583aa 0x169c49584f71146) (w 0xccc0348b1900ea 0x204c459407583aa 0x23e1f980750113 0x3fea077cafb0665))))))))) (q (q (q (q (q (q (q (q (w 0x3cf47d88ec10a36 0xa020c0c5d31316 0xa405741d39676 0x313c07580230292) (w 0xb241738ff71142 0x68c0c0875703a6 0x15b42b582590322 0x1b8c31f864111c6)) (q (w 0x3bc504866d0cd6 0x16bc0478407116e 0x132c0b185a50b5a 0x29ea011c33303aa) (w 0x132c24380298c82 0x1b8c1b0408f83aa 0x10fc1178ff71142 0x226c2cf86110c26))) (q (q (w 0xb24173808f01d6 0xccc41f881d0d1a 0xfca047c1d502c6 0x262c7d882f70a2a) (w 0x174c03a8023011e 0x35ba011c3330ce2 0x33a03aca2f1676 0x132c08740238046)) (q (w 0x8e01188bf03aa 0x7542658a591185 0x449140238046 0x83c0e083c0811f) (w 0x6a411380d90042 0x7040ff4021834a 0x3a057c1a9054e 0x89a03fc89300fe)))) (q (q (q (w 0x196c0d640d981da 0x364007811301ba 0x36643c82df066e 0x5e406ece5d1171) (w 0x5ac43c40d981b2 0x38bc45c40ed9126 0xdc45b8888681df 0x5bc036885e8303)) (q (w 0x5240898893001e 0x1b60b381431a66 0x2adc02586570555 0x1344036883304d2) (w 0x4282025c1670352 0x3a036c04b01d2 0x44c09d81a90426 0x1b60b3806d022a))) (q (q (w 0x3a403684d10291 0x22e2025c1670096 0x5cc03f406d9c5a 0x454089806d1172) (w 0x195c145407f8096 0x45602588b88227 0x1b209dc0e90ecd 0x59c08a813b1b3a)) (q (w 0x2852025c07f0096 0x5e4436406d8352 0x5ec443407f90b6 0x12c077411582ea) (w 0x2c3bc88ba8277 0x3c08e88b7051e 0x7ac45e82af0322 0x3fc09d88b50002))))) (q (q (q (q (w 0x2e0ff81a90482 0x117445f8b411165 0x28b445b809d08c2 0x11401f8265116a) (w 0x3c07b81ef023a 0x7ac29582af0016 0x445e81a902aa 0x22ea005c1670276)) (q (w 0xb0445f8d1307ca 0x8941108001117a 0x2bc06c88c3061e 0xb240ff81cb1182) (w 0x2e09d86570016 0x2c0ae804b10f1 0x3840798a1e8017 0x6a432b81130556))) (q (q (w 0x7aa005c00b01b2 0x2c076404582c2 0xacc007400b8096 0x19840d48a150042) (w 0x27663c88c08097 0x34b425c84f11169 0x3c78287711126 0x450a80210096)) (q (w 0x27445c86610352 0x2a3c45940219182 0x230c45c8f670097 0x195c0d58c95117a) (w 0x8445b832b0002 0x22fa010c8c10016 0x8646080211dc2 0x1fda057c3011991)))) (q (q (q (w 0x58c43c40d98caa 0x3ce0008b0081db 0x1efa03fc11500fd 0x13e439841138b36) (w 0x4762ce87c6822b 0x11e209dc65b04c1 0x17844fc41498b3a 0x2b605684dc82ab)) (q (w 0x2320aec31712fd 0xb6c4ed408d830e 0x5be2d0883082c7 0x324a0d1c44503e9) (w 0x11bc17741ad819a 0xf543438df883a7 0x40844d580670a9a 0x119475387c912aa))) (q (q (w 0x19e1b487310b3a 0x23c20eac7310709 0x7be47b88ef00d2 0xeea0fac1c11785) (w 0x2caa109c1750ede 0x17440da86270416 0x8863bb89748417 0x324098801504fd)) (q (w 0xa944dc8a1e844f 0x3a1204fc657013e 0x23e2123c5330a2e 0x986000888b0046) (w 0x6be42b8809035d 0x672134c5d50745 0x34ac6a1419d8032 0xa1646a82848503)))))) (q (q (q (q (q (w 0x6ca16fc6e70cd9 0x13c0ee80990412 0x117c03282530092 0x11bc14040098012) (w 0xfc0218d428093 0x19606d81428087 0xe5a04cc59f0605 0xcb413240db8ba6)) (q (w 0x50e0d28161001e 0x6ce15385fb03b5 0x82618c85e113c1 0x30aa132c657151d) (w 0x5840f142819d1e 0x76c0e1804103e2 0x1160e6804485df 0xda017c02f07d1))) (q (q (w 0x11f4009403788fa 0x12b446040138182 0x61e0c3885e839b 0xad217bc1b5181d) (w 0x1c4c0a5867504be 0x52e11e874f0e52 0xdba15aca3104d1 0xc0e267807b0306)) (q (w 0x3812151c2a31901 0x782027c1df009e 0x93c03c835703ea 0xd7c11f8aa283eb) (w 0xcac46041898312 0xd5e10d84e88667 0x6c605882ed0361 0x1bd459281011aed)))) (q (q (q (w 0xdbe46a81dc86b7 0x22c21b8c83b1195 0x415c48e43858ece 0x9f46e6827e8747) (w 0x9e12d802684ff 0x26f418484a31e51 0x2b9a184c39f136a 0xeee15482a503e6)) (q (w 0x230445783091185 0x17641c8430989de 0x338405043918a2e 0x9c1c883c1805e) (w 0x17642a343d582f2 0x16947e08a11197a 0x2b540f8869d03e6 0xa94323826b0382))) (q (q (w 0xc64189830f0552 0x1fb4026853287cb 0x26dc39187250f06 0x41ea83e501fe) (w 0x19840bc80cd087e 0xf5628b85ce809b 0x2a7400980270781 0x3a143aa81e50efe)) (q (w 0x10fc27684e107aa 0xa0c2ae85b88027 0x8dc119861114ae 0x3c245a38823067e) (w 0x176442c885110aa 0x3d521e0c43f0cba 0xbc78488610bb6 0x13b427083c11d0a))))) (q (q (q (q (w 0xfde29b83c18a62 0x1fa41fb80d3006d 0x215c19f8b47153a 0x289c784885910a6) (w 0xcfe29880cf0ba6 0x4a08cc11910f1 0x3c2a009c001067e 0x33c3ef85d3103a)) (q (w 0xa94298833d036a 0x1a14009830f07ca 0x10fc33084ed09c2 0x13b4270804d0232) (w 0x6ba009c2930612 0x145c1c982470fd2 0x10fc11b802f0e96 0x1a9c183844c809b))) (q (q (w 0xc4c21f85d3009a 0x4c45f404d8632 0x4c78288b28027 0xe4c61585f48027) (w 0x8cc0178101163a 0x250463a80a112d6 0x9c16482d7136a 0x5e412c843f15fa)) (q (w 0x1bf46cb41018002 0x1e143928b4706b6 0x332c3f6805700b6 0x4660bc80cd0a66) (w 0x1434123c39f1185 0x40421f811905af 0x13842768309019a 0x1b2468388788203)))) (q (q (q (w 0x1fa401b41199186 0x1dfc3c18a9d006f 0x40408c430781a6 0xbc2e980a08203) (w 0x176c050411991ce 0x462050c02f1422 0x9c050824b0002 0x239a08cc1790722)) (q (w 0x46418b804d0002 0x282026c0cd02f2 0x79418380270496 0x13b427083d50eaa) (w 0x364442c4027887e 0x9641e089a30596 0x2ac401b40a18a62 0x44406987690ed6))) (q (q (w 0x13445780270142 0x9e24784e109da 0x4040138317115d 0x4e45f80130d0a) (w 0xc92013c01d1871 0x1e0c0a840138026 0xde38e8723145e 0x3782009c0d90025)) (q (w 0x13628b842f0bbe 0x9a050c6470d39 0x28bc52b82831fbe 0x22cc2cf88bc804f) (w 0x4c06c88bf0002 0x2bfc45a86551aae 0x222c2cf88808027 0x36600983ee81a7))))))) (q (q (q (q (q (q (w 0x12dc1f885530159 0x3ec02484231b76 0x101c23782bf001a 0x11bc25c8cc11ae6) (w 0x4c000865501b2 0x8dc00c8f92801b 0x33dc55c838b0622 0x1db45a38e0d0692)) (q (w 0x4e12c82db0f0a 0x214200cc4ef04a9 0xeec7e0404980ea 0x644604075861e) (w 0xd0a006c8b9001a 0x12ec01a401994d6 0x23d2006c00d006b 0x36647880ad83ae))) (q (q (w 0x22c436e86550ccd 0x174c1f34101801a 0x4667ea853e8223 0x75e49f84ef122d) (w 0xf0a0f2ca471105 0x93c0fa81e1061e 0x31240d7424b80f2 0x2d1c13f42558fbe)) (q (w 0x40457f801e84ff 0x16ac10a8254803f 0x37843f087e90cf2 0x14cc75f8547089a) (w 0x3e62080c59b0ba6 0x4ca10ac42f1376 0x7a126cc2b049a 0x3600688b11426)))) (q (q (q (w 0x28ca00fc42f0f9d 0x168449a42558592 0x8c45842bf8b3e 0xc1e16c83ae8597) (w 0x3db40b186691115 0x26f44604163862e 0x43fb893e8613 0x16bc20a8e228623)) (q (w 0x264405587270eae 0x19c406284eb09fe 0x212055c2e704b2 0xe542e98a4f05ee) (w 0xff41fc8956810b 0x3e2217bc5090d76 0x255a19ec3990a36 0xefa19fc3f907ea))) (q (q (w 0xd6e33883990a36 0xcfa1c8cee70a01 0x14541c8433f87fa 0xd521c9c73109ae) (w 0xe440b982d9018a 0xd5619f82f70eaa 0x111c0ab87b50f71 0x3af47ad834102ea)) (q (w 0x3c0418c8233171a 0x2014411825b183a 0x21541ce87850f56 0xefc42c885110a6) (w 0xd5433b84d90fd6 0x2a4398839300a2 0x1462e9854d067e 0xefc0d786312099))))) (q (q (q (q (w 0x55e1cc851b0153 0x3f04013819313e5 0xa0c017825d1f1e 0xb6c06d895d04fa) (w 0xfa43aa8465019a 0xf34095831e81b7 0x167c1ca843f14ea 0x1d0460b412b8212)) (q (w 0x4bc38e89550b02 0x19d41d441938b4e 0x1fec2eb8c75108e 0x15342d38c7f12ae) (w 0x160438e8b7c835f 0x6bc00d874106e6 0x64a0d7c5a7069a 0x1ff463f41939472))) (q (q (w 0x64c05c801b06ca 0x183a00dca390b4e 0x1b0c34183e910f6 0x9760a3812e8327) (w 0x1c241f4805710f6 0xe540bc84e30d06 0x30ac43d814080af 0x138c2898f2507d2)) (q (w 0x5e416c86948507 0xd4421989be863f 0xd56382834886a3 0xe644b18ea512a5) (w 0xb6c6d88ac30eae 0x106467c43658e62 0x268c06882270af6 0x25bc3388259053a)))) (q (q (q (w 0xab4685429d93aa 0x2b742ab42ad97e2 0x1d2467c86f50ed6 0x57c41f875701a2) (w 0x19c412c80c90172 0x205c18d831d0a2a 0xe46187881686e7 0x21ec02d814716f9)) (q (w 0x13cc1f481931a96 0x19c428a82150d86 0x97202dc2db02f2 0x3440a5414782f2) (w 0x85c517896f0172 0x335403787650e4e 0x9640848dd7062e 0x9f2037c67105b6))) (q (q (w 0x1c6c51789630ec6 0x1a32068c1310e3a 0x3f02098c67115d2 0x4d4378871d004e) (w 0xb6c01b4027819a 0x5400b83ac806f 0x9c01b812f1a96 0x1d5423280cd05b6)) (q (w 0x299200ac4f907d2 0x7f2013c05510f6 0x8d43be8047145e 0x2c8c37a8b1d0426) (w 0x3b8a01bc2db00b2 0x258c3f6887b037a 0x1c6c3928ba5073a 0x9a023c13312b6)))))) (q (q (q (q (q (w 0x138c4ad8707086a 0x15654c86a8804f 0x1660bd89d10719 0x262c37a8c4d0d5d) (w 0x65405e80390cf2 0xd7400c877b0332 0xc1c4b880bf16ca 0xc5c12c817305b2)) (q (w 0x14547ac8dee8033 0x96430190848073 0x374a05ec73108ca 0x1d5205fcc6514fe) (w 0x215483d84f909ce 0x226a09ac781108e 0x229c45288ab1026 0x33c04488be8297))) (q (q (w 0x3445b88b91186 0x7f62cf83bc82f7 0x5ea10bc96511fd 0x14341cf417b948a) (w 0x3445b423594ea 0x222c511893e84bb 0x5ec27b88c086bb 0xde20bdc8b91126)) (q (w 0x25ac39282190fda 0x21c416882e30d26 0x86606286090212 0xde609782750e35) (w 0xe4e46d86dd0cd9 0x2dac246847301f5 0x2394591837d0022 0xedc1a8805116b2)))) (q (q (q (w 0x237c00088e70246 0x1464758a490e62 0x2dac22a844f01bd 0x166c472837d07c6) (w 0x1e427a84e500a2 0x68c05b810710c6 0x29241c982d9063e 0x23b447388eb11be)) (q (w 0x14600087310432 0x98403480191269 0x3419882b91282 0xa5c51340198002) (w 0x1a64c582750696 0xf8405a82ff009d 0x1f84299842d090e 0x7bc2cd80690eae))) (q (q (w 0x26bc43f863500f6 0x19ac33686410dba 0xedc4d08001001a 0xc1a027c2590e62) (w 0x230c2e983171832 0x2242027c019009e 0x30ba034c8ff0046 0x13941ba8e230372)) (q (w 0x7bc2cd815709ea 0x1a433686dd10fe 0x13c16c82d105c6 0x1cc41db89a10032) (w 0x223c01182de8033 0xedc4d08b330032 0x2ccc02888af0e62 0x6645f817b04ba))))) (q (q (q (q (w 0x23f2027c6dd0709 0x19b2028c88f0046 0x5cc4d08051009e 0x5ec1db801902da) (w 0x230200cc25d0e62 0x4244b5830f1ab2 0xca446d404f818a 0x1a84286804f11d6)) (q (w 0x292469388da809f 0x1944027821911d6 0x237c364815a809f 0xb64304865111d6) (w 0x2462027c731009e 0x1cc40278b6d02b6 0x8c47b404f8ca2 0x26f402840fb9112))) (q (q (w 0x13c4d0830880a3 0x21f2027c731076e 0x268402841578046 0x64027816d02e6) (w 0x974398817b076e 0x23c4565891a8033 0x246a027c65704ca 0x1cc400682650656)) (q (w 0x13dc12e817b0032 0x230200cc8b91126 0x5ee00c80518a46 0x147a0f7c4c31b51) (w 0x126c3ed846b0baa 0xa0475388d30156 0x1d1c47c839501a2 0x258c393810911de)))) (q (q (q (w 0xb9c0628d6f0eae 0x2ac0f788b48157 0x22bc29680010f2e 0xd7c12788728157) (w 0xe94187816702d2 0x23a447d87270dc6 0x3140bd82e70156 0x199a055c01904ba)) (q (w 0x19aa0b4c6570dc6 0x23c20bdc6570986 0x9740b4817b0f2e 0x220a055c0190156) (w 0x14401181ef09fa 0x3cf2055c0190156 0x5a62e9898b11a6 0x2232055c0ab1161))) (q (q (w 0x264a10cc8fb0046 0x239a140c00d0452 0xe9446e42b9874a 0x412e82b90502) (w 0x2ac0b580c505b2 0x230439882ba8503 0x22d215dc25d0573 0xb4612e879702f6)) (q (w 0x33a140c0190502 0x347c4614137826e 0x6415d813710f2 0x6416882810156) (w 0xc2c00c40ab917e 0x1e5c48b40198156 0x209c1348a108157 0x1a2c16982e50372)))))))) (q (q (q (q (q (q (w 0x283451084f909ce 0x119412c81091586 0x224a09bc59f072a 0xc0408c40198032) (w 0x22dc40988c1132e 0x19bc0308ebe8233 0x14fc34d8167030a 0x243428a83010dba)) (q (w 0x230c45b8119120a 0x85c47a4061819e 0x18645b800100c2 0x18445886cf1181) (w 0x92030c00d0032 0x22d403088b1098e 0x22fc00688b70e62 0x33c04488b8804b))) (q (q (w 0x42411a88c280c3 0x94067817900c2 0x8d2044c00d116e 0x33c04488ed0452) (w 0x5e400688b700c2 0x230a044c8b3004a 0x46600688b700c2 0x1b241c380a50469)) (q (w 0x3445b80cf0232 0x296044802502f2 0x195c0528a43121d 0x3445b80610112) (w 0x752044c8c11172 0x2c4c0a983790b82 0x26f413281791186 0x3445b88b9098e)))) (q (q (q (w 0x2dac3248b80814b 0x466263837d07c6 0x33c04480a51181 0x4072044c019004a) (w 0x208c4ca829b0b4a 0x1f443e688c30eda 0x91c2868a750936 0x204c2cf839504b2)) (q (w 0x4ec45740a5887e 0x169440e86110ba2 0x1b244ca8a93070e 0x29446186510cf6) (w 0xe542cf8813087e 0xa5c4e08714814b 0x258c5278bd3153a 0x10fc2cf87e10fca))) (q (q (w 0x3bc07586068277 0x4ec299818582ce 0x10fc40982470a1a 0x1bb209dc0a501fe) (w 0x1ce433e846d002e 0x258c0948a9d1292 0x14cc01987e10fca 0x10fc2cf83951542)) (q (w 0x4ec16b81850067 0x29640980a501fe 0x268443c80291b7d 0x22dc0678731014a) (w 0x3404488b90032 0x22d2012c8c1004a 0x3419940898e62 0x340e688bf004a))))) (q (q (q (q (w 0x89c0de83b4804b 0x232412c81091e92 0xfe455d40a58a2a 0x174c33e86110166) (w 0x146c28c859f072a 0x2ce40e879d0836 0x5a405984390a05 0x146c28c859f072a)) (q (w 0x18412e413b8836 0x13cc05288ae80c3 0x214c3928b470f96 0x174c1328e5f10b2) (w 0x9403080cf1172 0x3554759406184ba 0x4aa052c8b1001a 0x126c3e68add1562))) (q (q (w 0x29d2095c3950212 0x1b542ff40338066 0x5dc45788c310be 0x33c052812b0066) (w 0x64012825d00c2 0x230a052c8b11166 0x1c3408c412b9cd2 0x22c2071c4c701c6)) (q (w 0x22e403080a50256 0x1ef4292887a80c3 0xa0a052c2db074a 0x13cc02b8103020e) (w 0x22cc012859f087e 0x15e030825d019e 0xce53a81090065 0x32405c855701a9)))) (q (q (q (w 0x4c1d287d10fda 0x22ca06ac17905b6 0x97402b80cf0066 0x12d202bc06102f2) (w 0x3f4c0cc8c17165a 0xd343ff880b1096 0x15342cd85a7175e 0x248c47089210026)) (q (w 0x5e416d8001001a 0x166c29781ae8027 0xfa43c580a511ca 0x5e42798f250eaa) (w 0x2712052c5130a1e 0x2ebc1a8801b0332 0x138c06a88e50b36 0x4c27988bd014a))) (q (q (w 0x15c1db826501c6 0x1a1400c800102f2 0x9403082db08f6 0x281413440139172) (w 0x10da00dc59f0226 0xcec341870710f6 0x15e12c81090762 0xcec05c84f30505)) (q (w 0x5e416d8259074a 0x4e00988be80c3 0x29627184f30769 0x41440dd85e70741) (w 0x1d0c5088b23102a 0x3562a682591e4a 0x21e2089c2cb10f1 0x1f4a08cc0130996)))))) (q (q (q (q (w 0x8741908237033a 0xd0c1a487bd02a2 0x1e743c28b47149e 0xb6c1ca83770f4e) (w 0x1e2c3a187750eaa 0x143c2798f250e66 0x14c421f85150a26 0x366a095c5150542)) (q (w 0x19d412d80b508c6 0xd8c017848d090a 0xe5421f816f06aa 0xb6c27985a70a9a) (w 0x143c23d812b0a62 0x464459859f0a26 0x22dc45c8113019e 0x4ae0128013001a))) (q (q (w 0x2ae413e827b000d 0x1e9c3ce8b4712c6 0x634034400784b2 0x23ba0a8c2611026) (w 0x5460a888810046 0xf343c880171bd9 0x1c0188b4f06ee 0x28244c1887d001e)) (q (w 0x10fc23d81531112 0x1c44ce400789f6 0x54c0d1800701d6 0x4e463a400789f6) (w 0x5240ca8b230f92 0x118c5d680311292 0x123424280b501ea 0x6c1b1836d16b2)))) (q (w 0x1c2a685a702de 0x33c1ca859f09e6 0x54445982db09c6 0x22e401288b70032) (w 0x464095800d0026 0xf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,231),(1,16979255381),(2,15237402456538739040278),(3,8855446078808526823477),(4,596756015677170069455684821045),(5,100609676443681),(6,1761333),(9,1080987070165852185),(10,172884213408903170337946100065019703328793),(12,16107405365),(15,99135754595091017147949124),(16,100613635973172),(17,1581209),(18,16107143221),(19,170157302256680049304896280652121291005969),(20,14295916697),(21,132506520821961),(22,127008962437172),(23,34155475169369098644045873),(25,279805582297442755326731616281),(26,1843415),(27,11602063131372003454683144632115259181663061614598),(28,2576121064631516120100024168710173),(29,109958679560256),(30,15101263998),(33,9076770979996406718599),(34,139100503253044),(35,172880558173908960808947695324734981054472),(36,115762617180922759382229045),(37,16510525512),(38,38387195238936259928244256),(39,905324138737598528),(40,1843324),(42,38387896273766103323918406),(43,140212453967644897299027801758178052669465),(44,29319919442339125969518609),(45,21104029989330963805870708446904885273),(47,107603732844947650472878148),(48,20771276762517569455817539993171566617),(50,972865490979594390),(51,3800484190580992712726),(52,139646432968728),(54,118209782014004),(55,172884213855123609862501779567114352533520),(57,76775202269755489650253956),(58,122110584403403015448961087),(62,38388006751547119590703126),(63,1008889889078911009),(64,15100084248),(65,104465886789684),(66,8377088290750525302017670955851849),(67,15237582613718174720022),(68,14228095063),(69,139652473274422),(70,9445881507353824829585),(71,14362132566),(72,38388006967746293205286972),(73,21103786600412696970201225015891206183),(74,6510272597),(75,1842040971433844782),(76,314474553079777618542937489446),(77,123709353894071),(78,15101255804),(79,9224331408041292513412),(80,139104060145843),(81,1270064574820999191),(82,37782732329133343252824068),(83,126035128889805807785943092),(84,314470925970277396723415048262),(85,1035944469373575197),(86,1135030264285274176),(87,9445872482559699689617),(88,106115556941876),(89,8356667231257567992292507988394057),(91,3468379716619109343251),(93,37782068160772246387990534),(94,31133049971394379682062357),(95,2576175538829464428093154028568598),(99,977386678698819648),(101,959382182505267252),(103,102),(104,2089303612808067765794752537198600),(105,8486403077402335715352),(106,424665239308178601285016581282717970671771622206056421195955013042180),(107,2576175538829538377217728290676789),(108,1135030265628328000),(109,11602063196713695561530302207424191588785606533145),(110,2089056),(111,117112150016204),(112,86321663205428),(113,9298240002968560148637),(114,959364588171845684),(115,1013428673951506582),(116,86321931657268),(118,12952436760),(119,123155503390753),(120,117112082473012),(121,141295700721728),(123,117108525670452),(124,117107988668468),(125,125351036977176),(126,118760678162486),(128,2576145825246207174063864964104224),(130,15101141056),(135,16175005889),(136,314473646385435442613838282814),(137,524312),(138,5839167565),(139,609131789255612997773428842548),(141,968374535333134468),(142,32644797613789417134792777),(143,11437445230550092996630),(144,106692315775973391331721252),(146,623994323798635246088541937828),(147,1026937271662444641),(148,1022627332334852472087108984886),(150,16913170529),(152,7707630123940087290879244996411420),(154,1049811541320970209510514237493),(155,20771479601466468518520131713593712660),(157,21104030014091578201668670821014888476),(158,1026937273743024228),(159,314474552489441271389002047513),(160,20771276762515151198313905717109751816),(161,1148518521367576628),(162,138001326964788),(163,2535556245424212743216733094068244),(164,33249260523596731722121289),(165,628946083992553136999522557980),(166,31435871731111196889497625),(167,12013690932),(170,38387896246749454301323311),(171,106115086336024),(172,1020159308835078487204125941782),(173,140753998880969),(174,314466089639638480372145266710),(175,124826276785102180816461828),(176,11611185204),(177,4665479141360408380107136080207925),(178,103366039732276),(180,8376949640861219667228851161317431),(184,12986944728737324965905),(189,15101239479),(191,1013431976446140573),(192,1008892088639037473),(195,123705863938064),(196,1153045212618539165),(197,2089072),(199,252566065287064981705584975897),(201,132045178619906885453066029297402185457686),(203,140747689345048),(205,97867541938228),(207,106115557187636),(210,11074052148),(211,103365100077108),(212,12282388532),(213,17114833079),(214,30226355606674611708010521),(216,1031430428077113396),(217,9076649365211933098148),(219,98417364869172),(223,12550823988),(226,103916399468596),(228,103914923008052),(229,139100905775156),(230,15101247612),(231,1080949680865411157),(232,12952928328),(233,628937923042217900062364713012),(235,1135033564162474081),(242,1135023664531251224),(243,972894631594500148),(244,5679297543922090788354788400824345),(245,103366375276596),(246,7084401000295847854108),(247,15101239489),(250,7416460416825209102481),(254,314470925933311835586848808985),(255,103915527053364),(256,819740902477799478),(258,100616321007668),(259,63169953166600872457928726),(260,14093884498193162969135),(261,77380550699842283129135143),(262,76169411045731338307141684),(263,139100905914420),(265,1000352270494192412866270928913),(266,314473646016451016044577366048),(267,628946083992553156790731857984),(268,131948912050200),(269,124807187562548),(271,77380550699842283129634927),(272,945824577910313283531749818384),(273,124805576818740),(276,117659958190103),(277,1026906485336866913),(278,1139542110049198132),(280,2271852729299684337516471925555249),(282,5172640880747009230815103897829398),(285,752689609143123117229390110729),(288,959364588843016244),(290,117107988676660),(292,1035927981665927332),(293,33400768352283026146096829674994573406),(294,983009018693437312647097892868),(298,57123700556860616949809172),(302,704565),(304,6845628440),(305,17248952444),(306,14295834807),(307,1031422181739896884),(310,125906363514932),(311,135802303709236),(312,959367336950997044),(313,8449586183988720205876),(314,124826276857168573766492182),(315,1153060609606402205),(316,14430150852),(319,8782590386856053710182960117022740),(322,125908376821812),(323,1139508572796952628),(324,135802303840308),(325,9372053975568166846516),(326,1107991623890296884),(327,125906699345972),(328,16980123700),(332,9113723013288842002484),(334,2556488436820567262242249528381636970246386325647043797014),(337,7047507517102942773384),(338,104465886920854),(342,3579091728798478155793),(343,103364630306868),(344,139102516387892),(345,139098758209588),(346,33617972143531301750183879628325511986318139342854),(347,959372834509135924),(348,15100510295),(350,125908376657972),(351,1035953266204942409),(352,16175079607),(353,8892303538159263228040),(354,2097335),(355,14020088513050473570349),(358,19647295278696244109811718),(362,118761551192116),(366,38386973832963681350492182),(368,117110606028852),(372,14228103265),(373,19345063877848428137775132),(374,86321663098932),(375,837766298721116212),(376,3468379716618840866835),(377,972894631594532916),(378,16980517080),(379,20605326119329653109544261446563119132),(380,10330469431197724491796),(381,14227914836),(382,139101174472756),(385,1013420427614298164),(386,945824578020921707974638534718),(390,4685968444562810036279),(392,135256104468582),(401,84628017399257081986621460),(402,1761352),(403,106115691372716),(406,140200551833772),(410,17114603736),(412,1031432077814431796),(413,31132533327436932286980103),(414,38387896287281850008354895),(415,4169459613798752862285),(422,4612194981816908029997),(423,135800693096500),(426,279807093712908628154850344992),(427,69218825493248063675998260),(429,38388006967746293205229647),(430,5111736718481236939805102610751517),(434,1405087159795162266274275600219790761527549974),(435,99135754586083817758990406),(437,2576145826757438253567896508178494),(439,1031421082832273460),(440,435607954930746749394119471954956921282566),(441,2576175535807002404180434304049173),(445,15237582622516415488022),(447,3210107310480587538436),(448,28412966809682178847457300),(452,1135023666544517174),(453,11363757335096324431892),(454,12986944728737325260817),(456,57730893922596550892511257),(459,6267579042081445970151137222295605),(461,139103254331488),(463,17114833118),(465,1144030864054665313),(466,26296350433634148407255060),(467,702645111263764504),(469,6653358290175870820489750506749991),(472,28412966809694823700963348),(473,38387564223370526038982704),(474,31133160660864922755940356),(476,115154243088435036375621705),(478,2576145825548512370896274943565849),(479,38387896287281850947977286),(482,135245567950872),(483,138552693456993),(485,4611978784842451255318),(487,954863187030450230),(488,119696643086577025620901917),(489,10330505474288394600455),(491,1144053407936053374),(492,1139528367697166352),(493,99135754586070623149301765),(495,8701468186055689696468287898198036),(500,224306412503116),(501,7896062248092404195380),(502,90169886793780),(503,14228357217),(505,1253462),(511,596759038729710496407606395012),(513,14362312789),(514,26297272838396777641328665),(515,1761433),(525,4685981958111276752969),(527,139101643718728),(545,111225344864159680946511889),(550,279807698175895012607363776544),(556,9445872508949925068945),(557,77681785917965522519097480),(584,108202919607636519708975187),(595,120411020501140),(610,123709353599129),(621,16174022680),(637,118761551274131),(656,7139720170694912253544096588202016),(661,103366039601204),(670,21103786620222760761853058180589027350),(689,7768700182563646550120300613918744),(711,108203546837467422681391177),(716,2089201),(728,11006255143),(735,125732454690528032190963780),(737,104465886683271),(750,314463067251302467504370524185),(758,38387232159456451411697686),(761,959372835784204340),(765,12819341489),(769,3800421137435417001991),(772,29319661129369800717606937),(773,135805055565988),(775,232759023736076107084845989908),(814,14093884491595690663998),(832,9408969986661927780404),(833,3579060206902842753046),(844,4989943235028163120981304092057673),(847,4686036004055584063548),(849,2023550),(850,15200626082875104337956),(856,16576725046),(865,3468379739159299039239),(866,9298185943824139460677),(869,1148557009711145182),(870,945889557857517472536567668761),(875,1974398),(886,216055242866692),(887,3449113),(890,222652312633348),(899,29319919505397767626555414),(900,257515709381291294091886379016),(902,13490077833),(904,213858904293420),(907,314474553005990651594350796861),(908,17181614281),(913,3514649),(914,3547417),(915,26296424243129542303227924),(917,3350811),(918,17181614233),(919,3350817),(920,8322211925),(925,3252519),(927,3350823),(929,216060075294796),(930,8486511133005321936967),(931,8855473093258928529472),(932,222105241501740),(937,15089724909611687182352),(938,222657145061452),(950,3547447),(953,17180704822),(955,1720444884831576111),(962,3547457),(964,108313707839621),(966,217711691604046),(967,38388006895679900658098201),(971,5839167517),(978,2941257),(981,1878068121400131634),(983,1896082519909613618),(984,68916741666347336533573703),(985,1927607717301207090),(987,314474553079768606944965091376),(997,3449175),(1006,1153027620231053345),(1012,3514721),(1015,108203546837467422882717769),(1016,1135012671898640540),(1019,16980558065),(1024,38388006967746293205008422),(1026,3449191),(1027,3481959),(1031,25388807397082652290990086),(1033,4685981958111478079561),(1037,123622995615123214654767129),(1041,3481969),(1046,85772108210197),(1054,9371972920119111884869),(1062,864776896871931929),(1085,1842001386330562566),(1123,100617126535332),(1127,141574580437472461531079393268394797301785),(1128,124825649627337670323806215),(1130,15369281588),(1176,140202229071968),(1190,17181630677),(1192,1720444885033271358),(1194,3416421),(1195,279807698323500494243930701892),(1197,28412966809682178847457288),(1201,3383639),(1202,594280739471172763566899650624),(1203,3383607),(1205,18740379584583234373206036),(1207,3416445),(1211,14093884496544566927422),(1214,12655038443398636167190),(1216,999917329071644804),(1219,38387195238940657437827097),(1221,3383679),(1223,38388006967746293205008432),(1225,255041944922882352690147565590),(1227,141295566454848),(1228,16980517093),(1232,119302649348120),(1234,119303454654488),(1239,141295700901952),(1242,17114833084),(1244,9224480046622218576019),(1246,17114833112),(1249,9076807008243603275928),(1250,27204041026120535947534340),(1251,126034354072502719557697556),(1254,7707625171273862973942379900780590),(1264,1720444885033402430),(1267,14093884498192558989367),(1269,38386973832963681350451225),(1270,106115557081140),(1271,16510623945),(1274,65289853518005418479853620),(1277,972894631259349140),(1283,6715303975492518330420),(1284,1769655),(1288,3320765255823988736044),(1296,129660504269983906628026388),(1299,14093884491596093440062),(1301,68916741666347340694356100),(1306,5152356030023180206816579912515638),(1307,1261025489527685125),(1312,3514709),(1313,17114833142),(1314,2089213),(1317,3837386685925652897799),(1318,314474552415622775944287592494),(1319,3383655),(1325,314474553079809160784839688240),(1329,140754468921532),(1330,1837537373954195534),(1332,1139528367697477686),(1334,16912228437),(1335,38388006954230545581228102),(1336,15101141175),(1341,16510525593),(1345,1855518784765788192),(1348,1032479775865302696978226421780),(1349,1112515016337727652),(1351,16510525641),(1353,68626588210679803741823939762308300822),(1358,3449161),(1359,257520848090832965900827885576),(1360,257520848090832965900962103304),(1364,309517653216830649460676886550),(1365,15906218120),(1368,3481929),(1370,1855551774141546556),(1372,1387141674270367780),(1379,11806488200064608370720),(1380,97868145918004),(1381,16980558017),(1382,1481698022776799240),(1384,314473646274736963220564008998),(1389,129757741858885),(1390,3514711),(1392,1477237857550147654),(1400,886464203882927368394676707396),(1402,8412616123095850721344),(1407,1761493),(1412,28412966809694825110355993),(1415,1441249191900184608),(1417,100061396803607),(1420,15101141185),(1443,3547445),(1445,38386973832974677137874969),(1446,954848891298914388),(1451,17248952384),(1462,141304357945456),(1463,141295700902000),(1465,17114603733),(1476,16175079625),(1479,1139543212849496240),(1480,16510755009),(1481,314474553079800153585719427120),(1485,16510623897),(1489,314474553079777614144219832368),(1492,7748194942240954539450896461865004),(1496,14093884496544566927454),(1503,252565763055637102942576877574),(1511,38388006967746293205090369),(1512,38387490413869084560539692),(1519,34156213174254881670037540),(1521,6936898554770341732061924385153049),(1522,10367556615365907464260),(1523,314470925933374897526504087590),(1526,1720480069539831902),(1529,314470925933311835586848563217),(1532,8855473099851636269140),(1533,1035945576267300947),(1534,8855401035659521876039),(1540,15385156547615750807578),(1542,1144000075715813461),(1546,1108016912255041711),(1547,13134644792563942072388),(1550,13208364209916567396390),(1551,8412674679794597789828),(1555,314470925933311840535187865622),(1557,1787969185918369801),(1562,9297978754048064987190),(1563,9298194926832661831741),(1568,1139528367697264668),(1572,2619698896935045136423),(1576,980554901272057150759902642205),(1577,1396163717401862163),(1578,1396149973036507155),(1582,257515709381291294091886379025),(1583,1909596069181636702),(1584,13208440776058035019846),(1585,3137817),(1586,14020097521898996146236),(1588,14899929301),(1589,4575296993367658446897),(1591,222852783929084812671995518985),(1602,16175079577),(1603,13134550210374361849933),(1607,14020088513049668231213),(1608,11806488233050628382752),(1610,16980386005),(1613,972888033719287889),(1617,139104060145851),(1618,108505778346419773397311553),(1622,11006173193),(1629,1616826354777866278),(1630,1824027674583752780),(1632,14430150804),(1634,1153045212618481821),(1635,111225787599528250737033264),(1650,17114734808),(1651,135804183290004),(1658,107599010100150317097787465),(1664,1107989974220161199),(1666,14020088513050138124341),(1671,13208364209366677250121),(1673,38388006967746293205024828),(1678,13134824936549372452965),(1679,17114603673),(1687,13208377720165357969481),(1688,106113677393948),(1695,2231322579062905063612209149960214),(1702,272378244514564324466885181462),(1705,314473646385435442613838397520),(1706,2089153),(1713,1927610467892314174),(1717,12617964804669589348377),(1721,118761551708293),(1728,972894630990553221),(1730,34156213156237184156049425),(1732,972888030699503764),(1733,1153060609606557853),(1746,19647332235249081641074710),(1748,15101264065),(1751,1080994217999245484),(1752,93091900179186579986096153),(1753,16175079639),(1754,9076770979996205637767),(1756,26297272815874931079487513),(1758,12987016787982039588881),(1768,972891882211819673),(1769,11437553318590417354774),(1771,93696436884977388666396697),(1772,1135039063399170237),(1774,1761481),(1776,38387453493361538668937248),(1791,14295687321),(1800,15237433991081509568534),(1808,224307687710798),(1811,886453928013460644046087569414),(1826,31133566520765789206003734),(1828,1540340480276619286),(1829,17114603721),(1833,4686022490505305563183),(1835,17114603735),(1837,17114775777),(1838,2089185),(1843,17181712597),(1858,224306882322510),(1864,10470006869),(1881,139652338819167),(1890,38386900045993434027507756),(1901,1157541660789178452),(1903,1080983215097413656),(1904,16980517047),(1911,1085451081401942040),(1920,2140065532221906542598),(1927,16576921702),(1943,11437373172956055117849),(1947,30830929165428868883472390),(1950,14093884498193834369086),(1951,38388006967746293205024816),(1956,103367843486942513972305945),(1963,124826276812127629019258942),(1966,16175079448),(1972,38387453493357689371549721),(1974,38388006967746290789048373),(1979,1387199398966370324),(1980,314474552969101674194794111049),(1983,267426484283635819374929559620),(1987,38388006882169101775986713),(1992,12544240880419607224340),(1996,14093884496543895789647),(1998,12618144960200965808201),(2001,1720444884026400827),(2005,1837537375027994705),(2008,14093884498193834369118),(2011,13577312605488242360365),(2016,1819524072808636460),(2017,13208422760010325221414),(2021,14020088513049668362285),(2024,115461750888651257893732446),(2027,14093884496544365289527),(2045,237713202851774116047855476780),(2048,123708011634845),(2050,4649142509311162490958),(2051,125905893957768),(2075,16174760113),(2078,140202833617053),(2099,1842018978516606982),(2102,83568722632727),(2103,14093884496544566591535),(2123,96218408689800),(2130,93997672215712058747043860),(2136,1008892086827352149),(2137,123155772317781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720998 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e43c86a314f5 0x4c45b88b90a2a 0x35c0ab401b801a 0x19b432880690dce) (w 0x4c13080fb151e 0x38c2638265076e 0x640128685000e 0x24400b40718036)) (q (w 0xb6c34280e31176 0x1c03880cf0036 0x22fc01280190026 0x21942168c5c800f) (w 0x1514046854102ce 0xe5409d88ff0da6 0x23e447787470212 0x4006817f11e6))) (q (q (w 0x14b423d802502a6 0x4e00c80070986 0x23fa00bc6e30311 0x3cbc1878017066a) (w 0x106c24d87d10eda 0x33c08484c3072a 0x6e00c800704ba 0x130c00d8da911dd)) (q (w 0x236c009850d000e 0x4e00381ef02f6 0x7bc00984c510fd 0xf2009c019000e) (w 0x1c26180cf1eda 0x312200dc0250026 0x238201ec3190626 0x3c02038c00d1412)))) (q (q (q (w 0x16141048fa31f6e 0x293c4c588d11046 0xe5409880b3108e 0x146c28c85d30b3e) (w 0x14342a1842d0836 0x54c5f9841b030e 0x1c406788c30a5a 0x6423d801305b6)) (q (w 0x9400384c30036 0x3f400384c3066a 0x4e00384c30036 0x6400984c510f1) (w 0x2fc4a04013800e 0x3db4461401b926a 0x96412e81090036 0xcd445882db0002))) (q (q (w 0x1a140718b190986 0x9400c80070026 0x20041a6803c8037 0x23944768a351a26) (w 0x22c416d801b11ce 0x9940718b19066a 0x9434280190002 0x6e00980070986)) (q (w 0x4c1db8081000d 0x5d403740078036 0x4247c3807d0a32 0x1e00388be8027) (w 0x6e48284ef1201 0x24b201ec09511e1 0x1c174406f83ae 0x2452038c8b9004a))))) (q (q (q (q (w 0x7d41258327200e 0x36f4434824f00f2 0x14545d888570fd2 0x1c45a408d8ce2) (w 0x35e08483648167 0x139c27c812302c6 0x1d942d08a8881c7 0xc3c4738f2f035a)) (q (w 0x3343718017198a 0x4130890911f2 0x22bc0668136802f 0x97400c8071002e) (w 0x22c200bc0250166 0x6403880172002 0x1c200bc8b30226 0xf3200bc017020a))) (q (q (w 0x38c45740eb959a 0x163a071c52d0002 0x9f409a8637100e 0x33416d839701b6) (w 0xcf42e984e709f2 0x230a06dc4650ce2 0x33c06d86571cb6 0x1c05980cf01c6)) (q (w 0x974012801700e2 0x8cc30683aa800f 0x1d547e08099068a 0x5f42cf878d0e76) (w 0x2b842218e210e5e 0x1e7440e8d05058e 0x22bc042877b107e 0xe5420d833d0a32)))) (q (q (q (w 0xb6c29681530b3e 0x174c3388f6d08ca 0x1c05980cf0102 0x94038801704ba) (w 0xad405e40858032 0x2d1c411838b0182 0x3fc24c87d10f9a 0x21e4268818300ca)) (q (w 0x119416d82590c06 0x23b2032c3950b3e 0x22a05ec87d1a3e 0x195c72d889109a2) (w 0x2cc0678065017a 0x1c400b825d000e 0x2040428019004a 0x35a003c071000e))) (q (q (w 0x22fa00bc4e709f2 0x362c4524007800e 0x1ac436c86090033 0x24b449f88f90c7a) (w 0x97400380010622 0x19608480d0804b 0x6d45a38f7703b9 0x14547a48b090fa2)) (q (w 0x17442f82531172 0xe54003806500a6 0x183a029c25d004a 0x362c44b816d0452) (w 0x236c3fb85150c7a 0x1c00688eb11c6 0x256a029c05304ba 0x228402e81770a2a)))))) (q (q (q (q (q (w 0x5dc023406590ba 0x23d4432851500ba 0x362c460404784ba 0x1940238b910c7a) (w 0xe5408480c5000e 0x2bc458404784ba 0x11c12988c11126 0x362a023c0c5000e)) (q (w 0x236c44b87f70c7a 0x14c062804711d6 0x960128007058a 0x14e36c86e111f9) (w 0x974457810912d5 0x6449f4065861e 0x23ac6c588968033 0x1940628019008e))) (q (q (w 0xd841ac863d02ce 0xb1400082511722 0x1c02980250592 0x25f40b6827e8033) (w 0x126c1d881b90fa2 0x96408480471612 0x23e446d8515072a 0x974000801911ea)) (q (w 0x660038053058a 0x23941e485bb15b5 0x2a843f2859d153a 0x5b402e844102e2) (w 0x11e36b8006804b 0x2f8c70840198032 0x17628a896306f6 0x744477871911e1)))) (q (q (q (w 0x14c300801900cb 0x1f7200cc051000e 0x14639383a5061e 0xd841ac83911a61) (w 0x22e2029c2c905ce 0x33c029805106e6 0x22bc003825104ba 0x215c14e4071858a)) (q (w 0x2b7438d87570eda 0x3d2402e87d10f92 0x14541ca8e530212 0x1c447a88f911b6) (w 0xb1412e86710002 0x64003860100ca 0x1762718a648033 0x11a032c1090d06))) (q (q (w 0x660038b570032 0x1c08784c31169 0x14200cc0191162 0x22bc066873100a6) (w 0xb1412e800704a2 0x59c187896a808f 0x144164836106b2 0x40f444b4051819a)) (q (w 0x2c4c3cb805111da 0xedc26a8047058a 0x340e8810f04a2 0x11ec00381230c02) (w 0x11e00c88b104ba 0x11c36f86e10159 0x97400380190006 0x216436688b88033))))) (q (q (q (q (w 0x375c3b58add0eda 0x2e3a023c01904ba 0x17c4121850d040e 0x5e444982770d96) (w 0x9740848993072a 0x22e4003867b0032 0x11c06788c31182 0x952028c0470d46)) (q (w 0x1904243869b016a 0x5e4263815b0c7a 0x9644a38933121e 0x22ca029c25d0212) (w 0x14c038c65102b6 0x11c02888b50032 0x5e4271805680a3 0x2504499839500c2))) (q (q (w 0x48c07783a480a7 0x21ec032405785b6 0x9640bc80cf0676 0x15c45c801904ba) (w 0x339a02bc01904ba 0x51c263815b016a 0x644a08933121e 0x15c12e81090002)) (q (w 0x14445a805700e2 0xbc401b4047808e 0x11e02388ae806f 0xb140238e671169) (w 0x36e40098016808f 0x1c30088e300de 0x1cc4277800308f6 0x146000825d0032)))) (q (q (q (w 0x22bc39882db0bb9 0x15e023801904ba 0x1d7c5108017031d 0x13bc0668db10212) (w 0x97402b88af0e62 0x5e16280470032 0x24b4473835d0025 0x230400081230c02)) (q (w 0x1c00b86d90dbe 0x1f2023c25d0032 0x138c02d40578212 0x13cc01b814080b7) (w 0x145409f83130632 0xfa420480de806f 0xdc05a887b090e 0xb0c018800910c6))) (q (q (w 0x360427d870d001e 0x13cc46e84c70056 0x13dc02d889709c6 0x14402b88df11c6) (w 0x5c36c86df1182 0x11c00c825d000e 0x5ac00988e28013 0x1804460800902f2)) (q (w 0x5c36f86d90032 0x1122004c25d000e 0x3543dc8707004e 0x29420484f30e86) (w 0x27ec253893b07e2 0x2e4263802b062a 0xf2c6d280b50192 0x5e40a384e3121e))))))) (q (q (q (q (q (q (w 0xb6c12c810900a6 0x247447689331282 0x4028800916de 0x1b7c36880190c02) (w 0x2612e8007002e 0x4e0038263002d 0x1bd43238011013d 0x40c008c0750552)) (q (w 0x13cc187819301fe 0x145409f84e30d86 0xb6c32b8001125a 0x7cc4c58ba8804f) (w 0x70413e81f10eae 0xaa4152825704d6 0xae28a838101fe 0xd2468281f90441))) (q (q (w 0x2b743c2896f10ae 0x126c15687d10f92 0xc4c1ca867105b6 0x1e2201bc515027e) (w 0x122c81b81f10342 0x193413581c1013e 0x3fc15482a50c8e 0xc3c01580b5006e)) (q (w 0x1454271813f09e6 0x19c416d86570c02 0x240098027072a 0x6400b80070dbe) (w 0x5c36f88b904ba 0x341db89c3000e 0x1c00b86df0246 0x1ba013c0090cae)))) (q (q (q (w 0xae000890904ca 0x215c1a48f990461 0x126c3e88add0f0a 0x32405c83b50e0e) (w 0x13cc2718671028e 0x145409f831305b6 0x40c0838010806f 0x195c300803701fe)) (q (w 0x1b7c00480270056 0xc3c00380170db2 0x640098515027e 0x4c27788b504ba) (w 0x177c1cc8a6e8023 0x119427380150a36 0x4448282651226 0x1b6400c80270056))) (q (q (w 0x2400380170dbe 0x48c077801304ba 0x1c00b86df0032 0x460068eb28013) (w 0x5c36880091185 0xe6402a4009800e 0x2ae2009c51b0bbe 0x1d5c12c827d101e)) (q (w 0xb747ab810b021a 0x145427b82db062e 0x560068009116e 0x44a00bc72d032d) (w 0x41b416e40198012 0x2445b872d002e 0x544574017801a 0x1b6443c8dff1182))))) (q (q (q (q (w 0x230c0038009002e 0x5645a8019019e 0x1b44396800910f1 0x5645a8007002a) (w 0x5e4f382db0091 0x9e46082f5000d 0xae440826510f9 0x19ac32080171185)) (q (w 0x268400880270032 0x22ba008c0150012 0x4400bc02b1bfe 0x339445a8009002a) (w 0x2400a89a1000e 0x22e47ae80068023 0x22da008c0110012 0x440068015812a))) (q (q (w 0x1e003800909b6 0xf7a004d06d00cd 0x30ac1e8400d82da 0x240c39889008023) (w 0x9e00382848033 0x10412283ed001d 0x94415e81db03c6 0x7c201bc00711aa)) (q (w 0x18c1b74041847e 0x11e00382430386 0x9b40d981c70489 0x235432b81a9051e) (w 0x32b43844049800e 0x2a2c4404051829a 0x26644468813078a 0x325452288b91122)))) (q (q (q (w 0x4445847b11aa 0x2bfc45b8027000e 0x182c54740539182 0x15600388d506fa) (w 0xfac10782250365 0x195c0d4828f04da 0x23ba02bc00711aa 0x241446e89870522)) (q (w 0x16e00380011212 0x258c4ad87e10021 0xe544748f490212 0x14540b680b70836) (w 0x1c9451b815e8023 0x10fc29987ed0fc2 0x44473893d0212 0x1a8428a814b02da))) (q (q (w 0xbf4139866c8023 0x167c1de88f5132e 0x44497892d11c6 0xac402a805700b6) (w 0x401388d51332 0x325457f88b700a6 0x237202dc0071182 0x1864848905130e)) (q (w 0x142031c055083d 0x25140b6859f087e 0x23541588a451156 0x1c1ca89990212) (w 0x291402b88ec80a3 0x16c031802700a2 0x2bfc45b88c100a6 0x230402d8c950736)))))) (q (q (q (q (q (w 0x25047878a4280a3 0x4460805b00a2 0xbf41448aca80a3 0x259447a4053800e) (w 0x16e10d856c80af 0x392031c00701d9 0x1c15b4065829e 0x196003806480df)) (q (w 0x170a038c0051505 0x71c0ed81df0bf6 0x1f657f88b680eb 0x1fc46ec861f0491) (w 0x182c2b680f70706 0xa24336863f069e 0x14434288d50cd6 0x15b2040c0070002))) (q (q (w 0xce411183831bb2 0x21600380510d0a 0xa241a9819f05dd 0x22e003866b0cda) (w 0x67c4f6823f05dd 0x216c02381fe813f 0xe402c8edf10ee 0x11ec18b88130a2a)) (q (w 0xb2415e8065001e 0x444588d504e6 0x22e401380551102 0x21da01cc0070986) (w 0x166404280f709ee 0x21f445c80391122 0x9cc013807d00a2 0xcdc04084c311aa)))) (q (q (q (w 0x11c0424039800e 0x60403f80f703fe 0x2354032800f004e 0x1c2023c007057a) (w 0xc5c0ae80610e8a 0x90c17740598212 0x1fe00381ff038a 0x24cc03f84f71155)) (q (w 0x130c13980510b32 0x19400783370102 0x29600382bd11aa 0x1c8c1248783161d) (w 0x2d407b812f0fe2 0x42402c80a5010a 0x1f400080510d0a 0x11c01c82c900aa))) (q (q (w 0x20446a82730986 0x225a01cc007066e 0x204c47484f700fe 0x21407b8200808f) (w 0x23744718047014a 0x130c007803911ce 0x2040328273057a 0x1f402888d500aa)) (q (w 0xe600383370002 0xd52023c00705e5 0x166297805d012e 0xe4013803710fd) (w 0x35544098068812f 0x9c02a887f1102 0x1f404b821904c2 0x13dc44c40278072))))) (q (q (q (q (w 0x3c139807f00d3 0xdc03282bd0102 0x1c01c805111aa 0xadc27b889a806f) (w 0x235401c805111de 0x202028c00700aa 0x2354032800f0116 0x251203fc007057a)) (q (w 0x3aa040c8fb1aaa 0x167c21f814d195a 0x1441ca80110102 0x9c08480390002) (w 0x3dc05a805500fa 0x1fc01b8273010a 0x2422028c00711aa 0x199c02880f30022))) (q (q (w 0x21407b84830c16 0x235402a807f04e6 0x1f401380390002 0x23d2008c007006e) (w 0xaf4261800f013e 0x235403f806504e6 0x22bc01c8011000e 0x328c0f840118092)) (q (w 0x80c555805a804f 0xde00388d503c6 0x7a201cc0111169 0xdc020404989c2) (w 0x59403581bf03c6 0x1c46a80b10362 0x566ee8014806f 0x2302020c357034d)))) (q (q (q (w 0x13bc01c40519332 0x122028c05100ab 0x1dfc377804989da 0x14445f405b82f2) (w 0x1c008804080a3 0x1040e583a68083 0x22dc46088d5080e 0x22dc6ee80070e62)) (q (w 0xe427780390e62 0x1c46a804080cb 0x1fe5a588b68083 0x20600883d714d9) (w 0x1fc0408a4514d9 0x1fe0328ddd0072 0x1974278805b1135 0xd0c0e5877b1316))) (q (q (w 0x14b435083170dce 0xb240bc83370c02 0x72c4604081800e 0x1fc27780070082) (w 0x29141e340858072 0xe404080850746 0x235402082990cce 0x44032807f00a2)) (q (w 0x29a41c44065800e 0x1fe00880651bba 0x10403281cb079d 0xe24003801100fe) (w 0xf1a032c0650022 0x4446a8053006e 0x2c45a64037800e 0x14c48d80370082)))))))) (q (q (q (q (q (q (q (w 0x23c4003801111aa 0x19400a80378022 0x2c40e586e6802b 0x13c444c407f800e) (w 0x14b430086a100fe 0x20402983c68103 0x180429686a100fe 0xa643338041006e)) (q (w 0x14e003801111aa 0xdc02984ef135d 0x4446a82990cce 0x13dc4524037800e) (w 0x19400a803680a7 0x1c0b2401580a2 0x146003819a806f 0x69a032c0070a55))) (q (q (w 0x1c07b407f800e 0x21600380f88103 0x6da045c0070351 0x1c0df4097800e) (w 0x29600381c8813f 0x72a056c00705f9 0x1c0f340af800e 0x2de0038a068167)) (q (w 0x20a05cc00703d5 0x1c0f64083800e 0x30600381fe817b 0x27b2062c0070409) (w 0x1c56440c9800e 0x346003820c819b 0x1a0206ac007041d 0x1c11640d7800e)))) (q (q (q (w 0x37e003824081b7 0x9ba071c00704cd 0x1c13840e5800e 0x3b6003828881d7) (w 0xbaa077c0070515 0x1c14840f3800e 0x3de003829881eb 0xaca07cc007055d)) (q (w 0x1c15840fd800e 0x3c600380f08207 0x27d2082c00705a9 0x1c0654107800e) (w 0x42e00382e08197 0xb2086c0070489 0x1c0e9402d800e 0x4ae00385f28233))) (q (q (w 0x3a2070c00701c1 0x1c05840e9800e 0x4be00382ec8163 0xa1a053c007014d) (w 0x1c1a74131800e 0x4de00388d4826b 0x512010c0070041 0x1c08b4139800e)) (q (w 0x4ee00381a4822f 0x582005c0070015 0x1c147413f800e 0x516003826c8283) (w 0x1120a3c0070605 0x1c0a14045800e 0x1b6003806c8287 0xf82003c0070519))))) (q (q (q (q (w 0x494305406b80d6 0x5445c414f81da 0x429408a80ba82a3 0x424202829f073a) (w 0x1b7c07b86668177 0x4565c481370022 0x447c415782a2 0x55e0ab88be82b7)) (q (w 0xdc20aec0b100c9 0x374a0afc77b0e36 0xb3c604872b0146 0x58650883e904be) (w 0x3f0a0b1c03502a1 0x59656886331976 0x182c07686db0249 0x1334335866d0c7e))) (q (q (w 0x3b609b80111202 0x4dc335863f029d 0x26944598003024b 0x3b40b18015116e) (w 0xe0ab860102a2 0x2ea092c4cd0249 0x23bc18b8ba30b62 0xb2400986670dc6)) (q (w 0x10448480f708ca 0x19c400081251206 0x3b400184030d0a 0x18040088555026e) (w 0xe0b1815102ae 0x2e8c18b85b102c9 0x222c43f85d30027 0x167c00940bb81a6)))) (q (q (q (w 0x4e04780c70ba6 0x31e17d81fd11e1 0x2732069c1fd1179 0x14640b4831b107e) (w 0xe5419e8d3f0422 0x1d1c05e85d30836 0x11943cb80d302b6 0x2ec0098109018e)) (q (w 0x1b6c37188c10ce2 0xb24333866b1736 0x4dc000804101ee 0x55c30080150022) (w 0xc1db816302a2 0x54472e88c28007 0x84001c8af0006 0x30485880550027))) (q (q (w 0xe432b81b30382 0x50404581370026 0x38400740158006 0xc0a2808b01c6) (w 0x1d409781ce8083 0x4c01c8015022a 0xc0a28141026e 0x94446380c880ab)) (q (w 0x4448c88f10177 0x1540018141026e 0x31e00388b0817b 0x15400181410cc2) (w 0x23cc04a88f48193 0xc0a081370176 0x22fc06480bd00aa 0x195c00340bb822a)))))) (q (q (q (q (q (w 0x50402a80bb11f6 0x35446040558006 0x22c09b81b30382 0x42cc00181410cc2) (w 0xc03680410072 0x13f444f40bb806a 0x3fc1878082817b 0x226c1ca8c270132)) (q (w 0x2f460684650f2e 0x23c05588a48107 0x544f78e5d0106 0x1d40d98041036a) (w 0x2ec01c80130cae 0x4dc016808b0022 0x4602a80030282 0x5040088657018d))) (q (q (w 0x93462840038006 0x1fa400684f50186 0x21409d8050801b 0x1bbc62a800c8023) (w 0x1dec3bf878312ce 0x206c6318776801b 0x13b464883e91422 0xd0c1a381f70ce2)) (q (w 0x4e0bc831700b6 0x56007813b00fd 0x52016c10b021a 0x2040ae4015825e) (w 0x174c5df8f908073 0x255c7bf8a410b7e 0x17c2d287fd12aa 0x18c4317866f0d3a)))) (q (q (q (w 0x101c43c404186d2 0x15600188ba80a3 0xc5c270804d0025 0x22f446088b302f2) (w 0x2bfc00088b1116a 0x14432a866b097a 0x3bc09d811a8027 0x1954036812f018a)) (q (w 0x2bfc009838880a3 0x4e45b86a100a2 0x22dc0098aff078d 0x3f2c57881608027) (w 0x1db44b78a9d100a 0xc1442c885110a6 0xda42a684e709f2 0x19c42ce8155062e))) (q (q (w 0x1a840a9805111c6 0x12f44828aff1226 0x24ac48f86550cd6 0x42c40018001125a) (w 0x230448f8aff1226 0x31a2009c01311ea 0x1a846b9827900e6 0x45a02fc4b908de)) (q (w 0x1b632a84bf01d2 0x1ce0c889c710a1 0xdc4bb8075816a 0x1a74050866f0272) (w 0x255c03fc5a50b42 0xda421f85d3062e 0x2204446887d0b42 0x20e2a680af1106))))) (q (q (q (q (w 0x3a146358be51035 0x16c563836902f2 0x24642ce804d09c2 0xc5c0bc854d1216) (w 0x23e19288b680b7 0x174c2cd854d05ed 0x26403f836a8133 0x3784288807f8d0a)) (q (w 0x174c047843f009a 0x54c342831700b6 0x54036808302f2 0x15402880af01fa) (w 0x1fdc6ee86a100fa 0x16e00988b70caa 0x16ac3aa8fc100fd 0x255c28885170b52))) (q (q (w 0x174c21f83690202 0x23a446e88df0b36 0x1534041817900b6 0x1a84028815300aa) (w 0x19543fb801500da 0x22dc6ee80af01fa 0x445e807d0026 0x1aac039803680b7)) (q (w 0xfa483380410142 0x174c21f804d09c2 0x113411d8a9e8083 0x1c443a4874d197a) (w 0x1694020831b063a 0x174c4ab85ab0b52 0xda020c54d087e 0x2847e8813900ea)))) (q (q (q (w 0x169402085310d3a 0x153421f85d312ae 0x1d1c57a88db11f6 0x23e4478887f11de) (w 0x54018806d00b6 0x407e8051015e 0x19543fb86a11bba 0x4c45b807d00aa)) (q (w 0x1f41f740138006 0x22fa009c8b90026 0x330201bc6551722 0x17a020c12d0102) (w 0xf1c6ee804d8006 0x3fec47140418082 0x3ec479e83b9191e 0x16fc4ab83b300a2))) (q (q (w 0xda427388a110a2 0x13448984fd014e 0x169c2e98671067e 0x2304482859d0a9a) (w 0xdc020892b125a 0x4c6ee80010d42 0x4c32a8acb0006 0x19040594013916e)) (q (w 0x2940ed4037951e 0x11645c78c1f01b6 0x10b442d869b04a6 0x3d5c3f08533071a) (w 0x2684008888b0302 0x1904321872d062e 0x1b6445882f50c7a 0x4c00085150fee))))))) (q (q (q (q (q (q (w 0x2ca020c0030206 0x1044468edf0052 0x4c24784031182 0x23f44c3893e8053) (w 0x229400681588083 0x261c18b808700c2 0x145436c88b10e32 0x4c08482930002)) (q (w 0x23ea006c103109a 0x104006893d130e 0x3600080130052 0x2e3c0f080db0d35) (w 0x14cc1298077085a 0x31041c6817307b2 0x220c7ab81310fc2 0xc5c31e86431342))) (q (q (w 0x3b6c3fb82f5130e 0x230417d88f11232 0x123c2018515001a 0x1cb4777400d8026) (w 0x2822014c8c10db2 0x22d401488e91dbe 0x23f401088ea8053 0x201c3188c5e809b)) (q (w 0x2e3c2e88d0f0292 0x94216886304a6 0x1842ce8395119e 0x1c6447288970a9a) (w 0x22c442686570d62 0x13408187f70db2 0x4c00085530a2a 0x3401488bf0006)))) (q (q (q (w 0x96009848f0806 0x230448c8ee111bd 0x123c201800d004a 0x41c43b400d8026) (w 0x19ac320804709ee 0x22242b1888a804b 0x14544f380250996 0x9600180010026)) (q (w 0x132c53d8641020d 0x96006802510fe 0x11a014c78f00d1 0x1362638a8f0c82) (w 0x254414a837f0f65 0x2ac442b8cf507b6 0x1f243e68add12aa 0x39142f68f490376))) (q (q (w 0x134477859d072a 0x23dc47c854d0052 0x145401281090f1e 0x3433880010026) (w 0x392451540258006 0x4d46c4813b01fe 0xa6001807b01d2 0x227202dc0951105)) (q (w 0xa4335405f812a 0x1cac051402989a6 0x126c1f482cf1812 0x3e747e585df17a2) (w 0x24542ce8f79072a 0xa404a890105f6 0x1f2c279805b00be 0x13dc428885312de))))) (q (q (q (q (w 0xc338851513ce 0x362014c013007a 0xa434280130f1e 0x802012c00d004a) (w 0x3c2014c265009a 0x2fb201eca7b0c82 0x195c50486990ac6 0x222c43e802b0116)) (q (w 0xc00085151112 0x87c7bc402b807a 0x237433182430b3a 0x11c06f80cd11ca) (w 0x190432186570d62 0x13600180810d0a 0xa9c56e830f1ac5 0x37c07f81c10936))) (q (q (w 0x241c04580ef072a 0x204350893511ca 0x169455a405f8006 0x174439f86290252) (w 0x233c7bc805d085a 0x23742a6859d042a 0x176338851511ce 0x46406585a507fd)) (q (w 0x784187803f0d3e 0x3bc0e08c15054e 0x19412182c900ba 0x48c350801101be) (w 0xc28a805f0102 0x3de4271871680c3 0x237481b859d00ba 0x184045809f11ce)))) (q (q (q (w 0x4026805f09e6 0x17628a802902f2 0x389a02fc0030455 0x1cf44298031100a) (w 0x3443aa8951021a 0x8542a684e3061e 0x22942ce83950d32 0x17c27984f71136)) (q (w 0x174100808b0cae 0x428a81790052 0xa601586710d0a 0xf6c24d8f9d1389) (w 0x214c3ce87cb09e6 0xc3c2ef89511eae 0x16741ca86991ef2 0x22c32b826511de))) (q (q (w 0xa447b88db11f2 0x400985150056 0x1b9c16240298006 0x1a14350802911d2) (w 0x341748025001a 0x9607a88c0801b 0x32014c20b1a99 0xa4722402b804a)) (q (w 0xc1ca854d0b3a 0x190c01c805f00a6 0x14543708b9104a2 0xdfa014c6850002) (w 0x2ac43d58cf507b6 0x1f243e6825712aa 0x3d242f681bb0072 0x15342ce8e45114e)))))) (q (q (q (q (q (w 0x24dc49e84f717fa 0x4241db8515091e 0x401480030ce2 0xa6031810903a2) (w 0xa426a810f1231 0x8c24780950056 0x4c00681d1076e 0x195c02682008053)) (q (w 0xc9a026c3b71722 0x1c34c80b9027e 0x23a449e808b0cae 0x428a804d126e) (w 0xac174800303a2 0x1e009800d0052 0x4244f5853d1ed1 0x1c009851502f2))) (q (q (w 0xdc483400d862e 0x132c40980031112 0xc0008889126a 0xae01b88b28053) (w 0x3784026c0791935 0xac440818110b6 0x214c4028c61071e 0x174c51389a11b0a)) (q (w 0x4c28a88130b36 0xc5c003810308f6 0xac01e888a8057 0x132c01b402b8002) (w 0xa4015887f00ae 0x1c30080131182 0x1c341f040298002 0xe3c2998105085a)))) (q (q (q (w 0x131c4268d4d0fc2 0x15342cd85d304ea 0x23dc47c80570206 0xa4084800d0082) (w 0x1c30080130a2a 0x241a014c0030002 0x239449a82651026 0x239a015c0030002)) (q (w 0x5c409888b1bfe 0x166c05440178002 0x218c0268100806f 0x8446e404184ca) (w 0x204c6c28041009b 0xdc1c785d30b36 0x15a020c5150056 0x400988db009e))) (q (q (w 0x401088e6809f 0x104263804c8043 0x11ec02780211026 0x18044608103109a) (w 0x4c0038029002e 0x11ec4d0866c802f 0x204c396888a8043 0x15a010c0210002)) (q (w 0x4c010878f0e32 0x5c34286e70002 0xa635080070c02 0xd6c5c982cf005d) (w 0x169c28a80910b36 0x14cc16481208083 0x10fc15f80650322 0x239c484808b01d6))))) (q (q (q (q (w 0x138c0a580810082 0x85c0bc84f709e6 0x1a84015866d098e 0x8400086010a2a) (w 0x1a1437380290006 0x180400986a1002e 0x1ec46304017800e 0x214c0ef88050276)) (q (w 0x289c4d0807b036a 0xc5c006805b17ce 0x6448a88f10a2a 0x1c20182fb1026) (w 0xc00b8013091e 0x8606a8026801b 0x36bc01081c1212d 0xe3c434807907ba))) (q (q (w 0x40401b8d85085a 0x3446f80450016 0x2fe447888c10a2a 0x24542cd86010002) (w 0x100c17d88130032 0x5c009848f000e 0x5c174400b8006 0x298c025400b8016)) (q (w 0x204c46080ad0dba 0x3407a893e801b 0x2c00380130002 0x10b4035802c801b) (w 0x268444082c9071e 0x2442cd83bf1aa6 0x3ec13085a71026 0xc338847b0a2a)))) (q (q (q (w 0x190c01c88a2802f 0x204c4838a8f09ee 0x660018001126a 0x11147d581f70ea5) (w 0x166c0aa8d531726 0x145445280218122 0x1a92013c5a70ce2 0x1bc0c888bd04ea)) (q (w 0x642d384f7004e 0x8c00b81090002 0x2a3c46e4017866e 0x20447380e51026) (w 0x6600080b10256 0x6444b82650295 0x430086a109ee 0x1c009800d002e))) (q (q (w 0x94005400d8016 0x1a1401181e4802f 0x8e00181268033 0x145404a8021122d) (w 0x8601185a70ce2 0x6c46f808d1139 0x8427b881309de 0x3400b80190002)) (q (w 0x4c003800b066e 0x1c27782fa800f 0xc8a003c00d002e 0x292c38d81b9059a) (w 0x1674002814d00e2 0x22e2005c109072a 0x22dc6d98007800e 0x15f44f0400d917e))))))))) (q (q (q (q (q (q (w 0x259c4c58005053e 0x1d44109823c800b 0x321c52687550682 0x1dec41f87f51f96) (w 0x1542a68155000a 0x146c33883170212 0x4e0068f870a32 0x5e2bb85750809)) (q (w 0x2164762876d023d 0x13e400b8fd7061a 0x1534002883f1f96 0x15433883170212) (w 0x4c0068f8708ca 0x22cc004887c800b 0x3402a888b1106 0x130c5c48c850002))) (q (q (w 0x1c36f82c50cda 0x237c03388dc8013 0x22f2009c2c50ee6 0x22f2002c8b5000a) (w 0xec00bc8b500ce 0x1545898013000a 0x19b42618b890002 0xae400486df058a)) (q (w 0x1645f8007001a 0x260038035116d 0xdc2006c0030279 0x3254003401387a6) (w 0x1ee400e86ec8033 0x111c6298c170ac2 0x8e41fa876d12aa 0x3cfc088885910a2)))) (q (q (q (w 0x1c29683171fae 0x174c1ad85a70ce2 0xe7465287ef0a9a 0x6e0048005179e) (w 0x2dc03d845b1ba1 0x269400d887d0cda 0x32943f7838f1166 0x11ec0048005179e)) (q (w 0x14b400c88c100aa 0x14067859b000e 0x1904335401d80aa 0x8600384c3008e) (w 0x229461b816b1551 0x6e2cd801a8047 0x2418b81090046 0x8e00288c10b4e))) (q (q (w 0x263c5e780931a25 0x8c61a88e71002 0x230400e80010042 0x15400480050032) (w 0x7604480088033 0x39c45980ff002d 0x2400384d1028e 0x6c44540218002)) (q (w 0x7400280550042 0x8443e40258002 0xc00c802511ca 0x6e00d80048043) (w 0x96000801d117a 0xc6418982371891 0x2f3c689898f1002 0x3401288e7186a))))) (q (q (q (q (w 0x7434280010042 0x1a00ec019000a 0x86004848f039a 0x16843e58f371ad5) (w 0x41bc0188a5b10a6 0x3e400a802f0bb6 0x1416482cf149a 0x146c00d83170ce2)) (q (w 0x560048f870a32 0x1edc05f825f005d 0x13e428d8519002a 0x6c48b8bfb1f0e) (w 0x24247810900aa 0x744578001000a 0x225a00ac0190042 0x3401188df0f2e))) (q (q (w 0x40108685002a 0x3600c8009003a 0xa5452784910f5d 0x244400883f108a) (w 0x19c40048c651a26 0x1534002859b0ba6 0x36a400688b0802b 0x2f7a00cc0070986)) (q (w 0x13f407981f703f6 0x11942e98155061a 0x169c2cd854d002a 0x2447b88f102b6) (w 0x5600180050ce2 0x42402a80171165 0x44c00a8b190012 0x22bc0008021000e)))) (q (q (q (w 0x2e2004c00d0032 0x214416489551a3a 0xa9c1878f3d1a26 0x166c6528c1d036a) (w 0x2432b808b0ba6 0x22f401080050b4e 0x22c2002c00100aa 0x1400480070136)) (q (w 0x22c48008e90801b 0x140048007116a 0x1482002c021001a 0x1421f817909da) (w 0x1fb43928048800f 0x7a003c179000e 0x1e0038d2f0f4a 0x35c4dc40098a9a))) (q (q (w 0x3402006c10d001e 0x3e32d808b065e 0x3200ac0051185 0xa8c05c400d8cb6) (w 0xa9c01f832d027e 0x37c00681c70556 0x3c32d808b0022 0xfcc04a88b8801b)) (q (w 0x4401e88b48023 0x4643c80151a3e 0x12a00bc02f00b1 0x31ba00cc0150ca2) (w 0x1e7417c813306ce 0x2a4c34184e50e36 0x229c45b8bfd0212 0x40c4a6892f0302)))))) (q (q (q (q (q (w 0x2db42ce8c950cf6 0x24dc474893d1286 0xc32881230002 0x2c4c11a88bc8037) (w 0x12e445b81790002 0x2a3c00d88c1137a 0x4400a85990ca2 0xc540af401d8032)) (q (w 0xe54525800b1526 0x24ac0c088a10212 0x1b2448f88e3125a 0x12e426181030cf6) (w 0xafc00e89311182 0x454780190036 0x166432880110246 0x26d2005c003002a))) (q (q (w 0x2c45a401b815e 0x6600c88b48017 0x7641178cc71175 0x193c3f380971046) (w 0x10c28686b50a66 0x43404289811b6a 0x11bc4a684b91982 0xafc0bc86510aa6)) (q (w 0x2c45f843f0002 0x6400880150b32 0x5a00ec8b70006 0x6e42d381790796) (w 0xe5401984f3029a 0x138c3418001057e 0x5e400580190212 0x15445e80030022)))) (q (q (q (w 0x542cc88bf0002 0x22e2005c8af003a 0x22d400a800b16e6 0x2c19284028017) (w 0x1fdc0038944802f 0x20f44a3854d0b3a 0x447689411276 0x377432a87310022)) (q (w 0x1400b800b0806 0x660c580078006 0x24fc49c86c50011 0x2600182bf0e62) (w 0x1c94449882d0025 0x84429987ed0f0a 0x26d41cf80d50a1a 0x6421f80090036))) (q (q (w 0x440bc81230002 0x5c00584031bba 0x6c44b4009800e 0x1c00488eb09e2) (w 0x62c00a40078016 0x1c277800a8013 0x1c06e8014800f 0x2e407c8142800f)) (q (w 0x2e003800f0182 0x540d5800d078e 0x1c0008553066e 0x3445a400f8006) (w 0x42a98337002a 0x1a006c003000e 0xb04003401194e2 0x3404e84028027))))) (q (q (q (w 0x1f6428f8128802b 0x1443a1873b1252 0x16fc27384f90f1a 0x305c05388ab0fea) (w 0x251400a84fd0b4e 0x243c41e859d0026 0x250449d89330022 0x3c00382930002)) (q (w 0x460018005001a 0x3c0088e4b1171 0x401408e40139166 0x29c2df88a5113e) (w 0x1542d3836909fa 0x2415f90b11cae 0x6ac00588c10026 0x1c007800d0022))) (w 0x22c400280030002 0x46aa88c28003 0xa 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h20 h28 h44 h46 h58 h59 h64 h79 h92 h116 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u124 := (R (R (R Z3978 u15 15) u60 60) u79 79)
  have good : Claims4 f s2720998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3784,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1103 85),(R u101 Z1934 101),Z2859⟩,⟨⟨Z287,Z3928,Z287,Z287⟩,(R Z1313 u58 58),Z2152,(R u121 Z3144 121)⟩,⟨⟨Z515,Z4103,Z515,Z515⟩,Z1542,(R u46 Z2350 46),Z3335⟩,⟨Z815,Z1754,(R Z2616 u59 59),Z3617⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1157 85),(R u101 Z1987 101),Z2901⟩,⟨⟨(R u1 Z408 1),Z3952,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1367 u59 59),Z2201,Z3211⟩,⟨⟨(R Z560 u79 79),Z4125,(R Z560 u79 79),(R Z560 u79 79)⟩,(R Z1579 u15 15),(R Z2408 u15 15),Z3436⟩,⟨(R u84 Z921 84),(R Z1788 u33 33),Z2659,Z3654⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u84 Z1214 84),Z2029,(R u121 Z2937 121)⟩,⟨⟨Z469,(R (R Z3979 u15 15) u79 79),Z469,Z469⟩,(R u85 Z1487 85),Z2260,Z3260⟩,⟨⟨(R Z612 u92 92),Z4153,(R Z612 u92 92),(R Z612 u92 92)⟩,(R (R Z1628 u28 28) u64 64),(R Z2482 u110 110),Z3517⟩,⟨(R u84 Z967 84),Z1825,Z2793,Z3712⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3901,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u57 Z1251 57),Z2057,(R u121 Z3041 121)⟩,⟨⟨Z491,Z4055,Z491,Z491⟩,Z1516,(R u46 Z2330 46),(R u124 Z3308 124)⟩,⟨(R Z719 u110 110),(R Z1658 u92 92),(R Z2563 u58 58),Z3570⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R Z1869 u116 116),Z2824,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3791,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),Z1958,Z2866⟩,⟨⟨Z372,Z3932,Z372,Z372⟩,(R (R Z1336 u92 92) u122 122),(R Z2167 u122 122),(R u46 Z3168 46)⟩,⟨⟨Z522,Z4107,Z522,Z522⟩,Z1546,(R u46 Z2354 46),Z3351⟩,⟨Z819,(R Z1760 u97 97),Z2632,Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),(R u101 Z1998 101),(R Z2908 u116 116)⟩,⟨⟨(R u65 Z437 65),Z3959,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1390 u92 92),Z2214,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z570,Z4132,Z570,Z570⟩,Z1586,(R Z2432 u79 79),Z3443⟩,⟨(R u84 Z925 84),Z1799,Z2765,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u84 Z1220 84),Z2034,(R u121 Z2942 121)⟩,⟨⟨Z473,Z4038,Z473,Z473⟩,Z1500,Z2264,(R u124 Z3291 124)⟩,⟨(R Z617 u92 92),(R (R Z1632 u28 28) u64 64),(R Z2487 u110 110),Z3524⟩,⟨(R u84 Z971 84),(R Z1840 u44 44),Z2799,Z3718⟩⟩,⟨⟨⟨Z176,Z3907,Z176,Z176⟩,(R u121 Z1271 121),(R u57 Z2074 57),(R u124 (R (R Z3101 u92 92) u122 122) 124)⟩,⟨⟨Z497,Z4061,Z497,Z497⟩,Z1520,(R u46 Z2336 46),Z3317⟩,⟨Z788,Z1726,Z2586,Z3577⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2832 u53 53),Z3762⟩⟩⟩,⟨⟨⟨⟨Z35,Z3816,Z35,Z35⟩,Z1129,(R u37 Z1969 37),(R Z2880 u64 64)⟩,⟨⟨Z396,Z3939,Z396,Z396⟩,(R (R Z1340 u92 92) u122 122),Z2181,Z3188⟩,⟨⟨(R Z534 u15 15),Z4114,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1554,Z2385,Z3401⟩,⟨Z883,Z1770,(R Z2641 u116 116),Z3641⟩⟩,⟨⟨⟨Z88,Z3839,Z88,Z88⟩,Z1190,Z2017,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z447 65),(R (R Z3966 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1449 21),Z2220,(R Z3237 u59 59)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4139,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R Z1602 u79 79),(R u46 Z2439 46),Z3488⟩,⟨Z929,(R Z1813 u97 97),Z2770,Z3668⟩⟩,⟨⟨⟨Z139,Z3882,Z139,Z139⟩,(R u84 Z1226 84),Z2048,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z478,Z4042,Z478,Z478⟩,Z1506,(R u124 Z2268 124),(R u124 Z3295 124)⟩,⟨(R (R Z665 u69 69) u79 79),Z1646,(R u121 Z2516 121),Z3550⟩,⟨(R Z988 u81 81),Z1845,Z2806,Z3724⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3911,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1282 u81 81),(R u121 Z2096 121),(R u57 Z3106 57)⟩,⟨⟨Z501,Z4068,Z501,Z501⟩,Z1529,(R u46 Z2342 46),Z3322⟩,⟨Z792,Z1732,(R (R Z2593 u116 116) u122 122),Z3598⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2841,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1140 21),(R u37 Z1974 37),(R Z2885 u64 64)⟩,⟨⟨Z402,Z3946,Z402,Z402⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2194 u44 44) u59 59),(R Z3206 u122 122)⟩,⟨⟨Z548,Z4120,Z548,Z548⟩,Z1562,Z2394,Z3427⟩,⟨Z903,Z1782,(R Z2645 u116 116),Z3649⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1202,Z2023,(R u57 Z2928 57)⟩,⟨⟨Z462,(R (R Z3972 u15 15) u79 79),Z462,Z462⟩,(R u85 Z1478 85),(R u124 Z2252 124),Z3246⟩,⟨⟨Z598,Z4146,Z598,Z598⟩,Z1608,Z2469,Z3500⟩,⟨Z954,Z1819,(R Z2778 u53 53),Z3690⟩⟩,⟨⟨⟨Z152,Z3886,Z152,Z152⟩,(R u57 Z1239 57),Z2053,(R u121 Z3036 121)⟩,⟨⟨Z484,Z4049,Z484,Z484⟩,Z1512,(R u46 (R u37 Z2281 37) 46),(R u124 Z3301 124)⟩,⟨(R u46 Z690 46),(R Z1654 u92 92),Z2551,Z3564⟩,⟨(R (R u84 Z1036 84) u92 92),Z1862,Z2814,Z3752⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z3919 u15 15) u79 79),(R u84 Z186 84),(R u84 Z186 84)⟩,Z1305,(R Z2112 u97 97),(R u57 Z3118 57)⟩,⟨⟨Z505,Z4072,Z505,Z505⟩,Z1537,(R u46 Z2346 46),Z3327⟩,⟨Z796,Z1749,Z2604,Z3613⟩,⟨(R u21 Z1080 21),(R u46 (R u37 Z1910 37) 46),Z2851,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1104 85),(R u101 Z1937 101),Z2862⟩,⟨⟨(R Z296 u69 69),Z3929,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1314 u28 28) u58 58),Z2158,(R u121 Z3150 121)⟩,⟨⟨Z516,Z4104,Z516,Z516⟩,Z1543,(R u46 Z2351 46),Z3337⟩,⟨Z816,Z1755,(R Z2618 u59 59),Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1159 85),(R u101 Z1995 101),Z2905⟩,⟨⟨(R u1 Z417 1),Z3953,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1384,Z2203,Z3225⟩,⟨⟨Z565,Z4126,Z565,Z565⟩,Z1580,Z2409,Z3437⟩,⟨(R u84 Z922 84),(R Z1791 u33 33),(R (R Z2671 u20 20) u60 60),Z3656⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u84 Z1215 84),Z2030,(R u121 Z2938 121)⟩,⟨⟨Z470,(R (R Z3980 u15 15) u79 79),Z470,Z470⟩,(R u85 Z1488 85),(R u124 Z2261 124),Z3261⟩,⟨⟨(R Z614 u92 92),Z4163,(R Z614 u92 92),(R Z614 u92 92)⟩,(R (R Z1629 u28 28) u64 64),(R Z2483 u110 110),Z3519⟩,⟨(R u84 Z968 84),Z1828,Z2794,Z3713⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3902,(R u84 Z173 84),(R u84 Z173 84)⟩,(R Z1256 u17 17),Z2064,(R u124 Z3084 124)⟩,⟨⟨Z492,Z4056,Z492,Z492⟩,Z1517,(R u46 Z2332 46),(R u124 Z3309 124)⟩,⟨(R Z720 u110 110),Z1712,(R Z2565 u58 58),Z3572⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R Z1870 u116 116),Z2826,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),(R u37 Z1959 37),Z2869⟩,⟨⟨Z386,Z3933,Z386,Z386⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2168 u110 110) u122 122),(R u46 Z3178 46)⟩,⟨⟨Z528,Z4110,Z528,Z528⟩,Z1547,(R u46 Z2355 46),Z3352⟩,⟨Z822,(R Z1761 u97 97),Z2633,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1170 85),(R u101 Z2000 101),(R Z2910 u116 116)⟩,⟨⟨(R u65 Z440 65),Z3960,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1391 u92 92),Z2217,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z576,Z4133,Z576,Z576⟩,Z1588,(R Z2434 u79 79),Z3449⟩,⟨Z926,Z1801,Z2766,Z3663⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u84 Z1221 84),Z2042,(R u121 Z2943 121)⟩,⟨⟨Z474,Z4039,Z474,Z474⟩,Z1501,(R u124 Z2265 124),Z3292⟩,⟨(R (R Z640 u5 5) u15 15),Z1635,Z2488,Z3525⟩,⟨(R u84 Z972 84),(R Z1842 u44 44),(R Z2802 u117 117),Z3719⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3908,(R u84 Z177 84),(R u84 Z177 84)⟩,(R u121 Z1274 121),(R u57 Z2076 57),(R u124 (R (R (R Z3102 u92 92) u116 116) u122 122) 124)⟩,⟨⟨Z498,Z4063,Z498,Z498⟩,Z1521,(R u46 Z2339 46),Z3318⟩,⟨Z789,Z1727,(R (R Z2588 u116 116) u122 122),Z3578⟩,⟨(R u85 Z1060 85),(R u101 Z1889 101),Z2837,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1130 21),(R u37 Z1970 37),(R Z2881 u64 64)⟩,⟨⟨Z399,(R (R Z3940 u15 15) u79 79),Z399,Z399⟩,Z1341,Z2188,Z3193⟩,⟨⟨Z541,Z4115,Z541,Z541⟩,Z1557,Z2387,Z3403⟩,⟨Z900,Z1771,(R Z2642 u116 116),Z3644⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3840,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1191,Z2019,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z449 65),(R (R Z3969 u15 15) u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1452 21),Z2221,Z3239⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4140,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R Z1603 u79 79),(R (R Z2460 u44 44) u64 64),Z3491⟩,⟨(R Z934 u81 81),(R Z1814 u97 97),Z2771,Z3670⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,(R u84 Z1227 84),Z2049,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z479,Z4043,Z479,Z479⟩,Z1507,(R u124 Z2269 124),(R u124 Z3296 124)⟩,⟨Z671,Z1647,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3551⟩,⟨(R u84 Z1016 84),Z1848,Z2811,Z3742⟩⟩,⟨⟨⟨Z182,Z3914,Z182,Z182⟩,Z1288,(R u121 Z2100 121),(R u57 Z3111 57)⟩,⟨⟨Z502,Z4069,Z502,Z502⟩,Z1532,(R u46 Z2343 46),Z3323⟩,⟨Z793,(R Z1734 u33 33),Z2594,Z3602⟩,⟨Z1076,(R u37 Z1906 37),Z2842,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1142 21),Z1983,Z2887⟩,⟨⟨Z403,Z3949,Z403,Z403⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2195 u44 44) u59 59),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z554,Z4122,Z554,Z554⟩,Z1566,Z2399,Z3432⟩,⟨(R (R Z904 u17 17) u20 20),Z1783,Z2648,Z3651⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1203 u20 20),Z2024,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z463,(R (R Z3973 u15 15) u79 79),Z463,Z463⟩,(R u85 Z1481 85),(R u124 Z2255 124),Z3252⟩,⟨⟨Z600,Z4147,Z600,Z600⟩,Z1609,Z2471,Z3501⟩,⟨Z956,Z1821,Z2790,Z3707⟩⟩,⟨⟨⟨Z156,Z3895,Z156,Z156⟩,(R u57 Z1242 57),Z2054,(R u121 Z3038 121)⟩,⟨⟨Z486,Z4050,Z486,Z486⟩,Z1513,(R u37 Z2290 37),(R u124 Z3302 124)⟩,⟨Z698,(R Z1655 u92 92),Z2557,Z3566⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R Z1865 u116 116),Z2815,Z3753⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3923,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z1310 u28 28) u58 58),Z2117,(R u121 Z3132 121)⟩,⟨⟨Z506,Z4075,Z506,Z506⟩,Z1538,(R u46 Z2347 46),Z3328⟩,⟨Z797,Z1750,Z2607,Z3614⟩,⟨(R u21 Z1081 21),(R u37 Z1911 37),(R Z2855 u117 117),Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3787,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1106 85),(R u101 Z1938 101),Z2863⟩,⟨⟨(R Z298 u69 69),Z3930,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1322,(R (R Z2164 u110 110) u122 122),Z3158⟩,⟨⟨Z520,Z4105,Z520,Z520⟩,Z1544,(R u46 Z2352 46),Z3339⟩,⟨Z817,Z1757,(R Z2619 u59 59),Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1166 85),(R u101 Z1996 101),(R Z2906 u116 116)⟩,⟨⟨Z429,Z3954,Z429,Z429⟩,(R Z1388 u92 92),Z2204,Z3227⟩,⟨⟨Z566,Z4129,Z566,Z566⟩,Z1583,Z2411,Z3439⟩,⟨(R u84 Z923 84),Z1797,Z2753,Z3658⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1216,Z2031,(R u121 Z2939 121)⟩,⟨⟨Z471,Z4034,Z471,Z471⟩,(R u85 Z1490 85),Z2262,Z3262⟩,⟨⟨(R Z615 u92 92),Z4164,(R Z615 u92 92),(R Z615 u92 92)⟩,(R Z1630 u64 64),(R Z2484 u110 110),Z3521⟩,⟨(R u84 Z969 84),Z1831,Z2796,Z3715⟩⟩,⟨⟨⟨Z174,Z3903,Z174,Z174⟩,(R u121 Z1265 121),(R u57 Z2067 57),(R u124 (R (R Z3099 u116 116) u122 122) 124)⟩,⟨⟨Z495,Z4057,Z495,Z495⟩,Z1518,(R u46 Z2333 46),Z3310⟩,⟨(R Z721 u110 110),Z1723,(R Z2566 u58 58),Z3574⟩,⟨(R u21 Z1044 21),(R u37 Z1873 37),(R Z2829 u53 53),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),(R u37 Z1960 37),Z2875⟩,⟨⟨Z391,Z3936,Z391,Z391⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2169 u110 110) u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z532,Z4112,Z532,Z532⟩,Z1550,Z2382,Z3353⟩,⟨Z823,(R Z1763 u97 97),Z2636,Z3637⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1180,Z2011,(R Z2911 u116 116)⟩,⟨⟨(R u65 Z441 65),(R (R Z3964 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1392 u92 92),Z2218,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z587 u44 44),Z4134,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1592,Z2435,Z3471⟩,⟨Z927,Z1808,Z2767,Z3665⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1222,Z2043,(R u121 Z2944 121)⟩,⟨⟨Z475,Z4040,Z475,Z475⟩,Z1503,(R u124 Z2266 124),Z3293⟩,⟨(R (R Z642 u5 5) u15 15),Z1641,(R u57 Z2490 57),Z3545⟩,⟨Z980,(R Z1843 u44 44),(R Z2803 u117 117),Z3721⟩⟩,⟨⟨⟨Z178,Z3909,Z178,Z178⟩,(R u121 Z1277 121),(R u57 Z2080 57),(R u124 (R (R (R Z3104 u92 92) u116 116) u122 122) 124)⟩,⟨⟨Z499,Z4064,Z499,Z499⟩,Z1524,(R u46 Z2340 46),Z3319⟩,⟨Z790,Z1728,(R (R Z2589 u116 116) u122 122),Z3579⟩,⟨(R u85 Z1062 85),(R u101 Z1891 101),Z2838,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1131 21),(R u37 Z1971 37),(R Z2883 u64 64)⟩,⟨⟨Z400,Z3944,Z400,Z400⟩,Z1352,(R (R Z2191 u44 44) u59 59),Z3199⟩,⟨⟨Z546,Z4116,Z546,Z546⟩,Z1558,Z2388,Z3412⟩,⟨Z901,Z1773,(R Z2643 u116 116),Z3645⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3841,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1196,Z2020,(R u57 Z2926 57)⟩,⟨⟨Z459,(R (R Z3970 u15 15) u79 79),Z459,Z459⟩,Z1470,Z2222,Z3240⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4141,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1604 u79 79),Z2467,Z3495⟩,⟨Z936,(R Z1817 u97 97),(R Z2776 u53 53),Z3680⟩⟩,⟨⟨⟨Z146,Z3884,Z146,Z146⟩,Z1232,Z2050,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z480,Z4046,Z480,Z480⟩,Z1510,Z2271,(R u124 Z3297 124)⟩,⟨(R u46 Z684 46),Z1652,Z2541,Z3560⟩,⟨(R u84 Z1018 84),Z1853,Z2812,Z3743⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3917,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1293,(R u121 Z2102 121),(R u57 Z3112 57)⟩,⟨⟨Z503,Z4070,Z503,Z503⟩,Z1533,(R u46 Z2344 46),Z3325⟩,⟨Z794,(R Z1735 u33 33),Z2600,Z3608⟩,⟨(R u21 Z1077 21),(R u46 (R u37 Z1907 37) 46),Z2849,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3826,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1144 21),(R u101 Z1985 101),Z2894⟩,⟨⟨Z404,Z3950,Z404,Z404⟩,(R (R Z1365 u28 28) u59 59),(R Z2196 u59 59),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z558,Z4123,Z558,Z558⟩,Z1571,(R Z2404 u15 15),Z3433⟩,⟨(R (R Z906 u17 17) u20 20),Z1785,Z2650,Z3652⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1205 u20 20),Z2025,(R u121 Z2935 121)⟩,⟨⟨Z465,(R (R Z3974 u15 15) u79 79),Z465,Z465⟩,(R u85 Z1482 85),(R u124 Z2257 124),Z3258⟩,⟨⟨Z604,Z4150,Z604,Z604⟩,Z1614,Z2480,Z3505⟩,⟨(R (R Z957 u17 17) u20 20),Z1822,Z2791,Z3708⟩⟩,⟨⟨⟨Z159,Z3896,Z159,Z159⟩,(R u57 Z1245 57),Z2055,(R u121 Z3039 121)⟩,⟨⟨Z488,Z4053,Z488,Z488⟩,Z1514,(R u101 Z2316 101),(R u124 Z3303 124)⟩,⟨Z700,Z1656,Z2560,Z3568⟩,⟨(R (R u84 Z1038 84) u116 116),(R Z1867 u116 116),Z2816,Z3756⟩⟩,⟨⟨⟨Z189,Z3924,Z189,Z189⟩,(R (R Z1311 u28 28) u58 58),(R u46 Z2135 46),(R u121 Z3137 121)⟩,⟨⟨Z507,Z4077,Z507,Z507⟩,Z1539,(R u46 Z2348 46),Z3331⟩,⟨(R Z799 u15 15),Z1752,Z2613,Z3615⟩,⟨(R u21 Z1083 21),(R u46 (R u37 Z1913 37) 46),(R Z2856 u117 117),Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3789,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1107 85),(R u101 Z1941 101),Z2865⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3931,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1331,(R (R Z2166 u110 110) u122 122),(R u46 Z3166 46)⟩,⟨⟨Z521,Z4106,Z521,Z521⟩,Z1545,(R u46 Z2353 46),Z3341⟩,⟨Z818,Z1758,(R Z2620 u59 59),Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3831,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1167 85),(R u101 Z1997 101),(R Z2907 u116 116)⟩,⟨⟨(R u65 Z434 65),Z3957,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1389 u92 92),Z2205,Z3231⟩,⟨⟨Z567,Z4131,Z567,Z567⟩,Z1584,Z2420,Z3441⟩,⟨(R u84 Z924 84),Z1798,Z2764,Z3660⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u84 Z1219 84),Z2033,(R u121 Z2941 121)⟩,⟨⟨Z472,Z4035,Z472,Z472⟩,(R u85 Z1493 85),(R u124 Z2263 124),Z3263⟩,⟨⟨(R Z616 u92 92),Z4167,(R Z616 u92 92),(R Z616 u92 92)⟩,(R (R Z1631 u28 28) u64 64),Z2486,Z3522⟩,⟨(R u84 Z970 84),(R Z1839 u44 44),Z2797,Z3716⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3906,(R u84 Z175 84),(R u84 Z175 84)⟩,(R u121 Z1268 121),(R u57 Z2070 57),(R u124 (R (R (R Z3100 u92 92) u116 116) u122 122) 124)⟩,⟨⟨Z496,Z4058,Z496,Z496⟩,Z1519,(R u46 Z2335 46),Z3314⟩,⟨Z777,Z1724,(R Z2567 u58 58),Z3575⟩,⟨(R u21 Z1050 21),(R u37 Z1875 37),(R Z2830 u53 53),Z3761⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3810,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1128,(R u37 Z1961 37),Z2878⟩,⟨⟨Z395,Z3938,Z395,Z395⟩,(R Z1339 u122 122),Z2170,Z3186⟩,⟨⟨(R Z533 u15 15),Z4113,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1553,Z2383,Z3359⟩,⟨(R Z826 u79 79),Z1765,Z2639,Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,Z2016,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z443 65),(R (R Z3965 u15 15) u79 79),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1393,Z2219,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4137,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1597,(R u46 Z2437 46),Z3475⟩,⟨Z928,Z1811,Z2768,Z3666⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u84 Z1225 84),Z2044,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z477,Z4041,Z477,Z477⟩,Z1504,Z2267,Z3294⟩,⟨Z650,Z1642,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3546⟩,⟨Z982,(R Z1844 u44 44),(R Z2804 u117 117),Z3722⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3910,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u121 Z1280 121),(R u121 Z2093 121),Z3105⟩,⟨⟨Z500,Z4067,Z500,Z500⟩,Z1527,(R u46 Z2341 46),Z3321⟩,⟨Z791,Z1729,(R (R Z2591 u116 116) u122 122),Z3591⟩,⟨(R u85 Z1066 85),(R u101 Z1895 101),Z2839,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1133 21),(R u37 Z1972 37),(R Z2884 u64 64)⟩,⟨⟨Z401,Z3945,Z401,Z401⟩,Z1358,(R (R Z2193 u44 44) u59 59),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z547,Z4117,Z547,Z547⟩,Z1560,Z2390,Z3417⟩,⟨Z902,Z1774,(R Z2644 u116 116),Z3647⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1197,Z2022,(R u57 Z2927 57)⟩,⟨⟨Z460,(R (R Z3971 u15 15) u79 79),Z460,Z460⟩,(R u85 Z1475 85),Z2251,Z3242⟩,⟨⟨Z595,Z4144,Z595,Z595⟩,Z1606,Z2468,Z3496⟩,⟨Z953,Z1818,(R Z2777 u53 53),Z3689⟩⟩,⟨⟨⟨Z150,Z3885,Z150,Z150⟩,Z1235,Z2052,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z481,Z4048,Z481,Z481⟩,Z1511,(R u46 (R u37 Z2278 37) 46),Z3300⟩,⟨(R u46 Z687 46),(R Z1653 u92 92),Z2548,Z3563⟩,⟨(R u84 Z1027 84),Z1859,Z2813,Z3746⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3918,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1296,(R u121 Z2106 121),(R u57 Z3117 57)⟩,⟨⟨Z504,Z4071,Z504,Z504⟩,Z1536,(R u46 Z2345 46),Z3326⟩,⟨Z795,(R Z1737 u33 33),Z2601,Z3610⟩,⟨(R u21 Z1078 21),(R u37 Z1908 37),Z2850,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3827,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1156 85),(R u101 Z1986 101),Z2900⟩,⟨⟨Z406,Z3951,Z406,Z406⟩,(R (R Z1366 u28 28) u59 59),Z2198,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R Z559 u79 79),Z4124,(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1577 u15 15),(R Z2406 u15 15),Z3434⟩,⟨(R u84 Z920 84),(R Z1787 u33 33),Z2653,Z3653⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u84 Z1213 84),Z2028,(R u121 Z2936 121)⟩,⟨⟨Z466,(R (R Z3977 u15 15) u79 79),Z466,Z466⟩,(R u85 Z1484 85),(R u124 Z2259 124),Z3259⟩,⟨⟨Z606,Z4152,Z606,Z606⟩,Z1620,Z2481,Z3506⟩,⟨(R (R Z959 u17 17) u20 20),Z1824,Z2792,Z3710⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z3897 u15 15) u79 79),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u57 Z1248 57),Z2056,(R u121 Z3040 121)⟩,⟨⟨Z489,Z4054,Z489,Z489⟩,Z1515,(R Z2325 u110 110),(R u124 Z3307 124)⟩,⟨Z718,(R Z1657 u92 92),(R Z2562 u58 58),Z3569⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R Z1868 u116 116),Z2823,Z3757⟩⟩,⟨⟨⟨Z284,Z3925,Z284,Z284⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2141 u44 44) u58 58),(R u121 Z3138 121)⟩,⟨⟨Z512,Z4078,Z512,Z512⟩,Z1540,(R u46 Z2349 46),Z3333⟩,⟨Z814,Z1753,(R Z2615 u59 59),Z3616⟩,⟨(R u21 Z1085 21),(R u101 Z1932 101),(R Z2858 u117 117),Z3783⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
