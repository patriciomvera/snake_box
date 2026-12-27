import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s1885730 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315497029) (lf 3326231) (lf 57349)) (node (lf 118209782161559) (lf 15101305051) (lf 3318163) (lf 118209782161559)) (node (lf 4094042157) (lf 15638257893) (lf 139652339056726) (lf 4094042157)) (node (lf 8254890043) (lf 8389615707) (lf 8254890043) (lf 8254890043))) (node (node (lf 22541666164743) (lf 53331750412305) (lf 3211569) (lf 22541666164743)) (node (lf 3394471143134332141580) (lf 69825364418639) (lf 1179664) (lf 3394471143134332141580)) (node (lf 1369121227842879504) (lf 16980484301) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16980091061) (lf 1153060609606910140) (lf 16980091061) (lf 16980091061))) (node (node (lf 44533509398541) (lf 14765670596) (lf 3244351) (lf 44533509398541)) (node (lf 55528894308389) (lf 1153045214564941984) (lf 126454307012636) (lf 55528894308389)) (node (lf 32988905898004) (lf 1153052362330144944) (lf 32988905898004) (lf 32988905898004)) (node (lf 12685090977) (lf 17249067257) (lf 12685090977) (lf 12685090977))) (node (node (lf 10182728842672787832836) (lf 6376104027) (lf 3260747) (lf 10182728842672787832836)) (node (lf 26940786663461) (lf 1892455) (lf 125355600674856) (lf 26940786663461)) (node (lf 1107989974287310998) (lf 17114800375) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 15503843527) (lf 3293443) (lf 15503843527) (lf 15503843527)))) (node (node (node (lf 4630585349) (lf 5436465223) (lf 3309861) (lf 4630585349)) (node (lf 13745439023113) (lf 16980386013) (lf 3260781) (lf 13745439023113)) (node (lf 7315365933) (lf 1908965) (lf 138553901154406) (lf 7315365933)) (node (lf 1548349) (lf 17114833147) (lf 1548349) (lf 1548349))) (node (node (lf 9740061023700435124228) (lf 15101206735) (lf 3326257) (lf 9740061023700435124228)) (node (lf 18143888220177) (lf 17114603743) (lf 1245208) (lf 18143888220177)) (node (lf 3691421747) (lf 1648386740300070990) (lf 3691421747) (lf 3691421747)) (node (lf 69823216705591) (lf 69826438225983) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 1543675923) (lf 14765555860) (lf 3178821) (lf 1543675923)) (node (lf 10773132750418941878276) (lf 1876069) (lf 1474612) (lf 10773132750418941878276)) (node (lf 12617949332) (lf 1153051262549885104) (lf 12617949332) (lf 12617949332)) (node (lf 1153025970560958624) (lf 17249050849) (lf 1153025970560958624) (lf 1153025970560958624))) (node (node (lf 12147990677) (lf 6376087635) (lf 3211601) (lf 12147990677)) (node (lf 468400752277372964) (lf 495453140528414758) (lf 126455917625396) (lf 468400752277372964)) (node (lf 12416639145) (lf 17114783975) (lf 12416639145) (lf 12416639145)) (node (lf 14027366537) (lf 3211529) (lf 14027366537) (lf 14027366537)))) (node (node (node (lf 1543577607) (lf 7449731143) (lf 3309863) (lf 1543577607)) (node (lf 396334361072549896) (lf 16980353181) (lf 3244399) (lf 396334361072549896)) (node (lf 7449485359) (lf 1908905) (lf 7449485359) (lf 7449485359)) (node (lf 33538661785629) (lf 68727732019293) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 9887797121271134814221) (lf 1712273) (lf 3277107) (lf 9887797121271134814221)) (node (lf 1297054836503805968) (lf 1843297) (lf 123155503644696) (lf 1297054836503805968)) (node (lf 3691405331) (lf 17114718439) (lf 3691405331) (lf 3691405331)) (node (lf 1432213954964701230) (lf 69826371108926) (lf 1432213954964701230) (lf 1432213954964701230))) (node (node (lf 1220629) (lf 396364601467912214) (lf 3342661) (lf 1220629)) (node (lf 30239321546759) (lf 59930162274341) (lf 1867876) (lf 30239321546759)) (node (lf 30239992635415) (lf 811091) (lf 30239992635415) (lf 30239992635415)) (node (lf 1679557) (lf 2105593) (lf 1679557) (lf 1679557))) (node (node (lf 47830433718291) (lf 1810525) (lf 3162451) (lf 47830433718291)) (node (lf 101166882300040) (lf 130857454854342) (lf 123157516910646) (lf 101166882300040)) (node (lf 12416622745) (lf 16577781943) (lf 12416622745) (lf 12416622745)) (node (lf 745549) (lf 3162383) (lf 745549) (lf 745549)))) (node (node (node (lf 2617434119) (lf 4058707078566841466894) (lf 3260715) (lf 2617434119)) (node (lf 1286173) (lf 53332690001999) (lf 3252619) (lf 1286173)) (node (lf 4058562945784431820814) (lf 68726792429613) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 11658617006051033448476) (lf 68727664902204) (lf 11658617006051033448476) (lf 11658617006051033448476))) (node (node (lf 1215997189231337478) (lf 6107586579) (lf 3277117) (lf 1215997189231337478)) (node (lf 15100813469) (lf 436900847076180048) (lf 92369446043676) (lf 15100813469)) (node (lf 33538661720085) (lf 16040960233) (lf 33538661720085) (lf 33538661720085)) (node (lf 2089151) (lf 9445881521099197104318) (lf 2089151) (lf 2089151))) (node (node (lf 15944596496389) (lf 66526963769431) (lf 3342663) (lf 15944596496389)) (node (lf 56628540137479) (lf 486445941139210276) (lf 2080894) (lf 56628540137479)) (node (lf 30239925518358) (lf 2056439) (lf 30239925518358) (lf 30239925518358)) (node (lf 56630687883271) (lf 3195139) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 47832446984211) (lf 53332555702301) (lf 3162463) (lf 47832446984211)) (node (lf 483373) (lf 66527500755045) (lf 139650191573046) (lf 483373)) (node (lf 16711622809) (lf 140754200477880) (lf 16711622809) (lf 16711622809)) (node (lf 5436448837) (lf 3277077) (lf 5436448837) (lf 5436448837))))) (node (node (node (node (lf 141838207991812) (lf 7315628109) (lf 3195163) (lf 141838207991812)) (node (lf 14429905047) (lf 16980353243) (lf 3178861) (lf 14429905047)) (node (lf 7315267629) (lf 1908967) (lf 126458870415456) (lf 7315267629)) (node (lf 4228341811) (lf 8389615675) (lf 4228341811) (lf 4228341811))) (node (node (lf 13745036271621) (lf 53331750395921) (lf 3244337) (lf 13745036271621)) (node (lf 8117414157133615939732) (lf 12913288357382577635406) (lf 100065222246416) (lf 8117414157133615939732)) (node (lf 11879653521) (lf 1957999) (lf 11879653521) (lf 11879653521)) (node (lf 16980091037) (lf 1153060609606779068) (lf 16980091037) (lf 16980091037))) (node (node (lf 1771031555610981269512) (lf 14765670548) (lf 3277119) (lf 1771031555610981269512)) (node (lf 55528088969221) (lf 1153045214564843680) (lf 138548935098396) (lf 55528088969221)) (node (lf 12617973941) (lf 1071986469257216176) (lf 12617973941) (lf 12617973941)) (node (lf 855787295642878112) (lf 2105599) (lf 855787295642878112) (lf 855787295642878112))) (node (node (lf 10182836931262867980292) (lf 6241869907) (lf 3293515) (lf 10182836931262867980292)) (node (lf 22542605918217) (lf 61029808365639) (lf 138549740404776) (lf 22542605918217)) (node (lf 135252279746710) (lf 16712130791) (lf 135252279746710) (lf 135252279746710)) (node (lf 15503909063) (lf 3318163) (lf 15503909063) (lf 15503909063)))) (node (node (node (lf 2483200005) (lf 6376005711) (lf 3162407) (lf 2483200005)) (node (lf 18143619768329) (lf 15101304989) (lf 3342701) (lf 18143619768329)) (node (lf 3288719399) (lf 15638241449) (lf 139653412798566) (lf 3288719399)) (node (lf 33539064504349) (lf 16980599003) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 11342585993) (lf 1712333) (lf 3162419) (lf 11342585993)) (node (lf 53328528777241) (lf 17114587355) (lf 92369177608216) (lf 53328528777241)) (node (lf 3959857203) (lf 1648386740300070958) (lf 3959857203) (lf 3959857203)) (node (lf 69823216672815) (lf 69827176546398) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 3422724115) (lf 1761367) (lf 3195205) (lf 3422724115)) (node (lf 10773348923201055662084) (lf 59930162520133) (lf 1490998) (lf 10773348923201055662084)) (node (lf 103366442524820) (lf 1007715) (lf 103366442524820) (lf 103366442524820)) (node (lf 1153024871049330848) (lf 2105597) (lf 1153024871049330848) (lf 1153024871049330848))) (node (node (lf 98966516727957) (lf 8255168603) (lf 3244369) (lf 98966516727957)) (node (lf 468396903785332744) (lf 468430992672604198) (lf 138550545711156) (lf 468396903785332744)) (node (lf 12416639129) (lf 17114783959) (lf 12416639129) (lf 12416639129)) (node (lf 127557309087940) (lf 3178765) (lf 127557309087940) (lf 127557309087940)))) (node (node (node (lf 2617319431) (lf 5302181903) (lf 3162411) (lf 2617319431)) (node (lf 396334361072533512) (lf 1826911) (lf 3285391) (lf 396334361072533512)) (node (lf 4228243495) (lf 16712016041) (lf 4228243495) (lf 4228243495)) (node (lf 68723570810925) (lf 68727732019261) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 9887797121271134789636) (lf 1728595) (lf 3178813) (lf 9887797121271134789636)) (node (lf 1319069) (lf 53332690051153) (lf 125354526933016) (lf 1319069)) (node (lf 11289668611578937106450) (lf 16040911055) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1432213954964668462) (lf 9445881521099734106334) (lf 1432213954964668462) (lf 1432213954964668462))) (node (node (lf 15944596496403) (lf 423386749323493398) (lf 3162439) (lf 15944596496403)) (node (lf 56628540153895) (lf 486445941139456068) (lf 1884262) (lf 56628540153895)) (node (lf 34638307581975) (lf 811059) (lf 34638307581975) (lf 34638307581975)) (node (lf 1876165) (lf 2105569) (lf 1876165) (lf 1876165))) (node (node (lf 30238247673863) (lf 68725987057755) (lf 3277139) (lf 30238247673863)) (node (lf 127555698294953) (lf 135255501365446) (lf 125356540198966) (lf 127555698294953)) (node (lf 16711622837) (lf 16577650871) (lf 16711622837) (lf 16711622837)) (node (lf 745551) (lf 3211535) (lf 745551) (lf 745551)))) (node (node (node (lf 4764917767) (lf 16040730831) (lf 3309867) (lf 4764917767)) (node (lf 33537050976269) (lf 69825498701911) (lf 3187075) (lf 33537050976269)) (node (lf 1450033) (lf 1639378441399271468) (lf 1450033) (lf 1450033)) (node (lf 11658900734477227884572) (lf 68727664771132) (lf 11658900734477227884572) (lf 11658900734477227884572))) (node (node (lf 1216014781417381894) (lf 1522266157846519826) (lf 3326269) (lf 1216014781417381894)) (node (lf 29140078370853) (lf 436900847076180000) (lf 98966515908636) (lf 29140078370853)) (node (lf 32988906012708) (lf 17248919785) (lf 32988906012708) (lf 32988906012708)) (node (lf 17114325175) (lf 9445881518900173848766) (lf 17114325175) (lf 17114325175))) (node (node (lf 29139004497941) (lf 53332287348761) (lf 3162443) (lf 29139004497941)) (node (lf 10847144907794660253702) (lf 15571132612) (lf 100066832859176) (lf 10847144907794660253702)) (node (lf 34088551759894) (lf 2023635) (lf 34088551759894) (lf 34088551759894)) (node (lf 1468220762757849094) (lf 3227907) (lf 1468220762757849094) (lf 1468220762757849094))) (node (node (lf 47832446984199) (lf 68725987057693) (lf 3211615) (lf 47832446984199)) (node (lf 483375) (lf 57731273498665) (lf 123159664394326) (lf 483375)) (node (lf 9150418326558640242840) (lf 140754200363192) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6241787981) (lf 3211543) (lf 6241787981) (lf 6241787981))))) (node (node (node (node (lf 1409359877) (lf 6241755149) (lf 3293473) (lf 1409359877)) (node (lf 1253401) (lf 14832853149) (lf 3195245) (lf 1253401)) (node (lf 4094009381) (lf 15638257833) (lf 126459138850916) (lf 4094009381)) (node (lf 8254906427) (lf 8523833435) (lf 8254906427) (lf 8254906427))) (node (node (lf 22541666164741) (lf 1513254010252525584) (lf 3260721) (lf 22541666164741)) (node (lf 8117414157133615890572) (lf 15101321431) (lf 125353990062096) (lf 8117414157133615890572)) (node (lf 1450153) (lf 69826438291535) (lf 1450153) (lf 1450153)) (node (lf 139100905971869) (lf 1153060608667254972) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 2951623176328392572936) (lf 14094467220) (lf 3309887) (lf 2951623176328392572936)) (node (lf 55528894341157) (lf 1153045214430625952) (lf 139648446742556) (lf 55528894341157)) (node (lf 103366442524820) (lf 1153052362329948336) (lf 103366442524820) (lf 103366442524820)) (node (lf 1153025970829459616) (lf 17249050873) (lf 1153025970829459616) (lf 1153025970829459616))) (node (node (lf 10537345173) (lf 8255152219) (lf 3342667) (lf 10537345173)) (node (lf 26940786663433) (lf 61029808136231) (lf 139649252048936) (lf 26940786663433)) (node (lf 135252682399894) (lf 16712130775) (lf 135252682399894) (lf 135252682399894)) (node (lf 127008023109831) (lf 3326211) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 4630683653) (lf 7449747535) (lf 3211559) (lf 4630683653)) (node (lf 396334361072549908) (lf 16980353229) (lf 3162479) (lf 396334361072549908)) (node (lf 4228259887) (lf 16712016101) (lf 139654889193596) (lf 4228259887)) (node (lf 68723570860085) (lf 17114816731) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 11342651529) (lf 1843409) (lf 3195187) (lf 11342651529)) (node (lf 53328528777233) (lf 17114587351) (lf 98966247473176) (lf 53328528777233)) (node (lf 3557187603) (lf 1648378493358686254) (lf 3557187603) (lf 3557187603)) (node (lf 1432179320012849198) (lf 69827176546366) (lf 1432179320012849198) (lf 1432179320012849198))) (node (node (lf 5570207763) (lf 423386749323591750) (lf 3227973) (lf 5570207763)) (node (lf 30239724216359) (lf 59930162520101) (lf 1753174) (lf 30239724216359)) (node (lf 1499191) (lf 1007699) (lf 1499191) (lf 1499191)) (node (lf 1613893) (lf 17249050849) (lf 1613893) (lf 1613893))) (node (node (lf 1237015) (lf 6376087579) (lf 3260753) (lf 1237015)) (node (lf 468400752277372936) (lf 1108016365787996358) (lf 139650057355316) (lf 468400752277372936)) (node (lf 16711622839) (lf 17114783927) (lf 16711622839) (lf 16711622839)) (node (lf 1044949476048404616) (lf 3195149) (lf 1044949476048404616) (lf 1044949476048404616)))) (node (node (node (lf 4764803079) (lf 7449862223) (lf 3195179) (lf 4764803079)) (node (lf 1270064574820999186) (lf 53332690034775) (lf 3309935) (lf 1270064574820999186)) (node (lf 7449468967) (lf 1941613) (lf 7449468967) (lf 7449468967)) (node (lf 68723570810909) (lf 68726792364093) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 112710479126669) (lf 6107619411) (lf 3195197) (lf 112710479126669)) (node (lf 1319057) (lf 53332690051105) (lf 126454038577176) (lf 1319057)) (node (lf 1482805) (lf 17114718415) (lf 1482805) (lf 1482805)) (node (lf 1564855) (lf 9445881521099734106302) (lf 1564855) (lf 1564855))) (node (node (lf 29138736029715) (lf 1108007568553951430) (lf 3211591) (lf 29138736029715)) (node (lf 56627600613383) (lf 486445941139456036) (lf 2031736) (lf 56627600613383)) (node (lf 34088551858214) (lf 679987) (lf 34088551858214) (lf 34088551858214)) (node (lf 1630279) (lf 3162371) (lf 1630279) (lf 1630279))) (node (node (lf 47830433718279) (lf 53332555816989) (lf 3195229) (lf 47830433718279)) (node (lf 127555161366664) (lf 1108016365787996358) (lf 126456051843126) (lf 127555161366664)) (node (lf 12416524441) (lf 2039929) (lf 12416524441) (lf 12416524441)) (node (lf 181425459019852) (lf 3178773) (lf 181425459019852) (lf 181425459019852)))) (node (node (node (lf 4765048839) (lf 14966972615) (lf 3326251) (lf 4765048839)) (node (lf 51129237020685) (lf 69825498701903) (lf 3219847) (lf 51129237020685)) (node (lf 26941189333009) (lf 16980484325) (lf 26941189333009) (lf 26941189333009)) (node (lf 11658900734476825231388) (lf 68726725247036) (lf 11658900734476825231388) (lf 11658900734476825231388))) (node (node (lf 1216014783430647814) (lf 1761491) (lf 3162431) (lf 1216014783430647814)) (node (lf 55528357437477) (lf 436900846807679008) (lf 100066027552796) (lf 55528357437477)) (node (lf 32988906012692) (lf 15906709713) (lf 32988906012692) (lf 32988906012692)) (node (lf 12819308721) (lf 17249067261) (lf 12819308721) (lf 12819308721))) (node (node (lf 29138736029701) (lf 66526426882073) (lf 3195211) (lf 29138736029701)) (node (lf 10847144912193109417990) (lf 15839568068) (lf 117659019165736) (lf 10847144912193109417990)) (node (lf 104465954168982) (lf 2056403) (lf 104465954168982) (lf 104465954168982)) (node (lf 1468229558850871302) (lf 3252619) (lf 1468229558850871302) (lf 1468229558850871302))) (node (node (lf 10256777044238822162438) (lf 68725718491165) (lf 3277151) (lf 10256777044238822162438)) (node (lf 163831125229612) (lf 66527500754985) (lf 125358687682646) (lf 163831125229612)) (node (lf 4228358203) (lf 2056315) (lf 4228358203) (lf 4228358203)) (node (lf 7315529805) (lf 3277079) (lf 7315529805) (lf 7315529805))))) (node (node (node (node (lf 2483101701) (lf 1695823) (lf 3178789) (lf 2483101701)) (node (lf 18143619768341) (lf 15101305037) (lf 3244397) (lf 18143619768341)) (node (lf 7315234853) (lf 16712016103) (lf 138553766936676) (lf 7315234853)) (node (lf 4501284810151336230938) (lf 8523833403) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 22541666230281) (lf 1712335) (lf 3309873) (lf 22541666230281)) (node (lf 1318945) (lf 15101321423) (lf 139647641436176) (lf 1318945)) (node (lf 1450129) (lf 69826438291503) (lf 1450129) (lf 1450129)) (node (lf 1564735) (lf 2089087) (lf 1564735) (lf 1564735))) (node (node (lf 7674638256168252850316) (lf 120960373522580) (lf 3350935) (lf 7674638256168252850316)) (node (lf 55528894275589) (lf 6913040483) (lf 1376296) (lf 55528894275589)) (node (lf 12349513876) (lf 1153052362061512880) (lf 12349513876) (lf 12349513876)) (node (lf 1153025970829394080) (lf 17249050873) (lf 1153025970829394080) (lf 1153025970829394080))) (node (node (lf 12147957909) (lf 6241869851) (lf 3178833) (lf 12147957909)) (node (lf 26940786647049) (lf 495453140528414790) (lf 100067638165556) (lf 26940786647049)) (node (lf 12416639157) (lf 16712130743) (lf 12416639157) (lf 12416639157)) (node (lf 126458200178887) (lf 3350935) (lf 126458200178887) (lf 126458200178887)))) (node (node (node (lf 2508919334607006007301) (lf 6375989319) (lf 3227943) (lf 2508919334607006007301)) (node (lf 396330512580509704) (lf 14832738461) (lf 3211631) (lf 396330512580509704)) (node (lf 3288719375) (lf 2040041) (lf 3288719375) (lf 3288719375)) (node (lf 68723570860061) (lf 2072701) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 9887797121270329483268) (lf 15101206673) (lf 3227955) (lf 9887797121270329483268)) (node (lf 53328528744465) (lf 17114587343) (lf 100065759117336) (lf 53328528744465)) (node (lf 3959873587) (lf 1648386740299874350) (lf 3959873587) (lf 3959873587)) (node (lf 1432213954964701238) (lf 69827176415294) (lf 1432213954964701238) (lf 1432213954964701238))) (node (node (lf 5570224147) (lf 423386749323591702) (lf 3260741) (lf 5570224147)) (node (lf 56628003282983) (lf 59930430971941) (lf 1835104) (lf 56628003282983)) (node (lf 34638307680279) (lf 1007667) (lf 34638307680279) (lf 34638307680279)) (node (lf 178125984538628) (lf 17249018081) (lf 178125984538628) (lf 178125984538628))) (node (node (lf 30238247673875) (lf 9224371956933029675162) (lf 3293521) (lf 30238247673875)) (node (lf 468400752277356552) (lf 135255904026855) (lf 117659958689846) (lf 468400752277356552)) (node (lf 12416622761) (lf 16577781975) (lf 12416622761) (lf 12416622761)) (node (lf 647245) (lf 3260685) (lf 647245) (lf 647245)))) (node (node (node (lf 1543626759) (lf 7449731087) (lf 3244331) (lf 1543626759)) (node (lf 14698127515) (lf 69825498701915) (lf 3342703) (lf 14698127515)) (node (lf 7449600047) (lf 68726792429645) (lf 7449600047) (lf 7449600047)) (node (lf 68723570745373) (lf 68727664902236) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 13691486349) (lf 5839151123) (lf 3244349) (lf 13691486349)) (node (lf 1843361) (lf 53332555735073) (lf 1277980) (lf 1843361)) (node (lf 33538661834789) (lf 139654017630414) (lf 33538661834789) (lf 33538661834789)) (node (lf 17114325175) (lf 9445881521099733975230) (lf 17114325175) (lf 17114325175))) (node (node (lf 29139004465171) (lf 1108007568553951382) (lf 3227975) (lf 29139004465171)) (node (lf 56628540203047) (lf 468429893160960036) (lf 2064508) (lf 56628540203047)) (node (lf 34088551858198) (lf 67076786634802) (lf 34088551858198) (lf 34088551858198)) (node (lf 56630687948871) (lf 3187075) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 47832447000599) (lf 68725987057741) (lf 3277149) (lf 47832447000599)) (node (lf 127555698237576) (lf 1908841) (lf 138550679928886) (lf 127555698237576)) (node (lf 16711622825) (lf 140754200477928) (lf 16711622825) (lf 16711622825)) (node (lf 14631420108) (lf 3227925) (lf 14631420108) (lf 14631420108)))) (node (node (node (lf 1122313) (lf 1712209) (lf 3178801) (lf 1122313)) (node (lf 3394345040695296950284) (lf 69825364451415) (lf 85771570872336) (lf 3394345040695296950284)) (node (lf 26941055115281) (lf 15906676941) (lf 26941055115281) (lf 26941055115281)) (node (lf 12685058205) (lf 1153060609606910172) (lf 12685058205) (lf 12685058205))) (node (node (lf 13892722831) (lf 1794259) (lf 3211583) (lf 13892722831)) (node (lf 29139809902597) (lf 436899747296051232) (lf 125354795368476) (lf 29139809902597)) (node (lf 29140413874196) (lf 15906709681) (lf 29140413874196) (lf 29140413874196)) (node (lf 12685090993) (lf 17249067261) (lf 12685090993) (lf 12685090993))) (node (node (lf 29139004465157) (lf 66526963769369) (lf 3244363) (lf 29139004465157)) (node (lf 1384489) (lf 129757943210180) (lf 123156577386536) (lf 1384489)) (node (lf 135252682408119) (lf 16779231442) (lf 135252682408119) (lf 135252682408119)) (node (lf 1468229559387742214) (lf 3260675) (lf 1468229559387742214) (lf 1468229559387742214))) (node (node (lf 12282175639) (lf 12839492372788972978204) (lf 3293535) (lf 12282175639)) (node (lf 3288703013) (lf 66527500738601) (lf 126458199326806) (lf 3288703013)) (node (lf 4094124083) (lf 8523849851) (lf 4094124083) (lf 4094124083)) (node (lf 6241755205) (lf 3293463) (lf 6241755205) (lf 6241755205))))))
set_option maxRecDepth 65536 in
private def p1885730 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeba287c37f075d 0x3340aa4511869a 0x105c06580fd0356 0xf6c1eb83dd080e) (w 0x55a065c00307aa 0xd541274513869e 0x145e1ae82428a2b 0xe7a28cc12902ad)) (q (w 0xdfc1cd451b8712 0x147e16382e68a3b 0x14861c483bf0745 0x1172291c30f06f5) (w 0x124c2444525893a 0x6ec0ae448988ee 0xc4e189837a8a4f 0x934294c34d0755))) (q (q (w 0x14b61c483a08a57 0x922201c49d0805 0x8b416241d183a2 0x14c6094813e8a5f) (w 0x118a1f1c3e307fd 0x3f40fa841b0902 0x84c10b852a87ff 0x85e0d083a28427)) (q (w 0x107607e83e70839 0xb5a295c23d0485 0x6941d1453386a6 0x14d61488242834b) (w 0xe92200c3e70801 0xf2c0e54537862a 0xe141d741cb824a 0x106e20d80fc8a73)))) (q (q (q (w 0x132c29dc37302c5 0x14fe12c82528a7b 0x150613d81950735 0x7422a1c1290279) (w 0x74c16d41d1851e 0x151e09481548a8b 0x123a2a4c34f0735 0xf6a2a5c1f50a4a)) (q (w 0xc20b854d8932 0xc2a6845e8a9f 0x4a409d454d83ea 0x154e1a582d48aa3) (w 0xf922aac29b0499 0x126c22d43e587ce 0xf9e01981f507d6 0x71a2abc0c101d1))) (q (q (w 0x1dc12945598312 0xd8c1bb455b8536 0x1576036809086c7 0xf6e1ee83db0005) (w 0xe5a1eec0270121 0x153c07e455f8402 0x105e20b80fc8a9f 0x7d22b0c34b05a5)) (q (w 0x25c137445f88be 0xa137c38d0556 0x9421c6c3d707aa 0x1b412943d580ee) (w 0x158e039809087af 0x159603680510119 0x13ba1dac3890769 0x4a40ac44ef82da))))) (q (q (q (q (w 0x15a602e80928acf 0x15022b5c5490279 0x25c051454186fe 0x28e1e28376812f) (w 0x11ea2b6c23d04ad 0x149615181f50a4a 0x9122b7c1cd0491 0xd4c16a4571847a)) (q (w 0xb9a2bac13f0ae7 0x112a2bbc25106a2 0x15e6234844b893a 0xb0a2bdc35105d5) (w 0xa9416142298452 0x206040853c854b 0x57a2bdc57b04a1 0xb5a2bec36d036e))) (q (q (w 0xf94001457f839a 0x16061b482ee87cb 0xba22c1c36f05e5 0xb1c1754585858e) (w 0x2060a680808b0f 0xeb20a3c067028d 0xd641dd458986fe 0xd941bb43b98772)) (q (w 0x149e0b385268777 0xa109c2a10425 0xf6400143e187c2 0xe1ef800287b3) (w 0x3f21efc41301f9 0x106407e4413882a 0x1056217813281fb 0x4ca20cc4310265)))) (q (q (q (w 0x10ac099442d885a 0x10ae22d81f48267 0x7d2217c45d03e9 0x118c0fa443188c2) (w 0x7d623281f488b7 0x8ea22ec4730475 0x126c21e423b88e2 0xfc624d83f0887b)) (q (w 0x114a205c49b0815 0x126c23c44538936 0x118e24d848c88c3 0x4ca1efc49b07bd) (w 0x126c21541338936 0x8ee24d823a8857 0x10d21f6c49d07d9 0x127423a4435893a))) (q (q (w 0x11c624e848488cb 0x104a1ecc49d07b1 0x12742164413893a 0x10be24e842e885b) (w 0x103a1fbc49907ed 0x1264226440f8932 0x115e24c8456889b 0x113a20ac4990829)) (q (w 0x124c1f7444f8926 0x1096249842487df 0xa236c49308d9 0x124c07e40038926) (w 0x10c6249843081fb 0x11ba202c4810809 0x120423f446f8902 0xf8624083e088e7)))))) (q (q (q (q (q (w 0x10ea22dc48108b5 0x111c214443b888e 0x111e06085748853 0x4ea23ac0c105b1) (w 0x153a23cc0c10a66 0xe5a23fc12d0256 0x55a240c2d50696 0xe241db44858ae6)) (q (w 0x124e03783da891b 0x6a407480bd0835 0x14e224cc1ab02a6 0x164049449b852e) (w 0x14ce0698584893b 0x14e6048815301d9 0xe8a2b9c06f0a99 0xae41d7827106fa))) (q (q (w 0x1bc1f084988aeb 0x14e404680250042 0x1f400183fc8933 0x162e0b381428a73) (w 0x55a2c6c07307c9 0x5822c7c06f0262 0xdcc0b38083036a 0x164e06684168b23)) (q (w 0x7142cac1670995 0xa5c15d4597814e 0x166e1b5848c8b33 0x6be0d780fb0365) (w 0x6ce0da81b909f1 0x166a2cec35502ad 0xc1fc459f8372 0x166613a85988b43)))) (q (q (q (w 0xb4c16a80c3039d 0x27e029809e8b47 0xa442d2c0690485 0x2322d4c23d0b4f) (w 0xbaa2d5c06f00a6 0x5522d6c2c701a6 0x3440ac45af869e 0x16ce1df81c68b63)) (q (w 0x142c1b583bf0919 0x78c2d6850b055a 0x6e40e345ad83aa 0x16de0b381c28b6b) (w 0x12f20b0c16702c1 0x16da2dcc0ab0b22 0x16cc27c45b7836a 0x128a2d9c5b70366))) (q (q (w 0x124a2dbc0b50b22 0x16ee0ac849380e6 0x53c0988063011d 0xfdc07580c30b76) (w 0x78c0dc850a829f 0x16b611e82550b5a 0xa4c121856504ad 0x8f415f82bd04e2)) (q (w 0x24402c858c8487 0x66212bc0930b56 0x6042b2c3df0866 0x105c0a781548303) (w 0xe0c16a80e701c2 0x110a2c6c34f0696 0x16f60be81b101fa 0x6061ce8181072d))))) (q (q (q (q (w 0x14741cd83810a49 0x106c0be83ac8b7f 0x73a2e0c45b0a4a 0x170e07782d9004a) (w 0xe6a2e2c12f06ad 0xeb22e3c18f0706 0xec22e4c10d0222 0x14b21d8c10d0222)) (q (w 0x64075452d877e 0x10822e5c0210122 0x1736090831b08e2 0xc6a2e7c10303fa) (w 0x3aa2e8c42b0906 0x16a425b45d3804a 0x17422d4c4d70156 0x16bc2e445d58206))) (q (q (w 0x16d22d7c10d0216 0xcb41d545b58786 0x17661a582c70baf 0x176e09083df083d) (w 0x119a2eec00d05b1 0x5522efc2250856 0xb4c16c835301c2 0x17840fc85de8bc3)) (q (w 0x173c1e581c7034e 0x178e08d84cb0b5e 0x178407f81a90bb5 0x173c2ef81f905b2) (w 0x16442f185b70b5e 0x78c12a45e38342 0xa5c2f1425586de 0x40c18d45e38416)))) (q (q (q (w 0x142c1b785ac8bcb 0x17942d182c70b6a 0x894234844b08e2 0x11c608d81a10b66) (w 0x3fc08684250241 0xa8c16c85e108fa 0x11c40f881f903fa 0x82c149811b0b66)) (q (w 0xf2c2cf44718342 0xa4c23880b5094e 0xf9422844718bc6 0x129e006847d839e) (w 0x129c16c80c30a99 0x167e02480730ba2 0x167a0a2c1670289 0x169c262459f852e))) (q (q (w 0x122c12b84c5847a 0x68418a831b0a5a 0xfd4050806284af 0x16f4292838d04da) (w 0x129c16c85e10186 0x132c039859f04ae 0x2440288049028a 0x47c08e82230126)) (q (w 0x68423880270082 0xafc15d820b026a 0x6ec246404184be 0x24407281588143) (w 0x95e00680928377 0xc6e1ec847b0545 0x102238c36b0ad9 0x10040fa40418b52))))))) (q (q (q (q (q (q (w 0x105a200c5cb00fa 0xeb220ac183082a 0x10426b447b865a 0x48421481f48083) (w 0xe5c2e48101062e 0xdfc28e8297053a 0x59c2da84f8891b 0x14b60d9819f0386)) (q (w 0x56a2cfc0a70b72 0xf6a2d3c10d0216 0x22c0438073001e 0x55c01882cb059a) (w 0x108c0bf83ed06ae 0x4842ed858f0842 0x3aa007c1030b7a 0x22c03980030186))) (q (q (w 0x6642c7815b0872 0x3c07d810d0216 0x14942df838104d2 0x552018c103062e) (w 0x163407082cb821a 0xe5c2408101069e 0x163c11d458d873a 0xe0c1cd800f0b7a)) (q (w 0x40c09085db083e 0xf6c21b400f862e 0x3ac1cd80c30332 0x5540458073069e) (w 0x434085858f02b6 0x7cc00785a981f6 0x167c2c681030062 0x4d405580af091a)))) (q (q (q (w 0x18a018c25f0236 0x1f400083ff031e 0x10ac21883f507fa 0x9c04980910092) (w 0xafc1058135091a 0x147408085c9052e 0x97c1bf8397062e 0xcb416383568003)) (q (w 0xffc2e0812f031f 0x10c422e845b092a 0x9c04980910092 0x40418b8001091a) (w 0x147414b83970b92 0x97c15f820b06fe 0xc64080839c8003 0xe5c18b822487fb))) (q (q (w 0x176c213838308de 0xafc10583fd0242 0x10b41ab448d84be 0x124166822508d2) (w 0x4d4049809101d6 0xbc04f8198885b 0x11a41f6843507b2 0xbe0128021044a)) (q (w 0x1cc1ed846b0449 0x3ac216806f0186 0x9b41cb802f0122 0x14942df838104d2) (w 0x16d2017c20b026a 0xbc15f409f816a 0x15841cb402f84be 0xba136c31703f2))))) (q (q (q (q (w 0xff424680fb0216 0x97c01882bf04da 0xfb62bc8224805f 0x18a216c2cd06ad) (w 0x2cc2da448d8b42 0x142c1b7856c8af3 0x9a4292456d88e2 0x5fc2b682c706ae)) (q (w 0x1b414983830736 0x172c20c842c8a4b 0x66402c83db00e6 0xe0413485bf072e) (w 0x105c23984330546 0x149420d83df01fa 0x24c0488049026a 0x9b40178027023a))) (q (q (w 0xc415f820b0002 0x612f804107fa 0x143c1d8817d0bb5 0x7cc007402f8a3a) (w 0x604213846f044a 0x16a2007c3fd0242 0x2bc055800f07fa 0x2bc017859f04da)) (q (w 0xff400082bb0572 0x46c12f81350082 0x3e00d82ea8003 0xbe088810b0b09) (w 0x4bc1ec80730375 0xc609085db0842 0x14f2020c2c705a9 0x854173418182ce)))) (q (q (q (w 0x9412b42eb841e 0x24402483e484af 0xff607380c30126 0x10660d0819f0985) (w 0x1432007c019001d 0x10640e381b9098a 0x3fc0d88484884f 0x108c09080f90206)) (q (w 0x109a219c5a70882 0xb52213c0ab014e 0x169c07383530b9e 0x73a220c0910376) (w 0x7f42f2446f83f2 0x1216156850c88e7 0xc0c261c1e30b05 0xcc41a344c58a16))) (q (q (w 0x160e16382d28a4b 0x174a2c2c0c30bb9 0x120c245838d07fa 0x1636225846e8907) (w 0x59c2d0c1a10285 0x24403681808b53 0x16a4293850c8303 0x7cc0f882248a4f)) (q (w 0x16ce1e584f68b5b 0xb620c0c0e70301 0x9fa101c1ff0406 0x10c41ed847700a6) (w 0x6b41d645c188be 0x1724090832d01f2 0xd2c2218429092a 0xb5421881f508b6)))))) (q (q (q (q (q (w 0x60410185d50082 0xa7413082b504be 0x81404e83e68303 0x30c29c8017008a) (w 0x80c20043e78092 0x244049804907ce 0xa740c08027023e 0x97c15a82b304c2)) (q (w 0x98c026823a823f 0x7bc0f9827e8303 0x6041ab82c7065a 0x5820f7c463011e) (w 0x69c0c181ef00da 0xe1c23283af0756 0x4842ed8421083e 0xec41b980ff01ce))) (q (q (w 0xf9e08185cc83df 0x10061b9808302c9 0x1002214c44b039d 0xb541a583af034e) (w 0x2bc0f7820307ce 0x63a0f7c3b10156 0xebc1d58415041a 0xe1c02484630302)) (q (w 0x176c0488093083e 0x4d407f80e70242 0x1634247418f8762 0x95c1d5820d065a) (w 0x10416a82d90696 0xaf41d885cf031e 0x144295418f84be 0x9c225c0930763)))) (q (q (q (w 0x47c0f7818f08cb 0x97c00082710b66 0x1cc03783d8892b 0x48404884210a57) (w 0x14e607f80e70186 0xd4c12b85730375 0x80c2ea82d505b2 0x27401945738b96)) (q (w 0xfac01e8045040a 0x1bc1ec838d07e6 0x14e4048809300e6 0x15cc07f80e70186) (w 0xad41598261053a 0x39c0a7815a813b 0x3fc090842301c2 0x30c09084210a56))) (q (q (w 0x10a4247414f81fe 0x113c0e74205865a 0x8140f9827f08ee 0x564072808f0b0a) (w 0x22c0a980ea840b 0xd2c1d783ab040a 0x10416a82d906a6 0x2bc0a7820307ce)) (q (w 0x53e12f85af0156 0xeac248820d0659 0x1bc1a5825707b6 0x10416a82d90b96) (w 0x16bc2e785390882 0x11cc2ec85a2840b 0xff42418451092e 0x126a130c1fb01c2))))) (q (q (q (q (w 0x984075857302a6 0x884048807300de 0x53c15e8205004e 0x4d424a85af013a) (w 0x165a130c25f0002 0x13dc0d08575034e 0x97c09a814f03de 0x415a82b704c2)) (q (w 0x47e08f84ca829f 0x52204ec5af0139 0x47a0f7c09300a2 0x63a04ec25f013a) (w 0x47e12f82bd040a 0x11920c7c1a10291 0x404e811f04e2 0x122a04ec14f04be))) (q (q (w 0x18a08fc5e5083a 0x14ac0ac414f84ea 0x176c090812f0842 0x77e0ef8218840b) (w 0x9861e583c30a19 0x274130811b084d 0xfae29384ca87cf 0x53c0fa82790919)) (q (w 0x1cc1f2800307f2 0x97c048809300de 0x97c2ae83ea829f 0x121419883b887d7) (w 0x14ca1fec50d0a12 0x6e41fe83b90646 0x1440c7850d090a 0x97c07383eb0126)))) (q (q (q (w 0xec404643eb84c2 0x5821d8c27104be 0x132c03683730366 0x129c16b41618762) (w 0x6ec04683530262 0x6720ddc2030b96 0x47c24581870876 0x99c13281030bca)) (q (w 0x53c2b9858500b2 0x54c08580930406 0x97c0dd80eb02a2 0x179425382d8823f) (w 0x80c2e583db090e 0x53e04981bb00de 0x1642f2848904fd 0x47c0f9814f0b0a))) (q (q (w 0x97c10181350126 0x6c407c803080b3 0xb541a98155021a 0xc24184430bca) (w 0x164012802701ca 0x172c10181bb00de 0x97c1f383eb02c2 0x3a018c001013a)) (q (w 0x8c40f64059858e 0x604027808e813b 0xe6416683570476 0x107c2ed818302fa) (w 0x2bc15a81210a1e 0x97c1bf85c904e6 0x8842eb404f81fe 0xcc09080450566)))))))) (q (q (q (q (q (q (q (w 0xfe423183ef084a 0x18c00b805907ea 0x2440498049091a 0x3fc07380c3009e) (w 0xdfc2e4827b04ee 0x16540e1404f84be 0x16e428781a7033e 0x16608d80a7056a)) (q (w 0x37420883e300f9 0x123412b82d7058e 0x24407cc0930092 0x172c1bf85c901d6) (w 0xc6416c411f84be 0x107c2248121039e 0xaf410683aa829f 0x4041cc4161853a))) (q (q (w 0x6a428741818632 0x2bc15a80590bb6 0x11ea02cc37f0b92 0x24408f80d302a6) (w 0x123c090802701d6 0x584215842f083e 0x9dc09a804f00b2 0x6042e4827b04e6)) (q (w 0x1692027c25f06fe 0x77c0fa4059847a 0x163c03983e508b2 0x44408785a7005e) (w 0xad42cf8205021a 0x9dc08d80af056e 0x38407f804f04e6 0x884215402f8186)))) (q (q (q (w 0xe442164045808a 0x3842b0839881c3 0x3ec0998199039e 0x10dc01980450242) (w 0x8ec22783ef084a 0xfe41fb8073002e 0x124031848d07ea 0x4d401780910126)) (q (w 0x97c13d827304ee 0x5e06180e701fe 0x12f2017c0490919 0xce2c885b70a5a) (w 0x3e407540458236 0x4d40228027023a 0x2440138032808b 0x46c2cf85cb008a))) (q (q (w 0xd4c165814e8067 0xe3404982d701ca 0x116037802f08fa 0x61c21084030129) (w 0x40c1ca85db0242 0x42c0a881530696 0x95c07582d705b2 0x1160378045004a)) (q (w 0x34c26282ad0ad9 0x114013806381d6 0x4d42e581bb00da 0x11613d827304ee) (w 0x25618c85530301 0x18e036808b00c5 0x34c01c832b03bd 0x10bc1f8846301a2))))) (q (q (q (q (w 0x4bc210841f02b2 0x10cc2ed812108ae 0xad404a80630b4e 0xcc02280af056e) (w 0x9cc13d804f002e 0x97c000803104ee 0x5e01085628003 0x3ba000c00109a1)) (q (w 0x562018c0c3004a 0x64017403381c6 0xbe07680910126 0x9ec2c880590979) (w 0x68426b403984e2 0x132c01c858b008b 0xdac19882f48073 0x16602c84b6809f))) (q (q (w 0x30e13d806384e2 0x90c112816109b1 0xe8a070c35906fa 0x148423580e10796) (w 0xf6c022825f09ae 0x112c12f8017004e 0x30c02c82790b56 0x412f80390062)) (q (w 0x1a4123403984e2 0x2ac0314059847a 0x11c427c40398072 0x10bc1ec829700de) (w 0x164a031c06d0526 0x9c2df80ed032e 0x16ac1ed846b044a 0xafc15d820b002e)))) (q (q (q (w 0x10a00bc25f0b8e 0x49c251403d807a 0x11bc0fc83ec8087 0xe6c1c082a28187) (w 0x163c06e40e18a3a 0x6641ec80fb02fa 0x120416b8319058e 0x37621a803101d2)) (q (w 0x5f4031815b0995 0x37405e80e30332 0x10d40108031026a 0xc0c0f1804e81bb) (w 0xe4c27a83ad098a 0x44c0678115019a 0x10ba027c0e90902 0x82c00b81af0b32))) (q (q (w 0x5e12f82bb057e 0x46419485990855 0x13c0718587002e 0x3742e381970826) (w 0x76c07081890b16 0x114c23084630076 0x119c21e83f10816 0x9c061822508d2)) (q (w 0xaec10580310042 0x5e12f82bf04da 0xf2017c135005d 0x11a403e8225019a) (w 0x26c1ec83f307f6 0x64024802f0b7e 0x5c048809301da 0x9b415d820b0062)))))) (q (q (q (q (q (w 0xff200bc25f057e 0x69c16384c50b36 0x12c265815706ae 0x9a4135808d04c2) (w 0xf642178063052e 0x894234829304be 0x126418d402f8416 0x5640aa808900de)) (q (w 0xb4c16c835301c6 0x97c01781f103fa 0x82c01380c30042 0x1142c584cb0062) (w 0xbc02281ee805f 0xafc15d801704be 0x601c800104be 0x67c25081270b69))) (q (q (w 0x2ac05384b709b2 0x52200bc001015e 0xbe05584b700d2 0xbc0c4851d0831) (w 0xe400080170156 0xbfc268400189a2 0xb5a000c4cd0002 0x1a40a24017858e)) (q (w 0x2d40e3402f833e 0x426a4031824e 0xe611e82548003 0x116a01dc3230755) (w 0xafa01ec29d052e 0x9ec15d40458446 0x13e03484b68097 0xeaa031c30f06ed)))) (q (q (q (w 0xd4052407d86fe 0xc84146851a806b 0xd841e083768137 0x40b9837a814b) (w 0x600083d1061e 0x56205ac2eb0579 0xf8424980c381b2 0xb9a067c41b082e)) (q (w 0x2d605a820d0412 0xdea06ec1070191 0x38e18780e187a2 0x8a201bc037008d) (w 0x8740f34047854e 0xb1c18a82d281cb 0x3b61e3837881cf 0x3e60d182910a41))) (q (q (w 0x90207dc2130431 0x8b4161410b847a 0x2ac02d808c821f 0x4660f082ec8223) (w 0x4761b483310765 0xe8a08fc0c1002d 0xc4407941218346 0xcd415783b88267)) (q (w 0x16c0ca813c828b 0x54618780a4829f 0x28a0a9c30706c5 0x89c1a340a386ca) (w 0x60e0e981ea8303 0xe2418e83bd073d 0x65e08a832e830f 0x55a0ccc51502b1))))) (q (q (q (q (w 0x4f20cec0770a2a 0x7412841af88fe 0x93a0d8c07b02b2 0x9c04941bb8a52) (w 0xcc41b483b483bf 0xc8c14983b883c7 0xdfc14d83aa83cf 0x5ce0b980e283db)) (q (w 0x14da0c0c3350301 0x1442b741ef8312 0x7ce0fd827e83e3 0xf340fcc0b70a5d) (w 0xc3c1dd42038512 0x86c19b420587a2 0x14ba109c3410692 0x78a10cc0b90516))) (q (q (w 0xbe42c341e3877a 0x27e093809e8437 0x14ca10ec2f90081 0x3fc04a422185f6) (w 0x3fe0fd826c812b 0x692113c0c10a61 0x1a614880690a2e 0x153a0d2c2f9023d)) (q (w 0x4340be8049001e 0x564074813f0276 0x43606981290a8e 0x43407481010275) (w 0x4fa074c0d30252 0x3a609480e9000a 0x4360048201039d 0x73a074c0e901d5)))) (q (q (q (w 0x3aa114c45f089a 0x56211dc0d50042 0x8bc162424381a6 0x2861b680a084ab) (w 0x5560be817f02a9 0xd7a0bfc077011d 0x129a12bc38906da 0x99e04980910092)) (q (w 0x862134c071049d 0x1dc0cc421987a6 0x51a136c25d04d7 0x964127414782e2) (w 0xe1414f83aa84ff 0xa9e28983ac8547 0xffa156c45903b9 0xaea157c29f0542))) (q (q (w 0x13720fdc2bd03f6 0x104406d42b38776 0x10c423b42b787c2 0xc242a241f383e6) (w 0xb2e12c8554858b 0xb360ac835305d1 0x117a173c0c1027d 0x55a175c299052a)) (q (w 0x7720abc12900ee 0x9b20eec45f08ae 0x154253426d81a6 0xbd6069855685db) (w 0xbc2183c3a902b5 0xf94156431b83aa 0xca61bf8396855b 0xcae0b281d507ad))))))) (q (q (q (q (q (q (w 0xcbe0ac835507a9 0xf5203cc079049d 0x91a19ac0770b3a 0x2c06442478afe) (w 0x41408482d48193 0xbd617d82f48683 0xd2e0ec807b0af5 0xe621b0c41d092d)) (q (w 0x30409d436386fe 0xb5c06e82d286d3 0xb4e095813a81bb 0xa7614e83250755) (w 0x35606a81d90435 0x34620b80d107b5 0xde6038807507c9 0xdee1c1818d0731))) (q (q (w 0x1dc00a8013065d 0x36c209840c865f 0x11613b8044870b 0xba21a5c0d90695) (w 0x3a2174c113022e 0x23a074c0c1058e 0x1f21c8c02100ea 0xe4e150824d0422)) (q (w 0x3aa1cbc02701dd 0x3f421c439f803a 0x7aa07ec1010336 0x2c0774101845a) (w 0x2ec065419b800a 0xeba065c0c10252 0xb7a0f5c38702fa 0xb4a16fc31d0612)))) (q (q (q (w 0x68c0e342d3831a 0x6160c283568613 0xe7a1c3c3bd0141 0x44075439f802a) (w 0x461cf82510032 0x661b681b7076d 0xefc27680a109cd 0x5c425740a189da)) (q (w 0xe0c2e2417182ce 0x28605084ea836f 0x52a0d8c1290361 0xd3c09d436d8342) (w 0x41c09d439f8736 0xece03b808c8763 0xbc21dac1a30975 0x44c2de43b78646))) (q (q (w 0x69c05381c48783 0x7640eb854c838b 0xf1e06c854e83b3 0x15a21dbc1d5076d) (w 0x69c2ac43d78046 0x2fe05f80ca87c7 0x32e1d2831508e9 0xf9e16380c105a9)) (q (w 0x77a1eec0af07b9 0x8c41a441df815e 0x5040f784468463 0xfae19982f083df) (w 0xb60ba802d01ed 0x6d40af40f78952 0x7860f083ea82bf 0x10208cc3330231))))) (q (q (q (q (w 0x84048404185f6 0x2ee05d813a87d7 0x78203fc07f0995 0xbec08f41e18606) (w 0xdb60b7836c823f 0x462087c3cf021d 0x9740bf41198606 0xf3e12d855a82ff)) (q (w 0x54a1f3c2fb07cd 0x75417943c5878a 0x134a179c3710aaa 0x16021f6c4d105f2) (w 0x7ba198c4d90662 0x1c404641ef8182 0xfc603a808c87df 0x3b2180c3010a89))) (q (q (w 0x49c18440ed82da 0xfce1e284d48613 0xdc408c832103ed 0x4661d1838b074a) (w 0xa4c14d838709b1 0x1362190c2590576 0xea0d9c1b303c6 0x6fc09e8347069e)) (q (w 0x57418181190312 0x87c264829b036a 0x1b40d9829b057a 0xc841388259011a) (w 0x12da01dc4cb07e6 0xc2425041b38522 0x2bc05381b5096e 0xee01d84cb0156)))) (q (q (q (w 0x8240b0834d0595 0xf2c01d41bf857a 0x83c156403b8952 0xd54096851504a2) (w 0xb2e01d84ce841f 0x1b40da837102c9 0x95418084a48613 0x94107813f0182)) (q (w 0xb84184808f004e 0x9741c883cd0512 0x54156420f8992 0x2dc10784c6802b) (w 0x83e26583f30596 0x50406083010965 0x466144811884ab 0x83c25582550959))) (q (q (w 0x6241e4811884ab 0xec25884af04aa 0x5a40af403b841e 0xcac178411986e2) (w 0x14441d581a70646 0xdc414d82f3069a 0x62c0c8841a82bf 0x132c08c803a8317)) (q (w 0xc8c18d83348077 0x46612e8077054e 0xe120c8c237056d 0x44c197810502fa) (w 0x55c0ac817f0a86 0x97403b81290a62 0x83e1db81ba82fb 0xcc0be4255879e)))))) (q (q (q (q (q (w 0x132403b81290a62 0xce01d82e102fe 0x66412781ab0321 0x95201dc077033a) (w 0x13520bec29b00ee 0xce25483c50066 0x14fc0dd82110029 0x96c02a805d0112)) (q (w 0xd7429a40158536 0x12dc0d182910746 0xf2c019805100b6 0x64603a83ea8067) (w 0x6ec10882350bbd 0x97429f83dd049e 0xcc26442558536 0xa9e18181188067))) (q (q (w 0x66401d801d04a5 0x44c15b403b80ee 0x6e40f141b18362 0xab611a824e83c7) (w 0x1861c683f500c1 0x12a203cc23700f1 0x3342a340338066 0x1ec2d842b78356)) (q (w 0xb2e0c4847880f7 0x502179c0510491 0x7c6060847903e2 0x62c02b805f07c1) (w 0x17e094836880af 0x129a0c5c23f04ad 0x902096c141025a 0xeca12bc283047e)))) (q (q (q (w 0x1dc088430180b6 0xc2609482428223 0x12a407c8111096d 0x5d409281328223) (w 0x69407b84c682eb 0xee40e684d10672 0xaac12b81870a36 0x5140fb84d30506)) (q (w 0x26c08880850372 0x132c0c581f681ef 0x3dc04d81b9028a 0x446181833081ef) (w 0x62e07b8187874e 0xc22155c0ab0765 0xd44123431b80ee 0x68426442338466))) (q (q (w 0x148414181f6848f 0x6e404d8145048e 0x91e0b685228137 0x482190c05b05cd) (w 0x73423a41218522 0x14c403d80568657 0x90202bc129056e 0x6e40a2433586ba)) (q (w 0x4940b48132828b 0xce620784908267 0x55c0bd81c50121 0x3a20bdc14d00ee) (w 0xd9c07640e981a6 0x7160d4841a81db 0xf820f3c1a703cd 0x3f40cd43478022))))) (q (q (q (q (w 0x15c0f5807900c2 0x4a403d829b056e 0x186033818e80af 0x59c0b880ab0979) (w 0x9e415f40678b42 0x177c01183e480f3 0x24c1f783f103ea 0xaf40fd859900b6)) (q (w 0x9c406540238536 0x1ee0fd82bb094e 0xb2a065c18b09b1 0x44024807b094e) (w 0x7bc028823304fe 0xbfc0fd82bb04e2 0x26c26c40498182 0x540bd407b8196))) (q (q (w 0xda40c48057010a 0xe3c09480e9044e 0x30409a82ff06ea 0x5740b584a8802b) (w 0x8cc13f806d010e 0x30417f81ef00a2 0x49c01f803680af 0x7dc056821f0942)) (q (w 0xa0c14681b30572 0x6d402b82710522 0xa6c02480a70996 0x1dc12a4015802a) (w 0xfe03084c8806f 0x7ec15e80370952 0x9b427440378536 0x12da024c4ad0066)))) (q (q (q (w 0x1a402bc4a90156 0xa6c01b803f0092 0x177a01bc4c7002a 0x12f40b081df0b32) (w 0x16a41be805102e2 0x68410b818f0286 0xaec13884c900d2 0xfe14d81fb057a)) (q (w 0xfc264806900cd 0x1ec01b84c7002a 0x133a00ac4cf09a2 0xb7200ac01504b2) (w 0x5401bc31d03a6 0xfe0d083b4802b 0x1322024c3350745 0xf2c00a40618286))) (q (q (w 0xf5c2d640158562 0xda4096847880cf 0x941bc40698182 0x26e012849c80f7) (w 0x6fa012c0250ad1 0x45c19640ad84b2 0xd3428880cb8756 0x93c00d81dc81fb)) (q (w 0x194124401b849a 0xf2c12c80f6825b 0x5760ba801481ef 0xa4c1de811d01ed) (w 0x9840c5411d8712 0x5861d38259071e 0x94c10482750b81 0x5c615e82bb03f6))))))))) (q (q (q (q (q (q (q (q (w 0x5c4175822300f1 0xf6c1ec83e90052 0x12ea014c00500a6 0xcbc014836d01f2) (w 0xe3c046809100a2 0x127a014c07701be 0xefc07c81c70246 0x2ac057803f0372)) (q (w 0x5842548029014e 0xa60ae801504b2 0x136201fc15d0951 0xce406d40798536) (w 0x6ec10882e501fa 0x93c00a80df09b2 0x1dc12c8253003a 0xa40ce81990226))) (q (q (w 0x1e412c803f00ee 0xcc07b401d8052 0x19a014c4c902ba 0x10fc22183d908da) (w 0x1c41ab812b035a 0x93408b82e300ea 0x99424d82a304fe 0x2b401181f3046a)) (q (w 0xaf415d81fb09b2 0xfc014838f04b2 0x134a011c4c9003a 0x8e011815d0066) (w 0xe3c050811d09b1 0x8c14d8293003a 0x7600e84ca8047 0x8e00e85a90045)))) (q (q (q (w 0x5a402b81a30395 0x8c0ae8015014e 0x8fc1374015803a 0x80c00a84ce803b) (w 0x8e12e83b2802b 0x382014c23704d1 0x334068403382da 0x15402e85bb007f)) (q (w 0x5426640578252 0x76142801c80cf 0x1604880050119 0x12da03cc1930175) (w 0x166138827b00b2 0x1332050c3d1048d 0x49407940ad8986 0xe2411e835e8177))) (q (q (w 0x34618180ac819b 0x1512066c36b0199 0x36e17083ed05ee 0x131a070c195096d) (w 0x134407480f782ea 0x3a625480db058a 0x12a407ec17901c5 0x3a607484d5023b)) (q (w 0x132c0b5807f02c5 0x194070407f8952 0x734100824500d2 0x30408f82d501aa) (w 0x36c00a84d7098e 0x1fc1ad8175058e 0x132c0b58081099a 0x1fe254811d09aa))))) (q (q (q (q (w 0x1fc040c2c509a1 0x51c264407f81d2 0x13240d0806081ab 0x12a403f80d481b7) (w 0x3860bb831280ff 0x592074c0b70549 0x4761b98083036a 0xf62091c34d04a1)) (q (w 0x15241b4412b80aa 0x16c0ca8140828f 0x58612d82aa82bb 0xfa0b1c3d101c1) (w 0x1e402a805d031a 0x4a40ac85310aa2 0xaec1058224807f 0x5bc05d4079857e))) (q (q (w 0x5960e6811e8177 0x60a051c30f0145 0x2bc049416b861a 0x5d6057809082e3) (w 0xeba007c00f0185 0xf0c19b40c38196 0xb62065c3430692 0xba41d64105820a)) (q (w 0x4ae02e812a82ef 0x30c0f5811706c1 0xdfc14f82a30a1e 0x2600481ce8187) (w 0x26e04d819107b5 0x5e603f811109a5 0x5ee10d81970a3d 0x60e287811700f9)))) (q (q (q (w 0x14ea0a2c3c30289 0x96c0be40838106 0x4940b480f282fb 0xd8c08385508317) (w 0x91c279418f8326 0x82c03e419780ee 0x6142c74199841a 0xf7c1c6812f009a)) (q (w 0x2c08380dd080e 0x13616380170b06 0x1492097c2e50375 0xbe42c141858786) (w 0x23403d80928337 0xc641a0836280f7 0x60e14d8182811b 0x99c03d84510011))) (q (q (w 0x7e2004c191094e 0x140ec419187a6 0x1dc183826a800b 0x6860ff855e833b) (w 0xb5c16a82010011 0x3600682288013 0x6a04bc285012d 0x132200dc29b0726)) (q (w 0x9c2ed417382e6 0x142c18d84e48373 0x15120ddc4f90a02 0x65c18441bf861e) (w 0x6fc0a984f30a0a 0x59412241cb87a2 0xa6c28a82e700a2 0x128c021823082cb)))))) (q (q (q (q (q (w 0x1040048315015e 0x1c406082c705f6 0x72c1ad831b02ca 0x54c05280630376) (w 0x38c0b6830f07a2 0x54c269817302c6 0x260b184c707a2 0x151c08d83e300bd)) (q (w 0x13bc27f80d305ea 0x6fc00484fd09ba 0x38c0b183d102a6 0x5540dc400982e6) (w 0x17c0758103056e 0x30417d83e705ea 0x6f4109404381a6 0xc3c1dd800880e3))) (q (q (w 0xd9427f400987a2 0x1362081c15306ee 0xacc08181510086 0x40e1e8825b061e) (w 0xf441dd81bf09f9 0xeec2774155861e 0x58c07181550206 0x5cc004825b061e)) (q (w 0x1c40e3400987a2 0x17c18a811b0312 0x29425a83e705ea 0x58c25583d102a6) (w 0xc3c01984af01c6 0x1c60df84b28067 0x2401980fd0012 0x1c2004c17301fa)))) (q (q (q (w 0xeec0dd40338066 0xc3c0b18153014a 0x5cc01983d1029a 0x5b427c407181fa) (w 0xf441878523014a 0x284265407180e2 0x134402184d28143 0x54c072816b098e)) (q (w 0x58c1e8810f045a 0x38e18783d10776 0x39603b830909bd 0x13ec07281530a05) (w 0x38c072c3d1040a 0x2401981630142 0x2603880fd02e6 0x4a41f383210981))) (q (q (w 0xcc02084f48067 0x13f2019c0ed0182 0x28c0a980330396 0x18c1ac812101da) (w 0x40c180403387a2 0xacc26d84e10972 0xc54144803309be 0xd641d083a30242)) (q (w 0x29c29180630382 0xdc076830f07a2 0x2e40ae84bc8067 0x39427840378182) (w 0x59405984c08083 0x148c0b681530396 0x18e1e8806306b6 0x96c03180b30971))))) (q (q (q (q (w 0x12f402184c080c7 0x2cc038c4bf0972 0x2940dd81950143 0x148c0b683bb02a6) (w 0x13da051c30f07a2 0x138c28385090086 0x65c12185048087 0x54c094805f09fa)) (q (w 0x28c18783d10776 0xa6c02580a080bf 0x13bc01b804104b6 0x6ec053805f09e6) (w 0x5b41dd8153014a 0xde18783d10a46 0x1c403180b90081 0x1dc0a980a50376))) (q (q (w 0x136c18783bb09ba 0xf44291816d006e 0xdc26d8129029e 0xeec0b681bb0086) (w 0x6fc2918153014a 0xc3c1e880090066 0x3f425483d101c2 0x224075400982e6)) (q (w 0x1bc03980bf0a62 0x34c2a383090352 0xde060803e8067 0xfe05c828b0581) (w 0x9c41ca832b0491 0x56408983c68083 0x1522021c1290a32 0x12e0a7819504f6)))) (q (q (q (w 0x17e11683d301d1 0xb0a031c2870321 0xf4c0234071816e 0x642023c1f7016e) (w 0x11e03180470502 0x64c1b181070281 0xe6c0c4814280c7 0x226264837f02ce)) (q (w 0xbc044827b096d 0x11c26784d70992 0x59c2be84d8805f 0x59c06d84c9005e) (w 0x804176402f8992 0x5420084cc8113 0x43400b40a1836a 0x10fc0d640a3843a))) (q (q (w 0x14402040a58826 0x1060608481088e 0x2de0f88271028d 0xbc2000c0010991) (w 0xab205cc33303ca 0xec41cc40bf852a 0x67c26440db8326 0x38e1ae824481c3)) (q (w 0x1322072c2730575 0x52c26440e98292 0x1ae09a806a81d7 0x1322076c16f0991) (w 0x164264404f809e 0x2ee05d84c880b3 0xb32081c20f04a5 0xea4081410d833a))))))) (q (q (q (q (q (q (w 0x3ba087c0770232 0x45c2a340218042 0x22400b40ef822a 0xb1c17c82d50a62) (w 0x45611f81f68113 0x9ac1e7812f0075 0x43201dc29b00ee 0x43603b82fd01a6)) (q (w 0x45e25481710941 0x14e04d805300f5 0xd203dc29701c9 0x4240824035851e) (w 0xc9415080fa8137 0x63c0e240e58332 0x1fc26940fb8356 0xc5c0d0819a820b))) (q (q (w 0x48616280008233 0xa64175805303e9 0xe041ce82bb03fa 0x2ac26382bf0736) (w 0x17c267405384f6 0x47e08f8000825f 0x84a09ac00909a9 0x66c18a81250622)) (q (w 0xf2c26881cd09a6 0x134c08f84c709ae 0x133406684d1039a 0x34426b8047099e) (w 0xbdc05683ec8287 0x1bc00583e48293 0x1ec048809303ea 0x81c26c800b84be)))) (q (q (q (w 0xd2406580af0786 0xac0f4800f0942 0x132c07a8129003e 0x134c05d818b024a) (w 0xc5c1888047099e 0x47c2c184c7062a 0x34426982c7002e 0x133c0e681430292)) (q (w 0x3e09a84d1008e 0x41425483050059 0x3c0688104805b 0x6c1c980c2801f) (w 0xc5c1a881790037 0x11e423a82d70212 0x30400a825909ae 0x3f426384d505fe))) (q (q (w 0x12a403f802d01aa 0x134402384cf039a 0x6c088407b801e 0x134c084831706a2) (w 0x69423c847505ae 0x584027401b8182 0x14c25b40bb80a2 0x2ec074818901c2)) (q (w 0x135c00d802f0996 0x73400484d5002a 0x133c03d825b09a2 0x6e06f800f008e) (w 0xac03b81750941 0x4cc07a84cb003e 0x1ec12d81250622 0x133c007801b098e))))) (q (q (q (q (w 0x54426a401b808e 0xbdc26c833107da 0x5f40af84ca80a7 0x14c00484d507da) (w 0x1ec12d801b05ee 0x74c02384cf001e 0x6e0288570801f 0x7c00d802b022d)) (q (w 0x214092800f01ea 0x1354016825f00ce 0xc4410184cf02c6 0x284265401b89ae) (w 0x134c00a80010066 0xb7c004830309aa 0x131c10184cf001e 0xc0c082402d85ee))) (q (q (w 0x95c0fb402d805a 0x3f426a80670172 0xce00784a9020a 0x19c000806b0ae1) (w 0x133c00782df002a 0x21404c84c70406 0x68c0244015826a 0x12a400a84b70366)) (q (w 0x19a023c3cb001e 0xcc26a828d0216 0xb4023808501fa 0x6e26b800f0036) (w 0x52016c1e30209 0x19c25b84d502c6 0x136401680cd01f2 0x131a00ac4d70036)))) (q (q (q (w 0x3c02c401b8622 0xce17c817a805b 0x2da023c1d701c9 0x49426340418082) (w 0x14e18584c68093 0x131a02cc305098d 0x3b4263406782d2 0xae01584c680f7)) (q (w 0x131a04cc0f3098d 0x3d426340a181e2 0x6c015809c8177 0xd2407384d2813b) (w 0x5da061c3c3030a 0x33c0d640cb864e 0x104c1ab843f0472 0xaec0c681370162))) (q (q (w 0x116c28782730a3a 0x32c2a08405007a 0x14c16d403d86fe 0x1fe042807e80a7) (w 0x52042c2ff0101 0x7840fb40b1816e 0x3c09681d1050a 0x12dc03f84d300ca)) (q (w 0x21400a80b1032a 0x35407b82c509a2 0x19407e84d480cb 0x1fe125814880cb) (w 0x17c267825f0269 0x1e2058c0650952 0x99c226802708d6 0x134c0d2823b039e)))))) (q (q (q (q (q (w 0xe5415d82930072 0x2dc02080c1062e 0x21401282c509a2 0x5403284a90162) (w 0xca012c20509aa 0x1154247800b03b6 0x4ac02280b50112 0x24c04884a100e6)) (q (w 0x7c01582c70996 0x26405d84d300ce 0x6c0a480ad09a2 0x12a4058824b058a) (w 0x81426a801500ca 0xb52005c0250092 0x4fc0a08353072a 0x89c0438036804b))) (q (q (w 0xac08e84ca8057 0x194254800b002a 0x19c041402b8102 0xe629884cb006f) (w 0xf2020c0670141 0xe1408c82c7053a 0x4c0c6841b06fe 0x159c2a181130782)) (q (w 0x22c02084cb0a32 0x2bc2508127003e 0x5401c80c5018e 0x81426a807f0162) (w 0x12a4005802b0592 0x1622009c08100ca 0x15e407784d901f6 0xf840c4818d082e)))) (q (q (q (w 0x1cc03785430926 0x1284093804b096e 0xe406280c7015e 0xac009808f0016) (w 0x19425480150102 0x19c29e401f8162 0x23c036801f0996 0x12a4058802b0026)) (q (w 0xad403e401380ca 0xcc4177851d0646 0x7e00a805906de 0xc1cd826308b9) (w 0x10c06c8383036e 0x31400f84d3058e 0x15402e824b0aa2 0x21c01b84cb0ace))) (q (q (w 0x204015800b0026 0xe03284a9002a 0x134c02c80b903ed 0x63404b80350086) (w 0x132c00181890326 0x17402a8087006e 0x1284015801300a2 0x12dc00580a7015e)) (q (w 0x19425480150096 0x2e02c83308007 0x1362001c003025d 0x540ca851d0552) (w 0x1ac25b824904e2 0x4e032800f0432 0x2a4161822f0941 0x6426583b3014e))))) (q (q (q (q (w 0x135412e851d09b2 0x2402d819504e2 0x1ac25b824901c6 0x541e98013007e) (w 0x133403284a9001e 0x19c0e440098006 0x132c06081b50092 0x132a009c5430282)) (q (w 0x12a40d381b502ae 0x6600184cd00ca 0x7e16d833f05b9 0xd140c4831506c5) (w 0x9c08b402b838e 0x71c01880490942 0x2cc12d856b0312 0x12a400c804b096e))) (q (q (w 0xc266801500ca 0x12840428396804f 0x71c018811b0092 0x12dc05981890272) (w 0x19425480190096 0x242678027002a 0x10c0d885668063 0x132c01ac07702ae)) (q (w 0x51c02481c900ce 0xc5408382dd09a2 0xe6c1ce834d0706 0x17402a8031073e) (w 0x3c0598019004e 0x12a402584b704b6 0xc266801500ca 0x7da013c009099e)))) (q (q (q (w 0x604061822b003a 0xb4402483c30036 0x12a402584b7059e 0x24267801500ca) (w 0x15401a401d8182 0xe6400984cb069a 0x15e40e4818900ce 0x31c024801d06f6)) (q (w 0x2cc12d80c50182 0xf0c00c804b096e 0x133400a80650952 0x7600484cf0006) (w 0xb74120831f0229 0x9c4007801d09a2 0x761e18027028a 0x62417f80490af1))) (q (q (w 0xf0c00a8013004a 0x154426540138166 0x15e40e4818900ce 0x9605983c30092) (w 0x4ec03483550021 0x46c01084a68023 0x6241ca857905b2 0x15401280850022)) (q (w 0x7416284d10026 0xf0c01382770032 0x12a402584b704b6 0xc266801500ca) (w 0x14c2008c009099e 0x104c21f81ad00ae 0xd1c2224013882e 0x36c0d6805d06aa)))))))) (q (q (q (q (q (w 0x214009818f00c6 0xa6c28780290306 0x96c00884d906fe 0x5416980650952) (w 0x242678003099a 0x1d428a80da8027 0x6b421f812b0826 0xdfc12d805d0076)) (q (w 0x6614d850f0306 0x6429880630149 0x143c0c182d30026 0x133c00884d90536) (w 0x12a400184cd0012 0x1452009c01500ca 0xbcc09e81af00ea 0x70c0c4851d04e2))) (q (q (w 0x31c01d84cb00ce 0x12402984d1018a 0x143c0d38183001e 0x4426c829b0166) (w 0x12dc00184cd04b6 0x2426780150096 0xaa00cc0650952 0xb7400f833d0676)) (q (w 0x6406084d105b6 0xc8c0d380b30026 0x136414d81ed0a1e 0x3c02584b70022) (w 0x12a400484cf002a 0x4d400184cd00ca 0x3ac000807a8007 0x1364194831505ba)))) (q (q (q (w 0x13c25080e1013e 0x3c05580af096e 0x133c00a802d0496 0x194254800300be) (w 0xc03d80608003 0x240c485be8013 0x14c03f84d101fe 0x133c016824b001e)) (q (w 0x4d4001801500be 0x19425481210416 0xc02f84cf0496 0xb400082bb057e) (w 0x17c267825f002a 0xc03284a9026a 0x8b41e980708003 0x5f408184cf0526))) (q (q (w 0x4266825d00ee 0x2609a80650952 0x24008c02f0995 0xbe4269800b0013) (w 0x4d400182f7010a 0x16400180088027 0x8a406e40098016 0x660bf80108017)) (q (w 0x12a400180c9000e 0x4d400084cd00ca 0x28c0068018800f 0x11240058007002e) (w 0xc22d842b0812 0xdfc08c82c7011a 0x4c00484d3008e 0x4266825d002a))))) (q (q (q (q (w 0x1e03284a9026a 0x143c01480770829 0xa7c1ab8327049e 0x23400382350546) (w 0x134c163800306fe 0x12a412e80130012 0x4266801500ca 0xc0174007826a)) (q (w 0x75408084ce8017 0x132c03b83d5017e 0x97400782350016 0x12a409a8001099a) (w 0x1200bc01b00ca 0x40426780af0232 0xf540ea809d0942 0x3c1a783550262))) (q (q (w 0x2426980170036 0x1dc09a801504ba 0x1942548001099a 0x114006804c800b) (w 0x128426780af0046 0x7540eb809d0202 0x5c00d8003001e 0x140ac80d70696)) (q (w 0x4c00484d300ee 0x5403284a904ba 0x1609a8001099a 0x85408c854b0065) (w 0x142bb812304a6 0x134c003801700ee 0x12a412e80130012 0x4266801500ca)))) (q (q (q (w 0x160018011026a 0x56a003c00b0995 0x34c110826d03ce 0x61c269400980ee) (w 0x133400281350012 0xf0c03284a90002 0x43415384d28013 0x133412e800909b2)) (q (w 0x12a400281350002 0xc0c087400b80ca 0x4266813504ba 0x3626980650952) (w 0xd8c13e809b0ac9 0xdfc18b81a10652 0x2f422485c2801f 0xabc2158319012a))) (q (w 0xa8c03e82a1001e 0x2c0d581a9001a 0x1c00484d9021a 0x540018013000a) (w 0x4d400084cd04ba 0xb1426880650952 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1885730 : (runProg 5 (evenMask 217) (s1885730,get4 s1885730 0) p1885730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h58 h59 h64 h79 h81 h96 h100 h106 h108 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u15 := (R u79 Z724 79)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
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
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1885730 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u37 Z1911 37),Z3430,(R u1 Z3 1)⟩,⟨Z548,(R u106 Z2356 106),Z3756,Z548⟩,⟨(R u21 Z1078 21),(R u100 Z2676 100),Z4132,(R u21 Z1078 21)⟩,⟨(R u21 Z1456 21),(R u57 Z3111 57),(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩,⟨⟨Z149,Z2020,Z3546,Z149⟩,⟨(R Z695 u142 142),Z2399,(R u81 Z3899 81),(R Z695 u142 142)⟩,⟨(R (R Z1206 u32 32) u56 56),(R u120 Z2793 120),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u96 Z1539 96),(R Z3206 u122 122),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨Z369,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3609,Z369⟩,⟨Z898,(R Z2484 u108 108),Z3954,Z898⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u120 Z2907 120),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R u96 Z1644 96),(R u120 Z3295 120),(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨(R Z481 u42 42),(R u37 Z2278 37),Z3666,(R Z481 u42 42)⟩,⟨Z990,Z2594,Z4026,Z990⟩,⟨(R Z1390 u89 89),(R u121 Z3026 121),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u100 Z1797 100),Z3325,(R u100 Z1797 100),(R u100 Z1797 100)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z1959 37),Z3495,(R u1 Z39 1)⟩,⟨Z567,(R u106 Z2367 106),Z3814,Z567⟩,⟨(R u21 Z1085 21),(R u120 (R u100 Z2685 100) 120),Z4152,(R u21 Z1085 21)⟩,⟨Z1500,(R u121 Z3132 121),Z1500,Z1500⟩⟩,⟨⟨(R Z164 u36 36),(R u120 Z2045 120),Z3551,(R Z164 u36 36)⟩,⟨Z788,(R u79 Z2418 79),(R u81 Z3921 81),Z788⟩,⟨(R u57 Z1239 57),(R (R Z2827 u53 53) u56 56),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1566,Z3231,Z1566,Z1566⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3632,(R u1 Z408 1)⟩,⟨(R Z904 u17 17),Z2541,(R u81 Z3984 81),(R Z904 u17 17)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R u120 Z2911 120),(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨(R u96 Z1657 96),(R u120 Z3304 120),(R u96 Z1657 96),(R u96 Z1657 96)⟩⟩,⟨⟨(R u106 Z504 106),(R u37 Z2287 37),Z3690,(R u106 Z504 106)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z2616 u59 59) u179 179),Z4043,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u96 Z1425 96),(R u121 Z3036 121),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u100 Z1857 100),Z3352,(R u100 Z1857 100),(R u100 Z1857 100)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u37 Z1970 37),Z3505,(R u1 Z90 1)⟩,⟨(R (R Z590 u28 28) u140 140),(R u106 Z2374 106),Z3821,(R (R Z590 u28 28) u140 140)⟩,⟨(R u21 Z1133 21),(R u120 (R u100 Z2692 100) 120),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1517,Z3166,Z1517,Z1517⟩⟩,⟨⟨(R Z271 u5 5),(R u120 (R u100 Z2056 100) 120),Z3559,(R Z271 u5 5)⟩,⟨(R (R Z798 u15 15) u32 32),Z2435,Z3931,(R (R Z798 u15 15) u32 32)⟩,⟨(R u57 Z1251 57),(R u120 Z2837 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩⟩,⟨⟨Z459,(R (R Z2194 u59 59) u171 171),Z3641,Z459⟩,⟨Z944,Z2560,(R u81 Z4002 81),Z944⟩,⟨Z1355,(R u57 Z2926 57),Z1355,Z1355⟩,⟨(R u106 (R u100 Z1749 100) 106),(R u120 (R u96 Z3308 96) 120),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩⟩,⟨⟨Z516,Z2329,Z3697,Z516⟩,⟨(R (R Z1036 u82 82) u83 83),(R (R Z2643 u83 83) u113 113),Z4056,(R (R Z1036 u82 82) u83 83)⟩,⟨(R u96 Z1432 96),(R u121 Z3040 121),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u37 Z1875 37),Z3382,(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1983 u167 167),Z3522,(R u1 Z102 1)⟩,⟨Z671,Z2387,Z3854,Z671⟩,⟨(R Z1154 u151 151),Z2771,(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R Z1521 u32 32),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z1521 u32 32),(R Z1521 u32 32)⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R u57 Z2083 57),Z3602,(R (R Z321 u5 5) u15 15)⟩,⟨(R u96 Z819 96),(R (R Z2456 u64 64) u176 176),Z3943,(R u96 Z819 96)⟩,⟨Z1305,(R u120 Z2886 120),Z1305,Z1305⟩,⟨(R u96 (R u79 Z1589 79) 96),Z3261,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩⟩,⟨⟨Z470,Z2229,Z3651,Z470⟩,⟨Z956,(R (R Z2567 u58 58) u178 178),(R u81 Z4016 81),Z956⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2935 121),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨Z1785,Z3319,Z1785,Z1785⟩⟩,⟨⟨Z528,Z2344,Z3750,Z528⟩,⟨(R u21 Z1046 21),Z2649,Z4064,(R u21 Z1046 21)⟩,⟨(R u96 Z1439 96),(R (R Z3101 u108 108) u122 122),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u37 Z1906 37),Z3417,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u37 Z1913 37),Z3443,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u79 Z557 79),(R u106 Z2361 106),Z3810,(R u79 Z557 79)⟩,⟨(R u21 Z1080 21),(R u120 (R u100 Z2679 100) 120),Z4134,(R u21 Z1080 21)⟩,⟨(R u21 Z1458 21),(R u57 Z3112 57),(R u21 Z1458 21),(R u21 Z1458 21)⟩⟩,⟨⟨Z152,Z2026,Z3547,Z152⟩,⟨Z720,(R Z2408 u15 15),Z3902,Z720⟩,⟨(R u96 Z1225 96),Z2806,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u96 Z1542 96),(R Z3207 u122 122),(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩,⟨⟨(R Z374 u136 136),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3610,(R Z374 u136 136)⟩,⟨Z899,(R Z2486 u108 108),Z3959,Z899⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),(R u120 Z2908 120),(R (R (R Z1336 u82 82) u89 89) u122 122),(R (R (R Z1336 u82 82) u89 89) u122 122)⟩,⟨(R u96 Z1653 96),(R u120 (R u96 Z3299 96) 120),(R u96 Z1653 96),(R u96 Z1653 96)⟩⟩,⟨⟨(R Z484 u42 42),(R u37 Z2281 37),Z3668,(R Z484 u42 42)⟩,⟨Z992,Z2606,Z4032,Z992⟩,⟨(R (R Z1391 u83 83) u89 89),(R u121 Z3027 121),(R (R Z1391 u83 83) u89 89),(R (R Z1391 u83 83) u89 89)⟩,⟨(R u100 Z1799 100),Z3326,(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 Z1960 37),Z3498,(R u1 Z43 1)⟩,⟨Z570,(R u106 Z2368 106),Z3817,Z570⟩,⟨(R u21 Z1130 21),(R u120 Z2686 120),Z4153,(R u21 Z1130 21)⟩,⟨Z1506,(R u121 Z3137 121),Z1506,Z1506⟩⟩,⟨⟨(R u100 Z186 100),(R u120 (R u100 Z2049 100) 120),Z3553,(R u100 Z186 100)⟩,⟨Z790,(R u79 Z2424 79),Z3922,Z790⟩,⟨(R u57 Z1242 57),(R (R Z2828 u53 53) u56 56),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1571,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1571,Z1571⟩⟩,⟨⟨(R u1 Z414 1),Z2170,Z3633,(R u1 Z414 1)⟩,⟨(R Z906 u17 17),Z2547,(R u81 Z3986 81),(R Z906 u17 17)⟩,⟨(R (R Z1340 u82 82) u122 122),(R u57 Z2923 57),(R (R Z1340 u82 82) u122 122),(R (R Z1340 u82 82) u122 122)⟩,⟨(R u96 Z1658 96),(R u120 (R u96 Z3305 96) 120),(R u96 Z1658 96),(R u96 Z1658 96)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R u37 Z2290 37),Z3691,(R (R Z506 u66 66) u73 73)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z2618 u59 59) u179 179),Z4048,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u96 Z1426 96),(R u121 Z3037 121),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R u100 Z1865 100) u108 108),Z3372,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u37 Z1971 37),Z3517,(R u1 Z91 1)⟩,⟨(R (R Z591 u28 28) u140 140),Z2382,Z3823,(R (R Z591 u28 28) u140 140)⟩,⟨(R u21 Z1140 21),(R u100 Z2693 100),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1518,Z3167,Z1518,Z1518⟩⟩,⟨⟨(R Z272 u5 5),Z2064,Z3598,(R Z272 u5 5)⟩,⟨(R u96 (R u79 Z806 79) 96),Z2437,Z3932,(R u96 (R u79 Z806 79) 96)⟩,⟨(R Z1256 u17 17),(R u120 Z2838 120),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R (R Z1578 u15 15) u32 32),Z3258,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩⟩,⟨⟨Z460,(R (R Z2195 u59 59) u171 171),Z3642,Z460⟩,⟨Z945,(R (R Z2562 u58 58) u178 178),(R u81 Z4004 81),Z945⟩,⟨Z1358,(R u57 Z2927 57),Z1358,Z1358⟩,⟨(R u106 (R u100 Z1752 100) 106),(R u120 (R u96 Z3310 96) 120),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩⟩,⟨⟨Z520,Z2332,Z3703,Z520⟩,⟨(R (R Z1037 u82 82) u83 83),(R (R Z2644 u83 83) u113 113),Z4057,(R (R Z1037 u82 82) u83 83)⟩,⟨(R u96 Z1433 96),(R u121 Z3041 121),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u37 Z1879 37),Z3384,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u101 Z1987 101),Z3524,(R u1 Z103 1)⟩,⟨Z688,Z2388,Z3866,Z688⟩,⟨Z1182,(R (R Z2777 u53 53) u56 56),Z1182,Z1182⟩,⟨(R Z1524 u32 32),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z1524 u32 32),(R Z1524 u32 32)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R (R Z2086 u33 33) u42 42),Z3604,(R (R Z322 u5 5) u15 15)⟩,⟨Z894,(R (R Z2458 u64 64) u176 176),Z3944,Z894⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u120 Z2896 120),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R u79 Z1598 79),Z3262,(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩,⟨⟨Z471,Z2230,Z3661,Z471⟩,⟨(R Z959 u17 17),(R (R (R Z2591 u82 82) u113 113) u122 122),Z4018,(R Z959 u17 17)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2937 121),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨(R (R Z1787 u33 33) u36 36),Z3321,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩⟩,⟨⟨Z532,Z2345,Z3752,Z532⟩,⟨(R u21 Z1050 21),Z2651,Z4124,(R u21 Z1050 21)⟩,⟨Z1444,(R (R Z3104 u108 108) u122 122),Z1444,Z1444⟩,⟨(R u37 Z1907 37),Z3424,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u37 Z1914 37),Z3473,(R u1 Z37 1)⟩,⟨Z565,(R u106 Z2362 106),Z3811,Z565⟩,⟨(R u21 Z1081 21),(R u120 Z2680 120),Z4141,(R u21 Z1081 21)⟩,⟨(R u21 Z1462 21),(R u57 Z3117 57),(R u21 Z1462 21),(R u21 Z1462 21)⟩⟩,⟨⟨Z155,(R (R Z2034 u36 36) u56 56),Z3548,Z155⟩,⟨Z723,(R u79 Z2415 79),Z3910,Z723⟩,⟨(R u120 (R u96 Z1226 96) 120),Z2823,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z1545,(R Z3210 u122 122),Z1545,Z1545⟩⟩,⟨⟨(R Z375 u136 136),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3611,(R Z375 u136 136)⟩,⟨Z901,(R Z2487 u108 108),Z3960,Z901⟩,⟨(R (R Z1337 u89 89) u122 122),(R u120 Z2909 120),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R u96 Z1655 96),(R u120 Z3301 120),(R u96 Z1655 96),(R u96 Z1655 96)⟩⟩,⟨⟨(R u106 Z498 106),(R u37 Z2284 37),Z3670,(R u106 Z498 106)⟩,⟨Z995,Z2613,Z4033,Z995⟩,⟨(R (R Z1393 u83 83) u89 89),(R u121 Z3028 121),(R (R Z1393 u83 83) u89 89),(R (R Z1393 u83 83) u89 89)⟩,⟨Z1808,Z3327,Z1808,Z1808⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 Z1961 37),Z3500,(R u1 Z44 1)⟩,⟨(R (R Z588 u28 28) u140 140),(R u106 Z2372 106),Z3818,(R (R Z588 u28 28) u140 140)⟩,⟨(R u21 Z1131 21),(R u100 Z2687 100),Z4167,(R u21 Z1131 21)⟩,⟨Z1507,(R u121 Z3143 121),Z1507,Z1507⟩⟩,⟨⟨(R u100 Z187 100),(R u120 (R u100 Z2054 100) 120),Z3555,(R u100 Z187 100)⟩,⟨Z792,(R u79 Z2427 79),Z3923,Z792⟩,⟨(R u57 Z1245 57),(R (R Z2829 u53 53) u56 56),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z2191 u59 59) u171 171),Z3635,(R u1 Z415 1)⟩,⟨Z941,Z2548,(R u81 Z3998 81),Z941⟩,⟨Z1341,(R u57 Z2924 57),Z1341,Z1341⟩,⟨Z1712,(R u96 Z3306 96),Z1712,Z1712⟩⟩,⟨⟨Z512,(R u37 Z2291 37),Z3692,Z512⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z2641 u113 113),Z4049,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u96 Z1427 96),(R u121 Z3038 121),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u100 Z1867 100),Z3373,(R u100 Z1867 100),(R u100 Z1867 100)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u37 Z1972 37),Z3519,(R u1 Z92 1)⟩,⟨(R (R Z640 u5 5) u15 15),Z2383,Z3824,(R (R Z640 u5 5) u15 15)⟩,⟨(R u21 Z1142 21),Z2753,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1519,Z3178,Z1519,Z1519⟩⟩,⟨⟨Z288,(R u57 Z2076 57),Z3599,Z288⟩,⟨(R u96 (R u79 Z811 79) 96),Z2439,Z3933,(R u96 (R u79 Z811 79) 96)⟩,⟨Z1288,(R u120 Z2840 120),Z1288,Z1288⟩,⟨(R u96 (R u79 Z1585 79) 96),Z3259,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩⟩,⟨⟨Z462,(R Z2217 u108 108),Z3644,Z462⟩,⟨Z946,(R (R Z2563 u58 58) u178 178),(R u81 Z4012 81),Z946⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2928 57),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨Z1765,Z3317,Z1765,Z1765⟩⟩,⟨⟨Z521,Z2333,Z3743,Z521⟩,⟨(R (R Z1038 u82 82) u83 83),(R Z2645 u83 83),Z4058,(R (R Z1038 u82 82) u83 83)⟩,⟨(R u96 Z1437 96),Z3052,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3412,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u101 Z1995 101),Z3525,(R u1 Z104 1)⟩,⟨Z689,Z2390,Z3868,Z689⟩,⟨Z1188,(R u120 Z2790 120),Z1188,Z1188⟩,⟨(R Z1526 u32 32),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z1526 u32 32),(R Z1526 u32 32)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u121 (R u106 Z2093 106) 121),Z3606,(R (R Z326 u5 5) u15 15)⟩,⟨Z896,(R (R Z2460 u64 64) u176 176),Z3945,Z896⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u120 Z2897 120),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R u96 Z1637 96),(R u120 Z3292 120),(R u96 Z1637 96),(R u96 Z1637 96)⟩⟩,⟨⟨Z473,Z2233,Z3663,Z473⟩,⟨(R Z962 u17 17),(R (R (R Z2592 u82 82) u113 113) u122 122),Z4024,(R Z962 u17 17)⟩,⟨(R (R Z1388 u83 83) u89 89),(R u121 Z2940 121),(R (R Z1388 u83 83) u89 89),(R (R Z1388 u83 83) u89 89)⟩,⟨(R (R Z1788 u33 33) u36 36),Z3322,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩,⟨⟨(R Z538 u15 15),Z2349,Z3754,(R Z538 u15 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2656,Z4125,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u21 Z1449 21),Z3105,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 Z1908 37),Z3427,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1958,Z3488,(R u1 Z38 1)⟩,⟨Z566,(R u106 Z2366 106),Z3813,Z566⟩,⟨(R u21 Z1083 21),(R u100 Z2681 100),Z4146,(R u21 Z1083 21)⟩,⟨(R Z1470 u157 157),(R u57 Z3118 57),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨Z158,(R u120 (R u100 Z2043 100) 120),Z3550,Z158⟩,⟨Z777,(R u79 Z2417 79),Z3917,Z777⟩,⟨(R u120 (R u96 Z1228 96) 120),Z2824,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z1553,Z3211,Z1553,Z1553⟩⟩,⟨⟨Z403,(R (R u106 Z2168 106) u122 122),Z3613,Z403⟩,⟨Z903,(R u57 Z2490 57),(R u81 Z3982 81),Z903⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),(R u120 Z2910 120),(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R (R Z1338 u82 82) u89 89) u122 122)⟩,⟨(R u96 Z1656 96),(R u96 Z3303 96),(R u96 Z1656 96),(R u96 Z1656 96)⟩⟩,⟨⟨(R u106 Z501 106),(R u37 Z2285 37),Z3689,(R u106 Z501 106)⟩,⟨Z1001,(R (R Z2615 u59 59) u179 179),Z4034,Z1001⟩,⟨(R u96 Z1421 96),(R u121 Z3029 121),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3328,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u37 Z1969 37),Z3501,(R Z61 u130 130)⟩,⟨(R (R Z589 u28 28) u140 140),(R u106 Z2373 106),Z3820,(R (R Z589 u28 28) u140 140)⟩,⟨(R u21 Z1132 21),(R u120 (R u100 Z2690 100) 120),(R u21 Z1132 21),(R u21 Z1132 21)⟩,⟨Z1510,Z3158,Z1510,Z1510⟩⟩,⟨⟨(R Z270 u5 5),(R u100 Z2055 100),Z3557,(R Z270 u5 5)⟩,⟨Z795,(R u79 Z2428 79),Z3924,Z795⟩,⟨(R u57 Z1248 57),(R (R Z2830 u53 53) u56 56),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z2193 u59 59) u171 171),Z3637,(R u1 Z421 1)⟩,⟨Z943,Z2554,(R u81 Z4000 81),Z943⟩,⟨Z1353,(R u57 Z2925 57),Z1353,Z1353⟩,⟨(R (R (R Z1734 u33 33) u36 36) u42 42),(R u120 Z3307 120),(R (R (R Z1734 u33 33) u36 36) u42 42),(R (R (R Z1734 u33 33) u36 36) u42 42)⟩⟩,⟨⟨Z515,Z2325,Z3694,Z515⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z2642 u83 83) u113 113),Z4055,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u96 Z1431 96),(R u121 Z3039 121),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u37 Z1873 37),Z3376,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u37 Z1974 37),Z3521,(R u1 Z99 1)⟩,⟨(R u79 Z648 79),Z2385,Z3825,(R u79 Z648 79)⟩,⟨(R u21 Z1144 21),Z2770,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1520,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1520,Z1520⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R u57 Z2080 57),Z3601,(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨(R u96 (R u79 Z813 79) 96),Z2450,(R u81 Z3942 81),(R u96 (R u79 Z813 79) 96)⟩,⟨Z1293,(R (R Z2858 u87 87) u117 117),Z1293,Z1293⟩,⟨(R u96 Z1586 96),Z3260,(R u96 Z1586 96),(R u96 Z1586 96)⟩⟩,⟨⟨Z465,(R Z2219 u108 108),Z3645,Z465⟩,⟨Z954,(R (R Z2565 u58 58) u178 178),(R u81 Z4014 81),Z954⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨Z1782,Z3318,Z1782,Z1782⟩⟩,⟨⟨Z522,Z2343,Z3746,Z522⟩,⟨(R (R Z1039 u82 82) u83 83),Z2647,Z4063,(R (R Z1039 u82 82) u83 83)⟩,⟨(R u96 Z1438 96),(R (R Z3099 u108 108) u122 122),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3415,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨Z141,Z2011,Z3545,Z141⟩,⟨(R Z693 u142 142),Z2394,Z3896,(R Z693 u142 142)⟩,⟨Z1194,(R u120 Z2791 120),Z1194,Z1194⟩,⟨(R u96 Z1538 96),(R Z3205 u122 122),(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨(R u79 Z335 79),(R u121 (R u106 Z2096 106) 121),Z3608,(R u79 Z335 79)⟩,⟨Z897,(R (R Z2461 u64 64) u176 176),Z3953,Z897⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 Z2898 120),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u96 Z1643 96),(R u96 Z3294 96),(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨Z476,Z2242,Z3665,Z476⟩,⟨Z989,(R (R Z2593 u82 82) u122 122),Z4025,Z989⟩,⟨(R (R Z1389 u83 83) u89 89),(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122),(R (R Z1389 u83 83) u89 89),(R (R Z1389 u83 83) u89 89)⟩,⟨(R (R Z1789 u33 33) u36 36),Z3323,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩⟩,⟨⟨(R u79 Z544 79),(R Z2354 u42 42),Z3755,(R u79 Z544 79)⟩,⟨(R u21 Z1077 21),Z2662,Z4126,(R u21 Z1077 21)⟩,⟨(R u21 Z1452 21),(R u57 Z3106 57),(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u37 Z1910 37),Z3428,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1885730 ok1885730)
