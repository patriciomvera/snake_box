import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2611247 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925144) (lf 57349) (lf 57349)) (lf 57727649128485) (lf 7969930299079227113608) (lf 132507192058031)) (node (node (lf 900812293645844612) (lf 12080472116) (lf 900812293645844612) (lf 900812293645844612)) (lf 35737416622121) (lf 132506252353743) (lf 17181917422)) (node (node (lf 117110136283283) (lf 16107044971) (lf 117110136283283) (lf 117110136283283)) (lf 1531963) (lf 53332555817045) (lf 3506473)) (node (lf 10738720910) (lf 1153027620096901280) (lf 129757943185604) (lf 3440993))) (node (node (node (lf 2483134469) (lf 131951865233436) (lf 2483134469) (lf 2483134469)) (lf 8560118005452542083208) (lf 6241787981) (lf 111225344864161882050265136)) (node (node (lf 87420906365063) (lf 13422362691) (lf 87420906365063) (lf 87420906365063)) (lf 97318524493969) (lf 14430150867) (lf 3195139)) (node (lf 1261025489527685140) (lf 68723839311925) (lf 139103053766869) (lf 3277117)) (node (lf 53330676293661) (lf 112713432342661) (lf 1908841) (lf 3457393))) (node (node (node (lf 4764803079) (lf 12885426211) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 8707854109071898083468) (lf 1859795)) (node (node (lf 6493974569610265067656) (lf 117661166649416) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855234388183685070992) (lf 121510599237781) (lf 3326221)) (node (lf 51131384569877) (lf 106115557073053) (lf 9298167940976811278492) (lf 3342661)) (node (lf 303139) (lf 118211393167559) (lf 128108608430249) (lf 3506557))) (node (node (node (lf 13745036271621) (lf 116559507521576) (lf 13745036271621) (lf 13745036271621)) (lf 1433647) (lf 62127843434569) (lf 208915598770268)) (node (node (lf 15944596496403) (lf 126458199326806) (lf 15944596496403) (lf 15944596496403)) (lf 103916265447589) (lf 119311441764553) (lf 3440925)) (node (lf 8117288054694580748428) (lf 1432179870104240158) (lf 1585320401457250336) (lf 3391829)) (node (lf 810742502202318980) (lf 12101424440460528091144) (lf 16980517101) (lf 9664659472)))) (node (node (node (node (lf 1204357) (lf 86871887822876) (lf 1204357) (lf 1204357)) (lf 10920940888539839889416) (lf 8560262142083443753096) (lf 16040911055)) (node (node (lf 95117487743109) (lf 12885450816) (lf 95117487743109) (lf 95117487743109)) (lf 62126769446959) (lf 132505178579145) (lf 17249050865)) (node (node (lf 117110136283269) (lf 16912449643) (lf 117110136283269) (lf 117110136283269)) (lf 16845873339) (lf 53332555767885) (lf 3244331)) (node (lf 35736342749213) (lf 581699) (lf 129757942939812) (lf 3539297))) (node (node (node (lf 9463472261) (lf 98966650126366) (lf 9463472261) (lf 9463472261)) (lf 483373) (lf 5167947789) (lf 132507192107217)) (node (node (lf 113810124972175) (lf 14362894422) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849681) (lf 14430134419) (lf 3293443)) (node (lf 1269787) (lf 68723570810925) (lf 139103322218709) (lf 3277119)) (node (lf 53330676293649) (lf 14295867589) (lf 66527500755017) (lf 3252619))) (node (node (node (lf 9597689991) (lf 14362001443) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 6375989319) (lf 991335)) (node (node (lf 7674638256168252850312) (lf 131954818023496) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1532083) (lf 990909030104334484) (lf 3277077)) (node (lf 85837127663781805736230924) (lf 139100905971885) (lf 53332690034719) (lf 3457353)) (node (lf 29139809902597) (lf 118210990497927) (lf 132506789159081) (lf 85771570872336))) (node (node (node (lf 40133852274697) (lf 11275165736) (lf 40133852274697) (lf 40133852274697)) (lf 4228243495) (lf 53331750395977) (lf 1711436585126035516)) (node (node (lf 15944596496389) (lf 14362280022) (lf 15944596496389) (lf 15944596496389)) (lf 828761849185206420) (lf 123159866687688) (lf 3178789)) (node (lf 8117414157133615890572) (lf 35738356260913) (lf 141302345441489) (lf 3539285)) (node (lf 10847144907794593103878) (lf 114912455614661) (lf 132507057627309) (lf 286744)))) (node (node (node (node (lf 1597587) (lf 105563585773596) (lf 1597587) (lf 1597587)) (lf 92919941079177) (lf 1679555) (lf 8855513644349823500462)) (node (node (lf 112711552966797) (lf 117660629778496) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605713) (lf 132505178579089) (lf 17248952513)) (node (lf 954862087049461892) (lf 1548349) (lf 53332555702301) (lf 3359023)) (node (lf 53328528793625) (lf 1859779) (lf 131407277777063) (lf 3309933))) (node (node (node (lf 11074117765) (lf 117658348077086) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 15906513101) (lf 9445818464107210014896)) (node (node (lf 927837190414786694) (lf 15436636262) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751766673) (lf 51132995510293) (lf 3416479)) (node (lf 120407060603027) (lf 106115557187741) (lf 139103322218653) (lf 3440961)) (node (lf 106113677910161) (lf 7822338331541218279556) (lf 66528037642281) (lf 3473785))) (node (node (node (lf 13355835527) (lf 16107044899) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 16040730831) (lf 2072827)) (node (node (lf 1812111379) (lf 123159530176596) (lf 1812111379) (lf 1812111379)) (lf 33538661720085) (lf 5839052823) (lf 3293463)) (node (lf 121506840682651) (lf 9298023808194401697964) (lf 52232909938719) (lf 3195211)) (node (lf 95119098552453) (lf 127008023044231) (lf 1941739) (lf 105562780467216))) (node (node (node (lf 92918464454791) (lf 105565196386356) (lf 92918464454791) (lf 92918464454791)) (lf 11879702695) (lf 62128917192777) (lf 141304224653533)) (node (node (lf 46730922074117) (lf 15772418144) (lf 46730922074117) (lf 46730922074117)) (lf 1507506) (lf 6376087579) (lf 3326245)) (node (lf 52228882882575) (lf 1441187619047702560) (lf 1153045214430691488) (lf 3178845)) (node (lf 15503532199) (lf 114912455614601) (lf 139104127393965) (lf 548888)))) (node (node (node (node (lf 1409359877) (lf 117658213859356) (lf 1409359877) (lf 1409359877)) (lf 97318121808009) (lf 1794243) (lf 62129722695761)) (node (node (lf 25840603766799) (lf 15772155968) (lf 25840603766799) (lf 25840603766799)) (lf 62125695639569) (lf 132506252353681) (lf 141303419248833)) (node (lf 17044108140551) (lf 68723570860085) (lf 105181121517887267174711324) (lf 3424565)) (node (lf 18143888220177) (lf 11953832472922519257092) (lf 1071984270166999206) (lf 3309935))) (node (node (node (lf 13221798021) (lf 10604183582) (lf 13221798021) (lf 13221798021)) (lf 128655344124076) (lf 13758931085) (lf 9445818463007429755056)) (node (node (lf 82209907429036952849072140) (lf 1597560) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132504104607913) (lf 186922681532436) (lf 3383707)) (node (lf 981886983952621714) (lf 139100906021021) (lf 139103053652125) (lf 3547567)) (node (lf 123705863938193) (lf 56630687899719) (lf 15638257865) (lf 3219847))) (node (node (node (lf 13745036271623) (lf 105564391079976) (lf 13745036271623) (lf 13745036271623)) (lf 12684992653) (lf 16040714383) (lf 2056379)) (node (node (lf 12013756563) (lf 131955623329876) (lf 12013756563) (lf 12013756563)) (lf 1387141674136010772) (lf 118761685926086) (lf 3473689)) (node (lf 103914654638229) (lf 9298023808193998979228) (lf 53332690051153) (lf 3342667)) (node (lf 11342749829) (lf 1646665) (lf 68727060930637) (lf 123154966773776))) (node (node (node (lf 110510650499205) (lf 116560312827956) (lf 110510650499205) (lf 110510650499205)) (lf 16040452263) (lf 101553901283135817486237712) (lf 1153060609606779068)) (node (node (lf 46732801122309) (lf 15435915366) (lf 46732801122309) (lf 46732801122309)) (lf 12953526453) (lf 14698569883) (lf 3326247)) (node (lf 87971601793166) (lf 141300197695665) (lf 1892579) (lf 3211615)) (node (lf 15503515783) (lf 119311039013001) (lf 62129856897071) (lf 14362001432))))) (node (node (node (node (node (lf 155653) (lf 16107044888) (lf 155653) (lf 155653)) (lf 57727112224777) (lf 8560226109437932765320) (lf 16175194319)) (node (node (lf 1155085) (lf 131953475846196) (lf 1155085) (lf 1155085)) (lf 26941189333009) (lf 123709085573265) (lf 2097402)) (node (node (lf 99516339626117) (lf 16108052592) (lf 99516339626117) (lf 99516339626117)) (lf 4228358203) (lf 68725987057755) (lf 3522857)) (node (lf 10671571086) (lf 1153027620096835744) (lf 129757943185572) (lf 3473761))) (node (node (node (lf 2483200005) (lf 10469965852) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123400) (lf 7315529805) (lf 13577312605488510795824)) (node (node (lf 96216999387271) (lf 14227767363) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849705) (lf 14698586323) (lf 3227907)) (node (lf 1261021641035644936) (lf 35738221912093) (lf 121510733455517) (lf 3326269)) (node (lf 35736342700049) (lf 14295834821) (lf 66528037642343) (lf 3482023))) (node (node (node (lf 2617434119) (lf 1597475) (lf 2617434119) (lf 2617434119)) (lf 4094009381) (lf 1695823) (lf 1859763)) (node (node (lf 7674566190327676371080) (lf 123158724870216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1482931) (lf 990910679573217476) (lf 3326223)) (node (lf 51131384569869) (lf 139101174472877) (lf 9298154428528259072156) (lf 3342663)) (node (lf 319523) (lf 127007486189767) (lf 16175145161) (lf 3539325))) (node (node (node (lf 22541666164741) (lf 117659019165736) (lf 22541666164741) (lf 22541666164741)) (lf 3288719399) (lf 62128917192783) (lf 208915598770236)) (node (node (lf 29138736029715) (lf 14362173526) (lf 29138736029715) (lf 29138736029715)) (lf 101716973625493) (lf 123709622509769) (lf 3490077)) (node (lf 8117414157133615939732) (lf 1432179870104141854) (lf 1585320401323032608) (lf 3424597)) (node (lf 1368103) (lf 12101532526851584983048) (lf 16175177933) (lf 138548129792016)))) (node (node (node (node (lf 1597573) (lf 10469269532) (lf 1597573) (lf 1597573)) (lf 10920940892388331929608) (lf 745549) (lf 16040911023)) (node (node (lf 95118293082253) (lf 13087801408) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605737) (lf 114912724066449) (lf 17249050849)) (node (node (lf 810733704834072708) (lf 16107110512) (lf 810733704834072708) (lf 810733704834072708)) (lf 12550824091) (lf 68725987057749) (lf 3260715)) (node (lf 53328528793629) (lf 1614019) (lf 1892455) (lf 3178861))) (node (node (node (lf 10000343173) (lf 105563719991326) (lf 10000343173) (lf 10000343173)) (lf 483375) (lf 7315628109) (lf 141303419363561)) (node (node (lf 113811198713999) (lf 15033172035) (lf 113811198713999) (lf 113811198713999)) (lf 106114751766697) (lf 14698569875) (lf 3318163)) (node (lf 87421711769747) (lf 68723570810909) (lf 123709890928797) (lf 3350935)) (node (lf 88521357631633) (lf 117111747289221) (lf 66527500754985) (lf 3408249))) (node (node (node (lf 11208302727) (lf 15033172003) (lf 11208302727) (lf 11208302727)) (lf 7315234829) (lf 7449731143) (lf 991319)) (node (node (lf 7674638256168252833928) (lf 13422755912) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466515) (lf 990910679573102740) (lf 3293461)) (node (lf 88521223397525) (lf 139100905971869) (lf 53332690001999) (lf 3490121)) (node (lf 29140078338053) (lf 127007083520135) (lf 1080992019110232232) (lf 86871082516496))) (node (node (node (lf 40134926016521) (lf 131952670539816) (lf 40134926016521) (lf 40134926016521)) (lf 7449468967) (lf 62127843418185) (lf 141304224768221)) (node (node (lf 29139004497941) (lf 138552827412566) (lf 29139004497941) (lf 29139004497941)) (lf 846776247694688404) (lf 123159866671304) (lf 3195173)) (node (lf 1302559) (lf 35738356260897) (lf 141302345441441) (lf 3359063)) (node (lf 11745435815) (lf 119310502125765) (lf 16980484301) (lf 11274616856)))) (node (node (node (node (lf 106662426886276) (lf 13087506460) (lf 106662426886276) (lf 106662426886276)) (lf 101716705222823) (lf 1794253) (lf 1974385)) (node (node (lf 918828891648401540) (lf 123158187999296) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446957) (lf 132506252353737) (lf 17248821441)) (node (lf 954862087519248516) (lf 35738222026805) (lf 68725987057693) (lf 3211569)) (node (lf 35736342749201) (lf 1613893) (lf 128108608413863) (lf 3342701))) (node (node (node (lf 13221601413) (lf 123155906297886) (lf 13221601413) (lf 13221601413)) (lf 1532077) (lf 14027432077) (lf 8892402629997261095088)) (node (node (lf 927837191354310790) (lf 16107044931) (lf 927837191354310790) (lf 927837191354310790)) (lf 132504104607917) (lf 186923151433796) (lf 3449251)) (node (lf 120409073885339) (lf 139101174472891) (lf 139103053717709) (lf 3473729)) (node (lf 123705863954577) (lf 1630279) (lf 62129453998121) (lf 3506553))) (node (node (node (lf 13356032135) (lf 983075) (lf 13356032135) (lf 13356032135)) (lf 12684992677) (lf 14027448463) (lf 16980599003)) (node (node (lf 1812127763) (lf 126458065109076) (lf 1812127763) (lf 1812127763)) (lf 169328817643556) (lf 1540282755446259734) (lf 3375385)) (node (lf 121506572230805) (lf 9298023808194401697948) (lf 52232641437727) (lf 3244363)) (node (lf 11611218085) (lf 7896134315035445444742) (lf 1958123) (lf 109960827043856))) (node (node (node (lf 110510650499207) (lf 12080144436) (lf 110510650499207) (lf 110510650499207)) (lf 11879702671) (lf 53331750363153) (lf 139104127525053)) (node (node (lf 46732801155093) (lf 131956428636256) (lf 46732801155093) (lf 46732801155093)) (lf 12349489318) (lf 1558297154291458074) (lf 3211559)) (node (lf 52231030431767) (lf 1441187619047604256) (lf 1153045214430625952) (lf 3277149)) (node (lf 127004935774343) (lf 119310502125705) (lf 9298240007368015970476) (lf 1597464)))) (node (node (node (node (lf 2483101701) (lf 123155772080156) (lf 2483101701) (lf 2483101701)) (lf 101716168319113) (lf 1053962173398220994) (lf 62129454063665)) (node (node (lf 25840603750407) (lf 131954281152576) (lf 25840603750407) (lf 25840603750407)) (lf 62126769446929) (lf 8855446076609906966728) (lf 1157563658807279808)) (node (lf 47830836387863) (lf 68723570860061) (lf 123709890978005) (lf 3473717)) (node (lf 35736342732825) (lf 11953868503918561476612) (lf 1044962122311188646) (lf 3342703))) (node (node (node (lf 7231862348606289805445) (lf 138549069316126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 15906611405) (lf 2056419)) (node (node (lf 82209907429036952849072136) (lf 16912449603) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132503030800529) (lf 121510599237843) (lf 3178761)) (node (lf 1286173) (lf 106115557138605) (lf 9298167940976811344076) (lf 3178821)) (node (lf 123708011454621) (lf 47833655336967) (lf 15638257833) (lf 3391869))) (node (node (node (lf 22541666164743) (lf 11274838056) (lf 22541666164743) (lf 22541666164743)) (lf 15906349229) (lf 1071971074416623758) (lf 16846119099)) (node (node (lf 14161240211) (lf 14228062292) (lf 14161240211) (lf 14161240211)) (lf 1387141674136010772) (lf 14497276102) (lf 3490073)) (node (lf 121506840682645) (lf 35738356244511) (lf 53332690051105) (lf 3178833)) (node (lf 12148121765) (lf 44535120453701) (lf 68727060930605) (lf 126453501706256))) (node (node (node (lf 110512261111941) (lf 117659824472116) (lf 110512261111941) (lf 110512261111941)) (lf 16040452239) (lf 123709085573321) (lf 1139548160517701820)) (node (node (lf 83418980840616371454885892) (lf 131956831289446) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12416622761) (lf 16846119067) (lf 3408169)) (node (lf 87971601793166) (lf 141300197695649) (lf 15906660517) (lf 3318163)) (node (lf 1035923583082487942) (lf 128107132035209) (lf 13503516619794991923246) (lf 15033171992))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 983064) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57727649128457) (lf 8560262138234951729288) (lf 16175194287)) (node (node (lf 9887797121270329483268) (lf 12080578612) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695688745) (lf 132505178595473) (lf 2097390)) (node (node (lf 117108525670533) (lf 983147) (lf 117108525670533) (lf 117108525670533)) (lf 4228341787) (lf 53332555816989) (lf 3162411)) (node (lf 1318945) (lf 1153027619828400288) (lf 127558517031076) (lf 3490145))) (node (node (node (lf 4630683653) (lf 138548935098396) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034107016) (lf 6241755205) (lf 13577312605488242360368)) (node (node (lf 113809185431687) (lf 14228676692) (lf 113809185431687) (lf 113809185431687)) (lf 106114751783057) (lf 14295916691) (lf 3252619)) (node (lf 1261025489527685128) (lf 68723839311917) (lf 139103053766813) (lf 3162431)) (node (lf 53328528744465) (lf 117111478853765) (lf 62129454243913) (lf 3506545))) (node (node (node (lf 4764917767) (lf 13422362659) (lf 4764917767) (lf 4764917767)) (lf 3020201997) (lf 6376005711) (lf 1728691)) (node (node (lf 7674638247921714299016) (lf 126457259802696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550840499) (lf 990910679573217428) (lf 3457297)) (node (lf 85835946946058649289785356) (lf 139101174472861) (lf 9298167940976408625308) (lf 3408201)) (node (lf 1351717) (lf 113812943986823) (lf 16175145129) (lf 3383707))) (node (node (node (lf 40133852209157) (lf 123156577386536) (lf 40133852209157) (lf 40133852209157)) (lf 4228259887) (lf 53331750412305) (lf 208915598639164)) (node (node (lf 46730922074131) (lf 15772336214) (lf 46730922074131) (lf 46730922074131)) (lf 846777897163571364) (lf 123709622493385) (lf 3522845)) (node (lf 8117414157133615939724) (lf 1432179320012783646) (lf 141302345474257) (lf 3473749)) (node (lf 56628003282983) (lf 12101532530700077023240) (lf 16175177901) (lf 10469212184)))) (node (node (node (node (lf 1204359) (lf 92369446043676) (lf 1204359) (lf 1204359)) (lf 10920940892388331913224) (lf 12175328519692063703106) (lf 131407143362735)) (node (node (lf 112710479126669) (lf 109964048269376) (lf 112710479126669) (lf 112710479126669)) (lf 26941055115281) (lf 132506252353741) (lf 17249050817)) (node (node (lf 954848892909928580) (lf 138554572243056) (lf 954848892909928580) (lf 954848892909928580)) (lf 16845856923) (lf 53332555767837) (lf 3309867)) (node (lf 18144022437905) (lf 1630403) (lf 61029808136231) (lf 3195245))) (node (node (node (lf 11074084997) (lf 109961766567966) (lf 11074084997) (lf 11074084997)) (lf 876591) (lf 14027432133) (lf 141303419347153)) (node (node (lf 96217938911367) (lf 15033983072) (lf 96217938911367) (lf 96217938911367)) (lf 97318390276241) (lf 8043744303020015894674) (lf 3326211)) (node (lf 102815008792731) (lf 95509714816837451367415836) (lf 139103322218701) (lf 3375425)) (node (lf 106113677910173) (lf 13758931077) (lf 57731273269289) (lf 3424633))) (node (node (node (lf 13355786375) (lf 15435874339) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 6375989263) (lf 843863)) (node (node (lf 1204243) (lf 138551887888456) (lf 1204243) (lf 1204243)) (lf 12550824083) (lf 1761367) (lf 3326229)) (node (lf 88521223397517) (lf 139100905906333) (lf 53332690001951) (lf 3539273)) (node (lf 10773096719422698307588) (lf 127008023109831) (lf 893035) (lf 92368640737296))) (node (node (node (lf 40134926082057) (lf 11275272232) (lf 40134926082057) (lf 40134926082057)) (lf 7449600047) (lf 62128917192781) (lf 139105067180253)) (node (node (lf 46731190542357) (lf 126458870415456) (lf 46731190542357) (lf 46731190542357)) (lf 846777897163456660) (lf 1794139) (lf 3227941)) (node (lf 52231030448159) (lf 35738221944865) (lf 1153045214430691536) (lf 3539287)) (node (lf 127005338443943) (lf 110514274869385) (lf 16980484269) (lf 12080021528)))) (node (node (node (node (lf 1089541) (lf 109961632350236) (lf 1089541) (lf 1089541)) (lf 101716168335497) (lf 1695939) (lf 62129856946257)) (node (node (lf 918828892453707908) (lf 126456722931776) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416572945) (lf 123709085524113) (lf 141304224686305)) (node (lf 17044108140563) (lf 35738222026781) (lf 68725718556749) (lf 3326257)) (node (lf 53328528793617) (lf 46734412161093) (lf 131407143297191) (lf 3162479))) (node (node (node (lf 11074183301) (lf 126454441230366) (lf 11074183301) (lf 11074183301)) (lf 1925293) (lf 14832738501) (lf 9445818464107209818288)) (node (node (lf 1187857) (lf 16107724912) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 1531274456545656852) (lf 3514795)) (node (lf 102815008776339) (lf 103916399665309) (lf 121510330736797) (lf 3506497)) (node (lf 123708011454623) (lf 47834058006599) (lf 66527500509225) (lf 3539321))) (node (node (node (lf 891803995215036551) (lf 16912449571) (lf 891803995215036551) (lf 891803995215036551)) (lf 11611185293) (lf 16040714439) (lf 16980598971)) (node (node (lf 12013707411) (lf 14227955796) (lf 12013707411) (lf 12013707411)) (lf 169328817643540) (lf 118761685926086) (lf 3408153)) (node (lf 103914386186381) (lf 9298023808194401632412) (lf 12913148743045081579550) (lf 3260747)) (node (lf 99517145063557) (lf 8486430125394151096454) (lf 2056427) (lf 116557896908816))) (node (node (node (lf 110512261111943) (lf 13087703092) (lf 110512261111943) (lf 110512261111943)) (lf 16040468655) (lf 62127843385361) (lf 1153060609606910172)) (node (node (lf 29139004465157) (lf 15033368672) (lf 29139004465157) (lf 29139004465157)) (lf 1507494) (lf 16846135515) (lf 3227943)) (node (lf 86441664234464075638292494) (lf 1441187618913386528) (lf 1153045214162190496) (lf 3293533)) (node (lf 11745419399) (lf 128106595147913) (lf 1957999) (lf 13422362648)))) (node (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123428) (lf 1679437) (lf 13577312605488510992464)) (node (node (lf 43433863667727) (lf 12885884992) (lf 43433863667727) (lf 43433863667727)) (lf 91882494582086001678942224) (lf 8855446076609906933904) (lf 3162371)) (node (lf 47830433718279) (lf 35738221977645) (lf 139103322218715) (lf 3506485)) (node (lf 53328528777241) (lf 117111747322053) (lf 1071984270166769830) (lf 3408241))) (node (node (node (lf 1105927) (lf 11274616867) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 14832738445) (lf 2056403)) (node (node (lf 82209907429036952849055752) (lf 16913031292) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132504104607889) (lf 119311307530389) (lf 3211529)) (node (lf 33537050976269) (lf 106115557138589) (lf 8265136760400524181660) (lf 3227973)) (node (lf 123708011454609) (lf 98531217785703672605851654) (lf 132506789404873) (lf 3416479))) (node (node (node (lf 40133852209159) (lf 13087604776) (lf 40133852209159) (lf 40133852209159)) (lf 15906218125) (lf 1712209) (lf 2072701)) (node (node (lf 945853788618653843) (lf 138552693194836) (lf 945853788618653843) (lf 945853788618653843)) (lf 101716973740197) (lf 14430126278) (lf 3522841)) (node (lf 121508719763613) (lf 35738356146207) (lf 1585320401457348688) (lf 3293521)) (node (lf 11611185285) (lf 44535120437257) (lf 13429734148749316948012) (lf 9664552976))) (node (node (node (lf 110512261177481) (lf 123157382692916) (lf 110512261177481) (lf 110512261177481)) (lf 1071953480082833550) (lf 132505178595529) (lf 1153060608667254972)) (node (node (lf 99516339626131) (lf 15436021862) (lf 99516339626131) (lf 99516339626131)) (lf 12953526441) (lf 1126020867820241050) (lf 3424553)) (node (lf 10738720922) (lf 869298094524989600) (lf 15637979301) (lf 3375457)) (node (lf 1384489) (lf 128107668906121) (lf 16175194343) (lf 15435874328))))) (node (node (node (node (node (lf 1106053) (lf 16912449560) (lf 1106053) (lf 1106053)) (lf 10920940892388331929636) (lf 8560262142083443769480) (lf 132507191861423)) (node (node (lf 86321394720901) (lf 138550545711156) (lf 86321394720901) (lf 86321394720901)) (lf 35737416622097) (lf 123709085556937) (lf 2048238)) (node (node (lf 117110136348821) (lf 1925240) (lf 117110136348821) (lf 117110136348821)) (lf 12685107355) (lf 68725718605909) (lf 3195179)) (node (lf 18144022470681) (lf 565315) (lf 129757540286628) (lf 3514795))) (node (node (node (lf 4630814725) (lf 92369580261406) (lf 4630814725) (lf 4630814725)) (lf 385069) (lf 7315497029) (lf 13577312604388730732592)) (node (node (lf 96217938927759) (lf 14362001475) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607919) (lf 14698602707) (lf 3260675)) (node (lf 1261025489527668744) (lf 68723839311901) (lf 123709890928845) (lf 3211583)) (node (lf 53330676293657) (lf 13490495621) (lf 62129454243881) (lf 3539313))) (node (node (node (lf 4765048839) (lf 14227767331) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 7449747535) (lf 137454121795762)) (node (node (lf 7674638256168252850316) (lf 13422649416) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12148170899) (lf 972894631594852500) (lf 3522833)) (node (lf 85837127663781805736280084) (lf 103915996946589) (lf 53332690034775) (lf 3424585)) (node (lf 29140078370853) (lf 127008023060679) (lf 15638012073) (lf 9663873040))) (node (node (node (lf 22541666230281) (lf 126455112319016) (lf 22541666230281) (lf 22541666230281)) (lf 3288719375) (lf 62127843434513) (lf 1711436585126035516)) (node (node (lf 46732801122323) (lf 131955757547606) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163571348) (lf 119311374647496) (lf 3522847)) (node (lf 8117414155484147122316) (lf 1581121) (lf 141302345474209) (lf 3490133)) (node (lf 56627600613383) (lf 12101532530700077006856) (lf 139104396091597) (lf 10603446296)))) (node (node (node (node (lf 1597575) (lf 98966515908636) (lf 1597575) (lf 1597575)) (lf 101716168335525) (lf 1695949) (lf 16040714415)) (node (node (lf 112710479093893) (lf 116561118134336) (lf 112710479093893) (lf 112710479093893)) (lf 62125695672361) (lf 123709085556881) (lf 17248952545)) (node (node (lf 954862087519248530) (lf 16912449656) (lf 954862087519248530) (lf 954862087519248530)) (lf 1126003273486450842) (lf 68725987057741) (lf 3326251)) (node (lf 35736342749209) (lf 1728707) (lf 131407277777095) (lf 3244397))) (node (node (node (lf 13221568645) (lf 116558836432926) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318609442) (lf 14832771277) (lf 9445818464107210014928)) (node (node (lf 113810124955783) (lf 15435874371) (lf 113810124955783) (lf 113810124955783)) (lf 132503030833321) (lf 1744981) (lf 3350935)) (node (lf 120407194837147) (lf 106115557187765) (lf 123709890863261) (lf 3408193)) (node (lf 123705863954589) (lf 14295801989) (lf 66528037642313) (lf 3449251))) (node (node (node (lf 11208351879) (lf 1925155) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 14027448519) (lf 25233924200)) (node (node (lf 1543675923) (lf 117661971955796) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 52232641372183) (lf 3277079)) (node (lf 103914654638235) (lf 7084401006900703232156) (lf 53332689936415) (lf 3162443)) (node (lf 10773132750418740527108) (lf 127007486173319) (lf 909419) (lf 98965710602256))) (node (node (node (lf 79791760605864921497911300) (lf 138549740404776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 91277957943850287122137102) (lf 53331750395921) (lf 139105067180221)) (node (node (lf 29138736029701) (lf 15033262176) (lf 29138736029701) (lf 29138736029701)) (lf 12349489318) (lf 6376104027) (lf 3309861)) (node (lf 52228882915351) (lf 1441187619047702576) (lf 1013430876934635680) (lf 3359067)) (node (lf 11342766215) (lf 119311039013063) (lf 15906480301) (lf 12885426200)))) (node (node (node (node (lf 872488965) (lf 116558702215196) (lf 872488965) (lf 872488965)) (lf 101716705222821) (lf 1794255) (lf 62129856716849)) (node (node (lf 1171471) (lf 12885778496) (lf 1171471) (lf 1171471)) (lf 62126769446953) (lf 132505178546321) (lf 141304224686273)) (node (lf 47830433718291) (lf 68723839311931) (lf 68725718556701) (lf 3391797)) (node (lf 53330676293663) (lf 46734143692805) (lf 1071984270166999238) (lf 3285391))) (node (node (node (lf 13221666949) (lf 131951999451166) (lf 13221666949) (lf 13221666949)) (lf 1532079) (lf 15906480325) (lf 9445818464106941382832)) (node (node (lf 82209907356971112272592904) (lf 983107) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 106114751733905) (lf 186923151433748) (lf 3547567)) (node (lf 981886983818403986) (lf 139100906021045) (lf 139103053717661) (lf 3522881)) (node (lf 106113677893777) (lf 56630151028807) (lf 16175145191) (lf 3187075))) (node (node (node (lf 1122313) (lf 98967321215016) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 13893165199) (lf 2056411)) (node (node (lf 14161191059) (lf 15772319828) (lf 14161191059) (lf 14161191059)) (lf 169328347742228) (lf 14497276114) (lf 3424537)) (node (lf 121506572230797) (lf 9298010295745849426076) (lf 1843297) (lf 3293515)) (node (lf 12148088997) (lf 8486466157489704943750) (lf 1941613) (lf 117657408552976))) (node (node (node (lf 92918464454789) (lf 109963242962996) (lf 92918464454789) (lf 92918464454789)) (lf 11745419407) (lf 62128917192721) (lf 1153060609606910140)) (node (node (lf 46732801187861) (lf 138553498501216) (lf 46732801187861) (lf 46732801187861)) (lf 1458342) (lf 14832853147) (lf 3309863)) (node (lf 86441664369572614550765582) (lf 141300197728441) (lf 9445746396616225063072) (lf 3342685)) (node (lf 15503581351) (lf 119310502109321) (lf 62129856897103) (lf 14227767320)))) (node (node (node (node (lf 1409392645) (lf 10469859356) (lf 1409392645) (lf 1409392645)) (lf 8560081976655523119240) (lf 5436448837) (lf 13577312605488510992432)) (node (node (lf 9961593105863934074886) (lf 138551351017536) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 106114751783081) (lf 8855446076609772716176) (lf 3187075)) (node (lf 10256777031044682629126) (lf 35738221977629) (lf 123709890977949) (lf 3522869)) (node (lf 53328528777233) (lf 13758963909) (lf 1071983720075411622) (lf 3441009))) (node (node (node (lf 1543577607) (lf 12080021539) (lf 1543577607) (lf 1543577607)) (lf 4094042157) (lf 15906480269) (lf 2056371)) (node (node (lf 97316511015053) (lf 116561655005256) (lf 97316511015053) (lf 97316511015053)) (lf 8855301943827497320616) (lf 121510599237829) (lf 3293449)) (node (lf 51129237020685) (lf 139101174472885) (lf 9298167940976811344028) (lf 3293509)) (node (lf 1008911880453062800) (lf 98531217821735768159698950) (lf 132506789404841) (lf 3441021))) (node (node (node (lf 40134925950983) (lf 109962437656616) (lf 40134925950983) (lf 40134925950983)) (lf 8707709976289488437388) (lf 53331750412361) (lf 68726792364093)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (lf 99517816152213) (lf 123709622509781) (lf 3391773)) (node (lf 6936696433977169445004) (lf 1432179870104240174) (lf 1585320401457348640) (lf 3342673)) (node (lf 12148056197) (lf 12101532530700077023300) (lf 13429788191944845393964) (lf 131951059927056))) (node (node (node (lf 756683911430455428) (lf 126455917625396) (lf 756683911430455428) (lf 756683911430455428)) (lf 1450033) (lf 114912858284177) (lf 17181917422)) (node (node (lf 117108525670547) (lf 138553901154406) (lf 117108525670547) (lf 117108525670547)) (lf 105565532881064) (lf 1810525) (lf 3457321)) (node (lf 87971601793166) (lf 1153027620096901296) (lf 15906414757) (lf 3408225)) (node (lf 26940786647049) (lf 8560262142083443769540) (lf 132507192058063) (lf 876568))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x244636b87af0f01 0x15da489c2c305e1 0x1dac26949158d26 0x1ae609286d30d72) (w 0x153426949178a9a 0x246e07982d49233 0x1eea48ec7c50ed5 0x24863bf891f8f7a)) (q (w 0x1662491c55f0cc2 0x29406249258c86 0x19fa493c41b012a 0x178433a49298c7a) (w 0x5a418381389257 0x18f4262492d82c2 0x24c63288674925f 0x24ce175821b05cd))) (q (q (w 0x131a49ac3c109b5 0x24e60848937874a 0x246249dc0eb05a9 0x1ef436f49198236) (w 0x194434686788dbf 0x20e40da889c927b 0x1ebc370493f91ea 0x1ef439746e18e32)) (q (w 0x250e3dc87509283 0x24f24a2c6510cf1 0x1f143be4947867e 0x1c663d787189293) (w 0x1524a5c5a30c49 0x1a3444e494d8792 0x1a024a8c90f129f 0x1ef43b049538bfa)))) (q (q (q (w 0x1daa4abc77f12ab 0x7c42cd476b9292 0x166a4acc3c71293 0x1e1c3c2495b878e) (w 0x15844aec7350f0b 0x25864a0871692bf 0x258e358871705ad 0x1d8a4b2c3c709b1)) (q (w 0xe7426149678f5e 0x25ae328867692d3 0x25124b6c3c909b5 0xaac11c496f8d16) (w 0xe761ce84ca92e3 0x25ce27f85d70cf5 0x1b4233ec5e10cf9 0x1ad437146ab8d56))) (q (q (w 0x1c343bd87568d6b 0x8e2368c22f081a 0x4a371c5d30c0a 0x1abc38749758792) (w 0x1ef43d5470f845e 0xb2c17849778e2e 0x25ee1a5867892f3 0x1c5a4bec5370989)) (q (w 0x22e4009497f8f7a 0x26063c3871c9173 0x255c2b149838ece 0x261e0f582f4930b) (w 0x25d24c4c7870ecd 0x1ebc3d64975871a 0xbca4c6c7311317 0x1c34117498f8c8a))))) (q (q (q (q (w 0x25ee298897a8e1b 0x2646255813109f9 0x1efa4c9c5130291 0x265616a87198e32) (w 0x144c19589978cca 0x1efa4cdc0eb1333 0x1c64332499d8f5e 0x19924d0c2db133f)) (q (w 0x14d41ce49a38a26 0x269e1d184c6934b 0x16024d4c96105a9 0x18ca4d5c42d0862) (w 0x25043dd49ad8bc6 0x26c638c82d2935f 0x26ce37e87af0e61 0x16124dac9a906e9))) (q (q (w 0x196c32349b78746 0x26ee4cf82d29373 0x26524dec02d136d 0x26fe262866501be) (w 0xf7a4e0c1970fcd 0x7142c149c38726 0x271e3d78746938b 0x272e1f289c98f02)) (q (w 0x194433f49cd8ac2 0x274603587c6939f 0x1438487a90d45 0x175c1c9858093a7) (w 0x161412b85f293ab 0x95c11249d78b02 0x8e24ecc5f304a2 0x1ebc37e49db8692)))) (q (q (q (w 0x13224eec79f0dfb 0xcdc4ed49df89fe 0x27862eb866293b7 0x1eee35887bb0cc9) (w 0x158c4f1c9210cc9 0x279e19082d293cb 0x12ca4f4c2c305d1 0x9442c149eb92ae)) (q (w 0x4bc29284fc93db 0x27c62f5858093df 0x8e24f9c5eb0b05 0x1ab24fac339069a) (w 0xb1c06e46ad8d5e 0x27de32b86468d5f 0x27e635887610965 0x196c4fdc2c90c8d))) (q (q (w 0x1cec1cc49fd894e 0x10343a789ff8d3e 0x280e16482389403 0x191a502c1c50b09) (w 0x3dc25b4a078ca6 0xe4c2c24a098a1a 0x248649085629417 0x19824abc9570abd)) (q (w 0x12dc3b186b30f7e 0xb544b083708d67 0x258607984b68ec7 0x106a506c4710ac5) (w 0x18dc318844f0bd2 0x278c2af4a0f871a 0x18dc128862e9423 0x28563b5855e9427)))))) (q (q (q (q (q (w 0x198a50bc6590471 0x28661908375135e 0x1d2a48bc11b122d 0x1adc36e474b8f0e) (w 0x203a50dc1270dbb 0x259c3df4a1d81da 0xe4c33084b5143f 0x28862c185850bae)) (q (w 0x288e190899f1235 0x1a8e35286a30009 0x1622352c1c51441 0x9c41bf4a25838a) (w 0x28a62eb8660944f 0x492515c12d02f9 0x129c4dc4a2d80ce 0x28be21386609373))) (q (q (w 0x1772518c27f06e5 0x10343a7869f0f16 0x7dc50182f09467 0x28de06f84b4946b) (w 0x1c0a51cc2c305c9 0x28ee10587038d6e 0xf9251ec1ed0471 0x1b451fc4710b66)) (q (w 0x290e09681649483 0x1c7a522c0f305ad 0x1da452286b78d6e 0x274e4e9822e8e3f) (w 0x282a523c9c90ac5 0x288c42b4a49838a 0x1d8425b4a4b90b2 0x293e3bf8a4d8d62)))) (q (q (q (w 0x8ba528c47107bd 0x1b41f147098e12 0x1d4e3a9840c94a7 0x8e252ac32f0471) (w 0x19a252bc347066a 0x1e8c3d04a59935e 0x13f252dc7830f43 0x160a52ec657025e)) (q (w 0x1ef436a4a5f8bde 0x258c36a47bd8e2e 0x298612982e692c7 0x1b643a4c7a30e91) (w 0x28760798a1c94c7 0x1f4a532ca63024d 0x1f32533c47108ee 0x28fa534c06d00d2))) (q (q (w 0x158a51fc06d14ca 0x29ae0938a659222 0x12e2536c5ed0b05 0x255436a4a6f8726) (w 0x1a7c34e800494e3 0x29ce095817c8d3f 0x1bfa53ac50d096d 0x29de36c86ff8f46)) (q (w 0x1a7600289ff0d39 0x285a4ffc19d0abd 0x1eec3974a178baa 0x48253dc37514f3) (w 0x12da53ec4b714e2 0x7045224a7f94e2 0x2a0e32b86869503 0x106a48bc191122d))))) (q (q (q (q (w 0x1ebc36b4a85825e 0x484543c7310daf 0x2a2e164830e9513 0x1d861ba89410ec1) (w 0x16124a0c4a109ad 0x2a1c0924a8d875e 0x96c1848354951f 0x27de25589f69523)) (q (w 0x58a549c0ef024d 0x22c0634a958256 0x1ac438b82d4952f 0x1c5e4c082d48d63) (w 0x2a6609089818db6 0x158225dc4bb0c8d 0x4923b5c4d30ed6 0x38c0904a6394c6))) (q (q (w 0x2a7615a80c69537 0x132a54fc7bb0da9 0xe8c2044aa1875e 0x2a961d184c29547) (w 0x1322553c1c505a5 0xb2c3234aa981be 0x4ac06e4aab894a 0x2ab625282cb01fe)) (q (w 0x1e22557c1f110b1 0x1c7416a4a1b9436 0x2ace4ae85629563 0x32406084330935) (w 0x2ade0978162956b 0x14344c2c9851411 0xcac07b89969573 0xc3418586469577)))) (q (q (q (w 0x176c1948662861b 0x1c5e38b8766957b 0x155420689430ef1 0xc1e18383508aab) (w 0x2c21a8c6590d0d 0xa541ba476784ee 0x250e19d8a548ef3 0xd6252ac1df05d1)) (q (w 0x15ca1a9c3530466 0x198a1acc4ff030a 0x115c5424abf932a 0x2a161c6818102fa) (w 0xdd2560ca8906e9 0x2aea561c3270336 0x287c3324abb8a2e 0x2b1628b8a1f896e))) (q (q (w 0x2b1e31b84310c61 0x49a564c2770165 0x1b42d9820b14ee 0x2b36036820a9597) (w 0xa944a14acf8b66 0x12da568c3850702 0x2b560768ad38a2e 0x32256bc47507c9)) (q (w 0x15e42cd4ad9814e 0x2b76305823895b7 0xe0413a824f0581 0x129c26a4adf870a) (w 0x2b8e25484d895c3 0x2b9603680670fa5 0x2b9e19883410471 0xbca562c0ed1589))))))) (q (q (q (q (q (q (w 0x9540b44ae980a6 0x2bb62bc859895d7 0xbc23cfc7af0f3d 0xcac16c47af8c8a) (w 0xa9c573838095df 0x12042ba4af1870a 0x2bd628f857095e7 0x1d1a57bc3b30b3d)) (q (w 0x1e7e31387478f3e 0x2be6035847507ce 0x1eb257dc2710709 0x4b418747ad933a) (w 0x250626f8940933b 0x231257ec6930d05 0x161a57fc5b50b56 0x178433b4b018bae))) (q (q (w 0x2c16026859a9607 0xb92583c5790b3d 0xe4c1f34b098c86 0x2c3623a83e69617) (w 0x252587c64305d1 0x1ab40024b11887e 0x2c4e12885868d5b 0x250a58ac06b07cd)) (q (w 0x2bec1774b17854e 0x2c6632588ea95f7 0x32258dc0a70301 0x170c31c4b1d8142) (w 0x8dc1aa4b1f8926 0x2c862fa868086ab 0x101a591c27905dd 0x29841744b258796)))) (q (q (q (w 0x2c9e2fa868694c3 0x2ca614b82950fbd 0x1cda595c3090c8d 0x2a422d47378e72) (w 0x2cb650b868088b7 0x2cbe025804f0181 0x2cc600680070219 0xcce1a183330471)) (q (w 0xd5a599c0f715a5 0x1a021abc231046e 0x15e42cb4b358c7e 0x1f4414c889a966f) (w 0x1b9e39c86e69673 0x285a59dc98d06e5 0x2cf634286830c0a 0x2cfe47f83271039))) (q (q (w 0x2d062da85b11191 0x2c5e1c28b170701 0x1a0a5a1c63b0b0d 0x13c5644b45942e) (w 0x1d9e02787669593 0x18421ebc38d07ad 0xe341ea46118ba6 0xf4e1c683d287ab)) (q (w 0xec2256c38f0959 0x138c49a43b18716 0x17ce2e885f2926b 0x244a548c66f1521) (w 0x17342ef4b4785f2 0x17762e685dc8bbf 0xe6a0f4c1c303d1 0xe1c1cc439b870e))))) (q (q (q (q (w 0xefe1c483be8733 0x17ea1dec3890779 0x7040e645fb8b9e 0x73e0e081ce839b) (w 0x283a5a4c4e312d9 0x17444ec4235846a 0x27660d78a848ba3 0x249a507c29915f1)) (q (w 0x1aa40024927801e 0x1a8635080048d53 0x8ba002c6a70009 0x1c1c11746a78e0a) (w 0x8be385822e8e0b 0x1032137c71104dd 0x1d4420647078e9e 0x1c463aa840c8e17))) (q (q (w 0x10323a7c7570819 0x1dbc279440d8eb2 0x9be3e2826e89e7 0x1b12279c7c509e5) (w 0x1e1c36d46c58f46 0x1b9639c86e48db7 0x1c92363c7390d8d 0x1edc3ca47258f6e)) (q (w 0x1a9e3db86a68e73 0x1baa383c7b70e0d 0x1ee43c646eb8f72 0x1a863dc86a08ea3) (w 0x1c2a382c7b90e09 0x1ea4376470b8f72 0x1bd63d486f48ddb 0x1239ec7a90e79)))) (q (q (q (w 0x1e5c11740058f2e 0x1c463cb8710845f 0x1b2a35fc77b0d7d 0x1dec39f46cb8ef6) (w 0x1d563bd875c8e7f 0x1aa23abc77b0ee9 0x1dec3a746a98ef6 0x1b0e39586c28e9f)) (q (w 0x1be2378c72b0de1 0x1cac36646f98e56 0x1c8e39587228d9b 0x1c52360c72b0d81) (w 0x105400947158e56 0xe3e1c78012882b 0x4a1c5c38b0025 0xe34009472b9086))) (q (q (w 0xe461c88012871b 0x4a208c4110025 0x217400944198832 0x1d7645280128eb3) (w 0x4a3b7c88b0025 0x22d40094775917a 0x1e1e45480128ef7 0x4a3c6c8b10025)) (q (w 0x22b400947958fe6 0x1e8e43a80128f2f 0x106a009c8130025 0x2c20d40118022) (w 0x3e007841a8017 0x283a20dca3505e9 0x1c49347a98b66 0x1ee658086688f6f)))))) (q (q (q (q (q (w 0x1f1624985c31545 0x2c00780111171 0x123431747f3920e 0xb1c174462f8bc6) (w 0x26341b8481383ae 0x154c2a8874e9087 0x7560ea82e88aa3 0x24922a9c4810ad9)) (q (w 0x166242ec5fd0b7e 0x15e443ac5fd03e2 0x2774313488b8b8a 0xa640338477041a) (w 0x22a60d38a0c914b 0x12d2456c47107cd 0x1434076812714e2 0x22d652383e69163))) (q (q (w 0x22f60f281e713a5 0x81a493c6510d05 0x8e24e9c1c503c6 0x10324eec2b1054a) (w 0x49a507c46308da 0x25cc3134a3581d2 0x15242af49738ac6 0x29c6162899c948f)) (q (w 0x187a542c29706e9 0x81a551c5cd0b9e 0x27ba57cc1c30382 0x1e9a4f7c653094e) (w 0x12a406e4b4b8dba 0x3f409582c7169b 0x241c4ee87e0969f 0x47c00286ce920f)))) (q (q (q (w 0x1d3c3c885de8d9f 0x193c37f87b096a3 0x2d5628084b296a7 0x8ae1b0822b06c5) (w 0x4821b0c501148d 0x157a1b1c0e5022a 0x8bc3904b57949e 0x2840c04721865a)) (q (w 0x2d6e346892696b3 0x252002c0050d91 0xf0426a40958872 0x25a629989688d93) (w 0x2c00780110edd 0x1e3404380ca96bb 0xf241f783f30fb6 0x1e40654b5f878e))) (q (q (w 0x1cc58e4b61810e 0x19ec27f84b6963b 0x2d96236856296c7 0x2d9e02d81190249) (w 0x277a5b4c06d0249 0xf1c40e49df81be 0x6b43e54b6b902a 0x142c2b14b6d836e)) (q (w 0x1734331890896df 0x2dce2458b6096e3 0xecc1e38a411199 0x41c27084c496eb) (w 0xc6e18d866496ef 0x2c765b08b1d1171 0x49a5bcc3870965 0xb0c1754b7b81be))))) (q (q (q (q (w 0x2dfe344892696fb 0x1d6e23c87070eb5 0x2e0616182f905cd 0x2e0e25084e109ad) (w 0x2cf25c2c689139d 0x1a4417c837f0676 0x2e1e2e686608677 0x199211fc23f0cd1)) (q (w 0x1407d4b89862e 0x18c0788126800b 0x2e3636e87b49717 0x8225c7c5fd0c6d) (w 0x38428c4b9180da 0x1c44351877301ca 0x1a3444d40e18ea6 0x1a4444f4b938d12))) (q (q (w 0x5da5c9cb93121a 0x193a0bbc26504ce 0x17f43424267971a 0x2e561e38596971b) (w 0x13225cbc5fd0b7a 0x1b41f24b998942 0x2dde2508b769737 0xe2a5cec0cf0009)) (q (w 0x1b40934b9f8072 0xc5c1ad83709743 0x2e9623983e69747 0x8fa5d3c0e5096d) (w 0x17f434d423f8482 0x25925d4c6830d0e 0x193a5d5c4a109c2 0x29dc1064bad8f62)))) (q (q (q (w 0x1d2c3d94baf824e 0x2ece2fe859c9763 0x132209cc1ad0271 0x193a5dac4a1020e) (w 0x2d725dbc375131a 0xecc26d48999132 0x2ee61ae837296bb 0x31a5ddc603139d)) (q (w 0xe325dec0a9090a 0x108c3304bbf8022 0x2cf415983829783 0x4925e1c691035a) (w 0xa2c3864bc59222 0x7dc2cc4bc78502 0xacc59e4bc98c02 0x1e1a19dc6910676))) (q (q (w 0x2394008800b001e 0x15844e483e691cb 0x2c760d58b1c9393 0x2f2e5c489af1745) (w 0x165a5e6c72906c9 0xf1c2fe84dd0c82 0x18ec3434bcf8b7a 0x2f4e193882297a3)) (q (w 0x13525eac3c909b1 0x2f661e48bd78942 0x158a5edc4a109b9 0x2dec5cc49cb9396) (w 0x27243c483930dba 0x1cc41b849c98ac2 0x2a1c0934b7b8dae 0x14e429287f297bb)))))))) (q (q (q (q (q (q (q (w 0x2f8632a867a97bf 0xf9a5f1c6911679 0x2cb25f2c6d90e92 0x2cb634882b3054e) (w 0x2f9e19e81071701 0xe0a5f4c6ff0419 0x1fca5f5c2bd0362 0x19da5f6c47d0912)) (q (w 0x2e2c35146778caa 0x2e7a5b3cb6706c6 0x18ec2cc4bef801e 0x2fce53b812497e3) (w 0x11543434bf58416 0x2fe6227849a97ef 0x158a5fdc50b0abd 0x144c2af446f88de))) (q (q (w 0xacc153823897fb 0x2ffe1d984dc854f 0x49c600c9110ac1 0x1374320859a9807) (w 0x301e1e884d8980b 0x4e08381090025 0x2efe1e083c9177d 0x240c008800f0ef5)) (q (w 0x3026080838c8ef7 0xdd2605c4a11271 0x296619285db14b2 0xbaa606c3c709b5) (w 0x4040094c0f858a 0x101c01783fe8027 0x304608084c6880f 0x5a2609c4a9071d)))) (q (q (q (w 0x18143404c15811a 0x179c2998930982f 0xaa405380c68bcf 0x306607688189263) (w 0x2e9260dc0a10181 0x11242b04ba580d2 0x2ee260ec45f07be 0x2de44514c1f850e)) (q (w 0x308e39f87909843 0x309e2ee8c258732 0xe241c383df1141 0x32401480c69853) (w 0x30ae14883748053 0x157a616c54f0ac1 0x16fc43a4c2f82e6 0x30c6190866290eb))) (q (q (w 0x14fe2a284130a7d 0x15822a2c7850f65 0x15d2619c1a508e6 0x1a5433a4c3588f6) (w 0x2cb62fe8b2c986f 0x2c1261cc5d70b11 0x178c31c4b058096 0x30f62a285609877)) (q (w 0x157c3bf89551665 0x16540fd4b338a16 0x273a61fc05304f2 0x1b045074c418d1a) (w 0x310e25484d68d83 0x296e3128a5b0ac5 0x311642f85a910cd 0x19a2587cb0f0b09))))) (q (q (q (q (w 0x22c06549219242 0x31262d7886a988f 0x158255cc1a11571 0x160a625c1970a9a) (w 0x42452a4c4d8af2 0x314607e8758989f 0xbba629c3a30995 0x2cd60fb860b166a)) (q (w 0x24f262ac1e305e9 0xdfa62bc3450a6e 0x12842614c5984a2 0x2a962728aa498b7) (w 0x2c32629c4e518a5 0x9c40fd4b0d80d2 0x317e249863898bb 0xdd2628c10318a1))) (q (q (w 0x3186192823f847e 0x191a631c4ef096d 0xdc2624c658af2 0x6744584c678986) (w 0x31a60ce85629163 0x1a12635c50b16f1 0x138c2b64c6d8c0a 0xe942654c6f8926)) (q (w 0x16bc5284c71820a 0x15ca639c3870712 0xf0c2cb4c758932 0x24b263cc60918ef) (w 0x2ec41f14c7b811e 0x31fe301868498fb 0xf8a640c0f705a9 0x320e1c383890b6a)))) (q (q (q (w 0x167a642c25703c1 0x2ec43274c878c12 0x1b42da8c831913 0x322e29b867a9907) (w 0x305a646c6ed0399 0x1b840a34c8f8ca2 0x10d426346e185aa 0x65c2af4c91898a)) (q (w 0x32560dd85729927 0xb5a64bc5270995 0xc8448d4c998d6e 0xe1c07984b89937) (w 0x327e0348124993b 0x3222650c0df05a9 0xb52639cc730b5e 0x13844b44c89863e))) (q (q (w 0x11f420449698942 0x15e40f9859a9947 0x32744514ca58796 0x32a631e84d6994f) (w 0x19da655c4a50989 0x9742f946778bc2 0x32be25289a6995b 0x1a12658c5790b09)) (q (w 0xe8c1ff4cb388a2 0xa6c23a8624996b 0x32e612d85f2996f 0x189265dc4a709ad) (w 0x32fe2fa8cbd852e 0x1244660c08d0195 0x331623e86369987 0x331e31c84510c61)))))) (q (q (q (q (q (w 0xf0423e85c31969 0x181e3038630996b 0x157a318c1a106e1 0xe8c62d4cc98a9a) (w 0x332e320858098b7 0x1602666c65115f9 0x32163208585190a 0x19442f086890ce9)) (q (w 0x333e0f882f48ceb 0xbca668c5290985 0x26341ba4cd383e2 0x33563d5864e931b) (w 0x1a0a650c3211941 0x25aa66bc6510d16 0x1bd40f4496b98b2 0x336612a81e098b3))) (q (q (w 0x4c6255813101b9 0x336e17d81d713d1 0xbda641cc830fe1 0x1a445c64cdd8c8a) (w 0x337e32488af171b 0x13fc45d894710e5 0x22ac6108c6b193a 0x138427189551146)) (q (w 0x16c432788a10f56 0x192c45387f11906 0x333a4a3ccdf1166 0x251c42d8c2185fa) (w 0x329a4a3c649115e 0x22ac3d584df12aa 0x229c2d78c730c9e 0x2b6a653c7f10c96)))) (q (q (q (w 0x329c45083c70b82 0x22bc0f8864b114e 0xbec1794ca78c92 0x7c465388730586) (w 0x166a653c649115e 0x15e42dc82eb13a6 0xc4406f88730586 0x69c5db84b9193a)) (q (w 0x228c455870312aa 0x138c1e387b50f56 0xa5c450864f09c2 0x329c42d8c830b62) (w 0x22bc32588a7070e 0x1fc44a388890c92 0x274e1908370928f 0x22cc641888b10b5))) (q (q (w 0x329e32488af128e 0x22cc6538bcf1141 0x192445388af128e 0x1e420048b38c96) (w 0x2c008875c928f 0x29c23aec8d7001e 0xaa411c8a1714ae 0xf4460948d7856a)) (q (w 0xb92609c4db09ae 0x25c2172c1d7058a 0x1341eb429f853e 0x25c61ff840908aa) (w 0x2522653c03903c1 0x11fc22d4ccf8af2 0x27060d389c088b7 0x2f8611c89f517c1))))) (q (q (q (q (w 0x193a66fc50b13f1 0x443ca4ce18b5e 0x2006400800b001e 0x1abe25281010d5d) (w 0x338e23d8487001d 0x33962d485af11f5 0x3cc410853711b1 0x2c3bd4ce781d6)) (q (w 0x14d4291877b9206 0x268e19589a29207 0x33a623981950ac1 0x1dc0e882ad043d) (w 0x33ae2f7858683a3 0x1842667c5bb199d 0x2bea13dc27b08b2 0x7044f34afb8c7e))) (q (q (w 0x33b6216863293cf 0x482677c3b309a5 0x25545694b7b96f6 0x11c44e54cf18daa) (w 0x33d61c9858899e7 0x70e0e081c31721 0x21320eac10903a9 0x2d4c0e14b918c92)) (q (w 0x2d4e2708c0a8387 0x2e42605c64b10a5 0xbec16182f303e2 0x6241b84cf790a6) (w 0x2bb60fb8aec8313 0x212267cc2670241 0x21342bc864b172e 0x21442da88450b56)))) (q (q (q (w 0x214c67b883d0b62 0x21445e78b9099f7 0x2d1c4298841052e 0x302c4248cf7107a) (w 0x2be43f481c3108a 0x214c32787b50e06 0x33de67d8cf7107a 0x2be267dc067024d)) (q (w 0x1caa57cc5b1052e 0x1cae005800f0022 0x269a67ec1db14d9 0x34062508cff89c2) (w 0x19ea681c5fd139d 0x2edc27f85d70622 0x11dc0d485630c4e 0x15e45ca4d058536))) (q (q (w 0x341e21b83b0972b 0x3426343863d09b9 0x158a685c50b096d 0x6640934d0d88e6) (w 0x166422a83d29a1f 0x33dc4f3883e9a23 0x14d4291872a93cf 0xe8c264472b909e)) (q (w 0x252668889489a27 0x3312664c1911991 0xecc6674cc58c06 0x345634a892a9a23) (w 0x132268bc50916c9 0x18141994d198c7a 0x3476164899c9a37 0x12da68fc2c9053d))))))) (q (q (q (q (q (q (w 0x3cc5408d219306 0x34963e186649a47 0x2562693c50b132d 0x30344244d298af2) (w 0x33844294d2b9816 0xe601c83b09a5b 0x2822697c60b15d9 0x2152698c71d1312)) (q (w 0x33fc4224d33924e 0x2e462fe8b9099ff 0x1a024bbc9770c9d 0x70a5c8c8531722) (w 0x211441e81c38b6a 0x19244268b9710ea 0x18ec4298c0b1092 0x1fa243ac7e91722))) (q (q (w 0x33dc41f850b1a46 0x34a441e4b919a66 0x34b42d085b1108a 0x21244bf87ab0c9e) (w 0x213443a88511816 0x33fa691c8530c92 0x2e4442384a10386 0x2e464298c0b1092)) (q (w 0x7c41bf8d1f05dd 0x37c5c8883d05fa 0xb4c16b88410622 0x19244268d2313ce) (w 0x33dc41f81c1109e 0x270a427c8531a66 0x21145cc84710b5e 0xecc1e683c70e56)))) (q (q (q (w 0x214c6058849199e 0x213e42787e88e57 0x270e60584d71091 0x19244228d2b1099) (w 0x279c4bf87ab19c2 0x214c699887510a2 0x270c31e8afc9723 0x213c4258b911082)) (q (w 0x2a042d789769387 0x138c3f48847108a 0x213c42589c309be 0x302c424887510a2) (w 0x213e67b883f10a6 0x16bc426888b10a1 0x21d6429864f0c92 0x1a2442089e710a9))) (q (q (w 0x21d43da86b70d22 0x213c42981c3107a 0x1924395884c92ef 0x2a0442387b30e96) (w 0xb5c075880b01be 0x20f443a87b50d6e 0x20fc0e088530386 0x25dc428884b19ee)) (q (w 0x1adc540884709be 0x70c41e88750f6a 0x20fc4298c0b1092 0x20f20e0c7e919ee) (w 0x34a4428884115f2 0x168442a86890d1a 0x213425b864f0a16 0x192437f89890f56))))) (q (q (q (q (w 0x2a0438d871d12fe 0x1fa4425884701e6 0x70442284e309c2 0x20fc4298c0b1092) (w 0x21120e0c84f19ee 0x193c43a85a112b2 0x19244bf884d0f56 0x128442387e91502)) (q (w 0x212467b883f0c82 0x212426b88531816 0x2d8238dc1c11816 0x34aa395c1b9092a) (w 0x214c324884d0382 0x21140e187e88383 0x214c38d883d0382 0x70e21f8cac8383))) (q (q (w 0x340a38dcc9d0fe1 0x138462d47e98d12 0x1f1627287c49017 0x34a241ec4e11969) (w 0x64c60f483f8b76 0x211617c8b169083 0x2f62423c5cd16a1 0xa4c52c484989c2)) (q (w 0x127c207849c9097 0x43c0048112893b 0x44e28a8bc0821f 0x127e436807d0fc1) (w 0x213643680751171 0x213e28085090819 0x3112428c01117dd 0x27443fa485395fe)))) (q (q (q (w 0x16c104485595ca 0x70434e487583ce 0x256634589ce8d3b 0x1e424bbc68f18e9) (w 0x10d401c47918eaa 0x15cc24984e68073 0x193447e49c38ae2 0x30224f3c64b13a3)) (q (w 0x129c26e4a598212 0x103428384b29503 0x2b960e086ad0d3a 0x255428a8a2f0965) (w 0x9ac2fd4af9923e 0x2d4611e81ce962f 0x20225c8c60b0d0d 0x1f220cfc7cb033e))) (q (q (w 0x62e0cf818b032a 0x67e2cf85d315b9 0x1f2e23b84731191 0x2b76246852f0ae5) (w 0x2f06131826b0c49 0x211a5ecc2fd19a5 0x2fbe30e86250482 0x30aa604c3250cc9)) (q (w 0x13426d4c0b8346 0x30ae1e38ae0983f 0xef24a3c3a5128d 0x19042644c458e86) (w 0x46c0c7812498b7 0x1584210855e98eb 0x22f60e088bc993b 0x1a8234fc1c10d3d)))))) (q (q (q (q (q (w 0x70435646a18382 0x1a8e0e086a28d5b 0x1c32354c1c10d51 0x704387470d8382) (w 0x1c260e087088e1f 0x1c12353c1c10d4d 0x70411747058382 0x1b3e0e086ce845f)) (q (w 0x2f1a368c1c10da1 0x7043904bc78382 0x2d9e0e08b668e43 0x12070c1c101c1) (w 0x7045ce40058382 0x2e7622f86d08383 0x1d62656c64910cd 0x1c443b94cb581fe))) (q (q (w 0x1dce2dc8b948e23 0xa463ad82910da1 0x15e40f885bb0b31 0x233423987e2972b) (w 0xbcc0f5823899ef 0x18ca67fc63f0caa 0x1aea68fc257049a 0x189235dc06f0d3e)) (q (w 0x14045ab4d2388e2 0x3c3cb4d298a8e 0x1e5e47880110016 0x2002478c6ad0819) (w 0x2ff2400c5390a4a 0x6dc1c14bfd8342 0x34b64c5864e9a57 0x3102699c5e10c71)))) (q (q (q (w 0x6644044d1b9a36 0x96c0b44d35831a 0xf5426d4d3784ba 0x9441c14d399826) (w 0x8dc1a74d3b84b6 0xbec51c434f8462 0x7cc1e8859a9473 0x152c2a387529a7b)) (q (w 0xbc40f58a029a7f 0xc7c6404a0385ea 0x23c61ca88f09903 0x752649c50b1925) (w 0x190c18741d585f6 0x78c57b4d418c76 0x326664c87b495ef 0xf4a6a1c1e30b3d))) (q (q (w 0x16dc2cc4d45809a 0x166402985969a8f 0x352e1e884dc9a93 0x1b426a6c0f30245) (w 0x71467a4d4f8bb6 0x3546033820a99eb 0x3112585c06d1615 0x329c2c04c458d5a)) (q (w 0x27141034ca78b06 0x175434349c583c6 0x2cec32745d38ba6 0x14a42508c668bab) (w 0x354e16182ee9677 0x3556189831d0e1d 0x1b426abc50b1445 0x69c1b94d59864a))))) (q (q (q (q (w 0x357637687089ab7 0x8326afc5070cc1 0x1c3c3cd4d6180da 0x358e02983d48f37) (w 0xdd26b2c5f90da1 0x71416d4d6785a2 0x35ae07986b09ad3 0x8326b6cbdd06e9)) (q (w 0xf526b7c3751366 0xc4416a4d7180a2 0x35d6353878a9ae7 0xdd26bbc6a9178d) (w 0x10942b14d79978e 0x1c4a6bdc46907ce 0xa74032805d0d42 0x35fe271856e9afb))) (q (q (w 0xf9a6c0cba70d9d 0x12542b74d8380da 0x45c08e86ac9b0b 0x36260e482089b0f) (w 0x274a6c5c2fb1225 0x144c4ff49d3834e 0x3636215861c93ff 0xf7a6c7c5090ac5)) (q (w 0x602224c4450892 0x4145504d918ece 0xfd41f685889543 0x365611e82d29b27) (w 0x193a237c50f08dd 0x119436848439086 0x13426e4d979082 0x366e35b8c809b33)))) (q (q (q (w 0x7ea6cec0f90d45 0xbdc0c0804f04ee 0x1a3c3424d9f835e 0x7a26d1c5fd1b43) (w 0x98e104820d04c6 0xbda6d2c0670419 0x89c0f44da78586 0x36a630e8900844f)) (q (w 0x36ae0d681bb1065 0x82a6d6c2970415 0x5e26d7c20916a2 0xd0459e4db1825a) (w 0xffa5e1cbc31b67 0x81a6dac5bd0926 0xc5c3314db7839e 0x36ee14b8aa29b73))) (q (q (w 0x201a6decc590e11 0x7e42cd4dbf96b6 0x64011820c9b83 0x1bce37982629b87) (w 0xb6a6e2c2830e11 0x1526e3c1c7063a 0x9ac31040558142 0x2cda310c2850416)) (q (w 0x1c226e4c5b70bfa 0x1d4a6e5c28f050a 0x37126e6c5150a0e 0x14c440a428d851a) (w 0x170c2c44dc59186 0xc641694dcf8bc2 0xd6c1ae87089ba3 0x103437c81e89ba7))))))))) (q (q (q (q (q (q (q (q (w 0x1a720f4c3b50772 0xed625b84b9084a 0x7ea37cc6930ae5 0xc446b44dd5809e) (w 0x373c1298b3c9ad3 0x33626ebc6511606 0x37662c38cd98062 0x376e346868b1125)) (q (w 0x351e2bc85fd1a8d 0xe661cc873f0ddd 0x160239fc31112e5 0x182c4ac4ddd8c76) (w 0x377e2db858092b3 0x378643f8d471105 0x189a6f1c5ed03c1 0x78c6a34de5852e))) (q (q (w 0x377e2bc8dde9bcf 0x1eda11cc5d30471 0x174c20d47b78ba6 0x27d62e989f48837) (w 0x275a52bc5d314ad 0x174c4a149d78ba6 0x2b9e2e98ae69287 0x21124ecc5d313b1)) (q (w 0x174c19948458ba6 0x276e2e989da8667 0x2a568c5d315a1 0x174c4ee400b8ba6) (w 0x3e2e9800e93bb 0xa9a008c5d30021 0x174c57842a78ba6 0x2efe2e98bbe95e3)))) (q (q (q (w 0x235a14fc5d3053d 0x174c67148d78ba6 0x2f862e98be099c7 0x28f2428c5d310a1) (w 0x174c68d4a3d8ba6 0x280e2e98a029a37 0x24222e9c5d319fd 0x91c0e74cff970e)) (q (w 0x37ae12485dc9bd3 0x1e8a422c6991089 0x443ba4ded8016 0x226c0d688208eeb) (w 0x2f661618bd89bdf 0x37b6008800f1bd9 0x17140e985e50b05 0x1ee61c987b89be3))) (q (q (w 0x17140e985e50b11 0x37d631f86829be7 0x1d626fbc29f06f9 0xe126fcc00b0022) (w 0x2bc0c04dfb853e 0x1f9c07988289bfb 0x3806043803a9bff 0x2c3a701c3210cd1)) (q (w 0x32c2587c1d70b8e 0x3c3ba4cb18b76 0xc7438647758016 0x3cc43e4e058626) (w 0x68c3e44e078ff6 0x375e3448dd69c13 0x382e40180f31105 0x28743f280f70fd9))))) (q (q (q (q (w 0x38362fa8684943b 0x28e24a2c9f51289 0x75c6584a3983ae 0xe041988dfa9c1f) (w 0x302708c6931bf7 0x1a2c4a24e13814e 0x38561cb84b8928b 0x384270bc0590249)) (q (w 0xabc11c4e1985fa 0x4b411c4e1b8546 0x27d40b481630116 0x38660dd8e1882c7) (w 0x1fba6fbc12d1bed 0x2d1c4434dbf9b7e 0xed601383b49c3b 0x1e5270fc4310805))) (q (q (w 0x1e563f280fd0206 0x3886345868f1219 0x388e24985c90c6d 0xed625c83b505ad) (w 0x37e24a2c9591289 0x17e43124959801e 0x334e1618cd29bf3 0x388a712c39707c5)) (q (w 0x25c615c85c912e2 0x1ab2478c39711e1 0x2802711c0e501e2 0x16ec1104e27870e) (w 0x12042b94e2983e6 0x2bc634c8af09c57 0x37da716ca2b0471 0x17846ee4df795ce)))) (q (q (q (w 0xf7a6eec92b0b8a 0xa9c1c14e2f8842 0x208c07688049c63 0x16240e1803a9c67) (w 0x38de66989e69c6b 0x1b4271cc27b02fd 0x38dc4424e3b8476 0x74c5364e378c96)) (q (w 0x38dc17d88849c7b 0x18042cc4e378c96 0x38fe28f87f28c03 0x3906241848f0fe5) (w 0x29c611c8a1714e1 0x17045c8860b17e1 0x6a46864bf183da 0x38cc0cd8a7c9a1b))) (q (q (w 0x1f82721c8051046 0x29b411c4e458192 0x9c44ed82e51612 0xdf2110c221044a) (w 0x2c1471442e5836e 0x38a639b87a69613 0x341a110c1d70441 0x341e2c28583006e)) (q (w 0x353a723c50b14f9 0x14bc0084d4f8bb2 0x29743f94e498a3e 0x1fcc30786869c97) (w 0x492726c64514ba 0x6ec6fd4be597ca 0x393e30487f29bf7 0x162271fc52f1c7d)))))) (q (q (q (q (q (w 0xf5a728c5e3073e 0x394e2028409089e 0x30e272acd870819 0x68c3f04c398726) (w 0x60413d86869caf 0x7641d385889cb3 0x27b410f4e5b8b8e 0x3514164823903a6)) (q (w 0x2e54304860b05ee 0x333c2bc85bb03e2 0x100a4f6c4cd13ce 0x144057800f073e) (w 0x38b272ec8b9109a 0x115c2f783d717e2 0xe9c72d840313b2 0x7f472e800700f6))) (q (q (w 0x4ac09781810b8e 0x1fca4ecc1af02fa 0x276423d8bf1890e 0x27660d7817d025e) (w 0x20e408d818f1531 0x208c4f689d91cb7 0x20140798a230a2e 0x192c4878321099a)) (q (w 0x19044eb49d99c6e 0x23d46ab880493db 0x276471b864b121e 0x39763de812093b3) (w 0x3202574cae90719 0x141c36849839306 0x30844f34e5f8a2a 0x27664ec864b113a)))) (q (q (q (w 0x158a6bacd750bb9 0x255a730c1a508ee 0x255e504850d033a 0x2012646cc8d1ba5) (w 0x179431a4e638c96 0x1a8c6e94e658c06 0x1a414d8d6c9ccf 0x195c3414e698346)) (q (w 0x15da736c7f31cd7 0x6343f04e6f891a 0x39ce24486389ce3 0x39b26fdc2fd1bf5) (w 0x15c42ba842f1966 0x2f741b84e6d836a 0x39d60c7812097bb 0x320273bc11b1531))) (q (q (w 0x6ec7084e7992fe 0x39ee23b86249c23 0xed64bf89550769 0x6a473ec29b06e5) (w 0x3a0632182f09cff 0x2802652c5c71949 0x12e425b80030a12 0x1fca1dac955076a)) (q (w 0x322500c67b0bd6 0xc740e64e838152 0x39fa742c2d505ae 0x257e23b81a912be) (w 0xf8c23580651ca9 0x12e43b2874907be 0x23d2478c11711e2 0x395632589d90d16))))) (q (q (q (q (w 0x15643d08b2717dd 0x48453e86d90a12 0x38dc07988b70cba 0x398c0d385470a96) (w 0x1a244858651129e 0x3a1e32589d91caa 0x1a8c25b801b0e3d 0x345c5f78d3f0ab2)) (q (w 0x1b543bf879d024e 0x3cc4ec865d076a 0x17d42a3854b1c6e 0x47426788f10d0e) (w 0x1a244858e87022e 0x152c2a381a70ca2 0x22dc4ec894f1caa 0x38dc73180f30c96))) (q (q (w 0x1c7e1498374876b 0xa7c6fb85d31515 0x6b41be89870556 0x2474677429f85fa) (w 0x4844f386d3199e 0x25442e9c0f3034e 0x6c52248f18cba 0x49c2b08a0f1b0e)) (q (w 0x255436e86b70efe 0x3cc69488b70ed2 0x19142f58e4a929f 0x2e5417b85810c12) (w 0x279c0f885790b76 0x12e425b839309fe 0x69c344890b129e 0x20e44ab882301e6)))) (q (q (q (w 0xa7a4a7c8f10236 0x20e44a7889d068a 0x255c41188f10236 0x38dc73183b51caa) (w 0x1fca14fc64b13b2 0x110c20643b58be2 0x253e30589ce91e3 0x27624abcd211901)) (q (w 0x181a14fc29f124e 0xce619c89f51c36 0xce433b8e1b198d 0x174a19cc5c50bc2) (w 0xf922e9c11b0a9a 0x46c73a460788e6 0x2fbe4fa867893b3 0x28b2663c7a11a45))) (q (q (w 0x69467d4a2d834a 0x83437a8dca99df 0x9e417a426384c6 0x34865ad88968deb) (w 0x48a694c99d0471 0x94c0f04df78f7a 0x2b605682389c6f 0x192c4a8c951124d)) (q (w 0x378c2c24e4b8cba 0x19744a84de38b02 0xe9c0ef858492a3 0x214423e86389cab) (w 0x160432982a7073e 0x2d0442f42a78b06 0x19dc31d82a69ceb 0x3102153c5e11606))))))) (q (q (q (q (q (q (w 0x166233bc3330c16 0x16c442b4c418c16 0x16c447d4e879106 0x7646584e8990ce) (w 0x9d45764e8b874e 0x1da436e8cee9d1b 0x3a4608d88389d1f 0x34a617b81f71a51)) (q (w 0xb6a153c5c3054d 0x28f46204e938f7a 0xe7c4f84a3d8472 0x31062de88ca93e3) (w 0x31da56cc2a915b1 0x347411c4c778bfe 0x323e64789f49a3b 0x3a5634486511605))) (q (q (w 0x160a74bcd0313cd 0x3a5a74ccca7049a 0x21541f14e978d12 0x31362db8c4c9d37) (w 0xdba74ec47f0185 0x17b468e4e9f8e5e 0x16c0924d1d8cf6 0x69c0368c029d43)) (q (w 0x28fe0d38a3e9d47 0xbda752c5d71bc9 0x66c6b64ea783ee 0xa247024d6d80da) (w 0xb24099830e9d53 0x17ac11c87f30267 0x1602755c67b0bda 0x149429c858310a2)))) (q (q (q (w 0x6843b046718ce2 0x3aaa3b0ca09063e 0x21463288d2f13ea 0x1fcc755c6090d0d) (w 0x3ab632885250a72 0x249c63c867110a1 0x208c46585790b72 0x3a5c48582970ec2)) (q (w 0x19c6725888510da 0x31661ae8c591ba5 0x3592428cc7910a1 0x2342204d658bee) (w 0x17ac1cf85390916 0x19c633889e69d5f 0x19c4758ccd711e9 0x20e45c88d1c8ce3))) (q (q (w 0x37943d287851896 0x3ab4328867b0bae 0x133c5604de59c96 0xa5c0d38a3f1d46) (w 0x2e444fa4eb388e2 0x11c432885b31bca 0xa5c3b088230ce2 0x22144368e971216)) (q (w 0x19c64f38eb11c96 0x12b23b0c703159d 0x27ec18780db09f2 0x17c10540db8592) (w 0xce0198094861f 0x75204ac4e31855 0x137c59d41d58586 0x2cee17d8cd289f3))))) (q (q (q (q (w 0x2eea615c5c31ca1 0x6cc4bb4bbb8d16 0x36ee2d88dba99a7 0x1a7263bc5bd18ed) (w 0xe246224387870e 0x29c652b8a708d3b 0x323a578c1bb15e1 0x17346a74c458d12)) (q (w 0x353e3498e6c991f 0x7a26b2c5cf1ac9 0x18fc72641e98776 0x2f0e3488bc29bcb) (w 0x34720f4c38903d1 0x38f411c438993ea 0x34761c4863b0caa 0x39360d18069024d))) (q (q (w 0x31e452e83b51479 0x3ab432186450592 0x1684756867b05ee 0x24140f8829f0ca2) (w 0x392c18f88230622 0x17ac30787f2876b 0x544097867b0712 0x194434381810306)) (q (w 0xed4411868704f6 0x20e43288311063e 0xbda1dace4b0ba6 0x32941c68e518596) (w 0x32960f88ccf1d16 0x9ec41181ab0301 0x186c34387e11572 0xed465289b50536)))) (q (q (q (w 0x242c32885d31072 0x24140d3829f16fe 0xed640288f51c96 0x19c41da85571d61) (w 0x18fc17b43b5910a 0x208c7568d1c8c37 0x242c2388ab91a5e 0x242a4dac5a10fd2)) (q (w 0x23f42d28ab996fe 0x392c14f8885136a 0x232c33888f5120a 0x3ac21daccd7076a) (w 0x19c41da88390ba6 0xed644288051c96 0x19d4344833917bd 0x8e432a80da8673))) (q (q (w 0x15e47538cfd13b6 0x26d62dc85d38586 0x38b2652c2490c3d 0x78c17b4b1b9636) (w 0x121c23d800a99fb 0x39b653785809a3b 0x12bc26689b513cd 0x182422d49b5876a)) (q (w 0x26d64da88ca88b7 0x276a428c57910a1 0x13fc4f3896f129e 0x19444bd8e4b1c86) (w 0x25be47a83b50d16 0x28fa4bdc19b0241 0x11c44028ea3099e 0x3ac44da8ab91c96)))))) (q (q (q (q (q (w 0x1e6e3cd85fa9c87 0x1e840f488470c41 0x1b641ca82430dfe 0x152c2a38be5175e) (w 0x1b40908a3f1596 0x16cc0d38ea31d66 0x19744028471052e 0x2ae472588b7120a)) (q (w 0x390c4b78e43136a 0xcdc607439590da 0x15e45368d07147a 0x16842d288fd03ae) (w 0x26d41ec8395053e 0xed448284af1572 0xed61628a3c872b 0x100a310c12f02f9))) (q (q (w 0x8e24b7c12500ae 0x279c2bc80db1722 0xd2c32884af099a 0x38cc1a58b7d03b6) (w 0x19c6338839501be 0x19445818c6d13b5 0x2a474e49b58d12 0x1fac076880c94db)) (q (w 0xe9c03a838a9573 0x88658788130442 0x204e3fe80ed1039 0xe5444280f31009) (w 0xa4c144870e9607 0x88417d8670961f 0xe5406f88cb1606 0x2414338829f0b42)))) (q (q (q (w 0xe5419c8e328443 0xed417543398ce2 0x2c0c0eb8e330696 0x169447e85791c7a) (w 0x37c11083391216 0x19c414f85a1072a 0x16ac4354221920a 0x312473a429f8b46)) (q (w 0x10b41d843399682 0x16c4480434b87d2 0x11ec2b7439590d2 0x8863258220876b) (w 0xfa670d82351479 0x3c008800b0721 0x2c0e1648a3c8ce3 0x168c4624be58c86))) (q (q (w 0x19c3f04c0f9192 0x45c72e82d69893 0x27ec25187f298db 0x19446978c790472) (w 0xe8c4db858104ae 0x236c2bc85b913e2 0x13bc0f44e1b8442 0x22a46bd8ea31782)) (q (w 0x16cc51f84711596 0x1e243f4890b052e 0x1b6436e87490f42 0x386c465806d024e) (w 0x21b47588905034e 0x12944be4e1b900a 0x1cc02a4e4381fe 0x482725c1f90796))))) (q (q (q (q (w 0x46c2b08e5d9222 0x19dc49e4e758a9a 0x1b42388c028cef 0x386e70d8950927b) (w 0xebc54680350995 0x286e0368a1a9d17 0x16d4133c267024d 0x1ab45074e9780da)) (q (w 0x3a8e1898bc69d3b 0xdca756c1f70471 0x5a2754c3711d52 0x602759c087020a) (w 0x16e44db4eb58152 0xea42c34eb78af2 0x42c2624eb98bd6 0x128c5558ebb98ce))) (q (q (w 0x71475b4ebd8ca6 0x386e3258e1a9d7f 0x208a760c22111b5 0x14dc44e8ec39912) (w 0x1a1c52e8e4e9d8b 0x3ae46f24e4f8be2 0xc7c4118e4f0472 0x19ec16b82d5038a)) (q (w 0x186c32186450592 0x46c41c889d05ee 0x2e441c44de583e2 0x2f32764c6511d8f) (w 0x3b247614bcd845e 0x20e468889189d87 0x484369891d1d86 0x3b1444e81a71bca)))) (q (q (q (w 0x1fca369ce1b1d82 0x1b4a688c5210a66 0x3aac68846d39ae6 0x1704274466b8cd6) (w 0x9443f9821f1d7a 0x7c472785f104ae 0x17042748eba9ae7 0xd341278253043e)) (q (w 0x8e43048d730cf6 0x190c32282c90596 0x194417b8b910d0e 0x49c41c80570cd6) (w 0x249c44e81a713b2 0x1334369871d0db6 0x23d470d8ec103e2 0x1b74549466b910a))) (q (q (w 0x25260f889488da7 0x386c6108cd70cd5 0x3086128821e8cd7 0x35ce2bc81d91519) (w 0x37962948531102d 0x3024a2c5291289 0x192c335415582aa 0x386e16482f68cd7)) (q (w 0x2a52335c66b1cc5 0x3fc45c4a9581fe 0x3aae241875c9c9f 0xc7416d823d06e9) (w 0x2fbe29b8bee9d77 0xea400780110715 0x7e417a4ebd875e 0x13a41d2838a9d83)))))))) (q (q (q (q (q (q (q (w 0x3b160d388429d87 0x3b2602e83bb0d71 0x1e22350c6a10de5 0x30f2379c0bd0d8e) (w 0x3a8261ecce108e2 0x4747644ea1823a 0x359e6b3820c9d93 0x1b6436d86ff0e6a)) (q (w 0xe4c3d44ecb824a 0x3b3632588f48f53 0x3b32767c64b1045 0xbfa766c9270d16) (w 0x3b4617882f703e2 0x253e328894f17dd 0x19d25f7c64b11b5 0x3ac7674ed38a6e))) (q (q (w 0x191462b8ed09d9f 0x13341ec84e912fa 0x3b3476780df0aae 0x182475e4ed18cd6) (w 0x1324761897c9dab 0xbc417a864503f2 0x344a4bec537155a 0x3b0e0f88cdd0a6e)) (q (w 0x1aa24bec55712f9 0x4941ae8e0500b6 0x1cdc36e8d5b06ea 0x16844284ed7834e) (w 0x118c34e805b1d96 0x1db43c489191896 0x25f441c811b1dae 0x3b0c17f886d052e)))) (q (q (q (w 0x3bc06f858b099a 0x22dc482853701c6 0x69c76888cb1216 0x3b3c62b864b113a) (w 0x8e234ececd0cd6 0x2fba2f8c99d0be2 0x253a34ec2210d3a 0x3ac32588230d12)) (q (w 0x8845f7869d0cd6 0x1cdc3818d668cd7 0x1db660081248d3b 0x214667085451151) (w 0x253e335864b1109 0x398a0b1c1ab02c5 0xa6c3e6494f929e 0x284061497d852e))) (q (q (w 0x2fbe1d788b8933b 0x19e633c86551c61 0xe8c2e18ccb134d 0x128c2614c018bc2) (w 0x840e64c4b8a42 0x14dc0d686789997 0x1f8403488ca8cf3 0x38c625186469acf)) (q (w 0x3ac749ce93024d 0x298c1f24ec3863e 0x232c0368c7494c7 0x303e6728c0e98eb) (w 0x59a672c47b0ad9 0x1440c041398272 0x11a422f840c82cf 0x19e61a286789d97))))) (q (q (q (q (w 0x158a766c74f178d 0x3b462348ecf8a22 0x18ec1a1833f194d 0xcfe2f0892b0cfa) (w 0x2eda154c2a90471 0x1ca2495c2970b62 0xf14202422f845e 0x329e2368ece8e53)) (q (w 0x361a388c7110a31 0x18c51a4ecf80c6 0x3b5e0318a92946b 0xdd26ddcdbb1201) (w 0x172a191c3230516 0x7142c385890af2 0x189c10683930bae 0xf6414c806b162a))) (q (q (w 0x2c5634f873a80d7 0x15842af8505141d 0x3b6e3f488f89db3 0x173e2e685cf1b51) (w 0xf941ef801d0735 0x3b762a2864e9b53 0x732041c08302d1 0xb541698edf8046)) (q (w 0x3bc07186ac9dc3 0x3a0e23f8e829dc7 0x3b962e383a30805 0x200a773c5c7136d) (w 0x2082774c7fd0b46 0xe3a775c81d0b46 0x3ac6444eed8016 0x21fc2d488769ddf)))) (q (q (q (w 0x294e1dc8a529de3 0xffa52ec4a314b9 0x622779c409009a 0x12240054189863e) (w 0x941f14ef588fa 0x36160dc8d849def 0x3a5a6d2c2991b49 0x7e417b4ef98336)) (q (w 0x77c1d785869df7 0x3bfe34b889c9dfb 0x1bfc780ccfd159d 0x1842781c2970db2) (w 0x9e42ca8f0588aa 0x1a1431e861b09ba 0x138c26a4f078d06 0x165c11a82389e13))) (q (q (w 0x18ec32b86591792 0x1a442fe8b2d0d02 0x3c2e41f88c6846b 0xe5648083950b5e) (w 0x3c22786c5a1046a 0x2352787cafd0c7a 0x33fc27f850b1016 0x3c3c4778d211212)) (q (w 0x1eac48f8367078e 0x34864718f0d0c9e 0x2d6c1c1831116e1 0x23bc3ee8693037a) (w 0x231a3eec47108ea 0x173c13f87dd1a42 0x1ec448f87a11546 0x3c34480864f0f56)))))) (q (q (q (q (q (w 0x23e45c688e311f2 0x1b46f382088fbb 0x2df446387ff038a 0x2cec5bb810710d2) (w 0x142c440881f11aa 0x30c4188832709fe 0x3b6c4848b7119fe 0x225c47c88e30b9a)) (q (w 0x207e32787b50e06 0x173c43484711e15 0x1e8440f89011b76 0x23e4471864f0f62) (w 0x16d4463481f912e 0x17f4445877310d2 0x1eb440f4395872a 0x368c47c47ad8c9e))) (q (q (w 0x75c17d821c903f 0x30c466b8908843b 0x17342dd821d1102 0x6e42b9421d83e2) (w 0x21a413f821c9213 0x207c4808dbb1546 0x1eac3d8891f0f42 0x225c3d688ef0c9e)) (q (w 0x8761ca88f90fba 0xe561e385c10b35 0x173e48084710b9d 0x87647c821d11c5) (w 0x3cc3d6c50b0d65 0x192410e89048fbb 0x265240fc905043b 0x265661880f30642)))) (q (q (q (w 0x2a8e25084df09a9 0x2cee4408c31112d 0x325259bc5ff166d 0x5cc0904b718d32) (w 0x3cc090416d82da 0x325614b8a7a96ef 0x177267fc5b31a45 0x6a42b04d21884e)) (q (w 0x379e32588909b77 0xf9276dc64b119d 0x3c2e3d9874b17fe 0x103408a81190d59) (w 0x3c4632488e09e1b 0xbda789c5b111cd 0x26040934f1580a6 0x3c6627186c89e2f))) (q (q (w 0x25b46218407071d 0x138c23d83c11e32 0x15e4756859e9e33 0x30d62718c349d5b) (w 0x1d7647282210eb9 0x3c6e1c6838f09a9 0x3c4093801d0969 0x1dfc4aa87890dba)) (q (w 0x29762918a5c9e3b 0x3c7e1d185c70b11 0x7cc610cc210be5 0x35161e98d451a22) (w 0x94451e830b09f9 0xea42bf8d45043e 0x217402683d10746 0x3af425186570c8e))))) (q (q (q (q (w 0xc2e2bc85bb03e6 0x15fe2c181d31605 0x195c32385bb0616 0xc2e75e84a30af2) (w 0x36460984bf09f9 0x191c18588b907a6 0x15e475e84a30cae 0x3661d185bb1ae6)) (q (w 0xc2e30483cd0b2d 0x35ba25fc32b1275 0x24ee0d3828b064a 0x19ea51ec6491129) (w 0x14c6a34b038ca2 0x149c2614d459b92 0x19146484d6f9d7a 0x3c8e281840c9e43))) (q (q (w 0xa1e14382890eb5 0x3c9625482cb01b9 0x1aa793c39f0671 0x1e4c2ef406b88ea) (w 0x2b9c0b44f298e1e 0x3cb6190836e9e57 0x1742797c1a30ef1 0xc8416a402f805e)) (q (w 0x3cc6325887a8ba3 0x3132799c9291e11 0x10947174c4d8bc2 0x3cd62f585869c5f) (w 0x342622b84591a11 0x39c6ce4f378302 0x3ce638c89a29b3b 0x180c79dc3d509b9)))) (q (q (q (w 0x3cf634186850c7a 0x157279fc44f07a9 0x19443434f418a9e 0x19827a1c6850d36) (w 0x192c45c4f458bb2 0x3d264f085869e8f 0x1e323dcc7b913f1 0x29343d5478d8c92)) (q (w 0xa5c5d74f4b8a16 0x34b43df4baf834e 0xbe41774d2d8cca 0x3d3e28d85709e9b) (w 0x3d4614d81a306e9 0x137267dc1a319f5 0x33e27a9c38f071a 0x14547a24f5581e6))) (q (q (w 0x35360368d4c9eaf 0x15727acc4df0985 0x192c4724f5b8a16 0x144c00984c89ebb) (w 0x2c8c756401389fe 0x161c1298aea9ebf 0x93458942539a6e 0x3d1c4724aeb8706)) (q (w 0x106420a84111ea6 0x19641f485969627 0x17f42df863b0cae 0x32e21f4c68f12a6) (w 0x3bf45be85850b6e 0x3d1e2bc83af03be 0x2a461708a910b0d 0x132431e84a31401))))))) (q (q (q (q (q (q (w 0x236c17182e11a22 0xc32500c221129e 0x28027b0c6af094a 0x8e4756860d1d7a) (w 0x2802306c6550ca6 0x167c2cd857d0c12 0x183455588b903f2 0x15f60ed81df0af2)) (q (w 0x1b436c829717d1 0x16dc4658c751216 0x22e2306c5a10b72 0x194e16181df1df6) (w 0xec4500c6571c61 0x2fa63f983d3000e 0xf2c72a89f70719 0x160c21b87f317d2))) (q (q (w 0x15e417f82c30b0a 0x10dc1f68c2093ef 0xfb62bc8e0f0b06 0x221419080f31531) (w 0x8844878d4707da 0x63c08d8eb711b6 0x3642c243ed913a 0x9fc56080f311b6)) (q (w 0xc8402683cf043e 0x253c487894903e2 0x63c08d8579110a 0x36617d88e9113a) (w 0x23a406c81f107d9 0xfb62d9890a81b3 0x1d2447a83e31b42 0xe4c03686d9122e)))) (q (q (q (w 0xf0c2c288cb18ea 0x36443689f708aa 0x22741d988e90af2 0x2c5c6f4861e81b3) (w 0xf8c3778799004e 0x1d243d08551159a 0x11ac35c84610dfe 0x1b453186d9052e)) (q (w 0x31d4485860d059e 0x16dc43682ff1196 0x3642d085bb0b72 0x22dc482889d031e) (w 0xecc474811b0b16 0x1546245840281b3 0x1ba437b8227039d 0x8c08b869f0d52))) (q (q (w 0x83409381250086 0xa5c2d9806d159a 0x7840168402844f 0x275c2c082570862) (w 0x1bbe039899c8d73 0x2a1237bc0f31ced 0x66c3ccc667135e 0x6a43bc4949864e)) (q (w 0xa540c983748ef3 0xd9613283648327 0x158a4cecbf30419 0x27de23489af8a1e) (w 0x2cda58bc06d0ed9 0x66c7614b37879a 0x2fce1d18c8497d3 0x6dc06584530181))))) (q (q (q (q (w 0x30864f18a0c88a7 0x269a63ac2a515cd 0x25fc1694bf397e6 0x1de2707c72f1b43) (w 0x3cb2559c4731566 0xb2411c4e31852e 0x149c4eb4e7785e2 0xb2c0f882f69d87)) (q (w 0x17402181249e5b 0x3d960368f0a9ec7 0x14d429184530015 0x14d4291800a88a7) (w 0x3da61e684d49ecf 0x2bba737c5271cdd 0x12946084aef81d6 0x47470b829c9823))) (q (q (w 0x1c3438286a90e26 0x385e1ba837104ca 0x11e27b5c5b51ac1 0x3db62b1855f088a) (w 0x5a27b7c4e50add 0xe6a183c161060e 0x1adc2e8441f883e 0x38c3544f718f6a)) (q (w 0x3dd629184c49ee7 0x13127b7c52b1edd 0x1e227bbc4a50202 0x10a41c34d9b9b36) (w 0x12d45d3805b00da 0x262451a81270292 0x10a607686db0d6a 0x2e9e01a80d50719)))) (q (q (q (w 0x2e3a7bcc1e3131d 0x2f1c5dc4b8f8d1e 0x11a422f874f0da2 0x2e24630856306c2) (w 0x1b7448f87350f12 0x3dee28586d50db6 0x11c43308c090bb9 0x247c3c7850b08d2)) (q (w 0x3dfe6e983729efb 0x158c3c4873718c2 0x247c5c48bc71efa 0xd847654f7d8a16) (w 0x1ab47be877f0ac6 0x2e2c5b481190d52 0x69c7bd8b6706c6 0x28bc4f54ecb8a16))) (q (q (w 0x27ae28581130ac6 0x15022f4c5e91ce5 0x2a739c40f082e 0x312c5dfcbbf0782) (w 0x3dee4b483a309aa 0x31ea64bc3a9192d 0x1a0263dc4130a5e 0x1c0854adf95be)) (q (w 0x3e0620387a29efb 0x160c2c28437005d 0xf445eb402f83b2 0x278e4f1855c9f07) (w 0x15d27c2cae70705 0x286c5064cb39966 0x354614c8d509437 0xa3e2d9828f0c4d)))))) (q (q (q (q (q (w 0x31d61c28c750701 0x30ee2e184891875 0x21fa7c3cb670ea5 0x35bc6f64f898c92) (w 0x3e362f18dde9f17 0x35cc6094f8f9d7a 0x21dc77885b510ae 0x39742b14f918b42)) (q (w 0x3e445d58f889cbb 0x35cc79687a29f23 0x3cb62bc8d739a7a 0x21dc2da88570b42) (w 0x3bc67c884e11de2 0x12847b48cbb1f15 0x3e460048c129f17 0x21dc0ce8e9710ad))) (q (q (w 0x2eac40787ed1962 0x131c29180df006a 0x3e0c3d183af18ce 0x3e2c43e84a11f22) (w 0x3e460ce8e969f07 0x16e442b88770fda 0x10ec40785810b76 0x324426180df0a6a)) (q (w 0x12847c18ded1d7a 0x3da47c5887d0af2 0x2ffc5204c918942 0x33843d9874b1ed3) (w 0x21dc3f684a110ae 0x324426f887d09c2 0x16ec7964c919106 0x16dc6b94c919922)))) (q (q (q (w 0xf8a6b9c5791922 0x1c0c3a582091492 0x1b432787b50f66 0x37240f188770766) (w 0x15e42c58de1172e 0x35cc42b85b70c26 0x29263f68ef11922 0x2e5e032805d0d45)) (q (w 0x324643b85af1105 0x3b9a6b9cedd0ac5 0x6b40be4edd83b2 0x37246a283d29de3) (w 0x11ec04a8dec9e5b 0x82c0f18b069f07 0x38e671c8686960f 0x302494c92909a9))) (q (q (w 0x7c0934f8b93ba 0x377a00fc061016e 0x25747a840b78bca 0x2a046f64f939cc2) (w 0x16e430489f11bdb 0x3cc41e387730af2 0x191426e4f95910a 0x22147ca8f889f2f)) (q (w 0xe8404784409f2b 0x34ae15e8d2a9f33 0x2cda7cdc6031709 0x1041df4b378b6e) (w 0x2c6a7cec3df07ce 0x16ec69e4b1b8356 0x3fc6894d3d8af2 0xf147724f9f894a))))) (q (q (q (q (w 0x15243684ee580ea 0x292652488849f43 0x3df209ac1351699 0x1cf41cd4b4d801a) (w 0x327e0d28c9e8e7b 0x3df61f2841f07c5 0x290a7d1c0a1018d 0xa9615289dd15ce)) (q (w 0x3e22521c3af1731 0x35627d2c8851492 0x2e8c6ad837506ba 0x1a242f34d59834e) (w 0x3e9e22f8c2c8bcf 0x38f2371c6e30d0d 0xbba71ec5790b76 0x1bba7d4c6870c7e))) (q (q (w 0x36c44ee46ef8916 0x193a7d6c1ab1f57 0xecc5834faf8b6a 0x16cc6c183e30c2e) (w 0x17d46a1461780da 0x2c1e14b8cbd0416 0x20626a1cdd90881 0x1fe26ecc7f901d6)) (q (w 0x107a731c4df1cc6 0x9c1238d211846 0x107e5fb83d2848f 0x2fde08a81191ccd) (w 0x1b741ba81250516 0x3ebc42187b50e6e 0x1a8a611c5b5031e 0x1a9a733c1150232)))) (q (q (q (w 0xe1a7d8c35d06b6 0xe1e25c84b7084a 0x427d9c3cb1b81 0x10dc1d885f318ee) (w 0xcdc17085850b06 0x242bc80db1226 0x12a4252863d0466 0x285c32340db8956)) (q (w 0x8dc2bc82c301b6 0x195c00840db8466 0x35c683864718f2 0x10dc12d82eb0202) (w 0x8e40ed85850b06 0x36c161857903ee 0x96c17540d79b4e 0x22c206dc1db0b06))) (q (q (w 0x233c40c88df10aa 0x2caa170c8630ff2 0x105c1758239095a 0x160c1e98d070bca) (w 0x22c600381df1caa 0xbac2f983370471 0x160c68383ad01b6 0x77c72a88b10b0a)) (q (w 0x165c57681f9071a 0x35c16185790b32 0x2e7c7d983b09163 0x17cc4eb858303be) (w 0x285c32384ad0826 0x174c06b82c30af2 0xe2a1d8c8b10bfa 0x161401b8d071f66)))))))))) (q (q (q (q (q (q (w 0xb0c2bc81db01b6 0x3a9c1d880db81ae 0x2a341c543b18586 0x77c58944ad8b0a) (w 0x3bec256c4ad0ba7 0xec406b82c30af2 0x15e406b84ac8763 0x16d463e8fae9163)) (q (w 0xf446e04aed80da 0xcdc2ff85f29657 0xeb417585830016 0x15e41c58037173e) (w 0x16140ef8f52806f 0x36c11c89b9006e 0xb0c2cd859703ee 0xec459588b101ae))) (q (q (w 0x19bc2f940378af2 0x8e432381f70c02 0xbac00589b9094e 0x16142c18d07075a) (w 0xb0c06d838d03be 0x15e459588b101ae 0xec401b83cd078e 0x35e2538a06806f)) (q (w 0x77c00583ad1e69 0x1fac03587c681b7 0x164c6d343b18fea 0xa5c6b64597806e) (w 0x232c44e88231c66 0x2a122ffc80510da 0xb0c7a64601951e 0x1b40cd82668cdf)))) (q (q (q (w 0x1fe444888c11032 0x1fe2458c64b10c6 0x17fc32588b11832 0x227430688389163) (w 0x16ec474880510da 0x201406c88388c1b 0x26e6325890a81b3 0x192c4364a0791ce)) (q (w 0x2e7e7818126951f 0x137260ccde71139 0xbaa63ec4a10b2e 0x8e21a4c1db0692) (w 0x1f22683c2c31d4e 0x1cdc1ba8f510336 0x1e841d8864f0f6a 0x25f45d686ff0e92))) (q (q (w 0x2b3c4d98ac28763 0x21b4465890f1046 0xec64be83b1100a 0x159c0658c19140e) (w 0x1f7a2b2c69b0aca 0x159e435889b1e5e 0xec44468b0d0fa1 0x1ecc39b874b0ace)) (q (w 0xec444e45678f6a 0x398c2b3864f1216 0x3ddc2b4856b0196 0x1a140f1869b0aca) (w 0xe4c75e82f70c12 0x93c12c80810b0e 0xbe4188825b068e 0x76c530834905d6))))) (q (q (q (q (w 0x1abc7b084fb1a0e 0x16dc2dc85a10586 0x2463e80370b76 0x15e45558101001a) (w 0xec632587f884b3 0x29841978f5f1285 0x165c16182f91702 0xc247af8238865f)) (q (w 0x67e32c819e89f7 0x7e42cf86571da9 0x96c5488efd0716 0x15e40ed82eb068e) (w 0x96e12c85970586 0xb0c3238597033d 0x174c175419f8af2 0x16440fc8ead0612))) (q (q (w 0x165c01b825b033e 0x15e4161864704b2 0x298427d82e6833f 0xb0c2bc8647033e) (w 0x192c431419f8b2e 0xc2632588c084b7 0x1cc437e86d7044d 0xcd4411819b1586)) (q (w 0xb3c2c5865305d6 0x16e446588b70586 0x242c2dd886d052e 0x3ae2113c0370b6e) (w 0x2274113890f0afa 0x165c2bc88e9100a 0x89e683825918fa 0x192c4318dad11cd)))) (q (q (q (w 0x13ec331889e89f7 0x103c06d82f703c6 0xbac18885d70946 0x77c21f803b00ae) (w 0x1ed43818c7d0b76 0x3bf432787ab123e 0x9641618efb071e 0xea42bc85b7033e)) (q (w 0x33aa27dc0370b42 0xb0c77d456583b6 0x295427d82268acf 0xcbc0cf8567071e) (w 0xea42b282590586 0x159c208419f8af2 0x67e12c819f0212 0x167c3048a01001d))) (q (q (w 0xb0c0cf859703f2 0xcdc68342278af2 0x3bf47a382eb0bda 0x89c589810903be) (w 0x9641618579033e 0x1a9c28b8b88833f 0x36bc52b86e91042 0x8f4140801505d6)) (q (w 0x8245668b13038a 0xb3c0f181f703f2 0x369c03689010586 0x247c3da87030b42) (w 0x2d1c44d8faf0f56 0x21ac401819f11b2 0x16e42db88c90b76 0x3bec5894227806e)))))) (q (q (q (q (q (w 0x208412cc103047b 0x89c06f81270336 0x2434161880300da 0x226c7d787b50dba) (w 0x23242dd886b168e 0x89e01b85b70b72 0x89c197c4a909b9 0xdc2db864b11ce)) (q (w 0x145c3dc42278b2e 0x2b3c52b88070fca 0xc4417b81e303ee 0xa5c161857905d6) (w 0x33f410344fb923e 0xdc2d082c3038a 0xcd41a38d068afb 0x1c0c2be84fa8ba7))) (q (q (w 0xa5c67087b50f56 0x174c17544fb844e 0x2054161857d0ca7 0x1ed439b87031586) (w 0x16e414b87f50c9e 0x13ec46680370b42 0x13ee01b82270b72 0xd422bec597065d)) (q (w 0xb0c68382f70b22 0x2ae456947b9806e 0xdc2dd85d3101a 0xbac0ed87b88f93) (w 0x16ec43782c30f92 0x33843d58955006e 0x89c2dc84fb10be 0x194a27dc0370b76)))) (q (q (q (w 0x2b0c6b08817038a 0x33843da87370e06 0x22fc46e82970fee 0x168416184fb10c2) (w 0x16ec113819f0b72 0x1c0c78044fb806e 0x22fc3fb8ce10f6a 0xb0c7804653852e)) (q (w 0x193c3da8703052e 0x2b4c77d87948f93 0x37c16187c9100e 0x1e5632787ab12aa) (w 0x205412cc0fd04b1 0x1e5446687f51586 0x194c32787b50e6e 0x1592329c2970586))) (q (q (w 0x1ee4304895914de 0x31440fc859f1502 0x1eac4aa8ad3101a 0x21bc3258ce110c6) (w 0x15e4329886110be 0x67c2cb85b90b42 0x37c01b85bb044e 0xc0413144fb89f6)) (q (w 0x76c5898d07007a 0x16842c581c503be 0x2b544084263806e 0x2d1c0cf888f0ba6) (w 0x15f413182ea8603 0x192c44888970586 0xc043da870300da 0x223467087ab12aa))))) (q (q (q (q (w 0xdc2dd88590b72 0x13ec5a3889f044e 0x3f40818b1284c7 0x3f4569881081fb) (w 0x98c06f8da703f2 0x227c67087ab12aa 0x67c44785b9111a 0x89c27d8b47006e)) (q (w 0x89e5a384fb0fde 0x3740ed863d1a51 0xb0c2e9812b05d6 0x236c5e988b081bb) (w 0x1832131c89d1216 0x174c06e82eb038a 0x1684161857d04c6 0x16ec487819f0b72))) (q (q (w 0xdc2db8b47044e 0xb0c0ef823c81bb 0xc442e985fe847b 0xb0c06e823d05d6) (w 0x242c0cf88db0b72 0xdc11385bb0b6e 0x33f456640dd968e 0xb0c131c6d90dfe)) (q (w 0x208a180c90b052e 0xc04093819b04b2 0x201403680dd01be 0x89c43688cb113a) (w 0x16dc2dc85a10586 0x3765a380370b76 0x3f2113c06d173d 0x89c0cd88230ace)))) (q (w 0x16ec43682c301be 0x22742db890b1196 0xdc2dc8805168e 0x191c254823c844f) (w 0x341c19b865505d6 0xb0c2bc82270692 0x67c46d822111d2 0x22781ba))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,207993875794555023565875363844),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,527425932573040667241065750621),(15,693328631907169929454030012421),(20,7674638256168252850309),(23,76171182117836389304574085),(25,108313439338637),(27,15571148981),(28,995412079304810661),(42,7305658338148032249991),(53,61151141169389172906211152665887711249),(65,8117414157133615890445),(74,1040455223679312073),(86,837764099362381959),(91,132506654900397),(107,1139534965237276850),(108,571992983023864003844931567736),(109,9335070434673412186245),(110,16913326261),(112,168797668150216573936684183442075429158916),(126,99516339626118),(135,116560313417877),(137,1711436583582441549),(152,986386185466314899),(153,1126020315983863965),(154,7932942222692631871635),(156,36558191927280464109599749622318907532),(170,467994533489602041545992814728),(177,76472675441731484377055377),(179,109412145684615),(182,10330604557878645956628),(187,86441664311034065799340054),(196,11806208975238309601309),(197,711654512695975969),(201,11806208974137992667153),(207,15503892661),(224,207993875794555024665588318212),(225,138554573168781),(230,1315075283132653572),(231,1315079681447600132),(232,8560068465856640852101),(234,117110136447109),(244,262470492369517729969126883367),(270,8121049174),(272,16979255381),(275,15503630456),(277,174826644299806),(279,1436706559140151340),(282,132506722296001),(284,12483674284),(287,940931148534558564588571697184),(291,4132561611055247695909),(297,68312426258419626032734356),(301,117659019452456),(305,84933606337232436765990937),(307,4464580457792821952520),(311,124825649438156246720233486),(317,131957436235919),(323,17614096561584327188257083269163917359),(326,14610298719827592028177),(327,111225344855139287552073769),(328,1248986025796747394734326425294449235749904430),(335,1080956277666685031),(338,544751954487231792268566470796),(339,9445872508949656772796),(340,1085469776657350801),(368,4543789653635236211617180162900036),(370,7121289990348714778769),(387,5111711971772587458231506138464396),(388,117661166936136),(389,1044962122311327951),(390,124258908332187),(391,89464347903039054343880711),(397,1711436584052023325),(401,11806208965891655467037),(407,14430027923),(409,139101174472878),(412,1080973873006977129),(413,16174817461),(415,77380587593332632524955816),(420,1139510223473844372),(421,954878033323925636),(423,864795044384989340),(424,1949883),(425,1135012671898681500),(426,9298023808193663434908),(427,1135011022027219100),(428,1153045213624377377),(432,12986944727088862855199),(433,10330559504839942021139),(434,1432179320012808222),(451,102761830938006179968761860),(452,9335178522161833042077),(453,108311694327940),(454,109411205955716),(455,116008275722372),(456,124804368744580),(458,8523413693780588830886),(460,1319596477093814276),(461,1459212463857246212),(462,8117540287063462060180),(472,14362288152),(474,8302025743848468717728),(478,12027736546106405347334),(479,12027736550504854511622),(489,963883583378350214),(490,1035941177416278150),(491,1035945575865442438),(500,132506655137961),(502,1080929888313614377),(515,8560262142083443769477),(518,15053020595190753755202),(520,112709740839044),(522,113809252466820),(524,120406322233476),(525,15503655084),(527,1126017568010199174),(532,1062180362136924143384868921369),(548,12101532538946816909380),(553,4482939943200919493154118489407621),(557,8523328117690885988497),(567,12987070831176427241489),(590,1080987069898621072),(591,905298849701363728),(598,8560307180827153940614),(605,9224389971881160777906),(607,1387177408263856153),(633,1860038329325281306),(636,1139534415213011077),(671,1135030266232471708),(674,3088737),(680,70125261608051102956265608),(681,9445818456959310561487),(682,262472003637517751443241058334),(690,1017926228882399405),(703,8707908164913219395753),(715,15503777973),(743,13577884560991651110985),(744,1387177409069359124),(746,4464580475937247068192),(750,1639371844329504812),(751,1639378441399271468),(755,139104395894989),(756,77380144830927622167199917),(760,5132068671379934131407701813747869),(761,1135039063399170220),(765,1648378493358686254),(768,279794096136858633875023380488),(771,99135754568056224639754248),(776,1080995317645164718),(779,54504352009753510018889433898432143385),(781,2056358),(784,120407261962397),(791,9445818464106941522125),(792,11806353092076257116189),(821,9335092931772841107481),(823,12953493670),(824,124809201172684),(826,16980517084),(827,139103724863681),(828,77380587593322185352274077),(830,1153060609002799292),(846,8782540869556344792471200375939080),(847,1751936540138848260),(848,49183545467200383874201322732220628996),(849,1787965337157812228),(850,70126036028970345511034900),(851,1751958533056086060),(852,1823994134176776196),(853,3318039),(854,1842008532686258180),(855,117110136324243),(856,229252201357332),(857,563009333223923732),(858,3514653),(859,3547445),(860,41875550220002216351079281962383638693),(861,178283314408939000453610389508),(863,3318025),(864,81304430810679363213336642),(865,3350799),(866,3481873),(867,3547409),(868,972895731106570441),(869,3318037),(870,3350805),(871,25994340227052891329839108),(872,262470492037476332793191841836),(873,15975119076206586167301),(875,3449113),(877,3514649),(878,3547417),(879,3416349),(880,27807507699133690547486740),(881,137455128232108),(882,3547421),(883,3547423),(885,3219749),(886,3252517),(887,61964864567030737729060999),(888,3350821),(889,106690655276233193636855816),(890,16040525999),(891,26297272793355832021737497),(892,1013430876397641888),(894,3449129),(895,3481897),(897,3547433),(898,1769972931565568044),(899,14352044320389790793794),(900,1783483730447679532),(901,14499618272979467206722),(902,1819512527466643500),(903,1842030525603495980),(904,2515281262251981731506388558430236),(906,3350833),(907,187470759501844),(908,3121461),(909,186922681524277),(911,11806425149670160703520),(912,307041168527758110209454997532),(913,3350845),(914,3187007),(916,70125667463443971597992071),(917,8301940153461960220805),(923,3547457),(924,3187055),(926,1787975236655292420),(927,500954135271504588416002260820073466167328),(931,3023177),(932,3481929),(933,3514697),(935,14942340130748496445506),(936,3219821),(937,14610298737421724516418),(938,3318097),(939,3318109),(940,756685010740740136),(941,2271892346101135253292025345753104),(942,9335034403677772824780),(944,130870389266233430349496345),(945,2398355985748044546068),(947,113260906021007),(949,29319919505397767626555414),(950,29319919473846178935914504),(951,864771401797632064),(953,130857387614409),(954,1135026966690889852),(956,11806353092076122742801),(957,1080983771162443888),(962,3514721),(963,963850593599782998),(966,1035908187637710969),(968,2990417),(971,1008926177124515936),(972,309519165960660268824102510624),(973,33551602663459632861003820),(975,12138466566639385706544),(976,3481969),(977,810728206269186100),(980,7268526131177983385617),(982,563009333559468052),(983,1728696),(987,4422080338314117699579800034803847),(989,229256563753020),(990,2531609),(994,1085491219550249096),(997,1080973868241920017),(1006,4612172460519162552345),(1012,16980517095),(1017,119860593524856),(1024,1139532215585316888),(1029,120960709206217),(1033,1035913683047981077),(1039,876630),(1054,1085485721992159433),(1055,127008023060649),(1056,1441187618040832017),(1057,4464580475937247166496),(1058,1085491218207908000),(1059,37480722203628425615786028),(1060,118211795820679),(1061,4612194975767178092576),(1062,7416248718502241697832),(1063,123314344747336099095494722),(1064,36574175444402937182822425),(1065,1035937876733272169),(1066,109960826789897),(1070,1085494515803168934),(1082,89464348038143194538647559),(1093,16175128745),(1100,981897982156210240),(1106,279807093712985176152765308945),(1108,106389641527147772022104089),(1110,99136086640987943144554504),(1113,14563614787),(1114,257520848017045989605989679112),(1116,80273342496888),(1118,2150190453584585897409895756611588),(1131,8892145892378008592529),(1138,981902380337037398),(1144,15053475467550016503874),(1153,8855432568010047725680),(1155,869296994543140880),(1156,9445746396615687774353),(1160,2892057),(1161,1507509),(1162,8302025743848535761056),(1163,3579060201952221798408),(1164,12618009843414641926169),(1165,1387155418501259289),(1166,3383639),(1167,3416445),(1168,37782916796576829731733536),(1169,4612172460519766851616),(1170,1071984270166614182),(1171,2097405),(1172,1153052360987828422),(1173,4464621008333759127584),(1174,544759509646406076895413289100),(1175,1130524467246309524),(1176,72845455265533977341075596),(1177,6936791021115222950025),(1178,123709488226505),(1179,7969952822025367224453),(1180,7969952822025367494789),(1181,2535558721303479567159450793091080),(1182,279803768797938268057018507284),(1183,725145517147291678),(1184,15101255893),(1185,106115557138606),(1186,1139537714418983069),(1187,65289853509024612403519621),(1188,309519165960660268822827343897),(1189,111225640025578959729721392),(1190,7933005266489204342919),(1191,139103724535895),(1192,16979525696),(1193,140754267545831),(1194,3416405),(1195,3394583751268568899604),(1196,981897982156013608),(1197,8560329705974398525606),(1198,2892097),(1199,4169401061503622692881),(1200,1531274456545533977),(1201,154484940767252),(1202,1040450275608510665),(1203,3449173),(1204,1139528917520589001),(1205,9445872482560505217197),(1206,118761685852295),(1207,5679649156072255238051612384763926),(1208,348489191385925354324619846342153684394153),(1209,500954135271504611083693451522241779335200),(1210,968384434159108228),(1211,1085491220019675281),(1212,1507475),(1213,10330469431197724491796),(1215,3416373),(1216,154485410668564),(1217,1535774206540029981),(1218,29319845709414272392757277),(1219,12349464745),(1220,3514709),(1221,3449209),(1222,1697892797673504800),(1223,14161477798),(1224,1126020867819806867),(1225,703187724824897537175839735820),(1226,4612172453920750608409),(1227,563000534983155732),(1228,563003283292266516),(1229,563003283292266521),(1230,257506036793989633953746829320),(1231,169882935853116),(1232,4612100382582011887636),(1233,1711436584387518493),(1234,7969952819276588228756),(1235,972894631594893460),(1236,176475643224084),(1237,127558517137613),(1238,8892402627796627202224),(1239,12987070831176628936736),(1240,209460992057380),(1242,16980517045),(1243,1044959372659728548),(1244,16107044951),(1245,563000534983155748),(1246,8560307180828496044165),(1247,544758907139085310978716827701),(1248,86867928686625),(1249,77380144799410671985524896),(1250,732931838440609541394807521321),(1251,3449161),(1252,299484210213223333887750577621363996172296),(1253,257520848017045989606123896840),(1254,257520848090832965900962103304),(1255,17181941998),(1256,15436021847),(1257,96718677692073663508422681),(1258,127558516318277),(1259,9298240004618700030148),(1260,10330568530181138620436),(1261,139100905971886),(1262,106115355779217),(1263,959382182504931349),(1264,208923115102268),(1265,4612122919274464018492),(1266,4612122918174146920480),(1267,1884247),(1268,101167217803412),(1269,14020088499304699371552),(1270,9298240004617693397188),(1271,1139531116677685405),(1272,1139538264241840329),(1273,1139538264241840292),(1274,139100905914525),(1275,12987070831176427577376),(1276,229254349103172),(1277,137454121795771),(1278,124259512541371),(1279,12987070831177568067609),(1281,12349440169),(1282,127558517030949),(1284,1531277205324603421),(1285,127558516768837),(1286,12987016787981905764384),(1287,123314603042287727034376258),(1288,4612122919274463854624),(1289,9445818464106941382829),(1290,1544788004811014176),(1291,16845750444),(1292,4612172442924828983328),(1293,279803768724151291762180300820),(1294,98966516178965),(1295,563000536660934676),(1296,70126036204628873390497812),(1297,4612100396326712680473),(1298,129757942939685),(1299,9445602263833815408807),(1300,208923115102300),(1301,102815075917981),(1302,10330613552982870114321),(1303,1711436584052170821),(1304,1441249191900200992),(1305,277331515939624790701357154348),(1306,10330361346456203501573),(1307,1531305793096949828),(1308,12617949353),(1309,15975348768584749072392),(1310,126456723087424),(1311,279803768023161519357078741012),(1312,99136086609449551411879961),(1313,990910129816895621),(1314,1387155418031357977),(1315,12986944727639021322271),(1316,1040449725718233140),(1317,475423382946137693177195593753),(1318,229254349103124),(1319,194069977014292),(1320,99136086640987943144570948),(1321,812120101642940573180854870041),(1323,103915996954781),(1324,959376134184804486),(1325,279807698175895011507852148768),(1326,120410818732189),(1327,1044959372122628260),(1329,257515709381291294091886379016),(1330,1265564827779727392),(1331,900799097895395409),(1332,756683907134595081),(1333,29319845686869884097691656),(1334,62569327476838052316414088),(1335,186930197864468),(1336,815247201609703581),(1337,87971601817747),(1338,1531277205324406804),(1339,2433305),(1340,176480005619772),(1341,4612100385331260817440),(1342,3394583733124747935764),(1343,154487558414356),(1344,14698602694),(1345,1949915),(1346,11806425149670160670752),(1347,2629913),(1348,1445673074249875476),(1349,137451571470490),(1350,1044959372659425413),(1351,11275001896),(1353,10330415389651463372805),(1354,66498779238544706425299091),(1355,62870636653085369849487502),(1356,2213847997219260776468),(1357,10330415389651463487507),(1358,72845455256526777146785932),(1359,154489773064252),(1360,990910679572783237),(1361,123709488275654),(1362,1013430876733325513),(1363,169335864131637),(1364,990909030104334357),(1365,137454121820307),(1366,117108659953811),(1367,1040437078246555688),(1368,235299515310100),(1369,240188175608732311526922518545),(1370,4868332964281059952614886513688712),(1371,66499000599473590939918484),(1372,756690505009790997),(1373,68725181423645),(1374,1711436585461260333),(1375,563009331076177940),(1376,19647258394216945212899348),(1377,11806479192864883712025),(1378,562996686692261913),(1379,9445818464106941358256),(1380,113260906135695),(1381,279796513545776008663348224020),(1382,89464347903039054343880729),(1383,89464679944432381115809817),(1384,9445602261634590703761),(1387,99136086640974748803276808),(1388,72845455265533977341075592),(1389,127558852591782),(1390,9445818456958303469725),(1391,633900866833147066346783375504),(1392,120411020517574),(1393,118761685827731),(1394,462804790350056340991316879557594156417028),(1395,106115557081245),(1396,896317492863058052),(1397,77379591266469226353107104),(1398,4464440867097980248089),(1399,11363757328497979400217),(1400,1085491218207932573),(1401,9445818456959042052256),(1402,9445746396066468855965),(1403,1071983720074371111),(1404,229256563695693),(1405,9445863475360981967008),(1406,16779059393),(1407,1035937873579024425),(1408,124257968619629),(1409,139104060407996),(1410,1044962122310688903),(1411,500944830229261687292675226320011211907080),(1412,70126220951325228144033927),(1413,99139185693982980500168729),(1415,15089945617330784911409),(1416,1067447680156934276),(1417,9798992004),(1418,1463706163987136516),(1419,240188780329932554224498057238),(1420,138552827412601),(1421,94568671584401),(1422,515043811359123902082040602744),(1423,9445818463006959935664),(1424,17181917295),(1425,131403989008559),(1426,70126220906302428157116551),(1427,2048111),(1428,1080943079768596521),(1429,1044962122311327879),(1430,132506654875825),(1431,6494006103054195196039),(1432,116558702747783),(1433,37782510954692559136620573),(1434,140752992010415),(1435,132506655056079),(1436,8855301925678172479529),(1437,14020390286112150356075),(1438,17181843628),(1439,9298194926832661831741),(1440,1080973869852729385),(1441,138004548583588),(1442,17181294764),(1443,1581237),(1444,123709488177287),(1445,3023129),(1446,98966516703367),(1447,968373436358566035),(1448,1315079681783144452),(1449,968391031363379333),(1450,1531277205727518788),(1451,3579091739247865233428),(1452,87971601719431),(1453,2072769),(1454,14497275975),(1455,36059670601442674507880189687623368720),(1456,62871559003799854209179781),(1457,102768029845774438715006996),(1458,12987016787981905797152),(1459,983009019136208714960300400665),(1460,10330505466592283009046),(1461,7932996253789706584092),(1462,869283249304879120),(1463,12987070831176964505632),(1464,8892344074404401520797),(1465,61964864639088882328150149),(1466,54503459566394956265015547319466401817),(1467,10330559516384881221654),(1468,186923151433795),(1469,19647332235236435579551764),(1470,103366241058964),(1471,2072817),(1473,14430150857),(1474,16980517102),(1475,208915598762076),(1476,1711436584052072507),(1477,10330559509787811454981),(1478,16175128769),(1479,8892375605650248040624),(1480,16779108527),(1481,141295566585920),(1482,15973802153),(1483,14647043593583743614985),(1484,990910129817288852),(1485,99135754491495030974652441),(1486,17614238560735380151456110419145769004),(1488,10330505466592283009044),(1489,11806479192865621934111),(1490,99135754568056224505602065),(1491,896314743211597958),(1492,1135044560554819776),(1493,127008023158985),(1495,2292169806059659504054935750869000),(1496,3088713),(1497,1085495069048881318),(1498,8117535783463230546077),(1499,4464580475937112850464),(1500,11806208967541325561887),(1501,139104395993295),(1502,72845418376549429549342860),(1503,981902929958609095),(1504,13577312602188096593959),(1505,132504104460445),(1506,1589788262325731336),(1507,14905446628855839596585),(1508,1085495069049110703),(1509,4612100385331193577503),(1510,3910993502291873857566),(1511,132506655056073),(1512,1949923),(1514,972895731106521223),(1515,118761685950662),(1516,127006546501801),(1517,14430150854),(1518,19647332235236435579535368),(1519,1139532215585316984),(1520,9335115471767049961629),(1521,16174817452),(1522,1044962119156859049),(1523,117110941851805),(1524,2398315440155648008200),(1525,9445818439364976566417),(1526,1085487370991116408),(1527,959375032324243576),(1528,8302016732800856170616),(1529,574469468081893935421320233092),(1530,257506036793998641153001570312),(1531,2150098845719631791801134525636612),(1532,8855446076609772716231),(1533,12987070831177568526368),(1534,12987070831177568362525),(1535,14430126151),(1536,9335137987568781041812),(1537,29319919473846178935898120),(1538,1044962121572991142),(1539,1040450275608510599),(1540,1711436584052072493),(1541,11806208974138261053457),(1542,127008090284233),(1543,1080990367828877417),(1544,972894630655205523),(1545,127008090284164),(1546,66498484090639526938181777),(1547,140754267545775),(1548,14362869824),(1549,53198639737299335484866695),(1550,871608923411475773052359835680),(1551,118761685328007),(1552,37783101264017566357487648),(1553,164714279341457695250605259276158622564356),(1554,1643855650264489988),(1555,33853944681730844303654916),(1556,1477290635920277571),(1557,132504910110884),(1558,12986944721041146249247),(1559,106389051208803469509255191),(1560,1711436585125814325),(1561,12986944728737324933137),(1562,9445746393866841956512),(1563,9335178533710866424028),(1564,127554355568709),(1565,1153054009516957872),(1566,4464621025928227135520),(1567,131404995559591),(1568,1085495618804056136),(1569,14497276051),(1570,139104395698333),(1571,62870636653085369849487496),(1572,648584319790686217),(1573,1139531116745236676),(1574,139104396042404),(1575,959367887847833733),(1576,6678478045741919027240),(1577,1013430876733251732),(1578,1507367),(1579,139102516682909),(1580,262474118335261271873208705030),(1581,1022438075987951764),(1582,1035925232349929606),(1583,77380144848956865694474416),(1584,114859759342597481028755488),(1585,1531276106215890964),(1586,137454457340082),(1587,990910679573217413),(1588,12986944727638283100185),(1589,1531292599292960835),(1590,26296092093637178211598355),(1591,9445818456959310553289),(1592,8117540287063193264261),(1593,544997683828957251),(1594,9445602261633181393041),(1595,1085494518957596873),(1596,1044962122311262409),(1597,557134981030346132099586736261),(1599,17181843663),(1600,1387155418836803613),(1601,66525352976425),(1602,8560239617486827618436),(1603,1040455772629680294),(1604,1387144422915022868),(1605,9335178530960543547549),(1606,262462935697557289666426953732),(1607,309519165997544756919495245870),(1608,8855337974270226407476),(1609,106390084249006641368277023),(1610,37783101241484723941089312),(1611,1013428677710028948),(1612,207261498900500),(1613,11363757346092111798297),(1614,1585320401457225760),(1615,10330613570575056158737),(1616,1387190607235522613),(1617,72846340893922941463986312),(1618,111225344864159680141066285),(1619,12987016787980898795549),(1620,16846094551),(1621,990910679572709523),(1622,126455112474664),(1623,972894630990479507),(1624,127006747730084),(1625,1153045214162182304),(1626,64381498707634834069553192),(1627,111225344864159680946511889),(1628,1135039063399170237),(1629,14698610903),(1630,111225344864159681416273961),(1631,111229993457177055105392681),(1632,62871706577752443885592712),(1633,72845344589573134576918664),(1634,9445818460806728720560),(1635,128452537793668148296753200),(1636,12986944727638752878617),(1637,1315075283132653581),(1638,16980385985),(1639,15503769769),(1640,9335065929974743187652),(1641,1085491220019667089),(1642,27918278760),(1643,2072801),(1644,98967322140813),(1645,12148088980),(1646,1728678),(1647,1878069770600489028),(1648,206716307120201),(1649,1013429776953188487),(1650,9445746396616225054921),(1651,76473413523137769741950997),(1652,12986944728737324982289),(1654,72846562344937562689806512),(1655,10330613552982870097937),(1656,1265580220472336404),(1657,279805884528888644087987830792),(1658,129757941899301),(1659,9298059812248247607377),(1660,4464580457792821968916),(1661,10330469437794794242065),(1663,111225344864155832655675433),(1664,118211795820692),(1665,140754468872423),(1666,61151627840759837748313717404443615249),(1668,14430101647),(1669,1531292599292960788),(1670,12986944727637813633041),(1671,10330307299411780313096),(1672,1139532216055480440),(1673,990909030104375444),(1674,1139548160853287132),(1675,12987016787981436035104),(1676,1130524467044843668),(1677,139104395731133),(1678,1013429776953188485),(1679,8892402627796626940069),(1680,1639371844329447468),(1681,111225344864159682557190192),(1682,237502900961340),(1683,4612122914324513988628),(1685,9445818439364976550033),(1686,563016480854868028),(1687,15571148975),(1688,1391665616876118045),(1689,9445872508951737270448),(1690,711654505246302225),(1691,8744747577974843482260),(1692,7969961827025531486340),(1693,1153051809688166560),(1694,127008022798471),(1695,119687567288493311217205314),(1696,124807187751066),(1697,584376010969011970168549965992),(1698,16175128711),(1699,16175128742),(1700,1071984270166999175),(1701,127008023134343),(1702,84627943648308485461057558),(1703,1013428676367474808),(1704,89464680084040121072164881),(1705,12349513894),(1706,15089914069593136472110),(1707,4612122914324849532953),(1708,3568289390562598732611920067987327424508715033),(1709,11806353092076257017881),(1710,1319612968828518444),(1711,1711436585126027349),(1712,89464347903039054343864345),(1713,1035941177416278183),(1714,279808000370424893023302664236),(1715,900799098364567561),(1716,1387212600152334356),(1717,1878047777884643353),(1719,68010121106633660036661453),(1720,1035941177416278159),(1721,4464580493531446640672),(1722,33853944816841031409844268),(1723,2150098845719447346883892655210500),(1724,1000352269719158943043914375200),(1725,871608923411475771952847912968),(1726,152458630924802334858062705820768063848457),(1727,8302025743298780012704),(1728,56494056015493839417948360825565659140),(1729,99135754491495030840434713),(1730,8302025743848065704081),(1731,15089828501747556081668),(1732,89464347812963213304201221),(1733,1482921),(1734,111225344864159682288812109),(1735,12986944723789992796192),(1736,927833343197962384),(1737,1062960026334036105),(1738,1387141674136117293),(1739,3568263527607189246879915393821370851401130001),(1740,118211593969799),(1741,1589817402068475933),(1742,14647097636781151133702),(1743,8486515681690362568861),(1744,229252201357348),(1745,16175128801),(1746,89464680084040120937947153),(1747,1482918),(1748,812186592599899358982828531782),(1749,869283249305419806),(1752,842261101920100494),(1753,1153054008711553181),(1754,72846304040972138493558980),(1755,6004316231097827095129925926305796),(1756,1711436585125814331),(1757,12986944728737795022865),(1758,32040297616812779986280454),(1759,8322023448),(1761,10920940892388331790341),(1762,9335047906772287815708),(1763,11363487112520941248532),(1764,16175128774),(1765,14610330271413866733609),(1766,119688268305299409180672066),(1767,1139543210366369956),(1768,1387177408666705956),(1769,14610298723676822274079),(1770,1035923583082487951),(1771,139104395796676),(1772,963856087936049173),(1773,141304223498304),(1774,9445872508950931865769),(1775,132506990731460),(1776,810739199908823092),(1777,76473118397796776538341508),(1778,1139534415614607388),(1779,117660630065216),(1780,1315111018065862660),(1781,1639371844329504829),(1782,7933027805381820579892),(1783,8855162322339282550812),(1784,132506319167657),(1785,132504305901737),(1786,2097331),(1787,1391626030229389320),(1788,111225344837137533896097839),(1789,1153045212618367133),(1790,113810192195719),(1791,810734800049782805),(1792,59243416400319521383055493),(1793,14020088505352482988085),(1794,14905446628856040955950),(1795,1008905279020638229),(1796,5756032705080064180249),(1797,1080962874132307989),(1798,2097263),(1799,176475643224100),(1800,1013416031379857565),(1801,53199193144132843315757192),(1802,1531270607449260037),(1803,1961803823414759016182111563419314597774636487886028029956),(1804,123708011520157),(1805,1532070),(1806,138551418126388),(1807,71637415024765417651994760),(1808,141302344679536),(1809,15089819494548301324294),(1810,99135754514013029111234565),(1811,32039854985043498058162180),(1812,3023169),(1813,9445818456959310487712),(1814,783720903901175965),(1815,12101532537847171063878),(1816,96718677764131257546350633),(1817,85769960726549),(1818,623994323909180582197724250245),(1819,851279296895164548),(1820,9224453027219920642202),(1821,428359293447726618612752400430),(1822,139103724478633),(1823,1013431426018943096),(1824,1013429776952729720),(1825,1139529467276009619),(1826,62870636594528677679530000),(1827,37782510914131023553019924),(1828,1013431426018943123),(1829,1040442025512673415),(1830,10330505479785952739345),(1831,7859020122464376094840),(1832,1360019),(1833,574473699433001609407595872390),(1834,1044959371854258309),(1835,648584321401364505),(1836,1126031863674306719),(1837,391225323398794841533511311380),(1838,29319845686869884097708052),(1839,2535563671855448907461402672087084),(1840,12987016787981905371153),(1842,9445818447612588982445),(1843,14647012049144898576388),(1844,34154847921514998585786385),(1845,2097371),(1846,12544848947193070657556),(1847,77380144799408472895103136),(1848,648584319253864473),(1849,1135030266232430748),(1850,29319661219429147404869652),(1851,12349456556),(1852,1878047778220187677),(1853,111225344864159682556985361),(1854,11806425149670294814737),(1855,11806425167262682431505),(1856,1859768),(1857,62569327548896197049720968),(1858,93098061301628608352256004),(1859,8855247895680609230900),(1860,8855473075661977755750),(1861,8560307184677793996933),(1862,127558852419759),(1863,12581116329975435395089),(1864,711634717660880919),(1865,18135842811238431282331656),(1866,16980517052),(1867,4464440851152645595156),(1868,8707908162161353302184),(1869,812149117375320899519030788137),(1870,2292174757820739162940198124306436),(1871,1873533183275270192),(1872,10330568516987066195975),(1873,122105418783588687511167017),(1874,111229919670200760267186217),(1876,1000352269977598010409617891360),(1877,68010121088617062100770900),(1879,1139523419156750481),(1880,16979525728),(1881,66498779238544706290983045),(1882,113810192195729),(1883,127007888842916),(1885,96725429056282854917668884),(1886,119861063303365),(1887,127007888842789),(1888,15503655047),(1889,623994323909315723726549590212),(1890,36573843402994766265679897),(1891,9335178528212234002589),(1892,3468379739159299039239),(1893,20771337609743357579739415999789916185),(1894,2150158270771006118245676664365097),(1895,123615875086324775648419849),(1896,12986944719391476154397),(1897,139104395894941),(1899,10330415394599735599109),(1900,8276094662233603991441753449431069),(1901,117661972242516),(1902,1017930627264356485),(1903,1315075283132653589),(1904,11364509433485181943848),(1905,15089733919008555704326),(1906,7859249837935705792647),(1907,1017930627264356516),(1908,1080990362527146008),(1909,8855473069064907989020),(1910,8043730788922128744582),(1911,1387144422915022873),(1912,106113543676058),(1913,8560262142083443753095),(1914,1085487370991116421),(1915,99135754459968181027012613),(1916,36572699560733811843211284),(1917,15503605895),(1919,1157564208629350464),(1920,89467078201319692817473561),(1922,1080995317645107374),(1923,17181835479),(1924,1013428127752855750),(1925,113949191544443596545007624),(1926,2150158270771006118226982751887364),(1927,1013428127148851393),(1928,126458199482454),(1929,8855400992228342677545),(1930,13356122247),(1931,2213847997219260760072),(1932,1044958823038181577),(1933,972895726811005060),(1934,13023815693936053395461),(1935,1062966623538061476),(1936,972894631259168916),(1937,1010196854899879905402200621122),(1938,118207835963539),(1939,8855360501617366343785),(1940,37480722275684918933962796),(1941,66498041305731363125756044),(1942,1085494518152282312),(1943,11806208974137992618001),(1944,117659824758836),(1945,9445804946160092782790),(1947,118211392831647),(1948,1391681010844213277),(1949,8486470663288825380998),(1950,9445818459707753955462),(1951,1035942826683719814),(1952,12986944727638283509791),(1953,131957369077952),(1954,1711436585461579853),(1956,14020543417298191360060),(1957,1697925785505669140),(1959,9445746396066469290144),(1960,11806425149670160539665),(1961,118207298977924),(1962,36573843348944971653914646),(1963,1711436585461522509),(1964,8302025743299115630788),(1965,12987070831177568526416),(1966,981902380337037433),(1969,10330505465492771381255),(1970,933471777132081942896702726169),(1971,995412629462950021),(1972,812153653282155217699083722777),(1973,89464975092337560468619289),(1974,7140240110045289796707033200984080),(1975,8301994214252627624093),(1976,1697925783357923348),(1977,122406174444903459155132420),(1978,8080646798916378140820),(1980,14161477671),(1981,9335025397028341039305),(1982,812186592599899355134134648836),(1983,980545229090592852047519023135),(1984,4706053881015717925524559109341236),(1985,571996308160240326075376631860),(1986,9445602257236074430621),(1987,381133865048022566926482073413704879431705),(1988,126455917781044),(1989,58337533705856942135672968),(1990,132506654974148),(1991,8892371094902989766861),(1992,36573585040478146920652820),(1993,34155733486830477711187985),(1994,139101711269940),(1995,14430027955),(1996,71334740861516989435453573),(1997,16980517071),(1998,6653437518339196800118881595760708),(1999,990909029500035219),(2000,17614238573113873849913672600012554271),(2001,62870636594538024132509831),(2002,118211795648564),(2003,12986944720490987782175),(2004,15973417126),(2005,58337201664471312951812238),(2006,7121240437007643189390),(2007,206716306792489),(2008,14352044306644888551455),(2009,1044962122311213191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611247,get4 s2611247 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611247 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8f63fb82210ff1 0x966430822110c5 0x2364180c2971e01 0xc044604337917e) (w 0x8f419b822111ce 0x193c3da87030586 0x2ce211ec2591bce 0x96642a820b1652)) (q (w 0x8f426d8cd709d5 0x67c5a380dd044e 0x16e42db85bb0b2e 0xbd201bc0370b42) (w 0x37d417b40dd85fe 0x67e29384410ad2 0x16e40cf8bdb09d1 0x161c66c81f90b36))) (q (q (w 0x67e66780370af2 0x89e17b863f1751 0x2c4c0078ebd033d 0x20e40c78804833f) (w 0x191426e84e6847b 0x15e42cd85b905ee 0x142c3dd430183f2 0x2c4c0cf8300866f)) (q (w 0xc0670d8238833f 0x167c305819f0bde 0x2c4c00781f90af2 0x13ee75e8580833f) (w 0x182c11c84e70bde 0xbdc34082c90b1e 0x159e2bc86930c36 0x32c469781d30601)))) (q (q (q (w 0x3af406e83018b76 0xf2c2b3803709ce 0x3760fc800f07a2 0x21ec4758abb1031) (w 0x3740cf4567919e 0xf2c1e884e91626 0x232a06ecb13033e 0xce619c886d07da)) (q (w 0x22144878abb1045 0x3cc444243ed91b6 0x236c11088e88afb 0xdc17f8ec08b2f) (w 0xdec341459f9626 0x30421980c88ba7 0x350a2e9c9dd0ba6 0x10f421f84390866))) (q (q (w 0x1a041bc827c887b 0x163c34045ff8c16 0x15e41bc8e990c1b 0xfb432585668ca7) (w 0x160c71b83830272 0x4442bc86810b1e 0xbd432983d10592 0xbdc33b80370c36)) (q (w 0xb822b3cb1303f2 0xddc0b483ed0c96 0xe4c2b3837b0d26 0x4441e886771a86) (w 0x15e401b843d0796 0xbd42ff82390bde 0xbdc16480510c36 0x1a1a088cb1303f2))))) (q (q (q (q (w 0x15e421a85810b1e 0x1604349860c85c3 0xb84088834b093a 0x174c2ff82390bde) (w 0x186c17b82f50592 0x3c0fc85790b3e 0x2c4c028804d0796 0x130c29a8b4c8223)) (q (w 0xbdc170c6451e42 0x7e401b81111d7a 0x37658980dd001e 0xc0417b84370afd) (w 0x7e406e85bb0af2 0x321a06ecb13001e 0x2d32088c1f9079e 0x128c26384c30a46))) (q (q (w 0xbd416182fe8603 0x2a3c431434b85ee 0x2de1d180b686f7 0x19a413284230da1) (w 0x31845c4837506e2 0xfb60758d0e879f 0x17846ef80391899 0xb9c1638b128073)) (q (w 0x2162173c2ed03be 0xbb6449889b07d2 0x25da1f4c4991211 0x140c5ce44358372) (w 0x10de64e855f0ac2 0x163443f8579160d 0x1b41f28cbd0766 0x21fa21ec297159a)))) (q (q (q (w 0x12762fa86170b1a 0x17ea2b3c1c51601 0x15fe0e786e90e72 0x20a40cd8b1b101d) (w 0x8ec1218c23150a 0x159c30f826b0afe 0x21cc440887f0af2 0x2b343d887a10e6e)) (q (w 0xa5c3da87031ac2 0x11841f183970726 0x1d2c1f284750f9e 0x1b42d7864f0f66) (w 0xf6c24e45678c92 0x10f224ec61f0c4e 0x388c25c443d8c2a 0x19241df457f8e86))) (q (q (w 0x189423083db0afe 0x159c023849d087a 0x25543a587a1159a 0x1eac3d987b10e06) (w 0x21cc14b864f0f6a 0x11e3f685af0c96 0xf6e28d85270fe5 0x3a2221ec2a50195)) (q (w 0xb3409a429f853e 0xb360d98eb4826b 0xa9a24ec4e319c9 0x1a5c33c42a78d2e) (w 0x15fe2e68f288acf 0x294a004c00918f5 0x121c7c1458f8b5a 0xcfe34b833e8b3f)))))) (q (q (q (q (q (w 0x39d2152c1b70549 0x38c63645d38322 0x8b611682868bf7 0xa42143c1a91565) (w 0x1b4611422d845a 0xf3e5c383ce8523 0xe72035c1fd00d5 0x9cc05945ff81fe)) (q (w 0x23fa059c0cb0186 0x2e3a139c8cd0b52 0x168c47f45a98926 0x20d42d188368c1b) (w 0xc8425887ba8c2b 0x70c69b83068963 0x1836306890c8c2f 0x4ca329c5e518bd))) (q (q (w 0x2cea099c65b15ce 0xe7c7c646558b9a 0x1a3c32b89528cb7 0x4c616581308cd3) (w 0x2e3a33cc3251815 0x9c42cc4739965a 0x24323cac63b142e 0x2c4a3dcc8cd0b5e)) (q (w 0x4bc09587c98016 0x203e01b88568fa3 0x243a1aac23106a9 0x13bc33248298c96) (w 0x21fe2348d8e90e7 0x8de11b86110d0d 0x1612440c00d1e75 0x256a458c5b9074e)))) (q (q (q (w 0x1bba480c5790b72 0x1a2c2b846ef811a 0x256e07f8caa9213 0x15ca4bbcb970e11) (w 0x316c2c2468b8d16 0x8e24bec1d9075e 0x261e74089871be2 0x261a4d9c9f51915)) (q (w 0xbc24c3c2f10592 0x2c547be4a018c7e 0x294e2958c70940f 0x13f6097851f09f9) (w 0x2956251851b1549 0xe1e25c801d070d 0x15421abc357144d 0x4bc71c4551873e))) (q (q (w 0x2bec1604a278cae 0xe141c0824f15be 0xe7c70f8580849f 0x1ab469f8ed88583) (w 0x23fa002c0050d46 0x153c3a743818c92 0x2a462a7875294c3 0x23821a1c34312d5)) (q (w 0x21ee2d5887b006e 0x21e24b5cc3f0d0d 0x3b3c0934ab39f4a 0x283c4d74ad38242) (w 0x11dc0ca8562935f 0x2b56743864e832b 0x180256fc39315d9 0x69c5b746018236))))) (q (q (q (q (w 0x2c065b38f7e95f7 0x132a583cb671ba5 0xe4c2c74b0d8756 0xaa615a82a88b1f) (w 0x14ea58ace5f0cc1 0x321229dc40f082e 0x357a4dec641137a 0x2ca63c9840d0bba)) (q (w 0x3e0254ec08b1539 0x167e271859f15c6 0xbc0e98b090f45 0xb2c42e85bb1c7a) (w 0x7c41798a030c86 0x221441f8f30805f 0x1e8e72887a2907f 0x1e8c0e88be505ed))) (q (q (w 0x32dc3e78d3d0b76 0x221467087b10f42 0x17d401782fd10e2 0x162c0f88de1172a) (w 0x3242017c83f10ee 0x3cc20e8c8851a8e 0x20fc0f881d1005e 0x1a4c735402f910a)) (q (w 0x1e8e2898c6883a3 0x20fe11c8a1713f5 0x1f3c03c85511bd9 0x15e463c87ed1cc2) (w 0x1c2dc859f10fa 0x2b542a28877078e 0x16e42cf887d0a16 0xf1c4438bcf1106)))) (q (q (q (w 0xbc44288771f2a 0x1c1a2a2c879000e 0x167e6af861d08c2 0x21f43e7c6931e0d) (w 0x1d2c3f683b31482 0x11c4388faf0f66 0x292443c85451106 0x221401788570afa)) (q (w 0x11c3e788708fdb 0x292443c85451106 0x221401788570afa 0x21e627584da90bb) (w 0x15141ec87ed10ba 0x1a1a3f6c57d1492 0xbda42ec4dd0b2a 0x18f432286870b2a))) (q (q (w 0x13ac26b488789ae 0x1a3c2a2863d07b2 0x1a1c2be8a490d0a 0x13aa2a2c7ed0bfa) (w 0x2f3c60986850d1e 0x12bc2be85450bfa 0x1a1c2fa8cfe8fdb 0x1a6c7ca865110ee)) (q (w 0x220c43882970aae 0x138c023887693f7 0x1ec43d089fb10fa 0x15146098f070c9e) (w 0xbc42b8e870afa 0x1fb4441888510e2 0x1374254819e805f 0xf1c2dc8c791502))))))) (q (q (q (q (q (q (w 0x304c783869309d6 0x12bc3f68579005e 0x15f4559857d0a8a 0x11e1408708805f) (w 0x49c09281191c45 0xd8c2068753172e 0x67e1b0887f1f4e 0xbe442802f1f11)) (q (w 0x5d22a2c3cf0ac5 0x1d6a04fc09f01a2 0x18fc4b540d18226 0x67e0c8819e82eb) (w 0x1a4c7088c75049d 0xa3e2ed828e8afb 0x2c423adcc470471 0x1941f3425d84ba))) (q (q (w 0x215e0d78f6e8fdb 0x35c2438c5b9080d 0x31fc472487788ae 0x194468a851d0a5a) (w 0x21fe4a1802e90fb 0x1ce2441c7e911c1 0x25c239cc4930b7a 0x109451748858926)) (q (w 0x25ae02984049287 0x2c5a4b8c4df1e9d 0x23724fdc1910a9a 0xc440414a038a1a) (w 0x1b1c06f8f51017a 0x1a43da82670e6e 0x20e14d8ce10346 0x28be57382a51c25)))) (q (q (q (w 0x22da524c523156d 0x3e3c44c48b39166 0x2ace01b802e9133 0x261255bcc071625) (w 0x20a447549858a16 0x41407f8b1295ab 0x24de08289369613 0x342a588c0f31a4d)) (q (w 0x348425a4b399d1e 0x12fc3de83ec9677 0x2e060798a7e8f7b 0x3d9a5cecf3915dd) (w 0x2e7e5898c710d92 0x31c42ff8bd51625 0x138425086c91206 0x195c4c889749207))) (q (q (w 0x2eb618c82d492eb 0x2f4e0dd852b0ae1 0x309a5f2c64b11cd 0x149c1ce4c07884e) (w 0xf161e283fe873b 0xdc611c64911f5 0x2c4a61fc90b005e 0x32ec3bd4c5f8596)) (q (w 0x240c27084a10d92 0x2ddc46c864b11ce 0x208436e81911192 0x24343da86b7097e) (w 0x31a60798d0a9207 0x239a636c7ab12aa 0x2364481811b1706 0x23cc48688c918da))))) (q (q (q (q (w 0x13845eb49039216 0x7c4101886a97af 0x1adc6028127148a 0x3cc68587690dba) (w 0x23ec1e38bd711b2 0x193c47386490b42 0x232448689030c96 0x2d6c47981911216)) (q (w 0x240e4bc8b128407 0x80e61f82031005 0xc441be885d18b9 0x18fc17a890d1622) (w 0x26e447382f10c8a 0x308a4bccb5b11e6 0xb0c017897903f2 0xbd4485880305e2))) (q (q (w 0x23645c18be492f3 0x24324bcc90b12f2 0x2d1c01787bd16b6 0x37bc0d887df00ce) (w 0x200c1b3886b12f2 0xbd40f88c228f7b 0x244c01749799216 0x20dc4bc87bc9227)) (q (w 0x2eac50488d88f7b 0x192447d864b11ce 0x1f7c67786d512aa 0xd9c6f781b101d6) (w 0x1ae451049799216 0x1dec705850b1e4e 0x2a042bc88d9121a 0xf1c5d58b5b1e6e)))) (q (q (q (w 0x192432788fb0b42 0x24347058d0a8ef7 0x25545c18b5b11b2 0x242c473877b0f56) (w 0xbf4435880312f2 0x20dc3de82f9005e 0x80e46488f30406 0x1dee03c8087145d)) (q (w 0x80e485864b0405 0x21c23dec2f9005d 0x138c2438c23078e 0x25e65df8f0e90e3) (w 0x21c44bc80951845 0x138c62148719216 0x25e45a48b1292f3 0x80c4dc88e710e2))) (q (q (w 0xd5c73b42039192 0x150a1abcb4705ea 0x2bf224ec49d1546 0x14bc00545439402) (w 0x6ec57a8af30aee 0x19c1f648718d32 0x105c1e0849c87db 0xacc61d449d881e)) (q (w 0x12747358b3d0016 0x1a6466684e310e2 0x192c788449d8926 0x17a615985e890e3) (w 0x124c201873907ad 0xe84003802d081e 0x127624e85c31856 0x1a647358c7f0015)))))) (q (q (q (q (q (w 0x25e61e18db48e73 0x1ce24dcc0f31931 0x33d224ec203093a 0x192c40c47398bae) (w 0x39ac63f8f5c9403 0xffa510c2030d32 0x2efc00780110716 0x124c2718f191976)) (q (w 0x2a8e65d8bbe8717 0xe2a61fc4e315c6 0x12741018a210b86 0x37ec2f483568717) (w 0x1a6466682fd0b92 0x17a40f08c2a86af 0x150c17c86990b86 0x13941ce435786ae))) (q (q (w 0x150e32588e0873b 0xe2a2f4c33b005d 0xd5e101849d06ae 0x23121c5c6491189) (w 0xd5c1018649171a 0x12765f3802e86af 0x28860fa80a304f9 0x1772615c5490819)) (q (w 0x11e621184790f22 0x1e462858513102d 0x80a62ec64b11bd 0x137219dc02f0676) (w 0xac20a4c75977e 0x31f6214873498f7 0x293c5064c87950a 0x3246189891a9917)))) (q (q (q (w 0x27e24ddc3211375 0x355c46c49f98962 0x114424d4c99921a 0x326664c88028937) (w 0x356a64ecd2f107d 0x28542694a899512 0x3acc54a8b1289a7 0x10ce219849a942b)) (q (w 0x126e638895b1625 0x1c3a655c48f0aed 0x63c3004cb1864a 0x15f60dd857c8c03) (w 0x333e40b82211031 0x2a4fdc11b13f5 0x2302672c52f0a3e 0xbaa675c8cd129e))) (q (q (w 0x2c3267ac2c70202 0x8fa586c00b1ece 0x1b5436d891f0e6a 0x140c4f1423f864a) (w 0xc844fc899699fb 0x182434249f98a16 0x447a9875c9a0f 0x14b4294800b001e)) (q (w 0x4e609c81688a5b 0x116a3aec4a31ee9 0x2c14592445b8786 0x15842778710960b) (w 0x343e29b8818964b 0x34566728e490719 0x2b12203cd1d080d 0x338c7764d1d864e))))) (q (q (q (q (w 0x2062671c48708f6 0x1f22693c891064e 0x392428f87c9801e 0x443e44d298a5e) (w 0x32ae0dc8caa8f93 0x1f7a4e7c609139d 0x3c77647cb8f96 0xc9c63e8ac28fbf)) (q (w 0x149429c87c898fb 0x34f618987629a6f 0x14ce29085330f91 0x121c3e446778cee) (w 0x4940718b96890f 0x33bc4888e609adb 0x35c65cb81249223 0x363e0758df7097d))) (q (q (w 0x35926d6c1871531 0x108630f86270842 0x267e195899f097d 0x338a6b2c19b1c11) (w 0x29545528409094a 0x14bc6554daf8746 0x36d615480289957 0x181e3e68a690c0d)) (q (w 0x3312534c33d005d 0x1a445f182b30b86 0x378651486349b83 0x33060db82bd1981) (w 0x17fe29a84e10bfd 0x290a6f6c1ad14e5 0x142c4308df1820a 0x14d46f84df789fe)))) (q (q (q (w 0x382673087cc9bf7 0x1d62009c013005d 0x13740c080511bee 0x1284289880d14e6) (w 0x2d6c437850b10c2 0x1ab47338a9a94e7 0x2a6e2a7840d0ea6 0x144c40681ad14e5)) (q (w 0x214a539cb5b10de 0x37de2d08339046a 0x19402e86dd1535 0x209c3278f0b0f6a) (w 0x218c25087eb14e6 0x21845f3802f151e 0x144c285850f101a 0x156c2778b5b10de))) (q (q (w 0x217c434885b0ab2 0x1faa2adc86d1bee 0x278431a4a9b8322 0x34ac1888ae70c0a) (w 0xaf43488513101a 0x27865ad886e8c6b 0x1584435845d0c6a 0x33a43e68a9b187a)) (q (w 0x1e143d5891f0ab6 0x217c6fb864f0f66 0x29cc431455b90da 0x156e2ad8827151e) (w 0x1d6457185ff1545 0x12842708bd518e2 0x218454788630c6b 0x21bc289850b101a)))))))) (q (q (q (q (q (q (q (w 0x156e27f855b16b6 0x342c14f895519a9 0x12a41c780f30222 0x13746e087eb0c82) (w 0xbc4368959177e 0x7e4656429f968e 0x1374436864505ee 0x28945224a738792)) (q (w 0x1da411a86b71e4e 0x19242d08d0b10ce 0x2896079886d0c9e 0x289414f86571321) (w 0x3cc35985d718da 0xbc53987590fd6 0xa7e31a8861168e 0x26460c880f314f9))) (q (q (w 0xcf462882f905cd 0x345c43542e7805e 0x152411a877f081a 0x2d5c43389550a9e) (w 0x1ab432485a11a16 0x31b408c81150c9e 0x216c07989910322 0x382217cc86d10d2)) (q (w 0x11043d9848b0f0a 0x1f4451283a1011e 0x3bc45e18f3710d6 0x1acc41385d7035a) (w 0xb9c3f580f305f2 0x218414f8007002a 0x1f3214fc55b0c6a 0x714730803b00f2)))) (q (q (q (w 0x28943d989b90f0a 0x1f443ac83a10876 0x54c0ab886b005e 0x218429d87eb14e6) (w 0x3bc45e18b471bda 0x54e32e85571706 0x1864433823510d5 0x193c2b186490b42)) (q (w 0x3cc6368f1d0d66 0x55e0c8886d05f2 0x55c173cb47005d 0x148c364895882af) (w 0x218425084e10a6a 0x54c41387eb02ae 0x34aa0a9c55b053e 0x2cf43e681578682))) (q (q (w 0x35cc43584730d22 0x1ecc3c28191141a 0x156c3f5886d0c9e 0x21b40a9885f1bee) (w 0x37ec6348860853f 0x39843e680a10eb2 0x21ac01787eb12b2 0x37b40c08f370c42)) (q (w 0x209c0d68bc3168e 0x1ecc4aa8785053e 0x54c6fb864f0f56 0x54e4f0855b10da) (w 0xde01780371959 0x2d6c437899b05cd 0x96c0a987eb101a 0x2345978a1482a7))))) (q (q (q (q (w 0x18f4263429f8a6a 0x54e0a9886c85f3 0x54c43286130f9d 0x54e436864b10c6) (w 0x21ac4368b8d1959 0x2ae453a415382a6 0xa4040433d901a 0x13479f40298192)) (q (w 0x21dc0458a970182 0x3acc54a87588183 0x4840bb809e8743 0x19402e8b971cce) (w 0x25642f3886e813f 0x36a20bbc4ed0a06 0x1ecc3a58e2f0ab2 0x9473344c7895e))) (q (q (w 0x27c1f18127024a 0x3564361873b098e 0x1c4420687070ea6 0x1b9c36e8737034e) (w 0x1ecc3a58e2f0f6a 0x21aa04fc13b095e 0x27c2778177187a 0x69c434885b1f4e)) (q (w 0x1d2c30380b50f0a 0x54c42c864f0f66 0x365414e409f8766 0xbc281840d0e2a) (w 0x29c4fa8a5710de 0x158422e845f0052 0xf64434885b187a 0xc4441381ab016a)))) (q (q (q (w 0xb52014c26504fe 0xe4c5da802f1552 0x3b14014855907be 0x6ac1d08311176e) (w 0x1adc0d3809f104e 0x13fc30387850f6a 0x1ecc3a583b31c5e 0x21b40a988590c9e)) (q (w 0xa625083d1079a 0x37c52c8c89005d 0x3345218758813f 0x19402e840d0d5a) (w 0x2e641c983e3183a 0x69c434885b013e 0x13fc3c287b50d6e 0x1ecc3a583b31c5e))) (q (q (w 0x21b40a988590c9e 0xa4406850507a2 0x2d3c06d87588053 0x35a4581409f93de) (w 0x29bc2f585790b0e 0x256404f802f01e6 0x203443789ef0af2 0x67c286850b104e)) (q (w 0xf341e8802910c2 0x1adc36e886910b6 0x1e143d589550f6a 0x21b432787b309fe) (w 0x290a014c86d04b6 0x2d3c3ac809f9ece 0x192c43183cd07a2 0xbc4368861020e)))))) (q (q (q (q (q (w 0x24c452b8b7c81b7 0x304c04381df0206 0x12bc32584eb10c6 0xf642ab802f01b6) (w 0x158c22e885110d6 0x6ac3c281a70052 0x193c3d9874b0c0e 0xecc436815310b2)) (q (w 0x2b64154875a81b7 0x6ac3ac8081026a 0x4d643983ce8207 0xf341e8809f0205) (w 0x41465a410388ba 0x218412d83d10206 0x25541ec80db12c2 0xecc3a586070f56))) (q (q (w 0xa42b1885110d6 0x193c3d98785034e 0x36e436815310b2 0x203435b8eef1565) (w 0x193c3da882701b6 0x36e0a9885910da 0x21bc1e78321101d 0x36c2a485fd170a)) (q (w 0x158c2af886b08be 0x247c3c2802910a2 0x1ed43d587b30e6e 0x69c42d886d0c9e) (w 0xa6656815310b2 0x2f5a06dc5bd0b51 0x41c01741038782 0x5de5cb8a92820f)))) (q (q (q (w 0x45c69f80170d45 0x49c4ff8993023a 0x1b543bf86b50242 0x5e07586b11562) (w 0x60208bc3211301 0x24820a5c1830296 0xba1d0c46d0bb2 0x140c50842c7858e)) (q (w 0x14ee0a98858898f 0x156e0cd80eb1d75 0x1a2a2d4c48f1d55 0x176609d8de50366) (w 0x17662ec8569124d 0x2422303c64911a5 0x4ec0d98de50bb2 0x250c23583e68bb3))) (q (q (w 0x87c171822288d7 0x349437281488c33 0xd1c01746358a2e 0xba6174802e868f) (w 0x42a175c2eb005d 0x404017410b859e 0x426084802e8203 0xba171c2e3005d)) (q (w 0xbec017468b9266 0xb0e161802e85f7 0xba16ec2dd005d 0xb1401742df85be) (w 0xcd619a802e858b 0xba0ebc1d7005d 0x77c01741db83b6 0xbfe16782fe83bf))))) (q (q (q (q (w 0xd4a0f0c2cf03c1 0xb3c5254353859e 0x1b0e4ed802e8d67 0xba373cad1005d) (w 0x2ed40174707969e 0x1d6e5be802e8e2b 0xba42dc939005d 0xb3c64246af8d5e)) (q (w 0x24265a9802e90d3 0xba490ccdb005d 0x235c017492793d2 0x24ce52c802e91af) (w 0xba087c2cf021d 0xb3c1a741d583aa 0x24e66c5802e869f 0x381a4a1cda7005d))) (q (q (w 0xb3c6ff4981859e 0x264e5ec802e9323 0xba4edc2cf1439 0xb3c70549e194e2) (w 0x27fe51c802e93d3 0x378a422c845005d 0x39540174a1d859e 0x19ae167866a944b)) (q (w 0x253a4dac9b5005d 0xb3c183494f859e 0x1ae616786b8860f 0xba51cc2cf1c6d) (w 0xb3c66c4a4b9822 0x1956167865494af 0xba170c2cf05c1 0x159401744ad895a)))) (q (q (q (w 0x29661678d428acb 0xc021a4c349005d 0x3f40174301859e 0x29c61678b4c81fb) (w 0x185a539cc4f005d 0x354c0174617859e 0x26f616789bc94fb 0x2fca54accf5005d)) (q (w 0xb3c6754a97859e 0x19be337802e859f 0x12e2017c619005d 0x175c55f401d803a) (w 0x22c62bc88b08c33 0x6ec5008abb05cd 0x2a6e4678ccd15aa 0x1ac24c9c99310e1))) (q (q (w 0xd5a551c7ab01f2 0x7247b5820d0b62 0x38641c1886304fe 0x2aec5008a9b0d26) (w 0xc443818ccd15aa 0x1eac4aa801d1546 0x1fe446787b501f2 0x8d4789886281f3)) (q (w 0x193c43885a11c32 0x2aec50080f90393 0x3e66668ad5119e 0x233c55d81c91401) (w 0x2b3a0e4cccd15aa 0x111c3cd8e2704d6 0xe0c13f861f0c4e 0xc4418c85070cbe))))))) (q (q (q (q (q (q (w 0xb5457c84b70972 0x16c407989550c92 0x2341cf844084d7 0x2a6c471826a888f) (w 0x1adc38187ab01f2 0x7243d887a10f6a 0x280470c88630d26 0x333456a88cf1576)) (q (w 0x14bc246891481f3 0x31fc1ec88e509ce 0x39ac07c88e706ae 0x2aec5008a9b0d26) (w 0x3e66668ad5119e 0x93a135c6991385 0xf92127c7bd0dce 0xb6a373c20b15ee))) (q (q (w 0x246c46741c7838e 0x7260e487b50d6e 0x2b540e4832901f1 0x93a07cc7f9199a) (w 0x184c07c89930d26 0x14bc47240f99536 0x28041358e6b18fe 0x239c34c88451576)) (q (w 0x333456a8a9b01f2 0x61c74b40f9919e 0x93e29a87c88393 0x316c2c3426b8a46) (w 0x21163498cb28f37 0xf34185864109b9 0x270e66b890e9327 0x251e03989471171)))) (q (q (q (w 0x13944d3863d0d05 0xc9c0cd8c949403 0x21b45008693113a 0x242c41189d70b8e) (w 0x269c27f852b0c82 0x197440283a318a6 0x270e1ce84e51386 0x121a4d4c9a91509)) (q (w 0x2c8c308447b88f6 0xf1c3208f08890f 0xa6c50c4395872a 0x104254dc1a31403) (w 0x5f43f980a10256 0x2aa65138eb50302 0xb16162833505d5 0x15da19ac1bb1045))) (q (q (w 0x138c71f8af517e2 0x276444e4abf986a 0x117423b8e4493b3 0x2b8e5d088ca95a3) (w 0x37a257ac3171961 0x393a2edc5db1aba 0x147c21a4af798e2 0x29c4015838c9647)) (q (w 0x314c2528ce307fe 0x295455283a31b5e 0x146c49a8010954b 0x31ea008c80b0a4e) (w 0xe8c4d38401183e 0x80c44d4b2f8942 0x11ec5df8b2e968f 0x149c28d84e30f92))))) (q (q (q (q (w 0x2b72008c0111016 0x195c33f4b2f835e 0x364c1fb84d4969b 0x23dc4a088ea87ef) (w 0x88441444d591ba 0x19446ed86828443 0x197c2cf48298aae 0x73416a84b70dd2)) (q (w 0x29140798abd0bea 0x227c57c8ab3172a 0x1adc44b88891052 0x1eac48f89550f6a) (w 0x16bc32787b10f42 0x22340fe855705da 0x1fbc0798e15113a 0x2acc32787ab12aa))) (q (q (w 0x22342ab82ed0b5e 0x22740fe8aaf072a 0xbb44a0888e85db 0x16bc44c889a85db) (w 0x138c26d4395913a 0x20a6446859f878e 0x22745228adf1409 0x2504447882912fe)) (q (w 0x3eba444c5791566 0x20a444e88890f56 0x22263d784dc9053 0x2acc17f88290766) (w 0xbfc444482983fa 0xd2a44bc1fd1566 0x20a40fe88970b26 0x164c17688588b27)))) (q (q (q (w 0x164e55989d085db 0x16021a1c68d0685 0x20a61cf85e30b86 0x239a391c7230f25) (w 0x1d2c3da870300d6 0x16d43d887a10f66 0x24e0188092912f 0xc8418f8d0f11d5)) (q (w 0x30c421585dc9133 0x1622502c3210cca 0x357a557c5c703ae 0x1022205c40b184e) (w 0x21c255ec5c31dea 0x23a444888e7171a 0x2d4e44c8890969f 0x37e253cca790ef1))) (q (q (w 0xcac3584b7d850a 0x2e5e4f388e8970b 0x150433885e109f5 0x23ac4cd87f88ce3) (w 0x18b433f4ba19032 0x8441794bb58c52 0x3545da8f1f0436 0x269c015810b00fe)) (q (w 0x11f433884a309ea 0xffc2178493092e 0x10be2e183a3080a 0x13d44d38ba718c9) (w 0x196c2a08bb58946 0x2f5e73983d71d6e 0x1ff25ecc6491039 0x2fc64cd8be78c92)))))) (q (q (q (q (q (w 0xe8c4b48c4b0ce1 0xe0441ec83d0b86 0x155c1e38bd917e2 0x17846ef887092d3) (w 0xe8c32589691742 0x14a462e4969885e 0x14a45eb842e8a53 0x1a64442452992d2)) (q (w 0x23944bc8870910b 0x1fa472ca550746 0x26f40de89a70056 0x170c1d188850aea) (w 0x221634c87c50926 0x14a4293864b11c9 0xac4de89a68a53 0x782472c3a300f6))) (q (q (w 0x192447649798432 0x14a400883c7137b 0x208a294c42f12d2 0x201448788f51336) (w 0x14a4008883d0022 0x103c32d83d6907b 0x1f0c2eb8e028cb7 0x2bbc10c86b70c66)) (q (w 0x221468f889d03c2 0xfc44728e7308aa 0x170c1d18e5307ae 0x201441e842f09fe) (w 0x14a448781c51046 0xf6c5da86708433 0x196c2e182190786 0x86641e8529085e)))) (q (q (q (w 0x394c68f89790c65 0x19ac5f6803508aa 0x312c60085e11a22 0x10bc2e183a30432) (w 0x20f429488e9100a 0x175c13f8a188433 0x22740cd868f0c6e 0xfc47398455110a)) (q (w 0x162472983d7121e 0x208c10c8eb71b9e 0x10bc2e183a3100a 0x150210cc83d0a52) (w 0x190403a88290f8a 0xc044d38c01152e 0xe8c10c800714e2 0x3a2c08542198b86))) (q (q (w 0x130c2658641094a 0x8662e183a30432 0x20a403a8ca3001d 0x19042518869071e) (w 0xe8c2618aa112b6 0x3b921f8c2190b86 0x1f7c434838f08fa 0x10be2e183a3094a)) (q (w 0x3e007847d0789 0x8442ce878d1171 0x160424b862900fe 0xe4420283ff136e) (w 0x10bc4d380ff071a 0xfc429a8523001e 0x8461d185c30432 0x148c10888e51579))))) (q (q (q (q (w 0x170c1d1821907e2 0x3c51284148423 0x269c3ae86410fbe 0x292c2e18107134a) (w 0x19c210cc3a30422 0xe3c1ff84c30926 0x170c1c68411082a 0x8641d182111496)) (q (w 0x3c2448ef28723 0x2894320885a801f 0xe8c0078390878b 0x3e2e18211078a) (w 0xe462c482e315d1 0x170c1e28643134e 0x128c1d182111496 0x18a433f43f1801e))) (q (q (w 0x106477984f507e2 0x130c52585c3078a 0x3c25183a30422 0xfc4316839087e3) (w 0x10643218ef3134e 0x84452585c3078a 0xe4600784a30746 0x5ec69a818b0fb1)) (q (w 0x2994677417b830a 0x201447a87e102f6 0x10140248871109a 0x8642bc84d70722) (w 0x13fc4d380df14aa 0x117425184c309ee 0x3c20c8ef3092e 0x170c1088a4b078a)))) (q (q (q (w 0x307c202417b8746 0xb7c323418b8792 0x130c27a817b136e 0x84400784a3134e) (w 0x21c2007c5c30746 0xfbc6e4800f09c2 0x128c3ef417b801e 0x1a4461d4211894a)) (q (w 0x12c17b42198572 0x20a43cb42df8806 0x375a1c8c63b0cae 0x128c21743c58746) (w 0x1b8c1a98a8a87e3 0x195c29184f717c6 0x10463258b4e86a7 0x3c270888b10e1))) (q (q (w 0x138475b8870882b 0xf0c4384419801e 0x100c32d83530016 0xe8c0f08007005a) (w 0x3c0bd84e10b86 0xbc2005c4150832 0x105634883c385fe 0x138400580b710e1)) (q (w 0x21c2005c3c5001e 0x3c27084199566 0x180c5e8400b8016 0x93420a8638885f) (w 0x17942c085890c86 0x5ec2e183a31be6 0xb7e78a82de849b 0x1d413e80510805))))))))) (q (q (q (q (q (q (q (q (w 0x78430282a303d6 0x190c16489b70472 0x5ec2e183a305be 0x2e9c17b42a3849a) (w 0x261c10d820f0806 0x5ec2e183a303c2 0xf5a107c2a3049a 0x1a4460b421b885e)) (q (w 0x100c10a82ff03f6 0x190c74082f70436 0xa8c10789b70c76 0x3c27085c30746) (w 0x86c201420f82f6 0x1c01a802b136e 0x13842e183a3041e 0x32720bdc17b001e))) (q (q (w 0x170c126817b0af2 0x21c20bdc00f097a 0x344c414821118ee 0x13841d1817b18b6) (w 0x138420c800b001e 0x40445c400b801e 0x279a0bdc92103aa 0x2c47481d59d6e)) (q (w 0x279a107c00f09c2 0x138410ac8e91566 0x25ba10dc00f0016 0x134c3c483b30dba) (w 0x18ec341424d8abe 0x1a441d185e50b02 0x312474942a38b86 0x86461d886d057a)))) (q (q (q (w 0x15040ce832b01d6 0x1a4448788f51046 0x93608d824c8433 0x86429a8c7f0fe5) (w 0x201434882a306a6 0x2c1e2821b09ca 0x86610781c5001e 0x151c2b189b1079d)) (q (w 0x2844397877f0a96 0x227419081a70f76 0x243c10781c50432 0x22dc40284ff078a) (w 0x2c47484e511ea 0x86610d800f09c2 0x1f846e8846f0459 0x2ab43e18b1d0d6e))) (q (q (w 0xdd42b18839079e 0x1dfc2a585470a9a 0xf643dd8a110e5e 0xa8e1908905116e) (w 0x69c4e9836506e9 0xc8470743538642 0xd96005889d0436 0x28cc6dc87191ba1)) (q (w 0x1f841b28c0b06a6 0x20e43938aad163a 0x22dc2a5854d0e16 0x143c2818321120a) (w 0x227440281a70546 0x184c27088e90436 0x3c272800b11ea 0x36e42328a3286a7))))) (q (q (q (q (w 0x1adc3c287c30ac2 0x8a61148dd10e3a 0x1cbc2b0822d06e9 0xb4c38e897f0f0a) (w 0x385a1b2c1a70642 0x3cbc60582db01de 0x1e2439b86dd0d6e 0x8a41b284650ac2)) (q (w 0x8a60d385fb0642 0x344c62d88290421 0x3a421b2c2190746 0x37c07f8a99163a) (w 0x3b7417f87ae878b 0x344c62d882907e2 0xd4c11487e1078a 0xe8c15185030a1e))) (q (q (w 0x23a448288b70c26 0x20140d3821909c2 0x86c19084e511ea 0xf64007800b113a) (w 0x15842378d3e8453 0x16403087850d46 0x37c16d8e930e3a 0x125c23e87e106ca)) (q (w 0xc8448288b708ba 0x201444e81a70bf6 0x2c47484e511ea 0x16610d800f09c2) (w 0x208a030cda10435 0x9fc11482a3973a 0x164030872f06ea 0x22740d3821b0642)))) (q (q (q (w 0x139400588f5100a 0x19d44874059801e 0x71410c800b00b2 0xcfc34b8ddc80b3) (w 0xe140ac82a280c3 0xfc468982fd06fe 0x139447a88051876 0x864030890f038a)) (q (w 0x86c007800b0b86 0x16415c81d90746 0x33ba02cc0590d22 0xb7c24b87e112c6) (w 0x190c7cf88b910da 0x37c0f085e50b02 0x86402c88691a26 0x86c0e283a30b86))) (q (q (w 0x2c40284e511ea 0x7ec17b4061801e 0x1604321806114e2 0x344c11880b70bca) (w 0x170c10c886903c2 0x16602c821b0746 0x316c1b28c7713cd 0x23a41d18059006a)) (q (w 0x86400784e10016 0x3e32688e88017 0x215a005c00b041d 0x208c41c8a5508f6) (w 0x69c0cd818f11ea 0x245201ac805113a 0x11ec27281850a56 0x16601a88f514aa)))))) (q (q (q (q (q (w 0xd447a84e51a9d 0x16441181871072 0x3fc6574059900a 0x2a47d58b1c80c3) (w 0x1bbc10840b788fe 0x2dc13584c30936 0xd40c283a300c2 0x64441c81a50fc2)) (q (w 0x201402c819d1046 0x1f240978178816f 0x61405086ef02f3 0x64441c81a50fc2) (w 0x201402c819d1046 0x2c4c3bd8a14841f 0x11fc7d68b1c8433 0x61410c80a1041e))) (q (q (w 0x20e40d287e1006a 0x1640ce88230322 0x295c24e420f900a 0x4b46a0858702be) (w 0x277415b85f30662 0x14dc23f8b1d0562 0x83c13584c10a6a 0xd40c2800b0746)) (q (w 0x64441c81a50fc2 0x201402c819d1046 0x6744118aad016e 0x201402c81911072) (w 0x1662a6824c806b 0x23a447a8aad1072 0x13fc29583fd07f2 0x3fc7cf80611a02)))) (q (q (q (w 0xe8c03c80731626 0x23a205bc035100a 0x18468083fd00b2 0xd440283a301fe) (w 0x16629588f509fe 0x23a408d8bc51991 0x13fc01a88051a02 0x2132107c52b11ea)) (q (w 0x83c06f81051222 0x13fc29588f500b2 0x15c402800b1216 0x11dc2e940598fc2) (w 0x23d427289148433 0x2c48580df0432 0x16440588e90fc2 0x26da10dc805016e))) (q (q (w 0x24b41fe82530126 0x3e7c10d84cb18b6 0x103c05b83a300b2 0x132a02cc839082e) (w 0x23a2049c3a3041e 0x22e40c5820f8432 0x18404980df020a 0x11ec1fc83fb11ea)) (q (w 0x242c1d1883900b2 0x1f8402b88050016 0x52a02cc417016e 0x3fc08288b9015e) (w 0x11645e8409380b2 0x4ac2e3817f13ae 0x2c1d188b900fe 0x25c0c0407f881e))))) (q (q (q (q (w 0x1e6a04bc6c70176 0x398431384ff0bae 0x169c04b87890f4e 0x21b475b829911fa) (w 0x315c03f807b005a 0x37f47b788f508ee 0x2014005890b0746 0x2dc3f08057006a)) (q (w 0x27b202cc09300b2 0xfec26589a70a6e 0x103c049805907f2 0x29a202cc00b0746) (w 0x22e40b480751472 0x26dc2c0802d087e 0x344c62d83fd0422 0x9ac7cf83a30996))) (q (q (w 0x1ae44db407f80b2 0x24e00583a313e2 0x11dc3138b4b19dd 0x245447a40978532) (w 0xff452c85d7012e 0xe8c04985a107f6 0x1d402680df100a 0x2dc3f0890b1172)) (q (w 0x9ac7cf8105109a 0x1fc083800b00b2 0xff450e89d68127 0xe8c04987c90602) (w 0x41445c8075020e 0x1641358f9f00fe 0x190c17b40938016 0x41445c804b0126)))) (q (q (q (w 0x1641358f9f00fe 0x12c17f82f280b3 0x7f41e1407f80ea 0x24c7c9849e8127) (w 0x13fc29b890f0642 0x22e2049c805113a 0x3e7c62d810500fe 0xe8c27288f50126)) (q (w 0x24e321800b1216 0x25e48783211351 0x130c06f884d0a6e 0x24c03089a7126e) (w 0x2c48583a30c82 0x1f82049c89d006a 0xfd4436894714f2 0x275c19083fb0b8e))) (q (q (w 0x14d429b88f5121e 0x2c1d184ff0a56 0x2be0308093113a 0x130c24d864500fd) (w 0x275a03fc3a3015e 0x21347cf85350a6e 0xb412b81e103fa 0x1fc1fe89b70b02)) (q (w 0x1fe00583a30126 0xe8c5578cb90d15 0x32e43ad40938016 0x4ac41c40af8af6) (w 0x7144ce811b0d5e 0xa5c2d380af0b12 0x15e447e809310da 0xb1c29a853713ae))))))) (q (q (q (q (q (q (w 0x2c48583a31f3e 0x227402b8035100a 0x1fc0838d0111d2 0xb7c45c40b787fa) (w 0x190c0578589005a 0xe8c29a853713ae 0xff403f81070016 0x2292057c0b707f2)) (q (w 0x166c3f088fd0b4e 0x12c0e285d7109a 0x26dc2c08a2500e6 0x2dc0578c5b095a) (w 0x13941fe83f311ea 0x41c402890b0746 0x296a057c00b00fe 0xa5c3f084771642))) (q (q (w 0xfec1fa886d128e 0x275c34d80930b42 0x14dc322864111ea 0xbe44d284ff0a56) (w 0x2bc03084cb134e 0xe8c44e807f020e 0x18601a800b1216 0x23a408d854d0ed9)) (q (w 0x15c01a88051a02 0x2c48584771072 0x6ec47a81b70fc2 0x1fe0308059035a) (w 0x37c0ad880b041d 0x23d441c87e100fe 0x1640dd81ad036e 0x2014005890b00c2)))) (q (q (q (w 0x18613d818280b3 0x243c03fc66b13cd 0xd409386d5170a 0x16441180eb00ae) (w 0x1d40bd4093900a 0x4fc730407590da 0x1b143c28cfb017a 0x1cc439987350dae)) (q (w 0x3982057c477052e 0x11dc0a0813d0de6 0x50c36280bc816f 0x2dc09389110db2) (w 0xa5c23b80af1ea2 0x166538004815f 0x3a4380811d0f0a 0x169c5d7820d133a))) (q (q (w 0x2a540e28ab311fa 0x201448288b7095e 0x2de066889d052e 0x28d40938ea10009) (w 0x1cc439a86d70f0a 0x33405b8311150a 0x1f8403c80731172 0x12bc44e8075015e)) (q (w 0x15c01a8905116e 0x242c40280591046 0xb9a002c0930016 0x243a002c0050126) (w 0x2e0c47440759336 0x12c4a14005800a 0x164015810b1626 0x1447a800b1386))))) (q (q (q (q (w 0x15c01a8f168127 0x243c195880501d6 0x16441184a519a2 0x13941d180931496) (w 0x2c4a002c00511ea 0x16668089090202 0x23a4049c5b913cd 0x13845ea8058815f)) (q (w 0x13044b588b880b3 0xbac54a802f0212 0x10ec2f98cb904a2 0x2de39488b8805f) (w 0xbac54a81090982 0xbc05ec6731a22 0x75c5578ee70c86 0x1400583a30b8e))) (q (q (w 0x14c337889c805f 0x22e441184051292 0x2a5408381090982 0x2f44878cb905d6) (w 0x2014005890b0746 0xbc43684ff000a 0x2da017c43b0bae 0x344433684bb1496)) (q (w 0x77c0ed857b0be6 0x1400583a3005e 0xb744db402f8876 0x340400740b78c86) (w 0x16242bc82e311fa 0xe8c05b802f0b02 0x162017c0931226 0xbc47480938942)))) (q (q (q (w 0x244c17181d4805f 0x2de017880b11d2 0x2f6017880b172d 0x100c16084510421) (w 0x16e425683cb1a92 0x316c05e84a50746 0x141d180b71a26 0x2bc204402f805e)) (q (w 0x139452a801108f6 0x2be00283a311ea 0x201200bc3a1002d 0x1d6057802f00ea) (w 0x171c4eb857913cd 0x2f600583a3016f 0x38c3518a9f1d41 0x1b6c569410981de))) (q (q (w 0x34fc20681091562 0x24141d084430a8e 0x2f44368a11116e 0x9ac29a810311d2) (w 0xd440280751046 0x243c057800b1216 0x3b8a03ac4ff005e 0x2b4205ecad31d42)) (q (w 0x1f845b680a91f56 0x332473085631072 0x246432683bc8213 0x13cc0948ef11072) (w 0x2f43a1840d0a8e 0x110c48288b71d42 0x2dc43640bd923a 0xbc1d183d9017a)))))) (q (q (q (q (q (w 0x4243be87890dba 0x14057810311d2 0x2c4858805006a 0x4243bf891f1e8a) (w 0x9ac29a810311d2 0xc84195889d1046 0x1401a880500ea 0x243c057800b1216)) (q (w 0x5a03ac4ff005e 0x6c421e88230656 0x5e4828805116e 0x3d0c05bc60b1689) (w 0x39843f080170d36 0x20e433087c10f0a 0x242c2ab89230a9a 0x3caa00bc805121e))) (q (q (w 0x155c5d48b91035a 0x1dac02d8e9c817b 0x42608d854d122e 0x17ec08480bd1071) (w 0x25f4689886d0c7a 0x3e7c5898015020a 0x5c28985031046 0x10c42eb83b30796)) (q (w 0x71412b82c1087e 0x16e475b89d70b02 0x241445b83a30af2 0x2c4858005006a) (w 0x202c474802f121e 0x279c40280af00ea 0x1603a880b11d2 0x25fc0a2802105b5)))) (q (q (q (w 0x40c68840178dbe 0x23a201ac0051016 0xbc002803500fe 0x1a3c63f4035900a) (w 0x1fe4a0825a80eb 0xbaa020c0410d59 0x11cc6dd40af83b6 0x235c0438bbc817b)) (q (w 0xdd41208c308213 0x5d41a5411d8642 0x218a09ec2f109ba 0x4f209fc64b1706) (w 0x218c250815305fe 0x14d460a413d8c96 0x193c5d88ba48287 0x2acc4298028828b))) (q (q (w 0x1fc432885f09ba 0x192c43187eb0942 0x1fe436813f027a 0x21b209ec31305a9) (w 0x11d4041413f8c92 0x56e0798e4c8107 0x326a0bac3211ad5 0x33840bdc7b50d6e)) (q (w 0x54c42c807f10c2 0x335c437886d101e 0x219c42f87eb10d6 0xa426d417f827e) (w 0x96c0bf886509d6 0x1fc436885f0672 0x5fe33a80298fd6 0x21842858a23101d))))) (q (q (q (q (w 0x75629d818b80fe 0x19a4347862f12b1 0x218c59b85b70bfa 0x754432886d0c96) (w 0x1fac014817f10de 0x3d6a014c13f10ce 0x335c437417f88e2 0x1d641cf8c3e83ab)) (q (w 0x11ec2038b0507fe 0x16e42bc809509c6 0xc2c4ac4095878e 0x1fac0c5886f13e2) (w 0x25443288590af2 0xa42dc815306f6 0xf1c540813f10ce 0x4fc433802906f6))) (q (q (w 0x4fe359880e8053 0x3c1a0c5c0f31cd9 0x86632e820f8d36 0x218207bc0f71499) (w 0x356210dc07f067a 0x2d2c0934229845a 0x20341938a1e845b 0xa427f807f10c2)) (q (w 0x1fc4308ab90a76 0x4fc3f541d583aa 0xd9c27f853110de 0x4fe014807f10c2) (w 0x9060ed8b3d1e0d 0x754436813f1959 0x7564aa8960827f 0x282a09fc13f0a75)))) (q (q (q (w 0x193c25981c50b42 0x1adc4c5896705a6 0x219c3e187bf0af2 0x218419086490cca) (w 0xa427f886d00fe 0x21b401b815310b2 0xa8e01b886c849b 0x158c2388b7f10d5)) (q (w 0x1fc43081a11b36 0x209a158c15310b2 0x1f340c281971d6a 0x216427f8d0d0ac6) (w 0x21b20a9c47102a6 0x54c3c0898b19c2 0x14e44ac8f9b10d6 0xa8c158880d0a4a))) (q (q (w 0x4fc432802909fe 0x4fe126886f10be 0x86a0a9cd9d096d 0x1fc430880d1306) (w 0x1acc3f5421b806e 0x16e41858d3710de 0x192401b88670af2 0xa427f807f10c2)) (q (w 0xc8409a4029827e 0x28dc1754037888a 0x86c1b3802880ff 0xa629d886d04b6) (w 0x2a3c43180951959 0x21b409f802910ca 0x2efc30189288053 0x4d606f82ea812b)))))))) (q (q (q (q (q (q (q (w 0xc3a09fc51d0a59 0x253c4e8421b8b6a 0x96e2f587c8849b 0xbda04fc105013d) (w 0x36e458a41f583ea 0xac65ca80288547 0xa2160c4e31b09 0xb7e18882dd93fe)) (q (w 0x3e82171c4ff1bc1 0x2e3a179c4371f4e 0x6402043018b6e 0x236a00cc3e707be) (w 0x2092020c90f0a16 0x30c2187c7911406 0x26243e184b91872 0x3cc16a871d0d6e))) (q (q (w 0x75c01443398642 0x103c20b853c83af 0x163466386d8867b 0x1b451f8acb024e) (w 0xcfe0d382970b4e 0xe08f800300dd 0x151208fc69510f9 0x1eac48f87b50e6e)) (q (w 0x10021a5c7b30f0a 0x89401443539dea 0xd9653387ca844b 0x2b6446b8c4713c1) (w 0xe166b787f286f7 0x3cb4596844f0c6d 0x16dc3488dc90bfa 0x16dc56387968743)))) (q (q (q (w 0x1a442fe8b4d166e 0x31e41c843bd965a 0x18ec1de85b70742 0xe4634885fd0d02) (w 0x2da2159c2b304bd 0xf0e0d38375150e 0xf162d285af11f9 0x60411880a103f5)) (q (w 0x139452943cb9636 0x1ff43248804879f 0x24e40538dd487af 0x359440482f70302) (w 0x66c0c781850586 0x192441c43e787ae 0xf9c1618d9f106a 0xf9e49c83d7031e))) (q (q (w 0xf2a1f8cc5d11e9 0x1f6441982f71272 0x61416183e71036 0x66c0c781a70346) (w 0x192c3f043cb87ae 0x63c3fd43d78fae 0xf2a1f3c9c11066 0x66c40243f59566)) (q (w 0x2acc47643f99046 0xff6324883487f7 0x3a674b80e90521 0x32921ffcc831141) (w 0x152434386d10bea 0x11b43c287a10abe 0x35cc3d987b108c6 0x283c61644018c9e))))) (q (q (q (q (w 0x65c18e8d550da2 0x10160da86f88807 0xa2203c873098d 0x6ac37744098b92) (w 0x10be3478e2a882b 0x2c32218cc690441 0x103c7c74437820a 0x10f62488cc08877)) (q (w 0x2cf2227c4a91101 0x17346ba44598d1e 0x11f62d38b7c88cb 0x2852244c5cd1465) (w 0x21c229449b8356 0x128e0dc857088a7 0x176a252c3210d61 0x3d400b44a98b9a))) (q (q (w 0x20e2d78082802f 0xa7a07ac1b1145d 0x69c54441b18356 0x76078801c853f) (w 0xa2078c4e51549 0xab401442ab8556 0xabe1578028855b 0xa215bc2b70051)) (q (w 0x171401442b98572 0x12ee2dd8028895b 0xa2260c5c70051 0x170401444d38b7e) (w 0xbf617e802889e7 0xa215dc2bb0051 0x84c01442a18542 0x1f603e80288427)))) (q (q (q (w 0xa203bc0770051 0xbec014407180e2 0x7ae0f5802885f7 0xa20f6c1ed0051) (w 0x7c401441f383e6 0x74e0e9802883e3 0xa20ecc1d90051 0x85c014407b80f6)) (q (w 0x7be0f78028842f 0xa2111c2230051 0x7f40fd4029843e 0x7860fe81e083f7) (w 0x172a10fc1fd057d 0x7f404042bf83fa 0x7f60fe82fe8103 0x4d2035c61300d5))) (q (q (w 0x140c5234135838a 0x161227ac75305ff 0x26c433144f783ae 0x95c0f0451d8642) (w 0x166a12bc5810b0a 0x7bc3b7452583e2 0x1eec4ef82da8a53 0x14b40e28f488a5b)) (q (w 0xbf417a452d923e 0x7ac573453183e2 0xbf417a837d0a73 0x14f608d8dac8a77) (w 0x1eac48f88730695 0x1ecc3c28563088a 0x15060d38bb68697 0x227c486898d19c1)))))) (q (q (q (q (q (w 0x6c16b4545921e 0x1ee46a382728a97 0x2b54480838084e7 0x1bac742427384e6) (w 0x255400e8e248af7 0x16363d9874b0f56 0x167617b8f371b21 0x22415680770195)) (q (w 0x8140f882728113 0x1eac09383750c9e 0x1c744bf86db0e5e 0x66c3248c8911fe) (w 0x2372102c0eb063e 0x23344aa8b8314ea 0x6743278e970f56 0x2d7c275427381d6))) (q (q (w 0x16962c584d709ba 0x165426d8b7309d5 0x6c42d2863d0d0e 0x2c4c57380b513ba) (w 0x1a4c0fc81f70ece 0x37b45158b8d1e0e 0x6c60d68f370302 0xbdc3228b7509b9)) (q (w 0x4bc79b87750362 0x1ecc77881ad0e96 0x201c139864f104a 0x3c1c2d8869311ee) (w 0x243c1738b8d121a 0x60404480b083ef 0x7f42b483d1071a 0x135c26e856b08aa)))) (q (q (q (w 0x2ea43418687107e 0x190c32282cb1722 0xbd417b89430c36 0xbc40fe8ab28163) (w 0x2c40f8885d0c7e 0x1ed43b088cc84e7 0xa5c26d864f09c6 0x1a1c71085950b62)) (q (w 0x9cc31e8ba90d06 0x2c40f881e3100e 0x3d0a058c90f113e 0xfac26b42738c16) (w 0x246a1c6c58909ba 0x11c475243eb9a62 0x165647a890b1606 0x380a2d2ceff0cf9))) (q (q (w 0xe9c71a45bb8a16 0x41426445bf83b2 0x2f7c46d84a10756 0xbf417743ab881e) (w 0xea42c445c183e2 0x12847ac45c58bc6 0x149c1d483090b8f 0x1a6431c430989ca)) (q (w 0x10ec43845c98572 0x149c1d485c70826 0x171c18485af17ca 0x106a184c5270752) (w 0x17362f785cb85fa 0x104c21d890b0b66 0x15e42c084e51196 0x174e18483a90b42))))) (q (q (q (q (w 0x174c1ca851d121d 0x175c2f581c503ae 0x242c2c085850b66 0x104c207843b0af2) (w 0xc2446583a90b42 0x334c3f0439589ca 0x1b6c4ec8e4d1072 0x227419082db0e3a)) (q (w 0x243c2e480df100a 0x13ec31d8c5b186e 0x17142f181c503ae 0xf142d6890b091a) (w 0x23a4465839511fa 0x104c20785a10612 0x139429383a90b8e 0x1a6425686388613))) (q (q (w 0x359c56b43958572 0x171c5cb451d8fc2 0x232a2e2c5270752 0x14f441c451d8a3a) (w 0x12342f183948a7b 0x172605081fa872b 0xbba2e9c2a51f45 0x28043f045db83de)) (q (w 0xf4c0268051018a 0x242c2bc840f0a4a 0x263c41f45f38976 0x7c42f98e8d042e) (w 0x17ac0e185ef121e 0x26ac27b85850bae 0x139420784bb09f6 0x10ec29385c70af2)))) (q (q (q (w 0x85e1d485c50826 0x1bf42968f791599 0x2a14397873112fe 0x7f4335890f0642) (w 0xa5c40283670af2 0x23a418482171566 0x232c29383a90b8e 0x171421d890b09ca)) (q (w 0x12406342178826 0x2acc2e240498196 0x2de05b8684818f 0x182c5738aeb0471) (w 0x15e434186850cb2 0x363c41181bb09ef 0x2014335890f00da 0x171427288cb018e))) (q (q (w 0xea42e388e90d26 0x31e10b889d0a4e 0x1a144d585910c35 0x46c41c840515fa) (w 0x171c4748693018e 0x15e440285270752 0x31e10b889d0b8a 0x31c25d85cd09f5)) (q (w 0x104c2078217113a 0x395a063c5c50af2 0x134028889d0186 0x17bc29285cb07a6) (w 0x13ec4d585eb0386 0x104c21d840f0976 0x106a028c1850af2 0x123c04684410bde))))))) (q (q (w 0x7f41fc81a30fc2 0x13940638051113a 0x149c1d485c7100a 0x174c58941c38b8a) (w 0x9fc51d4217955a 0xbdc06587c303c6 0xcac06a80810cc6 0x85c411810b14e2)) (w 0x35640288cb00da 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,46196027622608639522112334557918339078),(2,138552760934520),(4,68009641239055924328562821),(5,16174981321),(7,14362280039),(8,123709488275657),(9,527425932572828993108897931316),(11,126032730542822310992363525),(12,8296317647994327530687072294838290),(14,1531270604227944453),(15,693328631907169929454030012421),(20,8560081975006121230376),(23,117111478222900),(25,108313439338637),(26,14295834744),(27,63144820480370397701593152072028954656),(28,9335137995815655211208),(32,1135023662383767645),(35,119687567144357779625836585),(36,7674638256168252833927),(40,4685766521163213971024595197894681),(42,7305658338148032249991),(44,968391031967522868),(48,1080995317644779674),(53,911223011752229737491532685329),(56,79723788034088),(58,16175079631),(59,79723788017704),(61,110510113595432),(62,110510650499112),(63,841856052795360005665344487476),(64,900795251014271017),(65,4462526301070741855843290250944529),(68,7674624745369370665000),(73,118211795820596),(74,633898145938499794024397373641),(75,623958051743677021198347403284),(79,968391031698727045),(86,837764099362381959),(87,846774598091571252),(88,9298199462873922789500),(89,515045321926098099812703469702),(91,17181761708),(94,12986944728737325260817),(96,569512871704852527901645709457),(99,8302012231400184283168),(104,517249969179152949876126366038117977702416),(106,90513448109209396621774872203044282671234511772979244819846438953),(107,1139534965237276850),(108,571992983023864003844931567736),(109,1085494518890438832),(110,72544072554537786115506308),(112,168797668150216573936684183442075429158916),(116,164714279341457695250605259276708781203481),(120,70125999563390690931212341),(122,544751954929949145337651363976),(123,1878051627853062173),(124,8301998720050741059670),(126,86321663098932),(128,117107988783156),(129,118211795869897),(131,117108525670452),(132,596749666750392611810372001844),(135,116558702747701),(136,127008761307271),(137,1711436583582441549),(139,1265580219130355732),(142,114859759342582636816474144),(143,1139543211977130070),(152,120407060545683),(153,986394433817002141),(154,846774589970489365),(156,4462669912998103529001676059066508),(158,1387144423317872660),(159,139103322218702),(161,64382863906313925882445969),(162,36573843402999164714557457),(165,87421711720590),(169,119998431797099967476572166),(170,467994533489602041545992814728),(171,9445818439363969917073),(173,84627943648315083336130577),(177,76472675441731484377055377),(179,109412145684615),(182,10330604557878645956628),(186,15385147554160794050585),(187,8052809881137044388154088483864581),(188,7600977380663920664718),(189,13909408028264029921305),(191,106390084321065885277790281),(196,11806208975238309601309),(197,102767402575405634826969113),(201,11806208974137992667153),(202,12987016787981905420305),(207,7140101458947501073167453675315225),(216,69823399106040567637991581),(224,207993875794555024665588318212),(225,68010084199630314480271413),(227,11363464594522804396052),(228,36572699452641923228180500),(230,1315075283132653572),(231,1315079681447600132),(232,15101288641),(233,11611185192),(234,1878051627853062169),(235,11073388584),(236,11074052136),(237,11611185204),(239,11074052148),(240,774709854475821097),(244,262470492369517729969126883367),(245,11745419304),(246,127005338427432),(247,11208286248),(248,15503515688),(249,127004801294376),(250,11946811527),(251,76170849999863725247397929),(253,1035923583015108649),(254,105565531840553),(257,131954348261448),(258,76166901973223210572029977),(263,1135039062526845120),(264,117112150016204),(265,101716705206312),(266,14362279988),(268,1080987070301208701),(269,89464975092337560468635655),(270,8121049174),(271,8855301943827497320489),(272,8322211925),(273,8560118009300832550952),(274,8560118009300698333224),(275,1135034114724331686),(276,1961687838644820449341805604379008460748215830276865253401),(277,174826644299806),(278,1661845856363642888),(279,1436706559140151340),(282,132506722296001),(283,1126031863674683579),(284,12483674284),(286,86869472190497),(287,10367633169960086642720),(288,140751918112820),(291,4132561611055247695909),(294,139096274690101),(295,995415378712182941),(297,68312426258419626032734356),(299,8560307171478016008233),(300,732933046185684400274856550438),(301,139104127500494),(302,130302598029444),(305,84933606337232436765990937),(307,4464580457792821952520),(309,121510330744989),(311,124825649438156246720233486),(313,1080990919195885743),(317,131957436235919),(323,29319845655362830996938769),(326,14610298719827592028177),(327,111225787599515054718165033),(328,20106723552424035064771149813984206852),(335,29318849481633906582274068),(336,97318524297256),(337,63140865368411048577893565410872508460),(338,66498041319241612252029068),(339,1139543210366345404),(340,132503634845841),(341,106114751766568),(342,97318390079528),(343,132503030833192),(344,15973802024),(345,72846488364282292471103628),(347,106114751537192),(348,132504104607784),(349,132503030603816),(351,1080992019110232105),(352,8302025743298309890193),(353,1466420),(354,842263300809064500),(355,12013690932),(358,123708950962321),(359,8523359642333554999349),(366,12616892456),(367,4094066728),(368,65289853495511063467188277),(369,940911810001746966939828617341),(370,7121289990348714778769),(371,1581108),(372,828760198978109492),(373,846774597487591476),(374,8523409190180356620313),(377,3925101313739088668212658934113614508121653279),(380,1130522268021588116),(381,12415565864),(382,12953526312),(383,12987070831177366765599),(384,1085494518890496176),(387,5111711971772292256281481385705525),(388,1013429227465842793),(389,1044962122311327951),(390,124258908332187),(391,1135023664799686749),(397,1711436584052023325),(401,11806208965891655467037),(407,14430027923),(409,139101174472878),(410,1013416029835952156),(411,1878069770600489020),(412,70123748632701355893891097),(413,106110388863028),(414,1008927826794635420),(415,279805582297348167637781389332),(417,139101174431917),(419,103915459944500),(420,1139508573870653492),(421,7646777934906457516293054781685792),(423,864795044049289269),(424,1949883),(425,596752993362621062023832731781),(426,1135012671898640540),(427,1013416027151532104),(428,1153045213624377377),(432,12986944727088862855199),(433,10330559504839942021139),(434,1080973871396167761),(445,596749968981847515467665702964),(448,138553901154425),(450,68010121106633660036661368),(451,102761830938006179968786438),(452,9335178522161833042077),(453,126457259958344),(454,8707908156116052811940),(455,116008275722372),(456,1085494518823264352),(458,1085491219013312552),(460,1319596477093814276),(461,1459212463857246212),(462,1013427027905683604),(464,1085494518152233153),(469,76472491113901234607554644),(472,14362288152),(474,8302025743848468717728),(478,8892371098201658761312),(479,12027736550504854511622),(481,240182432915918712263783161878),(482,126451421356105),(485,126448199696417),(487,1013427027636887685),(489,963883583378350214),(490,1035941177416278150),(491,14362476560),(493,1013431426489106552),(499,123155906043937),(500,9445818456959310078097),(501,3579051189256885346329),(502,10330415394599534272529),(504,15034138720),(506,4362502177),(507,71334556403081252303044745),(508,85769960562721),(509,123152148201524),(510,126454441386014),(511,109959283499049),(512,187083263444624289205876826095885511722717800460189727),(513,32154296157679423470220414865566514355998795612191),(514,1013430876397641887),(515,14020088499305101885472),(516,132506789158952),(517,7707625168250736745645267675873284),(518,15053020595190753755202),(520,117655865262144),(522,7564070381167729320071),(524,14362288180),(527,1126017568010199174),(528,500914421643819640010615308132436888911916),(532,1062180362136924143384868921369),(535,1085491220020060320),(536,12544222867120810532889),(537,8855513638850856026253),(538,1085491220019650705),(539,8043753310768690602117),(542,8892253987565024190600),(547,71334740861516989435453585),(548,12101532538946816909380),(551,1035946125621264531),(553,547233879785268492816664821893),(556,16175079596),(557,1040445326866243729),(562,4132561606655657492524),(565,940933566386292390880713711624),(567,12987070831176427241489),(572,33853944704252141176717328),(573,123709689569481),(574,13577312601638340780073),(579,8855513642149189451954),(580,33853944744784538091667500),(589,66498779238544156535169158),(590,117110941655092),(591,905298849701363728),(593,9445746396616224645265),(594,1878069768452743188),(596,309519165997400627436425879556),(598,16175145000),(600,126035128763687424691183637),(605,15638257704),(607,1387177408263856153),(608,15638011944),(611,4612122919274396745760),(617,132506789404712),(618,1134975282261442644),(633,128108608430120),(634,65803925509050871031312208170699718687),(635,9445773405018305855645),(636,1139534415213011077),(637,8707908162163903733966),(638,9224385467181551575197),(654,812149117375392979105582989337),(658,1044962122311188520),(660,7084301905715446415400),(662,8458527444099114428100972563103797),(664,15503728680),(665,139103053717710),(668,869298643139797032),(669,869291495844454440),(670,391225323398772319685473148948),(671,1135030266232471708),(672,36573843402994766131363865),(673,126458199482470),(674,623994322433116747094104080416),(677,1387137823630499845),(680,8560212598639050236040),(681,9445818456959310561487),(682,262472003637517751443241058334),(685,96725429056282854917644313),(690,1017926228882333748),(691,9335137985918171078813),(701,118788325264249837020413956),(702,1080987618580562077),(703,4575283464424686731308),(710,113945095804292236501524485),(711,99139185689483229163495449),(713,8053776436),(714,500937685811321084694425352213793478287401),(715,139102583947384),(718,968371787158249616),(719,127008694264009),(722,9335137989766125912128),(724,8302016734450324480084),(733,114852565035850290759737397),(735,623994323909203091398962749480),(736,127006546477096),(738,1035951623649206392),(739,1013430876867567812),(740,69519654846967387146805289),(743,13577884560991651110985),(744,1387177409069359124),(746,4464580475937247068192),(748,9335065898634903167060),(749,101167016239144),(750,1639371844329504812),(751,1639378441399271468),(755,139104395894989),(756,16174817332),(760,5132068671379934131407701813747869),(767,7933059331129169125523),(768,279800745413419528413704822792),(771,126458065264724),(774,9298240003512342618217),(776,1080995317645164718),(778,8855473070164419616798),(779,5111761502976050173704969630416949),(780,1067421835190509588),(781,2056358),(784,120407261962397),(792,11806353092076257116189),(794,37782068079683264107937804),(809,77380144830938617283477677),(810,1711473419906539573),(820,132506655138011),(821,1139537705156648985),(823,12953370676),(826,16980517084),(827,1139537713613619393),(828,11806479192864682352657),(830,1153060609002799292),(846,8782540869556344792471200375939080),(847,1751936540138848260),(848,49183545467200383874201322732220628996),(849,1787965337157812228),(850,70126036028970345511034900),(851,1751958533056086060),(852,1823994134176776196),(853,3318039),(854,1842008532686258180),(856,229252201357332),(858,3514653),(859,3547445),(861,178283314408939000453610389508),(863,3318025),(864,81304430810679363213336642),(865,139100905914420),(866,3481873),(867,3547409),(868,972895731106570441),(869,3318037),(870,3350805),(871,25994340227052891329839108),(872,262470492037476332793191841836),(873,15975119076206586167301),(875,3449113),(877,3514649),(878,3547417),(880,27807507699133690547486740),(881,137455128232108),(882,3547421),(883,446499651663900788226638423720145010892808),(885,3219749),(886,3252517),(888,3350821),(890,16040525999),(891,26297272793355832021737497),(894,3449129),(895,3481897),(897,3547433),(898,1769972931565568044),(899,968361341596360756),(900,1783483730447679532),(902,1819512527466643500),(903,1842030525603495980),(904,2515281262251981731506388558430236),(906,8117535783463230349364),(907,187470759501844),(909,186922681524277),(911,11806425149670160703520),(912,307041168527758110209454997532),(913,2990397),(914,3187007),(917,8301940153461960220805),(923,3547457),(924,127550664253477),(926,1787975236655292420),(927,500954135271504588416002260820073466167328),(931,3023177),(932,3481929),(933,3514697),(935,14942340130748496445506),(936,3219821),(937,14610298737421724516418),(938,3318097),(939,3318109),(945,2398355985748044546068),(947,113260906021007),(953,130857387614409),(954,1135026966690889852),(956,11806353092076122742801),(962,3514721),(963,963850593599782998),(970,9261337509272361509036),(972,309519165960660268824102510624),(975,12138466566639385706544),(976,3481969),(977,12987070831176628543513),(980,7268526131177983385617),(982,563009333559468052),(987,4422080338314117699579800034803847),(989,229256563753020),(990,12953526324),(996,14631420108),(999,131956496588993),(1000,7600977380114030616710),(1006,4612172460519162552345),(1012,16980517095),(1014,99135754491495030840303621),(1017,119860593524856),(1024,1139532215585316888),(1029,120960709206217),(1033,1035913683047981077),(1039,876630),(1044,132506319429833),(1055,124258908225708),(1056,1441187618040832017),(1057,4464580475937247166496),(1058,1013428677307277472),(1059,37480722203628425615786028),(1060,118211795820679),(1061,4612194975767178092576),(1063,123314344747336099095494722),(1064,36574175444402937182822425),(1066,109960826789897),(1070,1126026914865758375),(1080,15436791929),(1082,89464348038143194538647559),(1083,126457260597391),(1084,1008924528259694790),(1085,7895751456832732168233),(1087,106115557081140),(1089,1139543211238015062),(1091,127008090284231),(1092,14430027960),(1099,933479333066105051410921234449),(1100,66801047699485813583093813),(1108,106389641527147772022104089),(1110,99136086640987943144554504),(1112,127007083233413),(1113,1777731),(1114,257520848017045989605989679112),(1116,80273342496888),(1118,2150190453584585897409895756611588),(1144,15053475467550016503874),(1152,127008023060646),(1153,12349128836),(1155,869296994543140880),(1160,34155733486817281222803473),(1161,1507380),(1162,8302025743848535761056),(1167,3416445),(1170,1071984270166614182),(1171,101166076821556),(1173,4464621008333759127584),(1174,544759509646406076895413289100),(1175,1130524467246309524),(1176,72845455265533977341075596),(1177,959376132037197876),(1178,123709488226505),(1181,2535558721303479567159450793091080),(1182,279803768797938268057018507284),(1183,725145517147291678),(1184,15101255893),(1185,1359924),(1186,1139537714418983069),(1189,111225640025578959729721392),(1190,7933005266489204342919),(1191,139103723774005),(1192,16979525696),(1193,140754267545831),(1194,3416405),(1195,3394583751268568899604),(1197,990910679572783251),(1198,2892097),(1199,4169401061503622692881),(1200,1531274456545533977),(1202,1040450275608510665),(1206,118761685852295),(1208,9445746396066402181280),(1209,500954135271504611083693451522241779335200),(1210,66499000721093323551645828),(1211,2150116177182228783602249391816713),(1213,10330469431197724491796),(1215,3416373),(1216,1008859098793811989),(1218,37782510914157413711216669),(1220,3514709),(1223,14161477798),(1224,711615473925734421),(1225,127558852731087),(1226,4612172453920750608409),(1227,563000534983155732),(1228,563003283292266516),(1229,563003283292266521),(1231,563000534513197081),(1232,4612100382582011887636),(1233,1711436584387518493),(1234,7969952819276588228756),(1236,34154552751087973879250964),(1237,127558517137613),(1238,8892402627796627202224),(1239,67797767502730360792979213779187810336),(1241,9335178530960543432861),(1242,16980516916),(1244,1697903792319922201),(1245,563000535318700068),(1246,126458870571104),(1247,544758907139085310978716827701),(1250,732931838440609541394807521321),(1251,3449161),(1252,299484210213223333887750577621363996172296),(1253,257520848017045989606123896840),(1254,257520848090832965900962103304),(1255,140754468790479),(1257,96718677692073663508422681),(1258,127558516318277),(1261,85767611654165),(1262,106115355779217),(1264,783720903834050612),(1265,4612122919274464018492),(1266,4612122918174146920480),(1267,1884247),(1268,1080925488924762133),(1269,14020088499304699371552),(1271,1139531116677685405),(1272,1139538264241840329),(1273,1139538264241840292),(1274,139100905914525),(1275,12987070831176427577376),(1276,15385147560759206092853),(1277,29319661219451688064376857),(1278,124259512541371),(1282,114861382656086962585641004),(1283,54500457405776322641773450942004379652),(1284,1531277205324603421),(1286,12987016787981905764384),(1287,123314603042287727034376258),(1289,9445818464106941382829),(1291,16845750444),(1293,279803768724151291762180300820),(1296,1071953480082661511),(1297,4612100396326712680473),(1299,8855473103702141952157),(1300,208923115102300),(1301,102815075917981),(1302,10330613552982870114321),(1304,1441249191900200992),(1306,10330361346456203501573),(1310,126456723087424),(1312,99136086609449551411879961),(1313,990910129816895621),(1314,1387155418031357977),(1316,66196547783641049131622548),(1318,229254349103124),(1319,194069977014292),(1320,99136086640987943144570948),(1326,120410818732189),(1327,1044959372122628260),(1328,1002763471934474052088797610015),(1329,257515709381291294091886379016),(1333,29319845686869884097691656),(1334,62569327476838052316414088),(1335,186930197864468),(1336,85771907293237),(1337,959367887646138420),(1339,2433305),(1341,4612100385331260817440),(1342,12349390900),(1343,154487558414356),(1344,14698602694),(1345,1949915),(1346,11806425149670160670752),(1347,2629913),(1350,1044959372659425413),(1352,980480551227337207140613373983),(1353,10330415389651463372805),(1356,2213847997219260776468),(1357,37783101313542317509124113),(1358,72845455256526777952116878),(1360,990910679572783237),(1361,1697903792789823493),(1363,169335864131637),(1364,594280737995284635378328305784),(1365,137454121820307),(1366,117108659953811),(1368,235299515310100),(1369,1892404),(1370,4868332964281059952614886513688712),(1371,8523368657784918917252),(1373,68725181423645),(1375,77379554458553868021375096),(1376,19647258394216945212899348),(1377,11806479192864883712025),(1378,562996686692261913),(1380,113260906135695),(1381,279796513545776008663348224020),(1382,89464347903039054343880729),(1383,89464679944432381115809817),(1386,16913186940),(1389,127558852591782),(1390,9445818456958303469725),(1391,7268562140733347536921),(1392,120411020517574),(1393,84632186611108023470596116),(1394,462804790350056340991316879557594156417028),(1395,106115557081245),(1398,4464440867097980248089),(1400,1085491218207932573),(1401,9445818456959042052256),(1402,15089999660526313381934),(1403,544758907139044796178082349176),(1404,229256563695693),(1405,106390084249001693230407705),(1406,16779059393),(1407,1035937873579024425),(1408,3568500365629846266118971612470086499058311193),(1409,139104060407996),(1411,381133864946563473257242248670869387993113),(1412,117108525670534),(1413,99139185693982980500168729),(1415,15089945617330784911409),(1416,4612122914324513988633),(1417,9798992004),(1419,240188780329932554224498057238),(1420,138552827412601),(1421,94568671584401),(1422,515043811359123902082040602744),(1423,9445818463006959935664),(1425,1085491219952541841),(1426,3925099952609621026552091478920976908415139868),(1427,2048111),(1428,67798335410198960808242130852264820780),(1429,1044962122311327879),(1431,9445818456958303461533),(1432,116558702747783),(1433,37782510954692559136620573),(1434,140752992010415),(1435,132506655056079),(1436,37782510914135971355328529),(1437,901323111426985699059974897684),(1438,17181843628),(1439,9298194926832661831741),(1440,1080973869852729385),(1441,138004548583588),(1443,131948912115776),(1444,123709488177287),(1447,117655261069376),(1448,1315079681783144452),(1449,66801047699544089108652085),(1450,1531277205727518788),(1451,3579091739247865233428),(1452,87971601719431),(1453,2072769),(1454,14497275975),(1456,62871559003799854209179781),(1457,102768029845774438715006996),(1458,12987016787981905797152),(1459,983009019136208714960300400665),(1460,10330505466592283009046),(1461,7932996253789706584092),(1463,12987070831176964505632),(1464,8892344074404401520797),(1467,10330559516384881221654),(1468,186923151433795),(1469,19647332235236435579551764),(1471,2072817),(1472,1265562078530674713),(1473,14430150857),(1474,1878069767647240212),(1475,208915598762076),(1476,1711436584052072507),(1477,10330559509787811454981),(1478,16175128769),(1479,8892375605650248040624),(1480,16779108527),(1481,141295566585920),(1483,15436791928),(1484,990910129817288852),(1485,99135754491495030974652441),(1487,534855084593347406908034793606),(1489,11806479192865621934111),(1492,1135044560554819776),(1493,127008023158985),(1494,1387177408666705940),(1497,1085495069048881318),(1499,4464580475937112850464),(1500,11806208967541325561887),(1501,139104395993295),(1502,72845418376549429549342860),(1503,981902929958609095),(1504,13577312602188096593959),(1505,132504104460445),(1507,14905446628855839596585),(1508,1085495069049110703),(1509,4612100385331193577503),(1510,3910993502291873857566),(1511,132506655056073),(1512,1949923),(1513,9445746394417000358045),(1514,972895731106521223),(1516,126454307168284),(1517,14430150854),(1518,19647332235236435579535368),(1519,1139532215585316984),(1520,9335115471767049961629),(1521,16174817452),(1522,131955757621360),(1523,15436029976),(1524,2398315440155648008200),(1525,9445818439364976566417),(1527,959375032324243576),(1530,257506036793998641153001570312),(1531,2150098845719631791801134525636612),(1532,8855446076609772716231),(1533,12987070831177568526368),(1534,12987070831177568362525),(1535,14430126151),(1537,29319919473846178935898120),(1538,1044962121572991142),(1539,4132561604457372418052),(1540,1711436584052072493),(1542,127008090284233),(1543,1080990367828877417),(1545,127008090284164),(1548,14362869824),(1549,53198639737299335484866695),(1550,871608923411475773052359835680),(1552,37783101264017566357487648),(1553,131956831363184),(1554,1643855650264489988),(1556,1477290635920277571),(1557,1010191112170186327141122588703),(1558,12986944721041146249247),(1559,106389051208803469509255191),(1560,1711436585125814325),(1561,12986944728737324933137),(1565,1153054009516957872),(1566,4464621025928227135520),(1568,1085495618804056136),(1569,14497276051),(1570,139104395698333),(1574,139104396042404),(1578,1507367),(1580,262474118335261271873208705030),(1582,123159664599136),(1583,12013584516),(1584,114859759342597481028755488),(1585,1531276106215890964),(1587,990910679573217413),(1589,1531292599292960835),(1590,13909408034862441865241),(1591,9445818456959310553289),(1592,8117540287063193264261),(1593,544997683828957251),(1594,981902930361286857),(1596,1044962122311262409),(1598,2535529007115759272699764303699993),(1599,17181843663),(1600,1387155418836803613),(1603,2292140091871939281655592816713753),(1604,1387144422915022868),(1605,34155733486841473699938324),(1606,262462935697557289666426953732),(1607,309519165997544756919495245870),(1608,11363577191111498047513),(1609,106390084249006641368277023),(1611,1013428677710028948),(1612,76171182027701718755057717),(1613,11363757346092111798297),(1615,10330613570575056158737),(1616,1387190607235522613),(1619,12987016787980898795549),(1620,16846094551),(1621,9445746394416463192209),(1627,111225344864159680946511889),(1629,14698610903),(1630,111225344864159681416273961),(1631,111229993457177055105392681),(1633,72845344589573134576918664),(1634,9445818460806728720560),(1637,1315075283132653581),(1638,16980385985),(1639,1139528367697264668),(1641,1085491220019667089),(1643,2072801),(1646,1728678),(1647,1878069770600489028),(1648,206716307120201),(1650,1013431426018943109),(1651,76473413523137769741950997),(1654,72846562344937562689806512),(1655,10330613552982870097937),(1656,1265580220472336404),(1657,279805884528888644087987830792),(1659,9298059812248247607377),(1660,4464580457792821968916),(1661,10330469437794794242065),(1662,4612122919274396909628),(1663,111225344864155832655675433),(1665,140754468872423),(1666,61151627840759837748313717404443615249),(1667,17181761743),(1668,14430101647),(1669,1531292599292960788),(1670,12986944727637813633041),(1674,8302030241950000717958),(1675,12987016787981436035104),(1676,1130524467044843668),(1677,139104395731133),(1678,562996687027806233),(1680,1639371844329447468),(1681,111225344864159682557190192),(1682,237502900961340),(1683,7896071240446439505981),(1684,123709890871453),(1685,9445818439364976550033),(1686,563016480854868028),(1687,15571148975),(1689,9445872508951737270448),(1691,139103053660317),(1692,7969961827025531486340),(1693,1153051809688166560),(1694,2398355985198288732180),(1698,16175128711),(1699,16175128742),(1701,127008023134343),(1702,84627943648308485461057558),(1703,1013428676367474808),(1704,89464680084040121072164881),(1706,15089914069593136472110),(1707,4612122914324849532953),(1708,3568289390562598732611920067987327424508715033),(1709,11806353092076257017881),(1711,1711436585126027349),(1712,89464347903039054343864345),(1713,1035941177416278183),(1715,900799098364567561),(1718,8052809881137044388154088483897365),(1720,983009018693486852242999001106),(1721,4464580493531446640672),(1723,2150098845719447346883892655210500),(1724,1000352269719158943043914375200),(1725,871608923411475771952847912968),(1726,152458630924802334858062705820768063848457),(1727,8302025743298780012704),(1728,56494056015493839417948360825565659140),(1729,99135754491495030840434713),(1730,8302025743848065704081),(1731,15089828501747556081668),(1732,89464347812963213304201221),(1734,111225344864159682288812109),(1739,3568263527607189246879915393821370851401130001),(1740,118211593969799),(1745,16175128801),(1746,89464680084040120937947153),(1749,869283249305419806),(1752,842261101920100494),(1753,1153054008711553181),(1754,72845455315073572302602373),(1755,6004316231097827095129925926305796),(1756,1711436585125814331),(1758,32040297616812779986280454),(1759,8322023448),(1761,10920940892388331790341),(1762,9335047906772287815708),(1763,11363487112520941248532),(1764,16175128774),(1765,14610330271413866733609),(1766,119688268305299409180672066),(1768,1387177408666705956),(1769,14610298723676822274079),(1772,963856087936049173),(1778,1139534415614607388),(1779,117660630065216),(1781,1639371844329504829),(1782,106113543676051),(1783,8855162322339282550812),(1784,990910129816969349),(1786,2097331),(1792,59243416400319521383055493),(1794,14905446628856040955950),(1798,2097263),(1801,53199193144132843315757192),(1805,1532070),(1806,138551418126388),(1812,3023169),(1814,783720903901175965),(1815,12101532537847171063878),(1816,96718677764131257546350633),(1817,85769960726549),(1821,428359293447726618612752400430),(1824,1013429776952729720),(1825,1139529467276009619),(1827,37782510914131023553019924),(1829,1040442025512673415),(1830,10330505479785952739345),(1832,1360019),(1836,1126031863674306719),(1837,391225323398794841533511311380),(1838,29319845686869884097708052),(1840,12987016787981905371153),(1842,9445818447612588982445),(1843,14647012049144898576388),(1844,34154847921514998585786385),(1845,2097371),(1847,77380144799408472895103136),(1848,648584319253864473),(1849,1135030266232430748),(1852,1878047778220187677),(1853,111225344864159682556985361),(1854,11806425149670294814737),(1855,11806425167262682431505),(1856,1859768),(1857,62569327548896197049720968),(1858,93098061301628608352256004),(1865,18135842811238431282331656),(1866,16980517052),(1867,4464440851152645595156),(1869,812149117375320899519030788137),(1871,1873533183275270192),(1873,122105418783588687511167017),(1876,1000352269977598010409617891360),(1879,1139523419156750481),(1880,16979525728),(1881,66498779238544706290983045),(1882,113810192195729),(1885,96725429056282854917668884),(1886,119861063303365),(1887,127007888842789),(1889,623994323909315723726549590212),(1890,36573843402994766265679897),(1891,9335178528212234002589),(1892,3468379739159299039239),(1893,20771337609743357579739415999789916185),(1894,2150158270771006118245676664365097),(1896,12986944719391476154397),(1897,139104395894941),(1899,10330415394599735599109),(1901,117661972242516),(1903,1315075283132653589),(1904,11364509433485181943848),(1905,15089733919008555704326),(1908,1080990362527146008),(1909,8855473069064907989020),(1911,1387144422915022873),(1912,106113543676058),(1915,99135754459968181027012613),(1916,36572699560733811843211284),(1917,15503605895),(1919,1157564208629350464),(1922,1080995317645107374),(1923,17181835479),(1925,113949191544443596545007624),(1926,2150158270771006118226982751887364),(1927,1013428127148851393),(1928,126458199482454),(1930,13356122247),(1932,1044958823038181577),(1933,972895726811005060),(1934,13023815693936053395461),(1937,1010196854899879905402200621122),(1938,118207835963539),(1942,1085494518152282312),(1943,11806208974137992618001),(1945,9445804946160092782790),(1947,118211392831647),(1950,9445818459707753955462),(1951,1035942826683719814),(1952,12986944727638283509791),(1953,131957369077952),(1957,1697925785505669140),(1960,11806425149670160539665),(1962,36573843348944971653914646),(1963,1711436585461522509),(1969,10330505465492771381255),(1970,933471777132081942896702726169),(1971,995412629462950021),(1972,812153653282155217699083722777),(1973,89464975092337560468619289),(1974,7140240110045289796707033200984080),(1976,1697925783357923348),(1977,122406174444903459155132420),(1981,9335025397028341039305),(1982,812186592599899355134134648836),(1986,9445602257236074430621),(1987,381133865048022566926482073413704879431705),(1989,58337533705856942135672968),(1990,132506654974148),(1992,36573585040478146920652820),(1995,14430027955),(1996,71334740861516989435453573),(1997,16980517071),(1998,6653437518339196800118881595760708),(1999,990909029500035219),(2003,12986944720490987782175),(2004,15973417126),(2006,7121240437007643189390),(2007,206716306792489),(2008,14352044306644888551455),(2009,1044962122311213191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611247 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241c186833102c9 0x208c07f8b130092 0x12f406a8839030e 0x2d40c2880509ca) (w 0x191477d838e816b 0x35668c84c91556 0x634085c4051071 0x175c06a80b50fc2)) (q (w 0x31c02885790882 0x19ac48784e50612 0xea42e388e9100a 0x2d60e185c50a4e) (w 0x10fc2c3825503c1 0x31c0288579016a 0x171c27288050b8a 0x22028c5270752))) (q (q (w 0x42a05ac105080a 0x2d441140d5830e 0x31c0c2805101aa 0x1460e18527100a) (w 0x1f840cc84f71045 0x70c02885691c82 0x201406381850826 0x782028c5c50752)) (q (w 0x161c22082550062 0x17140288ab2816b 0x12342f180b480a3 0xae0158080818f) (w 0xc646e88edf05a9 0xbd206ac6eb0e0a 0x74c5f0410b83de 0xb5a0b2c5eb13e6)))) (q (q (q (w 0x3d9c638418781c6 0x2b8429189748333 0x2a320e1c1030332 0x78625d857903b2) (w 0x23d425089651379 0xbd40f58238842f 0x2c4a12ac2f10592 0x604095812d015a)) (q (w 0x75c49340ad82fa 0x7c425d8ada8613 0x22c0388c1a861b 0x2c6c5898331855a) (w 0x1bda20dc1ab155a 0xef4476443b8642 0x26f21dec8f31126 0x7ac33743918722))) (q (q (w 0x340c476443f90fe 0x28f225ec8f70c92 0x3a5468d865112a6 0x32ec1f78a808993) (w 0xf545ed887887df 0x148e17e810a89ef 0x164675e85351731 0xe022e2cb8d0701)) (q (w 0x273c33b45c79566 0x3e6c09f86748b97 0x179415786388b9b 0x3dc41244ad895a) (w 0x2efc3018f3281ef 0x31bc297851f0eea 0xc2617d83088ba7 0x2e3c2f9ca130f29))))) (q (q (q (q (w 0xaac11c45fb8bfa 0x1a141c186590c16 0x74c52f46278d06 0x19643e4860b0472) (w 0x15e43418e6b0d0a 0x18b673587c88c53 0x17bc0ee83ad1685 0xeb6683862c83bb)) (q (w 0x2b72317cdf50b81 0x1d431646338376 0x191e2408e648c6f 0x137232cc1bb1f09) (w 0x11640ee8b131e2a 0x2bf4227863d0c7e 0x196e0e880750f92 0x18ec29383a9018d))) (q (q (w 0xea673787c8818f 0xea22e4c0a70b91 0xea626f8af312e2 0x11ea21fc43f05b9) (w 0x1f2228dc5710a36 0x15d22b8c1d1108a 0x121a28dc4e50a36 0x2bf434283c70c7e)) (q (w 0x194a243cf0f05fa 0x74c2c145758b86 0x32340c445ed8bda 0x3aa20c4c1971d76) (w 0x3d52329cbf70d52 0x223c3f7882b0322 0x19b61d98e2e8cd7 0x191422a8f1509ed)))) (q (q (q (w 0x19be26b868709b6 0x29f22e7c5cf118d 0xb72338c2fb03de 0xb0c17781eb0d86) (w 0x2c3c20642dd85f6 0x19ce215857e85df 0x1e3a33bcc451d29 0x1f220e6c1cd0dda)) (q (w 0x19ba33fcf370c42 0x13ac43886819952 0x1a5617d89128d17 0x3d0234bcd5717cd) (w 0x1ce425a46af88be 0x255407989b90f5a 0x12f225ac50b0f56 0x209225ec8f70d12))) (q (q (w 0x23fa102c807040a 0x1ace345864919ae 0x1acc32481750ff9 0x1ae6607864f0f56) (w 0x28f2117c22f06bd 0x1914175435f8d72 0x23405287c88d73 0x2fda052c0490192)) (q (w 0x3f2361c29300ca 0x2b145ec83090ce2 0x1acc1af82df17ce 0x2eec09f42df8c0e) (w 0x47e08f8ad4827f 0x1a3c31b848d0959 0x734502430988b2 0x1a2c18482de839b)))))) (q (q (q (q (q (w 0xc265bf838085bf 0x1f221afc68f0c6d 0x129c27e46718152 0xb8c217468b8cae) (w 0x1a2c3e484810c06 0xb8e34781af165e 0x67a0cac50b0329 0x1ecc3c287b50dba)) (q (w 0xbc431f866e833f 0x1ace27582df05fa 0x1b7e3248ccd11fd 0x20742bec2fd0af9) (w 0x10fc36f8abb0c92 0x18da36fc2df0d66 0x1acc36f8693072a 0xb7e438860705be))) (q (q (w 0xe5644f8b930991 0x30b231bccbb0f91 0xbbc1ba46b388c6 0x3aa41ae835b0806) (w 0x1cdc68b86b30e9e 0x1eac4aa871b0f6a 0x100e3d9878506c2 0x1aa435d88410e19)) (q (w 0x99c75d8119003a 0x27a46488b7706c6 0x1b7439b84031006 0x255438d87b50d6e) (w 0xf9c1fe864f0f56 0xa6c73d46df903e 0x1bc2bd86bc8dd7 0x2ddc133801d007e)))) (q (q (q (w 0x6ac37587c701e6 0x1a1c2fa8e59030a 0x1e843da86b70dba 0x193c3d589550f62) (w 0x1f1c0d58e5880df 0x2c4c0f7894c8af7 0x71425c83930076 0x1b3c095814d030e)) (q (w 0x7401f814b0306 0x99c72c827b00ae 0x27a40d38b770d0e 0xf64328806f1006) (w 0x1ed435b86dd099a 0x193c3d589550e36 0x1b7c1078bd902d6 0x1adc26683d91902))) (q (q (w 0x399a037c64f0f6a 0x345c1338753003a 0x20ac0c883610d66 0x1c6c3d987850cd6) (w 0x3cc32787ab12aa 0x253458941ef8fde 0x52c0a6803b0a52 0x282425c88110726)) (q (w 0x1b3c0668187038a 0x60c02b801d007e 0x61413d8b7704ce 0x1a6c3288e590d0e) (w 0x3cc0f7816b1e0e 0xb7c037889b0fde 0x1adc36e84cd103e 0x1eac4aa871b0f6a))))) (q (q (q (q (w 0x19f201dc9bd0c9e 0x31143448f9b1002 0x2104384406f900e 0xd8c08c8e670d76) (w 0x1ba0a6c01d019b 0xe64742406f93f2 0x12dc25c85090733 0x69c0798267003a)) (q (w 0x1ed435b83d900de 0x1be32787ab12aa 0x1f946ab8b7f0409 0x1ed435b8c8100de) (w 0x184c1ca406f8c9e 0x193c03787ef096a 0xb7c01d89bd0812 0x142401383988077))) (q (q (w 0x332037c4b70972 0x1b745bb81270036 0x90c03787690e6e 0x168c4578a4505aa) (w 0x308c64880f3034e 0xd8c08c8386819b 0x1b6c4c48b77024e 0x3cc0d380cd0e3a)) (q (w 0x2c0c307825a819b 0x27bc0a8814f0712 0x12da12dc6510d0e 0x14340a386e50ed2) (w 0x4a412d8eeb063e 0x3964343827b0306 0x183432880cd0c2a 0x3ba40d380f31aae)))) (q (q (q (w 0x324438d814c819b 0x2072094c0f31d76 0x32040a6c8ff0cee 0x28240a643878c92) (w 0x53638e89890c92 0xe1a037c06f1489 0x3345f38d57029a 0x26f451e84cd103e)) (q (w 0xee16f83d90076 0x130403d8ca10b7d 0x201c4b68c431626 0x3340bd8380819b) (w 0x335c3da86b709c6 0x11ec6bf40cd8c9e 0x3c6c67287e4829b 0x25b46218f191576))) (q (q (w 0x8121c3c4e3100e 0x193c1c3817b0ba6 0x1a3c637813f0812 0xc8430c40cd819a) (w 0xe9c0ec860d0b12 0x25b46218b1319ae 0x3ba407985a109c6 0x12b422c438785be)) (q (w 0x3341c3868f0926 0xee51e82df0076 0x1a1c3ea85f50dd5 0x181a066c82f0356) (w 0x65c201403b8076 0xe561328bcc870f 0xc441908e9515a9 0x12b61d38e008733))))))) (q (q (q (q (q (q (w 0x21c225ac4c10b7d 0x347440d403b8076 0x8a622282288a53 0x108201dc03b0d29) (w 0x1fa210c5070cbe 0x16242c183930c86 0x147c04a87c880ff 0x1a3c63784e30a5e)) (q (w 0x2cc435c84dc812b 0x64440343c98792 0x6543e3451f9076 0x3c320cac8070fce) (w 0x6445bb86b306c2 0x1ecc3c287b50dba 0x160626085808a5f 0x1f6c172c2b705c9))) (q (q (w 0x142c5888e610622 0x1ecc3c2864911fe 0xbf41018be70c9e 0x14e411145bf96b6) (w 0xbf415b807d05ca 0xf642df89bc80fb 0x1eac1878a4c8447 0x2aec47b430f8c9e)) (q (w 0x276c5ad830f1036 0x88e16f803b0446 0x142c187ca4f1cc1 0x2d6c03e860d0fb6) (w 0x3cc1ec82030b46 0x183203ec4c11dd2 0x1f45ad8eeb1576 0x80c11185a311da)))) (q (q (q (w 0x1f616f83d90076 0x1a4c78783c1090d 0x1f601d82df00fa 0x21c2101c2ab04a9) (w 0x192c07c407d80fa 0xec03e843e81f3 0x88e2a8867e80fb 0x162203ec07d0c0d)) (q (w 0x74c2f2822507ee 0x30ec3e484a717c6 0x1a4420482b9198a 0x1f416f82fd10e2) (w 0xe243f3403b8076 0x201c1c386511a6e 0x1adc4fc8c810fca 0x338440187b50f56))) (q (q (w 0x17b466e883e80fb 0x7c425d8d2f0af2 0x13ac66e84d6844b 0x1f212ac03b03e2) (w 0x18243fa88030ffe 0x15e425d8d2f0b32 0x206203ec3f103e2 0x13fc28688311d8e)) (q (w 0x19444288ce1033e 0xb3c45388e311ce 0x67e6ab822115aa 0x9546f3807d18ba) (w 0x15a4044407d8076 0xb2c41f84d71626 0x34bc0f882f70c8a 0x6e42bc84bb1656))))) (q (q (q (q (w 0x1ec43d08cb70f8e 0x33842d787e50c52 0x201c3fa88031576 0x16642fa8993044a) (w 0x9562bc81f10976 0x33e475d805d0ca5 0x3cc0c7836304ce 0x1adc36e87370b5e)) (q (w 0x20ea16fcce10f6a 0x163445d82df0162 0xb7e67085af02f6 0xce40ec8e511625) (w 0x15e459582df121a 0x7c425d8adb0766 0x12e44ea8c3085bf 0x1c7435b89890f86))) (q (q (w 0xb7c466832105aa 0x12ec112825501e6 0x192c40f803b0af2 0xbb43f7425580fa) (w 0xec03e825505bf 0x335c0bd8ad484ab 0x23044738ce10ff2 0x1f412a8c190c96)) (q (w 0x5ee0ec88b080fb 0x166c32185f10cf5 0x240212ac9f50ca2 0xce601d807d03e2) (w 0x5ec1c743878762 0x27c441f87c90956 0x237c6ab8ad50bda 0x34bc7d98c790c96)))) (q (q (q (w 0xec03e84f30af2 0xce46f383870672 0xe4c2eb858082f7 0x26243e184b91862) (w 0xc8416a871d0d6e 0x167c2bc8cd715aa 0x167c3fc80f30076 0x5ec325803b00fa)) (q (w 0x1f40bd859f1832 0xe433a407d8076 0x5ee0f88d468073 0x1f2203ec07d0076) (w 0x18ec2fd830b091a 0xb56334868f12a6 0x1f419cc5310075 0xe3e593861c870f))) (q (q (w 0xfde2e086430a49 0x263c3218343107d 0xbf40f885c1166a 0x18fc57e43438d1a) (w 0x14a444944098b82 0x121e559803a887f 0xab40654387870e 0x152255c1ab0116)) (q (w 0x1561e881f300e2 0x23740f9c2250075 0xe1c76d8219070e 0x89601d817b0672) (w 0x3b8219cc1f105e9 0x4744218dd30dda 0x1cdc2d78321031e 0x1eac48f87b50d6e)))))) (q (q (q (q (q (w 0x16a4044452599c2 0x2c6c34582cb1626 0x149441782f700aa 0x3bbc3ea88170372) (w 0x1ed439b86b71ea2 0xbb445f832119c2 0x89446a84090b3e 0x1fdc01d81f111b2)) (q (w 0x3b6c1c381f311ba 0xb5476d4055870e 0xec112805509a6 0x9f201dc487070e) (w 0x182c0f680a70542 0x22637a868680ab 0x7b62ea8ea31085 0xbc43438f051f2d))) (q (q (w 0x79e0f3821a83e7 0x65c2d884030c9d 0x7ce04481f28437 0x19441b3803b03fa) (w 0x5ac1f38b00844b 0x896112887085db 0x21c41c3c367041d 0x2e2c2974225844a)) (q (w 0x1c6c3da86dd0322 0x2252201c7ab12aa 0x894243c64916b6 0x14a65ad8890844b) (w 0x147c4038d170805 0x100e0b587b30f0a 0xfbc54083f30191 0x1a1c4ee827b1976)))) (q (q (q (w 0xfbe0db8657046e 0x9ec56483791f51 0x310a28fc0c30196 0x1cc589832f07e6) (w 0x147c78343f380f2 0xfbc3e4808d0916 0xde417843ef836e 0x342463a80c90c8a)) (q (w 0x105c20781b71e0e 0xde61f983ef08fe 0x1d9a1f7c63f03e5 0x3cdc0c0861b0b92) (w 0x31b43fe447f9cb2 0x89432488ff0a3f 0x89601d85b10c9e 0x308a297c0e7096d))) (q (q (w 0x7ea112c9bd044a 0x3c5434382f704f2 0x15a60d7847e8a73 0x20d22c0ccd70449) (w 0x2a140c2818f08fe 0x1ff42c088ff0642 0x16c432787b50e6e 0x1606324803b11f6)) (q (w 0x8942c087cf1129 0x9dc0fd42258c92 0x89611288708b03 0x1b4402f82850419) (w 0x1abc2a4875302a6 0x175c58141538e36 0x2d6c7a185f50c3e 0x163669b8388841b))))) (q (q (q (q (w 0x3d0c10686091a6d 0x167e40a820d96b6 0x54a1c3c65d070d 0x1994685831905a2) (w 0x3d5c0bf8471051e 0x247c4aa87b50e06 0x1e843d987850f56 0x142c2d8864f0f62)) (q (w 0x100c5ad81ee82a7 0x16c4327816b0436 0xa3e266881f0076 0x33fc2fa83671e85) (w 0x2222201c03b052e 0x1e844fa859f078e 0xd9c139864f0f62 0x168c5b588888b47))) (q (q (w 0x1ed435b8c810b16 0x1e8411284030c9e 0x16c432782970f62 0x83c01d836703fa) (w 0x191442e440386ce 0x7f417885a385ea 0x20ea2d4c65116b6 0x100c2d4889f03ee)) (q (w 0x7de01d8225051e 0x1f2404381331f15 0xfcc19785511626 0x7e4564828f836e) (w 0x24042dc86090c16 0x1f943fa83c70ee6 0x31b40a9819503de 0x1e14112816b0436)))) (q (q (q (w 0x207c2d8864f0f66 0xec55d865d099a 0x25544c88d0a82a7 0x6562d8864f0f56) (w 0x7be275888709b5 0x18244ed81b10f91 0x191434382f71a16 0xf1c26e8a810c7a)) (q (w 0x54c0ca820f03de 0x255411281f70cba 0xec2d8864f0f56 0xa5c6e382ec82a7) (w 0xec2d48224832b 0x12dc2308dcc83ef 0x541d98e671736 0x230c6a68c1309b6))) (q (q (w 0x26043fd871b09d6 0xa3c6a887d88807 0x182c0f181f91592 0x1dcc48085b90c12) (w 0x5ac3fd8403078e 0x1cdc11281951126 0x1ecc3a587030dba 0x207c3d589550e36)) (q (w 0x193c3da86b7099a 0x23dc55d881b0b62 0xec4c087fb03ee 0x6c433f41f982a6) (w 0x7bc6d581b19202 0x7e44198f070d36 0x7dc47b8abb1036 0x7b20a9c22502a6)))))))) (q (q (q (q (q (q (q (w 0x1a8c3548ebb1ba6 0x46403187370d6e 0x33e413387b5022a 0x35a0f6c1910c9e) (w 0x243206bc7c91f2e 0x54c112803b0b52 0x2d1c7a58fae83df 0x7bc32e89e91932)) (q (w 0x54e01d815311e6 0x168a0f7c7cf05bd 0x7f40fbc2f10c7e 0xec147c36703f3) (w 0x54e0a9822503de 0x7be2bc85b913e1 0x67c130845b0b19 0x356c4188ccf179a))) (q (q (w 0x86c6408c911b8e 0x8943288529052e 0x1f5c35b873711c6 0x1ed436e88df19de) (w 0x1fe407985b10c9e 0x67e01d864b02a6 0x3cc0cf8d0b15a9 0x193c3d589550ff2)) (q (w 0xec32585b111be 0x129456a419f82a6 0x3cc32787ab19ae 0x67c07c88910ff2) (w 0x54c01d85b10c96 0xcb207cc15317ca 0x54e12485df0e46 0xc0c34385f50c3e)))) (q (q (q (w 0xa5c5428d1706e6 0x1e843da873707ea 0x193c3d987850f62 0x194407c803b0b62) (w 0x1844130857e833f 0x187c2eb867b067a 0xc4418a86870bea 0x6846538a850646)) (q (w 0x1cdc14b819f0276 0x1e843d987850f6a 0xec2d8864f0f62 0x108c0a9419f8ca2) (w 0x1a1c2fa894b0c3e 0x16c454283730606 0x1cdc1fa8153852e 0x193c3d887a10f6a))) (q (q (w 0x3e4328803b0b62 0x2d8a10dc19f11da 0x1a1c2fa861f0bae 0x66c0768a850622) (w 0xa5c0cf87fb0436 0x1eac4aa87b50e6e 0x16c432787b10f42 0x2d520cdc6510076)) (q (w 0x92442385df184a 0x252c691861f08c6 0x86e1b08f86833f 0x2e2c68b8e0d033d) (w 0x22ec34d81a70a82 0x66c47b880711fe 0x1b744aa87850f42 0x1ed43d587b30f62))))) (q (q (q (q (w 0x16c41b382970c9e 0x1acc10d419b8076 0x66c243419f9a2e 0xd74200419b8702) (w 0x1ed439b83730606 0x3e4559421b8c9e 0x323a0cdc19b044b 0x318a124c36106ba)) (q (w 0x2f341348207026a 0x18fc33082490aaa 0x35cc18884450d06 0x27ac54283730abe) (w 0x1cdc14b84cd1096 0x1ecc3c287b50e06 0x2e245c3895518d6 0x16c432787ab123e))) (q (q (w 0xd9c34d83f50a16 0x3e401d819b0cba 0x3e41738a3c826b 0x26f407c8ab3026a) (w 0x2acc4de4135844a 0x2ce04080b28337 0xdcc18182431179 0x2b3c7b58b8b06c6)) (q (w 0x23fc466818f0a8a 0x1c0c36e8737100e 0xd9c2d8864f0f6a 0xc946e94225852e) (w 0x63c5b38a8506e6 0x8945f38249852e 0x1b7439b84cd103e 0xb7e2d8864f0f6a)))) (q (q (q (w 0x28f2057c347015d 0xec27188b305be 0x3e4173813519ae 0x191429c803a862b) (w 0xc5426b84db0c7a 0x89218ac0f91566 0x722112c3ff19ae 0xcb6408888d01da)) (q (w 0x4d401d8be7044a 0x2f9c124832c844b 0xffc266881f044a 0x193c3da86dd0e6e) (w 0xff2112c03b0b62 0x2acc01d831508fe 0x3b477c424981f2 0x223218ac825113e))) (q (q (w 0xcb646688151a3a 0x6bc3f38ab305bd 0x335c40383270fca 0xffc0c287ef150a) (w 0x16c432787b50e6e 0xcf60f1894285bf 0x1ed438181b904b2 0x79a12cc5b10c9e)) (q (w 0x3b43678811052e 0x3a5c092881301ca 0x2e2c38183ff00da 0x16c432787b50dba) (w 0x39466b832c81cb 0x6142668259044a 0x3e409a824905be 0xb9c07c8ab30076)))))) (q (q (q (q (q (w 0x18f429c40e581f2 0xb0c076c4d709b6 0x3e409a80e509c6 0x3942718c0d0076) (w 0x1e425640e5826a 0x96c030413583be 0x2acc0728c2280c3 0x3e420c40e581f2)) (q (w 0x112c65e40e581ca 0x3e6036846107ca 0x2c6c72c834d0419 0x6840cb8817105e) (w 0x1de449587d5030a 0x1cdc328829711a2 0x193c3d887a10f6a 0xec07288d90b62))) (q (q (w 0x16c4593861e844b 0xec07288d9052e 0xd7433942498ca2 0xdac189831d0436) (w 0x396212cc5b1052e 0x92412c882f019a 0x237432888a311aa 0x16c432787b10f42)) (q (w 0xc7c40b803b11b2 0x396441740cd81ca 0x3342ea8185032e 0xec46c82970b62) (w 0x83407288dd0ca2 0x894188831f102e 0x1e8446e829711a2 0x23642d8864f0f62)))) (q (q (q (w 0x1a8a066c03b01ca 0x374c071869d00b6 0x3b5c39b8d5b03da 0x193c3da86dd034e) (w 0x54a106c541063a 0x33e20a9c6510276 0xdcc5fb821b0282 0x50632787b50e6e)) (q (w 0x7ec10381c50791 0x2f3417b826104d2 0x205c51a83230282 0x234c23888bf02a6) (w 0xc441818ab312e6 0xfd449583730fee 0x1e143d080cd0586 0x1ec439b86dd0e06))) (q (q (w 0x235432787b50f66 0xa5c46885b11146 0x2374328803b11b2 0x27dc17940cd81ca) (w 0xd9c10c80cc8283 0x54e2758680819b 0x13ac10dcb5d1481 0x8963fb88d1117e)) (q (w 0x1a8c35689af0ea5 0x49467c805b01c6 0x1acc3da86dd1dae 0x193c3d9878505fe) (w 0x143c5b2405b8b62 0xbfc786805a8493 0x1ed436e8ed70d66 0x193c3d987850492))))) (q (q (q (q (w 0x6c423f405b8b62 0x236441781ad044a 0x16e0c8805a8363 0x23544cd88170362) (w 0x1d2c5ad88dd1146 0x23443fb864f0f66 0xec07288d90b62 0x394066888f05ce)) (q (w 0x6c60fb8568819b 0xc84542818f105e 0x2b0c40b836703fa 0x3343fb8cd711ba) (w 0x39401d88d9052e 0x136c68a8d84844b 0x138c5a489350faa 0x2b3410588bf00ce))) (q (q (w 0x89416182f703c6 0x1c0c14b8ac3102e 0x1cdc3fb8cd711ba 0x3342d8864f0f6a) (w 0x896072803b11b2 0x39411287cf111d 0x4ac58940cd819a 0xc642a38cfc844b)) (q (w 0x11c45e08dbd03d2 0x16020f4c3bb0772 0x32ac2b84249809e 0x3b6a12cc1bb0d26) (w 0xdca066c0e5019a 0x2b52072ce3107ea 0x1fa4466425b9106 0xec2da80cd15fe)))) (q (q (q (w 0x201c5bf80cc85bf 0xcb65bf88068647 0x8343d589550e35 0xec06684bd0c9e) (w 0x2f3c5bf88fe869b 0xee62d582df04b6 0x88440f80cd069a 0x14345bc434d8076)) (q (w 0x1b7417687211156 0x1cdc1ba87ab12aa 0x81a1ddc18f0f6a 0xdd41dd8243067a) (w 0x193c3da87370e06 0x63c01d8221103e 0x2f3c47f433d869a 0x16ac16f825b136a))) (q (q (w 0xc8c1a6833d04b7 0x33401d835b06ba 0xee401d433d8442 0x16121a6c221019a) (w 0x2dfc4668e810b86 0x61c25c81c50726 0x7f474b803f0d9e 0x2e2c5bb81270e36)) (q (w 0x1adc4aa80f3034e 0x1ed43d5832d0dba 0x3341a684bd0c9e 0xcf401d83670442) (w 0xc4474a85c6830f 0x23da19ec0cd0a82 0x96c19e43b996fe 0xec0c383230772))))))) (q (q (q (q (q (q (w 0x23fa0c3c221019a 0x16ac16f8bcf0992 0x3343098b930076 0xc8e26480cc84b7) (w 0x2e4c19185c5113d 0x61c191c0cd0c26 0x1cdc1f38374830f 0x61c190864f0f6a)) (q (w 0x142c53d433d82d6 0x230a1dcc321032e 0x16d447683bb979e 0x33419e83c98b56) (w 0xfc40c3803b0772 0x34b219ec1870772 0x1ff21dcc3210a16 0xc8453d44018b56))) (q (q (w 0xaa44d589ac8807 0xd445e887c90fa6 0x16d42d08a83179e 0x264c06685fd0076) (w 0x355c1dc85a10802 0xec28584030352 0x355c3fc41a9830e 0x6a60c381a90c96)) (q (w 0x34bc50b81dd1625 0x26f45d48d450b6e 0x6140be867f0256 0x193c3da873706ea) (w 0xc841b3865d019a 0x20cc0c38abb1036 0xec1e481a9067a 0x6a41f881a9019a)))) (q (q (q (w 0x324c17f8a608353 0x1e143868c6b13d6 0x1ecc1928955123e 0x65c3278bb70f56) (w 0xec5598400867b 0xbfc114856286a3 0x1cd43c489eb1926 0x1b5436d86dd123e)) (q (w 0x29ec1928dd316ce 0x16d41a88ab3115e 0xd740cb833d0b56 0xec066861306b6) (w 0x65e266881f0a16 0x2ca413486f11b6d 0xc944f58445179a 0x69c5c58b6f17f6))) (q (q (w 0x1c0c36e881f0a82 0x31ac3d987850f6a 0x1eac48f8b8912aa 0x301a114c50b0c9e) (w 0x2d546af801b07ba 0x9a42aa82070416 0x27ac2af8bcd088a 0x2e241fa8d7318c2)) (q (w 0x255448f878518d6 0x1eac3d987370e06 0x334309864f0f6a 0x133440f850b0076) (w 0xee60c381a9032e 0x2784027814b015d 0x2f3417b826103f6 0xc9418b8835167e))))) (q (q (q (q (w 0xb0c1fa8a7b1566 0x207c0cb83b90b56 0x6a401d865d099a 0xcf20cbc1870a16) (w 0xd74325881f10f6 0x20a43e4433d86b6 0x192c11487f88773 0xec19e80cd0c26)) (q (w 0xec2d585428453 0x61c0cb82291566 0x16ac1fd41978352 0x6a40cb819a8453) (w 0x66e19b87aa832f 0x9a410382d11a15 0x66c1948319045e 0x1eac4aa87b50e06))) (q (q (w 0x2f3c446419b8c9e 0x5cc5ab41a9846a 0x3cc0c8850b1c8e 0x16ac2da81a90ffa) (w 0x33401d819b0b42 0x2a420cdc4cd103e 0x2d9c5fd89eb05fe 0x33219bcc6b0322)) (q (w 0xcdc3f7833d8bd2 0x1b744aa891f0f0a 0x193c3da87ab0f66 0xf26266881f0076) (w 0x16d419d81a91129 0x66c1e485a10b56 0x66e06686130076 0xf263fe8b8d0fdd)))) (q (q (q (w 0x1f7407983291675 0x255432483c91622 0x334309864f0f56 0x8ac39387510a16) (w 0xf260c381970336 0x20d444a8bc31039 0x16842d585b50352 0x33401d8abb0792)) (q (w 0x61e0c381970336 0xcf40cdcab31479 0x184c2088197030e 0x224a0c3c197019a) (w 0x65c0c383c98722 0x109c2324187819a 0x337c6908666832f 0x11921eec50b123e))) (q (q (w 0xfee33286630a2a 0xfc64618bcf07e1 0x335c34285fd0701 0x61c200c0cd0d1e) (w 0xfa41c98e9a8807 0x1fd43f28565076e 0x22cc5b382a30ffa 0xdac27f856d18de)) (q (w 0xfec3308c31064e 0xd6c1ae8dd308ca 0x1b74246841d0c26 0x1d2c3d5891f0f6a) (w 0x1992151c64f0f66 0x1ed439b837506b2 0x20221acc7ab123e 0x31bc42a843519a6)))))) (q (q (q (q (q (w 0x1e4c2ee866109fe 0x82c00d81cf0de2 0xc5c5e68269040e 0xa8c1ac8321064e) (w 0x1ed43d58703123e 0x207c01d86130c9e 0x18ec59e84030c96 0x123420e86850bfa)) (q (w 0x1a3c34186570f92 0xa8e066818700ea 0x247c066861307f5 0xd741ad864f0f56) (w 0xdac5b387f8862f 0x192c4538dd3062e 0xec32787b50dba 0x12346938358862f))) (q (q (w 0xc5c418835f165e 0x334347864b0c9e 0x17ca18bc367030e 0x17f44a980db0b7a) (w 0xc5a06dc4930d1e 0x192c40f84030546 0xd5c1ec865a8547 0x334309889f062f)) (q (w 0x1fbc31987e486b3 0x614392822b16ce 0x15cc3c5878f1166 0x13fc28b85dd0ada) (w 0x107430986650cc6 0x20a4446422b891a 0x82c5f3806d06ae 0x8ac181822f04d2)))) (q (q (q (w 0x195c3e4863b103e 0x17f41ac80750d06 0x2d3c66b868f0d0a 0xa8c32580cd0c26) (w 0x247c3da87030dba 0xec0c3864f0f56 0x18ec32b83b88457 0xec16a868315fe)) (q (w 0x168406680750d1e 0x150c06d88c0845f 0xec2d585b5045e 0x8ec22c40db819a) (w 0x61c32580db0456 0x356c1964187819a 0xfd2115c0cd097a 0xdbc115822f8642))) (q (q (w 0x193c3da873706e6 0x175c4e2422b830e 0x247c33085b71a8e 0x193c3da87ab0e06) (w 0x2f4428580cd0076 0x224c32488950bfa 0x9a61158323019a 0xa8e32786490a3d)) (q (w 0xe4419e80cd171a 0x8ac19180cd04d2 0xdcc117836e8457 0x8be32787b50e6e) (w 0x61c11784010455 0x1a142fe8a3c845f 0x17f430983170d1e 0x2d3c066868f0d0a))))) (q (q (q (q (w 0x192c309822f04d3 0xb52115c0cd0456 0xc8474f422f8b6e 0x61c1a6831793f2) (w 0xec11585ab11da 0x11142058554869b 0x12cc19b8b8b0ac6 0x1b5c3c28c090abe)) (q (w 0x142c4aa891f15f2 0x23fc39787310e6a 0xd445bf83cb1ab6 0x16d40c38613069a) (w 0x23b4266881f019a 0xec11585ab115e 0x3345e782de866f 0xeec18b8ab285bf))) (q (q (w 0x16d40c3833705be 0xc5e066803b0456 0xe65e780391199 0x7144fc8c4d15a9) (w 0x25fc32582d311be 0x3341cc836f0e5e 0xc5c4388ab3030e 0x34ac59c87da830f)) (q (w 0x1ff40798b110622 0xcec12d8abb103a 0xef40d488950d22 0x16ac2d080cd0c26) (w 0x184c208803b0b6a 0x8ac0c381a9819a 0x8ac32580da830f 0x1b413340db830e)))) (q (q (q (w 0xec066832d01e6 0x8ae0d3832c830f 0x65a12dc3090199 0x142c2dd8cdf1712) (w 0xa0430989bd123e 0x96c32787ab0516 0x65e01d80db019a 0x2a745b080a11625)) (q (w 0x125c38381ab1636 0x3db422f8b288613 0xf741b689eb0ac6 0x1a9c38787550f16) (w 0x31ac2858b890e1a 0x54a18bc91f12aa 0x2d9c38441538612 0x54c419832d9746))) (q (q (w 0xd9c13f87fb087e 0x22ac3da86dd0e6e 0x1ecc3c283170fb2 0xa04145864f0f56) (w 0xec14a80cd0c26 0x65c12d83cb01b6 0x19920a9c64b103e 0xcf451e41978632)) (q (w 0xf240a983230546 0x192c78880cd02a6 0x96e3448d3282a7 0x2be45c484650cc1) (w 0xc2441a42a3923e 0x1eb43fe8813065a 0x158c2af844508f2 0x184c39786d50efe))))))))) (q (q (q (q (q (q (q (q (w 0x22bc47c827f019a 0xa543ed828b0502 0xf2c28580db0076 0xa8e28582a28613) (w 0xa8c43886970611 0x1f6c24b825b11fe 0x23b414a82810516 0x16ac2da8aff0352)) (q (w 0x184c01d81530b42 0x54e06d827f019a 0xe4559822b030d 0x2b5201cc153019a) (w 0x33401c81878fd2 0x33419184bd02a6 0x193c15187aa8073 0x1f22115c2810516))) (q (q (w 0x33b212dc6571f1a 0x285c12d87c90bca 0x8d46978ba90cae 0x17f42db8b370cba) (w 0x33406d827f02a6 0x36c01c822b169e 0x33432586130076 0x17c6e88d768457)) (q (w 0x39c25883e303fe 0xecc1908aa3094a 0x22ac6e48ab30776 0x162c30983bd11de) (w 0x1d2c3da86b70f56 0x193c01c80db0f66 0x8ac46f8153019a 0x61a01cc03b0c96)))) (q (q (q (w 0x54c02fc0cd05be 0x142c4dd40e78072 0xe410081531566 0x6a4073803b01b6) (w 0xe42da83f10072 0xe6066803b02a6 0x19d43f184350409 0x4fc69480f681cf)) (q (w 0x9fc32380e709fe 0x36c01d82950d1e 0x39e01c80cd08b2 0xc5474b80df015d) (w 0x126431c85c3119a 0xb0c3f188070bca 0x1a3c13f8b7f0796 0xa541b380cd0072))) (q (q (w 0x1eaa07bc0db0076 0x116407b864f01ce 0x3341178039019a 0x192c066811f0072) (w 0x173447f40e78072 0xc8c07385ab00be 0x17e01c80cd0076 0x22c0248ce50165)) (q (w 0x12640dc83e905c6 0x1f4c323881501cf 0x1a3c06d827f0076 0x3de01c805f019a) (w 0x19243ed80e71039 0x334347827f0c8e 0x1eac48f80db052a 0x2aec01d80390c9e))))) (q (q (q (q (w 0x9fc22c857500be 0xe4066868f01b6 0x22c74b87c681cf 0xd1c057825f01be) (w 0xc6c19383fa823f 0x1fd209fc7e50a2e 0xa5402f80f71a3a 0x207207bc0db0076)) (q (w 0x192459f813f158a 0x179458f80f7023e 0x197434786130482 0xf2c22c828b0502) (w 0x193c3d5891f0586 0xe402f803b052a 0x39c06680db04fe 0x334117803880bf))) (q (q (w 0x15d422c405f80be 0x16ac2da82d5118a 0x9fc01d805f0b42 0x33401c868f01b6) (w 0x9fc180887100bf 0xa5402f83d70932 0x33401c80db0076 0x192c309826880bf)) (q (w 0xe6066803900be 0xd6c179405f8c0e 0xec147805e81b7 0xe402f88cf1566) (w 0x191c3e4403b8c96 0x1a3c0dc8b2315ba 0x27dc78640e7856a 0x1ed436e8b691f4e)))) (q (q (q (w 0x1ecc3c2819105fe 0x6443da806d0da6 0xec5c6888e81ef 0xe6066805f0072) (w 0x1a1c07085f51b19 0x13bc328865d02da 0x137433687528077 0xecc5ed405f9cce)) (q (w 0x1a60348d7c81c3 0x47e03880771625 0x4fe27084a11ef5 0x4ec3888bff1c5d) (w 0x133440f84a1095e 0x54c64487e482a7 0xf7a0a9c7f101be 0x54c5cc839317fe))) (q (q (w 0x1d2c3da86b70942 0x30f4277864f0f66 0x200c2388d7309fe 0x2e6453884f682a7) (w 0x30743f383930af6 0x13fc0a984430d66 0x11c43a5865d1ae6 0xe44018d050fea)) (q (w 0x1e143d887a10ca2 0x303c16e864f0f66 0x61472c83e682a7 0x3c1c34d865102a6) (w 0x3dcc09041538ff6 0x19401d805f1d52 0x11c42778f0b00ba 0x12846398c3d141a)))))) (q (q (q (q (q (w 0x1ed436e87370072 0x1acc3d887a10e96 0x193c3d98785034e 0x128422a84dc8077) (w 0x23413a80c480bf 0x113c3e48611023e 0xe2a02fc27b00be 0xb74266881f0076)) (q (w 0x52c538403b981e 0x1f4c0d5881482db 0x5b45cc839314a2 0x115429984f71dde) (w 0x1a1c72c83b310ee 0x341401d83fd09ba 0x1d2c3da86b70942 0x1ec43d087b30f0a))) (q (q (w 0xe43288c0f0c9e 0x83c0a98c2305ba 0x54e08a86528077 0x1adc39b8ebb19f2) (w 0x1940c3c64f0f6a 0x1b7467c81270232 0x26f20d4c64f0f6a 0xe201dca3d0076)) (q (w 0x1f2201dc03b1706 0x179c7cd86750a42 0x1dc11281608373 0x330c29a808d00e2) (w 0x144c1a541618576 0x1ecc3c2832717fa 0x8061d782f883ff 0x99c0e080e11ded)))) (q (q (q (w 0x1b7401c84af024a 0x7063d9874b0f6a 0xee01c89410075 0xec17e83ef05e1) (w 0x7fe0d081fe8077 0x8963e485eb09f5 0x317a115c68d0b95 0x7c426e82f707a2)) (q (w 0x1284120c1e1045f 0x35ca01dc0390076 0x193c3d98785164a 0x60c006813684b7) (w 0xe209bc87707aa 0x6e41c0425f8016 0x1f9a134c0390076 0x2e6406d8393028a))) (q (q (w 0x343423984ff1852 0x129406f838b08de 0xe406a8713053a 0x210c13284cd103e) (w 0x1e143a58321176e 0x247c35b811d0f66 0x193c3da87370f56 0x9a401d861307ce)) (q (w 0xbf41a0837e81ab 0x51615c869117c6 0x266c3248895103a 0x9a406a827597ce) (w 0x73206ac9bd0076 0x2f346e88bad0046 0x1cdc35b891f023a 0x210c3da87ab04ca))))) (q (q (q (q (w 0x5ac190864f176e 0xec3098275030a 0x21dc0c084cd103e 0x9a401c84a109ba) (w 0xe45c180d5137a 0xbda011c03b02f6 0x1b8c30182c91ac6 0x7ac50b40d58d0e)) (q (w 0x358a06ac0d50c36 0x190c5e882f70c06 0x3542f281d30b06 0xec12f84a109ba) (w 0x5ec01185a10072 0xe44a086950076 0x11c45938cbc8047 0x201c3fa87ef0ca2))) (q (q (w 0x8c32787b10f42 0x4762388f648077 0x193c250803b0716 0x7360118b410072) (w 0x9a6466811d100d 0x193c25081cd16b6 0x7360118b410072 0x339c0708adf1731)) (q (w 0x226c0d38e9701be 0x2434464880316b6 0x167a13ac0230072 0xa5c2a08311063e) (w 0xec08e88cd111a 0x193c3d887a10942 0x7340118b410072 0x8ac134403b84ea)))) (q (q (q (w 0x193c13a81cd0076 0xe401184a11682 0x2eac09f83808077 0x1a7474b41cd8072) (w 0x3154566422b80da 0x7f44498703052e 0x1fec3278b5b0f6a 0xec47988c311ee)) (q (w 0xee01181cd1682 0x15e429641cd8432 0xe4c5848b9884d3 0xf441e68a5104d6) (w 0x9d625084dd0766 0x2f9c13a89a30fc9 0x1d2c3d5891f0fea 0x2d0401c864f0f66))) (q (q (w 0x12847b442758046 0x20540d6847e851f 0x472147c28f105a 0x23c09c429d8942) (w 0x2c2458983770a6a 0x2ab433f8a5d1456 0x3c1c6a581f7035a 0xa3c14e882d102a)) (q (w 0x73413a899b00b6 0xec266881f0942 0x193c3d9874b07fe 0x23e0118b410072) (w 0xd9458483770285 0x11fc5cd8d4b03ee 0x13746f7867f0766 0xd9c07b88371e0e))))))) (q (q (q (q (q (q (w 0x200c4cd88210432 0x1ecc3a5808f1192 0x12845a0864f07fe 0x133440f80390046) (w 0x23e01c8b830076 0x4645034139937a 0x3a5c76b812501c6 0x1ecc3a587b50dba)) (q (w 0x2e620e6c06d0c9e 0xf341e88b0904d6 0x9a210cc4a109ba 0xe4c10c881b0656) (w 0x128426e83b315da 0x1eac01c87fb0076 0x16c432787b50d6e 0x23c461802311e6))) (q (q (w 0x138410b403b8272 0xee01c808f0076 0xa4473383130e11 0x2c401e8580811f) (w 0x1b3c17a81ab0302 0xa04145808f1076 0x3d9411580e319ee 0x69c5b48e971dae)) (q (w 0x128444f81fd040a 0x201c1ff84cd103e 0x3ebc3da86dd0b6a 0x171401c8023119a) (w 0x23e01c803b0372 0x18fc029808903f5 0x128426e82f105ea 0x2c601c802303fa)))) (q (q (q (w 0x2c605881f90045 0x4da09cc0c109b9 0x2f8c11984dd1786 0x180c5c686830cae) (w 0xff20fcc6910d0a 0x193c1ff8be701ee 0x2e340fc838b15fe 0x8c250808f0162)) (q (w 0x133440f80390076 0x23e01c803b0016 0x7ea058ced70521 0x18fc029808903ee) (w 0x22626e82f105ea 0x8c250839103fa 0xee01c803b011e 0x24ac3c287a10e7d))) (q (q (w 0xa5c1fa87b30f62 0x36fc3288faf08e2 0x23e2da88071006 0x2acc7d7811d1845) (w 0x16d401c84a1011e 0x2d4443a408f8046 0x1d0434f86f103ce 0x2bb4012839b0e76)) (q (w 0x1c0c09280e1019e 0x3d943da84690dba 0xfd47d788ff1d2e 0x22ec44f806d1566) (w 0x16d404781b9100e 0x8c01c84a1095e 0x23e559838a804b 0x3872012c03b004a))))) (q (q (q (q (w 0x16401d802516b6 0x9601d80390942 0x1c542aa83931839 0x35cc2b084ff0a06) (w 0x27dc3a58039099a 0x16632787b30f0a 0x3de0d58109013d 0xdec07b8d991625)) (q (w 0x117423987c70356 0x1d0207bc7070942 0x47be80fb0d9a 0x2da40e080cf01c2) (w 0x1a12084c1ff1d2e 0x200c34d8471197e 0x2bd208ec7ef0b6a 0x2f1c5db837306ba))) (q (q (w 0x2e8c7d3840d0e9e 0x1ed439b85b505fe 0x3ebc3d9878513ee 0x1f9c07b805883cf) (w 0x1f943d0811d03ce 0x3ebc1fa81ff0f62 0x16d4266881f0fde 0xec32e87f10046)) (q (w 0xec17380250072 0x12bc1fa810880b3 0x1b7403685b50072 0x3ebc3d9874b0f6a) (w 0x8c1ff819b0046 0x94049805905ce 0x24c047803b0072 0x1b3a012c03b0072)))) (q (q (q (w 0x90c45e8f6318b2 0xdcc6e180cf0606 0x2a140928acd1ed6 0x23cc1fa82971d2e) (w 0x23bc5ad8b7f1126 0x1c0c36e87371156 0x1b4114864f0f6a 0x2f1c1238db880b3)) (q (w 0x2b3410486cb052e 0x402180fb15da 0x4940e080cf01c2 0x224c1fa8e971eca) (w 0x1284257881b093a 0x1c0c36e88ab11de 0x193c3d5891f0f6a 0x16447b806d0452))) (q (q (w 0x8c01d80390ff6 0x822000c025099a 0x2bb40218663048e 0x3a406780e10d9e) (w 0x3d940928a35150a 0x12bc1fa83271d2e 0x1cdc45588ef0942 0x247c3da87030dba)) (q (w 0x1b4114864f0f56 0xe43fd805911ee 0x9426680230076 0xb9c44940018002) (w 0x6012803b0002 0x9400080931185 0xe2000c0390076 0x2e62000c0011282)))))) (q (q (q (q (q (w 0x74c41f40239d7a 0xee2c887c8804b 0x6ac66186710191 0x10c24287c88087) (w 0xcca021c2bb1986 0x7642c4405983d6 0x24e0d58eb4811f 0x19bc26b81f119b9)) (q (w 0x155c064c65109d6 0xf64285890f095e 0xf1c0f8825481d3 0x396433f823109e6) (w 0x3de32881ab1636 0x1f8473f8e290dd5 0x194434385f501ee 0x3262ab80c91072))) (q (q (w 0x1adc4aa812916ed 0x1e243bf87370dba 0x69c07985611806 0x1b5c00e812681f7) (w 0x1cbc3988e6712aa 0x1d4c1778ea9053e 0x3cc0d38d3d0e9e 0x153c23180fa8213)) (q (w 0x207c25780c90212 0x1ba064c8b7099a 0x1e9c3ce86b712aa 0x1a1c3f085f50dd6) (w 0x232c328883901ee 0x72c16c406f81e6 0x2b043978e6712fe 0xbbc3688d5506ea)))) (q (q (q (w 0x3cc2318a0f0ea6 0x3554560411d834e 0x153c0b9884f05de 0xd740cdc11d01f6) (w 0x69c064806f06b6 0x207c284850101e6 0x13fc07488b7099a 0x2b2037c90b100a)) (q (w 0x32a045c0870116 0x122c04687371462 0x127c3f087890356 0x3ea056c95f0ac2) (w 0x1adc75d40c98a9e 0x6ac02140cb8e6e 0x393409387e100ae 0x213c6aa87628087))) (q (q (w 0x1be33b806e81d3 0x27bc5c881650fe5 0x3ee2bc830b0ca2 0x59411c89fd0f91) (w 0x15e418585ed1a5e 0xf142d084ff02cb 0x19dc485806f1196 0x188c125857e8383)) (q (w 0x1ccc36287a10172 0x2b414d8e7f089a 0x1a1c3f987e10bea 0x32441c89ef01ee) (w 0x3a469e844308c6 0x197427f880501e6 0x242c45b89050a12 0x19440e083d90cee))))) (q (q (q (q (w 0x14041ad819a815b 0x396205cc0f30a12 0x186328868700c2 0x1841e381f11809) (w 0x201405c80619072 0x241403785a1015a 0xf6433b890b116e 0x45434f40ad8382)) (q (w 0x3a141c486e91072 0x7401f80f3116e 0x25fc4aa86d7024e 0xdcc14f872f0e62) (w 0x7640280f30ca2 0xa2400e835d00c1 0x168427f80ad04c2 0x70433b890b00de))) (q (q (w 0x740d38804803b 0x359c23989c8803b 0x19d2030c8cb0fc2 0x355438f406f89fe) (w 0x1cdc754835d1f62 0x32da056c6b30f12 0x106c3f0851d0e8e 0x1a1c26e85f50766)) (q (w 0xeac46586510942 0x2b441c8a5d0f92 0x4fc3b887770eae 0x241440281a71216) (w 0xf1205cc44311b6 0x20e405c85a101f6 0x1dc43bb8757015a 0x197427f87110a32)))) (q (q (q (w 0x69c45b89050276 0x1bc09f88cb1216 0x2b600e88db100a 0xe3a05cc0e11c5d) (w 0x242c05c874b0f4a 0x10ac09f88cb0ca2 0x242c4658471015a 0x7446d806f027e)) (q (w 0x16840b283c4815b 0x4fc46584ff015a 0x1bc485801d11b6 0x28c0388ab4815b) (w 0x26cc58481590542 0x103c2f580231606 0x236c09f86510aae 0x4fc228805e8047))) (q (q (w 0x194401187c90d0e 0x20140d3813f00c2 0x18247a1402391b6 0x8c11783ab0f92) (w 0x236c250855706ce 0x15e418582248047 0x13bc01185a1078a 0x4fc46580ad09da)) (q (w 0x242c00e88db09fe 0x1adc777401d80de 0x1adc0c482da8047 0x300c3c480650e6e) (w 0x3ac0d0831f0ac2 0x2b041ad82ee80bf 0x5c397406196f6 0x5cc733816f0c62)))))))) (q (q (q (q (q (w 0x17c2a7875300c2 0x68418f88b7120a 0x31200bc0eb08e2 0x2c0c209825d17f2) (w 0xa8409b811f000e 0x8dc22784f7069e 0x1a1c22a88770c22 0x20e426e82410ca2)) (q (w 0x3ac73487e1002e 0xc7c2ab8367100a 0x4fc46584a11046 0x5e46d86751216) (w 0xf1402fc0351195 0x1444282801680c3 0x7427f88230a1a 0x766b68b7a802f))) (q (q (w 0x7408a81771ccd 0x1b5c3c28fa70ea6 0xc844e987310e6a 0x110c71d401d834e) (w 0x1be5ed84f701aa 0x1e2401486b7154d 0x1a0c34380db0c56 0x13430d823b055e)) (q (w 0x2f6c037805301aa 0x20e400e835d06b6 0xc8445b89050aae 0x69c46d85030a1e) (w 0x243c28588051196 0x110c27b4029802e 0x38c3678555007a 0x10c64f8a931866)))) (q (q (q (w 0x1d343a486dd0f06 0x11cc5cc839307c2 0x52c0d587e11ace 0x13741d988770302) (w 0x155c266816b14ba 0x69c25088b7120a 0x140c28780291196 0x144c40288db1046)) (q (w 0x13fc00b890f0a16 0x2bdc4d287f28053 0x138442486c90386 0x5ec01440438942) (w 0x142c46d84ff0086 0x5c48785131046 0x5c2ab8367041e 0x2c5c76b8bf6802f))) (q (q (w 0x1e2422f854f0dba 0xd740d380db0da2 0x222014c01d06b6 0x1361b381fd0942) (w 0x1b3c01e8a431625 0x2da409380df01c6 0x22dc26686d71dae 0x13446d405380da)) (q (w 0x1e22026c0170a16 0x24f42b0806f8d3a 0x16cc14b847100da 0x19d409f890b1196) (w 0x1e7c6c14071834e 0xa5c38884250856 0x15642a4854f0b66 0x13fc33a80711216))))) (q (q (w 0x243c45b8905002e 0x2eac46584af009a 0x1ea43f0408991fa 0x26cc0b18b990bae) (w 0x194448582731612 0x232c2ab83670cea 0x20e42508d4b1756 0x5c27f88fd0112)) (w 0x226411804d121e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761401),(1,46196027622608639522112334557918339078),(2,138552760934520),(4,68009641239055924328562821),(5,16174981321),(7,14362280039),(8,123709488275657),(9,527425932572828993108897931316),(11,64984190459764303940984872),(12,8296317647994327530687072294838290),(14,1393940870750453478199875775019644083323002905),(15,693328631907169929454030012421),(17,1950094376336334873),(18,1017928976184942632),(20,11419163613187714893413382348960883793238262276121),(21,900801848285380649),(23,117111478222900),(25,108313439338637),(26,14295834744),(27,63144820480370397701593152072028954656),(28,1736825),(29,8043748807169063231636),(32,1135023662383767645),(33,8117535783463565893752),(35,119687567144357779625836585),(36,7674638256168252833927),(38,64984375030790033368424501),(40,1013429227465842808),(41,4694606348500909498621070295519962792359870489),(42,1040427731861512232),(44,1139516821281759272),(45,20771641885507841357924629749487099929),(47,14295171144),(48,1035945020337561705),(52,18610672720312785016853357644136726537),(53,911223011752229737491532685329),(55,7159948101264211158555420273057800),(56,344402313455119273724638350724150744915993),(58,16175079631),(59,79723788017704),(61,110510113595432),(62,7822284244907463188520),(63,841870561897551867150017929268),(64,900795251014271017),(65,4462526301070741855843290250944529),(68,35727322837101632506068775331986374681),(69,720663362090967181),(71,1062977068562685992),(73,113810125070481),(74,1085491219684466845),(75,623958051743677021198347403284),(79,968391031698727045),(82,539804727765020336780639010951),(87,801735851965055028),(88,3122269042073628697510251163484095463016357913),(89,34564106562010543516367238040686460969),(90,584376010969011970168548925481),(91,17181761708),(94,12986944728737325260817),(96,569512871704852527901645709457),(99,75868987524888536621162537),(101,15975173130948329078804),(102,16107864185),(104,517249969179152949876126366038117977702416),(107,9335070433024144933062),(108,571992983023864003844931567736),(110,72544072554537786115506308),(112,14430150727),(114,96718677764131257546309673),(115,1085491216865534097),(118,1035946675980877865),(120,70125999563390690931212341),(122,544751954929949145337651363976),(124,7464738856965577608178035170025497),(126,86321663098932),(128,117107988783156),(129,118211795869897),(131,117108525670452),(132,10323037385189537887314687580033055724582859956249),(133,12349136936),(135,116558702747701),(136,127008761307271),(137,1711436583582441549),(139,1265580219130355732),(142,84566322259472694372942767884441747489040233012650009),(143,80274080735272),(148,2084433416142897909742993993735723683268844546134770901001),(152,120407060545683),(153,986394433817002141),(154,7416298264146329247796),(156,4665486586532761931152242823635089),(158,1387144423317872660),(160,479138343962291096286975437379767795712031),(161,64382863906313925882445969),(162,132504104443944),(165,87421711720590),(166,8302025744948517216416),(169,29231292883012466368212186667717929857543634468868),(170,467994533489602041545992814728),(171,9445818439363969917073),(173,84627943648315083336130577),(176,4888588138900140073680389195046952),(177,76472675441731484377055377),(179,109412145684615),(182,716154263898742837),(186,15385147554160794050585),(188,7600977380663920664718),(189,16175128616),(191,106390084321065885277790281),(195,11053866268715675176345957795883066567569577132036),(197,102767402575405634826969113),(201,11806208974137992667153),(202,239480565289222993572211130953209474892529993588613140),(203,1711436584052023349),(204,7969952819826344042629),(207,479164097896708586432537708442763116404761),(212,1349348909755331459756506900521918566605463572),(216,72543851180086005406605353),(220,16980517077),(225,8080646800016091455645),(227,11363464594522804396052),(228,36572699452641923228180500),(230,164713947257582587333734092807526443900953),(231,1315079681447600132),(232,15101288641),(233,11611185192),(234,1878051627853062169),(235,11073388584),(237,11611185204),(238,138002468020357),(239,11074052148),(240,127007888285736),(244,33615931609010919511450218199963746360430501920807),(246,164714279970289145548658712388655036702740),(247,139103724740809),(248,15503515688),(249,1126031863674757304),(250,11946811527),(253,1035923583015108649),(254,105565531840553),(256,1130522268021194885),(257,106115221561384),(262,164714279970289145548658712392503998537753),(263,1135039062526845120),(264,117112150016204),(265,101716705206312),(266,14362279988),(269,812153955698077562093472915481),(270,8121049174),(271,8855301943827497320489),(272,8322211925),(273,4706051403019908318825636024164488),(275,1135034114724331686),(278,1661845856363642888),(282,132506722296001),(284,12483674284),(286,86869472190497),(287,10367633169960086642720),(292,126455045546025),(294,139096274690101),(295,995415378712182941),(297,68312426258419626032734356),(299,8560307171478016008233),(300,1013428676367458449),(301,1382810916588868923926203911319784345466830876),(303,16174882937),(305,84933606337232436765990937),(307,4464580457792821952520),(309,121510330744989),(311,124825649438156246720233486),(317,131957436235919),(323,29319845655362830996938769),(326,14610298719827592028177),(328,20106723552424035064771149813984206852),(336,97318524297256),(338,66498041319241612252029068),(339,1139543210366345404),(340,132503634845841),(341,106114751766568),(342,97318390079528),(344,15973802024),(345,72846488364282292471103628),(347,106114751537192),(348,132504104607784),(349,132503030603816),(351,1080992019110232105),(352,8302025743298309890193),(353,1466420),(354,842263300809064500),(355,12013690932),(358,123708950962321),(359,8523359642333554999349),(368,65289853495511063467188277),(370,7121289990347439611944),(371,1581108),(372,828760198978109492),(373,846774597487591476),(374,3568500385236385181590181774386812188436455449),(380,1130522268021588116),(381,12415565864),(382,12953526312),(383,12987070831177366765599),(387,5111711971772292256281481385705525),(389,1044962122311327951),(390,15503769640),(391,34155733486841470478614545),(407,14430027923),(408,52291945372594961009139752),(410,1013416029835952156),(412,15503654952),(415,279805582297348167637781389332),(417,139103724642344),(420,1139508573870653492),(425,596752993362621062023832731781),(426,1135012671898640540),(431,16175079628),(432,12986944727088862855199),(433,10330559504839942021139),(444,594280740024615654462810464401),(450,68010121106633660036661368),(451,1080987070300659777),(452,9335178522161833042077),(454,8707908156116052811940),(458,3910993502292075184158),(461,1459212463857246212),(462,1013427027905683604),(464,1085494518152233153),(468,9445818456958974992544),(469,76472491113901234607554644),(470,17181761740),(472,14362288152),(474,8302025743848468717728),(479,12027736550504854511622),(481,240182432915918712263783161878),(487,1013427027636887685),(489,963883583378350214),(490,1035941177416278150),(493,1013431426489106552),(500,9445818456959310078097),(501,3579051189256885346329),(502,10330415394599534272529),(505,118210990055561),(506,4362502177),(507,1044962120432099368),(508,85769960562721),(511,109959283499049),(514,1013430876397641887),(515,14020088499305101885472),(516,127008694083624),(518,15053020595190753755202),(522,7564070381167729320071),(524,14362288180),(525,7859029134062415544360),(527,1126017568010199174),(528,4103507276490550193378779082299520044358828076),(532,1062180362136924143384868921369),(535,1085491220020060320),(536,12544222867120810532889),(537,8855513638850856026253),(538,1085491220019650705),(539,8043753310768690602117),(541,309511307094160942554939645977),(542,8892253987565024190600),(547,71334740861516989435453585),(548,12101532538946816909380),(553,547233879785268492816664821893),(556,16175079596),(557,1040445326866243729),(565,940933566386292390880713711624),(567,12987070831176427241489),(573,123709689569481),(574,13577312601638340780073),(575,8855473101503118696489),(580,33853944744784538091667500),(589,66498779238544156535169158),(593,9445746396616224645265),(594,1878069768452743188),(596,309519165997400627436425879556),(597,62870525909568882736169000),(602,76171181978181916681084968),(605,15638257704),(607,1387177408263856153),(608,15638011944),(611,4612122919274396745760),(617,132506789404712),(618,1134975282261442644),(633,128108608430120),(634,65803925509050871031312208170699718687),(636,1139534415213011077),(638,9224385467181551575197),(653,1153045213960806560),(654,812149117375392979105582989337),(657,12953116712),(658,20771641885507840472476410611734143001),(660,139102582915136),(663,1531274456545533971),(664,15503728680),(668,1126026364035940393),(669,869291495844454440),(670,391225323398772319685473148948),(671,1135030266232471708),(672,36573843402994766131363865),(673,126458199482470),(677,1387137823630499845),(681,9445818456959310561487),(682,262472003637517751443241058334),(685,96725429056282854917644313),(691,9335137985918171078813),(692,72544035692579781206057001),(702,1080987618580340776),(711,99139185689483229163495449),(713,8053776436),(714,500937685811321084694425352213793478287401),(715,139102583947384),(718,968371787158249616),(722,9335137989766125912128),(736,127006546477096),(740,8486254462465070981161),(742,16980517089),(743,13577884612119143186529),(744,1387177409069359124),(748,9335065898634903167060),(749,101167016239144),(767,7933059331129169125523),(768,279800745413419528413704822792),(776,1080995317645164718),(779,5111761502976050173704969630416949),(781,2056358),(784,120407261962397),(787,9445773403368702869544),(790,17181556940),(791,140752992084008),(792,11806353092076257116189),(793,9445818456958303740061),(794,37782068079683264107937804),(795,118761685893324),(810,1711473419906539573),(812,9445746381770133455005),(813,8892366595151787262145),(826,16980517084),(827,16980517021),(828,11806479192864682352657),(831,968386080809410717),(837,1013430327111311517),(842,426024),(846,8782540869556344792471200375939080),(848,49183545467200383874201322732220628996),(849,1787965337157812228),(850,70126036028970345511034900),(852,1823994134176776196),(853,3318039),(854,1842008532686258180),(855,12986944727638216351775),(856,229252201357332),(857,12987016787981033013279),(858,3514653),(859,3547445),(863,3318025),(864,81304430810679363213336642),(865,153825243599987664419887988331581316194313),(866,3481873),(867,3547409),(871,25994340227052891329839108),(872,262470492037476332793191841836),(875,3449113),(877,3514649),(878,3547417),(880,27807507699133690547486740),(882,3547421),(883,446499651663900788226638423720145010892808),(886,3252517),(894,3449129),(895,3481897),(897,3547433),(899,968361341596360756),(900,1783483730447679532),(902,1819512527466643500),(907,187470759501844),(911,11806425149670160703520),(917,8301940153461960220805),(923,3547457),(926,1787975236655292420),(932,3481929),(933,3514697),(937,14610298737421724516418),(938,3318097),(947,113260906021007),(956,11806353092076122742801),(962,3514721),(963,963850593599782998),(972,309519165960660268824102510624),(976,3481969),(977,12987070831176628543513),(987,4422080338314117699579800034803847),(989,229256563753020),(990,12953526324),(996,14631420108),(999,131956496588993),(1000,7600977380114030616710),(1012,16980517095),(1014,99135754491495030840303621),(1017,119860593524856),(1029,120960709206217),(1039,876630),(1044,132506319429833),(1061,4612194975767178092576),(1064,36574175444402937182822425),(1080,15436791929),(1083,126457260597391),(1099,933479333066105051410921234449),(1100,66801047699485813583093813),(1108,106389641527147772022104089),(1110,99136086640987943144554504),(1114,257520848017045989605989679112),(1116,80273342496888),(1118,2150190453584585897409895756611588),(1144,15053475467550016503874),(1153,12349128836),(1160,34155733486817281222803473),(1162,8302025743848535761056),(1167,3416445),(1170,1071984270166614182),(1173,4464621008333759127584),(1174,544759509646406076895413289100),(1175,1130524467246309524),(1176,72845455265533977341075596),(1177,959376132037197876),(1181,2535558721303479567159450793091080),(1183,725145517147291678),(1184,15101255893),(1185,1359924),(1186,1139537714418983069),(1191,139103723774005),(1192,16979525696),(1194,3416405),(1195,3394583751268568899604),(1197,990910679572783251),(1198,2892097),(1200,1531274456545533977),(1206,118761685852295),(1211,2150116177182228783602249391816713),(1213,10330469431197724491796),(1215,3416373),(1218,37782510914157413711216669),(1220,3514709),(1226,4612172453920750608409),(1227,563000534983155732),(1228,563003283292266516),(1229,563003283292266521),(1231,563000534513197081),(1232,4612100382582011887636),(1236,34154552751087973879250964),(1247,544758907139085310978716827701),(1251,3449161),(1253,257520848017045989606123896840),(1254,257520848090832965900962103304),(1257,96718677692073663508422681),(1262,106115355779217),(1264,783720903834050612),(1265,4612122919274464018492),(1266,4612122918174146920480),(1267,1884247),(1271,1139531116677685405),(1275,12987070831176427577376),(1277,29319661219451688064376857),(1286,12987016787981905764384),(1291,16845750444),(1293,279803768724151291762180300820),(1296,1071953480082661511),(1297,4612100396326712680473),(1299,8855473103702141952157),(1300,208923115102300),(1301,102815075917981),(1302,10330613552982870114321),(1312,99136086609449551411879961),(1313,990910129816895621),(1316,66196547783641049131622548),(1318,229254349103124),(1326,120410818732189),(1329,257515709381291294091886379016),(1333,29319845686869884097691656),(1334,62569327476838052316414088),(1335,186930197864468),(1336,85771907293237),(1337,959367887646138420),(1339,2433305),(1343,154487558414356),(1344,14698602694),(1346,11806425149670160670752),(1347,2629913),(1356,2213847997219260776468),(1357,37783101313542317509124113),(1360,990910679572783237),(1364,594280737995284635378328305784),(1365,137454121820307),(1366,117108659953811),(1368,235299515310100),(1369,1892404),(1371,8523368657784918917252),(1373,68725181423645),(1375,77379554458553868021375096),(1377,11806479192864883712025),(1381,279796513545776008663348224020),(1382,89464347903039054343880729),(1383,89464679944432381115809817),(1389,127558852591782),(1393,84632186611108023470596116),(1394,462804790350056340991316879557594156417028),(1395,106115557081245),(1400,1085491218207932573),(1402,15089999660526313381934),(1405,106390084249001693230407705),(1406,16779059393),(1411,381133864946563473257242248670869387993113),(1412,117108525670534),(1413,99139185693982980500168729),(1416,4612122914324513988633),(1417,9798992004),(1420,138552827412601),(1421,94568671584401),(1422,515043811359123902082040602744),(1431,9445818456958303461533),(1433,37782510954692559136620573),(1435,132506655056079),(1438,17181843628),(1441,138004548583588),(1447,117655261069376),(1449,66801047699544089108652085),(1452,87971601719431),(1453,2072769),(1459,983009019136208714960300400665),(1460,10330505466592283009046),(1464,8892344074404401520797),(1467,10330559516384881221654),(1471,2072817),(1472,1265562078530674713),(1473,14430150857),(1474,1878069767647240212),(1476,1711436584052072507),(1477,10330559509787811454981),(1478,16175128769),(1480,16779108527),(1483,15436791928),(1484,990910129817288852),(1487,534855084593347406908034793606),(1489,11806479192865621934111),(1493,127008023158985),(1494,1387177408666705940),(1497,1085495069048881318),(1500,11806208967541325561887),(1502,72845418376549429549342860),(1503,981902929958609095),(1505,132504104460445),(1507,14905446628855839596585),(1508,1085495069049110703),(1509,4612100385331193577503),(1510,3910993502291873857566),(1512,1949923),(1513,9445746394417000358045),(1514,972895731106521223),(1517,14430150854),(1518,19647332235236435579535368),(1519,1139532215585316984),(1521,16174817452),(1522,131955757621360),(1524,2398315440155648008200),(1525,9445818439364976566417),(1527,959375032324243576),(1530,257506036793998641153001570312),(1531,2150098845719631791801134525636612),(1542,127008090284233),(1548,14362869824),(1552,37783101264017566357487648),(1557,1010191112170186327141122588703),(1559,106389051208803469509255191),(1566,4464621025928227135520),(1568,1085495618804056136),(1569,14497276051),(1574,139104396042404),(1578,1507367),(1582,123159664599136),(1584,114859759342597481028755488),(1587,990910679573217413),(1593,544997683828957251),(1596,1044962122311262409),(1598,2535529007115759272699764303699993),(1599,17181843663),(1603,2292140091871939281655592816713753),(1605,34155733486841473699938324),(1611,1013428677710028948),(1613,11363757346092111798297),(1615,10330613570575056158737),(1637,1315075283132653581),(1638,16980385985),(1643,2072801),(1648,206716307120201),(1655,10330613552982870097937),(1656,1265580220472336404),(1657,279805884528888644087987830792),(1661,10330469437794794242065),(1666,61151627840759837748313717404443615249),(1667,17181761743),(1670,12986944727637813633041),(1675,12987016787981436035104),(1676,1130524467044843668),(1682,237502900961340),(1685,9445818439364976550033),(1687,15571148975),(1692,7969961827025531486340),(1693,1153051809688166560),(1698,16175128711),(1702,84627943648308485461057558),(1703,1013428676367474808),(1704,89464680084040121072164881),(1707,4612122914324849532953),(1708,3568289390562598732611920067987327424508715033),(1709,11806353092076257017881),(1712,89464347903039054343864345),(1715,900799098364567561),(1720,983009018693486852242999001106),(1724,1000352269719158943043914375200),(1725,871608923411475771952847912968),(1728,56494056015493839417948360825565659140),(1729,99135754491495030840434713),(1731,15089828501747556081668),(1732,89464347812963213304201221),(1739,3568263527607189246879915393821370851401130001),(1745,16175128801),(1746,89464680084040120937947153),(1752,842261101920100494),(1753,1153054008711553181),(1754,72845455315073572302602373),(1758,32040297616812779986280454),(1762,9335047906772287815708),(1764,16175128774),(1765,14610330271413866733609),(1766,119688268305299409180672066),(1769,14610298723676822274079),(1772,963856087936049173),(1778,1139534415614607388),(1781,1639371844329504829),(1782,106113543676051),(1784,990910129816969349),(1794,14905446628856040955950),(1801,53199193144132843315757192),(1805,1532070),(1814,783720903901175965),(1817,85769960726549),(1824,1013429776952729720),(1825,1139529467276009619),(1829,1040442025512673415),(1836,1126031863674306719),(1837,391225323398794841533511311380),(1838,29319845686869884097708052),(1840,12987016787981905371153),(1843,14647012049144898576388),(1844,34154847921514998585786385),(1848,648584319253864473),(1849,1135030266232430748),(1852,1878047778220187677),(1854,11806425149670294814737),(1855,11806425167262682431505),(1857,62569327548896197049720968),(1865,18135842811238431282331656),(1867,4464440851152645595156),(1876,1000352269977598010409617891360),(1879,1139523419156750481),(1880,16979525728),(1881,66498779238544706290983045),(1882,113810192195729),(1886,119861063303365),(1887,127007888842789),(1889,623994323909315723726549590212),(1890,36573843402994766265679897),(1892,3468379739159299039239),(1893,20771337609743357579739415999789916185),(1894,2150158270771006118245676664365097),(1896,12986944719391476154397),(1897,139104395894941),(1905,15089733919008555704326),(1911,1387144422915022873),(1912,106113543676058),(1917,15503605895),(1919,1157564208629350464),(1923,17181835479),(1930,13356122247),(1934,13023815693936053395461),(1937,1010196854899879905402200621122),(1938,118207835963539),(1942,1085494518152282312),(1943,11806208974137992618001),(1950,9445818459707753955462),(1951,1035942826683719814),(1973,89464975092337560468619289),(1974,7140240110045289796707033200984080),(1976,1697925783357923348),(1992,36573585040478146920652820),(1996,71334740861516989435453573),(1997,16980517071),(1998,6653437518339196800118881595760708),(1999,990909029500035219),(2003,12986944720490987782175),(2004,15973417126),(2006,7121240437007643189390),(2007,206716306792489),(2009,1044962122311213191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611247 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a745cc874d1615 0x156414b833f01be 0x13fc33a80711216 0x1b4026890f034e) (w 0x22446580170b5a 0x2a144854071806a 0x71436d8c4d0e6a 0x232c0368e93024e)) (q (w 0x2eac075831f034e 0xcfc33a890a8113 0x22447e80351196 0x5c27f807101d6) (w 0x62a038c04d121e 0x2262bc85b70bc2 0x16cc54283110b29 0x1e8439a80891216))) (q (q (w 0x1b5436c86db12aa 0x69c2ab88cb15c6 0xc2c06b408981e6 0xf1c2bc85b903de) (w 0x1c446d88fd0112 0x13fc00b804d121e 0x7f432881f28113 0x134487858b06ce)) (q (w 0x208a00bc0170112 0x1c446d850d0cee 0x201400b804d121e 0xd741ad811c802f) (w 0x3cba026c4630212 0x2c6a038ccfb150e 0x2260d584a70272 0xc1c11c80a70295)))) (q (q (q (w 0x1f22051c1ab1456 0x236a056c483091e 0x5c47a80b99282 0x304197811e8193) (w 0x30658d82ad0956 0x10bc3478b2f0f91 0x1a2c0d880d5835e 0x23d41b381fd09fe)) (q (w 0x390406040d7802e 0x3cc4658e690fc2 0xc8448581af100a 0x1a2c06a8cd7121e) (w 0x17bc53785888183 0x1c744c480a303a6 0xc2c3e4808d1936 0x39a43f084bb0af2))) (q (q (w 0xc8407983670182 0x242c0d7814d1196 0x1a2c06a8cd7121e 0x32427f80d7100a) (w 0x243a051c01711ea 0x56c36a867502ea 0x25446584350fc2 0x335c04b40c1900a)) (q (w 0x3ac204bc90b01e6 0x1b0c09340d5802e 0x1b541b883750242 0x241446584a50e5e) (w 0xc8440280f3116e 0x13041d3808e81af 0x1f845898a9b0bae 0x138c160896d1886))))) (q (q (q (q (w 0x25c06a890f01ae 0x20e411e80c11216 0x13fc40280c90146 0x2e2047c01711ea) (w 0x25e66b890f0a2e 0x23c411801711ea 0x23e1508e12802f 0x71a051c785033d)) (q (w 0x9c1cd40b98652 0x30600b8950804f 0x3acc043807701e9 0x6b429d4077835a) (w 0x3560b384dc8193 0x208a06bc131177d 0x142c46d85131be2 0x13fc47a80c1121e))) (q (q (w 0x2c4c0b38bda81b7 0xb5a074cded035a 0x9e1cd802701de 0x3d617e85231205) (w 0x3d207bc0051195 0x36e00b889d01b6 0x49a074cdf101d1 0x153c36e840d1dc6)) (q (w 0x298c4e6874d0232 0x11c42d9806d1482 0x3a441c80e10322 0x242c46d88b7120a) (w 0x227427f88db01ee 0x208c281850f002e 0x3de487850b0a26 0x2f6c31f8f151e79)))) (q (q (q (w 0x10c3488683171a 0x36c07b8017113a 0x236c2898823100a 0x23d4060890f0a16) (w 0x25c41140c189fe 0xe5c3f640978182 0x634116862481b7 0x3de036829908ea)) (q (w 0x1b6437f87490dcd 0x3dc0c685f5024e 0x16cc036829908ea 0x5c3e7889c81ef) (w 0x29c469c40fb8182 0x154c2508c67098a 0x208c28b88db09be 0x1a64666890f09fe))) (q (q (w 0x3ec00b889d0182 0x42417e8af08213 0x3ec00b889d0182 0x145c19a410987b2) (w 0x138c24988db0aee 0x333448784ff0022 0x4bc778411d8d32 0xa0c7338bf48263)) (q (w 0xedc6e686d103ca 0x2e45d680db07ca 0x1b5436c897f0e92 0x4c441c818d15c6) (w 0x117424087e10fe6 0x13fc3198b7107d2 0x3cc03688b7120a 0x236c28a8507100a)))))) (q (q (q (q (q (w 0x1a6404b81bb0752 0x4242d68ccd121e 0x227407d811d1196 0x36e47e80c1002e) (w 0x255411c85e50315 0x2b8c5e486d50266 0x1f840988839031a 0x3cc31983e90fe6)) (q (w 0x236c59b85790b6e 0x201434c81bb0752 0x232c084809701b6 0x13fc44e80fb023a) (w 0x24b200bc0c1002e 0xd9c4a8400d801a 0x30661088ca812f 0x67400b88db1016))) (q (q (w 0x1b0206dc90b0656 0x840a3808509e2 0x1b942368477048a 0x261431a8b331342) (w 0x243c19580db1a4a 0x22dc4828017012e 0x3ac47a819d1216 0x17a010c8051046)) (q (w 0x674358877f141a 0x14fc487832b01d6 0x5c411802116b6 0x8648588f5100a) (w 0x17e17e82030191 0xb944e380e10a39 0x30450683110f02 0x64403082fd1196)))) (q (q (q (w 0x5c485805f1072 0x40c0e18436810b 0x21607a808509c2 0x1f8204bcc8b1195) (w 0x242c0798379061e 0x236c0798097002e 0x6444858017010a 0x243c298805f1072)) (q (w 0x23d4402802116b6 0x17e18882a68043 0xbf417a805906fd 0x8415c83671dfe) (w 0x1644cc890e80b3 0x23d4402882301d6 0x359c2398a6a80b3 0x1c22042c8cb0fc2))) (q (q (w 0x93a04bc3190652 0x138402181030386 0x105c1e083528087 0x3060cc807b074a) (w 0x86010814500b1 0x99418280d312ed 0x51c1ba8e5d024e 0xc7c07586310ab6)) (q (w 0xeac34d4059834e 0x6ac783867f0836 0x54c41c40c9895e 0x49c01f80650192) (w 0x69c0428e5d0196 0x1adc37280591046 0x22a43c487370dba 0x2274465890b08e2))))) (q (q (q (q (w 0x5c48288b711ea 0x1840f08b1281b7 0x11441c8cf3155a 0xf402e81250232) (w 0x32464f87e080bb 0x22dc266816b0d9e 0x381438f406191ea 0x18441c835d1ba6)) (q (w 0x17435486a31d52 0x69c06d80ef01c6 0x1adc37280591046 0x22a43c487370dba) (w 0x2274465890b08e2 0x5c48288b711ea 0x1644b088da80b3 0x232c454877f12aa))) (q (q (w 0x23d444e890b002e 0x236c38b896080b3 0x5c18f80eb006a 0x25546c0405d900a) (w 0x2c6a030c77f1e3a 0x1f8422e80c98956 0x15c0308e610ac6 0x29fc5bb8127007e)) (q (w 0x22dc00b84cd02d6 0xd84026406181e6 0x1360d38d170ac6 0x25545bb8129024d) (w 0x1dfc39b86dd0d6e 0x18441c804d0f12 0x208c01a88db01e6 0x242c02c83d900ba)))) (q (q (q (w 0x69c45b8905002e 0x23d44028021113a 0x1b3c06986e080b3 0x2e140dc890e80bb) (w 0x133402e40618daa 0x30aa02ec8b7002e 0x34e2af8ed10d5e 0x1cdc0658bf70c61)) (q (w 0x45435680d30f12 0x49c01f806500ba 0x241400b806112f6 0x3ac18f81a7116e) (w 0x2dfc487405d913a 0x17446d8d5700cb 0x2014010889d1046 0x176465805911ea))) (q (q (w 0x1e242af80370ac5 0x1b6c36e891f0e6a 0x22c5de40378daa 0x29740d581610f92) (w 0x2f7c33a40cb8576 0x20e2069c90f1f36 0x158c0b9845d0192 0x1dfc02b89d30abe)) (q (w 0x1ac409081270e5e 0x69c01b8321010a 0x1f8202bc017116e 0x32e00b8d0d0196) (w 0xdd40cb8c610729 0x1dfc39b891f13a6 0x5c0b580cb0f12 0x243c19081a7120a))))))) (q (q (q (q (q (q (w 0x5cc6b840cb8cee 0x1abc17f801d0ea6 0x69c01b855f13ee 0x1a45fb8124803b) (w 0x274c1ba8c6106ba 0x1e243bf8737123e 0x38c0658839003a 0xdc02b80df01de)) (q (w 0x5c33b890f0642 0x22740d388b7120a 0x15e465861311ea 0x236c034cd5701a5) (w 0x23d444e80570197 0x2014010805900ba 0x2c4ab88da80af 0x176075889d002e))) (q (q (w 0x136407f85ff01ad 0x13840608bd51626 0x32c02e88230942 0x15c02e8823113a) (w 0x8447a880500b2 0x15e50d88ca8043 0x208c0ce80eb006a 0x8447a8805002e)) (q (w 0x1cf46e540599216 0x247c4e38d6108d6 0x1e0418c82d10e06 0x279407787890efe) (w 0x241402b8a0d116a 0x232c2d9847100da 0x2a413582a48183 0x33ca054cfad017e)))) (q (q (q (w 0x16cc036801701c2 0x14d433f40bf9196 0x6140c8883901d2 0x8447a8805017e) (w 0x16601a80591216 0x2fe36a877f033d 0x2aec065cb5b121d 0x1d1410d40d391b6)) (q (w 0x3cc46584eb149a 0x201446d8021002e 0x16e411140d791ea 0x6dc23f83f3078e) (w 0x6440ea80be81b7 0x208c06b80db1072 0x3cc48887e101a6 0x5c44e805911b6))) (q (q (w 0x23d440288b7120a 0x1ba02cc90b0042 0x15c03688a90b66 0x15e14b81a71196) (w 0x844858059006a 0x1be00b880511ea 0x1fca05fc31f190d 0x3abc4f781ab1d6a)) (q (w 0x3cc48887e100ae 0x242c0d380bf1046 0x355c4878021002e 0x164402806f11b6) (w 0x1adc0ca405791ea 0x1343c487370dba 0x236c07980571072 0x5c485805900de))))) (q (q (q (q (w 0x23d440288b7120a 0x184093404d8042 0x13401088cb00da 0x201407588f5033a) (w 0x2c4a02bc823006a 0x2ab4049809f01aa 0x265a02cc1ad0942 0x1643f04061802e)) (q (w 0x15a037c1a500b3 0x55a04fc04d1786 0x6440428be30d22 0x201400b809f1072) (w 0x21602b804d11ea 0x12845568bd5173d 0xd4042409f89c2 0x3b4c4874085913a))) (q (q (w 0x232c0368127006e 0xd40d388b7002e 0x8447a8805010a 0x1372042c057009a) (w 0x14d43e4818108ae 0x1e0418880531492 0x128400b856313ca 0x14e556816b1196)) (q (w 0x37c029847300b1 0x159c48781ad1196 0x14e44e806f113a 0x16629b83450b49) (w 0x2ec04c80970f75 0x2da40cb8e67051a 0x1dfc36e86c7123e 0x3bc23985630f12)))) (q (q (q (w 0x34aa037c19100da 0x1a4403787e11b66 0x14c41c8059121e 0x22dc48280171196) (w 0x14e47a8035113a 0x28ac1548bbd0075 0x1f840d58a5d0116 0x3b4c4878321050e)) (q (w 0x35e202cc8cb002e 0x46439b86a91746 0xc8400e8b690f12 0x20e4769890f006e) (w 0x241400b88cb00b2 0x14c02181a7116e 0x21406f80ef01c6 0x8447a880500ae))) (q (q (w 0x29fc571401d809a 0x674029c0f30087 0x15c02f83ea80af 0x2aec487889d002e) (w 0x236c010880511ea 0x17202cc04d003a 0x5c02b805906ce 0x236c47a804d0042)) (q (w 0x2faa02bc805003a 0x16644e8eff068a 0xb409682b30471 0x24c4015808102be) (w 0x124404685e30092 0x18da015c2bd087a 0x2c44188802b0126 0x20e43f08059121e)))))) (q (q (q (q (q (w 0x14c0c28191034a 0x134010801709d6 0x201400e88db11ea 0xae44e80571046) (w 0x1f82016c345054d 0x1a440798cef1a56 0x243c58883111702 0x5c44e802b005a)) (q (w 0x236c47a804d0042 0x15c4118805003a 0x236c02b882300d2 0x23d4402804d003a) (w 0x20140758060803b 0x250400e40218656 0x191412482f68057 0x72016c87709ba))) (q (q (w 0x12d2024c89d0f9e 0x267c411404d80f6 0x2274666890f002e 0x196a029c805003a) (w 0x12444e801d171a 0x14c0dd8abe80af 0x2274024869900ae 0x335c00e4049803a)) (q (w 0x1bb466589a080a7 0xdc414483050e12 0x1cbc0a381491586 0x2ac4358884b0d6a) (w 0x241400b8053121e 0x201407583f91216 0x15e0248823063e 0x26fa02cca2311b5)))) (q (q (q (w 0x12840248321002e 0x16400e852b09be 0x15c029890f00bb 0x15e4028049002e) (w 0x15e02b85cd0039 0x15c487802b00b1 0xae0248805002e 0x3ac4a0804311b5)) (q (w 0x7400b882307f2 0x10e402802b0092 0x124402801700b9 0x5e029890f0086) (w 0xac5428e790e5d 0x208c1fc890b063e 0x7400b801111b6 0x10e00e85cd0092))) (q (q (w 0x10c48780211045 0x8f460685688043 0x12448783211352 0x4446d80f309c6) (w 0xac402801d002e 0x254029890b0042 0x5e00e80170042 0x82200ec02d0301)) (q (w 0xad458d402185a2 0x17240c0402b8112 0x1f8407580f68087 0x24fc0dd81bd1046) (w 0x38b2024c8f5113a 0xbf4573837d0556 0x15e02887f280a7 0x161c1298031060d))))) (q (q (q (q (w 0x2c245898617075e 0x15e02b83848063 0x227202cc4cf0245 0x182c573405d8196) (w 0x1a4c0dd86270d0a 0x15e31e805680bf 0xbf4029860b1f51 0xb82029c1ad03e2)) (q (w 0x44477d87f31d7a 0x2a8452e8aad1626 0x14c44fd88390af2 0x11c428984e91046) (w 0x201400b88e90aae 0x18627f88cb1216 0x2b406f80f70fc1 0x353c48a8c971072))) (q (q (w 0x18bc2bc80510092 0x23d434981d1075a 0x2014465890b00c2 0x12644e84ff00ba) (w 0x1860d68b590935 0x3462024c04911f9 0x18fc2168efb1612 0x1a4c1d68afd080a)) (q (w 0x48c1688d6080d3 0x1be03686dd0e06 0x1f842bc80f70af9 0x1a4c6a784a31072) (w 0x3cc28b88f51046 0x12446d84e70082 0x5c465889d1216 0x23f402e865d100a)))) (q (q (q (w 0x15c341404989fe 0x14f40288d4e80af 0x1ee00b88e901d6 0x6343f0805104b1) (w 0x5c474811b1532 0x2260288c96810b 0x3b240928a770d41 0x37c044408b80da)) (q (w 0x208c0348839010a 0x10e43f9407b80f6 0x1a1c573860902d2 0x2974265892f1722) (w 0x2b9c1724085835a 0x290204ac2fd00aa 0x1f8404a806d00b2 0x1dfc3d18e611046))) (q (q (w 0x11c435886d50e8a 0x5c474854d1072 0xbe40888bee80b3 0x9ac304868717a2) (w 0x3ac4118aad010a 0x153441c805901be 0x242c47488f509d2 0x16640280171196)) (q (w 0x1a4c0e88d0700ad 0x9aa02bc8fd00b2 0x6b403080599d6a 0x1f840d280c080c3) (w 0x153441c805300c2 0x5c48588e911ea 0x208c18884af100a 0x1445e940538656)))))))) (q (q (q (q (q (q (q (w 0x208c0298693075a 0x14e47e80570656 0x15e485847113c5 0x341c1d683db00f5) (w 0x232c02b88f50d26 0x7a40104057900a 0x2904268846b0246 0x1e84298806d0b66)) (q (w 0x1b74381891f138e 0x1e243bf87810f06 0x241447a84710aba 0x5c465890b11d2) (w 0x8602b8329100a 0x14403582590fc1 0x1b409186d90dfe 0x146465890b0b66))) (q (q (w 0xb440a18e710115 0x14406f80ef01c6 0x46c037874d0f4e 0x16cc034827f1072) (w 0x15f429581bb0706 0x208c0108693075a 0x14c02b83110656 0x232c48588e9116e)) (q (w 0x8647e8805002e 0x23d40bf84cf1481 0x353408d88391a9e 0x1b743a4877f0a62) (w 0x12dc3b4876512aa 0x8446d84e701e6 0x232c44e890b11d2 0x23f402e8805002e)))) (q (q (q (w 0x5c00740218092 0xbda010c021001f 0x13cc1fb404985c2 0x14e725849a80a3) (w 0x23f44a780050041 0xb5a002c01711d2 0x3cc35b85790d4a 0x23f42dc84310ed2)) (q (w 0x236c020801711d2 0x243c0108805000a 0x5c47488fd129e 0x2442f784408083) (w 0xb2c02680dc80af 0x15f42e08051021e 0x1363498d0703a2 0x1a0c50b81dd04ad))) (q (q (w 0x15e42dc8d2f073e 0x1a4c1d68005009a 0x23f44a7804111ea 0x8444e801711d2) (w 0x1600b88e90c9a 0x18fc4978efb1611 0x13fc28988230d06 0x13a46108d5711b6)) (q (w 0x1a6c0d3890b1196 0x243c190855706ce 0x1400b88e9129e 0x355c46d8035100a) (w 0x23a447e894f121e 0x864028005002e 0x82020c1170241 0x1367588021801e))))) (q (q (q (q (w 0x22401881110fe5 0x2974028c52b0af2 0x3ac4118aad035e 0x18654c805d81be) (w 0xc402880a102d9 0x61402683670af2 0x2ab401088f50a56 0x68c3f083f914ba)) (q (w 0x184028c005100a 0x8447a8367100a 0x14026890f0642 0x1ae036860080c3) (w 0x182406c82110049 0x12ec1588adb1a5e 0x7c42bc80890672 0x8f40358a9901be))) (q (q (w 0x242c47480611072 0x23d400b8367100a 0x13448783210042 0x9646588fd000a) (w 0xa5c0fe8c551595 0x60405083d3061a 0x39a43f081b3059a 0x5c1b388051216)) (q (w 0x14026890f0642 0x14401088f51196 0x141b3880500ba 0x20e4026802111ea) (w 0x201447480250236 0x3c01a88fd002e 0x23a408d8040801f 0x18847204025802e)))) (q (q (q (w 0x139c734856f0fc2 0xc84079890b1196 0x145c41181af09fe 0x88400288051446) (w 0x5c474800f11b6 0x285a01ac02111ea 0x29c7cc868704a2 0x29b406187f304f6)) (q (w 0x2aa43958079010e 0x68c51387e108f6 0x13fc19080f31532 0x288c28b8823035e) (w 0x23d400b88e90442 0x1364ca82208083 0x175c22387d102f9 0x145c41184ff009a))) (q (q (w 0x1f84725845b1446 0xc840798a990346 0x125400b88e90442 0x10454c81a30fc2) (w 0x208c0d7832101e6 0x23a41108a230a2e 0x23c2020c8f5002e 0x2c7400a87671b0e)) (q (w 0x13c0fd82131626 0x18fc30d82f104ee 0x4ac48288b71cb2 0x15a026c18102fa) (w 0x8e458987f3074e 0x15e46978fb318f2 0x4bc23d804d0b72 0x1040be8a2b0256)))))) (q (q (q (q (q (w 0x8447a81af006a 0x208c27f85070a2a 0x144028a230a2e 0x23a400788db0442) (w 0x8f421d4021802e 0x236c11080211072 0x5c4748005001e 0x5c5cb4005900a)) (q (w 0x22741d08004801f 0x236a010c00f002e 0x310411a40358016 0x1401083d9001e) (w 0x18ec20f4021913a 0x2ecc2cc89251e2a 0x1426985fd03e2 0x243a020c00f002e))) (q (q (w 0x13600b88e9049a 0x3ac2898037024d 0x4141004037834e 0x37246a288b9083e) (w 0x355c46d8005155a 0xdc411800f09d2 0x232c020806d009a 0x2014010801711ea)) (q (w 0xa2c014400f916e 0x27ec1e184c708d2 0x3c41c811b0a9a 0x69c020804d0642) (w 0x23a448288b711ea 0x201400b88cb0042 0x960128838801f 0xa63478b2f06bd)))) (q (q (q (w 0x179447e858f1685 0x2cf46d186830e92 0x2fa409381c50db2 0x23a441183f901d6) (w 0x1040368021002e 0x1434788051196 0x3c0028029001e 0x8f40128804806f)) (q (w 0x960268021006e 0x1a0c06386570fe5 0x9407988db00ea 0x201400280410d1e) (w 0x2c2cb400f801e 0x960078005002e 0xd201bcd570069 0x243c002800f1576))) (q (q (w 0x82012c823004a 0x3c402804d006e 0x7c41134037800a 0xf3c5568b128083) (w 0x23a40148e5a80a3 0x944028005002e 0x23d4010804d0642 0x3cc01a4017806e)) (q (w 0x140078805002e 0x3cbc5438a2c800b 0x2f44ae8778801f 0x8629b8162802f) (w 0x9f2012c6930a35 0xa8404780a50866 0x2840d58db10472 0x2c4a014c1ab0662))))) (q (q (q (q (w 0x114a01acaad0216 0xd415b8077023e 0x191477d4035955a 0x140758f90806f) (w 0xa45848020809b 0x1d0a014ca5d00aa 0x96c2128f9d0032 0x20c40d486b301c6)) (q (w 0x1f5c4ad811f0052 0x3bbc68284ff1032 0xd0c44881a710a2 0x1944325854303e2) (w 0x11c463984af0002 0x1e143a587b50d6e 0x1ec43d085cf0f66 0x3342d783d919c2))) (q (q (w 0x192c0024019800a 0x6402bc8eb0053 0x141ec800109d2 0xe4c02487868033) (w 0x110c22484370f92 0x15540f88aad14ba 0x1400088e11032 0x13a4066864b02d6)) (q (w 0x173c3a58c730002 0x16bc1ec87b10f42 0x140c61e89f71336 0x33843d98785141a) (w 0x2242024c019000a 0x238441885250a62 0x1ec43d085cf0002 0x142d783d919c2)))) (q (q (q (w 0x1400c80490c96 0x1f6c17e80348093 0x10201ac81d112a 0x33401a865d0a62) (w 0x69c00280191336 0x20d200cc049034a 0x64400c882b0a62 0x45f28049034e)) (q (w 0xdc5844019800a 0xbe201ac4cb0986 0x182408886871612 0x20642bc803504d6) (w 0x22b41c9864b11c2 0x1b400084e9019a 0x3ebc3d9874b009a 0x1400c85b507b2))) (q (q (w 0x6401488e68033 0x1432480050002 0xec4002800118ba 0x1f5200cc0050002) (w 0xd640b882f0bb2 0x1c246de8d891ccd 0x335c47540378232 0x2242020c0050002)) (q (w 0x12fc2e8881900be 0x2242024c0050002 0x149c05a405d8ba2 0xeb475e80ad1a76) (w 0x15e434981d1016e 0x225c3eb82cd00ba 0x1adc0248e97030a 0x1040008ce10f6a))))))) (q (q (q (q (q (q (w 0x12600c8005019a 0x2b4556811f0191 0x17c44880830fae 0x297429581af0002) (w 0x3af202ec005019a 0x7142c380310222 0x185c14b8f6b0af2 0x17455680691122)) (q (w 0x37640d7852b14ba 0x1ed4381804901be 0x10432e800119c2 0xc600c8005019a) (w 0x238c29284091121 0x126002800111c2 0x2b3c4ee81e31c35 0x1a4c13082850cb2))) (q (q (w 0x206444887d7006e 0x724091818f031a 0x1240368e970172 0x1c0c36e85af175a) (w 0x238c67087b50d6e 0x140008831114e 0xefc2308d82806f 0x3b8c3a08743004e)) (q (w 0x16bc0e68125008a 0x1ecc3a586b70dba 0x1467087b500da 0x23400680b2804f) (w 0x9c0c687d7015a 0xeb4683841d0012 0xf6434981bb03a2 0x12429580df095e)))) (q (q (q (w 0xc441880371bb2 0x6406688e10082 0x260028001114e 0x2444883210521) (w 0x20c401b80ef0092 0x6447080410062 0x1400088a711c6 0x1432580050c92)) (q (w 0x13e47218ab68013 0x12006c4df0942 0x145f280198002 0x41d840098012) (w 0x1fe2004c009000a 0xc600280278002 0x23aa01bc00111c1 0x1401b80190fd2))) (q (q (w 0x447540418012 0x143258040808b 0x12600088308083 0x2d3a02ec0011121) (w 0x1400486130002 0x18600088de80bf 0x1a6002817b006d 0x13440c80931e59)) (q (w 0x643eb8da311be 0x3cbc01b83d90092 0x3ebc3da83210e6e 0x10402f800900d2) (w 0x63c058404d800a 0x1b7448f8655009a 0xffc7d787b50f56 0x17c1b3832100d2))))) (q (q (q (q (w 0x104002800907b2 0x1352004c0050c96 0x44534035806a 0x1432480088083) (w 0x24c015803a8013 0x1400480268057 0x99a004c0050c96 0x1ed436e8121007e)) (q (w 0xd0c01b40278c9e 0x1201dc005008a 0xa01dc03b00ba 0x1b740908267004e) (w 0x230a001c64f0f6a 0x3640a88bf001a 0x237c3eb8e4b00a1 0xfe46088311032))) (q (q (w 0x3201ac03511a1 0x3601a803f1756 0x1540b1403589aa 0xfe68285370fae) (w 0xa026ccd711bd 0x1ed439b8bcd1cfe 0x1c3435586bf0c9e 0x152c0c34051834e)) (q (w 0x99c013805100bf 0x1ed435b813d034e 0xa028c0050c9e 0x1ed439b8bcd1cfa) (w 0x1c3435586bf0c9e 0x4f4133802700be 0x1432787b50d6e 0x1ed401180348007)))) (q (q (q (w 0x140c781a30c9e 0x17e257807c806b 0xd9c0288003006a 0x82001c005006e) (w 0x3e7c589402180aa 0x1aa401e803583c2 0xd6c762403d8e1a 0x84024803d0626)) (q (w 0x251446f8d050fae 0x194446088190a6e 0x3bc07180cd0002 0x114011800301be) (w 0x1e143da8613006e 0x193c3d887a10f66 0x444c4003800a 0x186c2eb867b019a))) (q (q (w 0x9b4188861f03e2 0x1cdc3098d5b0a82 0x193c3d887a10f6a 0x237a010c289000a) (w 0x14bc2cd8de5078e 0x13fc6e286cf09e6 0x175c16b867b0036 0x186c17b861f0c86)) (q (w 0xdd41b9831104da 0x1cdc0908267004e 0x1eac4aa86b70dba 0x8c14487b10f42) (w 0x1432787b503e2 0x68c02f800c8037 0x11401083670036 0x1432787b50046)))))) (q (q (q (q (q (w 0x6e0c78bb8801b 0x335c40c803f11bd 0x3ac06680010ca2 0x6c024800d01be) (w 0xc1448037008a 0x1cdc3c287a10076 0x193c3da87b30f62 0xe30980050012)) (q (w 0xda006c00111cd 0x11400680050fd2 0xe40f8003000a 0xd200dc0410009) (w 0x2c4a010c5791f66 0x15e40f08fb31556 0x9e01c86510b42 0x6447088c111d6))) (q (q (w 0x24002801b0006 0x9aa001c0050c96 0x13cc2bc802118f2 0x8c4a288188037) (w 0x193c2a087b511be 0xc7414980050072 0xd0c3f4889111ce 0xb3c001894f004e)) (q (w 0x1400c85430012 0x1f5a001c01900ae 0x124033881900a6 0x99c188831f16a6) (w 0x229c2d8892b03da 0x69c002803911c6 0x14c6d287d68043 0x2d4c1688dd90092)))) (q (q (q (w 0x24ac010820d0622 0xe447188a7034e 0x193c3da8703052e 0x239c02680050b62) (w 0x253c5ad85290fd2 0x642a182cf0006 0x3c2001c009000a 0xc58c40218b72)) (q (w 0x5e2001c0050032 0x1cc05080a91d06 0x660d6849b082a 0xe00286490005) (w 0x2062011c0011181 0x6c01c40278002 0x9c0048023006e 0x192c00280031336))) (q (q (w 0x143c7914035800a 0x143248034806f 0x1a4c0da851a806b 0x8c000803911be) (w 0x84427e87c88077 0x13941ce83b5125e 0xec024403d8a56 0x6bc01e403b80ba)) (q (w 0x37c0088dd91062 0x841d18ec2807b 0xc32e84f30af2 0x24011803500c2) (w 0x2c4388029000a 0x8c01a80610022 0x4ec01480050012 0x21c2005c0050072))))) (q (q (q (q (w 0xe400280110036 0x8c030800b004e 0x1400480350052 0x8c01e80388017) (w 0x3200dc0050012 0x14011800504be 0x193a010c009001b 0xec00285b11ee2)) (q (w 0x155c00480030036 0x6e00580050042 0xa6190818f1509 0x6f440c83ed0fad) (w 0xe400880250376 0x1cdc36e802900ba 0x16c400d864f0f6a 0x8c00580030042))) (q (q (w 0x24aa008c0050012 0x6e0028321034e 0x144388ebf05a5 0x193c3da86b71706) (w 0x62010c0050b62 0x6b404f87d700b2 0x8c67780198092 0x16c432787b50dba)) (q (w 0x96188800500ba 0x941688da50031 0x9c01180210622 0x10410e805b1336) (w 0x1ed400d805d0e06 0x1400685b10c9e 0x2400880610072 0x192c0058003000a)))) (q (q (q (w 0x143258031000a 0xaa002c5930007 0x1a52004c0031566 0xc20c400b8006) (w 0xcc06281be801b 0x2040fd870704e2 0xb478a8f3f1626 0x12841d784dd003a)) (q (w 0x4600182c305ee 0x243c000c0010019 0x660008804801b 0x1284161853909b9) (w 0x3455980030ca2 0xb9a006c0030016 0xc559401b8006 0x40068214803b))) (q (q (w 0x404174400d8006 0x2b0a010c003058e 0x144744023852e 0x29cc2ed88b8800b) (w 0xb0c0eb82fb0042 0x1ab2010c0030002 0x5c436b86c5003e 0x153c01b80cf0232)) (q (w 0x3c03887310e66 0x11cc0c98017050e 0x12140558db4801f 0x41c521826b02ba) (w 0x53c0aa40178006 0x20417b8f2504ee 0xaa451080171172 0xc44302800f0fc2))))))))) (q (q (q (q (q (q (w 0x3416282eb0472 0x8446588b7120a 0xbc00c894111ea 0x41c16180af07ea) (w 0x3562007c0030002 0xbfc7d38ba31d9a 0x1d2c3c287331af6 0x78c10487010dfe)) (q (w 0x241400781c505ee 0x842d6806d116e 0x6455988fd1196 0x250447a83f5005e) (w 0xc00082c3001a 0x4c23989ca801f 0x443f083b31e2a 0x3c41c800917b6))) (q (q (w 0x1b41618107015e 0x23f446580210b5a 0xbc00c84a11566 0x250447a83f506ce) (w 0x26001800d0002 0xc1618f1517b5 0x4e3c48140801f 0x3c0fd80031285)) (q (w 0x34559865d06aa 0xc1b380090042 0xd741ad8012801f 0x49c5ee86dd047e) (w 0xbaa009c513064e 0x4c06f82c3001e 0x23d41fa80091046 0x64010806d1282)))) (q (q (q (w 0x241445b802f1196 0x3e001800d0002 0x35ec17f8fa70911 0x247c3a587850cce) (w 0x78c10486fb0e02 0x3c0e2893b05ee 0x16b403682c3116e 0x2acc47e88cb0042)) (q (w 0xc9c1fa802f0032 0x242c00488230a26 0x44a088f5001a 0x445cc400f8006) (w 0x24cc0fd8e730462 0xbdc5ed8f1507aa 0x2acc017800d0cba 0xc00089410586))) (q (q (w 0x4400788388023 0x23a4010890b0012 0x83a004c00106ce 0x19741b380090c26) (w 0x44748941001a 0x22743de82f08013 0xc00082c30012 0x260018ab313ce)) (q (w 0x255448f8a2900fd 0x37ac332400d8006 0x19041c6400f8cc2 0x4e6788ae28023) (w 0x5e0c886db0145 0x664148c7f0c59 0x236a00fc0030269 0xc17540218072))))) (q (q (q (q (w 0x9e00182c2804b 0x76a014c003039d 0xc0ef402b8006 0xbe0018706805b) (w 0xd22018c00313c1 0xc07e40338006 0xde00182c4806b 0xfd201cc0030951)) (q (w 0xc057403b8006 0x360e2800c8007 0x6401585e50021 0x3a008c5c3167a) (w 0x3e3c9840d0a0e 0x23d200cc05d1139 0x24010402b819a 0x1600080048043))) (q (q (w 0x242a01ec1b30085 0x374a01fc00100ca 0x18c12180290dda 0xbdc0f1820b040e) (w 0x1cd43808373150a 0x207c01d8027002e 0x22dc14b8021099a 0x2c00e88fd0b4e)) (q (w 0x5e0008805007e 0x1eda014c1510711 0x4340df8033043e 0x12c20784510052) (w 0x60c0fd8611000e 0x9ec13c8a81065e 0xbdc23f86870a72 0x2401580171072)))) (q (q (q (w 0xd9c005801d004e 0x243c328803f0c26 0x44878cd70002 0x2e8c0238372800f) (w 0xf2004cb0716ce 0x3db200bc00b003a 0x247c3c48afb0226 0x2d9c014c6d50dba)) (q (w 0x142c5e387090eaa 0x3b2c14a828b0502 0xdc2015c50b1796 0xec19384290e6a) (w 0xbda019c00b0a16 0x1f8441c81ab0086 0x7401382950056 0x133440f803b0016))) (q (q (w 0x445b80070042 0xfe5b384f4807b 0x101c1308af5001d 0xfc41c85550062) (w 0x44c25b80df0006 0x1e1457d855f088a 0x1cd44aa891f0dae 0xf46ad872f0e62)) (q (w 0x9c40280331046 0x133440f803b0016 0x447a850b116e 0x1f02007c021000e) (w 0x2f344118b890852 0xa2c015803d06d2 0x133440f803b0502 0x1c47a850b116e)))))) (q (q (q (q (q (w 0x400788050016 0x11bc6cb402b8042 0x1b743c48afb05fe 0x28b2019c6790012) (w 0x1cd436b8785185e 0xd6c28580330e62 0xbb43af80288067 0x142c1ba832515ea)) (q (w 0x111406840299d96 0x1e1457d855f05fe 0xa43978735123e 0x142c765835d0066) (w 0x13c0a580028053 0x7401381fb0062 0x53c01240318016 0x2c4c0a58183005a))) (q (q (w 0xbc01881f504ee 0x9c17b859d037e 0x6ac63e8822805f 0x20e417b802f0086) (w 0x3c402802b0052 0x7401388f50a16 0x207c01d83670016 0x22dc0108007099a)) (q (w 0x4c411400f8002 0xa543f080e71c66 0x242c22c80070076 0x400788050042) (w 0xc71940138016 0x42014c02701be 0x16b413140118d1e 0x44465801315c6)))) (q (q (q (w 0x3c22c88050052 0xec00580271216 0x400e88fd0042 0x1c3098386801f) (w 0xe43cc4011801e 0x1f8418882611b4a 0xc00f80250472 0xec0138035006e)) (q (w 0x2c00e88fd0b4e 0x1f82001c02d002a 0x232c31282c108ce 0x373441180f90bee) (w 0xa5c45b84ff0a2e 0x1e8439889c70b4e 0x44c57240138e66 0x11f4566809d0136))) (q (q (w 0x1c2445e85f904de 0xd8c009884b1712 0x207c01d8b8b16ce 0x169c45b8021099a) (w 0x4402801d11fa 0x1cbc48f89550e5a 0x1e8439886d70dfa 0x1c00880e50e66)) (q (w 0x56005800f052e 0x78c00b8d510fc1 0x1bf400a883905ee 0xa5c01380e50e62) (w 0x23f400785a7000e 0x44402800b003a 0xc58940158002 0x1c271896d1886))))) (q (q (q (w 0x40088805001e 0xafc0068d608007 0x1e8421080031196 0x2436a86d90dfe) (w 0x8c18883251046 0x133440f803b150a 0xa5c30988b70042 0x23f400785a7000e)) (q (w 0x4402800b003a 0x212a001c01506b6 0x1b5c5838b670026 0x207c01d80030e62) (w 0x22dc0108007099a 0x2c007801d11fa 0x540008011100a 0x11fc2b580ec8007))) (q (w 0x4400188391e0e 0x9c000800f0c26 0x6002800b003a 0x4266801b1831) (w 0x400d80188007 0x6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h59 h64 h75 h76 h81 h91 h95 h111 h114 h122 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611247 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3935 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1002,Z1866,Z2839⟩,⟨⟨(R Z191 u76 76),Z4044,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1187,Z2045,(R u127 (R (R Z3259 u95 95) u123 123) 127)⟩,⟨⟨Z495,Z4154,Z495,Z495⟩,Z1447,Z2330,Z3514⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),(R Z1655 u95 95),(R (R u114 Z2588 114) u122 122),Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3957,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1039,(R u37 Z1907 37),Z2882⟩,⟨⟨Z331,Z4079,Z331,Z331⟩,Z1214,(R u121 Z2093 121),Z3319⟩,⟨(R (R Z588 u28 28) u44 44),Z1513,Z2361,Z3602⟩,⟨Z793,Z1751,Z2647,Z3829⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3987,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),Z1957,(R u121 Z2942 121)⟩,⟨⟨Z400,Z4104,Z400,Z400⟩,Z1231,Z2156,Z3380⟩,⟨Z690,Z1540,Z2379,Z3641⟩,⟨(R u21 (R u1 Z836 1) 21),Z1796,Z2683,Z3878⟩⟩,⟨⟨⟨Z152,Z4023,Z152,Z152⟩,Z1129,Z2017,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z460,Z4126,Z460,Z460⟩,Z1325,Z2251,Z3454⟩,⟨Z719,(R (R Z1576 u27 27) u63 63),(R (R Z2460 u44 44) u64 64),Z3708⟩,⟨(R Z930 u81 81),(R Z1840 u44 44),(R u114 Z2790 114),(R Z3915 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3940,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1013 u28 28),Z1870,(R u127 Z2849 127)⟩,⟨⟨Z285,Z4065,Z285,Z285⟩,Z1191,Z2049,(R u127 Z3292 127)⟩,⟨⟨Z505,Z4158,Z505,Z505⟩,(R u85 Z1482 85),Z2340,Z3521⟩,⟨Z780,(R u37 (R u1 Z1672 1) 37),(R (R u114 Z2593 114) u122 122),Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3964,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1046 21),(R u37 Z1912 37),Z2888⟩,⟨⟨Z335,Z4084,Z335,Z335⟩,Z1218,(R u121 Z2106 121),Z3325⟩,⟨Z618,Z1518,Z2367,Z3610⟩,⟨Z797,(R u114 Z1755 114),Z2655,Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3997,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1085 21),(R u37 Z1969 37),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z404,Z4110,Z404,Z404⟩,(R u121 (R u91 Z1274 91) 121),(R Z2168 u122 122),Z3417⟩,⟨Z697,Z1544,Z2386,Z3656⟩,⟨Z897,Z1800,Z2692,Z3896⟩⟩,⟨⟨⟨Z159,Z4028,Z159,Z159⟩,(R u21 Z1140 21),Z2022,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z470,(R Z4130 u124 124),Z470,Z470⟩,(R Z1338 u122 122),(R (R Z2274 u76 76) u124 124),Z3488⟩,⟨Z723,Z1608,Z2478,Z3715⟩,⟨(R Z962 u27 27),Z1845,Z2795,(R Z3920 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3946,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1018,(R u101 Z1890 101),Z2855⟩,⟨⟨Z293,Z4069,Z293,Z293⟩,Z1196,Z2053,(R u127 Z3299 127)⟩,⟨(R Z509 u76 76),Z1500,Z2344,Z3536⟩,⟨Z784,(R u101 (R u65 Z1704 65) 101),Z2627,Z3816⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3971,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),(R u101 Z1934 101),Z2907⟩,⟨⟨(R Z349 u69 69),Z4090,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1222,Z2135,Z3331⟩,⟨Z651,Z1529,Z2371,Z3616⟩,⟨Z811,Z1760,Z2665,Z3862⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4009,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u1 Z411 1),Z4115,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1305,(R u59 Z2190 59),Z3428⟩,⟨Z701,Z1548,Z2395,Z3663⟩,⟨Z921,Z1811,(R u101 (R u85 Z2736 85) 101),Z3903⟩⟩,⟨⟨⟨Z173,Z4035,Z173,Z173⟩,(R u85 Z1156 85),Z2028,Z3198⟩,⟨⟨Z474,Z4136,Z474,Z474⟩,(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),(R u37 Z2291 37),Z3496⟩,⟨Z742,(R (R Z1629 u28 28) u64 64),(R Z2484 u111 111),Z3742⟩,⟨(R u91 Z971 91),Z1851,Z2799,(R Z3926 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3951,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1027,(R u101 Z1898 101),Z2871⟩,⟨⟨Z308,Z4074,Z308,Z308⟩,Z1201,Z2057,Z3310⟩,⟨Z517,Z1507,Z2354,Z3566⟩,⟨Z788,(R Z1735 u50 50),(R Z2642 u123 123),Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3978 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1938 101),Z2911⟩,⟨⟨Z377,(R Z4098 u124 124),Z377,Z377⟩,Z1226,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3341⟩,⟨(R Z670 u69 69),Z1536,Z2375,Z3620⟩,⟨Z818,Z1773,(R u114 Z2676 114),Z3868⟩⟩,⟨⟨⟨Z146,Z4019,Z146,Z146⟩,(R u85 Z1110 85),(R u101 Z2000 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u65 Z449 65),Z4120,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1313 u25 25) u58 58),(R (R Z2220 u75 75) u123 123),Z3436⟩,⟨Z709,Z1552,Z2437,Z3670⟩,⟨(R u114 Z925 114),Z1818,Z2767,Z3909⟩⟩,⟨⟨⟨Z180,Z4039,Z180,Z180⟩,(R u85 Z1168 85),Z2034,(R Z3207 u122 122)⟩,⟨⟨Z479,Z4148,Z479,Z479⟩,(R u91 Z1421 91),(R u101 Z2320 101),Z3506⟩,⟨(R (R Z771 u75 75) u95 95),Z1650,(R u121 (R u114 Z2516 114) 121),Z3752⟩,⟨(R u91 Z982 91),Z1862,Z2813,(R Z3930 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3936 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1005,Z1867,(R u127 Z2840 127)⟩,⟨⟨Z247,Z4046,Z247,Z247⟩,Z1188,Z2046,(R u127 (R (R (R Z3260 u95 95) u111 111) u123 123) 127)⟩,⟨⟨Z502,Z4155,Z502,Z502⟩,(R u21 Z1449 21),Z2332,Z3515⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R Z1656 u95 95),(R (R u114 Z2589 114) u122 122),Z3761⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3958 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1040,(R u37 Z1908 37),(R Z2883 u64 64)⟩,⟨⟨Z332,Z4081,Z332,Z332⟩,Z1215,(R u121 Z2096 121),Z3321⟩,⟨(R (R Z589 u28 28) u44 44),Z1514,Z2362,Z3604⟩,⟨Z794,(R u114 Z1752 114),Z2652,Z3830⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3990,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1081 21),Z1958,(R u121 Z2943 121)⟩,⟨⟨Z401,Z4105,Z401,Z401⟩,(R u121 (R u91 Z1265 91) 121),(R Z2164 u122 122),Z3390⟩,⟨Z691,Z1541,Z2380,Z3651⟩,⟨(R u21 (R u1 Z842 1) 21),Z1797,(R u114 Z2685 114),Z3879⟩⟩,⟨⟨⟨Z155,Z4024,Z155,Z155⟩,(R u21 Z1130 21),Z2019,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z462,Z4127,Z462,Z462⟩,Z1328,Z2254,Z3456⟩,⟨Z720,(R (R Z1578 u27 27) u63 63),(R (R Z2461 u44 44) u64 64),Z3710⟩,⟨Z936,(R Z1842 u44 44),(R u114 Z2791 114),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3941,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1014 u28 28),(R u37 Z1875 37),(R u127 Z2850 127)⟩,⟨⟨Z287,Z4066,Z287,Z287⟩,Z1193,Z2050,(R u127 Z3293 127)⟩,⟨⟨(R Z506 u76 76),(R Z4162 u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,(R u85 Z1490 85),Z2341,Z3522⟩,⟨Z781,(R u101 (R u65 Z1692 65) 101),Z2594,Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3966,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1050 21),(R u37 Z1913 37),Z2890⟩,⟨⟨Z336,Z4085,Z336,Z336⟩,Z1219,(R u121 Z2109 121),Z3326⟩,⟨Z645,Z1519,Z2368,Z3613⟩,⟨Z805,Z1756,Z2656,Z3859⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3999,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1086 21),(R u37 Z1970 37),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z405,(R Z4111 u124 124),Z405,Z405⟩,(R u121 (R u91 Z1277 91) 121),(R Z2169 u122 122),Z3418⟩,⟨Z698,Z1545,Z2387,Z3658⟩,⟨Z900,Z1801,(R Z2698 u124 124),Z3897⟩⟩,⟨⟨⟨Z160,Z4030,Z160,Z160⟩,(R u21 Z1142 21),Z2023,Z3187⟩,⟨⟨Z471,Z4131,Z471,Z471⟩,(R Z1339 u122 122),(R (R Z2275 u76 76) u124 124),Z3489⟩,⟨Z724,Z1609,Z2480,Z3716⟩,⟨(R u91 Z967 91),Z1846,(R u114 Z2796 114),(R Z3922 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3948,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1020,(R u101 Z1891 101),Z2859⟩,⟨⟨(R Z296 u69 69),Z4070,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1197,Z2054,(R u127 Z3300 127)⟩,⟨(R Z511 u76 76),Z1501,Z2345,Z3546⟩,⟨Z785,Z1712,Z2630,Z3817⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3972,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1062 85),(R u101 Z1935 101),Z2908⟩,⟨⟨(R Z352 u69 69),Z4095,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1223,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3333⟩,⟨Z654,Z1530,Z2372,Z3617⟩,⟨Z812,Z1765,Z2666,Z3863⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4011 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1107 85),(R u101 Z1988 101),(R u121 Z3137 121)⟩,⟨⟨(R u1 Z417 1),Z4117,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R Z2192 u41 41) u44 44),Z3432⟩,⟨Z704,Z1549,Z2400,Z3665⟩,⟨(R u114 Z922 114),Z1813,(R u101 (R u85 Z2742 85) 101),Z3906⟩⟩,⟨⟨⟨Z174,Z4036,Z174,Z174⟩,(R u85 Z1158 85),Z2029,Z3204⟩,⟨⟨Z475,Z4137,Z475,Z475⟩,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R Z2299 u41 41) u61 61),Z3500⟩,⟨Z743,(R (R Z1631 u28 28) u64 64),(R Z2485 u111 111),Z3746⟩,⟨Z972,Z1853,Z2803,(R Z3927 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3952,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1029,(R u101 (R Z1904 u69 69) 101),Z2878⟩,⟨⟨Z317,Z4075,Z317,Z317⟩,Z1202,Z2058,(R Z3316 u124 124)⟩,⟨Z519,Z1510,Z2356,Z3568⟩,⟨Z789,(R Z1737 u50 50),(R Z2644 u123 123),Z3825⟩⟩,⟨⟨⟨Z87,Z3979,Z87,Z87⟩,Z1076,(R u101 Z1939 101),(R u121 Z2939 121)⟩,⟨⟨Z378,Z4099,Z378,Z378⟩,Z1227,Z2144,Z3351⟩,⟨Z671,Z1537,Z2376,Z3632⟩,⟨Z819,Z1774,(R u114 Z2677 114),Z3874⟩⟩,⟨⟨⟨Z149,Z4020,Z149,Z149⟩,(R u85 Z1111 85),(R Z2009 u111 111),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z450 65),(R Z4121 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1314 u28 28) u58 58),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3437⟩,⟨Z710,Z1556,Z2439,Z3689⟩,⟨(R u114 Z927 114),Z1819,Z2768,Z3911⟩⟩,⟨⟨⟨Z183,Z4040,Z183,Z183⟩,(R u85 Z1171 85),Z2042,(R Z3209 u122 122)⟩,⟨⟨Z484,Z4150,Z484,Z484⟩,(R u91 Z1422 91),(R u101 Z2322 101),Z3509⟩,⟨(R (R Z772 u75 75) u111 111),Z1651,(R u114 Z2574 114),Z3756⟩,⟨(R Z985 u81 81),Z1863,(R Z2832 u63 63),(R Z3931 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3937 u76 76) u124 124),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1008,Z1868,(R u127 Z2841 127)⟩,⟨⟨(R Z270 u5 5),(R Z4047 u124 124),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1189,Z2047,(R u127 (R (R (R Z3262 u95 95) u111 111) u123 123) 127)⟩,⟨⟨Z503,(R Z4156 u124 124),Z503,Z503⟩,(R u21 Z1461 21),Z2333,Z3517⟩,⟨Z777,(R Z1657 u95 95),(R (R u114 Z2591 114) u122 122),Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3959,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1041,(R u37 Z1910 37),(R Z2884 u64 64)⟩,⟨⟨Z333,Z4082,Z333,Z333⟩,Z1216,(R u121 Z2100 121),Z3322⟩,⟨(R (R Z590 u28 28) u44 44),Z1515,Z2365,Z3606⟩,⟨Z795,Z1753,Z2653,Z3831⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3993,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1082 21),(R u37 Z1960 37),(R u121 Z2944 121)⟩,⟨⟨Z402,Z4107,Z402,Z402⟩,(R u121 Z1268 121),(R Z2166 u122 122),Z3395⟩,⟨Z692,Z1542,Z2381,Z3653⟩,⟨Z883,Z1798,(R u114 Z2686 114),Z3881⟩⟩,⟨⟨⟨Z156,Z4025,Z156,Z156⟩,(R u21 Z1131 21),Z2020,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z463,Z4128,Z463,Z463⟩,(R Z1336 u122 122),Z2260,Z3458⟩,⟨Z721,(R (R Z1579 u27 27) u63 63),Z2475,Z3712⟩,⟨Z943,(R Z1843 u44 44),(R u114 Z2792 114),(R Z3918 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3943,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1015 u28 28),(R u37 (R Z1888 u5 5) 37),Z2851⟩,⟨⟨Z288,Z4067,Z288,Z288⟩,Z1194,Z2051,(R u127 Z3294 127)⟩,⟨⟨(R Z507 u76 76),Z4163,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u85 Z1493 85),Z2342,Z3524⟩,⟨Z782,(R u101 (R u65 Z1698 65) 101),Z2613,Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3969,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1052 21),(R u101 Z1932 101),Z2899⟩,⟨⟨Z343,Z4086,Z343,Z343⟩,Z1220,Z2112,Z3327⟩,⟨Z647,Z1525,Z2369,Z3614⟩,⟨Z806,(R u114 Z1757 114),Z2657,Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4003,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),(R u37 Z1973 37),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z406,Z4112,Z406,Z406⟩,(R u121 Z1280 121),Z2170,Z3420⟩,⟨Z699,Z1546,Z2389,Z3660⟩,⟨(R Z906 u50 50),Z1808,(R u37 (R u21 Z2710 21) 37),Z3900⟩⟩,⟨⟨⟨Z161,(R Z4031 u124 124),Z161,Z161⟩,(R u21 Z1144 21),Z2025,Z3192⟩,⟨⟨Z472,Z4134,Z472,Z472⟩,(R Z1340 u122 122),Z2276,Z3491⟩,⟨Z734,Z1620,(R Z2482 u111 111),Z3724⟩,⟨Z969,Z1848,(R u114 Z2797 114),(R Z3923 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3949,Z35,Z35⟩,Z1023,(R u101 Z1894 101),Z2862⟩,⟨⟨(R Z298 u69 69),Z4072,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1199,Z2055,Z3304⟩,⟨Z513,Z1503,Z2346,Z3551⟩,⟨Z786,Z1723,Z2639,Z3818⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3974,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1064 85),(R u101 Z1936 101),Z2909⟩,⟨⟨Z353,Z4096,Z353,Z353⟩,Z1224,(R (R Z2139 u41 41) u44 44),Z3337⟩,⟨Z656,Z1532,Z2373,Z3618⟩,⟨Z813,Z1770,Z2667,Z3864⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4013,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1108 85),(R u101 Z1996 101),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z440 65),Z4118,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R Z2217 u111 111) u123 123),Z3433⟩,⟨Z705,Z1550,(R Z2408 u63 63),Z3666⟩,⟨Z923,Z1814,(R u101 (R u85 Z2746 85) 101),Z3907⟩⟩,⟨⟨⟨Z177,Z4037,Z177,Z177⟩,(R u85 Z1159 85),Z2030,(R Z3205 u122 122)⟩,⟨⟨Z476,(R Z4138 u124 124),Z476,Z476⟩,(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),(R u101 Z2310 101),Z3501⟩,⟨Z746,(R (R Z1632 u28 28) u64 64),(R Z2486 u111 111),Z3747⟩,⟨(R u91 Z979 91),Z1854,Z2806,(R Z3928 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3954,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1037,Z1905,(R Z2880 u64 64)⟩,⟨⟨Z320,(R Z4076 u124 124),Z320,Z320⟩,Z1205,Z2062,Z3317⟩,⟨Z521,Z1511,Z2358,Z3569⟩,⟨Z790,Z1749,(R Z2645 u123 123),Z3827⟩⟩,⟨⟨⟨Z88,Z3981,Z88,Z88⟩,(R u21 Z1077 21),(R u101 Z1940 101),(R u121 Z2940 121)⟩,⟨⟨Z379,Z4100,Z379,Z379⟩,Z1228,Z2147,Z3352⟩,⟨Z688,Z1538,Z2377,Z3635⟩,⟨Z823,Z1788,Z2679,Z3875⟩⟩,⟨⟨⟨Z150,Z4021,Z150,Z150⟩,(R u85 Z1112 85),Z2011,Z3158⟩,⟨⟨(R Z455 u75 75),Z4122,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1316,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3439⟩,⟨Z713,Z1561,(R (R Z2456 u44 44) u64 64),Z3694⟩,⟨(R u114 Z928 114),Z1831,(R Z2776 u50 50),Z3912⟩⟩,⟨⟨⟨Z186,Z4041,Z186,Z186⟩,(R Z1180 u95 95),Z2043,(R Z3210 u122 122)⟩,⟨⟨Z491,(R Z4151 u124 124),Z491,Z491⟩,(R u91 Z1425 91),(R Z2325 u111 111),Z3510⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R Z1653 u95 95),(R u114 Z2583 114),Z3758⟩,⟨Z989,Z1864,(R u127 Z2837 127),(R Z3933 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3938 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1011 u28 28),Z1869,Z2842⟩,⟨⟨Z284,Z4048,Z284,Z284⟩,Z1190,Z2048,(R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127)⟩,⟨⟨Z504,(R Z4157 u124 124),Z504,Z504⟩,(R u85 Z1481 85),Z2335,Z3519⟩,⟨Z778,(R u37 (R u1 Z1666 1) 37),(R (R u114 Z2592 114) u122 122),Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3963,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1044 21),(R u37 Z1911 37),(R Z2885 u64 64)⟩,⟨⟨Z334,Z4083,Z334,Z334⟩,Z1217,(R u121 Z2102 121),Z3323⟩,⟨(R (R Z591 u28 28) u44 44),Z1516,Z2366,Z3608⟩,⟨Z796,(R u114 Z1754 114),Z2654,Z3832⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3995,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),(R u37 Z1961 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z403,Z4108,Z403,Z403⟩,(R u121 Z1271 121),(R Z2167 u122 122),Z3399⟩,⟨Z694,Z1543,Z2383,Z3654⟩,⟨Z894,Z1799,(R u114 Z2689 114),(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z158,Z4027,Z158,Z158⟩,(R u21 Z1132 21),Z2021,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z469,Z4129,Z469,Z469⟩,(R Z1337 u122 122),(R (R Z2273 u76 76) u124 124),Z3467⟩,⟨Z722,Z1606,Z2477,Z3713⟩,⟨Z946,(R Z1844 u44 44),Z2793,(R Z3919 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3944,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1017,(R u101 Z1889 101),(R u127 Z2852 127)⟩,⟨⟨Z291,Z4068,Z291,Z291⟩,Z1195,Z2052,(R u127 Z3298 127)⟩,⟨⟨(R Z508 u76 76),(R Z4165 u124 124),(R Z508 u76 76),(R Z508 u76 76)⟩,(R Z1496 u95 95),Z2343,Z3525⟩,⟨Z783,(R u101 (R u65 Z1703 65) 101),Z2626,Z3813⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3970,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),Z2906⟩,⟨⟨Z344,Z4089,Z344,Z344⟩,Z1221,Z2117,Z3328⟩,⟨Z648,Z1527,Z2370,Z3615⟩,⟨Z807,(R u114 Z1758 114),Z2664,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1104 85),(R u101 Z1985 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4114,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1288,Z2188,Z3427⟩,⟨Z700,Z1547,Z2391,Z3661⟩,⟨(R Z908 u50 50),Z1810,(R u37 (R u21 Z2716 21) 37),Z3901⟩⟩,⟨⟨⟨Z164,Z4032,Z164,Z164⟩,Z1154,Z2026,Z3193⟩,⟨⟨Z473,Z4135,Z473,Z473⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),(R u37 Z2278 37),Z3495⟩,⟨Z737,(R (R Z1628 u28 28) u64 64),(R Z2483 u111 111),Z3733⟩,⟨(R u91 Z970 91),Z1849,(R u114 Z2798 114),(R Z3925 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3950,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1026,(R u101 Z1895 101),Z2869⟩,⟨⟨Z300,Z4073,Z300,Z300⟩,Z1200,Z2056,Z3305⟩,⟨Z516,Z1504,Z2348,Z3564⟩,⟨Z787,Z1727,(R Z2641 u123 123),Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3977,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1066 85),(R u101 Z1937 101),Z2910⟩,⟨⟨Z375,(R Z4097 u124 124),Z375,Z375⟩,Z1225,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3339⟩,⟨(R Z669 u69 69),Z1533,Z2374,Z3619⟩,⟨Z817,Z1771,(R u114 Z2674 114),Z3866⟩⟩,⟨⟨⟨Z141,Z4017,Z141,Z141⟩,(R u85 Z1109 85),(R u101 Z1997 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u65 Z441 65),Z4119,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3434⟩,⟨Z706,Z1551,Z2435,Z3668⟩,⟨(R u114 Z924 114),Z1817,Z2753,Z3908⟩⟩,⟨⟨⟨Z179,Z4038,Z179,Z179⟩,(R u85 Z1167 85),Z2031,(R Z3206 u122 122)⟩,⟨⟨Z478,Z4139,Z478,Z478⟩,(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),(R u101 Z2311 101),Z3505⟩,⟨Z749,Z1645,Z2487,Z3749⟩,⟨(R u91 Z980 91),Z1859,Z2812,(R Z3929 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3955,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1038,(R u37 Z1906 37),(R Z2881 u64 64)⟩,⟨⟨(R Z323 u5 5),Z4077,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1213,Z2063,Z3318⟩,⟨(R Z538 u27 27),Z1512,Z2359,Z3570⟩,⟨Z792,(R u114 Z1750 114),(R Z2646 u123 123),Z3828⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3983,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1078 21),(R u101 Z1941 101),(R u121 Z2941 121)⟩,⟨⟨Z382,Z4103,Z382,Z382⟩,Z1230,Z2154,Z3357⟩,⟨Z689,Z1539,Z2378,Z3639⟩,⟨(R Z829 u76 76),Z1791,Z2680,Z3876⟩⟩,⟨⟨⟨Z151,Z4022,Z151,Z151⟩,Z1128,Z2016,Z3178⟩,⟨⟨Z459,Z4124,Z459,Z459⟩,Z1322,Z2250,Z3452⟩,⟨Z718,(R (R Z1575 u27 27) u63 63),(R (R Z2458 u44 44) u64 64),Z3696⟩,⟨(R u114 Z929 114),(R Z1839 u44 44),(R Z2778 u50 50),Z3914⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4043,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1182,Z2044,(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩,⟨⟨Z492,Z4152,Z492,Z492⟩,(R (R Z1446 u76 76) u124 124),Z2329,Z3512⟩,⟨(R (R Z774 u95 95) u111 111),(R Z1654 u95 95),(R u114 Z2586 114),Z3759⟩,⟨Z1001,Z1865,Z2838,(R Z3934 u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
